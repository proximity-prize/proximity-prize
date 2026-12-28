import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TLongNarrow68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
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
private abbrev UV:List FQ.C:=[⟨[QY6,Wa4],[1,1]⟩,⟨[Vi,Zh],[1,1]⟩]
private theorem UK:FQ.allOk 1 UV=true:=by decide +kernel
private abbrev UW:List FQ.C:=[⟨[Wkv,WP,Vi],[1,2,1]⟩,⟨[.le WN Qr1,QbV,.le WQg Q5],[1,1,1]⟩,⟨[Vi,QbV,Qgx],[1,1,1]⟩,⟨[VtJ,QbV,Vsa],[1,1,1]⟩]
private theorem Uk:FQ.allOk 2 UW=true:=by decide +kernel
private abbrev U7:List FQ.C:=[⟨[QMT,QyT],[1,-1]⟩,⟨[QMT,Wqi],[1,1]⟩]
private theorem UT:FQ.allOk 3 U7=true:=by decide +kernel
private abbrev Ri:List FQ.C:=[⟨[Qfj,QyT],[1,-1]⟩,⟨[Qfj,Wqi],[1,1]⟩,⟨[QMT,Qfj],[-1,1]⟩,⟨[Qfj,QZE],[1,1]⟩,⟨[QUm,QZE],[1,1]⟩,⟨[Qfj,Wbc],[1,1]⟩,⟨[QUm,Wbc],[1,1]⟩,⟨[QyT,Wbc],[1,1]⟩,⟨[Qfj,QRY],[1,1]⟩,⟨[QUm,QRY],[1,1]⟩,⟨[QyT,QRY],[1,1]⟩]
private theorem Uh:FQ.allOk 3 Ri=true:=by decide +kernel
private abbrev Rt:List FQ.C:=[⟨[.eq QiB Qrg,QRY],[1,1]⟩,⟨[.eq QiB Wf9,QRY],[1,1]⟩]
private theorem UP:FQ.allOk 3 Rt=true:=by decide +kernel
private abbrev Rv:List FQ.C:=[⟨[.eq QiB W2v,QRY],[1,1]⟩,⟨[.eq QiB (.mul 1 QbD),QRY],[1,1]⟩,⟨[.eq QiB Wlr,QRY],[1,1]⟩,⟨[.eq QiB ZgA,QRY],[1,1]⟩]
private theorem Um:FQ.allOk 3 Rv=true:=by decide +kernel
private abbrev Rx:List FQ.C:=[⟨[Ww4,.le XgM Xg4,Qkr,Ja,Zu5,.le QW QFd],[2,6,-6,1,12,10]⟩,⟨[Ww4,Qnf,Qkr,Zu5,VsD,Ja],[2,-1,-1,2,5,1]⟩,⟨[XFm,QRr,Vr5,Qj,Vo5,Vaf],[8,-4,4,4,8,1]⟩]
private theorem Ut:FQ.allOk 5 Rx=true:=by decide +kernel
private abbrev Ry:List FQ.C:=[⟨[XF5,Qj,.le Qn (.add Xhd Q3),.le (.add QJP QJ) Q1,.le (.mul 4 (.add QNF QW)) QUQ],[4,4,4,4,1]⟩,⟨[Qa,.le Qn (.add WxZ QH),.le (.add WbD Q5) Q1,.le WrV WQ4,.le (.mul 4 (.add ZWc QJ)) QUQ],[4,4,4,4,1]⟩,⟨[Zh,Qk,XdZ,Zwa,.le W17 Q3,Qj,.eq QD5 Qrg],[12,16,4,12,4,4,-1]⟩,⟨[Xe,.le QJ QaX,Qk,Wz,QRA,.le (.add WbW QH) XjJ,.eq (.mul 4 (.add WyI Q3)) Qrg],[12,12,28,4,4,4,-1]⟩,⟨[QA3,QY,VsU,.le QL1 WQ2,WaZ,We,.eq XiT Qrg],[-6,-6,2,10,12,10,1]⟩,⟨[XF4,WjS,QbV,WaY,YX,.le WQc Q3,.eq (.mul 4 (.add WrU QJ)) Wlr],[8,-4,8,4,8,4,1]⟩,⟨[XF4,QY,.eq QH (.sub XgP Q5),.le Qbv (.sub XT QH),QbV,ZdU,.eq (.mul 4 (.add WrU QH)) Wlr],[10,-6,-6,2,10,12,1]⟩]
private theorem Ug:FQ.allOk 6 Ry=true:=by decide +kernel
private abbrev Rz:List FQ.C:=[⟨[Qa,Qq7,WOQ,Qj,.le XKn WRW,ZRe,Xn,.eq Zgp Qkb],[14,2,2,2,2,6,4,1]⟩]
private theorem UQ:FQ.allOk 7 Rz=true:=by decide +kernel
private abbrev UX:List FQ.C:=[⟨[WE7,WwF,Qw,Q2r,Qo,ZdF,Wz,.eq XLd W2v,Zu5],[5,-1,2,6,14,2,1,1,2]⟩,⟨[Qa,VsB,.le QUC Q1,Qw,.le (.add (.sub QoX Qhn) Q3) (.sub V5 QJ),Qi,.eq (.mul 4 (.add Xkn QJ)) (.mul 1 QbD),.eq QJ (.sub XIs QI),Qud],[14,5,6,1,2,2,1,-1,2]⟩,⟨[Qq7,QWf,Qa,Qo,Qj,QwE,.le Q9 QnK,Xn,YZ],[2,-6,14,6,2,12,10,6,1]⟩,⟨[Qq7,Qj,Xn,QDL,Vam,QjP,Qa,VsF,YZ],[2,2,6,1,-1,2,14,5,1]⟩]
private theorem Uo:FQ.allOk 8 UX=true:=by decide +kernel
private abbrev UY:List FQ.C:=[⟨[.le WN (.mul 2 QqQ),WjS,Q2r,Qo,Qw,.le (.add (.sub Qea QhR) Q9) (.sub Vc QJ),QM,QbV,YX,.eq XLe Qrg],[10,-6,6,14,6,2,2,10,12,1]⟩,⟨[Qa,Qnf,.le (.mul 2 W16) WD,Wz,.le Xhj Q3,Y1,Zu5,VuD,QM,Y2],[14,-6,6,6,6,2,12,16,2,1]⟩,⟨[Qa,Qnf,We,QCl,WwY,QM,Y1,Zu5,.le WD WQ2,Y2],[14,-6,10,6,6,2,2,12,10,1]⟩,⟨[Qa,Qnf,.le (.add (.sub QoX QhR) QF) XMa,Qcu,Qo,.le (.sub (.add XgU QQ) QH) (.sub (.add Qnw Q5) XT),Zu5,.le Zhf WQ2,.eq (.mul 4 (.add Wb0 QI)) Qrg],[5,-3,2,7,2,3,6,1,1]⟩,⟨[.le WN WQ2,Vnb,.eq (.mul 4 Zft) Qrg,Va8,Qw,Qj,QpJ,Q6i,.eq QF (.sub Zfe Q5),QbV],[10,2,1,6,2,14,6,12,-6,10]⟩,⟨[Xe,Qk,Xfe,Qw,.eq Q3 (.sub Zfd QJ),Xo,QM,QjP,.le (.add WbW Q9) XMb,.eq (.mul 4 (.add (.sub QQ QJ) Q3)) Wlr],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[Qq7,QWf,.le WlF Zgb,WO2,Xn,Qj,QwE,Qcu,Qa,.eq WRh Wlr],[2,-6,10,6,6,2,12,10,14,1]⟩]
private theorem Ui:FQ.allOk 9 UY=true:=by decide +kernel
private abbrev UZ:List FQ.C:=[⟨[Yg,Wr,Qu,Qz,Qc,Qi,Qg,Qe,Qd,Ql,Qv],[1,-1800908220,QeH,QzT,QzA,QzT,QCQ,QCN,QDu,QC8,QC0]⟩,⟨[Yg,Wr,Qu,Qz,Qc,Qi,Qe,Qd,Ql,Qce,Qoa],[1,-1800908220,QeH,QzT,QzA,QzT,QCN,QDu,QC8,QC0,QCQ]⟩,⟨[Yg,Qu,Qc,Qz,Qi,Qg,Yd,Yf,Qhs,WM,Wf],[1,QeH,QzA,QzT,QzT,QCQ,QCN,QDu,QC8,QC0,ZWO]⟩,⟨[Yg,Qoa,Qu,Qc,Qz,Qi,Yd,Yf,Qhs,Qce,Wf],[1,QCQ,QeH,QzA,QzT,QzT,QCN,QDu,QC8,QC0,ZWO]⟩,⟨[Yg,Qi,Qc,Qu,Qz,Qg,Yd,Yf,QtA,Qce,QcY],[1,QzT,QzA,QeH,QzT,QCQ,QCN,QDu,QC8,QC0,ZWO]⟩,⟨[Yg,Qi,Qc,Qu,Qz,Qg,Yd,Yf,Qpb,Qce,QkP],[1,QzT,QzA,QeH,QzT,QCQ,QCN,QDu,QC8,QC0,450227055]⟩,⟨[Yg,QgS,WY,Qc,Qr,WK,Wbu,Qg,Yd,Zf,QpN,WM,Qfk],[1,XvI,1630455296,QzA,3461107008,QzT,QeH,QCQ,QCN,QDu,QC8,QC0,85333619]⟩,⟨[Yg,QD,Qf,QC,Q53,Qc,Qk,Qj,Qb2,Qg,Yd,Zf,QpN,WM,Qho],[3,Qs8,Qon,Zh1,8452571104,Qrm,Qon,13343936992,Zh1,Qo5,Qo4,Qo3,Qn4,Qo6,-1208184355]⟩,⟨[Yg,Qa,Qh,QgS,Qc,Qr,QD,Qe0,Qg,Yd,Zf,QpN,WM,Qfk],[1,QeH,QeH,QzT,QzA,X7a,QzT,QeH,QCQ,QCN,QDu,QC8,QC0,85333619]⟩,⟨[Yg,QgS,Wbu,Qc,Qr,WK,Qg,Yd,Zf,QpN,WM,WY,Qfk],[1,XvI,QeH,QzA,3461107008,QzT,QCQ,QCN,QDu,QC8,QC0,1630455296,85333619]⟩,⟨[Yg,Qj,Qf,QC,Q53,Qc,Qk,Qb2,QD,Qg,Yd,Zf,QpN,WM,Qho],[3,13343936992,Qon,Zh1,8452571104,Qrm,Qon,Zh1,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,-1208184355]⟩,⟨[Yg,Qa,QgS,Qc,Qe0,Qr,QD,Qg,Yd,Zf,QpN,WM,QC,Qfk],[1,XyO,QzT,QzA,QeH,4226285552,QzT,QCQ,QCN,QDu,QC8,QC0,QeH,85333619]⟩,⟨[Yg,Qh,QgS,Qc,Zu3,Qr,Qg,Yd,Zf,QpN,WM,We,Qfk],[1,QeH,QzT,QzA,QeH,X7a,QCQ,QCN,QDu,QC8,QC0,QzT,85333619]⟩,⟨[Yg,QM,Qf,QC,Qa,Qc,Qk,Qt,QY,Qg,Yd,Zf,QpN,WM,Qfk],[1,QC3,1680504400,XvI,815227648,QzA,1680504400,QzT,-4226285552,QCQ,QCN,QDu,QC8,QC0,301652807]⟩,⟨[Yg,WY,QC,QlF,Qa,Qc,Qt,QY,Qg,Yd,Zf,QpN,WM,Qfk],[1,QeH,XvI,QzT,XvI,QzA,QzT,-3361008800,QCQ,QCN,QDu,QC8,QC0,301652807]⟩,⟨[Yg,Qoa,Qf,QgS,Qr,Qc,Qk,QD,Yd,Yf,QpN,Qce,Qh,Qho],[3,Qo5,QeH,Qlp,ZXf,Qrm,QeH,Qs8,Qo4,Qo3,Qn4,Qo6,XyO,-367932155]⟩]
private theorem Uy:FQ.allOk 14 UZ=true:=by decide +kernel
private abbrev U0:List FQ.C:=[⟨[Yg,Qoa,Qh,QgS,Qc,Zu3,Qr,Yd,Yf,QpN,Qce,We,Qfk],[1,QCQ,QeH,QzT,QzA,QeH,X7a,QCN,QDu,QC8,QC0,QzT,85333619]⟩,⟨[Yg,Qoa,WY,QC,Qa,Qc,Qt,WQ,QY,Yd,Yf,QpN,Qce,Qfk],[1,QCQ,QeH,XvI,QeH,QzA,QzT,QzT,-2495732048,QCN,QDu,QC8,QC0,301652807]⟩,⟨[Yg,QC,WQ,Qc,Qa,WY,WK,Qg,Yd,Yf,QpN,W0R,Qt,QrU],[3,Zh1,Qs8,Qrm,7487196144,XyO,QeH,Qo5,Qo4,Qo3,Qn4,Qo6,100098208,904958421]⟩]
private theorem Uz:FQ.allOk 14 U0=true:=by decide +kernel
private abbrev U3:List FQ.C:=[⟨[Yg,Qh,QnF,Qc,Qk,Qf7,Qf,QD,Qg,Yd,Zf,QpN,WM,Qr,Qfk],[3,Zh1,ZXf,Qrm,QeH,Qlp,QeH,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,ZXf,2177848997]⟩,⟨[Yg,QnF,Qh,Qf,Qc,Qk,Qf7,QD,Qg,Yd,Zf,QpN,WM,Qr,Qfk],[3,ZXf,Zh1,QeH,Qrm,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,ZXf,2177848997]⟩,⟨[Yg,Qh,Qf,QnF,Qc,Qk,Qf7,QD,Qg,Yd,Zf,QpN,WM,Qr,Qfk],[3,Zh1,QeH,ZXf,Qrm,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,ZXf,2177848997]⟩,⟨[Yb,Z1,QNm,Qh,Qa,Qf,Qc,Qk,Qp,Qe,Zf,XW,Q2m,WE2,Qt,Qoa],[1,1471728620,1206611228,X2S,3284791716,341334476,QzA,341334476,4491402944,QCQ,QCN,QDu,QC8,QC0,QzT,1184875512]⟩,⟨[Yb,Qf,Qfe,Qh,Qa,Qp,Qc,Qk,QNm,Qt,Qe,Zf,XW,Q2m,Vo,Qoa],[3,QeH,367932155,QBD,QeH,QA0,Qrm,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,Q9S]⟩,⟨[Yb,Qf,Wf,Qp,Qa,Qc,Qk,Qh,QNm,Qt,Qe,Zf,Ql,Qjp,Vo,Qoa],[3,QeH,-102815141,QA0,QeH,Qrm,QeH,QBD,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,Q9S]⟩,⟨[Yb,Qf,Wf,Qp,Qa,Qv6,Qh,Qk,Ye,Qt,Qe,Zf,XW,Qjp,Vo,Yq],[3,QeH,-102815141,QA0,QA0,Qlp,QBD,QeH,Qrm,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,1880128598]⟩,⟨[Yb,Qf,QNm,Qh,Qa,Qc,Qk,Qoa,Qp,Qt,Qe,Qd,XW,QCw,Vo,QpM],[3,QeH,Qlp,QBD,QeH,Qrm,QeH,Q9S,QA0,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,367932155]⟩,⟨[Yb,Ye,Qf,Qr,QPe,Qk,XY,VmB,Qe,Qd,XW,QCw,Vo,We,QpM],[1,QzA,280127856,3946157696,ZAy,693964976,X2S,1559241728,QCQ,QCN,QDu,QC8,QC0,QzT,191616905]⟩,⟨[Yb,Qh,Ye,Qq,Qa,Qf,QPe,Qk,Q2B,Qt,Qe,Qd,XW,QCw,Vo,QpM],[3,3737243408,Qrm,QA0,QA0,QeH,X0r,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,367932155]⟩,⟨[Yb,ZJ,XY,Qq,Qh,Qv6,Qk,Ye,Qa,Qt,Qe,Zf,XW,QCw,Vo,QkP],[1,1674927448,XV4,5035936248,5244572218,ZAy,XV4,QzA,6710863696,QzT,QCQ,QCN,QDu,QC8,QC0,435998818]⟩,⟨[Yb,ZJ,XY,Qq,Qh,Qv6,Qk,Ye,Qt,Qa,Qe,Zf,XW,WM,Vo,QNj],[1,1674927448,XV4,5035936248,5244572218,ZAy,XV4,QzA,QzT,6710863696,QCQ,QCN,QDu,QC8,QC0,347626480]⟩,⟨[Yb,ZJ,XY,Qq,Qh,Qv6,Qk,Qt,Ye,Qa,Qe,Zf,XW,Qjp,Vo,QbC],[1,1674927448,XV4,5035936248,5244572218,ZAy,XV4,QzT,QzA,6710863696,QCQ,QCN,QDu,QC8,QC0,347626480]⟩,⟨[Yb,Qq,XQ,Q6,Qr,QPe,WK,Xq,Qe,Quf,Ye,Qbk,Qk3,Qw,Yl],[1,227008094,347411914,640845214,6495009506,ZAy,411260564,227008094,QCQ,QDu,QzA,QCN,QC8,344835358,QC0]⟩,⟨[Yb,VZ,Qq,Qa,QPe,Qk,Qf,Qt,Qe,Quf,Ye,Qbk,Qk3,Qy,Qh,Yl],[3,Qlp,QA0,QA0,X0r,QeH,QeH,Qs8,Qo5,Qo3,Qrm,Qo4,Qn4,QPY,3737243408,Qo6]⟩,⟨[Yb,XM,Vmy,Ye,QPe,Qp,QRA,QD,QBf,Qe,Zf,XW,Qce,Qcb,Qg6],[1,9217749648,QeH,QzA,ZAy,X7a,451439632,QzT,X2S,QCQ,QCN,QDu,QC8,QC0,173705957]⟩]
private theorem Uq:FQ.allOk 15 U3=true:=by decide +kernel
private abbrev U4:List FQ.C:=[⟨[Yb,Qq,Qj,WxD,Qk,QPe,Qf,Ye,Qan,QD,Qe,Zf,Ql,Qdz,Xf,Qbg],[1,1925025472,1097351232,1925025472,1473585840,ZAy,1473585840,QzA,2338862592,QzT,QCQ,QCN,QDu,QC8,QC0,-194690503]⟩,⟨[Yb,Qbg,Qf,Qo8,QPe,Qk,Qr,Ye,Qan,QD,Qe,Zf,Ql,Qdz,Xf],[3,-102815141,QeH,3850050944,X0r,QeH,ZXf,Qrm,QBD,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6]⟩,⟨[Yb,QcV,Qf,Qa,Qp,QPe,Qk,Qq,Ye,Qt,Qe,Zf,Ql,Qdz,Xf,Qbg],[3,Qlp,QeH,QA0,3737243408,X0r,QeH,3850050944,Qrm,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,-102815141]⟩,⟨[Yb,Qa,Qh,Qq,QPe,Ye,QA,Qt,Qe,Zf,XW,Qov,Vo,QpO,QbC],[3,3925990928,3537046992,3925990928,XAK,Qrm,3411057904,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,815227648,1350681165]⟩,⟨[Yb,Qgn,Qh,Qa,Qq,QPe,Ye,QA,Qt,Qe,Zf,XW,Qjp,Vo,QpO],[3,1350681165,3537046992,3925990928,3925990928,XAK,Qrm,3411057904,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,815227648]⟩]
private theorem UB:FQ.allOk 15 U4=true:=by decide +kernel
private abbrev U8:List FQ.C:=[⟨[Yg,Qf,Qj1,QgS,Qr,Qc,Qk,Qa,QD,Qlc,Qg,Yd,Zf,QpN,WM,QqM,Qho],[5,QeH,XyO,16805044000,23627159808,QTP,QeH,XyO,4326383760,XyO,QO0,QOU,QQL,QNV,QNK,XyO,-2692996965]⟩,⟨[Yb,V9,YA,Qh,Qf,Qc,Qk,Qp,QV,Qi,Qe,Zf,XW,Q2m,WE2,Qoa],[5,235373459,Qlp,QQp,Qon,QTP,Qon,Qlp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm]⟩,⟨[Yb,Qf,V9,Qh,Qp,Qc,Qk,QV,YA,Qi,Qe,Zf,XW,Q2m,Vo,Qoa],[5,Qon,235373459,QQp,Qlp,QTP,Qon,Qlp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm]⟩,⟨[Yb,Qf,Wf,Qh,Qp,Qc,Qk,QV,YA,Qi,Qe,Zf,Ql,Qjp,Vo,Qoa],[5,Qon,677235149,QQp,Qlp,QTP,Qon,Qlp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm]⟩,⟨[Yb,YA,Qq,Ye,QpM,Qf,Qk,Qr,Qip,XY,QV,Qe,Qd,XW,QCw,Vo,QR],[2,ZAy,ZAy,315738084,138851897,1444833114,1876693778,4289931018,1466291478,431860664,576851168,269406948,210063050,137563430,58914892,44901158,493626734]⟩,⟨[Yb,Y4,Qf,QV,QpE,Qp,Qk,Qh,YA,Qi,Qe,Qd,XW,QCw,Vo,QcY],[5,-4830735098,Qon,Qlp,-789345210,Qlp,Qon,QQp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,235373459]⟩,⟨[Yb,YA,QH7,Qp,QcY,Qf,Qk,QV,Qh,Qi,Qe,Qd,XW,QCw,Vo,Zup],[5,Qlp,263115070,Qlp,235373459,Qon,Qon,Qlp,QQp,QP3,QO0,QOU,QQL,QNV,QNK,-4567620028]⟩,⟨[Yb,QV,QcY,Qh,Qg2,YA,Qk,Qf,Qp,Qi,Qe,Qd,XW,QCw,Vo,Y5],[5,Qlp,235373459,QQp,QTP,Qlp,Qon,Qon,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qnu,Wb,QGr,Xf,QsU,Qoa],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,2230686577,Qo3,Qn4,Qo6,Qo4,Q9S]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qoa,Qof,QGr,Qcb,QCx,QcB],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,2339436007,Qn4,Qo6,Qo3,Qo4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qoa,QGr,QcB,Qnu,Yh,QJA],[3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,Qn4,Qo4,QC3,QC3,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,QGr,Qbk,Qnu,Yh,Yl],[3,QeH,QPY,QA0,QeH,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qn4,Qo4,QC3,QC3,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qe2,Ql,Qoa,Xf,Qnu,QcB],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qn4,Qo3,Q9S,Qo6,QC3,Qo4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qe2,Qof,Qoa,Qcb,QCx,QcB],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qn4,2339436007,Q9S,Qo6,Qo3,Qo4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qe2,Qoa,QcB,Qof,Yh,QJA],[3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Qn4,Q9S,Qo4,QC3,QC3,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qt,Qe,Quf,Qe2,Qoa,Qbk,Qof,Yh,Yl],[3,QeH,QPY,QA0,QeH,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Qn4,Q9S,Qo4,QC3,QC3,Qo6]⟩]
private theorem UC:FQ.allOk 16 U8=true:=by decide +kernel
private abbrev U9:List FQ.C:=[⟨[Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qoa,Yh,QcB,Xf,Qnu,Qk3],[3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,QC3,Qo4,Qo6,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qoa,Yh,QcB,Qcb,Qof,Qk3],[3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,QC3,Qo4,Qo6,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Qog,Qc,Qk,Qh,Qt,Qe,Qoa,Yh,QJA,QCx,QsU,Qk3],[3,QeH,QPY,QA0,QeH,2024341432,Qrm,QeH,QBD,Qs8,Qo5,Q9S,QC3,Qo6,Qo3,Qo4,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,Qbk,Qk3,Qog,Yh,Yl],[3,QeH,QPY,QA0,QeH,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qo4,Qn4,QC3,QC3,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,Qbk,Xf,Qnu,Qk3],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qo4,Qo6,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,Qbk,Qcb,Qof,Qk3],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qo4,Qo6,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Quf,QJA,Qbk,Qoa,Qog,Qk3],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Qo6,Qo4,Q9S,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Yh,QPe,Qk,Qa,Qh,Qt,Qe,Quf,Ye,Qbk,Qk3,YK,Yl],[3,QeH,QPY,QA0,QC3,X0r,QeH,QeH,QBD,Qs8,Qo5,Qo3,Qrm,Qo4,Qn4,QC3,Qo6]⟩,⟨[Yb,Qf,Qp,Qy,QPe,Qk,Qa,Qh,Qt,Qe,Quf,Ye,Qbk,Qk3,YK,Yh,Yl],[3,QeH,QA0,QPY,X0r,QeH,QeH,QBD,Qs8,Qo5,Qo3,Qrm,Qo4,Qn4,QC3,QC3,Qo6]⟩,⟨[Yb,Qp,XM,QD,Ye,QRA,QPe,QBf,Ym,Qe,Zf,XW,Qce,Qcb,Zo,Qg6],[1,X7a,9217749648,QzT,QzA,5442903728,6061941998,X2S,QeH,QCQ,QCN,QDu,QC8,QC0,QeH,ZWO]⟩,⟨[Yb,Qa,Qc,QV,QLA,ZB,Qk,Qr,We2,Qg6,Ym,Qe,Zf,XW,Qce,Qcb,Qh],[1,1192740496,QzA,XZj,37322304,325747888,651495776,5130600464,2132661856,245812353,-614173472,QCQ,QCN,QDu,QC8,QC0,125411536]⟩,⟨[Yb,Qxv,Qo,Ym,Qq,Qg6,QPe,Qk,Qr,QV,Qe,Zf,XW,Qce,Qcb,Qf,Ye],[1,1216478128,514215424,-288425584,XZj,13799217,493626734,928052544,2432956256,XZj,QCQ,QCN,QDu,QC8,QC0,928052544,QzA]⟩,⟨[Yb,QY,Qq,Ym,Qa,Qxv,QPe,Qg6,Qt,Qe,Zf,XW,Qce,Qcb,X4,Ye],[1,X2S,5442903728,QeH,7938635776,Qon,6061941998,ZWO,QzT,QCQ,QCN,QDu,QC8,QC0,QeH,QzA]⟩,⟨[Yb,QV,Ym,Qk,Qf,Qp,Qc,Qh,QJA,Qi,Qe,Qd,Wb,QaL,Qoa,QlV],[5,Qlp,-5091562304,Qon,Qon,Qlp,QTP,QQp,QNK,QP3,QO0,QOU,QQL,QNV,QYm,677235149]⟩,⟨[Yb,Qc,QV,QA,Qj,Qp,YD,QR,Qhu,Qh,Qe,Qd,XW,WM,Vo,Va],[1,QzA,XZj,QeH,4470596384,921260208,307086736,632834624,3472975712,3579726096,QCQ,QCN,QDu,QC8,QC0,ZWO]⟩,⟨[Yb,Qan,QV,Qr,Qq,Ym,QPe,YD,Qa,Ye,Qe,Qd,XW,WM,Vo,Va],[1,XZj,XZj,5630951008,802641008,QeH,2349731822,928052544,514215424,QzA,QCQ,QCN,QDu,QC8,QC0,ZWO]⟩]
private theorem UD:FQ.allOk 16 U9=true:=by decide +kernel
private abbrev Ra:List FQ.C:=[⟨[Yb,QV,Qp,Qf0,Qhu,YD,Qc,Qoa,Qh,Qi,Qe,Qd,XW,WM,Vo,Va],[3,17570222544,Qs8,7487196144,25057418688,XvI,Qrm,9758994368,30425117392,50114837376,Qo5,Qo4,Qo3,Qn4,Qo6,XNg]⟩,⟨[Yb,QY,Qa,Ym,QPe,Qh,Ye,QA,Qt,Qe,Qd,XW,WM,Vo,X4,Va],[3,-5856740848,1630455296,1630455296,XAK,QBD,Qrm,Qon,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,1630455296,XNg]⟩,⟨[Yb,QV,Ym,Qp,QpE,QA,Qk,Qh,Qf,Qi,Qe,Zf,XW,QaL,Z7,Y4],[3,XVA,-1971361144,XVA,-473607126,1354470298,XYJ,QBD,XYJ,3318253176,Qo5,Qo4,Qo3,Qn4,Qo6,-731288582]⟩,⟨[Yb,QV,QH7,Qp,QA,Ym,Qk,Qh,Qf,Qi,Qe,Zf,XW,QaL,Z7,Zup],[3,XVA,QzA,XVA,1354470298,-1971361144,XYJ,QBD,XYJ,3318253176,Qo5,Qo4,Qo3,Qn4,Qo6,-573419540]⟩,⟨[Yb,QV,Ym,Qp,QA,Qg2,Qk,Qh,Qf,Qi,Qe,Zf,XW,QaL,Z7,Y5],[3,XVA,-1971361144,XVA,1354470298,Qrm,XYJ,QBD,XYJ,3318253176,Qo5,Qo4,Qo3,Qn4,Qo6,257681456]⟩]
private theorem UE:FQ.allOk 16 Ra=true:=by decide +kernel
private abbrev Rk:List FQ.C:=[⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,QjC,Wb,QGr,Xf,QR2,Qoa],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,747732951,QQL,QNV,QNK,QOU,QYm]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Qkk,QGr,Qcb,Q6D,QcB],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,928982001,QNV,QNK,QQL,QOU]⟩,⟨[Yb,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qi,Qe,Qoa,YU,QGr,QCx,QsU,QJA],[5,Wdl,Qlp,Qon,403824376,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QNV,QQL,QOU,QNK]⟩,⟨[Yb,Qf,Qy,Qp,X3,Qc,Qk,QV,Qh,Qi,Qe,Qoa,Yj,QGr,QcB,QjC,QJA],[5,Qon,Wdl,Qlp,QQL,QTP,Qon,Qlp,QQp,QP3,QO0,QYm,QJ6,QNV,QOU,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,Ww,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qoa,QGr,Q6D,QR2,Yl],[3,979245356,Z29,Z56,1615297504,521439720,Qrm,Z56,QBD,Z29,3661446384,Qo5,486476928,Qn4,Qo3,Qo4,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Quf,Qoa,QGr,Qbk,QjC,Yl],[5,Qon,Wdl,Qlp,QJ6,QTP,Qon,Qlp,QQp,QP3,QO0,QQL,QYm,QNV,QOU,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qe2,Ql,Qoa,Xf,QjC,QcB],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QNV,QQL,QYm,QNK,QJ6,QOU]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qe2,Qkk,Qoa,Qcb,Q6D,QcB],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QNV,928982001,QYm,QNK,QQL,QOU]⟩,⟨[Yb,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qi,Qe,Qe2,YU,Qoa,QCx,QsU,QJA],[5,Wdl,Qlp,Qon,403824376,QTP,Qon,QQp,Qlp,QP3,QO0,QNV,QJ6,QYm,QQL,QOU,QNK]⟩,⟨[Yb,Qf,Qy,Qp,X3,Qc,Qk,QV,Qh,Qi,Qe,Qe2,Yj,Qoa,QcB,Qkk,QJA],[5,Qon,Wdl,Qlp,QQL,QTP,Qon,Qlp,QQp,QP3,QO0,QNV,QJ6,QYm,QOU,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,Ww,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qe2,Qoa,Q6D,QR2,Yl],[3,979245356,Z29,Z56,1615297504,521439720,Qrm,Z56,QBD,Z29,3661446384,Qo5,Qn4,486476928,Qo3,Qo4,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Quf,Qe2,Qoa,Qbk,Qkk,Yl],[5,Qon,Wdl,Qlp,QJ6,QTP,Qon,Qlp,QQp,QP3,QO0,QQL,QNV,QYm,QOU,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,X3,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Yj,QcB,Xf,QjC,Qk3],[5,Wdl,Qlp,Qon,QQL,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QOU,QNK,QJ6,QNV]⟩,⟨[Yb,Qy,Qp,Qf,X3,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Yj,QcB,Qcb,Qkk,Qk3],[5,Wdl,Qlp,Qon,QQL,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QOU,QNK,QJ6,QNV]⟩,⟨[Yb,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qi,Qe,Qoa,YU,QJA,QCx,QsU,Qk3],[5,Wdl,Qlp,Qon,403824376,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QNK,QQL,QOU,QNV]⟩,⟨[Yb,Qy,Qp,Qf,Ww,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Q6D,Qk3,QR2,Yl],[3,979245356,Z29,Z56,1615297504,521439720,Qrm,Z56,QBD,Z29,3661446384,Qo5,486476928,Qo3,Qn4,Qo4,Qo6]⟩]
private theorem Uv:FQ.allOk 17 Rk=true:=by decide +kernel
private abbrev Rl:List FQ.C:=[⟨[Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Quf,Qoa,Qbk,Qk3,Qoz,Yl],[5,Qon,Wdl,Qlp,QJ6,QTP,Qon,Qlp,QQp,QP3,QO0,QQL,QYm,QOU,QNV,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Quf,Qoa,Qbk,Xf,QjC,Qk3],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QQL,QYm,QOU,QNK,QJ6,QNV]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Quf,Qoa,Qbk,Qcb,Qkk,Qk3],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QQL,QYm,QOU,QNK,QJ6,QNV]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Quf,QJA,Qbk,Qoa,Qoz,Qk3],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QQL,QNK,QOU,QYm,QJ6,QNV]⟩,⟨[Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Ww,Qoa,Q6D,Qk3,QR2,Yl],[3,Z56,979245356,Z29,521439720,Qrm,Z56,Z29,QBD,3661446384,Qo5,1615297504,486476928,Qo3,Qn4,Qo4,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qh,Qk,QpE,Qt,Qe,Yu,Yv,QCx,YK,QsU,YB,Yq],[3,QeH,QPY,QA0,QeH,2280664138,QBD,QeH,-473607126,Qs8,Qo5,Qn4,Qo6,Qo3,1624520944,Qo4,265117014,Qrm]⟩,⟨[Yb,Xq,YE,Qr,Yv,XQ,Qk,Q6,WK,Qe,YF,QpE,Qf,QCx,Yu,YB,Qq,Yq],[1,227008094,QCN,6249032878,QC0,338757920,17307988,817589890,411260564,QCQ,113682873,-157869042,17307988,QDu,QC8,Qn4,403752770,QzA]⟩,⟨[Yb,Qf,YE,Qp,Yv,Qy,Qk,Qa,Qh,Qt,Qe,YF,QpE,Y6,QCx,Yu,YB,Yq],[3,QeH,Qo4,QA0,Qo6,QPY,QeH,QeH,QBD,Qs8,Qo5,341048619,-473607126,2280664138,Qo3,Qn4,QC3,Qrm]⟩,⟨[Yb,YE,VZ,Qq,Qa,YF,Qy,Qk,Qf,Qt,Qe,Y7,QpE,YV,Q6D,YL,Qh,Yq],[3,Qo4,Qlp,QA0,QA0,265117014,QPY,QeH,QeH,Qs8,Qo5,341048619,-473607126,Qo6,Qo3,Qn4,3737243408,Qrm]⟩,⟨[Yb,Qf,QH7,Qp,Qa,Yh,Qy,Qk,Qh,Qt,Qe,Yu,Yv,QCx,YK,QsU,YB,Zup],[3,QeH,QzA,QA0,QeH,2280664138,QPY,QeH,QBD,Qs8,Qo5,Qn4,Qo6,Qo3,1624520944,Qo4,265117014,-315738084]⟩,⟨[Yb,Xq,YE,Qr,QH7,Yv,Qk,Q6,WK,Qe,YF,XQ,Qf,QCx,Yu,YB,Qq,Zup],[1,227008094,QCN,6249032878,52623014,QC0,17307988,817589890,411260564,QCQ,113682873,338757920,17307988,QDu,QC8,Qn4,403752770,-105246028]⟩,⟨[Yb,Qf,YE,Qp,QH7,Yv,Qk,Qa,Qh,Qt,Qe,YF,Qy,Y6,QCx,Yu,YB,Zup],[3,QeH,Qo4,QA0,QzA,Qo6,QeH,QeH,QBD,Qs8,Qo5,341048619,QPY,2280664138,Qo3,Qn4,QC3,-315738084]⟩,⟨[Yb,YE,VZ,Qq,Qa,YF,YV,Qk,Qf,Qt,Qe,Y7,Qy,QH7,Q6D,YL,Qh,Zup],[3,Qo4,Qlp,QA0,QA0,265117014,Qo6,QeH,QeH,Qs8,Qo5,341048619,QPY,QzA,Qo3,Qn4,3737243408,-315738084]⟩,⟨[Yb,Qf,Qy,Qp,Qg2,Yh,Qk,Qh,Qt,Qe,Yu,Yv,QCx,Ww,QsU,YB,Q6],[3,QeH,QPY,1842520416,Qrm,656143194,QeH,864856440,Qs8,Qo5,Qn4,Qo6,Qo3,2872386968,Qo4,265117014,376654920]⟩,⟨[Yb,Ye,QkO,.eq Q9 (.sub (.add XL Wk) QW),QPe,Qq,Qo,QL,Qr,.le (.sub Q0 XT) QJX,Qe,Qd,XW,WM,Vo,.ge Zya ZwU,Va],[3,Qrm,648957564,7487196144,XAK,ZBL,388943936,ZBL,17570222544,648957564,Qo5,Qo4,Qo3,Qn4,Qo6,2928370424,XNg]⟩,⟨[Yb,Ym,Qo,Qr,Qan,QPe,Ye,Qa,QwN,YM,Qe,Qd,XW,WM,Vo,Qf0,Va],[1,1247866024,451439632,X7a,2113142776,3566209950,QzA,QeH,432638376,432638376,QCQ,QCN,QDu,QC8,QC0,1247866024,ZWO]⟩]
private theorem UJ:FQ.allOk 17 Rl=true:=by decide +kernel
private abbrev Rm:List FQ.C:=[⟨[Yb,Ym,Ye,QR,QPe,Qh,Zt,YD,QwN,YM,Qe,Qd,XW,WM,Vo,Qr,Va],[3,7487196144,Qrm,ZBL,XAK,260013628,648957564,2928370424,ZBL,ZBL,Qo5,Qo4,Qo3,Qn4,Qo6,20815010364,XNg]⟩,⟨[Yb,Qa,QeS,Ym,Qq,QPe,YD,Ye,Qr,QwN,YM,Qe,Qd,XW,WM,Vo,Va],[3,388943936,Qs8,Zh1,5580604448,XAK,4226285552,Qrm,14585448352,ZBL,ZBL,Qo5,Qo4,Qo3,Qn4,Qo6,XNg]⟩,⟨[Yb,Qa,Ye,Qr,Ym,QPe,Qq,QeS,YD,QwN,YM,Qe,Qd,XW,WM,Vo,Va],[3,388943936,Qrm,14585448352,Zh1,XAK,5580604448,Qs8,4226285552,ZBL,ZBL,Qo5,Qo4,Qo3,Qn4,Qo6,XNg]⟩]
private theorem Uw:FQ.allOk 17 Rm=true:=by decide +kernel
private abbrev Rs:List FQ.C:=[⟨[Yb,Qy,Qp,Qf,Yj,QV,Qk,Qh,Ye,Qi,Qe,Q2p,Wb,Q6D,YV,QR2,.le (.mul 4 (.sub (.sub (.add Q0 XL) Q9) QW)) WI,Yq],[5,Wdl,Qlp,Qon,831028886,Qlp,Qon,QQp,QTP,QP3,QO0,QNV,262543104,81365471,QNK,QOU,441861690,4830735098]⟩,⟨[Yb,Ye,Qy,Qp,Yh,Y8,Qf,Qk,Qa,Qh,Qi,Qe,YL,Ww,Yw,YN,.le (.add QSi Qcd) QT,QL,Yq],[1,QzA,446151540,1228346944,Qn4,218714398,1123529880,1123529880,176744676,X2S,1759296024,QCQ,QC8,62346772,QCN,QDu,QC0,874857592,1032726634]⟩,⟨[Yb,Ye,Qy,Qp,Yh,Y8,Qf,Qk,Qa,Qh,Qi,Qe,QCx,Yv,Yw,Q2p,YN,QL,Yq],[7,1105083294,3372447868,8598428608,525086208,1624520944,7989402704,7989402704,1050172416,2896859840,13437314064,942924318,210778102,157154053,735220675,206202122,270693903,Q9S,7603167070]⟩]
private theorem UO:FQ.allOk 18 Rs=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDyk:MixRules62 .aux 32 ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ 22450579:=by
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
  ·rcases (ujz.zero0 mix V (by decide)) with ⟨I,O,Q,l⟩|⟨I,O,Q,l,c9⟩;exact jnp14 Uy 0 V erz ezr e8 un f0 a1 a6 b9 l;exact jnp14 Uy 1 V erz ezr e8 un a1 a6 b9 c9 l
  ·rcases (ujz.zero1 mix V (by decide)) with ⟨I,O⟩|⟨I,O,Q⟩;exact jnp14 Uy 2 erz e8 ezr un f0 e9 g2 a1 O V;exact jnp14 Uy 3 O erz e8 ezr un e9 g2 a1 Q V
  ·rcases (ujz.zero2 mix V (by decide)) with ⟨I,O⟩
   ·exact jnp14 Uy 4 un e8 erz ezr f0 e9 g2 a1 O V
  ·rcases (ujz.zero3 mix V (by decide)) with ⟨I,O⟩
   ·exact jnp14 Uy 5 un e8 erz ezr f0 e9 g2 a1 O V
  ·rcases (ujz.zero4 mix V (by decide)) with ⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·obtain F|F:=h.byR74 3;exact jnt6 Ug 0 F h.q.hv.1 kwz ez V;rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;rcases h.ucJ with ⟨j,b4⟩|⟨j,b4⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩;obtain a2|a2:=h.byT74 0;exact jnt2 Uk 0 a2 J j;obtain a3|a3:=step53 k 0;obtain a8|a8:=step53 r 8;exact jnp14 Uy 6 F kz e8 D uk a8 f0 e9 O a1 Q V;exact jnp14 Uy 7 J h.so ez a8 e8 h.b0 h.q.hv.1 a3 f0 e9 O a1 Q I;exact jnp14 Uy 8 g3 g1 F e8 D J a3 f0 e9 O a1 Q V;obtain a2|a2:=ubS (ubj a) (by decide) 0;exact jnp16 UC 0 h.so ay F D e8 h.b0 g3 J b4 f0 e9 O a1 Q a2 I;obtain a3|a3:=step53 k 0;obtain a8|a8:=step53 r 8;exact jnp14 Uy 9 F a8 e8 D uk f0 e9 O a1 Q kz V;exact jnp14 Uy 10 h.q.hv.1 h.so ez a8 e8 h.b0 a3 J f0 e9 O a1 Q I;exact jnp14 Uy 11 g3 F e8 a3 D J f0 e9 O a1 Q ez V;exact jnp15 Uq 0 g1 b4 e8 h.b0 c2 h.so J f0 e9 O a1 Q D V;exact jnp15 Uq 1 b4 g1 h.so e8 h.b0 c2 J f0 e9 O a1 Q D V;exact jnp15 Uq 0 g1 b4 e8 h.b0 c2 h.so J f0 e9 O a1 Q D V;exact jnp15 Uq 2 g1 h.so b4 e8 h.b0 c2 J f0 e9 O a1 Q D V;exact jnp15 Uq 2 g1 h.so b4 e8 h.b0 c2 J f0 e9 O a1 Q D V;exact jnp14 Uy 12 g1 F e8 b8 D f0 e9 O a1 Q um V
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     rcases h.neg hz with F|⟨F,a4⟩;exact jnp14 Uy 13 F h.so ez g3 e8 h.b0 uv D f0 e9 O a1 Q V;exact jnp14 Uy 14 kz ez a4 g3 e8 uv D f0 e9 O a1 Q V
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·obtain F|F:=h.byR74 3;exact jnt6 Ug 1 h.q.hv.1 kwz ez F V;rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;exact jnp14 Uy 15 O h.so F D e8 h.b0 J e9 g2 a1 Q g1 I;exact jnp14 Uz 0 O g1 F e8 b8 D e9 g2 a1 Q um V
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     exact jnp14 Uz 1 O kz ez g3 e8 uv kwz D e9 g2 a1 Q V
   ·exact jnp14 Uz 2 ez kwz e8 g3 kz uk f0 e9 g2 a1 O uv I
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
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,a1⟩|⟨V,a1⟩|⟨V,a1,a6⟩|⟨V,a1,a6⟩|⟨V,a1⟩;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;rcases hf with D|D;exact jnp15 Uq 3 h.q.hK D f0 g3 g0 g4 e8 g1 e9 g2 f4 a1 O uv hg;exact jnp16 UC 1 V D f0 g0 g4 e8 g1 av un e9 g2 f4 a1 O hg;rcases hf with D|D;exact jnp15 Uq 4 g0 I f0 g3 g1 g4 e8 D uv e9 g2 f4 a1 Q hg;exact jnp16 UC 2 g0 V f0 g1 g4 e8 av D un e9 g2 f4 a1 Q hg;exact jnt3 Uh 0 V I;exact jnt3 Uh 1 V I;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 2 V I;rcases h.far1 hg more V with D|D;rcases hf with F|F;exact jnp15 Uq 5 g0 V g1 g3 g4 e8 f0 F uv e9 g2 D a1 Q hg;exact jnp16 UC 3 g0 V f0 g1 g4 e8 av F un e9 g2 D a1 Q hg;exact jnp15 Uq 6 g0 V g1 g3 gr f0 e8 cm uv e9 g2 f4 a1 Q D;exact jnt3 UT 0 V I;exact jnt3 UT 1 V I;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 3 I V;exact jnt3 Uh 4 O V;rcases hf with D|D;exact jnp15 Uq 7 g0 D f0 g3 g4 e8 hg g1 uv e9 O f4 a6 Q V;obtain F|F:=step53 r 33;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;exact jnp16 UC 4 D ie cm V g0 e8 J her ef av e9 O f4 a6 Q h.q.ha;exact jnt5 Ut 0 b1 D a5 I hg F;rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩;rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩;exact jnp15 Uq 8 cm g0 j J e8 ef F e9 O f4 a6 Q um V;obtain a2|a2:=h.byR74 16;exact jnt2 Uk 1 a2 f0 F;exact jnp15 Uq 9 f0 cm ie g3 g0 J e8 a2 uv e9 O f4 a6 Q V;exact jnp16 UC 5 J g0 av a5 g1 e8 f0 D un e9 O f4 a6 Q I;exact jnp16 UC 6 D a5 g1 I g0 e8 av f0 un e9 O f4 a6 Q J;exact jnp16 UC 7 av I f0 a5 D e8 g0 g1 un e9 O f4 a6 Q J;exact jnp15 Uq 10 hw ef ie f0 gr e8 cm g3 uv e9 g2 f4 a6 O I;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 5 I V;exact jnt3 Uh 6 O V;exact jnt3 Uh 7 I V;exact jnp15 Uq 11 hw ef ie f0 gr e8 cm uv g3 e9 g2 f4 a6 O V;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 8 I V;exact jnt3 Uh 9 O V;exact jnt3 Uh 10 I V;exact jnp15 Uq 12 hw ef ie f0 gr e8 uv cm g3 e9 g2 f4 a1 O V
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
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain B|B:=h.step hg
  ·specialize eqn2 B
   simp only[ubq,auxSpec] at eqn2
   specialize eqn B
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;obtain D|D:=nu2;exact jnp17 Uv 0 hk g0 f0 D g1 f4 e8 av un e9 I hX S O lmu2 hg;exact jnp16 UC 8 f0 hk g0 g2 D g1 f4 e8 uv e9 I hX S O lmu2 hg;obtain D|D:=nu2;exact jnp17 Uv 1 hk g0 f0 D g1 f4 e8 av un e9 hg I S l xmu2 O;exact jnp16 UC 9 f0 hk g0 g2 D g1 f4 e8 uv e9 hg I S l xmu2 O;obtain D|D:=nu2;exact jnp17 Uv 2 hk g0 f0 I g1 f4 e8 av un e9 hg D S xmu2 lmu2 l;rcases nu with F|F;exact jnp17 Uv 3 f0 hk g0 Q g1 f4 av e8 un e9 hg F S O K l;exact jnp16 UC 10 f0 hk g0 g2 Q g1 f4 e8 uv e9 hg S O K F l;obtain D|D:=nu2;exact jnp17 Uv 4 hk g0 f0 rv D g1 f4 e8 av un e9 hg S xmu2 lmu2 Q;rcases nu with F|F;exact jnp17 Uv 5 f0 hk g0 F g1 f4 av e8 un e9 O hg S I K Q;exact jnp16 UC 11 f0 hk g0 g2 g1 f4 e8 uv e9 O hg S I K F Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;obtain D|D:=nu2;exact jnp17 Uv 6 hk g0 f0 D g1 f4 e8 av un e9 o a0 hg O I S;exact jnp16 UC 12 f0 hk g0 g2 D g1 f4 e8 uv e9 o a0 hg O I S;obtain D|D:=nu2;exact jnp17 Uv 7 hk g0 f0 D g1 f4 e8 av un e9 o I hg l xmu2 S;exact jnp16 UC 13 f0 hk g0 g2 D g1 f4 e8 uv e9 o I hg l xmu2 S;obtain D|D:=nu2;exact jnp17 Uv 8 hk g0 f0 I g1 f4 e8 av un e9 o D hg xmu2 lmu2 l;rcases nu with F|F;exact jnp17 Uv 9 f0 hk g0 Q g1 f4 av e8 un e9 o F hg S K l;exact jnp16 UC 14 f0 hk g0 g2 Q g1 f4 e8 uv e9 o hg S K F l;obtain D|D:=nu2;exact jnp17 Uv 10 hk g0 f0 rv D g1 f4 e8 av un e9 o hg xmu2 lmu2 Q;rcases nu with F|F;exact jnp17 Uv 11 f0 hk g0 F g1 f4 av e8 un e9 O o hg I K Q;exact jnp16 UC 15 f0 hk g0 g2 g1 f4 e8 uv e9 O o hg I K F Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;obtain D|D:=nu2;exact jnp17 Uv 12 hk g0 f0 a0 g1 f4 e8 av un e9 hg D S O I o;exact jnp16 UD 0 f0 hk g0 g2 a0 g1 f4 e8 uv e9 hg D S O I o;obtain D|D:=nu2;exact jnp17 Uv 13 hk g0 f0 a0 g1 f4 e8 av un e9 hg D S l I o;exact jnp16 UD 1 f0 hk g0 g2 a0 g1 f4 e8 uv e9 hg D S l I o;obtain D|D:=nu2;exact jnp17 Uv 14 hk g0 f0 I g1 f4 e8 av un e9 hg D l xmu2 lmu2 o;exact jnp16 UD 2 f0 hk g0 g2 I g1 f4 e8 uv e9 hg D l xmu2 lmu2 o;obtain D|D:=nu2;exact jnp17 Uv 15 hk g0 f0 rv D g1 f4 e8 av un e9 hg xmu2 o lmu2 Q;rcases nu with F|F;exact jnp17 UJ 0 f0 hk g0 F g1 f4 av e8 un e9 O hg I o K Q;exact jnp16 UD 3 f0 hk g0 g2 g1 f4 e8 uv e9 O hg I o K F Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·obtain D|D:=nu2;exact jnp17 UJ 1 hk g0 f0 D g1 f4 e8 av un e9 S hg K O I a0;exact jnp16 UD 4 f0 hk g0 g2 D g1 f4 e8 uv e9 S hg K O I a0
    ·obtain D|D:=nu2;exact jnp17 UJ 2 hk g0 f0 D g1 f4 e8 av un e9 S hg K l I a0;exact jnp16 UD 5 f0 hk g0 g2 D g1 f4 e8 uv e9 S hg K l I a0
    ·obtain D|D:=nu2;exact jnp17 UJ 3 hk g0 f0 D g1 f4 e8 av un e9 S l K hg I a0;exact jnp16 UD 6 f0 hk g0 g2 D g1 f4 e8 uv e9 S l K hg I a0
    ·obtain D|D:=nu2
     ·exact jnp17 Uv 15 hk g0 f0 rv D g1 f4 e8 av un e9 hg xmu2 a0 lmu2 Q
     ·rcases nu with F|F
      ·exact jnp17 UJ 4 f0 hk g0 F g1 f4 av e8 un e9 rv hg xmu a0 lmu Q
      ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
       ·exact jnp15 Uq 13 ie h.q.hs re J B uk ur e9 S cm K a0 h.q.hr Q
       ·have vr:=hv J
        rcases uca nuq2 with j|⟨j,b4⟩;exact jnp16 UD 7 f0 hk g0 D B f4 g2 e8 uv e9 S cm K a0 j Q;rcases uca nuq with a2|⟨a2,c0⟩;exact jnp16 UD 8 f0 g0 hk B f4 g2 e8 uv e9 S cm K a0 a2 F Q;obtain a3|a3:=h.byR74 0;exact jnt2 Uk 2 vr e8 a3;exact jnp15 Uq 14 a3 ie g2 B f4 f0 uv e9 S cm K a0 hk e8 Q
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain I|I:=nu2
   ·rcases nu with D|D;exact jnp18 UO 0 hk g0 f0 I av f4 e8 cm un e9 y hX xmu2 y2 lmu2 D B;exact jnp18 UO 1 cm hk g0 D I f0 f4 g2 e8 un e9 y rv lmu2 xmu2 y2 av B
   ·rcases nu with D|D
    ·exact jnp18 UO 2 cm hk g0 I D f0 f4 g2 e8 un e9 xmu2 y2 lmu y xmu av B
    ·rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩
     ·exact jnt1 UK 0 F B
     ·rcases uca nuq2 with J|⟨J,a5⟩
      ·exact jnp17 UJ 5 f0 hk g0 g2 I e8 f4 a4 uv e9 y y2 xmu2 J lmu2 D B
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·exact jnp17 UJ 6 ur J j y2 h.q.hs f4 re uk e9 a5 a4 f0 xmu2 y D ie B
       ·have vr:=hv j
        rcases uca nuq with a2|⟨a2,c0⟩;exact jnp17 UJ 7 f0 J g0 y2 hk f4 g2 e8 uv e9 a5 a4 a2 xmu2 y D B;obtain a3|a3:=h.byR74 0;exact jnt2 Uk 2 vr e8 a3;exact jnp17 UJ 8 J a3 ie g2 c0 hk f4 f0 uv e9 a5 a4 y2 xmu2 y e8 B
     ·rcases uca nuq2 with J|⟨J,a5⟩
      ·exact jnp17 UJ 9 f0 a4 g0 g2 I hk f4 e8 uv e9 y y2 xmu2 J lmu2 D F
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·exact jnp17 UJ 10 ur J j a4 y2 f4 re uk e9 a5 h.q.hs f0 xmu2 y D ie F
       ·have vr:=hv j
        rcases uca nuq with a2|⟨a2,c0⟩;exact jnp17 UJ 11 f0 J g0 a4 y2 f4 g2 e8 uv e9 a5 hk a2 xmu2 y D F;obtain a3|a3:=h.byR74 0;exact jnt2 Uk 2 vr e8 a3;exact jnp17 UJ 12 J a3 ie g2 c0 y2 f4 f0 uv e9 a5 hk a4 xmu2 y e8 F
     ·exact jnp17 UJ 13 f0 hk g0 a4 I f4 e8 uv e9 y y2 xmu2 rv lmu2 D re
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,a7⟩|⟨B,a7⟩|⟨B,a7⟩
  ·have extra:=mainY B
   simp only[Main,ubq,auxSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0⟩|⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0,_⟩|⟨K,S⟩
   ·exact jnt8 Uo 0 hw high.eq e8 g0 g2 f0 g5 K hg
   ·exact jnt8 Uo 1 g2 hw g0 g5 f0 e8 K high.eq hg
   ·rcases (ujz.main2 extra K (by decide)) with ⟨I,O,Q⟩
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;obtain F|F:=step53 r 31;exact jnt8 Uo 2 f0 high.eq g2 g5 e8 hg F g0 K;rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;obtain j|j:=h.byR74 15;exact jnt2 Uk 3 j f4 F;exact jnt7 UQ 0 g2 f0 ie e8 j hw g0 K;exact jnt8 Uo 3 f0 e8 g0 b3 high.eq hg g2 hw K;exact jnt5 Ut 1 s high.eq U hg hw K
   ·rcases (ujz.main3 extra K (by decide)) with ⟨I,O⟩
    ·obtain D|D:=h.byR74 14;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;obtain J|J:=h.byR74 13;exact jnt9 Ui 0 J high.eq g0 g2 g5 f0 e8 f4 hg K;obtain j|j:=step53 r 28;exact jnt9 Ui 1 g2 high.eq J g5 ie f0 hg j e8 K;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;obtain a3|a3:=step53 k 17;obtain a8|a8:=step53 i 0;exact jnt6 Ug 2 a8 g2 f0 a3 j e8 K;rcases h.ueM high with ⟨b5,c4⟩|b5|⟨b5,c4,d0,d6⟩|⟨b5,c4,d0,d6⟩;obtain c7|c7:=h.byT74 0;exact jnt2 Uk 0 c7 a2 b5;obtain e0|e0:=step53 k 16;exact jnt6 Ug 3 g0 e0 g2 e8 j f0 K;exact jnp15 Uq 15 a8 e0 cm B g0 j a2 J e9 g3 g1 S O K;exact jnp16 UD 9 g0 a8 a2 cm j B J high.eq e9 g3 g1 S O b5 K;exact jnt9 Ui 2 g2 high.eq f4 c4 g0 e8 f0 hg D K;exact jnt9 Ui 3 g2 high.eq f0 f4 e8 d0 hg D K;exact jnp16 UD 10 g4 h.q.hc av D la e8 F a3 K high.eq e9 g3 g1 S O f4;exact jnt9 Ui 4 D f0 K g0 e8 g2 d1 hg high.eq f4;exact jnt6 Ug 4 high.eq a4 a9 D hg f4 K;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;exact jnp16 UD 11 D h.q.he.1 high.eq ie K B e8 F av e9 g3 g1 S O f0 cm;exact jnp16 UD 12 F ie high.eq g4 D B K uv e9 g3 g1 S O a4 cm
   ·rcases (ujz.main4 extra K (by decide)) with ⟨I,O,Q,l⟩
    ·exact jnp16 UD 13 av high.eq e8 f0 g0 h.q.hc f4 l un e9 S a0 o hg K
   ·rcases (ujz.main5 extra K (by decide)) with ⟨I,O,Q⟩
    ·obtain D|D:=h.byR74 11;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;obtain J|J:=h.byR74 10;exact jnt9 Ui 5 g0 g2 J g5 high.eq f4 e8 hg f0 K;obtain j|j:=step53 k 20;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;exact jnp15 UB 0 ie g2 j e8 B f0 cm J a2 e9 g3 S a0 Q K;exact jnt9 Ui 6 f0 high.eq D d1 g0 e8 hg f4 g2 K;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;obtain a3|a3:=step53 r 22;exact jnt5 Ut 2 hg high.eq j g5 a3 K;exact jnp15 UB 1 K f0 a3 B e8 F cm J a2 e9 g3 S a0 Q;exact jnt6 Ug 5 D high.eq f4 d1 hg j K;exact jnt6 Ug 6 D a4 high.eq a9 f4 hg K;exact jnp15 UB 2 D f0 g4 g0 B e8 ie cm uv e9 g3 S a0 Q K
   ·rcases (ujz.main6 extra K (by decide)) with ⟨I,O,Q,_⟩
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;rcases h.ubv high with ⟨F,a4⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9,b7⟩|⟨F,a4,b2,a9,b7⟩;rcases h.cash67 with J|⟨J,a5⟩;exact jnt1 UK 1 F J;obtain j|j:=h.byT74 0;exact jnp17 UJ 14 cm F high.eq B ie h.q.he.1 av D j e9 S g1 a0 Q lm K;obtain a2|a2:=h.byR74 10;exact jnp16 UD 14 h.q.hc av high.w2 g2 g0 lm g5 a2 f4 e9 S g1 a0 Q K;exact jnp16 UD 15 a2 av D ie high.eq B lm g4 cm e9 S g1 a0 Q K;obtain J|J:=h.byR74 10;exact jnp16 UE 0 av g0 a4 J lm h.q.hc hg f4 un e9 S g1 a0 Q K;exact jnp17 UJ 15 high.eq h.q.he.1 D J B cm g4 F ut e9 S g1 a0 Q a4 K;exact jnp17 Uw 0 high.eq cm g5 B f4 a4 lm F ut e9 S g1 a0 Q D K;exact jnp17 Uw 1 g4 a4 high.eq ie B lm cm D F ut e9 S g1 a0 Q K;exact jnp17 Uw 2 g4 cm D high.eq B ie a4 lm F ut e9 S g1 a0 Q K;exact jnp16 UE 1 D g4 high.eq B f4 cm high.w2 uv e9 S g1 a0 Q U K
   ·rcases se B K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q,_⟩|⟨I,O⟩;exact jnt3 Um 0 I K;exact jnt3 Um 1 I K;exact jnt3 Uh 10 I K;exact jnt3 UP 0 I K;exact jnt3 UP 1 I K;exact jnt3 Um 2 I K;exact jnt3 Um 3 I K;exact jnp15 UB 3 g4 f4 ie B cm high.w2 uv e9 g3 g1 y7 O high.w5 K
    ·rcases (ujz.main7 extra K (by decide)) with ⟨I,O⟩
     ·exact jnp15 UB 4 ge8 f4 g4 ie B cm high.w2 uv e9 g3 g1 S O high.w5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   exact jnp16 UE 2 av high.eq g0 a7 high.w2 e8 f4 f0 un e9 g3 g1 y y2 B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   exact jnp16 UE 3 av a7 g0 high.w2 high.eq e8 f4 f0 un e9 g3 g1 y y2 B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   exact jnp16 UE 4 av high.eq g0 high.w2 a7 e8 f4 f0 un e9 g3 g1 y y2 B
end ProximityPrize.SubmissionBinaryLower.ube.ubf
