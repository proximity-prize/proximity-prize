import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
open ProximityPrize.SubmissionBinaryLower.JCells73
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → jf16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → jf17
namespace ProximityPrize.SubmissionBinaryLower
private def Ya:FQ.R:=.le (.add (.add (.sub (.add (.add (.sub (.add (.add (.sub (.sub (.mul 41 Q5) WGZ) (.mul 39 QJ)) QIw) (.mul 19 QW)) Qrh) QPU) (.mul 137 Q9)) (.mul 14 QQ)) (.mul 6 Q8)) QwT) Z3
private def Yc:FQ.R:=.le Qn WlF
private def Yg:FQ.R:=.le Qn (.add (.add (.sub Qme Z9) QhR) Q9)
private def Yf:FQ.R:=.le Qn (.sub (.add Q5 VS) QS)
private def Yd:FQ.R:=.le Qn (.sub (.add QrF VE) Q3)
private def Jx:FQ.R:=.le Qn (.add (.add Q1 Z9) Q9)
private def Yq:FQ.R:=.le Qn (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 7 Q5) Qfn) VE) XK) Qcr) QhR) (.mul 25 Q9)) Qnw) Qfu) Vj)
private def Yb:FQ.R:=.le Qn (.add QqW QP)
private def Ye:FQ.R:=.le Qn (.sub (.add Q1 Z9) Q3)
private def YH:FQ.R:=.le Qn (.add (.add Zfb QcU) QS)
private def YJ:FQ.R:=.le Qn (.sub (.sub QrG Q8) QK)
private def YR:FQ.R:=.le Qn (.add (.sub XHL QP) Q0)
private def Jl:FQ.R:=.le Qn (.add Q5 VS)
private def Yw:FQ.R:=.le Qn (.sub (.add (.add Q1 Q8) Q4) QT)
private def YU:FQ.R:=.le Qn (.sub (.add XI7 XI) Q0)
private def YO:FQ.R:=.le Qn (.add (.sub XJs Qfu) Q0)
private def Jv:FQ.R:=.le Qn (.sub Zw0 QT)
private def JI:FQ.R:=.le Qn (.sub (.add (.add Q1 Q8) Q4) QP)
private def YS:FQ.R:=.le Qn (.sub (.add XI7 XI) QK)
private def YP:FQ.R:=.le Qn (.add QrF VS)
private def YV:FQ.R:=.le Qn (.add (.sub XJs Qfu) QK)
private def BR:FQ.R:=.le Qn (.add (.sub Z3 Q8) QP)
private def Jm:FQ.R:=.le Qn (.add QBy Q3)
private def JX:FQ.R:=.le Qn (.add Zg9 QH)
private def JY:FQ.R:=.le Qn (.add Qri Z9)
private def JZ:FQ.R:=.le Qn (.sub (.add Z3 QI) QJ)
private def BS:FQ.R:=.le Qn (.add ZV0 QI)
private def Je:FQ.R:=.le Qn (.add (.sub Z3 Z9) Q3)
private def YX:FQ.R:=.le Qn (.add XMN Q3)
private def Jw:FQ.R:=.le Qn (.add (.sub Z3 Q8) QT)
private def BT:FQ.R:=.le Qn (.add (.add (.add Vp VE) Qea) QW)
private def BU:FQ.R:=.le Qn (.sub (.sub Qri QH) QF)
private def YY:FQ.R:=.le Qn (.sub WRF Wk)
private def Jo:FQ.R:=.le Qn (.add (.sub XMM QcU) QjL)
private def J0:FQ.R:=.le Qn (.sub (.add (.sub QuT Q3) QjL) X9)
private def Ym:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub Wf2 (.mul 20 QJ)) Qhn) Xjd) XT) QF) (.mul 50 Q9)) Vc)
private def Yh:FQ.R:=.le Qn (.add (.add (.sub (.add (.sub (.add (.add Xj8 QH) Z9) QF) QSu) Vc) Qfu) Vj)
private def Yz:FQ.R:=.le Qn (.sub (.add (.add Q1 Q8) Q4) QK)
private def YF:FQ.R:=.le Qn (.sub (.add XI7 XI) QT)
private def YL:FQ.R:=.le Qn (.add (.sub (.add (.sub QrF Q3) VS) ZL) XI)
private def YC:FQ.R:=.le Qn (.add (.sub XJs Qfu) QT)
private def Y6:FQ.R:=.le Qn (.add (.sub Z3 Q8) QK)
private def Yx:FQ.R:=.le Qn (.add Wla Q3)
private def Jf:FQ.R:=.le Qn (.sub (.add Q8 Q4) QP)
private def BV:FQ.R:=.le Qn (.add (.add ZV1 Qe6) Q3)
private def BW:FQ.R:=.le Qn (.sub XIU Q9)
private def BX:FQ.R:=.le Qn (.sub (.add WQx VS) QQ)
private def BY:FQ.R:=.le Qn (.add (.sub (.mul (-4) QI) Qea) QQ)
private def BZ:FQ.R:=.le Qn (.sub (.add Z3 QI) QH)
private def B0:FQ.R:=.le Qn (.add (.sub XHL QP) QT)
private def Y7:FQ.R:=.le Qn (.add Qme QF)
private def Jp:FQ.R:=.le Qn (.add (.add (.sub Qri Vp) Qg4) QW)
private def Jy:FQ.R:=.le Qn (.sub WGj QH)
private def YK:FQ.R:=.le Qn WbV
private def YW:FQ.R:=.le Qn (.sub (.add Q8 Q4) QT)
private def Jq:FQ.R:=.le Qn (.sub (.add Qcn QH) QF)
private def Yu:FQ.R:=.le Qn (.sub (.add ZwY VS) QS)
private def Jz:FQ.R:=.le Qn (.sub WRF QT)
private def B1:FQ.R:=.le Qn (.sub (.add (.sub QuT Q3) Qc4) XB)
private def YM:FQ.R:=.le Qn (.sub (.add XT Qc4) QS)
private def Yk:FQ.R:=.le Qn (.sub (.add (.sub Qcz QP) QcX) Q0)
private def B2:FQ.R:=.le Qn (.sub Qcn Q4)
private def JA:FQ.R:=.le Qn (.sub (.add (.sub Qcz QP) QcX) QK)
private def JJ:FQ.R:=.le Qn (.sub (.add Wk9 QH) QF)
private def JK:FQ.R:=.le Qn (.add (.sub Zfi QH) QF)
private def Yr:FQ.R:=.le Qn (.sub (.add (.sub Qcz QP) QcX) QT)
private def YA:FQ.R:=.le Qn (.add Xg2 QT)
private def YQ:FQ.R:=.le Qn (.sub Xjz Qc4)
private def YZ:FQ.R:=.le Qn (.add QqW QS)
private def Jg:FQ.R:=.le Qn (.add Xg2 QP)
private def Jh:FQ.R:=.le Qn (.sub Xjz Qb3)
private def J1:FQ.R:=.le Qn (.add Qri QJ)
private def Yi:FQ.R:=.le Qn (.add Xg2 Q0)
private def Yy:FQ.R:=.le Qn (.add (.sub (.add (.sub QrF Q3) VS) X9) XI)
private def YN:FQ.R:=.le Qn (.sub Xjz Qg5)
private def Yt:FQ.R:=.le Qn (.sub (.add XT QcU) QS)
private def Yv:FQ.R:=.le Qn (.add (.add Q1 Qg5) QT)
private def Yl:FQ.R:=.le Qn (.sub (.sub QrG Q0) QK)
private def Ji:FQ.R:=.le Qn (.sub (.sub QrG QT) QP)
private def J2:FQ.R:=.le Qn (.sub (.add Q5 VE) QW)
private def J3:FQ.R:=.le Qn (.sub (.add (.sub Qcm Q3) Qcr) QF)
private def J4:FQ.R:=.le Qn (.add (.sub (.mul (-4) QI) QfA) QF)
private def YI:FQ.R:=.le Qn (.sub (.add WRT QP) QS)
private def Y0:FQ.R:=.le Qn (.sub Zw0 QK)
private def Yp:FQ.R:=.le Qn (.sub (.sub QrG Wk) QT)
private def J5:FQ.R:=.le Qn (.add QNC Wk)
private def JB:FQ.R:=.le Qn (.add (.add Qme XT) QF)
private def J6:FQ.R:=.le Qn (.sub (.sub WGj VE) QH)
private def YT:FQ.R:=.le Qn (.sub (.add XT QcU) QCF)
private def Y3:FQ.R:=.le Qn (.sub (.add Q8 Q4) QK)
private def YD:FQ.R:=.le Qn (.add Xg2 Wk)
private def Yj:FQ.R:=.le Qn (.sub (.add (.sub (.sub (.add Qme Q3) Q9) ZL) X9) QS)
private def YB:FQ.R:=.le Qn (.add (.add (.sub (.add XK Z9) XT) ZL) X9)
private def Y8:FQ.R:=.le Qn (.sub Zw2 Wk)
private def YE:FQ.R:=.le Qn (.sub (.sub (.add (.add (.add (.sub (.add (.add Zn XK) Qcr) XT) VS) QcU) Wlx) XB) QS)
private def Y4:FQ.R:=.le Qn (.sub WRF Q0)
private def Y9:FQ.R:=.le Qn (.add (.add Q1 QjL) QT)
private def Ja:FQ.R:=.le Qn (.sub (.sub QrG Wk) QK)
private def YG:FQ.R:=.le Qn (.add (.sub (.add WRH Q9) QP) QS)
private def Y1:FQ.R:=.le Qn (.sub (.sub QrG Q0) QT)
private def J7:FQ.R:=.le Qn (.add QNC Q0)
private def J8:FQ.R:=.le Qn (.sub Zy9 VC)
private def Y5:FQ.R:=.le Qn (.sub (.add (.sub (.sub (.add Qme Q3) Q9) XB) ZL) QS)
private def Y2:FQ.R:=.le Qn (.sub (.sub QrG QT) QK)
private def Jb:FQ.R:=.le Qn (.add (.add (.sub (.add XK Z9) XT) XB) ZL)
private def JL:FQ.R:=.le Qn (.sub (.add Qb4 QP) QT)
private def JM:FQ.R:=.le Qn (.sub (.sub (.add Qcn QH) XT) QF)
private def Jr:FQ.R:=.le Qn XIy
private def J9:FQ.R:=.le Qn (.add (.sub (.add Zy9 QI) QH) QJ)
private def Ys:FQ.R:=.le Qn (.add (.add Q1 QjL) Q0)
private def JC:FQ.R:=.le Qn (.sub Zw2 Q0)
private def Ba:FQ.R:=.le Qn (.add Q5 VC)
private def JD:FQ.R:=.le Qn (.sub (.add XT Qb3) QS)
private def Jc:FQ.R:=.le Qn (.add ZTg QK)
private def Bb:FQ.R:=.le Qn (.sub Zw0 QP)
private def Bc:FQ.R:=.le Qn (.sub (.add (.add Q1 Q8) Q4) QS)
private def JN:FQ.R:=.le Qn (.sub Qri VS)
private def Bd:FQ.R:=.le Qn (.sub Q28 Q4)
private def Be:FQ.R:=.le Qn (.sub WRF QP)
private def JO:FQ.R:=.le Qn (.add Xg2 QK)
private def Bf:FQ.R:=.le Qn (.sub (.sub QrG QK) QS)
private def JP:FQ.R:=.le Qn (.sub (.add ZwY Vp) QJ)
private def Bg:FQ.R:=.le Qn (.sub Qri Vp)
private def Bh:FQ.R:=.le Qn (.add QW0 Q4)
private def Bi:FQ.R:=.le Qn (.add WGj VS)
private def Jd:FQ.R:=.le Qn (.sub Xjz QjL)
private def JE:FQ.R:=.le Qn (.add Xg2 WI)
private def Jj:FQ.R:=.le Qn (.add (.add Q1 Quu) Q0)
private def Jk:FQ.R:=.le Qn (.sub (.sub QrG WI) QT)
private def Js:FQ.R:=.le Qn (.sub (.add XT Qc4) QCF)
private def JF:FQ.R:=.le Qn (.add (.add QJP Qao) X9)
private def Jt:FQ.R:=.le Qn (.add (.add QJP VC) X9)
private def JQ:FQ.R:=.le Qn (.add (.add QJP X9) ZL)
private def JR:FQ.R:=.le Qn (.add (.sub (.add Qri XK) QjL) QkU)
private def Ju:FQ.R:=.le Qn (.add (.add Zfb Qb3) QS)
private def JG:FQ.R:=.le Qn (.sub (.add XMM Qc4) Qao)
private def JS:FQ.R:=.le Qn (.add (.add QJP VC) ZL)
private def Bj:FQ.R:=.le Qn (.add Qme Q3)
private def Bk:FQ.R:=.le Qn (.sub (.add (.sub (.sub (.add Qri QJ) QH) V5) VS) QW)
private def Bl:FQ.R:=.le Qn (.add (.sub (.add Zy9 QH) Q3) QW)
private def Bm:FQ.R:=.le Qn (.add (.add (.sub (.add VK Vp) VE) V5) VS)
private def Bo:FQ.R:=.le Qn (.sub WRF QK)
private def Bp:FQ.R:=.le Qn (.sub (.add XMM QcU) VC)
private def Bq:FQ.R:=.le Qn (.add (.sub (.add (.sub QrF Q3) VS) XB) XI)
private def Br:FQ.R:=.le Qn (.add (.add QJP X9) XB)
private def Bs:FQ.R:=.le Qn Wla
private def JT:FQ.R:=.le Qn (.sub (.sub Zw2 Q0) Qc4)
private def JU:FQ.R:=.le Qn (.sub (.add XMM QjL) QkU)
private def Bt:FQ.R:=.le Qn (.sub (.sub Zw2 WI) Qc4)
private def Bu:FQ.R:=.le Qn (.add Qcn Z9)
private def Bv:FQ.R:=.le Qn (.add (.add QSw Q0) QcU)
private def Bw:FQ.R:=.le Qn (.sub Xjz Quu)
private def Bx:FQ.R:=.le Qn (.sub (.add (.sub (.add Zn QH) Q9) QP) QS)
private def JV:FQ.R:=.le Qn (.add (.sub (.add (.sub Qb4 QH) Q9) QP) QS)
private def By:FQ.R:=.le Qn (.sub WGj VS)
private def Bz:FQ.R:=.le Qn (.sub Zy7 Q3)
private def BA:FQ.R:=.le Qn (.sub (.add ZwY VE) QH)
private def BB:FQ.R:=.le Qn (.add Qri VE)
private def BC:FQ.R:=.le Qn (.add (.sub (.add (.sub Qb4 QI) QJ) QW) QH)
private def BD:FQ.R:=.le Qn (.sub (.sub Qri QH) QJ)
private def BE:FQ.R:=.le Qn (.add (.add (.sub (.mul (-2) Q8) ZL) VC) X9)
private def Yo:FQ.R:=.le Qn (.add Qcn Q4)
private def JW:FQ.R:=.le Qn (.sub XI7 QT)
private def JH:FQ.R:=.le Qn (.sub (.add (.add (.sub (.add XK Z9) QhR) VS) XI) QT)
private def BF:FQ.R:=.le Qn (.sub XI7 QK)
private def BG:FQ.R:=.le Qn (.add Xgp Q3)
private def BH:FQ.R:=.le Qn (.sub (.add (.sub Qfn QH) Qcm) Q3)
private def BI:FQ.R:=.le Qn (.sub (.sub Qri QF) QW)
private def BJ:FQ.R:=.le Qn (.add Vdj QS)
private def BK:FQ.R:=.le Qn (.sub XI7 QS)
private def BL:FQ.R:=.le Qn (.add Xg2 QS)
private def BM:FQ.R:=.le Qn (.sub Xjz QcX)
private def BN:FQ.R:=.le Qn (.add (.add (.sub (.mul (-2) Q8) XB) X9) ZL)
private def BO:FQ.R:=.le Qn (.add XHL QP)
private def BP:FQ.R:=.le Qn (.sub (.add (.add (.sub (.add XK Z9) QhR) VS) XI) QP)
private def BQ:FQ.R:=.le Qn (.sub Xjz QcU)
private abbrev Ui:List FQ.C:=[⟨[Vq,Qar],[1,1]⟩]
private theorem B9:FQ.allOk 1 Ui=true:=by decide +kernel
private abbrev Uj:List FQ.C:=[⟨[Qa,QaS,BS],[1,1,1]⟩,⟨[Wi,QaS,Qar],[1,1,1]⟩]
private theorem Ud:FQ.allOk 2 Uj=true:=by decide +kernel
private abbrev Ut:List FQ.C:=[⟨[Qk,Qj,VsP,Qar],[1,1,1,1]⟩,⟨[WaT,J1,QbF,Qnm],[1,1,1,1]⟩,⟨[Qj,JP,Bg],[1,1,1]⟩]
private theorem Ug:FQ.allOk 3 Ut=true:=by decide +kernel
private abbrev Uu:List FQ.C:=[⟨[Jr,Qa,QbF,J9],[1,1,1,1]⟩,⟨[Qj,BD,Qar,Jr,Qk],[1,1,1,1,1]⟩,⟨[Jr,QoQ,Qj,JP,Xed],[2,2,1,1,1]⟩]
private theorem Uc:FQ.allOk 4 Uu=true:=by decide +kernel
private abbrev Uv:List FQ.C:=[⟨[Xk,JX,JY,JZ,ZX],[1,1,1,2,2]⟩]
private theorem UC:FQ.allOk 5 Uv=true:=by decide +kernel
private abbrev Uw:List FQ.C:=[⟨[Jm,Xk,JX,JY,Qfx,JZ],[2,1,1,1,2,2]⟩,⟨[Jm,Q2t,Jp,Wz,Qk,QbF,Jy],[1,1,1,1,2,3,1]⟩,⟨[Jm,Q2t,Jp,Wz,Vbk,QbF,Jy],[1,1,1,1,1,2,1]⟩,⟨[Jm,QRL,Jp,Wz,Qfx,J6],[1,1,1,1,1,1]⟩,⟨[Jm,Q2t,Jp,Wz,Vbk,Jy,QaS],[1,1,1,1,3,1,4]⟩,⟨[Qi,Vbl,Jp,Wz,Vbk,Jy,QaS],[1,1,1,1,3,1,4]⟩,⟨[Qz6,Qi,Bz,Qk,BA,BB,BC],[1,4,4,1,1,1,1]⟩]
private theorem Ub:FQ.allOk 6 Uw=true:=by decide +kernel
private abbrev Ux:List FQ.C:=[⟨[ZRj,Q2t,Wz,BT,QaS,BU,Qar,ZX],[2,2,4,1,2,4,4,1]⟩,⟨[ZRj,J2,Wz,J3,Qfx,J4,Qnm,Vq],[12,4,4,1,11,1,4,4]⟩,⟨[Jr,QoQ,BG,BH,Qjy,QbF,BI,Qar],[4,3,1,1,4,4,4,4]⟩]
private theorem Uh:FQ.allOk 7 Ux=true:=by decide +kernel
private abbrev Uy:List FQ.C:=[⟨[Wz,Bj,ZuR,Bk,Bl,Bm,Xc],[1,1,1,1,1,1,4]⟩]
private theorem UD:FQ.allOk 8 Uy=true:=by decide +kernel
private abbrev Uz:List FQ.C:=[⟨[WT,BV,BW,Qo,BX,BY,BZ,Vq,Qfx],[3,1,2,4,1,1,4,2,8]⟩]
private theorem UE:FQ.allOk 9 Uz=true:=by decide +kernel
private abbrev UA:List FQ.C:=[⟨[Ya,Yc,Wz,Yg,Qo,Qd,Yf,Yd,Jx,Yq,QbF,QWq],[2,19,11,1,12,61,61,4,57,3,80,86]⟩,⟨[Ya,QM,Yc,Wz,Yg,Qo,Qd,Yf,Yd,Yq,QbF,Qw],[2,57,19,11,1,12,61,61,4,3,80,28]⟩,⟨[Ya,Yc,YZ,QfF,Yd,Ym,Yq,YK,Qiz,Qfw,Y7,ZX],[30,163,228,228,60,61,45,77,208,20,241,130]⟩,⟨[Ya,Yc,YZ,Ye,Yg,Qo,Yd,Ym,Yh,Qb6,Qfw,Qfx],[30,172,324,45,42,304,240,79,45,324,20,149]⟩,⟨[Ya,Qd,Qo,Yd,Ym,Bc,YK,Qbe,Y7,ZX,JN,Bd],[4,24,10,32,11,24,10,34,25,10,1,12]⟩,⟨[Ya,YZ,QfF,Qo,Qg,Yd,Ym,YK,Qfw,ZX,JN,Qap,Bh],[2,170,170,26,12,16,14,22,170,90,128,7,13]⟩,⟨[Ya,Yc,YZ,Ye,Yg,Qo,Qg,Yd,Ym,Yq,Qb6,ZX,Yo],[2,15,17,8,1,17,8,12,5,1,17,10,4]⟩,⟨[Ya,Yc,Ye,Wz,Qo,Qg,BL,Ym,YP,BM,Qfw,Qa,Yo],[60,732,89,318,414,360,1276,54,480,319,16,374,180]⟩]
private theorem Ua:FQ.allOk 12 UA=true:=by decide +kernel
private abbrev Uk:List FQ.C:=[⟨[Ya,Yc,YZ,QfF,Yg,Qo,Jg,Yh,YP,Jh,Qfw,Qfx,Jq],[8,88,155,155,15,127,316,12,64,79,28,6,67]⟩,⟨[Ya,Yc,YZ,Wz,Qo,Jg,Ym,Yh,YP,Qb6,Jh,Qfw,ZX],[46,428,922,182,384,1232,39,69,368,922,308,356,114]⟩,⟨[Ya,YZ,QfF,Ye,Wz,Qo,Qg,Jg,Yd,Ym,Qbe,Jh,Xed,Yo],[4,12,12,3,2,34,24,20,32,10,36,5,6,12]⟩,⟨[Ya,Yc,YZ,QfF,Yg,Qo,Qg,Jg,Yd,Qiz,Jh,Qfw,Xed,Yo],[4,56,289,289,25,24,24,252,32,57,63,32,88,12]⟩,⟨[Ya,Yc,Yx,Yg,Qo,Qg,Jg,BJ,Yd,BK,Jh,Qfw,Qa,Yo],[12,168,56,75,72,72,296,171,96,171,245,320,196,36]⟩]
private theorem Ue:FQ.allOk 13 Uk=true:=by decide +kernel
private abbrev Ul:List FQ.C:=[⟨[Ya,Yc,Yb,Qqg,Ye,Yg,Qo,Yf,Qg,Yd,YH,Yq,YJ,Qfw,QWq],[2,19,176,176,333,112,12,61,244,4,61,3,244,164,416]⟩,⟨[Ya,QM,Yc,Qo,Qg,Yd,Jl,JI,YS,YP,YV,Qfw,BR,Qz6,Qb6],[1,11,14,6,38,5,41,3,8,3,8,2,3,19,16]⟩,⟨[Ya,QM,Yc,Qo,Qg,Yd,Jl,JI,YS,QDH,Je,YV,Qfw,Qz6,Qb6],[1,17,14,6,35,8,41,3,8,3,3,8,2,25,16]⟩,⟨[Ya,QM,Yc,Yx,Ql,Qo,Yf,Qg,Yd,Jl,YS,YV,Qfw,Jf,Qz6],[1,17,14,3,3,6,16,35,8,25,8,8,2,3,25]⟩,⟨[Ya,QM,Yc,Ye,Ql,Yg,Qo,Yf,Qg,Yd,YS,YV,Jf,Qw,ZuV],[4,84,56,57,12,23,24,110,232,32,55,55,12,8,54]⟩,⟨[Ya,Yc,Yb,Ye,Yg,Qo,Yf,Qg,Yd,JA,YV,Qe,Qfw,QWq,JJ],[4,56,41,111,41,97,164,188,32,41,41,12,90,64,73]⟩,⟨[Ya,QM,Yc,Yb,Yg,Qo,Yf,Qg,Yd,JA,YV,Qe,Qfw,Qw,JJ],[4,37,56,41,4,60,164,188,32,41,41,12,16,84,36]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Yg,Yf,Qg,Yd,YH,Yq,YJ,Qfw,QWq,JK],[2,19,164,164,297,100,61,244,4,61,3,244,140,368,12]⟩,⟨[Ya,Yc,Yb,Qqg,Yx,Qd,Yf,Qg,Yq,YS,YV,Qfw,Qw,Y7,Qap],[1,8,5,5,1,7,27,38,2,10,10,5,13,6,1]⟩,⟨[Ya,QM,Qc,Ye,Yg,Qo,Yd,Yh,JA,Vm,YI,YV,QWq,ZuV,Qap],[6,235,38,645,221,97,48,61,52,156,208,52,856,185,104]⟩,⟨[Ya,Yc,Ql,Be,Qd,JO,Yd,Ym,Yq,YK,Qiz,Bf,Y7,ZX],[10,57,72,72,20,20,20,19,15,23,72,20,79,30]⟩,⟨[Ya,Yc,Yb,Qqg,Yx,Wz,Qo,Yf,Qg,Yd,JA,Qb6,YV,Qjy,Yo],[4,56,56,1,12,32,24,164,244,32,55,56,55,100,12]⟩,⟨[Ya,Yc,Ye,Yg,Qo,Yf,Qg,JO,BO,Yd,Ym,BP,BQ,Qa,Yo],[52,544,58,330,404,470,312,80,235,416,92,235,255,202,156]⟩]
private theorem B7:FQ.allOk 14 Ul=true:=by decide +kernel
private abbrev Um:List FQ.C:=[⟨[Ya,Yc,Yb,Qqg,Yg,Qo,Yf,Qg,Ym,Yh,Yz,YF,YL,YC,Y6,Qw],[30,268,256,256,8,256,692,912,33,43,4,106,240,106,484,302]⟩,⟨[Ya,Yc,Yb,Qd,Yf,Qg,B0,Yd,YH,Ym,Yq,YF,YJ,Qw,Y7,QlK],[4,32,12,40,77,100,12,8,13,3,6,12,100,34,27,12]⟩,⟨[Ya,Yc,Jz,Ye,Yg,Qo,Yf,Qg,Yd,YS,QDH,YV,B1,Jf,Qw,QlK],[8,112,216,87,73,48,274,572,118,137,132,137,54,24,124,168]⟩,⟨[Ya,Yc,Yb,Ye,Yg,Qo,Yf,Qg,Yd,YH,Yr,YJ,YC,Qe,Qw,JK],[14,196,121,51,31,47,574,928,112,90,121,360,121,42,226,37]⟩,⟨[Ya,Yb,Qqg,Ye,Yg,Qo,Yf,Qg,YA,Yd,YH,Yq,YJ,YQ,Qfw,Qbe],[2,1,1,8,8,12,9,36,52,4,9,3,36,13,8,19]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Yf,Qg,YA,Yd,YH,Ym,Yh,YJ,YQ,Qfw,Y7],[40,264,516,516,39,192,768,68,320,192,88,60,768,17,516,388]⟩,⟨[Ya,QM,Ql,Yg,Qo,Yf,Qg,YA,Yd,Yh,YS,Qbe,Ji,YV,Qfw,Qw],[2,2,49,2,15,30,60,49,16,3,15,22,49,15,5,36]⟩,⟨[Ya,Yc,Yb,Ye,Qv,Qo,Yt,Yf,Yd,Yh,Yz,Yr,Vm,YI,YC,Y0],[2,26,13,18,68,13,12,81,16,1,4,27,1,15,27,112]⟩,⟨[Ya,QM,Yc,Yb,Ye,Qo,Yf,Qg,Yd,Yr,YT,YI,YC,Y3,ZuV,Qap],[4,101,56,23,38,24,113,144,32,55,25,32,55,100,51,88]⟩,⟨[Ya,Yc,Yb,Qqg,Wz,Qo,Yf,Qg,Yd,Yh,Yr,YT,QgB,YK,YG,YC],[2,22,36,2,21,15,79,104,16,3,26,11,44,16,8,26]⟩,⟨[Ya,QM,Yg,Qo,Qg,YA,Yd,Yz,YL,Y5,Qbe,Y2,Jb,JL,Qap,JB],[2,18,10,10,4,82,1,8,15,30,28,80,29,2,2,2]⟩,⟨[Ya,Ye,Yg,Qo,Qg,YA,Yd,Yz,YL,Y5,Qbe,Y2,Jb,JL,Qap,JM],[2,18,28,28,4,82,1,8,15,30,28,80,29,2,2,16]⟩,⟨[Ya,Ql,Qo,JD,Yf,YA,Jc,Yd,Ym,JI,YS,Qbe,Ji,YQ,Qfw,Bb],[2,11,13,10,16,51,13,16,1,6,13,26,39,16,13,6]⟩,⟨[Ya,Yx,Qo,JD,Yf,YA,Jc,Yd,Ym,YS,Qbe,Ji,YQ,Qfw,Jf,Qap],[8,11,52,40,64,204,52,64,4,52,104,112,75,52,48,24]⟩,⟨[Ya,Yx,Wz,Qo,JD,YA,Jc,Yd,Ym,YS,Qbe,Qb6,YQ,Qfw,Jf,Qap],[40,33,32,316,60,500,60,320,76,60,408,60,185,60,240,120]⟩,⟨[Ya,Yc,Yx,Ql,Yg,Qo,YA,Jc,Yd,YS,Qb6,YQ,Qfw,Jf,Xc,Qap],[4,56,35,24,25,24,164,57,32,57,114,98,172,24,196,12]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Yg,Qo,Qd,YA,Jc,Yd,Yq,YS,Yu,YQ],[2,19,12,12,1,8,12,17,8,18,4,3,18,53,20]⟩,⟨[Ya,Yc,Yb,Ye,Qo,Yt,Yf,YA,Yz,YX,YL,Vm,YI,YQ,Y0,QoO],[4,56,24,1,24,24,16,148,12,4,36,56,32,37,12,2]⟩,⟨[Ya,Yc,Yb,Ye,Yg,Qo,Qg,YA,Yd,Yh,YL,Vm,YI,Y2,Y6,ZX],[4,44,30,60,24,30,208,158,7,6,25,80,50,158,208,8]⟩,⟨[Ya,Yc,Yb,Ye,Qo,Yt,Yf,YA,YX,YL,Vm,YI,YQ,Y3,QoO,Qap],[4,56,24,1,24,24,16,148,4,36,56,32,37,24,2,12]⟩,⟨[Ya,QM,Qv,Qo,Yt,YA,Yd,Yz,YL,Y5,Qbe,Y2,YQ,Jb,Y0,Qjy],[1,8,1,6,6,41,1,3,7,8,14,37,1,8,3,1]⟩,⟨[Ya,QM,Qo,Yt,Qg,YA,Yd,YL,Y5,Qbe,Y2,YQ,Jb,Y3,Qjy,Qap],[1,8,6,6,1,41,1,7,8,14,37,1,8,5,1,2]⟩,⟨[Ya,QM,Qo,Yt,Qg,YA,Yq,Yz,YL,Y5,Qbe,Y2,Jb,JQ,Y6,JB],[4,32,18,16,16,150,2,8,25,34,50,152,34,1,8,6]⟩,⟨[Ya,Yb,Ye,Qo,Yt,Qg,YA,Yd,Yz,YL,Qbe,YG,Y2,Qjy,JM],[2,1,18,29,29,6,82,2,6,14,28,1,82,2,17]⟩,⟨[Ya,Yc,Yb,Qqg,Wz,Qo,Yt,Qg,Yd,Jl,Yr,QgB,YK,YC,ZX,Yo],[4,56,56,1,32,24,220,244,32,164,55,880,428,55,780,12]⟩,⟨[Ya,Yc,YZ,QfF,Ye,Yg,Qo,Qg,YA,Jc,Yd,BF,QDH,Ji,Qfw,Yo],[4,56,196,196,63,25,24,24,164,57,32,57,392,392,172,12]⟩,⟨[Ya,QM,Ye,Qo,Yt,Qg,YA,Yq,YL,Y5,Qbe,Y2,Jb,JQ,Yo],[4,26,6,24,22,16,150,2,25,28,50,152,28,1,8]⟩,⟨[Ya,Yc,Ye,Yg,Qo,Qg,YA,Yd,Ju,Ym,Y5,Y2,YQ,BN,Qa,Yo],[68,856,347,70,456,1348,1840,544,470,48,470,1880,225,470,228,204]⟩]
private theorem B5:FQ.allOk 15 Um=true:=by decide +kernel
private abbrev Un:List FQ.C:=[⟨[Ya,Yc,Yb,Ye,QB,Yg,Qo,Yf,YR,Yd,Jl,Yw,YU,YJ,YO,Jv,Qw],[4,56,24,57,244,23,24,110,24,32,54,12,55,96,31,232,8]⟩,⟨[Ya,Yb,Ye,Qo,Qd,Yf,Qg,YR,Yw,YX,YU,YP,YJ,Jw,Qw,QlK,Qbe],[2,16,17,12,50,82,76,16,6,7,16,23,64,6,4,32,28]⟩,⟨[Ya,Yc,Yb,Ye,Qo,Qg,YR,Yw,YX,YU,YP,Vnl,YJ,Jw,Qw,QlK,Qb6],[2,28,16,17,12,76,16,6,7,16,23,82,64,6,4,168,32]⟩,⟨[Ya,Yc,Yb,Ye,Qo,Yf,Qg,YR,Yw,YX,YU,YP,YJ,YO,Jw,Qw,Qy4],[2,28,12,17,12,82,76,12,6,7,16,23,48,4,6,4,50]⟩,⟨[Ya,Yc,Yb,Ye,QB,Qo,YM,Yf,YR,YH,Yh,Yq,Yw,Yk,YJ,YO,B2],[8,44,58,34,120,58,21,206,4,11,10,16,204,54,60,50,232]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Yg,Qo,Yf,Qg,Yi,YH,Yw,Yy,QCj,YJ,YN,Jq],[12,168,131,131,128,75,131,248,260,244,56,36,96,228,224,61,59]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Yg,Qo,YM,Yf,Qg,Yi,Yd,YH,Yw,YJ,YN,QoO],[12,168,72,72,12,10,72,9,44,248,448,96,53,36,212,112,112]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Yg,Qo,Yt,Yf,Yv,Yd,Yq,YF,Yl,Qfw,QWq],[2,19,176,176,272,51,12,61,61,61,4,3,61,244,164,416]⟩,⟨[Ya,Yc,Yb,Qv,Yg,Qo,Qg,Yi,Yd,Yh,YF,Vm,Qb6,Yl,YC,Qfw,Qw],[2,22,50,79,2,15,60,79,16,3,15,50,30,79,15,35,36]⟩,⟨[Ya,Yc,Yb,Qqg,Qv,Yg,Qo,Qg,Yi,Yd,Yh,YF,YK,Qb6,Yl,YC,Jq],[8,88,131,131,316,44,131,100,316,64,12,25,108,50,316,25,71]⟩,⟨[Ya,Yc,Yb,Qqg,Qo,Qg,Yi,Yd,Yh,YF,Qz5,Je,Qb6,Yl,YC,Qfw,Qw],[2,22,42,42,15,52,79,16,3,13,79,6,26,79,13,27,44]⟩,⟨[Ya,Yc,Yb,Qqg,Qv,Yg,Qo,Qd,Qg,Yi,Yd,Yz,YF,Yu,Yl,YC,Qw],[1,14,6,6,22,1,6,4,39,19,8,3,9,22,19,9,21]⟩,⟨[Ya,Yc,Yb,Ye,Yg,Qo,Qg,Yi,Yv,Yd,Yh,Yz,Yr,Vm,YI,Yl,Y6],[8,104,52,120,48,52,464,324,27,64,4,16,27,133,108,432,448]⟩,⟨[Ya,Yc,Yb,QR,Y4,Qv,Qo,Yt,Yf,Yd,Yq,Yz,Yr,YK,YI,YC,Y0],[2,25,11,1,1,64,12,11,75,12,1,4,25,17,14,25,104]⟩,⟨[Ya,Yc,Yb,QR,Y4,Qo,Yt,Yf,Qg,Yd,Yr,QgB,YK,YI,YC,Qfw,Y3],[16,224,93,7,7,96,100,656,932,128,221,352,152,128,221,4,48]⟩,⟨[Ya,QM,Yc,Yb,Ye,QB,Qo,YM,Yf,Yd,YH,Yh,YG,Y1,Qfw,J7],[6,22,66,167,48,280,45,33,237,48,103,9,167,412,100,412]⟩,⟨[Ya,Qc,Yb,Ye,Qv,Qo,Yf,Yi,Yd,Yh,Yr,YT,Vm,Yl,YC,J8,Qap],[4,8,76,6,16,56,77,58,32,32,26,9,50,52,26,3,52]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Wz,Qo,Yi,Yv,Yd,Yh,Yr,YT,Qz5,YG,Yl],[8,88,144,87,64,84,60,316,25,64,12,25,44,240,32,416]⟩,⟨[Ya,Yb,Yx,Wz,Qo,Yf,Yi,Yh,Yq,YX,Yy,Yj,Qbe,YE,Qdy,JC,Qap],[14,94,18,68,119,436,26,35,11,227,295,107,93,47,100,26,50]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Wz,Qo,YM,Yh,YX,Yk,Yy,Yj,Yu,YO,YE,Qap],[4,36,56,26,2,22,34,7,10,60,4,92,26,154,4,13,8]⟩,⟨[Ya,QM,Yc,Yb,Ye,Qv,Wz,Qo,Yt,Yd,Yh,Yr,Yl,YC,Qfw,Ba,Qap],[18,1952,154,22,122,1026,95,157,88,144,49,22,1378,22,574,689,44]⟩,⟨[Ya,Yb,Qqg,Ye,Yg,Qo,Yf,Qg,Yi,Yv,Yq,YF,Qbe,Yl,Qfw,Y6,Qap],[4,18,18,35,13,24,58,158,50,29,8,29,32,166,26,166,4]⟩,⟨[Ya,Yb,Qqg,Qv,Qo,Yt,Yi,Yv,Yd,Ym,Yz,YF,Qbe,Qb6,YN,Qfw,Y0],[12,8,8,52,100,5,72,12,96,28,36,12,112,19,30,20,36]⟩,⟨[Ya,Yc,Yb,Qv,Yg,Qo,Yi,Yv,Yd,Yz,YF,Vm,Qb6,Yl,YN,Qfw,Y0],[4,56,196,164,25,24,164,57,32,12,57,196,114,140,63,172,12]⟩,⟨[Ya,Yc,Yb,Qqg,Yx,Qv,Qo,Yi,Yv,Yd,Yz,YF,Qiz,Qb6,Yl,Y0,Qjy],[2,28,21,21,6,122,12,82,7,16,6,7,9,14,110,6,50]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Yg,Qo,Yi,Yv,Yd,Yz,YF,Qz5,Qb6,Yl,Qfw,Y0],[4,56,196,196,63,25,24,164,57,32,12,57,416,114,392,172,12]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Qv,Yg,Qo,Qd,Yt,Yv,Yd,Yz,YF,Yu,YN,Y0],[4,56,24,24,6,16,23,24,56,2,55,32,12,55,164,55,12]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Yg,Qo,Qg,Yi,Yv,Yd,Yh,YF,Qb6,Yl,Qfw,Y6],[2,22,86,86,27,11,15,175,79,24,16,3,24,48,175,71,175]⟩,⟨[Ya,Yc,Yb,Qqg,Qv,Yi,Yv,Yd,Ym,YF,YK,Qiz,Qb6,Yl,Y3,Y7,Qap],[8,72,69,69,88,28,3,64,20,3,16,69,6,40,48,68,24]⟩,⟨[Ya,Yc,Yb,Qqg,Qv,Yg,Qo,Yi,Yv,Yd,YF,YK,Qb6,Yl,Y3,Jq,Qap],[4,56,67,67,244,25,67,164,14,32,14,63,28,220,24,43,12]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Yg,Qo,Yi,Yv,Yd,YF,Qz5,Qb6,Yl,Qfw,Y3,Qap],[4,56,196,196,63,25,24,164,57,32,57,416,114,392,172,24,12]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Qv,Yg,Qo,Qd,Yt,Yv,Yd,YF,Yu,YN,Y3,Qap],[4,56,24,24,6,16,23,24,56,2,55,32,55,164,55,24,12]⟩]
private theorem B3:FQ.allOk 16 Un=true:=by decide +kernel
private abbrev Uo:List FQ.C:=[⟨[Ya,Yb,Wz,Qo,Yf,Qg,Yi,Yw,YP,Qbe,YG,Y1,YB,Jt,Qjy,QGp],[3,80,52,18,80,9,43,9,61,42,80,117,26,37,5,52]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Wz,Qo,Yv,Yd,Yh,Yr,YT,Yu,YG,Yl,YN],[2,22,36,2,1,21,15,26,16,3,26,11,79,8,44,15]⟩,⟨[Ya,QM,Yb,Yx,Qo,Yf,Yi,Yh,Yy,Yj,Qbe,YG,Y1,YE,QfW,QGp],[2,16,93,48,15,7,72,3,16,22,22,29,72,32,196,84]⟩,⟨[Ya,Qc,Bo,Wz,Qo,Yf,Bp,Yh,Yq,Bq,Ji,Br,Qdy,QDH,Qap,Bs,QDI],[4,46,52,1,57,34,13,33,12,17,66,33,156,34,78,19,26]⟩,⟨[Ya,Yb,Qqg,Ye,Wz,Qo,Qg,Yi,Yw,Yy,Js,Qbe,Y1,Jt,QCj,QGp,JT],[8,38,38,76,64,48,24,328,24,75,50,112,312,11,416,38,38]⟩,⟨[Ya,Yb,Yx,Qo,Yi,Yh,Yw,Yy,Yj,Qbe,Y1,YE,Jt,Qdy,Qap,QGp,JT],[8,134,73,63,313,15,76,76,85,82,282,67,12,88,82,153,55]⟩,⟨[Ya,QM,Yb,Ye,Wz,Qo,Yi,Yv,Yd,Yh,Yr,YT,Qbe,YG,Yl,YN],[8,1,57,4,84,60,316,25,64,12,25,44,88,32,176,60]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Qo,Yi,Yv,Yd,Yh,Yr,YT,Qiz,YG,Yl,YN],[8,88,144,87,4,60,316,25,64,12,25,44,84,32,176,60]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Wz,Qo,Yi,Yh,YP,Yj,YG,Y1,YN,Jt,JC],[8,88,150,131,4,90,60,316,12,69,19,19,48,60,5,38]⟩,⟨[Ya,QM,Yb,Ye,Wz,Qo,Yf,Yi,Yh,Yy,Yj,Qbe,Y1,YE,JC,Qv],[4,23,30,2,40,30,5,153,6,32,44,44,144,15,9,19]⟩,⟨[Ya,Yb,Qqg,Yg,Qo,Yf,Qg,Yd,YH,Jx,Yh,YG,Y1,BE,Qfw,Qap],[2,47,3,2,26,68,52,16,24,7,14,44,96,48,14,22]⟩,⟨[Ya,Yc,Yb,Qqg,Qo,Qd,Yt,Yf,Qg,Yi,Yd,JW,QgB,YK,Yl,YC,Yo],[4,56,24,24,24,97,25,72,152,92,32,32,8,38,92,32,12]⟩,⟨[Ya,Yc,Yb,Qqg,Qo,Qd,Yt,Yf,Qg,Yi,Yd,JH,QgB,YK,Yl,YC,Yo],[4,56,24,24,24,17,41,8,88,156,32,16,8,22,156,16,12]⟩,⟨[Ya,Yb,Qqg,Ye,Qo,Yt,Qg,Yi,Yv,Yd,Ym,Yq,Yr,Qbe,Yl,ZX,Yo],[24,12,7,92,200,20,96,60,5,144,56,12,5,188,80,112,48]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Wz,Qo,Yt,Yv,Yd,Yq,Yr,Qz5,Yu,Yl,ZX],[2,19,22,2,35,10,12,19,20,4,3,20,4,61,80,44]⟩,⟨[Ya,Yc,Yb,Qqg,Yg,Qo,Yf,Qg,Yi,Yv,Yd,Jx,JH,Qz5,Je,Yl,Yo],[2,28,41,41,12,12,28,12,54,14,16,29,14,110,12,110,6]⟩,⟨[Ya,Yc,Yb,Qqg,Yx,Qv,Qo,Qd,Yf,Qg,Yi,Yd,JW,Yl,YC,Qjy,Yo],[1,14,6,6,3,23,6,18,18,38,23,8,8,23,8,25,3]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Wz,Qo,Yf,Qg,Yi,Yd,Yr,YT,Yl,YC,Qjy,Yo],[12,168,168,59,76,96,72,268,508,224,96,109,56,224,109,76,36]⟩,⟨[Ya,Yc,Yb,Qqg,Yx,Qv,Yg,Qo,Yf,Qg,Yi,Yd,JH,Yl,YC,Qjy,Yo],[1,14,6,6,6,27,6,6,14,34,27,8,7,27,7,29,3]⟩,⟨[Ya,Yc,Yb,Ye,Wz,Qo,Qg,Yi,Yv,Yd,Ym,Yr,YT,Yl,YN,Qa,Yo],[52,724,240,103,410,314,312,1860,240,416,2,240,320,1280,385,242,156]⟩,⟨[Ya,QM,Yb,Ye,Wz,Qo,Yf,Qg,Yi,Ym,Yh,Yy,Yj,Qbe,Y1,YE,Yo],[10,20,30,6,21,83,115,40,20,18,5,80,30,94,20,15,20]⟩,⟨[Ya,Yc,Yb,Yx,Qv,Wz,Yg,Qo,Qg,Yv,Yr,YL,Qb6,YN,Qfw,Qa,Yo],[12,168,403,214,192,171,75,72,72,403,403,96,1804,403,1144,492,36]⟩]
private theorem B6:FQ.allOk 16 Uo=true:=by decide +kernel
private abbrev Up:List FQ.C:=[⟨[Ya,Yc,Yb,YY,Qo,Qg,YR,Yd,Yw,YU,QCj,Je,Vbd,YO,Jo,Qw,QlK,Qb6],[4,56,164,656,24,232,164,32,12,219,12,12,141,55,164,100,655,438]⟩,⟨[Ya,Yc,Yb,YY,Yg,Qo,Qg,YR,Yq,YU,YP,QCj,Je,YJ,J0,Qw,QlK,Qb6],[2,19,18,244,8,12,72,18,3,18,65,122,36,72,61,114,250,36]⟩,⟨[Ya,Yc,Yb,YY,QB,Yg,Qo,Yf,Qg,YR,Yd,YU,YK,YJ,Jo,YW,QoO,QlK],[4,56,73,72,12,5,24,146,232,73,32,73,43,220,18,12,40,121]⟩,⟨[Ya,Yc,Yb,YY,QB,Yg,Qo,Yf,Qg,YR,Yd,YU,YK,YJ,J0,YW,QoO,QlK],[8,112,137,216,132,73,48,274,572,137,118,137,149,548,54,24,62,305]⟩,⟨[Ya,Yb,YY,Ye,Yg,Qo,Yf,Qg,YR,Yd,YU,QCj,Qbe,YO,Jo,YW,Qw,QlK],[4,18,72,3,5,24,146,232,18,32,73,12,56,55,18,12,80,122]⟩,⟨[Ya,Yc,Yb,YY,Qo,Qg,YR,Yd,YU,QCj,Je,Qb6,YO,Jo,YW,Qw,Jq,QlK],[4,56,164,656,165,232,164,32,219,12,12,438,55,164,12,100,141,655]⟩,⟨[Ya,Yc,Yb,YY,Ye,Yg,Qo,Qg,YR,Yd,YU,QCj,Yu,YO,Jo,YW,Qw,QlK],[4,56,18,72,3,5,24,232,18,32,73,12,146,55,18,12,80,66]⟩,⟨[Ya,QM,Yc,Yb,QB,Qo,Yf,Qg,Yd,YH,Yk,Yp,YO,YW,Qw,J5,ZuV,JB],[4,20,56,36,88,18,163,156,32,19,36,76,36,12,76,76,1,6]⟩,⟨[Ya,QM,Yc,Yb,Ye,Qo,YM,Yf,Qg,YD,Yd,Yk,Yj,YO,YB,YW,Y8,Qap],[4,31,56,55,4,24,24,160,8,4,32,55,36,55,34,236,4,224]⟩,⟨[Ya,Yc,Yb,Ye,Qo,Yf,Qg,YD,Yd,Yk,Yj,Vm,YI,YO,YE,YW,Y8,Qap],[4,56,24,22,24,96,80,68,32,55,50,19,66,55,8,164,68,152]⟩,⟨[Ya,Yc,Qqg,QR,Y4,Ye,Yg,Qo,Qg,YD,Y9,Yd,Yh,Yz,Yr,Qz5,YI,Ja],[8,104,81,52,52,120,48,52,16,324,27,64,4,16,27,448,108,432]⟩,⟨[Ya,Yc,Yb,Qqg,Ye,Wz,Qo,Yf,Qg,YD,Yd,Yh,Yk,YP,Yj,Yp,YO,Y8],[6,66,103,58,48,58,45,161,180,76,1,9,45,47,19,38,45,38]⟩,⟨[Ya,Yc,Yb,Ye,Qo,YM,Qg,Ys,Yw,YX,Yk,Yy,Yj,Yu,Yp,YB,Y8,Qap],[2,28,12,2,12,12,4,12,8,16,12,32,18,82,46,17,2,2]⟩,⟨[Ya,QM,Yb,Yx,Wz,Qo,Yf,Qg,YD,Yh,Yk,Yy,Yj,Qbe,YO,YE,QfW,Y8],[10,138,184,14,81,75,363,360,32,15,90,80,110,110,90,47,436,32]⟩,⟨[Ya,Yc,Yb,QR,Y4,Qo,Yt,Y9,Yd,Yh,Yr,QgB,YK,YI,Ja,ZX,Bi],[2,22,13,2,2,15,91,26,16,3,26,260,176,13,104,320,79]⟩,⟨[Ya,Yc,QR,Y4,Ye,Yg,Qo,Yf,Qg,Y9,Yd,Yh,Yz,Yr,Qz5,YI,Ja],[2,26,13,13,30,12,13,81,4,27,16,1,4,27,112,27,108]⟩,⟨[Ya,Yc,Qqg,QR,Y4,Qv,Qo,YD,Y9,Yd,Yh,Yr,YT,YI,Ja,Jd,Qjy],[8,88,27,60,60,320,60,316,25,64,12,25,16,52,384,8,112]⟩,⟨[Ya,Yc,Yb,Yx,QB,Qo,Yf,Qg,YD,Ys,Yd,Yw,Yk,YP,Yj,Yp,YB,Qjy],[1,14,6,8,20,6,16,3,25,6,5,3,6,3,8,49,8,19]⟩,⟨[Ya,Yc,Yb,Yx,QB,Qo,Yf,YD,Ys,Yd,Yw,Yk,Yj,Qb6,Yp,YB,Jv,Qjy],[1,14,6,11,29,6,10,31,6,8,3,6,8,6,55,8,3,25]⟩,⟨[Ya,Yc,Yb,QB,Yg,Qo,Ys,Yw,YX,Yk,Yy,Yj,Yu,Yp,Jd,YB,Jv,Qjy],[2,28,12,2,12,12,12,6,15,12,31,28,82,40,2,28,6,2]⟩,⟨[Ya,Yc,Qqg,QR,Y4,Ye,Yg,Qo,Yf,Qg,Y9,Yd,Yz,Yr,YI,Ja,Y6,Qjy],[4,56,1,24,24,60,24,24,164,244,55,32,12,55,56,220,232,4]⟩,⟨[Ya,Yc,Yb,Yx,QB,Qo,Yf,Qg,YD,Ys,Yd,Yk,Yj,Qb6,Yp,YB,YW,Qjy],[1,14,6,11,26,6,10,3,31,6,8,6,8,6,55,8,3,25]⟩,⟨[Ya,Yc,Yb,Yg,Qo,Qg,Ys,YX,Yk,Yy,Yj,Yu,Yp,Jd,YB,YW,Qjy,Qap],[2,28,12,12,12,2,12,15,12,31,28,82,40,2,28,10,2,4]⟩,⟨[Ya,Yb,Ye,Qo,Yf,YD,Ys,Yd,YH,Yh,Yk,Js,Qbe,YG,Yp,YB,QGp],[4,82,2,30,70,88,30,32,9,6,30,37,44,52,208,30,96]⟩,⟨[Ya,QM,Yb,Ye,Qo,YM,YD,Ys,Yd,Ym,Yw,Yk,Yj,Qbe,YG,Yp,YB,Jv],[8,85,33,2,52,40,268,23,64,4,24,23,62,104,10,360,62,24]⟩,⟨[Ya,Yb,Ye,Qo,YM,YD,Ys,Yq,Yk,Yj,Qbe,Yp,YB,JF,Qdy,Jw,ZX,Qap],[15,18,61,90,44,293,18,46,18,28,72,493,28,64,17,77,77,47]⟩,⟨[Ya,QM,Yb,Ye,Qo,YD,Ys,Yd,YH,Ym,Yk,Yj,Qbe,YG,Yp,YB,YW,Qap],[8,85,33,2,52,268,23,64,40,4,23,142,104,10,360,62,48,24]⟩,⟨[Ya,Yb,Ye,Qo,Yf,Qg,YD,Ys,Yd,YH,Yw,Yk,Js,Qbe,YG,Yp,YE,QGp],[8,160,10,48,72,24,256,46,64,23,24,46,50,112,48,440,33,224]⟩,⟨[Ya,QM,Yc,Yb,Ye,Qo,YM,Qg,Ys,Yd,Yw,Yk,Yj,Yu,YG,Yp,YB,QGp],[12,94,168,170,15,72,76,36,165,96,36,165,97,492,5,660,99,4]⟩,⟨[Ya,Yc,Jz,Ye,Wz,Qo,Yf,Yi,Ju,JG,Yh,YP,Yl,YN,JS,Wj7,Zu0],[8,88,132,4,32,60,43,240,43,33,12,88,48,60,24,66,172]⟩,⟨[Ya,Jz,Wz,Qo,Yf,Qg,Ju,JG,Yz,YL,YT,Qbe,Yl,YN,JS,QgB,Wj7,Zu0],[16,76,52,96,637,48,57,19,48,440,100,224,16,152,312,80,38,228]⟩,⟨[Ya,QM,Jz,Qo,Yt,Yf,Yi,Ju,JG,Yz,YL,Qbe,Yl,Qdy,Qap,Bu,Wj7,Bv],[4,40,4,24,6,75,88,17,1,76,32,56,156,52,64,38,2,68]⟩]
private theorem B4:FQ.allOk 17 Up=true:=by decide +kernel
private abbrev Uq:List FQ.C:=[⟨[Ya,Yc,Yb,QR,Y4,Ye,Wz,Qo,Yt,Y9,Yh,Yr,YL,Yu,Ja,ZX,JV],[2,22,19,10,10,46,14,15,26,18,3,18,16,79,72,60,1]⟩,⟨[Ya,Yc,Yb,Ye,Wz,Qo,Ys,YH,Yh,Yk,Yy,Js,Yu,Yp,Jd,By,QGp],[6,66,54,3,17,45,54,11,9,54,48,33,224,36,45,13,44]⟩,⟨[Ya,Qc,Yc,Yb,Ye,Qo,YM,Qg,Ys,Yh,Yw,Yk,Yy,Yj,Yu,Yp,YB,JV],[2,7,33,20,2,13,12,4,19,1,4,19,16,16,81,76,16,1]⟩,⟨[Ya,Yc,Yb,Yx,Wz,Qo,Ys,Ym,Yh,Yk,Yy,Yj,Yu,Yp,YE,Qjy,QGp],[38,382,534,116,155,303,252,18,57,252,304,244,1231,1008,141,168,76]⟩,⟨[Ya,Yc,Yb,Ye,Wz,Qo,YD,Ys,Yd,Ym,Yh,Yk,Yj,Yp,YB,Y8,Qv],[78,758,267,14,505,635,2331,267,624,50,117,267,1068,3056,460,343,873]⟩,⟨[Ya,Yc,Yb,Ye,Qo,Yf,YD,Ys,Yh,Yk,Yy,Yj,Qiz,Yp,Jd,YE,Qv],[2,22,12,1,15,31,48,6,3,6,16,22,29,36,9,3,32]⟩,⟨[Ya,QM,Yc,Yb,Ye,Wz,Qo,Ys,Yh,Yk,Yy,Yj,Yu,Yp,Jd,YE,Qv],[2,12,22,24,1,29,15,18,3,18,16,22,79,36,9,3,32]⟩,⟨[Ya,QM,Yb,Ye,Qo,YM,Qg,YD,Ys,Yd,Yw,Yk,Yj,Qbe,Yp,YB,Qjy,Yo],[2,23,7,2,12,12,10,82,7,16,2,7,16,28,110,16,2,4]⟩,⟨[Ya,QM,Yb,Wz,Qo,Qg,YD,Ys,Yd,Ym,Yh,Yk,Yj,Qbe,Yp,YE,Qjy,Yo],[2,9,11,6,16,8,36,3,16,3,1,3,8,20,48,4,2,4]⟩,⟨[Ya,QM,Yc,Yb,Ye,Wz,Qo,YM,Qg,Ys,Yd,Yw,Yk,Yj,Yu,Yp,YB,Yo],[4,30,56,55,7,1,24,25,20,55,32,4,55,31,164,220,31,8]⟩,⟨[Ya,QM,Yc,Yb,Ye,Wz,Qo,YM,Qg,Ys,Yd,Yq,Yk,Yj,Yu,Yp,YE,Yo],[2,13,25,39,3,14,12,4,8,25,12,1,25,14,75,100,7,4]⟩,⟨[Ya,Yc,Yb,Ye,Yg,Qo,Qg,Ys,Yh,Yk,Yy,Yj,Yu,Yp,YB,JF,Yo],[2,26,13,3,12,13,8,13,1,13,28,27,81,76,27,12,4]⟩,⟨[Ya,Yc,Yb,Wz,Yg,Qo,Qg,Ys,Jx,Yh,Yk,Yy,Yj,Yu,Yp,YE,JF,Yo],[2,26,32,17,2,13,8,14,2,1,14,26,18,81,76,9,10,4]⟩]
private theorem B8:FQ.allOk 17 Uq=true:=by decide +kernel
private abbrev Ur:List FQ.C:=[⟨[Ya,Yc,Yb,QO,YY,Yx,QB,Qo,JE,Jj,Yd,Yh,Yk,Yj,YI,Jk,YE,Qjy],[8,88,5,55,55,24,224,60,316,25,64,12,25,32,52,416,16,112]⟩]
private theorem UB:FQ.allOk 18 Ur=true:=by decide +kernel
private abbrev Us:List FQ.C:=[⟨[Ya,Yb,QO,Yx,Qo,JE,Jj,Yd,Ym,JR,Yq,Yk,Yj,Qbe,YG,Jk,YE,Qsm,QGp],[286,1347,868,21,2044,4020,215,572,328,217,429,215,648,2061,236,4880,448,434,496]⟩,⟨[Ya,Yc,Yb,QO,Ye,Qo,YM,Jj,Yd,JR,Yq,Yk,Yj,Yu,Jk,YE,Qsm,QGp],[2,19,32,8,1,12,5,20,4,2,3,20,6,63,80,6,4,12]⟩,⟨[Ya,QM,Yb,YY,Yx,QB,Qo,Qg,JE,Jj,JU,Yw,Yk,Yy,Yj,Qbe,Jk,YB,ZdO,Bt],[4,253,29,96,92,12,24,12,140,29,24,12,29,32,180,56,156,130,48,100]⟩,⟨[Ya,Yc,Yb,YY,Ye,Qo,YM,Jj,YH,JU,Yh,Yk,Yy,Yu,Jk,Bw,ZdO,QGp,Bx],[8,88,8,28,4,60,44,72,1,7,12,72,64,309,48,60,14,4,64]⟩]
private theorem Uf:FQ.allOk 19 Us=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 9067500 in
theorem companionFrame53_6 {k l s a d o Z i b t R H T v g e m C W:ℤ}
  (a1:0 ≤ i)
  (d9:0≤b)
  (n:0 ≤ i-b)
  (f:0 ≤ -i+e)
  (J:0≤1-e)
  (b8:0≤H)
  (a4:0≤1-i-H)
  (a8:0 ≤ -2*d+o)
  (y:0≤1+2*d-o)
  (V:0≤g)
  (Q:0≤a)
  (G:0 ≤ -a-2*d+3*o+i)
  (c:0≤Z)
  (b9:0 ≤ m)
  (U:0≤2*o+4*g-m)
  (E:0≤k+2*i-m)
  (u:0≤t)
  (z:0≤k+3*i+T)
  (c0:0≤1+4*R-e+C)
  (F:0≤1+4*T+C)
  (p:0 ≤ -l+2*s-o)
  (b0:0≤2*a+2*i+4*R+m)
  (d4:0≤k+2*i)
  (e0:0≤1+2*d+i)
  (a3:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (e1:0 ≤ -k+2*a-4*H+2*W)
  (d3:0≤k-2*a+4*H-2*W)
  (L:0≤k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (a5:0≤7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (N:0≤1+t+v-g)
  (a7:0 ≤ -s∨0≤l-2*s+o)
  (a0:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (q:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (D:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (x:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (w:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (S:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (h:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (c3:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (P:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (j:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (r:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (b2:0≤l+o+2*T+2*g∨0 ≤ -2*t-2*R+2*T+2*g)
  (b4:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (b5:0 ≤ -g∨0 ≤ -t)
  (c8:0 ≤ -2-v∨0≤v)
  (K:0 ≤ -s∨0 ≤ -1+s)
  (A:0 ≤ -1+t-g∨0 ≤ -1-t+g∨0≤t+v-g)
  (O:0 ≤ -1-d∨0≤d)
  (b3:0 ≤ -o∨0 ≤ -1+o)
  (b6:0 ≤ -s+d∨0 ≤ -1+s-d)
  (a9:0 ≤ -R+T∨0 ≤ -4+R-T)
  (a2:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (c1:0 ≤ -2-k∨0≤k)
  (c7:0 ≤ -g∨0 ≤ -1+g)
  (c2:0 ≤ -k∨0 ≤ -2+k)
  (M:0 ≤ -d∨0 ≤ -1+d)
  (a6:0 ≤ -i∨0 ≤ -1+i)
  (c5:0 ≤ -m∨0 ≤ -1+m)
  (c6:0 ≤ -b∨0 ≤ -1+b)
  (d5:0 ≤ -2+k-2*i∨0 ≤ -k+2*i)
  (c9:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (d6:0 ≤ -2-k-2*T∨0≤k+2*T)
  (I:0 ≤ -v∨0 ≤ -2+v)
  (d7:0 ≤ -2*d∨0 ≤ -2+2*d)
  (b7:0 ≤ -a+2*o+Z∨0 ≤ -2+a-2*o-Z)
  (d0:0 ≤ -2*s+a-Z∨0 ≤ -2+2*s-a+Z)
  (c4:0 ≤ -W∨0 ≤ -1+W)
  (b1:0 ≤ -1-R∨0≤R)
  (d1:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (d8:0 ≤ -2+2*a-v∨0 ≤ -2*a+v)
  (d2:0 ≤ -4+R-T-4*g∨0 ≤ -R+T+4*g) :
    0≤41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v:=by
 by_contra! hneg
 have hc:41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v ≤ -1:=by clear * - hneg; omega
 rcases K with K|K
 ·rcases O with O|O;exact FQ.f12 Ua 0 hc n Q G c b9 E p e0 a5 K O;exact FQ.f12 Ua 1 hc a1 n Q G c b9 E p a5 K O
 ·rcases j with j|j|j
  ·exact FQ.f1 B9 0 j K
  ·rcases r with r|r|r
   ·exact FQ.f1 B9 0 r K
   ·rcases q with q|q
    ·rcases O with O|O
     ·exact FQ.f14 B7 0 hc n f J y G c E u p b0 a5 j K O
     ·rcases A with A|A|A
      ·exact jf16 B3 0 hc n f y V G c E c0 p d4 N q j r A O
      {rcases D with D|D;{rcases a7 with a7|a7;{exact FQ.f1 B9 0 a7 K};{rcases c5 with c5|c5;{rcases w with w|w|w;{rcases b6 with b6|b6;{exact FQ.f14 B7 1 hc a1 n c u p d4 N q D r K A b6 c5};{exact FQ.f6 Ub 0 f y a7 D w b6}};{exact FQ.f2 Ud 0 u w.1 A};{rcases a6 with a6|a6;{rcases b6 with b6|b6;{exact FQ.f14 B7 2 hc a1 n c u p d4 N q w.1 w.2 r K b6 c5};{exact FQ.f5 UC 0 y a7 D b6 a6}};{rcases c6 with c6|c6;{exact jf16 B3 1 hc f y c b9 E u c0 N a7 q D j A O a6 c6};{rcases c3 with c3|c3|c3|c3|c3;{exact FQ.f1 B9 0 c3 c6};{exact FQ.f7 Uh 0 f J u b0 c3 j K c5};{rcases b4 with b4|b4;{exact jf17 B4 0 hc n f a4 c u c0 p N q w.1 w.2 c3 r b4 O a6 c5};{exact jf17 B4 1 hc n f a4 G c u c0 a5 q D w.1 w.2 j b4 O a6 c5}};{exact jf16 B3 2 hc n f y c u c0 N a7 q D c3 j A O a6 c5};{exact FQ.f3 Ug 0 u c3 j K}}}}};{exact jf16 B3 3 hc n f y c E u c0 N a7 q D j r A O c5}}};{exact FQ.f15 B5 0 hc n f J G c E u a3 L N q D r A O}}
      {rcases c2 with c2|c2;{rcases a6 with a6|a6;{rcases b6 with b6|b6;{exact FQ.f14 B7 3 hc a1 n a8 V c E u p d4 q r K A b6};{exact FQ.f9 UE 0 y G E u q r b6 c2 a6}};{rcases a2 with a2|a2;{exact FQ.f15 B5 1 hc n f b9 E u c0 p b0 a3 a5 q j O a2 a6};{rcases b3 with b3|b3;{exact FQ.f6 Ub 1 f J G c O b3 a2};{rcases w with w|w|w;{exact FQ.f2 Ud 1 f w a6};{rcases b4 with b4|b4;{exact jf17 B4 2 hc n f a4 V G c E u c0 p q w.2 j b4 A b3 a6};{exact jf17 B4 3 hc n f a4 V G c E u c0 p q w.2 j b4 A b3 a6}};{rcases b4 with b4|b4;{rcases h with h|h|h;{exact jf17 B4 4 hc f a4 y G c E u c0 p q w.1 h r b4 A O a6};{exact jf17 B4 5 hc n f a4 c u c0 p q w.1 w.2 h r b4 A O a2 a6};{exact jf17 B4 6 hc n f a4 y G c u c0 p q w.1 h r b4 A O a6}};{exact FQ.f15 B5 2 hc n a4 y G c E u p q w.1 r b4 A O a6}}}}}};{exact FQ.f14 B7 4 hc a1 n y V G c E u p q r A O c2}}
    {rcases c8 with c8|c8;{exact jf16 B3 4 hc n f y V c U E c0 b0 L a5 N q j r c8};{rcases d0 with d0|d0;{rcases O with O|O;{exact FQ.f14 B7 5 hc n f y G c E u p q r c8 K O d0};{exact FQ.f14 B7 6 hc a1 n f G c E u p q r c8 K O d0}};{rcases O with O|O;{exact FQ.f14 B7 7 hc n f J y G E u p b0 a5 j K O d0};{exact FQ.f15 B5 3 hc n f y G c E u p b0 q j r c8 O d0}}}}
   {rcases c6 with c6|c6;{exact FQ.f15 B5 4 hc f J y G c E u z p b0 a5 j r K c6};{rcases b3 with b3|b3;{rcases a2 with a2|a2;{exact FQ.f15 B5 5 hc n f J y E u z p b0 a3 L j r K a2};{rcases D with D|D;{exact FQ.f13 Ue 0 hc n f J G c z L D r K b3 a2};{rcases w with w|w|w;{exact FQ.f3 Ug 1 n f w c6};{exact FQ.f6 Ub 2 f J G c w.2 b3 a2};{exact jf16 B3 5 hc n f J y G c E u z b0 N D w.1 j r a2}}}};{exact jf16 B3 6 hc n f J y G c U E u z p b0 N j r b3}}}
  ·rcases I with I|I
   ·rcases r with r|r|r
    ·exact FQ.f1 B9 0 r K
    ·rcases q with q|q
     {rcases O with O|O;{exact jf16 B3 7 hc n f J y G c U E F p a5 q j K O};{rcases h with h|h|h;{exact FQ.f15 B5 6 hc a1 V G c E u z p L q h j r K O};{rcases w with w|w|w;{exact jf16 B3 8 hc n f V G c u z p L q w h j r K O};{rcases a2 with a2|a2;{exact FQ.f14 B7 8 hc n f J a8 b9 E u a5 q r K O a2 I};{exact jf16 B3 9 hc n f J V G c u z p L q w.2 h j r a2}};{exact jf16 B3 10 hc n f J c u z p L q w.1 w.2 h j r K O}};{exact jf16 B3 11 hc n f J V G c b9 u z p N q h j r O}}}
     ·rcases a7 with a7|a7
      ·exact FQ.f1 B9 0 a7 K
      ·rcases P with P|P
       {rcases w with w|w|w;{rcases c2 with c2|c2;{exact FQ.f7 Uh 1 f E u q w r K c2};{rcases A with A|A|A;{exact FQ.f15 B5 7 hc n f y V c U E p L N q w P r A};{exact jf16 B3 12 hc n f y G c u z F p L N q w P j A};{rcases O with O|O;{exact FQ.f14 B7 9 hc a1 d9 y G c p L q w P r O c2 I};{rcases a9 with a9|a9;{rcases b7 with b7|b7;{exact jf17 B4 7 hc a1 n f V c E u p b0 q j r A O a9 c2 b7};{exact FQ.f6 Ub 3 f y G c w b7}};{rcases x with x|x;{exact FQ.f15 B5 8 hc a1 n f y c E u p q x P r A c2 I};{rcases B with B|B;{exact jf17 B4 8 hc a1 n f y c U E u z p q x.2 r B A a9 I};{exact jf17 B4 9 hc n f y c E u z p q x.2 w P r B A a9 I}}}}}}};{rcases A with A|A|A;{exact jf16 B3 13 hc n f b8 a4 V c U E p a5 N q w.2 P r A};{exact FQ.f2 Ud 0 u w.1 A};{exact jf16 B3 14 hc n f b8 a4 c U E u p q w.1 w.2 P r K A}};{exact jf17 B4 10 hc n J b8 a4 y G c u z F p L N q w.1 P j}}
       {rcases a9 with a9|a9;{exact jf16 B3 15 hc a1 n f y V c U E p b0 L P j K a9};{rcases d6 with d6|d6;{rcases x with x|x;{rcases w with w|w|w;{exact jf16 B3 16 hc d9 f y V c E z p L q x w j r d6 I};{exact FQ.f15 B5 9 hc n f J Q c E u p L q x w.1 w.2 P r};{exact jf16 B3 17 hc n f J y Q c z F p L q x w.1 P j}};{rcases D with D|D;{exact jf17 B4 11 hc n f J y Q c E u z p L q D x.2 j r a9};{rcases B with B|B;{rcases h with h|h|h;{rcases b7 with b7|b7;{exact FQ.f15 B5 10 hc a1 G c u z p N D x.2 h j B a9 I b7};{exact FQ.f15 B5 11 hc y G c u z p N D x.2 h j B a9 I b7}};{exact FQ.f4 Uc 0 f Q h P};{exact jf17 B4 12 hc n f y c U u F N a7 q D x.2 h j B a9 I}};{rcases h with h|h|h;{rcases b5 with b5|b5;{exact jf17 B4 13 hc a1 f a8 Q c E u z L q D x.2 h r B b5 a9};{exact jf16 B3 18 hc f a8 Q c E z L a5 a7 D x.2 h B b5 a9 I}};{exact FQ.f4 Uc 0 f Q h P};{exact jf16 B3 19 hc n f J y Q c U L a7 q D x.2 h r B I}}}}};{exact jf16 B3 20 hc a1 n f y V Q c U p L q j r K d6 I}}}
    ·rcases q with q|q
     {rcases h with h|h|h;{rcases A with A|A|A;{exact FQ.f15 B5 12 hc V c U E z F p a3 N q h j r K A};{exact jf16 B3 21 hc f J y G c E u z F a5 q h j K A I};{exact FQ.f15 B5 13 hc a8 c U E z F p a3 q h j r K A I}};{rcases A with A|A|A;{rcases S with S|S|S;{exact jf16 B3 22 hc f J V c U z F p a3 N q S h r K A};{rcases w with w|w|w;{exact jf16 B3 23 hc n f V G c z F p N q w h j r K A};{rcases M with M|M;{rcases a2 with a2|a2;{exact FQ.f12 Ua 2 hc n f J p a3 a5 w.2 S K a2 M};{exact FQ.f6 Ub 4 f J G c w.2 a2 M}};{exact jf16 B3 24 hc n f J a8 V c z F p N q S h j A M}};{exact jf16 B3 25 hc n f J y G c z F p N q w.1 h j K A}};{exact jf16 B3 26 hc n f J y V G c b9 U F p N q S r A}};{exact jf16 B3 27 hc n f J y G c u z F p L q h j K A};{rcases S with S|S|S;{exact FQ.f15 B5 14 hc a8 Q c U z F p a3 q S h r K A I};{rcases a6 with a6|a6;{exact FQ.f15 B5 15 hc n a8 V G c z F p q h r K A a6 I};{rcases w with w|w|w;{exact FQ.f2 Ud 1 f w a6};{rcases a2 with a2|a2;{exact jf16 B3 28 hc n f J V z F p a3 q w.2 S h j A a2 I};{exact jf16 B3 29 hc n f J V G c z F p q w.2 h j A a2 I}};{exact jf16 B3 30 hc n f J y G c z F p q w.1 h j K A I}}};{exact jf16 B3 31 hc n f J y V G c b9 U F p q S r A I}}};{exact FQ.f15 B5 16 hc n f J y G c b9 z F p a5 q h r}}
     ·rcases P with P|P
      ·rcases a7 with a7|a7
       ·exact FQ.f1 B9 0 a7 K
       ·rcases M with M|M
        {rcases w with w|w|w;{rcases b3 with b3|b3;{exact FQ.f12 Ua 3 hc n f y G c p a3 L w K b3};{rcases D with D|D;{exact FQ.f13 Ue 1 hc n f Q c z a3 L D w r K M};{rcases A with A|A|A;{exact FQ.f15 B5 17 hc n f y c U E z N a7 D w P r A b3};{exact FQ.f15 B5 18 hc n f y G c u z p L D w P j A M};{exact FQ.f15 B5 19 hc n f y c U E z a7 D w P r A b3 I}}}};{rcases c9 with c9|c9;{rcases d8 with d8|d8;{rcases a2 with a2|a2;{rcases S with S|S|S;{exact FQ.f12 Ua 4 hc V c p a3 N w.2 S a2 M c9 d8};{exact FQ.f14 B7 10 hc n b8 a4 V z p a3 a5 w.2 S j a2 M};{exact FQ.f3 Ug 2 b9 S c9}};{exact FQ.f6 Ub 5 b8 a4 G c w.2 a2 M}};{exact FQ.f12 Ua 5 hc f J c u p a3 w.2 K M c9 I d8}};{exact jf17 B4 14 hc n f b8 a4 c U F p L q w.1 w.2 P j M c9}};{exact jf17 B4 15 hc n b8 a4 y G c E u F p L N q w.1 P j}}
        {rcases x with x|x;{exact jf17 B4 16 hc n J b8 a4 V c z F p L q x P j r M};{rcases B with B|B;{rcases D with D|D;{exact jf17 B4 17 hc n f a8 V c E u z F p N q D x.2 j B M};{rcases A with A|A|A;{rcases h with h|h|h;{exact FQ.f15 B5 20 hc a1 V c U z p N D x.2 h j r B A M};{exact jf17 B4 18 hc n f a8 V c E z F p N q x.2 h j B A M};{exact jf17 B4 19 hc n f V G c F N a7 q D x.2 h j r B A M}};{exact jf17 B4 20 hc n J b8 a4 y G c E u F p N q P j A M};{rcases h with h|h|h;{exact FQ.f15 B5 21 hc a1 c U u z p D x.2 h j r B A M I};{exact jf17 B4 21 hc n f a8 V c E u z F p q x.2 h j B A M};{exact jf17 B4 22 hc n f G c u F a7 q D x.2 h j r B A M I}}}};{exact FQ.f18 UB 0 hc n f b8 a4 a8 V c z F p L q x.2 P j B M}}}
      ·rcases b2 with b2|b2
       ·rcases b1 with b1|b1
        ·rcases c4 with c4|c4
         {rcases h with h|h|h;{rcases B with B|B;{rcases x with x|x;{exact jf17 B4 23 hc f y c E z F p b0 L q x h P j B b1};{rcases A with A|A|A;{exact jf17 B4 24 hc a1 f y c U z F p a3 N q x.2 h P j B A};{rcases b5 with b5|b5;{exact FQ.f2 Ud 0 u b5 A};{rcases M with M|M;{exact jf17 B4 25 hc f y c U z F a5 q x.2 h j B b2 b5 A M I};{rcases D with D|D;{exact jf16 B6 0 hc f Q c E u z N D h P j B b2 M b1};{rcases b7 with b7|b7;{exact FQ.f15 B5 22 hc a1 c U u z a5 N D x.2 h j B b2 A b7};{exact FQ.f15 B5 23 hc f y c U u z p N D h P j M b7}}}}};{exact jf17 B4 26 hc a1 f y c z F p b0 a3 q x.2 h P j B A I}}};{rcases x with x|x;{exact jf17 B4 27 hc f y c E u z F p b0 N q x h P j B b1};{exact FQ.f19 Uf 0 hc f b8 a8 c z F p a3 e1 a5 q x.2 h P j B c4 b1}}};{exact FQ.f4 Uc 0 f Q h P};{rcases x with x|x;{exact jf16 B6 1 hc n f J y Q c F p L q x h P j r};{rcases B with B|B;{exact jf17 B4 28 hc a1 n f y c U u F p N q x.2 h P j B b1};{exact FQ.f19 Uf 1 hc n f b8 y c U F p e1 a5 q x.2 h j B c4 b1}}}}
         {rcases D with D|D;{exact jf17 B4 29 hc n a4 y Q c E z b0 d3 L D j r b2 c4 b1};{rcases h with h|h|h;{rcases c7 with c7|c7;{rcases x with x|x;{exact jf17 B4 30 hc a4 Q c E u b0 d3 N D x h j r b2 c7 c4 b1};{rcases B with B|B;{exact FQ.f8 UD 0 a1 f a8 x.2 P B c7};{exact jf16 B6 2 hc a1 f a8 c E z L D x.2 h P j B c7 b1}}};{rcases b5 with b5|b5;{exact FQ.f1 B9 0 b5 c7};{rcases d7 with d7|d7;{exact jf16 B6 3 hc d9 a4 Q c E d3 L a5 D j b2 b5 c7 I d7 c4};{rcases d2 with d2|d2;{rcases x with x|x;{exact jf16 B6 4 hc f J y Q c u z N D x h j b2 c7 b1 d2};{rcases B with B|B;{exact FQ.f19 Uf 2 hc a1 f a4 a8 V c u z F d3 N q D x.2 h j B c4 d2};{exact jf16 B6 5 hc f a8 c z L N D x.2 h j B b2 b5 I b1 d2}}};{exact jf17 B4 31 hc a1 a4 c U E z b0 d3 N D h j b5 I d7 c4 d2}}}}};{exact FQ.f4 Uc 0 f Q h P};{rcases d1 with d1|d1;{exact FQ.f19 Uf 3 hc n f a4 y c U F b0 d3 L q D h j r c4 b1 d1};{rcases M with M|M;{exact jf17 B8 0 hc n f b8 a4 y Q c U F L q D h j M d1};{rcases d5 with d5|d5;{rcases x with x|x;{exact jf17 B8 1 hc n f y Q c F b0 L q D x h j r d5 b1};{rcases B with B|B;{exact jf17 B8 2 hc d9 n f y c U u F L N q D x.2 h j B d1};{exact jf17 B8 3 hc n f a8 Q c F a3 L q D x.2 h j B M b1}}};{exact FQ.f6 Ub 6 f b8 a4 Q h d5 d1}}}}}}
        {rcases x with x|x;{rcases S with S|S|S;{exact jf16 B6 6 hc a1 f y Q c z F p L q x S P j r};{exact jf16 B6 7 hc n f J y c z F p L q x S P j r};{exact jf16 B6 1 hc n f J y Q c F p L q x S P j r}};{rcases a9 with a9|a9;{exact FQ.f4 Uc 1 V j K a9 b1};{rcases B with B|B;{exact jf17 B8 4 hc n f y Q c z F p a3 L q x.2 j B a9 b1};{rcases D with D|D;{exact jf16 B6 8 hc n f J y Q c z L D x.2 P j r b2 a9};{rcases S with S|S|S;{exact jf16 B6 9 hc a1 f y Q c E z L D x.2 S j B a9 b1};{exact jf17 B8 5 hc n f y c E z F L q D x.2 S j r B b1};{exact jf17 B8 6 hc a1 n f y Q c F L q D x.2 S j r B b1}}}}}}
       ·exact jf16 B6 10 hc f J G c E u p b0 e0 L P j b2 K I
   ·rcases r with r|r|r
    ·exact FQ.f1 B9 0 r K
    {rcases M with M|M;{rcases w with w|w|w;{exact FQ.f12 Ua 6 hc n f y G c u p a3 a5 w M I};{rcases a0 with a0|a0|a0;{exact jf16 B6 11 hc n f J c b9 U E u z p a0 w.1 w.2 j r I};{exact FQ.f15 B5 24 hc n f J Q c U u p d4 a0 w.1 w.2 r M I};{exact jf16 B6 12 hc n f J c b9 U E u z p a0 w.1 w.2 j r I}};{rcases a0 with a0|a0|a0;{exact FQ.f15 B5 25 hc n f J y G c u z F p a0 w.1 j K I};{rcases h with h|h|h;{exact jf16 B6 13 hc f J y c U u z F p a3 a5 a0 h j M I};{exact FQ.f7 Uh 2 f J F a0 w.1 h j K};{exact jf16 B6 14 hc n f J y Q c U F p a5 a0 w.1 h j M}};{exact jf16 B6 15 hc n f J G c E u z F p e0 a0 w.1 w.2 j I}}};{rcases a0 with a0|a0|a0;{exact jf16 B6 16 hc n f J a8 V c b9 E u z p a0 j r M I};{rcases x with x|x;{exact jf16 B6 17 hc n f J y Q c E u z p a0 x j r M I};{rcases h with h|h|h;{rcases B with B|B;{exact jf17 B8 7 hc a1 f y c U u z F p N a0 x.2 h j B M I};{exact jf17 B8 8 hc a1 f Q c u z F p a3 L a0 x.2 h j B M I}};{exact FQ.f14 B7 11 hc n f J a8 Q c E u p a0 h r M I};{rcases B with B|B;{exact jf17 B8 9 hc a1 n f y Q c U u F p N a0 x.2 h j B I};{exact jf17 B8 10 hc a1 n f y Q c U u F p a5 a0 x.2 h j B I}}}};{exact jf16 B6 18 hc n f J a8 V G c E u z p a0 j r M I}}}
    {rcases c1 with c1|c1;{rcases S with S|S|S;{exact FQ.f13 Ue 2 hc f J y Q c u z p a3 S r c1 I};{exact FQ.f13 Ue 3 hc n f J G c u z p S r K c1 I};{exact FQ.f4 Uc 2 f J b9 S c1}};{rcases a0 with a0|a0|a0;{exact FQ.f13 Ue 4 hc n a8 G c u z F p a0 r K c1 I};{rcases x with x|x;{exact jf16 B6 19 hc n f y Q c u z F p a3 a0 x j r c1 I};{rcases b2 with b2|b2;{rcases D with D|D;{exact FQ.f12 Ua 7 hc n y Q c u z a3 D r K c1 I};{rcases h with h|h|h;{rcases B with B|B;{exact FQ.f15 B5 26 hc a1 y c U u z a5 D x.2 h j B b2 I};{exact jf16 B6 20 hc a1 f y Q c E u z a3 L D x.2 h j B I}};{exact jf16 B6 21 hc n f a8 V Q G c u F a0 D h r K c1 I};{rcases B with B|B;{exact jf17 B8 11 hc n f y G c u F L a0 D x.2 h j B b2 I};{exact jf17 B8 12 hc n f Q G c u F e0 L a0 D x.2 h j B b2 I}}}};{exact FQ.f15 B5 27 hc n y G c u z p b0 a3 x.2 j r b2 c1 I}}};{exact FQ.f14 B7 12 hc n y G c E u z F p a3 a0 r c1 I}}}
