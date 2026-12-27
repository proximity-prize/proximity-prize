import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
open ProximityPrize.SubmissionBinaryLower.JCells73
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → jf1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → jf13
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → jf14
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → jf15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → jf16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → jf17
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → jf18
open ProximityPrize.SubmissionBinaryLower.FQ renaming f19 → jf19
namespace ProximityPrize.SubmissionBinaryLower
private def Yf:FQ.R:=.le Qn (.add (.add ZV1 Qe6) Q5)
private def Yl:FQ.R:=.le Qn (.add (.sub (.sub (.add QF VE) QW) XT) VS)
private def B5:FQ.R:=.le Qn (.add QnL VK)
private def Yem:FQ.R:=.le Qn ZV0
private def Ya:FQ.R:=.le (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 QF) Q3) QSu) ZgH) QGN) Qe6) QCI) ZVF) (.mul 28 Q8)) Z3
private def Yp:FQ.R:=.le Qn (.sub Xhi QS)
private def Jh:FQ.R:=.le Qn (.add (.add WkR Qb3) QS)
private def YF:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub QAg WGL) Qg4) QGN) Z9) QQ) QW9) Vj)
private def YA:FQ.R:=.le Qn (.add (.sub (.add (.add (.sub Qil Qcz) VE) XK) QfM) (.mul 12 Q5))
private def Yx:FQ.R:=.le Qn (.add (.sub (.sub Zn QP) QK) XL)
private def Rk:FQ.R:=.le Qn (.add QpZ VK)
private def YnQ:FQ.R:=.le Qn (.add (.sub XMk QP) QK)
private def Ys:FQ.R:=.le (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 Q9) Q3) (.mul 6 QQ)) ZyT) WbR) Qhn) Wlt) ZVF) (.mul 28 Q4)) Z3
private def YB:FQ.R:=.le Qn (.sub QND QK)
private def Yy:FQ.R:=.le Qn (.add (.add (.sub QrF VE) Qhn) Q5)
private def Rn:FQ.R:=.le Qn (.add ZfE QP)
private def YV:FQ.R:=.le Qn (.sub (.add QpZ Vc) QH)
private def Y5:FQ.R:=.le Qn (.add (.sub (.sub (.add Q3 Vp) QH) Z9) V5)
private def Kr:FQ.R:=.le Qn (.add (.sub (.sub Zn QS) QP) Vj)
private def RD:FQ.R:=.le Qn (.add (.add WbE Z9) XI)
private def Ydq:FQ.R:=.le Qn (.add (.sub WrW QcX) QcU)
private def Yn9:FQ.R:=.le Qn (.add Q7l QP)
private def YC:FQ.R:=.le (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 QF) Q3) QSu) ZyT) WbR) Qhn) QCI) ZVF) (.mul 28 Q8)) Z3
private def Yq:FQ.R:=.le Qn (.sub QND QT)
private def JH:FQ.R:=.le Qn (.sub (.add QpZ VS) QH)
private def Ji:FQ.R:=.le Qn (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub W3n Q3) VS) Qje) Qg4) XK) QQ) WRb) Zgv) QW) Qpp)
private def BG:FQ.R:=.le Qn (.sub (.add WkW XI) Q0)
private def Ycd:FQ.R:=.le Qn (.add XL4 Q0)
private def Bu:FQ.R:=.le Qn (.add (.add WbE Z9) XB)
private def Ydx:FQ.R:=.le Qn (.add (.sub Zhh Qb3) Qc4)
private def Ud:FQ.R:=.le Qn (.sub QnL Vc)
private def YoI:FQ.R:=.le Qn (.sub (.add Qcn QK) Q8)
private def YoL:FQ.R:=.le Qn (.add Vpz Vp)
private def YoN:FQ.R:=.le Qn (.add WkW QH)
private def YoT:FQ.R:=.le Qn (.add Qme QJ)
private def YdF:FQ.R:=.le Qn WHd
private def Yd:FQ.R:=.le (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 QQ) QF) (.mul 6 Q8)) ZgH) QGN) Qe6) Zgv) ZVF) (.mul 28 QS)) Z3
private def Yu:FQ.R:=.le Qn (.sub Xhl QP)
private def J1:FQ.R:=.le Qn (.add XLN Q0)
private def Yr:FQ.R:=.le Qn (.add (.sub (.sub Zn QK) QT) XI)
private def Bo:FQ.R:=.le Qn (.add (.sub QF XL) QW)
private def UV:FQ.R:=.le Qn (.sub (.add QFa XB) Q0)
private def Ru:FQ.R:=.le Qn (.add (.sub Wx6 QbQ) Q0)
private def J8:FQ.R:=.le Qn ZTG
private def Jb:FQ.R:=.le Qn (.add (.sub Qcn QK) QT)
private def Ypz:FQ.R:=.le Qn (.sub WGj QI)
private def YK:FQ.R:=.le Qn (.add (.add QQ QgN) QT)
private def J3:FQ.R:=.le Qn (.add (.sub QNC QT) XI)
private def JD:FQ.R:=.le Qn (.sub (.add QFk Qb3) Q0)
private def BU:FQ.R:=.le Qn (.add (.add QZ8 XT) ZL)
private def JJ:FQ.R:=.le Qn (.add XLM Q0)
private def Yo:FQ.R:=.le Qn (.sub (.add QnL XL) QW)
private def Yho:FQ.R:=.le Qn (.add (.sub (.sub Zn QP) QK) XI)
private def Re:FQ.R:=.le Qn (.sub QFa Q0)
private def Yd0:FQ.R:=.le Qn (.add (.sub Wgq Qb3) Qc4)
private def Yqc:FQ.R:=.le Qn (.sub (.add Z9 QP) QK)
private def YR:FQ.R:=.le Qn (.add (.sub Qcn QP) QK)
private def Jz:FQ.R:=.le Qn (.add (.add WkR QcU) QP)
private def Yh:FQ.R:=.le Qn (.sub Xhi Q4)
private def JA:FQ.R:=.le Qn (.add (.sub Xgo QI) QT)
private def Yc:FQ.R:=.le Qn (.add (.sub (.sub Zn QS) QP) XL)
private def Kb:FQ.R:=.le Qn (.add Xkm QW)
private def YhN:FQ.R:=.le Qn (.sub (.add WGl Vj) QT)
private def Bx:FQ.R:=.le Qn (.add (.sub WHl QcX) QcU)
private def Yq2:FQ.R:=.le Qn (.sub (.add Z9 QS) QP)
private def YZ:FQ.R:=.le Qn (.add (.sub Qcn QS) QP)
private def Y4:FQ.R:=.le Qn (.add (.sub (.add (.add (.sub Qnw Qfu) VE) XK) Qft) (.mul 12 Q5))
private def Yg:FQ.R:=.le (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 Q9) QF) (.mul 6 QQ)) ZgH) QGN) Qe6) Wlt) ZVF) (.mul 28 Q4)) Z3
private def Yt:FQ.R:=.le Qn (.sub Zxi QS)
private def YD:FQ.R:=.le Qn (.add ZfE QK)
private def Bf:FQ.R:=.le Qn (.add XLM QT)
private def YM:FQ.R:=.le Qn (.sub (.add QnL Vc) QW)
private def Y7:FQ.R:=.le Qn (.add (.sub (.add (.add (.sub QmV QfM) VE) XK) Qfu) (.mul 12 Q5))
private def Yaj:FQ.R:=.le Qn (.sub (.add WGl XI) QT)
private def Uv:FQ.R:=.le Qn (.add (.sub Q6Z QbQ) QT)
private def JN:FQ.R:=.le Qn (.add (.sub QSw QK) Vj)
private def Y1:FQ.R:=.le Qn (.sub QND QP)
private def Yam:FQ.R:=.le Qn (.add (.sub (.add Q1 Qft) QI) QK)
private def Yb:FQ.R:=.le Qn (.sub (.add QpZ VS) QW)
private def KJ:FQ.R:=.le Qn (.add (.sub (.sub Zn Q4) QS) XL)
private def Yan:FQ.R:=.le Qn (.sub QFa QK)
private def YeA:FQ.R:=.le Qn (.sub (.sub (.add ZfR XK) QW) QcX)
private def YeB:FQ.R:=.le Qn (.add (.sub WHl Qft) Qb3)
private def Ke:FQ.R:=.le Qn (.add (.sub Qcn Q4) QS)
private def J4:FQ.R:=.le Qn (.add (.sub Xgo QI) QK)
private def JQ:FQ.R:=.le Qn (.add (.add WkR QcX) Q4)
private def Y0:FQ.R:=.le Qn (.sub (.add QFk Qft) QK)
private def Jl:FQ.R:=.le Qn (.sub (.sub (.add ZfR XK) QW) Qb3)
private def Yw:FQ.R:=.le Qn (.add Zxh QP)
private def YcS:FQ.R:=.le Qn (.sub (.add WGl Vj) QK)
private def Jr:FQ.R:=.le Qn (.add (.add WxU Qb3) QS)
private def JB:FQ.R:=.le Qn (.add (.sub (.add (.add (.sub QmV QfM) Vp) VE) Qfu) (.mul 12 Q5))
private def Uh:FQ.R:=.le Qn (.sub (.sub (.add Q6Z VE) QH) QcU)
private def J5:FQ.R:=.le Qn ZwZ
private def Ykt:FQ.R:=.le Qn (.sub (.add Z9 QcX) QQ)
private def Ykz:FQ.R:=.le Qn (.sub (.sub (.add XT XL) Vj) XI)
private def YkR:FQ.R:=.le Qn (.add Qsw Q4)
private def YH:FQ.R:=.le Qn (.sub QND Q0)
private def Ju:FQ.R:=.le Qn (.add XLN Wk)
private def Ua:FQ.R:=.le Qn (.sub (.add QFa XB) Wk)
private def Ui:FQ.R:=.le Qn (.sub (.sub (.add XT ZL) X9) Qcd)
private def JU:FQ.R:=.le Qn (.add (.sub Wgq QcU) Qg5)
private def JM:FQ.R:=.le Qn (.sub (.sub Qsw Q3) QK)
private def Uw:FQ.R:=.le Qn (.sub (.sub Qsw QT) WI)
private def Js:FQ.R:=.le Qn (.sub Xhl QK)
private def BJ:FQ.R:=.le Qn (.add (.sub ZTg QI) Wk)
private def Ub:FQ.R:=.le Qn (.add (.add WkR Qc4) QK)
private def Jp:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub Wld Zgf) Qg4) QGN) Z9) Q4) QW9) XB)
private def BC:FQ.R:=.le Qn (.add (.sub (.sub Zn QT) Q0) XI)
private def Uj:FQ.R:=.le Qn (.sub (.add QFk QcU) Wk)
private def Yay:FQ.R:=.le Qn (.sub (.sub (.add XT X9) VC) Qcd)
private def Yaz:FQ.R:=.le Qn (.add (.sub Qcn QT) Q0)
private def Uy:FQ.R:=.le Qn (.sub QND Wk)
private def JR:FQ.R:=.le Qn (.add (.add QQ QgN) Q0)
private def YaB:FQ.R:=.le Qn (.add (.sub ZTg QI) WI)
private def Ydc:FQ.R:=.le Qn (.sub QFa WI)
private def YfY:FQ.R:=.le Qn (.sub (.sub (.add XT X9) VC) QkU)
private def YbN:FQ.R:=.le Qn (.add (.sub Wgq Qc4) QjL)
private def Bh:FQ.R:=.le Qn (.add (.sub QLZ Q0) XI)
private def YaC:FQ.R:=.le Qn (.add QLZ Q0)
private def YU:FQ.R:=.le Qn (.add Zxh QK)
private def Bq:FQ.R:=.le Qn (.sub Z3 Q8)
private def JE:FQ.R:=.le Qn (.add (.sub QSw QK) XL)
private def Ye:FQ.R:=.le (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 Q3) QW) QPU) ZyT) WbR) Qhn) Qqs) ZVF) (.mul 28 QQ)) Z3
private def Ydf:FQ.R:=.le Qn (.sub (.add XK Qc4) Q4)
private def JS:FQ.R:=.le Qn (.sub ZT2 Q4)
private def By:FQ.R:=.le Qn (.add (.add WxU QcX) Q4)
private def Jv:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub Zf4 (.mul 20 QF)) Qje) WbR) XK) Q9) QW9) XL)
private def Jc:FQ.R:=.le Qn (.add (.sub (.add (.add (.sub QhR Qea) Vp) VE) Qcz) (.mul 12 Q5))
private def Bz:FQ.R:=.le Qn (.add (.sub (.sub Zn QS) QP) Vc)
private def Yf4:FQ.R:=.le Qn (.add (.sub (.add WRJ VK) X9) Vj)
private def U0:FQ.R:=.le Qn (.sub QFa Wk)
private def KS:FQ.R:=.le Qn (.add (.sub Zfq Qcd) XB)
private def Bi:FQ.R:=.le Qn (.add (.sub Wx6 QbQ) Wk)
private def UB:FQ.R:=.le Qn (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 QQ) QF) XL) Qg4) Qhn) Z9) Q4) WRb) (.mul 5 QP)) Q3) QjM)
private def U1:FQ.R:=.le Qn (.add (.sub Zfq Qcd) ZL)
private def Rj:FQ.R:=.le Qn (.add (.add QZ8 XT) X9)
private def Yf5:FQ.R:=.le Qn (.sub (.add ZTM Vj) QK)
private def Yf6:FQ.R:=.le Qn (.add (.sub (.add W3u VK) X9) Vj)
private def YbO:FQ.R:=.le Qn (.add XL4 QK)
private def UC:FQ.R:=.le Qn (.sub (.sub (.add Wx6 XK) QW) Qc4)
private def UD:FQ.R:=.le Qn (.sub Z3 QS)
private def YbP:FQ.R:=.le Qn Xhl
private def YnO:FQ.R:=.le Qn (.add (.add QNv X9) QK)
private def Yf7:FQ.R:=.le Qn (.add (.sub Zfq QkU) ZL)
private def Ydg:FQ.R:=.le Qn (.sub (.add Z9 Quu) QK)
private def Ydh:FQ.R:=.le Qn (.sub (.add WGl ZL) Wk)
private def Kk:FQ.R:=.le Qn (.sub (.add WkR Qc4) QK)
private def YbQ:FQ.R:=.le Qn (.add (.sub (.add WkV X9) Qcd) QK)
private def Yf8:FQ.R:=.le Qn (.sub (.add WGl XB) Wk)
private def KT:FQ.R:=.le Qn (.sub (.add WGl XB) Q0)
private def YaD:FQ.R:=.le Qn (.add (.sub Zfq Qao) XB)
private def YbR:FQ.R:=.le Qn (.sub (.sub (.add XT ZL) X9) Qao)
private def YbS:FQ.R:=.le Qn (.add Z3 WI)
private def YS:FQ.R:=.le Qn (.sub Zxi QP)
private def BY:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub WQV (.mul 20 QQ)) Qje) WbR) XK) Q8) QW9) XI)
private def BA:FQ.R:=.le Qn (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub Wgh Q3) Vc) Qje) Qg4) XK) Q8) WRb) WGV) QW) Qkc)
private def YaE:FQ.R:=.le Qn (.add ZT0 QF)
private def Yf9:FQ.R:=.le Qn (.add (.sub (.add Qme VE) Qcz) Vc)
private def Kl:FQ.R:=.le Qn (.add (.sub Xki QbQ) Qcz)
private def U2:FQ.R:=.le Qn (.sub QPN QF)
private def YnP:FQ.R:=.le Qn (.sub Zfj Q3)
private def Yga:FQ.R:=.le Qn (.add (.sub Zfn QcU) X9)
private def Yj:FQ.R:=.le Qn (.sub (.add Qcn QS) QP)
private def BK:FQ.R:=.le Qn (.sub Qcn QT)
private def Rl:FQ.R:=.le Qn (.sub ZTE Q8)
private def YaF:FQ.R:=.le Qn (.add (.add QQ QgN) QK)
private def Yv:FQ.R:=.le Qn (.sub (.add Qcn QP) QK)
private def UE:FQ.R:=.le Qn (.sub Zfj Q4)
private def Ygb:FQ.R:=.le Qn (.sub XMj QS)
private def Bj:FQ.R:=.le Qn (.add Wq5 Q4)
private def Ym:FQ.R:=.le Qn (.sub (.add QBy V5) QH)
private def YaG:FQ.R:=.le Qn (.add (.sub Zfl QcX) XB)
private def Bk:FQ.R:=.le Qn (.add (.sub (.sub Zn Q8) Q4) Vc)
private def Km:FQ.R:=.le Qn (.add (.sub WRU Qfu) QcX)
private def JF:FQ.R:=.le Qn QPN
private def J6:FQ.R:=.le Qn (.sub (.add Qcn Q8) Q4)
private def KU:FQ.R:=.le Qn (.sub Qcn QP)
private def U3:FQ.R:=.le Qn (.sub ZTE Q9)
private def Rm:FQ.R:=.le Qn (.add Zxh QS)
private def JT:FQ.R:=.le Qn (.add Xgo QK)
private def Ygc:FQ.R:=.le Qn (.add (.sub ZTJ Qb3) X9)
private def YaH:FQ.R:=.le Qn (.sub WkW QK)
private def YnR:FQ.R:=.le Qn (.add (.sub Zhh Qft) Qb3)
private def YP:FQ.R:=.le Qn (.sub (.add Qcn Q4) QS)
private def KV:FQ.R:=.le Qn (.add (.sub XgT Qc4) Qao)
private def Yi:FQ.R:=.le Qn (.add (.sub (.sub Zn QP) QK) Vj)
private def YY:FQ.R:=.le Qn (.sub (.add QFk QcX) Q0)
private def Ba:FQ.R:=.le Qn (.sub (.add WkR Qb3) QS)
private def BZ:FQ.R:=.le Qn (.add (.sub Q6Z QbQ) Q0)
private def Jm:FQ.R:=.le Qn (.sub Qcn Wk)
private def Ygd:FQ.R:=.le Qn (.sub XMj Q4)
private def UF:FQ.R:=.le Qn (.add (.sub XgT Qc4) Qcd)
private def Br:FQ.R:=.le Qn (.add XMY QW)
private def Uk:FQ.R:=.le Qn (.add (.sub (.add WkV XB) Qao) QS)
private def JO:FQ.R:=.le Qn (.sub Qcn WI)
private def YN:FQ.R:=.le Qn (.sub ZT2 Q8)
private def YX:FQ.R:=.le Qn (.add Wq5 QS)
private def Bb:FQ.R:=.le Qn (.add (.add WxU Qft) Q8)
private def YI:FQ.R:=.le Qn (.add (.sub (.sub Zn Q4) QS) Vc)
private def Ul:FQ.R:=.le Qn (.add (.sub QW V5) QH)
private def RA:FQ.R:=.le Qn (.sub (.sub Z3 QW) QQ)
private def Yge:FQ.R:=.le Qn Wk9
private def Bc:FQ.R:=.le Qn (.sub (.add WkR QcU) QP)
private def Ydi:FQ.R:=.le Qn (.sub (.add XK Qb3) Q8)
private def U4:FQ.R:=.le Qn (.add (.sub (.add Zxa Vj) XB) Q8)
private def YbT:FQ.R:=.le Qn Zfi
private def B0:FQ.R:=.le Qn (.add (.sub XgS Q9) Q5)
private def BD:FQ.R:=.le Qn (.add (.sub Zfl Qb3) X9)
private def Ydj:FQ.R:=.le Qn (.sub (.add ZTM XL) QK)
private def Um:FQ.R:=.le Qn (.add (.sub WRU Qft) Qb3)
private def YbU:FQ.R:=.le Qn (.sub (.sub (.add (.mul (-4) QF) VE) QH) Qft)
private def YbV:FQ.R:=.le Qn (.add QpZ VS)
private def YnS:FQ.R:=.le Qn (.add (.sub Zfl Qb3) ZL)
private def Kn:FQ.R:=.le Qn (.sub (.add WxU Qft) Q8)
private def Bs:FQ.R:=.le Qn (.sub (.sub (.add (.mul (-4) QF) VE) QH) QcX)
private def Ydk:FQ.R:=.le Qn (.sub Qcn QK)
private def BQ:FQ.R:=.le Qn (.sub (.add Qb4 Q3) VS)
private def KW:FQ.R:=.le Qn (.sub (.add XK QcU) Q8)
private def Un:FQ.R:=.le Qn (.add (.sub (.add Zxa Vj) ZL) Q8)
private def UG:FQ.R:=.le Qn (.add (.sub Q3 Vc) QH)
private def RB:FQ.R:=.le Qn (.sub (.add WxU Qb3) QS)
private def Jt:FQ.R:=.le Qn Zw1
private def Ygf:FQ.R:=.le Qn (.sub (.sub Z3 Q3) Q4)
private def YnT:FQ.R:=.le Qn (.add Wq5 Q9)
private def YnU:FQ.R:=.le Qn (.add (.sub XIA QfM) XL)
private def YnV:FQ.R:=.le Qn (.add (.sub Xkk Qea) QfM)
private def Ko:FQ.R:=.le Qn (.sub WkS Q9)
private def RZ:FQ.R:=.le Qn (.add QW QQ)
private def Jj:FQ.R:=.le Qn (.add Wk9 QH)
private def Yz:FQ.R:=.le Qn (.sub (.add Qcn QK) QT)
private def Ydl:FQ.R:=.le Qn (.sub Zxs Q9)
private def UH:FQ.R:=.le Qn (.add QF QS)
private def Y8:FQ.R:=.le Qn (.add ZTg Wk)
private def YT:FQ.R:=.le Qn (.sub (.add QFk Qb3) Wk)
private def Ydm:FQ.R:=.le Qn (.sub (.add Z9 Quu) QSp)
private def YaI:FQ.R:=.le Qn (.sub (.add (.sub Wgk ZL) Qcd) QP)
private def UI:FQ.R:=.le Qn (.add Wq5 QP)
private def YJ:FQ.R:=.le Qn (.add Vdj QT)
private def YaJ:FQ.R:=.le Qn (.add (.sub Zfl QcU) VC)
private def YbW:FQ.R:=.le Qn (.sub (.add ZTM Vj) QT)
private def Ygg:FQ.R:=.le Qn (.add (.sub WRU QcX) QcU)
private def BE:FQ.R:=.le Qn (.sub Qcn Q0)
private def Ygh:FQ.R:=.le Qn (.add QFa Q3)
private def YnW:FQ.R:=.le Qn (.add (.sub (.add QrG Vp) Qea) VS)
private def Ygi:FQ.R:=.le Qn (.add (.sub XMS Qcr) Qea)
private def KX:FQ.R:=.le Qn (.sub ZTF Q3)
private def YnX:FQ.R:=.le Qn (.add QrG XK)
private def YaK:FQ.R:=.le Qn (.add (.sub ZTJ QcU) X9)
private def YaL:FQ.R:=.le Qn (.sub (.sub QqW QW) QS)
private def BL:FQ.R:=.le Qn (.sub ZTI Vc)
private def YL:FQ.R:=.le Qn (.sub (.add (.add (.sub QpZ Vp) QH) Z9) V5)
private def Kp:FQ.R:=.le Qn (.sub (.sub Qoh QK) QT)
private def YbX:FQ.R:=.le Qn (.add (.add Qcn XI) QF)
private def YbY:FQ.R:=.le Qn (.sub XMk QF)
private def Kq:FQ.R:=.le Qn (.sub XIx XL)
private def Ydn:FQ.R:=.le Qn (.add Q3 Q4)
private def YnY:FQ.R:=.le Qn (.sub Zza XB)
private def YnZ:FQ.R:=.le Qn (.add (.sub Zfl Qft) XI)
private def KY:FQ.R:=.le Qn (.add QBy VK)
private def Yn0:FQ.R:=.le Qn (.sub Qcn QS)
private def BR:FQ.R:=.le Qn (.add (.sub (.add WRJ VK) XB) XL)
private def Ydo:FQ.R:=.le Qn (.sub (.add XK Qb3) Qut)
private def Ro:FQ.R:=.le Qn (.sub (.sub QnL QS) QP)
private def Rp:FQ.R:=.le Qn (.add (.add XjA Vj) XB)
private def Ygj:FQ.R:=.le Qn (.sub WrO Vj)
private def Rq:FQ.R:=.le Qn (.sub (.add (.sub (.sub XIy Q5) Vj) XB) Q8)
private def UJ:FQ.R:=.le Qn (.add (.add WbD XI) XB)
private def YaM:FQ.R:=.le Qn (.sub (.add QpZ QI) Q9)
private def Ydp:FQ.R:=.le Qn (.add (.sub QPN QI) Q9)
private def B1:FQ.R:=.le Qn (.add (.sub (.add WkV XI) ZL) Q4)
private def YE:FQ.R:=.le Qn (.sub W2g Q4)
private def B2:FQ.R:=.le Qn (.sub (.sub QqW QP) QK)
private def KZ:FQ.R:=.le Qn (.sub (.sub Qcn QF) XI)
private def Yn1:FQ.R:=.le Qn (.sub W2g QH)
private def R0:FQ.R:=.le Qn (.sub (.add Z9 Qc4) Q4)
private def JG:FQ.R:=.le Qn (.add (.sub Zfm QcU) VC)
private def RC:FQ.R:=.le Qn (.add (.sub (.add ZgY VK) X9) Vj)
private def Jk:FQ.R:=.le Qn (.add Zy6 Q4)
private def Je:FQ.R:=.le Qn (.sub (.sub QqW QP) QT)
private def UK:FQ.R:=.le Qn (.add (.add Wgj XI) X9)
private def YbZ:FQ.R:=.le Qn (.sub (.add (.add (.sub QF QQ) Q5) QI) Q4)
private def Yb0:FQ.R:=.le Qn (.add (.sub (.add Zxa XI) ZL) Q4)
private def Ygk:FQ.R:=.le Qn (.add (.add (.sub Wla XI) XB) ZL)
private def R1:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA QcX) QxK) Vp) Q4)
private def BF:FQ.R:=.le Qn (.sub (.sub QnL QS) QK)
private def Yn2:FQ.R:=.le Qn (.add Q3 Vj)
private def Yn3:FQ.R:=.le Qn (.add (.sub Zfn Qb3) ZL)
private def YW:FQ.R:=.le Qn (.add XHL Q0)
private def Uc:FQ.R:=.le Qn (.add (.sub Zfn Qc4) Qao)
private def YaN:FQ.R:=.le Qn (.sub WkW Q0)
private def R2:FQ.R:=.le Qn (.add (.sub WrW Qb3) Qc4)
private def Yb1:FQ.R:=.le Qn (.add XHM Q4)
private def Yn4:FQ.R:=.le Qn (.add (.sub XIA Qfu) XB)
private def Yb2:FQ.R:=.le Qn (.sub XIG Q4)
private def Ygl:FQ.R:=.le Qn (.sub (.add Z9 QcX) Qil)
private def Yn5:FQ.R:=.le Qn (.add (.sub Xkk Qcz) Qfu)
private def Ks:FQ.R:=.le Qn (.sub Zw1 QQ)
private def Yn6:FQ.R:=.le Qn (.sub (.add QW0 Q9) QQ)
private def Yn7:FQ.R:=.le Qn (.add (.sub Q28 QP) QK)
private def Ygm:FQ.R:=.le Qn (.sub XIo QSp)
private def Yn8:FQ.R:=.le Qn (.add (.sub Q28 QK) QT)
private def J7:FQ.R:=.le Qn (.sub QND QS)
private def U5:FQ.R:=.le Qn (.add (.add WbD Vj) XB)
private def K0:FQ.R:=.le Qn (.sub (.add QrG XK) Q5)
private def Ydr:FQ.R:=.le Qn (.sub (.sub Qme QI) QW)
private def Yds:FQ.R:=.le Qn (.add (.add QNv XT) V5)
private def Y2:FQ.R:=.le Qn (.add Vdj QK)
private def Bt:FQ.R:=.le Qn (.sub (.add (.sub Wgk XI) X9) Q4)
private def BS:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA QcX) Wlx) Vp) Q4)
private def Yoa:FQ.R:=.le Qn (.sub WRH Q8)
private def YaO:FQ.R:=.le Qn (.add (.sub (.add Zxa XI) X9) Q4)
private def Yob:FQ.R:=.le Qn (.add (.add Q1 QJ) QQ)
private def Ygn:FQ.R:=.le Qn (.add (.add (.sub W2q Vp) VE) XK)
private def Ygo:FQ.R:=.le Qn (.sub ZTE QJ)
private def Yoc:FQ.R:=.le Qn (.sub (.add XK QjL) QP)
private def Y3:FQ.R:=.le Qn (.add (.sub (.sub Zn QK) QT) Vj)
private def Yod:FQ.R:=.le Qn (.sub (.add ZTM XB) Q0)
private def Yoe:FQ.R:=.le Qn (.add (.add Qcn XB) QF)
private def Yk:FQ.R:=.le Qn (.sub (.add (.add (.sub QnL VE) QW) XT) VS)
private def YO:FQ.R:=.le Qn (.sub W2g QP)
private def YaP:FQ.R:=.le Qn (.add (.add Qcn XB) Q9)
private def Bl:FQ.R:=.le Qn (.add (.sub Zfo Qg5) QkU)
private def Uo:FQ.R:=.le Qn (.sub Qcn Xa)
private def Ydt:FQ.R:=.le Qn (.sub (.sub Qcn XT) Q9)
private def YaQ:FQ.R:=.le Qn (.sub XMp Q0)
private def RE:FQ.R:=.le Qn (.sub (.sub Qsw QT) Wk)
private def Yof:FQ.R:=.le Qn (.sub (.sub Qcn ZL) QT)
private def JK:FQ.R:=.le Qn (.sub (.add WHl QcU) Qao)
private def YQ:FQ.R:=.le Qn (.sub (.add QFk Qft) QT)
private def Y6:FQ.R:=.le Qn (.sub (.sub QqW QP) Q0)
private def Jf:FQ.R:=.le Qn WkS
private def Yog:FQ.R:=.le Qn (.add VC Wk)
private def Yoh:FQ.R:=.le Qn (.sub (.add ZTM XI) QT)
private def R3:FQ.R:=.le Qn (.sub (.sub Qoh QK) Q0)
private def Yoi:FQ.R:=.le Qn (.add (.sub Zfo QjL) Qcd)
private def Rr:FQ.R:=.le Qn (.add Zy6 QK)
private def K1:FQ.R:=.le Qn (.sub XIn QS)
private def K2:FQ.R:=.le Qn (.add (.sub Zfm Qc4) Qao)
private def BT:FQ.R:=.le Qn (.add (.sub (.add WkV XB) VC) QS)
private def Jq:FQ.R:=.le Qn (.add Zy6 QS)
private def Yb3:FQ.R:=.le Qn (.sub QK Q8)
private def UL:FQ.R:=.le Qn (.add (.sub Qcn QK) Q8)
private def Yb4:FQ.R:=.le (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 QF) QW) QSu) ZyT) WbR) Qhn) QCI) ZVF) (.mul 28 Q8)) Z3
private def Yb5:FQ.R:=.le Qn (.sub (.add QBy VS) QH)
private def Yb6:FQ.R:=.le Qn (.add (.sub Zhh QcX) QcU)
private def Yb7:FQ.R:=.le Qn (.add (.add Qcn Vj) Q3)
private def Yb8:FQ.R:=.le Qn (.sub ZTE QQ)
private def Ydu:FQ.R:=.le Qn (.add QW Q8)
private def YaR:FQ.R:=.le Qn (.add XT Q9)
private def Yb9:FQ.R:=.le Qn (.add (.sub ZTJ QcU) Qao)
private def R4:FQ.R:=.le Qn (.sub WkW QT)
private def Yoj:FQ.R:=.le Qn (.sub Zfi Q3)
private def Yca:FQ.R:=.le Qn (.sub (.add XK QcU) Q4)
private def Yok:FQ.R:=.le Qn (.sub (.add (.sub (.sub XIy Q5) XI) ZL) Q4)
private def Ygp:FQ.R:=.le Qn (.sub (.add Z9 Quu) QP)
private def UM:FQ.R:=.le Qn (.add (.sub (.add WkV ZL) Qcd) QP)
private def Yol:FQ.R:=.le Qn (.add (.sub (.add Qb4 Q3) Qcm) VS)
private def Ygq:FQ.R:=.le Qn (.sub (.add QpZ Qcm) VS)
private def Yom:FQ.R:=.le Qn (.add WRU Qcz)
private def Yon:FQ.R:=.le Qn (.sub (.add (.sub Qb4 Q3) Vp) Qcz)
private def UN:FQ.R:=.le Qn (.add (.sub (.add Zxa XB) VC) QS)
private def Yoo:FQ.R:=.le Qn (.add (.add XjA XB) VC)
private def UO:FQ.R:=.le Qn (.add (.add (.sub Wla XB) ZL) VC)
private def Yop:FQ.R:=.le Qn (.add Z9 QF)
private def Ydv:FQ.R:=.le Qn (.add (.sub Zfq VC) XB)
private def Yoq:FQ.R:=.le Qn (.sub (.add (.sub Wgk ZL) VC) QP)
private def K3:FQ.R:=.le Qn (.sub (.sub Qsw QT) Q0)
private def Yor:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA QcU) Wly) Vp) QP)
private def Yos:FQ.R:=.le Qn (.sub Qcn QI)
private def Yot:FQ.R:=.le Qn ZwL
private def Ygr:FQ.R:=.le Qn (.add (.sub Zfl Qb3) VC)
private def YaS:FQ.R:=.le Qn (.sub (.sub QnL QS) QT)
private def You:FQ.R:=.le Qn (.sub Zfj QF)
private def Yov:FQ.R:=.le Qn (.add QW0 Q3)
private def Y9:FQ.R:=.le Qn (.sub W2g QS)
private def Ygs:FQ.R:=.le Qn (.add (.sub WHl Qb3) Qc4)
private def Yow:FQ.R:=.le Qn (.sub XMk Wk)
private def U6:FQ.R:=.le Qn (.sub (.add Wgq Qg5) Qcd)
private def Ygt:FQ.R:=.le Qn (.add Z9 WI)
private def JY:FQ.R:=.le Qn (.add (.sub XIz Q8) Q5)
private def Jw:FQ.R:=.le Qn (.sub (.add QFk QcX) QT)
private def JZ:FQ.R:=.le Qn (.sub (.sub Qoh Q3) QP)
private def RF:FQ.R:=.le Qn (.sub XIn Q4)
private def Jg:FQ.R:=.le Qn (.add (.sub XIz QQ) Q5)
private def Yox:FQ.R:=.le Qn (.add Z9 Wk)
private def Ygu:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub Wld Zgf) Qg4) QGN) Z9) Q4) QW9) XI)
private def Ycb:FQ.R:=.le Qn (.sub Qoh Vj)
private def RG:FQ.R:=.le Qn (.add (.add Qb4 QQ) Vj)
private def Up:FQ.R:=.le Qn (.add ZTI Vc)
private def Ycc:FQ.R:=.le Qn (.sub QND QF)
private def Yoy:FQ.R:=.le Qn (.add (.sub (.add QBy Vp) Qea) VS)
private def Yoz:FQ.R:=.le Qn (.add (.add Qb4 QW) XT)
private def K4:FQ.R:=.le Qn (.add Xgp QQ)
private def YaT:FQ.R:=.le Qn (.sub (.add Xki Qcz) XL)
private def YaU:FQ.R:=.le Qn (.sub XIF QQ)
private def YaV:FQ.R:=.le Qn (.sub W2g QW)
private def YoA:FQ.R:=.le Qn (.sub WRH XT)
private def RH:FQ.R:=.le Qn (.sub QND QQ)
private def YoB:FQ.R:=.le Qn (.add ZT0 Q9)
private def YaW:FQ.R:=.le Qn (.add (.add Q1 Qcz) Q8)
private def Ygv:FQ.R:=.le Qn (.sub (.add Xki QfM) Vj)
private def Ydw:FQ.R:=.le Qn (.sub WQv Q8)
private def Ygw:FQ.R:=.le Qn (.sub (.add WkR Qea) Q3)
private def Ygx:FQ.R:=.le Qn (.add (.add Qb4 QH) Z9)
private def Ygy:FQ.R:=.le Qn (.sub WRH V5)
private def UP:FQ.R:=.le Qn (.sub (.add WHl QcU) VC)
private def YoC:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub QPU QmV) VE) QH) Zgj) Qfu) QCI)
private def BM:FQ.R:=.le Qn (.add (.sub (.add WkV XI) X9) Q4)
private def BN:FQ.R:=.le Qn (.add (.add QDZ XB) X9)
private def YoD:FQ.R:=.le Qn (.sub QP QQ)
private def B3:FQ.R:=.le Qn (.sub (.add WRU Qb3) X9)
private def B4:FQ.R:=.le Qn (.sub QS QQ)
private def K5:FQ.R:=.le Qn (.add (.add Qb4 Q3) VS)
private def YoE:FQ.R:=.le Qn (.add Q3 XI)
private def JC:FQ.R:=.le Qn (.add Qcn Wk)
private def BH:FQ.R:=.le Qn (.add (.sub XIz Q4) Q5)
private def Rs:FQ.R:=.le Qn (.add QrG Q4)
private def YoF:FQ.R:=.le Qn (.add (.sub (.add WRJ VK) ZL) Vj)
private def YaX:FQ.R:=.le Qn QW0
private def Yce:FQ.R:=.le Qn Q28
private def YoG:FQ.R:=.le Qn (.add (.sub (.add WRJ VK) ZL) XL)
private def Ygz:FQ.R:=.le Qn (.add (.add XjA Vj) ZL)
private def J0:FQ.R:=.le Qn (.sub QP Q8)
private def Uq:FQ.R:=.le Qn (.sub (.add WkR QcX) Q4)
private def YgA:FQ.R:=.le Qn (.add (.sub Zfq VC) XI)
private def Ycf:FQ.R:=.le Qn (.add (.add (.sub WfZ XB) ZL) VC)
private def YoH:FQ.R:=.le Qn (.sub (.add Z9 QFh) QK)
private def Ydy:FQ.R:=.le Qn (.add (.add Q1 Qg5) WI)
private def Ycg:FQ.R:=.le Qn (.sub (.add QFk QcU) WI)
private def RI:FQ.R:=.le Qn (.sub W2g QK)
private def YoJ:FQ.R:=.le Qn (.sub (.sub Qsw Q0) Xa)
private def YaY:FQ.R:=.le Qn (.sub Q0 QS)
private def YgB:FQ.R:=.le Qn (.add (.sub Qcn QT) QS)
private def Ych:FQ.R:=.le Qn (.sub (.add ZTM XB) Wk)
private def YoK:FQ.R:=.le Qn (.add (.sub WrW QcU) Qg5)
private def YgC:FQ.R:=.le Qn (.sub (.add Wgq Qg5) Qao)
private def JI:FQ.R:=.le Qn (.add Zy6 QP)
private def Kt:FQ.R:=.le Qn (.add (.add Q1 Z9) Q5)
private def Ydz:FQ.R:=.le Qn (.sub (.add (.add (.sub QQ Q4) Q5) QI) QP)
private def UQ:FQ.R:=.le Qn (.add (.sub (.add WkV ZL) VC) QP)
private def U7:FQ.R:=.le Qn (.add (.add QZ8 X9) VC)
private def YdA:FQ.R:=.le Qn (.add (.add (.sub WfZ ZL) X9) VC)
private def Ja:FQ.R:=.le Qn (.sub QJ Q4)
private def YgD:FQ.R:=.le Qn (.sub XIo QD4)
private def YgE:FQ.R:=.le Qn (.sub (.sub Qsw Q0) Wk)
private def YaZ:FQ.R:=.le Qn (.add (.sub (.add WkV X9) Qao) QK)
private def Ku:FQ.R:=.le Qn (.sub (.add Wgq Qg5) QkU)
private def Ue:FQ.R:=.le Qn (.add (.sub (.add WkV ZL) Qao) QP)
private def UR:FQ.R:=.le Qn (.add (.add QZ8 X9) Qao)
private def YdB:FQ.R:=.le Qn (.sub QQ XL)
private def YgF:FQ.R:=.le Qn (.sub (.add (.sub Wgk V5) VS) Q3)
private def Yci:FQ.R:=.le Qn (.add Zy6 Q3)
private def YgG:FQ.R:=.le Qn (.add (.add Wgj V5) VS)
private def YoM:FQ.R:=.le Qn (.add (.sub Zfq ZL) Vj)
private def YdC:FQ.R:=.le Qn (.sub (.add (.sub Wgk XI) ZL) Q4)
private def YgH:FQ.R:=.le Qn (.sub (.sub Qoh QP) QK)
private def YgI:FQ.R:=.le Qn (.add (.sub Qcn QF) VS)
private def JV:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub QPU QmV) VE) QH) Zgj) Qft) Wlt)
private def Bv:FQ.R:=.le Qn (.add (.sub (.add WkV XB) X9) QS)
private def Kv:FQ.R:=.le Qn (.add (.add QDZ ZL) X9)
private def YdD:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA QcU) ZVA) Vp) QP)
private def YgJ:FQ.R:=.le Qn (.add (.add Q1 Vp) Q5)
private def YgK:FQ.R:=.le Qn (.sub Z3 QI)
private def Ycj:FQ.R:=.le Qn (.sub QT QS)
private def Yck:FQ.R:=.le Qn (.sub Q28 Q9)
private def YoO:FQ.R:=.le Qn (.add (.sub Qcn Vj) WI)
private def YgL:FQ.R:=.le Qn (.add (.add WbD XB) ZL)
private def YgM:FQ.R:=.le Qn (.add (.sub Qcn QP) QQ)
private def Kw:FQ.R:=.le Qn (.add (.add WbD XI) ZL)
private def YoP:FQ.R:=.le Qn (.sub XMj QQ)
private def YoQ:FQ.R:=.le Qn (.add (.sub Qcn VS) QT)
private def Ycl:FQ.R:=.le Qn (.sub (.add (.add ZVT Qc4) QI) Q4)
private def Ycm:FQ.R:=.le Qn (.add Q9 Q8)
private def YoR:FQ.R:=.le Qn (.add (.sub Qcn Vc) Q0)
private def Uf:FQ.R:=.le Qn (.sub (.add WrW Qc4) Qao)
private def U8:FQ.R:=.le Qn (.add (.add WbE ZL) VC)
private def YgN:FQ.R:=.le Qn (.add Wk9 QF)
private def YoS:FQ.R:=.le Qn (.add (.sub Qcn XL) Wk)
private def YoU:FQ.R:=.le Qn (.add (.sub Zfo Qb3) ZL)
private def Ycn:FQ.R:=.le Qn (.sub ZTG XK)
private def YoV:FQ.R:=.le Qn (.sub Vj QK)
private def YdE:FQ.R:=.le Qn (.add QW0 Q9)
private def U9:FQ.R:=.le Qn (.add (.add QDZ XB) ZL)
private def YoW:FQ.R:=.le Qn WHm
private def YoX:FQ.R:=.le Qn (.sub (.sub Z3 Q9) Q8)
private def Bw:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub QAg WGL) Qje) WbR) XK) QQ) QW9) Vj)
private def Jo:FQ.R:=.le Qn (.add (.sub (.add (.add (.sub Qil Qcz) Vp) VE) QfM) (.mul 12 Q5))
private def YgO:FQ.R:=.le Qn (.sub (.sub QqW QS) QP)
private def Yco:FQ.R:=.le Qn (.add (.add WbE XI) XB)
private def K6:FQ.R:=.le Qn (.add (.sub Qcn QP) Q8)
private def YgP:FQ.R:=.le Qn (.sub Vc Q0)
private def JW:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub WQV (.mul 20 QQ)) Qg4) QGN) Z9) Q8) QW9) XI)
private def JX:FQ.R:=.le Qn (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub Wgh QF) Vc) Qg4) Qhn) Z9) Q8) WRb) WGV) Q3) Qkc)
private def Jx:FQ.R:=.le Qn (.sub QJ Q8)
private def Ya0:FQ.R:=.le Qn (.sub (.add W3C Qc4) Qao)
private def YoY:FQ.R:=.le Qn (.sub Zw1 XK)
private def YgQ:FQ.R:=.le Qn (.add Qoh XK)
private def Ycp:FQ.R:=.le Qn (.sub (.add (.sub Wgk ZL) Qao) QP)
private def YdG:FQ.R:=.le Qn (.sub ZT2 QF)
private def YoZ:FQ.R:=.le Qn (.add (.sub (.add Q1 Qcz) QI) Q8)
private def Yo0:FQ.R:=.le Qn (.add (.sub XIA QfM) Vj)
private def Yo1:FQ.R:=.le Qn (.sub (.add QFa V5) Q8)
private def Yo2:FQ.R:=.le Qn (.add (.sub Xkk Qcz) QfM)
private def Yo3:FQ.R:=.le Qn (.sub Qcn Q4)
private def BB:FQ.R:=.le Qn (.sub (.add QFa Vj) QT)
private def Bm:FQ.R:=.le Qn (.add (.sub Zfo Qg5) Qcd)
private def R5:FQ.R:=.le Qn (.sub (.add QFa XI) Q0)
private def YgR:FQ.R:=.le Qn (.add (.sub W3C Qb3) Qc4)
private def YgS:FQ.R:=.le Qn (.sub QqW XL)
private def K7:FQ.R:=.le Qn (.add (.sub Q6Z Qcr) Q0)
private def Ra:FQ.R:=.le Qn (.sub (.add QFa XI) QT)
private def US:FQ.R:=.le Qn (.sub (.add QFa Vj) QK)
private def YdH:FQ.R:=.le Qn (.sub (.add QH VK) QW)
private def Yo4:FQ.R:=.le Qn (.add (.sub (.add Qme VE) Qcz) XL)
private def Yo5:FQ.R:=.le Qn (.sub (.add QFa Z9) QQ)
private def Bd:FQ.R:=.le Qn (.add (.sub Q7l QP) XL)
private def YgT:FQ.R:=.le Qn (.add (.add QNv ZL) QP)
private def Yo6:FQ.R:=.le Qn (.add (.add QNv XI) Q4)
private def YgU:FQ.R:=.le Qn (.sub Qri Vp)
private def JP:FQ.R:=.le Qn (.add (.sub Zfm QcU) Qao)
private def Rt:FQ.R:=.le Qn (.add (.add QDZ XB) VC)
private def UT:FQ.R:=.le Qn (.sub (.add WkW XL) QK)
private def Ya1:FQ.R:=.le Qn (.sub (.sub Qoh QW) QP)
private def YgV:FQ.R:=.le Qn (.add (.sub Zfn Qc4) Qcd)
private def Ya2:FQ.R:=.le Qn (.sub (.sub Qoh QK) Wk)
private def Ycq:FQ.R:=.le Qn (.add (.sub Q7l QP) Vj)
private def B6:FQ.R:=.le Qn (.add (.sub QNC QT) Vj)
private def RJ:FQ.R:=.le Qn (.add (.add (.sub WfZ ZL) X9) Qao)
private def K8:FQ.R:=.le Qn (.add (.add (.sub Wla XB) ZL) Qao)
private def Rb:FQ.R:=.le Qn (.add (.add (.sub WfZ ZL) X9) Qcd)
private def Rc:FQ.R:=.le Qn (.add (.sub XgS Q8) Q5)
private def Yo7:FQ.R:=.le Qn (.add (.sub Zfn Qg5) Qcd)
private def YgW:FQ.R:=.le Qn (.add (.sub (.add Zxa ZL) Qao) QP)
private def YdI:FQ.R:=.le Qn (.add (.add (.sub Wla ZL) X9) Qao)
private def YdJ:FQ.R:=.le Qn (.add (.add WbE Z9) ZL)
private def YgX:FQ.R:=.le Qn (.sub (.sub (.add XT XB) ZL) VC)
private def RK:FQ.R:=.le Qn (.add (.sub ZTJ QcU) VC)
private def YdK:FQ.R:=.le Qn (.sub (.add WkW Vj) QT)
private def RL:FQ.R:=.le Qn (.add (.sub Zfm Qc4) Qcd)
private def YgY:FQ.R:=.le Qn (.sub (.sub QqW QK) Wk)
private def YgZ:FQ.R:=.le Qn (.sub QND QH)
private def Yg0:FQ.R:=.le Qn (.add QJ VK)
private def Yo8:FQ.R:=.le Qn (.sub (.add XMS QfA) Z9)
private def Yo9:FQ.R:=.le Qn XjP
private def Ypa:FQ.R:=.le Qn (.sub (.add Vp QfA) QJ)
private def UU:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub (.mul 6 Q3) Qil) Vp) QJ) Zgj) Qfu) QCI)
private def Ypb:FQ.R:=.le Qn (.sub Xhf Q3)
private def Ypc:FQ.R:=.le Qn (.add (.sub Xgp QI) QQ)
private def Ypd:FQ.R:=.le Qn (.sub (.add ZWf Qcz) XL)
private def Ype:FQ.R:=.le Qn (.sub (.add QFa XT) QQ)
private def R6:FQ.R:=.le Qn XMj
private def Ypf:FQ.R:=.le Qn (.sub QBy XK)
private def Ya3:FQ.R:=.le Qn (.add (.add QZ8 XT) XB)
private def Yg1:FQ.R:=.le Qn (.sub QqW XK)
private def Rd:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub QSu Qnw) VE) QH) Zgj) QcX) Zgv)
private def J2:FQ.R:=.le Qn (.sub XMw XB)
private def Ypg:FQ.R:=.le Qn (.sub (.sub ZgY XB) ZL)
private def Yph:FQ.R:=.le Qn (.sub QnL XK)
private def Ypi:FQ.R:=.le Qn (.sub (.add WHl Qb3) X9)
private def YdL:FQ.R:=.le Qn (.add WkS XK)
private def Jd:FQ.R:=.le Qn (.sub QI Q9)
private def Ypj:FQ.R:=.le Qn (.add QPN VE)
private def Ug:FQ.R:=.le Qn (.sub Z3 Q4)
private def Jy:FQ.R:=.le Qn (.sub QI QQ)
private def K9:FQ.R:=.le Qn (.sub (.add WkW XI) QT)
private def Ya4:FQ.R:=.le Qn (.add XL4 QT)
private def Ypk:FQ.R:=.le Qn (.add WkS VE)
private def Ypl:FQ.R:=.le Qn (.sub (.add WkW Vj) QS)
private def Ypm:FQ.R:=.le Qn (.add XL4 QS)
private def YdM:FQ.R:=.le Qn (.sub (.add XK Qc4) Q8)
private def Ycr:FQ.R:=.le Qn (.sub QPN Q0)
private def YG:FQ.R:=.le Qn XMT
private def Yg2:FQ.R:=.le Qn (.add (.add QNv XB) QS)
private def Ya5:FQ.R:=.le Qn (.sub (.sub ZgY ZL) VC)
private def Ypn:FQ.R:=.le Qn (.sub (.sub ZgZ VC) Qao)
private def Yaa:FQ.R:=.le Qn (.sub QPN Wk)
private def Ypo:FQ.R:=.le Qn (.sub (.sub Zn Qnw) Q9)
private def Ypp:FQ.R:=.le Qn (.sub (.sub ZgZ X9) VC)
private def Ya6:FQ.R:=.le Qn (.add Qoh Vj)
private def Ypq:FQ.R:=.le Qn (.sub (.sub (.sub Q3 Q0) XB) Q9)
private def Ypr:FQ.R:=.le Qn (.add (.add (.add WrO Q0) XB) Q9)
private def Yps:FQ.R:=.le Qn (.sub (.sub WRJ XI) XB)
private def Ypt:FQ.R:=.le Qn WrT
private def B7:FQ.R:=.le Qn (.add (.sub QIx QS) Vc)
private def Ypu:FQ.R:=.le Qn (.add (.sub Q6Z Qcr) QT)
private def Ypv:FQ.R:=.le Qn (.sub ZTF Q0)
private def YdN:FQ.R:=.le Qn QAn
private def Ypw:FQ.R:=.le Qn (.add (.add Qb4 QmV) QF)
private def Be:FQ.R:=.le Qn (.sub QI Q8)
private def UW:FQ.R:=.le Qn (.add (.add WbE ZL) X9)
private def Ypx:FQ.R:=.le Qn (.add (.add (.add ZgX QT) XI) QF)
private def Yg3:FQ.R:=.le Qn (.sub (.add WRU QcU) Qao)
private def Yg4:FQ.R:=.le Qn (.sub (.sub WRJ XB) VC)
private def Yab:FQ.R:=.le Qn (.add (.sub Q7l QP) Vc)
private def YdO:FQ.R:=.le Qn (.sub (.sub ZgZ X9) Qao)
private def B8:FQ.R:=.le Qn (.add ZfE QT)
private def Yg5:FQ.R:=.le Qn (.add QpZ Q0)
private def Yg6:FQ.R:=.le Qn (.add QBy Q0)
private def Ypy:FQ.R:=.le Qn (.sub (.sub (.add Q6Z XK) QW) Qc4)
private def RM:FQ.R:=.le Qn ZT2
private def Yg7:FQ.R:=.le Qn (.sub (.add WkW Vj) QK)
private def Ky:FQ.R:=.le Qn (.sub Z3 QQ)
private def YdP:FQ.R:=.le Qn (.add W2q QI)
private def YdQ:FQ.R:=.le Qn (.sub Zfk QI)
private def YdR:FQ.R:=.le Qn (.sub (.sub (.add (.mul (-4) QW) VK) QI) Qea)
private def YdS:FQ.R:=.le Qn (.add (.add WkY VE) XT)
private def Kz:FQ.R:=.le Qn (.add WrO QF)
private def YpA:FQ.R:=.le Qn (.sub (.sub (.add ZfR VE) QH) QcU)
private def KA:FQ.R:=.le Qn (.sub (.add W3C Qc4) Qcd)
private def Ycs:FQ.R:=.le Qn (.sub (.sub (.add XT XB) ZL) Qao)
private def JL:FQ.R:=.le Qn (.sub XMw ZL)
private def Yg8:FQ.R:=.le Qn (.sub (.sub ZgY XB) VC)
private def YdT:FQ.R:=.le Qn (.sub (.sub ZgY XB) X9)
private def YdU:FQ.R:=.le Qn (.sub (.sub ZgZ ZL) Qao)
private def YpB:FQ.R:=.le Qn (.sub XB QF)
private def RN:FQ.R:=.le Qn (.add (.add WxU QcU) QP)
private def YpC:FQ.R:=.le Qn (.sub (.sub (.add Z9 ZL) X9) VC)
private def YpD:FQ.R:=.le Qn (.add (.sub Qcn ZL) QF)
private def Ya7:FQ.R:=.le Qn (.add (.sub (.sub (.add QH VK) QI) VE) Z9)
private def YdV:FQ.R:=.le Qn (.add (.add WkY VS) Vc)
private def YpE:FQ.R:=.le Qn (.add (.sub QnL Q9) XT)
private def YpF:FQ.R:=.le Qn (.sub XMi Q3)
private def Yg9:FQ.R:=.le Qn (.sub XMT QW)
private def Yct:FQ.R:=.le Qn (.sub (.add (.add (.sub QBy VK) QJ) XK) XT)
private def Yha:FQ.R:=.le Qn (.add (.add ZfD Vc) XL)
private def YpG:FQ.R:=.le Qn (.add (.sub QqW QQ) V5)
private def Yhb:FQ.R:=.le Qn (.add (.add WRH Q8) Q3)
private def YdW:FQ.R:=.le Qn (.add (.sub Qsw Q4) Vc)
private def Rv:FQ.R:=.le Qn (.add Xgo QP)
private def Yhc:FQ.R:=.le Qn (.sub (.add WkW XL) QP)
private def YpH:FQ.R:=.le Qn (.add (.sub Qcn ZL) Q9)
private def YpI:FQ.R:=.le Qn (.add (.add WkX XI) Q4)
private def Yhd:FQ.R:=.le Qn (.sub (.add WrW Qc4) Qcd)
private def Yhe:FQ.R:=.le Qn (.sub (.sub (.add Z9 XB) ZL) Qao)
private def Yac:FQ.R:=.le Qn (.add (.add Wgj XB) VC)
private def UX:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA Qb3) Wly) Vp) QS)
private def Ycu:FQ.R:=.le Qn (.sub (.add (.add ZVT Qc4) QI) QS)
private def YdX:FQ.R:=.le Qn (.sub (.add (.add ZVT Qg5) QI) QS)
private def BV:FQ.R:=.le Qn (.sub XIn QwT)
private def Yhf:FQ.R:=.le Qn (.sub (.add QrG Z9) QI)
private def YpJ:FQ.R:=.le Qn (.add (.sub (.add Qme VK) Qcz) XL)
private def YpK:FQ.R:=.le Qn (.add (.add Xhb V5) Vc)
private def YpL:FQ.R:=.le Qn (.add (.sub (.sub QH VK) QbQ) Qcz)
private def Ur:FQ.R:=.le Qn (.add (.add QZ8 X9) Qcd)
private def Yhg:FQ.R:=.le Qn (.add (.add Q1 Qft) QP)
private def YpM:FQ.R:=.le Qn (.add (.sub Zfm QcX) X9)
private def Yhh:FQ.R:=.le Qn (.sub (.add QFk QfM) QP)
private def YpN:FQ.R:=.le Qn (.sub (.add Z9 QcU) Qnw)
private def Yhi:FQ.R:=.le Qn (.sub (.sub (.add ZfR XK) QW) Qft)
private def YpO:FQ.R:=.le Qn (.add (.add QDZ Vj) ZL)
private def YpP:FQ.R:=.le Qn (.add (.sub WHl Qfu) QcX)
private def Yhj:FQ.R:=.le Qn (.add QW0 Vp)
private def Ycv:FQ.R:=.le Qn (.sub Q28 Vp)
private def Rw:FQ.R:=.le Qn (.sub (.add Z9 Qc4) QwT)
private def R7:FQ.R:=.le Qn (.add (.sub (.add WkV XI) VC) Q4)
private def YpQ:FQ.R:=.le Qn (.add QF XI)
private def Yhk:FQ.R:=.le Qn (.sub (.add Qme XT) QI)
private def YpR:FQ.R:=.le Qn (.add (.sub (.add QBy VK) Qcz) Vc)
private def YpS:FQ.R:=.le Qn (.add (.add WkY VE) V5)
private def YpT:FQ.R:=.le Qn (.add (.sub (.sub QW VK) Qea) Qcz)
private def YpU:FQ.R:=.le Qn (.sub XIF Q3)
private def YpV:FQ.R:=.le Qn (.add (.sub W2s Qcm) Q3)
private def YpW:FQ.R:=.le Qn (.sub WQu QW)
private def Yhl:FQ.R:=.le Qn (.add Qsw QP)
private def YpX:FQ.R:=.le Qn (.sub (.add XK Qg5) QCF)
private def Us:FQ.R:=.le Qn (.add XIx XL)
private def YpY:FQ.R:=.le Qn (.add (.sub Zfm Qb3) ZL)
private def YpZ:FQ.R:=.le Qn (.add (.sub Qb4 QH) Z9)
private def Yp0:FQ.R:=.le Qn Xkm
private def Ya8:FQ.R:=.le Qn (.add (.sub WkS QJ) QQ)
private def YdY:FQ.R:=.le Qn (.add (.sub (.add ZgY VK) VC) Vj)
private def RO:FQ.R:=.le Qn (.sub (.add (.sub Wgk XI) VC) Q4)
private def Yhm:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA QcX) Wly) Vp) Q4)
private def Yp1:FQ.R:=.le Qn (.sub QnL XI)
private def YdZ:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub QAg WGL) Qg4) QGN) Z9) QQ) QW9) XL)
private def Yp2:FQ.R:=.le Qn (.sub (.add QW0 QS) QP)
private def Yhn:FQ.R:=.le Qn (.add (.sub Zfi Q4) QS)
private def Ya9:FQ.R:=.le Qn (.add WkS XI)
private def Yba:FQ.R:=.le Qn (.sub XIo QS)
private def Yhp:FQ.R:=.le Qn (.sub XIo QCF)
private def Yp3:FQ.R:=.le Qn (.add (.sub Zfo Qg5) Qao)
private def Yhq:FQ.R:=.le Qn (.sub QQ Vj)
private def Yad:FQ.R:=.le Qn XMY
private def Yhr:FQ.R:=.le Qn (.add QpZ QW)
private def Yp4:FQ.R:=.le Qn (.sub QPN QW)
private def BW:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub QPU QmV) Vp) QJ) Zgj) Qft) Wlt)
private def J9:FQ.R:=.le Qn (.sub (.sub W3u Z9) XB)
private def Yp5:FQ.R:=.le Qn (.sub (.sub WRJ XB) ZL)
private def Yhs:FQ.R:=.le Qn (.sub (.sub QqW QW) QP)
private def Yp6:FQ.R:=.le Qn (.sub (.sub Qri QJ) QH)
private def Yp7:FQ.R:=.le Qn (.add (.sub Qcn QI) QJ)
private def Ycw:FQ.R:=.le Qn Zhd
private def Yp8:FQ.R:=.le Qn (.add XMi Wk)
private def Yp9:FQ.R:=.le Qn (.sub QH Wk)
private def Ycx:FQ.R:=.le Qn (.sub (.add QrF VE) Q5)
private def Yd1:FQ.R:=.le Qn (.add (.add WkX Z9) XT)
private def Ybb:FQ.R:=.le Qn (.sub (.add Qcn QH) QW)
private def Ybc:FQ.R:=.le Qn (.add Qcn Xa)
private def KB:FQ.R:=.le Qn (.add QnL Vc)
private def Yqa:FQ.R:=.le Qn (.add W2q Q8)
private def Yqb:FQ.R:=.le Qn (.add Xgp Q9)
private def Yd2:FQ.R:=.le Qn (.add (.sub (.sub Zn Q3) QF) XK)
private def Yd3:FQ.R:=.le Qn (.sub XIF Q9)
private def Yqd:FQ.R:=.le Qn (.sub XMi QW)
private def Yqe:FQ.R:=.le Qn (.add W2q QQ)
private def Yqf:FQ.R:=.le Qn (.sub Wk9 QQ)
private def RP:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub QSu Qnw) Vp) QJ) Zgj) QcX) Zgv)
private def Yqg:FQ.R:=.le Qn W3C
private def Yht:FQ.R:=.le Qn (.sub Wla Wk)
private def Yqh:FQ.R:=.le Qn (.add (.sub Qcn QF) XK)
private def BO:FQ.R:=.le Qn (.add Q8 Q4)
private def Yhu:FQ.R:=.le Qn (.sub (.add Z3 QF) QH)
private def Rx:FQ.R:=.le Qn (.add QS QP)
private def Yhv:FQ.R:=.le Qn (.sub ZwZ QH)
private def Yhw:FQ.R:=.le Qn (.sub WfZ Wk)
private def Yhx:FQ.R:=.le Qn (.sub (.add WrW Qb3) ZL)
private def Yqi:FQ.R:=.le Qn (.add Zza VE)
private def Yhy:FQ.R:=.le Qn (.add QqW QJ)
private def Yqj:FQ.R:=.le Qn (.add W2q QK)
private def Yqk:FQ.R:=.le Qn (.sub Wla QK)
private def Yhz:FQ.R:=.le Qn (.add (.sub Zfn QcU) VC)
private def YhA:FQ.R:=.le Qn (.sub (.sub Qoh QP) QT)
private def BX:FQ.R:=.le Qn (.add Q4 QS)
private def Yd4:FQ.R:=.le Qn (.add W2q Q0)
private def Yd5:FQ.R:=.le Qn (.sub Wla Q0)
private def KC:FQ.R:=.le Qn (.sub W2g Q8)
private def Ycy:FQ.R:=.le Qn (.add (.add QZ8 XI) XB)
private def R8:FQ.R:=.le Qn (.add QrG QQ)
private def YhB:FQ.R:=.le Qn (.add (.add ZgW XL) Q9)
private def Yql:FQ.R:=.le Qn (.sub WfZ QK)
private def Yd6:FQ.R:=.le Qn (.sub (.add QBy V5) QJ)
private def Ycz:FQ.R:=.le Qn (.add (.sub (.sub Xhf QJ) XK) XT)
private def Yd7:FQ.R:=.le Qn (.add Qri Q9)
private def Ut:FQ.R:=.le Qn Wk0
private def Yqm:FQ.R:=.le Qn (.sub (.sub Vp XL) Q3)
private def Yqn:FQ.R:=.le Qn (.add (.sub (.add Zxa ZL) VC) QP)
private def Yqo:FQ.R:=.le Qn (.add (.add WbE X9) VC)
private def Yqp:FQ.R:=.le Qn (.sub (.add QFk QcU) Q0)
private def KD:FQ.R:=.le Qn (.sub (.add QFk Qb3) QT)
private def YcA:FQ.R:=.le Qn (.add (.sub Qcn QK) Q4)
private def Yqq:FQ.R:=.le Qn (.sub WfZ Q0)
private def YcB:FQ.R:=.le Qn (.sub WkS XK)
private def YhC:FQ.R:=.le Qn (.add (.add Wgj XI) VC)
private def YhD:FQ.R:=.le Qn (.add W2q Wk)
private def R9:FQ.R:=.le Qn (.add (.add QZ8 ZL) Qao)
private def Yd8:FQ.R:=.le Qn (.add QqW XK)
private def Yqr:FQ.R:=.le Qn (.sub (.sub Z3 Q4) QS)
private def Yqs:FQ.R:=.le Qn (.add (.add Qcn XT) WI)
private def YhE:FQ.R:=.le Qn (.sub (.sub Z3 Q8) Q4)
private def Yqt:FQ.R:=.le Qn (.add QnL XT)
private def YhF:FQ.R:=.le Qn (.add Qri Q3)
private def Yqu:FQ.R:=.le Qn (.sub (.add Qcn VK) QW)
private def Yqv:FQ.R:=.le Qn (.sub ZTE QF)
private def Ka:FQ.R:=.le Qn (.sub (.add QFk Qft) QP)
private def Ybd:FQ.R:=.le Qn (.sub (.sub Qoh QS) QK)
private def Yd9:FQ.R:=.le Qn (.sub QPN QK)
private def Rf:FQ.R:=.le Qn (.add QrG Q8)
private def Yae:FQ.R:=.le Qn (.sub Xhl QS)
private def Ry:FQ.R:=.le Qn (.add (.add QZ8 ZL) X9)
private def Yaf:FQ.R:=.le Qn (.add Qoh XL)
private def Yqw:FQ.R:=.le Qn (.add (.sub WrO Vj) QT)
private def YhG:FQ.R:=.le Qn (.sub (.add Q3 XI) Wk)
private def YhH:FQ.R:=.le Qn (.sub (.sub QPN Wk) XB)
private def Yea:FQ.R:=.le Qn (.add ZgW Q9)
private def Yqx:FQ.R:=.le Qn (.add (.add QDZ XI) XB)
private def YhI:FQ.R:=.le Qn (.sub (.sub (.sub Qcn XT) XK) Vj)
private def YhJ:FQ.R:=.le Qn (.add (.add WrO Wk) Q9)
private def Yqy:FQ.R:=.le Qn (.add (.sub XhA XL) Q3)
private def Yqz:FQ.R:=.le Qn (.sub (.sub (.add Qfn QH) QP) XT)
private def Yag:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub (.mul 6 QQ) Qut) VE) QH) Zgj) Qb3) WGV)
private def KE:FQ.R:=.le Qn (.sub (.add Qcn Z9) Q9)
private def KF:FQ.R:=.le Qn (.sub (.add Qcn QT) Q0)
private def YhK:FQ.R:=.le Qn (.add QS QK)
private def YhL:FQ.R:=.le Qn (.add (.add ZgW XI) Q9)
private def YhM:FQ.R:=.le Qn (.sub (.sub (.add Vc Q3) Wk) Q9)
private def YqA:FQ.R:=.le Qn (.add (.add (.sub (.sub Qcn Vc) Q3) Wk) Q9)
private def Yeb:FQ.R:=.le Qn (.add (.add V5 XK) XB)
private def YqB:FQ.R:=.le Qn (.sub (.add QPN Wk) Qb3)
private def YqC:FQ.R:=.le Qn (.sub (.add QBy VS) QJ)
private def YqD:FQ.R:=.le Qn (.add Qri QQ)
private def YqE:FQ.R:=.le Qn (.sub (.add (.add Qcn QH) QK) Qft)
private def YqF:FQ.R:=.le Qn (.sub (.add Qil Vp) Q3)
private def YqG:FQ.R:=.le Qn (.sub (.add ZgW Q3) QK)
private def YqH:FQ.R:=.le Qn (.add QFj Q0)
private def YqI:FQ.R:=.le Qn (.add (.sub (.add ZgW VC) Qb3) Q9)
private def YqJ:FQ.R:=.le Qn (.sub (.sub (.add QH Vc) QP) Qfu)
private def YqK:FQ.R:=.le Qn (.sub (.add (.sub Vp XB) Qfu) Q3)
private def YqL:FQ.R:=.le Qn (.add (.sub (.sub Qcn Qnw) XK) Q9)
private def YqM:FQ.R:=.le Qn (.add (.add (.sub WrO Vj) QT) QcX)
private def Yec:FQ.R:=.le Qn (.add (.add QZ8 XB) ZL)
private def YqN:FQ.R:=.le Qn (.add (.sub QpZ QK) Qft)
private def YqO:FQ.R:=.le Qn (.sub Q5 Q9)
private def YqP:FQ.R:=.le Qn (.add (.add ZfD XI) XB)
private def YhO:FQ.R:=.le Qn (.add QnL VS)
private def YqQ:FQ.R:=.le Qn (.add (.sub QxJ Qfn) VS)
private def YqR:FQ.R:=.le Qn (.add (.sub (.add Qme QP) XL) Q3)
private def YqS:FQ.R:=.le Qn (.sub (.add (.sub Qb4 QCI) QfA) Vj)
private def YhP:FQ.R:=.le Qn (.sub (.sub QqW QW) Q4)
private def YqT:FQ.R:=.le Qn (.sub (.add (.add Wk9 QW) XL) QP)
private def YqU:FQ.R:=.le Qn (.sub (.add (.sub Qb4 QxJ) Qcm) Vc)
private def YqV:FQ.R:=.le Qn (.add (.add XT VE) XI)
private def YqW:FQ.R:=.le Qn (.sub (.add VE Vj) QcX)
private def YqX:FQ.R:=.le Qn (.sub (.sub (.add Qcz QW) QK) QF)
private def YqY:FQ.R:=.le Qn (.sub XMp QT)
private def YhQ:FQ.R:=.le Qn (.add (.add (.sub (.sub Qcn QfM) Q3) QT) Q9)
private def YqZ:FQ.R:=.le Qn (.add (.sub (.add QpZ QT) QcX) Q9)
private def Yq0:FQ.R:=.le Qn (.add (.sub ZgW Vj) QcX)
private def YhR:FQ.R:=.le Qn (.sub Q28 Qft)
private def Yq1:FQ.R:=.le Qn (.sub (.add (.sub QPN QK) Qft) Q9)
private def Yah:FQ.R:=.le Qn (.add Wla Q9)
private def Yq3:FQ.R:=.le Qn (.add (.sub (.sub Q28 Q3) Vj) QT)
private def YcC:FQ.R:=.le Qn (.sub Xhl Q4)
private def YhS:FQ.R:=.le Qn (.add (.add (.sub (.sub Qcn Vc) Q3) QK) Q9)
private def Yq4:FQ.R:=.le Qn (.add QW0 Qft)
private def YhT:FQ.R:=.le Qn (.sub Q28 XB)
private def Yq5:FQ.R:=.le Qn (.sub (.add (.sub QPN QK) XB) Q9)
private def YhU:FQ.R:=.le Qn (.sub (.sub XK Vj) Q9)
private def Yq6:FQ.R:=.le Qn (.add (.add (.sub (.sub Qcn QfA) Q3) QT) VS)
private def YhV:FQ.R:=.le Qn (.add QW0 XB)
private def Yq7:FQ.R:=.le Qn (.add (.add WrO Q0) Q9)
private def Yq8:FQ.R:=.le Qn (.sub (.add Q3 Vj) Q0)
private def Yq9:FQ.R:=.le Qn (.sub (.sub QPN Q0) XI)
private def Yra:FQ.R:=.le Qn (.sub (.sub QPN QK) Vj)
private def Yrb:FQ.R:=.le Qn (.sub (.add Q28 Vj) Q9)
private def Yrc:FQ.R:=.le Qn (.add (.add QpZ QP) XL)
private def Yrd:FQ.R:=.le Qn (.sub (.sub Qoh QW) QS)
private def Yed:FQ.R:=.le Qn (.add (.add WbE XB) ZL)
private def Yre:FQ.R:=.le Qn (.sub (.add QW Vj) QK)
private def Yrf:FQ.R:=.le Qn (.sub (.sub Qoh QS) QP)
private def YhW:FQ.R:=.le Qn (.sub QS Q4)
private def YhX:FQ.R:=.le Qn (.add QrF Q8)
private def Yrg:FQ.R:=.le Qn (.sub (.add QW Vj) QP)
private def Yrh:FQ.R:=.le Qn (.sub VE QF)
private def Yri:FQ.R:=.le Qn (.add QpZ QK)
private def Yrj:FQ.R:=.le Qn (.add (.add ZgW Vj) Q9)
private def YhY:FQ.R:=.le Qn (.sub (.add WrW Qb3) X9)
private def YhZ:FQ.R:=.le Qn (.add QBy QK)
private def Yh0:FQ.R:=.le Qn (.sub (.sub VE XI) QF)
private def Yrk:FQ.R:=.le Qn (.add (.add Qcn Z9) QT)
private def Yrl:FQ.R:=.le Qn (.add XhA QF)
private def Yrm:FQ.R:=.le Qn (.sub (.sub XK XB) Q9)
private def Yrn:FQ.R:=.le Qn (.add Wk9 Q9)
private def Yee:FQ.R:=.le Qn (.sub (.sub QqW QS) QK)
private def Yh1:FQ.R:=.le Qn (.sub WkS XT)
private def Yh2:FQ.R:=.le Qn (.add (.add Qcn XT) Xa)
private def YcD:FQ.R:=.le Qn (.sub (.add WHl Qb3) VC)
private def YcE:FQ.R:=.le Qn (.sub (.sub QqW QS) QT)
private def Ybe:FQ.R:=.le Qn (.sub Zfj QQ)
private def Yef:FQ.R:=.le Qn (.add QnL XK)
private def Ybf:FQ.R:=.le Qn XIA
private def UY:FQ.R:=.le Qn (.add (.sub Zfl QcX) ZL)
private def Ybg:FQ.R:=.le Qn (.sub (.sub QnL Q4) QP)
private def B9:FQ.R:=.le Qn (.add Qcn Q0)
private def Yeg:FQ.R:=.le Qn (.add (.sub Qcn QS) Q8)
private def Yh3:FQ.R:=.le Qn (.sub (.add Wgq QjL) QkU)
private def Yro:FQ.R:=.le Qn (.sub (.sub Qsw Q3) QT)
private def Yh4:FQ.R:=.le Qn (.add (.sub Qcn Q0) QS)
private def Ybh:FQ.R:=.le Qn (.sub (.add QFk QcX) QK)
private def Yeh:FQ.R:=.le Qn (.add (.add WbD Vj) XI)
private def Yei:FQ.R:=.le Qn (.add (.add QZ8 ZL) VC)
private def Yh5:FQ.R:=.le Qn (.sub (.add Qcn VK) Wk)
private def RQ:FQ.R:=.le Qn (.sub (.add WHl Qc4) Qcd)
private def Yej:FQ.R:=.le Qn (.add (.add QDZ ZL) Qao)
private def Yrp:FQ.R:=.le Qn (.add XMi QQ)
private def Yrq:FQ.R:=.le Qn (.sub (.sub ZgZ VC) Qcd)
private def Yrr:FQ.R:=.le Qn (.sub (.sub Q3 WI) Q9)
private def Yrs:FQ.R:=.le Qn (.add (.add ZfD V5) VS)
private def Yrt:FQ.R:=.le Qn XhA
private def Yru:FQ.R:=.le Qn (.add (.add WRH Q9) Q3)
private def Yrv:FQ.R:=.le Qn (.add (.add ZgX QT) QF)
private def Yek:FQ.R:=.le Qn (.add QpZ Wk)
private def Yh6:FQ.R:=.le Qn (.sub QND Q3)
private def Yh7:FQ.R:=.le Qn (.add QFa QW)
private def Yrw:FQ.R:=.le Qn (.add (.sub XMS QfA) QbQ)
private def Ybi:FQ.R:=.le Qn (.add QqW XL)
private def Yrx:FQ.R:=.le Qn (.sub (.add ZWf Qfu) XB)
private def Yel:FQ.R:=.le Qn (.sub W2g QF)
private def Yry:FQ.R:=.le Qn (.sub (.sub QpZ QQ) QS)
private def Yrz:FQ.R:=.le Qn (.add (.sub ZWf Qcz) Qfu)
private def YrA:FQ.R:=.le Qn (.add WRJ QS)
private def YrB:FQ.R:=.le Qn (.sub (.sub Qme QW) QF)
private def YrC:FQ.R:=.le Qn (.add (.sub QrG QI) QF)
private def YrD:FQ.R:=.le Qn (.sub (.add Zw1 Q3) Wk)
private def YcF:FQ.R:=.le Qn (.sub Zxi Q8)
private def YrE:FQ.R:=.le Qn XIB
private def YrF:FQ.R:=.le Qn (.add (.add (.sub Qcn VE) XL) QF)
private def Yai:FQ.R:=.le Qn (.add Xkm QH)
private def YrG:FQ.R:=.le Qn (.sub (.add WkS QW) QK)
private def YrH:FQ.R:=.le Qn (.add QrF VE)
private def YrI:FQ.R:=.le Qn (.sub (.add ZTE Q5) QH)
private def Ybj:FQ.R:=.le Qn (.sub (.add W3C Qg5) QkU)
private def YrJ:FQ.R:=.le Qn (.sub (.add Zw1 Q3) WI)
private def Yh8:FQ.R:=.le Qn (.sub (.add Qb4 QQ) Vj)
private def YcG:FQ.R:=.le Qn (.sub (.add (.add (.sub QpZ VE) QH) Z9) V5)
private def YrK:FQ.R:=.le Qn (.sub (.add QFk QfM) Q8)
private def Yh9:FQ.R:=.le Qn (.sub W2g QQ)
private def YrL:FQ.R:=.le Qn (.add XL4 Q8)
private def YrM:FQ.R:=.le Qn (.add (.sub Qcn XI) Q0)
private def Yia:FQ.R:=.le Qn (.sub ZTG WI)
private def Yib:FQ.R:=.le Qn (.add Qoh Xa)
private def Yic:FQ.R:=.le Qn (.add (.sub Zfn Qc4) VC)
private def KG:FQ.R:=.le Qn (.sub QK Q4)
private def Yid:FQ.R:=.le Qn (.sub XB Q0)
private def Yie:FQ.R:=.le Qn (.add W2q WI)
private def Yif:FQ.R:=.le Qn (.sub (.add Qcn VK) WI)
private def Yig:FQ.R:=.le Qn (.sub (.add WRU Qb3) ZL)
private def Uu:FQ.R:=.le Qn (.sub QND Q4)
private def Yih:FQ.R:=.le Qn (.sub ZT2 Q9)
private def Yii:FQ.R:=.le Qn (.add (.add WxU QfM) Q9)
private def YcH:FQ.R:=.le Qn (.sub (.add WRU Qft) XB)
private def Yij:FQ.R:=.le Qn (.add (.sub QW V5) QJ)
private def Yik:FQ.R:=.le Qn (.sub (.sub (.add XK Vc) XL) XI)
private def Yil:FQ.R:=.le Qn (.sub (.sub (.sub QBy QJ) XK) Vc)
private def KH:FQ.R:=.le Qn (.add (.sub Qcn QQ) Q8)
private def RR:FQ.R:=.le Qn (.sub (.add Zhh Qc4) Qao)
private def Ybk:FQ.R:=.le Qn (.sub (.sub (.add Z9 XB) ZL) VC)
private def Ybl:FQ.R:=.le Qn (.sub QND Q8)
private def Yim:FQ.R:=.le Qn (.sub Xhf QF)
private def Yin:FQ.R:=.le Qn (.add (.add WxU Qcz) QF)
private def Yio:FQ.R:=.le Qn (.sub (.add (.sub QW Vp) Qfu) XI)
private def Yip:FQ.R:=.le Qn (.add (.sub QH XT) QJ)
private def Yiq:FQ.R:=.le Qn (.sub (.sub (.sub Qme QJ) Vc) Vj)
private def Yir:FQ.R:=.le Qn (.add Zza QQ)
private def Kc:FQ.R:=.le Qn (.sub (.add WRU QcU) VC)
private def Yak:FQ.R:=.le Qn (.sub (.sub WRJ XB) X9)
private def Yis:FQ.R:=.le Qn (.sub ZT9 Q0)
private def Yit:FQ.R:=.le Qn (.sub (.add XMS Qea) VS)
private def Yiu:FQ.R:=.le Qn (.add Q28 Q9)
private def Yiv:FQ.R:=.le Qn (.add (.add Q1 QbQ) QF)
private def Yiw:FQ.R:=.le Qn (.add (.sub (.sub Zn QW) Q3) VE)
private def Yix:FQ.R:=.le Qn (.sub (.add QFk QfA) QF)
private def Yiy:FQ.R:=.le Qn (.sub WHd QH)
private def Yal:FQ.R:=.le Qn (.sub (.add XK QcU) Qut)
private def Yiz:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub (.mul 6 Q3) Qil) Vp) QJ) Zgj) QfM) Qqs)
private def YiA:FQ.R:=.le Qn (.sub QS Q9)
private def YiB:FQ.R:=.le Qn (.add Zxs QT)
private def YiC:FQ.R:=.le Qn (.add QpZ Z9)
private def Yen:FQ.R:=.le Qn (.sub (.add Qcn XB) QT)
private def YiD:FQ.R:=.le Qn (.add Qb4 VK)
private def YiE:FQ.R:=.le Qn (.sub (.sub QnL Q4) QS)
private def YcI:FQ.R:=.le Qn (.sub Zn Q3)
private def YiF:FQ.R:=.le Qn (.sub (.sub XMk VE) XL)
private def YiG:FQ.R:=.le Qn (.sub (.add (.sub Q3 VK) QfM) Vj)
private def YiH:FQ.R:=.le Qn (.add (.add WkY VS) XL)
private def YiI:FQ.R:=.le Qn (.sub (.sub QJ Q8) QW)
private def YiJ:FQ.R:=.le Qn (.sub QPN XK)
private def YiK:FQ.R:=.le Qn (.add (.add QZ8 XB) X9)
private def KI:FQ.R:=.le Qn (.sub Zn QQ)
private def YiL:FQ.R:=.le Qn (.add (.sub QCI QfA) XL)
private def YiM:FQ.R:=.le Qn (.add (.sub (.add QpZ QT) Vj) Q9)
private def YcJ:FQ.R:=.le Qn (.add ZfE Q4)
private def YcK:FQ.R:=.le Qn (.sub (.add WrW QcX) ZL)
private def Ybm:FQ.R:=.le Qn (.sub (.sub Qoh Q4) QP)
private def YiN:FQ.R:=.le Qn (.sub (.add (.sub Qb4 Qqs) Qcm) XL)
private def YiO:FQ.R:=.le Qn (.sub (.sub XIs QP) QF)
private def Yeo:FQ.R:=.le Qn (.add Qb4 Vc)
private def Yep:FQ.R:=.le Qn (.sub (.add XK XI) Qb3)
private def YiP:FQ.R:=.le Qn (.sub (.sub (.add QfM Q3) Q0) Q9)
private def YiQ:FQ.R:=.le Qn (.sub (.sub Qsw QP) QT)
private def YiR:FQ.R:=.le Qn (.add (.add V5 XK) XI)
private def YiS:FQ.R:=.le Qn (.sub Zxi Q4)
private def Ybn:FQ.R:=.le Qn (.add XIx Vc)
private def YiT:FQ.R:=.le Qn (.add (.sub (.add QBy QK) Qft) QF)
private def YiU:FQ.R:=.le Qn (.add (.sub (.sub Qcn VE) XL) Qft)
private def Yeq:FQ.R:=.le Qn (.sub (.add Wgq Qb3) VC)
private def Yer:FQ.R:=.le Qn (.sub (.sub Qsw QS) QT)
private def YiV:FQ.R:=.le Qn (.sub (.add (.sub QPN QT) Qft) Q9)
private def YiW:FQ.R:=.le Qn (.add (.add (.sub (.sub Qcn VS) QW) QP) QF)
private def YiX:FQ.R:=.le Qn (.add Wk9 Qfu)
private def Yes:FQ.R:=.le Qn (.sub Q28 Vj)
private def YiY:FQ.R:=.le Qn (.sub (.add (.sub QPN QT) Vj) Q9)
private def Kd:FQ.R:=.le Qn (.sub Xhl Q8)
private def Yet:FQ.R:=.le Qn (.add QW0 XL)
private def YiZ:FQ.R:=.le Qn (.add (.add WrO QP) Q9)
private def Yeu:FQ.R:=.le Qn (.sub QPN Z9)
private def Yi0:FQ.R:=.le Qn (.add (.add QDZ XI) ZL)
private def Yev:FQ.R:=.le Qn (.sub Zn QF)
private def Yew:FQ.R:=.le Qn (.add (.sub (.sub (.add QW Vp) QJ) XK) XT)
private def Yi1:FQ.R:=.le Qn (.sub (.add Zhh Qfu) XI)
private def Yi2:FQ.R:=.le Qn (.add (.add ZfD Vc) Vj)
private def Yex:FQ.R:=.le Qn (.add Qcn QS)
private def Yi3:FQ.R:=.le Qn (.sub (.sub QH Q4) Q3)
private def Yi4:FQ.R:=.le Qn (.sub WkS Z9)
private def Yi5:FQ.R:=.le Qn (.sub (.add WrW QcU) VC)
private def KK:FQ.R:=.le Qn (.add (.add WbE XB) X9)
private def Yi6:FQ.R:=.le Qn (.add (.sub Wk9 XL) Q0)
private def Yi7:FQ.R:=.le Qn (.add (.sub (.add QBy QT) Vj) QF)
private def Yi8:FQ.R:=.le Qn (.sub (.add Zfi Vj) QT)
private def Yi9:FQ.R:=.le Qn (.sub (.sub XIs QK) QF)
private def Yja:FQ.R:=.le Qn (.sub (.sub (.add QfM Q3) WI) Q9)
private def Yjb:FQ.R:=.le Qn (.add (.sub (.add QpZ QP) Qfu) Q9)
private def Yjc:FQ.R:=.le Qn (.add (.sub ZgW Vc) Qfu)
private def YcL:FQ.R:=.le Qn (.add Qcn QK)
private def Yjd:FQ.R:=.le Qn (.sub Zfi Qfu)
private def Yje:FQ.R:=.le Qn (.sub (.add (.sub ZTF QP) Qfu) QF)
private def Yey:FQ.R:=.le Qn (.sub (.add Wgq Qb3) X9)
private def Yez:FQ.R:=.le Qn (.add (.add QZ8 XI) ZL)
private def Yjf:FQ.R:=.le Qn (.add QW0 Qfu)
private def Yjg:FQ.R:=.le Qn (.sub Zfi XL)
private def Yjh:FQ.R:=.le Qn (.sub (.add (.sub ZTF QP) XL) QF)
private def Yji:FQ.R:=.le Qn (.add Wk9 XL)
private def Yjj:FQ.R:=.le Qn (.add (.add ZgX QP) QF)
private def Yjk:FQ.R:=.le Qn (.add Qb4 Q3)
private def Yjl:FQ.R:=.le Qn ZTI
private def YcM:FQ.R:=.le Qn (.add Qb4 V5)
private def Yjm:FQ.R:=.le Qn (.add (.sub Zfo Qc4) Qao)
private def Yjn:FQ.R:=.le Qn (.sub (.add QFk Qfu) QS)
private def Yjo:FQ.R:=.le Qn (.add (.add QZ8 Vj) XB)
private def YeC:FQ.R:=.le Qn (.add QqW QH)
private def Yjp:FQ.R:=.le Qn (.add (.add ZgW XB) Q9)
private def Yjq:FQ.R:=.le Qn (.sub Zfi XI)
private def Yjr:FQ.R:=.le Qn (.add WbH Wk)
private def Yjs:FQ.R:=.le Qn (.sub (.add W3C Qg5) Qcd)
private def YeD:FQ.R:=.le Qn (.sub QT Q4)
private def YeE:FQ.R:=.le Qn (.add ZfL WI)
private def Ybo:FQ.R:=.le Qn (.sub (.add Qcn X9) Wk)
private def Yjt:FQ.R:=.le Qn (.add (.add Qcn V5) QT)
private def Yju:FQ.R:=.le Qn (.sub (.add (.sub Wgk XB) Qao) QS)
private def YeF:FQ.R:=.le Qn (.sub Q3 Wk)
private def Yjv:FQ.R:=.le Qn (.add WbH WI)
private def Yjw:FQ.R:=.le Qn (.sub (.add Qcn VC) Xa)
private def Yjx:FQ.R:=.le Qn (.sub Q3 QT)
private def Yjy:FQ.R:=.le Qn (.sub (.sub (.add Wx6 XK) QW) QcU)
private def Rg:FQ.R:=.le Qn (.add (.sub (.add Zxa XB) X9) QS)
private def Ybp:FQ.R:=.le Qn (.add WrO Wk)
private def Yjz:FQ.R:=.le Qn (.sub ZL QF)
private def YeG:FQ.R:=.le Qn (.sub (.add QJ VK) QH)
private def YeH:FQ.R:=.le Qn (.add (.sub (.add Q1 Qcr) QI) Q3)
private def YeI:FQ.R:=.le Qn (.sub (.add QFk QfA) Q3)
private def YjA:FQ.R:=.le Qn (.add (.sub QIx QS) XL)
private def YjB:FQ.R:=.le Qn (.sub (.sub Qcn V5) Q9)
private def YjC:FQ.R:=.le Qn (.sub Xkf QW)
private def YjD:FQ.R:=.le Qn (.add (.add ZgX QK) QF)
private def YjE:FQ.R:=.le Qn (.add (.sub Qcn XI) QF)
private def YjF:FQ.R:=.le Qn W2c
private def YjG:FQ.R:=.le Qn (.sub (.add Z9 Qc4) QCF)
private def Ybq:FQ.R:=.le Qn (.add (.add Wgj XB) X9)
private def YcN:FQ.R:=.le Qn (.sub (.add Z9 QcU) QwT)
private def YeJ:FQ.R:=.le Qn (.sub QqW Q8)
private def YjH:FQ.R:=.le Qn (.sub (.add Z9 QcX) QwT)
private def YcO:FQ.R:=.le Qn (.add ZTC Q8)
private def YjI:FQ.R:=.le Qn (.sub (.add Z9 QcU) QCF)
private def YjJ:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA Qb3) QxK) Vp) QS)
private def YeK:FQ.R:=.le Qn (.add ZwZ Q4)
private def YeL:FQ.R:=.le Qn (.sub XIn QCF)
private def KL:FQ.R:=.le Qn (.sub (.sub QqW QK) Q0)
private def YjK:FQ.R:=.le Qn (.add (.sub (.add WkV ZL) X9) QP)
private def YjL:FQ.R:=.le Qn (.sub (.add Z9 Qc4) QSp)
private def YjM:FQ.R:=.le Qn (.sub (.sub Qoh Q3) QK)
private def YjN:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA QcU) Wlx) Vp) QP)
private def RS:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA Qb3) Wlx) Vp) QS)
private def Yao:FQ.R:=.le Qn (.sub (.add WHl Qc4) Qao)
private def YcP:FQ.R:=.le Qn (.add (.add QDZ ZL) VC)
private def YjO:FQ.R:=.le Qn (.sub (.add Qcn VK) QI)
private def Ybr:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA QcU) WG0) Vp) QP)
private def YjP:FQ.R:=.le Qn (.sub (.add Qcn XL) WI)
private def Kf:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA Qb3) WG0) Vp) QS)
private def YjQ:FQ.R:=.le Qn (.sub (.add Qcn VS) WI)
private def YjR:FQ.R:=.le Qn (.sub (.add Qcn VS) Wk)
private def YeM:FQ.R:=.le Qn (.add ZT9 Q0)
private def Bg:FQ.R:=.le Qn (.add Qcn WI)
private def KM:FQ.R:=.le Qn (.sub (.add Z9 Qc4) QS)
private def Yap:FQ.R:=.le Qn (.add (.add (.sub WfZ XB) ZL) X9)
private def YcQ:FQ.R:=.le Qn (.sub (.add (.add ZVT QcU) QI) Q4)
private def KN:FQ.R:=.le Qn (.sub (.add WrW Qg5) Qcd)
private def YeN:FQ.R:=.le Qn (.sub (.sub Qoh QT) Wk)
private def YjS:FQ.R:=.le Qn (.add (.add WbE X9) Qao)
private def YeO:FQ.R:=.le Qn (.add (.add Wgj XI) ZL)
private def YjT:FQ.R:=.le Qn (.sub (.add Qcn VS) Q0)
private def YjU:FQ.R:=.le Qn (.sub (.add (.add ZVT QjL) QI) QS)
private def YcR:FQ.R:=.le Qn (.add (.sub Zfo QjL) QkU)
private def YeP:FQ.R:=.le Qn (.sub (.sub Qsw Q0) WI)
private def YeQ:FQ.R:=.le Qn (.add (.add QZ8 VC) Qcd)
private def YjV:FQ.R:=.le Qn (.sub (.sub Qcn XI) Xa)
private def YjW:FQ.R:=.le Qn (.add Vj Wk)
private def KO:FQ.R:=.le Qn (.sub QnL XB)
private def Ybs:FQ.R:=.le Qn (.sub Xhi Q9)
private def YcT:FQ.R:=.le Qn (.add Zxh Q8)
private def YjX:FQ.R:=.le Qn (.sub (.add (.add (.sub QBy Vp) QJ) XK) XT)
private def YjY:FQ.R:=.le Qn (.add (.sub (.add (.add Qhe Q5) Vc) Vj) Q9)
private def YjZ:FQ.R:=.le Qn (.add (.add ZfD XL) Vj)
private def Ybt:FQ.R:=.le Qn (.sub ZTG Q8)
private def Yj0:FQ.R:=.le Qn (.add (.add QZ8 VC) Qao)
private def YeR:FQ.R:=.le Qn (.sub Qoh X9)
private def Yj1:FQ.R:=.le Qn (.sub (.add Xkk QfM) Vj)
private def Ybu:FQ.R:=.le Qn (.add Zy6 QF)
private def Yj2:FQ.R:=.le Qn (.add (.add Wgj VS) XL)
private def Yj3:FQ.R:=.le Qn (.sub (.add (.add ZVT Qfu) QI) QF)
private def Yj4:FQ.R:=.le Qn (.sub QpZ VS)
private def Yj5:FQ.R:=.le Qn (.sub (.add (.add ZVT Qg5) QI) QP)
private def YeS:FQ.R:=.le Qn (.sub (.add (.add ZVT Quu) QI) QK)
private def Yj6:FQ.R:=.le Qn (.add ZTG ZL)
private def YeT:FQ.R:=.le Qn (.add (.add (.sub WfZ X9) VC) Qao)
private def RT:FQ.R:=.le Qn (.sub (.add XLY Qft) XI)
private def Yj7:FQ.R:=.le Qn Xhf
private def Yj8:FQ.R:=.le Qn (.add (.sub (.add QBy Vp) QbQ) V5)
private def Yj9:FQ.R:=.le Qn (.sub Zfi QF)
private def Yka:FQ.R:=.le Qn (.sub (.add (.sub QW Vp) QfM) XL)
private def YeU:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub Xjd QhR) Vp) QJ) Zgj) Qcz) QxJ)
private def Ykb:FQ.R:=.le Qn (.add Wk9 Q8)
private def Ybv:FQ.R:=.le Qn (.add (.sub Zfl Qft) XB)
private def RU:FQ.R:=.le Qn (.sub (.add ZVU QcU) VC)
private def YeV:FQ.R:=.le Qn (.add ZT0 Q3)
private def Ykc:FQ.R:=.le Qn (.sub (.sub (.add (.mul (-4) QW) Vp) QJ) QbQ)
private def Kg:FQ.R:=.le Qn (.sub (.add XLZ Qc4) Qao)
private def YeW:FQ.R:=.le Qn (.sub (.add QJ VK) QW)
private def YeX:FQ.R:=.le Qn (.add (.sub (.add Q1 QbQ) QI) Q9)
private def Yaq:FQ.R:=.le Qn (.sub QFa QT)
private def Bp:FQ.R:=.le Qn (.sub (.add ZVU Qc4) Qao)
private def Yar:FQ.R:=.le Qn (.sub (.add XLY QcU) X9)
private def Ybw:FQ.R:=.le Qn (.sub (.add WGl XI) Q0)
private def YcU:FQ.R:=.le Qn (.add (.sub (.add ZgY VK) Qao) XI)
private def Rz:FQ.R:=.le Qn (.sub (.add XLY Qb3) ZL)
private def Ybx:FQ.R:=.le Qn (.sub (.add XLY Qb3) X9)
private def UZ:FQ.R:=.le Qn (.sub (.add XLY QcX) XB)
private def BI:FQ.R:=.le Qn (.sub (.add XL0 Qc4) Qao)
private def Yby:FQ.R:=.le Qn (.add (.sub (.add W3u VK) X9) XI)
private def Ybz:FQ.R:=.le Qn (.sub (.add XK Qc4) QCF)
private def RV:FQ.R:=.le Qn (.sub (.add XjF Qg5) Qcd)
private def Ykd:FQ.R:=.le Qn (.add ZfL Xa)
private def Yke:FQ.R:=.le Qn (.add Zxh Q4)
private def Ykf:FQ.R:=.le Qn (.add (.sub (.add (.sub QBy QJ) VK) XI) Vc)
private def Ykg:FQ.R:=.le Qn (.sub (.add (.sub (.sub (.add QrF QJ) Q5) XL) XI) QQ)
private def Ykh:FQ.R:=.le Qn (.sub QH QS)
private def Yki:FQ.R:=.le Qn (.sub QW QT)
private def Ykj:FQ.R:=.le Qn (.sub (.add QnL QI) QQ)
private def YeY:FQ.R:=.le Qn (.sub QrF Q8)
private def YcV:FQ.R:=.le Qn (.sub (.add (.sub Wgk XB) VC) QS)
private def YcW:FQ.R:=.le Qn (.sub Q3 Q0)
private def Ykk:FQ.R:=.le Qn (.add (.sub Zw1 QJ) Q8)
private def Ykl:FQ.R:=.le Qn (.sub (.add Qcn X9) WI)
private def Ykm:FQ.R:=.le Qn (.add ZgX QT)
private def Ykn:FQ.R:=.le Qn (.sub (.add Qcn ZL) Q0)
private def Yko:FQ.R:=.le Qn (.add XIw Q4)
private def Ykp:FQ.R:=.le Qn (.add (.sub Zfq Qao) XI)
private def YeZ:FQ.R:=.le Qn (.add (.sub XIA Qcz) Vc)
private def Ye0:FQ.R:=.le Qn (.add (.sub (.sub (.add Q3 VE) QH) Z9) V5)
private def Ye1:FQ.R:=.le Qn (.add (.sub XgT QcX) ZL)
private def Ye2:FQ.R:=.le Qn (.sub (.add (.sub (.sub XgS Q5) Vj) XB) Q8)
private def YcX:FQ.R:=.le Qn (.add Zy6 Q8)
private def Ye3:FQ.R:=.le Qn (.sub Vj QF)
private def Ykq:FQ.R:=.le Qn (.sub (.sub Qoh QW) Q4)
private def Ykr:FQ.R:=.le Qn (.sub (.add (.sub Wgk X9) Qcd) QK)
private def Yks:FQ.R:=.le Qn (.sub X9 Q9)
private def YcY:FQ.R:=.le Qn (.sub (.add ZVU QcU) X9)
private def Yku:FQ.R:=.le Qn (.add (.add WbD XB) X9)
private def Ykv:FQ.R:=.le Qn (.add (.sub Qcn XB) QF)
private def Ykw:FQ.R:=.le Qn (.add (.sub Zfq X9) XI)
private def Ye4:FQ.R:=.le Qn (.add (.add WbD XL) XI)
private def Ye5:FQ.R:=.le Qn (.sub (.add ZVV Qc4) VC)
private def Ykx:FQ.R:=.le Qn (.sub (.sub (.add Q6Z VE) QH) Qb3)
private def YbA:FQ.R:=.le Qn (.sub (.add ZVV QcU) X9)
private def Ye6:FQ.R:=.le Qn (.add (.sub (.add ZgY VK) ZL) Vj)
private def YcZ:FQ.R:=.le Qn (.add QrF Q9)
private def Yky:FQ.R:=.le Qn (.sub (.add QqW QI) Q8)
private def YkA:FQ.R:=.le Qn (.add Zxs QF)
private def YkB:FQ.R:=.le Qn (.add (.add Wgj ZL) Qao)
private def YkC:FQ.R:=.le Qn (.add (.sub ZTG QJ) Q4)
private def Ye7:FQ.R:=.le Qn (.add Wk8 Q9)
private def Ye8:FQ.R:=.le Qn (.add (.add Q1 Qfu) QS)
private def Yc0:FQ.R:=.le Qn (.add (.sub Zfm Qft) ZL)
private def YkD:FQ.R:=.le Qn (.sub (.add QFk Qcz) QS)
private def YkE:FQ.R:=.le Qn (.sub (.add (.sub Wgk Vc) XB) Q9)
private def YkF:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA QfM) QlO) Vp) Q9)
private def YkG:FQ.R:=.le Qn (.sub (.add Qcn Vj) QK)
private def YkH:FQ.R:=.le Qn (.sub XMk Q3)
private def YkI:FQ.R:=.le Qn (.add (.mul (-2) QQ) Q3)
private def YkJ:FQ.R:=.le Qn (.add (.sub Zw1 QI) Q8)
private def YkK:FQ.R:=.le Qn (.add XK QF)
private def YkL:FQ.R:=.le Qn (.add (.sub (.add W3u VK) VC) XI)
private def YkM:FQ.R:=.le Qn (.sub (.add (.sub (.sub XIy Q5) XB) VC) QS)
private def YkN:FQ.R:=.le Qn (.sub (.add Qcn XB) QF)
private def YkO:FQ.R:=.le Qn (.add (.sub Zfn Qb3) X9)
private def YkP:FQ.R:=.le Qn (.add (.add WbE XI) ZL)
private def YkQ:FQ.R:=.le Qn (.sub (.add ZVV Qb3) ZL)
private def YkS:FQ.R:=.le Qn (.add (.sub Zfm QcU) X9)
private def YkT:FQ.R:=.le Qn (.sub (.add Z3 QW) QT)
private def YkU:FQ.R:=.le Qn (.sub (.add (.sub Wgk VS) Vc) QF)
private def YkV:FQ.R:=.le Qn (.add (.add Wgj VS) Vc)
private def YkW:FQ.R:=.le Qn (.sub Q3 QQ)
private def YkX:FQ.R:=.le Qn (.sub (.sub (.add Q6Z XK) QW) QcU)
private def Ye9:FQ.R:=.le Qn (.add (.sub XgT Qg5) Qcd)
private def YkY:FQ.R:=.le Qn (.add (.add WbD XI) X9)
private def Yfa:FQ.R:=.le Qn (.add (.add WbE XB) VC)
private def RW:FQ.R:=.le Qn (.sub (.add XLZ QcU) VC)
private def YkZ:FQ.R:=.le Qn (.add (.sub Zfm Qb3) X9)
private def Yk0:FQ.R:=.le Qn (.sub (.add ZVU Qb3) ZL)
private def Yk1:FQ.R:=.le Qn (.sub QnL VK)
private def Yk2:FQ.R:=.le Qn (.sub XhA QT)
private def Yas:FQ.R:=.le Qn (.sub QND QW)
private def Yk3:FQ.R:=.le Qn (.sub (.add Xki Qcr) XT)
private def Yk4:FQ.R:=.le Qn (.sub Qme VK)
private def Yk5:FQ.R:=.le Qn (.add (.add Qcn Vp) Q3)
private def Yk6:FQ.R:=.le Qn (.add QPN VK)
private def Yk7:FQ.R:=.le Qn (.sub (.add Z9 Qft) QF)
private def Yc1:FQ.R:=.le Qn (.sub XIG Q8)
private def Yfb:FQ.R:=.le Qn (.sub (.sub QpZ Q9) Q4)
private def Yk8:FQ.R:=.le Qn (.sub (.add QI VK) QH)
private def Yfc:FQ.R:=.le Qn (.sub (.sub Qb4 QI) VE)
private def Yk9:FQ.R:=.le Qn (.add Q3 VS)
private def Yfd:FQ.R:=.le Qn (.sub QJ Qnw)
private def Yfe:FQ.R:=.le Qn (.add XjP Qnw)
private def Yla:FQ.R:=.le Qn (.sub W2q WI)
private def Ylb:FQ.R:=.le Qn (.add (.add Qcn VK) Wk)
private def Yff:FQ.R:=.le Qn (.add WkS XB)
private def Yfg:FQ.R:=.le Qn (.sub (.add ZVU Qc4) VC)
private def Ylc:FQ.R:=.le Qn (.add (.add Wgj XB) Qao)
private def Rh:FQ.R:=.le Qn (.sub (.add XLZ QcU) X9)
private def Yfh:FQ.R:=.le Qn (.add QI VK)
private def Yfi:FQ.R:=.le Qn (.add QF Vc)
private def Yld:FQ.R:=.le Qn (.add (.add Wgj VS) XI)
private def Yfj:FQ.R:=.le Qn (.sub Z3 Q9)
private def Yfk:FQ.R:=.le Qn (.add XjP QhR)
private def Yle:FQ.R:=.le Qn (.add XHM Q8)
private def Ylf:FQ.R:=.le Qn (.sub (.add (.sub Wgk VS) Vj) QF)
private def Ylg:FQ.R:=.le Qn (.add (.add Wgj VS) Vj)
private def Ylh:FQ.R:=.le Qn (.sub (.add QFk QfM) QS)
private def Yli:FQ.R:=.le Qn (.sub (.sub QqW Q8) QP)
private def Yat:FQ.R:=.le Qn (.sub (.add ZVU Qft) XB)
private def Ylj:FQ.R:=.le Qn (.sub ZgW QK)
private def Ylk:FQ.R:=.le Qn (.add Z9 Q0)
private def Yll:FQ.R:=.le Qn (.sub (.mul (-2) Q8) Q9)
private def YbB:FQ.R:=.le Qn (.add (.add XjA XB) X9)
private def Ylm:FQ.R:=.le Qn (.add (.add Qcn Vc) QF)
private def Yln:FQ.R:=.le Qn (.add QPN Vj)
private def Ylo:FQ.R:=.le Qn (.add (.add Qcn QS) QP)
private def Ylp:FQ.R:=.le Qn (.sub (.add Z9 Qb3) Q4)
private def Ylq:FQ.R:=.le Qn (.sub (.add ZVU QcX) XB)
private def Ylr:FQ.R:=.le Qn (.sub (.sub Qb4 QF) Vc)
private def Yls:FQ.R:=.le Qn (.sub Qme QW)
private def Yc2:FQ.R:=.le Qn (.add ZfC Q9)
private def Ylt:FQ.R:=.le Qn (.sub (.add XK Qft) QhR)
private def Ylu:FQ.R:=.le Qn (.sub QrG QF)
private def Ylv:FQ.R:=.le Qn (.sub (.add Qme XT) QJ)
private def Ylw:FQ.R:=.le Qn (.sub (.sub QpZ Q9) Q8)
private def Ylx:FQ.R:=.le Qn (.sub (.add (.sub WbD QJ) QfM) XL)
private def Yly:FQ.R:=.le Qn (.add (.add Z3 QI) QF)
private def Ylz:FQ.R:=.le Qn (.add Wq5 QQ)
private def YlA:FQ.R:=.le Qn (.sub (.add (.sub Wgk VS) XI) QF)
private def YlB:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA Qcz) QjM) Vp) QF)
private def YlC:FQ.R:=.le Qn (.sub Qme Q9)
private def YlD:FQ.R:=.le Qn (.sub QSw QK)
private def YlE:FQ.R:=.le Qn (.sub WrO QK)
private def YlF:FQ.R:=.le Qn (.add QF Wk)
private def Yfl:FQ.R:=.le Qn (.sub XIn QSp)
private def YlG:FQ.R:=.le Qn (.sub (.add (.add (.sub Qme VK) QI) VE) Z9)
private def YlH:FQ.R:=.le Qn (.add (.sub (.add QpZ VK) Qea) Vc)
private def YlI:FQ.R:=.le Qn (.sub (.add (.sub WbE QI) Qea) VS)
private def YlJ:FQ.R:=.le Qn (.add (.sub Zfo Qft) XB)
private def YlK:FQ.R:=.le Qn (.add (.sub Zfq XI) XL)
private def Yfm:FQ.R:=.le Qn (.sub (.add (.sub XHS Q5) QI) Q4)
private def Yc3:FQ.R:=.le Qn (.add (.sub (.add XMn Q5) QI) Q4)
private def Yfn:FQ.R:=.le Qn (.add (.sub (.add Q1 Qft) QI) QP)
private def Yfo:FQ.R:=.le Qn (.sub (.add QFa XL) QP)
private def Yfp:FQ.R:=.le Qn (.sub (.add XjF QcX) ZL)
private def YbC:FQ.R:=.le Qn (.sub XMw Vj)
private def Yc4:FQ.R:=.le Qn (.sub (.add QFa XL) QK)
private def YlL:FQ.R:=.le Qn (.add (.add (.sub Wla Vj) XI) X9)
private def YlM:FQ.R:=.le Qn (.sub (.add ZVV Qb3) X9)
private def Yfq:FQ.R:=.le Qn (.add (.sub (.sub Zn Q3) QF) Z9)
private def Yfr:FQ.R:=.le Qn (.add (.add QNv Vp) XT)
private def YlN:FQ.R:=.le Qn ZV1
private def Yfs:FQ.R:=.le Qn (.add QrG Q9)
private def Yft:FQ.R:=.le Qn (.sub (.sub (.add XT Vj) XI) X9)
private def Yfu:FQ.R:=.le Qn (.sub (.add XjF Qb3) X9)
private def BP:FQ.R:=.le Qn (.sub (.add XL0 Qg5) Qcd)
private def Kh:FQ.R:=.le Qn (.sub Zxi QQ)
private def Yfv:FQ.R:=.le Qn (.add (.sub (.add Q1 Qfu) QI) QS)
private def Yfw:FQ.R:=.le Qn (.sub (.add QFa Vc) QS)
private def Yfx:FQ.R:=.le Qn (.sub (.add XL0 Qft) XB)
private def Yau:FQ.R:=.le Qn (.sub XMw XL)
private def YlO:FQ.R:=.le Qn (.sub QPN QP)
private def Yav:FQ.R:=.le Qn (.add (.sub XHM QI) QS)
private def YlP:FQ.R:=.le Qn (.sub QFa QS)
private def YlQ:FQ.R:=.le Qn (.sub (.sub (.add XT Vc) XL) XB)
private def YlR:FQ.R:=.le Qn (.sub XMw Vc)
private def KP:FQ.R:=.le Qn (.add (.sub (.add Q1 Qfu) QI) QP)
private def Yfy:FQ.R:=.le Qn (.add (.add WkR Qfu) QQ)
private def YbD:FQ.R:=.le Qn (.sub (.sub (.add XT XL) Vj) ZL)
private def YbE:FQ.R:=.le Qn (.sub (.add XL0 QcX) ZL)
private def KQ:FQ.R:=.le Qn (.add (.sub Qcn Q8) Q4)
private def YlS:FQ.R:=.le Qn (.sub (.add WGl Vc) QP)
private def Yc5:FQ.R:=.le Qn (.add (.add WkX Vj) Q8)
private def YlT:FQ.R:=.le Qn (.add (.sub Q6Z QbQ) QK)
private def YlU:FQ.R:=.le Qn (.sub XIo QP)
private def Ki:FQ.R:=.le Qn (.add (.sub ZTJ Qc4) Qao)
private def Ux:FQ.R:=.le Qn (.sub (.add XLZ Qc4) VC)
private def YlV:FQ.R:=.le Qn (.sub (.add ZVV Qft) XB)
private def Yfz:FQ.R:=.le Qn (.sub (.sub W3u Z9) XL)
private def YlW:FQ.R:=.le Qn (.add (.add QNv Vp) Z9)
private def YlX:FQ.R:=.le Qn (.add QrF Q3)
private def YfA:FQ.R:=.le Qn (.sub Xhi QQ)
private def YlY:FQ.R:=.le Qn (.sub (.add WkW Vc) Q4)
private def YlZ:FQ.R:=.le Qn (.add XL4 Q4)
private def Yl0:FQ.R:=.le Qn (.add (.add WbE Z9) XL)
private def YbF:FQ.R:=.le Qn (.sub (.add Zhh Qc4) Qcd)
private def Yl1:FQ.R:=.le Qn (.add (.mul (-2) Q8) WI)
private def Yl2:FQ.R:=.le Qn (.sub QrF VE)
private def YbG:FQ.R:=.le Qn (.sub (.add QFa Vc) QP)
private def Yl3:FQ.R:=.le Qn (.sub (.add ZVU QcX) ZL)
private def RX:FQ.R:=.le Qn (.sub (.sub W3u Z9) XI)
private def Yl4:FQ.R:=.le Qn (.sub (.add Qcn Vc) QP)
private def Yl5:FQ.R:=.le Qn (.add (.sub Zfl QfM) Vj)
private def Yl6:FQ.R:=.le Qn (.sub (.add XLY QfM) XL)
private def Yl7:FQ.R:=.le Qn (.sub (.add Qcn VS) Q4)
private def Yl8:FQ.R:=.le Qn (.sub XMj Q9)
private def YfB:FQ.R:=.le Qn (.add (.sub ZTJ QcX) ZL)
private def YfC:FQ.R:=.le Qn (.add (.add WbE Z9) Vj)
private def YfD:FQ.R:=.le Qn (.sub (.add XLZ QcX) XB)
private def Yl9:FQ.R:=.le Qn (.sub (.add Qcn XL) QK)
private def Yma:FQ.R:=.le Qn (.sub (.sub QBy Q3) QF)
private def Ymb:FQ.R:=.le Qn (.add (.sub (.add (.sub QrG QI) VK) XT) Z9)
private def YfE:FQ.R:=.le Qn (.sub (.add XK Qg5) QS)
private def KR:FQ.R:=.le Qn (.add (.add (.sub Wla XI) XB) VC)
private def RY:FQ.R:=.le Qn (.add (.sub XgS QQ) Q5)
private def Ymc:FQ.R:=.le Qn (.add (.add (.sub Wla Vj) XI) ZL)
private def Ymd:FQ.R:=.le Qn (.sub (.add XLZ Qb3) ZL)
private def Kj:FQ.R:=.le Qn (.add (.add (.sub WfZ XB) ZL) Qao)
private def YfF:FQ.R:=.le Qn (.add (.sub ZTJ Qc4) Qcd)
private def Yaw:FQ.R:=.le Qn (.sub (.add ZTM XI) Q0)
private def Yax:FQ.R:=.le Qn (.sub XMw X9)
private def Yme:FQ.R:=.le Qn (.add (.sub Zfo QjL) QeW)
private def YfG:FQ.R:=.le Qn (.sub (.add XjF QjL) QkU)
private def YfH:FQ.R:=.le Qn (.add (.add (.sub WfZ X9) VC) Qcd)
private def Ymf:FQ.R:=.le Qn (.sub (.add WGl ZL) WI)
private def Ymg:FQ.R:=.le Qn (.add (.add (.sub WfZ X9) VC) QkU)
private def YfI:FQ.R:=.le Qn (.add (.add WkX XB) QS)
private def Ymh:FQ.R:=.le Qn (.add (.sub XgT QcX) X9)
private def Ymi:FQ.R:=.le Qn (.sub (.sub (.add Z9 XL) Vj) ZL)
private def Ymj:FQ.R:=.le Qn (.sub (.add ZVV QcX) ZL)
private def Yc6:FQ.R:=.le Qn (.add (.sub XgT Qg5) QkU)
private def YfJ:FQ.R:=.le Qn (.add (.add Wgj ZL) Qcd)
private def Yc7:FQ.R:=.le Qn (.sub (.sub (.add XT ZL) X9) VC)
private def YfK:FQ.R:=.le Qn (.add (.add (.sub Wla XB) ZL) X9)
private def Ymk:FQ.R:=.le Qn (.sub (.sub (.add Z9 XB) ZL) X9)
private def Yml:FQ.R:=.le Qn (.add (.add XjA XI) ZL)
private def Ymm:FQ.R:=.le Qn (.sub (.sub (.add Z9 XI) XB) ZL)
private def Ymn:FQ.R:=.le Qn (.sub XIn QP)
private def Ymo:FQ.R:=.le Qn (.add (.add Wgj ZL) VC)
private def Ymp:FQ.R:=.le Qn (.sub (.add XL0 Qg5) Qao)
private def Ymq:FQ.R:=.le Qn (.sub (.sub (.add (.add WbA Qft) Wlx) Vp) Q8)
private def YfL:FQ.R:=.le Qn (.sub (.sub (.add XT XB) ZL) X9)
private def YfM:FQ.R:=.le Qn (.sub (.add XL0 Qc4) VC)
private def Ymr:FQ.R:=.le Qn (.sub (.sub (.add Z9 XI) XB) X9)
private def Yms:FQ.R:=.le Qn (.sub (.add Z9 Qb3) Q9)
private def YbH:FQ.R:=.le Qn (.sub (.add QFa VS) QS)
private def YbI:FQ.R:=.le Qn (.sub (.sub ZgY XL) XB)
private def Ymt:FQ.R:=.le Qn (.sub Q28 QK)
private def Ymu:FQ.R:=.le Qn (.sub (.add WHl Qft) ZL)
private def Ymv:FQ.R:=.le Qn (.add QW0 QK)
private def YaA:FQ.R:=.le Qn (.sub (.sub ZgY ZL) Qao)
private def Ymw:FQ.R:=.le Qn (.add (.add WkR QfM) Q9)
private def YfN:FQ.R:=.le Qn (.sub (.sub W3u XB) VC)
private def YbJ:FQ.R:=.le Qn (.sub (.sub W3u ZL) VC)
private def YfO:FQ.R:=.le Qn (.sub (.sub W3u ZL) Qao)
private def Yc8:FQ.R:=.le Qn (.sub (.sub WRJ XI) ZL)
private def Ymx:FQ.R:=.le Qn (.sub (.add WxU QcX) Q4)
private def YbK:FQ.R:=.le Qn (.add (.sub Zn QS) QP)
private def YfP:FQ.R:=.le Qn (.sub (.add (.sub (.add Qka QJ) Q5) QI) QS)
private def Yc9:FQ.R:=.le Qn (.sub (.add W3q QP) QK)
private def YfQ:FQ.R:=.le Qn (.add (.sub (.add (.sub Qmd QJ) Q5) QI) QS)
private def Ymy:FQ.R:=.le Qn (.add (.add XjA XI) X9)
private def Yda:FQ.R:=.le Qn (.add (.sub (.add XMn Q5) QI) QS)
private def YfR:FQ.R:=.le Qn (.add (.sub Zn QP) QK)
private def YfS:FQ.R:=.le Qn (.sub (.add Zhh Qc4) VC)
private def Ymz:FQ.R:=.le Qn (.add (.add QNv Z9) XT)
private def YmA:FQ.R:=.le Qn (.sub (.sub (.sub QrG Q5) Vp) XK)
private def Ydb:FQ.R:=.le Qn (.sub (.add QH VK) Q3)
private def YmB:FQ.R:=.le Qn (.sub Qme Z9)
private def YmC:FQ.R:=.le Qn (.add (.add WbE ZL) Qao)
private def YbL:FQ.R:=.le Qn (.sub (.add WrW Qg5) Qao)
private def Uz:FQ.R:=.le Qn (.sub Q28 QF)
private def YmD:FQ.R:=.le Qn (.sub (.add ZVV Qc4) Qao)
private def YmE:FQ.R:=.le Qn (.sub (.add XjF QjL) Qcd)
private def YfT:FQ.R:=.le Qn (.sub (.sub W3u Z9) ZL)
private def YmF:FQ.R:=.le Qn (.add (.add WkX ZL) QP)
private def Ri:FQ.R:=.le Qn (.add QW0 QF)
private def YmG:FQ.R:=.le Qn (.sub (.add WrW Qc4) VC)
private def YmH:FQ.R:=.le Qn (.add (.add (.sub WfZ XI) XB) X9)
private def YmI:FQ.R:=.le Qn (.sub (.add XjF QcU) X9)
private def YfU:FQ.R:=.le Qn (.sub (.sub W3u X9) Qao)
private def UA:FQ.R:=.le Qn (.sub Z3 Q3)
private def YmJ:FQ.R:=.le (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 Q9) Q3) (.mul 6 QQ)) ZgH) QGN) Qe6) Wlt) ZVF) (.mul 28 Q4)) Z3
private def YmK:FQ.R:=.le Qn (.add Wla QF)
private def YmL:FQ.R:=.le Qn (.sub (.add XjF Qg5) Qao)
private def YmM:FQ.R:=.le Qn (.add (.sub QI XK) Q5)
private def YmN:FQ.R:=.le Qn (.add W2q QJ)
private def YmO:FQ.R:=.le Qn Zg6
private def YmP:FQ.R:=.le Qn (.add (.sub (.sub Zn Q9) QQ) V5)
private def YmQ:FQ.R:=.le Qn (.sub (.add QW Q0) QF)
private def YmR:FQ.R:=.le Qn (.add (.sub ZgX Q0) QF)
private def YfV:FQ.R:=.le Qn (.sub (.sub ZgZ X9) Qcd)
private def YmS:FQ.R:=.le Qn (.sub (.add ZVV Qg5) Qao)
private def YmT:FQ.R:=.le Qn (.sub (.add WRU Qft) XI)
private def YfW:FQ.R:=.le Qn (.sub (.add WRU Qb3) VC)
private def YmU:FQ.R:=.le Qn (.sub (.sub WRJ XI) X9)
private def YmV:FQ.R:=.le Qn (.sub Qcn Vp)
private def YbM:FQ.R:=.le Qn XK
private def YmW:FQ.R:=.le Qn (.sub Zxt Q9)
private def YmX:FQ.R:=.le Qn Xkl
private def YmY:FQ.R:=.le Qn (.sub QrG Q8)
private def Ydd:FQ.R:=.le Qn VE
private def YmZ:FQ.R:=.le Qn (.sub Qme QK)
private def Ym0:FQ.R:=.le Qn (.add (.add Qcn Qao) Q9)
private def Ym1:FQ.R:=.le Qn (.add (.sub Zn QK) QT)
private def Yde:FQ.R:=.le Qn (.sub Q9 Vc)
private def Ym2:FQ.R:=.le Qn (.sub QrG QP)
private def Ym3:FQ.R:=.le Qn (.add (.add Qcn X9) QF)
private def Ym4:FQ.R:=.le Qn (.sub (.sub ZgZ ZL) VC)
private def YfX:FQ.R:=.le Qn (.sub Qme QP)
private def Ym5:FQ.R:=.le Qn (.sub (.sub ZgZ ZL) X9)
private def YfZ:FQ.R:=.le Qn (.sub (.add XMS Qcr) XT)
private def Ym6:FQ.R:=.le Qn (.add XjP XK)
private def Ym7:FQ.R:=.le Qn (.add (.add WxU Qea) Q3)
private def Ym8:FQ.R:=.le Qn (.sub (.add Xkh Qcz) Vc)
private def Ym9:FQ.R:=.le Qn (.sub (.sub QBy QJ) QF)
private def Yna:FQ.R:=.le Qn (.add WRH Z9)
private def Ynb:FQ.R:=.le Qn (.sub (.add Z9 QcU) Q8)
private def Ync:FQ.R:=.le Qn (.sub (.add (.sub (.add (.add (.add (.sub Zf4 (.mul 20 QF)) Qg4) QGN) Z9) Q9) QW9) Vc)
private def Ynd:FQ.R:=.le Qn (.sub (.add QFk Qfu) QP)
private def Yne:FQ.R:=.le Qn (.sub (.sub QnL Q4) QK)
private def Yf0:FQ.R:=.le Qn (.add WrO V5)
private def Ynf:FQ.R:=.le Qn (.sub Xhf QQ)
private def Yng:FQ.R:=.le Qn (.add (.sub (.add (.add (.add (.sub Xjd QhR) VE) QH) Zgj) Qcz) QxJ)
private def Ynh:FQ.R:=.le Qn (.add (.sub (.sub Zn Q8) Q4) V5)
private def Yni:FQ.R:=.le Qn (.sub (.add WkR Qfu) QQ)
private def Ynj:FQ.R:=.le Qn (.add Zy6 QQ)
private def Ynk:FQ.R:=.le Qn (.sub (.sub QpZ Q4) QP)
private def Ynl:FQ.R:=.le Qn (.sub Q4 QF)
private def Ynm:FQ.R:=.le Qn (.add ZgX XT)
private def Yf1:FQ.R:=.le Qn (.add (.sub Zn Q4) QS)
private def Ynn:FQ.R:=.le Qn (.sub (.sub WRJ Vj) XI)
private def Yno:FQ.R:=.le Qn (.add XIw Q8)
private def Ynp:FQ.R:=.le Qn (.add (.sub Zn Q8) Q4)
private def Ynq:FQ.R:=.le Qn (.add (.sub Qcn QS) QQ)
private def Ynr:FQ.R:=.le Qn (.sub (.add W3q QS) QP)
private def Yf2:FQ.R:=.le Qn (.sub (.add W3q Q4) QS)
private def Yns:FQ.R:=.le Qn (.sub (.add XK Qg5) Q4)
private def Ynt:FQ.R:=.le Qn (.sub (.add Zhh QcU) VC)
private def Ynu:FQ.R:=.le Qn (.add (.add (.sub Wla XI) XB) X9)
private def Ynv:FQ.R:=.le Qn (.add Qcn QP)
private def Ynw:FQ.R:=.le Qn (.sub WkS Wk)
private def Ynx:FQ.R:=.le Qn (.add Qme Q8)
private def Yny:FQ.R:=.le Qn (.add QnL Wk)
private def Ynz:FQ.R:=.le Qn (.sub (.add Wgq Qc4) Qcd)
private def YnA:FQ.R:=.le Qn (.add Qoh WI)
private def YnB:FQ.R:=.le Qn (.sub (.sub Q3 Wk) Q9)
private def YnC:FQ.R:=.le Qn (.add Qoh QT)
private def YnD:FQ.R:=.le Qn (.add (.add WrO QK) Q9)
private def YnE:FQ.R:=.le Qn (.sub Q3 WI)
private def YnF:FQ.R:=.le Qn (.add QqW Xa)
private def YnG:FQ.R:=.le Qn (.add QnL Q0)
private def YnH:FQ.R:=.le Qn (.sub ZTE QH)
private def YnI:FQ.R:=.le Qn (.sub (.add ZWf QfM) XI)
private def YnJ:FQ.R:=.le Qn (.add WRH Q4)
private def YnK:FQ.R:=.le Qn (.add QBy QS)
private def YnL:FQ.R:=.le Qn Zfk
private def YnM:FQ.R:=.le Qn (.sub (.add (.sub XHS Q5) QI) QP)
private def Yf3:FQ.R:=.le Qn (.sub (.add W3q QK) QT)
private def YnN:FQ.R:=.le Qn (.sub (.add (.sub XHS Q5) QI) QS)
private abbrev Ysy:List FQ.C:=[⟨[Vq,Qar],[1,1]⟩,⟨[Qar,Vq],[1,1]⟩]
private theorem YrN:FQ.allOk 1 Ysy=true:=by decide +kernel
private abbrev Ysz:List FQ.C:=[⟨[ZRn,Yem,Qk],[1,2,1]⟩,⟨[Zc,YoL,Vq],[2,1,1]⟩,⟨[Wi,Ypz],[1,1]⟩,⟨[Wi,QaS,Qar],[1,1,1]⟩,⟨[Vq,Yos,Yot],[2,1,1]⟩,⟨[YgJ,YgK,Vq],[1,2,1]⟩,⟨[Qk,YgU,ZuV],[2,1,1]⟩,⟨[QaS,Wi,Qar],[1,1,1]⟩,⟨[Qk,YgU,YiD],[4,2,1]⟩,⟨[Qnm,Vq,WaT],[1,1,1]⟩,⟨[Vq,Qk,YjO],[2,1,1]⟩]
private theorem YrP:FQ.allOk 2 Ysz=true:=by decide +kernel
private abbrev YsK:List FQ.C:=[⟨[Wi,QpI,YdF,QaS],[1,1,2,1]⟩,⟨[Yfh,Yl2,Vq,Qfw],[1,1,2,2]⟩,⟨[Ycx,QbF,Qar,Qk],[1,2,1,1]⟩,⟨[VV,YgJ,Qfw,YmV],[1,1,1,1]⟩]
private theorem Ysw:FQ.allOk 3 YsK=true:=by decide +kernel
private abbrev YsV:List FQ.C:=[⟨[YoN,QaS,YoT,YdF,Vq],[1,1,1,1,3]⟩,⟨[Xd8,Yn1],[1,1]⟩,⟨[Qa,Qfq,Ygn,Ygo],[2,2,1,2]⟩,⟨[ZRn,Qj,Ypa,Qfq,Yem],[2,1,1,4,4]⟩,⟨[Qa,Ygn,Qfq,Ygo],[2,1,2,2]⟩,⟨[Wz,Qa,Yp6,Qk,Yp7],[1,1,1,1,1]⟩,⟨[WV,Qiz,Vq,YrH,YrI],[2,1,1,1,1]⟩,⟨[Wz,YgZ,Qj,Yfh,Yfc],[2,2,2,1,1]⟩,⟨[Wi,Yg0,QaS,YlN,Qiz],[2,1,2,1,2]⟩,⟨[Wz,YmM,QbF,YmN,YgK],[4,2,1,1,2]⟩]
private theorem Yso:FQ.allOk 4 YsV=true:=by decide +kernel
private abbrev Ys6:List FQ.C:=[⟨[YgZ,Qk,Yg0,Yo8,Qw,Yo9],[4,2,2,1,2,3]⟩,⟨[Qw,Yas,Qj,Wz,Yk8,Yfc],[2,2,2,1,1,1]⟩,⟨[Qw,Yas,Xk,Yy,QM6,Qnm],[1,1,1,1,2,1]⟩]
private theorem Ysx:FQ.allOk 5 Ys6=true:=by decide +kernel
private abbrev Ytg:List FQ.C:=[⟨[Wi,Zc,WT,Yf,Qi,QM6,YnP],[1,1,3,1,1,4,1]⟩,⟨[Wi,Zc,Qj,YpU,YpV,YpW],[4,3,4,1,1,4]⟩,⟨[Ycx,QbF,Yd1,Qfx,Qfq,Ybb],[1,2,1,2,2,2]⟩,⟨[Ycx,Qfx,QbF,Yd1,Qfq,Ybb],[1,2,2,1,2,2]⟩,⟨[Yh6,Qk,Yh7,Yrw,QbF,QoO,Ybb],[12,2,4,1,5,8,4]⟩,⟨[Wi,YeG,YeH,YeI,QaS,QbF,QWq],[12,4,1,1,10,4,4]⟩,⟨[ZuR,YeV,Ykc,Qfq,Vq,Qjy],[1,4,1,4,12,4]⟩,⟨[Zc,Yas,Qj,Yk3,Qar,Yk4,Yk5],[4,4,2,1,6,1,2]⟩,⟨[Ycx,Qfx,QbF,Yd1,Yls,Ybb],[1,2,2,1,1,1]⟩,⟨[K0,Qfq,YlW,Qfx,YlX,QWq],[1,2,1,2,2,2]⟩,⟨[Wi,YeG,YeH,YeI,QbF,Vq,QWq],[2,4,1,1,4,10,4]⟩,⟨[Qi,YdH,Ymb,Qfq,Vq,Qnm,Qj],[2,2,1,2,6,1,1]⟩,⟨[Qk,Qfx,Ymz,YmA,Ybb],[2,2,1,1,2]⟩,⟨[Qa,Yas,Qk,YfZ,Qfq,JF,Ym6],[4,4,2,1,2,2,1]⟩,⟨[Qa,Yas,Wz,YfZ,JF,YnH,ZRj],[4,4,2,1,1,2,1]⟩]
private theorem Ysk:FQ.allOk 6 Ytg=true:=by decide +kernel
private abbrev Yth:List FQ.C:=[⟨[Qk,K0,ZY,Ydr,Yds,KX],[2,1,2,2,1,2]⟩,⟨[Wi,Zc,WT,Yf,Qo,W04,You,Yov],[1,1,3,1,1,2,1,2]⟩,⟨[YdP,YdQ,YdR,YdS,QbF,Kz],[1,2,1,2,4,4]⟩,⟨[Qk,K0,Ydr,Yds,ZY,KX],[2,1,2,1,2,2]⟩,⟨[K0,Ydr,Yds,Yqv,KX],[1,2,1,2,2]⟩,⟨[Yh6,Qk,Yh7,YrB,Qiz,QoO,YrC],[3,1,1,1,1,3,1]⟩,⟨[Wi,Yiv,Yiw,Yix,Vq,KX,Yiy],[1,1,2,1,3,2,4]⟩,⟨[Qo,Yhk,Ya7,Qfx,Qnm,Vq,YjC],[2,1,1,2,2,2,2]⟩,⟨[Xk,Yy,Yj7,Yj8,Vq,QoO,QbF,Yj9],[6,2,1,1,4,4,12,2]⟩,⟨[Qo,YeV,Yhf,Yma,Qfq,Vq,Qnm,Qj],[2,2,1,2,2,6,1,1]⟩,⟨[Wi,Ycc,Qj,Qw,Ydb,Yci,YmB,QvW],[1,2,1,2,1,1,1,2]⟩,⟨[Wi,Ycc,QuM,QhA,Ydb,Yci,QvW,YnL],[1,2,1,1,1,1,2,1]⟩]
private theorem Ysl:FQ.allOk 7 Yth=true:=by decide +kernel
private abbrev Yti:List FQ.C:=[⟨[Wi,Zc,Yf,Qi,QlZ,Yl,B5,QgY,QWq],[6,6,2,2,2,1,1,2,5]⟩,⟨[QoQ,Ygh,YnW,Ygi,KX,QgY,Vq,YnX],[8,4,1,1,4,2,12,4]⟩,⟨[Ycc,Xk,Yy,Yoy,Xc,Yoz,QvW,Qfx,Yge],[2,6,2,1,2,1,6,2,4]⟩,⟨[Qa,Wi,Qc0,YgF,Yci,YgG,Xc],[1,1,1,1,1,1,4]⟩,⟨[Qc0,YgF,Xc,Yci,YgG,Qnm],[1,1,4,1,1,1]⟩,⟨[Wi,Q6e,Qw,QhA,YaE,QaS,Kl,Qfq,U2],[8,4,2,2,4,8,1,5,4]⟩,⟨[QRL,Qa,Yct,Yrs,Xc,ZY,Yrt,Yru],[2,2,1,1,4,2,2,2]⟩,⟨[Ycc,Qk,Ygh,Yit,Qfq,Ygi,QbF,KX,Yiu],[12,6,4,2,8,1,7,4,4]⟩,⟨[Wi,YeW,YeX,Yd2,Yd3,QbF,QM6,Vq,Kz],[2,4,1,2,1,4,4,10,2]⟩,⟨[K0,Yfq,Qfq,Xc,Yfr,YcZ,QWq,Kz],[1,1,2,2,1,2,2,1]⟩,⟨[YdP,YdQ,YdR,Xc,YdS,Yfs,Kz],[1,2,1,4,2,4,4]⟩,⟨[Wi,YeW,YeX,Yd2,Yd3,QaS,QbF,QM6,Kz],[12,4,1,2,1,10,4,4,2]⟩,⟨[K0,Yfq,Xc,Qfq,Yfr,YcZ,QWq,Kz],[1,1,2,2,1,2,2,1]⟩,⟨[YdP,YdQ,Xc,YdR,YdS,Yfs,Kz],[1,2,4,1,2,4,4]⟩,⟨[QM,Yy,Qi,QpI,YeU,ZX,R6,Vq,Qfq],[8,4,6,3,2,12,10,51,12]⟩]
private theorem Ysm:FQ.allOk 8 Yti=true:=by decide +kernel
private abbrev Ytj:List FQ.C:=[⟨[Wi,Zc,QM,QuM,YaE,Yf9,Kl,U2,Quc,Qz6],[12,12,16,8,4,5,1,4,10,8]⟩,⟨[Ye,Qa,Qk,Jd,Ym,QjV,ZY,Qc,Qi,Qiz],[1,86,4,5,1,3,8,28,27,1]⟩,⟨[Ya7,YdV,Qfx,Qo,YpE,YpF,Vq,Yg9],[1,1,2,2,2,2,2,2]⟩,⟨[Ye,Qa,Xk,Qk,Jd,Ym,RM,Jc,J5,ZY],[1,26,2,6,1,1,24,1,28,4]⟩,⟨[Yhk,YpR,Qfx,YpS,YpT,QbF,Quc],[2,1,4,2,1,4,2]⟩,⟨[Wi,Zc,QuM,YaE,Yf9,Kl,Quc,YpZ,U2],[12,12,8,4,1,1,2,4,4]⟩,⟨[Wi,Qj,Yqb,Yd2,Yd3,U2,Yqd,Yqe,Yqf],[2,6,2,4,2,4,8,3,3]⟩,⟨[Q2t,Qj,Ya7,Qbe,YdV,Qfq,ZY,YhF,Ko,Yqu],[6,2,1,2,1,2,2,6,2,2]⟩,⟨[Q2t,Ya7,YdV,Qfq,ZY,YhF,Ko,Yg9],[2,1,1,2,2,2,2,2]⟩,⟨[Wi,QM,WT,Yf,YdG,YeZ,Ybu,Qbe,Vq,ZX],[1,4,1,1,1,1,1,2,3,2]⟩,⟨[Wi,QM,Yf,YdG,QlZ,YeZ,Ybu,Qbe,Vq,ZX],[1,4,1,1,1,1,1,2,4,3]⟩,⟨[Qa,Wi,Qc0,YkU,Ybu,YkV,Qfx,YkW],[1,1,1,1,1,1,4,4]⟩,⟨[YlG,YlH,QlK,YlI,QbF,Qw,Qbe],[1,1,2,1,2,2,2]⟩,⟨[Q6e,Ydb,Qj,Ym7,Ym8,Ym9,J8,Yna],[4,1,4,1,1,4,2,2]⟩]
private theorem Ysp:FQ.allOk 9 Ytj=true:=by decide +kernel
private abbrev Ytk:List FQ.C:=[⟨[Wi,Zc,Qc,WT,Yf,YnT,YnU,YnV,QM6,Ko,QLe],[20,20,16,24,8,4,5,1,32,4,10]⟩,⟨[Qa,Q6e,K4,YaT,YaU,QaS,YaV,U2,Qg,YoA],[8,8,1,2,1,3,4,4,4,2]⟩,⟨[Wi,Zc,Q6e,YdH,K4,Yo4,Yo5,Kl,Qfq,QLe,U2],[10,10,4,4,2,1,2,2,5,2,8]⟩,⟨[Wi,Q6e,Ypb,Ypc,Ypd,Ype,QaS,Wz,Qg,R6,Ypf],[10,4,4,2,1,2,8,10,2,8,5]⟩,⟨[Ye,Qa,Xk,Qk,Jd,Qg,YN,Ym,ZY,Qc,Ypj],[1,34,2,4,5,26,26,1,8,28,1]⟩,⟨[Ye,Qa,Qg,Jd,Ym,RM,UU,QjV,ZY,Qc],[1,12,8,5,1,15,2,2,2,18]⟩,⟨[QRL,Qa,Yct,Yha,Qdy,ZY,QM,QaS,YpG,Yhb],[2,2,1,1,4,4,2,4,2,2]⟩,⟨[Yhf,YpJ,ZX,YpK,YpL,Qbe,QLe,U2],[2,1,4,2,1,4,2,4]⟩,⟨[Zc,Q6e,YaE,K4,YaT,YaU,YaV,Kl,Qfq,U2,Yqa],[12,32,12,4,1,4,16,7,20,28,2]⟩,⟨[Zc,JH,YcG,YrK,Yh9,YrL,Qo,QoO],[3,2,2,1,4,1,4,4]⟩,⟨[Zc,Q6e,YaE,K4,YaT,YaU,YaV,Kl,Qg,U2,YaX],[9,24,8,3,1,3,12,5,2,20,7]⟩,⟨[Zc,Q6e,YdH,K4,YaT,YaU,YaV,Kl,Qfq,Qg,U2],[7,24,8,5,1,5,12,5,14,2,20]⟩,⟨[QM,RH,Xk,Yy,Qi,Yka,YeU,ZX,R6,Vq,Ykb],[16,12,6,2,12,3,4,27,20,78,6]⟩,⟨[Qc,RH,ZuR,Qg,Yc2,Ylv,Ylw,Ylx,ZX,R6,Yly],[2,6,2,4,2,1,2,1,3,4,4]⟩,⟨[QRL,Qa,Yct,YmP,Yha,Qdy,ZY,QaS,Ks,Yhb],[2,2,1,1,1,4,2,4,1,2]⟩,⟨[Qa,Q6e,K4,YaT,YaU,QaS,YaV,Vbd,Qfx,U2,Ynx],[8,8,1,2,1,3,4,2,4,4,4]⟩]
private theorem Ysq:FQ.allOk 10 Ytk=true:=by decide +kernel
private abbrev YsA:List FQ.C:=[⟨[Wi,RH,YoB,YaW,Ygv,Ydw,Ygw,Ygx,Ko,Qe,ZX,Ygy],[6,96,10,6,24,6,24,31,34,48,62,65]⟩,⟨[Qa,Wi,RH,YaW,Ygv,Ydw,Ygw,Ygx,Ko,Qe,ZX,Ygy],[5,1,16,1,4,1,4,6,4,8,12,10]⟩,⟨[Wi,Zc,Qc,WT,Yf,YdG,YoZ,Yo0,Yo1,Yo2,QM6,Yo3],[12,11,8,15,5,2,1,3,1,1,20,6]⟩,⟨[Ye,Qa,Xk,Bj,Ym,RM,Jc,ZY,Qg,QbF,YdW,Qnm],[4,42,8,56,4,37,5,12,56,2,56,26]⟩,⟨[Ye,Qa,Qk,Jd,Bj,RM,QjV,ZY,Qg,YdW,RA],[2,35,8,10,29,25,6,12,29,29,2]⟩,⟨[Ya,Qa,Zc,QcQ,Yb,YA,YE,QoO,R8,BO,Yh1],[1,78,28,18,3,3,28,38,25,28,18]⟩,⟨[Ya7,YiG,YiH,ZY,Qe,Qbe,Ko,YcI,YiI,YiJ],[1,1,1,2,2,4,2,2,2,1]⟩,⟨[Ye,Qa,Xk,QM,Jd,Bj,Ym,RM,ZY,Qg,Qfw,YdW],[1,18,2,4,9,14,1,13,8,14,2,14]⟩,⟨[Qe,Ybs,YcT,YjX,YjY,YjZ,Qfq,Qi,Vq,Ybt,Ud],[2,2,2,1,2,1,2,2,12,4,4]⟩,⟨[RH,Qc0,Yj1,Ybu,Yj2,Yj3,Qdy,Qe,Qar,Yj4],[4,2,1,1,1,1,6,2,4,1]⟩,⟨[Zc,Qc,RH,WT,Yf,Yk7,YaW,Yc1,Yel,Yfb,QM6,QoO],[2,4,4,11,3,1,1,1,3,4,16,4]⟩,⟨[Wi,Qc0,Q2t,Yle,Yc1,Ylf,Qap,Ylg,Qar,Yfj,Ks,Yfk],[1,4,12,1,1,4,16,4,1,4,4,4]⟩,⟨[Wi,Qc,RH,Yc2,YaW,Ydw,Ylt,Qap,QjV,ZX,Ko,Ylu],[3,21,21,4,3,3,4,16,8,4,16,16]⟩,⟨[Xk,Yy,YfA,JH,YlY,YlZ,Yl0,ZY,Vq,Bq,QbF],[3,1,2,2,1,1,2,2,8,4,4]⟩,⟨[Qa,RH,Xk,Qg,Yy,Ym,Yl5,Yl6,Qfx,Yl7,Yl8],[2,4,2,4,2,2,1,2,1,2,4]⟩]
private theorem Ysr:FQ.allOk 11 YsA=true:=by decide +kernel
private abbrev YsB:List FQ.C:=[⟨[Wi,Zc,WT,Yf,Qc,Ykt,Yl,B5,Ykz,QgY,QM6,YkR],[8,8,12,4,1,1,2,2,2,4,16,4]⟩,⟨[Ye,Xk,YN,YX,Bb,YI,Ul,JF,YP,U3,Qar,RA,Yge],[1,6,2,24,2,16,3,1,8,5,6,4,3]⟩,⟨[Ye,Qg,Qe,QM,Ym,Jv,YnZ,KY,Qj,Yn0,Vq,BQ,RZ],[8,12,108,272,36,6,27,196,12,54,4,153,224]⟩,⟨[Ye,J7,Qk,Yy,Bj,Ym,ZY,Km,Qj,J6,U3,Qar,RZ],[15,324,352,130,324,435,960,81,350,324,75,512,420]⟩,⟨[YC,Qa,Qk,Jy,Yh,Qw,JH,Ypl,QjV,Ypm,Qg,Qo,Qiz],[1,72,2,5,4,8,1,2,3,2,28,23,1]⟩,⟨[Ye,Qm1,Qg,YN,YX,Ym,Bb,B0,Jc,QjV,Bs,Ky,B7],[6,8,9,31,116,6,22,2,5,7,7,8,88]⟩,⟨[Ye,Qa,Qg,Jd,Qe,JS,YX,Ym,UU,QjV,Bs,Qc],[2,20,16,10,26,26,4,2,4,3,1,36]⟩,⟨[Ye,Qa,Xk,Qk,Jd,Qg,YN,YX,Ym,ZY,Qe,Qfw,B7],[1,18,2,4,5,13,13,14,1,8,14,2,14]⟩,⟨[Ye,Qa,Qk,Jd,Ym,Jc,Bk,Qb6,QjV,ZY,Yeh,JF,QsN],[1,74,6,1,8,1,14,14,2,18,7,24,14]⟩,⟨[Ybl,Qe,Yim,Qi,Yin,Yio,Yip,Yiq,ZX,Qd,Yir],[4,4,1,4,1,1,2,2,2,2,4]⟩,⟨[Ye,Qa,Qd,Jd,YN,Bj,QjV,YiE,Yeh,K5,Ut,YcI,YiF],[1,22,4,9,26,4,4,6,1,2,28,5,1]⟩,⟨[Qa,Ybl,Yew,Yi1,Yi2,Yex,Xc,Ks,Yev,Yi3,Yi4],[4,4,1,1,1,2,2,2,2,2,1]⟩,⟨[Ya,Wi,Qc,QM,Rm,Yb,YA,QaS,ZY,Qe,Qfq,YjA,ZX],[2,20,26,20,28,2,9,20,1,28,6,28,4]⟩,⟨[Ye,Qa,Xk,Qm1,Jd,YN,YX,Ym,Bb,B0,JF,ZY,B7],[2,56,8,2,4,7,28,2,7,4,19,16,28]⟩,⟨[Ya,Qa,Wi,WT,Qj,YG,Yh,Yb,YjH,Jk,Xc,Qb6,YcO],[2,64,57,6,65,10,54,2,1,57,72,4,56]⟩,⟨[Qg,Xk,Qd,Yy,QM,Ym,Jv,UU,RT,Qfx,Ky,Vq,Qap],[26,9,38,15,1,19,1,6,19,70,30,197,76]⟩,⟨[Qm1,Yke,Yew,Ykf,Ykg,Ykh,W04,Vq,YhO,J6],[8,4,1,1,2,2,2,12,4,4]⟩,⟨[Wi,Qg,Ybl,Qc0,Q2t,Yb1,Yb2,Ygl,Qb6,Yld,Yfj,Ks,Yfk],[3,9,9,8,48,3,3,4,32,8,28,12,16]⟩,⟨[Wi,Qg,Ybl,Ylz,Yb1,Yb2,YlA,Qb6,YlB,Qfx,Ks,YlC],[11,13,13,4,3,3,8,48,4,4,16,16]⟩,⟨[Ye,Qa,Xk,Yy,Qm1,YN,YX,Ym,Bb,Yc5,ZY,Ky,B7],[2,6,7,1,10,16,38,2,3,13,16,20,38]⟩,⟨[Ye,Qa,Xk,Qm1,YN,YX,Ym,Yc5,B0,ZY,Ky,B7],[1,3,4,3,9,18,1,9,2,8,8,18]⟩,⟨[Ye,Qa,Xk,Qk,Yy,QM,YN,YX,Ym,Bb,YI,ZY,BQ],[2,59,7,5,1,28,7,28,2,7,28,16,19]⟩,⟨[Ye,Qg,Uu,Jd,Qo,Ym,YmT,UU,Qbe,Yex,Qfx,QsM,Qw],[1,24,46,5,6,3,4,6,2,8,13,30,2]⟩,⟨[Ye,Qa,Xk,Qk,Jd,Ym,Bk,Yeh,Qb6,YmX,J6,YmY,Ydd],[1,86,2,4,5,24,14,23,46,27,32,18,10]⟩,⟨[Ye,Qa,Xk,Qd,Qk,QM,Jc,Bk,Ynn,JF,QbF,Yno,Ynp],[2,136,4,4,12,2,3,28,2,45,62,60,32]⟩,⟨[Ye,Qa,Xk,Qk,Jd,YN,YX,Ym,Bb,QpI,YI,ZY,Yf2],[3,11,6,10,15,1,80,3,1,3,42,24,38]⟩,⟨[Ye,Qa,Qg,Uu,Qd,Qk,Qo,Ym,Jv,Jc,RT,J5,QbF],[61,748,178,600,300,174,1208,211,89,54,150,1708,276]⟩,⟨[Qa,Zc,RH,Wz,Yc2,YaW,YnI,Yc1,Yel,Yfb,YnJ,QoO,YnK],[2,3,8,6,2,1,2,1,4,6,6,6,4]⟩]
private theorem Ysi:FQ.allOk 12 YsB=true:=by decide +kernel
private abbrev YsC:List FQ.C:=[⟨[Ys,Qd,Yy,Ql,YS,Qw,YV,QpI,BY,Y5,BA,JB,QWr,Qe],[1480,12246,1302,13131,13131,2242,1396,610,98,2326,2410,1223,4652,22160]⟩,⟨[Ye,Qd,Xk,Bj,Ym,YaG,Bk,ZY,Km,JF,Qj,J6,KU,U3],[6,48,12,172,6,13,84,48,1,2,12,88,26,30]⟩,⟨[Ye,Ql,Qm1,Ydi,YN,YX,YI,Ul,U4,JF,U3,Qar,RA,YbT],[1,12,4,1,7,16,16,3,8,4,1,16,4,3]⟩,⟨[Ye,Qd,Xk,Qm1,Bj,YaG,Bk,YbU,J6,KU,Vq,YbV,RA],[2,36,3,24,70,9,29,3,29,18,38,7,2]⟩,⟨[Ye,Ql,Qm1,YN,YX,Bb,YI,Ul,U4,QjV,YP,U3,Qar,RA],[3,18,1,11,70,2,48,9,9,9,22,14,13,12]⟩,⟨[Ye,Qm1,YN,YX,YI,Ul,U4,QDH,QUd,JF,Qj,U3,Qar,RA],[1,4,8,16,16,3,8,16,2,3,10,1,14,4]⟩,⟨[Ye,Jj,Yy,QM,Bj,Ym,YaG,ZY,Km,Qj,J6,KU,U3,RZ],[4,44,20,36,108,116,27,256,27,152,108,54,56,112]⟩,⟨[Ye,Qd,Yy,Bj,Ym,YaG,ZY,Km,Qj,J6,KU,Vq,BQ,RZ],[6,212,52,200,174,103,384,50,140,200,206,136,15,168]⟩,⟨[Ye,QM,YX,Ym,BR,U4,Ydo,Ro,Rp,Vm,Vq,BQ,RZ,Ygj],[4,128,58,17,99,12,70,58,12,24,40,74,112,24]⟩,⟨[Ye,Jj,YX,YI,BR,Rq,Ro,Rp,UJ,Vm,YP,Vq,YaM],[1,2,32,14,3,6,6,5,2,14,16,10,5]⟩,⟨[Ye,Qa,Jj,Qm1,YI,BR,Rq,Ro,Rp,UJ,Vm,YP,Ydp],[1,86,34,32,14,19,38,6,37,18,142,16,27]⟩,⟨[Wi,Zc,Yb1,Yn4,Yb2,Ygl,Qb6,QdT,Yn5,Ks,KU,Yn6],[12,9,3,3,3,4,16,8,3,4,6,8]⟩,⟨[Ye,J7,Qk,Ym,Bk,Vm,QjV,ZY,U5,Km,Qj,J6,U3,Qar],[1,108,58,69,14,136,2,144,68,27,2,122,5,194]⟩,⟨[Ye,Jj,Qm1,YX,YI,Ul,BR,Rq,Rp,UJ,Vm,YP,YbV,RZ],[6,52,50,172,79,18,43,86,70,9,244,111,10,10]⟩,⟨[Ye,Qa,Qm1,Ydi,YN,YI,BR,Rq,Bs,Rp,UJ,Vm,YP,Yol],[4,54,54,17,91,56,76,44,6,40,72,228,64,17]⟩,⟨[Ye,Qa,Jj,Qm1,YI,Ul,BR,Rq,Rp,UJ,Vm,BQ,Ygq,Yom],[2,172,68,32,28,6,22,44,58,14,188,35,8,27]⟩,⟨[Ye,Jj,YX,YI,BR,Rq,Bs,Rp,UJ,Vm,YP,Ygq,Yon],[6,41,172,84,18,36,9,40,12,140,76,5,5]⟩,⟨[YC,Qe,Xk,Bw,Ji,Jo,YgO,Yco,ZX,Vq,QbF,Ycm],[10,121,3,3,23,6,26,13,23,121,45,96]⟩,⟨[Ye,Qa,Xk,Ql,Jd,Qg,YN,YX,Bb,ZY,Yps,Ypt,B7,YbT],[1,6,2,2,5,3,5,22,2,6,1,6,14,1]⟩,⟨[YC,Qa,Qe,Jy,JH,QGn,Ji,Yc,Xc,RD,ZX,YZ],[1,2,10,3,5,9,2,6,12,6,14,6]⟩,⟨[Ye,QM,YX,Ym,YI,BR,Rq,Bs,UJ,Vm,Vq,YP,YaM],[2,10,74,6,28,1,2,6,5,12,50,32,20]⟩,⟨[Ye,Jj,Ql,Qm1,YN,YX,YI,BR,U4,Bs,Qar,Yhn,YP],[2,17,40,10,22,32,28,2,18,3,10,20,12]⟩,⟨[Ye,Qd,J7,Xk,Yy,Qm1,Bj,Ym,YaG,Bk,ZY,Km,KU,J6],[16,460,156,56,8,80,508,16,91,224,128,15,182,284]⟩,⟨[Ye,Jj,Ql,Qm1,YN,YX,YI,BR,U4,Ro,Qar,Yhn,YP],[1,7,26,5,11,16,14,1,9,6,5,10,6]⟩,⟨[Ye,Qa,J7,Xk,Qk,Jd,Ym,Bk,ZY,U5,Km,Vm,J6,QlL],[1,194,108,2,60,3,69,14,144,68,27,136,122,2]⟩,⟨[ZuR,Ql,Qm1,Wz,Yd6,Ycz,Ro,B4,Qap,Yd7,YP,Ut,Yqm],[2,2,2,2,1,1,2,4,2,2,2,4,2]⟩,⟨[Ys,Qa,Yt,Qw,YV,YL,RB,QjV,Ya1,Jf,Us,Rl,BX],[4,120,105,24,2,2,7,12,28,4,3,26,112]⟩,⟨[Ya,Qa,Zc,Ql,YG,Yh,Rm,QdT,YE,YgO,Yqx,Up,BO,YhI],[3,96,10,12,17,68,12,12,10,18,3,1,84,3]⟩,⟨[ZuR,Ql,Qm1,Yd6,Ycz,Ro,B4,Qap,Yd7,YP,Ut,Yqy,Yqz],[2,4,2,1,1,2,4,2,2,2,4,2,2]⟩,⟨[ZuR,Ql,Qm1,Yd6,Ycz,Ro,B4,Qap,Yd7,YP,YqJ,YqK],[2,8,2,1,1,2,4,2,2,2,2,2]⟩,⟨[Qm1,YqO,Yct,Vm,Vbk,YqP,B4,Qap,YhO,YP,Ut,YqQ,YqR],[10,2,1,4,2,1,4,6,5,6,4,1,2]⟩,⟨[YC,Qa,Ql,Jy,QM,Rm,QjV,YhP,Up,Jf,Qfx,YP,YqT,YqU],[1,44,14,9,8,14,3,14,9,39,1,14,14,7]⟩]
private theorem YrX:FQ.allOk 13 YsC=true:=by decide +kernel
private abbrev YsD:List FQ.C:=[⟨[Qa,Zc,QcQ,Yk,Vm,QdT,KC,Ycy,Qap,R8,YP,Yrc,Yea],[4,4,2,1,4,2,4,1,2,2,2,2,2]⟩,⟨[Ys,Qa,Jj,Ql,Qae,YV,Y5,JB,Yrf,YhW,Jt,YhX,Yrg,Yrh],[1,74,30,68,26,17,16,1,36,36,24,25,32,32]⟩,⟨[Ya,Qa,YG,Yh,Rm,Rv,Yb,Jg,Ka,QdT,YE,Xc,Yeg,Jf],[1,18,3,18,4,6,1,2,6,4,6,8,28,5]⟩,⟨[Zc,Wz,Yb1,Yrx,Yb2,Yel,Yry,Yrz,Ql,QoO,Qdy,Ks,YrA],[6,4,2,3,2,8,4,1,6,4,16,4,4]⟩,⟨[QcQ,Jy,YcF,YL,Vm,QjV,Yco,ZX,Qap,Vq,YrE,YP,YrF],[6,2,4,1,2,2,1,2,2,8,4,2,2]⟩,⟨[YC,Qe,QcQ,Yw,Ji,Yc,Yai,ZX,Yb8,Vq,KB,Yj],[1,10,6,12,2,6,1,2,3,16,3,6]⟩,⟨[Uu,Qd,Yih,Qo,Yii,YcH,Yij,Yik,Yil,Qfx,Ql,KH],[4,4,1,4,1,1,2,2,2,2,2,4]⟩,⟨[Jy,YcF,YL,Vm,QjV,Yco,Ybn,Qap,Vq,YP,W03,YiW,YiX],[2,8,1,4,2,1,1,2,16,2,5,2,2]⟩,⟨[Zc,Kd,Yk,Vm,QdT,KC,Ycy,Qap,Vq,YP,KI,Yet,YiZ],[2,2,1,4,2,2,1,2,2,2,2,2,2]⟩,⟨[Qa,Zc,Yk,YI,Vm,QdT,KC,Ycy,YP,Ut,Yjb,Yjc],[2,2,1,1,4,2,2,1,1,2,2,2]⟩,⟨[Jy,YcF,YL,Vm,QjV,Yco,Ybn,Qap,Vq,YP,W03,Yji,Yjj],[2,4,1,4,2,1,1,2,8,2,5,2,2]⟩,⟨[Ye,Qa,Ql,Qm1,YX,YI,Kn,QjV,Ro,B4,Ut,Yjk,Yeu],[2,85,12,10,23,36,9,6,12,25,9,30,1]⟩,⟨[Zc,Ql,XFd,Yk,Yjn,QdT,KC,Ybm,Yjo,Qfx,QM,Yhv],[3,4,1,2,1,4,4,8,2,4,4,8]⟩,⟨[Ye,Qa,Xk,QM,YN,YX,Ym,Rq,Bs,Vm,YP,Ut,YaM],[1,3,1,5,27,10,1,1,2,2,2,28,10]⟩,⟨[Yd,Ql,Wi,WT,Ja,Qg,Yl,Yag,QaS,QoO,Qbe,Qfq,YjB,QbF],[15,336,558,40,75,162,5,84,558,10,99,74,10,118]⟩,⟨[Ya,Qa,Wi,WT,Qj,YG,Yh,Yw,Yb,QlZ,Yc,Uq,Jk,Xc],[2,20,33,4,27,10,26,28,2,2,28,7,33,16]⟩,⟨[Ye,Qa,Qg,Qd,Jd,Qo,Ym,RM,Jv,Ybv,Jc,RT,Vm,Qc],[5,62,8,18,9,34,14,66,4,9,3,9,18,140]⟩,⟨[Ye,Qa,Qg,Qd,Ym,RM,B0,Jv,Ybv,Jc,RT,Vm,Qc,Qfw],[35,486,46,224,147,567,108,23,112,11,112,224,980,158]⟩,⟨[Jj,Qm1,Ym,YcH,Jc,Ye4,RT,Qb6,Qbe,Ql,Vq,Qap,YbV,Ybt],[2,10,4,2,2,3,1,4,6,4,24,12,9,6]⟩,⟨[Ye,Qa,Xk,YX,YI,BR,Kn,Ydo,Bs,UJ,B4,K5,BQ],[4,140,6,48,72,12,18,2,6,8,32,25,35]⟩,⟨[Ye,Qa,Xk,YX,YI,BR,U4,Ydo,Bs,UJ,B4,K5,BQ],[4,140,6,48,72,12,36,20,6,8,32,25,35]⟩,⟨[Qe,Jj,Qm1,Ym,Ybv,Jc,Ye4,RT,Qb6,Vm,Qbe,YcZ,Vq,Ybt],[24,2,10,4,7,2,3,1,4,14,6,18,24,6]⟩,⟨[Ye,QM,YX,YI,BR,Rq,Bs,Rp,UJ,Vm,Vq,YP,YaM],[4,14,142,56,5,10,6,6,1,24,82,64,34]⟩,⟨[Ye,Qa,Jj,Qm1,YI,BR,Rq,Bs,Rp,UJ,Vm,YP,Ydp],[2,172,71,64,28,38,76,3,74,36,296,32,54]⟩,⟨[Ye,Qa,Jj,Ql,YN,YX,Ym,YI,U4,Bs,B4,K5,Xc,Ybf],[1,5,9,18,9,18,1,18,9,2,8,10,25,10]⟩,⟨[Ye,Qa,Jj,Ql,YN,YX,YI,BR,U4,Bs,B4,QlK,BQ,Ybf],[2,10,17,40,22,32,36,2,18,3,16,30,20,20]⟩,⟨[Ye,Qd,J7,Ql,Jd,Bj,Ym,Bk,Ybg,UZ,Qj,Yk9,W04,J6],[1,24,28,12,9,38,2,14,10,1,6,2,14,14]⟩,⟨[Zc,Uu,WT,Yf,YcT,Ye8,Yb,Ylh,QDH,Yh9,Yli,Yat,QWr],[3,16,4,4,4,1,4,1,16,4,8,4,8]⟩,⟨[Qg,Wi,Zc,J7,Ql,Yf,Qc,Qe,Ylp,Yb,YdZ,Ylq,Ylr],[4,26,26,80,4,6,102,9,9,20,2,20,50]⟩,⟨[Ye,J7,Qk,Jd,Ym,QpI,Bk,QDH,QUd,ZY,U5,UZ,Qar,J6],[1,108,4,5,42,55,14,26,52,90,14,27,139,14]⟩,⟨[Wi,Zc,Qe,Kd,Qi,Yl,YlJ,YlK,Qy4,QLc,Vm,Yck,QbF],[6,6,8,2,2,1,2,1,2,2,4,2,6]⟩,⟨[Qa,Wi,Uu,Qc0,Ql,Yf,Kh,Yfv,Yfw,Yfx,Yau,YlO,Xc,Qiz],[1,1,8,1,8,1,2,1,1,2,2,4,4,4]⟩]
private theorem Yr7:FQ.allOk 13 YsD=true:=by decide +kernel
private abbrev YsE:List FQ.C:=[⟨[Qa,Wi,Uu,Qc0,Ql,Yf,Yav,YlP,YlQ,Yfx,YlR,Xc,Qiz,KH],[5,1,8,1,8,1,1,1,2,2,2,2,4,4]⟩,⟨[Wi,Uu,Ql,Kh,Yfv,YcG,Yfw,YlV,Yfz,Jf,Xc,Vq,Bq,Qiz],[2,8,4,4,2,1,2,2,1,2,6,4,6,2]⟩,⟨[Ye,Qa,Qg,Uu,Xk,Qd,Yy,Qm1,RM,Jv,Ybv,RT,Yl4,QWq],[10,579,6,252,80,266,59,47,162,3,70,133,140,143]⟩,⟨[Wi,Uu,Yf,Ybs,Yav,Ymw,QlZ,YbH,QDH,Yat,YbI,ZY,KH],[2,24,4,5,2,1,4,2,24,6,6,11,12]⟩,⟨[QM,Wi,J7,Ynf,Yng,Ynh,Yni,Ynj,Ynk,Ynl,QDH,Qy4,Qfq,Ynm],[4,10,42,6,1,16,4,10,21,37,21,42,1,12]⟩,⟨[Ye,Y1,Xk,Qk,QM,YN,YX,Ym,Bb,Jc,Ynq,QDH,QbF,Yf1],[3,10,6,1,9,7,56,3,7,6,84,10,6,28]⟩,⟨[Ye,Y1,Xk,Qk,QM,YN,YX,Ym,Bb,Jc,QDH,QbF,YP,B7],[3,10,6,1,9,7,56,3,7,6,10,6,14,42]⟩,⟨[Ye,Qa,J7,Qk,Jd,Bj,Ym,Bk,U5,UZ,ZY,Qfw,J6],[1,12,4,4,5,26,3,14,1,1,12,6,14]⟩,⟨[Ye,Qg,Uu,Qd,Jd,Ym,YcH,UU,RT,Ynv,Qfx,QvW,QsM,Qfw],[5,112,186,10,25,10,18,28,5,36,56,34,94,2]⟩,⟨[Ye,Qa,Xk,Ql,Qk,QM,YN,YX,YI,KY,U4,Ro,UJ,BQ],[1,31,3,6,2,23,7,6,14,8,7,6,7,14]⟩,⟨[Ye,Jj,YN,YX,B0,YI,BR,U4,Ro,Rp,Qfw,Yf2],[3,6,7,74,15,42,3,1,18,13,19,14]⟩]
private theorem Ysv:FQ.allOk 13 YsE=true:=by decide +kernel
private abbrev YsF:List FQ.C:=[⟨[Ya,Qe,Wi,Zc,Yf,Qd,Yp,Jh,YF,YA,Yx,Rk,Wz,Qw,YnQ],[38,4,4,4,290,589,855,266,2,47,532,38,702,76,532]⟩,⟨[Ys,Qa,YB,Xk,Yy,Qae,Rn,YV,Y5,Kr,RD,Ydq,QWr,Yn9,Qbe],[2,170,144,98,92,10,18,184,91,28,91,36,182,10,380]⟩,⟨[Ya,Qa,Wi,Y1,Qc0,Yf,QcQ,Yam,Yb,KJ,Yan,YeA,YeB,QlK,Ke],[2,133,127,216,52,1,10,127,2,28,127,59,54,220,264]⟩,⟨[Ya,Qa,Wi,Yf,QcQ,Yh,J4,Yb,JQ,Yc,Y0,Rk,Jl,QlK,YZ],[5,51,56,1,25,135,28,2,23,70,28,3,16,30,134]⟩,⟨[Ya,Qa,Wi,Qc0,Yf,QcQ,Yh,Yw,J4,Yb,Yc,YcS,Jl,QlK,YZ],[2,9,19,2,20,10,38,16,19,2,28,19,9,20,48]⟩,⟨[Ys,Qae,Qd,Yt,Qw,YD,YV,Jr,Y5,JB,Uh,QWr,Qj,J5,JN],[14,26,12,61,6,284,17,49,3,11,22,6,18,14,196]⟩,⟨[Ya,Qe,Wi,Zc,WT,Yf,Yp,Yb,Jh,YF,YA,Yx,QM6,Bq,YR],[19,6,1070,1070,2090,682,399,19,399,3,23,798,2766,1064,798]⟩,⟨[Ys,Qa,YB,Xk,Yy,Qae,Rn,YV,Y5,Kr,RD,Ydq,QWr,Qbe,YZ],[2,170,144,98,92,10,18,184,91,28,91,36,182,380,10]⟩,⟨[Ye,Qa,Ql,Xk,YX,Bb,YnS,YI,Kn,Bs,YP,Ydk,BQ,RA],[2,2,20,3,54,2,5,29,2,3,13,10,5,2]⟩,⟨[Ys,Qae,Qw,YD,Jr,Y5,Yi,UG,RB,QjV,Uh,QWr,Jt,Qar,Ygf],[20,100,28,396,38,14,304,14,38,37,23,28,144,380,48]⟩,⟨[Ys,Xk,Qae,Qw,YD,Jr,Y5,Yi,UG,RB,Uh,QWr,Jt,Qar,Ygf],[20,37,100,28,396,38,14,304,14,38,23,28,144,380,48]⟩,⟨[Ya,Zc,WT,Yf,QcQ,Yh,Yw,Yb,Yc,B1,YE,B2,Qz5,Vq,KZ],[1,2,11,8,5,13,22,1,14,15,2,8,38,27,8]⟩,⟨[YC,Xk,Yy,Yh,Qw,Yw,JH,Yc,Yb0,B2,Ygk,Yj,Vq,BL,KZ],[2,26,20,38,92,26,2,28,38,16,46,74,40,5,15]⟩,⟨[Ya,Wi,WT,Yf,Yh,Yw,Yb,Yc,B1,B2,R1,Yj,Vq,BL,KZ],[8,46,12,34,37,242,8,112,60,64,23,66,206,20,83]⟩,⟨[Ys,Ql,Yy,Yt,Qw,YV,Yn3,Qbe,Qj,YbX,Ydk,Rl,Qar,YbY,Ydn],[3,76,26,100,100,87,19,192,70,50,38,15,32,50,84]⟩,⟨[Yb4,Qa,Qc,Yca,Yw,Yb5,Yok,Xc,QgB,W04,Qj,Yj,Yb7,Yb8,Ydu],[8,148,140,50,216,232,108,512,416,79,48,216,79,180,224]⟩,⟨[Ye,Qg,Xk,Qv,Qm1,JS,UI,Jv,Bz,Ul,YoF,Yj,U3,Vq,YbV],[5,2,12,20,62,20,140,1,70,5,10,70,42,100,40]⟩,⟨[Qa,Wi,Qc0,Qi,YM,Yl,Yc,YoM,YdC,Jk,YgH,R1,J0,QgY,QgB],[4,16,8,6,2,3,4,1,6,8,4,4,8,6,38]⟩,⟨[Ya,Wi,Yf,Yh,Yb,Jg,Yc,B1,Jk,B2,J0,Wz,Qz5,QaS,YgI],[2,44,11,65,2,10,94,47,18,38,132,44,132,26,11]⟩,⟨[Ye,Qg,QM,JS,UI,Ym,QpI,Jv,Jc,Bz,Yb0,QUd,YgL,YgM,Vq],[21,26,12,98,196,119,28,13,26,196,98,30,98,196,66]⟩,⟨[Qd,Wi,Zc,Ql,Yf,Ja,Qi,Yo,Ygu,Yl,YoU,Yck,Ycn,QbF,YoV],[2,56,56,128,6,127,20,10,1,10,32,20,17,208,64]⟩,⟨[Ya,Qa,Yh,Yb,QlZ,Jg,Yc,B1,Jk,U9,Qnm,YoW,Qfw],[2,55,32,16,11,10,28,14,18,14,18,22,22]⟩,⟨[Ya,WT,Yf,Yh,Yb,Jg,Yc,B1,Jk,U9,Vq,Qnm,YoX,YgI],[2,44,33,87,71,10,138,69,18,69,132,18,220,33]⟩,⟨[Ya,Qa,Wi,QcQ,Yh,J4,Yb,Yc,US,Jl,Jf,Wz,YZ],[1,32,9,5,18,9,1,14,9,2,9,2,22]⟩,⟨[Ye,Qg,Yy,Yca,Qo,Ym,By,B0,UU,Bz,QgB,Qj,Qi,YZ,Qfq],[38,496,128,111,68,38,111,190,124,222,444,550,282,222,872]⟩,⟨[Yg,Qd,Wi,Qc,JX,Y7,Yi,QaS,Ya3,Qfx,QM,Ql,YR,Qjy,Yg1],[10,130,70,16,26,6,36,70,16,58,33,40,36,6,15]⟩,⟨[Yg,Qd,Wi,WT,Qc,Y7,Rd,Yi,QaS,J2,QoO,QM,Ql,YR,Yg1],[8,104,4,16,70,10,26,47,4,8,16,45,110,47,15]⟩,⟨[Ya,Qe,Wi,WT,Qv,QM,YA,JV,Yc,QaS,Ypg,Qo,Qd,YZ,Yph],[8,104,4,16,16,70,10,26,47,4,8,45,110,63,15]⟩,⟨[Ya,Qa,Wi,WT,QcQ,Yh,J4,Yb,JQ,Yc,Y0,Xc,Bq,YZ,YdL],[8,114,86,16,40,208,43,8,36,158,43,64,92,158,8]⟩,⟨[Ye,Qa,Y1,Xk,Qk,Jd,YN,JT,Ym,Jc,YI,UT,ZY,Um,YP],[3,45,40,6,7,3,62,31,3,3,42,31,12,10,82]⟩,⟨[Ya,Qe,Wi,Yf,YG,QM,YU,Yb,Yg2,JV,QaS,Y9,Wz,JE,ZX],[14,208,252,114,70,44,66,14,33,52,285,33,260,66,370]⟩,⟨[Ya,Qa,Wi,YG,Yh,Yw,J4,Yb,JQ,Jg,US,QdT,Xc,Bq,Bd],[7,12,24,21,57,132,24,7,9,14,24,28,56,68,132]⟩]
private theorem Yr0:FQ.allOk 14 YsF=true:=by decide +kernel
private abbrev YsG:List FQ.C:=[⟨[YC,Jy,Yh,Qw,Yw,JH,By,QGn,Jo,Yg7,QjV,YbO,RD,Bd],[2,2,15,8,28,10,3,5,2,6,4,6,8,28]⟩,⟨[Ys,Qd,Xk,Qk,Be,YD,YV,WFf,YL,BA,Bu,ZX,Qo,Qbe,JN],[11,90,6,10,37,82,33,53,1,18,41,102,2,96,82]⟩,⟨[Ye,Qa,Y1,Xk,Qk,Jd,YN,JT,Ym,QpI,YI,UT,ZY,Um,YP],[3,69,52,6,4,15,68,34,3,3,42,34,24,13,94]⟩,⟨[Ys,Qd,Xk,Qk,Qg,Qc,YD,YV,WFf,Y5,BA,JB,Qo,YpB,JN],[7,30,2,19,11,2,74,4,31,3,6,10,31,37,74]⟩,⟨[Ya,Wi,WT,QcQ,Yh,Yw,J4,Yb,Jg,US,QaS,ZY,Xc,UD,Bd],[1,21,4,3,18,14,9,1,2,9,12,5,8,22,14]⟩,⟨[Ye,Qa,Xk,YN,Rv,Ym,Bb,B0,Yhc,Kw,QgB,JF,ZY,QbF,B7],[2,106,14,15,4,8,7,10,4,6,12,39,28,6,28]⟩,⟨[Ya,Qa,Wi,WT,QcQ,Yh,Yw,J4,Yb,JQ,US,Xc,UD,Qiz,Bd],[3,10,17,6,15,39,42,17,3,5,17,24,46,6,42]⟩,⟨[Ya,Qa,Wi,QcQ,YG,Yh,Yw,J4,Yb,Jg,US,QdT,Xc,UD,Bd],[2,6,13,1,5,26,28,13,2,4,13,8,16,24,28]⟩,⟨[Ye,Qg,Jd,Yca,UI,Ym,By,RM,YpI,Jv,Jc,QgB,ZY,Yab,RZ],[11,16,11,43,92,135,3,58,40,8,9,172,140,92,124]⟩,⟨[Ya,Qa,Wi,WT,Qj,YG,Yh,Y2,Yb,QlZ,Yc,US,Uq,Jk,Xc],[2,27,47,4,34,10,54,7,2,2,28,7,7,47,16]⟩,⟨[Ya,Wi,Zc,Ql,WT,Yf,QcQ,Rm,Yb,YpY,KJ,Xc,YeB,Ydk,YP],[16,156,156,304,56,8,80,508,16,91,224,128,15,182,284]⟩,⟨[Ya,Qa,Wi,WT,QcQ,Yh,J4,Yb,JQ,Jg,Yc,Y0,Xc,UD,YZ],[8,78,90,32,24,216,45,8,36,16,112,45,64,100,112]⟩,⟨[Ya,Qa,Wi,WT,QcQ,Yh,QM,J4,Yb,JQ,Jg,Yc,Y0,Jl,YZ],[8,78,90,7,24,216,36,45,8,36,16,112,45,25,212]⟩,⟨[YC,Qa,Qe,Jy,Qd,Yp,Ji,Yx,Xc,Bu,ZX,Ql,YR],[1,2,10,3,9,9,2,6,2,1,4,10,6]⟩,⟨[YC,Qa,Qe,Xk,Jy,Qd,Yp,BW,Yx,J9,Qjy,Ql,YR],[1,12,8,2,5,15,15,2,9,1,2,20,9]⟩,⟨[Ye,Qa,Qg,Xk,Qv,Jd,Qe,JS,UU,Bz,Yp5,Qd,YZ],[1,12,8,2,2,5,15,15,2,9,1,20,11]⟩,⟨[YC,Qa,Qe,Jy,Qd,Yp,QM,Ji,Yx,Yhs,Bu,Ql,YR],[1,2,10,3,9,9,2,2,6,4,1,14,6]⟩,⟨[Ya,Qa,Zc,QcQ,Yb,Yc,Xc,QgB,QdT,YE,U9,Yj,Yqh,BO,Yhu],[2,190,18,10,21,19,54,38,4,18,19,19,58,18,112]⟩,⟨[Ys,Qd,Jj,Qw,YV,Y5,Yhx,BA,JB,ZY,Vm,Yqi,Yhy,Yqj,Yqk],[8,140,72,148,10,30,39,28,3,60,156,18,66,136,58]⟩,⟨[Qa,Zc,QcQ,Yk,Vm,QdT,KC,Ycy,Qap,Qv,R8,YP,YhB,Yql],[4,4,2,1,2,2,4,1,2,1,2,2,2,1]⟩,⟨[Ya,Zc,Qc0,QcQ,Yb,YA,QgB,YE,U9,J0,Qb6,R8,Yj,BO,Yqt],[5,206,38,80,91,53,76,206,38,66,142,267,142,206,24]⟩,⟨[Zc,Qc0,Qv,Qae,Rv,YM,Yl,Ka,YE,Ybd,Yd9,Rf,Yck],[3,4,8,8,1,2,2,1,4,4,4,8,4]⟩,⟨[ZuR,QcQ,YqC,Ycz,B2,J0,Qb6,YqD,KB,Yj,BO,YqE,YqF],[2,14,1,1,2,8,6,2,6,6,8,2,2]⟩,⟨[Zc,Qv,Qae,Rv,YM,Yl,Ka,QdT,YE,Ybd,Rf,KE,YqG],[3,8,8,1,2,2,1,4,4,4,8,4,4]⟩,⟨[Qa,Zc,QcQ,Yk,QdT,YE,Yec,J0,Qb6,R8,Yj,YhB,YqN],[8,8,6,1,2,8,1,4,6,6,6,2,2]⟩,⟨[Ys,Qa,Jj,Qv,Be,Rn,YV,Y5,YgH,Us,BX,YqV,YqW,YqX],[6,276,14,100,34,80,22,10,80,2,110,3,29,20]⟩,⟨[Zc,Qc0,Qv,Qae,Rv,YM,Yl,Ka,YE,Ybd,Rf,YhR,Yq1],[3,4,8,8,1,2,2,1,4,4,8,4,4]⟩,⟨[Zc,Qae,YcC,Yk,QgB,QdT,YE,Yec,J8,Qb6,Rf,Yj,YhS,Yq4],[16,10,8,3,12,6,16,3,4,6,10,6,6,6]⟩,⟨[Yd,Zc,Qc0,Qv,Qed,Yo,Yl,Y4,YO,Rs,Ya6,Rx,YhT,Yq5],[5,242,174,184,360,97,92,56,242,493,33,140,133,184]⟩,⟨[Zc,Qc0,Qv,Qae,Rv,YM,Yl,Ka,YE,Ybd,Rf,Yra,Yrb],[3,4,8,8,1,2,2,1,4,4,8,4,4]⟩,⟨[Ys,Qa,Be,YV,YL,QgB,QjV,Yrd,Yed,Us,Jt,Qfx,YgN,Yj,Yre],[1,86,15,7,3,6,9,20,10,5,22,1,6,20,14]⟩,⟨[Zc,Qae,YcC,Yk,QgB,QdT,YE,Yec,Yri,Qb6,Rf,Yaf,Yj,Yrj],[8,10,4,3,12,6,8,3,6,6,2,4,6,6]⟩]
private theorem YrQ:FQ.allOk 14 YsG=true:=by decide +kernel
private abbrev YsH:List FQ.C:=[⟨[Ya,Qa,Zc,Qv,Qj,Rv,Ka,QdT,YE,Yee,Qfx,R8,BL,BO],[2,228,65,12,48,3,3,6,68,12,2,98,54,56]⟩,⟨[Ye,Qa,Ql,QM,YN,Bj,Ym,UY,QjV,Ybg,QgB,Qy4,Ybf,Ut,YaM],[1,6,8,2,28,8,1,1,2,8,2,4,1,28,7]⟩,⟨[Ya,Qa,Wi,YG,Yh,Yw,J4,Yb,JQ,QGn,Jg,Y0,QdT,Xc,Bd],[2,18,2,6,10,28,1,2,6,16,4,1,8,16,28]⟩,⟨[Ya,Qa,Wi,YG,Yh,Yw,J4,Yb,JQ,Jg,Y0,QdT,Jl,Bd],[2,2,2,6,10,44,1,2,6,4,1,4,4,28]⟩,⟨[YC,Qa,Qe,Qv,Jy,Ji,Yc,Yai,ZX,J0,Qy4,YrG],[1,20,10,9,3,2,12,1,11,12,12,9]⟩,⟨[Ye,Qa,Y1,Xk,Jd,YN,YX,Ym,Bb,Yig,Jc,Bs,Qv,QvW,B7],[2,4,4,1,2,7,40,2,7,1,2,3,2,4,28]⟩,⟨[Ya,Qa,Zc,WT,QcQ,Yh,Y2,Yb,Yc,Y0,YE,Xc,Jf,Wz,Yj],[1,29,2,2,5,19,7,1,14,7,9,8,8,2,14]⟩,⟨[Jj,Ql,YcJ,YV,Y5,YcK,Ybm,Us,Qv,Vq,Qb6,W03,YiN,YiO],[2,4,2,1,1,1,2,1,2,6,4,3,1,2]⟩,⟨[Jy,YiS,YL,Yc,QgB,QjV,Yed,Ybn,Vq,Yj,BO,W03,YiT,YiU],[2,2,1,1,4,2,1,1,4,1,2,3,2,2]⟩,⟨[Ye,Ql,Qm1,Bj,UY,Bk,QjV,Ybg,QgB,Vq,Qy4,J6,YcI,Yeu],[2,12,10,68,9,28,6,12,18,32,36,28,6,1]⟩,⟨[Ya,Qa,Qv,YG,Yh,Rv,Ka,QdT,YE,Yee,Yi0,Up,BO,Yev,YhI],[2,50,8,16,58,2,2,8,2,12,2,3,56,7,2]⟩,⟨[J7,Jj,Ql,YcJ,YV,Y5,YcK,Ybm,YcL,Vq,W03,Yjd,Yje],[4,2,4,2,1,1,1,2,2,2,3,2,2]⟩,⟨[J7,Jj,Ql,YcJ,YV,Y5,YcK,Ybm,YcL,Vq,W03,Yjg,Yjh],[4,2,4,2,1,1,1,2,2,2,3,2,2]⟩,⟨[Ya,Qa,Zc,Qv,QcQ,Yh,Yc,B1,QdT,YE,B2,U9,J0,Yjl,Yh1],[4,248,2,24,20,32,68,34,12,2,24,34,24,57,19]⟩,⟨[Ya,Qa,Zc,QcQ,YG,Yb,Yc,QgB,QdT,YE,U9,Yj,BO,Yhu,YeC],[2,186,14,6,4,23,21,42,4,14,21,21,14,54,58]⟩,⟨[Zc,Qc0,QcQ,Yb,YA,B1,YE,U9,QgB,J0,Qb6,R8,KB,Yj,BO],[13,1,18,2,1,1,13,2,2,12,18,16,3,16,12]⟩,⟨[Ys,Qa,Xk,Qk,Be,WFf,YL,Yed,QgB,Qbe,Qd,QbF,Ycq,YjD],[1,32,18,20,5,27,8,7,30,6,14,30,14,16]⟩,⟨[Ys,Qa,Xk,Qk,Be,WFf,YL,Ygk,QgB,YjE,Qbe,Qd,QbF,Ycq,YjF],[1,32,10,18,5,27,7,7,14,11,6,50,14,14,3]⟩,⟨[Ya,Qa,Wi,YG,Yh,Yw,J4,Yb,JQ,QGn,YA,Y0,QdT,Xc,Bd],[2,10,2,2,10,28,1,2,6,10,2,1,4,8,28]⟩,⟨[Ya,Qa,Wi,Qj,YG,Yh,Yb,Yc,Uq,YcN,Jk,R1,QgB,U9,YeJ],[2,34,81,47,10,54,38,72,15,1,75,3,100,36,88]⟩,⟨[Yg,Qa,Wi,Qj,Jx,Yt,Qi,YM,Ba,YjI,Jq,JZ,YjJ,QgB,YeK],[2,34,81,47,10,54,72,2,15,1,75,72,3,28,56]⟩,⟨[Ya,Qa,Wi,Qj,YG,Yh,Yb,Yc,B1,YcN,Jk,R1,QgB,U9,YeJ],[2,34,81,47,10,54,38,72,30,16,75,3,100,36,88]⟩,⟨[Ya,Qa,Wi,Qc0,YG,Yh,Yb,Yc,YdC,Jk,B2,R1,QgB,J0,Qfw],[2,66,113,32,10,54,2,72,2,75,16,19,140,88,47]⟩,⟨[Ya,Qa,Wi,WT,Qv,Qj,YG,Yh,Yb,Yc,Uq,Jk,B2,YcQ,J0],[1,14,36,2,4,22,5,27,1,36,9,37,8,1,44]⟩,⟨[Ya,Qa,Wi,Qj,Yf,YG,Yh,Yb,QlZ,Yc,B1,Jk,Xc,U9],[3,56,60,56,5,15,81,24,14,42,21,60,66,21]⟩,⟨[Ya,Qa,Wi,Qc0,Yh,Yb,Jg,Yc,Jk,B2,YeO,YcQ,QgB,J0],[2,54,54,58,54,2,10,72,87,16,36,33,188,88]⟩,⟨[Ya,Wi,Qc0,Qj,YG,Yh,Yb,Yc,Jk,B2,R1,YcQ,QgB,J0,Qar],[1,54,16,22,5,27,1,36,37,8,9,1,68,44,32]⟩,⟨[Ye,Qa,Qg,Xk,Qv,Yy,Qm1,JS,Ym,Jv,Jc,Bz,Yb0,JF,YZ],[14,239,10,115,392,91,53,196,14,5,3,196,196,98,196]⟩,⟨[Ye,Qa,Xk,Yy,Bj,Ym,B0,UY,Bk,ZY,U5,UZ,QgB,JF,J6],[4,156,52,30,46,70,20,33,56,164,33,33,66,62,56]⟩,⟨[Ye,Qa,Yy,Bj,Ym,QpI,B0,UY,Bk,ZY,U5,UZ,QgB,JF,J6],[2,39,2,36,22,13,10,10,28,56,10,10,20,18,28]⟩,⟨[Ye,Qa,Xk,Ql,Jd,UY,Bk,Ul,KY,U5,UZ,QgB,JF,Qb6,J6],[1,16,3,6,5,2,14,3,35,14,17,4,12,60,14]⟩,⟨[Ye,Qa,Xk,Yy,Bj,Ym,B0,UY,Bk,U5,UZ,QgB,JF,ZY,J6],[4,156,52,30,46,70,20,33,56,33,33,66,62,164,56]⟩]
private theorem Yr1:FQ.allOk 14 YsH=true:=by decide +kernel
private abbrev YsI:List FQ.C:=[⟨[Qa,Wi,Qd,Qw,YV,Ye0,Ye1,Ye2,YcX,Qbe,QgB,Jt,Vm,Ye3],[2,2,4,2,1,1,1,2,2,2,2,1,4,2]⟩,⟨[Qa,Wi,Qd,Ydi,Qw,YV,Ye0,Ye1,Ye2,YcX,Ykq,QgB,Jt,Vm,Ye3],[4,6,4,2,16,4,4,1,4,6,8,2,1,16,8]⟩,⟨[Ya,Qa,Wi,WT,Yh,Yb,Jg,Yc,B1,Jk,B2,J0,Qz5,Qjy],[2,18,18,11,54,2,10,72,36,18,16,88,88,33]⟩,⟨[Ye,Ql,UY,Jc,Bk,KY,YbU,U5,UZ,QgB,JF,Vq,QvW,Qb6,J6],[4,10,13,5,56,149,7,70,75,26,31,14,24,248,56]⟩,⟨[Ye,Xk,Qm1,Bj,UY,Bk,KY,YbU,U5,UZ,QgB,Vq,Qy4,J6],[2,3,10,58,9,28,12,3,5,5,18,26,16,28]⟩,⟨[Ya,Qa,WT,QcQ,Yh,Rm,Rv,Yb,YA,Ka,Ye6,YcN,YE,YeA,Yeg],[5,13,6,13,118,8,39,3,3,39,2,1,39,6,140]⟩,⟨[Ya,Qa,WT,QcQ,Yc,Ye6,YdC,QaS,YE,Jl,U9,Yj,Ya8],[2,172,3,64,28,38,2,74,74,3,36,32,54]⟩,⟨[Wi,Qc0,YcT,Ye8,Yc0,YkD,YkE,Vm,YkF,Vq,Ybt,YkG,YkH,YkI],[35,24,4,11,4,11,32,160,12,13,48,8,16,16]⟩,⟨[Ya,Qa,Qe,WT,QcQ,Yp,Y2,Yb,YF,YA,Ybh,Y9,Jl,K6],[7,24,2,9,26,168,56,7,1,2,56,56,7,196]⟩,⟨[Ye,Qa,Qd,Xk,Bj,Ym,UY,Jc,Bk,YbU,U5,UZ,QgB,JF,QsN],[8,154,100,7,138,10,26,10,112,7,1,1,52,73,112]⟩,⟨[Ya,Qa,Wi,WT,Yh,Yb,Jg,Yc,B1,Jk,B2,J0,Qjy,YhZ],[2,18,18,11,54,2,10,72,36,18,16,88,121,88]⟩,⟨[Ye,Qa,Qg,Xk,Yy,JS,UI,Y2,Ym,Jv,Jc,Bz,Yf5,JF,Yj],[38,308,12,31,194,426,212,213,38,6,46,532,213,160,532]⟩,⟨[Ye,Qv,Qm1,KW,YN,Rv,Ym,YI,Yhc,QjV,BF,Qar,Yk6,YP],[2,12,10,1,35,18,2,28,18,6,16,10,19,28]⟩,⟨[Ye,Y1,Xk,Qk,Jd,Qg,YN,Ym,QlZ,YI,Kw,Rz,Qar,ZY,YP],[2,112,6,8,10,26,26,58,29,28,28,28,203,128,28]⟩,⟨[Ye,Y1,Qk,Yy,Jd,Qg,KW,Ym,QpI,YI,ZY,Kw,Rz,Qar,YP],[2,216,34,26,10,13,13,84,32,28,180,28,54,330,28]⟩,⟨[Ya,Zc,Yh,Yw,Yb,Yc,B1,Qz5,QLc,YE,B2,Ud,Wz,Qo,Qar],[2,4,10,44,2,28,14,44,10,4,16,5,32,5,10]⟩,⟨[Ye,Qd,J7,Yy,Qm1,Bj,Ym,UY,Bk,QDH,Ybg,K5,Qj,Ylj,J6],[2,176,76,32,24,72,2,25,28,16,16,7,76,50,28]⟩,⟨[Ye,Qg,Y1,Xk,Qk,YX,Ym,Jv,Jc,YI,BF,Ygz,Rz,Qar,Yln],[133,34,76,110,670,1976,152,17,162,1862,114,76,19,2792,855]⟩,⟨[Ye,Qd,J7,Xk,Yy,Qm1,Bj,Ym,UY,Bk,QDH,Ybg,J6,YlE,JF],[4,166,90,14,2,20,144,4,19,56,32,32,56,38,21]⟩,⟨[Ye,Qg,Qv,YB,Xk,Yy,Jd,JS,UI,Ym,By,Jv,YdF,Ky,Yab],[5,4,32,32,92,26,23,21,84,5,21,2,114,28,84]⟩,⟨[Ye,Qa,Qg,Ql,Jd,Qe,JS,Qo,Ym,Jv,UY,Jc,UZ,QgB,Qc],[5,62,8,18,9,66,66,34,14,4,9,3,9,18,140]⟩,⟨[Wi,J7,WT,Qv,Yf,Kd,Yfn,Yl,Yfo,QaS,Yfp,YbC,Yd9,Xc,Qbe],[6,12,4,16,4,4,2,1,2,4,3,4,10,2,7]⟩,⟨[YC,Yh,Qw,JH,QGn,Yc,Yg7,QjV,YbO,RD,Ud,Qfw,YZ],[2,36,16,30,23,28,18,4,18,28,5,4,28]⟩,⟨[Qa,Wi,J7,Qv,Yf,Kh,KP,Yfy,Yhh,YbD,YbE,Yau,Xc,Qiz,KQ],[2,2,24,24,4,6,1,2,1,6,6,6,12,8,12]⟩,⟨[Qa,Wi,J7,Qc0,Qv,Yf,Kh,KP,YlS,YbD,YbE,Yau,Xc,Qiz,KQ],[1,1,8,1,8,2,2,1,1,2,2,2,4,4,4]⟩,⟨[Yg,Wi,WT,Qae,Qi,Rn,J4,YM,Y7,Yan,QaS,YlT,Ug,Ycq],[1,19,2,1,4,24,6,1,1,7,13,1,20,24]⟩,⟨[Ye,Y1,Xk,Qm1,KW,YN,YX,Ym,Bb,Jc,Bs,QgB,Rz,Ky,B7],[40,24,37,104,14,142,860,46,156,24,59,44,6,128,624]⟩,⟨[Wi,J7,WT,Qv,Yf,Kd,Yfn,Yl,Yfo,Yfp,YbC,Yd9,Xc,Qbe,Vq],[2,12,4,16,4,4,2,1,2,3,4,10,2,7,4]⟩,⟨[Wi,J7,Qv,Yf,YfA,QM,KP,Yb,YbG,Yhi,Yl3,ZY,Vq,KQ],[1,4,2,1,2,2,1,1,1,1,1,3,3,4]⟩,⟨[YC,Qa,J7,Xk,Ql,QGn,YfB,Rk,YhP,YfC,YfD,Ud,Yl9,Ycm],[2,28,28,6,32,52,9,34,32,16,16,5,18,20]⟩,⟨[YC,Qa,Qe,Ql,JH,QGn,Bw,YfB,Ji,Jo,YfD,ZX,QgB,Qg,Qiz],[47,364,248,168,85,585,9,84,46,45,84,46,168,948,102]⟩,⟨[Qa,Wi,J7,Qv,Kh,KP,YcG,YbG,Ymi,Ymj,Yfz,Jf,Xc,KQ,Qiz],[8,2,20,16,4,2,1,2,3,5,4,2,9,6,8]⟩]
private theorem Yr2:FQ.allOk 14 YsI=true:=by decide +kernel
private abbrev YsJ:List FQ.C:=[⟨[Wi,J7,Yf,Kh,KP,Yfy,QlZ,YbG,Qz5,YbD,YbE,Yau,Xc,KQ],[2,24,4,5,2,1,4,2,24,6,6,6,11,12]⟩,⟨[YC,Qv,Qe,Yh,Yw,By,RY,Jo,Yai,QjV,Yml,Ymm,RX,Bd],[2,8,5,11,40,6,6,1,4,6,2,6,6,28]⟩,⟨[Wi,WT,Yf,Yms,Yav,Yc0,YbH,QaS,Yat,YbI,QgB,KH,ZX],[8,5,5,2,1,2,1,7,2,2,4,4,10]⟩,⟨[Wi,Uu,WT,Ql,Yf,Ybs,Yav,Yc0,YbH,QaS,Yat,YbI,ZY,KH,Ymt],[6,20,3,24,5,6,3,1,3,3,6,6,11,12,2]⟩,⟨[Qa,Wi,Uu,WT,Ql,Ybs,Yav,Ymu,YbH,Yat,YbI,ZY,KH,Qjy,Ymv],[8,2,20,2,16,4,2,1,2,4,4,9,8,10,2]⟩,⟨[Ya,Wi,WT,QcQ,Yh,Yw,J4,Yb,JQ,YA,Yan,QaS,Xc,Bq,Bd],[3,37,6,3,4,68,13,3,4,3,13,24,12,52,68]⟩,⟨[Ya,Wi,WT,QcQ,Yh,Yw,J4,Yb,JQ,YA,Yan,QaS,Jl,Bq,Bd],[3,17,3,3,8,64,5,3,8,3,5,12,3,20,52]⟩,⟨[Ya,Wi,WT,QcQ,Yh,Yw,J4,Yb,JQ,YA,Y0,QaS,Jl,Bq,Bd],[16,24,16,16,76,308,5,16,56,16,5,14,16,40,244]⟩,⟨[Ya,Qa,Wi,WT,Yf,QcQ,Yh,Yw,J4,Yb,JQ,YcS,Xc,Bq,Bd],[14,3,13,49,20,70,86,292,13,14,60,13,112,192,292]⟩,⟨[Ya,Wi,WT,Yh,Yw,J4,Yb,JQ,Jg,YA,YcS,QaS,Jl,Bq,Bd],[26,72,46,111,540,11,26,89,62,17,11,61,35,72,400]⟩,⟨[Ya,Qa,Wi,Qj,Qc,Yh,Yb,JQ,QlZ,YA,Yc,B1,YeO,Yc3,YbK],[3,19,42,13,9,63,3,19,1,6,42,2,2,42,42]⟩,⟨[Ys,Qa,Qd,Yy,Qg,Be,YD,QpI,YL,RP,Yi,Bu,ZX,Us,Ri],[2,14,16,6,4,38,18,10,11,4,18,9,40,12,22]⟩,⟨[Ys,Qa,Qk,Yy,Qg,Yt,YD,Jr,QpI,YL,Yi,UG,J9,Ri,Kq],[6,130,28,4,72,27,84,27,22,12,84,18,12,24,51]⟩,⟨[Ys,Qd,Y1,Be,Qc,BY,Y5,Yhx,BA,RP,ZY,YcL,Xc,QDH,QbF],[5,108,414,10,126,5,5,22,10,12,10,44,124,326,42]⟩,⟨[Ya,Qa,Zc,WT,Yw,Y2,Yb,Jg,Yc,Y0,YE,Jf,Xc,Yj,Qi],[4,96,27,22,76,9,10,20,56,9,36,32,44,56,6]⟩,⟨[Qc,Wi,J7,WT,QM,Ynb,Yhg,Ync,Ynd,YcX,Yne,QgB,Qy4,Qfq,Yf0],[4,11,115,56,2,26,5,2,5,6,20,84,115,124,30]⟩,⟨[Ye,Qa,Qg,QM,Yca,JS,UI,Ym,Jv,Yb0,YgL,Qfw,BQ,Yj,Yab],[8,72,12,16,13,41,60,36,6,54,28,12,25,4,112]⟩,⟨[Ya,Qa,Wi,Qc0,Qc,Yh,Yb,Yc,B1,Jk,B2,R1,Qiz,BL,YbK],[3,130,49,48,51,48,3,42,32,27,24,11,70,33,66]⟩,⟨[Ya,Qa,Wi,Qc0,Qj,Yh,Yb,Yc,B1,B2,R1,Qiz,BL,Yc3,YbK],[6,158,149,96,51,147,6,84,64,48,22,140,15,105,132]⟩]
private theorem Ysn:FQ.allOk 14 YsJ=true:=by decide +kernel
private abbrev YsL:List FQ.C:=[⟨[Ya,Wi,YB,Qc0,Yf,QcQ,Yh,JA,Yc,Kb,YhN,Rk,Bx,Qar,Yq2,YZ],[6,68,104,20,30,30,136,68,84,18,68,24,26,202,29,113]⟩,⟨[Yg,Wi,Yf,Qd,Yt,Qi,YD,Bf,YM,Jh,Y7,Yaj,Uv,Wz,Qar,JN],[12,23,24,28,111,36,168,23,12,19,15,32,9,26,23,168]⟩,⟨[Ya,Qe,Wi,Yf,Yp,YU,Bf,Jh,QGn,YF,YA,Yaj,Rk,Wz,Bq,JE],[342,36,748,394,2034,5144,748,538,517,18,423,748,342,390,712,5144]⟩,⟨[Ye,Qg,Qv,YB,Yy,Qe,Ydf,JS,By,Jv,Jc,Bz,Yf4,Qj,YZ,Qfq],[38,4,4,4,290,532,19,855,266,2,47,532,38,702,532,988]⟩,⟨[YC,QB,Yy,QcQ,Yh,JH,Yc,Yf5,Yf6,YbO,RD,Qj,QlK,YZ,Qiz],[2,26,10,10,54,17,28,14,13,14,28,4,10,28,8]⟩,⟨[Ys,Qv,Qae,Qw,Rn,YV,Y5,Yga,Kr,Qbe,Ydq,QWr,Qj,Yj,BK,Rl],[6,40,8,12,172,12,6,11,84,60,1,12,36,88,22,22]⟩,⟨[Yd,Wi,Zc,Yq,WT,Qi,YaF,Yl,Yho,Bo,Yd0,QgY,Qbe,Yv,UE,Ygb],[2,54,54,8,6,12,78,6,35,6,2,12,26,43,10,14]⟩,⟨[YC,Y1,Xk,Yy,QcQ,Qw,Rm,JT,JH,Ygc,KJ,YaH,YbO,YnR,YP,BK],[4,384,14,2,20,32,12,222,4,101,56,230,8,197,844,202]⟩,⟨[Ye,Yy,YN,YX,JT,B0,BD,YI,Ul,Ydj,Um,JF,Qj,YP,BK,RA],[18,30,192,284,96,90,23,288,54,96,23,10,66,380,46,72]⟩,⟨[Ye,Qa,Ql,Xk,Qv,KW,YN,YX,BD,YI,Ul,Un,YP,BK,BQ,RA],[4,20,36,12,24,3,15,92,9,64,12,18,28,18,10,16]⟩,⟨[Ye,Qg,Y1,Xk,Qm1,JT,Ym,Jv,BD,YI,YaH,Um,YP,BK,U3,RZ],[30,36,2160,36,116,1280,90,18,545,390,1280,1085,4730,1090,16,60]⟩,⟨[YC,Qa,Qv,Xk,Yy,Yh,Qw,Yw,JH,By,YaK,Yc,YaL,Yj,BK,BL],[8,36,44,28,4,27,64,180,8,27,11,112,64,68,22,20]⟩,⟨[Ys,Xk,QB,YD,YV,YL,Yi,RB,Kp,Yv,YbX,Vq,YbY,Kq,Ydn,YnY],[10,30,78,356,9,9,136,54,78,142,27,316,9,25,8,111]⟩,⟨[Ye,Qa,Qg,Ql,Xk,Qv,YX,Ym,Jv,BD,YI,BF,YP,BK,BQ,Yn2],[5,86,2,84,12,20,98,5,1,21,70,20,8,42,12,31]⟩,⟨[Yd,Wi,Zc,Yq,Qc0,Qi,YaF,Yl,Bo,B5,Yd0,QgY,Yv,UE,Yn7,UH],[5,180,180,108,7,74,108,37,15,197,27,74,130,25,22,140]⟩,⟨[Ya,Wi,Qc0,QcQ,Yw,Y2,Yb,Yc,Y0,Bt,QfW,Je,UK,Yj,Qar],[4,11,28,20,108,11,4,56,11,44,136,32,40,64,31]⟩,⟨[Ya,Wi,Zc,Qc0,QcQ,Yw,Y2,Yb,Yc,Y0,Bt,QfW,Je,BS,Yj,Yoa],[4,220,9,28,20,108,51,4,176,51,124,856,32,80,104,240]⟩,⟨[Yd,Zc,WT,Qed,Qi,YK,Yo,Jz,Yk,Yr,YO,JM,Yz,YaP,Qar,UH],[2,16,6,10,12,54,3,4,3,26,16,18,28,6,18,4]⟩,⟨[Ye,Ql,Y1,Xk,Yy,Qm1,YN,YX,Ym,BD,YI,Un,Qz5,BF,YP,Yof],[3,65,25,19,10,15,17,74,3,10,42,17,98,24,8,20]⟩,⟨[Yb4,Qv,Yy,Yh,Yw,Yb5,YaK,Xc,Yb6,W04,Qj,Yj,Yb7,BK,Yb8,Ydu],[3,76,26,68,32,87,27,192,8,34,70,32,34,54,15,84]⟩,⟨[Yd,Wi,Zc,Yf,Qe,Yu,YK,Yo,Jz,Yk,JM,Wz,Yz,UE,YaR,UH],[3,16,16,10,28,21,60,63,21,24,144,38,60,43,48,84]⟩,⟨[Yb4,Yy,Qc,Yh,Yw,Yb5,YaK,Xc,Yb6,W04,Qj,Yj,Yb7,BK,Yb8,Ydu],[6,52,76,22,140,174,35,384,35,11,140,140,11,70,106,168]⟩,⟨[Yg,Qa,Zc,WT,Qae,Qi,YD,QoN,YM,JY,Yi,Jw,Y9,JZ,Yv],[4,12,27,16,12,32,108,9,4,8,56,9,36,32,88]⟩,⟨[Ye,Y1,Yy,YN,Ym,B3,YI,Un,Qz5,QUd,BF,B4,QB,Xc,YbT,Ygj],[4,144,41,149,4,36,144,149,330,18,32,176,72,20,71,77]⟩,⟨[Ya,Qa,Zc,WT,Yf,R0,Y2,Yc,Y0,RC,YE,Je,Yj,J5,BL,YaX],[2,118,51,162,50,4,17,28,17,2,68,12,28,98,54,106]⟩,⟨[Ye,Qa,Y1,Jj,KW,B3,YI,Ul,YoG,QgB,BF,Ygz,B4,QB,QlK,BQ],[10,1172,388,112,76,97,284,28,38,508,4,142,288,194,296,173]⟩,⟨[Ye,Qa,Y1,YN,Ym,B3,YI,Un,Qz5,QUd,BF,B4,QB,QlK,BQ,YbT],[2,100,36,36,2,9,72,36,88,32,16,88,18,8,9,38]⟩,⟨[Ya,Qe,Wi,Yp,YU,Yb,Jh,YF,YA,JV,Yx,Bv,Kv,UL,Wz,QaS],[60,272,272,191,616,212,39,16,71,60,460,152,152,460,62,272]⟩,⟨[Ye,Y1,Xk,Qk,Yy,QM,YN,Ym,B3,YI,Un,Kw,Qar,YoP,YoQ],[2,72,25,37,19,62,36,38,18,72,36,36,117,88,36]⟩,⟨[Ye,Y1,Xk,Qm1,KW,YN,Ym,B3,YI,Un,Qz5,BF,B4,QB,Qar,Qnm],[2,148,6,10,19,17,2,37,72,36,12,16,88,74,250,56]⟩,⟨[Ya,Qa,Wi,YB,Yf,Qe,Yh,QM,JA,Yb,Yc,BB,Jl,Bx,Ud,YZ],[2,19,23,8,1,11,57,12,23,2,28,23,7,2,5,56]⟩,⟨[Yg,Wi,WT,Qae,Yt,Qi,Bf,YM,Yi,Ra,JZ,Xc,Wz,Qy4,YR],[1,9,2,5,34,8,9,1,14,9,8,7,2,16,14]⟩]
private theorem Ysb:FQ.allOk 15 YsL=true:=by decide +kernel
private abbrev YsM:List FQ.C:=[⟨[Ya,Wi,WT,QB,QcQ,Yh,J4,Yb,Yc,US,Je,ZY,Wz,QsM,YZ],[1,9,2,8,5,34,9,1,14,9,8,7,2,16,22]⟩,⟨[Ye,Xk,Yy,Qm1,YN,YX,JT,Ym,BD,YI,UT,Bs,Um,JF,BK,YP],[12,18,6,60,228,76,114,12,25,168,114,24,25,20,50,268]⟩,⟨[YC,Qa,Qe,Qv,QcQ,JH,YaK,Ji,Yc,Xc,RD,ZX,Jf,BK,YZ],[2,40,20,12,6,10,3,4,12,24,12,28,21,6,12]⟩,⟨[Ys,Qa,Qv,Xk,Qae,Rn,YV,YL,Yga,Qbe,RD,ZX,Qo,Jt,BK,Ycq],[2,88,40,6,10,28,15,1,10,42,14,30,2,36,20,28]⟩,⟨[Ye,Qa,Ql,Xk,Qm1,YX,JT,Ym,BD,YI,UT,Kn,ZY,JF,Qj,BK],[8,422,4,16,40,56,14,8,1,112,14,28,64,161,16,2]⟩,⟨[Ya,Qa,Wi,WT,QB,QcQ,Yh,J4,Yb,Yc,US,Je,Jf,Wz,YZ],[1,32,9,2,8,5,18,9,1,14,9,8,9,2,22]⟩,⟨[Ye,Xk,Qm1,YN,YX,JT,Ym,BD,YI,UT,ZY,Um,JF,Qj,BK,YP],[12,24,60,216,92,108,12,47,168,108,96,47,16,24,94,356]⟩,⟨[Ya,Qa,Wi,Y1,WT,QcQ,Yam,Yb,Ypi,KJ,Yan,Xc,Bq,QB,Ke,YdL],[1,68,61,104,2,5,61,1,26,122,61,8,216,52,122,1]⟩,⟨[YC,Qa,Qe,Xk,Jy,Qd,Yp,QM,Ji,Yx,K9,Ya4,Bu,Qg,YR,Ypk],[11,62,90,4,37,117,133,2,18,7,8,8,7,150,7,2]⟩,⟨[Ye,Qa,Y1,Xk,Jd,YdM,YN,JT,Ym,Jc,YI,UT,Bs,Um,QfW,YP],[15,168,168,15,31,2,330,166,15,11,210,166,19,42,8,378]⟩,⟨[Ys,Qa,Be,Yt,YD,YV,Jr,YL,JB,Uh,UW,QfW,YdN,JN,Ypx],[7,4,15,24,150,21,20,1,5,16,15,32,18,98,2]⟩,⟨[Yg,Wi,WT,Qae,Yt,Qi,YD,YM,Jh,Y7,Ra,QaS,Uv,Ya3,Ug,JN],[1,3,2,1,8,4,16,5,2,1,3,3,3,4,4,16]⟩,⟨[YC,Qa,Qe,Xk,Jy,Qd,Yp,Ji,Jo,Yx,K9,Ya4,Bu,ZX,Qg,YR],[12,30,110,2,34,111,123,22,1,10,6,6,10,18,140,10]⟩,⟨[Ya,Qa,Wi,WT,QB,QcQ,Yh,J4,JQ,Jg,Yc,US,Xc,YdT,Jf,YZ],[2,84,12,8,4,6,27,12,3,4,28,12,12,2,27,32]⟩,⟨[Ye,Qa,Y1,QB,Jd,YdM,YN,JT,Ym,Jc,YI,UT,QjV,YaS,Um,YP],[15,168,168,68,31,2,330,166,15,11,210,166,34,76,42,378]⟩,⟨[Ye,Qa,Y1,Xk,Jd,YN,JT,Ym,B0,YI,UT,QCj,YaS,Um,YP],[1,12,12,4,3,24,12,1,2,14,12,8,8,3,26]⟩,⟨[Ye,Y1,Xk,Qm1,YN,YX,JT,Ym,Bb,B3,Jc,UT,Bs,QB,QvW,B7],[20,24,3,20,94,380,12,20,70,6,20,12,37,12,68,280]⟩,⟨[Ya,Qa,Wi,Qc0,Qj,YG,R0,Yh,Y2,Yb,Yc,US,Jk,Xc,BS,QfW],[2,43,62,8,35,10,1,54,7,2,28,7,48,16,7,60]⟩,⟨[Ya,Qa,Wi,Qc0,Qj,YG,R0,Yh,Y2,Yb,Yc,US,Jk,Je,BS,QfW],[2,31,54,8,23,10,1,54,11,2,28,11,40,16,7,44]⟩,⟨[Ya,Qa,Wi,WT,QB,Qj,YG,Yh,Y2,Yb,Yc,US,Uq,Jk,Je,Ycl],[2,17,39,4,8,22,10,54,11,2,28,11,7,41,16,2]⟩,⟨[Ya,Qe,Wi,QB,Qj,Yf,Yp,Yb,Jg,YF,JV,Yx,Bv,Jq,Ycu,YR],[58,224,346,68,122,90,1038,58,274,16,48,692,692,675,329,692]⟩,⟨[Zc,Qd,J7,Yhg,Yb,YpM,Yhh,YpN,Yhi,YpO,YpP,QgB,BK,J6,Yhj],[13,12,12,3,16,3,3,4,8,16,3,48,6,12,8]⟩,⟨[Ya,Wi,QcQ,Yw,Y2,Yb,Yc,Y0,Uq,Rw,Jl,BN,QfW,Up,Yj,KZ],[12,18,274,290,18,36,168,18,54,6,36,24,72,107,98,73]⟩,⟨[Ya,Wi,QcQ,Yw,Y2,Yb,Yc,Y0,BM,Rw,Jl,BN,QfW,Up,Yj,KZ],[12,18,274,290,18,36,168,18,108,60,36,24,72,107,98,73]⟩,⟨[Ye,Y1,Xk,Yy,Qm1,YN,YX,Ym,BD,YI,Un,ZY,Kw,Um,BK,YP],[4,16,60,48,20,92,12,96,63,56,92,216,92,67,126,140]⟩,⟨[Ye,Y1,Xk,YN,YX,BD,YI,KY,Un,Bs,Kw,Um,BK,Yp0,YP],[2,20,3,28,16,10,28,30,28,3,28,15,20,5,32]⟩,⟨[Ya,Qa,Wi,Qc0,QcQ,Y2,Yc,Y0,RC,Bt,Je,UK,QfW,Yj,Ya8],[1,95,9,34,32,9,14,9,1,38,6,37,142,16,27]⟩,⟨[Yg,Qa,Wi,WT,Qae,Yt,Qi,YM,Jh,Y7,Yi,Jw,Uv,Ya3,Zu0,YR],[8,29,41,16,8,192,32,74,28,8,112,41,41,66,20,112]⟩,⟨[Ya,Qa,Yw,Y2,Yb,Yc,Y0,Bt,QaS,YE,Jl,BN,QfW,Qbe,Yj],[4,20,108,11,12,56,11,4,29,40,12,8,24,20,64]⟩,⟨[Ya,Qa,Y2,Yb,Jg,Yc,Y0,Rw,QfW,QdT,YE,Je,Up,Yj,YcB],[4,186,36,4,50,56,36,36,112,130,36,32,15,56,93]⟩,⟨[Ya,Qa,Wi,QcQ,Y2,Yb,Yc,Y0,Bt,QfW,QdT,YE,Je,BS,Yj,YcB],[1,72,13,5,14,1,14,14,28,120,12,19,8,9,34,27]⟩,⟨[Zc,Qae,Jx,Yae,Yk,Yi,QfW,QdT,Y9,Ry,YdE,Yaf,Yv,Yqw,BX],[4,2,2,2,3,3,12,6,4,3,6,2,3,6,6]⟩]
private theorem YrR:FQ.allOk 15 YsM=true:=by decide +kernel
private abbrev YsN:List FQ.C:=[⟨[Zc,Qae,Yae,Yk,Yi,QfW,QdT,Y9,Ry,J8,Rf,Yv,BX,YqL,YqM],[20,14,10,3,3,12,6,20,3,8,14,3,6,6,6]⟩,⟨[Yd,Zc,Qc0,QB,Qed,YaF,Yo,Yk,YO,YqY,J8,Rs,Rx,Yeb,YhQ],[7,382,72,228,254,328,143,50,382,328,261,219,196,93,100]⟩,⟨[Zc,Qae,Jx,Yae,Yk,Yi,QfW,QdT,Y9,Ry,Yaf,Yv,BX,YqZ,Yq0],[4,2,2,2,3,3,12,6,4,3,2,3,6,6,6]⟩,⟨[Zc,Qc0,Qae,Jx,Yae,Yk,Yi,QfW,Y9,Ry,Yah,Yaf,Yv,BX,Yq3],[4,6,2,2,2,3,3,12,4,3,6,2,3,6,6]⟩,⟨[Zc,Qae,Jx,Yae,Yk,Yi,QfW,QdT,Y9,Ry,Yaf,Yv,BX,YhU,Yq6],[4,2,2,2,3,3,12,6,4,3,2,3,6,6,6]⟩,⟨[Ys,Qa,Y1,Jj,Be,YV,Y5,YhY,QgB,Qbe,YhZ,Jt,BX,Yh0,Yrk,Yrl],[2,200,28,22,10,15,13,7,2,42,2,47,56,28,14,2]⟩,⟨[Ye,Qa,Qv,Qm1,YN,Ym,BD,YI,Kn,QjV,BF,B4,QfW,QDH,Ybf,Ut],[8,168,64,40,253,8,29,28,7,16,64,92,58,116,8,260]⟩,⟨[Ye,Qa,Jj,Qv,Qm1,YN,Ym,BD,YI,Un,BF,B4,QfW,QDH,Ybf,Ydp],[1,32,16,44,52,18,1,19,36,18,8,44,38,76,19,47]⟩,⟨[Ya,Qa,Qe,QB,QcQ,Yp,Y2,Yb,YF,YA,Ybh,QdT,Y9,Je,K6],[7,24,2,28,26,168,56,7,1,2,56,16,56,28,196]⟩,⟨[Ya,Qa,Zc,QB,YG,Yw,Y2,Yb,YA,Yc,Y0,QdT,YE,Je,Jf,Qy4],[2,76,9,8,2,24,3,2,2,28,3,4,12,8,24,28]⟩,⟨[Ya,Qe,Wi,QB,Yp,YU,Yb,Jg,YF,YA,Bv,QaS,Wz,JE,Qjy],[7,4,4,98,49,98,7,17,2,4,49,4,39,98,14]⟩,⟨[Ys,Qa,Qae,Be,Yt,YD,YV,Jr,YL,Uh,UW,QfW,YdN,JN,Yrv],[6,14,2,28,16,146,18,16,3,18,15,36,20,84,6]⟩,⟨[Ya,Qa,Qe,Wi,WT,QB,YG,Qd,Yp,Y2,JV,Ybh,YdT,QsN],[2,21,16,1,4,4,10,26,30,1,4,1,2,36]⟩,⟨[Yg,Qa,Wi,Jx,Yt,Qi,YD,YM,Jh,WFf,Y7,Jw,QdT,Uv,Ya3,JN],[2,3,3,2,18,8,28,4,6,2,2,3,4,3,2,28]⟩,⟨[Yg,Qa,Wi,WT,Qae,Yt,Qi,YM,Jh,Y7,Yi,Jw,Uv,Ya3,Ug,YR],[8,29,41,16,8,192,32,74,28,8,122,41,41,66,20,122]⟩,⟨[Yg,Zc,WT,Qae,Qi,YD,QoN,YM,Yi,Jw,Y9,JZ,J5,Ybi,Yv,Yd8],[12,81,24,76,116,344,27,12,168,27,108,116,20,8,284,12]⟩,⟨[Qc0,QB,Qae,Qi,Y2,YM,Yl,Y0,YE,YhA,Qb6,Rf,Vq,Yj,YhU],[6,6,10,6,4,3,3,4,4,6,10,10,12,10,6]⟩,⟨[Yg,Qd,Qae,YS,QoN,JX,Br,KD,YO,Qfx,YcA,Vq],[1,10,3,9,3,2,1,3,3,2,12,7]⟩,⟨[Yg,Qd,Zc,Qae,YD,QoN,JX,Br,KD,YO,Qfx,YcA,Vq],[4,40,9,12,36,3,8,4,3,12,8,48,28]⟩,⟨[Yg,Qa,Wi,WT,Qae,Yt,Qi,YD,YM,Jh,Y7,Jw,Uv,J5,JN],[8,1,13,16,8,80,52,112,8,28,8,13,13,20,112]⟩,⟨[Ya,Wi,WT,QB,YG,Yh,J4,JQ,YA,Yc,Xc,Y0,YdT,ZY,J5,YZ],[6,88,12,12,40,177,44,1,6,84,12,44,6,33,34,96]⟩,⟨[Ye,Qa,Xk,Qv,Qm1,YN,YX,Ym,BD,YI,Kn,Yal,BF,QfW,QDH,Ut],[4,48,12,24,20,79,44,4,15,12,3,2,32,30,60,88]⟩,⟨[Ye,Qa,Xk,Qv,Qm1,YN,YX,Ym,BD,YI,Un,Yal,BF,QfW,QDH,Ut],[4,48,12,24,20,79,44,4,15,12,6,5,32,30,60,88]⟩,⟨[Qc,Jj,Ym,B3,Yiz,Yal,QgB,BF,YiA,Qap,Vq,YP,Ycm,YiB,YiC],[16,2,56,4,4,27,8,100,101,1,88,1,81,8,28]⟩,⟨[Ye,Qa,Qv,Qm1,YN,YX,Ym,BD,YI,Kn,Yal,QjV,BF,Ut,Yen],[4,48,24,20,79,44,4,15,12,3,2,12,32,88,30]⟩,⟨[Ye,Qa,Qv,Qm1,YN,YX,Ym,BD,YI,Un,Yal,QjV,BF,Ut,Yen],[4,48,24,20,79,44,4,15,12,6,5,12,32,88,30]⟩,⟨[Qae,Jx,Y2,Yk,Y0,QfW,QdT,YE,YiK,Qb6,Vq,Yj,KI,YiL,YiM],[4,2,4,3,4,12,6,4,3,22,12,22,15,3,6]⟩,⟨[Qc0,QB,Ja,Yae,Y2,Yo,Yk,Ybh,Y9,YiQ,RG,Vq,KI,YiR,YhQ],[8,16,2,34,6,12,4,6,6,24,1,86,3,8,8]⟩,⟨[Ys,Qa,Y1,Jj,Qv,Qae,YV,Y5,YhY,Ybd,YhW,WOX,W03,Yi8,Yi9],[2,272,100,64,152,10,36,34,25,84,84,120,107,70,68]⟩,⟨[Qa,Zc,Y1,Yk,Yey,QgB,QdT,KC,Yez,WOX,Qap,YP,Yeo,YhS,Yjf],[40,16,24,2,6,8,4,16,2,12,4,4,1,4,4]⟩,⟨[Ya,Qa,Zc,WT,QB,YG,Y2,Yb,Yc,Y0,Rw,YE,Je,J0,Qy4,YcM],[8,676,21,24,48,40,11,8,244,11,4,32,64,264,244,108]⟩,⟨[Ye,Qa,Y1,Yy,YN,Ym,B0,B3,YI,Un,ZY,Kw,Qj,Qap,YP,Yjt],[4,98,68,21,91,95,20,17,56,91,282,91,86,252,126,34]⟩]
private theorem YrS:FQ.allOk 15 YsN=true:=by decide +kernel
private abbrev YsO:List FQ.C:=[⟨[Ya,Qa,Zc,Y2,Yb,Y0,Bt,YE,Jl,BN,QfW,Up,R8,BL,Yj,BO],[2,228,69,5,6,5,2,74,6,4,12,11,54,43,4,56]⟩,⟨[Zc,Qc0,Qae,YM,Y7,Bv,Y9,Ry,Qfx,KG,Yjx,Vm,Rf,Ybi,Yv,BX],[13,1,18,2,1,1,13,2,2,12,2,18,16,3,16,12]⟩,⟨[Yd,Qa,Zc,WT,QoN,Yo,Yk,KD,YO,Yjy,Qfx,QM,RG,Rs,Yh8,Rx],[4,456,133,5,7,2,2,7,140,7,4,4,24,100,84,112]⟩,⟨[Ya,Qa,Qc0,QcQ,Y2,Yb,Yc,Y0,Bt,YE,Je,UK,QfW,Yj,Ya8],[2,172,49,64,19,2,28,19,57,19,16,55,208,32,54]⟩,⟨[Ya,Qa,Qc0,QcQ,Y2,Yb,Yc,Y0,Bt,YE,Je,BS,QfW,J0,Ybe,Ya8],[12,867,74,219,59,12,196,59,12,169,96,55,368,56,165,324]⟩,⟨[Ys,Qa,Xk,QB,Yt,YD,YL,Yi,Rg,Uh,UW,ZX,Qo,Us,Rl,BX],[8,156,12,50,98,98,25,84,42,12,17,50,50,20,80,56]⟩,⟨[Ya,Qa,Zc,WT,QB,YG,Y2,Yb,Yc,Y0,Bt,YE,Je,J0,Jf,Qy4],[2,172,7,6,12,10,3,2,60,3,2,10,16,64,54,64]⟩,⟨[Ya,Qa,Qe,Zc,WT,QB,QcQ,Yw,Y2,Yb,YF,YA,Ybh,Y9,Je,K6],[7,24,2,42,16,28,26,168,14,7,1,2,14,56,28,196]⟩,⟨[Ys,Qd,Xk,Qk,Qg,Ql,YS,Qc,B8,YV,Y5,BA,JB,Qo,Yjz,B6],[7,30,2,19,11,31,31,2,74,4,3,6,10,31,37,74]⟩,⟨[Ya,Qa,Qe,Wi,Qc0,Qj,YG,Yp,YU,Yb,YF,Yx,YjG,Jq,Ybq,QfW],[5,50,4,80,26,26,23,35,70,5,2,70,15,80,35,130]⟩,⟨[Yg,Qa,Qd,Wi,Qj,Jx,YS,Qi,JX,YjK,YjL,JI,YjM,YjN,QfW,YeK],[4,26,20,105,59,16,72,92,4,42,22,99,96,3,28,80]⟩,⟨[Ya,Qa,Qe,Wi,Qj,Yf,Yp,Yb,Jg,YF,Yx,Bv,Jq,RS,QfW,YR],[20,190,16,455,249,44,420,20,92,8,280,154,329,63,196,280]⟩,⟨[Ya,Qa,Wi,Qc0,Yw,Y2,Yb,YA,Yc,Y0,BM,Je,BS,QfW,K6,Qfw],[16,1,53,20,372,5,16,20,104,5,4,48,24,136,240,52]⟩,⟨[Ya,Qa,Qe,Wi,YG,Yp,YU,Yb,Jh,YF,Bv,Jq,RS,QfW,Kv,JE],[10,36,16,52,42,90,60,50,17,8,30,46,3,44,40,140]⟩,⟨[Yg,Qa,Wi,WT,Qj,Jx,KM,Yt,Qi,YM,Jh,Yi,Jq,Qbe,QfW,Yap],[2,36,41,6,21,10,1,54,28,2,14,28,41,16,32,14]⟩,⟨[Yg,Qa,Wi,WT,Qj,Jx,KM,Yt,Qi,YM,Jh,Yi,Jq,JZ,QfW,Yap],[2,28,37,6,9,10,1,54,44,2,18,28,37,16,32,14]⟩,⟨[Yg,Qa,Wi,WT,Qj,Jx,KM,Yt,Qi,YM,Jh,Yi,Jq,Kp,QfW,Yap],[2,28,37,6,9,10,1,54,44,2,18,28,37,16,32,22]⟩,⟨[Yd,Wi,WT,Qj,Ja,Yu,Qi,YK,Yo,Yk,Yr,Bc,JI,JM,QM,QsN],[2,44,6,18,10,26,42,28,1,1,28,18,44,44,2,30]⟩,⟨[Ys,Qa,Xk,Qk,Be,Yt,Qc,Qw,YV,YL,Yi,Rg,Ya1,UW,Qo,Yv],[1,5,3,5,5,27,46,52,14,14,14,27,80,27,28,40]⟩,⟨[Ya,Qe,Wi,Qc0,QcQ,KM,Yp,Yb,YF,Yx,Jq,Ybq,Kv,QfW,Vq,KO],[10,22,221,142,39,47,174,80,11,140,221,139,70,606,38,69]⟩,⟨[Ya,Qe,Wi,Qc0,Yp,Yb,YF,Yx,Bv,Jq,RS,Kv,QfW,Vq,Yv,KO],[1,10,214,104,100,47,5,14,24,122,46,46,412,388,78,148]⟩,⟨[Ya,Qe,Wi,Qj,Yf,KM,Yp,YU,Yb,YF,YA,JV,Bv,Jq,Ycu,JE],[267,158,484,326,88,484,1844,3688,267,39,324,20,1844,922,438,3688]⟩,⟨[YC,Qe,Xk,Yp,JH,QGn,Ji,Yx,K9,Ya4,Bu,Ud,Vq,Qfw,YR],[10,80,4,84,70,59,16,76,42,42,76,17,80,4,76]⟩,⟨[Ya,Qa,Qe,Wi,WT,Yf,QcQ,Yp,Bf,Yb,YF,Yx,Yaj,Ba,Jf,YR],[10,263,8,67,13,62,46,131,67,10,4,140,67,3,79,140]⟩,⟨[Ye,Qg,YB,Xk,Yy,Jd,Ydf,JS,Ym,By,Jv,Bz,Yar,QM6,Qar,YZ],[10,22,280,119,122,39,35,35,80,70,11,140,70,219,258,140]⟩,⟨[Ye,Qg,Qv,Qo,YX,Ym,Jv,BD,Jc,UU,YI,Rz,QfW,Qfx,Vq,YP],[13,82,36,74,274,31,5,18,15,18,137,18,36,151,530,137]⟩,⟨[Ye,Qa,Qg,Y1,Xk,QB,Qm1,JT,Ym,Jv,Jc,YI,YaH,Ybx,JF,YP],[21,913,16,56,30,28,61,147,35,8,9,294,147,14,406,294]⟩,⟨[Ys,Xk,Qae,Yt,Qw,YD,Rc,Y5,Yi,UG,Yby,RB,Ybz,QWr,Vq,Yv],[22,78,86,62,156,532,24,78,308,66,166,21,83,156,226,224]⟩,⟨[Ys,Xk,Qae,Yt,Qw,YD,Rc,Y5,Yi,UG,Yby,Rg,Ybz,QWr,Vq,Yv],[11,39,43,31,78,266,12,39,154,33,83,21,52,78,113,112]⟩,⟨[Qe,Jj,Yp,JH,Ji,Yx,Rg,UW,ZX,Yki,Vq,J5,Yv,Ykj,YeY],[10,3,1,2,2,5,1,4,8,6,69,21,3,19,26]⟩,⟨[Yg,Qa,Wi,WT,Yt,Qi,YM,JY,Yi,Bv,Jq,JZ,Ry,QCj,Qjy],[2,18,18,11,54,44,16,10,28,36,18,44,14,44,33]⟩,⟨[Yg,Qa,Zc,WT,Qae,Qi,YD,YM,JY,Yi,Ykw,Y9,JZ,Ry,Yv],[2,6,18,8,6,16,54,2,4,28,9,18,16,9,44]⟩]
private theorem Ysc:FQ.allOk 15 YsO=true:=by decide +kernel
private abbrev YsP:List FQ.C:=[⟨[Ys,Xk,Qae,Qw,YD,Rc,Y5,Yi,Yby,RB,Ybz,Kp,UW,QWr,Vq,Yv],[22,78,86,156,594,24,78,308,135,21,83,132,35,156,226,224]⟩,⟨[Ys,Xk,Qae,Qw,YD,Rc,Y5,Yi,Yby,Rg,Ybz,Kp,UW,QWr,Vq,Yv],[22,78,86,156,594,24,78,308,135,42,104,132,35,156,226,224]⟩,⟨[Ya,Qa,Wi,Y2,Yb,Yc,Y0,Bt,Jl,BS,BN,QfW,Up,Ybe,Yj,YcB],[13,1081,443,123,37,182,123,332,38,160,24,1992,32,129,206,319]⟩,⟨[Ya,Wi,WT,QcQ,Yw,Y2,Yb,Yc,Y0,Bt,Jl,QfW,Ybe,Vq,KB,Yj],[4,1,4,60,148,1,4,56,1,4,8,8,40,99,40,64]⟩,⟨[Ys,Qg,Yt,YD,YV,YL,Yi,Rg,Uh,UW,ZX,Vq,Yv,Yky,YkA],[1,5,5,32,3,3,14,5,3,5,6,25,16,10,6]⟩,⟨[Ql,Jj,Qae,YV,YL,YkO,JB,YkP,YkQ,ZX,Qo,QfW,Qap,YhX,Vq,YP],[24,2,10,4,2,9,2,3,3,4,4,18,6,18,24,6]⟩,⟨[Ys,Qa,Xk,QB,Yt,YD,YL,Yi,Rg,Uh,UW,ZX,Qo,Us,Jt,Rl],[2,46,3,16,14,28,8,28,14,3,6,16,16,5,7,20]⟩,⟨[Ya,Wi,Qv,WT,QcQ,Yh,Yw,Yb,YkS,YA,Yc,Uq,Jk,Jl,QfW,Vq],[2,38,76,2,2,31,36,2,19,2,28,7,38,2,38,36]⟩,⟨[Yg,Qa,Wi,WT,Yt,Qi,YM,JY,Yi,Bv,Jq,JZ,Ry,Yv,Qjy],[2,18,18,11,54,88,38,10,28,36,18,88,36,44,33]⟩,⟨[Ye,Y1,Xk,Qk,Yy,Jd,YdM,JT,Ym,YI,UT,ZY,YkY,Ybx,Qar,YP],[2,216,35,24,29,10,26,13,58,28,13,128,2,54,320,28]⟩,⟨[Ya,Wi,Ql,Qv,Rm,Yb,YkZ,YA,KJ,QdT,Yee,Yk0,Yk1,YP,Yk2],[8,104,100,28,250,9,26,10,112,14,26,1,39,112,52]⟩,⟨[Ye,Y1,Xk,Yy,Qm1,Jd,YN,JT,Ym,YI,UT,QCj,YaS,Ybx,Qar,YP],[4,72,32,20,9,11,90,45,22,56,45,104,68,18,81,56]⟩,⟨[Ya,Wi,Qc0,Yw,Y2,Yb,Yc,Y0,Rw,QfW,Je,UK,Qo,Qar,Yj,Yfd],[12,21,8,260,21,12,168,21,28,104,96,44,64,189,80,20]⟩,⟨[Ya,Wi,Qc0,QcQ,Yw,Y2,Yb,Yc,Y0,Bt,QfW,Je,UK,Qar,Yj],[4,11,28,20,108,11,4,56,11,44,136,32,40,31,64]⟩,⟨[Ya,Wi,Qc0,QcQ,Yw,Y2,Yb,Yc,Y0,Rw,QfW,Je,UK,Qo,Qar,Yfe],[1,3,4,20,10,3,1,14,3,4,22,8,7,17,47,5]⟩,⟨[Ya,Wi,Qc0,QcQ,Y2,Yb,Yc,Y0,Bt,QfW,Je,UK,Qo,Qar,Yj,Yfe],[2,19,68,172,19,2,28,19,76,284,16,74,54,191,32,54]⟩,⟨[Ya,Zc,WT,QB,QcQ,Y2,Yb,YA,Yc,Y0,YE,Je,J0,Qo,Qar,Qd],[4,21,8,16,4,7,4,4,100,7,28,16,88,96,296,100]⟩,⟨[YC,YB,Xk,Yy,QcQ,Jy,Yh,Qw,JH,Yc,YaO,YaL,KK,Rh,Qar,Yj],[4,72,77,65,9,11,90,284,130,56,90,284,108,18,81,160]⟩,⟨[Ya,Wi,YG,R0,Yw,Y2,Yb,Yc,Y0,QfW,QdT,Je,Yfi,Qar,Qfq,Yj],[4,11,36,44,100,11,4,56,11,144,96,32,8,11,168,56]⟩,⟨[Ya,Wi,Qc0,Yh,Y2,Yb,Yc,Y0,Rw,QfW,Je,UK,Qar,UD,Yj,Yfd],[6,51,4,162,51,6,84,51,14,52,48,22,39,32,72,10]⟩,⟨[Ya,Qe,Wi,Qc0,YG,KM,Yp,Yb,YF,YA,Yx,QfW,Jq,Ybq,Kv,Qar],[16,34,188,118,51,20,168,128,17,3,224,528,188,112,112,154]⟩,⟨[Ya,Zc,WT,Yf,Y2,Yb,Jg,Yc,Y0,QCj,YE,Je,QM6,Qo,Qar,Yj],[1,27,88,27,9,1,5,14,9,8,36,8,111,27,54,14]⟩,⟨[Ys,Qae,Yt,YL,Yi,Rg,QCj,QUd,Kp,YbB,UW,ZX,KG,Qar,Ylm],[1,5,27,19,74,27,80,7,82,10,18,38,120,5,38]⟩,⟨[Ye,Qg,YB,QB,Qk,Qe,JS,Ym,Jv,Jc,Bz,QjV,Yar,Ylo,Qar],[57,26,152,76,338,1102,1102,95,13,68,798,64,38,798,1384]⟩,⟨[Ya,Wi,YG,R0,Yw,Y2,Yb,YA,Yc,Y0,QfW,QdT,Yfi,Qar,Qfq,Yj],[4,11,20,44,68,11,4,8,56,11,176,96,16,11,184,56]⟩,⟨[Ya,Wi,Qc0,QcQ,Yw,Y2,Yb,Yc,Y0,QfW,Je,BS,J0,Jf,Qar,Qiz],[8,81,56,40,108,9,8,144,9,224,64,36,64,108,337,16]⟩,⟨[Ya,Zc,WT,Yf,YG,Y2,Yb,Yc,Y0,QCj,YE,Je,QM6,Qo,Qar,Yj],[1,27,98,32,5,9,1,14,9,8,36,8,126,27,54,14]⟩,⟨[Ya,Zc,WT,Yw,Y2,Yb,Yc,Y0,QCj,YE,Je,Ud,Wz,Qo,Qar,Yj],[4,27,8,108,9,4,56,9,32,36,32,10,8,10,20,56]⟩,⟨[Ya,Wi,YB,WT,Qj,YG,Yh,Yc,Kb,Rk,QCj,Jk,BN,YcY,Qar,Yj],[1,10,68,3,14,5,10,14,3,35,6,10,14,17,64,14]⟩,⟨[Ya,Qe,Wi,Yf,Yp,YU,Bf,Yb,Jh,QGn,YF,YA,Yaj,Wz,Bq,JE],[171,54,362,230,999,2548,362,171,275,44,27,207,362,186,308,2548]⟩,⟨[Wi,Y1,YcF,Yam,YcG,YI,Yc4,QaS,YlL,YlM,Jf,Xc,Ky,Ke],[10,4,4,2,1,4,2,8,1,1,2,5,8,2]⟩,⟨[Wi,Y1,WT,QB,Yf,Kd,Yam,Yl,Yc4,QaS,Yft,Yfu,YbC,Xc,Qbe,Ke],[6,12,4,16,4,4,2,1,2,4,5,3,4,2,7,10]⟩]
private theorem YrY:FQ.allOk 15 YsP=true:=by decide +kernel
private abbrev YsQ:List FQ.C:=[⟨[YC,Qa,Qe,Xk,QB,Yy,QcQ,Yp,Bw,Ji,Jo,Yx,Rg,J9,Jf,YR],[84,961,314,573,1960,469,295,980,17,56,13,952,980,28,490,952]⟩,⟨[Yg,Qd,Wi,Zc,Yf,YS,Qi,Jz,WFf,JW,Y7,Y3,QdT,JL,Qfq,Jb],[38,4,4,4,328,285,76,285,570,2,47,532,1064,38,1350,532]⟩,⟨[Yg,Qa,Wi,Qae,Yt,Qi,Bf,Jh,JY,Yi,Qbe,Jw,QdT,J2,Jt,YR],[2,72,12,6,33,4,6,9,4,28,12,6,8,2,21,28]⟩,⟨[Yg,Qa,Wi,Qae,Yt,Qi,Bf,Jh,JY,Yi,Br,Jw,QdT,J2,Jt,YR],[2,42,18,6,45,16,9,9,4,28,6,9,8,8,9,28]⟩,⟨[Yg,Wi,Qae,Yt,Qi,YD,Bf,YM,Jh,WFf,Y7,Yaq,QdT,Uv,Ug,JN],[6,10,6,13,24,92,10,6,13,39,6,16,12,6,16,92]⟩,⟨[Yg,Qa,Wi,WT,Qae,Yt,Qi,YD,Bf,YM,Jh,Y7,Jw,Uv,Ug,JN],[16,2,26,32,16,140,64,244,5,16,56,16,21,16,40,244]⟩,⟨[YC,Qa,Qe,Qv,Yp,QM,Jr,QGn,Bw,YaK,Ji,Jo,J9,QfW,Qg,Qfq],[6,32,24,44,1,36,1,88,2,11,4,6,2,22,136,12]⟩,⟨[YC,Qe,Yp,JH,QGn,Ji,Yx,K9,Ya4,Bu,ZX,Vq,Qbe,YR],[1,10,6,5,3,2,6,3,3,6,2,7,3,6]⟩,⟨[YC,Y1,Yy,Qw,Rm,JH,QpI,RY,Ygc,KJ,Xc,Ymc,YfC,Ymd,QfW,YP],[4,24,10,48,102,38,32,20,23,56,100,29,5,29,46,104]⟩,⟨[Wi,WT,Qv,Yf,Kh,KP,Ymh,YbG,QaS,YbD,YbE,Yau,QfW,Xc,KQ,ZX],[12,5,8,5,2,1,2,1,11,2,2,2,4,2,4,6]⟩,⟨[Ys,Qa,Xk,Qae,Yt,YD,YfI,YL,Qbe,YbB,YfK,J9,QfW,Qo,Ug,JN],[4,20,10,20,38,70,38,3,24,2,2,1,8,6,36,74]⟩,⟨[Ys,Qa,Xk,QB,Qae,Yt,YD,Jr,YL,UG,YbB,Ymk,J9,Qo,Ug,JN],[14,6,30,36,70,64,314,64,13,42,12,30,43,26,116,254]⟩,⟨[YC,Qa,Qe,Qd,Yp,YU,JH,Jr,RY,Ji,Xc,QfW,QjV,YbB,YfK,JE],[6,30,10,55,70,74,4,15,28,2,40,20,20,9,1,76]⟩,⟨[Wi,Y1,WT,QB,Yf,Kd,Yam,Yl,Yc4,Ymq,Yft,Yfu,YbC,Xc,Qbe,Ke],[6,32,8,32,10,7,4,2,4,1,12,8,10,4,15,24]⟩,⟨[Yg,Qa,Wi,WT,Yf,Qae,Yt,YD,Jh,Yg2,Qbe,RS,YfL,J2,Ug,JN],[4,6,2,12,2,20,24,84,11,14,24,1,4,4,40,76]⟩,⟨[Yg,Wi,WT,Qae,Yt,YD,Jh,JY,Y7,Br,QaS,RS,YfL,J2,Ug,JN],[20,64,34,48,50,472,67,28,6,48,30,17,68,68,112,336]⟩,⟨[Yg,Wi,WT,Yf,Yt,Qi,YD,Bf,YM,Jh,Y7,Yaj,QaS,Uv,Ug,JN],[56,184,91,158,426,168,876,123,56,96,70,165,61,42,184,876]⟩,⟨[Ye,Qv,Qm1,YN,YX,Bb,Yc5,B0,BD,Jc,Ul,QjV,Rz,Yc8,QfW,B7],[6,32,4,33,114,9,24,6,1,5,8,16,1,15,2,84]⟩,⟨[Ya,Qe,Wi,Qj,Yf,Yp,YU,Yb,Jh,QlZ,YF,YA,Yx,Bv,Kv,YfQ],[42,52,147,77,16,386,220,226,55,18,26,46,588,184,184,147]⟩,⟨[Ya,Qe,Wi,Qj,Yf,YG,Yp,YU,Yb,YF,YA,Yx,Bv,Ycu,Kv,YfQ],[8,10,16,6,10,7,72,48,40,5,7,112,56,12,32,28]⟩,⟨[Ya,Qe,Wi,Qj,Yf,Yp,YU,Yb,Jh,YF,YA,JV,Bv,Ycu,Yda,JE],[267,158,484,326,88,1844,3688,267,484,39,324,20,876,438,922,3688]⟩,⟨[Ye,Qa,Qk,Yy,QM,YN,JT,Ym,Bb,QlZ,B3,Jc,YI,Ydj,WOX,Vm],[2,48,29,5,6,21,7,2,7,1,21,4,28,7,42,84]⟩,⟨[Yg,Qa,WT,Jx,Yt,Qi,YD,QoN,JY,Yi,Qbe,Jw,Y9,J2,Yv,Qfw],[1,3,4,3,9,2,18,3,2,14,6,3,3,1,16,3]⟩,⟨[Yg,Qa,Zc,WT,Qae,Qi,YD,QoN,JY,Yi,Br,Jw,Y9,J2,Yv],[4,12,27,16,12,32,108,9,8,56,12,9,36,16,88]⟩,⟨[Yg,Qa,Wi,Yf,Jx,Yt,Qi,QlZ,Y7,Yi,Bv,Jq,Ry,J2,Us,Yv],[18,7,112,78,28,382,576,105,27,252,270,112,270,288,23,288]⟩,⟨[Wi,YB,WT,Jx,YcC,JY,Yk,Jk,YmH,YmI,Yah,Qz5,Yaf,Yj],[8,24,4,10,8,8,1,8,1,1,2,20,9,2]⟩,⟨[Ys,Qa,YB,Xk,Be,Qw,Rn,Y5,Kr,Qbe,KK,YbA,Uz,QbF,Yj,UA],[1,12,4,9,5,4,26,2,14,6,1,1,4,12,14,5]⟩,⟨[Ys,Qa,YB,Xk,Be,Qw,Rn,Y5,Kr,UG,KK,YbA,Uz,QbF,Yj,UA],[1,12,4,12,5,4,26,2,14,3,1,1,4,18,14,8]⟩,⟨[YmJ,Qa,Zc,WT,YD,QoN,JY,Yi,Qbe,Jw,Y9,ZY,Jt,YmK,Yv,UA],[4,96,27,22,76,9,20,56,24,9,36,5,32,5,56,4]⟩,⟨[Ys,Qa,YB,Qk,Qg,Qc,YL,JB,Kr,KK,YbA,ZX,Jf,Qap,Ri,Yj],[1,122,72,77,7,6,37,3,18,18,18,74,54,8,20,18]⟩,⟨[Ys,Qa,Jj,Qk,Yt,Rc,YL,Yi,Rg,UW,ZX,Yde,Yv,Ym2,Ydd,Ym3],[6,54,2,10,144,30,50,84,144,44,100,18,4,208,139,100]⟩,⟨[Yg,Qa,Wi,Yf,Yt,Qi,JY,Yi,Bv,Jq,Yap,Ym5,Yde,Yv,YfX,YbM],[10,108,56,38,240,388,50,140,184,56,194,10,30,228,68,127]⟩]
private theorem Yr3:FQ.allOk 15 YsQ=true:=by decide +kernel
private abbrev YsR:List FQ.C:=[⟨[Ye,Y1,Yy,YN,B0,B3,YI,Un,BF,Yc8,WOX,Qz5,QDH,Yf0,Ydd,Yf1],[2,80,20,74,10,18,28,74,88,2,36,240,8,38,31,120]⟩,⟨[YC,Qe,Yq,Xk,Jy,Yp,YU,Jr,Ji,Jo,Yx,Yai,ZX,QCj,QbF,Yc9],[4,25,25,3,3,6,48,6,5,3,36,1,5,25,3,12]⟩,⟨[Ye,Qa,Y1,Xk,Qv,QM,YN,YX,Ym,Bb,B3,Jc,Yc8,WOX,B7,Qw],[4,14,20,3,6,16,14,62,6,14,5,9,3,10,56,5]⟩,⟨[Ye,Qa,Y1,Qv,Jd,Qg,YN,Ym,Bb,B3,YI,ZY,Rz,WOX,Qfw,Ke],[1,54,24,2,5,14,21,2,7,5,14,10,1,10,6,14]⟩,⟨[Ye,Qa,Y1,Qv,Jd,YN,Qo,Ym,Bb,B3,YI,BF,Rz,WOX,Qfw,Ke],[1,82,52,30,5,14,18,2,14,12,14,28,1,24,6,42]⟩,⟨[YC,Qa,YB,Jj,Jy,Yh,Qw,Yw,JH,By,Yc,Ynu,Rh,Xc,Qfw,Yj],[1,38,20,8,5,2,10,20,6,2,14,5,5,18,22,16]⟩,⟨[Qa,Zc,Y1,Kd,Yk,Yey,QgB,QdT,KC,Yez,Qap,YP,Yet,YnC,YnD],[14,10,8,2,3,2,12,6,10,3,6,6,6,4,6]⟩,⟨[Ya,Qa,Zc,WT,QB,YG,Yw,Y2,Yb,YA,Yc,Y0,YE,Je,Jf,Qy4],[2,76,9,4,8,2,24,3,2,2,28,3,12,8,24,28]⟩,⟨[Yg,Wi,Yq,WT,Qae,Yt,Qi,YD,YM,Yi,Ba,Jq,JZ,J5,QCj,Qiz],[1,35,26,2,5,13,74,14,1,14,22,35,74,66,26,2]⟩,⟨[Yg,Qa,Wi,Qc0,Qae,Yt,Qi,YD,YM,Yi,Bv,Jq,JZ,Ybq,Qiz],[2,25,15,29,10,26,16,28,2,28,11,15,16,11,48]⟩,⟨[Yg,Qa,Wi,Qc0,Yt,Qi,YD,YM,JY,Yi,Bv,Jq,JZ,RS,J5,Qiz],[9,29,95,69,117,138,126,9,45,126,88,51,138,22,66,149]⟩,⟨[Ya,Qa,Qe,Wi,Qc0,Qc,Yp,YU,Yb,YF,Bv,RS,Qiz,BL,YnN,JE],[30,418,24,46,126,120,81,420,30,12,140,35,220,129,24,420]⟩,⟨[Ya,Qa,Qe,Wi,Qc0,Qj,Qc,Yp,YU,Yb,YF,Bv,RS,Qiz,BL,JE],[30,370,24,70,126,24,72,105,420,30,12,140,35,220,105,420]⟩,⟨[Yg,Qa,Wi,Qc0,Yf,Yt,Qi,YM,Yi,Bv,Jq,Kp,Yap,Qiz,Kq,Yv],[2,33,13,17,5,49,88,2,28,36,13,16,44,56,5,44]⟩,⟨[Ye,Qa,Y1,Qv,Jd,Qg,YN,YX,Ym,Bb,B3,ZY,Rz,WOX,Qfw,B7],[2,52,20,4,10,14,21,28,4,7,3,20,2,6,12,28]⟩,⟨[Ye,Qa,Y1,Xk,Qv,Jd,YN,YX,Ym,Bb,B3,BF,WOX,Qfw,B7],[2,24,12,4,16,10,7,44,2,7,3,16,6,4,28]⟩]
private theorem Yss:FQ.allOk 15 YsR=true:=by decide +kernel
private abbrev YsS:List FQ.C:=[⟨[YC,Qe,Yq,Yp,JH,QGn,Ji,Yx,BG,Ycd,Bu,Ydx,Ud,YoI,Vq,QlK],[2,20,4,16,12,4,4,24,8,8,14,1,3,24,20,4]⟩,⟨[Yd,Qa,Wi,WT,Qed,Yu,Qi,J1,Yl,Yr,Bo,UV,B5,Ru,QgY,J8,Jb],[3,94,21,9,15,50,18,21,1,42,1,25,5,4,2,31,42]⟩,⟨[Yd,Qa,Wi,WT,Qed,Yu,Qi,YK,J1,Yl,Bo,UV,B5,Ru,QgY,J8,J3],[6,55,21,18,30,44,36,84,21,16,16,22,38,1,32,34,84]⟩,⟨[Yd,Wi,WT,Qed,Yu,Qi,J1,Yl,Yr,JD,B5,Ru,BU,QgY,Vq,QsN,Jb],[4,46,12,20,108,32,19,18,56,27,40,8,18,36,14,8,56]⟩,⟨[Yd,Wi,WT,Qed,Yu,Qi,YK,J1,Yl,JD,B5,Ru,BU,QgY,Vq,QsN,J3],[4,18,12,20,52,32,56,5,18,13,40,8,18,36,42,8,56]⟩,⟨[Yd,Wi,Yq,Qed,Qi,JJ,Yo,Yl,Yho,Re,Ru,Yd0,QgY,Wz,Qar,Yqc,YR],[5,170,540,25,256,170,59,54,70,207,37,135,108,30,519,49,119]⟩,⟨[Yd,Wi,WT,Qed,Yu,Qi,J1,Yo,Jz,Yl,Yr,JD,Ru,QgY,Wz,Qar,Jb],[20,185,4,100,540,232,68,38,72,18,280,117,49,36,112,213,280]⟩,⟨[Yd,Wi,Qed,Ql,Yu,Qi,YK,J1,Yo,Yl,Y4,Re,Ru,QgY,Wz,Qar,J3],[2,7,2,20,20,16,28,7,4,2,2,10,3,4,8,1,28]⟩,⟨[Yd,Wi,WT,Qed,Yu,Qi,J1,Yo,Jz,Yl,JD,Ru,QgY,Wz,Vbe,Qar,J3],[20,185,4,100,540,232,68,38,72,18,117,49,36,112,280,213,280]⟩,⟨[Yd,Qa,Wi,WT,Yf,Qed,Yu,J1,Yo,Jz,Yl,Yr,JD,UC,BU,QgY,Jb],[4,42,46,6,8,20,108,23,16,16,6,56,23,14,6,12,112]⟩,⟨[Yd,Wi,WT,Qed,Yu,Qi,YK,Yl,Yr,Bo,JD,Bc,Ru,QgY,J8,Qar,Ygb],[20,23,60,100,16,120,304,14,304,14,23,76,23,28,220,555,48]⟩,⟨[Yd,Wi,Zc,Yf,Qed,Qi,YK,QdI,Yo,Yl,Yr,JD,JM,Wz,Yz,Ydl,UH],[2,68,52,14,10,108,54,16,32,16,21,16,76,40,97,32,14]⟩,⟨[Ye,Qg,YB,Xk,Yy,Qm1,JS,UI,YJ,Ym,Jv,YaJ,Bz,YbW,Ygg,Yj,BE],[100,80,304,130,832,460,1764,260,882,100,40,171,1400,882,247,2388,342]⟩,⟨[Ya,Wi,Qv,WT,R0,Yh,Yw,JQ,JG,Yc,RC,Jk,Je,UK,YbZ,BE,Vq],[4,10,64,6,5,24,80,11,16,56,4,30,24,6,20,32,14]⟩,⟨[Ye,Qg,YB,Jj,QB,JS,UI,Ym,Jv,YaJ,YaO,Ygg,Yj,BE,U3,Qar,Yob],[40,32,944,488,1200,600,4,40,16,65,600,301,4,130,184,1772,1120]⟩,⟨[Yd,Zc,QB,Yq,WT,Yu,YaF,Yo,Yk,QDI,YO,YaQ,Qbe,YaP,UE,Ydt,UH],[2,66,188,188,6,108,70,29,29,70,66,70,124,87,10,29,56]⟩,⟨[Ys,Yy,Qae,Yt,QoN,YL,Yi,UG,Yoh,QDI,QUd,R3,Qj,Yv,YbX,Qar,YbY],[10,36,50,270,81,18,140,8,81,44,79,44,128,140,54,122,18]⟩,⟨[Yd,Wi,Zc,YH,WT,Yu,YK,Yl,Bo,B5,JU,QgY,Yz,YaP,UE,YaR,UH],[1,36,36,4,3,22,4,3,3,35,1,20,4,11,5,3,28]⟩,⟨[Yd,Wi,Zc,Qc0,YK,Yo,Yl,Ydv,Yoq,K3,Yor,QfK,QgY,Yz,UE,YaR,UH],[8,356,92,240,216,50,33,215,298,148,132,1074,99,68,40,33,224]⟩,⟨[Ye,Y1,Xk,QB,Yy,Qm1,YN,YX,JT,Ym,Ygr,YI,Ydj,YaS,Um,YP,BE],[4,16,14,32,48,20,92,12,46,4,9,56,46,32,13,108,18]⟩,⟨[Ys,Qd,Yq,Yy,Qw,YW,YV,QpI,BY,Y5,BA,JB,Yi,YaN,R2,QWr,Yv],[6849,69832,143172,11062,21054,56404,10543,3900,751,17360,13666,4957,41222,56404,35793,34720,184394]⟩,⟨[Qa,Qg,Zc,YB,Qc0,Yb,JQ,UP,YoC,BM,QfW,YE,BN,YoD,Yj,QR,KZ],[28,8,13,84,1,3,12,21,2,1,4,13,3,10,16,42,33]⟩,⟨[Ye,Qa,Qg,Xk,QB,JS,UI,Jv,YaJ,Bz,Ul,Yf4,QfK,K5,Qz5,Xc,YoE],[5,110,2,12,20,20,70,1,21,70,5,10,42,16,84,56,35]⟩,⟨[Yd,Zc,Qed,Qi,QdI,Yo,BH,Yl,Y4,Yr,JD,YO,QgY,Wz,Yz,Rs,Vq],[1,21,8,28,7,15,26,14,9,14,7,28,28,14,14,65,48]⟩,⟨[Ya,Qa,YB,Qc0,Yf,UP,Yc,Kb,RC,QfW,Je,BS,J0,QR,Qnm,J5,BL],[20,1474,196,218,10,49,576,52,72,992,16,144,592,98,288,882,491]⟩,⟨[Yg,Qa,Zc,WT,Qae,Yt,Qi,QoN,Yi,Br,Jw,YgA,Y9,Ycf,Wz,Yv],[1,5,2,2,5,27,8,7,14,3,7,4,9,4,2,22]⟩,⟨[Yd,Yf,Yu,Qi,YK,Yo,QlZ,Kt,Yl,Yr,UQ,JI,JM,Ydz,U7,QgY,Yz],[4,4,58,152,30,63,16,20,1,56,58,20,150,20,58,2,90]⟩,⟨[Yd,Yf,Yu,Qi,YK,Yo,QlZ,Kt,Yl,Yr,UQ,JI,JM,Ydz,YdA,QgY,Yz],[4,4,58,152,30,5,16,20,1,56,58,20,34,20,58,2,90]⟩,⟨[Yd,Wi,Yf,Ja,Yu,Qi,QlZ,Kt,Yl,Yr,B5,UQ,JI,K3,YdA,QgY,Yz],[7,70,27,35,189,286,48,10,3,98,10,119,70,42,140,6,140]⟩,⟨[Yd,Qa,Wi,Yf,Yu,Qi,Yo,BH,Yl,Yr,UQ,JI,U7,QgY,Wz,YdB],[7,338,30,22,79,66,89,35,33,98,49,30,49,66,121,110]⟩,⟨[Yd,Qa,Wi,Yf,Yu,Qi,Yo,BH,Yl,Yr,UQ,JI,K3,YdA,QgY,Wz,Yz],[9,26,70,44,243,462,20,45,11,126,173,70,94,220,22,187,220]⟩,⟨[Ya,Zc,YB,Qj,Qc,Yw,Yb,UP,Yc,RC,BM,QLc,Je,Ycl,Qar,Ycm,YoR],[6,38,64,16,34,146,3,16,64,3,32,20,82,38,142,40,32]⟩]
private theorem Ysd:FQ.allOk 16 YsS=true:=by decide +kernel
private abbrev YsT:List FQ.C:=[⟨[Yd,WT,Qj,Ja,Yu,QlZ,Yk,Yr,UQ,JI,K3,U7,Qfx,Qnm,YdE,Ycn],[2,34,75,10,51,19,22,28,14,37,12,20,44,37,44,3]⟩,⟨[Ya,Wi,Zc,Qv,WT,R0,Yh,Yw,Yb,JG,YA,Yc,RC,BM,UK,K6,YgP],[68,184,184,92,48,131,235,1300,12,23,108,604,56,254,48,696,46]⟩,⟨[Ya,Wi,Zc,Qv,WT,Yf,Yh,Yw,Yb,JG,YA,Yc,BM,BS,BN,K6,YgP],[268,1736,1378,868,126,232,569,5228,300,217,552,2212,748,179,32,3080,434]⟩,⟨[Ya,Wi,WT,Yh,JA,Yb,JG,Yc,BB,Xc,Bx,Ud,Wz,BE,QgB,Qap,YZ],[2,36,4,50,36,2,13,28,36,16,22,5,4,26,36,22,28]⟩,⟨[Ya,Wi,Zc,WT,QR,QcQ,QM,JA,Yb,Yc,BB,Y6,Bx,Wz,QgB,Qap,YZ],[1,103,40,2,116,5,108,63,1,14,63,116,27,2,108,126,130]⟩,⟨[Ya,Qa,Wi,WT,Yf,Qe,Yh,JA,Yb,JG,Yc,BB,Xc,Ud,BE,Qz5,YZ],[4,40,28,14,2,67,123,28,4,5,56,28,32,10,10,20,56]⟩,⟨[Ya,Wi,Qv,WT,QcQ,Yh,JA,Yb,JG,Yc,BB,Xc,ZY,Wz,BE,QsM,YZ],[1,7,4,2,5,36,7,1,1,14,7,8,8,2,2,22,14]⟩,⟨[Ya,Wi,Qv,WT,QcQ,Yh,Yw,JA,Yb,JG,BB,Xc,Bx,ZY,Wz,BE,Bd],[6,44,20,12,30,88,84,44,6,28,44,48,23,5,12,56,84]⟩,⟨[Ya,Wi,Qv,QcQ,Yh,Yw,JA,Yb,JQ,Yo6,JG,BB,Jl,Wz,BE,Bd],[2,2,12,10,13,44,2,2,1,8,3,2,4,4,6,28]⟩,⟨[Yg,Qa,Qd,Wi,Qae,YS,J1,JX,Y3,Br,UV,Qfx,Jt,Jb],[1,2,10,3,3,6,3,2,6,1,3,2,3,6]⟩,⟨[Yg,Qa,Qd,Wi,Qae,YS,J1,QdI,JX,Br,UV,Qfx,Jt,B6],[2,1,20,3,6,12,3,3,4,2,6,4,6,12]⟩,⟨[Yd,Qa,Wi,WT,Qed,Yu,Qi,J1,Yo,Yk,Yr,UV,Bc,JM,QM,J8,Jb],[4,164,30,12,20,55,24,30,2,2,56,30,5,28,4,53,56]⟩,⟨[Ya,Qa,Wi,Qv,WT,QcQ,Yh,JA,Yb,JG,Yc,BB,Xc,Jf,Wz,BE,YZ],[1,44,7,4,2,5,14,7,1,1,14,7,8,14,2,2,14]⟩,⟨[Yg,Qa,Wi,WT,QR,Qae,Yt,Bf,YM,Yi,Ra,JZ,YgX,Jt,Wz,YR],[1,32,9,2,8,5,18,9,1,14,9,8,4,9,2,22]⟩,⟨[YC,Xk,QcQ,Yh,Qw,Yw,YJ,JH,RK,Yc,YdK,YaL,Yb6,Jf,Qj,BE,Yj],[12,24,60,216,96,92,108,12,23,168,108,96,23,16,24,46,356]⟩,⟨[Ye,Xk,QB,Qm1,YN,YX,JT,Ym,Ygr,YI,UT,YaS,Um,JF,Qj,BE,YP],[12,24,96,60,216,92,108,12,23,168,108,96,23,16,24,46,260]⟩,⟨[Ya,Qa,Wi,Qv,WT,QcQ,Yh,Yw,JA,Yb,Jg,JG,BB,Xc,Jf,BE,Bd],[4,84,14,44,16,12,28,56,14,4,8,11,14,32,35,22,56]⟩,⟨[Ya,Qa,Wi,YB,Yh,JA,Yb,Jg,UP,Yc,YhN,BB,Xc,Bq,QR,YZ,YdL],[30,796,326,252,652,326,30,150,63,652,70,256,240,464,126,652,95]⟩,⟨[Ya,Qa,Wi,YB,Qc0,QcQ,Yh,QM,JA,Yb,Jg,UP,Yc,BB,Jl,QR,YZ],[5,78,63,36,8,15,126,72,63,5,10,9,70,63,28,18,182]⟩,⟨[Ya,Qa,Wi,YB,QcQ,Yh,JA,Yb,Jg,UP,Yc,BB,QdT,Xc,Bq,QR,YZ],[5,78,63,36,15,126,63,5,10,9,126,63,20,40,112,18,126]⟩,⟨[YC,Qa,Qe,Yq,Xk,Jy,Yp,Qw,YW,JH,Ji,Jo,Yx,BG,Ycd,Ydx,Yv],[4,26,10,36,6,6,72,10,33,2,2,3,48,36,3,9,84]⟩,⟨[Yg,Qa,Wi,WT,QR,Jx,Qd,Yt,YD,Bf,Jh,Y7,Qbe,Ra,J2,Ycr,JN],[1,4,2,2,2,1,4,10,14,2,2,1,2,2,1,2,14]⟩,⟨[Yg,Qa,Wi,WT,QR,Qae,Yt,Qc,YD,Bf,Jh,Br,Ra,J2,Ycr,Wz,JN],[3,10,17,6,46,15,39,22,42,17,5,20,17,23,46,6,42]⟩,⟨[Ya,Qa,Qe,Wi,WT,QR,QcQ,Qd,Yp,Bf,JV,Ra,Ya5,YR,JE],[1,2,8,5,2,2,5,5,15,5,2,5,1,11,9]⟩,⟨[Yd,Wi,WT,QR,Ql,YK,Jz,Yl,Y4,QaS,Ypp,Wz,WOY,Ya6,J3,Ypq],[6,32,2,32,7,138,13,5,9,32,11,14,32,3,84,10]⟩,⟨[Yd,Qa,WT,Yu,Jz,Yk,Y4,QaS,YO,U7,QfK,WOY,Ya6,J3,YaX,Ypr],[2,100,56,46,2,26,3,60,60,24,100,20,1,28,53,52]⟩,⟨[Ys,Qa,Xk,QR,Qae,Yt,Qc,YD,YV,YL,K9,Ypu,U8,Ypv,YdN,JN,Ypw],[2,8,6,30,10,40,18,8,25,1,20,20,24,78,28,28,2]⟩,⟨[Yg,Qd,Wi,Jx,Ql,YS,B8,YM,JX,QaS,Qbe,BU,QfK,Yg5,B6],[1,10,4,3,3,3,6,2,2,4,6,3,8,8,6]⟩,⟨[YC,Qa,Qe,Xk,Jy,Qd,Yp,YU,Ji,Jo,K9,Ya4,Bu,QfK,Yg6,Qg,JE],[12,10,110,2,34,91,103,20,22,1,6,6,10,18,18,120,20]⟩,⟨[Yg,Qd,Wi,Jx,YS,B8,YM,Jz,JX,Y7,QaS,Ypy,BU,QfK,Yg5,B6],[4,10,10,6,9,72,8,9,2,3,10,6,6,14,14,48]⟩,⟨[Ys,Qa,Yq,Xk,Qk,Be,Yt,YW,YV,YL,Yi,BG,Qbe,R2,ZX,Qo,Yv],[6,144,104,18,14,30,136,68,3,3,84,68,42,26,6,6,188]⟩,⟨[YC,Qa,Qe,Yq,Xk,Jy,Yp,YW,JH,Ji,Jo,Yx,BG,YpA,Ydx,ZX,Yv],[4,26,10,36,3,6,72,36,2,2,3,48,36,3,9,2,84]⟩]
private theorem YrT:FQ.allOk 16 YsT=true:=by decide +kernel
private abbrev YsU:List FQ.C:=[⟨[Yd,Qa,Wi,WT,Qed,Yu,J1,Jz,Yk,Yr,UV,Qdy,JL,QM,J8,Jb],[4,192,18,12,20,47,18,11,2,56,18,24,2,4,61,56]⟩,⟨[Ya,Qa,Qe,Wi,WT,QR,QcQ,YG,Qd,Yp,Bf,JV,Ra,Ya5,Qg,YR],[2,22,16,1,4,4,1,9,28,30,1,4,1,2,36,4]⟩,⟨[Ya,Qa,YB,WT,QR,QcQ,Yh,YJ,Yb,YA,Yc,BB,QaS,YE,Y6,Bx,Yj],[2,30,28,4,8,2,41,23,2,2,28,23,5,5,8,7,56]⟩,⟨[Ys,Qd,Xk,QR,Qk,Be,YS,B8,RN,YL,BA,YpC,ZX,YpD,Qbe,B6],[3,10,6,26,4,13,3,60,3,1,2,13,30,2,14,34]⟩,⟨[Ya,Qa,Qe,Wi,Qc0,Qj,K1,Yp,QoN,Yb,YA,JV,Yx,Ra,Jq,Yac,QfK],[8,47,32,112,36,33,20,138,23,8,10,8,92,23,112,46,172]⟩,⟨[Yg,Qa,Wi,Qc0,Qj,Jx,K1,Yt,Qi,QoN,YM,Yi,Ra,Jq,JZ,UX,QfK],[2,43,74,16,31,10,1,54,16,7,2,28,7,52,16,11,92]⟩,⟨[Yd,Wi,WT,Qj,Ja,Yu,Qg,Qi,QdI,Yo,Yk,Yr,UV,Bc,JI,JM,QM],[4,123,12,43,20,108,88,112,14,2,2,56,14,43,123,116,4]⟩,⟨[Ya,Qe,Wi,WT,QR,Qj,Qc,Yp,QoN,Yb,YF,YA,Yx,Ra,BT,Jq,Yv],[20,2,140,22,40,97,41,420,130,20,1,35,280,130,20,140,240]⟩,⟨[Ya,Qa,Qe,Wi,Qj,Yf,YG,Yp,QoN,Yb,Jg,YF,Ra,BT,Jq,YdX,JE],[10,39,8,70,23,8,28,210,35,10,18,4,35,70,105,35,140]⟩,⟨[Ya,Wi,Zc,Qv,Yw,YJ,Yb,JG,Yc,YQ,Uq,Jl,Ud,BE,Yj,Ycv],[8,128,111,128,268,1,8,32,112,1,4,16,20,64,96,8]⟩,⟨[Ya,Qa,Wi,Qv,WT,QcQ,Yh,JA,Yb,Jg,JG,Yc,YQ,Xc,Bx,BE,YZ],[8,42,126,144,32,24,252,63,8,16,43,112,63,64,7,86,112]⟩,⟨[Ya,Wi,Qv,Qc0,QB,Yh,Yw,Yb,JG,Yc,BM,Rw,Je,BE,Qar,Yad,Ycv],[6,68,24,16,104,21,132,6,6,84,42,7,48,12,104,15,34]⟩,⟨[Ya,Wi,Qv,WT,QcQ,YG,Yh,Yw,JA,Yb,Jg,JG,YQ,Xc,Bx,BE,Bd],[10,84,152,40,16,14,168,140,42,10,20,45,42,80,7,90,140]⟩,⟨[Ya,Qa,YB,WT,QR,QcQ,YJ,Yb,YA,Yc,YQ,QaS,YE,Y6,Bx,Jf,Qy4],[2,192,44,4,8,2,9,2,2,28,9,27,36,8,11,37,72]⟩,⟨[Ya,Wi,WT,QcQ,Yh,Yw,JG,Yc,Rk,BM,QaS,Jl,BN,QfK,Qz5,Yj],[2,22,3,10,2,60,8,28,4,2,22,3,2,16,32,24]⟩,⟨[Ya,Wi,WT,QcQ,Yw,Yb,JG,Yc,RC,Bt,QaS,Jl,QfW,QfK,Qz5,KB,Yj],[4,100,5,60,148,2,20,56,2,4,100,7,4,40,80,20,64]⟩,⟨[Ya,Qa,YB,WT,QR,QcQ,YJ,Yb,Yc,YQ,RO,QaS,YE,Y6,Bx,Jf,Qy4],[2,216,44,6,12,10,11,2,28,11,2,31,42,16,11,43,76]⟩,⟨[Ys,Jj,QB,Qae,Yt,Qw,Rn,YV,Y5,Yhz,YhA,ZY,Qz5,BX,Yhy,Yd4,Yd5],[2,6,26,10,56,44,26,7,5,4,26,10,16,56,24,9,17]⟩,⟨[Ys,Qa,YV,YL,Yi,RB,QfW,QjV,Qbe,UW,Jf,Jt,QR,Rl,Yv,BX,Yd5],[4,324,33,2,51,10,62,12,90,31,4,108,2,20,11,10,2]⟩,⟨[Ys,Qa,QB,Yt,YD,YV,YL,Yi,RB,QjV,Kp,Jf,Us,QR,Rl,BX,Yd5],[4,64,28,49,56,2,2,28,7,12,28,4,3,2,26,56,2]⟩,⟨[Yg,Qd,Qae,YS,Qi,QoN,JX,Br,KD,YO,YcA,Yd4,Yqq],[2,20,6,18,10,6,4,2,6,6,24,7,7]⟩,⟨[Yd,Zc,Qc0,QR,Qed,QoN,Yo,Yk,KD,YO,YaQ,J8,Rs,YqH,Rx,Yeb,YqI],[1,43,52,4,26,43,83,28,43,86,172,27,21,56,28,55,56]⟩,⟨[Yd,Qa,Zc,Qed,Yu,Yk,Y4,Yr,QfK,QdT,YO,U7,Rs,Yz,YhV,Yq7],[2,123,77,3,45,30,3,28,116,64,77,28,5,28,61,60]⟩,⟨[Yg,Qa,Wi,QR,Jx,Qc,QoN,Jw,QdT,JZ,Us,Jt,ZY,Yv,Yq8,Yq9],[1,65,7,28,9,22,7,7,3,28,2,25,1,28,14,14]⟩,⟨[Yd,Qa,Qc0,QR,Qed,Qi,QoN,Yo,Yl,KD,YO,YaQ,J8,Rs,Rx,Yrm,Yrn],[5,304,118,168,140,128,42,69,64,42,42,168,135,115,140,133,5]⟩,⟨[Ya,Qa,Zc,QB,JT,Yb,YcD,Y0,QdT,YE,YcE,Up,Ybe,Vm,Yef,BO,Yd4],[1,202,34,8,2,1,22,2,2,36,8,6,17,88,1,28,44]⟩,⟨[Ya,Qa,Zc,Y1,QB,Qc,JT,Yb,YcD,Y0,QdT,YE,YcE,B9,Ybe,Yef,BO],[1,226,34,112,8,24,2,1,28,2,2,36,8,56,29,1,28]⟩,⟨[Yg,Qa,Qj,Jx,K1,Qi,QoN,YM,Yi,Jw,QfK,QdT,Y9,JZ,Yei,Jt,QDH],[6,513,23,30,3,128,1,46,84,1,92,18,1,128,40,162,212]⟩,⟨[Yg,Qa,Wi,WT,QR,Qae,Qd,Yt,YD,Bf,Jh,Y7,Qbe,Jw,J2,Ycr,JN],[2,8,2,4,4,2,9,20,28,1,7,2,4,1,2,4,28]⟩,⟨[Yg,Qa,Wi,WT,QR,Qae,Qd,Yt,YD,Bf,Jh,Br,Jw,J2,Ycr,Wz,JN],[2,14,4,4,16,10,9,26,28,2,9,6,2,8,16,4,28]⟩,⟨[Ya,Qa,Qe,Wi,WT,QR,QcQ,Yp,Bf,Jh,JV,Jw,Ya5,YR,QgB,JE],[8,6,64,50,16,16,40,120,25,20,16,25,8,108,20,72]⟩,⟨[Ya,Qa,Qe,Wi,WT,QR,YG,Yp,Bf,JV,Jw,Ya5,Qdy,Qz5,JE],[4,18,32,30,8,8,20,60,15,8,15,4,48,68,60]⟩]
private theorem Yr4:FQ.allOk 16 YsU=true:=by decide +kernel
private abbrev YsW:List FQ.C:=[⟨[Yg,Qa,Qd,Wi,Jx,Ql,YS,JX,Y3,JD,BZ,BU,Qfx,Qe,Jb],[2,1,20,1,6,14,18,4,2,1,1,2,4,20,2]⟩,⟨[Yd,Qa,Zc,WT,Ja,YK,QdI,Yo,Yk,Yr,JD,YO,Qfx,QM,J8,Qdy,Yz],[4,68,15,12,20,92,5,2,2,56,5,20,4,4,16,28,56]⟩,⟨[Yg,Zc,WT,Qae,Qi,YD,QoN,YM,Yi,Jw,Y9,R3,Ycf,J5,Ybi,Yv,Yd8],[12,81,24,76,116,344,27,12,168,27,108,116,58,20,8,284,12]⟩,⟨[Yg,Qa,Qd,Wi,Qg,YS,QdI,JX,Y3,Br,JD,Bc,Qfx,Kq],[2,7,20,3,12,9,3,4,12,2,3,3,4,9]⟩,⟨[Yd,Qa,Zc,QR,Qe,Yu,YK,Yk,Yr,Bo,UQ,YO,Qfx,QM,ZY,Yh8,YgQ],[1,35,4,14,21,3,14,1,14,3,7,4,2,2,3,13,3]⟩,⟨[Ya,Qa,Zc,QcQ,YJ,Yb,UP,Yc,YQ,YE,Jl,QR,QgB,Yj,Yef,YrM],[4,344,195,20,65,4,112,56,65,260,8,166,448,172,4,58]⟩,⟨[Qd,QB,Jj,Qg,YV,YL,Yic,BA,Yi,Uh,ZX,KG,Qo,QoO,Vm,Vq,Yid],[10,72,12,2,20,21,18,2,20,9,44,56,42,43,52,66,36]⟩,⟨[Yg,Wi,WT,QR,Jx,Yt,Bf,Jh,Y7,Yi,Qbe,Jw,YgX,J2,Xc,QsN,YR],[6,88,12,12,40,177,44,1,6,84,12,44,6,6,33,34,96]⟩,⟨[Ya,Qa,Qe,Wi,WT,QR,Yp,Bf,Jh,QGn,JV,Yx,Jw,Ya5,Qbe,YR],[2,4,16,10,4,4,25,5,5,5,4,18,5,2,10,22]⟩,⟨[Ye,Qa,Qg,YB,Xk,QB,Qm1,JS,By,Kc,UU,Bz,Yak,JF,QR,YZ],[2,64,16,20,4,4,10,10,10,5,4,18,2,15,10,22]⟩,⟨[Ya,Qe,Zc,Yq,WT,Yf,YW,Yb,QlZ,YF,YA,Yx,YY,Y9,Ygs,QM6,Yv],[19,6,1596,1596,3686,1214,532,19,1590,3,23,266,532,2128,399,8074,1862]⟩,⟨[Ya,Qa,WT,YG,Yh,Yw,YJ,Yb,JG,Yc,YQ,YE,Bx,Wz,QR,Yj,Yis],[4,20,8,20,48,60,16,4,3,56,16,16,3,8,10,68,16]⟩,⟨[Yd,Qa,Zc,WT,Qed,Ja,Qi,YK,QdI,Yo,Yk,Yr,JD,YO,JM,QM,Yz],[2,10,12,6,6,4,12,54,4,1,1,28,4,16,14,2,42]⟩,⟨[Ya,Qa,YB,WT,QB,QcQ,Yb,UP,YA,QaS,YE,Je,J0,B9,Qb6,Yj,BO],[1,225,96,2,4,1,1,24,1,55,55,4,27,48,23,23,55]⟩,⟨[Yd,Qa,Qc0,QR,Qed,Ja,QoN,Yo,Yl,KD,YO,YaQ,Rx,Yeo,Yep,YiP],[6,456,20,112,28,2,20,22,16,20,20,80,92,17,38,32]⟩,⟨[Qc0,QB,YcC,JT,Yo,Yl,Yeq,Y0,YE,Yer,QR,Vq,Vm,KI,YhR,YiV],[8,16,6,2,4,4,5,2,2,8,10,18,20,11,8,8]⟩,⟨[Zc,Qc0,QB,JT,Yo,Yl,Yeq,Y0,YE,Yer,QR,Vm,KI,Yes,YiY],[3,4,8,1,2,2,4,1,4,4,8,16,4,4,4]⟩,⟨[Qa,YB,Jy,YL,Yi5,QfW,QjV,KK,Ybn,Qb6,Yj,BO,W03,Yi6,Yi7],[4,4,4,1,1,4,2,1,2,2,2,4,3,2,2]⟩,⟨[Ya,Qa,WT,QB,YG,JT,Yb,YcD,YA,Y0,QaS,YE,YcE,QR,Vm,BO,YcM],[2,204,4,8,2,2,2,26,2,2,62,64,8,52,104,56,11]⟩,⟨[Yd,Qa,Zc,Qed,Ja,Yu,Yk,Yr,QfK,QdT,YO,K3,U7,Qfx,Yz,Yjp,YhT],[1,75,43,3,2,27,18,14,28,38,43,6,17,36,14,36,1]⟩,⟨[Ya,Qe,Wi,WT,QR,YG,YU,QoN,Yb,JV,Yx,Jw,Ba,YeL,KL,UX,YcO],[24,64,64,14,248,120,552,14,24,16,128,14,7,8,480,25,336]⟩,⟨[Ya,Qe,Wi,WT,QR,YG,YU,QoN,Yb,JV,Yx,Jw,BT,YeL,KL,UX,YcO],[24,64,64,14,248,120,552,14,24,16,128,14,14,15,480,25,336]⟩,⟨[Ya,Qa,Wi,YB,Qj,YG,Yh,Yb,UP,Yc,Bt,Jk,BS,QfW,BN,Yj,YeM],[2,162,49,64,79,10,38,26,16,28,2,43,3,76,24,20,32]⟩,⟨[Ya,Qe,Wi,WT,QR,Qj,YG,Yp,YU,QoN,Yb,YF,Yx,Jw,Ba,KL,UL],[5,2,4,12,20,2,24,8,112,4,5,1,32,4,8,20,76]⟩,⟨[Ya,Qa,Wi,Qc0,YG,Yh,Yb,JG,Yc,Jk,Je,BS,Ycl,QfW,J0,Qz5,YjT],[1,10,98,38,5,38,1,11,80,59,52,20,1,112,132,44,22]⟩,⟨[Ya,Qa,Wi,YB,Qj,YG,Yh,Yb,UP,Yc,BM,Jk,Ycl,BN,QfW,Yj,YeM],[1,78,17,32,35,5,19,13,8,14,2,20,3,12,32,10,16]⟩,⟨[Ya,Wi,Qv,Qj,Yf,YG,Yh,Yb,QlZ,JG,Yc,BM,Jk,Xc,BN,QfK],[3,88,112,28,5,15,109,24,14,28,42,21,88,66,21,56]⟩,⟨[Yd,Wi,QR,Qj,Ja,Yu,Yk,Yr,UQ,JI,K3,Yj5,U7,Qfx,Ycj,QM,Qar],[3,43,32,49,15,81,16,76,38,52,18,9,13,32,68,32,58]⟩,⟨[Ya,Wi,Qv,Yf,YG,Yh,Yw,Yb,QlZ,JG,Yc,BM,Jk,Xc,BN,Ya9,QfK],[13,316,672,3,65,351,112,48,42,168,182,35,316,174,35,56,336]⟩,⟨[Ya,Qa,Wi,Qv,WT,Qc,Yw,Yb,JG,Yc,Rw,Jk,Je,Jl,YbZ,Ya9,QfK],[2,14,3,68,3,3,44,2,17,28,1,16,4,3,13,14,34]⟩,⟨[Ya,Qa,Wi,Qv,WT,Yw,Yb,JG,Yc,Bt,Jk,Je,UK,YbZ,Ya9,QfK],[2,25,5,64,3,44,2,16,28,5,15,16,3,10,16,32]⟩,⟨[Ya,Qa,Wi,Qv,WT,Qc,Yw,Yb,JG,Yc,Bt,Jk,Je,BS,YbZ,Ya9,QfK],[4,26,13,140,6,9,88,4,35,56,4,36,32,3,29,26,70]⟩]
private theorem Yr8:FQ.allOk 16 YsW=true:=by decide +kernel
private abbrev YsX:List FQ.C:=[⟨[Ya,Qa,Wi,YB,QR,Yh,JA,Yb,QGn,Yc,BB,RU,Ud,Bq,Xc,Qiz,YZ],[2,30,18,8,4,36,18,4,21,36,18,2,5,16,20,12,36]⟩,⟨[Ya,Qa,Qe,Wi,YB,WT,QR,QcQ,JA,Yb,YF,YA,Yc,Yaq,RU,Jf,YZ],[21,1060,16,147,56,30,28,61,147,35,8,9,294,147,14,406,294]⟩,⟨[Ya,Qe,Wi,YB,QR,Yf,JA,QGn,YF,YA,Yc,Yaq,Rk,RU,Wz,Qar,YZ],[38,4,266,760,380,24,266,665,2,47,532,266,228,190,170,1022,532]⟩,⟨[Yg,Qa,Qc0,Qae,QoN,YM,Yi,Jw,YcV,Y9,Uv,Yac,Qfx,YcW,Yv,Ykk],[2,172,49,64,15,2,28,19,57,19,4,55,208,224,32,54]⟩,⟨[Yg,Qa,Wi,WT,Yf,Yt,YD,YM,Yi,Jw,BT,Y9,Uv,UX,YcW,QsN,Kq],[6,131,9,9,13,32,84,6,84,12,20,25,12,11,48,62,46]⟩,⟨[YC,Xk,Yy,QcQ,Yh,Qw,Yw,RK,Yc,Yai,Yf6,YaO,Ykm,Vq,Ykn,YeY],[5,37,22,25,79,118,78,22,78,15,20,39,118,63,44,16]⟩,⟨[Yg,Qa,Wi,WT,Qae,Yt,Qi,YD,Yi,Jw,YgA,YcV,Uv,Yv,Yko],[2,13,3,6,10,14,12,40,18,3,2,2,3,22,20]⟩,⟨[Ya,Qa,Wi,WT,Yh,Yb,Jg,JG,Yc,BM,Jk,Xc,BN,YcY,QfK,QCj,Qjy],[2,40,40,11,54,38,10,22,28,14,40,88,14,22,44,44,55]⟩,⟨[Ye,Qg,Qv,Xk,Qm1,JS,UI,Ym,By,Jv,YaJ,Bz,YaO,Yku,YgM,QfK,Vq],[10,12,76,12,44,27,172,30,7,6,19,68,20,20,144,38,44]⟩,⟨[Qd,Jj,Qae,YV,YL,BA,U8,Ye5,ZX,KG,Qo,Vm,Vq,QfW,Ybi,Yv],[20,6,82,4,6,4,7,7,16,32,12,46,132,28,43,46]⟩,⟨[Ys,Qae,Rn,YV,YL,Yhz,Kr,Ykx,KK,YbA,ZX,Qo,QfK,Vq,Qz5,Ybi,Yj],[2,22,70,6,6,15,28,6,5,5,12,12,30,38,40,6,28]⟩,⟨[Yd,Qa,Zc,WT,Qed,Yu,Yk,Yr,UQ,QDI,YO,UC,U7,Qfx,Yz,Ye7],[2,10,20,3,10,54,38,28,74,76,20,3,36,76,32,76]⟩,⟨[Ya,Wi,Qv,WT,QcQ,Yh,Yw,Yb,JG,YA,Yc,BM,Rw,Jk,Jl,QfK,Vq],[2,38,76,2,2,31,36,2,19,2,28,14,7,38,2,38,36]⟩,⟨[Ya,Qa,Wi,WT,Yh,Yb,Jg,JG,Yc,Bt,Jk,Xc,BN,YcY,QfK,Yj,Qjy],[2,62,62,11,54,82,10,44,28,8,62,176,36,44,88,44,77]⟩,⟨[Qg,Wi,Qv,WT,Qc,R0,Yb,YdZ,JG,Bt,Jk,BN,QfK,Vq,Qfq,Yj,YkT],[2,23,60,130,1,13,10,1,15,10,23,10,30,40,266,20,92]⟩,⟨[Ya,Wi,Qv,Qc0,QcQ,Yh,Yw,Yb,JG,Yc,Bt,Jk,Jl,BS,QfW,QfK,Vq],[1,30,48,7,5,17,22,1,12,14,1,22,2,4,34,24,13]⟩,⟨[YC,YB,Xk,Yy,QcQ,Jy,Yh,Qw,YJ,JH,Yc,YdK,YaL,Yfa,RW,Qar,Yj],[4,72,32,20,9,11,90,104,45,40,56,45,104,18,18,81,160]⟩,⟨[Ya,Qe,WT,QcQ,Yp,YU,QoN,Yb,YF,Jw,Ba,Y9,KL,Yac,UL,Wz,KO],[133,86,148,622,2480,600,832,133,43,832,16,832,204,102,3724,40,134]⟩,⟨[Ya,Qe,Wi,Yq,WT,Qj,YG,Yp,Yb,YF,Yx,Ba,Jq,Yac,Yfg,Yb3,Qar],[25,22,670,40,32,388,114,500,35,11,700,170,670,10,10,700,300]⟩,⟨[Ya,Zc,YB,Qc0,QR,QcQ,YJ,Yb,Yc,YQ,YE,Y6,RU,J0,Qar,Qd,Qiz],[4,27,432,208,464,20,9,112,324,9,36,248,108,536,776,324,440]⟩,⟨[Ya,Qe,Zc,QcQ,YU,QoN,Yb,YF,Jw,QdT,Y9,KL,Yac,UL,Qar,KO],[3,2,15,14,68,5,3,1,5,4,20,4,2,84,4,2]⟩,⟨[Ya,Zc,YB,WT,QcQ,Yh,Yw,Yb,UP,Yc,BM,QCj,YE,Je,Up,Qar,Ylk],[1,6,8,3,9,1,22,1,2,14,7,22,6,8,2,25,4]⟩,⟨[Yd,Wi,Qj,Yf,Ja,Yu,Qi,Yo,QlZ,Yl,Yr,UQ,JI,U7,Qar,Yll],[1,20,4,9,5,27,22,19,12,11,14,7,20,7,4,22]⟩,⟨[Ya,Wi,YB,WT,Qj,YG,RF,YJ,Yb,Kt,Yc,Xc,YQ,Rt,RU,Qar,Yj],[6,13,648,18,24,30,52,13,226,113,84,488,13,58,162,1012,84]⟩,⟨[Ya,Qe,Wi,Yq,Qc0,Qj,Yp,Yb,YF,YA,Yx,QfK,Jq,UX,Yfg,Yb3,Qar],[57,26,2299,152,734,1041,1102,95,13,68,1596,3116,1501,399,38,1596,1384]⟩,⟨[Yd,Wi,Zc,WT,Qj,Ja,Yu,Qi,YK,Yl,Yr,Bo,Ydv,Bc,Yfl,JI,QgY],[2,32,6,6,8,10,26,12,28,6,28,6,14,7,7,26,12]⟩,⟨[Yd,Wi,Zc,WT,Qj,Ja,Yu,Qi,YK,Yl,Yr,Bo,Ydv,UQ,Yfl,JI,QgY],[1,16,3,3,4,5,13,6,14,3,14,3,7,7,7,13,6]⟩,⟨[Ya,Wi,Qv,YB,WT,Yf,QcQ,Yh,Yw,JG,Yc,Kb,RC,BM,Jk,BS,BE],[6,89,249,65,9,13,30,124,84,46,84,18,24,20,67,11,92]⟩,⟨[Ya,Wi,Zc,Qv,QcQ,Yh,JG,Yc,Kb,RC,BM,QLc,BS,BN,QfK,Wz,Yc3],[6,102,26,132,30,195,33,84,18,66,20,30,11,42,66,52,54]⟩,⟨[Yd,Wi,WT,Qj,Ja,Yu,Kt,Yk,Yr,Bo,UQ,JI,U7,Qfx,Qar,YdE],[1,20,25,39,5,27,4,11,14,3,7,20,7,22,21,22]⟩,⟨[Ya,Qe,Wi,QR,YG,K1,Yp,YU,Bf,Yb,YF,YA,Jw,BT,Wz,Bq,JE],[97,32,116,452,13,179,637,1400,58,97,16,114,58,584,258,84,1400]⟩,⟨[YC,Qa,Qe,QB,Qk,Yp,QM,Jr,QGn,Bw,RK,Ji,Jo,Rh,J9,QfK,Qg],[108,726,612,132,182,29,312,29,1297,16,66,116,102,66,58,132,2096]⟩]
private theorem Yr5:FQ.allOk 16 YsX=true:=by decide +kernel
private abbrev YsY:List FQ.C:=[⟨[Yg,Qa,Qd,Wi,WT,Yf,Qae,YS,Qi,J1,JW,Y3,KT,Bc,JL,Jt,Jb],[20,567,12,143,37,138,94,279,40,143,6,280,143,7,20,171,280]⟩,⟨[YC,Qa,Qe,Jj,QB,Jy,Qd,Yp,Jr,RK,Ji,Jo,Rh,J9,QfK,Qg,Qfw],[26,148,180,40,56,10,306,315,9,28,36,21,28,18,56,440,86]⟩,⟨[Yg,Qa,Qd,Wi,Yf,Qae,YS,Qi,J1,JY,JW,Y3,KT,QdT,JL,Jt,Jb],[10,252,6,75,69,33,150,20,75,14,3,140,75,22,10,75,140]⟩,⟨[YC,Qa,Qe,QB,QM,Qw,QGn,RK,Ji,Jo,Yc,Rh,RX,QfK,Qd,YZ,Qiz],[10,56,70,30,4,8,117,15,14,9,84,15,11,30,190,84,24]⟩,⟨[YC,Qa,Qe,QB,JH,QGn,RK,Ji,Jo,Yc,Xc,RD,Rh,ZX,QfK,YZ,Qiz],[10,56,70,30,95,117,15,14,9,84,186,84,15,182,30,84,24]⟩,⟨[Yg,Qa,Qd,Wi,WT,Yf,Qae,YS,Qi,J1,JW,Y3,KT,JL,Jt,QWp,Jb],[20,483,12,157,37,152,94,314,40,157,6,280,157,20,136,28,308]⟩,⟨[YC,Qa,Qe,Yq,Xk,QR,QcQ,Yp,Qw,Jr,Bw,Ji,Yx,Ux,J9,Jf,Qv],[8,356,24,8,12,4,34,27,8,27,2,4,96,2,6,121,96]⟩,⟨[YC,Qe,Yq,Xk,Yy,Jy,Qd,YfE,Yp,Qw,Jr,Bw,Yx,Ux,J9,QM6,YR],[40,24,24,554,470,188,594,3,894,92,303,12,560,6,46,954,560]⟩,⟨[Ya,Qe,Wi,YB,WT,Yf,QcQ,JA,Yb,YF,Yc,Yaq,QDI,RU,Qw,Qar,YZ],[25,62,175,840,25,43,94,175,235,31,350,175,420,210,204,1047,350]⟩,⟨[Yd,Ql,Wi,Zc,Yf,Ja,Js,JR,Yo,Ub,QlZ,Jp,Yl,Rj,QgY,QWq,Bh],[25,34,342,342,144,108,70,350,95,70,168,17,35,35,70,446,350]⟩,⟨[YC,Qe,QB,Qd,Yp,QM,YfI,RY,Bw,RK,Ji,Jo,BW,Rh,J9,QfK,Qg],[43,346,82,335,363,186,28,34,9,41,56,29,12,41,28,82,696]⟩,⟨[Yd,Wi,WT,QR,Yf,Yu,YK,Yo,Jz,QlZ,BH,Yl,Qdy,QaS,Yc7,QgY,J3],[6,43,44,76,26,2,160,44,2,15,30,38,124,43,38,76,84]⟩,⟨[Yd,Wi,WT,QR,Yf,Yu,YK,Jz,BH,Yl,Y4,Bo,QaS,Yc7,JL,QgY,J3],[6,16,20,44,2,19,128,19,10,4,5,8,16,22,18,8,84]⟩,⟨[YC,Qa,Qe,QB,Yy,Qd,Yp,QM,Jr,Bw,RK,Ji,Jo,Rh,J9,QfK,Qg],[389,436,2902,890,182,3449,3588,1326,139,61,445,556,332,445,278,890,6444]⟩,⟨[Yg,Qd,Wi,Zc,QR,Ql,Ymn,YS,B8,Jz,JW,Y7,Ymo,Yc7,JL,Qfx,B6],[38,4,4,4,40,38,21,77,778,60,2,47,61,123,38,170,532]⟩,⟨[YC,QB,QcQ,Yh,Yw,By,QGn,RY,RK,Jo,Yai,QjV,Ymr,Rh,RX,QfK,Bd],[6,32,4,21,114,21,12,6,1,5,8,16,15,1,15,2,84]⟩,⟨[Ye,Qa,Qg,YB,Xk,Yy,JS,UI,By,Jv,YaJ,Jc,QCj,Yar,Yak,QfK,Yab],[380,1300,40,1448,904,294,1330,6858,1330,20,27,470,2316,389,769,54,5320]⟩,⟨[Ye,Qa,Qg,Qk,Yy,JS,YJ,Ym,QpI,Jv,Kc,Jc,Bz,YbW,Ymx,B9,QgB],[114,4481,36,3401,311,399,399,114,62,18,1995,138,1596,399,399,3990,7980]⟩,⟨[Ye,Qa,Qg,Qk,JS,UI,Ym,By,QpI,Jv,Kc,Jc,YaO,Ymy,B9,QgB,Yab],[114,890,36,608,399,1596,114,311,62,18,399,138,88,88,798,1596,1596]⟩,⟨[YC,Qa,Qe,Yq,Jy,Yp,QM,Jr,YfS,Ji,BW,Yx,Bu,ZX,B9,QbF,YR],[18,72,244,164,54,25,12,25,41,36,16,68,18,72,82,16,68]⟩,⟨[YC,Qa,Qe,Yq,Xk,Jy,Yp,QM,Jr,YfS,BW,Yx,J9,Qjy,B9,QbF,YR],[18,396,224,340,36,90,65,60,65,85,56,112,18,36,170,20,112]⟩,⟨[YC,Qa,Qe,YB,Yy,Qw,YJ,QpI,QlZ,RY,Bw,Yc,R4,Yfa,RW,RX,Yj],[40,2857,24,3600,426,3680,750,604,115,188,12,560,750,900,900,1840,4240]⟩,⟨[Yg,Qa,Wi,Yq,Jx,Yt,Qi,YD,QlZ,Y7,Yi,Ba,Jq,Yei,YfM,J2,Us],[6,79,64,24,40,34,36,72,9,9,84,30,64,6,6,18,23]⟩,⟨[Ys,Qd,YH,YS,Qc,YmF,Rc,YL,BA,JB,Y3,YdJ,ZX,Ri,QDI,QbF,Jb],[10,145,143,3,6,3,13,2,29,2,24,21,75,4,143,18,24]⟩,⟨[Ys,Qd,Yq,Yy,Be,YL,YmG,BA,RP,Yi,Bu,ZX,B9,Ri,QCj,QbF,YR],[173,2560,2060,86,361,50,75,504,10,381,381,1366,150,100,1760,312,381]⟩,⟨[YC,Qa,Qe,YB,Qk,Yy,Qw,YJ,QpI,Bw,Jo,Yc,R4,KR,RW,RX,Yj],[228,16433,24,20520,437,3260,20976,4275,3626,12,282,3192,4275,5130,5130,5358,24168]⟩,⟨[Ys,Qd,YH,Be,YS,B8,RN,Rc,YL,BA,RP,YdJ,ZX,Ri,QDI,QbF,B6],[22,288,252,40,4,86,4,22,9,48,12,35,136,18,252,2,86]⟩,⟨[YC,Qa,Qe,YB,Qk,Yy,Qw,YJ,QpI,Jo,BW,Yc,R4,KR,RW,RX,Yj],[24,1607,32,2040,39,324,2088,425,362,30,8,316,425,510,510,534,2404]⟩,⟨[Yd,Qa,Wi,WT,Ja,Qi,YK,QdI,Yo,Yl,Yr,Qdy,JD,Bc,KE,Qfq,Yz],[20,89,1,112,100,72,540,1,56,36,280,232,1,4,72,104,264]⟩,⟨[Yd,Qa,Wi,WT,Ja,Qi,YK,QdI,Yl,Yr,Bo,JD,Bc,KE,Qfq,Yz,R6],[20,89,1,228,100,72,540,1,36,280,60,1,4,72,336,264,116]⟩,⟨[Ye,Qa,Qg,YB,Xk,QB,JS,Qo,By,Kc,Jc,UU,Bz,Yar,Yak,B9,YZ],[32,648,288,604,20,152,161,184,161,129,40,72,268,22,54,258,376]⟩,⟨[Ys,Yq,Xk,QR,Qk,Qg,Yt,Jr,YL,JB,U8,Qap,QCj,QbF,JN,YmR],[2,44,188,4,106,2,45,45,92,3,90,304,44,370,180,184]⟩]
private theorem Yr9:FQ.allOk 16 YsY=true:=by decide +kernel
private abbrev YsZ:List FQ.C:=[⟨[Ye,Qa,Qg,YB,Xk,QB,Jd,JS,Qo,By,Kc,UU,Bz,Yar,Yak,B9,YZ],[8,200,96,164,12,24,40,31,24,31,39,24,52,2,10,78,72]⟩,⟨[YC,Qa,Qe,YB,Yy,Jy,Qw,YJ,QpI,Jo,BW,Yc,R4,KR,RW,YfN,Yj],[69,4079,248,5280,834,117,5418,1100,953,57,62,811,1100,2709,1320,1389,6229]⟩,⟨[Ye,Qa,Qg,YB,Xk,QB,Ydf,JS,By,Jv,Kc,Jc,Bz,Yak,B9,YZ,Qw],[76,5788,8,4484,122,228,774,589,1363,4,1121,94,1064,1662,2242,4388,1586]⟩,⟨[Ye,Qa,Qg,Y1,Xk,QB,JT,Jv,YfW,Jc,YI,YaH,YmU,B9,JF,YP,Qw],[152,7302,16,420,244,456,1178,8,105,188,2128,1178,228,210,3315,2128,76]⟩,⟨[Yg,Wi,Yq,Yt,Qi,JY,Yi,Ba,Jq,Ycf,Ym4,QCj,Yde,Qo,YfX,YbM,YfR],[2,114,66,48,32,10,28,66,114,16,16,66,6,14,176,99,28]⟩,⟨[Ya,Wi,YB,WT,Qj,Qc,RF,Yw,YJ,Yb,YA,Yc,YQ,QfK,Qz5,Qfq,Ynr],[4,7,25,64,20,12,28,84,7,4,8,56,7,112,25,120,56]⟩,⟨[YC,Qa,YB,QB,Jy,Yh,QM,Qw,JH,By,Ynt,Yc,YaL,Rh,B9,Qfw,YZ],[1,82,52,2,5,14,18,28,2,14,12,14,28,1,24,6,14]⟩,⟨[Ye,Qa,Qg,Y1,Xk,QB,JT,Ym,Jv,YfW,Jc,YI,YaH,Ybx,B9,JF,YP],[114,5026,52,548,128,152,798,190,26,61,136,1596,798,76,122,2143,1596]⟩,⟨[Ya,Qa,Y1,WT,QB,YG,Yh,Rm,JT,Yb,YcD,YA,Y0,YE,YcE,Yeg,YnG],[3,8,8,6,12,3,66,8,22,3,2,3,22,22,12,84,4]⟩,⟨[Ya,Qa,Qe,Wi,WT,QR,Qj,Qc,YU,QoN,Yb,JV,Yx,Jw,Ba,KL,BL],[16,153,128,9,32,32,8,120,140,9,16,32,144,9,36,32,100]⟩,⟨[Ya,Qa,Wi,YB,Qc0,Yh,Yb,UP,Yc,BM,Jk,Je,UK,B9,Qiz,BL,YbK],[2,90,30,20,54,44,2,5,28,14,30,16,22,10,76,5,44]⟩,⟨[Ya,Qa,Qe,Wi,Qc0,Qc,YU,QoN,Yb,JV,Yx,Jw,BT,UX,QfK,BL],[3,24,32,11,5,15,18,1,3,8,22,1,1,5,38,15]⟩,⟨[Ye,Qa,Qg,YB,Jj,JS,YJ,Ym,Jv,Kc,Jc,Bz,YbW,B9,JF,Qfw,Yj],[19,710,6,300,355,266,133,19,3,75,23,266,133,150,58,494,266]⟩]
private theorem Ysu:FQ.allOk 16 YsZ=true:=by decide +kernel
private abbrev Ys0:List FQ.C:=[⟨[Yd,Ql,Wi,WT,Qed,Js,Qi,JR,BJ,Ub,Jp,Yl,Y4,Uj,B5,QgY,YaC,Bh],[42,8,226,71,34,529,126,416,113,77,4,63,43,113,105,126,172,588]⟩,⟨[Yd,Qa,Wi,WT,QO,Yf,Qed,Yu,J1,Yl,Yr,Bo,KT,YaD,YbR,QgY,Jb],[2,4,14,12,36,20,10,54,14,5,28,6,14,13,5,10,38]⟩,⟨[Yg,Wi,QB,WT,Qae,Yt,Qi,YD,KV,Yi,YY,Ba,BZ,Yv,Jm,Vq,Ygd],[8,12,116,24,40,41,48,204,29,116,12,7,12,88,58,56,8]⟩,⟨[Ys,Qd,Yq,Qw,YW,YV,BY,Y5,Uc,Yi,YaN,QjV,R2,QWr,Yv,Jm,Rl,Qar],[15,14,1200,20,626,25,7,10,221,210,626,24,521,20,2294,442,68,262]⟩,⟨[Yd,Wi,Zc,YH,QO,Yu,Qi,YK,Yl,Bo,YaD,Ygm,JU,QgY,Yz,UE,Yn8,UH],[1,36,36,4,6,22,6,4,3,3,35,16,1,6,7,5,3,28]⟩,⟨[Ys,Qd,Jj,Yy,Qae,Yoc,YS,QdI,BY,YL,Y3,UG,Yod,Qhl,Yz,Yoe,Qar,YbY],[59,18,233,30,286,244,1458,413,9,146,826,87,413,976,826,438,852,146]⟩,⟨[Yd,WT,Qed,Yu,YK,QdI,Yo,Yk,Yr,JD,Bc,Wj7,YO,RE,J8,YaP,Qar,Ydt],[2,6,10,17,18,6,1,1,28,6,7,14,6,14,19,3,52,1]⟩,⟨[Ya,Zc,YB,WT,QcQ,Yh,YJ,Yb,JK,Yc,YQ,YE,Y6,Jf,Wz,Yj,Qar,Yog],[1,4,8,2,5,23,9,1,2,14,9,13,8,2,2,14,25,4]⟩,⟨[Ya,Qe,Wi,QB,QcQ,K1,Yp,Yb,YF,K2,Yx,BT,QDI,QLc,Jq,Yb3,Wz,Jm],[5,4,81,100,23,21,130,5,2,25,140,70,56,14,81,140,46,50]⟩,⟨[Ya,Qe,Wi,Zc,QB,WT,QcQ,K1,Yp,YU,Yb,YF,K2,Yx,BT,QDI,UL,Jm],[10,8,46,46,84,18,46,13,23,208,10,4,21,72,36,20,136,42]⟩,⟨[Yb4,Xk,QR,QcQ,Yh,Yw,YJ,Yb5,Yb9,Yc,R4,Y6,Yb6,W04,Yj,Yb7,Jm,Yoj],[4,8,32,20,88,20,36,4,5,56,36,32,5,40,76,44,10,4]⟩,⟨[Yd,Wi,Zc,YH,WT,Yu,YK,Yl,Yr,Bo,YaD,Ygm,JU,QgY,Yz,UE,YaR,UH],[2,54,54,8,6,26,26,6,9,6,52,26,2,18,17,10,6,38]⟩,⟨[Ys,QB,Jj,Yt,YL,Uc,UG,UN,Yoo,UO,R2,QfK,Yv,YbX,Jm,Rl,Yop,Ydn],[4,120,60,138,128,100,12,68,72,349,70,706,698,35,200,20,221,112]⟩,⟨[Ya,Qe,Zc,Yq,Yf,YW,Yb,QlZ,YF,K2,YA,Yx,YY,Y9,Ygs,Yv,QO,Yow],[152,48,13821,12768,11116,4607,152,11316,24,351,184,2128,4607,18428,3543,16300,16148,16850]⟩,⟨[Ya,Zc,YB,WT,RF,YJ,Yb,QlZ,Jg,JK,Yc,YQ,YE,Y6,QM6,Qb6,Yj,Yox],[4,187,432,476,8,65,4,748,20,108,56,65,252,32,2404,116,172,216]⟩,⟨[Ya,Zc,YB,Yf,RF,YJ,Yb,Jg,JK,Yc,YQ,YE,Y6,Wz,Qb6,Yj,QO,ZX],[1,187,108,187,2,63,1,5,27,14,63,250,8,385,216,230,54,572]⟩,⟨[Ya,Qa,Zc,WT,QR,RF,YJ,Yb,JK,Yc,YQ,YE,Y6,Up,Yj,QO,QgB,Qbe],[4,342,106,12,24,2,36,4,53,56,36,142,32,55,56,106,212,130]⟩,⟨[Ya,Qa,Zc,YB,WT,QR,RF,YJ,Yb,JK,Yc,YQ,YE,Y6,JC,Up,Yj,Qbe],[4,554,106,212,12,24,2,36,4,53,56,36,142,32,106,55,56,130]⟩,⟨[Ya,Qa,YB,WT,QR,YJ,Yb,JK,Yc,YQ,YE,Y6,Yj,QO,QaS,J5,BL,Yce],[2,280,108,4,16,18,2,27,28,18,72,16,28,54,54,44,27,2]⟩,⟨[Ya,Qa,YB,WT,YJ,Yb,JK,Yc,YQ,Uq,QDI,Y6,J0,QO,Qnm,J5,BL,Yce],[10,752,108,20,18,10,27,288,18,72,80,80,296,54,18,436,243,10]⟩,⟨[Ya,Zc,YB,WT,QR,QcQ,YJ,Yb,JK,YA,Yc,YQ,YE,Y6,Up,Yj,QO,Qar],[2,48,100,4,8,48,16,2,25,2,28,16,64,8,23,28,50,248]⟩,⟨[Ys,Qa,Qd,YH,Xk,Yy,YS,Y8,YV,BY,Y5,BA,JB,Y3,Ych,YoK,QWr,Yz],[697,1810,2270,4936,425,5176,10514,5257,483,65,214,428,748,8046,5257,1234,428,12982]⟩,⟨[Yd,Wi,YH,Yf,Qed,Yu,Qi,YK,Yo,Jz,QlZ,Yl,YgC,Yr,JI,Qdy,QgY,QO],[20,184,24,98,100,254,334,280,187,70,158,167,6,280,184,494,334,12]⟩,⟨[Yd,Wi,YH,Qe,Qi,YK,Yo,QlZ,Kt,Yl,YgC,Yr,Bc,JI,JM,Ydz,QgY,QO],[26,237,164,167,960,364,214,78,162,188,41,364,237,534,584,297,376,82]⟩,⟨[Yd,Ql,Wi,Zc,WT,Qj,Ja,Qi,JR,Yo,Jp,Yl,BC,Kk,YgD,Rr,YgE,QgY],[30,4,445,70,84,121,148,160,780,110,2,80,420,105,90,375,360,160]⟩,⟨[Yd,Ql,Wi,Zc,WT,Qj,Ja,Qi,JR,Yo,Jp,Yl,BC,YaZ,YgD,Rr,YgE,QgY],[30,4,445,70,84,121,148,160,780,110,2,80,420,210,195,375,360,160]⟩,⟨[Ys,Yq,Xk,Qk,Qg,Yt,QpI,YL,Uf,Yi,UN,R3,U8,ZX,QWr,YgN,YoS],[1,80,17,64,75,7,145,11,20,14,7,6,10,22,137,159,40]⟩,⟨[Yg,Qd,Qae,YS,QdI,YM,JW,JX,Y7,Y3,JD,Ue,Wj7,QLc,Qfx,Qnm,Qiz],[62,158,158,1146,191,36,14,26,28,764,191,382,764,256,26,191,666]⟩,⟨[Yg,Yq,Yf,Jx,Yt,Qi,YM,QlZ,Ya0,Yi,BT,Jq,R3,Ycf,Yv,QO,Qnm,YoY],[9,32,48,45,224,396,9,86,8,126,162,62,72,198,198,16,62,11]⟩,⟨[Yd,Wi,Yf,Ja,Yu,Qi,QdI,Yo,QlZ,Yl,Yr,KT,Ycp,JI,RE,QgY,Yz],[2,15,22,10,54,6,25,5,3,3,28,25,11,15,22,6,50]⟩,⟨[Yg,Wi,WT,Yt,Qi,JJ,YM,KV,Yi,R5,JZ,YgR,YgS,Jm,QfW,Qb6,YR,Yce],[2,36,4,50,16,36,2,9,28,36,16,18,5,18,36,22,28,2]⟩,⟨[Ys,Yq,Xk,Qd,Yt,Qw,YV,YL,Uc,Yi,BG,K7,Bu,Qo,YgS,Jm,QCj,YR],[8,4,24,101,241,48,116,4,5,112,70,70,112,8,20,10,24,112]⟩]
private theorem Yse:FQ.allOk 17 Ys0=true:=by decide +kernel
private abbrev Ys1:List FQ.C:=[⟨[Yg,Wi,QB,WT,Qae,Yt,Qi,YD,JJ,YM,KV,R5,BZ,YgR,Jm,JN,Yce],[2,10,8,4,10,28,16,28,10,2,5,14,4,3,10,28,2]⟩,⟨[Ya,Qa,Wi,Qv,WT,QcQ,Yh,JA,Yb,JP,Yc,BB,Xc,Rt,QfK,Jf,Wz,Jm],[4,260,14,44,8,20,28,14,32,11,56,14,88,28,56,91,8,22]⟩,⟨[Ys,Qa,QB,Xk,Qae,Yt,Qw,YW,YV,YL,Uc,Yi,BG,K7,Qo,Jt,Jm,Yv],[8,198,20,24,40,140,48,56,4,4,5,112,70,14,8,81,10,112]⟩,⟨[Ya,Wi,Qv,QcQ,RF,Yh,Yw,JA,Yb,JP,BB,Jl,Rt,QfK,Jf,Jm,Bd],[4,14,44,20,2,26,88,14,12,11,14,12,8,24,5,22,56]⟩,⟨[Ys,Xk,Qae,Yt,YD,YW,YV,YL,Uc,Yi,BG,Qbe,R2,ZX,Qo,Jt,Jm,Yv],[6,18,30,120,32,60,3,3,26,84,60,42,26,6,6,10,52,188]⟩,⟨[Ys,Xk,Qae,Yt,Qw,YD,YW,YV,YL,Uc,Yi,BG,Ya1,R2,Qo,Jt,Jm,Yv],[12,36,60,240,72,64,120,6,6,31,168,120,84,31,12,20,62,376]⟩,⟨[Yd,Qa,Wi,WT,QO,Qed,Yu,J1,Yo,Yk,Yr,UV,Bc,RE,RJ,QM,J8,Jb],[4,164,30,12,24,20,55,30,2,2,56,30,5,28,2,4,53,80]⟩,⟨[Ys,Qa,Yq,Xk,Qae,Yt,Qw,YV,YL,Uf,Yi,BG,K7,Bu,Qo,Ug,QO,YR],[10,20,56,30,50,256,60,226,5,14,221,128,128,221,10,162,28,221]⟩,⟨[Ys,Qa,Yq,Qae,Yt,Qw,YV,YL,Uf,Yi,BG,QjV,K7,Bu,Qo,Ug,QO,YR],[10,20,56,50,256,60,226,5,14,221,128,30,128,221,10,162,28,221]⟩,⟨[Yd,Ql,Wi,QO,Qv,Js,JR,Jp,Yl,Y4,QaS,Ypn,Yaa,Wz,QgC,Bh,Qjy,Ypo],[38,4,1940,560,199,199,1382,2,121,47,1940,159,242,122,532,532,162,242]⟩,⟨[Ye,Qa,Qg,YB,Xk,QR,QM,JS,YJ,By,Yg3,UU,YdK,Yg4,QO,BQ,Yab],[8,146,64,36,16,16,58,62,22,18,9,16,22,8,18,49,72]⟩,⟨[Yg,Qa,Qd,Wi,WT,QO,Qae,Ql,YS,J1,Rd,UV,RJ,YdO,Yaa,B6],[2,4,16,10,4,4,10,10,30,10,4,10,11,2,22,18]⟩,⟨[Ys,Yq,Xk,Qae,Yt,Qw,YD,YV,Jr,YL,Uf,BG,K7,Bu,Qo,QO,J5,JN],[10,16,30,50,126,162,140,15,30,5,4,48,48,10,10,8,102,140]⟩,⟨[Ys,Yq,Qae,Yt,YD,YW,YV,Jr,YL,Uf,JB,BG,Uh,ZX,Qo,QO,J5,JN],[50,60,74,271,932,48,47,175,3,15,44,48,106,6,6,30,206,700]⟩,⟨[Ya,Qa,Wi,YB,WT,QR,QcQ,Yh,QM,JA,Yb,Jg,JK,Yc,BB,Y6,QO,YZ],[5,78,63,36,20,112,15,126,72,63,5,10,9,70,63,112,18,182]⟩,⟨[Yg,Qa,Qd,Wi,WT,QO,Qae,Jx,Ql,YS,J1,Rd,UV,YbR,JL,Qe,Jb],[2,22,16,1,4,4,1,9,28,30,1,4,1,2,2,36,4]⟩,⟨[Ya,Wi,YB,WT,QR,QcQ,Yh,JA,Jg,JK,Yc,BB,Xc,Yg8,ZY,Bq,QO,YZ],[4,66,60,16,8,12,132,66,8,15,128,66,24,4,39,144,30,136]⟩,⟨[Ya,Qa,Wi,YB,WT,QR,QcQ,Yh,QM,JA,Jg,JK,Yc,BB,Y6,Yg8,QO,YZ],[5,78,63,36,20,112,15,126,72,63,10,9,70,63,102,5,18,182]⟩,⟨[Ys,Yq,Xk,Qae,Yt,Qc,Qw,YD,YW,YV,YL,Uf,Yi,BG,Ya1,Qo,QO,Yv],[2,8,6,10,48,30,42,4,24,1,1,2,28,24,44,2,4,72]⟩,⟨[Yd,Qa,Wi,WT,Ql,Yu,J1,YgT,Yk,Y4,UV,RJ,Qhl,Yaa,YpH,Qdy,Qfq,J3],[4,34,30,16,29,93,30,4,4,5,30,28,8,48,8,4,18,56]⟩,⟨[Ya,Qa,Wi,Qv,WT,QcQ,Yh,JA,Yb,JP,Yc,YQ,BV,Xc,Bx,QfK,Jm,YZ],[4,26,66,72,12,20,126,33,4,23,56,33,2,32,5,8,46,56]⟩,⟨[Ya,Qa,Wi,Qv,QcQ,Yh,QM,JA,Yb,JQ,JP,Yc,YQ,BV,Jl,QfK,Jm,YZ],[2,20,26,8,10,56,8,13,2,7,2,28,13,1,6,4,4,52]⟩,⟨[Ya,Wi,Zc,Qv,Yw,YJ,Yb,JP,Yc,YQ,R7,BV,Jl,Ud,Jm,Yj,Ycv],[8,128,111,128,268,1,8,32,112,1,8,4,16,20,64,96,8]⟩,⟨[Ya,Wi,Qv,QcQ,Yw,YJ,Yb,JP,Yc,YQ,BV,Jl,Rt,Bx,QfK,Jm,Yj,YpQ],[96,36,1728,480,2716,36,288,437,1344,36,48,288,192,5,576,874,748,308]⟩,⟨[Ya,Wi,Qv,WT,QcQ,Yh,Yw,JA,Yb,Jg,JP,YQ,Xc,Rt,Bx,QfK,Jm,Bd],[4,42,72,16,12,84,42,21,11,8,25,21,46,7,7,14,50,56]⟩,⟨[Ya,Wi,Qv,WT,QR,QcQ,Yh,Yw,JA,YJ,Yb,JQ,JP,YA,YQ,Y6,Jm,Bd],[4,16,20,8,16,4,53,48,5,6,4,9,5,4,11,16,10,56]⟩,⟨[Ys,QB,Xk,QR,Qae,YD,YL,Uc,Yi,UN,YpX,Uh,Bu,ZX,Qo,Us,Jm,Yv],[36,568,54,76,420,994,37,142,504,114,38,54,1,76,74,120,284,274]⟩,⟨[Ya,Qa,Wi,Qv,WT,QR,Yh,JA,Yb,Jg,JP,Yc,YQ,R7,Xc,Bx,Jm,YZ],[16,54,234,240,88,48,492,117,16,80,77,224,117,24,128,17,154,224]⟩,⟨[Ya,Qa,Wi,Qv,WT,QR,Yf,Yh,JA,Yb,Jg,JP,Yc,YQ,R7,Y6,Jm,YZ],[4,6,46,40,32,84,10,118,23,4,20,10,56,23,26,32,20,88]⟩,⟨[Ya,Qa,Wi,Qv,Qc0,QcQ,YJ,JP,Yc,YQ,YdY,RO,Y6,Yhm,QfK,Jm,Ya8,Yp1],[1,70,47,116,39,95,5,29,14,5,1,1,6,21,162,58,90,34]⟩,⟨[Qg,Wi,Zc,Qv,Qc,RF,YJ,Yb,YdZ,JP,YQ,RO,Jl,Rt,QfK,Jm,Yp2,Yj],[4,126,103,120,2,26,23,264,2,30,23,66,122,264,764,60,128,4]⟩,⟨[Ya,Qa,Wi,Qv,WT,QR,QcQ,Yw,YJ,Yb,JP,Yc,YQ,RO,Y6,Bx,Jm,Ya9],[4,93,1,80,12,24,20,84,1,4,26,56,1,4,32,6,52,44]⟩]
private theorem YrO:FQ.allOk 17 Ys1=true:=by decide +kernel
private abbrev Ys2:List FQ.C:=[⟨[Ya,Qa,Wi,Qv,WT,QR,QcQ,Yh,JA,Yb,JQ,JP,Yc,YQ,BV,Y6,Jm,YZ],[2,16,30,24,6,12,10,60,15,2,3,6,28,15,1,16,12,44]⟩,⟨[Yd,Wi,Zc,QR,WT,Qed,Yu,Qi,YK,Yo,Jz,Yk,Yp3,Yr,JM,QM,Jm,Yz],[2,14,14,28,6,10,3,12,58,1,3,1,7,28,14,2,14,30]⟩,⟨[Ya,Wi,Qv,WT,QcQ,Yw,YJ,Yb,JP,Yc,YQ,Uq,BV,Y6,Jl,Jm,Vq,Yj],[16,9,240,24,80,492,9,16,60,224,9,12,8,32,24,120,151,176]⟩,⟨[Ya,Wi,Qv,WT,QcQ,Yw,YJ,Yb,JP,Yc,YQ,R7,BV,Y6,Jl,Jm,Vq,Yj],[16,9,240,24,80,492,9,16,60,224,9,24,20,32,24,120,151,176]⟩,⟨[Ya,Wi,Zc,Qv,WT,Yw,YJ,Yb,JQ,JP,Yc,YQ,BV,Y6,Jm,Qfq,Yad,Yj],[8,48,37,128,48,228,11,8,4,32,112,11,16,64,64,48,20,96]⟩,⟨[Ya,Zc,Qv,Qc,YJ,JP,Yc,Kb,YQ,BV,QfK,QdT,Bx,Yhr,Jm,Yad,Yj,Yhj],[6,643,108,348,129,114,84,18,129,172,688,404,87,24,228,189,432,386]⟩,⟨[Ya,Wi,Qv,QR,Qc,Yh,YJ,Yb,JP,Yc,YQ,Uq,QdT,Y6,Jm,Qar,Yad,Ycv],[2,15,8,16,28,37,11,2,2,28,11,7,4,16,4,55,19,2]⟩,⟨[Ya,Wi,Qv,WT,Yh,Yw,YJ,Yb,JP,Yc,YQ,Uq,QDI,Y6,Jm,Qiz,Yad,Yj],[4,4,44,8,9,100,4,4,11,56,4,7,32,32,22,8,10,28]⟩,⟨[Ya,Wi,Qv,Yh,YJ,JP,Yc,Kb,YQ,R7,QDI,QLc,Y6,Yhr,Jm,Qar,Qiz,Yad],[8,37,32,204,37,8,112,6,37,56,148,12,36,14,16,113,72,20]⟩,⟨[Ya,Wi,Zc,Qv,QcQ,Yw,YJ,Yb,JQ,JP,Yc,YQ,BV,Y6,Yp4,Jm,Qiz,Yj],[16,352,295,240,80,492,57,112,12,60,224,57,80,320,96,120,96,176]⟩,⟨[Ya,Qa,WT,QR,QcQ,YJ,Yb,JK,Yc,YQ,QaS,YE,Y6,Bx,QO,QgB,Yj,Ycw],[4,344,8,32,12,63,4,81,56,63,189,252,32,27,162,432,164,8]⟩,⟨[Ya,Qa,YB,WT,YJ,Yb,JK,Yc,YQ,BV,QaS,YE,Y6,QfK,Qb6,Yj,Ycw,Yp8],[16,2492,1728,440,405,16,432,224,405,204,603,1008,128,688,1044,1268,80,864]⟩,⟨[Ya,Wi,WT,QR,QcQ,Yw,YJ,Yb,JP,Yc,YQ,Uq,BV,QaS,Y6,Qhl,Qz5,Yj],[16,160,48,96,80,492,9,16,60,224,9,12,8,151,128,120,240,176]⟩,⟨[Ya,Wi,WT,QR,QcQ,Yw,YJ,Yb,JP,Yc,YQ,R7,BV,QaS,Y6,Qhl,Qz5,Yj],[16,160,48,96,80,492,9,16,60,224,9,24,20,151,128,120,240,176]⟩,⟨[Ya,Qa,YB,WT,QR,QcQ,YJ,Yb,JK,Yc,YQ,QaS,YE,Y6,JC,Qb6,Yj,Yp9],[4,776,432,8,32,20,63,4,108,56,63,189,252,32,224,108,164,8]⟩,⟨[Ya,Qa,YB,WT,YJ,JK,Yc,YQ,YdY,RO,QaS,YE,Jl,QO,J5,BL,Yj],[2,280,108,3,18,27,28,18,2,2,56,74,3,54,44,27,32]⟩,⟨[Ya,Qa,YB,QcQ,YJ,Yb,JK,Yc,YQ,RO,QaS,YE,Jl,Rt,QfK,JC,Qb6,Yj],[4,776,432,20,65,12,108,56,65,4,191,256,12,8,24,216,108,172]⟩,⟨[Ys,Qa,Qd,QB,Qw,YL,Uc,JB,RP,Yi,QfK,QjV,U8,Qo,Vm,Yv,Yqg,Yht],[12,764,16,1280,710,285,320,15,4,158,546,594,273,570,230,388,575,640]⟩,⟨[Yd,Qa,Zc,Qed,Yk,Yr,Bo,QfK,QdT,YO,U7,QM,QgB,QO,Yz,Rx,Yhv,Yhw],[4,438,94,20,29,9,12,26,66,94,13,58,8,29,17,94,108,29]⟩,⟨[Ys,Qa,Qd,QR,YS,BY,YL,Y3,Yqn,QjV,Yqo,Jf,Us,Jt,QgB,QO,Rl,Yht],[20,430,12,380,330,6,160,280,330,42,140,320,29,91,380,160,152,160]⟩,⟨[Yd,Qa,Ql,Qj,Ja,Js,YK,QdI,Yk,UB,Qdy,Yqp,QdT,RI,YgB,QM,QO,Yhw],[3,3,10,5,13,15,48,5,1,2,14,5,6,5,68,2,2,2]⟩,⟨[Yd,Qa,Zc,QdI,Yo,BH,Yk,Yr,JD,Qhl,QdT,YO,JM,UR,QM,RG,Yz,Ycn],[8,552,135,45,30,136,54,112,45,152,260,180,108,76,108,48,220,168]⟩,⟨[Ya,Qa,Wi,YB,Qc0,QcQ,YJ,Yb,JK,Yc,YQ,RO,QfK,Y6,YhC,Yj,YcB,YhD],[4,841,65,216,136,20,65,4,54,56,65,260,892,32,202,172,54,108]⟩,⟨[Ya,Wi,YB,QR,QcQ,YJ,Yb,JK,Yc,YQ,QdT,YE,Y6,Jf,Yj,YhE,Ycw,YhD],[6,172,324,48,18,388,6,81,752,388,12,216,48,81,752,1336,12,162]⟩,⟨[Yd,Qa,QO,Qj,Yf,Ja,Qg,QdI,Yk,JD,QdT,YO,JM,J8,Yz,YhG,YhH,Yea],[10,663,236,1,5,50,196,64,10,64,55,64,256,270,256,140,96,20]⟩,⟨[Yd,Qa,QO,Ja,Qg,QdI,Yk,JD,QdT,YO,JM,J8,Yz,YhG,YhH,YhJ,Yea],[1,68,22,5,18,6,1,6,4,6,24,27,24,14,9,1,1]⟩,⟨[Ql,Zc,QO,Qed,Yo,Yl,Yag,QdT,RI,YaY,QfW,Rs,KE,Ya6,KF,YhK,YhL,YhM],[8,44,6,102,3,3,2,4,44,64,64,54,5,24,64,44,5,6]⟩,⟨[Yd,Qa,Ja,Qg,QdI,Yk,JD,Qhl,QdT,YO,JM,RG,J8,Yz,YhL,YqA,Yeb,YqB],[39,2772,911,542,194,377,194,438,494,194,776,358,1111,776,546,208,169,230]⟩,⟨[Ql,Zc,Qc0,QO,Qed,Yo,Yl,Yag,RI,YaY,QfW,Rs,Ya6,KF,YhK,YqS,YhM],[16,88,12,12,144,6,6,4,88,108,108,108,23,108,88,5,12]⟩,⟨[Ya,Wi,YB,Qj,YG,RF,YJ,Yb,Yc,YQ,QfK,QdT,Xc,Rt,Bx,QO,Yj,Yh5],[16,2,1728,928,80,8,2,1100,224,2,2200,48,2296,1084,432,1549,1952,1549]⟩,⟨[Ya,Zc,YB,QR,YG,YJ,Yb,JK,Yc,YQ,QdT,YE,Y6,Bx,QO,Yj,Ycw,Yh5],[1,45,108,8,3,15,1,21,14,15,2,60,8,6,139,38,2,97]⟩,⟨[Yd,Qa,Wi,WT,QO,Qed,Ja,Yu,Yo,Yk,JD,YO,Ru,UR,Yaa,WOY,J3,YhJ],[4,23,3,12,24,12,8,108,58,2,35,32,35,56,140,56,56,4]⟩]
private theorem Ysf:FQ.allOk 17 Ys2=true:=by decide +kernel
private abbrev Ys3:List FQ.C:=[⟨[Yg,Qa,Qd,Wi,WT,QO,Qae,Jx,YS,J1,Jz,Rd,JD,RJ,YdO,Yaa,B6],[6,12,48,40,12,12,20,10,90,20,10,12,20,33,6,66,54]⟩,⟨[Yg,Qd,Wi,WT,Jx,YS,B8,YM,JX,Y7,JD,Bc,QaS,BZ,BU,Qhl,Yek,B6],[10,70,70,6,24,51,84,20,14,3,15,9,55,15,24,2,2,84]⟩,⟨[Yd,Ql,Wi,Ja,Js,JR,BH,Yk,UB,Y4,Yag,YaZ,QaS,Rj,Qhl,Yek,QM,Bh],[142,1528,1284,202,218,802,76,61,264,42,52,218,1284,183,316,752,122,802]⟩,⟨[Yd,Qa,Zc,WT,Ja,YK,Y8,Yo,Yk,Yr,YT,YO,JU,Qfx,QM,Qdy,QfK,Yz],[12,108,69,36,60,308,23,6,6,168,23,92,16,12,12,84,64,232]⟩,⟨[Yd,Qa,Ql,Zc,WT,Ja,Qiy,Yk,UB,BC,Bo,Uj,RI,Qfx,QM,QsN,KF,Ycn],[7,338,40,99,126,27,33,60,8,66,61,33,132,128,120,96,66,117]⟩,⟨[Yg,Qa,Qd,QO,Qae,QdI,JX,Y3,Br,JD,QaS,YO,Qfx,Rf,Yz,YrD],[1,20,10,9,12,3,2,6,1,3,9,12,11,9,6,9]⟩,⟨[Yg,Qd,Zc,Yq,Qae,Jx,YD,YW,Ya0,JX,Br,JD,YO,Qfx,YcA,QO],[1,10,3,4,2,1,8,1,1,2,1,1,4,2,12,2]⟩,⟨[Yd,Ql,Zc,Qc0,Ja,Qiy,Yo,Yk,UB,Y4,BC,Uj,RI,Qfx,QM,QvW,QCj,Vq],[14,200,27,24,6,9,10,24,40,6,36,9,36,88,48,60,36,188]⟩,⟨[Yg,Qa,Qd,Wi,WT,QO,YS,J1,Jz,WFf,Rd,Y3,JD,YbR,JL,Qdy,Jb],[2,4,16,10,4,4,25,5,5,5,4,18,5,2,2,10,22]⟩,⟨[YC,Qa,Qe,Yq,Xk,QR,QcQ,Yp,Jr,RR,BW,Yx,Ybk,J9,Jf,QO,YR],[2,64,16,20,4,4,10,10,10,5,4,18,2,2,15,10,22]⟩,⟨[Ya,Qa,WT,QR,YG,YJ,Yb,JK,YA,YQ,QaS,YE,Y6,Qb6,QO,QgB,Yj,BO],[2,204,4,8,2,13,2,48,2,13,95,108,8,44,96,192,44,56]⟩,⟨[Yd,Qa,WT,QR,Qed,Yu,YaF,Yo,Yk,Yjm,QaS,YO,YaQ,Qfx,QM,Qhl,QCj,Rx],[2,54,6,14,10,44,14,1,1,4,12,12,14,2,2,8,16,56]⟩,⟨[Ys,Qa,Jj,QR,Qae,Qw,YV,Y5,Uf,R3,KG,Vm,Yv,BX,Yh0,Yjq,Yjr],[2,172,122,142,10,126,65,63,54,142,200,58,58,256,126,2,108]⟩,⟨[Ys,Qa,QR,Qae,Yt,YD,YV,YL,Uc,Yi,RB,QjV,R3,ZX,Qo,BX,Ybo],[4,48,28,20,85,40,2,2,17,12,3,12,28,4,4,88,34]⟩,⟨[Ys,Qa,QR,Qae,Yt,YD,YL,Uc,Yi,UN,QjV,R3,U8,ZX,Qo,BX,Ybo],[4,48,34,20,94,34,5,20,12,6,12,24,1,10,10,88,40]⟩,⟨[Ya,Zc,YB,WT,QR,YG,YJ,Yb,JK,Yc,YQ,BV,YE,Y6,QO,Qar,Yj,YcM],[8,204,488,24,48,40,72,8,122,112,72,4,276,64,244,1164,112,47]⟩,⟨[Ya,Wi,YB,WT,QR,QcQ,YJ,Yb,JK,Yc,YQ,RO,YE,Y6,Jf,QO,Yj,YhE],[2,20,108,6,12,10,94,2,27,178,94,2,74,16,27,54,182,300]⟩,⟨[Yd,Qa,Zc,WT,Qed,Ja,Qi,YK,QdI,Yo,Yk,Yr,JD,YO,RE,Ybp,QM,Yz],[2,10,12,6,6,4,12,54,4,1,1,28,4,16,14,14,2,28]⟩,⟨[Yd,Qa,Zc,WT,Qed,Ja,Qi,YK,QdI,Yo,Yk,Yr,JD,YO,RE,RJ,QM,Yz],[2,10,12,6,6,4,12,54,4,1,1,28,4,16,14,7,2,42]⟩,⟨[Ya,Qe,Wi,Qc0,Qj,YG,YU,Yb,Yao,JV,Yx,BT,UX,QfK,YcP,Vq,QfW,JC],[11,160,18,5,7,55,22,27,35,40,54,9,9,86,16,9,140,70]⟩,⟨[Ya,Wi,WT,QR,Qj,YG,Yw,YJ,Yb,JP,Yc,YQ,RO,Y6,Qy4,Vq,Qz5,YjR],[4,1,12,56,4,20,116,1,4,8,56,1,4,64,64,3,32,16]⟩,⟨[Ya,Qe,Wi,QB,Qc0,Yp,YU,Yb,YF,K2,YA,Yx,BT,Jq,UX,QfK,Vq,Qhl],[19,6,439,616,89,287,266,19,3,154,23,266,19,325,57,418,183,308]⟩,⟨[Ya,Qe,Wi,Yq,Qc0,Qj,YG,Yb,YF,Yao,Yx,BT,Jq,UX,QfK,Yb3,QO,Qar],[10,8,185,840,112,367,46,10,4,210,280,10,55,65,500,280,420,1490]⟩,⟨[Ya,Qe,Wi,Zc,QB,Qc0,YG,YU,Yb,YF,K2,YA,Yx,BT,UX,QfK,UL,Qhl],[4,2,18,10,16,2,7,88,4,1,4,3,24,4,4,24,64,8]⟩,⟨[Ya,Qa,Qe,Qc0,Qj,Yb,Yao,YA,JV,Yx,Jq,Yac,YdX,YcP,QfK,QfW,JC],[44,132,544,188,152,182,207,55,136,276,59,138,59,138,788,828,414]⟩,⟨[Ya,Qe,Yq,Qc0,Yp,YU,YW,Yb,YF,YA,Yx,YY,Uk,YjU,Yej,Qhl,UL,QCj],[9,10,10,8,66,72,10,43,5,10,72,10,36,10,34,36,108,10]⟩,⟨[Yd,Wi,YH,Qc0,Ja,Yu,Yo,Yk,Y4,Yr,Ue,JI,UR,Qfx,QM,QDI,QsM],[3,18,9,5,6,39,19,5,14,42,21,18,21,10,10,9,47]⟩,⟨[Yg,Qa,Qd,Wi,Yq,Qj,Jx,YS,Ya0,JX,JI,R3,Yei,Qfx,YjW],[1,20,10,6,12,12,3,6,3,2,6,2,1,2,6]⟩,⟨[Ys,QB,Xk,Qk,Be,Yt,Qc,Qw,YV,YL,Uc,Yi,UN,Ya1,U8,Qo,Yv,Qhl],[6,40,18,10,30,172,306,342,89,89,10,84,172,520,172,178,260,20]⟩,⟨[Yd,Ql,Wi,Qc0,QO,Js,Yo,Jp,Yk,BC,YaZ,Rr,Yj0,Qfx,QM,Vq,KF,YeR],[1,10,30,12,48,146,47,5,46,14,116,30,92,92,92,572,170,194]⟩,⟨[Yd,Ql,Wi,Qj,Yf,Ja,Js,Qi,QlZ,Jp,Yk,Yag,BC,YaZ,Rr,YeT,QM,KF],[179,914,1249,285,401,874,3210,3564,766,21,179,218,1961,1961,1249,1961,358,1961]⟩,⟨[YC,Qe,Yq,QO,Yp,YU,Ji,Yx,BG,Ycd,Yhe,Kg,Ud,ZY,Vq,QlK,Qfw,YR],[6,40,8,116,60,104,8,52,30,30,56,2,11,65,262,100,12,60]⟩]
private theorem Ysg:FQ.allOk 17 Ys3=true:=by decide +kernel
private abbrev Ys4:List FQ.C:=[⟨[Ya,Qa,Qe,Wi,Yq,WT,QO,Yp,JJ,Yb,YF,YA,Yx,YY,Ba,Bp,Jf,YR],[57,1288,26,460,152,64,76,751,230,95,13,68,798,230,169,38,351,798]⟩,⟨[Ya,Qe,Wi,Yq,QO,Yp,JJ,Yb,Jh,YF,YA,Yx,YY,Rk,Bp,Wz,Qar,YR],[14,4,110,136,68,263,55,12,43,2,17,196,55,36,34,38,242,196]⟩,⟨[Ya,Qe,Wi,Yq,QO,Yf,Yp,JJ,QGn,YF,YA,Yx,Ybw,Rk,Bp,Wz,Qar,YR],[38,4,266,760,380,290,532,266,133,2,47,532,266,228,190,170,1022,532]⟩,⟨[Ya,Qe,Wi,Yq,QO,Yf,Yp,JJ,QGn,YF,YA,Yx,Re,YcU,Bp,Wz,Qar,YR],[38,4,266,304,380,24,228,266,551,2,47,532,266,114,76,170,566,532]⟩,⟨[Ya,Qe,Wi,Yq,QO,QcQ,Yp,JJ,Jh,YF,YA,Yx,YY,YcU,Bp,Wz,Qar,YR],[10,4,66,48,68,28,213,33,37,2,5,140,33,22,12,38,138,140]⟩,⟨[Ya,Qe,Wi,Yq,QO,Yf,Yp,JJ,QGn,YF,YA,Yx,Ybw,YcU,Bp,Wz,Qar,YR],[38,4,266,304,380,290,760,266,19,2,47,532,266,114,76,170,566,532]⟩,⟨[Yg,Qd,Zc,WT,YS,YM,JX,Y3,JD,Ycp,YO,BZ,UR,YeF,Vq,Qdy,Yz],[8,60,1,6,108,62,12,64,37,2,38,37,66,136,32,28,68]⟩,⟨[Yg,Wi,QB,WT,Qae,Yt,Qi,YD,YM,KV,Y7,Yi,YY,Ba,Jq,BZ,Qhl,Vq],[2,40,76,4,2,39,8,28,2,19,2,28,2,7,38,2,38,34]⟩,⟨[Ys,QB,Xk,QR,Qae,Yt,Jr,YL,Uc,Yi,UG,UN,U8,Yg6,Qhl,Ykv,Vq,Yv],[2,20,6,12,10,59,5,28,5,28,6,54,20,56,10,56,10,12]⟩,⟨[Ya,Wi,Qv,QcQ,Yw,YJ,Yb,JP,Yc,YQ,BV,Jl,Rt,QfK,Jm,Vq,KB,Yj],[8,3,144,88,276,3,24,36,112,3,4,24,16,48,72,149,24,112]⟩,⟨[Ya,Wi,QcQ,Yw,YJ,Yb,JP,Yc,YQ,BV,Jl,Rt,QfK,Qhl,Vq,Qz5,KB,Yj],[8,3,88,276,3,24,36,112,3,4,24,16,48,72,149,144,24,112]⟩,⟨[Yd,Qa,Qc0,Qed,QdI,Yk,Yr,JD,Ycp,Qhl,YO,UC,YkB,Qfx,Yz,YkC,Ye7],[2,172,53,64,18,2,28,18,54,220,18,3,56,4,32,54,4]⟩,⟨[Ys,Qa,QR,Qae,Yt,YV,YL,Uc,Yi,UN,Uh,U8,ZX,KG,YkJ,Ybo,YkK],[7,281,148,193,107,21,19,76,214,107,21,33,38,232,158,152,38]⟩,⟨[Ys,Xk,Yy,Yt,Qw,YD,Rc,Y5,Uc,Yi,YkL,YkM,Uh,Vq,Yv,Ybo,YkN],[2,13,5,17,30,42,10,15,5,28,17,17,3,20,2,10,30]⟩,⟨[Yg,Wi,QB,Qc0,Qae,Yt,YD,YM,KV,Yi,YcV,Jq,YkX,UX,Qfx,YcW,Qhl,Vq],[1,30,48,7,5,17,22,1,12,14,1,22,2,4,34,34,24,13]⟩,⟨[Yg,Wi,Yq,WT,Yf,Qae,Qi,YW,YM,Yi,YY,Ba,JZ,R9,BI,Qar,J5,Yv],[16,73,1728,488,440,80,1876,73,880,224,73,292,1876,432,432,1861,20,932]⟩,⟨[Ya,Zc,YB,QR,YG,YJ,Yb,JK,Yc,YQ,YE,Y6,YhC,Qhl,Wz,UD,Yj,Ylb],[1,42,108,6,5,14,1,27,14,14,56,8,1,43,4,22,34,97]⟩,⟨[Ya,Qe,Zc,Yq,QO,YG,YU,YW,Yb,YF,YA,Yx,YY,Y9,Bp,Wz,Qar,Yff],[27,26,75,160,80,86,278,25,67,13,9,378,25,100,40,66,890,189]⟩,⟨[Ya,Qe,Wi,Zc,QB,WT,Yf,QcQ,Yp,YU,Yb,YF,K2,Yx,BT,YcP,UL,Qhl],[39,58,180,180,288,44,14,166,134,556,173,29,72,268,134,134,556,144]⟩,⟨[Ya,Qe,Yq,Qc0,QcQ,Yp,YU,YW,Yb,YF,Yx,YY,Qhl,Y9,Kf,Bp,UL,KO],[90,84,240,14,408,867,1014,368,150,42,34,368,512,526,79,60,2452,141]⟩,⟨[Ya,Qe,Wi,Yq,Qc0,Qj,YU,YW,Yb,YF,YA,Yx,YY,Qhl,Kf,Bp,UL,Qar],[570,260,2223,1520,1336,1404,11020,247,950,130,680,3952,247,7144,988,380,8056,2079]⟩,⟨[Yg,Zc,Yq,WT,Yf,Qae,Qi,YD,YW,YM,Yi,YY,Y9,JZ,R9,BI,Qar,Yv],[16,117,16,60,12,80,144,428,39,24,224,39,156,144,4,4,96,368]⟩,⟨[Ya,Zc,YB,WT,Yf,QcQ,Yw,YJ,Yb,JK,Yc,YQ,YE,Y6,Yhm,Qar,Yj,YlF],[8,69,112,12,4,40,132,31,8,28,112,31,116,64,8,376,80,56]⟩,⟨[Ya,Zc,YB,YG,YJ,JK,Yc,Kb,YQ,YdY,R7,QDI,QLc,Wz,QO,Qar,Qfw,Yfm],[2,51,216,10,7,54,28,6,7,8,14,44,10,32,108,388,44,58]⟩,⟨[Ya,Qe,Wi,Yq,QO,Yp,YU,JJ,YW,Yb,Jh,YF,YA,Re,Bp,Wz,Bq,JE],[153,90,550,792,396,142,2576,550,48,351,142,45,180,598,198,288,1252,2768]⟩,⟨[Ya,Qe,Wi,Yq,WT,QO,Yp,YU,JJ,Yb,YF,YA,YY,Ba,Bp,Wz,Bq,JE],[16,8,40,56,12,28,33,268,20,30,4,19,20,47,14,10,88,268]⟩,⟨[Yg,Qd,Wi,YS,YM,WFf,JX,Y3,UV,QaS,BZ,Qhl,BU,Yek,Qdy,Jb],[1,10,7,6,5,3,2,6,3,7,3,2,6,2,3,6]⟩,⟨[Yg,Qa,Qd,Wi,Yq,WT,QO,Qae,Qi,JJ,JW,Y7,Yi,Re,BI,J2,Jt,YR],[56,3140,26,427,56,110,28,191,140,427,13,19,784,427,14,70,1246,784]⟩,⟨[Yg,Qd,Wi,Yq,Qc0,QO,Yf,Qae,Qi,JJ,JW,Yi,Re,BI,J2,Qar,Qiz,YR],[20,12,375,1800,209,900,213,94,940,375,6,280,375,450,470,2257,928,280]⟩,⟨[Ya,Qe,Wi,Yq,Qc0,QO,Yf,QcQ,Yp,JJ,Yb,YF,Yx,Ybw,Bp,Qar,Qiz,YR],[25,34,175,280,53,140,176,108,350,175,95,17,350,175,70,529,156,350]⟩,⟨[Yg,Qa,Qd,Wi,Yq,QO,Qae,Qi,JJ,JW,Y7,Yi,Re,QdT,BI,J2,Jt,YR],[56,3140,26,427,56,28,191,140,427,13,19,784,427,110,14,70,1246,784]⟩,⟨[Yg,Qd,Wi,Yf,YlU,YS,B8,J1,YM,Jz,JW,JX,Y7,KT,BZ,Qhl,Ug,B6],[4802,1956,13444,7214,3889,27750,72588,13444,4706,4703,738,96,5794,13468,24,15556,11488,72588]⟩]
private theorem Ysh:FQ.allOk 17 Ys4=true:=by decide +kernel
private abbrev Ys5:List FQ.C:=[⟨[YC,Qa,Qe,Jy,Qd,Yp,QM,Jr,Bw,Ki,Ji,Jo,QfK,UO,Ux,Qhl,Qg,JE],[10,40,72,11,104,111,12,7,1,4,14,6,6,7,4,8,140,14]⟩,⟨[Yg,Qa,Qd,Wi,Yq,WT,QO,Qae,Qi,JJ,JW,Yi,Re,BI,J2,Jt,QGp,YR],[20,1116,12,162,20,42,10,94,50,162,6,280,162,5,25,445,38,318]⟩,⟨[Yg,Qd,Wi,Yq,QO,Yf,Qi,JJ,WFf,JW,Y7,Yi,Re,QdT,BI,J2,Qar,YR],[76,8,675,840,420,191,572,675,1500,4,94,1064,675,313,210,286,1507,1064]⟩,⟨[Ya,Qe,Wi,Yq,WT,Yp,JJ,Yb,Jh,YF,YA,Yx,YY,Wj7,Bp,Qw,Qar,YR],[110,52,890,328,121,2105,445,192,325,26,131,1540,445,164,82,13,1166,1540]⟩,⟨[Ya,Qe,Wi,Yq,WT,Yf,QcQ,Yp,JJ,Yb,YF,YA,Yx,Ybw,Wj7,Bp,Qar,YR],[35,32,245,392,74,301,3,490,245,133,16,39,490,245,196,98,608,490]⟩,⟨[YC,Qe,YB,Xk,Yy,Qw,Yw,YJ,Bw,Yb9,Jo,Yc,R4,KR,RW,RX,Qhl,Yj],[380,40,5208,3109,2499,11136,7248,2335,20,1292,470,5320,2335,2594,2594,2974,2584,16456]⟩,⟨[YC,Qe,Yq,Xk,Yy,Yp,Qw,YU,Bw,Ki,Jo,Yx,UN,UO,Ux,J9,Qhl,Yv],[190,20,736,1788,1483,2335,6502,1756,10,179,235,2660,2335,2698,363,553,358,4492]⟩,⟨[Yd,Ql,Wi,WT,Yf,Qv,Js,JR,BJ,Yo,Jp,Yl,Y4,U0,QaS,Rj,QgY,Bh],[58,52,372,41,11,166,166,812,163,218,26,80,66,163,209,80,160,812]⟩,⟨[Yd,Ql,Wi,Yf,Qi,YK,J1,YbP,Jp,Yl,Y4,Re,Qhl,QdT,RJ,JL,QgY,J3],[380,40,1868,362,3066,4842,1868,3708,20,457,470,1868,478,972,239,837,914,5320]⟩,⟨[Yd,Ql,Wi,WT,Js,Qi,JR,BJ,Yo,Ub,Jp,Yl,UB,Y4,Uj,Yax,QgY,Bh],[385,276,896,508,2787,806,5238,448,235,995,43,155,38,461,448,267,310,5238]⟩,⟨[Yd,Ql,Wi,WT,Yf,Js,JR,BJ,Yo,Ub,Jp,Yl,Y4,Ydh,Rj,QgY,Qw,Bh],[263,134,618,78,420,1478,3682,618,505,242,67,121,312,618,121,242,254,3682]⟩,⟨[YC,Qe,YB,Yy,Qw,Yw,YJ,QpI,Bw,Yb9,Jo,Yc,R4,KR,RW,RX,Qhl,Yj],[2964,312,35648,7678,64476,57778,15104,12436,156,5725,3666,41496,15104,14637,14637,17601,11450,105972]⟩,⟨[Yg,Qd,Wi,Qc0,QR,Ql,YS,Qc,Jz,KV,JX,Y7,Rd,QaS,YfM,JL,Qhl,Qe],[136,1332,208,16,148,1024,1059,478,35,74,140,135,158,208,74,70,148,1898]⟩,⟨[YC,Qa,Qe,QR,Qd,Yp,YU,JH,Jr,RY,Ki,Ji,Xc,QjV,UO,Ux,Qhl,JE],[12,42,20,14,101,140,148,17,39,56,9,4,98,58,2,9,18,152]⟩,⟨[YC,Qa,Qe,Yq,Xk,Yy,Yp,YU,Jr,Bw,Ki,Jo,QDI,Ybk,Ux,J9,Qhl,JE],[380,1300,40,1448,904,294,1330,6858,1330,20,27,470,2316,769,389,769,54,5320]⟩,⟨[Ya,Qa,Qe,Wi,Yq,WT,QO,QcQ,Yp,JJ,YF,YA,Yx,R5,Bp,YaA,Jf,YR],[56,1432,26,427,56,110,168,191,854,427,13,19,784,427,14,70,392,924]⟩,⟨[YC,Qe,YB,Yy,Qw,Yw,YJ,QpI,Bw,Yb9,Jo,Yc,R4,KR,RW,YfN,Qhl,Yj],[2964,312,35648,7678,64476,57778,15104,12436,156,5725,3666,41496,15104,32238,14637,17601,11450,105972]⟩,⟨[YC,Qe,Yq,Xk,Yy,Yp,Qw,YU,Bw,Ki,Jo,Yx,UN,UO,Ux,YbJ,Qhl,Yv],[190,20,736,1788,1483,2335,6502,1756,10,179,235,2660,2335,3251,363,553,358,4492]⟩,⟨[YC,Qe,Qd,Yp,QM,JH,Jr,Ki,Ji,Jo,BW,UO,Ux,Qhl,Qg,JE],[2,18,17,18,4,1,1,1,2,2,2,1,1,2,26,2]⟩,⟨[YC,Qa,Qe,QR,Yp,YU,JH,Jr,QGn,RY,Ki,Ji,Xc,QjV,UO,Ux,Qhl,JE],[12,42,20,14,39,148,17,39,101,56,9,4,98,58,2,9,18,152]⟩,⟨[Ya,Qa,Qe,Wi,WT,QR,Qj,JA,YJ,Yb,JK,YA,JV,Yc,Yaq,RU,JC,QgB],[80,2317,416,215,88,72,2282,215,215,116,1200,100,104,860,430,36,2400,4944]⟩,⟨[Ya,Qa,Zc,WT,QR,Qj,Qc,YJ,Yb,JQ,JK,YA,Yc,YQ,R7,JC,QgB,Yfm],[2,118,29,2,4,44,6,7,2,6,42,4,28,7,2,84,168,36]⟩,⟨[Ya,Qa,Qe,Wi,Qc0,Qj,YG,YU,Yb,Yao,JV,Yx,BT,UX,QfK,JC,QfW,Yda],[3,15,32,14,5,11,15,22,3,11,8,22,1,5,38,22,44,4]⟩,⟨[Ya,Qe,Wi,Yf,YG,Yp,Yb,Jg,Yao,JV,Yx,BT,YdX,JC,QfW,Yda,YfR],[3,32,4,4,11,26,3,4,7,8,22,22,11,14,28,15,22]⟩,⟨[YC,Qa,Qe,Qk,Yy,YfE,Yp,Qw,QpI,RR,Ji,Jo,Yx,UN,UO,JC,QfW],[6,77,30,62,8,15,45,54,11,45,6,6,60,60,30,90,180]⟩,⟨[YC,Qa,Qe,Yq,Xk,QR,Jy,Yp,QM,Jr,RR,BW,Yx,Ybk,J9,JC,QbF,YR],[18,396,224,340,36,36,90,65,60,65,85,56,112,18,18,170,20,148]⟩,⟨[YC,Qa,Qe,Yq,Jy,Yp,QM,Jr,QGn,RR,Ji,BW,U8,J9,JC,QfK,QbF,JE],[10,48,132,92,30,15,4,15,4,23,20,8,20,10,46,40,8,40]⟩,⟨[YC,Qe,Yq,Qc,Yp,QM,YU,Jr,RR,Ji,Jo,BW,Ux,ZX,JC,QDI,QCj,JE],[60,432,328,4,125,48,500,125,39,80,56,8,20,80,78,40,92,500]⟩,⟨[Ys,Qa,Qd,YH,Xk,YS,Qw,YV,RN,Y5,YbL,BA,JB,Y3,JC,Uz,QbF,Jb],[4,56,40,60,12,12,4,2,12,6,15,8,3,24,30,12,30,24]⟩,⟨[Yd,Qa,Ql,Wi,WT,Yf,Js,Qi,Jp,Yl,Y4,BC,YaZ,Rr,YeT,Yax,KE,KF],[114,68,12,700,932,749,2565,4578,6,155,141,1596,1865,700,1865,269,310,2134]⟩,⟨[Ys,Qa,Qd,YH,Xk,YS,B8,YV,RN,Y5,YbL,BA,JB,YfT,JC,Uz,QbF,B6],[32,20,220,160,60,69,272,6,69,20,40,44,29,2,80,40,118,272]⟩,⟨[YC,Qa,Qe,Yq,Jy,Yp,QM,Jr,QGn,RR,Ji,BW,UO,Bu,QfK,JC,QbF,JE],[10,48,132,92,30,15,4,15,4,23,20,8,20,10,40,46,8,40]⟩]
private theorem YrZ:FQ.allOk 17 Ys5=true:=by decide +kernel
private abbrev Ys7:List FQ.C:=[⟨[Ys,Qa,Qd,Yq,Yy,QpI,BY,YL,Uf,JB,Yi,UO,Bu,Ye5,ZX,JC,Ri,Qnm],[38,4547,4,3420,708,769,2,836,589,47,532,266,532,266,2204,1178,1672,3800]⟩,⟨[YC,Qa,Qe,Yq,Xk,QR,Yp,QM,Jr,RR,Jo,BW,Yx,Ybk,Ux,J9,JC,YR],[32,648,288,604,20,152,161,184,161,129,40,72,268,54,22,54,258,376]⟩,⟨[Yg,Qa,Zc,Yq,Qi,YD,YW,QlZ,Yi,YY,QLc,Y9,Qbe,Kj,BI,J2,Qdy,Yv],[4,56,27,32,40,100,9,20,56,9,8,36,24,8,8,12,20,96]⟩,⟨[Yd,Zc,YH,WT,Qg,Qi,YK,Y8,QlZ,BH,Yk,Yr,YT,YO,JM,Yah,QDI,Yz],[4,33,2,20,16,32,108,11,2,20,4,56,11,44,40,8,2,96]⟩,⟨[Ys,Qd,YH,Xk,Qg,YS,Qc,B8,RN,YL,YbL,BA,JB,ZX,JC,Ri,QDI,B6],[18,10,82,2,108,61,92,244,61,16,16,2,49,34,32,32,18,244]⟩,⟨[Ys,Qa,Qd,Yq,Xk,Qw,YW,Y5,Uf,BA,JB,Yi,YaN,JC,Uz,QbF,Yv,UA],[2,172,10,120,89,56,10,29,30,2,2,20,10,60,58,176,20,29]⟩,⟨[Ys,Qa,Yq,Xk,Be,Yt,Qw,Y5,Uf,Yi,Qbe,UN,UO,YbJ,JC,Uz,Yv,UA],[13,1108,596,39,65,202,592,74,149,182,78,202,222,20,298,148,222,67]⟩,⟨[Ys,Qa,Yq,Xk,Be,Yt,Qw,Y5,Uf,Yi,UG,UN,UO,YbJ,JC,Uz,Yv,UA],[1,82,44,3,5,16,46,5,11,14,3,16,18,2,22,10,18,7]⟩,⟨[Ys,Qa,Qd,YH,Xk,YS,Qw,B8,RN,BY,Y5,YbL,JB,JC,Uz,QbF,B6,UA],[38,1236,4,760,652,133,356,532,133,2,178,190,47,380,356,1182,532,216]⟩,⟨[Ys,Qa,Qd,Yq,Yy,Qw,YW,QpI,BY,Y5,Uf,JB,Yi,YaN,ZY,JC,Yv,UA],[38,4585,4,3420,290,1976,266,351,2,988,855,47,532,266,1976,1710,532,1026]⟩,⟨[Yd,Qa,Wi,YH,Yf,Yu,Qi,QlZ,BH,Yl,Yr,Qdy,JI,UR,YmL,Xc,Yz,R6],[10,1031,130,560,12,130,232,67,50,116,140,60,130,140,140,232,140,406]⟩,⟨[Ys,Qa,Qd,Yq,QR,Qg,Qc,BY,Y5,Uf,JB,Yi,U8,JC,Yv,UA,YmO],[13,1396,10,816,98,36,118,5,231,204,24,182,182,408,182,426,462]⟩,⟨[Ys,Qa,Yq,Xk,Qg,Yt,Qc,YD,Jr,Y5,Uf,JB,YbJ,JC,JN,UA,YmQ],[22,194,164,24,58,77,36,350,77,21,41,42,21,82,308,22,42]⟩,⟨[Yg,Qa,Zc,Yq,Qi,YD,YW,QlZ,Yi,YY,QLc,Y9,Qbe,Kj,BI,YdU,Qdy,Yv],[4,56,27,32,40,100,9,20,56,9,8,36,24,20,8,12,20,96]⟩,⟨[Yd,Ql,Wi,Uy,Yf,Js,Qi,JR,QlZ,Yl,Y4,Yag,BC,Kk,Rr,Xc,Wj7,R6],[120,160,1365,242,111,970,1386,1580,301,693,150,40,1580,395,1365,1386,242,813]⟩,⟨[Yg,Qd,Wi,YH,Qj,Yf,YS,Qi,QlZ,Y7,Rd,Y3,Ue,JI,RJ,QDI,Yz,R6],[36,48,291,13,149,122,765,948,179,45,12,474,474,291,474,13,474,36]⟩,⟨[Ys,Qa,Qd,YH,Xk,Qk,Be,YS,RN,YL,RP,Y3,YdI,YmS,YfU,Jf,Ri,Yz],[4,256,32,164,8,48,20,19,19,43,8,36,43,41,2,84,2,46]⟩,⟨[Yg,Qa,Zc,Yq,WT,Qae,Qi,YW,YM,JY,Ya0,Yi,YY,Y9,JZ,JC,J5,Yv],[4,768,189,432,16,12,140,63,4,8,108,56,63,252,140,216,108,196]⟩,⟨[Yd,Wi,YH,WT,Yu,Yk,Y4,Yr,Bc,JI,YdO,Qfx,QDI,YdB,YmZ,YbM,Ym0,Ym1],[12,632,412,32,273,4,15,168,359,632,8,8,412,6,1084,531,8,184]⟩,⟨[Ye,Qa,Qg,YB,Yy,Yns,JS,YJ,QpI,Jv,Yg3,Jc,Bz,YbW,Yg4,JC,JF,Yj],[228,4976,24,988,1474,114,3306,1710,130,12,247,282,3192,1710,228,494,1577,3192]⟩,⟨[Yg,Qa,Zc,Yq,WT,Qae,Qi,YW,YM,Ya0,Yi,YY,Y9,JZ,JC,J5,Qiz,Yv],[4,776,189,432,8,20,140,63,4,108,56,63,252,140,216,108,8,196]⟩,⟨[Ya,Qa,Zc,YB,WT,QR,QcQ,YJ,Yb,JK,Yc,YQ,YE,Y6,JC,Qiz,Yj,Ynw],[2,280,54,108,4,16,10,18,2,27,28,18,72,16,81,4,28,27]⟩,⟨[Ya,Qa,YB,Qc0,QR,YG,YJ,Yb,JK,Yc,YQ,YE,Y6,RU,Qb6,Yj,Yes,Yny],[1,280,500,150,312,5,102,77,49,14,102,102,160,76,220,234,153,98]⟩,⟨[Yg,Qa,Qd,YS,B8,QdI,JX,Y3,JD,YaD,YeN,Ybr,Qfx,Qiz,Kq,YnM,Yf3],[4,26,10,49,32,18,2,48,18,2,20,3,2,6,9,24,36]⟩,⟨[Yg,Qd,Wi,YH,Qc0,YS,B8,YM,JX,Y7,Y3,Ue,Ybr,UR,Qfx,QDI,Qiz,Yf3],[7,55,4,51,15,12,60,2,11,6,54,14,2,6,11,51,19,18]⟩,⟨[YC,Qa,Qe,Yq,QR,Jy,Qd,Yp,Qw,YU,Jr,RR,Ji,Yhs,Ux,JC,Qfw,JE],[3,40,20,32,2,11,2,11,6,26,9,7,4,10,1,14,6,26]⟩]
private theorem Ysj:FQ.allOk 17 Ys7=true:=by decide +kernel
private abbrev Ys8:List FQ.C:=[⟨[Yd,Qa,Wi,YH,WT,Zw,Yf,Qed,Yu,Ju,Yo,Yl,Yr,Ua,Qdy,Ui,JU,QgY,Jb],[6,168,68,104,62,82,44,30,136,68,47,41,84,68,130,41,26,82,166]⟩,⟨[Yd,Qa,Wi,YH,WT,Zw,Yf,Qed,Yu,Ju,Yo,Yl,Yr,Ua,JM,Ui,JU,QgY,Jb],[22,421,271,208,119,344,53,110,542,271,64,42,308,271,260,172,52,84,652]⟩,⟨[Yd,Qa,Wi,YH,WT,Zw,Yf,Qed,Yu,Ju,Yo,Yl,Yr,Ua,Uw,Ui,JU,QgY,Jb],[22,421,271,208,119,344,53,110,542,271,64,42,308,271,260,42,52,84,652]⟩,⟨[Yd,Qa,Ql,Wi,WT,Zw,Yf,Qed,Js,BJ,Ub,Jp,Yl,BC,Uj,B5,Yay,QgY,Yaz],[90,415,54,930,232,442,43,423,2025,465,165,27,221,1260,465,311,221,442,1702]⟩,⟨[Yd,Wi,YH,Zw,Qed,Yu,Ju,Yl,Yr,U0,KS,Bi,BU,JU,QgY,Wz,QsN,Jb,Qjy],[79,351,604,1982,395,1982,351,206,1106,601,991,250,706,151,412,474,526,1106,254]⟩,⟨[Yd,Ql,Wi,WT,Zw,Js,Yo,Ub,Yl,UB,Y4,BC,Uj,U1,Bi,Rj,QgY,Wz,Yaz],[384,940,1404,348,864,7377,2710,897,116,188,433,4624,1404,432,1404,2830,232,178,4624]⟩,⟨[Yd,Wi,YH,Zw,Yf,Qed,Yu,YK,Ju,Yl,Yr,U0,KS,UC,BU,JU,QgY,QsN,Jb],[66,910,992,984,246,330,984,550,910,213,924,910,492,444,213,248,426,1380,2150]⟩,⟨[Yd,Ql,Wi,WT,Zw,Js,JR,BJ,Yo,Jp,Yl,Y4,U0,U1,QaS,Rj,QgY,UD,Bh],[39,22,490,38,32,32,718,164,85,11,31,46,164,16,326,31,62,344,718]⟩,⟨[Yd,Ql,Wi,Zw,Yf,Js,Qi,JR,BJ,YbP,YnO,Jp,Yl,Y4,U0,U1,QdT,QgY,Bh],[228,24,260,574,2,1650,118,3192,260,288,1076,12,59,282,260,287,368,118,3192]⟩,⟨[Yd,Ql,Wi,WT,Zw,Js,JR,BJ,Yo,Ub,Jp,Yl,Y4,Uj,U1,Rj,QgY,YaC,Bh],[87,22,170,122,200,772,1094,85,61,232,11,37,106,85,100,37,74,124,1218]⟩,⟨[Yd,Ql,Wi,WT,Yf,Ydg,Js,JR,BJ,Ub,YbP,Jp,Yl,Y4,Ydh,U1,Rj,QgY,Bh],[456,48,824,390,482,422,3589,6384,824,675,287,24,194,564,824,844,194,388,6384]⟩,⟨[Yd,Qa,Ql,Wi,WT,Zw,Yf,Qed,Js,BJ,Jp,Yl,BC,Uj,U1,Kk,Yay,QgY,Yaz],[180,390,108,1592,818,2300,440,846,4050,796,54,485,2520,796,665,464,485,970,3490]⟩,⟨[Yd,Ql,Wi,WT,Zw,Yf,Qed,Js,BJ,Ub,Jp,Yl,BC,Uj,U1,YbQ,Yay,QgY,Yaz],[100,60,342,834,2796,624,470,2250,171,68,30,188,1400,171,288,922,188,376,1776]⟩,⟨[Yd,Qa,Wi,YH,WT,Zw,Yf,Qed,Yu,Ju,Yl,Yr,Qdy,Yf8,KS,Ui,JU,QgY,Jb],[10,92,82,48,72,168,124,50,258,82,37,140,60,82,47,37,12,74,214]⟩,⟨[Yd,Ql,Wi,WT,Zw,Js,Qi,JR,BJ,Qiy,Jp,Yl,Y4,U0,U1,QaS,QgY,UD,Bh],[76,8,1260,122,190,190,38,1520,413,33,4,19,94,446,95,847,38,1176,1652]⟩,⟨[Yd,Ql,Wi,Zc,WT,Yf,Qed,Js,JR,BJ,Jp,Yl,U0,U1,YbS,Yay,QgY,YaC,Bh],[60,36,710,478,350,224,282,598,752,232,18,239,232,299,1076,239,478,566,840]⟩,⟨[Yd,Ql,Wi,WT,Zw,Js,Qi,JR,BJ,Yo,Ub,Jp,Yl,Y4,Uj,U1,QgY,YaC,Bh],[87,22,170,122,126,698,74,1168,85,61,232,11,37,106,85,63,74,50,1218]⟩,⟨[Yd,Ql,Wi,WT,Yf,Ydg,Js,JR,BJ,Ub,YbP,Jp,Yl,Y4,Ydh,U1,Yay,QgY,Bh],[456,48,824,390,482,422,3201,6772,824,675,287,24,194,564,824,650,194,388,6384]⟩,⟨[Yg,Wi,QB,WT,QO,Qae,Yt,Qi,YD,UF,Yi,Br,YY,Uk,BZ,Yv,JO,Vq,Ygd],[3,1,40,9,14,15,11,4,80,10,47,7,1,7,1,33,20,14,10]⟩,⟨[Yd,Wi,YH,Yf,Qed,Qi,YK,Y8,Yo,Yl,YT,Ydm,Uw,JU,Wz,Yz,Ydl,UE,UH],[53,2880,5036,438,96,3264,172,2880,3169,1632,2880,1664,6656,1259,1194,5036,3264,169,1484]⟩,⟨[Yd,Wi,Zc,YH,Yf,Qed,Qi,YK,Y8,Yo,Yl,Yr,YT,YaI,Uw,JU,Wz,Yz,Ydl],[16,1200,749,112,84,80,696,404,451,364,348,224,451,412,824,28,264,1160,696]⟩,⟨[Yd,Ql,Wi,Zc,QO,WT,Js,Qi,JR,Yo,Jp,Yl,Yoi,BC,Kk,Rr,QgY,JO,UE],[30,28,616,204,508,48,307,40,420,50,14,20,127,420,105,412,40,254,136]⟩,⟨[Yd,YH,Yf,Qed,Yu,Qi,YK,Y8,Yo,QlZ,Yl,U6,Yr,YT,YO,Qdy,QgY,Yz,Ygt],[5,8,12,25,21,54,112,7,32,27,27,2,70,7,7,94,54,70,4]⟩,⟨[Yd,YH,Yf,Qed,Yu,Qi,YK,Y8,Yo,QlZ,Yl,U6,Yr,Qdy,YT,YO,QgY,Yz,Ygt],[5,8,12,25,21,54,112,7,32,27,27,2,70,94,7,7,54,70,4]⟩,⟨[Qd,Zc,YH,Qc0,Qe,Qi,Y8,Yo,Ygu,Yl,U6,YT,YO,QgY,Ycb,QgB,Yz,Zw,Qjy],[4,3,100,6,112,40,1,20,2,20,25,1,4,40,55,4,4,50,30]⟩,⟨[Yd,YH,WT,Qed,Yu,Qi,YK,Y8,Yl,U6,Yr,Bo,YT,B5,YO,QgY,RG,Yz,Zw],[10,12,30,96,108,60,136,36,30,3,140,30,36,70,36,60,23,140,6]⟩,⟨[Yd,Qa,Ql,Zc,YH,WT,Qed,YK,Y8,Yo,Jp,Yl,U6,UB,Uj,RI,YgB,QgY,Zw],[25,152,114,132,104,24,98,364,44,15,7,10,26,20,44,176,540,20,52]⟩,⟨[Yd,Wi,YH,Ja,Yu,Qi,QlZ,Kt,Yl,U6,Yr,B5,Ue,JI,RE,UR,QgY,Zw],[19,307,292,95,440,396,57,42,198,73,266,407,133,307,114,190,396,146]⟩,⟨[Yd,Qa,YH,Yu,Qi,Yo,Yl,U6,Yr,Ue,Wj7,QLc,JI,RE,Ycj,Wz,Qnm,Yck,YoO],[16,220,80,412,10,21,5,20,586,293,724,271,119,138,724,618,119,10,40]⟩,⟨[Yd,Wi,WT,Yu,Qi,Ju,Yk,Bm,Yr,Ua,JM,JU,QM,Ycb,JO,QfK,Vm,Jb,YaX],[2,32,8,54,8,32,2,10,28,32,12,15,4,5,20,20,10,28,2]⟩,⟨[Yd,Wi,YH,WT,Zw,Qg,Ju,Yo,Yk,Yr,Ua,Bi,Ui,JU,QM,Ycb,Qbe,Vm,Jb],[2,140,504,6,526,514,140,1,1,28,272,132,263,126,2,5,67,544,554]⟩,⟨[Yd,Wi,QR,WT,Qed,Ql,Yu,YK,Ju,YgT,Yk,Bm,Y4,Ua,Bi,QM,JO,J3,YaX],[4,8,28,16,4,15,47,56,8,12,4,7,4,10,2,8,14,56,8]⟩]
private theorem Ysa:FQ.allOk 18 Ys8=true:=by decide +kernel
private abbrev Ys9:List FQ.C:=[⟨[Yd,Qa,Wi,QR,WT,Qed,Yu,Qi,Ju,Yo,Yk,Bm,Yr,Ua,Bi,QM,J8,JO,Jb],[8,254,56,20,24,40,140,48,56,4,4,5,112,70,14,8,81,10,112]⟩,⟨[Yd,Qa,Wi,QR,WT,Qed,Yu,Qi,YK,Ju,Yo,Yk,Bm,Ua,Bi,QM,J8,JO,J3],[8,86,28,76,24,40,84,48,112,28,4,4,19,42,14,8,39,38,112]⟩,⟨[Ys,Xk,QO,Qae,Yt,YD,YW,YV,YL,YgV,Yi,BG,Ya2,R2,ZX,Qo,Jt,JO,Yv],[12,36,84,60,240,64,120,6,6,31,168,120,84,31,12,12,20,62,292]⟩,⟨[Yd,Qa,Wi,QR,WT,Qed,Qi,YK,Ju,Yo,Yk,Bm,Ua,Bc,JM,QM,J8,JO,J3],[8,268,14,20,24,40,48,112,14,4,4,5,14,28,56,8,109,10,112]⟩,⟨[Ys,Xk,Qae,Yt,Qw,YD,YW,YV,YL,YgV,Yi,BG,Ya2,K8,R2,Qo,Jt,JO,Yv],[12,36,60,240,72,64,120,6,6,31,168,120,84,42,31,12,20,62,376]⟩,⟨[Ys,Qa,Qd,QR,QO,YS,Rc,BY,YL,Yo7,JB,Y3,YgW,YdI,YdJ,Qo,Jt,Qj,JO],[42,1476,8,308,336,462,34,4,168,77,43,588,462,294,126,336,560,176,154]⟩,⟨[Ya,Qa,Qe,Wi,QB,WT,QO,QcQ,Yp,YU,JJ,Yb,YF,RL,R5,YgY,Jf,JO,JE],[20,20,8,70,196,48,80,96,140,360,70,20,4,49,70,80,29,98,280]⟩,⟨[Yg,Wi,Yq,WT,QO,Qae,Yt,JJ,JY,KA,Yi,R5,Qbe,Ycs,J2,Xc,Ug,Zw,YR],[4,66,60,16,8,12,132,66,8,15,128,66,24,4,4,39,144,30,136]⟩,⟨[Yg,Qa,Wi,Yq,WT,QO,Qae,Yt,Qc,JJ,JY,KA,Yi,R5,JZ,Ycs,J2,Zw,YR],[5,78,63,36,20,112,15,126,72,63,10,9,70,63,102,56,5,18,182]⟩,⟨[Yg,Qa,Wi,Yq,WT,QO,Qae,Yt,Qc,JJ,JY,KA,Yi,R5,JZ,Ycs,YdU,Zw,YR],[5,78,63,36,20,112,15,126,72,63,10,9,70,63,102,51,5,18,182]⟩,⟨[Ys,Yq,Xk,QO,Qae,Yt,Qw,YD,YV,Jr,YL,Yhd,BG,K7,Yhe,Qo,Zw,J5,JN],[20,28,60,20,100,233,296,300,10,65,10,7,84,84,10,20,14,196,280]⟩,⟨[Yd,Qa,Wi,QR,WT,Qed,Yu,Qi,Yo,Jz,Yk,Bm,Yr,YT,Bi,BU,QM,JO,Jb],[4,1,29,56,12,20,122,24,46,6,2,14,56,29,29,44,4,28,56]⟩,⟨[Yd,Qa,Wi,QR,WT,Qed,Yu,Qi,YK,Ju,Yo,Jz,Yk,Bm,YT,JM,QM,JO,J3],[4,2,30,56,12,20,66,24,56,15,2,6,2,14,15,28,4,28,56]⟩,⟨[Yd,Wi,QR,WT,Qed,Yu,YK,Y8,Yo,Yk,Bm,Yr,YT,Bc,Qfx,QM,JO,Yz,Yhl],[4,12,68,12,20,73,52,12,2,2,17,56,12,3,4,4,34,44,28]⟩,⟨[Yd,Wi,QR,WT,Qed,Yu,Qi,YK,Ju,Y8,Yo,Jz,Yk,Bm,YT,Bi,QM,JO,J3],[4,28,56,12,20,86,24,36,8,5,2,6,2,14,20,7,4,28,56]⟩,⟨[Yd,Wi,Zc,QR,WT,Qe,Yu,Y8,Yo,Yk,Bm,Yr,YT,UC,Qfx,QM,Ycb,JO,Yz],[4,76,41,80,5,4,140,35,2,2,20,56,35,7,4,4,12,40,56]⟩,⟨[Yd,Wi,QR,WT,Qed,YK,Y8,Yo,Yk,Bm,Yr,YT,Bc,UC,Qfx,QM,RG,JO,Yz],[196,76,2704,245,2236,5340,76,98,98,676,2744,76,304,343,196,196,628,1352,1528]⟩,⟨[Yd,Wi,QR,WT,Qed,Yu,YK,Ju,Y8,Yo,Jz,Yk,Bm,YT,UC,Qfx,QM,JO,J3],[4,28,56,5,20,86,36,8,12,2,6,2,14,20,7,4,4,28,56]⟩,⟨[Yd,Wi,Zc,QR,WT,QO,Qed,Yu,YK,Yk,Bm,Yr,Ue,JM,BU,JU,QM,JO,Yz],[4,40,40,80,12,24,20,12,116,8,23,56,12,24,4,3,16,46,60]⟩,⟨[Yd,Wi,Zc,QR,WT,QO,Qed,Yu,Yk,Bm,Yr,Ue,UC,UR,JU,Qfx,QM,JO,Yz],[4,40,40,80,6,132,20,128,66,81,56,128,6,62,61,132,132,162,44]⟩,⟨[Yd,Wi,Zc,QR,WT,Qed,Yu,Qi,Yk,Bm,Yr,Ue,RE,RJ,BU,JU,QM,JO,Yz],[4,40,40,80,12,20,128,24,66,81,56,128,24,140,62,61,132,162,200]⟩,⟨[Ya,Qe,Wi,Zc,QB,WT,QO,Yba,Yp,YU,JJ,Yb,YF,RL,YA,YY,Uk,JO,JE],[76,24,276,82,252,100,152,131,595,1064,97,76,12,63,92,97,338,126,1064]⟩,⟨[Yg,Qa,Wi,QB,WT,QO,Qae,Yt,JJ,YM,Jh,UF,Yi,YY,Yhp,JZ,Ycs,JO,YR],[2,16,30,24,6,12,10,60,15,2,3,6,28,15,1,16,8,12,44]⟩,⟨[Yd,Wi,QR,WT,Yu,Qi,YK,Y8,Yo,Yk,Bm,Yr,YT,Bc,Bi,QM,JO,Yhq,Yz],[8,20,116,24,69,48,156,6,4,4,29,112,20,11,14,8,58,20,68]⟩,⟨[Yd,Wi,Zc,QR,WT,QO,Qed,Yu,Qi,YK,Jz,Yk,Bm,Yr,Ue,JM,QM,JO,Yz],[2,18,18,36,6,4,10,3,8,60,1,2,9,28,2,12,4,18,32]⟩,⟨[Yd,Wi,Zc,WT,Yf,Qed,Yu,Qi,YK,Yk,Bm,Yr,Ue,RE,RJ,JU,QM,JO,Yz],[2,10,10,26,20,10,42,92,12,2,7,28,42,12,48,7,4,14,68]⟩,⟨[Ya,Qe,Wi,QB,WT,QO,Yp,YU,JJ,YW,Yb,Jh,YF,RL,YA,YY,Uk,JO,JE],[76,24,276,252,100,152,923,736,97,82,76,131,12,63,92,179,76,126,1064]⟩,⟨[Yg,Qa,Yq,Jx,YW,YM,KA,Yi,YY,Qhl,QdT,Y9,JZ,R9,Vm,Yv,Yd8,Yqr,Yqs],[1,18,112,5,60,53,28,104,60,104,2,60,112,52,24,240,1,180,56]⟩,⟨[Ya,Qe,Wi,Yq,WT,QcQ,Yba,YW,Yb,YF,RQ,YA,Yx,YY,Yej,Qhl,Zw,Yv,Yrp],[67,26,64,768,672,394,256,64,877,13,192,474,938,64,810,2644,384,938,1968]⟩,⟨[Yd,Ql,Wi,Zw,JR,BJ,Jp,Yl,Y4,Uj,Kk,QaS,Yrq,Wz,QgC,Bh,Qjy,Yrr],[1064,112,5232,7248,23940,527,56,1280,1316,527,2108,4178,2344,3416,4356,14896,320,2560]⟩,⟨[Yd,Qa,Wi,Qc0,Qed,Y8,Yo,Yk,Bm,Yr,YT,Bc,UC,Qfx,Ycj,QM,QvW,QDI,Yia],[12,163,79,275,60,79,586,586,324,1264,79,316,311,1172,2192,1172,1160,1296,648]⟩,⟨[Yd,Qa,Zc,QO,Qed,Yu,Yo,Yk,Bm,Yr,Ue,YO,UC,Qfx,Ycj,QM,QvW,QDI,Yia],[1,47,7,40,5,13,3,23,14,40,20,7,3,46,52,46,25,56,28]⟩]
private theorem YrU:FQ.allOk 18 Ys9=true:=by decide +kernel
private abbrev Yta:List FQ.C:=[⟨[Yd,Zc,YH,WT,Qj,Ja,Y8,Yo,Yk,U6,Yr,YT,YO,UC,Qfx,QM,Qar,Yz,Yie],[4,105,432,5,96,20,35,2,2,108,56,35,140,7,4,4,1208,56,216]⟩,⟨[Yd,Zc,YH,WT,Ja,Y8,Yo,Yk,U6,Yr,YT,YO,UC,JU,Qfx,QM,Zw,Yz,Yif],[4,177,432,5,20,59,2,2,84,56,59,236,7,24,4,4,556,152,388]⟩,⟨[Qd,Zc,Qc0,Qg,YM,Yjs,JX,Qhl,YO,UR,Qfx,YeD,QgB,Vq,Yz,YeC,YhV,YeE],[10,46,2,2,2,26,2,8,46,4,2,16,24,20,24,44,23,52]⟩,⟨[Yg,Qa,Zc,WT,QO,Qae,YM,KA,Yi,YY,Yju,Y9,BZ,R9,YeF,Vm,Yv,Yjv],[4,344,191,12,24,20,118,108,56,65,4,256,65,114,260,108,172,216]⟩,⟨[Yd,Wi,QO,Qed,Yu,Qi,Yk,Bm,Yr,Ue,JI,JM,Ybr,UR,QM,Vq,QDI,Yz,YjP],[14,254,188,70,533,348,178,155,196,342,212,704,21,164,356,204,620,132,310]⟩,⟨[Ya,Qe,Wi,Qc0,YG,YW,Yb,RL,JV,YY,Uk,YgY,Kf,Qhl,Vm,Vq,QCj,QbF,YjQ],[5,112,216,193,25,22,5,33,28,22,9,88,97,670,406,261,132,305,66]⟩,⟨[Ya,Qe,Wi,Yq,Qc0,Qj,YG,YU,YW,Yb,YF,RQ,Yx,YY,Uk,Kf,Qhl,Qar,Bg],[10,8,65,360,42,142,46,120,5,10,4,90,140,5,10,30,220,635,180]⟩,⟨[Ya,Qa,Qe,Wi,Qc0,Qj,YG,YU,YW,Yb,RQ,JV,Yx,YY,Uk,Kf,Qhl,QfW,Bg],[3,24,32,11,5,15,15,18,1,3,15,8,22,1,1,5,38,60,30]⟩,⟨[Ys,Qd,Jj,QO,Qk,Be,YS,B8,YL,KN,BA,Y3,YgW,YeN,YjS,ZX,Qo,QfK,Bg],[42,460,12,82,208,118,110,82,53,114,92,220,110,68,103,198,106,456,228]⟩,⟨[Ya,Qe,Wi,QB,Yq,Qc0,YU,YW,Yb,YF,RL,YA,YY,Uk,Kf,Qhl,UL,KO,Qlg],[304,96,1445,6075,5675,952,8140,93,304,48,100,368,93,304,676,4800,8512,1656,200]⟩,⟨[Yg,Wi,WT,QO,Qae,Yt,Qi,YD,UF,Yi,Br,YY,B5,BZ,BI,Qlg,Vq,QCj,Yv],[4,1,12,20,20,4,4,112,18,56,10,1,24,1,10,36,51,32,56]⟩,⟨[Yg,Qa,WT,Yf,Yt,YM,UF,Yi,YY,Uk,Y9,BZ,R9,QoO,QsN,Kq,Ykl],[4,46,28,16,94,32,1,56,22,28,22,22,28,88,10,15,2]⟩,⟨[Yg,Qa,QB,WT,Yt,Qi,YD,YM,UF,Y7,Yi,YY,Y9,BZ,R9,BI,Qlg,Jt,QDH],[16,350,172,28,42,56,220,20,45,20,224,14,14,14,2,2,90,153,224]⟩,⟨[Yg,Qa,Wi,QB,WT,QO,Qae,Yba,Yt,YM,Jh,UF,Yi,YY,BZ,R9,Yaa,Qlg,Yv],[2,4,14,20,6,12,10,1,59,22,4,5,28,14,14,20,56,10,12]⟩,⟨[Yg,Wi,QB,WT,Qae,Yt,Qi,YD,UF,Yi,YY,Ykp,Uk,Yhp,Jq,BZ,Qlg,Vq],[2,47,96,6,10,50,12,28,24,28,3,2,14,8,44,3,48,39]⟩,⟨[Yd,Qa,Zc,WT,Qi,BH,Yl,U6,Y4,Yr,YaD,Ycp,YO,UR,QgY,RG,Yz,YeE],[6,380,255,23,46,28,23,118,9,84,142,29,255,113,46,17,142,236]⟩,⟨[Yg,Qd,Wi,QR,YS,Qi,B8,YM,JY,JW,Ye9,Y7,Y3,Ue,JI,Ybp,Qlg,Vq,Qiz],[21,16,14,56,161,294,294,21,89,8,14,2,294,147,14,294,28,58,163]⟩,⟨[Yg,Wi,Yq,Yf,Qae,Yt,Qi,YW,YM,UF,Yi,YY,Ba,Ya2,BI,Ybp,Wz,Qar,Yla],[32,231,208,52,160,812,696,231,142,58,448,231,112,476,110,696,296,599,116]⟩,⟨[Ya,Qe,Wi,Zc,QB,WT,YU,YW,Yb,YF,RL,YA,Yx,YY,Ba,Ylc,Bp,UL,Qlg],[80,32,496,473,336,64,1716,23,112,16,116,96,432,23,92,32,32,1376,232]⟩,⟨[Ya,Qe,Zc,QO,YG,YU,YW,Yb,YF,RL,Yx,YY,QdT,Y9,Bp,Qlg,YlD,Qar,Yff],[90,84,117,120,408,1148,39,150,42,60,1260,39,144,156,60,120,44,2196,652]⟩,⟨[Yg,Qa,Qd,Wi,YH,WT,Zw,YS,Qi,Ju,JW,Y7,Y3,YT,Bc,BP,JL,Jt,Jb],[152,3818,16,1350,152,244,76,2216,380,675,8,188,2128,675,484,38,190,1166,2128]⟩,⟨[Yg,Qd,Wi,YH,Qc0,Zw,Qae,YS,Qi,Ju,Jz,JW,Y3,YT,BP,JL,Qar,Qiz,Jb],[40,24,338,248,20,124,188,838,204,169,162,12,560,169,62,102,750,208,560]⟩,⟨[YC,Qe,Yq,QO,Yp,JH,QGn,YbF,Ji,Yx,BG,Ycd,Bu,Kg,Vq,Yl1,Qfw,Qbe,YR],[12,100,12,4,100,84,41,1,20,90,50,50,90,2,48,2,12,40,90]⟩,⟨[Yg,Qa,Qd,Wi,YH,WT,Zw,Qae,YS,Qi,Ju,Jz,JW,Y3,YT,BP,JL,QWp,Jb],[20,206,12,182,20,42,10,94,445,50,91,81,6,280,91,5,25,78,358]⟩,⟨[Yg,Qd,Wi,YH,Zw,Jx,YS,Qi,Ju,Jz,JW,Y7,Y3,YT,QdT,BP,JL,Qar,Jb],[8,2,78,8,4,11,178,20,39,22,1,7,112,39,14,2,10,84,112]⟩,⟨[Yg,Qd,Wi,YH,Zw,Yf,YS,Qi,Ju,WFf,JW,Y7,Y3,Yf8,QdT,BP,JL,Qar,Jb],[76,8,675,840,420,866,1350,572,675,150,4,94,1064,675,313,210,286,1507,1064]⟩,⟨[Yg,Wi,Yq,WT,Yf,Qi,YD,YW,JY,UF,Yi,Br,YY,Ba,Kj,BI,J2,Qlg,Yv],[20,20,168,184,74,516,498,20,100,47,280,60,20,80,89,89,169,94,476]⟩,⟨[YC,Qe,Yq,Xk,Yy,Yp,Qw,YU,YW,Bw,YfF,Jo,Yx,Yaw,K8,Kg,J9,Qlg,Yv],[380,40,1472,1241,2966,4670,3664,3512,2335,20,358,470,5320,2335,726,726,1106,716,8984]⟩,⟨[Yd,Ql,Wi,YH,WT,Yf,YK,Ju,Yo,Jp,Yl,Y4,U0,YbS,BU,RV,QgY,Qw,J3],[1799,2070,4986,7568,1424,1122,25186,4986,8933,1035,2621,1990,4986,3784,2621,1892,5242,1416,25186]⟩,⟨[Yd,Ql,Wi,WT,Zw,Js,BJ,Ub,Jp,Yk,Y4,Uj,YbQ,YeS,YfH,Rj,QM,UD,Bh],[456,48,368,230,364,10260,435,836,24,3728,564,435,8186,502,7000,3272,7456,15232,14000]⟩,⟨[Yg,Qa,Qd,Wi,YH,WT,Zw,Qae,YS,Ju,JW,Y3,Ua,YfJ,Ui,BP,JL,Jt,Jb],[50,1360,30,367,12,86,74,235,734,367,15,700,367,19,53,3,53,388,806]⟩,⟨[Yg,Wi,Yq,Yf,Qae,Qi,YD,YW,YM,QlZ,UF,Yi,Qbe,YY,Ba,Kj,BI,Qlg,Yv],[388,40,1648,1610,1940,5606,10064,40,3191,2774,2391,5432,8710,40,160,2803,2803,4782,10398]⟩]
private theorem YrV:FQ.allOk 18 Yta=true:=by decide +kernel
private abbrev Ytb:List FQ.C:=[⟨[Yg,Wi,Yq,WT,Yf,Qae,Qi,YD,YW,UF,Yi,Br,YY,Ba,Kj,BI,J2,Qlg,Yv],[10,10,64,82,52,50,268,254,10,31,140,30,10,40,47,47,87,62,248]⟩,⟨[Yg,Qd,Wi,YH,WT,Yf,Ql,Jz,JW,Ye9,Y7,Y3,Ybr,YbR,Ymp,JL,Qlg,Jb,ZX],[76,8,4608,6840,6460,10946,1753,551,4,2860,94,1064,2304,4646,4570,4646,5720,10356,12790]⟩,⟨[Yg,Qa,Qd,Wi,YH,WT,Qae,YS,Ju,JW,Y7,Y3,Ua,YdD,Ui,BP,JL,Jt,Jb],[56,1630,32,448,56,74,248,791,406,16,4,784,406,21,70,14,70,455,924]⟩,⟨[Ya,Qe,Wi,Yq,QO,Yf,Yp,JJ,Jg,YF,RL,Yx,R5,QdT,Bp,YaA,Qlg,ZY,YR],[160,96,3150,11964,15920,3672,6300,3150,752,48,909,2240,3150,4384,3900,4060,1818,5691,10360]⟩,⟨[Ya,Qa,Qe,Wi,WT,QO,Yba,Yp,JJ,Jh,YF,RL,YA,Yx,YY,Bp,YaA,Qlg,YR],[608,4910,64,6070,976,1824,122,13680,3035,1662,32,274,752,8512,3035,274,882,548,10276]⟩,⟨[Yg,Wi,Yq,WT,Yf,Qae,Qi,YD,YW,UF,Yi,Br,YY,Ba,Kj,BI,YdU,Qlg,Yv],[10,10,64,82,52,50,268,254,10,31,140,30,10,40,134,47,87,62,248]⟩,⟨[YC,Qe,Yq,Xk,Yy,Yp,Qw,YU,YW,Bw,YfF,Jo,Yx,Yaw,K8,Kg,YfO,Qlg,Yv],[380,40,1472,1241,2966,4670,3664,3512,2335,20,358,470,5320,2335,1832,726,1106,716,8984]⟩,⟨[Ya,Qa,Qe,Wi,WT,QO,Qj,YU,YW,Yb,RQ,YA,JV,Yx,YY,Ba,Bp,Bg,QfW],[320,3463,1664,215,352,288,3968,2580,215,464,2220,400,416,3440,215,860,144,4440,9456]⟩,⟨[Ya,Qa,Qe,Wi,WT,QO,Qj,Yp,JJ,YW,Yb,YF,RQ,YA,Yx,Re,Uk,Bg,QfW],[38,1675,12,114,50,76,1467,38,114,133,38,6,760,46,532,247,38,1520,3040]⟩,⟨[Ya,Qe,Zc,WT,YU,YW,Yb,Jh,YF,RQ,YA,Yx,YY,Uk,Yej,Bg,QfW,YfP,Yc9],[152,112,481,112,2708,47,456,36,56,28,176,2128,47,304,304,56,112,528,1376]⟩,⟨[Ya,Qe,WT,Yf,Yp,YU,YW,Yb,YF,RQ,YA,Yx,YY,Uk,Kf,Bg,QfW,YfP,Yc9],[38,12,31,1,487,308,159,38,6,3,46,532,159,40,10,6,12,179,412]⟩,⟨[Yg,Qa,Qd,Zc,YH,Jx,Qi,Y8,QlZ,Rd,Y3,YT,QLc,YO,Ur,BP,JL,Yz,QbF],[2,144,16,75,120,10,124,25,60,4,18,25,56,100,30,30,62,142,100]⟩,⟨[YC,Qa,Qe,Yq,Yy,Yp,Qw,YW,QpI,YbF,Jo,BW,Yx,Yaw,YmC,Kg,J9,Bg,Yv],[276,3847,368,4292,2800,4792,4080,2396,841,191,345,92,3634,2396,882,882,2040,382,7714]⟩,⟨[Ys,Qa,Qd,Yq,Xk,Qw,YW,BY,Y5,Yhd,JB,Yi,YaN,K8,YmD,J9,Bg,Uz,Yv],[760,83376,80,68400,1220,54864,12368,40,6573,10337,940,10640,12368,6763,6763,14096,20674,13146,52358]⟩,⟨[Yd,Qa,Zc,YH,WT,Qi,YK,Y8,BH,Yl,Yr,Qdy,YT,YO,Rb,RV,JL,KE,Yz],[56,504,333,288,308,520,1440,111,280,30,784,336,111,444,72,72,158,60,1244]⟩,⟨[Yd,Qa,Ql,Wi,Uy,WT,Js,Qi,JR,Jp,Yl,Y4,BC,Kk,Rr,YfH,YmE,Yax,KE],[380,9410,40,9070,6988,610,4977,14356,1826,20,1652,470,5320,4093,9070,1747,1747,3779,3304]⟩,⟨[Ys,Qa,Qd,YH,Yy,YS,Qw,Y8,Rc,BY,Y5,KN,JB,Y3,Ych,YfT,Bg,Uz,Yz],[558,16160,256,11052,2866,9792,6804,4896,1874,128,1422,2763,197,7812,4896,1980,5526,2844,11772]⟩,⟨[Yg,Qa,Qd,Zc,YH,Yf,Jx,Qi,Y8,QlZ,Rd,Y3,YT,YO,Rb,BP,JL,Yz,QbF],[6,488,48,225,360,56,30,372,75,68,12,54,75,300,90,90,96,426,244]⟩,⟨[YC,Qa,Qe,Yq,Yy,Yp,Qw,YW,QpI,YbF,Jo,BW,Yx,Yaw,K8,Kg,J9,Bg,Yv],[276,3847,368,4292,2800,4792,4080,2396,841,191,345,92,3634,2396,882,882,1158,382,7714]⟩,⟨[Yd,Zc,YH,WT,Ja,Y8,BH,Yk,Yr,YT,YO,Qdy,Rb,RV,JL,Yah,QDI,QsM,Yz],[4,87,536,452,140,29,880,110,56,29,116,24,108,108,2,220,104,1000,276]⟩,⟨[Yd,Zc,YH,WT,Qg,Qi,YK,Y8,QlZ,BH,Yk,Yr,YT,YO,Uw,Rb,Yah,QDI,Yz],[4,33,2,20,16,32,108,11,2,20,4,56,11,44,40,20,8,2,96]⟩,⟨[Ys,Qa,Qd,YH,Qg,YS,Qc,Qw,RN,YL,KN,JB,RP,YdI,Qhl,Bg,Ri,B6],[20,72,208,204,36,75,172,110,75,20,51,34,52,75,150,102,40,150]⟩,⟨[Ys,Qa,Qd,YH,Xk,QO,YS,Qw,RN,Y5,KN,JB,RP,Y3,YfU,Bg,Uz,QbF,Jb],[12,864,16,560,144,144,115,120,115,60,140,15,4,158,72,280,120,250,302]⟩,⟨[Ys,Qa,Qd,YH,YS,Qw,Y8,Rc,BY,Y5,KN,JB,Y3,Ych,Bg,Uz,QbF,Yz,UA],[126,7488,44,4284,1764,1288,882,292,22,644,1071,79,1764,882,2142,1288,1006,1764,770]⟩,⟨[Ys,Qa,Qd,YH,Yy,YS,Qw,Y8,QpI,Y5,KN,JB,RP,Y3,Ych,ZY,Bg,Yz,UA],[60,2674,80,1940,508,790,1038,395,208,519,485,75,20,790,395,1038,970,790,579]⟩,⟨[Yd,Zc,YH,WT,Ja,Y8,BH,Yk,Yr,YT,YO,Qdy,Rb,RV,YfV,Yah,QDI,QsM,Yz],[4,87,536,452,140,29,880,110,56,29,116,24,110,108,2,220,104,1000,276]⟩,⟨[YC,Qa,Qe,Yq,Yy,Yp,Qw,YW,QpI,YbF,Jo,BW,Yx,Yaw,K8,Kg,YfO,Bg,Yv],[276,3847,368,4292,2800,4792,4080,2396,841,191,345,92,3634,2396,2040,882,1158,382,7714]⟩,⟨[Ya,Qa,Qe,Yq,WT,QO,YW,YF,RQ,YA,Yx,YY,QaS,Y9,YaA,Bg,Jf,Qfq,Yv],[38,4400,4,1796,80,76,285,2,449,47,532,285,855,1140,38,898,406,38,532]⟩,⟨[Ya,Qa,Qe,Yq,Yba,YW,YF,RQ,YA,Yx,YY,Qhl,QdT,Y9,YaA,Bg,Jf,Qfq,Yv],[76,3670,8,172,1710,570,4,43,94,1064,570,6688,3580,570,76,86,1667,6916,1064]⟩,⟨[Yg,Qa,Zc,Yq,WT,Qae,Qi,YW,YM,JY,KA,Yi,YY,Y9,Ya2,Ybp,Bg,J5,Yv],[4,768,189,432,16,12,140,63,4,8,108,56,63,252,140,140,216,108,56]⟩,⟨[Yd,Qa,Wi,YH,Yf,Yu,Qi,Yo,BH,Yl,U6,Yr,JI,UR,Bg,YdB,Yz,YbM,YmW],[6,472,8,16,14,8,84,132,30,42,4,84,8,84,8,150,84,47,84]⟩,⟨[Zc,Yq,Qc0,YW,Yo,Yl,Ynz,Y4,YY,Qhl,Y9,R9,Vm,Rs,Yv,YnA,YnB],[21,48,4,7,8,2,12,4,7,8,28,6,40,16,40,24,4]⟩]
private theorem YrW:FQ.allOk 18 Ytb=true:=by decide +kernel
private abbrev Ytc:List FQ.C:=[⟨[Yg,Qa,Zc,Yq,Qae,Qi,YW,YM,KA,Yi,YY,Y9,Ya2,Kj,BI,Bg,J5,Qiz,Yv],[4,776,183,432,20,140,61,8,104,56,61,244,132,70,4,208,92,24,196]⟩]
private theorem Ytl:FQ.allOk 18 Ytc=true:=by decide +kernel
private abbrev Ytd:List FQ.C:=[⟨[Yd,Ql,Wi,Uy,Vt,Qv,Js,Qi,JR,YaB,Jp,Yl,Y4,Ydc,B5,YfY,YbN,QgY,Wz,Bh],[114,12,488,940,584,150,150,124,2180,488,6,354,141,488,468,292,235,708,366,1596]⟩,⟨[Yd,Ql,Wi,Uy,WT,Yf,Js,JR,YaB,Jp,Yl,Y4,Ydc,Yf7,ZdO,Rj,YbN,QgY,YaC,Bh],[532,56,3604,4944,2844,1990,9556,1178,3604,28,2123,658,3604,4778,9556,2123,1236,4246,6270,7448]⟩,⟨[Yd,Qa,Ql,Wi,Uy,WT,Vt,Yf,Qed,Js,YaB,Jp,Yl,BC,Ydc,Yf7,YfY,YbN,QgY,Yaz],[60,838,36,796,1504,538,1828,412,282,974,796,18,427,840,796,487,427,376,854,1694]⟩,⟨[Yd,Zc,WT,Yu,Y8,Yo,Yk,Bl,Yr,U0,YbS,YO,Uw,JU,Yz,YaP,Uo,UE,Ydt,UH],[36,84,108,972,412,176,176,97,346,412,568,84,568,97,734,528,194,180,176,316]⟩,⟨[Yd,Wi,Zc,QR,WT,Qed,Ygp,Yu,YK,Yo,Yk,Bl,Yr,YT,UM,Bi,Qlg,Uo,YaR,UH],[2,58,40,76,6,10,11,65,8,30,12,19,8,18,4,18,36,38,24,40]⟩,⟨[Yd,Ql,Uy,Yf,YoH,Qi,Ydy,Yo,QlZ,Yl,UB,Y4,BC,Ycg,RI,YoJ,YbN,YaY,QgY,QCj],[13534,172930,117324,27298,5610,51010,1870,21746,7750,42798,34586,8271,117224,1870,1870,22440,29331,132184,85596,234548]⟩,⟨[Yd,Wi,YH,Qj,Ja,Qg,Qi,Y8,Yo,QlZ,Yl,Ku,Yr,U0,YaI,JI,Uw,QgY,Yz,Vt],[2,170,216,98,10,150,174,184,89,6,87,54,28,184,170,170,340,174,368,108]⟩,⟨[Yd,YH,Qc0,Qed,Qi,YK,Y8,Yl,Ku,Yr,YT,KS,YaI,Qlg,JI,Uw,YdD,QgY,Vt,Qnm],[16,688,808,80,728,260,15,364,172,224,15,380,744,4056,352,96,428,728,344,1223]⟩,⟨[Yd,Wi,YH,Ja,Yu,Qi,Y8,Yl,Ku,Yr,YT,KS,UM,YbS,QLc,Uw,QgY,Vt,Qnm,YgQ],[2,8,48,10,76,18,10,9,12,28,10,11,14,62,28,12,18,24,2,34]⟩,⟨[Yd,Qa,Wi,QR,WT,Zw,Qed,YK,Ju,Yo,Yk,Bl,Ua,Bc,Uw,Rb,QM,RG,Uo,J3],[8,148,10,60,24,48,182,160,10,4,4,15,10,20,56,4,8,71,30,112]⟩,⟨[Yd,Qa,Wi,QR,WT,Zw,Qed,Yu,YK,Ju,Yo,Yk,Bl,Ua,JM,Ui,QM,J8,Uo,J3],[8,28,30,100,24,48,40,60,160,30,4,4,25,30,56,24,8,21,50,112]⟩,⟨[Yd,Wi,Zc,QR,WT,Qed,Yu,Qi,Yo,Yk,Bl,Yr,YT,Bc,Bi,Ur,Qlg,QM,Uo,Yz],[4,40,8,68,12,20,125,124,52,2,17,56,32,3,32,50,100,4,34,44]⟩,⟨[Yd,Wi,Zc,QR,WT,Zw,Qed,Yu,Yo,Yk,Bl,Yr,YT,UM,Bi,Ur,JU,QM,Uo,Yz],[8,80,47,160,24,48,40,256,42,66,96,112,33,124,33,100,56,132,192,88]⟩,⟨[Yd,Wi,QR,WT,Qed,Yu,YK,Ju,Yo,Yk,Bl,YT,Qdy,Rb,BU,JU,Qlg,QM,Uo,J3],[4,40,80,12,20,80,48,20,4,2,25,20,32,4,2,5,8,4,50,56]⟩,⟨[Yd,Wi,QR,WT,Zw,Qed,Yu,Qi,YK,Ju,Yo,Jz,Yk,Bl,YT,Uw,Rb,QM,Uo,J3],[2,14,28,6,2,10,31,10,30,7,1,3,1,7,7,14,6,2,14,28]⟩,⟨[Yd,Wi,QR,WT,Zw,Qed,Yu,YK,Y8,Yk,Bl,Yr,YT,UM,Ydm,Qfx,QM,Uo,Yz,Yhl],[4,16,76,12,8,20,91,36,16,4,19,56,16,6,1,8,8,38,44,24]⟩,⟨[Yd,Qa,Wi,QR,WT,Zw,Yu,Ju,BH,Yk,Bl,Yr,YT,UM,JM,BU,JU,QM,Uo,Jb],[16,22,202,240,88,176,492,101,80,32,77,224,101,88,96,16,17,64,154,224]⟩,⟨[Yd,Wi,QR,WT,Zw,Yu,YK,Y8,Yk,Bl,Yr,Bo,YT,UM,Bi,JU,QM,Uo,Yhq,Yz],[8,20,160,24,48,104,132,12,16,41,112,8,20,24,8,1,32,82,20,68]⟩,⟨[Yd,Wi,QR,WT,Zw,Qed,Yu,Qi,YK,Ju,Yo,Jz,Yk,Bl,YT,JM,Ui,QM,Uo,J3],[2,14,28,6,2,10,31,10,30,7,1,3,1,7,7,14,1,2,14,28]⟩,⟨[Yd,Qa,Wi,QR,WT,Zw,Yu,Qg,Ju,BH,Yk,Bl,Yr,YT,UM,JM,Ui,QM,Uo,Jb],[16,38,218,240,88,180,492,4,109,80,16,60,224,109,56,100,34,32,120,292]⟩,⟨[Yd,Qa,Wi,WT,Zw,Qed,Yu,YK,Yk,Bl,Yr,YT,UM,Bi,Ur,QM,Qsm,J8,QDI,Yz],[2,25,3,6,12,10,22,28,6,10,28,3,10,3,4,12,20,14,40,8]⟩,⟨[Yd,Qa,YH,WT,Zw,Qed,Y8,Yk,Ku,Yr,YT,UM,QaS,YO,Bi,Ur,QM,Ybc,QgB,Yz],[4,776,432,12,24,20,53,12,108,56,59,20,197,256,6,8,24,216,156,172]⟩,⟨[Yd,Qa,Zc,YH,Y8,Yo,Yk,Ku,YT,Qlg,QdT,YO,JM,Ur,QM,RG,UE,Yz,Rx,Yh2],[4,792,133,336,7,158,2,84,7,312,12,140,340,156,4,24,68,340,112,168]⟩,⟨[Yd,Ql,Wi,Uy,Qed,Ja,Js,Ydy,Ub,Yk,Yh3,UB,Y4,Ycg,QdT,RI,Yro,Yh4,QM,Yh2],[98,480,81,112,167,43,1616,494,53,2,28,96,46,494,104,413,212,1976,4,56]⟩,⟨[Yg,Qd,Zc,YH,Zw,Qae,Y8,Ybj,JX,Y3,Br,YT,YO,Qfx,Vt,Qar,Yz,YrJ],[2,20,18,36,9,6,6,9,4,12,2,6,24,13,18,76,12,9]⟩,⟨[Qa,Ql,Zc,Uy,Qc0,Qe,Ydy,Yo,Yk,Yh3,UB,Ycg,RI,Qfx,YaY,QM,QvW,QfW,KF,Yib],[6,10,27,72,3,2,9,2,3,18,2,9,36,8,16,6,7,52,52,36]⟩,⟨[Yd,Qa,YH,Qc0,Zw,Qed,Y8,Yo,Yl,Ku,YT,YO,Uw,Ybc,QgB,Yz,KI,Yep,Yja],[6,452,272,66,204,30,112,45,39,68,112,112,126,136,322,322,218,84,78]⟩,⟨[Yd,Qa,Wi,WT,Zw,Qed,Yu,YK,Yk,Bl,Yr,YT,UM,Uw,Bi,Ur,QM,Rx,Yjw],[8,101,5,24,48,40,208,48,10,40,24,5,12,28,5,2,20,176,80]⟩,⟨[Yd,Ql,Wi,Uy,Qc0,Js,Yk,YcR,UB,BC,YbQ,Rr,YeP,YeQ,Qfx,QM,Wj7,Qap,YjV],[43,580,48,541,45,153,45,36,116,210,105,48,26,118,206,90,685,99,72]⟩,⟨[Yd,Ql,Zc,QO,Uy,Zw,Js,JR,Jp,Yk,YcR,Y4,YbQ,YeS,YeQ,Qfx,Yh4,QM,YeR,Qsm],[152,16,244,4300,3492,662,770,3866,8,347,202,188,1014,244,195,694,4256,694,1014,404]⟩,⟨[Yd,Wi,QR,WT,Yu,Qi,Yo,Yk,Bl,Y4,Yr,YT,UM,JI,Bi,Ur,JU,QM,Yj6,Qsm],[128,1724,4392,224,3604,448,592,432,1333,160,1792,328,896,1396,328,896,235,864,470,2666]⟩,⟨[Yd,Qa,WT,Qi,Yo,Yk,Bl,Y4,Yr,YT,Ydm,YO,Bi,Ur,RV,QM,Qsm,QgB,QfK,Yz],[24,438,42,84,832,802,669,30,336,422,422,422,422,383,1227,1604,1338,94,2232,430]⟩]
private theorem Yr6:FQ.allOk 19 Ytd=true:=by decide +kernel
private abbrev Yte:List FQ.C:=[⟨[Yd,WT,Qed,Yu,Qi,YK,Yo,Yk,Bl,Yr,YT,YO,Bi,Ur,RV,QM,Qsm,Vq,QDI,Yz],[2,6,10,36,12,22,18,18,21,28,12,12,12,17,17,36,42,2,16,28]⟩,⟨[Yd,Qa,Zc,WT,Qi,Y8,BH,Yl,Ku,Yr,Bo,YT,KS,YaI,YO,QgY,QsN,Yz,Ykd],[12,972,587,66,152,151,60,76,324,168,46,151,134,134,738,152,20,436,648]⟩,⟨[Yd,Qa,Zc,WT,Qed,Qi,Yo,Yk,Bl,Yr,YT,YaI,YO,Bi,Ur,RV,QM,Qsm,QfK,Yz],[8,688,355,24,40,48,290,290,128,112,157,116,512,157,228,344,580,256,864,344]⟩,⟨[Yd,Wi,WT,Zw,Qed,Yu,YK,Yk,Bl,Yr,Bo,YT,UM,Bi,QM,Qsm,J8,QDI,Yz],[1,1,3,6,5,7,22,2,5,14,1,1,3,1,4,10,3,20,8]⟩,⟨[Ql,Wi,QO,Qc0,Qe,Ydg,Qi,Yo,Yl,YcR,UB,BC,Ykr,Rr,YeP,YaY,Qsm,Qlg,Yks,Vq],[10,79,72,3,2,18,96,47,49,18,2,74,61,79,90,164,36,104,98,5]⟩,⟨[Yd,Ql,Wi,YH,WT,Zw,YK,Ju,Jp,Yk,Bl,Y4,U0,Rb,RV,JL,QM,Qsm,UD,J3],[456,48,5932,6512,732,1368,8632,5932,24,4059,2545,564,5932,3489,4173,570,8118,5090,18452,15610]⟩,⟨[Yd,Ql,Wi,Uy,WT,Yf,Js,JR,YaB,Ub,Jp,Yk,Y4,Ymf,Ymg,YfG,Yax,QM,UD,Bh],[3040,320,5876,1148,2600,3596,19161,48952,5876,7409,160,1807,3760,5876,287,287,1520,3614,13932,49526]⟩,⟨[Yg,Qd,Wi,YH,Zw,Yf,YS,Ju,JY,JW,Yc6,Y3,Ua,QdT,Ui,BP,JL,Qsm,Xc,Jb],[160,96,3150,11964,15920,3672,6300,3150,752,48,909,2240,3150,4384,4060,3900,4060,1818,5691,10360]⟩,⟨[Yg,Qa,Qd,Wi,WT,Ygp,YS,Ju,Jz,JW,Yc6,Y7,Y3,YT,YfJ,Ui,BP,JL,Qsm,Jb],[1216,10846,128,12710,1040,586,27360,6355,2526,64,434,1504,17024,6355,912,1650,434,1650,868,20324]⟩,⟨[Yg,Qa,Qd,Wi,WT,YS,Ju,Jz,JW,Yc6,Y7,Y3,YT,YdD,Ui,BP,JL,Qsm,Jb,Qjy],[304,2744,32,3552,142,6840,1603,601,16,194,376,4256,1603,173,498,194,498,388,5252,236]⟩,⟨[Yg,Qa,Qd,YH,Yf,Qi,Y8,QlZ,JY,JW,Ybj,Y3,YT,QaS,YO,Ur,BP,JL,Ybc,Yz],[20,2969,12,1800,34,536,212,123,94,6,326,280,212,636,848,124,124,268,652,816]⟩,⟨[Yg,Qa,Qd,YH,Yf,Qi,Y8,QlZ,Ybj,Y7,Rd,Y3,YT,QaS,YO,Rb,BP,JL,Ybc,Yz],[60,8441,80,5100,192,1512,599,287,927,75,20,790,599,1797,2396,348,348,408,1854,2302]⟩,⟨[Yg,Qa,Qd,YH,Yf,Qi,Y8,QlZ,Ybj,Y7,Rd,Y3,YT,QaS,YO,Rb,BP,YfV,Ybc,Yz],[60,8441,80,5100,192,1512,599,287,927,75,20,790,599,1797,2396,756,348,408,1854,2302]⟩,⟨[Qa,Qd,Zc,YH,Qc0,Y8,YM,Ybj,JX,YT,YO,Ur,BP,Qfx,YeD,YnE,QgB,Rf,Yz,YnF],[40,40,99,304,12,33,8,74,8,33,132,14,2,32,64,24,224,8,224,148]⟩]
private theorem Yst:FQ.allOk 19 Yte=true:=by decide +kernel
private abbrev Ytf:List FQ.C:=[⟨[Yd,Ql,Wi,Uy,WT,Vt,Js,JR,YaB,Jp,Yk,Yme,Y4,Ycg,Kk,YfG,Yax,QM,Wfa,UD,Bh],[912,96,2560,4532,1464,2736,1311,18076,1280,48,1140,235,1128,1280,3809,1368,1140,2280,470,10616,18076]⟩]
private theorem Ytm:FQ.allOk 20 Ytf=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 63100500 in
theorem companionFrame53_4 {k l s a d o Z i b t R H T v g e m C J W:ℤ}
  (r:0 ≤ i)
  (G:0≤b)
  (q:0 ≤ -i+e)
  (a6:0≤1-e)
  (b5:0≤H)
  (D:0≤1-i-H)
  (b7:0 ≤ -2*d+o)
  (p:0≤1+2*d-o)
  (K:0≤g)
  (c3:0≤a)
  (V:0 ≤ -a-2*d+3*o+i)
  (d4:0≤Z)
  (x:0≤1-Z)
  (a0:0≤a-Z)
  (e2:0 ≤ m)
  (d8:0≤2*o+4*g-m)
  (n:0≤k+2*i-m)
  (d5:0 ≤ s)
  (O:0≤t)
  (u:0≤k+3*i+T)
  (a4:0≤1+4*R-e+C)
  (I:0≤1+4*T+C)
  (j:0 ≤ -l+2*s-o)
  (a7:0≤2*a+2*i+4*R+m)
  (e3:0≤k+2*i)
  (d3:0≤1+2*d+i)
  (k5:0≤1+2*o+i)
  (i6:0≤a+i+2*R+m)
  (c6:0 ≤ -d+o-Z+i)
  (a8:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (b6:0≤l+2*a-o-2*t+2*J)
  (b0:0 ≤ -l-2*a+o+2*t-2*J)
  (N:0 ≤ -k+2*a-4*H+2*W)
  (a9:0≤k-2*a+4*H-2*W)
  (d1:0≤9*k-l-2*s+3*a+3*d-2*o-Z+33*i-5*b+t+8*v)
  (P:0≤3*k-4*s+2*a+2*d-4*Z+12*i)
  (d2:0≤6*k-3*s+2*a+d+22*i-4*b+5*v)
  (f:0≤2-R-T+2*v)
  (a3:0 ≤ -s∨0≤l-2*s+o)
  (z:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (B:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (c0:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (F:0≤2*a+2*i+4*R-m∨0≤a-o+i+2*R-2*g+m)
  (Q:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (w:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (E:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (h:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (A:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (b1:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (e0:0 ≤ -g∨0≤a+2*d-i+4*g+e-m)
  (h4:0≤a-i+e-m∨0≤k-Z+i+e-m)
  (y:0≤l+o+2*T+2*g∨0 ≤ -2*t-2*R+2*T+2*g)
  (b4:0≤l+o+2*t+2*R∨0≤2*t+2*R-2*T-2*g)
  (L:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (b2:0 ≤ -l-o-2*t-2*R∨0 ≤ -l-o-2*T-2*g)
  (M:0 ≤ -g∨0 ≤ -t)
  (e4:0 ≤ -2+t-g∨0 ≤ -t+g)
  (e6:0 ≤ -J∨0 ≤ -2+J)
  (b3:0≤T-v∨0 ≤ -2-T+v)
  (f3:0 ≤ -t∨0 ≤ -1+t)
  (h5:0 ≤ -v∨0 ≤ -1+v)
  (f4:0≤t-g∨0 ≤ -2-t+g)
  (a2:0 ≤ -2-J∨0≤J)
  (a5:0 ≤ -W∨0 ≤ -2+W)
  (c1:0 ≤ -k-2*Z∨0 ≤ -4+k+2*Z)
  (U:0 ≤ -k∨0 ≤ -2+k)
  (l9:0 ≤ -l+o∨0 ≤ -2+l-o)
  (b9:0 ≤ -1-d∨0≤d)
  (g1:0 ≤ -1-o∨0≤o)
  (f7:0 ≤ -g∨0 ≤ -1+g)
  (h1:0 ≤ -l∨0 ≤ -1+l)
  (c7:0 ≤ -R∨0 ≤ -1+R)
  (d0:0 ≤ -R+T∨0 ≤ -2+R-T)
  (n3:0 ≤ -2+T-v∨0 ≤ -T+v)
  (h2:0 ≤ -2*m-J∨0 ≤ -2+2*m+J)
  (c2:0 ≤ -1-v∨0≤v)
  (h6:0≤2*R-J∨0 ≤ -2-2*R+J)
  (m0:0 ≤ -2+R+T∨0 ≤ -R-T)
  (h9:0 ≤ -2-R+T∨0≤R-T)
  (a1:0 ≤ -2-W∨0≤W)
  (i7:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (c9:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (g0:0 ≤ -2-k∨0≤k)
  (S:0 ≤ -i∨0 ≤ -1+i)
  (g9:0 ≤ -e∨0 ≤ -1+e)
  (c4:0 ≤ -s∨0 ≤ -1+s)
  (e1:0 ≤ -1-R∨0≤R)
  (m1:0 ≤ -T∨0 ≤ -1+T)
  (l5:0 ≤ -2*v+W∨0 ≤ -2+2*v-W)
  (l6:0 ≤ -1-T∨0≤T)
  (i4:0 ≤ -2-2*t-J∨0≤2*t+J)
  (g2:0 ≤ -2+2*d-J∨0 ≤ -2*d+J)
  (e5:0 ≤ -2+2*o-J∨0 ≤ -2*o+J)
  (m2:0 ≤ -2-2*o-R+T∨0≤2*o+R-T)
  (n4:0 ≤ -2-d-v∨0≤1+d+v)
  (i5:0 ≤ -2*d+R-T∨0 ≤ -2+2*d-R+T)
  (b8:0 ≤ -H∨0 ≤ -1+H)
  (c5:0 ≤ -d∨0 ≤ -1+d)
  (j7:0 ≤ -2-2*o-W∨0≤2*o+W)
  (n5:0 ≤ -2-2*d+t-g∨0≤2*d-t+g)
  (k2:0 ≤ -m∨0 ≤ -1+m)
  (i8:0 ≤ -1-s-v∨0 ≤ s+v)
  (g7:0≤k-2*s∨0 ≤ -2-k+2*s)
  (m3:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (d9:0 ≤ -Z∨0 ≤ -1+Z)
  (g3:0 ≤ -4-k+2*Z∨0≤k-2*Z)
  (c8:0 ≤ -k+2*Z∨0 ≤ -4+k-2*Z)
  (c:0 ≤ -2-R+T∨0 ≤ -2+R-T∨0 ≤ -R-T+2*v)
  (d7:0 ≤ -o∨0 ≤ -1+o)
  (f8:0 ≤ -1-l∨0≤l)
  (m4:0 ≤ -4+k-4*d+2*Z∨0 ≤ -k+4*d-2*Z)
  (f6:0 ≤ -2+k-2*d∨0 ≤ -k+2*d)
  (j8:0 ≤ -k-2*d∨0 ≤ -2+k+2*d)
  (m5:0≤k-2*d∨0 ≤ -2-k+2*d)
  (n6:0 ≤ -2-2*l-J∨0≤2*l+J)
  (e7:0 ≤ -1-l-v∨0≤l+v)
  (l0:0 ≤ -2-t-2*v+g∨0≤t+2*v-g)
  (d6:0 ≤ -1-v-m∨0≤v+m)
  (g5:0≤2-k∨0 ≤ -4+k)
  (k6:0 ≤ -2+2*d-W∨0 ≤ -2*d+W)
  (f5:0 ≤ -2*d∨0 ≤ -2+2*d)
  (n7:0 ≤ -2-k-W∨0≤k+W)
  (n8:0≤k-2*a+4*Z∨0 ≤ -4-k+2*a-4*Z)
  (j9:0 ≤ -1+k-d∨0 ≤ -k+d)
  (n9:0≤2-3*k-J∨0 ≤ -4+3*k+J)
  (e9:0 ≤ -k+a-Z∨0 ≤ -2+k-a+Z)
  (f1:0 ≤ -k-2*R∨0 ≤ -2+k+2*R)
  (l1:0 ≤ -k-t+g∨0 ≤ -2+k+t-g)
  (h7:0 ≤ -d-R∨0 ≤ -1+d+R)
  (g8:0 ≤ -2-k-2*R∨0≤k+2*R)
  (o0:0 ≤ -2-2*g-W∨0≤2*g+W)
  (h0:0 ≤ -2-2*d+2*m+J∨0≤2*d-2*m-J)
  (g4:0 ≤ -2+2*d-2*m∨0 ≤ -2*d+2*m)
  (m6:0≤t-g-2*m-J∨0 ≤ -2-t+g+2*m+J)
  (f2:0 ≤ -a∨0 ≤ -1+a)
  (o1:0 ≤ -o+g∨0 ≤ -1+o-g)
  (k7:0 ≤ -2-2*Z+W∨0≤2*Z-W)
  (f9:0 ≤ -2*H+W∨0 ≤ -2+2*H-W)
  (o2:0 ≤ -2*e-W∨0 ≤ -2+2*e+W)
  (k0:0≤a-3*Z∨0 ≤ -2-a+3*Z)
  (o3:0 ≤ -2*i-W∨0 ≤ -2+2*i+W)
  (k1:0 ≤ -2*d+2*e∨0 ≤ -2+2*d-2*e)
  (i0:0 ≤ -2+k-W∨0 ≤ -k+W)
  (h8:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (l2:0≤d-Z∨0 ≤ -1-d+Z)
  (o4:0 ≤ -2-2*R+W∨0≤2*R-W)
  (o5:0 ≤ -1-d+W∨0≤d-W)
  (k3:0 ≤ -2-2*d∨0≤2*d)
  (o6:0 ≤ -2+k∨0 ≤ -k)
  (i1:0 ≤ -2*i+W∨0 ≤ -2+2*i-W)
  (k8:0≤6+a-i+e-m∨0 ≤ -8-a+i-e+m)
  (o7:0 ≤ -1+s-d∨0 ≤ -s+d)
  (m7:0 ≤ -1+s-m∨0 ≤ -s+m)
  (l3:0 ≤ -2+t-g-2*m∨0 ≤ -t+g+2*m)
  (o8:0 ≤ -2*d-2*m+J∨0 ≤ -2+2*d+2*m-J)
  (f0:0≤t-g-J∨0 ≤ -2-t+g+J)
  (o9:0 ≤ -2-2*o-J∨0≤2*o+J)
  (i2:0 ≤ -2*t-W∨0 ≤ -2+2*t+W)
  (l7:0 ≤ -2-2*d+J∨0≤2*d-J)
  (l8:0 ≤ -2-2*d+2*v+J∨0≤2*d-2*v-J)
  (p0:0 ≤ -2*d+t+2*v-g∨0 ≤ -2+2*d-t-2*v+g)
  (p1:0 ≤ -2*d-2*v+W∨0 ≤ -2+2*d+2*v-W)
  (p2:0 ≤ -2-2*v-W∨0≤2*v+W)
  (m8:0 ≤ -2*g-J∨0 ≤ -2+2*g+J)
  (j6:0 ≤ -2+2*s-W∨0 ≤ -2*s+W)
  (m9:0 ≤ -2*s-W∨0 ≤ -2+2*s+W)
  (j4:0 ≤ -s-v∨0 ≤ -1+s+v)
  (p3:0≤t+g-J∨0 ≤ -2-t-g+J)
  (k9:0 ≤ -2*k∨0 ≤ -4+2*k)
  (j5:0 ≤ -k+2*l∨0 ≤ -2+k-2*l)
  (k4:0≤5*k-4*d+2*Z∨0 ≤ -4-5*k+4*d-2*Z)
  (n0:0 ≤ -2+2*a-J∨0 ≤ -2*a+J)
  (h3:0≤2*k+t-g-J∨0 ≤ -2-2*k-t+g+J)
  (p4:0≤4*d+t-g-2*J∨0 ≤ -2-4*d-t+g+2*J)
  (i3:0 ≤ -2-2*l-2*d-2*m∨0≤2*l+2*d+2*m)
  (i9:0 ≤ -t+g-2*m+J∨0 ≤ -2+t-g+2*m-J)
  (n1:0 ≤ -2+t+g-4*m∨0 ≤ -t-g+4*m)
  (p5:0≤3*k+2*d-J∨0 ≤ -2-3*k-2*d+J)
  (j0:0 ≤ -2+2*d-4*m∨0 ≤ -2*d+4*m)
  (j1:0 ≤ -t+g-4*m+J∨0 ≤ -2+t-g+4*m-J)
  (p6:0≤t+2*v-g-4*m∨0 ≤ -2-t-2*v+g+4*m)
  (p7:0 ≤ -2-2*d+2*g-4*m+J∨0≤2*d-2*g+4*m-J)
  (j2:0≤2*d+2*v-4*m∨0 ≤ -2-2*d-2*v+4*m)
  (j3:0≤4*k+t-g-J∨0 ≤ -2-4*k-t+g+J)
  (p8:0 ≤ -2*s-J∨0 ≤ -2+2*s+J)
  (g6:0 ≤ -2+W∨0 ≤ -W)
  (n2:0 ≤ -a-v∨0 ≤ -1+a+v)
  (l4:0 ≤ -2*R+J∨0 ≤ -2+2*R-J)
  (e8:0≤2-R+T∨0 ≤ -6+R-T∨0 ≤ -R-T+2*v) :
    0≤27*k-l-6*s+9*a+6*d-3*o-5*Z+86*i+28*v:=by
 by_contra! hneg
 have hc:27*k-l-6*s+9*a+6*d-3*o-5*Z+86*i+28*v ≤ -1:=by clear * - hneg; omega
 rcases L with L|L
 ·rcases a2 with a2|a2
  ·rcases d0 with d0|d0
   ·rcases c2 with c2|c2
    ·rcases c0 with c0|c0
     ·rcases b4 with b4|b4
      ·rcases g1 with g1|g1
       ·exact FQ.f8 Ysm 0 q a6 V O d3 b6 c0 a2 g1
       ·rcases b9 with b9|b9
        ·exact FQ.f2 YrP 0 p b9 g1
        ·rcases m2 with m2|m2
         ·exact jf14 Yr0 0 hc G q a6 V e2 n a7 a8 P f c0 b9 g1 m2
         ·rcases c4 with c4|c4
          ·exact jf14 Yr0 1 hc r D p V x u j b6 f b4 L a2 d0 c4
          {rcases a3 with a3|a3;{exact jf1 YrN 0 a3 c4};{rcases A with A|A|A;{exact jf1 YrN 0 A c4};{rcases S with S|S;{rcases B with B|B;{rcases U with U|U;{rcases n3 with n3|n3;{rcases c1 with c1|c1;{exact jf16 Ysd 0 hc G D n j e3 d1 f B A b4 L c1 n3 S c4};{exact FQ.f2 YrP 1 x c1 U}};{exact FQ.f4 Yso 0 u U n3 c2 S}};{rcases c with c|c|c;{exact jf16 Ysd 1 hc r q p x n O a4 b6 f a3 B c0 A a2 U c};{exact FQ.f2 YrP 2 d0 c};{exact jf16 Ysd 2 hc r q p x n O u a4 b6 a3 B c0 A a2 U c}}};{rcases c with c|c|c;{exact jf16 Ysd 3 hc q p x n O a4 b6 f B c0 A b4 a2 S c4 c};{exact FQ.f2 YrP 2 d0 c};{exact jf16 Ysd 4 hc q p x n O u a4 b6 B c0 A b4 a2 S c4 c}}};{rcases c with c|c|c;{rcases z with z|z|z;{exact jf16 Ysd 5 hc q D x O a4 j b6 f z A L a2 b9 S m2 c};{exact jf16 Ysd 6 hc q p x n O a4 j a7 b6 f z A a2 b9 S c};{exact jf15 Ysb 0 hc q D b7 V x n a4 f a3 z c0 L S m2 c}};{exact FQ.f2 YrP 2 d0 c};{rcases z with z|z|z;{exact jf16 Ysd 7 hc q x e2 n O u a4 j b6 P z A a2 b9 S c};{exact jf16 Ysd 8 hc q p x n O a4 j a7 b6 z A a2 b9 d0 S c};{exact jf15 Ysb 1 hc q V e2 n O u a4 j a7 P z A b9 S c}}}};{rcases c with c|c|c;{rcases z with z|z|z;{exact jf14 Yr0 2 hc r q D b7 V x a4 j f z A L c4 c};{exact jf14 Yr0 3 hc r q V x n a4 j a7 f z c0 A c4 c};{exact jf14 Yr0 4 hc r q b7 V x n u a4 j f z A c4 c}};{exact FQ.f2 YrP 2 d0 c};{exact jf14 Yr0 5 hc x e2 n O u j a7 b6 P A a2 b9 c4 c}}}}
      {rcases b9 with b9|b9;{exact FQ.f12 Ysi 0 q a6 p V e2 d8 b6 c0 b4 a2 b9 d0};{rcases c with c|c|c;{rcases B with B|B;{rcases h with h|h|h;{exact jf18 Ysa 0 hc r q D p K V x n a4 j b6 f B h b4 L a2 c};{exact jf18 Ysa 1 hc r q D p K V x n a4 j b6 f B h b4 L a2 c};{exact jf18 Ysa 2 hc r q D p K V x n a4 j b6 f B h b4 L a2 c}};{exact jf18 Ysa 3 hc r G q p K V x n a4 a7 a8 b6 f B c0 b4 a2 c}};{exact FQ.f2 YrP 2 d0 c};{rcases z with z|z|z;{exact jf19 Yr6 0 hc G q D K e2 n O u a4 a8 b6 P z c0 b4 L a2 b9 c};{exact jf17 Yse 0 hc G q p x n O u a4 a7 a8 b6 P z c0 a2 d0 c};{exact jf15 Ysb 2 hc G q V n u a4 a7 e3 a8 P z c0 b9 c2 c}}}}
     ·rcases b4 with b4|b4
      {rcases c with c|c|c;{rcases b9 with b9|b9;{exact jf14 Yr0 6 hc G q a6 p V n j a7 a8 P f b9 c2 c};{rcases d7 with d7|d7;{exact jf15 Ysb 3 hc G b5 D V e2 d8 n a7 a8 P f c0 b9 c d7};{rcases c4 with c4|c4;{exact jf14 Yr0 7 hc r D p V x u j b6 f b4 L a2 c4 c};{rcases A with A|A|A;{exact jf1 YrN 0 A c4};{rcases z with z|z|z;{exact jf18 Ysa 4 hc q D K x n a4 b6 f z c0 A b4 L a2 b9 c4 c d7};{exact jf18 Ysa 5 hc G q p K n j a7 b6 d1 P f z c0 A b4 a2 b9 c};{exact jf15 Ysb 4 hc K V x n j f z c0 A b4 b9 c4 c d7}};{rcases z with z|z|z;{exact jf18 Ysa 6 hc q D K V x n u a4 b6 f z c0 A b4 L a2 c4 c};{exact jf16 Ysd 9 hc r q p V x n a4 j a7 b6 f z A b4 a2 c};{exact jf14 Yr0 4 hc r q b7 V x n u a4 j f z A c4 c}}}}}};{exact FQ.f2 YrP 2 d0 c};{rcases z with z|z|z;{rcases w with w|w|w;{exact jf18 Ysa 7 hc G q p K n u a4 j a8 b6 P z c0 w b4 a2 c2 c};{exact jf18 Ysa 8 hc G q K V n O u a4 e3 i6 a8 b6 P z c0 w.2 a2 c};{exact jf19 Yr6 1 hc G q D p V n u a4 a8 b6 P z c0 w.1 b4 L a2 d0 c}};{exact jf18 Ysa 9 hc G q p K n u a4 j a7 a8 b6 P z c0 b4 a2 d0 c};{exact jf18 Ysa 10 hc G q p V d8 n u a4 a7 e3 a8 b6 P z c0 b4 a2 c}}}
      {rcases c with c|c|c;{rcases z with z|z|z;{exact jf19 Yr6 2 hc r G q D p K V x n a4 a8 b6 f z c0 b4 L a2 c};{rcases F with F|F;{exact jf18 Ysa 11 hc r G q p K V x n a4 a8 b6 f z c0 F b4 a2 c};{exact jf18 Ysa 12 hc G q p K V x n a4 a7 a8 b6 f z c0 F b4 a2 c}};{rcases a3 with a3|a3;{exact jf18 Ysa 13 hc r q D p K V x n a4 b6 f a3 z c0 b4 L a2 c};{exact jf17 Yse 1 hc r q p K V x n a4 b6 f a3 z c0 b4 a2 c}}};{exact FQ.f2 YrP 2 d0 c};{rcases z with z|z|z;{rcases w with w|w|w;{exact jf18 Ysa 14 hc G q p K n O u a4 I a8 b6 P z c0 w a2 c2 c};{exact jf18 Ysa 8 hc G q K V n O u a4 e3 i6 a8 b6 P z c0 w.2 a2 c};{exact jf18 Ysa 15 hc G q a6 p V x n u a4 a8 b6 z c0 w.1 b4 a2 d0 c}};{exact jf18 Ysa 16 hc G q p K n O u a4 j a7 a8 b6 P z c0 a2 d0 c};{exact jf18 Ysa 17 hc G q p V d8 n u a4 a7 e3 a8 b6 P z c0 b4 a2 c}}}
    ·exact jf13 YrX 0 hc G V e2 n O j d3 a8 b6 d1 P a2 c2
   ·rcases a1 with a1|a1
    ·rcases c9 with c9|c9
     ·exact FQ.f9 Ysp 0 q a6 b5 x u N L d0 a1 c9
     ·rcases e7 with e7|e7
      {rcases b9 with b9|b9;{exact FQ.f6 Ysk 0 q a6 p V d4 b9 c9};{rcases a3 with a3|a3;{exact jf15 Ysb 5 hc b5 x O u j b6 N f a3 L a2 b9 d0 a1 c9};{rcases U with U|U;{exact jf15 Ysb 6 hc q a6 D p O u b6 f a3 L a2 U d0 c9 e7};{rcases A with A|A|A;{exact jf13 YrX 1 hc b5 p u j N f A L U b9 d0 a1 c9};{rcases z with z|z|z;{exact jf15 Ysb 7 hc D p V x O u I j N f z A L d0 a1};{rcases S with S|S;{rcases F with F|F;{exact jf17 Yse 2 hc q b5 p x n O u N f z F A d0 a1 S e7};{exact jf18 Ysa 18 hc q b5 p K x n O u N f a3 z F A d0 a1 S e7}};{rcases f5 with f5|f5;{exact FQ.f12 Ysi 1 hc p n u a7 f a3 U d0 c9 S e7 f5};{rcases F with F|F;{exact jf16 Ysd 10 hc q p x n O u b6 f a3 z F A a2 U S e7};{exact jf13 YrX 2 hc K x d8 n u f a3 F U c9 S e7 f5}}}};{exact jf15 Ysb 8 hc V n u I c6 N f a3 z L U b9 d0 a1 e7}};{rcases S with S|S;{rcases c8 with c8|c8;{exact jf13 YrX 3 hc b5 p x u N f A d0 a1 S c8 e7};{rcases F with F|F;{exact jf14 Yr0 8 hc r b5 p u a7 N f F A d0 a1 c8 e7};{exact jf15 Ysb 9 hc r b5 p K d8 n u N f a3 F d0 a1 c8 e7}}};{rcases w with w|w|w;{exact FQ.f2 YrP 3 q w S};{rcases F with F|F;{exact jf14 Yr0 9 hc x O u a7 b6 f a3 F w.2 A a2 U S e7};{exact jf13 YrX 4 hc K x n u a7 f a3 F w.2 d0 c9 S e7}};{rcases F with F|F;{exact jf14 Yr0 10 hc p x O u a7 b6 f a3 F A a2 U S e7};{exact jf13 YrX 5 hc x n u f a3 F w.1 w.2 U b9 c9 S e7}}}}}}}}
      ·rcases g2 with g2|g2
       ·rcases b9 with b9|b9
        ·exact FQ.f10 Ysq 0 q a6 b5 p V u N L b9 d0 a1
        ·rcases h2 with h2|h2
         {rcases z with z|z|z;{exact jf15 Ysb 10 hc G D p x I j a8 N f z L d0 a1 c9 e7};{rcases h with h|h|h;{exact jf13 YrX 6 hc b7 V d4 u j N h L b9 d0 a1 c9 e7};{exact jf16 Ysd 11 hc q a6 V x O u I j b6 f z h b9 d0 h2 e7};{rcases Q with Q|Q;{exact jf18 Ysa 19 hc q D V x O u I j b6 z Q h L b9 d0 h2 c9 e7};{exact jf18 Ysa 20 hc q a6 D V x O u I j b6 f z Q.2 h L b9 d0 h2}}};{exact jf16 Ysd 12 hc G D p V x n u I j a8 N f z L d0 a1}}
         ·rcases i4 with i4|i4
          ·rcases S with S|S
           {rcases c8 with c8|c8;{exact FQ.f8 Ysm 1 x u N L d0 a1 S c8};{rcases h with h|h|h;{exact jf13 YrX 7 hc b5 V u j N h L b9 d0 a1 S c8 e7};{exact jf15 Ysb 11 hc r b5 p V n O u j a7 N f h d0 a1 c8};{rcases g8 with g8|g8;{rcases F with F|F;{exact jf15 Ysb 12 hc p K u j b0 f F h d0 h2 S i4 c8 e7 g8};{rcases b1 with b1|b1;{rcases y with y|y;{rcases c0 with c0|c0;{exact FQ.f12 Ysi 2 hc G b5 d4 j a8 N c0 b9 a1 S c8 e7};{rcases E with E|E;{rcases f7 with f7|f7;{rcases Q with Q|Q;{exact jf13 YrX 8 hc d4 u j c0 F Q h b1 f7 S c8 e7 g8};{rcases e9 with e9|e9;{exact jf13 YrX 9 hc b7 u f c0 Q.2 h b1 y f7 d0 S e9};{exact jf13 YrX 10 hc r b7 x f c0 Q.2 h b1 y f7 d0 e9}}};{exact jf14 Yr0 11 hc a6 p V x n u j f F E h f7 S g8}};{rcases h4 with h4|h4;{exact FQ.f4 Yso 1 E h4};{exact jf16 Ysd 13 hc q b5 p d8 n u a7 N f c0 E h b1 h4 a1 S}}}};{exact jf14 Yr0 12 hc p V n O u j f F h y d0 S c8 g8}};{exact jf14 Yr0 13 hc q p V n u j f F h b1 d0 S c8 g8}}};{exact jf15 Ysb 13 hc r G b5 p K u j a8 N f h d0 a1 c8 g8}}}}
           ·rcases a3 with a3|a3
            ·exact jf14 Yr0 14 hc b5 V n O j N a3 b9 h2 a1 c9 S i4 e7
            ·rcases w with w|w|w
             ·exact FQ.f2 YrP 3 q w S
             {rcases z with z|z|z;{exact jf17 Yse 3 hc G D O I j a8 b6 N f z w.2 L a2 d0 a1 c9 S};{rcases y with y|y;{rcases Q with Q|Q;{rcases i5 with i5|i5;{exact jf13 YrX 11 q a6 I N z Q w.1 w.2 L d0 a1 i5};{rcases c0 with c0|c0;{exact jf15 Ysb 14 hc q a6 D b7 O u b6 a3 c0 L a2 d0 c9 i5 e7};{exact jf17 Yse 4 hc q a6 D K n O u b6 a3 c0 Q L a2 d0 c9 i5 e7}}};{rcases n4 with n4|n4;{rcases h with h|h|h;{exact jf13 YrX 12 hc D c3 j f w.1 w.2 h y L b9 d0 c9 S};{exact FQ.f7 Ysl 0 O j w.1 h y d0};{rcases b1 with b1|b1;{exact jf15 Ysb 15 hc q b7 x u I j f z Q.2 w.1 h b1 d0 S};{exact jf15 Ysb 16 hc q a6 b7 x u I j f z Q.2 w.1 h b1 d0 n4}}};{exact jf16 Ysd 14 hc G D b7 K n u j a8 N Q.1 L d0 a1 c9 S n4}}};{exact FQ.f4 Yso 2 O w.1 y d0}};{exact jf17 Yse 5 hc G b7 V x d8 n I a8 b0 f a3 z w.1 d0 h2 S i4}}
             {rcases E with E|E;{rcases h with h|h|h;{exact FQ.f12 Ysi 3 hc D c3 V u j h L b9 d0 c9 S e7};{exact jf15 Ysb 17 hc a6 p x O u j a7 b0 f E h d0 h2 S e7};{rcases z with z|z|z;{exact jf19 Yr6 3 hc a6 p n I j b0 N f z w.1 E h L d0 h2 a1 c9 i4 e7};{rcases U with U|U;{exact jf16 Ysd 15 hc a6 b5 D p n u j b0 w.1 E h U h2 c9 i4 e7};{rcases o0 with o0|o0;{rcases F with F|F;{exact jf17 Yse 6 hc p x n u I j b0 f z F w.1 E h U h2 S i4};{exact jf15 Ysb 18 hc b5 D p V x n u j N f F w.1 h d0 o0}};{exact jf17 Yse 7 hc a6 D p x n I j a9 f z E h U b9 d0 S o0}}};{exact jf16 Ysd 16 hc V x n I b0 f a3 z w.1 w.2 h b9 d0 h2 S i4}}};{rcases F with F|F;{exact jf18 Ysa 21 hc G q a6 b5 p n O u j a8 b6 N f F E a2 a1 c9};{rcases b3 with b3|b3;{exact jf17 Yse 8 hc G q b5 x d8 n j a8 N f F w.1 w.2 E b3 b9 a1};{exact jf17 Yse 9 hc G q a6 b5 p x d8 n u j a8 N f F w.1 b3 a1}}}}
          {rcases h with h|h|h;{exact jf15 Ysb 19 hc b5 V n u j N h L a2 b9 d0 h2 a1 c9 e7};{exact jf15 Ysb 20 hc q a6 V d4 n u j a7 b0 h b9 d0 c9 i4 e7};{rcases a3 with a3|a3;{exact jf15 Ysb 21 hc V d4 n u j N a3 L a2 b9 d0 h2 a1 c9 e7};{rcases z with z|z|z;{exact jf17 Yse 10 hc p K x n u I j N f z h L a2 d0 h2 a1 g2};{rcases c0 with c0|c0;{exact jf16 Ysd 17 hc q a6 D p n u b6 a3 c0 L a2 d0 h2 c9 i4 e7};{rcases Q with Q|Q;{exact jf17 Yse 11 hc q a6 D p n u b6 f a3 c0 Q L a2 d0 c9 i4 e7};{rcases M with M|M;{rcases A with A|A|A;{exact jf14 Yr0 15 hc r d4 d8 u j Q.2 A M a2 b9 d0 h2 c9 e7};{exact jf19 Yr6 4 hc q a6 b5 p x d8 n u j b0 N f z Q.1 A M a1 i4 e7};{rcases b1 with b1|b1;{rcases y with y|y;{rcases c8 with c8|c8;{exact jf13 YrX 13 hc b7 x u f a3 c0 Q.2 b1 y M d0 c8 e7};{rcases m4 with m4|m4;{exact jf13 YrX 14 hc r x d8 n f c0 Q.2 A b1 y M d0 m4};{rcases n8 with n8|n8;{exact jf13 YrX 15 hc r b7 x f a3 c0 Q.2 b1 y M c8 m4 n8};{exact jf13 YrX 16 hc b7 u f c0 Q.2 A b1 y M d0 m4 n8}}}};{exact jf17 Yse 12 hc b5 b7 n b0 N a3 Q.1 b1 y L M d0 h2 a1 c9 i4 e7}};{exact jf16 Ysd 18 hc q a6 b7 u j b6 c0 Q.2 h b1 M a2 d0 c9 i4 e7}}};{exact FQ.f2 YrP 4 M a2 i4}}}};{exact jf16 Ysd 19 hc D p K V x n u I j N f z h L d0 a1}}}}
       ·exact FQ.f7 Ysl 1 q a6 p V d4 a2 c9 g2
    ·rcases E with E|E
     ·rcases z with z|z|z
      ·exact jf16 Ysd 20 hc G D V O I j d3 a8 b6 d1 P f z L a2 d0
      ·rcases j7 with j7|j7
       ·exact jf17 Yse 13 hc G a6 D V I j d3 a8 N P f z E L d0 a1 j7
       ·rcases h with h|h|h
        ·exact jf18 Ysa 22 hc D V x n O u I j d3 b6 a9 f z E h a2 d0 j7
        ·exact jf15 Ysb 22 hc r a6 p x O u I j c6 f z E h d0
        ·rcases b3 with b3|b3
         ·rcases c7 with c7|c7
          ·rcases a3 with a3|a3
           ·exact jf18 Ysa 23 hc D V x n O u I j d3 b6 a9 f a3 z E a2 d0 j7
           ·rcases b9 with b9|b9
            ·exact jf17 Yse 14 hc a6 D p d8 I j d3 c6 a9 f z E h b9 c7 d0 j7
            ·rcases d7 with d7|d7
             ·exact jf17 Yse 15 hc a6 D V d8 I j c6 a9 f z E h b9 c7 d0 a1 d7
             ·rcases c1 with c1|c1
              ·exact jf18 Ysa 24 G a6 D b7 d4 O I j a8 b6 a9 z E a2 c1 c7 d0 a1 d7
              ·rcases c0 with c0|c0
               ·exact jf18 Ysa 25 hc D p x n O u I b6 a9 f a3 z c0 E a2 c1 d0 a1
               ·rcases y with y|y
                ·rcases d9 with d9|d9
                 {rcases b8 with b8|b8;{exact jf17 Yse 16 hc r a6 p K d8 I j a9 f z E h c1 d0 a1 b8 d9};{rcases a5 with a5|a5;{rcases g8 with g8|g8;{rcases f5 with f5|f5;{exact FQ.f8 Ysm 2 D p V N a5 c1 b8 d9 f5};{rcases w with w|w|w;{exact FQ.f10 Ysq 1 r D I a9 z w E d0 a1 g8};{rcases F with F|F;{exact FQ.f11 Ysr 0 q D u I a9 z F c1 d0 a1 d9 g8};{exact jf16 Ysd 21 r G a6 D b7 j a7 a9 d2 F w.1 E y b3 d0 a1 g8}};{rcases F with F|F;{exact FQ.f11 Ysr 1 r q D I a9 z F c1 d0 a1 d9 g8};{exact jf15 Ysb 23 hc D V n j a9 f F w.1 w.2 h b3 a1 d9 f5 g8}}}};{exact jf16 Ysd 22 hc r G p K n u a8 N f a3 c0 a5 c1 b8 d9 g8}};{exact jf17 Yse 17 hc r a6 D p K d8 I j a9 f z E h a5 c1 d0 d9}}}
                 {rcases S with S|S;{rcases c9 with c9|c9;{exact jf16 Ysd 23 hc a6 x O I j c6 b6 P f z E a2 b9 d0 c9 S};{rcases c8 with c8|c8;{exact jf14 Yr0 16 hc G p K x n u a8 f a3 c0 d0 c9 S c8};{rcases f5 with f5|f5;{exact jf15 Ysb 24 hc r a6 p V d8 I f z c0 E h d0 d9 c8 f5};{rcases g9 with g9|g9;{exact jf17 Yse 18 hc r D p K I j a9 f z E h d0 a1 g9 d9 c8 f5};{rcases w with w|w|w;{exact jf1 YrN 0 w g9};{rcases b1 with b1|b1;{exact jf15 Ysb 25 hc r D b7 d8 a9 f a3 c0 w.1 h b1 b3 a1 d9 c8};{exact jf16 Ysd 24 hc r D b7 V a9 f a3 c0 w.1 h b1 b3 a1 g9 d9 c8}};{rcases F with F|F;{exact jf17 Yse 19 hc r D p I j a9 f z F w.1 h b3 a1 g9 d9 c8 f5};{exact jf15 Ysb 26 hc r D n j a9 f F w.1 w.2 h b3 a1 d9 c8 f5}}}}}}};{exact jf17 Yse 20 hc a6 D p K x I j a9 P f z E h c1 d0 a1 S}}
                ·exact jf16 Ysd 25 hc r a6 p x n O I f a3 z c0 E y b9 d0
          ·exact jf19 Yr6 5 hc G D V d8 O I j d3 b6 d1 P f z E h L b3 a2 c7
         ·exact jf18 Ysa 26 hc r G a6 D p x u I j a8 b6 a9 d1 z E b3 a2 a1
      ·exact jf17 Yse 21 hc r G D p V n I j a8 b6 d1 P f z L a2 d0
     ·rcases h with h|h|h
      ·exact jf17 Yse 22 hc q D V x n O u j a7 d3 b6 a9 f E h a2 a1
      {rcases h4 with h4|h4;{exact FQ.f4 Yso 1 E h4};{rcases F with F|F;{exact jf17 Yse 23 hc q D d4 O u j d3 k5 b6 a9 f F E h h4 a2 a1};{rcases y with y|y;{exact jf16 Ysd 26 hc V n O u j d3 k5 b6 f F E h h4 y a2 d0};{exact jf16 Ysd 27 hc V n O u j d3 k5 b6 f F E h h4 y a2 d0}}}}
      ·rcases Q with Q|Q
       {rcases F with F|F;{exact jf17 Yse 24 hc G q a6 p c3 a0 O u j a8 b6 f F Q E h a2};{exact jf17 Yse 25 hc G q a6 p c3 a0 O u j a8 b6 f F Q E h a2}}
       ·rcases z with z|z|z
        ·exact jf19 Yr6 6 hc q D c3 a0 d5 O I j d3 b6 a9 f z Q.2 E h a2 d0 a1
        ·rcases c0 with c0|c0
         {rcases y with y|y;{exact jf18 Ysa 27 hc q D a0 n O d3 k5 b6 a9 f c0 Q.1 E h y a2 a1};{exact jf16 Ysd 28 hc q V a0 n O d3 k5 b6 f c0 Q.1 E h y a2 d0}}
         ·rcases g9 with g9|g9
          {rcases b9 with b9|b9;{exact FQ.f3 Ysw 0 q d3 b9 g9};{rcases y with y|y;{rcases b3 with b3|b3;{rcases g7 with g7|g7;{exact jf16 Ysd 29 hc r q V n O j c6 b6 f Q.1 E y a2 b9 g7};{rcases f7 with f7|f7;{rcases b1 with b1|b1;{exact FQ.f8 Ysm 3 r q b7 Q.2 E b1 f7};{exact jf14 Yr0 17 r q b7 O j b6 f c0 Q.2 E h b1 b3 a2 f7}};{exact jf14 Yr0 18 hc q V n j c6 f Q.1 E h b3 b9 f7 g9 g7}}};{exact jf15 Ysb 27 hc G q n u j a7 a8 P d2 f Q.1 y b3 b9 g9}};{exact jf16 Ysd 30 hc r q V n O j c6 b6 f Q.1 E h y a2 b9 d0}}}
          ·rcases w with w|w|w
           ·exact jf1 YrN 0 w g9
           {rcases b1 with b1|b1;{exact FQ.f8 Ysm 4 b7 Q.2 w.1 E b1 g9};{exact jf19 Yr6 7 hc D b7 x O u I b6 a9 f z c0 Q.2 w.1 E h b1 a2 a1 g9}}
           ·rcases f6 with f6|f6
            {rcases y with y|y;{rcases k7 with k7|k7;{rcases g2 with g2|g2;{rcases S with S|S;{rcases b3 with b3|b3;{rcases b9 with b9|b9;{exact FQ.f2 YrP 5 d3 b9 S};{exact jf18 Ysa 28 hc r D n O j b6 a9 f Q.1 w.1 w.2 E h b3 b9 g9 g2 k7}};{exact jf14 Yr0 19 hc G d4 n u j d3 a8 P f Q.1 w.2 y b3 S}};{rcases i8 with i8|i8;{exact jf15 Ysb 28 hc D p c3 V d4 n j a9 f Q.1 y S i8 k7};{rcases e0 with e0|e0;{exact jf1 YrN 1 w.1 e0};{exact jf16 Ysd 31 hc a6 D c3 d4 u j a9 f c0 Q.1 w.2 h e0 S i8 k7}}}};{rcases M with M|M;{exact jf1 YrN 1 w.1 M};{exact jf17 Yse 26 hc D p c3 d4 n d3 b0 a9 f Q.1 h y M a2 g2 k7}}};{rcases M with M|M;{exact jf1 YrN 1 w.1 M};{rcases f2 with f2|f2;{rcases g2 with g2|g2;{exact jf14 Yr0 20 G q a6 b5 V a0 O j a8 b6 N g2 f6 f2 k7};{exact jf16 YrT 0 hc p c3 a0 n d3 b0 f Q.1 E h y M g9 g2 f6}};{rcases g7 with g7|g7;{exact jf14 Yr0 21 hc r n j d3 c6 f Q.1 E y g9 g7 f2};{rcases c5 with c5|c5;{rcases S with S|S;{rcases i8 with i8|i8;{exact jf14 Yr0 22 hc p V n j c6 f Q.1 E y S g9 i8 g7};{exact jf13 YrX 17 hc G p a8 d1 P h y M S c5 i8}};{rcases b3 with b3|b3;{exact jf15 Ysb 29 hc D p x d8 n j a9 f Q.1 w.1 h b3 a1 S f2};{rcases b1 with b1|b1;{exact jf16 YrT 1 hc q a6 b5 p d8 n u j N P f c0 Q.1 b1 b3 k7};{exact jf16 YrT 2 hc q a6 b5 p V n u j N P f Q.1 b1 y b3 k7}}}};{exact jf17 Yse 27 hc G x n I j a8 d1 P f z Q.1 w.1 w.2 M g9 c5}}}}}};{exact jf17 Yse 28 hc D V a0 n O j d3 a9 f Q.1 E h y d0 a1 g9 f6}}
            ·exact jf19 Yr6 8 hc q D a0 n O I b6 a9 f z c0 Q.1 w.1 w.2 h a2 a1 g9 f6
        ·exact jf17 Yse 29 hc q V a0 n O I j d3 b6 f z Q.2 E h a2 d0
  ·rcases B with B|B
   ·rcases a1 with a1|a1
    ·rcases b9 with b9|b9
     ·exact FQ.f11 Ysr 2 q a6 b5 p V n a4 N B L b9 a1
     ·rcases U with U|U
      {rcases c with c|c|c;{rcases k2 with k2|k2;{rcases c1 with c1|c1;{rcases b8 with b8|b8;{rcases h with h|h|h;{exact jf16 YrT 3 hc q p n a4 j N f B h L c1 b9 a1 b8 k2 c};{rcases f5 with f5|f5;{exact jf18 Ysa 29 hc q p n O a4 b0 N f B h L a2 c1 a1 b8 k2 c f5};{exact jf17 Yse 30 hc q p n O a4 j N f B h L c1 a1 b8 k2 c f5}};{exact jf16 YrT 4 hc q a6 p K x d5 a4 j f B h L b9 b8 k2 c}};{rcases A with A|A|A;{exact jf16 YrT 5 hc r q p V e2 n a4 j N f B A c1 a1 b8 c};{rcases b4 with b4|b4;{exact jf17 Yse 31 hc D p e2 n O j b0 N f B A b4 a2 c1 a1 b8 c};{exact jf18 Ysa 30 hc q D p K d5 a4 j b0 f B A b4 L a2 c1 U k2 c}};{exact jf15 Ysb 30 hc r q D V e2 n d5 a4 j f B A L c1 c}}};{exact FQ.f2 YrP 1 x c1 U}};{rcases h with h|h|h;{exact jf16 YrT 6 hc q b5 p x n a4 j N f B h U b9 a1 k2 c};{exact jf15 Ysb 31 hc q p x n O a4 j f B h U b9 k2 c};{exact jf15 YrR 0 hc q p K x n a4 j f B h U b9 k2 c}}};{exact FQ.f10 Ysq 2 q a6 D n I N B L U a1 c};{rcases A with A|A|A;{exact jf16 YrT 7 hc q b5 p x n u a4 j N B A L U b9 a1 c};{rcases f5 with f5|f5;{exact jf18 Ysa 31 hc q b5 p x e2 n u a4 i6 b0 N P B A a2 a1 c f5};{exact jf17 YrO 0 hc q b5 p x n O u a4 j N B A L a1 c f5}};{exact jf16 YrT 8 hc q b5 x n u a4 j a7 i6 N B A b9 a1 c}}}
      ·rcases c1 with c1|c1
       ·exact FQ.f2 YrP 6 d4 c1 U
       ·rcases b4 with b4|b4
        ·rcases y with y|y
         {rcases M with M|M;{rcases A with A|A|A;{exact jf17 YrO 1 hc r q b5 p x n a4 j N f B A y M U b9 a1};{rcases c with c|c|c;{exact jf18 YrU 0 hc r q b5 p x n O a4 j b0 N f B A a2 U a1 c};{exact jf17 YrO 2 hc r b5 p x n O I j b0 N f B A a2 U a1 c};{exact jf18 YrU 1 hc r q b5 p x n O u a4 j b0 N B A a2 U a1 c}};{rcases c with c|c|c;{exact jf14 Yr0 23 hc r q x n a4 j f B A U b9 c};{exact jf15 YrR 1 hc p V x n u I j N f B A L U a1 c};{exact jf17 YrO 3 hc q b5 x d8 n u a4 j N B A y M U a1 c}}};{rcases c with c|c|c;{rcases a3 with a3|a3;{exact jf15 YrR 2 hc r G b5 x j N d1 f a3 b4 M U a1 c};{exact jf16 YrT 9 hc r G q x n a4 d1 f a3 B M U c}};{rcases h with h|h|h;{exact jf17 YrO 4 hc p x n u I j b0 N f B h L M a2 U a1 c};{exact jf17 YrO 5 hc p x n O u I j b0 N f B h L a2 U a1 c};{exact jf18 YrU 2 hc p K x n u I j b0 N f B h L M a2 U a1 c}};{rcases a3 with a3|a3;{exact jf15 YrR 3 hc r b5 p x u j b0 N a3 b4 M a2 U a1 c};{exact jf16 YrT 10 hc r G q x n a4 I d1 a3 B M U c}}}}
         {rcases F with F|F;{rcases h with h|h|h;{exact jf15 YrR 4 hc r b5 p x u I j N f B F h U b9 a1};{rcases c with c|c|c;{exact jf16 YrT 11 hc r q p x n O a4 j b0 f B F h a2 U c};{exact jf17 YrO 5 hc p x n O u I j b0 N f B h L a2 U a1 c};{exact jf18 YrU 3 hc r q b5 p x O u a4 j b0 N B F h a2 U a1 c}};{rcases c with c|c|c;{exact jf17 YrO 6 hc r q p K x n a4 j b0 f B F h y a2 U c};{exact jf18 YrU 4 hc p x n O u I j b0 N f B h y L a2 U a1 c};{exact jf19 Yr6 9 hc r q b5 p K x u a4 j b0 N B F h y a2 c1 a1 c}}};{exact jf18 YrU 5 hc r G b5 K n c6 a8 b0 N P f F y b4 a2 U b9 a1}}
        {rcases c with c|c|c;{rcases h with h|h|h;{exact jf16 YrT 12 hc r q b5 p x n a4 j N f B h U b9 a1 c};{exact jf16 YrT 13 hc r q p K x n a4 j f B h b4 U b9 c};{exact jf15 YrR 5 hc r q p K x n a4 j f B h U b9 c}};{rcases h with h|h|h;{exact jf15 YrR 6 hc p x n u I j N f B h L U b9 a1 c};{exact jf16 YrT 14 hc p x n O u I j N f B h L U b9 a1 c};{exact jf16 YrT 15 hc p K x n u I j N f B h L U b9 a1 c}};{rcases h with h|h|h;{exact jf16 YrT 16 hc r q b5 p x n u a4 j c6 N B h U a1 c};{exact jf19 Yr6 10 hc r q b5 p K x n u a4 j b0 N B h b4 a2 U a1 c};{exact jf18 YrU 6 hc r G q b5 p K x n u a4 j a8 N B h U a1 c}}}
    ·rcases E with E|E
     ·rcases b4 with b4|b4
      ·rcases M with M|M
       ·rcases c with c|c|c
        {rcases g0 with g0|g0;{exact FQ.f5 Ysx 0 D c3 e3 a9 a1 g0};{rcases b9 with b9|b9;{exact FQ.f4 Yso 3 p e2 d8 M b9};{rcases d7 with d7|d7;{exact jf14 Yr0 24 hc G V d8 d5 j a7 c6 d2 f M b9 g0 c d7};{rcases w with w|w|w;{rcases j8 with j8|j8;{rcases e1 with e1|e1;{exact FQ.f10 Ysq 3 q D n a4 a9 B w b9 a1 e1 j8};{rcases b2 with b2|b2;{rcases f3 with f3|f3;{exact jf14 Yr0 25 hc G q d5 d1 P f w b4 f3 g0 e1 c d7 j8};{exact jf14 Yr0 26 hc G q p d5 P d2 f w b2 f3 g0 e1 c j8}};{exact jf14 Yr0 27 hc G q p K d5 P d2 f w b2 g0 e1 c j8}}};{rcases A with A|A|A;{rcases c2 with c2|c2;{rcases z with z|z|z;{exact jf15 YrR 7 hc r q D p x a4 j a9 f z A c2 a1 c j8};{exact jf14 Yr0 28 hc r q p x n a4 j a7 f z A c2 c j8};{exact jf16 YrT 17 hc r q D n a4 j c6 a9 f z B A c2 a1 c j8}};{exact FQ.f10 Ysq 4 hc r p c3 a0 e2 n j A c2 j8}};{rcases c2 with c2|c2;{exact jf17 YrO 7 hc r D p x n O j b0 a9 f B A b4 a2 c2 a1 c};{exact jf15 YrR 8 hc r G p a0 e2 n d5 d1 f B A b4 c2 c j8}};{exact jf16 YrT 18 hc r q D b7 x n d5 a4 j c6 a9 f B A a1 c}}};{rcases A with A|A|A;{rcases c2 with c2|c2;{exact jf16 YrT 19 hc r q D x n a4 j c6 a9 f B w.2 A c2 a1 c};{exact FQ.f9 Ysp 1 hc r c3 a0 j w.2 A c2 g0 d7}};{rcases c2 with c2|c2;{exact jf17 YrO 8 hc r D x n O j b0 a9 f B w.2 A b4 a2 c2 a1 c};{exact FQ.f12 Ysi 4 hc r c3 a0 n O j B w.2 A c2 g0 d7}};{exact jf16 YrT 18 hc r q D b7 x n d5 a4 j c6 a9 f B A a1 c}};{exact jf1 YrN 1 w.1 M}}}}}
        {rcases A with A|A|A;{exact jf14 Yr0 29 hc r D p c3 a0 n I j P f B A L c};{exact jf16 YrT 20 hc r G D p a0 n O I j d1 P f B A L c};{exact jf15 YrR 9 hc r D p a0 d8 n I j P f B A L M c}}
        ·rcases w with w|w|w
         {rcases e4 with e4|e4;{rcases b9 with b9|b9;{exact FQ.f4 Yso 3 p e2 d8 M b9};{rcases b2 with b2|b2;{rcases a3 with a3|a3;{exact jf16 YrT 21 hc r q p K a0 e2 n u a4 a7 P a3 B b2 e4 c};{exact jf16 YrT 22 hc r q p K x n d5 u a4 a7 a3 B b2 e4 b9 c}};{rcases d7 with d7|d7;{exact jf14 Yr0 30 hc G q V a0 d5 u j i6 d2 w E b9 c d7};{rcases y with y|y;{rcases h9 with h9|h9;{exact jf16 YrT 23 hc r G q p K x e2 n a4 d2 B b2 h9 c};{rcases c8 with c8|c8;{rcases n9 with n9|n9;{exact jf17 YrO 9 hc G q K e2 n u a8 b6 P w b2 e4 b9 h9 c d7 n9};{rcases m6 with m6|m6;{exact jf16 YrT 24 hc q p K e2 u a7 b6 P w b2 b9 h9 c8 c m6};{rcases f5 with f5|f5;{exact jf16 YrT 25 hc r p n a7 b0 P w E y M h9 c8 c f5 m6};{rcases A with A|A|A;{exact jf13 YrX 18 hc r p K a0 e2 n u a7 A b2 h9 c f5};{exact jf16 YrT 26 hc r p K x n d5 u j b0 B A y e4 h9 c n9};{exact jf15 YrR 10 hc r a0 n u j a7 b0 P A y M h9 c m6}}}}};{exact jf17 YrO 10 hc r G D p K d4 n I a7 a9 d2 B b2 a1 c8 c}}};{exact jf17 YrO 11 hc r G q p K x e2 n a4 d2 B y b2 e4 c}}}}};{rcases A with A|A|A;{exact jf16 YrT 27 hc G q a0 e2 n u j d1 w A b4 M e4 c};{rcases c2 with c2|c2;{exact jf15 YrR 11 hc q p x n O u j a7 P B w A b4 c2 c};{exact jf16 YrT 28 hc r G p a0 e2 n u d1 P B A b4 M e4 c2 c}};{exact jf16 YrT 29 hc G q a0 n u j a7 d1 P w A b4 M e4 c}}}
         {rcases A with A|A|A;{rcases c2 with c2|c2;{exact jf14 Yr0 31 hc r q a0 n u a4 j a7 c6 B w.2 A c2 c};{exact FQ.f10 Ysq 5 hc r G a0 j e3 d2 w.2 A c2}};{exact jf14 YrQ 0 hc a0 n O u j a7 e3 P B w.2 A b4 c};{rcases c2 with c2|c2;{exact FQ.f12 Ysi 5 hc x e2 n u j a7 c6 P w.2 A c2 c};{exact FQ.f12 Ysi 6 hc r G a0 e2 n u j d2 w.2 A c2}}}
         ·exact jf1 YrN 1 w.1 M
       {rcases c with c|c|c;{rcases A with A|A|A;{exact jf13 YrX 19 hc r G a0 j e3 d1 f A b4 M c};{rcases c2 with c2|c2;{exact jf17 YrO 7 hc r D p x n O j b0 a9 f B A b4 a2 c2 a1 c};{exact jf15 YrR 12 hc r G p a0 e2 n d1 P f B A b4 M c2 c}};{exact FQ.f7 Ysl 2 b7 j A b4 M c}};{rcases A with A|A|A;{exact jf16 YrT 30 hc r D p c3 a0 n I j b0 f B A L M a2 c};{exact jf16 YrT 20 hc r G D p a0 n O I j d1 P f B A L c};{exact jf16 YrT 31 hc r G D p a0 n I j d1 P f B A L M c}};{rcases c4 with c4|c4;{exact jf14 YrQ 1 hc G p c3 a0 u j e3 b0 d1 b4 M a2 c4 c};{rcases A with A|A|A;{exact jf1 YrN 0 A c4};{exact jf17 YrO 12 hc D p x n O u j a7 b0 a9 B A b4 a2 a1 c4 c};{exact jf17 YrO 13 hc D x n u I j a7 b0 a9 P B A M a2 a1 c4 c}}}}
      ·rcases c with c|c|c
       {rcases b2 with b2|b2;{rcases c2 with c2|c2;{rcases h with h|h|h;{rcases U with U|U;{exact jf18 YrU 7 hc q D p K x n a4 c6 a9 f B h b4 b2 U c2 a1 c};{exact jf16 Yr4 0 hc r q p x n a4 a7 b0 f B h b2 a2 U c}};{exact jf18 YrU 8 hc r q D p K x n d5 a4 c6 a9 f B h b4 b2 a1 c};{exact jf17 YrO 14 hc r q D p K x n d5 a4 j c6 a9 f B h a1 c}};{exact jf17 YrO 15 hc r G q p K x a0 e2 n a4 d2 B b4 b2 c2 c}};{rcases c2 with c2|c2;{rcases h with h|h|h;{rcases U with U|U;{exact jf17 YrO 16 hc q D p K x n a4 c6 a9 f B h b2 U c2 a1 c};{exact jf15 YrR 13 hc r q p K x n a4 a7 c6 f B h b2 U c}};{exact jf18 YrU 9 hc r q D p K x n d5 a4 c6 a9 f B h b4 b2 a1 c};{exact jf17 YrO 17 hc r q D p K x n d5 a4 c6 a9 f B h b2 a1 c}};{exact jf16 Yr4 1 hc r G q p K x a0 e2 n a4 d2 B b2 c2 c}}}
       {rcases h with h|h|h;{exact jf14 YrQ 2 hc r D p c3 a0 n I j d3 f B h L c};{exact jf17 YrO 18 hc D p x n d5 O u I j b0 a9 f B h a2 a1 c};{rcases w with w|w|w;{exact jf16 Yr4 2 hc r D p K x n I j P f B w E h L c};{exact jf15 YrR 14 hc r D K a0 d8 n I j P f B w.2 h L c};{exact jf15 YrR 15 hc r D p a0 n I j c6 f B w.1 h L c}}}
       {rcases h6 with h6|h6;{exact jf14 YrQ 3 hc G p c3 d4 d5 u j e3 b6 d1 P a2 h6 c};{rcases c4 with c4|c4;{rcases f3 with f3|f3;{exact jf16 Yr4 3 hc G p K c3 a0 n u a7 b0 d1 b4 f3 h6 c4 c};{rcases M with M|M;{rcases h5 with h5|h5;{rcases e4 with e4|e4;{rcases e7 with e7|e7;{rcases w with w|w|w;{rcases c5 with c5|c5;{rcases y with y|y;{rcases U with U|U;{rcases e1 with e1|e1;{exact jf14 YrQ 4 hc q p x n u a4 j c6 B w U c4 e1 c};{rcases f2 with f2|f2;{rcases f0 with f0|f0;{exact FQ.f9 Ysp 2 b6 y h5 e1 c e7 f2 f0};{exact FQ.f10 Ysq 6 p c3 b0 y M h5 e1 c5 c f0}};{exact FQ.f11 Ysr 3 hc r p u j e3 P c4 e1 c5 c f2}}};{exact jf14 YrQ 5 hc r p n I j a7 c6 B y M U c4 c5 c}};{exact jf17 YrO 19 hc r q p e2 n a4 i6 b0 P B y M e4 h6 c4 c5 c}};{rcases e1 with e1|e1;{exact jf14 YrQ 6 hc r q p x n u a4 j a7 B c4 e1 c5 c};{exact FQ.f12 Ysi 7 hc r p c3 a0 e2 n u j c4 e1 c5 c}}};{rcases e1 with e1|e1;{exact jf14 YrQ 7 hc r q x a0 n u a4 j c6 B w.2 c4 e1 c};{exact FQ.f11 Ysr 4 hc r c3 a0 u e3 w.2 c4 e1 c e7}};{exact jf1 YrN 1 w.1 M}};{exact jf14 YrQ 8 hc G a0 d8 u j a7 e3 i6 a8 P M c4 c e7}};{exact FQ.f2 YrP 7 M e4 f3}};{exact FQ.f9 Ysp 3 hc r p c3 a0 j e3 P h5 c4}};{exact jf1 YrN 0 M f3}}};{rcases A with A|A|A;{exact jf1 YrN 0 A c4};{exact jf18 YrU 10 hc D p K x n O u j a7 b0 a9 B A b4 a2 a1 c4 c};{exact jf15 YrR 16 hc D p x n u I j a7 a9 P B A a1 c4 c}}}}
     {rcases e0 with e0|e0;{rcases b1 with b1|b1;{exact jf16 Yr4 4 hc r G q b7 c3 d8 n I j P d2 f B E b1 e0};{rcases h with h|h|h;{exact jf15 YrR 17 hc r q b7 c3 a0 d8 n I j f B E h b1 e0};{exact jf16 Yr4 5 hc r q b7 c3 a0 d8 n O I j f B E h b1 e0};{exact jf15 YrR 18 hc r q b7 c3 a0 d8 n I j f B E h b1 e0}}};{rcases F with F|F;{rcases h with h|h|h;{exact jf14 YrQ 9 hc r q p c3 a0 n I j d3 f B F E h};{exact jf16 Yr4 6 hc q p c3 a0 n d5 O I j b0 f B F E h a2};{exact jf15 YrR 19 hc r q p K c3 a0 n I j f B F E h e0}};{rcases c with c|c|c;{exact jf15 YrR 20 hc G q K c3 V n j c6 a8 d2 f F E e0 c};{exact jf16 Yr4 7 hc G q p K c3 d4 n I j a8 P f B F E c};{exact jf16 Yr4 8 hc r G q c3 V a0 n I j c6 a8 B F E e0 c}}}}
   ·rcases a1 with a1|a1
    ·rcases b4 with b4|b4
     ·rcases Q with Q|Q
      ·rcases M with M|M
       ·rcases y with y|y
        {rcases c with c|c|c;{rcases A with A|A|A;{exact jf17 YrO 20 hc r q b5 p x n a4 j N f B Q A L M a1 c};{exact jf18 YrU 11 hc r q b5 p x n O j a7 b0 N f B A b4 a2 a1 c};{exact jf17 YrO 21 hc r q b5 x n d5 a4 j a7 N f B Q A M a1 c}};{rcases A with A|A|A;{exact FQ.f10 Ysq 7 j N A y L M a1 c};{rcases F with F|F;{exact jf19 Yr6 11 hc q a6 b5 p x n O j b0 N f B F A y M a2 a1 c};{exact jf19 Yr6 12 hc q a6 b5 p K x n j b0 N f B F A y L a2 a1 c}};{rcases g8 with g8|g8;{rcases k1 with k1|k1;{exact jf15 YrR 21 a6 b5 D I j N B Q A y L M a1 c k1};{rcases F with F|F;{rcases c1 with c1|c1;{exact jf16 Yr4 9 hc q a6 b5 u I j N f B F A c1 a1 c k1};{exact jf15 YrR 22 hc q x u I j f B F Q A y M c1 c g8}};{rcases c1 with c1|c1;{exact jf17 YrO 22 hc q a6 b5 u I j N f B F Q A c1 a1 c k1};{exact jf15 YrR 23 hc q x u I j f B F Q A y M c1 c g8}}}};{exact jf17 YrO 23 hc q b5 x u I j N f B Q A y L M a1 c g8}}};{rcases h with h|h|h;{exact jf17 YrO 24 hc q b5 p x n u a4 j c6 N B h y L M a1 c};{exact jf18 YrU 12 hc r q b5 p x n O u a4 j a7 b0 N B h a2 a1 c};{exact jf17 YrO 25 hc q b5 p K x n u a4 I j a7 N P B h a1 c}}}
        {rcases c with c|c|c;{rcases A with A|A|A;{exact jf17 YrO 20 hc r q b5 p x n a4 j N f B Q A L M a1 c};{exact jf18 YrU 11 hc r q b5 p x n O j a7 b0 N f B A b4 a2 a1 c};{exact jf17 YrO 21 hc r q b5 x n d5 a4 j a7 N f B Q A M a1 c}};{exact FQ.f4 Yso 4 O y M c};{rcases h with h|h|h;{exact jf19 Yr6 13 hc q b5 p x n u a4 j b0 N B h y b4 L M a2 a1 c};{exact jf18 YrU 12 hc r q b5 p x n O u a4 j a7 b0 N B h a2 a1 c};{exact jf19 Yr6 14 hc q b5 p K x n O u a4 j a7 b0 N B h y a2 a1 c}}}
       {rcases A with A|A|A;{exact FQ.f9 Ysp 4 j N A b4 L M a1};{rcases c with c|c|c;{exact jf18 YrU 11 hc r q b5 p x n O j a7 b0 N f B A b4 a2 a1 c};{rcases m7 with m7|m7;{exact FQ.f6 Ysk 1 q a6 O B A m7};{rcases F with F|F;{exact jf18 YrU 13 hc q b5 p x n u I j b0 N f B F M a2 a1 c m7};{exact jf19 Yr6 15 hc q b5 p K x n u I b0 N f B F Q M a2 a1 c m7}}};{exact jf18 YrU 14 hc q b5 p x n O u a4 I j a7 b0 N B A a2 a1 c}};{rcases c with c|c|c;{exact FQ.f7 Ysl 2 b7 j A b4 M c};{rcases c1 with c1|c1;{exact jf18 YrU 15 hc q a6 b5 p d4 n I j b0 N f B A M a2 c1 a1 c};{rcases F with F|F;{exact jf18 YrU 16 hc q b5 p x u I j b0 N f B F A M a2 c1 a1 c};{exact jf17 YrO 26 hc b5 p K x u b0 N f F Q A b4 M a2 c1 a1 c}}};{exact jf18 YrU 17 hc q b5 p x n u a4 I j a7 b0 N B A M a2 a1 c}}}
      {rcases c with c|c|c;{rcases h with h|h|h;{exact jf17 YrO 27 hc r q b5 p K n a4 j c6 N f B Q.1 h L a1 c};{exact jf19 Yr6 16 hc r q b5 p K n a4 c6 b0 N f B Q.1 h b4 L a2 a1 c};{exact jf17 YrO 28 hc r q b5 p K V n a4 j c6 N f B Q.1 h a1 c}};{rcases h with h|h|h;{exact jf14 YrQ 10 hc q a6 b5 p V x u j N f h L a1 c};{exact jf18 YrU 18 hc q a6 b5 p K x n u b0 N f Q.1 h b4 L a2 a1 c};{rcases f1 with f1|f1;{rcases y with y|y;{rcases A with A|A|A;{exact jf15 YrR 24 hc D p V x n u j N f Q.1 A y L a1 c};{exact jf19 Yr6 12 hc q a6 b5 p K x n j b0 N f B Q.1 A y L a2 a1 c};{rcases M with M|M;{rcases g3 with g3|g3;{exact FQ.f9 Ysp 5 q a6 x u N L a1 g3 c};{rcases c0 with c0|c0;{exact jf15 YrR 25 hc D p n u N f c0 Q.1 A y L a1 g3 c};{rcases S with S|S;{rcases e9 with e9|e9;{exact jf13 YrX 20 hc d4 u j f c0 Q.2 A y M S c e9};{rcases b1 with b1|b1;{exact jf15 YrR 26 hc r q b7 x I f B c0 Q.2 h b1 M c e9};{exact jf17 YrO 29 hc r q b5 b7 x I N f B c0 Q.2 h b1 M a1 e9 f1}}};{rcases i5 with i5|i5;{exact jf17 YrO 30 G q a6 b5 d4 d8 I j a8 N B Q.2 A y M a1 i5 c};{exact jf13 YrX 21 hc b7 K x n u f c0 Q.1 A S i5 c}}}}};{exact jf18 YrU 19 hc q a6 b5 p K x n b0 N f Q.1 A y L M a2 a1 c}}};{exact jf18 YrU 20 hc q a6 b5 p x n O b0 N f Q.1 h y b4 L a2 a1 c}};{exact jf17 YrO 31 hc r q b5 p K x u I j N f B Q.2 h L a1 f1}}};{exact jf18 YrU 21 hc G q a6 b5 p K d8 n u a4 j a8 N P B Q.1 a1 c}}
     ·rcases Q with Q|Q
      ·rcases c with c|c|c
       {rcases h with h|h|h;{exact jf16 Yr4 10 hc r q b5 p x n a4 j c6 N f B h L a1 c};{exact jf18 YrU 22 hc r q b5 p K x n a4 j a7 N f B Q h b4 a1 c};{exact jf17 Ysf 0 hc r q b5 p K x n a4 j a7 N f B Q h a1 c}}
       {rcases h with h|h|h;{exact jf14 YrQ 10 hc q a6 b5 p V x u j N f h L a1 c};{exact jf17 Ysf 1 hc q a6 b5 p x n O u j a7 b0 N f h a2 a1 c};{rcases A with A|A|A;{exact jf14 YrQ 10 hc q a6 b5 p V x u j N f A L a1 c};{rcases a3 with a3|a3;{exact jf13 YrX 22 hc b5 D p V x u j N f a3 L a1 c};{rcases g3 with g3|g3;{exact FQ.f9 Ysp 5 q a6 x u N L a1 g3 c};{rcases F with F|F;{exact jf18 YrU 23 hc q b5 p n O u I j b0 N f B F A a2 a1 g3 c};{exact jf19 Yr6 17 hc q b5 p K n u I b0 N f a3 B F A L a2 a1 g3 c}}}};{rcases S with S|S;{rcases F with F|F;{exact jf17 Ysf 2 hc q b5 p x u I j N f B F Q h A a1 S c};{exact jf17 Ysf 3 hc q b5 p x u I j N f B F Q h A a1 S c}};{rcases a3 with a3|a3;{exact jf14 YrQ 10 hc q a6 b5 p V x u j N f a3 L a1 c};{rcases g3 with g3|g3;{exact FQ.f9 Ysp 5 q a6 x u N L a1 g3 c};{rcases c5 with c5|c5;{exact jf17 Ysf 4 hc q a6 b5 p u I j a7 N f B Q h a1 c5 g3 c};{rcases l9 with l9|l9;{rcases w with w|w|w;{exact FQ.f2 YrP 3 q w S};{rcases k1 with k1|k1;{exact jf17 Ysf 5 hc a6 b5 d4 I N f a3 B Q w.1 w.2 L l9 a1 g3 c k1};{rcases F with F|F;{exact jf17 Ysf 6 hc q b5 K d4 n I j N f B F w.2 h a1 S g3 k1};{exact jf16 Yr4 11 hc q b5 b7 K n u j N f F Q h a1 S g3 k1}}};{rcases F with F|F;{exact jf17 Ysf 7 hc q b5 p n u I j N f B F w.1 h a1 c5 g3 c};{exact jf17 Ysf 8 hc q b5 n I N f a3 B F w.1 w.2 h l9 a1 S c5 g3}}};{exact jf17 Ysf 9 hc q a6 b5 x u I j a7 N f B Q h l9 a1 c5 c}}}}}}}}
       {rcases h with h|h|h;{exact jf16 Yr4 12 hc q b5 p x a0 n u a4 j c6 N B h L a1 c};{exact jf19 Yr6 18 hc q b5 p K x n O u a4 j a7 b0 N B h b4 a2 a1 c};{exact jf17 YrO 25 hc q b5 p K x n u a4 I j a7 N P B h a1 c}}
      {rcases c with c|c|c;{rcases h with h|h|h;{exact jf16 Yr4 10 hc r q b5 p x n a4 j c6 N f B h L a1 c};{exact jf19 Yr6 19 hc r q b5 p K n d5 a4 c6 b0 N f B Q.1 h b4 a2 a1 c};{exact jf17 YrO 28 hc r q b5 p K V n a4 j c6 N f B Q.1 h a1 c}};{rcases h with h|h|h;{exact jf14 YrQ 10 hc q a6 b5 p V x u j N f h L a1 c};{exact jf18 YrU 24 hc q a6 b5 p K x n O u a7 b0 N f Q.1 h a2 a1 c};{rcases f1 with f1|f1;{rcases y with y|y;{rcases A with A|A|A;{exact jf15 YrR 24 hc D p V x n u j N f Q.1 A y L a1 c};{exact jf19 Yr6 12 hc q a6 b5 p K x n j b0 N f B Q.1 A y L a2 a1 c};{rcases M with M|M;{rcases g3 with g3|g3;{exact FQ.f9 Ysp 5 q a6 x u N L a1 g3 c};{rcases c0 with c0|c0;{exact jf15 YrR 25 hc D p n u N f c0 Q.1 A y L a1 g3 c};{rcases S with S|S;{rcases e9 with e9|e9;{exact jf13 YrX 20 hc d4 u j f c0 Q.2 A y M S c e9};{rcases b1 with b1|b1;{exact jf15 YrR 26 hc r q b7 x I f B c0 Q.2 h b1 M c e9};{exact jf17 YrO 29 hc r q b5 b7 x I N f B c0 Q.2 h b1 M a1 e9 f1}}};{rcases i5 with i5|i5;{exact jf17 YrO 30 G q a6 b5 d4 d8 I j a8 N B Q.2 A y M a1 i5 c};{exact jf13 YrX 23 hc b7 K x n u f c0 Q.1 h S i5 c}}}}};{exact jf18 YrU 19 hc q a6 b5 p K x n b0 N f Q.1 A y L M a2 a1 c}}};{exact jf18 YrU 25 hc q a6 p V x n O u b0 N f Q.1 h y L a2 a1 c}};{exact jf17 YrO 31 hc r q b5 p K x u I j N f B Q.2 h L a1 f1}}};{exact jf18 YrU 26 hc G q b5 p K n u a4 I j a7 a8 N P B Q.1 a1 c}}
    ·rcases E with E|E
     ·rcases b4 with b4|b4
      ·rcases M with M|M
       ·rcases c with c|c|c
        {rcases e1 with e1|e1;{rcases A with A|A|A;{exact jf14 YrQ 11 hc r q p x n a4 j a7 c6 f B A e1 c};{exact jf15 YrR 27 hc r q p x n O j a7 P f B A b4 e1 c};{exact jf14 YrQ 12 hc r q p x n d5 a4 j a7 c6 f B A c}};{rcases h with h|h|h;{rcases b2 with b2|b2;{rcases f3 with f3|f3;{exact jf14 YrQ 13 hc r G a0 e2 n d1 f h b4 f3 e1 c};{exact jf14 YrQ 14 hc r G p a0 e2 n d2 f b2 f3 e1 c}};{exact jf14 YrQ 15 hc r G p K a0 e2 n d2 f b2 e1 c}};{exact jf14 YrQ 16 hc r G a0 e2 n d5 d1 f h b4 e1 c};{exact FQ.f4 Yso 5 K d5 h e1 c}}}
        ·rcases y with y|y
         ·rcases l2 with l2|l2
          ·rcases w with w|w|w
           {rcases h with h|h|h;{exact jf13 YrX 24 hc r D p c3 a0 j f h y L M c l2};{exact FQ.f7 Ysl 3 O j h y M c};{rcases b8 with b8|b8;{exact jf17 Ysf 10 hc r p K x I j a9 f B w E h L a1 b8 c l2};{rcases Q with Q|Q;{rcases U with U|U;{exact FQ.f8 Ysm 5 q D d4 a0 u w L U c};{rcases c7 with c7|c7;{rcases o5 with o5|o5;{exact jf17 Ysf 11 hc r D p I j a9 f B Q w E h M c7 c l2 o5};{rcases a5 with a5|a5;{rcases F with F|F;{exact jf17 Ysf 12 hc q p K x u I j N f B F Q w h a5 b8 c};{exact jf17 Ysf 13 hc q p K x u I j N f B F Q w h a5 b8 c}};{exact jf17 Ysf 14 hc r D p K x I j a9 f B w E h a5 c7 c o5}}};{exact jf16 Yr4 13 hc r D p K x I j P f B w E h L U c7}}};{rcases U with U|U;{exact FQ.f8 Ysm 5 q D d4 a0 u w L U c};{rcases c7 with c7|c7;{rcases A with A|A|A;{exact FQ.f6 Ysk 2 j A y M c7 c};{rcases a5 with a5|a5;{exact jf19 Yr6 20 hc r q p K x n u b0 N f B Q.1 A y a2 a5 U b8 c};{exact jf19 Yr6 21 hc r D p K x I b0 a9 f B Q.1 w E A y a2 a5 c7 c}};{rcases d9 with d9|d9;{exact jf15 YrR 28 hc r u I j f B Q.2 w E A y M d9 c};{rcases a5 with a5|a5;{rcases c0 with c0|c0;{exact jf16 Yr4 14 hc q p x n u N f c0 Q.1 w A y a5 b8 c};{rcases c8 with c8|c8;{exact jf16 Yr4 15 hc q p x u j N f c0 Q.2 w A M a5 b8 c8 c};{exact jf17 Ysf 15 hc r D p I a9 f B c0 Q.2 w E A a1 d9 c8 c}}};{exact jf17 Ysf 16 hc r D x I j a9 f B Q.2 w E A y M a5 c7 c}}}};{exact jf16 Yr4 16 hc r D p K x I j f B Q.2 w E h L U c7}}}}}}
           ·rcases i1 with i1|i1
            ·rcases U with U|U
             ·exact FQ.f10 Ysq 8 a6 D u I a9 B E L U c i1
             ·rcases c7 with c7|c7
              ·rcases i2 with i2|i2
               {rcases d6 with d6|d6;{exact FQ.f9 Ysp 6 q O I f B c d6 i1 i2};{rcases b3 with b3|b3;{rcases m5 with m5|m5;{exact jf17 Ysf 17 hc r G b5 O b0 N P d2 f w.1 w.2 y a2 c7 c m5 i2};{rcases j9 with j9|j9;{rcases a3 with a3|a3;{exact jf14 YrQ 17 hc r a6 x j f a3 w.1 w.2 E y c m5 d6 j9};{exact jf17 Ysf 18 hc r a6 x b0 f a3 w.1 w.2 E y a2 c7 a1 c d6 j9 i2}};{rcases e6 with e6|e6;{rcases b8 with b8|b8;{exact jf14 YrQ 18 hc G b7 O j b6 a9 d1 P e6 b8 m5 j9 i1 i2};{rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact FQ.f7 Ysl 0 O j w.1 h y c};{exact jf16 Yr4 17 hc b7 K x n O u j b6 N h e6 b8 d6 j9 i1 i2}}};{rcases c1 with c1|c1;{exact FQ.f2 YrP 6 d4 c1 U};{rcases c9 with c9|c9;{rcases h0 with h0|h0;{exact jf14 YrQ 19 r a6 x b0 w.1 w.2 E y c7 a1 c9 c h0 i2};{rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact FQ.f7 Ysl 0 O j w.1 h y c};{exact jf13 YrX 25 b7 K x O j b6 h b3 c7 c9 c d6 h0}}};{rcases F with F|F;{rcases h with h|h|h;{exact jf16 Yr4 18 hc r j b0 f F w.1 w.2 h y e6 U a1 c9 c d6 i2};{exact jf13 YrX 26 hc r n O j b0 F w.2 h e6 c1 c9 d6};{exact jf16 Yr4 19 hc r K n u j b0 f F w.2 h e6 c1 a1 c9 d6 i2}};{exact jf17 Ysf 19 hc r G K n a8 b0 f F w.2 y e6 c1 U c7 a1 c9 i2}}}}}}};{rcases a3 with a3|a3;{exact jf17 Ysf 20 hc r G c3 a0 n u I b0 d1 a3 B w.2 E b3 a2 a1 i2};{exact jf16 Yr4 20 hc G x n O I d1 a3 B E b3 i1 i2}}}}
               ·rcases c1 with c1|c1
                ·exact FQ.f2 YrP 6 d4 c1 U
                ·rcases f6 with f6|f6
                 {rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact jf17 Ysf 21 hc r a6 I j c6 b0 f B w.1 w.2 E h y a2 c1 c f6};{rcases Q with Q|Q;{exact jf15 YrR 29 hc r I j c6 f B Q w.1 w.2 E h c1 c f6};{rcases b1 with b1|b1;{exact jf17 Ysf 22 hc r q D b7 x I j a9 f B Q.2 w.1 h b1 c f6 i1};{exact jf15 YrR 30 hc r q x I j f B Q.2 w.1 w.2 E h b1 c f6}}}}
                 ·rcases b3 with b3|b3
                  ·rcases d6 with d6|d6
                   {rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact jf18 YrU 27 hc r D a0 I j a9 f B w.1 w.2 E h y c7 c f6 d6 i2};{exact jf17 Ysf 23 hc q D K x I j a9 f B w.2 E h U c d6 l2 i1}}
                   ·rcases c9 with c9|c9
                    ·rcases j5 with j5|j5
                     ·exact jf14 YrQ 20 hc a6 b7 x j P w.1 E y b3 c7 c9 c d6 j5
                     ·rcases h1 with h1|h1
                      ·rcases n0 with n0|n0
                       ·exact FQ.f9 Ysp 7 x O b6 w.1 y h1 c7 c9 c n0
                       ·rcases c8 with c8|c8
                        ·rcases e4 with e4|e4
                         ·rcases g2 with g2|g2
                          {rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact FQ.f7 Ysl 4 j h y e4 c};{exact jf14 YrQ 21 a6 b7 K x I j b6 B E h e4 c9 g2}}
                          ·rcases l0 with l0|l0
                           ·exact jf15 YrR 31 a6 x a0 n b0 f w.1 w.2 E y g2 c8 c l0 d6
                           ·rcases l7 with l7|l7
                            ·rcases l3 with l3|l3
                             ·rcases o8 with o8|o8
                              ·rcases i3 with i3|i3
                               {rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact jf17 Ysf 24 hc r K c3 V a0 d5 I b0 B w.2 E h U c l0 l3 l7};{exact jf13 YrX 27 hc r a6 K a0 n u w.2 E h y c1 d6 i3}}
                               ·rcases f0 with f0|f0
                                ·exact FQ.f9 Ysp 8 x b6 y h1 c7 c9 c f0
                                ·rcases g4 with g4|g4
                                 ·rcases p4 with p4|p4
                                  {rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact jf17 Ysf 25 hc r K a0 d5 I b0 B w.2 E h U c l0 l3 f0 l7};{exact jf13 YrX 28 b7 K x j b6 h b3 c7 c9 c d6 o8 p4}}
                                  ·rcases l8 with l8|l8
                                   ·rcases i9 with i9|i9
                                    {rcases e5 with e5|e5;{rcases h3 with h3|h3;{exact jf17 Ysf 26 G a6 K x j b6 d2 w.2 E b3 c7 c9 e5 c8 c d6 l8 h3};{rcases n1 with n1|n1;{rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact jf17 Ysf 27 hc r a0 d5 I b0 B w.1 w.2 E h c1 U c l8 h3 i3 n1};{rcases p5 with p5|p5;{exact jf14 YrQ 22 b7 x j b6 h b3 c7 c9 c8 c d6 n1 p5};{rcases p6 with p6|p6;{rcases p7 with p7|p7;{rcases n5 with n5|n5;{exact jf14 YrQ 23 a6 K x I j b6 B w.2 E h c9 e5 n5};{exact jf16 Yr4 21 hc a6 b7 K x I j b0 B E h U c9 n5 d6 i3 p7}};{exact jf13 YrX 29 b7 K x j b6 h b3 c7 c9 c p6 p7}};{exact jf15 YrS 0 a6 x n b0 f w.1 w.2 E y U c9 c d6 p5 p6}}}};{exact jf14 YrQ 24 r a6 x b0 w.2 E y b3 c7 c9 c l8 n1}}};{rcases k4 with k4|k4;{exact jf13 YrX 30 x a0 b0 w.1 w.2 y b3 c7 c8 c d6 k4 i9};{rcases h3 with h3|h3;{exact jf17 Ysf 28 G a6 b7 K x j b6 d2 E b3 c7 c9 c8 c d6 k4 h3};{rcases j0 with j0|j0;{rcases p0 with p0|p0;{rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact jf13 YrX 31 hc r K a0 d5 u w.2 h c1 U h1 c p0 k4};{rcases j1 with j1|j1;{rcases j2 with j2|j2;{rcases j3 with j3|j3;{exact jf14 YrQ 25 hc r b7 K a0 u j b6 h c1 d6 i3 j2 j3};{exact jf15 YrS 1 hc a6 b7 K x u j b0 E h U c9 d6 i3 j3}};{exact jf15 YrS 2 a6 x a0 n b0 f w.1 w.2 E y c8 c d6 j1 j2}};{exact jf14 YrQ 26 a6 b7 K x I j b6 B E h c9 j0 j1}}};{exact jf15 YrS 3 a6 b7 x a0 n b0 f w.1 E y e5 c8 c d6 p0}};{exact jf14 YrQ 27 a6 x n b0 w.1 w.2 E y U c7 c9 c h3 j0}}}}}
                                    ·exact jf14 YrQ 28 hc a6 b7 K x j b6 P E c9 c8 d6 g4 i9
                                   ·exact jf15 YrS 4 a6 x a0 n b0 f w.1 w.2 E y c8 c d6 l8 p4
                                 ·exact jf16 Yr4 22 hc r a6 x n b0 P f w.1 w.2 E y c9 c g4 f0
                              {rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact jf16 Yr4 23 hc r q K a0 d5 I B w.2 h c1 U h1 c l0 l3};{exact jf14 YrQ 29 a6 b7 K x I j b6 B E h c9 l3 o8}}
                             ·exact jf13 Yr7 0 r a6 x b0 w.1 w.2 E y c7 c9 c l3 l7
                            {rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact jf14 YrQ 30 hc r a0 j b0 w.1 w.2 h y c1 U h1 g2 c l0};{exact jf13 Yr7 1 hc r b7 K x j b6 P h b3 U c9 l0 l7}}
                         {rcases h0 with h0|h0;{exact jf14 YrQ 31 a6 x n b0 w.1 w.2 E y e4 c7 c9 c8 c h0};{rcases h with h|h|h;{exact jf15 YrS 5 hc r D b7 a0 j b6 a9 w.1 h e4 U d6 h0 i2 n0};{exact FQ.f7 Ysl 0 O j w.1 h y c};{exact jf16 Yr4 24 hc r b7 K x O I j b6 B E h U c9 d6 h0 n0}}}
                        {rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact FQ.f7 Ysl 0 O j w.1 h y c};{exact jf14 Yr1 0 hc r a6 K c3 I B w.2 E h h1 c9 c8 d6}}
                      ·exact FQ.f11 Ysr 5 hc r a6 x j P E h1 c9 d6 j5
                    {rcases h with h|h|h;{exact FQ.f6 Ysk 3 j w.1 h y c7 c};{exact jf19 Yr6 22 hc r a6 D I j b0 a9 B w.1 w.2 E h y a2 c1 c9 c d6 i2};{rcases b8 with b8|b8;{exact jf16 Yr4 25 hc r a6 K I j a9 B w.2 E h c1 c9 b8 f6 d6 i1};{rcases a5 with a5|a5;{rcases F with F|F;{exact jf15 YrS 6 hc r K x n j N f F w.2 h b3 a5 b8 f6 d6};{rcases e9 with e9|e9;{exact jf14 Yr1 1 hc r K d4 n u j N w.2 h a5 b8 f6 d6 e9};{exact jf15 YrS 7 hc r b7 K x n j N f F h b3 a5 b8 f6 e9}}};{exact jf16 Yr4 26 hc r a6 D K d4 I j a9 B w.2 E h a5 c9 f6 d6}}}}
                  {rcases h with h|h|h;{exact jf13 Yr7 2 hc r a0 n u I j c6 B w.2 E h b3 U};{exact jf19 Yr6 23 hc G q D x a0 n I a7 b0 a9 d1 P B w.2 E h b3 a2 i2};{exact jf15 YrS 8 hc r G K x n I j a8 P B w.2 E h b3}}
              {rcases h with h|h|h;{exact FQ.f12 Ysi 8 hc r c3 a0 j P f w.1 w.2 h y U c7};{exact jf16 Yr4 27 hc r c3 a0 d8 O I j f B w.1 w.2 E h y U c7};{exact jf15 YrS 9 hc r a6 K a0 u I j P f B w.2 E h U c7}}
            {rcases h with h|h|h;{exact jf17 Ysf 29 hc q D c3 a0 d8 I j f B w.1 w.2 h y L a1 c i1};{exact FQ.f7 Ysl 0 O j w.1 h y c};{exact jf17 Ysf 30 hc a6 D K a0 I j a9 f B w.2 E h L a1 c l2 i1}}
           ·exact jf1 YrN 1 w.1 M
          ·exact jf18 YrU 28 hc G q D p x d8 I j a8 a9 P f B y M a1 c l2
         ·exact FQ.f4 Yso 4 O y M c
        ·rcases w with w|w|w
         {rcases e4 with e4|e4;{rcases b9 with b9|b9;{exact FQ.f4 Yso 3 p e2 d8 M b9};{rcases b2 with b2|b2;{rcases a3 with a3|a3;{exact jf16 Yr4 28 hc r q p K x e2 n u a4 a7 P a3 B b2 e4 c};{exact jf16 Yr4 29 hc r q p K x e2 n u a4 a7 a3 B b2 e4 b9 c}};{rcases d7 with d7|d7;{exact jf14 Yr0 30 hc G q V a0 d5 u j i6 d2 w E b9 c d7};{rcases y with y|y;{rcases h5 with h5|h5;{rcases m1 with m1|m1;{rcases h9 with h9|h9;{exact jf16 Yr4 30 hc r G q p K x n a4 a7 d2 B b2 h9 m1 c};{rcases f0 with f0|f0;{rcases F with F|F;{exact jf18 YrU 29 hc G q K u a4 a8 b6 P B F w b2 b9 h9 c d7 f0};{exact jf15 YrS 10 hc G q K n u j c6 a8 P F w b9 c d7}};{rcases f5 with f5|f5;{exact FQ.f8 Ysm 6 p c3 b0 y M m1 f5 f0};{rcases A with A|A|A;{exact jf13 YrX 18 hc r p K a0 e2 n u a7 A b2 h9 c f5};{exact jf17 Ysf 31 hc r q p K x a0 n j b0 B E A y e4 h9 c f0};{exact jf15 YrS 11 hc r x a0 n u j a7 b0 A y M h9 c f0}}}}};{exact jf16 Yr4 31 hc r G q p K a0 n a4 d2 B b2 h5 m1 c}};{exact jf15 YrS 12 hc r G q p K a0 e2 n I d2 B b2 h5}};{exact jf17 Ysg 0 hc r G q p K x a0 n a4 a7 d2 B y b2 e4 c}}}}};{rcases A with A|A|A;{exact jf16 YrT 27 hc G q a0 e2 n u j d1 w A b4 M e4 c};{rcases F with F|F;{exact jf17 Ysg 1 hc G q p a0 n u j d1 P B F w A b4 M e4 c};{exact jf17 Ysg 2 hc G q a0 n u c6 b0 d1 P d2 F w b4 M e4 a2 c}};{exact jf16 YrT 29 hc G q a0 n u j a7 d1 P w A b4 M e4 c}}}
         {rcases A with A|A|A;{exact jf14 Yr1 2 hc r q a0 n u a4 j a7 e3 c6 B w.2 A c};{exact jf15 YrS 13 hc r q a0 n O u j a7 e3 P B w.2 A b4 c};{exact jf14 Yr1 3 hc r q a0 n u a4 j a7 c6 B w.2 A c}}
         ·exact jf1 YrN 1 w.1 M
       ·rcases c with c|c|c
        {rcases A with A|A|A;{exact jf13 YrX 19 hc r G a0 j e3 d1 f A b4 M c};{rcases c2 with c2|c2;{exact jf15 YrS 14 hc r q p x n O j a7 P f B A b4 c2 c};{exact jf16 Yr8 0 hc r G q a0 e2 n d1 f B A b4 M c2 c}};{exact FQ.f7 Ysl 2 b7 j A b4 M c}}
        ·rcases c4 with c4|c4
         {rcases b8 with b8|b8;{exact jf17 Ysg 3 hc r a6 p a0 u I j b0 f B E L M a2 c4 b8 c};{rcases U with U|U;{exact FQ.f6 Ysk 4 D c3 u L U b8 c};{exact jf16 Yr8 1 hc r a6 p a0 u I j b0 f B E M a2 U c4 c}}}
         ·rcases a3 with a3|a3
          ·exact jf1 YrN 0 a3 c4
          ·rcases f6 with f6|f6
           ·exact jf17 Ysg 4 hc r G a6 p a0 I b0 d1 f a3 B E M a2 c4 c f6
           ·rcases h1 with h1|h1
            {rcases c8 with c8|c8;{rcases b3 with b3|b3;{rcases y with y|y;{rcases l1 with l1|l1;{rcases b8 with b8|b8;{rcases h with h|h|h;{exact jf1 YrN 0 h c4};{exact jf15 YrS 15 hc a6 p x O u I j f B E h c4 c8 c f6};{exact jf13 Yr7 3 a6 O I a9 B E h L a1 c4 b8 c l1}};{rcases h with h|h|h;{exact jf1 YrN 0 h c4};{exact jf15 YrS 15 hc a6 p x O u I j f B E h c4 c8 c f6};{exact FQ.f7 Ysl 5 D O u h c4 b8 l1}}};{rcases S with S|S;{rcases c9 with c9|c9;{rcases w with w|w|w;{exact jf17 Ysg 5 hc r G K x I d1 f a3 B w E M c9 c l1};{rcases c7 with c7|c7;{rcases h0 with h0|h0;{exact jf13 Yr7 4 x a0 n b0 w.1 w.2 y M c7 S c8 c h0};{rcases h with h|h|h;{exact jf1 YrN 0 h c4};{exact FQ.f7 Ysl 0 O j w.1 h y c};{exact jf15 YrS 16 b7 K x O I j b6 B E h c7 c9 S c h0}}};{exact jf14 Yr1 4 hc r G K a0 d1 f a3 M b3 c7 l1}};{exact FQ.f4 Yso 6 x w.1 M c8 l1}};{exact jf13 Yr7 5 hc G x u d1 f a3 M c9 S c8 c}};{exact jf19 Yr6 24 hc G a6 D K x I a9 d1 f a3 B E M a1 S c l1}}};{rcases h with h|h|h;{exact jf1 YrN 0 h c4};{exact jf15 YrS 15 hc a6 p x O u I j f B E h c4 c8 c f6};{exact jf16 Yr8 2 hc a6 p x O u I j f B E h y c4 c8 c f6}}};{exact jf17 Ysg 6 hc G a6 D x a0 u I a9 d1 a3 B E M b3 a1}};{rcases F with F|F;{exact jf16 Yr8 3 hc r G q d4 n I d1 f a3 B F M c8};{exact jf16 Yr8 4 hc r a6 K d4 n u b0 f a3 F E M a2 h1 c8 f6}}}
            {rcases A with A|A|A;{exact jf1 YrN 0 A c4};{exact FQ.f10 Ysq 9 a6 j b0 B E A a2 h1};{rcases i1 with i1|i1;{rcases S with S|S;{rcases c7 with c7|c7;{rcases o4 with o4|o4;{rcases b8 with b8|b8;{exact jf16 Yr8 5 hc r a6 x I j a9 f B E A a1 b8 c f6 o4};{rcases b3 with b3|b3;{rcases i0 with i0|i0;{rcases F with F|F;{exact jf18 YrU 30 hc r q b7 x I j b0 N f B F A M b3 a2 h1 b8 i0};{exact jf18 YrU 31 hc r a6 K x n j b0 N f F E A M b3 a2 h1 b8 i0}};{exact jf19 Yr6 25 r G a6 D b7 d4 I j b0 a9 d1 B E M b3 a2 h1 c7 c i0}};{exact jf15 YrS 17 hc G x n I d1 a3 B E M b3 S}}};{rcases b3 with b3|b3;{exact jf16 Yr8 6 G b5 b7 d4 j b0 N d1 f A M b3 a2 h1 c7 S o4};{exact jf15 YrS 18 hc G a6 x u I d1 a3 B E M b3 S}}};{exact jf17 Ysg 7 hc G a6 b7 a0 I j b0 d1 P f B E M a2 h1 c7 S}};{exact jf18 YrV 0 hc a6 D p c3 a0 I j b0 a9 f B E A M a2 S c i1}};{exact jf18 YrV 1 hc a6 D p a0 I j b0 a9 f B E A L M a2 a1 c i1}}}
        {rcases c4 with c4|c4;{exact jf14 YrQ 1 hc G p c3 a0 u j e3 b0 d1 b4 M a2 c4 c};{rcases A with A|A|A;{exact jf1 YrN 0 A c4};{exact jf15 YrS 19 hc r q p x n O u j a7 P B A c4 c};{exact jf14 Yr1 5 hc r D p a0 n u j a7 a9 P A a1 c4 c}}}
      ·rcases c with c|c|c
       {rcases b2 with b2|b2;{rcases d9 with d9|d9;{exact jf17 Ysg 8 hc r G q p K n a4 a7 e3 d2 f B b4 b2 d9 c};{rcases U with U|U;{rcases a3 with a3|a3;{exact jf16 Yr8 7 hc q p K a0 n a4 a7 P f a3 B b4 b2 U d9 c};{exact jf13 Yr7 6 D K n d5 a7 a9 a3 b4 b2 U a1 c}};{exact jf17 Ysg 9 hc r G D p K x n a7 a9 d2 f b4 b2 U a1 c}}};{rcases d9 with d9|d9;{exact jf16 Yr8 8 hc r G q p K n a4 a7 e3 d2 f B b2 d9 c};{rcases U with U|U;{rcases a3 with a3|a3;{exact jf15 YrS 20 hc q p K a0 n a4 a7 P f a3 B b2 U d9 c};{exact FQ.f12 Ysi 9 D K n d5 a7 a9 a3 b2 U a1 c}};{exact jf16 Yr8 9 hc r G D p K x n a7 a9 d2 f b2 U a1 c}}}}
       ·rcases b9 with b9|b9
        ·exact jf16 Yr8 10 hc G a6 D p V I j d3 a8 P f B E L b9 c
        ·rcases m9 with m9|m9
         ·exact jf16 Yr8 11 hc r p a0 n u I j N f B E L b9 a1 c m9
         ·rcases h with h|h|h
          {rcases U with U|U;{exact FQ.f8 Ysm 7 D c3 u a9 h L U c m9};{exact jf14 Yr1 6 hc r a6 p x n I j f B E h U b9 c}}
          ·exact jf16 Yr8 12 hc r a6 p x a0 O u I j b0 f B E h a2 c
          ·rcases y with y|y
           ·rcases b3 with b3|b3
            ·rcases f4 with f4|f4
             ·rcases Q with Q|Q
              ·rcases k9 with k9|k9
               ·exact FQ.f10 Ysq 10 a6 D u I a9 B E L a1 c k9
               ·rcases c7 with c7|c7
                ·rcases S with S|S
                 ·rcases d6 with d6|d6
                  ·exact FQ.f7 Ysl 6 q I f B S c d6
                  ·rcases M with M|M
                   ·rcases w with w|w|w
                    {rcases b8 with b8|b8;{exact jf17 Ysg 10 hc r p K a0 I j a9 P B w E h c7 a1 b8 c d6};{rcases a5 with a5|a5;{rcases F with F|F;{exact jf15 YrS 21 hc r p K x n u j N f F Q h a5 b8 d6};{exact jf15 YrS 22 hc r p K x n u j N f F Q h a5 b8 d6}};{exact jf16 Yr8 13 hc r D p K x j a9 P w E h b3 a5 c7 c d6}}}
                    ·rcases j5 with j5|j5
                     {rcases f9 with f9|f9;{exact jf15 YrS 23 G b7 j a9 d2 Q w.1 h b3 c7 S c d6 f9 j5};{rcases F with F|F;{exact jf15 YrS 24 hc r K x n u j N f F Q w.2 h d6 f9};{exact jf15 YrS 25 hc r K x n u j N f F Q w.2 h d6 f9}}}
                     ·rcases g5 with g5|g5
                      ·rcases c1 with c1|c1
                       ·exact FQ.f2 YrP 8 d4 c1 k9
                       ·rcases b8 with b8|b8
                        {rcases i3 with i3|i3;{exact FQ.f12 Ysi 10 hc r K a0 n u w.2 h y c1 d6 g5 i3};{rcases f0 with f0|f0;{exact FQ.f11 Ysr 6 b6 a9 y c7 a1 b8 c g5 f0 j5};{rcases g4 with g4|g4;{rcases i9 with i9|i9;{rcases k4 with k4|k4;{exact jf15 YrS 26 x a0 I b0 B w.1 w.2 E y c7 S c g5 k4 i9};{rcases h3 with h3|h3;{exact jf14 Yr1 7 b7 K u j b6 a9 h c1 a1 S b8 g5 k4 h3};{rcases j0 with j0|j0;{rcases j1 with j1|j1;{rcases j2 with j2|j2;{rcases j3 with j3|j3;{exact jf16 Yr8 14 hc r b7 K x a0 I j b6 B E h d6 k9 j2 j3};{exact jf15 YrS 27 b7 K a0 n I j b0 B E h c1 S g5 i3 j3}};{exact jf14 Yr1 8 a0 n b0 f w.1 w.2 y c1 S c d6 g5 j1 j2}};{exact jf16 Yr8 15 b7 K n I j b6 a9 B E h a1 S b8 g5 j0 j1}};{exact jf13 Yr7 7 a0 n b0 w.1 w.2 y c1 c7 S c g5 h3 j0}}}};{exact jf16 Yr8 16 a6 b7 K I j b6 a9 B E h a1 b8 g5 g4 i9}};{exact jf13 Yr7 8 a6 n b0 w.1 w.2 E y c7 S c g5 g4 f0}}}}
                        {rcases a5 with a5|a5;{exact jf14 Yr1 9 hc K x u N f w.2 h a5 S b8 c g5 j5};{rcases i3 with i3|i3;{exact jf14 Yr1 10 hc r K a0 n I B w.2 E h y c1 d6 g5 i3};{rcases f0 with f0|f0;{exact FQ.f12 Ysi 11 r D b6 a9 y a5 c7 c g5 f0 j5};{rcases g4 with g4|g4;{rcases i9 with i9|i9;{rcases p1 with p1|p1;{exact jf16 Yr8 17 r D a0 b0 a9 w.1 w.2 y c1 c7 c d6 g5 p1 i9};{rcases h3 with h3|h3;{exact jf15 YrS 28 hc r D b7 K x j b6 a9 h b3 a5 g5 p1 h3};{rcases j0 with j0|j0;{rcases j1 with j1|j1;{rcases j2 with j2|j2;{rcases j3 with j3|j3;{exact jf19 Yr6 26 hc r D b7 K x I j b6 a9 B E h a5 c7 c g5 j2 j3};{exact jf15 YrS 27 b7 K a0 n I j b0 B E h c1 S g5 i3 j3}};{exact jf13 Yr7 9 r a6 b0 f w.1 w.2 E y c d6 j1 j2}};{exact jf14 Yr1 11 D b7 K u j b6 a9 h a5 S g5 j0 j1}};{exact jf15 YrS 29 r a6 D b0 a9 w.1 w.2 E y a5 c7 c k9 h3 j0}}}};{exact jf14 Yr1 12 D b7 K u j b6 a9 h a5 S g5 g4 i9}};{exact jf13 Yr7 10 a0 n b0 w.1 w.2 y c1 c7 S c g5 g4 f0}}}}}
                      {rcases F with F|F;{exact jf13 Yr7 11 hc r K x u f F w.2 h b3 d6 g5 j5};{exact jf14 Yr1 13 hc r a6 K x n f F w.2 E h y b3 g5 j5}}
                    ·exact jf1 YrN 1 w.1 M
                   {rcases w with w|w|w;{rcases b8 with b8|b8;{exact jf16 Yr8 18 hc r p K a0 I j a9 P B w E h a1 b8 d6 k9};{rcases a5 with a5|a5;{exact jf17 Ysg 11 hc r p K x n u j b0 N w E h M a2 a5 b8 d6};{exact jf16 Yr8 13 hc r D p K x j a9 P w E h b3 a5 c7 c d6}}};{rcases o7 with o7|o7;{exact jf13 Yr7 12 a6 K I b0 B w.2 E h y M a2 o7};{rcases j9 with j9|j9;{exact jf14 Yr1 14 hc r a6 x a0 j f w.1 w.2 E y c d6 j9 o7};{rcases f9 with f9|f9;{rcases g4 with g4|g4;{rcases h0 with h0|h0;{exact jf16 Yr8 19 hc r a6 x a0 n b0 f w.1 w.2 E h y M c h0 g4};{exact jf17 Ysg 12 hc r b7 K x O j b6 a9 h b3 c7 c d6 h0 g4 f9}};{exact jf18 YrV 2 G a6 b7 d4 j a9 d1 w.1 E y M b3 c7 S c j9 g4 f9}};{rcases F with F|F;{exact jf17 Ysg 13 hc r K x n u j b0 N f F w.2 h M a2 d6 f9};{exact jf17 Ysg 14 hc r K x n u b0 N f F w.2 h y M a2 d6 f9}}}}};{exact FQ.f2 YrP 9 w.1 M f4}}
                 ·exact jf17 Ysg 15 hc a6 D p K a0 I j a9 f B Q E h a1 S c k9
                ·exact jf15 YrS 30 hc r a6 p K a0 I j f B Q E h b3 c7 k9
              {rcases U with U|U;{exact FQ.f10 Ysq 11 a6 D n I a9 B E L U a1 c};{rcases c7 with c7|c7;{rcases d6 with d6|d6;{exact jf17 Ysg 16 hc q D p K x I j a9 f B Q.2 E h U a1 c d6};{rcases c1 with c1|c1;{exact FQ.f2 YrP 6 d4 c1 U};{rcases A with A|A|A;{exact jf15 YrS 31 hc r D V n j c6 a9 f Q.1 A y b9 c7 c m9};{rcases f9 with f9|f9;{exact jf18 YrV 3 hc r a6 p K x j a9 f B Q.2 E A y f4 c7 c f9};{exact jf19 Yr6 27 hc r q p K x n u b0 N f B Q.1 h A y a2 d6 f9}};{rcases c9 with c9|c9;{rcases M with M|M;{rcases c8 with c8|c8;{exact jf14 Yr1 15 a6 b7 x j P Q.1 E y M b3 c7 c9 c8 c d6};{exact jf15 Ysc 0 hc r a6 I j B Q.2 E A y M c1 c9 c8 c d6}};{rcases c8 with c8|c8;{exact jf15 Ysc 1 a6 b7 x j P Q.1 E y M b3 f4 c7 c9 c8 c d6};{exact jf15 Ysc 2 hc r a6 p I j b0 B E A M a2 c1 c9 c8 d6}}};{rcases M with M|M;{rcases e9 with e9|e9;{exact jf13 Yr7 13 hc r p d4 n u j Q.2 A M c d6 e9};{rcases b1 with b1|b1;{exact jf15 Ysc 3 hc r b7 x I j f B Q.2 E h b1 M c e9};{exact jf15 Ysc 4 hc r b7 x I j f B Q.2 E h b1 M b3 c9 e9}}};{exact jf15 Ysc 5 hc r p K n u b0 f Q.1 A y M a2 c1 c9 d6}}}}}};{exact jf15 Ysc 6 hc r a6 p K a0 I j f B Q.2 E h b3 U c7}}}
             ·exact jf17 Ysg 17 hc r a6 p x a0 O u I j b0 f B E h f4 a2 c
            ·exact jf15 Ysc 7 hc r G a6 p K x u I j a8 P B E h b3
           ·exact jf17 Ysg 18 hc r a6 p x a0 O u I j b0 f B E h y a2 c
       {rcases h6 with h6|h6;{exact jf15 Ysc 8 hc G p c3 d4 e2 n d5 u j b6 d1 P a2 h6 c};{rcases c4 with c4|c4;{rcases f3 with f3|f3;{exact jf16 Yr4 3 hc G p K c3 a0 n u a7 b0 d1 b4 f3 h6 c4 c};{rcases M with M|M;{rcases w with w|w|w;{rcases U with U|U;{rcases e1 with e1|e1;{exact FQ.f6 Ysk 5 q n a4 B w U e1};{rcases c5 with c5|c5;{rcases d7 with d7|d7;{exact FQ.f12 Ysi 12 hc q d4 d5 u j P w U e1 c5 c d7};{rcases f2 with f2|f2;{rcases n6 with n6|n6;{exact jf13 Yr7 14 hc G q p a0 d5 b6 d2 w f3 U c5 n6 f2};{rcases f0 with f0|f0;{exact FQ.f7 Ysl 7 K j b6 c4 d7 f2 f0};{rcases y with y|y;{exact jf14 Yr1 16 hc r p c3 a0 e3 b0 y M c4 e1 c5 c f0};{exact jf14 Yr1 17 hc r p c3 a0 e3 b0 y M h6 c4 e1 c5 c n6}}}};{exact FQ.f11 Ysr 3 hc r p u j e3 P c4 e1 c5 c f2}}};{exact FQ.f11 Ysr 7 hc r p d4 a0 u j e3 c4 e1 c5 c}}};{exact FQ.f12 Ysi 13 hc r p x a0 n u j a7 c6 U c4 c}};{exact jf14 Yr1 18 hc r q a0 n u a4 j a7 e3 P B w.2 c4 c};{exact jf1 YrN 1 w.1 M}};{exact jf1 YrN 0 M f3}}};{rcases A with A|A|A;{exact jf1 YrN 0 A c4};{exact jf15 YrS 19 hc r q p x n O u j a7 P B A c4 c};{exact jf14 Yr1 5 hc r D p a0 n u j a7 a9 P A a1 c4 c}}}}
     ·rcases e0 with e0|e0
      ·rcases y with y|y
       ·rcases b1 with b1|b1
        {rcases Q with Q|Q;{exact jf15 Ysc 9 hc r G q b7 c3 a0 n u j a8 f Q E b1 e0};{exact FQ.f8 Ysm 3 r q b7 Q.2 E b1 e0}}
        ·rcases Q with Q|Q
         {rcases F with F|F;{rcases j4 with j4|j4;{exact jf14 Yr1 19 hc r q c3 a0 n j f F Q E b1 e0 y j4};{rcases h with h|h|h;{exact FQ.f12 Ysi 14 hc r q p c3 a0 n j Q E h e0 j4};{exact jf14 Yr1 20 hc r q c3 a0 n O j F Q E h b1 e0 j4};{exact jf16 Yr8 20 hc G q p K a0 u I j d2 f B F Q h b1 j4}}};{rcases j4 with j4|j4;{exact jf14 Yr1 21 hc r q c3 a0 n j f F Q E b1 e0 y j4};{rcases h with h|h|h;{exact FQ.f12 Ysi 14 hc r q p c3 a0 n j Q E h e0 j4};{exact jf15 Ysc 10 hc r G q c3 a0 n O d1 F Q E h b1 e0 j4};{exact jf16 Yr8 21 hc G q p K a0 u I j d2 f B F Q h b1 j4}}}}
         {rcases c with c|c|c;{exact jf15 Ysc 11 hc r G q c3 V n j c6 a8 f Q.1 E b1 e0 c};{rcases S with S|S;{rcases g6 with g6|g6;{rcases b8 with b8|b8;{exact jf17 Ysg 19 hc G q b7 c3 a0 u j a9 d2 f Q.1 b1 e0 y S b8 g6};{rcases j6 with j6|j6;{rcases h with h|h|h;{exact FQ.f2 YrP 10 h a1 j6};{exact jf18 YrV 4 hc q K x n O b0 N f Q.1 E h b1 y a2 S b8 c j6};{rcases c7 with c7|c7;{rcases f2 with f2|f2;{exact jf18 YrV 5 hc G q b7 a0 I j N d2 B Q.1 h b1 e0 c7 S b8 f2 j6};{rcases b3 with b3|b3;{exact jf14 Yr1 22 hc r q b7 a0 n j f Q.2 E h b1 e0 b3 f2};{exact jf15 Ysc 12 hc r q b7 u I j P f B Q.1 h b1 e0 b3 f2}}};{exact jf17 Ysg 20 hc q p K c3 a0 u I j N f B Q.2 h c7 S b8 j6}}};{exact jf16 Yr8 22 hc r q D c3 a0 n j a9 f Q.2 E b1 e0 y c j6}}};{exact jf17 Ysg 21 hc G q b5 b7 n u j a8 N P f Q.1 E b1 e0 S g6}};{rcases g6 with g6|g6;{exact jf18 YrV 6 hc G q D b7 c3 a0 u I j a8 a9 f B Q.1 b1 e0 S g6};{rcases b3 with b3|b3;{exact jf17 Ysg 22 hc G q D b7 c3 a0 j a8 a9 f Q.1 E b1 e0 b3 a1 S};{exact jf17 Ysg 23 hc G q a6 b5 b7 a0 u j a8 N P f Q.1 b1 e0 b3 g6}}}};{exact jf15 Ysc 13 hc r G q a0 n u j a7 a8 Q.1 E b1 e0 y c}}
       {rcases h with h|h|h;{exact jf15 Ysc 14 hc r q p c3 a0 d8 n O j a7 f E h e0 y};{exact jf15 Ysc 15 hc r q p c3 a0 d8 n O j a7 f E h e0 y};{exact jf15 Ysc 16 hc r q p c3 a0 d8 n O j a7 f E h e0 y}}
      ·rcases F with F|F
       {rcases c4 with c4|c4;{exact jf13 Yr7 15 hc r q p c3 a0 n u j d3 f F E c4};{rcases h with h|h|h;{exact jf1 YrN 0 h c4};{exact jf15 Ysc 17 hc q p c3 a0 n O u j b0 f F E h a2 c4};{rcases b3 with b3|b3;{exact jf14 Yr1 23 hc r q p K c3 a0 n j f F E h e0 b3};{exact jf16 Yr8 23 hc G q p K c3 a0 n u I j a8 f B F h b3}}}}
       ·rcases c with c|c|c
        ·exact jf15 YrR 20 hc G q K c3 V n j c6 a8 d2 f F E e0 c
        ·rcases y with y|y
         ·rcases g6 with g6|g6
          {rcases h with h|h|h;{exact jf14 Yr1 24 hc r q c3 V a0 n j d3 f F E h y};{exact jf15 Ysc 18 hc r p c3 a0 n d5 O j b0 f F h y a2 c};{rcases b8 with b8|b8;{rcases M with M|M;{rcases b1 with b1|b1;{exact jf17 Ysg 24 hc r G b7 c3 j a9 P d2 f E b1 e0 y M b8 g6};{exact jf18 YrV 7 hc r G q b7 c3 a0 u I j a9 d2 f B F b1 M b8 g6}};{exact jf18 YrV 8 hc G b7 K c3 a0 n u b0 a9 d1 f F h y M a2 b8 g6}};{rcases M with M|M;{rcases j6 with j6|j6;{rcases b3 with b3|b3;{rcases b1 with b1|b1;{exact jf14 Yr1 25 hc r q b7 n j c6 f E h b1 e0 M b3};{exact jf16 Yr8 24 hc r q b7 a0 n j N f E h b1 e0 M b3 b8 j6}};{exact jf17 Ysg 25 hc G D b7 n u I j a8 P f B F e0 y M b3 b8}};{exact jf16 Yr8 25 hc r q D c3 a0 n j a9 f F E e0 y M c j6}};{rcases p2 with p2|p2;{rcases d9 with d9|d9;{exact jf19 Yr6 28 hc G q D b7 n b0 N d1 f F E h y M a2 b8 d9 p2};{exact jf17 Ysg 26 hc q D b7 a0 n j b0 P f F E y M a2 b8 d9}};{exact jf17 Ysg 27 hc r G q D c3 a0 n a9 d1 E h y M p2}}}}}
          {rcases h with h|h|h;{exact jf16 Yr8 26 hc q b5 c3 V a0 n j d3 N f F E h y g6};{exact jf17 Ysg 28 hc b5 p c3 a0 n d5 O j b0 N f F h y a2 c g6};{rcases f1 with f1|f1;{rcases S with S|S;{rcases b1 with b1|b1;{rcases M with M|M;{exact jf15 Ysc 19 hc G q b7 x d8 n j a8 f E b1 y M S f1};{exact FQ.f11 Ysr 8 K n u b0 F y M a2 S c f1}};{rcases M with M|M;{exact jf15 Ysc 20 hc G q b7 n j a8 f F E b1 y M S c f1};{exact jf17 Ysg 29 hc G q b7 K n j a8 b0 f F E y M a2 S c f1}}};{rcases M with M|M;{rcases b1 with b1|b1;{exact FQ.f11 Ysr 9 D b7 a9 E b1 e0 M a1 S f1};{rcases b3 with b3|b3;{exact jf14 Yr1 26 hc q b7 c3 a0 n j f E h b1 e0 M b3 S};{exact jf18 YrV 9 hc G q b5 D b7 u I j a8 N P B F b1 M b3 f1 g6}}};{rcases b3 with b3|b3;{exact jf16 Yr8 27 hc q K c3 a0 n b0 f F E h e0 y M b3 a2 S};{exact jf19 Yr6 29 hc G a6 b5 D K n u a8 b0 N P F e0 y M b3 a2 f1 g6}}}};{rcases A with A|A|A;{exact jf16 Yr8 28 hc q b5 V a0 n u j d3 N f F E A y f1 g6};{exact jf19 Yr6 30 hc q b5 p n O j b0 N P f B F E A y L a2 f1 g6};{rcases h4 with h4|h4;{exact FQ.f4 Yso 1 E h4};{rcases Q with Q|Q;{exact jf16 Yr8 29 hc r q b5 p d4 u j N f Q E h A h4 f1 g6};{rcases b1 with b1|b1;{exact jf16 Yr8 30 hc r q b5 p u j N f Q.2 E h b1 h4 f1 g6};{exact jf16 Yr8 31 hc r q b5 p d4 u j N f Q.2 E h b1 h4 f1 g6}}}}}}}
         ·exact jf17 Ysg 30 hc G q c3 V a0 n O d3 a8 b0 d2 f F E y a2 c
        ·exact jf15 Ysc 21 hc G q c3 V d8 n u j a8 P d2 F E e0 c
 ·rcases a5 with a5|a5
  ·rcases y with y|y
   ·rcases c with c|c|c
    ·rcases S with S|S
     {rcases U with U|U;{rcases c5 with c5|c5;{rcases c2 with c2|c2;{rcases b8 with b8|b8;{exact FQ.f12 Ysi 15 G p K V d4 j a8 d2 L U c2 S b8};{rcases k6 with k6|k6;{exact FQ.f7 Ysl 8 p V e3 N S b8 c5 k6};{exact FQ.f10 Ysq 12 G D p V d5 a9 d2 U c2 S k6}}};{exact jf13 Yr7 16 hc r G K a0 d5 j e3 a8 N P L a5 c2}};{rcases c2 with c2|c2;{rcases B with B|B;{rcases c1 with c1|c1;{rcases c4 with c4|c4;{exact jf16 Yr5 0 hc r q D K n a4 j e3 f B L c1 c2 c4 c5 c};{rcases b4 with b4|b4;{rcases A with A|A|A;{exact jf1 YrN 0 A c4};{exact jf15 Ysc 22 hc G p n j e3 d1 f B A b4 c1 S c5 c};{exact FQ.f6 Ysk 6 b7 u A U S c4}};{rcases A with A|A|A;{exact jf1 YrN 0 A c4};{exact jf17 Ysg 31 hc G D K n u d1 f B A b4 L c1 U S c4 c5 c};{exact FQ.f6 Ysk 6 b7 u A U S c4}}}};{exact FQ.f2 YrP 1 x c1 U}};{exact FQ.f8 Ysm 8 q n a4 f B U c2 S c}};{exact jf13 Yr7 17 hc r G K j e3 c6 a8 N P L a5 c2 c5}}};{rcases F with F|F;{rcases z with z|z|z;{exact jf16 Yr5 1 hc r G q D p K x a4 j a8 P f z L U c};{exact jf17 Ysh 0 hc r G q D p K n a4 j a8 P f z F L U c};{exact jf15 Ysc 23 hc r G q p V x n a4 j a8 f z F U c}};{exact jf14 Yr1 27 hc r G p K V x n j a8 P f F U c}}}
     {rcases g1 with g1|g1;{exact jf15 Ysc 24 hc G D p V a0 d8 n j a7 a8 f L g1 S c};{rcases b9 with b9|b9;{exact FQ.f2 YrP 0 p b9 g1};{rcases c0 with c0|c0;{rcases z with z|z|z;{exact jf16 Yr5 2 hc G q D K V a4 e3 a8 P f z c0 L b9 S c};{exact jf17 Ysh 1 hc G q D K n a4 j a7 a8 P f z c0 L b9 S c};{exact jf17 Ysh 2 hc G q D K V n a4 e3 a8 P f z c0 L b9 S c}};{rcases z with z|z|z;{exact jf17 Ysh 3 hc G q D K V n a4 e3 a8 P f z c0 L b9 S c};{exact jf17 Ysh 4 hc G q D K x n a4 a7 a8 P f z c0 L b9 S c};{exact jf17 Ysh 5 hc G q D K V n a4 e3 a8 P f z c0 L b9 S c}}}}}
    ·rcases S with S|S
     ·rcases U with U|U
      ·exact jf15 Ysc 25 hc G K d5 u j a8 N P d2 f L a5 U S c
      ·rcases z with z|z|z
       ·exact jf15 Ysc 26 hc r G D p K x I j a8 P f z L U c
       ·rcases A with A|A|A
        ·exact jf14 Yr1 28 hc r p V u j c6 N f A y L a5 U c
        ·rcases a3 with a3|a3
         ·exact jf14 Yr1 29 hc r V u j d3 c6 N f a3 y L a5 U c
         ·rcases c0 with c0|c0
          {rcases b8 with b8|b8;{exact jf14 Yr1 30 hc r p K a0 N f a3 c0 y L a5 U b8 c};{exact jf18 YrV 10 hc q p K x n O u N f a3 z c0 A L a5 S b8 c}}
          ·rcases E with E|E
           {rcases c7 with c7|c7;{rcases Q with Q|Q;{rcases a2 with a2|a2;{rcases F with F|F;{exact jf15 Ysc 27 hc p x n O u c6 b6 f a3 c0 F Q a2 S c};{exact jf15 Ysc 28 hc p x n O u c6 b6 f a3 c0 F Q a2 S c}};{rcases b8 with b8|b8;{exact jf19 Yr6 31 hc r p O j b0 N P f z Q E A y L a2 a5 c7 b8 c};{exact jf19 Yst 0 hc p x n O u j b0 N f z E A y L a2 a5 S b8 c}}};{rcases c4 with c4|c4;{exact jf14 Yr1 31 hc r p V u j c6 N f y L a5 U c4 c};{rcases a2 with a2|a2;{rcases f9 with f9|f9;{exact jf19 Yst 1 hc r a6 p O I c6 b6 a9 f a3 z c0 Q.2 E a2 c4 c f9};{rcases n2 with n2|n2;{rcases f4 with f4|f4;{rcases d9 with d9|d9;{exact jf17 Ysh 6 hc G a6 p n j d1 f z Q.2 E A y f4 S d9 c};{rcases c8 with c8|c8;{exact FQ.f12 Ysi 16 x u b6 c0 Q.2 f4 a2 S c8 c};{rcases b1 with b1|b1;{rcases f3 with f3|f3;{rcases e9 with e9|e9;{exact jf15 Ysc 29 G b7 n j d1 f Q.1 y f3 f4 S d9 c e9 n2};{exact jf16 Yr5 3 hc r b7 x I j f z Q.2 E A b1 f3 f4 c e9}};{exact jf18 YrV 11 hc r p V n j N f z Q.1 E A y f3 d9 c8 f9}};{exact jf16 Yr5 4 hc r q p V n u j f z Q.1 E A b1 f4 d9 c8}}}};{exact jf16 Yr5 5 hc p V x n O u N f a3 c0 Q.1 f4 S f9 n2}};{exact jf16 Yr5 6 hc r q p x n O u f z c0 Q.2 A c n2}}};{rcases b8 with b8|b8;{exact jf19 Yst 2 hc r a6 p x O j b0 N f z Q.2 E A y L a2 a5 b8 c};{exact jf19 Yst 3 hc q p K x n u b0 N f a3 z Q.1 A a2 a5 U b8 c}}}}};{exact jf18 YrV 12 hc r b5 p n O u j N P f z E A y L a5 U c7}}
           {rcases e4 with e4|e4;{exact jf18 YrV 13 hc r q b5 p K x d8 n j a7 N f z A y e4 a5 c};{rcases F with F|F;{exact jf17 Ysh 7 hc q b5 p x n O u j N P f z F E A a5 S};{rcases Q with Q|Q;{exact jf18 YrV 14 hc q b5 p x n O u N f z c0 F Q E A a5 S};{rcases h6 with h6|h6;{rcases b3 with b3|b3;{rcases d7 with d7|d7;{exact FQ.f9 Ysp 9 q b5 p V n N E a5 S d7};{rcases f7 with f7|f7;{rcases h with h|h|h;{exact jf14 Yr2 0 r q b5 O j b6 N Q.2 E h a5 U f7 h6};{exact jf14 Yr2 1 r q b5 d8 O j b6 N Q.2 E h a5 U f7 h6};{exact jf19 Yst 4 G q b5 b7 d4 d8 O j b6 N d1 f Q.2 E h b3 a5 f7 h6 S}};{rcases h with h|h|h;{exact jf16 Yr5 7 hc r q p n j c6 N f F E h y L a5 f7 d7};{exact jf15 Ysc 30 hc r q p n O j c6 f F E h y f7 d7};{exact jf14 Yr2 2 hc r q p n j c6 f F E h b3 f7 d7}}}};{exact jf16 Yr5 8 hc G b5 p x n u j a7 a8 N f F y b3 a5 S}};{exact jf17 Ysh 8 hc b5 p K x n a7 b0 N f a3 F y e4 a5 h6 S c}}}}}
        ·rcases E with E|E
         ·rcases c4 with c4|c4
          ·exact jf14 Yr1 31 hc r p V u j c6 N f y L a5 U c4 c
          ·rcases c0 with c0|c0
           {rcases b8 with b8|b8;{exact jf14 Yr2 3 hc K N P f c0 A y L a5 U S c4 b8 c};{exact jf14 Yr2 4 hc p x u N f c0 A y L a5 S b8 c}}
           ·rcases c7 with c7|c7
            ·rcases c1 with c1|c1
             ·exact FQ.f2 YrP 6 d4 c1 U
             ·rcases Q with Q|Q
              {rcases b3 with b3|b3;{rcases h with h|h|h;{exact jf1 YrN 0 h c4};{exact jf15 Ysc 31 hc r a6 p x O u j c6 f c0 E h y c};{rcases a2 with a2|a2;{rcases F with F|F;{exact jf15 YrY 0 hc p x O u c6 b6 f c0 F Q h y a2 S c};{exact jf15 YrY 1 hc p x O u c6 b6 f c0 F Q h y a2 S c}};{rcases c8 with c8|c8;{rcases M with M|M;{rcases b8 with b8|b8;{rcases a1 with a1|a1;{exact jf17 Ysh 9 hc q b5 x u I j N f z Q A y M a1 S c8 c};{exact jf13 Yr7 18 b7 x j a9 P y L M c7 a1 S b8 c8 c}};{exact jf17 Ysh 10 hc q x u I j N f z Q A y M a5 S b8 c8 c}};{rcases b8 with b8|b8;{exact jf16 Yr5 9 G b7 x j b0 d1 y L M b3 a2 c7 S b8 c8 c};{exact jf16 Yr5 10 hc x u j b0 N f A y L M a2 a5 S b8 c8 c}}};{rcases F with F|F;{exact jf13 Yr7 19 hc r p u f c0 F Q A y b3 c1 c8};{exact jf13 Yr7 20 hc r p u f c0 F Q A y b3 c1 c8}}}}};{exact jf14 Yr2 5 hc r p x n u I j P z c0 Q E A b3}}
              {rcases b3 with b3|b3;{rcases M with M|M;{rcases c9 with c9|c9;{exact jf13 Yr7 21 b5 b7 x j N P y L M a5 c7 c9 S c};{rcases f6 with f6|f6;{rcases b1 with b1|b1;{rcases e9 with e9|e9;{exact jf13 Yr7 22 hc d4 u f c0 Q.2 A b1 y M S c e9};{exact jf13 Yr7 23 hc r b7 x f c0 Q.2 A b1 y M c e9}};{exact jf15 YrY 2 hc r q I j f z Q.2 A b1 y M c1 c9 c f6}};{rcases d9 with d9|d9;{exact jf13 Yr7 24 hc r b7 K n u j f Q.1 A b3 c1 d9 f6};{rcases c8 with c8|c8;{exact jf15 YrY 3 hc q p x u I j f z Q.2 A M c9 S c8 c};{exact jf13 Yr7 25 hc r b7 K n u f c0 Q.1 A b3 d9 c8 f6}}}}};{rcases a2 with a2|a2;{rcases f9 with f9|f9;{exact jf18 YrV 15 hc r a6 p O c6 b6 a9 P f c0 Q.2 E y a2 c1 c f9};{rcases l4 with l4|l4;{rcases e9 with e9|e9;{exact jf15 YrY 4 hc d4 n u j b0 f Q.1 A y M S c e9 l4};{rcases o9 with o9|o9;{rcases w with w|w|w;{exact jf14 Yr2 6 hc r p x f c0 Q.2 w E A y c e9};{rcases b1 with b1|b1;{exact jf17 Ysh 11 hc r b7 x I b0 f z Q.2 w.1 E A b1 M c e9 l4};{exact jf14 Yr2 7 q b7 u I N z Q.2 w.1 b1 S c f9 o9 l4}};{exact jf16 Yr5 11 hc r a6 p x n b0 f Q.1 w.1 E A y M c l4}};{exact jf17 Ysh 12 hc r K x n j b0 N f Q.1 A y M b3 e9 f9 o9}}};{exact jf17 Ysh 13 hc p V n O u c6 b6 N f c0 Q.2 A S c f9 l4}}};{rcases c9 with c9|c9;{exact jf15 YrY 5 b5 b7 x j b0 N P y L M a2 a5 c7 c9 S c};{exact jf15 YrY 6 hc r p K n u b0 f Q.1 A y M a2 c1 U c9}}}};{exact jf14 Yr2 8 hc r G p x n I j a8 P z E A b3}}
            ·exact jf14 Yr2 9 hc r b5 p u j N P f A y L a5 U c7
         {rcases F with F|F;{exact jf15 YrY 7 hc q b5 p x n u j N P f F E A a5 S};{rcases Q with Q|Q;{exact jf16 Yr5 12 hc q b5 p x n u j N P f F Q E A a5 S};{rcases d7 with d7|d7;{exact FQ.f9 Ysp 10 q b5 V n d3 N E a5 S d7};{rcases c5 with c5|c5;{rcases o1 with o1|o1;{rcases b3 with b3|b3;{rcases h with h|h|h;{exact jf16 Yr5 13 hc r q p n j c6 N f Q.2 E h y L a5 c d7};{exact jf15 YrY 8 hc r q p n O j c6 f F E h y c d7};{exact jf14 Yr2 10 hc r q p n j c6 f F E h b3 d7 o1}};{exact jf16 Yr5 8 hc G b5 p x n u j a7 a8 N f F y b3 a5 S}};{exact jf16 Yr5 14 G q b5 p d4 d8 j a8 N Q.2 E y a5 S c5 c o1}};{rcases M with M|M;{rcases b1 with b1|b1;{exact FQ.f8 Ysm 3 r q b7 Q.2 E b1 M};{exact jf16 Yr5 15 hc q b5 b7 x n u j N f Q.2 E A b1 M a5 S}};{rcases f4 with f4|f4;{rcases b1 with b1|b1;{exact FQ.f9 Ysp 11 r q b7 Q.2 E b1 M f4};{exact jf17 Ysh 14 hc q b5 b7 x n u j N f Q.2 E A b1 M f4 a5 S}};{exact jf18 YrV 16 hc G q b5 n O u j c6 a8 N P f F E f4 a5 S c5}}}}}}}
       ·exact jf14 Yr2 11 hc r G p V n u I j a8 P f z U c
     ·rcases B with B|B
      {rcases h with h|h|h;{exact jf15 YrY 9 hc D p c3 V a0 d8 I j f B h y L S c};{exact jf16 Yr5 16 hc D p V x a0 n O I j f B h y L S c};{rcases w with w|w|w;{exact FQ.f2 YrP 3 q w S};{rcases m3 with m3|m3;{rcases o2 with o2|o2;{exact jf15 YrY 10 hc q b5 K u j N P f w.2 h L m3 c o2};{exact FQ.f6 Ysk 7 a6 D c3 a9 S m3 o2}};{exact jf14 Yr2 12 hc K x d8 n I j f B w.2 h S m3 c}};{exact jf15 YrY 11 hc D p V x a0 n I j f B w.1 h L S c}}}
      ·rcases b1 with b1|b1
       ·rcases F with F|F
        {rcases E with E|E;{rcases c4 with c4|c4;{exact jf14 Yr2 13 hc D p c3 a0 e2 n j k5 f y L S c4 c};{rcases h with h|h|h;{exact jf1 YrN 0 h c4};{exact jf17 Ysh 15 hc q D p V x O I j f B F h y L S c4 c};{rcases b9 with b9|b9;{exact FQ.f11 Ysr 10 a6 b5 D p V d8 I B E h b9 c4};{rcases f1 with f1|f1;{rcases b3 with b3|b3;{rcases i7 with i7|i7;{exact FQ.f5 Ysx 1 b5 D d4 e2 n i7};{rcases g0 with g0|g0;{exact jf13 Yr7 26 hc b5 D K a0 u j f h L b9 i7 g0 c};{rcases e1 with e1|e1;{rcases o3 with o3|o3;{rcases f4 with f4|f4;{rcases w with w|w|w;{exact FQ.f2 YrP 3 q w S};{rcases k0 with k0|k0;{rcases Q with Q|Q;{exact jf15 YrY 12 hc q b7 u I j f B Q w.1 h b1 g0 S c k0};{exact jf15 YrY 13 hc q b7 x u I j f B Q.2 w.1 h b1 S c}};{rcases Q with Q|Q;{exact jf15 YrY 14 hc q b7 x u I j f B Q w.1 h b1 g0 S k0};{exact jf15 YrY 15 hc q b7 x I j f B Q.2 w.1 h b1 g0 S c k0}}};{rcases M with M|M;{exact jf1 YrN 1 w.1 M};{exact FQ.f2 YrP 9 w.1 M f4}}};{exact jf18 YrV 17 hc q D V x n O I j N f B F h L f4 b9 S o3}};{exact jf17 Ysh 16 hc a6 D K a0 I j a9 f B E h b1 a5 b9 e1 c o3}};{exact jf15 YrY 16 hc a6 p K x I j P f B E h b3 g0 S e1}}}};{exact jf16 Yr5 17 hc G p x n u I j a8 B F E h b1 b3 b9 f1}};{exact jf17 Ysh 17 hc G a6 D K a0 u I j a8 P f B E L b9 S f1}}}}};{rcases b3 with b3|b3;{exact jf16 Yr5 18 hc G q D p c3 a0 n j a8 f F E b1 L b3 S};{exact jf18 YrV 18 hc G q a6 b5 p u I j a8 N P f B F b1 L b3 a5}}}
        ·rcases h with h|h|h
         ·exact jf14 Yr2 14 hc D c3 V a0 e2 d8 j d3 f h y L S c
         ·exact jf15 YrY 17 hc D p V x a0 n O j f F h y L S c
         ·rcases f1 with f1|f1
          {rcases w with w|w|w;{exact FQ.f2 YrP 3 q w S};{rcases E with E|E;{rcases b3 with b3|b3;{rcases i7 with i7|i7;{exact FQ.f4 Yso 7 b5 D d4 e3 i7};{rcases c5 with c5|c5;{exact jf15 YrY 18 hc q a0 d8 u I j f B w.1 w.2 h i7 S c5 c};{rcases e1 with e1|e1;{rcases k0 with k0|k0;{rcases Q with Q|Q;{exact jf15 YrY 19 hc q b7 n I j f B Q w.1 h b1 S e1 c k0};{exact jf15 YrY 13 hc q b7 x u I j f B Q.2 w.1 h b1 S c}};{rcases Q with Q|Q;{exact FQ.f12 Ysi 17 q b5 D b7 x I B Q w.1 b1 e1 c k0};{exact FQ.f11 Ysr 11 q b7 x I B Q.2 w.1 b1 S e1 c k0}}};{exact jf16 Yr5 19 hc a6 D b7 K x I j f B E h L b3 S e1 c5}}}};{exact jf16 Yr5 20 hc G a6 x u I j a8 B w.2 E h b1 b3 S f1}};{exact jf15 YrY 20 hc G q b7 a0 d8 n j a8 P f w.1 E b1 y S}};{rcases E with E|E;{rcases g0 with g0|g0;{exact jf13 Yr7 27 a6 D p V u I j B w.1 E h L g0};{rcases b9 with b9|b9;{exact jf15 YrY 21 hc a6 p V I j c6 f B w.1 E h b9 g0 S c};{rcases c1 with c1|c1;{exact jf14 Yr2 15 hc a6 n u j f F w.1 w.2 E h c1 b9 g0 S};{rcases j7 with j7|j7;{exact jf14 Yr2 16 hc b5 D V x u j N f w.1 h c1 b9 j7 c};{exact jf16 Yr5 21 hc a6 D p x n u j a9 f F w.1 E h c1 S j7}}}}};{rcases b3 with b3|b3;{rcases M with M|M;{exact jf1 YrN 1 w.1 M};{rcases p8 with p8|p8;{exact jf16 Yr5 22 hc q c3 V a0 n O j d3 b6 f F E y S p8};{exact jf15 YrY 22 hc x n b0 f F w.1 w.2 h b1 y M b3 S p8}}};{exact jf17 Ysh 18 hc G q a6 b5 p V x n u j a8 N f F y b3 a5}}}}
          ·exact jf14 Yr2 17 hc G D p c3 u j a8 P f h b1 L S f1
       ·rcases a3 with a3|a3
        ·exact jf16 Yr5 23 hc q D p c3 a0 d8 I j k5 f a3 B y L S c
        ·rcases w with w|w|w
         ·exact FQ.f2 YrP 3 q w S
         {rcases m0 with m0|m0;{exact jf15 YrY 23 hc G D K c3 e2 n j a8 P f w.2 L m0 S};{rcases E with E|E;{rcases f1 with f1|f1;{rcases b3 with b3|b3;{rcases i7 with i7|i7;{exact jf13 Yr7 28 G q a6 D K V d4 e2 d8 j a8 L i7};{rcases c5 with c5|c5;{exact jf15 YrY 24 hc q a0 d8 u I j P f B w.1 w.2 i7 S c5 c};{rcases h with h|h|h;{exact FQ.f6 Ysk 8 j w.1 h y m0 c};{exact FQ.f7 Ysl 0 O j w.1 h y c};{rcases e1 with e1|e1;{rcases U with U|U;{rcases Q with Q|Q;{rcases h7 with h7|h7;{exact FQ.f11 Ysr 12 q b5 D u I B Q w.1 w.2 U c h7};{exact FQ.f10 Ysq 13 b5 D b7 K u j h L U e1 h7}};{rcases h7 with h7|h7;{exact FQ.f12 Ysi 18 q b5 D u I B Q.2 w.1 b1 U c h7};{exact FQ.f10 Ysq 13 b5 D b7 K u j h L U e1 h7}}};{exact jf15 YrY 25 hc q b7 x u I j f B w.1 h b1 b3 U S c5}};{exact jf16 Yr5 19 hc a6 D b7 K x I j f B E h L b3 S e1 c5}}}}};{exact jf17 Ysh 19 hc G D b7 x n u I j a8 f B w.1 E b1 L b3 f1}};{exact jf18 YrV 19 hc G a6 K a0 u I j a8 N f B w.2 E L a5 m0 S f1}};{rcases b3 with b3|b3;{exact jf16 Yr5 24 hc G q D b7 c3 n j a8 P f w.1 E b1 L b3 S};{exact jf17 Ysh 20 hc G q D b7 c3 u I j a8 P f B w.1 b1 L b3 S}}}}
         ·rcases E with E|E
          {rcases h with h|h|h;{exact jf13 Yr7 29 hc D c3 a0 j d3 f w.1 w.2 h y L S c};{exact jf17 Ysh 21 hc a6 D p V x O u I j f B E h y L S c};{rcases g0 with g0|g0;{exact jf13 Yr7 27 a6 D p V u I j B w.1 E h L g0};{rcases b9 with b9|b9;{exact jf15 YrY 26 hc a6 p V a0 I j f B w.1 E h b9 g0 S c};{rcases o6 with o6|o6;{rcases n7 with n7|n7;{exact jf14 Yr2 18 hc b5 D p V x u j N f w.1 h c n7 o6};{exact jf17 Ysh 22 hc a6 D p V x u I j a9 f B E h b1 S c n7}};{rcases c1 with c1|c1;{exact jf15 YrY 27 hc a6 p u I j f B w.1 E h c1 b9 g0 S c};{exact FQ.f2 YrP 1 x c1 o6}}}}}}
          {rcases c0 with c0|c0;{exact jf15 YrY 28 hc q D p c3 a0 n f a3 c0 w.1 E y L S c};{rcases M with M|M;{exact jf1 YrN 1 w.1 M};{rcases Q with Q|Q;{rcases a2 with a2|a2;{rcases F with F|F;{exact jf16 Yr5 25 hc q a6 p c3 a0 n O u b6 f a3 c0 F Q E a2};{exact jf16 Yr5 26 hc q a6 p c3 a0 n O u b6 f a3 c0 F Q E a2}};{exact FQ.f9 Ysp 12 b0 N w.1 L M a2 a5}};{rcases g2 with g2|g2;{rcases f2 with f2|f2;{exact jf13 Yr7 30 q a6 b5 n O b6 N c0 w.1 w.2 a5 g2 f2};{rcases g1 with g1|g1;{exact FQ.f5 Ysx 2 b5 D p V g1 f2};{rcases b9 with b9|b9;{exact FQ.f2 YrP 0 p b9 g1};{rcases h8 with h8|h8;{rcases a1 with a1|a1;{exact jf16 Yr5 27 hc q b5 D p V x n u N f a3 c0 Q.1 E b1 a1};{exact jf17 Ysh 23 hc a6 D a0 I a9 f a3 B c0 Q.1 w.1 w.2 b9 a1 S f2 h8}};{exact jf16 Yr5 28 hc q a6 b5 x n N f a3 c0 Q.1 w.2 b1 y a5 b9 h8}}}}};{exact jf16 Yr5 29 hc q p c3 a0 n k5 b0 f a3 Q.1 E y M S g2}}}}}
    {rcases c2 with c2|c2;{rcases b9 with b9|b9;{exact jf14 Yr2 19 hc G b5 D p V a0 n u j a7 a8 b9 c2 c};{rcases z with z|z|z;{exact jf17 Ysh 24 hc G q D K n u a4 I j a7 a8 P z L b9 c2 c};{rcases F with F|F;{exact jf17 Ysh 25 hc G q D p K n u a4 j a8 P z F L b9 c2 c};{exact jf16 Yr5 30 hc G q K a0 d8 n u a4 j a8 P z F b9 c2 c}};{exact jf15 YrY 29 hc G q V n u a4 j a7 e3 a8 P z b9 c2 c}}};{exact jf14 Yr2 20 hc r G K a0 e2 n d5 j a8 N P L a5 c2}}
   ·rcases b2 with b2|b2
    ·rcases e0 with e0|e0
     ·rcases c with c|c|c
      ·rcases w with w|w|w
       {rcases U with U|U;{rcases c2 with c2|c2;{rcases B with B|B;{rcases b4 with b4|b4;{rcases e4 with e4|e4;{rcases e6 with e6|e6;{exact jf14 Yr2 21 q D p K V n a4 b6 B w L b2 e4 e6 U};{exact jf15 YrY 30 q D n a4 b0 f B w y L e6 U c2 c}};{rcases A with A|A|A;{exact FQ.f8 Ysm 9 j f A e0 b4 e4 c2 c};{rcases d9 with d9|d9;{exact jf17 Ysh 26 hc G q n j e3 d1 f B w A e0 b4 e4 d9 c};{rcases c1 with c1|c1;{exact FQ.f4 Yso 8 q e3 w c1 d9};{exact FQ.f2 YrP 1 x c1 U}}};{exact FQ.f8 Ysm 10 b7 j A e0 b4 e4 c}}};{rcases e6 with e6|e6;{exact jf15 YrY 31 q D p K V n a4 b6 B w b4 L b2 e6 U c};{exact jf15 YrY 30 q D n a4 b0 f B w y L e6 U c2 c}}};{exact FQ.f8 Ysm 11 q n a4 f B w U c2 c}};{exact jf16 Yr5 31 hc r G K c3 n d5 a7 e3 a8 N d1 P L b2 a5 c2}};{rcases F with F|F;{rcases z with z|z|z;{exact jf17 Ysh 27 hc r G q D p K x O a4 a8 P f z L b2 U c};{exact jf18 YrV 20 hc r G q D p K n O a4 a8 P f z F L b2 U c};{exact jf16 Yr9 0 hc r G q p V x n O a4 a8 f z F b2 U c}};{exact jf15 Yr3 0 hc r G p K V x n a8 d1 P f F b2 U c}}}
       {rcases c5 with c5|c5;{exact jf15 Yr3 1 hc G q a6 V n O a7 e3 a8 P f w.2 b2 c5 c};{rcases U with U|U;{rcases c2 with c2|c2;{rcases b4 with b4|b4;{rcases S with S|S;{rcases B with B|B;{rcases e4 with e4|e4;{exact jf13 Yr7 31 r q D b7 K V n a4 B L b2 e4 U c5};{rcases c1 with c1|c1;{rcases A with A|A|A;{exact FQ.f8 Ysm 12 j f w.1 A b4 e4 c2 c};{exact jf14 Yr2 22 hc n O j e3 f B w.2 A b4 c1 c5 c};{exact FQ.f8 Ysm 13 b7 j w.1 A b4 e4 c}};{exact FQ.f2 YrP 1 x c1 U}}};{exact FQ.f8 Ysm 8 q n a4 f B U c2 S c}};{rcases z with z|z|z;{exact jf17 Ysh 28 hc G q D b7 K V x O a4 a8 f z L b2 S c5 c};{exact jf18 YrV 21 hc G q D b7 K x n O a4 a7 a8 f z L b2 S c5 c};{exact jf17 Ysh 29 hc G q D b7 K V x n a4 j a8 f z L S c5 c}}};{rcases z with z|z|z;{exact jf13 Ysv 0 r q D b7 K V a4 z b4 L b2 U c5 c};{exact jf14 Yr2 23 r q D K V n a4 a7 z b4 L b2 U c5 c};{exact jf14 Yr2 24 r q D b7 K V n a4 z b4 L b2 U c5 c}}};{exact jf16 Yr9 1 hc r G b7 K a0 e2 n a7 N d1 P L b2 a5 c2 c5}};{rcases z with z|z|z;{exact jf17 Ysh 30 hc r G q D K x O a4 a8 P f z w.2 L b2 U c};{rcases a3 with a3|a3;{exact jf15 Yr3 2 hc r q x n O a4 a7 c6 f a3 z w.2 b2 U c};{exact jf15 Yr3 3 hc r q x n O a4 a7 c6 f a3 z w.2 b2 U c}};{exact jf16 Yr9 2 hc r G q V x n O a4 c6 a8 f z w.2 b2 U c}}}}
       ·exact jf1 YrN 1 w.1 e0
      ·exact FQ.f4 Yso 2 O e0 y c
      {rcases c2 with c2|c2;{rcases A with A|A|A;{exact FQ.f12 Ysi 19 hc r p V x n u j a7 i6 A c2 c};{rcases z with z|z|z;{rcases w with w|w|w;{exact jf14 Yr2 25 hc q p x O u a4 j P z w A c2 c};{exact jf15 Yr3 4 hc q x n O u a4 j a7 e3 P z w.2 A c2 c};{exact jf1 YrN 1 w.1 e0}};{exact jf15 Yr3 5 hc r q p x n O u a4 j a7 P z A c2 c};{exact jf17 Ysh 31 hc G q V d8 n u a4 j a7 a8 d1 P z A e0 c2 c}};{exact jf14 Yr2 26 hc D p x d8 n u j a7 P A e0 L c2 c}};{exact jf17 YrZ 0 hc r G a0 e2 n d5 a7 a8 N d1 P e0 y L a5 c2 c}}
     ·rcases b4 with b4|b4
      ·rcases c with c|c|c
       ·rcases S with S|S
        ·rcases U with U|U
         ·rcases d7 with d7|d7
          {rcases c2 with c2|c2;{exact FQ.f8 Ysm 14 G V d5 d3 d2 U c2 S d7};{exact jf15 Yr3 6 hc r G b5 n d5 a7 e3 a8 N d1 P b2 a5 c2 d7}}
          ·rcases M with M|M
           {rcases l5 with l5|l5;{rcases e1 with e1|e1;{rcases B with B|B;{rcases A with A|A|A;{rcases e4 with e4|e4;{rcases e6 with e6|e6;{exact jf14 Yr2 27 q D p K V n a4 b6 B L b2 e4 e6 U S};{exact jf13 Ysv 1 q D K n a4 b0 B L b2 e6 U S e1 d7}};{exact FQ.f6 Ysk 9 j A b4 M e4 e1}};{rcases c5 with c5|c5;{exact FQ.f11 Ysr 13 p V n j B A b4 U S e1 c5};{rcases d9 with d9|d9;{exact jf18 YrV 22 hc G D K n j e3 a9 d1 f B A b4 L S l5 c5 d9 c};{rcases c1 with c1|c1;{exact FQ.f3 Ysw 1 e3 c1 S d9};{exact FQ.f2 YrP 1 x c1 U}}}};{exact jf14 Yr2 28 q D K V n d5 a4 j B A L U S c}};{exact FQ.f6 Ysk 10 q n a4 B U S e1}};{exact jf16 Yr9 3 hc r G K d5 O e3 N d1 P f L b2 a5 e1 c d7}};{rcases f8 with f8|f8;{exact jf13 Ysv 2 hc r G D p K V x e3 a8 N L l5 f8};{rcases i8 with i8|i8;{exact FQ.f11 Ysr 14 r D p K V j N L U l5 i8};{rcases c0 with c0|c0;{rcases c1 with c1|c1;{rcases h with h|h|h;{exact FQ.f3 Ysw 2 j h d7 f8};{exact jf14 Yr2 29 hc r D p K e3 N c0 h b4 L c1 l5 i8};{exact FQ.f7 Ysl 9 K u j h U S d7 f8}};{exact FQ.f2 YrP 1 x c1 U}};{exact FQ.f6 Ysk 11 K n c0 U S d7 f8}}}}}
           {rcases A with A|A|A;{exact jf16 Yr9 4 hc r G K j e3 N d1 P f A b4 L M a5 c d7};{rcases c2 with c2|c2;{rcases B with B|B;{rcases d9 with d9|d9;{exact jf15 Yr3 7 hc G n j e3 d1 f B A b4 M S d9 c};{rcases c1 with c1|c1;{exact FQ.f3 Ysw 1 e3 c1 S d9};{exact FQ.f2 YrP 1 x c1 U}}};{exact FQ.f8 Ysm 8 q n a4 f B U c2 S c}};{exact jf14 Yr2 30 hc r G K j e3 a8 N d1 P L M a5 c2 d7}};{exact FQ.f7 Ysl 2 b7 j A b4 M c}}
         {rcases l6 with l6|l6;{rcases z with z|z|z;{exact jf17 YrZ 1 hc r G q D p K x O a4 a8 f z L b2 U l6 c};{exact jf18 YrV 23 hc r G q D p K x n O a4 a7 a8 f z L b2 l6 c};{exact jf16 Yr9 5 hc r G q p V x n O a4 a8 f z b2 U l6 c}};{exact jf16 Yr9 6 hc r G D p K x n O a7 a8 d1 f L b2 U l6}}
        {rcases g1 with g1|g1;{exact jf16 Yr9 7 hc G D p V a0 e2 d8 n O a7 a8 f L b2 g1 c};{rcases w with w|w|w;{exact FQ.f2 YrP 3 q w S};{rcases z with z|z|z;{exact jf17 YrZ 2 hc G q D K V O a4 e3 a8 P f z w.2 L b2 S c};{exact jf18 YrV 24 hc G q D K a0 n O a4 a7 a8 P f z w.2 L b2 S c};{exact jf18 YrV 25 hc G q D K V n O a4 e3 a8 P f z w.2 L b2 S c}};{rcases z with z|z|z;{exact jf16 Yr9 8 hc G q D p V x a4 j a8 f z w.1 L g1 S c};{exact jf17 YrZ 3 hc G q D p n a4 j a7 a8 P f z w.1 L g1 S c};{exact jf17 YrZ 4 hc G q D p V x n a4 j a8 P f z w.1 L S c}}}}
       {rcases z with z|z|z;{exact jf17 YrZ 5 hc G D p V O u I a8 N P f z y L b2 a5 c};{rcases F with F|F;{rcases a3 with a3|a3;{exact jf15 Yr3 8 hc D V O u j d3 c6 N f a3 y b4 L a5 c};{exact jf18 YrV 26 hc q D p V O u I c6 N f a3 z F y L b2 a5 c}};{exact jf17 YrZ 6 hc G D p V n O u a8 N P f F y L b2 a5 c}};{exact jf18 YrV 27 hc G D p V n O u I a8 N P f z y L b2 a5 c}}
       {rcases a2 with a2|a2;{rcases g1 with g1|g1;{exact jf16 Yr9 9 hc G q a6 V a0 n u j a7 d3 a8 b6 b4 a2 g1 c};{rcases z with z|z|z;{rcases w with w|w|w;{exact jf17 YrZ 7 hc G q p V e2 n u a4 j a8 b6 P z w b4 a2 c};{exact jf17 YrZ 8 hc G q V O u a4 e3 a8 b6 P z w.1 w.2 y b2 a2 c};{exact jf18 YrV 28 hc G q D p V u a4 j a8 b6 P z w.1 b4 L a2 g1 c}};{exact jf17 YrZ 9 hc G q p n O u a4 j a7 a8 b6 d1 P z b2 a2 c};{exact jf17 YrZ 10 hc G q p V n u a4 j a7 a8 b6 P z b4 a2 g1 c}}};{rcases c2 with c2|c2;{rcases z with z|z|z;{exact jf19 Yst 5 hc G q D p K u a4 a8 b0 N P z y L b2 a2 a5 c2 c};{rcases F with F|F;{exact FQ.f20 Ytm 0 hc G q D p K n u a4 a8 b0 N P z F L b2 a2 a5 c2 c};{exact jf18 YrV 29 hc G q p K n a4 a7 a8 b0 P z F e0 y b4 a2 c2 c}};{exact jf19 Yst 6 hc G q D p V n u a4 a7 a8 b0 P z y L b2 a2 c2 c}};{exact jf16 Yr9 10 hc G K e2 n d5 i6 c6 a8 N d1 P d2 L b2 a5 c2}}}
      ·rcases b1 with b1|b1
       ·rcases c with c|c|c
        {rcases B with B|B;{rcases U with U|U;{rcases w with w|w|w;{rcases d7 with d7|d7;{exact jf15 Yr3 9 q p K V n a4 N B w b4 L b2 a5 U c d7};{rcases e6 with e6|e6;{exact jf15 YrY 31 q D p K V n a4 b6 B w b4 L b2 e6 U c};{exact jf14 Yr2 31 r q D K n a4 b0 B b4 L b2 e6 U c d7}}};{exact jf19 Yst 7 hc G q D K V n a4 c6 a8 N f B w.2 b4 L b2 a5 U c};{exact jf14 Ysn 0 q D V n a4 a7 d3 B w.1 b4 L b2 U c}};{exact jf18 YrV 30 hc r G q D p K x n a4 a8 f B b1 b4 L b2 U c}};{exact jf19 Yst 8 hc r G q p d8 n a4 a7 a8 N P f B b1 b4 L b2 a5 c}}
        {rcases z with z|z|z;{exact jf17 YrZ 11 hc G D V O u I d3 a8 N P f z y L b2 a5 c};{rcases F with F|F;{rcases a3 with a3|a3;{exact jf18 YrV 31 hc q D V x O u I j d3 N f a3 z F y L a5 c};{exact jf18 YrW 0 hc q D p V x O u I N f a3 z F y L b2 a5 c}};{exact jf17 YrZ 6 hc G D p V n O u a8 N P f F y L b2 a5 c}};{exact jf18 YrV 27 hc G D p V n O u I a8 N P f z y L b2 a5 c}}
        {rcases M with M|M;{rcases w with w|w|w;{rcases a2 with a2|a2;{rcases a3 with a3|a3;{exact jf16 Yr9 11 hc q p K V n u j a7 d3 c6 b6 a3 w b4 a2 c};{exact jf16 Yr9 12 hc q p K V n u a7 c6 b6 P a3 w b4 b2 a2 c}};{rcases c2 with c2|c2;{rcases a3 with a3|a3;{exact jf15 Yr3 10 hc r p x n u i6 b0 a3 b1 y b2 M a2 c2 c};{exact jf15 Yr3 11 hc r p K x n u a7 b0 a3 b1 b4 b2 a2 c2 c}};{exact jf16 Yr9 13 hc r G K V e2 n d5 a7 a8 N d1 P L b2 a5 c2}}};{rcases a3 with a3|a3;{exact jf15 Yr3 12 hc r G e2 n u j a7 c6 d1 a3 w.1 w.2 b1 y c};{exact jf14 Ysn 1 hc K e2 n u a7 c6 P a3 w.2 b1 b4 b2 c}};{exact jf1 YrN 1 w.1 M}};{exact jf16 Yr9 14 hc G q a6 K e2 d8 n u a7 a8 P b1 b4 b2 M c}}
       {rcases c with c|c|c;{rcases d7 with d7|d7;{exact jf18 YrW 1 hc G q D p V e2 a7 a8 N P f b1 b4 L b2 a5 c d7};{rcases B with B|B;{rcases U with U|U;{rcases e6 with e6|e6;{exact jf15 Yr3 13 q D p K V n a4 b6 B b1 b4 L b2 e6 U c};{exact jf14 Yr2 31 r q D K n a4 b0 B b4 L b2 e6 U c d7}};{exact jf18 YrW 2 hc r G q D p x n a4 a8 P f B b1 b4 L b2 U c}};{exact jf19 Yst 9 hc r G q p n a4 a7 a8 N P f B b1 b4 L b2 a5 c d7}}};{rcases z with z|z|z;{exact jf17 YrZ 11 hc G D V O u I d3 a8 N P f z y L b2 a5 c};{rcases F with F|F;{rcases a3 with a3|a3;{exact jf18 YrV 31 hc q D V x O u I j d3 N f a3 z F y L a5 c};{exact jf18 YrW 0 hc q D p V x O u I N f a3 z F y L b2 a5 c}};{exact jf17 YrZ 6 hc G D p V n O u a8 N P f F y L b2 a5 c}};{exact jf18 YrV 27 hc G D p V n O u I a8 N P f z y L b2 a5 c}};{rcases w with w|w|w;{rcases c2 with c2|c2;{rcases a3 with a3|a3;{exact jf15 Yr3 14 hc r q p V x n u a7 i6 a3 b1 b4 b2 c2 c};{exact jf15 Yr3 15 hc q p x n u a7 c6 P a3 w b1 b4 b2 c2 c}};{exact jf17 YrZ 12 hc G q b7 K e2 n d5 a7 N d1 P d2 w L b2 a5 c2}};{rcases a3 with a3|a3;{exact jf17 YrZ 13 hc r G K e2 n u j a7 c6 N d1 a3 w.2 y L a5 c};{exact jf16 Yr9 15 hc K x n u a7 e3 c6 N P a3 w.2 b4 L b2 a5 c}};{exact jf17 YrZ 14 hc r G D p V n u a7 a8 N P w.1 b4 L b2 a5 c}}}
    ·rcases c with c|c|c
     {rcases B with B|B;{rcases U with U|U;{rcases w with w|w|w;{rcases d7 with d7|d7;{exact jf14 Ysn 2 q p V d8 a4 N B w L b2 a5 c d7};{rcases k6 with k6|k6;{exact jf14 Ysn 3 q D p K V n a4 N B w L b2 U c k6};{exact jf14 Ysn 4 r q D p K n a4 a9 B L b2 U c d7 k6}}};{exact jf18 YrW 3 hc G q D K V n a4 c6 a8 N f B w.2 L b2 a5 U c};{exact jf13 Ysv 3 q D V n a4 a7 d3 B w.1 L b2 U c}};{exact jf17 YrZ 15 hc r G q D p K x n a4 a8 P f B L b2 U c}};{exact jf18 YrW 4 hc r G q p K d8 n a4 a7 a8 N P f B L b2 a5 c}}
     {rcases z with z|z|z;{exact jf17 YrZ 16 hc G D V O u I d3 a8 N P f z y L b2 a5 c};{rcases F with F|F;{rcases a3 with a3|a3;{exact jf18 YrV 31 hc q D V x O u I j d3 N f a3 z F y L a5 c};{exact jf18 YrW 5 hc q D p V x O u I N f a3 z F y L b2 a5 c}};{exact jf17 YrZ 17 hc G D p V n O u a8 N P f F y L b2 a5 c}};{exact jf18 YrW 6 hc G D p V n O u I a8 N P f z y L b2 a5 c}}
     {rcases w with w|w|w;{rcases c2 with c2|c2;{rcases z with z|z|z;{rcases A with A|A|A;{exact jf14 Ysn 5 hc q p x n u a4 j a7 P z w A c2 c};{exact jf14 Yr2 25 hc q p x O u a4 j P z w A c2 c};{exact jf14 Ysn 6 hc q p x n u a4 j a7 P z w A c2 c}};{rcases A with A|A|A;{exact FQ.f12 Ysi 20 hc r p x n u j i6 c6 A c2 c};{exact jf15 Yr3 5 hc r q p x n O u a4 j a7 P z A c2 c};{exact jf14 Ysn 7 hc q p x n u a4 j a7 P z w A c2 c}};{rcases A with A|A|A;{exact jf14 Ysn 8 hc r q p V x n u a4 j a7 z A c2 c};{exact jf15 Yr3 16 hc q p V n O u a4 j a7 P z w A c2 c};{exact jf14 Ysn 9 hc q p n u a4 j a7 c6 P z w A c2 c}}};{exact jf17 YrZ 18 hc G e2 n d5 j a7 N d1 P d2 y L a5 c2 c}};{rcases a3 with a3|a3;{exact jf17 YrZ 19 hc r G K n u j a7 e3 c6 N d1 a3 w.2 y L a5 c};{exact jf15 Yr3 17 hc K x n u a7 i6 c6 N P a3 w.2 L b2 a5 c}};{exact jf16 Yr9 16 hc r G D p V n u a7 a8 N P w.1 L b2 a5 c}}
  ·rcases b8 with b8|b8
   {rcases F with F|F;{rcases z with z|z|z;{exact jf17 YrZ 20 hc r G q p K c3 a4 I j a9 P d2 f z L a5 b8};{exact jf18 YrW 7 hc r G q p K c3 u I j a9 P d2 f z F L a5 b8};{exact jf16 Yr9 17 hc r G c3 V n I j d3 a8 a9 P f z F a5 b8}};{rcases y with y|y;{rcases z with z|z|z;{exact jf18 YrW 8 hc r G q p K c3 n a4 I j a8 a9 P f z F a5 b8};{rcases h8 with h8|h8;{exact jf17 YrZ 21 hc r a6 p K c3 d4 I j a7 a9 P f z F a5 b8 h8};{rcases b1 with b1|b1;{rcases e8 with e8|e8|e8;{exact jf14 Ysn 10 hc r q c3 d4 n j a7 d3 P f F b1 h8 e8};{rcases k8 with k8|k8;{exact jf18 YrW 9 hc G a6 p u I j a7 a8 a9 P f z F y a5 b8 k8 e8};{exact jf15 Yr3 18 hc G q c3 V n u j a7 d3 a8 P f F y k8}};{exact jf16 Yr9 18 hc r G c3 n u j a7 d3 a8 a9 P F b1 a5 b8 e8}};{rcases e0 with e0|e0;{exact jf17 YrZ 22 hc r G q b7 c3 a0 u j a9 d2 f F b1 e0 a5 b8 h8};{rcases e8 with e8|e8|e8;{exact jf17 YrZ 23 hc G q V a0 n j c6 a9 d2 f F e0 a5 b8 h8 e8};{rcases k8 with k8|k8;{exact jf18 YrW 10 hc G p V n u I j a8 a9 P f z F b1 a5 b8 k8 e8};{exact jf15 Yr3 19 hc G q c3 V a0 n u j a8 P f F e0 y k8}};{exact jf15 Yr3 20 hc G q c3 V n u j a7 a8 P d2 F e0 h8 e8}}}}};{exact jf15 Yr3 21 hc r c3 V d4 n I j a7 k5 a9 P f z a5 b8}};{exact jf17 YrZ 24 hc r G c3 V d8 n O d3 a9 d1 P f F y a5 b8}}}
   ·rcases c5 with c5|c5
    ·rcases h5 with h5|h5
     ·rcases b2 with b2|b2
      ·rcases y with y|y
       {rcases c with c|c|c;{rcases b4 with b4|b4;{rcases f3 with f3|f3;{exact jf16 Yr9 19 hc r G D a0 n d5 a7 a9 d1 d2 f b4 f3 a5 c5 c};{exact jf16 Yr9 20 hc r G D p a0 n d5 a7 a9 d2 f b2 f3 a5 c5 c}};{exact jf17 YrZ 25 hc r G D p K a0 n d5 a7 a9 d2 f b4 b2 a5 c5 c}};{rcases z with z|z|z;{exact jf16 Yr9 21 hc r G D V O I d3 k5 c6 a8 f z y L b2 c};{rcases E with E|E;{rcases w with w|w|w;{exact jf19 Yst 10 hc r G D V O I d3 c6 a8 a9 f z w E y L b2 a5 c};{exact FQ.f6 Ysk 12 O w.1 y b2 c};{rcases f2 with f2|f2;{exact jf18 YrW 11 hc r G a6 D a0 O I d3 d2 f z w.2 E y L b2 c f2};{rcases a3 with a3|a3;{exact jf15 Yr3 22 hc r p a0 n O u I c6 f a3 z E b2 c f2};{exact jf15 Yr3 23 hc r a6 p x O u I c6 f a3 z E b2 c}}}};{rcases c1 with c1|c1;{exact FQ.f7 Ysl 10 q D c3 d4 n E c1 b8};{rcases F with F|F;{exact jf16 Yr9 22 hc r q D a0 n O u d3 P f F E y L b2 c1};{exact jf15 Yr3 24 hc r q V a0 n O d3 P f F E y b2 c1 c}}}};{exact jf18 YrW 12 hc r G D V n O I d3 a9 P d2 f z y L b2 a5 c}};{rcases f7 with f7|f7;{exact jf17 YrZ 26 hc r G D a0 n d5 a7 e3 a9 d1 d2 y b2 a5 f7 c5 c};{rcases M with M|M;{exact jf1 YrN 0 M f7};{exact jf17 YrZ 27 hc G D d4 n d5 u a7 a9 d1 P d2 L M a5 f7 b8 c}}}}
       ·rcases e5 with e5|e5
        {rcases c with c|c|c;{exact jf17 YrZ 28 hc r G D p n O j a7 b6 a9 d1 P f a5 e5 c5 c};{rcases z with z|z|z;{exact jf18 YrW 13 hc r G D p O I a8 b6 a9 P f z y L b2 a5 e5 c};{rcases E with E|E;{rcases a3 with a3|a3;{exact jf18 YrW 14 hc r a6 D p O u I c6 b6 f a3 z E y L b2 e5 c};{exact jf15 Yr3 23 hc r a6 p x O u I c6 f a3 z E b2 c}};{rcases F with F|F;{exact jf18 YrW 15 hc r G q D p n O u a8 b6 P f F E y L b2 e5};{exact jf17 YrZ 29 hc r G q p V n O a8 b6 P f F E y b2 e5 c}}};{exact jf18 YrW 16 hc r G D V n O I c6 a8 b6 a9 P f z b2 a5 e5 c}};{exact jf17 YrZ 30 hc r G D p n u j a7 b6 a9 d1 P b2 a5 e5 c5 c}}
        ·rcases b4 with b4|b4
         {rcases M with M|M;{rcases c with c|c|c;{rcases f3 with f3|f3;{exact jf16 Yr9 23 hc G D n d5 i6 c6 b0 d1 P f b4 f3 e5 b8 c5 c};{exact jf16 Yr9 20 hc r G D p a0 n d5 a7 a9 d2 f b2 f3 a5 c5 c}};{exact FQ.f4 Yso 4 O y M c};{exact jf17 YrZ 31 hc r G D a0 n d5 a7 e3 a9 d1 d2 y b4 M a5 c5 c}};{rcases c with c|c|c;{exact jf16 Yr9 24 hc G D V a0 b0 a9 d1 d2 f b4 M a5 e5 b8 c5 c};{rcases z with z|z|z;{exact jf16 Yr9 25 hc r G D c3 V O I d3 a8 P f z y L b2 c};{rcases E with E|E;{rcases f2 with f2|f2;{exact jf18 YrW 17 hc r G a6 D V a0 O I d3 d2 f z E y L b2 c f2};{exact jf17 Ysj 0 hc r G D V d3 a8 b0 a9 P f y b4 L M a5 e5 f2}};{rcases c1 with c1|c1;{exact FQ.f7 Ysl 10 q D c3 d4 n E c1 b8};{exact jf14 Ysn 11 hc r G V d4 a0 u d3 b0 d2 f b4 M c1 e5}}};{exact jf18 YrW 18 hc r G D V n O I d3 a9 P d2 f z y L b2 a5 c}};{exact jf16 Yr9 26 hc G D a0 n u a7 c6 b0 d1 d2 b4 M e5 b8 c5 c}}}
         {rcases c with c|c|c;{exact jf17 Ysj 1 hc r G D p K n d5 a7 a9 P d2 f b4 L b2 a5 c};{rcases z with z|z|z;{exact jf16 Yr9 27 hc r G D c3 V O I d3 P d2 f z y L b2 c};{rcases E with E|E;{rcases w with w|w|w;{exact jf19 Yst 11 hc r G D V O I d3 a9 P d2 f z w E y L b2 a5 c};{exact FQ.f4 Yso 2 O w.1 y c};{rcases h with h|h|h;{rcases d9 with d9|d9;{exact jf17 Ysj 2 hc r a6 D O u I d3 f z w.2 E h y L b2 d9 c};{exact jf18 YrW 19 hc a6 D p a0 I c6 b0 f z E h y L b2 e5 b8 d9 c}};{exact jf17 Ysj 3 hc a6 D p d5 O u I d3 c6 b0 f z E h e5 b8 c};{exact jf18 YrW 20 hc a6 D p d5 O u I d3 c6 b0 f z E h y e5 b8 c}}};{rcases c8 with c8|c8;{exact jf15 Yr3 25 q D p a0 n c6 b0 E y L e5 b8 c8 c};{rcases a3 with a3|a3;{exact FQ.f12 Ysi 21 hc r p c3 V d4 n u j a7 f a3 c8};{exact jf14 Ysn 12 hc r c3 V d4 n u a7 d3 b0 f a3 b2 e5 c8}}}};{exact jf18 YrW 18 hc r G D V n O I d3 a9 P d2 f z y L b2 a5 c}};{rcases M with M|M;{exact jf18 YrW 21 hc r G D d4 n d5 O a7 b0 a9 P d2 y M a5 e5 c};{exact jf17 Ysj 4 hc G D p d4 n d5 u a7 b0 a9 d1 P M a5 e5 b8 c}}}
      ·rcases f8 with f8|f8
       ·rcases e5 with e5|e5
        {rcases c with c|c|c;{exact jf18 YrW 22 hc r G D p K n O a7 b6 a9 P d2 f b2 a5 e5 c5 c};{rcases z with z|z|z;{exact jf17 Ysj 5 hc r G D p O I b6 a9 d1 P f z a5 e5 c5 c f8};{rcases a3 with a3|a3;{rcases y with y|y;{exact jf15 Yr3 26 hc r D p a0 O u b6 f a3 y L e5 c5 c f8};{rcases F with F|F;{exact jf16 Yr9 28 hc r q p a0 O u I j b6 f a3 z F e5 c5 c};{exact jf17 Ysj 6 hc r D p a0 n O b6 a9 f a3 F y b2 a5 e5 c f8}}};{rcases y with y|y;{exact jf15 Yr3 27 hc r D p a0 O u b6 f a3 y L e5 c5 c f8};{rcases F with F|F;{exact jf16 Yr9 29 hc r q p a0 O u I b6 f a3 z F e5 c5 c f8};{exact jf17 Ysj 7 hc r D p a0 n O b6 a9 f a3 F y b2 a5 e5 c f8}}}};{exact jf18 YrW 23 hc r G D n O I c6 a8 b6 a9 P f z a5 e5 c5 c f8}};{exact jf17 Ysj 8 hc r G D p n O u a7 a8 b6 a9 P a5 e5 c5 c f8}}
        ·rcases y with y|y
         {rcases c with c|c|c;{exact jf16 Yr9 30 hc r G D p K n d5 a7 a9 P d2 f L b2 a5 c};{rcases e6 with e6|e6;{rcases z with z|z|z;{exact jf17 Ysj 9 hc r G D V O I d3 a8 b6 a9 P f z e6 a5 c f8};{rcases a3 with a3|a3;{rcases E with E|E;{rcases U with U|U;{exact jf14 Ysn 13 hc G D a0 d5 a8 b6 a9 d1 d2 e6 a5 U b8 c5};{exact jf15 Yr3 28 hc r a6 p u I c6 f a3 z E e6 U e5 c f8}};{exact jf17 Ysj 10 hc r q D V n O d3 c6 b6 f a3 E y L e6 c f8}};{exact FQ.f4 Yso 9 d5 a3 e6 e5 f8}};{exact jf18 YrW 24 hc r G D V n O I d3 b6 a9 P d2 f z e6 a5 c f8}};{rcases M with M|M;{rcases f0 with f0|f0;{exact jf17 Ysj 11 hc r G D K d4 d5 a8 b6 a9 P f y a5 c f8 f0};{exact FQ.f10 Ysq 14 p c3 b0 f y M h5 c5 c f0}};{exact jf15 Yr3 29 hc r D c3 d4 d5 b0 P f y L M e6 h5 e5 c}}};{rcases p3 with p3|p3;{exact jf17 Ysj 12 hc r D p d4 n d5 u a7 b6 a9 P b2 a5 c f8 p3};{exact jf16 Yr9 31 hc D p K c3 d4 n a7 b0 P y h5 b8 c5 c p3}}}
         {rcases c with c|c|c;{exact jf16 Ysu 0 hc r G D p K a0 n d5 a7 a9 d2 f L b2 a5 c};{rcases z with z|z|z;{exact jf16 Ysu 1 hc r G D V a0 O I d3 P d2 f z y L b2 c};{rcases E with E|E;{rcases w with w|w|w;{exact jf19 Yst 12 hc r G D V O I d3 a9 P d2 f z w E y L b2 a5 c};{exact FQ.f4 Yso 2 O w.1 y c};{rcases h with h|h|h;{rcases d9 with d9|d9;{exact jf17 Ysj 13 hc r a6 D O u I d3 f z w.2 E h y L b2 d9 c};{exact jf18 YrW 25 hc a6 D p a0 I c6 b0 f z E h y L b2 e5 b8 d9 c}};{exact jf17 Ysj 3 hc a6 D p d5 O u I d3 c6 b0 f z E h e5 b8 c};{exact jf18 YrW 20 hc a6 D p d5 O u I d3 c6 b0 f z E h y e5 b8 c}}};{rcases e6 with e6|e6;{rcases F with F|F;{exact jf17 Ysj 14 hc G q D V n O u d3 b6 P d2 f F E e6 b8 f8};{exact jf17 Ysj 15 hc G q D c3 V n O d3 P d2 f F E y b8 c f8}};{exact jf17 Ysj 16 hc r G D p c3 a0 n a7 b0 d2 f y L b2 e6 e5 c}}};{exact jf18 YrW 26 hc r G D V n O I d3 a9 P d2 f z y L b2 a5 c}};{rcases M with M|M;{exact jf18 YrW 21 hc r G D d4 n d5 O a7 b0 a9 P d2 y M a5 e5 c};{exact jf17 Ysj 4 hc G D p d4 n d5 u a7 b0 a9 d1 P M a5 e5 b8 c}}}
       ·rcases c with c|c|c
        ·exact jf16 Ysu 2 hc r G D p K d8 n a7 a8 a9 P f b2 a5 c f8
        ·rcases U with U|U
         ·exact FQ.f12 Ysi 22 hc G D a0 d5 j a9 d2 h5 a5 U b8 f8
         ·rcases z with z|z|z
          ·exact jf16 Ysu 3 hc r G D p K I a8 a9 P f z b2 a5 U c f8
          ·rcases E with E|E
           {rcases w with w|w|w;{exact jf18 YrW 27 hc r G D p K I a8 a9 P f z w E b2 a5 U c5 c};{exact jf18 YrW 28 hc r G D d8 I a8 a9 P f z w.1 w.2 E b2 a5 U c5 c};{rcases c4 with c4|c4;{exact jf14 Ysn 14 hc r a6 p u I j c6 f z E U c4 c f8};{rcases h with h|h|h;{exact jf1 YrN 0 h c4};{exact jf17 Ysj 17 hc r a6 D p x O I j c6 a9 f z E h a5 c4 c};{rcases M with M|M;{exact jf1 YrN 1 w.1 M};{rcases f4 with f4|f4;{exact FQ.f2 YrP 9 w.1 M f4};{exact jf18 YrW 29 hc r a6 D p x O I j c6 a9 f z E h f4 a5 c4 c}}}}}}
           {rcases e8 with e8|e8|e8;{rcases b3 with b3|b3;{rcases h7 with h7|h7;{rcases k3 with k3|k3;{exact FQ.f3 Ysw 3 D d3 b8 k3};{rcases g7 with g7|g7;{rcases y with y|y;{rcases m8 with m8|m8;{exact jf18 YrW 30 hc r q D V n O j c6 b6 a9 f E y a5 g7 c k3 m8};{rcases M with M|M;{exact FQ.f12 Ysi 23 hc r p c3 a0 j f y M g7 c h7 k3};{rcases F with F|F;{exact jf17 Ysj 18 hc q D p n b0 P f F E b2 M b8 g7 h7 k3 m8 e8};{exact jf15 Yr3 30 hc r b7 c3 n c6 b0 f F y M g7 c h7 k3 m8}}}};{rcases F with F|F;{exact jf16 Ysu 4 hc q D n O c6 f F E y b2 b8 g7 f8 h7 k3 e8};{exact jf15 Yr3 31 hc r q V n O c6 f F E y b2 g7 c h7 k3}}};{rcases h with h|h|h;{exact FQ.f6 Ysk 13 r D c3 a9 h a5 g7};{exact FQ.f9 Ysp 13 D n O a7 a9 h a5 g7};{rcases f7 with f7|f7;{exact jf14 Ysn 15 G q D p d4 d8 I a8 z E h f7 b8 c5 g7};{rcases F with F|F;{exact jf13 Ysv 4 G q D n d2 f F E h b3 f7 b8 c5 g7};{exact jf15 Yss 0 hc D V n c6 a9 f F h b2 a5 f7 b8 g7 k3 e8}}}}}};{exact FQ.f12 Ysi 24 hc r p K c3 d4 P f b2 U c5 h7 e8}};{exact jf13 Ysv 5 hc D p c3 d4 n u j a7 P b3 b8 c5 e8}};{rcases M with M|M;{exact jf16 Ysu 5 hc q D p c3 d4 d8 u I j P f z M b8 c5 e8};{rcases a3 with a3|a3;{exact FQ.f12 Ysi 25 hc r p c3 a0 n u j a7 d3 f a3 e8};{exact jf15 Yss 1 hc G D p a0 n u a7 d1 P f a3 M b8 c5 e8}}};{exact jf13 Ysv 6 hc D p c3 d4 n u j a7 P b8 c5 c e8}}
          ·exact jf17 Ysj 19 hc r G D V d8 n I d3 a8 a9 P f z b2 a5 U c
        ·exact jf15 Yss 2 hc r D p K d4 n u j a7 a9 P b2 a5 c f8
     ·exact FQ.f12 Ysi 26 hc r G D K c3 d5 j a8 P L h5 c5
    ·rcases c with c|c|c
     {rcases h with h|h|h;{exact jf15 Yss 3 hc r D K a0 e2 n j a7 a9 f h L a5 c5 c};{exact jf16 Ysu 6 hc r D K a0 n d5 O j a7 a9 f h L a5 c5 c};{exact jf15 Yss 4 hc r D K a0 n d5 j a7 a9 f h L a5 c5 c}}
     ·rcases c4 with c4|c4
      {rcases y with y|y;{exact jf13 Ysv 7 hc r D c3 a0 u j f y L c4 c5 c};{exact jf15 Yss 5 hc r D b7 a0 n O u j a7 f y L c4 c5 c}}
      ·rcases U with U|U
       ·exact jf13 Ysv 8 hc G D K a0 j a9 d2 L a5 U c4 b8 c5
       ·rcases z with z|z|z
        ·exact jf16 Ysu 7 hc r G D p K I j a8 a9 P f z L a5 U c
        ·rcases E with E|E
         {rcases h with h|h|h;{exact jf1 YrN 0 h c4};{exact jf17 Ysj 20 hc r a6 D p x O I j a9 f z E h a5 c4 c5 c};{rcases c7 with c7|c7;{rcases y with y|y;{rcases i0 with i0|i0;{exact jf17 Ysj 21 hc r a6 D p K x I j a9 f z E h a5 c5 c i0};{rcases f4 with f4|f4;{rcases c9 with c9|c9;{rcases b3 with b3|b3;{rcases M with M|M;{rcases w with w|w|w;{exact FQ.f10 Ysq 15 r D I a9 z w E U c7 c i0};{rcases g4 with g4|g4;{exact jf17 Ysj 22 hc r D b7 K a0 I j a9 f z E h L c7 c g4 i0};{rcases f0 with f0|f0;{exact jf18 YrW 31 a6 D b7 I j b6 a9 P z w.1 E y c7 c9 c i0 f0};{exact jf15 Yss 6 r a6 D n b0 a9 w.1 w.2 E y c7 c g4 i0 f0}}};{exact jf1 YrN 1 w.1 M}};{exact jf19 Yst 13 r G a6 D b7 I j a9 d1 z E y L M b3 f4 c7 c9 c i0}};{exact jf16 Ysu 8 hc r D p K a0 n u I j a9 P z E h b3 i0}};{exact FQ.f6 Ysk 14 r D d4 a9 a5 c9 i0}};{exact FQ.f12 Ysi 27 r a6 D O u I a9 z E h f4 c4 i0}}};{exact jf18 Ytl 0 hc r a6 D x O I j a9 f z E h y L a5 c4 c5 c}};{exact jf15 Yss 7 hc r a6 p K a0 u I j P f z E h U c7}}}
         {rcases h with h|h|h;{exact jf1 YrN 0 h c4};{rcases F with F|F;{exact jf15 Yss 8 hc q D p x n O u j f F E h c4 b8 c5};{rcases b1 with b1|b1;{exact jf15 Yss 9 hc r q b7 x n O u j f F E h b1 c5};{exact jf15 Yss 10 hc r q b7 n O u j c6 f F E h b1 c4 c5}}};{rcases c8 with c8|c8;{exact FQ.f7 Ysl 11 q D x a0 n E b8 c8};{rcases F with F|F;{exact jf16 Ysu 9 hc r G q p K c3 d4 u I j d2 f z F h c8};{rcases y with y|y;{rcases c0 with c0|c0;{exact jf13 Ysv 9 hc r p K c3 d4 n u f c0 F h y c8};{rcases b1 with b1|b1;{rcases e8 with e8|e8|e8;{exact jf16 Ysu 10 hc r q D b7 n j a9 f F E h b1 a5 c5 c8 e8};{exact jf13 Ysv 10 hc b7 n u c6 f c0 F h b1 c5 e8};{exact jf14 Ysn 16 hc r G d4 d8 n u j a8 F y c5 c8 c e8}};{rcases M with M|M;{exact jf16 Ysu 11 hc r G q b7 d4 u I j d2 f z F b1 M c8};{rcases h8 with h8|h8;{rcases e8 with e8|e8|e8;{exact jf14 Ysn 17 hc r q b7 d4 n j f F E h b1 c5 c8 e8};{exact jf17 Ysj 23 hc r G n u I d1 f z c0 h b1 M c5 c8 h8 e8};{exact jf15 Yss 11 hc r G q b7 d4 n u j a8 F b1 c5 c8 h8 e8}};{rcases e8 with e8|e8|e8;{exact jf14 Ysn 18 hc r q b7 c3 n j f F h b1 c5 c8 h8 e8};{exact jf17 Ysj 24 hc G q D b7 n u j d1 P f F b1 y M b8 c5 e8};{exact jf15 Yss 12 hc r G q b7 c3 d4 n u j a8 F b1 c5 c8 e8}}}}}};{exact jf15 Yss 13 hc r q b7 V n O j f F E h y c5 c8 c}}}}}
        ·exact jf16 Ysu 12 hc r G D b7 n I j a8 a9 P f z a5 U c5 c
     {rcases h with h|h|h;{exact jf15 Yss 14 hc r D K a0 e2 n u j a7 a9 h L a5 c5 c};{exact jf17 Ysj 25 hc r G D K a0 e2 n O u a7 a9 d1 h L a5 c5 c};{exact jf15 Yss 15 hc r D p K a0 n u j a7 a9 h a5 c5 c}}
