import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
private def aL:Int:=0x5b9631c4f4ea6d
private def aM:Int:=91128805141810176
private def aF:Int:=-199749888
private def aC:Int:=18188928
private def aD:Int:=73084032
open ProximityPrize.SubmissionBinaryLower.uiD
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private def Ja:FQ.R:=.eq QH Qdv
private def Bf:FQ.R:=.le Q5 (.k 1109)
private def Jw:FQ.R:=.eq Wym Qdv
private def Y2:FQ.R:=.le Qdv QI
private def Y3:FQ.R:=.eq QI QkV
private def JB:FQ.R:=.le WkX QF
private def JC:FQ.R:=.ge (.mul 2 (.sub QhR XK)) (.add (.mul 3 Xkj) QF)
private def JE:FQ.R:=.le Qdv QJ
private def JF:FQ.R:=.le Qdv Q9
private def JG:FQ.R:=.le Q3 (.k 852)
private def Jk:FQ.R:=.ge Zx9 (.add (.mul 3 WyJ) Q9)
private def Jl:FQ.R:=.le Xhj Q9
private def Jm:FQ.R:=.eq QI Qdv
private def JH:FQ.R:=.le ZfB QW
private def JI:FQ.R:=.le ZfB Q1
private def JJ:FQ.R:=.le Zn (.sub (.add Qe6 QH) VK)
private def JK:FQ.R:=.eq Q3 (.sub (.add VE QF) Q9)
private def JL:FQ.R:=.ge (.mul 2 (.sub QmV VE)) ZTz
private def JM:FQ.R:=.le Q3 (.k 1108)
private def Y4:FQ.R:=.le Q9 (.k 255)
private def JS:FQ.R:=.le Zhd Xin
private def YX:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 0x1d12b16f66bcb800 WN) (.mul 0x1d12b16f66bcb800 QI)) (.mul (-0x51db202b8b5d7800) QJ)) (.mul 0x11f65f4417a29734 QH)) (.mul 0x16f730d1ae0c24cc WD)) (.mul (-0x28ed9015c5aebc00) QF)) (.mul (-0xb1c522b4f1a20cc) WO)) (.mul 0xc1572fc7e34c58 QQ)) (.mul 83740001551829165 Q8)) (.mul 0xd505aea3faf748 Q4)) Qn
private def Y5:FQ.R:=.le Wyw Q8
private def JX:FQ.R:=.le ZU Wyw
private def Yx:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 0x19faaaf40790d800 WN) (.mul (-0x48e0fc32a9905800) QJ)) (.mul 0x101149e59988beb0 QH)) (.mul 0x145f3433bb3f6d50 WD)) (.mul (-0x24707e1954c82c00) QF)) (.mul (-0x9e9610e6e081950) WO)) (.mul 0xa92e262af7553d QQ)) (.mul 0x53ae992a69baa00 Q8)) (.mul 73755347806292022 Q4)) (.mul 0xbdf2ed63c630d0 QS)) Qn
private def Ym:FQ.R:=.le Wyw Q4
private def YG:FQ.R:=.le ZxA QS
private def YK:FQ.R:=.le (.mul (-8) Qdv) QS
private def YY:FQ.R:=.le XJi QS
private def Yg:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 0x1d12b16f66bcb800 WN) (.mul 0x1d12b16f66bcb800 QI)) (.mul (-0x51db202b8b5d7800) QJ)) (.mul 0x11f65f4417a29734 QH)) (.mul 0x16f730d1ae0c24cc WD)) (.mul (-0x28ed9015c5aebc00) QF)) (.mul (-0xb1c522b4f1a20cc) WO)) (.mul 0xc1572fc7e34c58 QQ)) (.mul 0x12c7851f1ffa7800 QF)) (.mul (-0xc23377d9bc5d43c) Q8)) (.mul 83740001551829165 Q4)) (.mul 0xd505aea3faf748 QS)) Qn
private def JY:FQ.R:=.le (.add XJi QpX) QS
private def YC:FQ.R:=.le Qdv Q8
private def Yk:FQ.R:=.le (.sub Q8 Qdv) QQ
private def JZ:FQ.R:=.le (.sub QpX (.mul 15 Qdv)) QS
private def J0:FQ.R:=.le WRk ZU
private def Yq:FQ.R:=.eq Q8 Qdv
private def YM:FQ.R:=.le Wln Q4
private def YL:FQ.R:=.le (.mul 9 Qdv) QS
private def Jo:FQ.R:=.le (.mul 2 (.add (.k 357) Q1)) Qaq
private def YZ:FQ.R:=.le XhN QS
private def Y0:FQ.R:=.le (.add (.k 852) Q1) QH
private def Y6:FQ.R:=.eq Q8 QW6
private def Yz:FQ.R:=.le Zxz QS
private def Yv:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 118392192 WN) XKe) (.mul (-291022848) QJ)) (.mul 65975904 QH)) (.mul 79535520 WD)) (.mul (-145511424) QF)) (.mul (-52416288) WO)) (.mul 8885753 QQ)) (.mul 13559616 Q8)) (.mul 3732075 Q4)) (.mul 2061747 QS)) Qn
private def Yc:FQ.R:=.le QD0 Q4
private def Yf:FQ.R:=.le QD0 QS
private def Yj:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 0x19faaaf40790d800 WN) (.mul (-0x48e0fc32a9905800) QJ)) (.mul 0x101149e59988beb0 QH)) (.mul 0x145f3433bb3f6d50 WD)) (.mul (-0x24707e1954c82c00) QF)) (.mul (-0x9e9610e6e081950) WO)) (.mul 0xa92e262af7553d QQ)) (.mul 0x10fc1e14972b7800 QF)) (.mul 0x53ae992a69baa00 Q8)) (.mul (-0xac36b19b339bed0) Q4)) (.mul 73755347806292022 QS)) (.mul 0xbdf2ed63c630d0 QP)) Qn
private def Yr:FQ.R:=.le Wyw QS
private def J3:FQ.R:=.le (.add XJi QpX) QP
private def Yy:FQ.R:=.le Qdv Q4
private def YQ:FQ.R:=.le XJi QP
private def Ys:FQ.R:=.le (.sub Q4 Qdv) QQ
private def YA:FQ.R:=.eq Q4 Qdv
private def J4:FQ.R:=.le (.sub QpX (.mul 15 Qdv)) QP
private def YR:FQ.R:=.le ZxA QP
private def YS:FQ.R:=.le (.mul 9 Qdv) QP
private def J5:FQ.R:=.le (.mul (-5) Qdv) QS
private def Y7:FQ.R:=.le (.sub QP Qdv) Q4
private def Y8:FQ.R:=.le Qvl Q4
private def J6:FQ.R:=.le QP QW6
private def J7:FQ.R:=.le QP (.sub Qfu Qdv)
private def J8:FQ.R:=.le Qvl Q8
private def YT:FQ.R:=.eq Q8 Qvl
private def Yi:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 118392192 WN) XKe) (.mul (-291022848) QJ)) (.mul 65975904 QH)) (.mul 79535520 WD)) (.mul (-145511424) QF)) (.mul (-52416288) WO)) (.mul 8885753 QQ)) (.mul 97389952 QF)) (.mul 13559616 Q8)) (.mul (-29729969) Q4)) (.mul 3732075 QS)) (.mul 2061747 QP)) Qn
private def Yo:FQ.R:=.le QkV QS
private def YU:FQ.R:=.eq Q4 Qvl
private def Jb:FQ.R:=.eq Q4 QW6
private def J9:FQ.R:=.le QK Qdv
private def Ba:FQ.R:=.le (.mul (-5) Qdv) QP
private def Jp:FQ.R:=.le (.sub QK Qdv) QS
private def Bb:FQ.R:=.le Qvl QP
private def Bc:FQ.R:=.le QK Qvl
private def Bd:FQ.R:=.le QK (.sub Qft Qdv)
private def Jq:FQ.R:=.le Wx7 QP
private def YI:FQ.R:=.le Zxz QP
private def Jr:FQ.R:=.le (.sub QK Qdv) Q4
private def Yl:FQ.R:=.eq Q9 (.sub (.add XL QK) QW)
private def YB:FQ.R:=.ge Zya (.add (.mul 3 (.sub QK Q5)) QF)
private def Be:FQ.R:=.le QBs QP
private def Js:FQ.R:=.le (.sub QK QhC) QS
private def Yt:FQ.R:=.le QK XjN
private def Jd:FQ.R:=.le (.sub QT Qdv) QS
private def YF:FQ.R:=.le (.sub QT QhC) QS
private abbrev aP:List FQ.C:=[_c [Vi,Zh] [1,1],_c [Zh,Vi] [1,1]]
private theorem aq:ucx.ucv 1 aP=true:=by decide +kernel
private abbrev aQ:List FQ.C:=[_c [Vi,QbV,Qgx] [1,1,1],_c [Wkv,WP,Vi] [1,2,1],_c [Vi,WP,Wkv] [1,2,1]]
private theorem aG:ucx.ucv 2 aQ=true:=by decide +kernel
private abbrev aR:List FQ.C:=[_c [.le QiB Qdv,.le Qvl QiB] [1,1],_c [XM,QbV,VsR,Qr] [2,3,1,1]]
private theorem aJ:ucx.ucv 3 aR=true:=by decide +kernel
private abbrev aS:List FQ.C:=[_c [QLD,Qr,Xo,.le Zn (.sub (.add Qhn QJ) Vp),XM] [2,1,3,1,2],_c [W9,WP,WqA,.le Zn (.sub ZTA XK),We0] [3,1,2,1,2]]
private theorem aN:ucx.ucv 4 aS=true:=by decide +kernel
private abbrev aT:List FQ.C:=[_c [Qa,.le QI (.k 682),.eq QJ (.sub W2a QI),.le Qn (.sub (.add WyC QW) Q5),ZdR,.le XKq WRS] [2,4,-1,1,2,1],_c [.le (.add (.k 682) Q1) Q5,WP,.eq QJ (.sub ZwS Q5),Ja,.le QW (.k 853),.eq (.mul 4 (.add QD9 QJ)) Wgd] [8,4,4,8,4,-1],_c [VsJ,Wz,Xej,.le Q5 (.k 682),.eq QI (.sub ZTv Q5),.le XKq Xj9] [1,2,2,4,-1,1],_c [Bf,.le (.add (.k 682) Q1) QI,Qr,Ja,.eq QW (.sub (.add XK QJ) QI),.le Wge (.mul 4 XIR)] [4,8,4,8,4,1],_c [Ww4,.le QJ (.k 116),.eq (.mul 4 (.add Xj9 QI)) QkV,Qkr,Wfd,.eq QI (.sub ZTv QJ)] [2,10,1,-6,12,-6]]
private theorem aH:ucx.ucv 5 aT=true:=by decide +kernel
private abbrev aU:List FQ.C:=[_c [Xei,Jw,.le WyI (.mul 2 (.k 563)),ZdV,Qd4,VaW,Vd] [12,1,10,2,10,6,-6],_c [Qa,Xn,Qj,.ge ZUU (.add ZU9 Q3),Xej,We,.le QL1 Xim] [3,3,3,1,4,5,6],_c [Qa,XFZ,XGx,Xo,Vd,ZH] [1,1,1,2,-3,1],_c [VtB,Qi,ZvZ,Qc3,ZH,Qkr] [1,1,1,2,-3,1],_c [Ww4,Vbz,.le Q5 Zn,Qw,Vd,.le WQA QH,.eq Q5 ZWe] [1,1,3,1,-1,1,-1],_c [Ww4,QY,.eq QI (.sub (.add XK QJ) QW),We,ZdR,.le WD Xin,.eq XiS WRk] [2,-6,-6,10,12,10,1],_c [Xei,Qk,Xd4,Wz,.le WD Xim,.ge (.mul 2 (.sub Qe6 VK)) (.add (.mul 3 Qhe) Q3),We] [4,3,3,3,6,1,5],_c [Xei,Zu4,ZSx,ZdK,.ge (.mul 2 (.sub Qg4 VK)) (.add XKY QH),Xo,Qi] [4,3,6,3,1,5,3],_c [Qmn,WPt,XGy,Xd7,ZH] [-5,1,1,1,1],_c [Zvx,ZH,ZvZ,XE9,Qkr] [1,-5,1,1,1],_c [QJo,ZRd,Qj,Qi,Y2,Qd4,.le Zhb Xim] [1,3,3,3,4,5,6],_c [W9,QsL,.le QNF (.mul 2 (.k 1023)),Qw,Vmj,XEr,Qj] [5,3,6,3,1,-4,3],_c [W9,Qax,.le QUU Wli,Vnt,QPj,.eq QW (.sub (.add XT QI) QJ),.eq (.mul 4 (.add Q7o QW)) Qwa] [10,-6,10,2,12,-6,1],_c [Qa,Qk,.ge (.mul 2 (.sub Qg4 XK)) (.add XKY Q3),We,.eq QH QkV,.le Xke W2T,W0U] [3,3,1,5,-4,6,3],_c [Xe,Vox,Qw,Qk,ZQx,Xo,QlY] [3,6,3,3,-4,5,1],_c [Qmn,QbV,Qj,.le QH (.sub XgP QoX),.le (.sub (.add (.add (.sub Z9 QH) Q1) QI) Q3) (.sub (.add Qje Q5) VE),Vd] [-3,2,1,1,1,1],_c [QJo,.le Q5 (.k 257),ZRd,Q6h,Qi,Y3,Xd5] [1,6,2,3,3,-4,1]]
private theorem ap:ucx.ucv 6 aU=true:=by decide +kernel
private abbrev aV:List FQ.C:=[_c [Xe,WqA,Qk,Qq8,Qw,VaZ,Vao,VcU] [2,1,7,1,1,1,-1,3],_c [Qq7,.le (.mul 2 (.add (.k 357) Q1)) QSB,Qj,.le QH (.k 664),Xn,JB,Qa,.eq QD5 WRk] [4,4,4,12,8,4,28,-1],_c [.le Q5 (.k 853),WP,WpM,Ja,Qo,JC,.eq (.mul 4 (.add Xka QJ)) Wgd] [12,12,12,8,4,4,-3],_c [Qmn,Xn,QY,.eq QH (.sub XgP Q3),Xej,.le QH (.sub (.add XT QI) QoX),.le QSB WQ5,Qh] [-5,1,-1,-1,2,1,3,3],_c [Bf,WP,WpM,Ja,Qo,JC,.le Wge (.mul 4 (.add Xka QJ))] [12,12,12,8,4,4,3],_c [QA3,ZdK,QY,Vd,Y2,.le Q5 (.sub ZwT QbQ),.le WyJ WQ5,Qh] [-1,1,-1,-5,2,1,3,3],_c [.le WN Qvl,Xd4,ZH,Vme,Qkr,QbV,.eq QF QW6,Vpd] [3,1,-1,-1,-5,3,-2,1],_c [Qmn,Xn,QY,.le QjD QhC,.eq Q3 (.sub (.add V5 QJ) QH),W0x,Qd4,.le Q3 (.sub ZwS QoX)] [-5,1,-1,3,-1,-2,3,1],_c [Wj9,.le QNF W2T,.eq QW (.sub W2c QH),.ge (.mul 2 (.sub Qhn XT)) (.add (.mul 3 Zhi) Q5),Qo,ZQx,.le QW (.sub (.add XK QJ) Qfn),W9] [12,51,-3,7,24,-34,3,80]]
private theorem aw:ucx.ucv 7 aV=true:=by decide +kernel
private abbrev aW:List FQ.C:=[_c [WE7,WwF,Qw,Q2r,Qo,ZdF,Wz,.eq XLd XhN,JE] [5,-1,2,6,14,2,1,1,2],_c [Qa,Qk,W0T,.eq Qqq (.mul 1 Qdv),Qo,Qf9,ZuM,Zun,JF] [14,1,6,1,2,5,2,-1,2],_c [Qa,Qnf,W0A,W0V,W1r,W1M,W1C] [3,2,1,3,2,1,1],_c [Qa,Qnf,JG,Jk,XEm,WwY,Jl,.eq XiU Wgd] [12,12,12,4,8,8,4,-3],_c [Zvx,WkI,.eq QI (.sub Zfc Q5),Qo,.ge (.mul 2 (.sub QgN XT)) (.add (.mul 3 WRT) QJ),.le ZfF QJ,ZSz] [2,1,2,3,1,3,1],_c [QJo,ZRd,.le QF (.k 852),XEu,Jm,Qi,Xd5,.eq (.mul 4 (.add QL2 Q9)) Wgd] [4,8,12,12,8,12,4,-3],_c [Xei,QsL,QCl,.le WD WQ5,Qj,.ge (.mul 2 (.sub Qe6 VK)) (.add (.mul 3 Xkn) Q3),.le (.add QJ QmV) QF,.le (.sub QH VS) QJX,We] [8,6,9,12,12,2,6,9,10],_c [QJo,JG,Vap,Jm,QM,JH,JI,.eq (.mul 4 Zft) Wgd] [4,12,12,8,12,4,8,-3],_c [Zh,.le QI (.k 853),XEm,Qb2,JJ,JK,JL,.eq (.mul 4 (.add (.sub QI Q9) Q3)) Wgd] [28,36,24,4,4,36,12,-9],_c [QJo,JM,Vap,Jm,QM,JH,JI,.le Wge (.mul 4 Zft)] [4,12,12,8,12,4,8,3],_c [Zh,.le QI (.k 1109),XEm,Qb2,JJ,JK,JL,.le Wge (.mul 4 (.add (.sub QI Q9) Q3))] [28,36,24,4,4,36,12,9],_c [Qa,Qnf,.le QH (.add Q1 QL1),Jk,.le (.sub (.add XgU Q9) QH) Qn,Jl,.le QL1 Qi4] [3,2,1,1,2,3,1],_c [Qa,Qnf,JM,Jk,XEm,WwY,Jl,.le Wge XiU] [12,12,12,4,8,8,4,3],_c [Qa,WPt,ZeI,XEo,XEv,XFa,WPI] [3,2,1,2,1,3,1],_c [Qa,Xn,.le QJ (.k 1108),.ge ZUU (.add XiC QF),Vmb,.eq Q9 (.sub WGi QH),JB,.le Wge (.mul 4 (.add Qid Q9))] [12,8,12,4,8,12,4,3],_c [WE7,WwF,Qw,Q2r,Qo,ZdF,Wz,XEi,WaV] [5,-1,2,6,14,2,1,1,2],_c [Qa,Qk,W0T,Zue,Qo,Qf9,ZuM,Zun,QuO] [14,1,6,1,2,5,2,-1,2],_c [Xfr,Qnf,Q2r,Qo,Wz,Va2,QM,WaV,X97] [20,-4,24,56,4,8,8,8,-1],_c [Wj9,VmK,ZeI,W9,.eq QH (.sub Zfd Q9),.ge (.mul 2 (.sub QmV V5)) (.add (.mul 3 W3B) Q5),WP,WPI,W0x] [3,12,6,7,12,2,3,6,16],_c [Qq8,.ge ZUU XIt,Qxh,VoG,W1q,VcQ,Qk] [3,1,2,1,2,1,3],_c [QJo,WwJ,Qo,.le (.add QH QF) QW,.le (.add QH QF) Q1,Y3,Y4,.eq (.mul 4 (.add Zhk Q3)) W2L] [4,12,12,4,8,8,12,-3],_c [Qq8,.le (.sub (.add (.add QUS Q1) QJ) Q3) Qn,.eq QW (.sub ZTx QH),VcQ,.ge (.mul 2 (.sub Qhn V5)) XIt,VoG,Qk] [3,2,2,1,1,1,3],_c [QA3,Y3,.le WQA QF,.ge (.mul 2 (.sub Qhn Vp)) (.add XKZ QF),Qi,ZdK,Y4,.eq (.mul 4 (.add Zzj Q5)) W2L] [12,8,4,4,12,8,12,-3]]
private theorem am:ucx.ucv 8 aW=true:=by decide +kernel
private abbrev aX:List FQ.C:=[_c [Qa,Jw,Qd4,.le (.add (.sub QoX QhR) QF) WbU,QM,.le Q3c Q1,Qo,.le Zfe Zxg,.le WyI (.mul 2 (.k 562)),.le Qdv QQ] [14,1,10,2,6,6,2,6,10,12],_c [Xe,Qk,XdZ,We,Qo,.eq QW (.sub W2d QQ),Qj,JF,.le ZWh (.mul 2 (.k 357)),.eq WRi WRk] [6,14,2,10,6,-6,2,12,10,1],_c [Qa,WP,Qj,.le QjD Xin,QMW,QZv,.le ZfD (.add (.add (.sub (.sub (.add XMb Qje) QoX) QJ) Q9) QI),.le QQ (.k 665)] [4,4,2,1,-1,2,1,2],_c [QA3,Qw,QD,.le QF (.k 665),QM,Y2,JS,.le (.add QQ Q9) (.add (.add (.sub (.sub (.add (.sub V5 Q5) QhR) Qcr) Q9) QJ) Q3)] [-1,4,4,2,2,2,1,1],_c [Qq7,QWf,Xn,Qj,Vnq,.le WlF Xin,Qcu,WO1,Qa,.eq WRh WRk] [2,-6,6,2,12,10,10,6,14,1],_c [W9,Qnf,.le XgW (.sub Vc QI),.le QD9 Xin,QM,.le Xjv XLO,JE,Qi,.eq (.mul 4 (.add Q0t QI)) WRk] [7,-3,2,1,2,3,6,5,1],_c [QA3,.le (.add (.sub Qcr QhR) QF) (.sub VS Q5),Y2,Q6h,Qw,JS,.le QDZ Q1,Qcu,Qo,.eq (.mul 4 (.add Zzj Q5)) WRk] [-6,2,12,6,14,10,6,10,2,1],_c [Qa,Qnf,Q2r,Qo,Wz,.le (.add (.sub Qea QhR) Q5) XMa,.le Zhf Zx6,WaV,Qcu,.eq (.mul 4 (.add Wb0 QI)) Qwa] [2,-6,6,14,6,2,10,12,10,1],_c [.le Q5 (.k 102),.le Zx4 WN,WjS,Qi,Qw,Qo,.le (.add (.sub Qea QmV) Q3) (.sub Vc QJ),Wp6,.le ZfF QI,.eq XLe Qwa] [16,6,-6,2,6,14,2,12,6,1]]
private theorem aB:ucx.ucv 9 aX=true:=by decide +kernel
private abbrev aY:List FQ.C:=[_c [YX,Wr,Qu,Qz,Qc,Qi,Qg,Qe] [1,-0x11f65f4417a29734,QoF,QzS,QyN,QzS,Qu7,QuE],_c [YX,Qi,Qc,Qu,Qz,Y5,.le ZxA Q4,QnA] [1,QzS,QyN,QoF,QzS,Qu7,QuE,XkN],_c [YX,Qi,Qc,Qu,Qz,Y5,.le (.mul (-8) Qdv) Q4,QK2] [1,QzS,QyN,QoF,QzS,Qu7,QuE,XkN],_c [YX,Qi,Qc,Qu,Qz,Y5,.le XJi Q4,XFK] [1,QzS,QyN,QoF,QzS,Qu7,QuE,X0w],_c [YX,QC,WQ,Qc,Qa,WY,WK,Y5,W1g,Qt,JX] [3,Vvz,Wnv,WmK,X6B,0x3a2562decd797000,QoF,QQy,QSW,0x67dea83b6195400,0x9bc31797eb66a11]]
private theorem aI:ucx.ucv 11 aY=true:=by decide +kernel
private abbrev aZ:List FQ.C:=[_c [Yx,Qf,Qc,Qb,Qj,Qz,WfD,Wr,Qe,Qd,QC,X7] [1,Wi0,Qth,Q0N,Q0N,XRR,0xde3cd3953cbf200,ZPG,Qq3,Qrn,Q0N,XRR],_c [Yx,Wr,QC,Q6,Qz,Qc,Qb,Qf,Qi,Qe,Qd,QtG] [1,ZPG,Q0N,Wi0,WvZ,Qth,Q0N,Wi0,Xpc,Qq3,Qrn,Qp5],_c [Yx,Qp,Q6,Qc,Qf,Qj,Wr,Qs,Qe,Qd,Qlm] [1,0x33f555e80f21b000,WVu,Qth,Qo1,0x52ff058583d4b800,-0x101149e59988beb0,Qp5,Qq3,Qrn,0x33f555e80f21b000],_c [Yx,Wr,Qr,Qz,Qc,Qb,Qg3,Qdc,Qg,Q6,Qe,Qd] [1,Vrh,ZpN,Qp5,Qth,Qo1,Qo1,Qo1,Qp5,0x1f359486ae2c8200,Qq3,Qrn],_c [Yx,Qdc,Zv,Wr,Qc,Qb,Qr,Qdx,Qs,Qe,Qd] [1,Qo1,WVu,Vrh,Qth,Qo1,ZaS,WvZ,Qp5,Qq3,Qrn],_c [Yx,QC,Qw,Qc,Qb,Qu,Qp,Qs,Ym,YG,Qj,QnA] [1,WvZ,WvZ,Qth,Qo1,Qo1,XPS,Qp5,Qq3,Qrn,ZoL,XkL],_c [Yx,QC,Qw,Qc,Qb,Qu,Qp,Qs,Ym,YK,Qj,QK2] [1,WvZ,WvZ,Qth,Qo1,Qo1,XPS,Qp5,Qq3,Qrn,ZoL,XkL],_c [Yx,QC,Qw,Qc,Qb,Qu,Qp,Qs,Ym,YY,Qj,XFK] [1,WvZ,WvZ,Qth,Qo1,Qo1,XPS,Qp5,Qq3,Qrn,ZoL,Znx],_c [Yx,Qj,QC,WQ,Qc,Qb,WY,Qs,Ym,QPs,JX] [1,XPS,WVu,WvZ,Qth,Qo1,Qo1,Qp5,Qq3,Qrn,0x2ddf444c37d48e4],_c [Yg,Qa,QNm,Qh,Z1,Qf,Qc,Qk,Qp,Qt,Ym,JY,YC] [1,0x34851cf4b0c8c0e4,0xcfaeca1fe488d6c,QVd,0x19b2877c88b91bbc,81080167653869932,QyN,81080167653869932,0x41800996af114e50,QzS,Qu7,QuE,0xdd2a1c660cb469c],_c [Yg,Qf,QnA,Qp,Qa,Qc,Qk,Qh,QNm,Qt,Ym,YY,YC] [3,QoF,76720917621009049,XA6,QoF,WmK,QoF,Zqa,Vq8,Wnv,QQy,QSW,Vrg],_c [Yg,Qf,Qq,Qh,WaL,Qv6,Qk,Yk,Qa,Qt,Qe,JZ,WPc] [3,QoF,XA6,0x81aa733cd3811bac,0x1e7dac7907eb2c54,VqM,QoF,WmK,XA6,Wnv,QQy,QSW,0x66ca1df222e46ef],_c [Yg,ZJ,Qq,Qh,WaL,Qv6,Yk,Qa,Qt,Ym,JZ,XFK] [1,QoF,WX3,Vvs,ZIM,Zcj,QyN,Vln,QzS,Qu7,QuE,0x6fca8dcf1d98ba5],_c [Yg,ZJ,Qq,Qh,WaL,Qv6,Yk,Qt,Qa,Ym,YG,J0] [1,QoF,WX3,Vvs,ZIM,Zcj,QyN,QzS,Vln,Qu7,QuE,X0w],_c [Yg,ZJ,Qq,Qh,WaL,Qv6,Qt,Yk,Qa,Ym,YY,QNk] [1,QoF,WX3,Vvs,ZIM,Zcj,QzS,QyN,Vln,Qu7,QuE,X0w],_c [Yg,Q6,Qr,Zh,Qy,Yq,Qk,Qf,QD,Qb2,Yk,YM,YL] [1,QVd,0x28ae6eea70547800,XnL,0xd125db0857e0cc,Zcj,X7Y,X7Y,QzS,XnL,QyN,Qu7,QuE],_c [Yg,Qy,Qr,Qh,Yq,Qa,Wm,Yk,YM,Qe0,YL] [1,Vrl,WoW,X7Y,Zcj,XQY,QzS,QyN,Qu7,QoF,QuE],_c [Yg,Q6,Qdc,QD,Qq,Yq,Qh,Qy,Yk,YM,XM,YL] [1,QzS,QoF,QzS,WoW,Zcj,0x5c264c7bd21fb800,Vrl,QyN,Qu7,Vrk,QuE],_c [Yg,WK,Qy,Qh,Yq,Qt,Qp,Yk,YM,Xq,Qaj,YL] [1,QoF,Vrl,QVd,Zcj,WX3,QzS,QyN,Qu7,QzS,Vrk,QuE],_c [Yg,VZ,Qh,Yq,Qy,QY,Qt,Qa,Yk,YM,QkC,YL] [1,QzS,X7Y,Zcj,Vrl,WX3,QzS,QoF,QyN,Qu7,QoF,QuE],_c [Yg,Jo,XM,Yk,Qq,Yq,.le (.add (.k 664) Q1) QH,QD,Qh,Ym,YZ,Zc9] [1,QzS,Vrk,QyN,WoW,Zcj,QoF,QzS,0x5c264c7bd21fb800,Qu7,QuE,Vvi],_c [Yg,We,Yq,VnC,Qk,Qh,Yk,Qr,Ym,YZ,Qf,Zc9] [3,Wnv,VqM,Vq8,QoF,XnL,WmK,0x81469ac507258800,QQy,QSW,QoF,76720917621009049],_c [Yg,Y0,XM,Yq,QWz,QPc,Qh,QD,Qe,YG,Qr,Yk] [1,QoF,QoF,Zcj,QzS,Vvi,X7Y,QzS,Qu7,QuE,WoW,QyN],_c [Yg,WjX,XM,Yq,QWz,QWe,Qh,QD,Ym,YK,Qr,Yk] [1,QoF,QoF,Zcj,QzS,Vvi,X7Y,QzS,Qu7,QuE,WoW,QyN],_c [Yg,ZSg,Qp,Qa,Yq,Qh,Yk,QA,QpO,Ym,YY,Qt] [3,ZQc,VqL,VqL,Zqo,0x313a4e1ae9521800,WmK,0x2c2c8557a0bb6600,0x89be96483e55a00,QQy,QSW,Wnv],_c [Yg,Vny,Y6,Qa,Qp,Qh,QpO,Yk,QA,Ym,Yz,Qt] [3,ZQc,Zqo,VqL,VqL,0x313a4e1ae9521800,0x89be96483e55a00,WmK,0x2c2c8557a0bb6600,QQy,QSW,Wnv],_c [Yv,Qu,Qf,Qc,Qb,Qj,Qz,WfD,Wr,Qe,Qd,QC,X7] [1,aC,33401088,Qn5,66802176,66802176,60520320,46960704,826272,QoH,Qo2,66802176,60520320],_c [Yv,XQ,Qp,Q6,Qc,Qf,Qj,Wr,Qlm,Qe,Qd,QtG] [1,aC,291351168,XoJ,Qn5,QEb,401141376,-84164832,291351168,QoH,Qo2,Qny],_c [Yv,Qdc,Wr,Qr,Qu,Qc,Qb,QC,Q6,Qe,Qd,QtG] [1,50101632,-15874272,104340096,68290560,Qn5,QEb,50101632,WKx,QoH,Qo2,Qny],_c [Yv,XQ,Qp,Q6,Qc,Qf,Qj,Wr,Qs,Qe,Qd,Qlm] [1,aC,291351168,XoJ,Qn5,QEb,401141376,-84164832,Qny,QoH,Qo2,291351168],_c [Yv,Wr,Qr,Qu,Qz,Qc,Qb,Qg3,Qdc,Qg,Q6,Qe,Qd] [1,34227360,227525760,aC,Qny,Qn5,QEb,QEb,QEb,Qny,113762880,QoH,Qo2],_c [Yv,Qdc,Zv,Qf,Wr,Qc,Qb,Qr,Qdx,Qs,Qe,Qd] [1,91108800,XoJ,9094464,43321824,Qn5,91108800,254644992,36213696,Qny,QoH,Qo2]]
private theorem aj:ucx.ucv 12 aZ=true:=by decide +kernel
private abbrev a_:List FQ.C:=[_c [Yv,QC,Qj,Qc,Qb,Qu,Qp,Qw,Qs,Yc,Ql1,Zd] [1,WKx,45964800,Qn5,QEb,Wcj,aD,WKx,Qny,QoH,Qo2,XNq],_c [Yv,QC,Qj,Qc,Qb,Qu,Qp,Qw,Qs,Yc,QjR,Qb0] [1,WKx,45964800,Qn5,QEb,Wcj,aD,WKx,Qny,QoH,Qo2,XNq],_c [Yv,QC,Qw,Qc,Qb,Qu,Qp,Qs,Yc,Qm3,Qj,QeL] [1,WKx,WKx,Qn5,QEb,Wcj,aD,Qny,QoH,Qo2,45964800,W5U],_c [Yv,Qh,QC,WQ,Qc,Qb,Qj,WY,Qs,Yc,QPs,QdG] [1,aC,127322496,WKx,Qn5,QEb,aD,Wcj,Qny,QoH,Qo2,13698639]]
private theorem aK:ucx.ucv 12 a_=true:=by decide +kernel
private abbrev b7:List FQ.C:=[_c [Yx,Wr,WPW,QC,QaB,Qp,Qc,Qb,Qa,Qs,Qe,Qd,Qye] [1,-0x2a0bf4d9a11996b0,Qo1,WVu,ZpN,WVu,Qth,Qo1,ZaS,Qp5,Qq3,Qrn,Qo1],_c [Yx,Qf,QM4,QC,Wr,Qc,Qb,Qa,QM5,Qg,Qs,Qe,Qd,Qz] [1,Wi0,0x22a38e9ab4c12000,0x22a38e9ab4c12000,0x23e40c027598f150,Qth,Q0N,Q0N,Q0N,Zjj,0x36dfa1406949e00,Qq3,Qrn,Zjj],_c [Yx,QM5,QC,Wr,Qs,Qc,Qb,Qa,Qo,Qf,Qe,Qd,QM4] [1,XRR,ZHj,0x277deaffb5a70950,Qp5,Qth,Q0N,Xpc,Zjj,Wi0,Qq3,Qrn,ZHj],_c [Yx,QM5,QC,Wr,Qc,Qb,Qu,Qo,Qs,Qe,Qd,Qf,QM4] [1,Vvy,Xql,0xb990d46e7be2950,Qth,Xql,Xpc,0x8c626ecd3814400,Qp5,Qq3,Qrn,Vfy,Xql],_c [Yx,QM5,QC,Wr,Qc,Qb,Qf,Qo,Qu,Qs,Qe,Qd,QM4] [1,Vvy,Xql,0xb990d46e7be2950,Qth,Xql,Vfy,0x8c626ecd3814400,Xpc,Qp5,Qq3,Qrn,Xql],_c [Yj,Qa,QeE,Qh,Z1,Qf,Qc,Qb,Qp,Qs,Yr,J3,Yy] [1,0x2068866251d0edc0,Vvw,ZjH,0x16f4b12ac5576950,72618266597379984,Qth,0x18f8ad0646d30870,0x44d9047ba69919c0,Qp5,Qq3,Qrn,0xc2c370c68b08850],_c [Yj,Qf,QnA,Qp,Qa,Qc,Qb,Qh,QeE,Qs,Yr,YQ,Yy] [1,Wi0,0x501f59f035f454,ZHj,Zjj,Qth,Q0N,ZjH,XRR,Qp5,Qq3,Qrn,VqJ],_c [Yj,Ys,QnA,Qq,Qs,.le (.mul 2 (.add (.k 562) Q1)) Qaq,YA,Qb,Qf,Qr,Yr,YQ,Qh] [1,Qth,0x501f59f035f454,Q0N,Qp5,XRR,Zsv,Q0N,Wi0,Xpc,Qq3,Qrn,0x11a770861d95a800],_c [Yj,Qf,Qq,Qh,WaL,QdW,Qb,Ys,Qa,Qs,Qd,J4,WPc] [1,Wi0,ZHj,0x30ad53c44046b993,0x90479d87225326d,Zsv,Q0N,Qth,Xpc,Qp5,Qq3,Qrn,0x1e9b96e3b1c9e1c],_c [Yj,ZJ,Qq,Qh,WaL,QdW,Qb,Ys,Qa,Qs,Yr,J4,XFK] [1,Qo1,ZaS,Vvt,aL,Zsv,Qo1,Qth,ZaS,Qp5,Qq3,Qrn,0x63e2b4191b4c21c],_c [Yj,ZJ,Qq,Qh,WaL,QdW,Qb,Qs,Ys,Qa,Yr,YR,J0] [1,Qo1,ZaS,Vvt,aL,Zsv,Qo1,Qp5,Qth,ZaS,Qq3,Qrn,Znx],_c [Yj,ZJ,Qq,Qh,WaL,QdW,Qb,Ys,Qa,Qs,Yr,YQ,QNk] [1,Qo1,ZaS,Vvt,aL,Zsv,Qo1,Qth,ZaS,Qp5,Qq3,Qrn,Znx],_c [Yj,Q6,Qr,Qh,Qy,YA,Qb,Qdc,Qs,Ys,WPl,YS] [1,WvZ,ZaS,Vvr,Vrh,Zsv,Qo1,Qo1,Qp5,Qth,Qq3,Qrn],_c [Yj,WK,Qy,Qh,X7,YA,Qb,Qt,Qp,Ys,WPl,Xq,Qaj,YS] [1,Qo1,Vrh,ZjH,Qp5,Zsv,Qo1,WVu,WVu,Qth,Qq3,WvZ,ZaS,Qrn],_c [Yj,VZ,Qq,Qa,Qh,YA,Qb,Qf,Qs,Ys,WPl,Qy,YS] [1,XRR,ZHj,Xpc,0x269316d0b8045000,Zsv,Q0N,Wi0,Qp5,Qth,Qq3,ZPG,Qrn],_c [Yg,V9,QUa,Qh,Qf,Qc,Qk,Qp,QdR,Qi,Ym,JY,YC] [1,947437026174555,QY0,QVd,Q3D,QyN,Q3D,QY0,QY0,Zlv,Qu7,QuE,Xc8],_c [Yg,Qf,QnA,Qh,Qp,Qc,Qk,QdR,QUa,Qi,Ym,YY,YC] [1,Q3D,XUR,QVd,QY0,QyN,Q3D,QY0,QY0,Zlv,Qu7,QuE,Xc8],_c [Yg,Qf,Qy,Qp,Qa,QIf,Qc,Qk,Qh,Qt,.le QP Qdv,J5,Y7,YC] [3,QoF,XZ4,XA6,QoF,Z3U,WmK,QoF,Zqa,Wnv,0x1cd5236ddfd307f9,QSW,QQy,Vrg],_c [Yg,Qf,Qy,Qp,Qa,QIf,Qc,Qk,Qh,Qt,W1c,.le QP Qvl,YC,Y8] [3,QoF,XZ4,XA6,QoF,Z3U,WmK,QoF,Zqa,Wnv,QSW,Z3U,Vrg,QQy],_c [Yg,Qf,Qy,Qp,Qa,J6,Qc,Qk,Qh,Qt,YC,QIf,Y7,YL] [3,QoF,XZ4,XA6,QoF,0x1cd5236ddfd307f9,WmK,QoF,Zqa,Wnv,Vrg,Z3U,QQy,QSW],_c [Yg,Qf,Qy,Qh,Qr,QIf,Yq,Qk,Qp,QD,Yk,YM,J7,YL] [3,QoF,XZ4,Zqa,Vq8,Z3U,VqM,QoF,Vq8,Wnv,WmK,QQy,Z3U,QSW],_c [Yg,Qf,Qy,Qp,QIf,Yq,Qk,Qa,Qh,Qt,Yk,YM,J7,YL] [3,QoF,XZ4,XA6,Z3U,VqM,QoF,QoF,Zqa,Wnv,WmK,QQy,Z3U,QSW],_c [Yg,Qf,Qy,Qp,QIf,Qh,Qk,Yk,Qt,.le (.add Zxz QSp) QS,Ww,Y7,Q6,J8] [3,QoF,XZ4,0x15f36cce4b92171e,0xaf9b66725c90b8f,0x3ba38951887ad18f,QoF,WmK,Wnv,QSW,0x23e14901cf5eb271,QQy,0x6ce979268a1fa71,0x9c138b31b7c9690],_c [Yg,QdR,Qf,QHU,Qh,Qc,Qk,Qp,YC,QcL,Qe,.le (.mul (-9) Qdv) QS,QK2] [1,0x3f39f8cca50ac00,0x50636c6ec159c00,0x8f9d653b6664800,0xd2c34a2ef4dfc00,QyN,0x16f9e36e58e22c00,0x15e74c34371d3c00,Xc8,VeB,Qu7,QuE,XUR],_c [Yg,Qh,QcL,QdR,Qf,Qp,Qc,Qk,YC,Qi,Ym,.le Wx7 QS,ZQs] [1,QVd,VeB,QY0,Q3D,QY0,QyN,Q3D,Xc8,Zlv,Qu7,QuE,XUR],_c [Yg,Qk,QcL,Qf,Qp,Qc,Qh,YC,QdR,Qi,Qe,Yz,Way] [1,Q3D,VeB,Q3D,QY0,QyN,QVd,Xc8,QY0,Zlv,Qu7,QuE,XUR],_c [Yg,Qh,Jo,Qq,Yq,QcL,Yk,XM,QD,Ym,YZ,Wqv,Zc9] [1,0x2200e99d04a64800,WX3,WoW,Vrb,QoF,QyN,Vrk,QzS,Qu7,QuE,QoF,XkN],_c [Yg,QHU,QcL,Qa,Qh,Jo,Qc,Qk,.le (.add (.k 665) Q1) QH,QdR,Qr,Ym,YZ,Zc9] [1,0x21dfc3203923e1e,-0x6119bbecde2ea1e,0x149ac0a75873bf88,0x12326b69db639800,0x1d5a35ac6be6de2,QyN,0x43bf86407247c3c,0x1cca589829e8e7c4,0x3f39f8cca50ac00,0x456f8fd6b2c3d388,Qu7,QuE,0x3c3fc6e065ab333],_c [Yg,QcL,Qq,Yq,VnC,QY,Qt,Qa,Yk,Ym,YZ,Qye,Zc9] [1,QoF,0x2fda368e86b73000,Vrb,WX3,QVd,QzS,0x4cece7fded73e800,QyN,Qu7,QuE,QoF,XkN],_c [Yg,W0M,QPc,Ql,QcL,Qc,Qr,Qh,QD,Qe,YG,Qa,Yk] [1,WKg,XZ5,Z7Z,XN3,ZIM,WoW,QVd,QzS,Qu7,QuE,QoF,XV3],_c [Yg,Yk,Qr,QcL,Yq,QZC,Qle,We,QpO,Qe,YG,QPc] [1,QyN,WoW,VqH,VqK,Vrn,Vrf,QzS,VqW,Qu7,QuE,XkN],_c [Yg,QcL,Qa,QdR,Qyx,Yk,Qc,Qh,W0M,Qi,Qe,YG,QPc] [1,XN3,QoF,WoW,0x4bedb0d85be47600,XV3,ZIM,QVd,WKg,0xe9b681dc43266400,Qu7,QuE,XZ5]]
private theorem ab:ucx.ucv 13 b7=true:=by decide +kernel
private abbrev ba:List FQ.C:=[_c [Yg,Qq,Qh,QcL,Yq,Qa,Yk,QZC,Qt,Qe,YG,Qye,QPc] [1,WX3,QVd,QoF,Vrb,Vln,QyN,WX3,QzS,Qu7,QuE,QoF,XkN],_c [Yg,ZQQ,QWe,Ql,QcL,Qc,Qr,Qh,QD,Ym,YK,Qa,Yk] [1,WKg,XZ5,Z7Z,XN3,ZIM,WoW,QVd,QzS,Qu7,QuE,QoF,XV3],_c [Yg,Yk,Qr,QcL,Yq,QZC,Qle,We,QpO,Ym,YK,QNk] [1,QyN,WoW,VqH,VqK,Vrn,Vrf,QzS,VqW,Qu7,QuE,X0w],_c [Yg,Qh,Qa,Yk,Qyx,QdR,Qc,ZQQ,QcL,Qi,Ym,YK,QWe] [1,QVd,QoF,XV3,0x4bedb0d85be47600,WoW,ZIM,WKg,XN3,0xe9b681dc43266400,Qu7,QuE,XZ5],_c [Yg,Qa,Yk,Qh,Yq,Qq,QcL,QZC,Qt,Ym,YK,Qye,QNk] [1,Vln,QyN,QVd,Vrb,WX3,QoF,WX3,QzS,Qu7,QuE,QoF,X0w],_c [Yg,QdR,QcL,Qp,QpE,VnS,Qk,Qh,Qf,Qi,Ym,Yz,YT] [1,QY0,VeB,QY0,-0xc1572fc7e34c58,XUR,Q3D,QVd,Q3D,Zlv,Qu7,QuE,-0xe790b732d8b601c],_c [Yg,Qf,QdR,QpE,QcL,Qp,Qk,YT,Qh,Qi,Qe,Yz,VlU] [1,Q3D,QY0,-0xc1572fc7e34c58,VeB,QY0,Q3D,-0xe790b732d8b601c,QVd,Zlv,Qu7,QuE,XUR],_c [Yg,Qp,QpE,QdR,Qr,QcL,YT,Qh,Qle,Qi,Ym,Yz,WFm] [3,Wco,XNp,Wco,0xd200c48f85425c00,X6B,Zqo,0x1f7200215ae71200,WKg,Wco,QQy,QSW,ZQc],_c [Yg,QY,QA,QpE,QcL,Qa,YT,Qh,Qt,Ym,Yz,Qye,WFm] [3,-0x460041852c6b7400,WX3,XNp,XQY,XQY,Zqo,Zqa,Wnv,QQy,QSW,XQY,ZQc],_c [Yg,QdR,QH7,Qp,VnQ,QcL,Qk,Qh,Qf,Qi,Ym,Yz,Y6] [3,0x26c861a18224dc00,QyN,0x26c861a18224dc00,0x7874c34e1ffe499,-0x26c861a18224dc00,0x2a00274fe773ac00,Zqa,0x2a00274fe773ac00,0x50c888f169988800,QQy,QSW,-0x2aa9cb29c0bed3fc],_c [Yg,Y6,Qf,Qr,Qp,QcL,Zd0,Qk,Yk,QdR,Qe,Yz,Qh,QMU] [3,0xa6fe39cbdc38fac,0x210650fc310d6400,0x59c25f451ffed000,QzS,-0xbdadea65ef20400,0x2ce12fa28fff6800,0x210650fc310d6400,WmK,QzS,QQy,QSW,0x1590f141611d6400,0x30a610b06ccc099],_c [Yg,VbC,QH7,Qp,QcL,Y6,Qq,Qa,Qt,Qe,Yz,Qye,QMU] [3,0xd200c48f85425c00,QyN,Zqa,X6B,0xd15720b5abf73404,0x8f8ea3ab94259000,0x12938d8ddb9788400,Wnv,QQy,QSW,X6B,-0xd78c77311b9f167],_c [Yg,QdR,QcL,Qp,QA,W1k,Qk,Qh,Qf,Qi,Ym,Yz,.le Wln Q8] [1,0x63c4e950d28d378,-0x63c4e950d28d378,0x63c4e950d28d378,0x85d711e5071a8aa,QyN,0x8fb2fa20bd14b9a,QVd,0x8fb2fa20bd14b9a,0x6da0d18c8887668,Qu7,QuE,0x5565ac7e8bd2b4],_c [Yv,Wr,WPW,QC,QaB,Qp,Qc,Qb,Qa,Qs,Qe,Qd,Qye] [1,-184368096,Wcj,XoJ,Zm1,XoJ,Qn5,QEb,Xu7,Qny,QoH,Qo2,Wcj],_c [Yv,Qf,QM4,QC,Wr,Qc,Qb,Qu,QM5,Qg,Qs,Qe,Qd,Qz] [5,QEb,400813056,400813056,271340064,ZKD,400813056,291351168,200406528,35392896,32405184,Zld,Zib,35392896],_c [Yv,QM5,QC,Wr,Qs,Qc,Qb,Qu,Qa,Qf,Qe,Qd,QM4] [1,54238464,108476928,96739488,Qny,Qn5,aD,37034496,35392896,WKx,QoH,Qo2,108476928],_c [Yv,QM5,QC,Wr,Qc,Qb,Qu,Qo,Qs,Qe,Qd,Qf,QM4] [1,42440832,XCR,49548960,Qn5,XCR,ZNU,11797632,Qny,QoH,Qo2,15321600,XCR],_c [Yv,QM5,QC,Wr,Qc,Qo,Qf,Qb,Qu,Qs,Qe,Qd,QM4] [1,42440832,XCR,49548960,Qn5,11797632,15321600,XCR,ZNU,Qny,QoH,Qo2,XCR],_c [Yi,Z1,QeE,Qh,Qa,Qf,Qc,Qb,Qp,Qs,Yf,Q2l,WC] [1,35366220,54794556,Zar,52999056,27675324,Qn5,72527940,180321552,Qny,QoH,Qo2,79859143],_c [Yi,Qf,Zd,Qp,Qa,Qe7,QdW,Qb,Qh,Qs,Yf,Qm4,Xb] [1,WB8,3238056,Xn0,ZNU,45739080,WAC,WiY,2382392,Qny,QoH,Qo2,Qn5],_c [Yi,Qf,Qq,Qh,Qe7,QdW,Qb,Xb,Qa,Qs,Yf,QId,QnI] [1,WB8,Xn0,135548984,45739080,WAC,WiY,Qn5,ZNU,Qny,QoH,Qo2,2947185],_c [Yi,ZJ,Qq,Qh,Qe7,QdW,Qb,Qs,Xb,Qa,Yf,Qnp,QGx] [1,Wcj,291022848,332869304,6275016,WAC,QEb,Qny,Qn5,Xu7,QoH,Qo2,W5U],_c [Yi,ZJ,Qq,Qh,Qe7,QdW,Qb,Xb,Qa,Qs,Yf,Qm4,Qbl] [1,Wcj,291022848,332869304,6275016,WAC,QEb,Qn5,Xu7,Qny,QoH,Qo2,W5U],_c [Yi,Q6,Qr,WP,Qy,Vx,Qb,Qf,Qdc,Qs,Yo,Xb,V0] [1,Zar,207013888,23815552,31414048,WAC,55385472,21002240,55385472,Qny,QoH,Qn5,Qo2],_c [Yi,Q6,Qdc,Qq,Vx,Qb,Qh,Qy,Qs,Yo,Xb,Qa3,V0] [1,WKx,Wcj,291022848,WAC,409415040,312025088,52416288,Qny,QoH,Qn5,Xu7,Qo2],_c [Yi,WK,Qy,Qh,X7,Vx,Qb,Qt,Qp,Yo,Xb,Xq,Qaj,V0] [1,Wcj,52416288,Zar,Qny,WAC,QEb,163700352,127322496,QoH,Qn5,WKx,Xu7,Qo2],_c [Yi,VZ,Qq,Qa,Qh,Vx,Qb,Qf,Qs,Yo,Xb,Qy,V0] [1,66583296,Xn0,ZNU,114704768,WAC,WiY,WB8,Qny,QoH,Qn5,XnG,Qo2],_c [Yi,XdH,Qp,Qh,Vx,Qb,Qr,QeZ,Qs,Yf,QsP,Qf,Xb] [1,66583296,WiY,Zar,WAC,WiY,ZNU,3238056,Qny,QoH,Qo2,WB8,Qn5],_c [Yi,Qh,Zux,Qf,Vx,Qb,Qr,Xb,Qs,W3,QjI,Qp,QpB] [1,Zar,66583296,WB8,WAC,WiY,ZNU,Qn5,Qny,QoH,Qo2,WiY,3238056],_c [Yi,Qkv,Qh,Qa,Vx,Qb,Qgm,Xb,QA,Qp,Qs,Yf,Qm4] [1,W5U,17697152,21494016,ZON,QEb,15212160,Qn5,42331392,121697280,Qny,QoH,Qo2],_c [Yi,Qob,Qa,Qbn,Qh,Qb,Qgm,Qrt,QA,Qp,Qs,Yf,QjI] [1,W5U,21494016,-8885753,17697152,QEb,15212160,ZON,42331392,121697280,Qny,QoH,Qo2],_c [Yi,QtG,Xb,QwH,QhT,Qb,Qq,Qr,Qh,W3,QjI,Qf,QzX] [1,Qny,Qn5,66583296,WAC,WiY,WiY,ZNU,42277376,QoH,Qo2,WB8,3238056]]
private theorem ai:ucx.ucv 13 ba=true:=by decide +kernel
private abbrev be:List FQ.C:=[_c [Yi,QhT,Xb,X7,ZuB,Qp,Qt,Qh,Qb,Qf,W3,QjI,Qaj,QzX] [1,WAC,Qn5,Qny,66583296,WiY,ZNU,Zar,WiY,WB8,QoH,Qo2,45308160,3238056],_c [Yi,Q2A,QhT,Qa,Qh,Qb,Qgm,Xb,QA,Qp,Qs,Yf,QjI] [1,W5U,ZON,21494016,17697152,QEb,15212160,Qn5,42331392,121697280,Qny,QoH,Qo2]]
private theorem aO:ucx.ucv 13 be=true:=by decide +kernel
private abbrev bf:List FQ.C:=[_c [Yx,WPW,Wr,Xfd,Qr,Qc,Qb,QtN,QC,Qs,Qe,Qd,Qu,Qdx] [1,Vvn,-0x17d3b5ccf6b580b0,Vvn,Vvd,Qth,Qo1,Vvn,Vvd,Qp5,Qq3,Qrn,Vvd,Qo1],_c [Yx,Wr,Qu,Z4,Qc,Qb,QC,Qj,Qs,Qe,Qd,Vou,Wfm] [1,-0x101149e59988beb0,Qo1,Qo1,Qth,Qo1,WVu,XPS,Qp5,Qq3,Qrn,Qp5,Qp5],_c [Yj,Z1,QRE,Qh,Qf,Qv,Qc,Qb,Qp,Qj,Qs,Yr,J3,Yy] [1,0x50f04a96d2230,Vvw,ZjH,0xc79cf00ceb2f320,Vvw,Qth,0xd80dbf338dde4e0,0x18f8ad0646d30870,0x1feecd6d80e7cf0,Qp5,Qq3,Qrn,0xc2c370c68b08850],_c [Yj,Qj,QnA,Qbn,Qv,QRE,Qh,Qb,Qf,Qp,Qs,Yr,YQ,YU] [5,WvT,XCq,Vu7,WLZ,WLZ,XBB,Xyx,ZpN,ZcF,W6r,ZoO,W71,Vu8],_c [Yj,QbI,Qp,Qf,Qv,QRE,QnA,Qb,Qh,Qj,Qs,Yr,YQ,Jb] [15,W7u,Vvl,0xbb417b28150b0c00,VqC,VqC,Vvk,0xca6e89245c719c00,0x123d1a0471c2e8c00,Vh6,Vvp,Vva,Vvv,Vu6],_c [Yj,QnA,Qp,Qf,Qv,W1k,QRE,Qb,Qh,Qj,Qs,Yr,YQ,YM] [5,XCq,ZcF,ZpN,WLZ,W7u,WLZ,Xyx,XBB,WvT,W6r,ZoO,W71,XxQ],_c [Yj,Ys,QnA,Qp,Qjf,Qa,Qf,Qb,Qh,QRE,Qs,Yr,YQ,.le (.mul 2 (.add (.k 563) Q1)) Qaq] [12,0x7ee29ca0397fedc,0xddbb52acac9dd83,0x17a0f3b8337a35368,-0x3c9d6db5318e7972,0x81d0f014da12ed1c,0x7c1f25b72ec83326,0xbba0ddb92c01ecda,0x690a502c79153fbe,0x3c9d6db5318e7972,0x3ec2f2dfcf4bf800,0xc48612d3b5a6288,0x8e76320ad4a49c0,0x806a300c6a433042],_c [Yj,Qf,Qy,Qp,Qa,QhX,Qc,Qb,Qh,Qs,J9,Ba,Jp,Yy] [1,Wi0,ZPG,ZHj,Zjj,XaV,Qth,Q0N,ZjH,Qp5,0x889534ce2ec45ca,Qrn,Qq3,VqJ],_c [Yj,Qf,Qy,Qp,Qa,QhX,Qc,Qb,Qh,Qs,Bb,Bc,Yy,W1c] [1,Wi0,ZPG,ZHj,Zjj,XaV,Qth,Q0N,ZjH,Qp5,Qrn,XaV,VqJ,Qq3],_c [Yj,Qf,Qy,Qp,Qa,.le QK QW6,Qc,Qb,Qh,Qs,Yy,QhX,Jp,YS] [1,Wi0,ZPG,ZHj,Zjj,0x889534ce2ec45ca,Qth,Q0N,ZjH,Qp5,VqJ,XaV,Qq3,Qrn],_c [Yj,Qf,Qy,Qh,Qr,QhX,YA,Qb,Qp,Qs,Ys,WPl,Bd,YS] [1,Wi0,ZPG,ZjH,Zjj,XaV,Zsv,Q0N,WVu,Qp5,Qth,Qq3,XaV,Qrn],_c [Yj,Qf,Qy,Qp,QhX,YA,Qb,Qa,Qh,Qs,Ys,WPl,Bd,YS] [1,Wi0,ZPG,ZHj,XaV,Zsv,Q0N,Zjj,ZjH,Qp5,Qth,Qq3,XaV,Qrn],_c [Yj,Qf,Qy,Qp,QhX,Qh,Qb,Ys,Q6,Qs,.le (.add Zxz QD4) QP,Ww,Jp,Y8] [1,Wi0,ZPG,0x17d1890fe594c54c,0x33fe0e1459a1aa6,0xe0b5d3f560686a6,Q0N,Qth,0x56902c567962d5a,Qp5,Qrn,0x735f244079d395a,Qq3,0x2e546918e260105],_c [Yj,XS,Qf,Qj,QgI,Qh,Qc,Qs,Qp,Yy,QeN,Qd,.le (.mul (-9) Qdv) QP,QK2] [1,0x35f5870f36c2000,Vfy,WvT,Vvy,0x74ee0a6f6af5000,Qth,Qp5,0x1baa572c8146e800,0xd8793a1daa10930,-0xc257f5dc6ed6400,Qq3,Qrn,0x2e64351b9ef8a54],_c [Yj,.le Qaq (.mul 2 (.k 460)),QeN,Qh,Qp,Qj,Qc,Yy,QgI,Qs,Yr,Jq,ZQs] [1,0x2878254b6911800,-0xcfd557a03c86c00,Vvr,Qo1,ZoL,Qth,0xf373fda54571930,VvA,Qp5,Qq3,Qrn,0x27a58439b820654],_c [Yj,Qf,QeN,QgI,Qh,Qp,Qc,Qb,ZQs,.le (.mul 2 XHV) Qaq,Yy,Qs,Yr,Jq] [1,Vfy,-0xa75d3254d375400,WvZ,0x74ee0a6f6af5000,Xql,Qth,0x35f5870f36c2000,0x20e6d357d148254,Vfy,0xa283b30e734e930,Qp5,Qq3,Qrn],_c [Yj,Qh,QeN,Qf,QES,Qp,Qc,Yy,Qt,X7,Qj,Yr,Jq,Qb,ZQs] [5,XBB,Ven,ZpN,WLZ,ZcF,W7u,XxQ,0x344d1fba8214a400,W6r,ZpN,ZoO,W71,Xyx,XCq],_c [Yj,Qb,QeN,Qf,Qp,QgI,Qc,Qh,Yy,Qj,Qs,Qd,YI,Way] [5,WvT,Ven,ZoL,ZcF,WLZ,W7u,VqP,XxQ,WvT,W6r,ZoO,W71,XCq],_c [Yj,Qf,QgI,Qp,QeN,Qc,Qb,Yy,Qh,Qj,Qs,Yr,.le XhN QP,Zc9] [5,ZoL,WLZ,ZcF,Ven,W7u,WvT,XxQ,VqP,WvT,W6r,ZoO,W71,XCq],_c [Yj,Qp,Ys,X7,QeN,YA,Qb,Qh,XA,Qt,WfD,Qd,YR,Qq6,QPc] [1,0x1f359486ae2c8200,Qth,0x1a109d68a44d9500,Qo1,W5h,Qo1,0x90d2e82838dde00,Qp5,WVu,0x14d5b3d5fdb1eb00,Qq3,Qrn,Vvu,XkL],_c [Yj,Ys,Qh,QtG,QeN,Qp,YA,Qb,Qr,QA,Qq6,Qd,YR,QPc] [1,Qth,Vqu,Qp5,XPS,Qo1,W5h,Qo1,ZoL,WvZ,VjN,Qq3,Qrn,XkL],_c [Yj,Qh,Qr,QWz,QeN,YA,Qb,QRM,Ys,Qs,Qd,YR,QPc] [1,Vvr,ZaS,0x1773289f50ffc000,VvA,0x2414e7e78fd34193,Qo1,VvA,Qth,Qp5,Qq3,Qrn,XkL],_c [Yj,Qh,QA,QY,QeN,YA,Qb,Qp,Ys,Qs,Qd,YR,Qjf,QPc] [1,ZjH,Vvf,-0x1f26f2e39b040400,VjN,W5h,Qo1,Vvf,Qth,Qp5,Qq3,Qrn,VjN,XkL],_c [Yj,Ys,Qv,Qq6,YA,WP,Qh,Zt,Qr,Qs,Qd,YR,QeN,QPc] [1,Qth,Qp5,Vvu,W5h,Qo1,0x10e58cde7d775d00,0x29d74c9534dd500,0x4b7e70fbfcde2d00,Qp5,Qq3,Qrn,Qo1,XkL],_c [Yj,Qbm,Ys,Quk,Qq,Qc,Qb,QeN,Y0,Qs,Qd,YR,Qq6,QPc] [3,0x39948a568c1af000,9062335986275440,0x1f61796fe7a5fc00,0xa10e6a4170961800,0x1db584cfb99eb47,Vvo,0xe83dc2470ba3c00,0x5ecd9e278d9e4800,Vvc,Vvj,Vvg,0xf4c71dc1d756800,0xba6701db04102fc],_c [Yj,QeN,Qq,Qq6,QPc,Qc,Qb,Quk,Qbm,Qs,Qd,YR,Y0,Ys] [3,0xe83dc2470ba3c00,0xa10e6a4170961800,0xf4c71dc1d756800,0xba6701db04102fc,0x1db584cfb99eb47,Vvo,0x1f61796fe7a5fc00,0x39948a568c1af000,Vvc,Vvj,Vvg,0x5ecd9e278d9e4800,9062335986275440],_c [Yj,Qq6,Qp,QeN,YA,Qb,Qh,Ys,QA,Qs,Yr,.le (.mul (-8) Qdv) QP,Qgm,QNk] [1,Vvh,Qo1,Vvq,W5h,Qo1,Vqu,Qth,Vvx,Qp5,Qq3,Qrn,aM,Znx],_c [Yj,ZSg,Qq6,Qs,Qp,YA,Qb,Qh,Ys,QA,Qgm,QeN,Yr,YQ] [1,Znx,Vvh,Qp5,Qo1,W5h,Qo1,Vqu,Qth,Vvx,aM,Vvq,Qq3,Qrn],_c [Yj,Qj,QeN,Qp,Qbn,Qb,VnS,QgI,Qh,Qf,Qs,Yr,YI,YU] [5,WvT,Ven,ZcF,Vu7,WvT,XCq,WLZ,VqP,ZoL,W6r,ZoO,W71,Vu8],_c [Yj,Qf,QgI,Qbn,QeN,Qp,Qb,YU,Qh,Qj,Qs,Qd,YI,VlU] [5,ZoL,WLZ,Vu7,Ven,ZcF,WvT,Vu8,VqP,WvT,W6r,ZoO,W71,XCq],_c [Yj,Qbn,Qp,QA,Qq6,XA,Qb,Qh,YU,QeN,X7,Yr,YI,Qt,WFm] [3,-0x1fb8a7280e5ffb7,0x4fbcf05ab6b99400,0x1bc79a72a797e400,Q0N,Zjj,Vvo,0x290b58c0de758c00,0x3d5866780d7a44b9,0x322866696f1aa400,Vvc,Vvj,Vvg,Qo1,0xc0cf76c33268f04],_c [Yj,QZR,Qbn,Qj,QeN,Qh,Qb,YU,Qq,Qs,Yr,YI,QA,WFm] [1,VjN,Vqo,Vvf,VjN,0x23167b199e473400,Qo1,W5h,Qo1,Qp5,Qq3,Qrn,Vvb,Znx]]
private theorem ak:ucx.ucv 14 bf=true:=by decide +kernel
private abbrev bj:List FQ.C:=[_c [Yj,Qbn,YU,Qv,Qq6,Qb,Qh,Zt,Qr,Qs,Yr,YI,QeN,WFm] [1,Vqo,W5h,Qp5,Vvu,Qo1,0x37dd8d4c88d0a100,0xf9aca4357164100,0x587bc67600a69900,Qp5,Qq3,Qrn,Qo1,Znx],_c [Yj,Qh,Qbm,QeN,Qq6,Quk,Qb,Qbn,YU,Qs,Yr,YI,Qq,WFm] [1,0x1f99df62848a1800,Wi0,WVu,Vvb,WvZ,Qo1,Vqo,W5h,Qp5,Qq3,Qrn,0x4038188bfc601000,Znx],_c [Yj,Qbn,YU,Quk,QeN,Qbm,Qb,Qh,Qq6,Qs,Yr,YI,Qq,WFm] [1,Vqo,W5h,WvZ,WVu,Wi0,Qo1,0x1f99df62848a1800,Vvb,Qp5,Qq3,Qrn,0x4038188bfc601000,Znx],_c [Yj,Qj,QbI,Qp,VnQ,Qb,QeN,QgI,Qh,Qf,Qs,Yr,YI,Jb] [15,Vh6,W7u,Vvl,Vvk,Vh6,-0xac146d2bcda47c00,VqC,0x77bd331b4e8a1000,0xf2d0dfc47669000,Vvp,Vva,Vvv,Vu6],_c [Yj,QbI,QgI,Qp,QeN,Qj,Qb,Qh,Jb,Qf,Qs,Qd,YI,QMU] [15,W7u,VqC,Vvl,-0xac146d2bcda47c00,Vh6,Vh6,0x77bd331b4e8a1000,Vu6,0xf2d0dfc47669000,Vvp,Vva,Vvv,Vvk],_c [Yj,Vny,Jb,Qq6,Qh,QeN,Qb,Qgm,Ys,QA,Qp,Qs,Yr,YI] [1,Znx,W5h,Vvh,Vqu,Vvq,Qo1,aM,Qth,Vvx,Qo1,Qp5,Qq3,Qrn],_c [Yj,QeN,Qp,QA,W1k,Qq6,QgI,Qh,Qf,Qb,Qs,Yr,YI,YM] [7,-0xdf527f2f48efad0,0xb0cba802c7d3b800,0x1b1a4cb45d691098,0x4a0430b2cc354ab,0xc681cad128f2588,0x332d7dfa2c3c6b68,0x48990579f07d5b10,ZoL,0x4a70ac0e6f5ae130,0x249c63028e41a600,0x72a38afb7f4b97a,0x531a47dba6b55b0,0x232d4e64cc65410],_c [Yg,Qy,Qp,Qf,QWA,Qc,Qk,Qh,QdR,Qi,J9,J5,Jr,YC] [1,Vri,QY0,Q3D,Vil,QyN,Q3D,QVd,QY0,Zlv,0x211dc61aa30f453,QuE,Qu7,Xc8],_c [Yg,Qy,Qp,Qf,QWA,Qc,Qk,Qh,QdR,Qi,W1c,Bc,YC,Y8] [1,Vri,QY0,Q3D,Vil,QyN,Q3D,QVd,QY0,Zlv,QuE,Vil,Xc8,Qu7],_c [Yg,Qy,Qp,Qf,J6,Qc,Qk,Qh,XA,Qi,YC,.le (.mul 4 (.sub (.sub (.add QK XL) Q9) QW)) QP,Y7,YL] [1,Vri,QY0,Q3D,0x211dc61aa30f453,QyN,Q3D,QVd,QY0,Zlv,Xc8,Vil,Qu7,QuE],_c [Yg,Qy,Qp,Qf,Ww,QWA,Yq,Qk,Qh,QdR,Qi,Yk,Jr,YL] [3,0xd8e4dc63677efcc,0xdf20d0d87d9681c,0x21b8b5c93eafdab4,0x296537a14bd3167c,QQy,0x64186ce6bf4c774,0x21b8b5c93eafdab4,Zqa,0xdf20d0d87d9681c,0x6458b357ab62c54,WmK,QQy,QSW],_c [Yg,Qy,Qp,Qf,QWA,QdR,Qk,Qh,Yk,Qi,.le (.add Zxz QD4) QS,Qe,Jr,J8] [1,Vri,QY0,Q3D,Vil,QY0,Q3D,QVd,QyN,Zlv,QuE,0x6d34aa41bff185,0xbc4c6c343cd728,0xe790b732d8b601c],_c [Yg,Yk,QM7,Yl,Yq,QZC,QpO,Qt,ZSs,Qe,YG,YB,QPc] [1,QyN,WKg,VqH,VqK,Vrn,VqW,WoW,WKg,Qu7,QuE,Vrf,XkN],_c [Yg,Be,Qr,Xe3,Qh,QcL,Yq,QZm,Yk,Qst,Qv1,Qe,YG,QPc] [3,Vq0,0xc9f5565b87fd5400,0x2b9c0a271a1b1400,0x59e43f3cf370400,XQY,Zqo,0x1a64375e12506000,WmK,Wco,Wco,QQy,QSW,-0xd78c77311b9f167],_c [Yg,Qa,Ql,QPc,Qc,Qr,Qh,QcL,Qst,Qv1,Qe,YG,W0M,Yk] [1,QoF,Z7Z,XZ5,ZIM,WoW,QVd,XN3,Z7Z,Z7Z,Qu7,QuE,WKg,XV3],_c [Yg,Qbm,Yk,QDT,Qle,Yq,QcL,Y0,Qst,Qv1,Qe,YG,Qr,QPc] [7,XnL,Vq1,Vre,Vra,VqX,Vrm,VqA,Z5y,Z5y,Vrd,Vq5,Vq4,Vrj],_c [Yg,QcL,Qbm,Qle,QPc,Yq,QDT,Qr,Qst,Qv1,Qe,YG,Y0,Yk] [7,Vrm,XnL,Vra,Vrj,VqX,Vre,Vq4,Z5y,Z5y,Vrd,Vq5,VqA,Vq1],_c [Yg,Yk,QM7,Yl,Yq,QZC,QpO,Qt,ZSs,Ym,YK,YB,QNk] [1,QyN,WKg,VqH,VqK,Vrn,VqW,WoW,WKg,Qu7,QuE,Vrf,X0w],_c [Yg,QZm,Qr,Yk,Qh,Xe3,Yq,Be,QcL,Qst,Qv1,Ym,YK,QNk] [3,0x1a64375e12506000,0xc9f5565b87fd5400,WmK,0x59e43f3cf370400,0x2b9c0a271a1b1400,Zqo,Vq0,XQY,Wco,Wco,QQy,QSW,ZQc],_c [Yg,Qa,Ql,QWe,Qc,Qr,Qh,QcL,Qst,Qv1,Ym,YK,ZQQ,Yk] [1,QoF,Z7Z,XZ5,ZIM,WoW,QVd,XN3,Z7Z,Z7Z,Qu7,QuE,WKg,XV3],_c [Yg,Qbm,Yk,QDT,Qle,Yq,QcL,WjX,Qst,Qv1,Ym,YK,Qr,QWe] [7,XnL,Vq1,Vre,Vra,VqX,Vrm,VqA,Z5y,Z5y,Vrd,Vq5,Vq4,Vrj],_c [Yg,QcL,QDT,Qbm,Qle,Yq,QWe,Qr,Qst,Qv1,Ym,YK,WjX,Yk] [7,Vrm,Vre,XnL,Vra,VqX,Vrj,Vq4,Z5y,Z5y,Vrd,Vq5,VqA,Vq1],_c [Yg,Qp,Qr,QpE,Qle,QcL,Ql,YT,Qh,Qst,Qv1,Ym,Yz,WFm] [3,Wco,0xe3c9128913ad6200,XNp,WKg,X6B,Wco,Zqo,0x1f7200215ae71200,Wco,Wco,QQy,QSW,ZQc],_c [Yg,QpE,YT,Ql,Qle,Qh,Zt,Qr,Qst,Qv1,Ym,Yz,QcL,WFm] [3,XNp,Zqo,Wco,WKg,0x3a1e7517b0879b00,0x8e426fcc7358300,0xfe75877f694deb00,Wco,Wco,QQy,QSW,X6B,ZQc],_c [Yg,Qa,Qbm,QcL,Qle,QDT,QpE,YT,Qst,Qv1,Ym,Yz,Qq,WFm] [3,0x6b04f92eb1d8200,0x37ea9dadd46f9a00,Vvz,Vq0,Wnv,XNp,Zqo,Wco,Wco,QQy,QSW,0xbda6c2d4cda8ce00,ZQc],_c [Yg,QpE,YT,QDT,QcL,Qbm,Qa,Qle,Qst,Qv1,Ym,Yz,Qq,WFm] [3,XNp,Zqo,Wnv,Vvz,0x37ea9dadd46f9a00,0x6b04f92eb1d8200,Vq0,Wco,Wco,QQy,QSW,0xbda6c2d4cda8ce00,ZQc],_c [Yv,WPW,Wr,Xfd,Qr,Qc,Qb,QtN,QC,Qs,Qe,Qd,Qu,Qdx] [1,36542016,-102517920,36542016,63661248,Qn5,QEb,36542016,63661248,Qny,QoH,Qo2,81850176,QEb],_c [Yv,Wr,Qu,Z4,Qc,Qb,QC,Qj,Qs,Qe,Qd,Vou,Wfm] [1,-65975904,Wcj,QEb,Qn5,QEb,127322496,aD,Qny,QoH,Qo2,Qny,Qny],_c [Yi,V9,QRE,Qh,Qf,Qv,Qc,Qb,Qp,Qj,Qs,Yf,Q2l,WC] [5,18555723,ZlG,Xs8,Zm1,ZlG,ZKD,Xs0,ZKv,ZJp,ZNo,Zld,Zib,Xtx],_c [Yi,Qf,Qy,Qp,Qa,QhX,Qc,Qb,Qh,Qs,QLE,W3,Qfy,WC] [1,WB8,XnG,Xn0,5844096,Z6m,Qn5,WiY,Zar,Qny,Z6m,QoH,Qo2,103436623],_c [Yi,Qf,Qy,Qp,Qa,QhX,Qc,Qb,Qh,Qs,X1,QR5,WC,Js] [1,WB8,XnG,Xn0,5844096,Z6m,Qn5,WiY,Zar,Qny,Qo2,29559573,103436623,QoH],_c [Yi,Qf,Qy,Qp,Qa,QWL,Qc,Qb,Qh,Qs,WC,QhX,Js,V0] [1,WB8,XnG,Xn0,5844096,29559573,Qn5,WiY,Zar,Qny,103436623,Z6m,QoH,Qo2]]
private theorem al:ucx.ucv 14 bj=true:=by decide +kernel
private abbrev bl:List FQ.C:=[_c [Yi,Qf,Qy,Qh,Qr,QhX,Vx,Qb,Qp,Qs,Yo,Xb,Yt,V0] [1,WB8,XnG,Zar,5844096,Z6m,WAC,WiY,127322496,Qny,QoH,Qn5,Z6m,Qo2],_c [Yi,Qf,Qy,Qp,QhX,Vx,Qb,Qa,Qh,Qs,Yo,Xb,Yt,V0] [1,WB8,XnG,Xn0,Z6m,WAC,WiY,5844096,Zar,Qny,QoH,Qn5,Z6m,Qo2],_c [Yi,Qf,Qy,Qp,QhX,Qh,Qb,Xb,Q6,Qs,.le (.add QD2 QD4) QP,Ww,Js,Qir] [1,WB8,XnG,80573832,9917316,27669188,WiY,Qn5,20452284,Qny,Qo2,26296380,QoH,18825048],_c [Yi,XS,Qf,Qj,QgI,Qh,Qc,Qs,Qp,WC,QeN,Yf,XFp,Qb0] [1,12454272,15321600,ZJp,42440832,5680640,Qn5,Qny,97335936,55151695,-42440832,QoH,Qo2,12387240],_c [Yi,Qh,QeN,XA,Qj5,Qc,QgI,XGF,WC,Qq,Qg,Qj,Yf,QsP,QeZ] [1,80034176,-59141376,9039744,27228672,Qn5,50101632,41061888,88552783,82014336,Qny,437760,QoH,Qo2,15364008],_c [Yi,Xb,WjY,Qa,Qh,Vx,Qb,QeZ,QeN,Qs,Yf,QsP,Qjf,Qq] [1,Qn5,Zm1,Xu7,339144320,257628600,QEb,XNq,Wcj,Qny,QoH,Qo2,Wcj,291022848],_c [Yi,Qh,QeN,Qf,QES,Qp,Qc,WC,Qt,X7,Qj,Yf,QsP,Qb,QeZ] [5,Xs8,aF,Zm1,ZlG,ZKv,ZKD,Xtx,135596160,ZNo,172958976,Zld,Zib,Xs0,49481928],_c [Yi,QeN,Wfp,Qp,Vx,Qb,Qa,Qq,Xb,Qs,W3,QjI,Qjf,QpB] [1,Wcj,Zm1,75240704,257628600,QEb,Xu7,215782144,Qn5,Qny,QoH,Qo2,Wcj,XNq],_c [Yi,Qh,QeN,Qt,Qf,QES,Qc,WC,Qp,X7,Qj,W3,QjI,Qb,QpB] [5,Xs8,aF,135596160,Zm1,ZlG,ZKD,Xtx,ZKv,ZNo,172958976,Zld,Zib,Xs0,49481928],_c [Yi,QgI,Qp,Qh,Qj,QeN,Qc,Qk,WC,WfC,Qs,Qd,Qxr,Qdw] [1,59196096,Wcj,21002240,64153728,-59196096,Qn5,aC,88662223,32076864,Qny,QoH,Qo2,13104072],_c [Yi,WC,QeN,Qf,Qh,QZD,Qp,Qc,QgI,Qb,Qs,Qd,Qxr,Qdw] [1,42697423,-36213696,15321600,5680640,6227136,XCR,Qn5,36213696,12454272,Qny,QoH,Qo2,9273672],_c [Yi,Qt,Qf,Qp,QES,QeN,Qc,WC,Qh,X7,Qj,Qd,Qxr,Qb,Qdw] [5,135596160,Zm1,ZKv,ZlG,aF,ZKD,Xtx,Xs8,ZNo,172958976,Zld,Zib,Xs0,49481928],_c [Yi,XA,Qp,QA,Qh,Vx,Qb,Qq6,Xb,QeN,X7,Qr,Yf,QDN,Qbl] [1,9039744,109243008,9039744,8657408,ZON,QEb,WB8,Qn5,109352448,Qny,136581120,QoH,Qo2,W5U],_c [Yi,QeN,Qh,Qj,QZR,Vx,Qb,Xb,Qq,Qs,Yf,QDN,QA,Qbl] [1,30424320,87476096,69778944,30424320,ZON,QEb,Qn5,QEb,Qny,QoH,Qo2,57543552,W5U],_c [Yi,Xb,Qv,Qq6,Vx,Qb,Qh,Zt,Qr,Qs,Yf,QDN,QeN,Qbl] [1,Qn5,Qny,43983936,ZON,QEb,174781856,56881440,347904288,Qny,QoH,Qo2,Wcj,W5U],_c [Yi,Qh,Qbm,QeN,Qq6,Vx,Qb,Quk,Xb,Qs,Yf,QDN,Qq,Qbl] [1,72373376,45527040,XoJ,57543552,ZON,QEb,WKx,Qn5,Qny,QoH,Qo2,245495808,W5U],_c [Yi,Qh,Xb,Quk,Qbm,Vx,Qb,QeN,Qq6,Qs,Yf,QDN,Qq,Qbl] [1,72373376,Qn5,WKx,45527040,ZON,QEb,XoJ,57543552,Qny,QoH,Qo2,245495808,W5U],_c [Yi,Qj,QeN,Qp,Qbn,Qb,Q2H,QgI,Qh,Qf,Qs,Yf,QjI,Qrt] [5,ZJp,aF,ZKv,-44428765,ZJp,49481928,ZlG,40857472,64153728,ZNo,Zld,Zib,-295278696],_c [Yi,Qf,QgI,Qbn,QeN,Qp,Qb,Qrt,Qh,Qj,Qs,Yf,QjI,Q2c] [5,64153728,ZlG,-44428765,aF,ZKv,ZJp,-295278696,40857472,ZJp,ZNo,Zld,Zib,49481928],_c [Yi,Qj,QbI,Qp,Q2G,Qb,QeN,QgI,Qh,Qf,Qs,Yf,QjI,QhT] [15,112088448,ZKD,1310587776,148445784,112088448,-599249664,599249664,122572416,192461184,203394240,55981125,30926205,-841407323],_c [Yi,Qq,Xb,XA,Qv,QwH,QeN,Qb,Qf,ZSU,Qg,Qr,W3,QjI,QzX] [1,67687272,Qn5,9039744,1382364,115808744,-10422108,57265164,42938100,66595628,Qny,42543432,QoH,Qo2,4975074],_c [Yi,Qq,QhT,Qp,Qs,QeN,Qb,Xb,WOK,Qr,W3,QjI,QZR,QzX] [1,70270720,139236408,29932544,Qny,59196096,QEb,Qn5,86315328,131623488,QoH,Qo2,59196096,XNq],_c [Yi,QbI,Qp,Qa,QhT,Wqb,QeN,Qb,Qq,Qs,W3,QjI,Qjf,QzX] [3,Qn5,225722112,927635328,781771553,791710848,355176576,300609792,647346432,40678848,11196225,6185241,355176576,-49481928],_c [Yi,QbI,QhT,.le Q9 Qdf,QwH,QeN,Xe1,Qb,Qa,QzX,Qs,W3,QjI,Qr] [3,Qn5,-512921311,939516288,728704128,-292169856,292169856,300609792,638906496,-49481928,40678848,11196225,6185241,1165238400],_c [Yi,Qh,Qq,Qj,XdP,QbI,Qf,Quk,QeN,QhT,Qs,W3,QjI,QzX] [3,309049728,546652800,876023424,217282176,Qn5,300609792,381967488,-381967488,-692516575,40678848,11196225,6185241,155143512],_c [Yi,Qh,Qf,QhT,QeN,Quk,QbI,XdP,Qj,Qq,Qs,W3,QjI,QzX] [3,309049728,300609792,-692516575,-381967488,381967488,Qn5,217282176,876023424,546652800,40678848,11196225,6185241,155143512],_c [Yi,QeN,Qp,QA,Qh3,Qq6,QgI,Qh,Qf,Qb,Qs,Yf,QjI,Xb] [7,12394080,619080192,123604272,43925112,53655696,148573008,134621600,82342656,321934176,94917312,26124525,14432229,18275159]]
private theorem ao:ucx.ucv 14 bl=true:=by decide +kernel
private abbrev bm:List FQ.C:=[_c [Yj,Qy,Qp,Qf,Qv,QrC,Qc,Qb,Qh,Qj,Qs,.le QT Qdv,Ba,Jd,Yy] [5,VqU,ZcF,ZpN,WLZ,VeS,W7u,Xyx,XBB,WvT,W6r,0x938e09b78680bf2,W71,ZoO,XxQ],_c [Yj,Qy,Qp,Qf,Qv,QrC,Qc,Qb,Qh,Qj,Qs,Bb,.le QT Qvl,Yy,W1c] [5,VqU,ZcF,ZpN,WLZ,VeS,W7u,Xyx,XBB,WvT,W6r,W71,VeS,XxQ,ZoO],_c [Yj,Qy,Qp,Qf,Qv,.le QT QW6,Qc,Qb,Qh,Qj,Qs,Yy,QrC,Jd,YS] [5,VqU,ZcF,ZpN,WLZ,0x938e09b78680bf2,W7u,Xyx,XBB,WvT,W6r,XxQ,VeS,ZoO,W71],_c [Yj,Qy,Qp,Qf,Ww,QrC,YA,Qb,Qh,XA,Qg,Qi,Q6,Ys,Jd,YS] [1,0x3fb3daab19691e0,0x140c87904b1f5090,0xa0643c8258fa848,0x451a28eaf8a22bc,Qq3,0x1e9fc2ab60627e3,0xff4672be2012fb8,0xb7a2c6ecc9c1c24,0x4182064691e20d8,Qp5,0x1d28e07ee230e88,0x7fa3395f10097dc,Qth,Qq3,Qrn],_c [Yj,Qy,Qp,Qf,Qv,QrC,Qj,Qb,Qh,Ys,Qs,.le (.add Zxz Qzo) QP,Qd,Jd,Y8] [5,VqU,ZcF,ZpN,WLZ,VeS,WvT,Xyx,XBB,W7u,W6r,W71,0x1e85b4d6034d03e,0x335cd302330d8d0,0x4035180635219821],_c [Yi,Qy,Qp,Qf,Qv,QrC,Qc,Qb,Qh,Qj,Qs,QfT,W3,Qfy,WC] [5,197927712,ZKv,Zm1,ZlG,49937472,ZKD,Xs0,Xs8,ZJp,ZNo,49937472,Zld,Zib,Xtx],_c [Yi,Qy,Qp,Qf,Qv,QrC,Qc,Qb,Qh,Qj,Qs,X1,QiL,WC,YF] [5,197927712,ZKv,Zm1,ZlG,49937472,ZKD,Xs0,Xs8,ZJp,ZNo,Zib,31277097,Xtx,Zld],_c [Yi,Qy,Qp,Qf,Qv,Quo,Qc,Qb,Qh,Qj,Qs,WC,QrC,YF,V0] [5,197927712,ZKv,Zm1,ZlG,31277097,ZKD,Xs0,Xs8,ZJp,ZNo,Xtx,49937472,Zld,Zib],_c [Yi,Qy,Qp,Qf,Ww,QrC,Qc,Qb,Qh,XA,Qg,Qi,Q6,WC,YF,V0] [1,22904424,70691400,44440164,13821246,QoH,Qn5,55763100,20239922,14928300,Qny,17665668,27881550,126631,QoH,Qo2],_c [Yi,Qy,Qp,Qf,Qv,QrC,Qj,Qb,Qh,Xb,Qs,WwT,Q6,YF,Qir] [1,39398400,87185376,52687152,39669264,9917316,6911136,47516112,47653616,Qn5,Qny,Qo2,467856,QoH,58494312],_c [Yi,WP,QhT,Qq6,QeN,QzX,Zt,Qh,WPC,Xb,Qs,W3,QjI,Qr,W1a] [1,QEb,ZON,43983936,Wcj,XNq,6779808,24476960,Qny,Qn5,Qny,QoH,Qo2,297802656,Qny]]
private theorem aA:ucx.ucv 15 bm=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K9t:Rules53 .g 1024 ⟨0x19faaaf40790d800,0,-0x48e0fc32a9905800,0x101149e59988beb0,0x145f3433bb3f6d50,-0x24707e1954c82c00,-0x9e9610e6e081950,0,0xa92e262af7553d,0x10fc1e14972b7800,0,0x53ae992a69baa00,-0xac36b19b339bed0,0,73755347806292022,0,0xbdf2ed63c630d0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hc
  have e6:=h.bi
  have e8:=h.q.hv.1
  have e9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨S,W,a3,a8⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩
  ·rcases h.ucJ with ⟨D,O⟩|⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩
   ·obtain F|F:=h.byT74 0;exact x5E aj 0 h.so e5 e6 e8 ezr F S W a8 ez D;exact x5E aj 1 S ez re ezr e5 e6 h.so un W a8 F
   ·obtain F|F:=step53 k (-1)
    ·exact x5E aj 2 e9 re e5 h.so e8 S ut W a8 F
    ·rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩
     ·obtain Q|Q:=step53 r 0;exact x5E aj 3 S I ezr e5 e6 Q F h.pay.pole.1 re W a8;obtain j|j:=ubS (ubj a) (by decide) 0;exact x5y ak 0 O S j I e5 e6 ay ez ut W a8 erz Q;obtain l|l:=step53 e 0;exact x5E aj 4 F l S e5 e6 I Q ut W a8;exact x5y ak 1 S erz l e5 e6 ez e8 ut W a8 h.oddLimit j
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      exact x5x ab 0 S O ez vr e9 e5 e6 h.q.hi ut W a8 a2
   ·exact x5x ab 1 h.so O ez S e5 e6 h.q.hi V h.pay.pole.1 ut W a8 ezr
   ·exact x5x ab 2 V ez S ut e5 e6 h.q.hi h.q.he.1 h.so W a8 O
   ·exact x5x ab 2 V ez S ut e5 e6 h.q.hi h.q.he.1 h.so W a8 O
   ·exact x5x ab 3 V ez S e5 e6 erz h.q.he.1 ut W a8 h.so O
   ·exact x5x ab 4 V ez S e5 e6 h.so h.q.he.1 erz ut W a8 O
  ·exact x5E aj 5 ez h.q.hr e5 e6 erz e9 ut h.q.hL W e8 S
  ·exact x5E aj 6 ez h.q.hr e5 e6 erz e9 ut h.q.hL W e8 S
  ·exact x5E aj 7 ez h.q.hr e5 e6 erz e9 ut h.q.hL W e8 S
  ·exact x5E aj 8 e8 ez kwz e5 e6 kz ut h.q.hL W S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.bi
  have e7:=h.q.hL
  have e9:=h.q.hv.2
  have f0:=h.q.hi
  have g1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,bo,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨S,W⟩|⟨S,W⟩|⟨S,W,a3⟩|⟨S,W,a3⟩|⟨S,W⟩;rcases hf with D|D;exact x5x ab 5 f0 D e5 h.q.hK h.so h.q.hc e6 e9 ut e7 W hg;exact x5y ak 2 h.q.hK D e5 h.so h.q.ha h.q.hc e6 e9 g1 ut e7 W hg;rcases hf with D|D;exact x5x ab 6 h.so S e9 f0 h.q.hc e6 e5 D ut e7 W hg;obtain F|F:=h.byR74 562;exact x5O aB 0 g1 S e5 h.so h.q.ha e9 h.b0 D F hg;rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;rcases h.bucket hg with Q|⟨Q,a5⟩|⟨Q,a5⟩|⟨Q,a5⟩;exact x5x ab 7 cm S ie ut F Q e6 h.so I e7 W e5;exact x5y ak 3 g1 S a5 h.q.ha D e5 e6 h.so e9 ut e7 W Q;exact x5y ak 4 a5 e9 h.so h.q.ha D S e6 e5 g1 ut e7 W Q;exact x5y ak 5 S e9 h.so h.q.ha a5 D e6 e5 g1 ut e7 W Q;obtain Q|Q:=h.byR74 563;exact x5J ap 0 hg S Q b1 e5 D a2;exact x5y ak 6 cm S e9 a2 f0 h.so e6 e5 D ut e7 W Q;rcases id hp with D|⟨D,O⟩|D;exact x5G aJ 0 D S;exact x5x ab 8 h.so ie e5 bo gr e6 cm f0 ut O a3 S;exact x5x ab 9 hw ie e5 bo gr e6 cm f0 ut e7 a3 D;exact x5x ab 10 hw ie e5 bo gr e6 ut cm f0 e7 a3 S;exact x5x ab 11 hw ie e5 bo gr e6 cm f0 ut e7 W S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.bi
  have e7:=h.q.hv.2
  have e8:=h.so
  have f0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B,o⟩|⟨J,U,B⟩
   ·rcases nu with D|D;exact x5z aA 0 hk e7 e8 h.q.ha D h.q.hc e6 e5 f0 ut J U lmu hg;exact x5y ak 7 e8 hk e7 h.q.hi D h.q.hc e6 e5 ut J U lmu hg
   ·rcases nu with D|D;exact x5z aA 1 hk e7 e8 h.q.ha D h.q.hc e6 e5 f0 ut o J hg U;exact x5y ak 8 e8 hk e7 h.q.hi D h.q.hc e6 e5 ut o J hg U
   ·rcases nu with D|D;exact x5z aA 2 hk e7 e8 h.q.ha J h.q.hc e6 e5 f0 ut hg D lmu o;exact x5y ak 9 e8 hk e7 h.q.hi J h.q.hc e6 e5 ut hg D lmu o
   ·rcases nu with D|D
    ·exact x5z aA 3 hk e7 e8 rv D K e6 e5 av h.pay.pole.1 un re cm lmu B
    ·rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩
     ·rcases h.uCases with I|⟨I,a2,b3,b1,b4⟩;rcases uca nuq with Q|⟨Q,a5⟩;exact x5y ak 10 e8 hk e5 F D K e6 e7 ut cm J Q B;obtain j|j:=step53 k (-1);exact x5Q aw 0 e7 re f0 ie h.b0 e8 hk j;exact x5x ab 12 re F e5 hk K e6 j ut cm J B;exact x5x ab 13 uk hk e5 a2 K e6 uv e7 cm J ur I B
     ·have vr:=hv F
      rcases uca nuq with I|⟨I,a2⟩;exact x5y ak 11 e8 hk e7 D K e6 h.q.hi e5 ut cm J I B;obtain Q|Q:=h.byR74 0;exact x5N aG 0 vr e5 Q;exact x5x ab 14 Q ie h.q.hi e5 K e6 e8 ut cm J hk B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;exact x5z aA 4 hk e7 e8 h.q.ha D f0 e6 e5 cm ut y hL lmu K;exact x5y ak 12 e8 hk e7 D e5 e6 cm re ut y rv lmu K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.bi
  have e7:=h.q.hv.2
  have e8:=h.q.hv.1
  have e9:=h.q.hL
  have f0:=h.so
  have g0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,bq,bt,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B⟩|⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B,_⟩|⟨J,U⟩
   ·exact x5I am 0 hw high.eq h.b0 e7 e8 f0 h.q.ha J hg
   ·exact x5I am 1 e8 h.q.ha e7 J h.b0 hw f0 high.eq hg
   ·exact x5y ak 13 hw f0 e8 la e5 g0 ut e7 hg high.eq U B J
   ·rcases h.uCases with D|⟨D,O,V,a0,c2⟩;obtain F|F:=h.byR74 460;exact x5y ak 14 F high.eq e5 e7 e8 g0 hg la ut e9 U J;exact x5y ak 15 f0 high.eq la e5 e7 g0 e6 J F hg ut e9 U;exact x5y ak 16 e5 high.eq f0 V e7 g0 hg uv O e8 e9 U e6 J
   ·exact x5y ak 17 e6 high.eq f0 e7 la g0 e5 hg e8 ut U o J
   ·exact x5y ak 18 f0 la e7 high.eq g0 e6 hg e5 e8 ut e9 B J
   ·rcases h.ubv high with ⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0,c2⟩|⟨D,O,V,a0,c2⟩;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;rcases h.cash67 with I|⟨I,a2⟩;exact x5V aq 0 D I;obtain Q|Q:=h.byT74 0;exact x5y ak 19 e7 cm D high.eq K e6 e5 av uv Q U B lm J;exact x5y ak 20 cm e5 Q high.eq e7 K e6 F high.w2 lm U B J;exact x5V aq 0 D b5;obtain F|F:=h.byR74 340;exact x5J ap 1 e8 e7 h.q.ha lm hg e5 F;rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;exact x5y ak 21 e5 I F high.eq K e6 O cm ut U B J;exact x5y ak 22 e5 high.w2 I high.eq K e6 e7 cm ut U B a2 J;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=step53 b 0;exact x5y ak 23 cm h.q.ha lm K I e5 O F ut U B high.eq J;exact xnr aN 0 e6 F e5 O I;exact x5J ap 2 h.q.hi V high.w2 e5 F a1;obtain F|F:=ubS (ubj a) (by decide) 0;exact x5I am 2 e8 high.eq lm ie O ay F;obtain I|I:=step53 k 852;exact x5I am 3 e8 high.eq I lm K e7 ie J;exact x5y ak 24 V cm O ie g0 e6 high.eq I ut U B lm J;obtain F|F:=ubS (ubj a) (by decide) 0;exact x5I am 4 O ay high.eq e8 lm ie F;obtain I|I:=step53 k 852;exact x5I am 5 lm e7 I high.eq K e8 ie J;exact x5y ak 25 high.eq ie lm J g0 e6 O V ut U B I cm
   ·rcases se K J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact x5y ak 26 lm e7 high.eq K e6 e5 cm high.w2 ut e9 y7 high.w5 J
    ·exact x5y ak 27 ge8 lm ut e7 K e6 e5 cm high.w2 high.w5 high.eq e9 U
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases bq K with D|⟨D,O⟩|D;exact x5y ak 28 e8 high.eq e7 a4 e6 D la e5 f0 ut e9 y K;exact x5y ak 29 f0 la a4 high.eq e7 e6 K e5 e8 ut O y D;rcases h.ubv high with ⟨F,a1⟩|⟨F,a1,a9,b2⟩|⟨F,a1,a9,b2⟩|⟨F,a1,a9,b2,b5⟩|⟨F,a1,a9,b2,b5⟩;exact x5y ak 30 a4 e7 high.w2 lm av e6 e5 K high.eq F e9 y uv D;exact x5y ak 31 a9 a4 e8 high.eq e5 e6 K ie ut e9 y high.w2 D;rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;exact x5y al 0 a4 K h.q.ha lm e6 e5 a1 I ut e9 y high.eq D;exact x5J ap 3 a9 h.q.hi high.w2 e5 I a2;exact x5y al 1 e5 a9 high.eq lm a1 e6 a4 K ut e9 y ie D;exact x5y al 2 a4 K a1 high.eq a9 e6 e5 lm ut e9 y ie D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases bt K with D|⟨D,O,V⟩|D;exact x5y al 3 e8 a4 e7 D e6 high.eq la e5 f0 ut e9 y K;exact x5y al 4 a4 la e7 high.eq e8 e6 e5 K f0 ut O y D;exact x5y al 5 D K lm e5 high.eq e6 high.w5 cm high.w2 e7 ut e9 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact x5y al 6 high.eq e7 high.w2 a4 lm la e5 f0 e6 ut e9 y K
theorem K9u:Rules53 .g 1024 ⟨0x1d12b16f66bcb800,0x1d12b16f66bcb800,-0x51db202b8b5d7800,0x11f65f4417a29734,0x16f730d1ae0c24cc,-0x28ed9015c5aebc00,-0xb1c522b4f1a20cc,0,0xc1572fc7e34c58,0x12c7851f1ffa7800,0,0,-0xc23377d9bc5d43c,0,83740001551829165,0,0xd505aea3faf748⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨S,W,a3,a8⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩;exact x6l aI 0 S erz ezr h.q.hc un W a8;exact x6l aI 1 un h.q.hc erz ezr h.q.hL W S;exact x6l aI 2 un h.q.hc erz ezr h.q.hL W S;exact x6l aI 3 un h.q.hc erz ezr h.q.hL W S;exact x6l aI 4 ez kwz h.q.hc h.q.hi kz uk h.q.hL W uv S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,bo,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨S,W⟩|⟨S,W⟩|⟨S,W,a3⟩|⟨S,W,a3⟩|⟨S,W⟩;rcases hf with D|D;exact x5E aj 9 h.q.hi D e5 h.q.hK h.so h.q.hc h.b0 h.q.hv.2 uv e6 W hg;exact x5x ab 15 S D e5 h.so h.q.hc h.b0 h.q.hv.2 av un e6 W hg;rcases hf with D|D;exact x5E aj 10 h.so S h.q.hv.2 h.q.hi h.q.hc h.b0 e5 D uv e6 W hg;exact x5x ab 16 h.so S e5 h.q.hv.2 h.q.hc h.b0 av D un e6 W hg;rcases id hp with D|⟨D,O⟩|D;exact x5G aJ 0 D S;exact x5E aj 11 h.so ie e5 bo gr h.b0 cm h.q.hi uv O a3 S;exact x5E aj 12 hw ie e5 bo gr cm h.q.hi uv e6 a3 D;exact x5E aj 13 hw ie e5 bo gr cm uv h.q.hi e6 a3 S;exact x5E aj 14 hw ie e5 bo gr uv cm h.q.hi e6 W S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hv.2
  have e7:=h.so
  have e8:=h.b0
  have e9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B,o⟩|⟨J,U,B⟩
   ·rcases nu with D|D;exact x5y al 7 hk e6 e7 D h.q.hc e8 e5 av un J U lmu hg;exact x5x ab 17 e7 hk e6 e9 D h.q.hc e8 e5 uv J U lmu hg
   ·rcases nu with D|D;exact x5y al 8 hk e6 e7 D h.q.hc e8 e5 av un o J hg U;exact x5x ab 18 e7 hk e6 e9 D h.q.hc e8 e5 uv o J hg U
   ·rcases nu with D|D;exact x5y al 9 hk e6 e7 J h.q.hc e8 e5 av un hg D lmu o;exact x5x ab 19 e7 hk e6 e9 J h.q.hc e8 e5 uv hg D lmu o
   ·rcases nu with D|D
    ·exact x5y al 10 hk e6 e7 rv D K e8 e5 av un cm lmu B
    ·rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩
     ·rcases h.uCases with I|⟨I,a2,b3,b1,b4⟩;rcases uca nuq with Q|⟨Q,a5⟩;exact x5x ab 20 e7 hk e5 F D K e8 e6 I cm J Q B;obtain j|j:=step53 k (-1);exact x5Q aw 0 e6 re h.q.hv.1 ie e8 e7 hk j;obtain l|l:=step53 i 0;obtain s|s:=step53 k 0;exact x5E aj 15 re F l hk K e8 e7 I s cm J B;exact x5E aj 16 hk F e5 K e9 ue cm J s B;exact x5E aj 17 re j I ie K e5 hk cm J l B;exact x5E aj 18 uk hk e5 K uv e6 cm J ur I B
     ·have vr:=hv F
      rcases uca nuq with I|⟨I,a2⟩;exact x5x ab 21 e7 hk e6 D K e8 e9 e5 uv cm J I B;obtain Q|Q:=h.byR74 0;exact x5N aG 0 vr e5 Q;obtain j|j:=step53 k 2;exact x5J ap 4 b2 Q j e9 F ie hk;exact x5E aj 19 Q e5 K hk F uv e9 cm J j B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;exact x5y al 11 hk e6 e7 D av e8 e5 cm un y hL lmu K;exact x5x ab 22 e7 hk e6 D e5 e8 cm uv y rv lmu re K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hv.2
  have e7:=h.q.hv.1
  have e8:=h.q.hL
  have e9:=h.b0
  have f0:=h.q.hi
  have g0:=h.so
  have g1:=h.q.ha
  have g2:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,bq,bt,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B⟩|⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B,_⟩|⟨J,U⟩
   ·exact x5I am 0 hw high.eq e9 e6 e7 g0 g1 J hg
   ·exact x5I am 1 e7 g1 e6 J e9 hw g0 high.eq hg
   ·exact x5x ab 23 av g0 la e5 g2 e9 e6 hg high.eq U B J
   ·exact x5x ab 24 e5 high.eq av g0 e6 g2 e9 hg un e8 U J
   ·exact x5x ab 25 e9 high.eq g0 e6 g2 e5 hg av un U o J
   ·obtain D|D:=h.byR74 358;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=h.byR74 357;exact x5O aB 1 e6 e7 g0 e5 g1 high.eq e9 hg I J;rcases h.uCases with Q|⟨Q,a5,c0,c1,c4⟩;obtain j|j:=step53 k 665;rcases h.ueM high with ⟨l,b9⟩|l|⟨l,b9,c3,c8⟩|⟨l,b9,c3,c8⟩;obtain s|s:=h.byT74 0;exact x5N aG 1 s Q l;obtain a6|a6:=step53 k 664;exact x5Q aw 1 g0 I e9 a6 e6 ie e7 J;obtain a7|a7:=step53 i 0;exact x5O aB 2 e7 a7 e9 D high.eq hg la j;exact x5E aj 20 I a7 cm ie K a6 Q e5 e8 B J;obtain s|s:=step53 i 0;exact x5O aB 3 high.eq e7 s j e9 hg D la;exact x5x ab 26 e5 I ie K high.eq cm s Q e8 B l J;exact x5O aB 4 g0 high.eq e6 e9 hg D e5 b9 e7 J;exact x5O aB 5 e5 high.eq g0 D e9 c3 hg e7 J;exact x5x ab 27 la high.eq f0 e5 I g2 e9 j av F e8 B J;exact x5O aB 6 high.eq g0 hg c0 e7 D e6 e5 e9 J;exact x5J ap 5 b2 a1 high.eq e5 hg D J;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;exact x5E aj 21 um K D e9 e5 cm F e8 B g0 J;exact x5x ab 28 high.eq ie K D F uv f0 cm e8 B a1 J
   ·rcases h.ubv high with ⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0,c2⟩|⟨D,O,V,a0,c2⟩;rcases h.cash67 with F|⟨F,a1⟩;exact x5V aq 0 D F;rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;obtain Q|Q:=h.byT74 0;obtain j|j:=h.byR74 341;exact x5I am 6 hg e6 D j e7 lm av Q e5;exact x5y al 12 cm D high.eq K j high.w5 uv Q U B lm J;obtain j|j:=h.byR74 340;exact x5J ap 6 hg g1 e6 e7 j lm e5;rcases h.uCases with l|⟨l,b9,c3,c8,d1⟩;obtain s|s:=step53 k 853;obtain a6|a6:=step53 i 0;exact x5Q aw 2 s a6 high.eq K h.q.he.1 lm J;obtain a7|a7:=step53 k 852;exact x5I am 7 lm a7 high.eq K e7 ie e6 J;exact x5E aj 22 a7 a6 K j J e5 l U B I cm;exact x5x ab 29 s J g1 high.eq g2 I e5 l U B f0 cm;obtain s|s:=h.byR74 341;exact x5J ap 7 hg c3 s e6 lm e5 e7;exact x5x ab 30 cm I high.eq K s lm um high.w5 U B J;exact x5V aq 0 D b4;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=h.byR74 340;exact x5J ap 1 e7 e6 g1 lm hg e5 I;obtain Q|Q:=step53 a 0;obtain j|j:=step53 k 853;obtain l|l:=step53 r 682;exact x6i aH 0 g1 l high.eq O hg I;exact x6i aH 1 l Q high.eq K j J;exact x5x ab 31 high.eq f0 av Q cm g2 e5 j un U B J;exact x5y al 13 Q F V e5 high.eq K O cm D ut U B J;obtain I|I:=h.byR74 341;exact x5Q aw 3 F e6 a1 high.eq hg high.w2 I e5;exact x5x ai 0 ie e5 high.eq K f0 cm I uv U B a1 J;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=step53 i 0;obtain Q|Q:=step53 k 853;exact x5I am 8 I Q K F O high.eq lm J;exact x5y al 14 f0 g1 J g2 F e5 high.eq D ut U B Q cm;exact x5G aJ 1 I e5 O F;exact x5J ap 2 f0 V high.w2 e5 F a1;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=ubS (ubj a) (by decide) 0;exact x5I am 2 e7 high.eq lm ie O ay I;obtain Q|Q:=step53 k 852;exact x5I am 3 e7 high.eq Q lm K e6 ie J;exact x5y al 15 V cm O lm K high.eq Q D ut U B F J;exact x5J ap 8 F O high.w2 ie a1;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=ubS (ubj a) (by decide) 0;exact x5I am 4 O ay high.eq e7 lm ie I;obtain Q|Q:=step53 k 852;exact x5I am 5 lm e6 Q high.eq K e7 ie J;exact x5y al 16 high.eq V lm J K O F D ut U B Q cm;exact x5J ap 9 O F high.w2 ie a1
   ·rcases se K J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0,c2⟩|⟨D,O,V,a0,c2⟩;rcases h.cash67 with F|⟨F,a1⟩;exact x5V aq 0 D F;rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;obtain Q|Q:=h.byT74 0;obtain j|j:=h.byR74 341;exact x5I am 6 hg e6 D j e7 lm av Q e5;exact x5y al 17 cm D high.eq K j high.w5 uv Q e8 y7 lm J;obtain j|j:=h.byR74 340;exact x5J ap 6 hg g1 e6 e7 j lm e5;rcases h.uCases with l|⟨l,b9,c3,c8,d1⟩;obtain s|s:=step53 k 1109;obtain a6|a6:=step53 i 0;exact x5Q aw 4 s a6 high.eq K h.q.he.1 lm J;obtain a7|a7:=step53 k 1108;exact x5I am 9 lm a7 high.eq K e7 ie e6 J;exact x5E aj 23 a7 a6 K j eq7 e5 l e8 y7 I cm;exact x5x ai 1 s eq7 g1 high.eq g2 I e5 l e8 y7 f0 cm;obtain s|s:=h.byR74 341;exact x5J ap 7 hg c3 s e6 lm e5 e7;exact x5x ai 2 cm I high.eq K s lm um high.w5 e8 y7 J;exact x5V aq 0 D b4;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=h.byR74 340;exact x5J ap 10 lm e6 g1 e7 hg e5 I;obtain Q|Q:=step53 a 0;obtain j|j:=step53 k 1109;obtain l|l:=step53 r 682;exact x6i aH 2 O g1 hg l high.eq I;exact x6i aH 3 j l Q K high.eq J;exact x5x ai 3 e5 f0 cm Q av g2 j high.eq un e8 y7 eq7;exact x5y al 18 O F cm e5 V K Q high.eq D ut e8 y7 J;obtain I|I:=h.byR74 341;exact x5Q aw 5 high.eq e6 a1 F hg high.w2 I e5;exact x5x ai 4 f0 cm e5 K ie high.eq I uv e8 y7 a1 J;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=step53 i 0;obtain Q|Q:=step53 k 1109;exact x5I am 10 I Q K F O high.eq lm J;exact x5y al 19 f0 g1 eq7 g2 F e5 high.eq D ut e8 y7 Q cm;exact x5G aJ 1 I e5 O F;exact x5J ap 2 f0 V high.w2 e5 F a1;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=ubS (ubj a) (by decide) 0;exact x5I am 11 e7 high.eq ay lm O ie I;obtain Q|Q:=step53 k 1108;exact x5I am 12 e7 high.eq Q lm K e6 ie J;exact x5y al 20 V cm O lm K high.eq Q D ut e8 y7 F eq7;exact x5J ap 8 F O high.w2 ie a1;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=ubS (ubj a) (by decide) 0;exact x5I am 13 e7 O ay high.eq lm ie I;obtain Q|Q:=step53 k 1108;exact x5I am 14 e7 e6 Q lm K high.eq ie J;exact x5y al 21 high.eq O V lm K eq7 F D ut e8 y7 Q cm;exact x5J ap 8 F O high.w2 ie a1
    ·exact x5E aj 24 ge8 e6 f0 K e5 cm high.w2 high.w5 e8 U uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases bq K with D|⟨D,O⟩|D;exact x5x ai 5 av high.eq e6 a4 D e9 e5 g0 un e8 y K;exact x5x ai 6 g0 av a4 high.eq e6 e9 K e5 un O y D;rcases h.ubv high with ⟨F,a1⟩|⟨F,a1,a9,b2⟩|⟨F,a1,a9,b2⟩|⟨F,a1,a9,b2,b5⟩|⟨F,a1,a9,b2,b5⟩;rcases h.cash67 with I|⟨I,a2⟩;exact x5V aq 0 F I;rcases h.vCases with Q|⟨Q,a5,c0,c1,c4,c9⟩;exact x5x ai 7 e6 a4 av Q high.eq K e5 lm un e8 y D;exact x5V aq 0 F c4;rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;exact x5y al 22 e6 I a4 lm high.eq g1 K e5 F ut e8 y D;exact x5x ai 8 I high.w2 a4 high.eq f0 K e5 uv e8 y a2 D;rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;exact x5y al 23 a4 K g1 lm e5 a1 I F ut e8 y high.eq D;exact x5J ap 3 a9 f0 high.w2 e5 I a2;exact x5y al 24 f0 a9 high.eq lm a1 a4 K F ut e8 y ie D;exact x5y al 25 a4 K a1 high.eq a9 f0 lm F ut e8 y ie D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases bt K with D|⟨D,O,V⟩|D;exact x5x ai 9 av a4 e6 D high.eq e9 e5 g0 un e8 y K;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=h.byR74 1023;exact x5J ap 11 e5 e6 I g1 lm K e7;exact x5x ai 10 K g0 F e6 high.eq I e9 cm av O y e5 D;obtain I|I:=h.byR74 1024;exact x5Q aw 6 I e6 a1 high.eq F e5 K high.w2;exact x5x ai 11 I a4 e6 high.eq K ie f0 uv O y a1 D;exact x5E aj 25 D K f0 e6 e5 high.w5 cm high.w2 e8 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact x5x ai 12 av high.eq e6 high.w2 a4 e9 e5 g0 un e8 y K
theorem K9v:MixRules62 .skip 128 ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hc
  have e6:=h.bi
  have e8:=h.q.hv.1
  have e9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨S,W,a3,a8⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩
  ·rcases h.ucJ with ⟨D,O⟩|⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩
   ·obtain F|F:=h.byT74 0
    ·exact x5E aj 26 erz h.so e5 e6 e8 ezr F S a3 a8 ez D
    ·obtain I|I:=step53 k (-1)
     ·exact x5E aj 27 h.q.hs e9 re e5 h.so e8 S I a3 a8 F
     ·rcases h.vCases with Q|⟨Q,a5,c0,c1,c4,c9⟩
      ·exact x5E aj 28 I S Q erz e5 e6 ez re a3 a8 F
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       exact x5V aq 1 c4 D
   ·obtain F|F:=step53 k (-1)
    ·exact x5E aj 29 h.q.hs e9 re e5 h.so e8 S ut a3 a8 F
    ·rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩
     ·obtain Q|Q:=step53 r 0;exact x5E aj 30 S I erz ezr e5 e6 Q F h.pay.pole.1 re a3 a8;obtain j|j:=ubS (ubj a) (by decide) 0;exact x5y al 26 O S j I e5 e6 ay ez ut a3 a8 erz Q;obtain l|l:=step53 e 0;exact x5E aj 31 F l h.so S e5 e6 I Q ut a3 a8;exact x5y al 27 S erz l e5 e6 ez e8 ut a3 a8 h.oddLimit j
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      exact x5x ai 13 S O ez vr e9 e5 e6 h.q.hi ut a3 a8 a2
   ·exact x5x ai 14 h.so O ez S e5 e6 erz V h.pay.pole.1 ut a3 a8 ezr
   ·exact x5x ai 15 V ez S ut e5 e6 erz h.q.hi h.so a3 a8 O
   ·exact x5x ai 15 V ez S ut e5 e6 erz h.q.hi h.so a3 a8 O
   ·exact x5x ai 16 V ez S e5 e6 erz h.q.he.1 ut a3 a8 h.so O
   ·exact x5x ai 17 V ez S e5 h.q.he.1 h.so e6 erz ut a3 a8 O
  ·exact x5E aK 0 ez e8 e5 e6 erz e9 h.q.hr ut h.q.hX W S
  ·exact x5E aK 1 ez e8 e5 e6 erz e9 h.q.hr ut h.q.hX W S
  ·exact x5E aK 2 ez h.q.hr e5 e6 erz e9 ut h.q.hX W e8 S
  ·exact x5E aK 3 h.q.he.2 ez kwz e5 e6 e8 kz ut h.q.hX W S
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,bo,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨S,W⟩|⟨S,W⟩|⟨S,W,a3⟩|⟨S,W,a3⟩|⟨S,W⟩;rcases hf with D|D;exact x5x ai 18 h.q.hK D e5 h.q.hi h.so h.q.hc h.bi h.q.hv.2 ut h.q.hX W hg;exact x5y al 28 S D e5 h.so h.q.ha h.q.hc h.bi h.q.hv.2 h.q.hv.1 ut h.q.hX W hg;exact x5x ai 19 h.so S h.q.hv.2 h.q.hi bo gr h.bi e5 ut h.q.hX W cm;exact x5x ai 20 h.so ie e5 bo gr h.bi cm h.q.hi ut h.q.hX a3 S;exact x5x ai 21 hw ie e5 bo gr h.bi ut cm h.q.hi h.q.hX a3 S;exact x5x ai 22 hw ie e5 bo gr h.bi cm h.q.hi ut h.q.hX W S
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.bi
  have e6:=h.q.he.2
  have e7:=h.so
  have e8:=h.q.hv.2
  have e9:=h.q.hc
  have f0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B,o⟩|⟨J,U,B⟩
   ·rcases nu with D|D;exact x5z aA 5 hk e8 e7 h.q.ha D e9 e5 e6 f0 ut J hX U hg;exact x5y al 29 e7 hk e8 h.q.hi D e9 e5 e6 ut J hX U hg
   ·rcases nu with D|D;exact x5z aA 6 hk e8 e7 h.q.ha D e9 e5 e6 f0 ut o J hg xmu;exact x5y al 30 e7 hk e8 h.q.hi D e9 e5 e6 ut o J hg xmu
   ·rcases nu with D|D;exact x5z aA 7 hk e8 e7 h.q.ha J e9 e5 e6 f0 ut hg D xmu o;exact x5y al 31 e7 hk e8 h.q.hi J e9 e5 e6 ut hg D xmu o
   ·rcases nu with D|D
    ·exact x5z aA 8 hk e8 e7 rv D e9 e5 e6 av h.pay.pole.1 un re hg xmu B
    ·rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩
     ·rcases h.uCases with I|⟨I,a2,b3,b1,b4⟩;rcases uca nuq with Q|⟨Q,a5⟩;exact x5y ao 0 e7 hk e6 F D K e5 e8 ut U cm Q B;obtain j|j:=step53 k (-1);exact x5Q aw 0 e8 re f0 ie h.b0 e7 hk j;obtain l|l:=step53 b 0;exact x5x ai 23 re F l hk K e5 e7 j ut U cm B;exact x5x ai 24 re j ie K e5 e6 hk ut U cm l B;exact x5x ai 25 uk hk e6 a2 K e5 uv e8 U cm ur I B
     ·have vr:=hv F
      rcases uca nuq with I|⟨I,a2⟩;exact x5y ao 1 e7 hk e8 D K e5 h.q.hi e6 ut U cm I B;obtain Q|Q:=h.byR74 0;exact x5N aG 0 vr e6 Q;exact x5x ai 26 Q ie h.q.hi e6 K e5 e7 ut U cm hk B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;exact x5z aA 9 hk e8 e7 h.q.ha D f0 e5 e6 cm ut y re xmu K;exact x5y ao 2 e7 hk e8 D e6 e5 cm re ut y rv xmu K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hv.2
  have e7:=h.bi
  have e8:=h.q.hv.1
  have e9:=h.so
  have f0:=h.q.hX
  have g0:=h.q.ha
  have g1:=h.q.hi
  have g2:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,bq,bt,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·have extra:=mainY K
   simp only[Main,ubq,skipSpec] at extra
   specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B⟩|⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B,_⟩|⟨J,U⟩
   ·exact x5I am 15 hw high.eq h.b0 e6 e8 e9 g0 J hg
   ·exact x5I am 16 e8 g0 e6 J h.b0 hw e9 high.eq hg
   ·exact x5y ao 3 hw e9 e8 la e5 g2 ut e6 hg high.eq f0 B J
   ·rcases h.uCases with D|⟨D,O,V,a0,c2⟩;obtain F|F:=step53 r 115;obtain I|I:=step53 k 69;exact x5I am 17 I high.eq e6 e8 g0 e9 h.b0 hg J;exact x5y ao 4 e5 high.eq av I g2 la F hg ie h.pay.pole.1 e8 f0 U J;rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;exact x5x ai 27 F e6 e5 K e7 I J ut f0 U e9 cm;obtain Q|Q:=step53 r 116;exact x6i aH 4 b1 Q J a2 hg high.eq;exact x5y ao 5 cm Q g1 e5 K e7 J high.eq ut f0 U a2 ie;exact x5y ao 6 e5 high.eq e9 V e6 g2 hg uv O e8 f0 U e7 J
   ·rcases h.uCases with D|⟨D,O,V,a0,c2⟩;obtain F|F:=step53 r 102;obtain I|I:=h.byR74 50;exact x5O aB 7 h.b0 high.eq e6 e8 g0 e9 I hg e5 J;exact x5O aB 8 F I high.eq h.b0 g0 e8 e9 hg ie J;rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;exact x5x ai 28 e5 F e9 K e7 I cm ut B o e6 J;obtain Q|Q:=h.byR74 51;exact x5J ap 12 e5 a2 Q b1 hg high.eq J;exact x5y ao 7 high.eq Q e6 K e7 g1 ie cm ut B o a2 J;exact x5y ao 8 e5 high.eq uv e9 V g2 hg e6 O e8 B o e7 J
   ·rcases h.uCases with D|⟨D,O,V,a0,c2⟩;obtain F|F:=h.byR74 44;exact x5y ao 9 la e6 e5 e8 high.eq g2 h.b0 hg F ut U B J;exact x5y ao 10 hg high.eq e9 e5 F e6 g2 la e7 ut U B J;exact x5y ao 11 uv e9 e6 V high.eq g2 hg e5 O e8 U B e7 J
   ·clear*- J extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first|contradiction|omega
   ·rcases se K J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0,c2⟩|⟨D,O,V,a0,c2⟩;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;exact x5y ao 12 av e6 high.w2 e5 K e7 lm cm high.eq D F f0 y7 J;exact x5V aq 0 D b5;exact x5y ao 13 high.eq e5 e8 V K e7 cm ie ut f0 y7 high.w2 J;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;exact x5y ao 14 cm g0 lm K e7 e5 O F ut f0 y7 high.eq J;exact x5J ap 2 g1 V high.w2 e5 F a1;exact x5y ao 15 e5 V high.eq lm K e7 O cm ut f0 y7 ie J;exact x5y ao 16 e5 cm O V K e7 high.eq lm ut f0 y7 ie J
    ·exact x5x ai 29 ge8 e5 g1 K e7 high.w5 cm high.w2 e6 ut f0 U
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases bq K with D|⟨D,O⟩|D;exact x5y ao 17 e8 high.eq e6 a4 e7 D la e5 e9 ut f0 y K;exact x5y ao 18 e9 la a4 high.eq e6 e7 K e5 e8 ut f0 y D;exact x5x ai 30 D g1 a4 e5 e7 high.w5 K high.w2 e6 ut f0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases bt K with D|⟨D,O,V⟩|D;exact x5y ao 19 e8 a4 e6 D e7 high.eq la e5 e9 ut f0 y K;rcases h.uCases with F|⟨F,a1,a9,b2,b5⟩;rcases h.ubv high with ⟨I,a2⟩|⟨I,a2,b3,b1⟩|⟨I,a2,b3,b1⟩|⟨I,a2,b3,b1,b4⟩|⟨I,a2,b3,b1,b4⟩;obtain Q|Q:=h.byT74 0;exact x5N aG 2 I F Q;obtain j|j:=h.byR74 127;exact x5J ap 13 e8 g0 lm e5 K j e6;rcases h.vCases with l|⟨l,b9,c3,c8,d1,e0⟩;exact x5x ai 31 Q cm j K e7 ie l e5 V y e9 D;exact x5V aq 1 d1 I;rcases h.vCases with Q|⟨Q,a5,c0,c1,c4,c9⟩;obtain j|j:=h.byR74 127;exact x5J ap 14 e6 j g0 e8 K e5 lm;obtain l|l:=step53 r 256;exact x5y ao 20 ie cm av g0 j high.eq e7 e9 l h.pay.pole.1 Q V y D;exact x5y ao 21 ie K e6 ut high.eq e7 cm l Q V y b3 D;obtain j|j:=h.byR74 128;exact x5Q aw 7 Q e6 a5 j high.eq K e5 high.w2;exact x5y ao 22 a4 e6 g1 K j high.eq e7 ie ut V y a5 D;rcases h.vCases with Q|⟨Q,a5,c0,c1,c4,c9⟩;obtain j|j:=step53 w 512;obtain l|l:=h.byR74 127;exact x5Q aw 8 a2 l high.eq lm g0 K high.w2 e5;exact x5y ao 23 a4 K j l high.eq b3 e7 g1 D ut V y Q;obtain l|l:=ubS (ubj a) (by decide) 0;exact x5I am 18 a2 j ay e5 high.eq lm Q l K;obtain s|s:=step53 b 0;exact x5z aA 10 s K lm high.eq D a2 e5 ya cm ut V y Q l;exact xnr aN 1 e5 Q e7 a2 s;exact x5J ap 15 Q e5 g1 high.w2 b3 a5;obtain Q|Q:=ubS (ubj a) (by decide) 0;exact x5I am 19 ie lm high.eq Q a2 ay e8;obtain j|j:=step53 k 255;exact x5I am 20 lm high.eq e8 ie e6 K j D;exact x5y ao 24 e5 ie e8 j a4 e9 a2 high.eq K ut V y D;obtain Q|Q:=ubS (ubj a) (by decide) 0;exact x5I am 21 ie a2 high.eq ay lm Q e8;obtain j|j:=step53 k 255;exact x5I am 22 high.eq K ie lm e8 e6 j D;exact x5y ao 25 e5 e9 K high.eq a2 a4 j e8 ie ut V y D;rcases h.cash67 with I|⟨I,a2⟩;exact x5V aq 0 a1 I;obtain Q|Q:=step53 r 257;exact x5J ap 16 lm Q e6 a9 e8 K ie;exact x5x aO 0 K cm a1 Q e6 uv e5 e7 e9 V y F D;exact x5x aO 1 D K g1 e5 e7 high.w5 cm high.w2 e6 ut f0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact x5y ao 26 high.eq e6 high.w2 a4 lm la e5 e9 e7 ut f0 y cm
end ProximityPrize.SubmissionBinaryLower.ube.ubf
