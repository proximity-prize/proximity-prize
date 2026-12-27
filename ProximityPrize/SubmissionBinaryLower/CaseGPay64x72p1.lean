import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.TLongNarrow68
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace _S129_0
def qA0:Int:=68544
def qA1:Int:=14928
def qA2:Int:=42752
def qA3:Int:=59712
def qA4:Int:=19904
def qA5:Int:=43008
def qA6:Int:=102464
def qA7:Int:=39360
def qA8:Int:=10176
def qA9:Int:=29184
def qB0:Int:=58614
def qB1:Int:=27646
def qB2:Int:=94336
def qB3:Int:=16960
def qB4:Int:=119424
def qB5:Int:=25440
def qB6:Int:=77376
def qB7:Int:=39808
def qB8:Int:=78720
def qB9:Int:=32386
def qC0:Int:=82314
def qC1:Int:=20352
def qC2:Int:=179136
end _S129_0
open _S129_0
open ProximityPrize.SubmissionBinaryLower.JCells73
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _R:=FQ.R
namespace _S129_1
def Yt:_R:=.le Q5 QaG
def Yu:_R:=.le Qfn Q5
def Yh:_R:=.le QiB QD2
def YA:_R:=.le Qn QiB
def Yk:_R:=.le W3c QiB
def YD:_R:=.le QiB QhC
def YE:_R:=.le Qwa QiB
def Yq:_R:=.le QW XI9
def Yr:_R:=.le (.sub Z9 Vp) Q9
def Ys:_R:=.le (.add (.add (.sub QIw Qcr) Q9) QF) (.sub (.add QkI (.mul 31 QI)) Q1)
def YF:_R:=.eq QD5 QhC
def YG:_R:=.le QkV QD5
def Yv:_R:=.le QDZ QF
def Yw:_R:=.eq QJ (.sub (.add Vc QH) QI)
def Yx:_R:=.le (.add (.sub Qcr QhR) Q9) WHc
def Yc:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 29184 WN) (.mul 29184 QI)) (.mul (-78720) QJ)) (.mul 18816 QH)) (.mul 20544 WD)) (.mul (-39360) QF)) (.mul (-10368) WO)) (.mul 856 QQ)) (.mul 80609280 Q8)) (.mul 1185 Q4)) (.mul 384 QS)) (.mul 661 QP)) Qn
def Yl:_R:=.le (.add Q3h QLQ) QP
def Yy:_R:=.le ZU QD2
def Yz:_R:=.eq ZU QD0
def Ya:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 29184 WN) (.mul 29184 QI)) (.mul (-78720) QJ)) (.mul 18816 QH)) (.mul 20544 WD)) (.mul (-39360) QF)) (.mul (-10368) WO)) (.mul 856 QQ)) (.mul 78720 QF)) (.mul 80609280 Q8)) (.mul (-12162) Q4)) (.mul 1185 QS)) (.mul 384 QP)) (.mul 661 QK)) Qn
def Ym:_R:=.le (.add Q3h QLQ) QK
def Yg:_R:=.le ZU Wys
def Yb:_R:=.le Wys QK
def Yj:_R:=.le ZU Qwa
def Yd:_R:=.le QD2 QK
def Yo:_R:=.le Q0 XjN
def Ye:_R:=.le (.add QD0 X9) QK
def YB:_R:=.le (.add QD0 VC) QK
def Yi:_R:=.le (.add QD0 Qao) QK
def Yf:_R:=.le (.add QD2 QAk) QP
def YC:_R:=.le (.mul 4 (.sub (.sub XIY Q9) QW)) WI
def Yp:_R:=.le (.add QD0 Qcd) QK
end _S129_1
open _S129_1
private abbrev _L:=List FQ.C
private abbrev YY:_L:=[⟨[Yt,Yu,ZdS],[1,1,4]⟩,⟨[QjS,QqH,ZSF],[1,4,1]⟩,⟨[QjS,ZSG,QqH],[1,1,4]⟩,⟨[QjS,QqH,ZSG],[1,4,1]⟩,⟨[QjS,QqH,Xfs],[1,4,1]⟩,⟨[QjS,ZSF,QqH],[1,1,4]⟩,⟨[Qjd,Vi,Qgx],[1,1,1]⟩]
private theorem YR:WidePrice73.allOkay73 2 YY=true:=by decide +kernel
private abbrev YZ:_L:=[⟨[QyS,Qmm],[4,-1]⟩,⟨[QCa,Qmm],[1,-1]⟩,⟨[Wav,Qmm],[1,-1]⟩,⟨[Wfw,Qmm],[1,-1]⟩,⟨[QyS,QEW],[4,1]⟩,⟨[QCa,QEW],[1,1]⟩,⟨[Wav,QEW],[1,1]⟩,⟨[Wfw,QEW],[1,1]⟩,⟨[Wav,Yh],[-1,1]⟩,⟨[Wav,Wfw],[-1,1]⟩,⟨[YA,Wxg],[1,1]⟩,⟨[Qfj,Qmm],[1,-1]⟩,⟨[Qfj,QEW],[1,1]⟩,⟨[QCa,Qfj],[-1,1]⟩,⟨[Wfv,QNd],[1,1]⟩,⟨[Qfj,QNd],[1,1]⟩,⟨[Qmm,QEW],[1,1]⟩,⟨[Wfv,QEW],[1,1]⟩,⟨[QEW,Qmm],[1,1]⟩]
private theorem YH:WidePrice73.allOkay73 3 YZ=true:=by decide +kernel
private abbrev Y9:_L:=[⟨[QEW,Qfj],[1,1]⟩,⟨[QEW,Wfv],[1,1]⟩,⟨[Qfj,Yk],[1,1]⟩,⟨[Wfv,Yk],[1,1]⟩,⟨[Qmm,Yk],[1,1]⟩,⟨[Qfj,QDR],[1,1]⟩,⟨[Wfv,QDR],[1,1]⟩,⟨[Qmm,QDR],[1,1]⟩,⟨[YD,Qwv],[1,-1]⟩,⟨[Qwv,YE],[1,1]⟩]
private theorem YK:WidePrice73.allOkay73 3 Y9=true:=by decide +kernel
private abbrev Jb:_L:=[⟨[Qa,XFZ,XGx,Xo,Vd,ZH],[1,1,1,2,-3,1]⟩,⟨[Qmn,Vcr,Vb1,QK9,Vd],[-5,1,1,1,1]⟩,⟨[Zvx,ZH,ZvZ,XE9,Qkr],[1,-5,1,1,1]⟩,⟨[Qmn,WPt,XGy,Xd7,ZH],[-5,1,1,1,1]⟩]
private theorem YW:WidePrice73.allOkay73 6 Jb=true:=by decide +kernel
private abbrev Jc:_L:=[⟨[Zh,Qk,Va6,QnE,Wz,VcR,Va1,Vaj],[12,4,12,4,28,12,4,-1]⟩]
private theorem Jh:WidePrice73.allOkay73 7 Jc=true:=by decide +kernel
private abbrev Jd:_L:=[⟨[Qq7,Yq,Qo,Yr,Ys,Qj,Qa,Xn,YF],[2,4,1,1,1,2,51,43,-1]⟩,⟨[Qq7,Yq,Qo,Yr,Ys,Qj,Qa,Xn,YG],[2,4,1,1,1,2,51,43,1]⟩,⟨[Qa,WpC,XE4,Qo,W0U,Qi,XE3,XfC,QuO],[14,1,2,6,6,2,6,10,12]⟩,⟨[WE7,WwF,Qw,Q2r,Qo,ZdF,Wz,XEi,WaV],[5,-1,2,6,14,2,1,1,2]⟩,⟨[Qa,Qk,W0T,Zue,Qo,Qf9,ZuM,Zun,QuO],[14,1,6,1,2,5,2,-1,2]⟩,⟨[Xfr,Qnf,Q2r,Qo,Wz,Va2,QM,WaV,X97],[20,-4,24,56,4,8,8,8,-1]⟩,⟨[Qa,Qnf,W0A,W1r,W1C,W1M,W0V],[3,2,1,2,1,1,3]⟩,⟨[Qa,WPt,ZeI,XEo,XEv,XFa,WPI],[3,2,1,2,1,3,1]⟩,⟨[Qa,Qnf,W0A,W0V,W1r,W1M,W1C],[3,2,1,3,2,1,1]⟩]
private theorem YT:WidePrice73.allOkay73 8 Jd=true:=by decide +kernel
private abbrev Je:_L:=[⟨[Qwv,QCl,Qw,Yv,QM,Yw,QLg,Yx,Vs9,Vcp],[1,6,14,6,2,-6,12,2,6,16]⟩,⟨[Xe,WpM,Va0,Qcu,Vni,Qo,Vob,Wp6,Qk,Vl2],[2,-2,2,4,2,2,2,4,8,1]⟩]
private theorem YX:WidePrice73.allOkay73 9 Je=true:=by decide +kernel
private abbrev Jf:_L:=[⟨[Yc,Wr,Qu,Qz,Qc,Qg,Qi,Qe,Qd,Ql],[1,-18816,qA9,qA8,856,QV8,qA8,1185,384,661]⟩,⟨[Yc,Wr,Qu,Qz,Qc,Qg,Qi,Qe,Qd,Qxr],[1,-18816,qA9,qA8,856,QV8,qA8,1185,384,661]⟩,⟨[Yc,Qz,Qc,Qu,Qg,Qi,Qas,Ql1,QjI,Zd],[1,qA8,856,qA9,QV8,qA8,1185,384,661,-4704]⟩,⟨[Yc,Qz,Qc,Qu,Qg,Qi,Qas,Ql1,Qxr,Zd],[1,qA8,856,qA9,QV8,qA8,1185,384,661,-4704]⟩,⟨[Yc,Qi,Qc,Qu,Qz,Qas,QjR,QsP,X7,Qb0],[1,qA8,856,qA9,qA8,1185,384,661,QV8,-4704]⟩,⟨[Yc,Qu,Q6,Qc,Qr,Qg,Qs,Qas,QjR,QsP,Qb0],[1,qA9,qA8,856,qC1,QdZ,5088,1185,384,661,-4704]⟩,⟨[Yc,QC,Qp,QaB,Qa,Qc,Qu,Qg,Qs,Qas,QjR,QsP,Qb0],[1,qA8,qA8,qA8,qC1,856,qA9,QdZ,5088,1185,384,661,-4704]⟩,⟨[Yc,Q6,Qu,Qc,Qr,Qg,Qs,Qas,QjR,QsP,Qb0],[1,qA8,qA9,856,qC1,QdZ,5088,1185,384,661,-4704]⟩,⟨[Yc,QaB,QC,Qu,Qc,Qa,Qp,Qg,Qs,Qas,QjR,QsP,Qb0],[1,qA8,qA8,qA9,856,qC1,qA8,QdZ,5088,1185,384,661,-4704]⟩,⟨[Yc,Qz,Qu,Qc,Qg,Qi,Qas,QjR,QsP,Qb0],[1,qA8,qA9,856,QV8,qA8,1185,384,661,-4704]⟩,⟨[Yc,Qu,Qr,Qc,Q6,Qg,Qs,Qas,QjR,QsP,Qb0],[1,qA9,qC1,856,qA8,QdZ,5088,1185,384,661,-4704]⟩,⟨[Yc,Qu,QC,Qa,Qc,QaB,Qp,Qg,Qs,Qas,QjR,QsP,Qb0],[1,qA9,qA8,qC1,856,qA8,qA8,QdZ,5088,1185,384,661,-4704]⟩,⟨[Yc,Qi,Qc,Qu,Qz,Qas,Qm3,QsP,X7,QeL],[1,qA8,856,qA9,qA8,1185,384,661,QV8,4704]⟩,⟨[Yc,Qu,Q6,Qc,Qr,Qg,Qs,Qas,Qm3,QsP,QeL],[1,qA9,qA8,856,qC1,QdZ,5088,1185,384,661,4704]⟩,⟨[Yc,QC,Qp,QaB,Qa,Qc,Qu,Qg,Qs,Qas,Qm3,QsP,QeL],[1,qA8,qA8,qA8,qC1,856,qA9,QdZ,5088,1185,384,661,4704]⟩,⟨[Yc,Q6,Qu,Qc,Qr,Qg,Qs,Qas,Qm3,QsP,QeL],[1,qA8,qA9,856,qC1,QdZ,5088,1185,384,661,4704]⟩,⟨[Yc,QaB,QC,Qu,Qc,Qa,Qp,Qg,Qs,Qas,Qm3,QsP,QeL],[1,qA8,qA8,qA9,856,qC1,qA8,QdZ,5088,1185,384,661,4704]⟩,⟨[Yc,Qz,Qu,Qc,Qg,Qi,Qas,Qm3,QsP,QeL],[1,qA8,qA9,856,QV8,qA8,1185,384,661,4704]⟩,⟨[Yc,Qu,Qr,Qc,Q6,Qg,Qs,Qas,Qm3,QsP,QeL],[1,qA9,qC1,856,qA8,QdZ,5088,1185,384,661,4704]⟩,⟨[Yc,Qu,QC,Qa,Qc,QaB,Qp,Qg,Qs,Qas,Qm3,QsP,QeL],[1,qA9,qA8,qC1,856,qA8,qA8,QdZ,5088,1185,384,661,4704]⟩,⟨[Yc,QC,WQ,Qh,Qc,Qa,WY,Qg,Qs,Qas,QPs,ZZ,QdG],[1,qC1,qA8,19008,856,qA8,qA9,QdZ,5088,1185,384,661,3984]⟩,⟨[Yc,QC,WQ,Qh,Qc,Qa,WY,Qg,Qs,Qas,QPs,Qxr,QdG],[1,qC1,qA8,19008,856,qA8,qA9,QdZ,5088,1185,384,661,3984]⟩,⟨[Yc,QC,Qh,Qc,Qa,WY,Qg,Qs,WQ,Qas,QPs,Yl,Wba],[1,qC1,19008,856,qA8,qA9,QdZ,5088,qA8,1185,384,661,3323]⟩,⟨[Yc,QC,WQ,Qh,Qc,Qa,WY,Qg,Qs,Qas,QPs,Yl,Yy],[1,qC1,qA8,19008,856,qA8,qA9,QdZ,5088,1185,384,661,3323]⟩,⟨[Yc,QC,WQ,Qh,Qc,Qa,WY,Qg,Qs,Qas,QPs,Qnp,Yz],[1,qC1,qA8,19008,856,qA8,qA9,QdZ,5088,1185,384,661,3984]⟩]
private theorem YO:WidePrice73.allOkay73 13 Jf=true:=by decide +kernel
private abbrev Jg:_L:=[⟨[Yc,Qnt,Q6,Qh,Qc,QwP,Qg,Qs,Qas,QjR,QsP,Qr,Qb0],[1,qA9,qA8,qA9,856,qA9,QdZ,5088,1185,384,661,qB8,-12000]⟩,⟨[Yc,Qa,QC,QaB,Qp,Qc,QwP,Qg,Qs,Qas,QjR,QsP,Qjf,Qb0],[1,107904,qA7,qA0,qA7,856,qA9,QdZ,5088,1185,384,661,qA9,-12000]⟩,⟨[Yc,Qnt,Q6,Qh,Qc,QwP,Qg,Qs,Qas,Qm3,QsP,Qr,QeL],[1,qA9,qA8,qA9,856,qA9,QdZ,5088,1185,384,661,qB8,12000]⟩,⟨[Yc,Qa,QC,QaB,Qp,Qc,QwP,Qg,Qs,Qas,Qm3,QsP,Qjf,QeL],[1,107904,qA7,qA0,qA7,856,qA9,QdZ,5088,1185,384,661,qA9,12000]⟩,⟨[Ya,Qa,QeE,Qq,Z1,Qf,Qc,Qk,Qh,Qg,Qs,W3,Q2l,Ym,WC],[1,52964,13292,66256,19836,3116,856,3116,26896,QdZ,5088,1185,384,661,14422]⟩,⟨[Ya,Qf,Qfe,Qq,Qa,Qp,Qc,Qk,QeE,Qg,Qs,W3,Q2l,Qk8,WC],[1,9728,992,qA7,qA4,448,856,9728,qA4,QdZ,5088,1185,384,661,qB1]⟩,⟨[Ya,Qf,Zd,Qp,Qa,Qc,Qk,Qq,QeE,Qg,Qs,W3,Qm4,Qk8,WC],[1,9728,160,448,qA4,856,9728,qA7,qA4,QdZ,5088,1185,384,661,qB1]⟩,⟨[Ya,Xb,Zd,Qq,Wqc,Vx,Qk,Qa,Qg,Qs,W3,Qm4,Qk8,Qf,Qo],[1,856,160,qB7,qA4,11306,9728,qB7,QdZ,5088,1185,384,661,9728,19456]⟩,⟨[Ya,Qf,Qq,Qc,Qe7,QdW,Qk,Qo,Qa,Qg,Qs,Qd,QId,Qk8,QnI],[1,9728,qB7,856,7742,12162,9728,7294,qB7,QdZ,5088,1185,384,661,992]⟩,⟨[Ya,ZJ,Qq,Vx,Qe7,Qh,Xb,Qa,Qg,Qs,W3,QId,Qk8,QeL],[1,qA9,qB8,11306,qA8,qA9,856,107904,QdZ,5088,1185,384,661,5856]⟩,⟨[Ya,Qf,Qp,Qbn,Qa,QeE,Qq,Qk,Qs,Qrt,Qg,W3,QId,Qk8,QeL],[1,9728,448,-856,qA4,qA4,qA7,9728,5088,-28502,QdZ,1185,384,661,992]⟩,⟨[Ya,QhT,Qf,Qp,Qq,Qa,QeE,Qk,Qs,QbI,Qg,W3,QId,Qk8,QeL],[3,-84650,qA9,1344,118080,qA3,qA3,qA9,15264,856,241812576,3555,1152,1983,2976]⟩,⟨[Ya,QeE,Qp,Qq,Qa,Qh3,QeL,Qk,Qs,Qf,Qg,W3,QId,Qk8,Qy8],[1,qA4,448,qA7,qA4,856,992,9728,5088,9728,QdZ,1185,384,661,qB1]⟩,⟨[Ya,ZJ,Qq,Vx,Qe7,Qh,Qs,Xb,Qg,Qa,W3,Qnp,Qk8,QGx],[1,qA9,qB8,11306,qA8,qA9,5088,856,QdZ,107904,1185,384,661,4704]⟩,⟨[Ya,ZJ,Qbn,Qq,Qh,QdW,Qrt,Qa,Qg,Qs,W3,Qnp,Qk8,QGx],[1,qA9,-856,qB8,qA7,qA8,1130,107904,QdZ,5088,1185,384,661,4704]⟩,⟨[Ya,Qf,Qp,Qq,Qa,QbI,QeE,Qk,Qs,QhT,Qg,W3,Qnp,Qk8,Yg],[3,qA9,1344,118080,qA3,856,qA3,qA9,15264,-84650,241812576,3555,1152,1983,480]⟩,⟨[Ya,Qf,Qp,Qq,Qa,Qh3,QeE,Qk,Qs,Qy8,Qg,W3,Qnp,Qk8,Yg],[1,9728,448,qA7,qA4,856,qA4,9728,5088,qB1,QdZ,1185,384,661,160]⟩,⟨[Ya,ZJ,Qq,Vx,Qe7,Qh,Qg,Xb,Qa,Qs,W3,Qm4,Qk8,Qbl],[1,qA9,qB8,11306,qA8,qA9,QdZ,856,107904,5088,1185,384,661,4704]⟩,⟨[Ya,ZJ,Qbn,Qq,Qh,QdW,Qrt,Qa,Qg,Qs,W3,Qm4,Qk8,Qbl],[1,qA9,-856,qB8,qA7,qA8,1130,107904,QdZ,5088,1185,384,661,4704]⟩,⟨[Ya,ZJ,Qq,Qh,QhT,QdW,Xb,Qa,Qg,Qs,W3,Qm4,Qk8,Qbl],[1,qA9,qB8,qA7,1130,qA8,856,107904,QdZ,5088,1185,384,661,4704]⟩,⟨[Ya,Qf,Qp,Qq,Qa,Qh3,QeE,Qk,Qs,Qy8,Qg,W3,Qm4,Qk8,XY],[1,8448,768,40320,21504,856,19584,9408,5088,27006,QdZ,1185,384,661,960]⟩,⟨[Ya,Qf,Qy,XQ,Qa,Vx,Qk,Qq,Qg,Qs,Xb,Yb,VY,Ww,V0],[1,1856,640,3936,qA7,11306,1856,qA7,QdZ,5088,856,661,1185,15968,384]⟩,⟨[Ya,Z4,Qr,Vx,Qk,Xb,QnE,Qf,Qg,Qs,W3,Qxr,Qht,Qdw],[1,qA7,qB7,11306,9728,856,qA4,9728,QdZ,5088,1185,384,661,160]⟩,⟨[Ya,Qo,Qa,QnE,QZf,Vx,Qr,Xb,Qg,Qs,W3,Qxr,Qht,Qdw],[1,qA7,qA9,qA8,qA9,11306,qB8,856,QdZ,5088,1185,384,661,2592]⟩]
private theorem YQ:WidePrice73.allOkay73 14 Jg=true:=by decide +kernel
private abbrev Y0:_L:=[⟨[Ya,V9,QwB,Qq,Qf,QB,Qc,Qk,Qo,Qa,Qg,Qs,W3,Q2l,Ym,WC],[5,1687,qA3,qB4,qA0,qA3,4280,qA0,qB6,qA3,QB0,qB5,5925,1920,3305,qB0]⟩,⟨[Ya,Qf,V9,Qq,Qo,Qc,Qk,Wy,QwB,Qg,Qi,W3,Q2l,Qk8,WC],[5,qA0,4992,qA3,137088,4280,qA0,qA3,qA3,Qnz,128256,5925,1920,3305,qB0]⟩,⟨[Ya,WC,Zd,WEX,Qp,Qf,Qc,Qk,Wy,QwB,Qg,Qi,W3,Qm4,Qk8,ZSC],[5,qB0,10752,196800,qA3,qA0,4280,qA0,qA3,qA3,Qnz,128256,5925,1920,3305,196800]⟩,⟨[Ya,Qa,Zd,Qbn,QB,QwB,Qq,Qk,Qf,Qo,Qg,Qs,W3,Qm4,Qk8,Qrt],[5,qA3,10752,-4280,qA3,qA3,qB4,qA0,qA0,qB6,QB0,qB5,5925,1920,3305,-62894]⟩,⟨[Ya,QbI,Qo,Qf,QB,QwB,Zd,Qk,Qq,Qa,Qg,Qs,W3,Qm4,Qk8,QhT],[15,4280,232128,205632,qC2,qC2,32256,205632,358272,qC2,1209062880,76320,17775,5760,9915,-184402]⟩,⟨[Ya,Zd,Qo,Qf,QB,Qh3,QwB,Qk,Qq,Qa,Qg,Qs,W3,Qm4,Qk8,Qy8],[5,10752,qB6,qA0,qA3,4280,qA3,qA0,qB4,qA3,QB0,qB5,5925,1920,3305,qB0]⟩,⟨[Ya,Qf,Wy,Qbn,QwB,Qq,Qk,Yj,Qrt,Qg,Qi,W3,QId,Qk8,Qo],[5,qA0,qA3,-4280,qA3,qA3,qA0,4992,-62894,Qnz,128256,5925,1920,3305,137088]⟩,⟨[Ya,QhT,Qf,Wy,Qo,QwB,Qk,Qq,QbI,Qg,Qi,W3,QId,Qk8,Yj],[15,-184402,205632,qC2,411264,qC2,205632,qC2,4280,1209139200,384768,17775,5760,9915,14976]⟩,⟨[Ya,QwB,Qq,Wy,Qo,Qh3,Yj,Qk,Qf,Qg,Qi,W3,QId,Qk8,Qy8],[5,qA3,qA3,qA3,137088,4280,4992,qA0,qA0,Qnz,128256,5925,1920,3305,qB0]⟩,⟨[Ya,Qf,Qq,Qo,QbI,QwB,Qk,Wy,QhT,Qg,Qi,W3,Qnp,Qk8,Yg],[15,205632,qC2,411264,4280,qC2,205632,qC2,-184402,1209139200,384768,17775,5760,9915,32256]⟩,⟨[Ya,Qf,Wy,Qo,Qh3,QwB,Qk,Qq,Qy8,Qg,Qi,W3,Qnp,Qk8,Yg],[5,qA0,qA3,137088,4280,qA3,qA0,qA3,qB0,Qnz,128256,5925,1920,3305,10752]⟩,⟨[Ya,XY,Qq,ZJ,Qh3,QwB,Qk,Qo,Qy8,Qa,Qg,Qi,W3,Qm4,Qk8,Wy],[1,9408,31296,1344,856,9792,9408,17472,7422,22848,QV8,19200,1185,384,661,9792]⟩,⟨[Ya,Qy,Qp,VA,Qc,Qk,Qa,Qq,Qg,Qs,QfT,Qfy,ZI,QtM,Qf,WC],[1,640,448,9952,856,9728,qA4,qA7,QdZ,5088,8767,384,661,1185,9728,qB1]⟩,⟨[Ya,Qy,Qp,VA,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qfy,Qht,QfT,Qf,Qbc],[1,640,448,9952,856,9728,qA4,qA7,QdZ,5088,qB1,384,661,9952,9728,1185]⟩,⟨[Ya,Qy,Qp,VA,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qfy,VY,QfT,Qf,Yb],[1,640,448,9952,856,9728,qA4,qA7,QdZ,5088,qB1,384,1185,9952,9728,661]⟩,⟨[Ya,Qy,Qp,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qfy,Qht,QfT,VA,Qf,Qbc],[1,640,448,856,9728,qA4,qA7,QdZ,5088,qB1,384,661,9952,9952,9728,1185]⟩,⟨[Ya,Qy,Qp,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qfy,VY,QfT,VA,Qf,Yb],[1,640,448,856,9728,qA4,qA7,QdZ,5088,qB1,384,1185,9952,9952,9728,661]⟩,⟨[Ya,Qy,Qp,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qfy,Qht,QfT,Qf,VA,Qbc],[1,640,448,856,9728,qA4,qA7,QdZ,5088,qB1,384,661,9952,9728,9952,1185]⟩,⟨[Ya,Qy,Qp,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qfy,VY,QfT,Qf,VA,Yb],[1,640,448,856,9728,qA4,qA7,QdZ,5088,qB1,384,1185,9952,9728,9952,661]⟩,⟨[Ya,Qp,Qy,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qfy,VY,QfT,Qf,VA,Yb],[1,448,640,856,9728,qA4,qA7,QdZ,5088,qB1,384,1185,9952,9728,9952,661]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,WC,Qfy,Qht,QfT,VA,Qbc],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,qB1,384,661,9952,9952,1185]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,WC,Qfy,VY,QfT,VA,Yb],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,qB1,384,1185,9952,9952,661]⟩,⟨[Ya,Qjj,Qp,VA,Qc,Qk,Qq,Qg,Qs,Qa,Qfy,ZI,QfT,Qf,Qy,WC],[1,1185,448,9952,856,9728,qA7,QdZ,5088,qA4,384,661,9952,9728,640,qB9]⟩,⟨[Ya,Qp,VA,Qc,Qk,Qjj,Qg,Qs,WC,Qa,Qfy,Qht,QfT,Qf,Qy,Qq],[1,448,9952,856,9728,1185,QdZ,5088,qB9,qA4,384,661,9952,9728,640,qA7]⟩,⟨[Ya,Qp,VA,Qc,Qk,Qa,Qjj,Qg,Qs,WC,Qfy,Qht,QfT,Qf,Qy,Qq],[1,448,9952,856,9728,qA4,1185,QdZ,5088,qB9,384,661,9952,9728,640,qA7]⟩,⟨[Ya,Qp,VA,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qfy,VY,QfT,Qf,Qy,Yb],[1,448,9952,856,9728,qA4,qA7,QdZ,5088,qB1,384,1185,9952,9728,640,661]⟩,⟨[Ya,Qf,Qjj,Qp,Qa,Qy,Qc,Qk,Qg,Qs,Qq,Qfy,ZI,QfT,VA,WC],[1,9728,1185,448,qA4,640,856,9728,QdZ,5088,qA7,384,661,9952,9952,qB9]⟩,⟨[Ya,Qf,Qp,Qa,Qjj,Qc,Qk,Qg,Qs,WC,Qq,Qfy,Qht,QfT,VA,Qy],[1,9728,448,qA4,1185,856,9728,QdZ,5088,qB9,qA7,384,661,9952,9952,640]⟩,⟨[Ya,Qf,Qp,Qa,Qq,Qc,Qk,Qg,Qs,WC,Qjj,Qfy,Qht,QfT,VA,Qy],[1,9728,448,qA4,qA7,856,9728,QdZ,5088,qB9,1185,384,661,9952,9952,640]⟩,⟨[Ya,Qf,Qp,Qa,Qy,Qc,Qk,Qq,Qg,Qs,WC,Qfy,VY,QfT,VA,Yb],[1,9728,448,qA4,640,856,9728,qA7,QdZ,5088,qB1,384,1185,9952,9952,661]⟩,⟨[Ya,Qf,Qy,VA,Qh,Qc,Qk,Qa,Qq,Qg,Qs,X1,QiL,WC,Qht,Qbc],[1,9728,640,9952,448,856,9728,qA4,qB7,QdZ,5088,384,9952,qB1,661,1185]⟩,⟨[Ya,Qf,Qy,VA,Qh,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,Qht,QiL,Qbc],[1,9728,640,9952,448,856,9728,qA4,qB7,QdZ,5088,384,qB1,661,9952,1185]⟩]
private theorem YJ:WidePrice73.allOkay73 15 Y0=true:=by decide +kernel
private abbrev Y1:_L:=[⟨[Ya,Qf,Qy,VA,Qh,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,VY,QiL,Yb],[1,9728,640,9952,448,856,9728,qA4,qB7,QdZ,5088,384,qB1,1185,9952,661]⟩,⟨[Ya,Qy,Qp,VA,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,ZI,QfT,Qf,Qbc],[1,640,448,9952,856,9728,qA4,qA7,QdZ,5088,384,qB1,661,9952,9728,1185]⟩,⟨[Ya,Qf,Qy,Qh,Qc,Qk,Qa,Qq,Qg,Qs,X1,QiL,WC,Qht,VA,Qbc],[1,9728,640,448,856,9728,qA4,qB7,QdZ,5088,384,9952,qB1,661,9952,1185]⟩,⟨[Ya,Qf,Qy,Qh,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,Qht,VA,QiL,Qbc],[1,9728,640,448,856,9728,qA4,qB7,QdZ,5088,384,qB1,661,9952,9952,1185]⟩,⟨[Ya,Qf,Qy,Qh,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,VY,VA,QiL,Yb],[1,9728,640,448,856,9728,qA4,qB7,QdZ,5088,384,qB1,1185,9952,9952,661]⟩,⟨[Ya,Qf,Qy,Qh,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,Qht,QiL,VA,Qbc],[1,9728,640,448,856,9728,qA4,qB7,QdZ,5088,384,qB1,661,9952,9952,1185]⟩,⟨[Ya,Qf,Qy,Qh,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,VY,QiL,VA,Yb],[1,9728,640,448,856,9728,qA4,qB7,QdZ,5088,384,qB1,1185,9952,9952,661]⟩,⟨[Ya,Qp,Qy,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,VY,QiL,Qf,VA,Yb],[1,448,640,856,9728,qA4,qA7,QdZ,5088,384,qB1,1185,9952,9728,9952,661]⟩,⟨[Ya,Qy,Qp,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,ZI,QfT,Qf,VA,Qbc],[1,640,448,856,9728,qA4,qA7,QdZ,5088,384,qB1,661,9952,9728,9952,1185]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,X1,WC,ZI,QfT,VA,Qbc],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,384,qB1,661,9952,9952,1185]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,X1,QiL,WC,Qht,VA,Qbc],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,384,9952,qB1,661,9952,1185]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,X1,WC,Qht,QiL,VA,Qbc],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,384,qB1,661,9952,9952,1185]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,X1,WC,VY,QiL,VA,Yb],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,384,qB1,1185,9952,9952,661]⟩,⟨[Ya,Qf,VA,Qh,Qc,Qk,Qjj,Qg,Qs,X1,Qa,WC,Qht,QiL,Qy,Qq],[1,9728,9952,448,856,9728,1185,QdZ,5088,384,qA4,qB9,661,9952,640,qB7]⟩,⟨[Ya,VA,Qh,Qf,Qc,Qk,Qa,Qjj,Qg,Qs,X1,WC,Qht,QiL,Qy,Qq],[1,9952,448,9728,856,9728,qA4,1185,QdZ,5088,384,qB9,661,9952,640,qB7]⟩,⟨[Ya,Qf,VA,Qh,Qc,Qk,Qa,Qq,Qg,Qs,X1,WC,VY,QiL,Qy,Yb],[1,9728,9952,448,856,9728,qA4,qB7,QdZ,5088,384,qB1,1185,9952,640,661]⟩,⟨[Ya,Qp,VA,Qc,Qk,Qjj,Qg,Qs,X1,Qa,WC,ZI,QfT,Qf,Qy,Qq],[1,448,9952,856,9728,1185,QdZ,5088,384,qA4,qB9,661,9952,9728,640,qA7]⟩,⟨[Ya,Qf,Qp,Qa,Qy,Qc,Qk,Qg,Qs,X1,Qq,WC,ZI,Qjj,VA,QfT],[1,9728,448,qA4,640,856,9728,QdZ,5088,384,qA7,qB9,661,1185,9952,9952]⟩,⟨[Ya,Qf,Qp,Qa,Qy,Qc,Qk,Qq,Qg,Qs,X1,QiL,WC,Qht,Qjj,VA],[1,9728,448,qA4,640,856,9728,qA7,QdZ,5088,384,9952,qB9,661,1185,9952]⟩,⟨[Ya,Qf,Qp,Qa,Qq,Qc,Qk,Qg,Qs,X1,Qy,WC,Qht,Qjj,VA,QiL],[1,9728,448,qA4,qA7,856,9728,QdZ,5088,384,640,qB9,661,1185,9952,9952]⟩,⟨[Ya,Qf,Qp,Qa,Qy,Qc,Qk,Qq,Qg,Qs,X1,WC,VY,QiL,VA,Yb],[1,9728,448,qA4,640,856,9728,qA7,QdZ,5088,384,qB1,1185,9952,9952,661]⟩,⟨[Ya,Qf,Quo,Qy,Qh,Qc,Qk,Qa,Qq,Qg,Qs,WC,Yb,VY,VA,V0],[1,9728,9952,640,448,856,9728,qA4,qB7,QdZ,5088,qB1,661,1185,9952,384]⟩,⟨[Ya,Qy,Qp,VA,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qbc,ZI,QfT,Qf,V0],[1,640,448,9952,856,9728,qA4,qA7,QdZ,5088,qB1,1185,661,9952,9728,384]⟩,⟨[Ya,Qf,Qy,VA,Qh,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qbc,Qht,QiL,V0],[1,9728,640,9952,448,856,9728,qA4,qB7,QdZ,5088,qB1,1185,661,9952,384]⟩,⟨[Ya,Qp,Qy,Qc,Qk,Qa,Qjj,Qg,Qs,WC,Qq,ZI,QfT,Qf,VA,V0],[1,448,640,856,9728,qA4,1185,QdZ,5088,qB9,qA7,661,9952,9728,9952,384]⟩,⟨[Ya,Qp,Qy,Qc,Qk,Qa,Qjj,Qg,Qs,WC,Qq,Qht,QiL,Qf,VA,V0],[1,448,640,856,9728,qA4,1185,QdZ,5088,qB9,qA7,661,9952,9728,9952,384]⟩,⟨[Ya,Quo,Qy,Qh,Qf,Qc,Qk,Qa,Qjj,Qg,Qs,WC,Qq,Qht,VA,V0],[1,9952,640,448,9728,856,9728,qA4,1185,QdZ,5088,qB9,qB7,661,9952,384]⟩,⟨[Ya,Qy,Qp,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qbc,ZI,QfT,Qf,VA,V0],[1,640,448,856,9728,qA4,qA7,QdZ,5088,qB1,1185,661,9952,9728,9952,384]⟩,⟨[Ya,Qf,Qy,Qh,Qc,Qk,Qa,Qq,Qg,Qs,WC,Qbc,Qht,QiL,VA,V0],[1,9728,640,448,856,9728,qA4,qB7,QdZ,5088,qB1,1185,661,9952,9952,384]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,WC,Qbc,ZI,QfT,VA,V0],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,qB1,1185,661,9952,9952,384]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,WC,Qbc,Qht,QiL,VA,V0],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,qB1,1185,661,9952,9952,384]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,WC,Yb,VY,Quo,VA,V0],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,qB1,661,1185,9952,9952,384]⟩]
private theorem YI:WidePrice73.allOkay73 15 Y1=true:=by decide +kernel
private abbrev Y2:_L:=[⟨[Ya,Qf,VA,Qh,Qc,Qk,Qa,Qq,Qg,Qs,WC,Yb,VY,Quo,Qy,V0],[1,9728,9952,448,856,9728,qA4,qB7,QdZ,5088,qB1,661,1185,9952,640,384]⟩,⟨[Ya,Qp,VA,Qc,Qk,Qa,Qjj,Qg,Qs,WC,Qq,ZI,QfT,Qf,Qy,V0],[1,448,9952,856,9728,qA4,1185,QdZ,5088,qB9,qA7,661,9952,9728,640,384]⟩,⟨[Ya,VA,Qh,Qf,Qc,Qk,Qa,Qjj,Qg,Qs,WC,Qq,Qht,QiL,Qy,V0],[1,9952,448,9728,856,9728,qA4,1185,QdZ,5088,qB9,qB7,661,9952,640,384]⟩,⟨[Ya,Qf,Qp,Qa,Qq,Qc,Qk,Qg,Qs,WC,Qy,QfT,ZI,Qjj,VA,V0],[1,9728,448,qA4,qA7,856,9728,QdZ,5088,qB9,640,9952,661,1185,9952,384]⟩,⟨[Ya,Qf,Qp,Qa,Qq,Qc,Qk,Qg,Qs,WC,Qy,QiL,Qht,Qjj,VA,V0],[1,9728,448,qA4,qA7,856,9728,QdZ,5088,qB9,640,9952,661,1185,9952,384]⟩,⟨[Ya,Qf,Qp,Qa,Quo,Qc,Qk,Qq,Qg,Qs,WC,Qy,Qht,Qjj,VA,V0],[1,9728,448,qA4,9952,856,9728,qA7,QdZ,5088,qB9,640,661,1185,9952,384]⟩,⟨[Ya,Qf,Qp,Qa,Qy,Qc,Qk,Qq,Qg,Qs,WC,Yb,VY,Quo,VA,V0],[1,9728,448,qA4,640,856,9728,qA7,QdZ,5088,qB1,661,1185,9952,9952,384]⟩,⟨[Ya,Qy,Qp,VA,Qc,Qk,Qa,Qq,Qg,Qs,WC,VY,ZI,QfT,Qf,V0],[1,640,448,9952,856,9728,qA4,qA7,QdZ,5088,qB1,1185,661,9952,9728,384]⟩,⟨[Ya,Qf,Qy,VA,Qh,Qc,Qk,Qa,Qq,Qg,Qs,WC,VY,Qht,QiL,V0],[1,9728,640,9952,448,856,9728,qA4,qB7,QdZ,5088,qB1,1185,661,9952,384]⟩,⟨[Ya,Qf,Qy,VA,Qh,Qc,Qk,Qa,Qq,Qg,Qs,WC,VY,Qht,Quo,V0],[1,9728,640,9952,448,856,9728,qA4,qB7,QdZ,5088,qB1,1185,661,9952,384]⟩,⟨[Ya,Qy,Qp,Qc,Qk,Qa,Qq,Qg,Qs,WC,VY,ZI,QfT,Qf,VA,V0],[1,640,448,856,9728,qA4,qA7,QdZ,5088,qB1,1185,661,9952,9728,9952,384]⟩,⟨[Ya,Qf,Qy,Qh,Qc,Qk,Qa,Qq,Qg,Qs,WC,VY,Qht,QiL,VA,V0],[1,9728,640,448,856,9728,qA4,qB7,QdZ,5088,qB1,1185,661,9952,9952,384]⟩,⟨[Ya,Qf,Qy,Qh,Qc,Qk,Qa,Qq,Qg,Qs,WC,VY,Qht,Quo,VA,V0],[1,9728,640,448,856,9728,qA4,qB7,QdZ,5088,qB1,1185,661,9952,9952,384]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,WC,VY,ZI,QfT,VA,V0],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,qB1,1185,661,9952,9952,384]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,WC,VY,Qht,QiL,VA,V0],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,qB1,1185,661,9952,9952,384]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qq,Qg,Qs,WC,VY,Qht,Quo,VA,V0],[1,9728,640,448,qA4,856,9728,qA7,QdZ,5088,qB1,1185,661,9952,9952,384]⟩,⟨[Ya,XS,Wy,Qi,Qg,Qq,Qf,Qc,Qk,Qj,WC,Ve,Qd,XFp,Qk8,Qb0],[1,22848,16512,qA7,QV8,qA7,22848,856,22848,qA0,20862,-16512,1185,384,661,6720]⟩,⟨[Ya,Ve,XV,Wy,Qh,Qc,Qk,Qj5,WC,Wxw,Qg,Qi,W3,QsP,Yd,QeZ],[1,-56832,7296,49536,49536,856,14592,64128,101502,96192,QV8,138432,1185,384,661,14976]⟩,⟨[Ya,Qo,Qpe,Ve,Qk,Wy,X7,Vx,Qa,Xb,W3,QsP,Yd,Qq,QeZ,Qf],[3,65152,qA2,-10176,32576,qA8,241827840,13566,85504,2568,3555,1152,1983,95680,2176,32576]⟩,⟨[Ya,Qpe,Ve,Qa,Qo,Vx,QeZ,Qq,Qg,Qs,W3,QsP,Yd,Qe4,Xb],[1,qA0,qA9,107904,qA9,69674,-4704,qB8,QdZ,5088,1185,384,661,qA9,856]⟩,⟨[Ya,Qg,Qq,WjY,Qf,QeZ,Vx,Qk,Ve,Xb,Qs,W3,QsP,Yd,Qa,QwD],[1,QdZ,qA7,19344,9840,216,10634,9840,-336,856,5088,1185,384,661,39024,336]⟩,⟨[Ya,Qk,Ve,Qf,Qo,Qc,Qq,Wy,Qg,Qi,Qd,QjI,Wp,WC,QpB],[5,qA0,-59712,qA0,137088,4280,qA3,qA3,Qnz,128256,5925,1920,3305,qB0,10752]⟩,⟨[Ya,Qj,Qf,QPJ,QB,Ve,Qc,Qk,WC,Qq,Qg,Qs,W3,Qxr,Qht,Qdw],[1,52032,22848,45696,qA7,-39360,856,22848,66558,qA7,QdZ,5088,1185,384,661,6720]⟩,⟨[Ya,Qq,Ve,Qa,Qf,QbL,Qc,QY,Qk,WC,Qg,Qs,W3,Qxr,Qht,Qdw],[5,196800,-59712,137088,qA0,-59712,4280,-77376,qA0,qB0,QB0,qB5,5925,1920,3305,10752]⟩,⟨[Ya,Qa,QA,QfE,Vx,Qq,Xb,Ve,Qt,Qd,Qnp,Yd,Wy,X7,Qav],[1,45696,6208,8320,23978,47680,856,22976,4224,1185,384,661,1984,QV8,-4704]⟩,⟨[Ya,Wy,Qp,Qm0,QfE,Qc,WC,Qh,Qg,Qi,Qd,Qnp,Yd,QpR,Qav],[1,qA0,qA8,qA9,13120,856,40318,74432,QV8,195456,1185,384,661,97728,-4704]⟩,⟨[Ya,Ve,Qr,Qo,Qa,Vx,Qm0,Xb,Qg,Qs,Qd,Qnp,Yd,QfQ,Qav],[1,14592,qB8,49536,qA9,40490,14592,856,QdZ,5088,1185,384,661,24768,-4704]⟩,⟨[Ya,Ve,QA,QY,Qa,Vx,Qq,Xb,Qg,Qs,Qd,Qnp,Yd,QbL,Qav],[1,6336,22848,-52032,45696,23978,qA7,856,QdZ,5088,1185,384,661,6336,-4704]⟩,⟨[Ya,Xb,QB,QfE,Vx,Qa,Zt,Qr,Qg,Qs,Qd,Qnp,Yd,Ve,Qav],[1,856,5088,11424,23978,28768,16928,95648,QdZ,5088,1185,384,661,qA9,-4704]⟩,⟨[Ya,Qo,WC,Qmt,Qr,Qa,Qc,Ve,Qxl,Qg,Qs,Qd,Qnp,Yd,Qav],[1,49536,8190,qA8,qB8,qA9,856,-10176,49536,QdZ,5088,1185,384,661,7680]⟩,⟨[Ya,Qxl,Ve,Qq,Qmt,Qav,Qc,Qr,Qg,Qs,Qd,Qnp,Yd,Qa,WC],[1,49536,-10176,49536,qA8,7680,856,qA9,QdZ,5088,1185,384,661,qB8,8190]⟩,⟨[Ya,Qa,QA,Qq,Vx,QfE,Xb,Ve,Qt,W3,QDN,Qk8,Wy,X7,Qbl],[1,45696,6208,47680,23978,8320,856,22976,4224,1185,384,661,1984,QV8,4704]⟩]
private theorem YN:WidePrice73.allOkay73 15 Y2=true:=by decide +kernel
private abbrev Y3:_L:=[⟨[Ya,QfE,Qp,Qm0,Wy,Qc,WC,Qh,Qg,Qi,W3,QDN,Qk8,QpR,Qbl],[1,13120,qA8,qA9,qA0,856,40318,74432,QV8,195456,1185,384,661,97728,4704]⟩,⟨[Ya,Qm0,Qr,Xb,Qo,Vx,Qa,Ve,Qg,Qs,W3,QDN,Qk8,QfQ,Qbl],[1,14592,qB8,856,49536,40490,qA9,14592,QdZ,5088,1185,384,661,24768,4704]⟩,⟨[Ya,Qq,QA,Xb,QY,Vx,Qa,Ve,Qg,Qs,W3,QDN,Qk8,QbL,Qbl],[1,qA7,22848,856,-52032,23978,45696,6336,QdZ,5088,1185,384,661,6336,4704]⟩,⟨[Ya,Xb,QB,QfE,Vx,Qa,Zt,Qr,Qg,Qs,W3,QDN,Qk8,Ve,Qbl],[1,856,5088,11424,23978,28768,16928,95648,QdZ,5088,1185,384,661,qA9,4704]⟩,⟨[Ya,Qo,WC,Qmt,Qa,Qc,Ve,WaM,Qg,Qs,W3,QDN,Qk8,Qr,WaA],[1,49536,8190,qA8,qA9,856,-10176,49536,QdZ,5088,1185,384,661,qB8,7680]⟩,⟨[Ya,Ve,Qq,Qmt,WaM,Qc,WaA,Qr,Qg,Qs,W3,QDN,Qk8,Qa,WC],[1,-10176,49536,qA8,49536,856,7680,qA9,QdZ,5088,1185,384,661,qB8,8190]⟩,⟨[Ya,Qa,QA,Qq,Vx,Xb,Ve,QfE,Qt,W3,Qm4,Qk8,Wy,X7,Qkv],[1,45696,6208,47680,23978,856,22976,8320,4224,1185,384,661,1984,QV8,4704]⟩,⟨[Ya,Ve,Qq,Qm0,Qo,Vx,Xb,Qa,QA,Qg,Qs,W3,Qm4,Qk8,Qkv],[1,6336,12672,6336,qC1,23978,856,25344,16512,QdZ,5088,1185,384,661,4704]⟩,⟨[Ya,Qq,Xb,Zt,Qa,Vx,QA,QfE,Qg,Qs,W3,Qm4,Qk8,Ve,Qkv],[1,39936,856,1920,43776,23978,qA8,6336,QdZ,5088,1185,384,661,19008,4704]⟩,⟨[Ya,QfE,Qbm,Ve,Qmt,Vx,Qa,Xb,Qg,Qs,W3,Qm4,Qk8,Qq,Qkv],[1,16512,3168,qA7,qA8,23978,48864,856,QdZ,5088,1185,384,661,75552,4704]⟩,⟨[Ya,Qa,Xb,Qmt,Qbm,Vx,Ve,QfE,Qg,Qs,W3,Qm4,Qk8,Qq,Qkv],[1,48864,856,qA8,3168,23978,qA7,16512,QdZ,5088,1185,384,661,75552,4704]⟩,⟨[Ya,Qa,Ve,Qo,Qbn,QB,Q2H,Qk,Qq,Qf,Qg,Qs,W3,QjI,Wp,Qrt],[5,qA3,-59712,qB6,-4280,qA3,10752,qA0,qB4,qA0,QB0,qB5,5925,1920,3305,-62894]⟩,⟨[Ya,Qf,Wy,Qbn,Ve,Qo,Qk,Qrt,Qq,Qg,Qi,Qd,QjI,Wp,Q2c],[5,qA0,qA3,-4280,-59712,137088,qA0,-62894,qA3,Qnz,128256,5925,1920,3305,10752]⟩,⟨[Ya,Qob,Qa,QfE,Qbn,Qq,Ve,Qo,Qrt,QA,Qg,Qs,W3,QjI,Wp],[1,4704,38016,6336,-856,38016,19008,7680,23978,qA8,QdZ,5088,1185,384,661]⟩,⟨[Ya,Qa,QbI,Qo,Q2G,QB,Ve,Qk,Qq,Qf,Qg,Qs,W3,QjI,Wp,QhT],[15,qC2,4280,232128,32256,qC2,-179136,205632,358272,205632,1209062880,76320,17775,5760,9915,-184402]⟩,⟨[Ya,QbI,Qa,Wy,Qo,Ve,QA,Qk,Qq,QB,Qg,Qf,Qd,QjI,Wp,QhT],[3,856,8448,qA8,91008,-18624,21504,28224,27072,8448,241827840,28224,3555,1152,1983,-2474]⟩,⟨[Ya,Q2A,QhT,Qa,QfE,Ve,Qq,Qo,Xb,QA,Qg,Qs,W3,QjI,Wp],[1,4704,23978,38016,6336,19008,38016,7680,856,qA8,QdZ,5088,1185,384,661]⟩,⟨[Ya,Qa,Ve,Qo,QB,Qh3,QfE,Qk,Qq,Qf,Qg,Qs,W3,QjI,Wp,Qy8],[1,31296,960,1856,9792,856,3584,9408,41088,9408,QdZ,5088,1185,384,661,254]⟩]
private theorem YS:WidePrice73.allOkay73 15 Y3=true:=by decide +kernel
private abbrev Y4:_L:=[⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,Qfy,Qht,Qic,V7,Qbc],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,1920,3305,qA1,qA1,5925]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,Qfy,VY,Qic,V7,Yb],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,1920,5925,qA1,qA1,3305]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,Qfy,Qht,Qic,Wy,V7,Qbc],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,1920,3305,qA1,qB3,qA1,5925]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,Qfy,VY,Qic,Wy,V7,Yb],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,1920,5925,qA1,qB3,qA1,3305]⟩,⟨[Ya,Qy,Qp,VA,Qc,Qk,Qa,Qq,Qg,Qs,Qic,Qfy,ZI,QtM,QcF,Qf,WC],[1,640,448,1185,856,9728,qA4,qA7,QdZ,5088,8767,384,661,1185,8767,9728,qB1]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,Qfy,Qht,Qic,V7,Wy,Qbc],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,1920,3305,qA1,qA1,qB3,5925]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,Qfy,VY,Qic,V7,Wy,Yb],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,1920,5925,qA1,qA1,qB3,3305]⟩,⟨[Ya,Qy,Qp,VA,Qc,Qk,Qa,Qq,Qg,Qs,Qic,Qfy,ZI,QtM,Qf,QcF,WC],[1,640,448,1185,856,9728,qA4,qA7,QdZ,5088,8767,384,661,1185,9728,8767,qB1]⟩,⟨[Ya,Qf,Qy,Qo,Qq,Qc,Qk,Qa,QfT,Qg,QR,WC,Qfy,VY,QPv,QV,Yb],[5,qA0,qA5,qB2,qA6,4280,qA0,qA2,qA1,Qnz,qA2,qB0,1920,5925,qA1,qB3,3305]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,WC,Qfy,Qht,Qic,Wy,Qbc],[5,qA0,qA5,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,qB0,1920,3305,qA1,qB3,5925]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,V7,Qfy,Qht,Qic,Wy,Qbc],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,qA1,1920,3305,qA1,qB3,5925]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,WC,Qfy,VY,Qic,Wy,Yb],[5,qA0,qA5,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,qB0,1920,5925,qA1,qB3,3305]⟩,⟨[Ya,Qf,Qy,Qp,Qa,VA,Qc,Qk,Qq,Qg,Qs,Qic,Qfy,ZI,QtM,QcF,WC],[1,9728,640,448,qA4,1185,856,9728,qA7,QdZ,5088,8767,384,661,1185,8767,qB1]⟩,⟨[Ya,Qjj,Qo,Qf,QB,Qc,Qk,Qa,Qg,Qs,Qq,Qfy,ZI,Qic,V7,Qy,WC],[5,5925,qB6,qA0,qA3,4280,qA0,qA3,QB0,qB5,qB4,1920,3305,qA1,qA1,qA5,qC0]⟩,⟨[Ya,Qo,Qjj,QB,Qc,Qk,Qa,Qg,Qs,WC,Qq,Qfy,Qht,Qic,V7,Qy,Qf],[5,qB6,5925,qA3,4280,qA0,qA3,QB0,qB5,qC0,qB4,1920,3305,qA1,qA1,qA5,qA0]⟩,⟨[Ya,Qo,Qjj,QB,Qa,Qc,Qk,Qq,Qg,Qs,WC,Qfy,Qht,Qic,V7,Qy,Qf],[5,qB6,5925,qA3,qA3,4280,qA0,qB4,QB0,qB5,qC0,1920,3305,qA1,qA1,qA5,qA0]⟩,⟨[Ya,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,Qfy,VY,Qic,V7,Qy,Yb],[5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,1920,5925,qA1,qA1,qA5,3305]⟩,⟨[Ya,Qf,Qo,V7,Qc,Qk,Qjj,Qg,QB,WC,Qa,Qfy,Qht,Qic,Wy,Qy,Qq],[5,qA0,qB2,qA1,4280,qA0,5925,Qnz,qA2,qC0,qA2,1920,3305,qA1,qB3,qA5,qA6]⟩,⟨[Ya,Qo,Qf,Qc,Qk,Qa,Qjj,Qg,QB,WC,V7,Qfy,Qht,Qic,Wy,Qy,Qq],[5,qB2,qA0,4280,qA0,qA2,5925,Qnz,qA2,qC0,qA1,1920,3305,qA1,qB3,qA5,qA6]⟩,⟨[Ya,Qf,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,WC,Qfy,VY,Qic,Wy,Qy,Yb],[5,qA0,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,qB0,1920,5925,qA1,qB3,qA5,3305]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,X1,WC,ZI,Qic,V7,Qbc],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,1920,qB0,3305,qA1,qA1,5925]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,X1,Qnb,WC,Qht,V7,Qbc],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,1920,qA1,qB0,3305,qA1,5925]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,X1,WC,Qht,Qnb,V7,Qbc],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,1920,qB0,3305,qA1,qA1,5925]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,X1,WC,VY,Qnb,V7,Yb],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,1920,qB0,5925,qA1,qA1,3305]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,X1,WC,ZI,Qic,Wy,V7,Qbc],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,1920,qB0,3305,qA1,qB3,qA1,5925]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,X1,WC,Qht,Qnb,Wy,V7,Qbc],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,1920,qB0,3305,qA1,qB3,qA1,5925]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,X1,WC,VY,Qnb,Wy,V7,Yb],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,1920,qB0,5925,qA1,qB3,qA1,3305]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,X1,WC,ZI,Qic,Wy,Qbc],[5,qA0,qA5,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,1920,qB0,3305,qA1,qB3,5925]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,X1,Qnb,WC,Qht,V7,Wy,Qbc],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,1920,qA1,qB0,3305,qA1,qB3,5925]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,X1,WC,Qht,Qnb,V7,Wy,Qbc],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,1920,qB0,3305,qA1,qA1,qB3,5925]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,X1,WC,VY,Qnb,V7,Wy,Yb],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,1920,qB0,5925,qA1,qA1,qB3,3305]⟩,⟨[Ya,Qf,Qy,Qo,Qa,Qc,Qk,QiL,Qq,Qg,QR,X1,WC,VY,QPv,QV,Yb],[5,qA0,qA5,qB2,qA2,4280,qA0,qA1,qA6,Qnz,qA2,1920,qB0,5925,qA1,qB3,3305]⟩]
private theorem YL:WidePrice73.allOkay73 16 Y4=true:=by decide +kernel
private abbrev Y5:_L:=[⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,X1,V7,WC,Qht,Qnb,Wy,Qbc],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,1920,qA1,qB0,3305,qA1,qB3,5925]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,X1,WC,VY,Qnb,Wy,Yb],[5,qA0,qA5,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,1920,qB0,5925,qA1,qB3,3305]⟩,⟨[Ya,Qo,Qjj,QB,V7,Qc,Qk,Qa,Qg,Qs,X1,Qq,WC,ZI,Qic,Qy,Qf],[5,qB6,5925,qA3,qA1,4280,qA0,qA3,QB0,qB5,1920,qB4,qC0,3305,qA1,qA5,qA0]⟩,⟨[Ya,Qo,Qjj,QB,Qc,Qk,Qa,Qg,Qs,X1,Qq,WC,Qht,Qnb,V7,Qy,Qf],[5,qB6,5925,qA3,4280,qA0,qA3,QB0,qB5,1920,qB4,qC0,3305,qA1,qA1,qA5,qA0]⟩,⟨[Ya,Qo,Qjj,QB,Qa,Qc,Qk,Qq,Qg,Qs,X1,WC,Qht,Qnb,V7,Qy,Qf],[5,qB6,5925,qA3,qA3,4280,qA0,qB4,QB0,qB5,1920,qC0,3305,qA1,qA1,qA5,qA0]⟩,⟨[Ya,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,X1,WC,VY,Qnb,V7,Qy,Yb],[5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,1920,qB0,5925,qA1,qA1,qA5,3305]⟩,⟨[Ya,Qf,Qo,V7,Qc,Qk,Qjj,Qg,QB,X1,Qa,WC,ZI,Qic,Wy,Qy,Qq],[5,qA0,qB2,qA1,4280,qA0,5925,Qnz,qA2,1920,qA2,qC0,3305,qA1,qB3,qA5,qA6]⟩,⟨[Ya,Qo,Qf,Qc,Qk,Qa,Qjj,Qg,QB,X1,V7,WC,Qht,Qnb,Wy,Qy,Qq],[5,qB2,qA0,4280,qA0,qA2,5925,Qnz,qA2,1920,qA1,qC0,3305,qA1,qB3,qA5,qA6]⟩,⟨[Ya,Qf,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,X1,WC,VY,Qnb,Wy,Qy,Yb],[5,qA0,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,1920,qB0,5925,qA1,qB3,qA5,3305]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,Qbc,ZI,Qic,V7,V0],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,5925,3305,qA1,qA1,1920]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,Qbc,Qht,Qnb,V7,V0],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,5925,3305,qA1,qA1,1920]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,Yb,VY,QAf,V7,V0],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,3305,5925,qA1,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,Qbc,ZI,Qic,Wy,V7,V0],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,qA1,qB3,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,Qbc,Qht,Qnb,Wy,V7,V0],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,qA1,qB3,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,WPM,Qc,Qk,Qa,Qq,Qg,QR,WC,QPv,Qht,QtM,QV,V0],[5,qA0,qA5,qB2,9003,4280,qA0,qA2,qA6,Qnz,qA2,22602,qA1,3305,5925,qB3,1920]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,Xb,Yb,VY,Yo,Wy,V0],[5,qA0,qA5,qB2,qA1,3182,qA0,qA2,qA6,Qnz,qA2,1098,3305,5925,qA1,qB3,1920]⟩,⟨[Ya,Qy,Qo,Qf,Qc,Qk,Qa,Qjj,Qg,QB,WC,Qq,Qic,ZI,Wy,V7,V0],[5,qA5,qB2,qA0,4280,qA0,qA2,5925,Qnz,qA2,qC0,qA6,qA1,3305,qB3,qA1,1920]⟩,⟨[Ya,Qy,Qo,Qf,Qc,Qk,QiL,Qjj,Qg,QR,WC,Qa,Qq,Qht,QV,QPv,V0],[5,qA5,qB2,qA0,4280,qA0,qA1,5925,Qnz,qA2,qC0,qA2,qA6,3305,qB3,qA1,1920]⟩,⟨[Ya,Qy,Qo,Qf,Qc,Qk,Qa,Qjj,Qg,QB,WC,Wy,Qq,Qht,QAf,V7,V0],[5,qA5,qB2,qA0,4280,qA0,qA2,5925,Qnz,qA2,qC0,qB3,qA6,3305,qA1,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,Yb,VY,QAf,Wy,V7,V0],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,3305,5925,qA1,qB3,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,WPM,Qc,Qk,Qa,Qq,Qg,QR,WC,QPv,Qht,QV,QtM,V0],[5,qA0,qA5,qB2,9003,4280,qA0,qA2,qA6,Qnz,qA2,22602,qA1,3305,qB3,5925,1920]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,Xb,Yb,VY,Wy,Yo,V0],[5,qA0,qA5,qB2,qA1,3182,qA0,qA2,qA6,Qnz,qA2,1098,3305,5925,qB3,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,V7,Qbc,ZI,Qic,Wy,V0],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,qA1,5925,3305,qA1,qB3,1920]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,V7,Qbc,Qht,Qnb,Wy,V0],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,qA1,5925,3305,qA1,qB3,1920]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,Yb,VY,QAf,V7,Wy,V0],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,3305,5925,qA1,qA1,qB3,1920]⟩,⟨[Ya,Qf,Qy,Qo,Wy,Qc,Qk,Qa,Qq,Qg,QB,WC,Yb,VY,V7,QAf,V0],[5,qA0,qA5,qB2,qB3,4280,qA0,qA2,qA6,Qnz,qA2,qB0,3305,5925,qA1,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,Quo,Qc,Qk,Qa,Qq,Qg,QR,WC,QPv,Qht,QtM,QV,V0],[5,qA0,qA5,qB2,9003,4280,qA0,qA2,qA6,Qnz,qA2,qB0,qA1,3305,5925,qB3,1920]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,WC,Yb,VY,QAf,Wy,V0],[5,qA0,qA5,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,qB0,3305,5925,qA1,qB3,1920]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Quo,Qc,Qk,Qq,Qg,Qs,WC,QcF,Qht,QLy,VA,V0],[1,9728,640,448,qA4,8767,856,9728,qA7,QdZ,5088,qB1,1185,661,1185,8767,384]⟩,⟨[Ya,Qo,Qjj,QB,Qa,Qc,Qk,Qq,Qg,Qs,WC,V7,Qf,ZI,Qic,Qy,V0],[5,qB6,5925,qA3,qA3,4280,qA0,qB4,QB0,qB5,qC0,qA1,qA0,3305,qA1,qA5,1920]⟩,⟨[Ya,Qo,Qjj,QB,Qa,Qc,Qk,Qq,Qg,Qs,WC,V7,Qf,Qht,Qnb,Qy,V0],[5,qB6,5925,qA3,qA3,4280,qA0,qB4,QB0,qB5,qC0,qA1,qA0,3305,qA1,qA5,1920]⟩,⟨[Ya,Qo,Qjj,QB,Qa,Qc,Qk,Qq,Qg,Qs,WC,Qf,Qht,QAf,V7,Qy,V0],[5,qB6,5925,qA3,qA3,4280,qA0,qB4,QB0,qB5,qC0,qA0,3305,qA1,qA1,qA5,1920]⟩]
private theorem YM:WidePrice73.allOkay73 16 Y5=true:=by decide +kernel
private abbrev Y6:_L:=[⟨[Ya,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,Yb,VY,QAf,V7,Qy,V0],[5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,3305,5925,qA1,qA1,qA5,1920]⟩,⟨[Ya,Qo,Qf,Qc,Qk,Qa,Qjj,Qg,QB,WC,V7,Qq,ZI,Qic,Wy,Qy,V0],[5,qB2,qA0,4280,qA0,qA2,5925,Qnz,qA2,qC0,qA1,qA6,3305,qA1,qB3,qA5,1920]⟩,⟨[Ya,Qo,Qf,Qc,Qk,Qa,Qjj,Qg,QB,WC,V7,Qq,Qht,Qnb,Wy,Qy,V0],[5,qB2,qA0,4280,qA0,qA2,5925,Qnz,qA2,qC0,qA1,qA6,3305,qA1,qB3,qA5,1920]⟩,⟨[Ya,Qo,Qf,Qc,Qk,Qa,Qjj,Qg,QB,WC,V7,Qq,Qht,QAf,Wy,Qy,V0],[5,qB2,qA0,4280,qA0,qA2,5925,Qnz,qA2,qC0,qA1,qA6,3305,qA1,qB3,qA5,1920]⟩,⟨[Ya,Qf,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,WC,Yb,VY,QAf,Wy,Qy,V0],[5,qA0,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,qB0,3305,5925,qA1,qB3,qA5,1920]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,VY,ZI,Qic,V7,V0],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,5925,3305,qA1,qA1,1920]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,VY,Qht,Qnb,V7,V0],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,5925,3305,qA1,qA1,1920]⟩,⟨[Ya,Qy,Qo,Qf,QB,Qc,Qk,Qq,Qa,Qg,Qs,WC,VY,Qht,QAf,V7,V0],[5,qA5,qB6,qA0,qA3,4280,qA0,qB4,qA3,QB0,qB5,qB0,5925,3305,qA1,qA1,1920]⟩,⟨[Ya,Qy,Qo,Qf,QB,V7,Vx,Qk,Qq,Qa,Qg,Qs,Qw,Xb,Yb,QLy,V0],[1,3800,5872,11308,4740,1185,1826,11308,33488,28748,QdZ,5088,12004,856,661,1185,384]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,VY,ZI,Qic,Wy,V7,V0],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,qA1,qB3,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,VY,Qht,Qnb,Wy,V7,V0],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,qA1,qB3,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,Qc,Qk,Qa,Qq,Qg,QB,WC,VY,Qht,QAf,Wy,V7,V0],[5,qA0,qA5,qB2,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,qA1,qB3,qA1,1920]⟩,⟨[Ya,Qf,Qy,Qo,V7,Vx,Qk,Qa,Qq,Qg,QB,Qw,Xb,Yb,QLy,Wy,V0],[1,11308,3800,9264,1185,1826,11308,25356,30096,QV8,1348,12004,856,661,1185,3392,384]⟩,⟨[Ya,Qf,Qy,Qo,V7,Vx,Qk,Qa,Qq,Qg,QB,Qw,Xb,Yb,Wy,QLy,V0],[1,11308,3800,9264,1185,1826,11308,25356,30096,QV8,1348,12004,856,661,3392,1185,384]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,WC,VY,ZI,Qic,Wy,V0],[5,qA0,qA5,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,qA1,qB3,1920]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,WC,VY,Qht,Qnb,Wy,V0],[5,qA0,qA5,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,qA1,qB3,1920]⟩,⟨[Ya,Qf,Qy,Qo,V7,Qc,Qk,Qa,Qq,Qg,QB,WC,VY,Qht,QAf,Wy,V0],[5,qA0,qA5,qB2,qA1,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,qA1,qB3,1920]⟩,⟨[Ya,Qf,Qjj,XQ,Qa,Qq,Qk,Xb,Qg,Qs,Qy,Ye,Ww,W0P,QcF,VA,Qir],[5,19176,5925,14732,172060,196800,19176,4280,QB0,qB5,3200,3305,60048,1920,5760,6610,16650]⟩,⟨[Ya,Qh,Xb,Qa4,QfE,QZ1,Vx,Qvd,Ve,Qg,Qs,Qd,Qnp,Yd,Qq,Qav],[1,3392,856,5088,35968,73632,73066,5088,102816,QdZ,5088,1185,384,661,qB8,-23112]⟩,⟨[Ya,Qh,QZ1,QfE,Ve,Vx,Xb,Qa4,Qvd,Qg,Qs,Qd,Qnp,Yd,Qq,Qav],[1,3392,73632,35968,102816,73066,856,5088,5088,QdZ,5088,1185,384,661,qB8,-23112]⟩,⟨[Ya,Qh,Qa4,Ve,QfE,Vx,WkJ,Xb,Qvd,Qg,Qs,W3,QDN,Qk8,Qq,Qbl],[1,3392,5088,102816,35968,73066,73632,856,5088,QdZ,5088,1185,384,661,qB8,23112]⟩,⟨[Ya,Qh,Xb,WkJ,QfE,Vx,Ve,Qa4,Qvd,Qg,Qs,W3,QDN,Qk8,Qq,Qbl],[1,3392,856,73632,35968,73066,102816,5088,5088,QdZ,5088,1185,384,661,qB8,23112]⟩]
private theorem YP:WidePrice73.allOkay73 16 Y6=true:=by decide +kernel
private abbrev Y7:_L:=[⟨[Ya,Qy,Qo,Qf,QB,V7,Qc,Qk,Qq,Qa,Qg,Qs,QpS,Qfy,ZI,QLy,QRV,WC],[5,qA5,qB6,qA0,qA3,5925,4280,qA0,qB4,qA3,QB0,qB5,9003,1920,3305,5925,9003,qB0]⟩,⟨[Ya,Qf,Qy,VA,Qo,Qc,Qk,Qa,Qq,Qg,QR,Qfy,ZI,QpS,Qd7,QV,QtM,WC],[10,132348,76536,11850,169712,8560,132348,94984,223888,806092800,71284,3840,6610,26301,26301,33920,11850,136188]⟩,⟨[Ya,Qy,Qo,Qf,QB,QAf,Qc,Qk,Qq,Qa,Qg,Qs,WC,QRV,Qht,QUr,V7,V0],[5,qA5,qB6,qA0,qA3,9003,4280,qA0,qB4,qA3,QB0,qB5,qB0,5925,3305,5925,9003,1920]⟩,⟨[Ya,Qf,Qy,Qo,Quo,Qc,Qk,Qa,Qq,Qg,QR,WC,Qd7,Qht,QUr,QV,QPv,V0],[5,qA0,qA5,qB2,9003,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,5925,qB3,9003,1920]⟩,⟨[Ya,Qf,Qy,Qo,Quo,Qc,Qk,Qa,Qq,Qg,QR,WC,Qd7,Qht,QUr,QPv,QV,V0],[5,qA0,qA5,qB2,9003,4280,qA0,qA2,qA6,Qnz,qA2,qB0,5925,3305,5925,9003,qB3,1920]⟩,⟨[Ya,Qf,Qy,Qp,Qa,VA,Qq,Qk,Xb,Qg,Qs,YB,WPM,W0Q,QtM,Qb1,QcF,Qir],[1,9728,640,448,qA4,7478,qA7,9728,856,QdZ,5088,661,6293,384,1185,1152,1322,3330]⟩,⟨[Ya,Qjj,Qo,QtM,QR,QPv,Qa,Qk,Qq,Xb,Qg,Qs,Qf,W0Q,Ye,Qd7,Qy,Qir],[5,3367,qB6,2558,qA3,9168,qA3,qA0,qB4,4280,QB0,qB5,qA0,1920,3305,5760,qA5,76362]⟩,⟨[Ya,Xb,Qw,VA,Qo,Qd7,Qf,Qk,Qa,QUr,Qg,QR,Qq,WwT,Yi,QV,Qy,Qir],[3,2568,2660,3456,48944,7521,39212,39212,32140,3555,241827840,19908,69136,1152,1983,qA8,21976,40074]⟩,⟨[Ya,Xb,Qw,VA,Qo,Qd7,Qf,Qk,Qa,QUr,Qg,QR,Qq,W0Q,Ye,QV,Qy,Qir],[1,856,1680,1322,15408,2337,12844,12844,11960,1185,QV8,5956,23952,384,661,3392,6872,12678]⟩]
private theorem YU:WidePrice73.allOkay73 17 Y7=true:=by decide +kernel
private abbrev Y8:_L:=[⟨[Ya,Qy,Qo,Qf,QB,V7,Qa,Qk,Qq,Xb,Qg,Qs,Yi,Yf,Qd,QLy,YC,QRV,Qir],[5,qA5,qB6,qA0,qA3,2558,qA3,qA0,qB4,4280,QB0,qB5,3305,1920,3367,2558,5760,6610,62894]⟩,⟨[Ya,Xb,Qy,VA,Qo,Qd7,Qf,Qk,Qa,Qq,Qg,QR,WwT,Qw,QUr,Yp,QV,QEX,Qir],[3,2568,21976,3456,48944,3555,39212,39212,32140,69136,241827840,19908,1152,2660,3555,1983,qA8,3966,40074]⟩,⟨[Ya,Xb,Qy,VA,Qo,Qd7,Qf,Qk,Qa,Qq,Qg,QR,Ye,QUr,Qw,Yf,QV,QEX,Qir],[1,856,6872,1322,15408,1185,12844,12844,11960,23952,QV8,5956,661,1185,1680,384,3392,1152,12678]⟩,⟨[Ya,Xb,Qy,VA,Qo,Qd7,Qf,Qk,Qa,Qq,Qg,QR,Ye,Qw,Yf,Qxy,QV,QUr,Qir],[1,856,3800,1322,9264,1185,11308,11308,20408,30096,QV8,1348,661,7056,384,1152,3392,1185,8070]⟩,⟨[Ya,Xb,Qy,VA,Qo,Qd7,Qf,Qk,Qa,Qq,Qg,QR,QUr,Yf,Yi,QEX,QV,QtM,Qir],[1,856,7832,962,17328,1545,13324,13324,9320,22032,QV8,7396,223,384,661,1152,3392,962,14118]⟩,⟨[Ya,Xb,Qy,VA,Qo,Qd7,Qf,Qk,Qa,Qq,Qg,QR,Yf,WPM,QUr,Yi,QV,Qxy,Qir],[3,2568,21976,1330,48944,7521,39212,39212,29480,69136,241827840,19908,1152,1330,3555,1983,qA8,3456,40074]⟩,⟨[Ya,Xb,Qy,VA,Qo,Qd7,Qf,Qk,Qa,Qq,Qg,QR,Yp,QUr,WPM,W0Q,QV,Qxy,Qir],[1,856,6872,840,15408,2337,12844,12844,10280,23952,QV8,5956,661,1185,840,384,3392,1322,12678]⟩]
private theorem YV:WidePrice73.allOkay73 18 Y8=true:=by decide +kernel
end
open _S129_1
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p128x425bpsidnewD3:JRulesB72 .d .psi 128 ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ 661 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c4:=h.q.hc
  have c5:=h.q.hL
  have c6:=h.pay.pole.1
  have c7:=h.q.hi
  have c8:=h.q.hv.2
  have c9:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0:=le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 128≤z∨4*(k-r+w)≤ -3*128∨(4*(k-r+w)= -2*128∧4*128≤yJ∧-4*128≤yW)∨(4*(k-r+w)= -128∧2*128≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨K,a3,b3,c2⟩|⟨K,a3⟩|⟨K,a3⟩|⟨K,a3⟩|⟨K,a3⟩
  ·rcases (Narrow73.zero0 mix K (by decide)) with ⟨S,a2,b1,b7⟩|⟨S,a2,b1,b7,c1⟩;exact jwp13 YO 0 K erz ezr c4 c6 un a3 c2 b7;exact jwp13 YO 1 K erz ezr c4 c6 un a3 c2 c1
  ·rcases (Narrow73.zero1 mix K (by decide)) with ⟨S,a2⟩|⟨S,a2,b1⟩;exact jwp13 YO 2 ezr c4 erz c6 un c5 a3 a2 K;exact jwp13 YO 3 ezr c4 erz c6 un c5 a3 b1 K
  ·rcases h.noGPay with S|⟨S,a2⟩|S
   ·exact jwt8 YT 0 h.so hz.hw h.q.he.1 az S h.b0 h.q.hv.1 c8 K
   ·rcases (Narrow73.zero2 mix K (by decide)) with ⟨J,V⟩
    ·exact jwp13 YO 4 un c4 erz ezr c5 a3 V S K
   ·rcases h.zeros60 with ⟨J,V⟩|⟨J,V⟩|⟨J,V,a5,b8⟩|⟨J,V,a5,b8⟩|⟨J,V,a5,b8⟩|⟨J,V,a5,b8⟩|⟨J,V,a5,b8⟩
    ·rcases (Narrow73.zero2 mix K (by decide)) with ⟨I,a1⟩
     ·exact jwp13 YO 4 un c4 erz ezr c5 a3 a1 J K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero2 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp14 YQ 0 h.limit re c9 c4 V c6 ut c5 a3 F I K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 0 D K;exact jwt3 YH 0 D K;exact jwt3 YH 1 D K;exact jwt3 YH 1 D K;exact jwp14 YQ 1 c7 ez vr c8 c4 V c6 ut c5 a3 F a1 K;exact jwt3 YH 2 D K;exact jwt3 YH 2 D K;exact jwt3 YH 3 D K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero2 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp13 YO 5 erz re c4 I c6 ut c5 a3 F K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 0 D K;exact jwt3 YH 0 D K;exact jwt3 YH 1 D K;exact jwt3 YH 1 D K;exact jwp13 YO 6 ez c8 vr c7 c4 erz c6 ut c5 a3 F K;exact jwt3 YH 2 D K;exact jwt3 YH 2 D K;exact jwt3 YH 3 D K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero2 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp13 YO 7 re erz c4 I c6 ut c5 a3 F K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 0 D K;exact jwt3 YH 0 D K;exact jwt3 YH 1 D K;exact jwt3 YH 1 D K;exact jwp13 YO 8 vr ez erz c4 c7 c8 c6 ut c5 a3 F K;exact jwt3 YH 2 D K;exact jwt3 YH 2 D K;exact jwt3 YH 3 D K
    ·rcases (Narrow73.zero2 mix K (by decide)) with ⟨I,a1⟩
     ·exact jwp13 YO 9 ezr erz c4 c6 un c5 a3 a1 K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero2 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp13 YO 10 erz I c4 re c6 ut c5 a3 F K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 0 D K;exact jwt3 YH 0 D K;exact jwt3 YH 1 D K;exact jwt3 YH 1 D K;exact jwp13 YO 11 erz ez c7 c4 vr c8 c6 ut c5 a3 F K;exact jwt3 YH 2 D K;exact jwt3 YH 2 D K;exact jwt3 YH 3 D K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero2 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp13 YO 10 erz I c4 re c6 ut c5 a3 F K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 0 D K;exact jwt3 YH 0 D K;exact jwt3 YH 1 D K;exact jwt3 YH 1 D K;exact jwp13 YO 11 erz ez c7 c4 vr c8 c6 ut c5 a3 F K;exact jwt3 YH 2 D K;exact jwt3 YH 2 D K;exact jwt3 YH 3 D K
  ·rcases h.noGPay with S|⟨S,a2⟩|S
   ·exact jwt8 YT 1 h.so hz.hw h.q.he.1 az S h.b0 h.q.hv.1 c8 K
   ·rcases (Narrow73.zero3 mix K (by decide)) with ⟨J,V⟩
    ·exact jwp13 YO 12 un c4 erz ezr c5 a3 V S K
   ·rcases h.zeros60 with ⟨J,V⟩|⟨J,V⟩|⟨J,V,a5,b8⟩|⟨J,V,a5,b8⟩|⟨J,V,a5,b8⟩|⟨J,V,a5,b8⟩|⟨J,V,a5,b8⟩
    ·rcases (Narrow73.zero3 mix K (by decide)) with ⟨I,a1⟩
     ·exact jwp13 YO 12 un c4 erz ezr c5 a3 a1 J K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero3 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp14 YQ 2 h.limit re c9 c4 V c6 ut c5 a3 F I K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 4 D K;exact jwt3 YH 4 D K;exact jwt3 YH 5 D K;exact jwt3 YH 5 D K;exact jwp14 YQ 3 c7 ez vr c8 c4 V c6 ut c5 a3 F a1 K;exact jwt3 YH 6 D K;exact jwt3 YH 6 D K;exact jwt3 YH 7 D K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero3 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp13 YO 13 erz re c4 I c6 ut c5 a3 F K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 4 D K;exact jwt3 YH 4 D K;exact jwt3 YH 5 D K;exact jwt3 YH 5 D K;exact jwp13 YO 14 ez c8 vr c7 c4 erz c6 ut c5 a3 F K;exact jwt3 YH 6 D K;exact jwt3 YH 6 D K;exact jwt3 YH 7 D K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero3 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp13 YO 15 re erz c4 I c6 ut c5 a3 F K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 4 D K;exact jwt3 YH 4 D K;exact jwt3 YH 5 D K;exact jwt3 YH 5 D K;exact jwp13 YO 16 vr ez erz c4 c7 c8 c6 ut c5 a3 F K;exact jwt3 YH 6 D K;exact jwt3 YH 6 D K;exact jwt3 YH 7 D K
    ·rcases (Narrow73.zero3 mix K (by decide)) with ⟨I,a1⟩
     ·exact jwp13 YO 17 ezr erz c4 c6 un c5 a3 a1 K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero3 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp13 YO 18 erz I c4 re c6 ut c5 a3 F K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 4 D K;exact jwt3 YH 4 D K;exact jwt3 YH 5 D K;exact jwt3 YH 5 D K;exact jwp13 YO 19 erz ez c7 c4 vr c8 c6 ut c5 a3 F K;exact jwt3 YH 6 D K;exact jwt3 YH 6 D K;exact jwt3 YH 7 D K
    ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩
     ·rcases (Narrow73.zero3 mix K (by decide)) with ⟨D,F⟩
      ·exact jwp13 YO 18 erz I c4 re c6 ut c5 a3 F K
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      rcases mix with ⟨D,F,U,l⟩|⟨D,F,U,l,b9⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 4 D K;exact jwt3 YH 4 D K;exact jwt3 YH 5 D K;exact jwt3 YH 5 D K;exact jwp13 YO 19 erz ez c7 c4 vr c8 c6 ut c5 a3 F K;exact jwt3 YH 6 D K;exact jwt3 YH 6 D K;exact jwt3 YH 7 D K
  ·rcases cashZ with S|S|⟨S,a2,b1⟩|⟨S,a2⟩|S;rcases (Narrow73.zero4 mix K (by decide)) with ⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwp13 YO 20 ez kwz c9 c4 c7 kz c6 ut c5 a3 a5 K;exact jwp13 YO 21 ez kwz c9 c4 c7 kz c6 ut c5 a3 a5 K;exact jwp13 YO 22 ez c9 c4 c7 kz c6 ut kwz c5 a3 V J;rcases (Narrow73.zero4 mix K (by decide)) with ⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwt3 YH 8 J S;exact jwt3 YH 8 J S;exact jwp13 YO 23 ez kwz c9 c4 c7 kz c6 ut c5 a3 V S;exact jwp13 YO 24 ez kwz c9 c4 c7 kz c6 ut c5 a3 b1 S;rcases (Narrow73.zero4 mix K (by decide)) with ⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwp13 YO 20 ez kwz c9 c4 c7 kz c6 ut c5 a3 a5 K;exact jwp13 YO 21 ez kwz c9 c4 c7 kz c6 ut c5 a3 a5 K;exact jwt3 YH 9 S J;exact jwt3 YH 10 S K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c4:=h.pay.pole.1
  have c5:=h.q.hL
  have c6:=h.b0
  have c7:=h.so
  have c8:=h.q.hi
  have c9:=h.q.he.1
  have d0:=h.q.hv.2
  have d1:=h.q.hc
  have d2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0:=le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,a3⟩|⟨K,a3⟩|⟨K,a3,b3⟩|⟨K,a3,b3⟩|⟨K,a3⟩
  ·rcases hf with S|S;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwp14 YQ 4 c8 S ie h.q.hK c7 d1 c6 d2 c4 ut c5 a3 V hg;exact jwp14 YQ 5 c7 J ie c8 d0 d1 c6 S c4 ut c5 a3 a5 hg;exact jwt3 YH 11 K J;exact jwt3 YH 12 K J;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwp15 YJ 0 K S ie c7 h.q.ha d1 c6 c9 c8 c4 ut c5 a3 V hg;exact jwp15 YJ 1 c7 K ie c9 d1 c6 av S c4 un c5 a3 a5 hg;exact jwt3 YH 11 K J;exact jwt3 YH 12 K J
  ·rcases hf with S|S;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwt3 YH 13 K J;exact jwp14 YQ 6 c7 K d0 c8 d1 c6 ie S c4 ut c5 a3 a5 hg;exact jwt3 YH 1 K J;exact jwt3 YH 5 K J;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwt3 YH 13 K J;rcases splitGap53 h.q.hp (by decide) (70) with I|I;rcases step53 r (140) with D|D;exact jwt8 YT 2 h.q.hv.1 K c7 h.q.ha d0 c6 S D hg;exact jwp15 YJ 2 hg K D d0 c7 d1 c6 av S c4 un c5 a3 a5 I;rcases h.bucket hg with D|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩;exact jwp14 YQ 7 cm K ie I D c6 c8 c4 ut c5 a3 a5 c7 c9;exact jwp15 YJ 3 c8 K F h.q.ha S ie c6 c7 c9 c4 ut c5 a3 a5 D;exact jwp15 YJ 4 F c9 c7 h.q.ha S K c6 ie c8 c4 ut c5 a3 a5 D;exact jwp15 YJ 5 K c9 c7 h.q.ha F S c6 ie c8 c4 ut c5 a3 a5 D;exact jwt3 YH 1 K J;exact jwt3 YH 5 K J
  ·rcases id hp with S|⟨S,a2⟩|S;exact jwt3 YH 14 S K;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwt3 YH 15 J K;exact jwt3 YH 14 V K;exact jwp14 YQ 8 c7 ie d1 her gr c6 c9 c8 c4 ut a2 b3 a5 K;exact jwt3 YH 16 S J;rcases h.bucket hg with J|⟨J,V⟩|⟨J,V⟩|⟨J,V⟩;rcases costs53 mix hp with ⟨I,a1⟩|⟨I,a1,b2⟩|⟨I,a1,b2⟩|⟨I,a1⟩;exact jwt3 YH 12 I S;exact jwt3 YH 17 a1 S;exact jwt3 YH 16 I S;exact jwp14 YQ 9 hw ie J her d2 cm c8 c4 ut c5 b3 a1 S;rcases hf with I|I;rcases costs53 mix hp with ⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 12 D S;exact jwt3 YH 17 F S;exact jwt3 YH 16 D S;exact jwp14 YQ 10 c7 d0 V c8 I ie c6 ut J c4 c5 b3 F S;rcases costs53 mix hp with ⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 12 D S;exact jwt3 YH 17 F S;exact jwt3 YH 16 D S;exact jwp15 YJ 6 c7 av V I ie c6 a3 J c4 un c5 b3 F c9;rcases hf with I|I;rcases costs53 mix hp with ⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 12 D S;exact jwt3 YH 17 F S;exact jwt3 YH 16 D S;exact jwp14 YQ 11 J c7 d0 ie c8 I c6 ut V c4 c5 b3 F S;rcases costs53 mix hp with ⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YH 12 D S;exact jwt3 YH 17 F S;exact jwt3 YH 18 S D;exact jwp15 YJ 7 J c7 av c9 I c6 ie V c4 un c5 b3 F a3;rcases hf with I|I;rcases costs53 mix hp with ⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YK 0 S D;exact jwt3 YK 1 S F;exact jwt3 YH 18 S D;exact jwp14 YQ 12 I d0 ie c8 V S c6 ut c7 c4 c5 b3 F J;rcases costs53 mix hp with ⟨D,F⟩|⟨D,F,U⟩|⟨D,F,U⟩|⟨D,F⟩;exact jwt3 YK 0 S D;exact jwt3 YK 1 S F;exact jwt3 YH 18 S D;exact jwp15 YJ 8 I ie av c9 V a3 c6 c7 c4 un c5 b3 F J
  ·rcases h.bucket hg with S|⟨S,a2⟩|⟨S,a2⟩|⟨S,a2⟩;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwt3 YK 2 J K;exact jwt3 YK 3 V K;exact jwt3 YK 4 J K;exact jwp14 YQ 13 hw ie S her d2 ut cm c4 c8 c5 b3 V K;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwt3 YK 2 J K;exact jwt3 YK 3 V K;exact jwt3 YK 4 J K;exact jwp14 YQ 14 hw a2 ie d2 gr S c8 c4 ut c5 b3 V K;rcases hf with J|J;rcases costs53 mix hp with ⟨I,a1⟩|⟨I,a1,b2⟩|⟨I,a1,b2⟩|⟨I,a1⟩;exact jwt3 YK 2 I K;exact jwt3 YK 3 a1 K;exact jwt3 YK 4 I K;exact jwp14 YQ 15 c7 d0 ie c8 a2 J c6 ut S c4 c5 b3 a1 a3;rcases costs53 mix hp with ⟨I,a1⟩|⟨I,a1,b2⟩|⟨I,a1,b2⟩|⟨I,a1⟩;exact jwt3 YK 2 I K;exact jwt3 YK 3 a1 K;exact jwt3 YK 4 I K;exact jwp15 YJ 9 c7 ie c9 a2 J c6 av S c4 un c5 b3 a1 a3;rcases hf with J|J;rcases costs53 mix hp with ⟨I,a1⟩|⟨I,a1,b2⟩|⟨I,a1,b2⟩|⟨I,a1⟩;exact jwt3 YK 2 I K;exact jwt3 YK 3 a1 K;exact jwt3 YK 4 I K;exact jwp14 YQ 16 c7 d0 ie c8 a2 J c6 ut S c4 c5 b3 a1 a3;rcases costs53 mix hp with ⟨I,a1⟩|⟨I,a1,b2⟩|⟨I,a1,b2⟩|⟨I,a1⟩;exact jwt3 YK 2 I K;exact jwt3 YK 3 a1 K;exact jwt3 YK 4 I K;exact jwp15 YJ 10 c7 av c9 a2 J c6 ie S c4 un c5 b3 a1 a3
  ·rcases h.bucket hg with S|⟨S,a2⟩|⟨S,a2⟩|⟨S,a2⟩;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwt3 YK 5 J K;exact jwt3 YK 6 V K;exact jwt3 YK 7 J K;exact jwp14 YQ 17 hw ie S her d2 c4 cm c8 ut c5 a3 V K;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwt3 YK 5 J K;exact jwt3 YK 6 V K;exact jwt3 YK 7 J K;exact jwp14 YQ 18 hw a2 ie d2 gr S c8 c4 ut c5 a3 V K;rcases costs53 mix hp with ⟨J,V⟩|⟨J,V,a5⟩|⟨J,V,a5⟩|⟨J,V⟩;exact jwt3 YK 5 J K;exact jwt3 YK 6 V K;exact jwt3 YK 7 J K;exact jwp14 YQ 19 hw ie d2 S gr cm c8 c4 ut c5 a3 V K;rcases hf with J|J;rcases costs53 mix hp with ⟨I,a1⟩|⟨I,a1,b2⟩|⟨I,a1,b2⟩|⟨I,a1⟩;exact jwt3 YK 5 I K;exact jwt3 YK 6 a1 K;exact jwt3 YK 7 I K;exact jwp14 YQ 20 c7 d0 ie c8 a2 J c6 ut S c4 c5 a3 a1 ef;rcases costs53 mix hp with ⟨I,a1⟩|⟨I,a1,b2⟩|⟨I,a1,b2⟩|⟨I,a1⟩;exact jwt3 YK 5 I K;exact jwt3 YK 6 a1 K;exact jwt3 YK 7 I K;exact jwp15 YJ 11 ef ie hw a2 J c6 c9 S c8 c4 un c5 a3 a1 av
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c4:=h.so
  have c5:=h.b0
  have c6:=h.q.hi
  have c7:=h.pay.pole.1
  have c8:=h.q.hc
  have c9:=h.q.he.1
  have d0:=h.q.ha
  have d1:=h.q.hv.2
  have d2:=h.q.he.2
  have d3:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have bzero : 0 ≤ max (T-2) 0:=le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with a4|a4
  ·specialize eqn2 a4
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 a4
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn a4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨Q,W⟩|⟨Q,W,a7,j⟩|⟨Q,W,a7,j⟩|⟨Q,W,a7⟩
   ·rcases nu3 with S|S
    ·rcases nu2 with J|J;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp17 YU 0 hk c9 c4 d0 S c8 c5 ie c6 c7 ut Q W F lmu3 I hg;exact jwp16 YL 0 hk c9 c4 d0 c8 c5 ie c6 c7 ut hg W l Q I F;exact jwp16 YL 0 hk c9 c4 d0 c8 c5 ie c6 c7 ut hg W l Q I F;exact jwp16 YL 1 hk c9 c4 d0 c8 c5 ie c6 c7 ut hg W D Q I U;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp15 YJ 12 hk d1 I c8 c5 c6 ie c7 ut Q W F lmu c4 hg;exact jwp15 YJ 13 hk d1 I c8 c5 c6 ie c7 ut hg W l Q c4 F;exact jwp15 YJ 13 hk d1 I c8 c5 c6 ie c7 ut hg W l Q c4 F;exact jwp15 YJ 14 hk d1 I c8 c5 c6 ie c7 ut hg W D Q c4 U;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp15 YJ 12 hk d1 J c8 c5 c6 ie c7 ut D W F lmu2 c4 hg;exact jwp16 YL 2 c4 hk c9 c8 c5 c6 ie c7 d0 hg W l Q av I F;exact jwp16 YL 2 c4 hk c9 c8 c5 c6 ie c7 d0 hg W l Q av I F;exact jwp16 YL 3 c4 hk c9 c8 c5 c6 ie c7 d0 hg W D Q av I U;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp16 YL 4 hk d1 J c8 c5 c6 ie c7 ut Q W F lmu2 I c4 hg;exact jwp15 YJ 15 hk d1 c8 c5 c6 ie c7 ut hg W l Q I c4 F;exact jwp15 YJ 15 hk d1 c8 c5 c6 ie c7 ut hg W l Q I c4 F;exact jwp15 YJ 16 hk d1 c8 c5 c6 ie c7 ut hg W D Q I c4 U
    ·rcases nearDiv53 nuq3 with J|⟨J,V⟩;rcases nu2 with I|I;rcases nearDiv53 nuq2 with D|⟨D,F⟩;rcases nu with O|O;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwp17 YU 1 c4 hk S c9 c8 c5 c6 ie c7 d0 W a6 Q O av lmu3 hg;exact jwp16 YL 5 c4 hk c9 c8 c5 c6 ie c7 d0 hg W a9 Q O av a6;exact jwp16 YL 5 c4 hk c9 c8 c5 c6 ie c7 d0 hg W a9 Q O av a6;exact jwp16 YL 6 c4 hk c9 c8 c5 c6 ie c7 d0 hg W o Q O av a8;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwp16 YL 7 hk d1 S c8 c5 c6 ie c7 ut Q W a6 lmu3 c4 O hg;exact jwp15 YJ 17 hk d1 c8 c5 c6 ie c7 ut hg W a9 Q c4 O a6;exact jwp15 YJ 17 hk d1 c8 c5 c6 ie c7 ut hg W a9 Q c4 O a6;exact jwp15 YJ 18 hk d1 c8 c5 c6 ie c7 ut hg W o Q c4 O a8;rcases nu with O|O;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwt2 YR 0 o F hg;exact jwt2 YR 1 F hg o;exact jwt2 YR 2 F o hg;exact jwp16 YL 8 c4 hk c9 ie c8 c5 c6 Q c7 d0 hg W o O av a8;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwt2 YR 0 o F hg;exact jwt2 YR 1 F hg o;exact jwt2 YR 3 F hg o;exact jwp15 YJ 19 d1 hk c8 c5 c6 ie c7 ut hg W o Q c4 O a8;rcases nu with D|D;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp16 YL 7 hk d1 S c8 c5 c6 ie c7 ut O W B lmu3 c4 I hg;exact jwp16 YL 9 c4 hk c9 D c8 c5 c6 ie c7 d0 hg W a0 Q av B;exact jwp16 YL 10 c4 hk c9 c8 c5 c6 ie c7 d0 hg D W a0 Q av B;exact jwp16 YL 11 c4 hk c9 D c8 c5 c6 ie c7 d0 hg W O Q av s;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp16 YL 12 c4 hk d1 c6 S c8 c5 ie c7 ut Q W B lmu3 D hg;exact jwp15 YJ 20 c4 hk d1 c6 c8 c5 ie c7 ut hg W a0 Q D B;exact jwp15 YJ 20 c4 hk d1 c6 c8 c5 ie c7 ut hg W a0 Q D B;exact jwp15 YJ 21 c4 hk d1 c6 c8 c5 ie c7 ut hg W O Q D s;rcases nu2 with I|I;rcases nu with D|D;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp16 YL 13 J c9 c4 d0 c8 c5 c6 c7 ut ie W B Q D hk hg;exact jwp16 YL 14 c9 J d0 c8 c5 c6 c7 ut hg ie W a0 Q D hk c4;exact jwp16 YL 15 c9 J d0 c6 c8 c5 ie c7 ut hg W a0 Q D hk c4;exact jwp16 YL 16 c9 c4 d0 c8 c5 ie c6 c7 ut hg W O Q D hk s;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YJ 22 J d1 D c8 c5 ie c7 ut c6 W B Q c4 hk hg;exact jwp15 YJ 23 d1 D c8 c5 J c7 ut hg c6 W a0 Q c4 hk ie;exact jwp15 YJ 24 d1 D c8 c5 c6 J c7 ut hg W a0 Q c4 hk ie;exact jwp15 YJ 25 d1 D c8 c5 c6 ie c7 ut hg W O Q c4 hk s;rcases nu with D|D;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YJ 22 J d1 I c8 c5 ie c7 ut c6 W B O c4 hk hg;exact jwp16 YL 17 c4 c9 D c8 c5 J c7 d0 hg c6 W a0 Q av hk ie;exact jwp16 YL 18 c9 c4 c8 c5 c6 J c7 d0 hg D W a0 Q av hk ie;exact jwp16 YL 19 c4 c9 D c8 c5 c6 ie c7 d0 hg W O Q av hk s;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YJ 26 c4 J d1 c6 hk c8 c5 c7 ut ie W B Q D hg;exact jwp15 YJ 27 c4 d1 c6 J c8 c5 c7 ut hg ie W a0 Q D hk;exact jwp15 YJ 28 c4 d1 c6 ie c8 c5 c7 ut hg J W a0 Q D hk;exact jwp15 YJ 29 c4 d1 c6 hk c8 c5 ie c7 ut hg W O Q D s
   ·rcases nu3 with S|S
    ·rcases nu2 with J|J;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp16 YL 20 hk c9 c4 d0 c8 c5 ie c6 c7 ut j hg F D J W;exact jwp16 YL 21 hk c9 c4 d0 c8 c5 ie c6 c7 ut j Q hg l I W;exact jwp16 YL 22 hk c9 c4 d0 c8 c5 ie c6 c7 ut j hg l Q I W;exact jwp16 YL 23 hk c9 c4 d0 c8 c5 ie c6 c7 ut j hg D Q I U;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp16 YL 24 c4 hk c9 c8 c5 c6 ie c7 d0 j hg F D av J W;exact jwp15 YJ 30 c4 hk I d2 c8 c5 c6 ie c7 ut j Q hg l W;exact jwp15 YJ 31 c4 hk I d2 c8 c5 c6 ie c7 ut j hg l Q W;exact jwp15 YI 0 c4 hk I d2 c8 c5 c6 ie c7 ut j hg D Q U;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp15 YI 1 hk d1 J c8 c5 c6 ie c7 ut j hg F D c4 W;exact jwp15 YJ 30 c4 hk J d2 c8 c5 c6 ie c7 ut j D hg l W;exact jwp16 YL 25 c4 hk c9 c8 c5 c6 ie c7 d0 j hg l Q av I W;exact jwp16 YL 26 c4 hk c9 c8 c5 c6 ie c7 d0 j hg D Q av I U;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp15 YI 1 hk d1 J c8 c5 c6 ie c7 ut j hg F D c4 W;exact jwp15 YI 2 c4 hk d2 c8 c5 c6 ie c7 ut j Q hg l I W;exact jwp15 YI 3 c4 hk d2 c8 c5 c6 ie c7 ut j hg l I Q W;exact jwp15 YI 4 c4 hk d2 c8 c5 c6 ie c7 ut j hg D I Q U
    ·rcases nearDiv53 nuq3 with J|⟨J,V⟩;rcases nu2 with I|I;rcases nearDiv53 nuq2 with D|⟨D,F⟩;rcases nu with O|O;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwp16 YL 27 c4 hk c9 I c8 c5 c6 ie c7 d0 j hg a6 o av W;exact jwp16 YL 28 c4 hk c9 c8 c5 c6 ie c7 d0 j Q hg a9 O av W;exact jwp16 YL 29 c4 hk c9 c8 c5 c6 ie c7 d0 j hg a9 Q O av W;exact jwp16 YL 30 c4 hk c9 c8 c5 c6 ie c7 d0 j hg o Q O av a8;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwp16 YL 27 c4 hk c9 I c8 c5 c6 ie c7 d0 j hg a6 o av W;exact jwp15 YI 2 c4 hk d2 c8 c5 c6 ie c7 ut j Q hg a9 O W;exact jwp15 YI 5 c4 hk d2 c8 c5 c6 ie c7 ut j hg a9 Q O W;exact jwp15 YI 6 c4 hk d2 c8 c5 c6 ie c7 ut j hg o Q O a8;rcases nu with O|O;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwt2 YR 4 F hg o;exact jwt2 YR 5 F o hg;exact jwt2 YR 2 F o hg;exact jwp16 YL 31 c4 hk c9 c6 c8 c5 Q ie c7 d0 j hg o O av a8;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwt2 YR 4 F hg o;exact jwt2 YR 5 F o hg;exact jwt2 YR 3 F hg o;exact jwp15 YI 7 d1 hk c8 c5 c6 ie c7 ut j hg o Q c4 O a8;rcases nu with D|D;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YI 8 hk d1 c8 c5 c6 ie c7 ut j hg B O c4 I W;exact jwp15 YI 2 c4 hk d2 c8 c5 c6 ie c7 ut j O hg a0 I W;exact jwp16 YM 0 c4 hk c9 c8 c5 c6 ie c7 d0 j D hg a0 Q av W;exact jwp16 YM 1 c4 hk c9 D c8 c5 c6 ie c7 d0 j hg O Q av s;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YI 9 c4 hk d1 c6 c8 c5 ie c7 ut j hg B O I W;exact jwp15 YI 10 c4 hk d1 c6 c8 c5 ie c7 ut j Q hg a0 D W;exact jwp15 YI 11 c4 hk d1 c6 c8 c5 ie c7 ut j hg a0 Q D W;exact jwp15 YI 12 c4 hk d1 c6 c8 c5 ie c7 ut j hg O Q D s;rcases nu2 with I|I;rcases nu with D|D;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp16 YM 2 c9 J d0 I c8 c5 c6 c7 ut j ie hg B O hk c4;exact jwp16 YM 3 c9 J d0 c8 c5 c6 c7 ut j ie hg a0 Q D hk c4;exact jwp16 YM 4 c9 J d0 c6 c8 c5 ie c7 ut j hg a0 Q D hk c4;exact jwp16 YM 5 c9 c4 d0 c8 c5 ie c6 c7 ut j hg O Q D hk s;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp16 YM 6 c4 c9 I c8 c5 J c7 d0 j c6 hg B O av hk ie;exact jwp15 YI 13 c4 D d2 c8 c5 J c7 ut j c6 hg a0 Q hk ie;exact jwp15 YI 14 D d2 c4 c8 c5 c6 J c7 ut j hg a0 Q hk ie;exact jwp15 YI 15 c4 D d2 c8 c5 c6 ie c7 ut j hg O Q hk s;rcases nu with D|D;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YI 16 d1 I c8 c5 J c7 ut j c6 hg B O c4 hk ie;exact jwp15 YI 13 c4 I d2 c8 c5 J c7 ut j c6 hg a0 O hk ie;exact jwp16 YM 7 c9 c4 c8 c5 c6 J c7 d0 j D hg a0 Q av hk ie;exact jwp16 YM 8 c4 c9 D c8 c5 c6 ie c7 d0 j hg O Q av hk s;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YI 17 c4 d1 c6 hk c8 c5 c7 ut j ie hg B J I O;exact jwp15 YI 18 c4 d1 c6 hk c8 c5 ie c7 ut j Q hg a0 J D;exact jwp15 YI 19 c4 d1 c6 ie c8 c5 c7 ut j hk hg a0 J D Q;exact jwp15 YI 20 c4 d1 c6 hk c8 c5 ie c7 ut j hg O Q D s
   ·rcases nu3 with S|S
    ·rcases nu2 with J|J;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp16 YM 9 hk c9 c4 d0 c8 c5 ie c6 c7 ut hg W F D J j;exact jwp16 YM 10 hk c9 c4 d0 c8 c5 ie c6 c7 ut hg W l D J j;exact jwp17 YU 2 hk c9 c4 d0 Q c8 c5 ie c6 c7 ut hg S l lmu3 I j;exact jwp16 YM 11 hk c9 c4 d0 c8 c5 ie c6 c7 ut hg U D Q I j;rcases nearDiv53 nuq3 with D|⟨D,F⟩;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp16 YM 12 c4 hk c9 c8 c5 c6 ie c7 d0 hg W B O av J j;exact jwp16 YM 13 c4 hk c9 c8 c5 c6 ie c7 d0 hg W a0 O av J j;exact jwp16 YM 14 c4 hk c9 D c8 c5 c6 ie c7 d0 hg S a0 lmu3 av j;exact jwp16 YM 15 c4 hk c9 S c8 c5 c6 ie c7 d0 cm s O D av j;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp16 YM 16 hk c9 c4 c8 c5 c6 D c7 d0 hg ie O B av J j;exact jwp16 YM 17 hk c9 c4 c8 c5 O D c7 d0 hg c6 ie a0 av J j;exact jwp16 YM 18 hk c9 c4 c8 c5 c6 D c7 d0 hg av ie a0 O J j;exact jwp15 YI 21 c4 Q hk d2 c8 c5 c6 ie c7 ut hg s O I j;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp15 YI 22 hk d1 J c8 c5 c6 ie c7 ut hg W F D c4 j;exact jwp15 YI 23 c4 hk J d2 c8 c5 c6 ie c7 ut hg W l D j;exact jwp17 YU 3 c4 hk c9 Q c8 c5 c6 ie c7 d0 hg S l lmu3 av I j;exact jwp16 YM 19 c4 hk c9 c8 c5 c6 ie c7 d0 hg U D Q av I j;rcases nearDiv53 nuq3 with D|⟨D,F⟩;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YI 22 hk d1 J c8 c5 c6 ie c7 ut hg W B O c4 j;exact jwp15 YI 23 c4 hk J d2 c8 c5 c6 ie c7 ut hg W a0 O j;exact jwp16 YM 20 c4 hk c9 D c8 c5 c6 ie c7 d0 hg S a0 av lmu3 j;exact jwp16 YM 21 c4 hk c9 S c8 c5 c6 ie c7 d0 cm s O av D j;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YI 24 d1 hk c8 c5 c6 D c7 ut hg ie B O c4 J j;exact jwp15 YI 25 d1 hk c8 c5 c6 D c7 ut hg ie a0 O c4 J j;exact jwp15 YI 26 Q hk d2 c4 c8 c5 c6 D c7 ut hg ie a0 I j;exact jwp15 YI 21 c4 Q hk d2 c8 c5 c6 ie c7 ut hg s O I j
    ·rcases nearDiv53 nuq3 with J|⟨J,V⟩;rcases nu2 with I|I;rcases nearDiv53 nuq2 with D|⟨D,F⟩;rcases nu with O|O;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwp16 YM 22 c4 hk c9 c8 c5 c6 ie c7 d0 hg I W a6 o av j;exact jwp16 YM 23 c4 hk c9 c8 c5 c6 ie c7 d0 hg I W a9 o av j;exact jwp17 YU 4 c4 hk c9 Q c8 c5 c6 ie c7 d0 hg I a9 lmu2 O av j;exact jwp16 YM 24 c4 hk c9 c8 c5 c6 ie c7 d0 hg a8 o Q O av j;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwp16 YM 22 c4 hk c9 c8 c5 c6 ie c7 d0 hg I W a6 o av j;exact jwp16 YM 23 c4 hk c9 c8 c5 c6 ie c7 d0 hg I W a9 o av j;exact jwp16 YM 14 c4 hk c9 D c8 c5 c6 ie c7 d0 hg I a9 lmu2 av j;exact jwp16 YM 15 c4 hk c9 I c8 c5 c6 ie c7 d0 cm a8 o D av j;rcases nu with O|O;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwt2 YR 4 F hg o;exact jwt2 YR 5 F o hg;exact jwt2 YR 3 F hg o;exact jwp16 YM 25 c4 hk c9 av c8 c5 c6 ie c7 d0 hg a8 o O Q j;rcases eqn2 with ⟨o,a6⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8,a9⟩|⟨o,a6,a8⟩;exact jwt2 YR 4 F hg o;exact jwt2 YR 5 F o hg;exact jwt2 YR 3 F hg o;exact jwp15 YI 21 c4 Q hk d2 c8 c5 c6 ie c7 ut hg a8 o O j;rcases nu with D|D;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YI 27 hk d1 c8 c5 c6 ie c7 ut hg W B O c4 I j;exact jwp15 YI 28 c4 hk d2 c8 c5 c6 ie c7 ut hg W a0 O I j;exact jwp16 YM 26 c4 hk c9 Q c8 c5 c6 ie c7 d0 hg D a0 lmu av j;exact jwp16 YM 27 c4 hk c9 D c8 c5 c6 ie c7 d0 hg s O Q av j;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YI 29 c4 hk d1 c6 c8 c5 ie c7 ut hg W B O I j;exact jwp15 YI 30 c4 hk d1 c6 c8 c5 ie c7 ut hg W a0 O I j;exact jwp16 YM 28 c4 hk d1 c6 Q c8 c5 ie c7 ut hg S a0 lmu3 D j;exact jwp15 YI 31 c4 hk d1 c6 c8 c5 ie c7 ut hg s O Q D j;rcases nu2 with I|I;rcases nu with D|D;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp16 YM 29 c9 J d0 c6 c8 c5 ie c7 ut hg I c4 B O hk j;exact jwp16 YM 30 c9 J d0 c6 c8 c5 ie c7 ut hg I c4 a0 O hk j;exact jwp16 YM 31 c9 J d0 c6 c8 c5 ie c7 ut hg c4 a0 Q D hk j;exact jwp16 YP 0 c9 c4 d0 c8 c5 ie c6 c7 ut hg s O Q D hk j;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp16 YP 1 c9 c4 c8 c5 c6 J c7 d0 hg I ie B O av hk j;exact jwp16 YP 2 c9 c4 c8 c5 c6 J c7 d0 hg I ie a0 O av hk j;exact jwp16 YP 3 c9 c4 c8 c5 c6 J c7 d0 hg I ie a0 O av hk j;exact jwp15 YN 0 c4 D d2 c8 c5 c6 ie c7 ut hg s O Q hk j;rcases nu with D|D;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YN 1 d1 I c8 c5 c6 J c7 ut hg ie B O c4 hk j;exact jwp15 YN 2 I d2 c4 c8 c5 c6 J c7 ut hg ie a0 O hk j;exact jwp16 YP 3 c9 c4 c8 c5 c6 J c7 d0 hg D ie a0 Q av hk j;exact jwp16 YP 4 c4 c9 D c8 c5 c6 ie c7 d0 hg s O Q av hk j;rcases eqn2 with ⟨O,B⟩|⟨O,B,s,a0⟩|⟨O,B,s,a0⟩|⟨O,B,s⟩;exact jwp15 YN 3 c4 d1 c6 ie c8 c5 c7 ut hg hk O B J I j;exact jwp15 YN 4 c4 d1 c6 ie c8 c5 c7 ut hg hk O a0 J I j;exact jwp15 YN 5 c4 d1 c6 Q c8 c5 ie c7 ut hg hk a0 J D j;exact jwp15 YN 6 c4 d1 c6 hk c8 c5 ie c7 ut hg s O Q D j
   ·rcases nu3 with S|S;rcases nu2 with J|J;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp16 YP 5 hk c9 c4 d0 c8 c5 ie c6 c7 ut hg Q F D J a7;exact jwp16 YP 6 hk c9 c4 d0 c8 c5 ie c6 c7 ut hg Q l D J a7;exact jwp16 YP 7 hk c9 c4 d0 c8 c5 ie c6 c7 ut hg Q l D J a7;exact jwp16 YP 8 hk c9 c4 d0 S a4 c5 ie c6 c7 ut d3 cm U lmu3 a7;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp16 YP 9 c4 hk c9 c8 c5 c6 ie c7 d0 hg Q F D av J a7;exact jwp16 YP 10 c4 hk c9 c8 c5 c6 ie c7 d0 hg Q l D av J a7;exact jwp16 YP 11 c4 hk c9 c8 c5 c6 ie c7 d0 hg Q l D av J a7;exact jwp16 YP 12 c4 hk c9 S a4 c5 c6 ie c7 d0 d3 cm U lmu3 av a7;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp15 YN 7 hk d1 J c8 c5 c6 ie c7 ut hg Q F D c4 a7;exact jwp15 YN 8 c4 hk J d2 c8 c5 c6 ie c7 ut hg Q l D a7;exact jwp15 YN 9 c4 hk J d2 c8 c5 c6 ie c7 ut hg Q l D a7;exact jwp16 YP 12 c4 hk c9 S a4 c5 c6 ie c7 d0 d3 cm U lmu3 av a7;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp15 YN 7 hk d1 J c8 c5 c6 ie c7 ut hg Q F D c4 a7;exact jwp15 YN 8 c4 hk J d2 c8 c5 c6 ie c7 ut hg Q l D a7;exact jwp15 YN 9 c4 hk J d2 c8 c5 c6 ie c7 ut hg Q l D a7;exact jwp16 YP 13 c4 hk c9 S a4 c5 c6 ie c7 d0 d3 cm U av lmu3 a7;rcases nu2 with J|J;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp16 YP 14 c4 hk c9 J c8 c5 c6 ie c7 d0 hg Q F D av a7;exact jwp16 YP 15 c4 hk c9 J c8 c5 c6 ie c7 d0 hg Q l D av a7;exact jwp16 YP 16 c4 hk c9 J c8 c5 c6 ie c7 d0 hg Q l D av a7;exact jwp16 YP 12 c4 hk c9 J a4 c5 c6 ie c7 d0 d3 cm U lmu2 av a7;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp16 YP 14 c4 hk c9 J c8 c5 c6 ie c7 d0 hg Q F D av a7;exact jwp16 YP 15 c4 hk c9 J c8 c5 c6 ie c7 d0 hg Q l D av a7;exact jwp16 YP 16 c4 hk c9 J c8 c5 c6 ie c7 d0 hg Q l D av a7;exact jwp16 YP 12 c4 hk c9 J a4 c5 c6 ie c7 d0 d3 cm U lmu2 av a7;rcases nu with I|I;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp15 YN 10 hk d1 c8 c5 c6 ie c7 ut hg Q F D c4 J a7;exact jwp15 YN 11 c4 hk d2 c8 c5 c6 ie c7 ut hg Q l D J a7;exact jwp15 YN 12 c4 hk d2 c8 c5 c6 ie c7 ut hg Q l D J a7;exact jwp16 YP 12 c4 hk c9 I a4 c5 c6 ie c7 d0 d3 cm U lmu av a7;rcases eqn2 with ⟨D,F⟩|⟨D,F,U,l⟩|⟨D,F,U,l⟩|⟨D,F,U⟩;exact jwp15 YN 13 c4 hk d1 c6 c8 c5 ie c7 ut hg Q F D J a7;exact jwp15 YN 14 c4 hk d1 c6 c8 c5 ie c7 ut hg Q l D J a7;exact jwp15 YN 15 c4 hk d1 c6 c8 c5 ie c7 ut hg Q l D J a7;exact jwp14 YQ 21 c4 hk h.q.hs c6 a4 c5 ie c7 ut cm U Q rv a7
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with S|S;rcases nu2 with J|J;rcases nu with I|I;exact jwp18 YV 0 hk c9 c4 d0 S c6 c5 ie cm c7 ut y2 y hL lmu3 I J a4;exact jwp18 YV 1 cm hk I c9 S c4 c5 c6 ie c7 d0 y d3 lmu3 y2 av J a4;rcases nu with I|I;exact jwp18 YV 2 cm hk J c9 S c4 c5 c6 ie c7 d0 y2 lmu3 d3 y av I a4;exact jwp18 YV 3 cm hk J c9 S c4 c5 c6 ie c7 d0 y2 d3 y I av lmu3 a4;rcases nearDiv53 nuq3 with J|⟨J,V⟩;rcases nu2 with I|I;rcases nu with D|D;exact jwp18 YV 4 cm hk S c9 I c4 c5 c6 ie c7 d0 lmu2 y y2 D av lmu3 a4;exact jwp18 YV 5 cm hk S c9 I c4 c5 c6 ie c7 d0 y J lmu2 y2 av D a4;rcases nu with D|D;exact jwp18 YV 6 cm hk S c9 D c4 c5 c6 ie c7 d0 y2 lmu J y av I a4;exact jwp17 YU 5 c4 hk d1 c6 S ie c5 cm c7 ut y2 J y lmu3 D I a4;rcases nu2 with I|I;rcases nu with D|D;exact jwp17 YU 6 J c9 lmu2 d0 I c6 c5 ie cm c7 ut c4 y y2 D hk a4;exact jwp17 YU 7 cm d3 D c9 I c4 c5 c6 lmu2 c7 d0 ie y y2 av hk a4;rcases nu with D|D;exact jwp17 YU 8 cm d3 I c9 D c4 c5 c6 lmu c7 d0 ie y y2 av hk a4;exact jwp16 YP 17 c4 J h.q.hs c6 ie c5 cm c7 ut hk y2 rv y D I a4
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c4:=h.pay.pole.1
  have c5:=h.q.hi
  have c6:=h.q.hL
  have c7:=h.b0
  have c8:=h.so
  have c9:=h.q.he.1
  have d0:=h.q.hv.1
  have d1:=h.q.hc
  have d2:=h.q.ha
  have d3:=h.q.he.2
  have d4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0:=le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with a4|⟨a4,c0⟩|⟨a4,c0⟩|⟨a4,c0⟩
  ·have fresh73:4*(k-r+w)≤2*128∨4*(k-r+w)=3*128∧-3*128≤yW∨4*128≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl a4
     clear * - hh73 hb0
     omega
   have extraJ:=mainJ a4
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY a4
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one a4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨Q,W,a7,j⟩|⟨Q,W,a7⟩|⟨Q,W,a7⟩|⟨Q,W⟩|⟨Q,W,a7,j⟩|⟨Q,W,a7⟩|⟨Q,W,a7,_⟩|⟨Q,W⟩
   ·exact jwt8 YT 3 hw high.eq c7 d4 d0 c8 d2 Q hg
   ·exact jwt8 YT 4 d0 d2 d4 Q c7 hw c8 high.eq hg
   ·rcases (Narrow73.main2 extra Q (by decide)) with ⟨S,a2,b1⟩
    ·exact jwp15 YN 16 hw av un c4 ie c8 d1 c7 d0 hg high.eq W a7 b1 Q
   ·rcases fresh73 with S|⟨S,a2⟩|S
    ·exact jwt3 YK 8 S Q
    ·rcases (Narrow73.main3 extraJ Q (by decide)) with ⟨J,V⟩
     ·rcases splitGap53 h.q.hp (by decide) (57) with I|I;rcases step53 k (69) with D|D;exact jwt8 YT 5 D high.eq d4 d0 d2 c8 c7 hg Q;exact jwp15 YN 17 high.eq la av d3 d1 c7 D hg I c4 un c6 W a2 Q;rcases h.highCash64 high with ⟨D,F⟩|D|⟨D,F,U,l⟩|⟨D,F,U,l⟩;exact jwp15 YN 18 c9 I high.eq c7 av D a4 c5 cm c6 W a2 ie Q c8;exact jwp15 YN 19 I high.eq c5 c9 a4 Q ie c4 ut c6 W a2 D cm;rcases splitGap53 (remAeps73 a) (by decide) (0) with O|O;exact jwt2 YR 6 ay F O;rcases step53 r (116) with o|o;exact jwt9 YX 0 Q F d0 ie c7 high.eq hg c8 I o;exact jwp15 YN 20 c4 ie o c8 Q a4 c7 high.eq cm ut c6 W a2 c5 F;exact jwt9 YX 1 d4 high.eq c8 d3 hw c7 U hg d0 Q
    ·exact jwt3 YK 9 Q S
   ·rcases (Narrow73.main4 extraJ Q (by decide)) with ⟨S,a2,b1,b7⟩
    ·rcases (Narrow73.main4 extra Q (by decide)) with ⟨J,V,a5,b8⟩
     ·exact jwp15 YN 21 c7 high.eq c8 c9 d1 ie av c4 un W j b8 hg Q
   ·rcases (Narrow73.main5 extra Q (by decide)) with ⟨S,a2,b1⟩
    ·rcases step53 r (89) with J|J;exact jwp15 YN 22 d0 c8 J d2 high.eq d1 c7 hg ie c4 ut c6 a7 b1 Q;rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩;rcases step53 k (83) with D|D;rcases step53 e (0) with O|O;exact jwt7 Jh 0 O c7 ie J d0 D c8 Q;exact jwp14 YQ 22 O I a4 c7 cm J c8 c4 ut c6 a7 b1 Q;exact jwp14 YQ 23 c9 c5 J D a4 I cm c4 ut c6 a7 b1 Q;exact jwp15 YN 23 ie high.eq c5 c8 a1 d1 I c7 hg c4 ut c6 a7 b1 Q
   ·rcases h.mains60 high with ⟨S,a2⟩|⟨S,a2,b1,b7⟩|⟨S,a2,b1,b7⟩|⟨S,a2,b1,b7,c1⟩|⟨S,a2,b1,b7,c1⟩
    ·rcases (Narrow73.main6 extra Q (by decide)) with ⟨J,V,a5,_⟩
     ·exact jwp15 YN 24 c5 high.w2 lm a4 ie cm high.eq uv W a7 a5 av S Q
    ·rcases (Narrow73.main6 extra Q (by decide)) with ⟨J,V,a5,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with I|I;exact jwp15 YN 25 av d4 a2 lm d1 hg d3 c4 un W a7 a5 I Q;rcases h.vCases with D|⟨D,F,U,l,b9,c3⟩;exact jwp15 YN 26 high.eq D c9 c5 a4 a2 cm c4 ut W a7 a5 I Q;exact jwp15 YN 27 high.eq high.w2 D c5 a4 ie cm c4 ut W a7 a5 F Q
    ·rcases (Narrow73.main6 extra Q (by decide)) with ⟨J,V,a5,_⟩
     ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩;exact jwp15 YN 28 cm d2 lm a4 c5 a2 I c4 ut W a7 a5 high.eq Q;exact jwt6 YW 0 c5 b1 high.w2 d3 I a1
    ·rcases (Narrow73.main6 extra Q (by decide)) with ⟨J,V,a5,_⟩
     ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with D|D;exact jwt8 YT 6 d0 high.eq lm a2 D ay ie;rcases step53 k (106) with O|O;exact jwp16 YP 18 d3 cm ya lm O a4 D high.eq c4 ut W a7 a5 ie Q;exact jwp15 YN 29 c9 hg a2 I c5 d1 high.eq O c4 ut W a7 a5 Q;exact jwt6 YW 1 I high.w2 a2 ie a1
    ·rcases (Narrow73.main6 extra Q (by decide)) with ⟨J,V,a5,_⟩
     ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with D|D;exact jwt8 YT 7 d0 a2 ay high.eq lm ie D;rcases step53 k (106) with O|O;exact jwp16 YP 19 d3 O lm high.eq a4 cm ya D c4 ut W a7 a5 ie Q;exact jwp15 YN 30 O high.eq ie a2 Q d1 I c4 ut W a7 a5 c5 hg;exact jwt6 YW 2 a2 I high.w2 ie a1
   ·rcases se a4 Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨S,a2⟩|⟨S,a2,b1,b7⟩|⟨S,a2,b1,b7⟩|⟨S,a2,b1,b7,c1⟩|⟨S,a2,b1,b7,c1⟩
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·exact jwp15 YN 31 c5 high.w2 ie a4 lm cm high.eq uv c6 y7 V av S Q
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with I|I;exact jwp15 YS 0 lm d4 a2 av d1 hg d3 c4 un c6 y7 V I Q;rcases h.vCases with D|⟨D,F,U,l,b9,c3⟩;exact jwp15 YS 1 a2 D cm c9 a4 c5 high.eq c4 ut c6 y7 V I Q;exact jwp15 YS 2 ie high.w2 cm D a4 c5 high.eq c4 ut c6 y7 V F Q
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩;exact jwp15 YS 3 cm d2 lm a4 c5 a2 I c4 ut c6 y7 V high.eq Q;exact jwt6 YW 0 c5 b1 high.w2 d3 I a1
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with D|D;exact jwt8 YT 8 d0 high.eq lm ie a2 ay D;rcases step53 k (138) with O|O;exact jwp16 YP 20 d3 ya high.eq lm a4 O cm D c4 ut c6 y7 V ie Q;exact jwp15 YS 4 c9 hg a2 c5 d1 high.eq O c4 ut c6 y7 V I eq7;exact jwt6 YW 3 I a2 high.w2 ie a1
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·rcases h.vCases with I|⟨I,a1,b2,b4,b5,b6⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with D|D;exact jwt8 YT 7 d0 a2 ay high.eq lm ie D;rcases step53 k (138) with O|O;exact jwp16 YP 21 d3 cm O lm a4 high.eq ya D c4 ut c6 y7 V ie Q;exact jwp15 YS 5 high.eq ie a2 O d1 eq7 I c4 ut c6 y7 V c5 hg;exact jwt6 YW 3 I a2 high.w2 ie a1
    ·rcases h.mains60 high with ⟨S,a2⟩|⟨S,a2,b1,b7⟩|⟨S,a2,b1,b7⟩|⟨S,a2,b1,b7,c1⟩|⟨S,a2,b1,b7,c1⟩
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·exact jwp15 YS 6 c5 high.w2 ie a4 cm high.eq lm uv c6 W V av S ge8
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·exact jwp15 YS 7 high.eq ie a2 c9 a4 cm c5 high.w2 c4 ut c6 W V ge8
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·exact jwp15 YS 8 ie cm a2 c5 a4 high.w2 lm c4 ut c6 W V high.eq ge8
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·exact jwp15 YS 9 lm b1 high.eq a2 a4 c5 cm c4 ut c6 W V ie ge8
     ·rcases (Narrow73.main7 extra Q (by decide)) with ⟨J,V⟩
      ·exact jwp15 YS 10 c5 cm a2 b1 a4 high.eq lm c4 ut c6 W V ie ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 a4 with S|⟨S,a2⟩|S;exact jwp15 YS 11 c5 high.eq c9 c0 d2 S c7 ie c8 c4 ut c6 y y2 a4;exact jwp15 YS 12 c8 av c0 high.eq c9 c7 a4 ie c4 un a2 y y2 S;exact jwp15 YS 13 S c5 lm c0 ie high.eq c9 a4 high.w2 c4 ut c6 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 a4 with S|⟨S,a2,b1⟩|S;exact jwp15 YS 14 c5 c0 c9 S d2 high.eq c7 ie c8 c4 ut c6 y y2 a4;exact jwp15 YS 15 c0 c5 av c9 high.eq high.w2 c7 ie d2 c4 c8 a2 y y2 a4;exact jwp15 YS 16 S a4 c5 lm high.eq ie c9 cm high.w2 c4 ut c6 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact jwp15 YS 17 c5 high.eq c9 d2 c0 lm c7 ie c8 c4 ut c6 y y2 a4
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
