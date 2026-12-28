import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x1
open Lean (RArray)
open Int.Internal.Linear
private abbrev a8 {α:Type}:= @RArray.branch α
private abbrev ab {α:Type}:= @RArray.leaf α
private abbrev aO:=Expr.var
private abbrev ao:=Expr.num
private abbrev pZM:=Expr.mulL
private abbrev a7:=Expr.add
private abbrev pZS:=Expr.sub
private abbrev aW:=Expr.neg
private abbrev pZF:=Formula.le
private abbrev pZT:=Formula.lt
private abbrev aj:=Formula.alt
private abbrev pZP:=Formula.both
private abbrev a9:=Formula.le (.num 0)
private abbrev pZH (e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private abbrev ai (t:ℤ) (i:ℕ):=Expr.mulL t (.var i)
private abbrev aV (i:ℕ):=Expr.neg (.var i)
private abbrev nPA:=aO 13
private abbrev gy:=ab (a9 nPA)
private abbrev nPY:=aO 8
private abbrev gz:=ab (a9 nPY)
private abbrev nPL:=ao 1
private abbrev nPE:=aV 13
private abbrev sH:=a7 nPL nPE
private abbrev nPG:=aV 17
private abbrev nPEt:=ab (a9 (a7 sH nPG))
private abbrev nPM:=aO 10
private abbrev iZ:=ab (a9 nPM)
private abbrev nPV:=aV 10
private abbrev yP:=a7 nPL nPV
private abbrev yQ:=ab (a9 yP)
private abbrev jt:=ai (-2) 3
private abbrev nPD:=aO 15
private abbrev ju:=ai (2) 3
private abbrev nPI:=aV 15
private abbrev nP5:=ab (a9 nPD)
private abbrev nPC:=aO 14
private abbrev nPDX:=ab (a9 (a7 nPA nPC))
private abbrev nPa:=aV 8
private abbrev jw:=ai (2) 14
private abbrev pg:=ai (-4) 17
private abbrev nPN:=aV 18
private abbrev nPf:=aO 7
private abbrev i5:=ab (a9 nPf)
private abbrev nPi:=aO 20
private abbrev pj:=ab (a9 nPi)
private abbrev nPc:=aV 20
private abbrev nPF:=aV 14
private abbrev yR:=a7 nPF nPD
private abbrev nPP:=aO 16
private abbrev yS:=a7 nPC nPI
private abbrev nPJ:=aV 16
private abbrev nPO:=aO 18
private abbrev nPr:=aO 1
private abbrev sI:=ab (a9 (a7 nPL nPr))
private abbrev mN:=ai (-2) 5
private abbrev sJ:=ai (2) 5
private abbrev yT:=a7 nPL sJ
private abbrev nPEu:=ab (a9 (a7 yT nPJ))
private abbrev yU:=ai (2) 0
private abbrev gW:=a7 nPL yU
private abbrev nPk:=aV 7
private abbrev ut:=ab (a9 (a7 gW nPk))
private abbrev nPd:=aV 11
private abbrev nPEv:=ab (a9 (a7 (a7 nPA nPD) nPN))
private abbrev jx:=a9 nPG
private abbrev nPe:=ao 2
private abbrev nPT:=aW nPe
private abbrev yV:=aj jx (a9 (a7 nPT nPD))
private abbrev uv:=ai (-4) 4
private abbrev nPDb:=a7 nPL (ai (4) 4)
private abbrev yW:=aW (ao 16)
private abbrev nPK:=aO 12
private abbrev nPR:=aO 9
private abbrev nP9:=ab (a9 nPR)
private abbrev mO:=ai (-2) 2
private abbrev nPo:=aO 19
private abbrev sK:=ai (2) 2
private abbrev nPDc:=a7 nPL sK
private abbrev nPQ:=aO 11
private abbrev yX:=a7 nPV nPQ
private abbrev yY:=ai (-2) 12
private abbrev nPm:=aV 19
private abbrev yZ:=a7 nPM nPd
private abbrev nPB:=aW nPL
private abbrev nPCm:=a7 (a7 nPB (ai (-30) 0)) (ai (-144) 1)
private abbrev hx:=aV 1
private abbrev y_:=a7 nPB hx
private abbrev mP:=ab (aj (a9 y_) (a9 nPr))
private abbrev nPn:=aV 5
private abbrev z0:=a7 nPB nPn
private abbrev nPp:=aO 5
private abbrev jz:=ab (aj (a9 z0) (a9 nPp))
private abbrev g7:=aO 0
private abbrev nPq:=ab (aj (a9 (a7 nPB (aV 0))) (a9 g7))
private abbrev nPs:=aV 3
private abbrev uw:=a7 nPB nPs
private abbrev nPl:=aO 3
private abbrev uy:=a9 nPl
private abbrev jA:=ab (aj (a9 uw) uy)
private abbrev nPW:=aV 4
private abbrev nPCn:=a7 nPB nPW
private abbrev nPb:=aO 4
private abbrev uC:=a9 nPb
private abbrev i_:=ab (aj (a9 nPCn) uC)
private abbrev uH:=aj (a9 (a7 nPL nPc)) (a9 (a7 nPT nPi))
private abbrev nPU:=aV 6
private abbrev nPZ:=aO 6
private abbrev z1:=a7 nPB nPZ
private abbrev ps:=ab (aj (a9 nPU) (a9 z1))
private abbrev nPw:=ao 4
private abbrev nPu:=aW nPw
private abbrev nPj:=ao 3
private abbrev z2:=a7 nPB nPl
private abbrev jB:=ab (aj (a9 nPs) (a9 z2))
private abbrev nPX:=aV 9
private abbrev uN:=a7 nPL nPX
private abbrev nPEw:=ab (a9 (a7 uN nPE))
private abbrev z4:=a7 nPL nPU
private abbrev nPEx:=ab (a9 (a7 nPR nPM))
private abbrev l1:=ai (2) 10
private abbrev l2:=ai (-4) 13
private abbrev jC:=ab (a9 nPP)
private abbrev nPEy:=ab (a9 (a7 gW nPs))
private abbrev nPDj:=ab (a9 (a7 nPk nPQ))
private abbrev l3:=ab (a9 nPp)
private abbrev nPS:=aV 12
private abbrev z5:=ai (-4) 8
private abbrev z6:=a9 (a7 nPL nPk)
private abbrev nPDk:=a7 jt nPk
private abbrev nPDl:=a7 ju nPf
private abbrev jE:=ai (2) 11
private abbrev jF:=ai (-4) 15
private abbrev uQ:=ab (a9 nPO)
private abbrev nPDm:=a7 nPQ nPE
private abbrev nPEz:=ab (a9 (a7 gW nPW))
private abbrev mR:=a9 nPN
private abbrev j3:=ab (a9 nPC)
private abbrev sL:=a9 nPF
private abbrev pu:=ai (-2) 8
private abbrev l4:=ai (2) 12
private abbrev px:=a9 nPI
private abbrev uV:=a7 nPT nPA
private abbrev nPE0:=ab (aj px (a9 uV))
private abbrev j5:=ab (a9 nPZ)
private abbrev nPH:=aO 17
private abbrev hB:=ai (-2) 9
private abbrev jG:=ab (aj (a9 nPd) (a9 (a7 nPB nPQ)))
private abbrev pA:=ab (aj (a9 nPk) (a9 (a7 nPB nPf)))
private abbrev pB:=a9 nPV
private abbrev l5:=ab (aj pB (a9 (a7 nPB nPM)))
private abbrev j6:=ab (a9 nPo)
private abbrev sM:=a7 nPL nPI
private abbrev uY:=a7 nPL nPS
private abbrev sN:=a9 uY
private abbrev nP0:=ai (-2) 4
private abbrev nP6:=ai (2) 4
private abbrev g8:=ai (2) 16
private abbrev uZ:=ai (-4) 19
private abbrev nP7:=aO 22
private abbrev pC:=ab (a9 nP7)
private abbrev nP3:=aV 22
private abbrev i6:=ai (2) 8
private abbrev nPDp:=ab (a9 (a7 gW nPX))
private abbrev z7:=ab (a9 nP3)
private abbrev pD:=ai (-2) 13
private abbrev mU:=ai (2) 13
private abbrev pE:=ai (2) 17
private abbrev pG:=ai (4) 13
private abbrev vv:=ai (-4) 6
private abbrev xa:=ai (4) 6
private abbrev g9:=ab (a9 nPQ)
private abbrev mW:=ai (4) 14
private abbrev nPE1:=a9 (a7 nPA (ai (-12) 14))
private abbrev nPg:=aO 21
private abbrev z8:=a7 nPL ju
private abbrev sO:=ai (-4) 14
private abbrev z9:=a7 nPS nPA
private abbrev jH:=ai (-2) 14
private abbrev nPh:=aV 21
private abbrev zc:=a7 nPK nPE
private abbrev xb:=a9 (a7 nPB nPr)
private abbrev zj:=aj (a9 hx) xb
private abbrev sP:=ab (aj px (a9 (a7 nPB nPD)))
private abbrev pJ:=a9 nPm
private abbrev xc:=a9 (a7 nPB nPo)
private abbrev zp:=aj pJ xc
private abbrev zq:=aW (ao 17)
private abbrev pN:=aV 2
private abbrev pO:=a7 nPL pN
private abbrev l6:=aO 2
private abbrev m_:=ab (aj (a9 pO) (a9 (a7 nPT l6)))
private abbrev nPt:=aW nPj
private abbrev nPE2:=aj (a9 (a7 nPe nPn)) (a9 (a7 nPt nPp))
private abbrev sQ:=a9 nPS
private abbrev xd:=a9 (a7 nPB nPK)
private abbrev jJ:=ab (aj sQ xd)
private abbrev nPCu:=aW (ao 86)
private abbrev xe:=a9 (a7 nPB nPR)
private abbrev n5:=ab (aj (a9 nPX) xe)
private abbrev nPDw:=aj (a9 (a7 nPj pN)) (a9 (a7 nPu l6))
private abbrev sR:=a7 nPL nPn
private abbrev zr:=aj (a9 sR) (a9 (a7 nPT nPp))
private abbrev jK:=ao 8
private abbrev nPv:=aW jK
private abbrev nPx:=ao 7
private abbrev gB:=ao 5
private abbrev gD:=ao 6
private abbrev j7:=aW gD
private abbrev nP1:=aW gB
private abbrev hC:=aW nPx
private abbrev nPB0:=aW (ao 11)
private abbrev jL:=ao 9
private abbrev nP2:=aW jL
private abbrev pP:=ai (-2) 17
private abbrev zt:=ai (2) 19
private abbrev nPCx:=ai (-2) 19
private abbrev l7:=ai (2) 7
private abbrev j8:=ai (-2) 7
private abbrev nPE3:=aj (a9 (a7 gD nPn)) (a9 (a7 hC nPp))
private abbrev l8:=aW (ao 10)
private abbrev sS:=a7 nPL nPd
private abbrev pS:=ai (2) 15
private abbrev nPE4:=a7 (a7 nPV (ai (3) 14)) pS
private abbrev pU:=ab (a9 nPg)
private abbrev pV:=ai (8) 2
private abbrev nPE5:=ab (a9 (a7 pV nPS))
private abbrev n6:=ai (2) 18
private abbrev pW:=ai (-2) 18
private abbrev zu:=a7 nPL l7
private abbrev pY:=ab (a9 (a7 pO ju))
private abbrev pZ:=ai (2) 20
private abbrev xf:=ai (-2) 20
private abbrev zx:=a7 nPd nPK
private abbrev gK:=ab (a9 nPK)
private abbrev xg:=a7 nPT nPP
private abbrev n7:=ai (-4) 5
private abbrev xi:=a7 nPj (ai (4) 5)
private abbrev nPDy:=a7 (a7 nPB (ai (-10) 0)) (ai (-180) 1)
private abbrev zB:=aj (a9 (a7 nPB nPk)) (a9 nPf)
private abbrev zD:=aj (a9 (a7 nPL nPh)) (a9 (a7 nPT nPg))
private abbrev sT:=a7 nPB nPU
private abbrev qe:=ab (aj (a9 sT) (a9 nPZ))
private abbrev zE:=a9 (a7 nPB nPY)
private abbrev l9:=ab (aj (a9 nPa) zE)
private abbrev xj:=a7 nPB nPi
private abbrev zG:=aj (a9 nPc) (a9 xj)
private abbrev zI:=ai (4) 8
private abbrev nPE6:=ab (aj (a9 sM) (a9 (a7 nPT nPD)))
private abbrev la:=a9 nPJ
private abbrev qg:=a9 (a7 nPB nPP)
private abbrev qi:=ab (aj la qg)
private abbrev qj:=a9 (a7 nPB nPC)
private abbrev sU:=ab (aj sL qj)
private abbrev nPC3:=aj (a9 (a7 nPT nPn)) (a9 (a7 nPL nPp))
private abbrev sV:=a9 (a7 nPL nPa)
private abbrev zN:=aj sV (a9 (a7 nPT nPY))
private abbrev nPE7:=ab (a9 (a7 nPX nPA))
private abbrev nPE8:=ab (a9 (a7 sH nPN))
private abbrev nPE9:=ab (a9 (a7 (a7 nP0 nPV) nPD))
private abbrev nPFA:=ab (a9 (a7 (a7 nP6 nPM) nPI))
private abbrev zO:=a7 (a7 nPX (ai (3) 13)) jw
private abbrev nPFC:=a8 10 (ab (a9 (a7 (a7 zO (ai (-4) 18)) nPm))) gz
private abbrev zS:=ab (a9 (a7 (ai (-8) 2) nPQ))
private abbrev zV:=ab (a9 (a7 pV nPd))
private abbrev nPFD:=ab (a9 (a7 (a7 (a7 yR pE) nPm) nPc))
private abbrev nPFE:=ab (a9 (a7 (a7 (a7 yS pP) nPo) nPi))
private abbrev nPFF:=ab (a9 (a7 (a7 nPr j8) nPH))
private abbrev nPFG:=ab (a9 (a7 zu nPG))
private abbrev zW:=ab (a9 (a7 gW nPa))
private abbrev nPFH:=ab (a9 (a7 vv nPH))
private abbrev nPFI:=ab (a9 (a7 (a7 nPj xa) nPG))
private abbrev H_:=ab (a9 (a7 nPv nPQ))
private abbrev sW:=ab (a9 (a7 nPB l6))
private abbrev nPFJ:=ab (a9 (a7 nPM nPN))
private abbrev i7:=ai (-2) 11
private abbrev nPFK:=ab (a9 (a7 (a7 n7 nPM) nPG))
private abbrev nPFL:=a7 (a7 xi nPV) nPH
private abbrev nPFM:=ab (a9 (a7 nPe nPP))
private abbrev nPFN:=a7 (a7 (a7 n7 nPM) nPP) nPG
private abbrev nPFO:=ab (a9 (a7 nPe nPK))
private abbrev nPFP:=aj (a9 (a7 nPx nPd)) (aj (a9 (a7 nP2 nPQ)) (aj jx (aj (a9 (a7 xa nPG)) (aj (a9 (a7 (a7 nPT vv) nPH)) (a9 nPK)))))
private abbrev nPFQ:=a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPDy (ai (-736) 3)) (ai (243) 9)) (ai (-23) 10)) (ai (168) 11)) (ai (-162) 12)) (ai (-852) 13)) (ai (-287) 14)) (ai (-217) 15)) (ai (-35) 16)) (ai (597) 18)) (ai (143) 19)) (ai (-54) 20))
private abbrev nPD4:=aj (a9 (a7 nPw nPW)) (a9 (a7 nP1 nPb))
private abbrev nPFR:=aj (a9 (a7 nPw nPF)) (a9 (a7 nP1 nPC))
private abbrev xk:=a9 (a7 nPB nPJ)
private abbrev Im:=a7 nPT nPZ
private abbrev ql:=ab (aj (a9 nPE) (a9 (a7 nPB nPA)))
private abbrev nPFS:=aj (a9 (a7 nPt nPn)) (a9 (a7 nPe nPp))
private abbrev nPFT:=aj (a9 (a7 nPx nPF)) (a9 (a7 nPv nPC))
private abbrev jN:=ai (-2) 6
private abbrev qm:=ai (2) 6
private abbrev IO:=ab (aj (a9 z4) (a9 Im))
private abbrev I_:=aj mR (a9 (a7 nPB nPO))
private abbrev nPD7:=aj (a9 (a7 jK nPI)) (a9 (a7 nP2 nPD))
private abbrev hE:=ab (a9 nPH)
private abbrev nPFU:=ab (a9 (a7 sS nPG))
private abbrev J_:=a7 (a7 nPk (ai (3) 11)) l4
private abbrev nPFW:=a8 9 (ab (a9 (a7 (a7 J_ pg) nPN))) j5
private abbrev nPFX:=ab (a9 (a7 (ai (-8) 2) nPR))
private abbrev K_:=ab (a9 (a7 pV nPX))
private abbrev j9:=ai (-2) 16
private abbrev sX:=ab (a9 (a7 gW nPU))
private abbrev nPFY:=ab (a9 (a7 pO nP6))
private abbrev LE:=ab (a9 (a7 nPv nPR))
private abbrev xl:=ai (-4) 3
private abbrev LI:=a7 nPj (ai (4) 3)
private abbrev nPEB:=a7 nPe nPM
private abbrev nPFZ:=aj (a9 (a7 jK nPX)) (a9 (a7 nP2 nPR))
private abbrev lf:=ai (-2) 10
private abbrev nPFa:=a7 (a7 nPe lf) (ai (4) 11)
private abbrev t5:=ai (4) 15
private abbrev nPFb:=aj (a9 (a7 nPe nPG)) (a9 (a7 nPt nPH))
private abbrev nPFc:=aj (a9 (a7 jK nPd)) (a9 (a7 nP2 nPQ))
private abbrev t6:=aW (ao 12)
private abbrev xm:=aW (ao 13)
private abbrev nPFd:=aj (a9 (a7 (ao 15) nPF)) (a9 (a7 yW nPC))
private abbrev LT:=a7 nPv nPf
private abbrev xo:=a7 nPL nPs
private abbrev nPFe:=aj (a9 xo) (a9 (a7 nPT nPl))
private abbrev L_:=aW (ao 14)
private abbrev t7:=ab (aj (a9 (a7 nPe nPW)) (a9 (a7 nPt nPb)))
private abbrev xp:=a7 nPB g7
private abbrev t8:=ab (aj (a9 (aV 0)) (a9 xp))
private abbrev nPFf:=aj (a9 (a7 gD nPF)) (a9 (a7 hC nPC))
private abbrev nPFg:=aj z6 (a9 (a7 nPT nPf))
private abbrev nPEE:=ab (a9 (a7 nPa nPK))
private abbrev nPFh:=a8 1 gK (a8 2 gz nPEE)
private abbrev nPEF:=ab (a9 (a7 uY nPJ))
private abbrev t9:=ab (a9 uN)
private abbrev M_:=a7 (a7 nPa (ai (3) 12)) mU
private abbrev li:=ai (-4) 16
private abbrev nPEG:=ab (a9 (a7 (a7 M_ li) nPG))
private abbrev nPFj:=ab (a9 (a7 (a7 (a7 (a7 nPE nPC) pS) nPG) nPN))
private abbrev qo:=ai (-2) 15
private abbrev nPFk:=ab (a9 (a7 (a7 (a7 (a7 nPA nPF) qo) nPH) nPO))
private abbrev xq:=ab (a9 (a7 nPL g7))
private abbrev nPEH:=a7 g7 mN
private abbrev Ne:=a7 nPj (ai (4) 4)
private abbrev Nk:=a7 nPk lf
private abbrev nPEJ:=a7 nPT nPC
private abbrev nPFl:=ab (a9 (a7 nPe nPQ))
private abbrev nPEK:=a7 nPL nPQ
private abbrev jO:=ab (aj (a9 (a7 nPB pN)) (a9 l6))
private abbrev nPFm:=aj (a9 (a7 nPj nPF)) (a9 (a7 nPu nPC))
private abbrev N_:=aj (a9 (a7 nPj nPE)) (a9 (a7 nPu nPA))
private abbrev nPFn:=aj (a9 (a7 nPT nPd)) (a9 nPEK)
private abbrev qp:=ab (aj (a9 pN) (a9 (a7 nPB l6)))
private abbrev nPFo:=ab (aj (a9 (a7 nPB nPG)) (a9 nPH))
private abbrev OW:=aj (a9 (a7 nPe nPE)) (a9 (a7 nPt nPA))
private abbrev nPFp:=ab (a9 (a7 nPU nPM))
private abbrev nPFq:=ab (a9 (a7 nPM nPQ))
private abbrev nPFr:=a7 (a7 nPU (ai (3) 10)) jE
private abbrev qr:=ai (8) 1
private abbrev O_:=ab (a9 (a7 qr nPa))
private abbrev P_:=a7 nPQ nPS
private abbrev nP8:=ab (a9 (a7 (a7 nPL hx) sK))
private abbrev Q_:=ab (a9 (a7 nPv nPY))
private abbrev nPEP:=a7 (a7 nPB (ai (-16) 0)) (ai (-32) 2)
private abbrev nPFs:=aj (a9 (a7 nPw nPd)) (a9 (a7 nP1 nPQ))
private abbrev gb:=ai (2) 9
private abbrev nPFt:=a7 (a7 nPW (ai (3) 8)) gb
private abbrev nPFu:=ab (a9 (a7 qr nPU))
private abbrev nPFv:=ab (a9 (a7 nPv nPZ))
private abbrev xs:=ai (-14) 11
private abbrev n8:=ab (aj (a9 (a7 nPL hx)) (a9 (a7 nPT nPr)))
private abbrev R_:=a7 jt nPX
private abbrev Sz:=a7 ju nPR
private abbrev S_:=ab (a9 (a7 qr nPV))
private abbrev T_:=a7 jN nPD
private abbrev ta:=a7 nPL qm
private abbrev nPFw:=ab (a9 (a7 ta nPI))
private abbrev nPFx:=ab (a9 (a7 n7 nPD))
private abbrev nPFy:=ab (a9 (a7 xi nPI))
private abbrev xt:=ab (a9 (a7 nPv nPM))
private abbrev nPFz:=ab (a9 (a7 (a7 (a7 nPK jw) li) nPG))
private abbrev U_:=a7 (a7 nPe hB) (ai (4) 10)
private abbrev xu:=a7 nPx nPV
private abbrev xv:=a9 (a7 nP2 nPM)
private abbrev xw:=a9 (a7 nPB nPp)
private abbrev xz:=aj (a9 nPn) xw
private abbrev V_:=aj (a9 (a7 nPe nPs)) (a9 (a7 nPt nPl))
private abbrev nPF0:=aj (a9 (a7 gB nPs)) (a9 (a7 j7 nPl))
private abbrev nPF1:=aj (a9 (a7 nPe hx)) (a9 (a7 nPt nPr))
private abbrev qs:=ai (-2) 1
private abbrev tb:=ai (-2) 0
private abbrev tg:=a7 nPB tb
private abbrev xA:=a9 (a7 nPx nPE)
private abbrev W_:=aj xA (a9 (a7 nPv nPA))
private abbrev X_:=ab (a9 (a7 nPa nPQ))
private abbrev xP:=ab (a9 (a7 sS nPI))
private abbrev xR:=a7 nPQ nPK
private abbrev Y_:=a7 (a7 (a7 (a7 nPa (ai (3) 11)) l4) jF) nPJ
private abbrev Z_:=ab (a9 (a7 yT nPF))
private abbrev _b:=a7 (a7 nPQ nPA) nPJ
private abbrev ti:=a7 (a7 nPB (ai (-8) 0)) (ai (-48) 2)
private abbrev qt:=ai (4) 16
private abbrev qu:=ai (-4) 12
private abbrev _c:=ab (a9 (a7 qr nPk))
private abbrev xT:=a7 nPL nP6
private abbrev xZ:=ab (a9 (a7 nPk nPM))
private abbrev jQ:=ai (-4) 10
private abbrev tj:=a7 nPB nPd
private abbrev _d:=ab (aj (a9 tj) (a9 nPQ))
private abbrev tk:=aj (a9 (a7 nPj nPX)) (a9 (a7 nPu nPR))
private abbrev x_:=a7 nPB nPF
private abbrev _f:=ab (a9 (a7 nPU nPR))
private abbrev _h:=a7 (a7 (a7 (a7 nPU (ai (3) 9)) l1) l2) nPF
private abbrev _i:=ab (a9 (a7 xT nPS))
private abbrev _j:=ab (a9 (a7 gW nPn))
private abbrev tq:=a7 tg (ai (-4) 1)
private abbrev _k:=a7 (a7 nPk (ai (3) 10)) jE
private abbrev qw:=ab (aj (a9 (a7 nPj nPW)) (a9 (a7 nPu nPb)))
private abbrev _o:=a7 (a7 nP0 nPX) nPA
private abbrev _p:=a7 (a7 nP6 nPR) nPE
private abbrev _q:=ab (a9 (a7 pV nPV))
private abbrev _r:=a7 (a7 (a7 z9 mW) nPJ) nPG
private abbrev _t:=a7 (a7 (a7 zc sO) nPP) nPH
private abbrev tu:=a7 nPr jN
private abbrev _u:=ab (aj pB (a9 (a7 nPR nPd)))
private abbrev _v:=aj (a9 (a7 (ao 10) nPJ)) (a9 (a7 nPB0 nPP))
private abbrev _w:=aj (a9 (a7 gD nPS)) (a9 (a7 hC nPK))
private abbrev qx:=ai (-6) 15
private abbrev y2:=aj (a9 (a7 nPw nPS)) (a9 (a7 nP1 nPK))
private abbrev y3:=a7 (a7 tg (ai (-16) 1)) (ai (-32) 3)
private abbrev y8:=a7 nPB nPb
private abbrev n9:=ab (aj (a9 nPW) (a9 y8))
private abbrev _x:=ab (aj jx (a9 (a7 nPB nPH)))
private abbrev y9:=a7 nPL nPW
private abbrev ya:=aj (a9 y9) (a9 (a7 nPT nPb))
private abbrev _y:=aj (a9 (a7 nPL nPF)) (a9 nPEJ)
private abbrev yb:=aj (a9 (a7 nPj nPU)) (a9 (a7 nPu nPZ))
private abbrev tv:=a7 nPL nPN
private abbrev _z:=aj (a9 tv) (a9 (a7 nPT nPO))
private abbrev _A:=aj (a9 (a7 nPx nPG)) (a9 (a7 nPv nPH))
private abbrev nPz:=aV 24
private abbrev hI:=aO 25
private abbrev i8:=aV 25
private abbrev nPy:=aO 24
private abbrev yc:=a7 nPl i7
private abbrev ye:=a7 nPL jE
private abbrev _B:=ab (a9 (a7 tb nPA))
private abbrev _C:=ab (a9 (a7 gW nPE))
private abbrev ty:=a7 nPj (ai (4) 10)
private abbrev na:=a7 nPL (ai (2) 1)
private abbrev tD:=ab (a9 (a7 nPr mO))
private abbrev tL:=a7 tg xl
private abbrev _D:=ab (aj (a9 (a7 nPB nPa)) (a9 nPY))
private abbrev _F:=aj (a9 P_) (a9 (a7 tj nPK))
private abbrev qA:=ab (a9 (a7 nPL nPl))
private abbrev yf:=a7 mO nPU
private abbrev yg:=a7 nPL nPm
private abbrev _G:=ab (aj (a9 (a7 nPB nPX)) (a9 nPR))
private abbrev tN:=aj (a9 (a7 nPe nPS)) (a9 (a7 nPt nPK))
private abbrev _H:=aj (a9 (a7 nPe nPJ)) (a9 (a7 nPt nPP))
private abbrev yh:=a7 nPL nPJ
private abbrev qB:=ab (a9 (aO 23))
private abbrev yi:=ab (a9 (a7 sR i6))
private abbrev _J:=aj (a9 (a7 nPw nPX)) (a9 (a7 nP1 nPR))
private abbrev _K:=aj (a9 nPh) (a9 (a7 nPB nPg))
private abbrev _L:=aj (a9 (a7 nPw hx)) (a9 (a7 nP1 nPr))
private abbrev fh:=aO 28
private abbrev nP4:=aV 28
private abbrev tQ:=ab (a9 hI)
private abbrev ja:=aV 29
private abbrev hJ:=aO 27
private abbrev gN:=aV 27
private abbrev i9:=aV 26
private abbrev hK:=aO 26
private abbrev _M:=a7 (a7 nPB (ai (-5470) 0)) (ai (-24308) 3)
private abbrev yj:=a7 nPB gN
private abbrev yk:=a7 nPB hJ
private abbrev _N:=aj (a9 gN) (a9 yk)
private abbrev _O:=ab (a9 (a7 nPE nPo))
private abbrev _P:=ab (a9 (a7 yg gN))
private abbrev _Q:=a7 (a7 hB nPJ) nPy
private abbrev _S:=a7 (a7 gb nPP) nPz
private abbrev _T:=a7 (a7 (a7 (a7 nPE (ai (3) 19)) pZ) (ai (-4) 27)) nP4
private abbrev _U:=ab (a9 (a7 (ai (8) 5) nPN))
private abbrev _V:=a7 (a7 (a7 (a7 nPc nPy) (ai (4) 26)) nP4) ja
private abbrev _W:=a7 (a7 (a7 (a7 nPi nPz) (ai (-4) 26)) fh) (aO 29)
private abbrev _X:=ab (a9 (a7 yc hK))
private abbrev _Y:=ab (a9 (a7 ye i9))
private abbrev _Z:=ab (a9 (a7 gW nPS))
private abbrev nPGl:=ab (a9 (a7 nPv nPO))
private abbrev nPGm:=ab (a9 (a7 nPP gN))
private abbrev tR:=a9 (a7 nPx nPN)
private abbrev ub:=a9 (a7 nP2 nPO)
private abbrev nPGn:=aj tR (aj ub (aj (a9 (a7 nPx nPz)) (a9 (a7 (a7 (a7 nPw nPo) nPy) nP4))))
private abbrev nPGo:=ab (a9 (a7 nPZ nPo))
private abbrev nPGp:=ab (a9 (a7 (a7 (a7 nPZ nPK) pP) i8))
private abbrev nPGq:=ab (a9 (a7 (a7 (a7 nPU nPS) pE) hI))
private abbrev nPGr:=a7 (a7 nP0 nPJ) nPH
private abbrev nPGs:=a7 (a7 nP6 nPP) nPG
private abbrev nPGt:=ab (a9 (a7 nPL i8))
private abbrev nPGu:=aj (a9 (a7 nPH nPz)) (aj mR (aj qg (aj xk (aj (a9 (a7 pW nPy)) (a9 i8)))))
private abbrev nPGv:=a7 (a7 qs nPG) nPy
private abbrev nPGw:=a7 (a7 na nPH) nPz
private abbrev nPGx:=a7 (a7 z4 l7) fh
private abbrev nPGy:=aj (a9 (a7 (a7 (a7 (a7 (a7 yf nPK) nPC) nPG) nPO) nP4)) (a9 (a7 (a7 (a7 nPK nPC) nPP) (ai (-2) 24)))
private abbrev nPGz:=a7 (a7 j8 nPC) nP4
private abbrev nPG0:=a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 _M (ai (-113888) 8)) (ai (4356) 13)) (ai (-1636) 14)) (ai (-8791) 15)) (ai (4265) 16)) (ai (6077) 18)) (ai (-67175) 19)) (ai (-31262) 20)) (ai (-3687) 21)) (ai (-1201) 22)) (ai (-6722) 23)) (ai (-16234) 24)) (ai (62481) 27)) (ai (23567) 28)) (ai (-2) 29))
private abbrev nPG1:=aj (a9 (a7 nPe i9)) (a9 (a7 nPt hK))
private abbrev nPG2:=aj (a9 (a7 nPx nP4)) (a9 (a7 nPv fh))
private abbrev nPG3:=aj (a9 (a7 nPj hx)) (a9 (a7 nPu nPr))
private abbrev ym:=a7 gD nPz
private abbrev nPG4:=aj (a9 (a7 nPe nPF)) (a9 (a7 nPt nPC))
private abbrev nPG5:=aj (a9 (a7 nPL (aV 0))) (a9 (a7 nPT g7))
private abbrev uc:=a7 (a7 nPB (ai (-8) 0)) (ai (-96) 2)
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x1
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x1
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 28000000
set_option maxRecDepth 18000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugQ
variable {i b v k r e w g a z u n D c h y ht tw M cr height mark pure out ch fer sy:ℤ}
private def uf:=a8 26 (a8 13 (a8 6 (a8 3 (a8 1 g9 (a8 2 gz X_)) (a8 4 nP5 (a8 5 xP t9))) (a8 9 (a8 7 (ab (a9 (a7 R_ nPA))) (a8 8 (ab (a9 (a7 Sz nPE))) gy)) (a8 11 (a8 10 (ab (a9 xR)) (ab (a9 Y_))) (a8 12 i5 hE)))) (a8 19 (a8 16 (a8 14 S_ (a8 15 (ab (a9 (a7 (ai (-8) 6) nPH))) (ab (a9 (a7 (ai (8) 6) nPG))))) (a8 17 (ab (a9 (a7 (a7 (a7 z9 jw) nPJ) nPG))) (a8 18 (ab (a9 (a7 (a7 (a7 zc jH) nPP) nPH))) xq))) (a8 22 (a8 20 (ab (a9 (a7 nPEH nPC))) (a8 21 (ab (a9 (a7 mN nPC))) Z_)) (a8 24 (a8 23 (ab (a9 (a7 uv nPC))) (ab (a9 (a7 Ne nPF)))) (a8 25 nP8 (ab (aj (a9 (a7 (a7 Nk nPK) g8)) (a9 (a7 (a7 l4 nPE) g8))))))))) (a8 39 (a8 32 (a8 29 (a8 27 iZ (a8 28 (ab pB) (ab (a9 _b)))) (a8 30 nPE0 (a8 31 (ab (aj px la)) (ab (aj px (aj (a9 (a7 (a7 nPB nPK) g8)) (a9 (a7 (a7 (a7 nPT l4) nPE) g8)))))))) (a8 35 (a8 33 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ti (ai (20) 8)) (ai (16) 9)) (ai (6) 10)) (ai (-41) 11)) (ai (-12) 12)) l2) (ai (19) 15)) qt) pP))) (a8 34 n5 nPq)) (a8 37 (a8 36 jz i_) (a8 38 jO (ab nPFb))))) (a8 45 (a8 42 (a8 40 ps (a8 41 jA jJ)) (a8 43 jG (a8 44 (ab nPC3) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 nPl vv) nPd) nPS) nPC) pS)) (a9 (a7 (a7 (a7 (a7 (a7 uw xa) nPQ) nPK) nPF) qo))))))) (a8 48 (a8 46 qi (a8 47 sP (ab N_))) (a8 50 (a8 49 (ab nPFe) sU) (a8 51 (ab OW) (ab (aj (a9 (a7 xo nPX)) (a9 (a7 (a7 nPT nPl) nPR)))))))))
private def bKH:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun _=>((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem yo (c:Int.Internal.Linear.Context) (h:present c uf):False:=
 sumFalse c uf
  (WD 33 (bKH 0x892992ff5f81fe074bc4200ce78ca06844a79926c00931c6056e2ff5f81fe074a44200ce7804128200fa9e64950024c71a1739fa05f468040a4201ef1a64e94f9becf8105808e3da78619c27c970018471a1239fa05f468040a4201eef0161e00c2b0606bce780b8e0061583035e53af0dfc49e27f018a40302e7981604842491cf224d0010548f0c1c9f57d5f3c78044a785007cbdb3201993a800390a382a73f40be8d008148403de4605800a80202c201cf2995fc45ebf00d1714848b8f8c4750a40337833000931c7058e5fe1ff47f81d091487f4fc5f3bc120942063ccf40024c71e1839fa05f468040a4201ee1b) (bKH 0x50a51a74a74313e6fc0b1160238f69e87c427c9f0018471a12bb0e07cdf8090d008fcc9b3605d1f26400619c704ce7e817d1a010290807bca758b33c7e3e99f15f1f1007c4a770d8651e03f02512714f000e44900c1cf4cf8af8f88024a3e053b86c329f1138a0003912382a7c435470020584035de641ea9f15f15f200f894de070d8653e02512714f000e448f0b9f3200af8280101c201cf886a8e0040b0806b8f3f8ef8f88029494ee231a9bc49c548006224684ef88f4cf8af8f88044a1e053b86c329f1138a0003912382a71e7f1df1f100928a9dc4635378938a9000c448d09dcfd02fa3402052100f79561f3e25264efe62e83048d7545a7c751486a44854a93e6d001063900c9c96518eff3fc8381235eafc9f8c514a2bd128a9693f36c0049ce403573eef93e80257579716758fa4e54800c338d08ddf3e8f96fa103ce2a6f571d990cbd0be4c0573e0010538e0adde4e7e4006ff37f9fe41c091af57e4fcc79c533e17cac8db001273900d1eb5c8880023f7ca7c4e2201e6eace899ba2fa27d21cd00020c71c17bdec07c8be73e2be4f0802f114f70ac2943c320cc29e001ca91e17ba009f8a80101c201cf019539a4a6907020a840201469140e398a438460240a8002024482ae3fcc077fc1c123bd7f2fc5f3bc6543fd1e64b70024c71c1739f77c9f4052aabcb8b3ac7d272a400619c6846e7ddf27d004aeaf2e2ceb1f49ca90018671a11b9fa05f468040a4201ef3ac4a64a7498721f8dfe068b898cf8d238b182992b709f4020c71e17ba9d183e07f37f8350831be2532634c3c8accadc27d00829c8062e7e817d1a010290807befa5723f53c078445f43c3796b3137b6f24a91c80711c805cf1aa4a89e1f947cbc1e2248803f388d022f3787c4c0574020a71e16bbe6e129108250018030a4502ce7e817d1a010290807b8a1443db9006790483139080309c683af519584aae0278e910902085b006138c069c9e6786a7cb008897ae5c0f94e50514ed394b0030ce442c7b12ad783fd7cf9022ab938a73e2a9e2fc506f09d00621c8054efd4f97cf902b31e6e4e266a1ebe094a74018871e1439fa05f468040a4201ee4f33c353e580444bd72e07ca72828a769ca580186722163d8644a1b809e362424087600807180cb8e2e0bd0110c41c30f98030a45834e4200e7822062020040b120aba07f80a80101c201ce59))
  h (by decide +kernel)
private def ug:=a8 18 (a8 9 (a8 4 (a8 2 (a8 1 gz l3) (a8 3 (ab (a9 (a7 nPn nPY))) gK)) (a8 6 (a8 5 j5 (ab (a9 (a7 (a7 jt nPU) nPM)))) (a8 7 (ab (a9 (a7 (a7 ju nPZ) nPV))) (a8 8 (ab (a9 (a7 nPY nPR))) (ab (a9 (a7 (a7 (a7 (a7 nPn (ai (3) 8)) gb) qu) nPE))))))) (a8 13 (a8 11 (a8 10 j3 (ab (a9 (a7 (ai (-8) 1) nPf)))) (a8 12 _c (ab (a9 (a7 (a7 (a7 (a7 nPX nPM) jE) nPE) nPF))))) (a8 15 (a8 14 (ab (a9 (a7 (a7 (a7 (a7 nPR nPV) i7) nPA) nPC))) xq) (a8 16 (ab (a9 (a7 (a7 g7 nP0) nPQ))) (a8 17 (ab (a9 (a7 xT nPd))) nP8))))) (a8 27 (a8 22 (a8 20 (a8 19 (ab (a9 LT)) (ab xb)) (a8 21 (ab sL) (ab (a9 (a7 nPZ nPS))))) (a8 24 (a8 23 xZ (ab (aj (a9 (a7 (a7 j8 nPM) nPA)) (a9 (a7 (a7 j8 nPY) nPM))))) (a8 25 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ti (ai (20) 5)) (ai (-3) 6)) (ai (6) 7)) (ai (-41) 8)) (ai (-12) 9)) jQ) (ai (19) 12)) pG) jH))) (a8 26 (ab (aj (a9 (a7 (ao 11) nPV)) (a9 (a7 t6 nPM)))) (ab nPF0))))) (a8 31 (a8 29 (a8 28 _d ps) (a8 30 i_ (ab tk))) (a8 33 (a8 32 (ab W_) nPq) (a8 34 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPj nPb) nPa) nPV) i7) nPK) nPA) nPC)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPu nPW) nPY) nPM) jE) nPS) nPE) nPF)))) (a8 35 (ab (aj (a9 (a7 jK nPk)) (a9 (a7 nP2 nPf)))) n8)))))
private theorem yp (c:Int.Internal.Linear.Context) (h:present c ug):False:=
 sumFalse c ug
  (WD 23 (WD 25 (WD 26 (WD 27 (WD 28 (jI 938639 0x8a2394684780136f17e798829a8a15196c92) (jI 934798 0x1c0e481e8423bd27930e1d03f88221ca88)) (WD 29 (WS 13 3 0x40e906c820) (WD 30 (jI 938895 0xa226830a2742fca42a041588814dac2dc25a) (WD 28 (WD 31 (jI 668557 0x705cbec0319540bd72425a7348) (WD 32 (WD 33 (jI 263051 0x309003f0844a99800) (WD 34 (jI 668556 0x207c047048ef1c782e50d69cc0) (WD 35 (jI 398723 0x780b0b) (jI 398470 0x3d818cb0c6)))) (jI 664461 0x3c2c0e605f6140b70121b288))) (WD 33 (jI 938895 0x3fac8acc6020e09c6c17e7e4be1648b564cd8) (WD 35 (jI 938895 0x1714f8b318080497e263f0e8b8620858d390) (jI 660364 0xbf0ac10a5e8f902e121b288))))))) (jI 132485 0x200cf043)) (jI 660109 0x4048a9edf1f4c160133c6d44)) (jI 664460 0x18c37842f47c430d1f248))
  h (by decide +kernel)
private def uh:=a8 14 (a8 7 (a8 3 (a8 1 i5 (a8 2 (ab (a9 (a7 nPW nPf))) gK)) (a8 5 (a8 4 l3 iZ) (a8 6 (ab (a9 (a7 nPf nPY))) (ab (a9 (a7 (a7 (a7 (a7 nPW (ai (3) 7)) i6) qu) nPE)))))) (a8 10 (a8 8 (ab uy) (a8 9 j3 nPFu)) (a8 12 (a8 11 (ab (a9 (a7 (a7 (a7 (a7 nPa nPM) jE) nPE) nPF))) (ab (a9 (a7 (a7 (a7 (a7 nPY nPV) i7) nPA) nPC)))) (a8 13 nP8 nPFv)))) (a8 21 (a8 17 (a8 15 (ab sL) (a8 16 (ab (a9 (a7 nPp nPS))) g9)) (a8 19 (a8 18 (ab (a9 nPd)) (ab (aj (a9 (a7 (a7 (a7 (a7 nPs jN) gb) nPM) nPA)) (a9 (a7 (a7 (a7 jN nPf) (ai (4) 9)) nPM))))) (a8 20 (ab (a9 (a7 (a7 (a7 yU nPU) nPf) nPM))) (ab (aj (a9 (a7 nPx nPU)) (aj (a9 (a7 nP2 nPZ)) (aj qj (aj (a9 x_) (aj (a9 (a7 nPj nPX)) (a9 (a7 j7 g7))))))))))) (a8 25 (a8 23 (a8 22 (ab (aj (a9 (a7 nPx nPU)) (aj (a9 (a7 nP2 nPZ)) (aj qj (aj (a9 x_) (a9 (a7 nPT g7))))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ti (ai (20) 4)) (ai (-3) 5)) (ai (6) 6)) (ai (-41) 7)) (ai (-12) 8)) jQ) (ai (19) 12)) pG) jH)))) (a8 24 n8 qp)) (a8 27 (a8 26 (ab OW) (ab xz)) (a8 28 jJ (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 nPL (ai (-3) 1)) (ai (3) 2)) nPW) l7) nPY) nPS)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 nPT (ai (3) 1)) (ai (-3) 2)) nPb) j8) nPa) nPK))))))))
private def bKI:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 5 1 1
private theorem yq (c:Int.Internal.Linear.Context) (h:present c uh):False:=
 sumFalse c uh
  (bKI 0x4955555585f522f7003ef8cd049f5822615c4a0061947049f9704405dda8700200c290e09f9f403b7250c285c61000401c5033fa514514502c6fe463f329dfc086e04190182447904d0020a71c157edc140a2ce4310422084880409c6033e7d00edc9430a17184001007140cfa5087a037c31657b2188bcb2400fa710006214784ff051020033c1440e00ce7cc77912010290807fc1440d00cf451451423e4437339c7c0c6201178bc100602b8f000829c7053fe3d01be18b2bc4a48622f2c9003e9c40018851e13fc1440800cf0510380339f31de448040a4201ff051034033c1540800cf055038033dd817d2569c42be195027c99f15c4a0062147045e8298004090605ff89648030a41819f055034033d14605f495a710af865409f267c57128018851c117d1450be847804e57e162718d1f08801845180ffd55555102787ef873c484ef4c70d1e0fc01ebe438a20072148059f055020033c1540e00ce7c887912010290807fc1540d00cf051020033c1440e00cf7605f495a710af865409f267c57128018851c117a0a60010241817fe451200c2906067c1440d00ce47)
  h (by decide +kernel)
private def uj:=a8 15 (a8 7 (a8 3 (a8 1 nP9 (a8 2 j5 _f)) (a8 5 (a8 4 gy nPEw) (a8 6 (ab (a9 _h)) l3))) (a8 11 (a8 9 (a8 8 nP5 O_) (a8 10 (ab (a9 (a7 (a7 (a7 yX l4) nPF) nPI))) (ab (a9 (a7 (a7 (a7 yZ yY) nPC) nPD))))) (a8 13 (a8 12 xq (ab (a9 (a7 (a7 g7 nP0) nPK)))) (a8 14 (ab (a9 (a7 nP0 nPK))) _i)))) (a8 23 (a8 19 (a8 17 (a8 16 (ab (a9 (a7 xl nPK))) (ab (a9 (a7 LI nPS)))) (a8 18 nP8 Q_)) (a8 21 (a8 20 (ab px) (ab (a9 (a7 nPf nPE)))) (a8 22 (ab (a9 (a7 (a7 (a7 nPn pu) nPQ) nPC))) (ab (a9 (a7 (a7 (a7 nPR jE) l2) nPF)))))) (a8 27 (a8 25 (a8 24 (ab (a9 (a7 (a7 (a7 (a7 (a7 nPe j8) zI) (ai (5) 9)) (ai (4) 11)) (ai (-5) 14)))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ti (ai (20) 6)) (ai (-3) 7)) (ai (6) 8)) (ai (-41) 9)) (ai (-12) 10)) (ai (-4) 11)) (ai (19) 13)) mW) qo)))) (a8 26 n8 t7)) (a8 29 (a8 28 (ab (aj (a9 (a7 gB nPd)) (a9 (a7 j7 nPQ)))) (ab (aj (a9 (a7 (a7 (a7 (a7 gD nPs) nPZ) hB) nPd)) (a9 (a7 (a7 (a7 (a7 hC nPl) nPU) gb) nPQ))))) (a8 30 (ab (aj (a9 (a7 (a7 nPB ju) nPW)) (a9 (a7 jt nPb)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 gD hx) sK) nPb) nPU) nPa) gb) nPQ) nPK) nPE) nPF)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hC nPr) mO) nPW) nPZ) nPY) hB) nPd) nPS) nPA) nPC))))))))
private theorem yt (c:Int.Internal.Linear.Context) (h:present c uj):False:=
 sumFalse c uj
  (WD 25 (WD 26 (WD 27 (jI 938640 0x10e6fa04ae08d4974fe9d6c08742b931214a00f) (WD 28 (jI 533388 0x3e2b6259d91420070e9d8) (WD 29 (jI 132227 0x740e) (WD 30 (jI 525195 0x1f41909181e39b254ca0) (jI 930703 0x2a00128f60c5544e02238006302080))))) (jI 1205134 0x8f8a3c040380e2c03a247bbc1718c715ec4e0)) (jI 930446 0x378891c08d1e0172f88a38234fc850c5))
  h (by decide +kernel)
theorem kLX
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (flat:g=8->z=0->u=0->2<=D/\(4<=n->6<=D)) :
 0<=12*k+4*r-16*e-4*w-6*g+41*i-20*b-19*v+4*(2*D)+3*(g-g%16)+2*z+19*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=r:=by clear * - rn;omega
  have f9:0<=i+k:=by clear * - ki;omega
  have f10:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f11:0<=a:=by clear * - an;omega
  have f12:0<=z:=by clear * - zn;omega
  have f13:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f14:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f15:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f16:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f17:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f18:0<=1+D:=by clear * - lo;omega
  have f19:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f20:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f21:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f22:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f23:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f24:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f25:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear * - sh;omega
  have f26:0<=g:=by clear * - g0;omega
  have f27:0<=(-g):=by clear * - g0;omega
  have f28:0<=i+r+(-w):=by clear * - wi;omega
  have f29:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f30:(0<=(-v)\/0<=(-w)):=by clear * - z3 ii vn iv;omega
  have f31:(0<=(-v)\/(0<=(-1)+k+(2)*w\/0<=(-2)+(2)*k+(-r)+(2)*w)):=by clear * - thr vn ii iv;first|omega|(by_contra! tmp;have a0:=thr (by omega);omega)
  have f32:0<=(-1)+(-8)*D+(-48)*(g/16)+(20)*b+(16)*e+(6)*g+(-41)*i+(-12)*k+(-4)*r+(19)*v+(4)*w+(-2)*z:=by clear * - bad g0;omega
  have f33:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f34:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f35:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f36:(0<=(-1)+(-(u/4))\/0<=(u/4)):=by clear * -;omega
  have f37:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f38:(0<=2+(-z)\/0<=(-3)+z):=by clear * -;omega
  have f39:(0<=(-(z/8))\/0<=(-1)+(z/8)):=by clear * -;omega
  have f40:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f41:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f42:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f43:(0<=(-2)+(-(u/2))\/0<=1+(u/2)):=by clear * -;omega
  have f44:(0<=((r-e)/2)+(-4)*(z/8)+(-i)+(-k)+u+(2)*v\/0<=(-1)+(-((r-e)/2))+(4)*(z/8)+i+k+(-u)+(-2)*v):=by clear * -;omega
  have f45:(0<=(-w)\/0<=(-1)+w):=by clear * -;omega
  have f46:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f47:(0<=3+(-r)\/0<=(-4)+r):=by clear * -;omega
  have f48:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have f49:(0<=(-u)\/0<=(-1)+u):=by clear * -;omega
  have f50:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have f51:(0<=1+(-((r-e)/2))+(-e)\/0<=(-2)+((r-e)/2)+e):=by clear * -;omega
  exact yo (a8 9 (a8 4 (a8 2 (a8 1 (ab D) (ab (g/8))) (a8 3 (ab (g/16)) (ab ((r-e)/2)))) (a8 6 (a8 5 (ab (u/4)) (ab (u/2))) (a8 7 (ab (z/8)) (a8 8 (ab a) (ab b))))) (a8 13 (a8 11 (a8 10 (ab e) (ab g)) (a8 12 (ab i) (ab k))) (a8 15 (a8 14 (ab r) (ab u)) (a8 16 (ab v) (a8 17 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩,⟨⟨f45,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f51⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=e:=by clear * - en;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=i+k:=by clear * - ki;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f14:0<=1+D:=by clear * - lo;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f18:0<=(-8)+g:=by clear * - ge gd;omega
  have f19:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f20:0<=(-z):=by clear * - zz;omega
  have f21:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0<=(-g)+r:=by clear * - far;omega
  have f23:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have f24:0<=(-1)+(-8)*D+(-48)*(g/16)+(20)*b+(-3)*e+(6)*g+(-41)*i+(-12)*k+(-4)*r+(19)*v+(4)*w+(-2)*z:=by clear * - bad ge;omega
  have f25:(0<=11+(-r)\/0<=(-12)+r):=by clear * -;omega
  have f26:(0<=5+(-((r-e)/2))\/0<=(-6)+((r-e)/2)):=by clear * -;omega
  have f27:(0<=(-1)+(-u)\/0<=u):=by clear * -;omega
  have f28:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f29:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f30:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have f31:(0<=7+(-w)\/0<=(-8)+w):=by clear * -;omega
  have f32:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f33:(0<=3+(u/2)+(-i)+(-r)+(-2)*u+v+w+z\/0<=(-4)+(-(u/2))+i+r+(2)*u+(-v)+(-w)+(-z)):=by clear * -;omega
  have f34:(0<=8+(-g)\/0<=(-9)+g):=by clear * -;omega
  have f35:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  exact yp (a8 7 (a8 3 (a8 1 (ab D) (a8 2 (ab (g/8)) (ab (g/16)))) (a8 5 (a8 4 (ab ((r-e)/2)) (ab (u/2))) (a8 6 (ab b) (ab e)))) (a8 11 (a8 9 (a8 8 (ab g) (ab i)) (a8 10 (ab k) (ab r))) (a8 13 (a8 12 (ab u) (ab v)) (a8 14 (ab w) (ab z))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=e:=by clear * - en;omega
  have f4:0<=r:=by clear * - rn;omega
  have f5:0<=i+k:=by clear * - ki;omega
  have f6:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f7:0<=a:=by clear * - an;omega
  have f8:0<=z:=by clear * - zn;omega
  have f9:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f10:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f11:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f12:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f13:0<=(-8)+g:=by clear * - ge gd;omega
  have f14:0<=(-z):=by clear * - zz;omega
  have f15:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f16:0<=u:=by clear * - near;omega
  have f17:0<=(-u):=by clear * - near;omega
  have f18:(0<=(-a)+(-2)*g+(2)*n+r+w\/0<=(-2)*g+i+(4)*n+r):=by clear * - near;omega
  have f19:0<=(2)*D+(-g)+i+r:=by clear * - near;omega
  have f20:(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-1)+z\/(0<=(-1)+(-z)\/(0<=3+(-n)\/0<=(-6)+D))))):=by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f21:(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-1)+z\/(0<=(-1)+(-z)\/0<=(-2)+D)))):=by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f22:0<=(-1)+(-8)*D+(-48)*(g/16)+(20)*b+(-3)*e+(6)*g+(-41)*i+(-12)*k+(-4)*r+(19)*v+(4)*w+(-2)*z:=by clear * - bad ge;omega
  have f23:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f24:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f25:(0<=2+(-w)\/0<=(-3)+w):=by clear * -;omega
  have f26:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f27:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f28:(0<=1+(-3)*(g/8)+(3)*(g/16)+(-b)+(2)*i+k+(-v)\/0<=(-2)+(3)*(g/8)+(-3)*(g/16)+b+(-2)*i+(-k)+v):=by clear * -;omega
  exact yq (a8 7 (a8 3 (a8 1 (ab D) (a8 2 (ab (g/8)) (ab (g/16)))) (a8 5 (a8 4 (ab a) (ab b)) (a8 6 (ab e) (ab g)))) (a8 11 (a8 9 (a8 8 (ab i) (ab k)) (a8 10 (ab n) (ab r))) (a8 13 (a8 12 (ab u) (ab v)) (a8 14 (ab w) (ab z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f6:0<=a:=by clear * - an;omega
  have f7:0<=z:=by clear * - zn;omega
  have f8:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f9:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f10:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f11:0<=1+D:=by clear * - lo;omega
  have f12:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f13:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f14:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f15:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f16:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f17:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f18:0<=(-8)+g:=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f22:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f23:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f24:0<=(-1)+(-8)*D+(-48)*(g/16)+(20)*b+(-3)*e+(6)*g+(-41)*i+(-12)*k+(-4)*r+(19)*v+(4)*w+(-2)*z:=by clear * - bad ge;omega
  have f25:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f26:(0<=2+(-(u/2))\/0<=(-3)+(u/2)):=by clear * -;omega
  have f27:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have f28:(0<=6+(-(u/4))+b+(-2)*i+(-r)\/0<=(-7)+(u/4)+(-b)+(2)*i+r):=by clear * -;omega
  have f29:(0<=(-1)+(2)*(u/4)+(-(u/2))\/0<=(-2)*(u/4)+(u/2)):=by clear * -;omega
  have f30:(0<=6+(-(g/8))+(2)*(g/16)+(u/2)+(-b)+(-g)+(2)*i+r+u+(-v)+(-w)\/0<=(-7)+(g/8)+(-2)*(g/16)+(-(u/2))+b+g+(-2)*i+(-r)+(-u)+v+w):=by clear * -;omega
  exact yt (a8 8 (a8 4 (a8 2 (a8 1 (ab D) (ab (g/8))) (a8 3 (ab (g/16)) (ab (u/4)))) (a8 6 (a8 5 (ab (u/2)) (ab a)) (a8 7 (ab b) (ab e)))) (a8 12 (a8 10 (a8 9 (ab g) (ab i)) (a8 11 (ab k) (ab r))) (a8 14 (a8 13 (ab u) (ab v)) (a8 15 (ab w) (ab z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨⟨f15,f16⟩,⟨f17,f18⟩⟩,⟨⟨f19,f20⟩,⟨f21,f22⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f25,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,f30⟩⟩⟩⟩⟩
private def nb:=a8 14 (a8 7 (a8 3 (a8 1 nP9 (a8 2 _f gy)) (a8 5 (a8 4 (ab z6) (ab (a9 (a7 nPDk nPQ)))) (a8 6 (ab (a9 (a7 nPDl nPd))) g9))) (a8 10 (a8 8 nPEx (a8 9 (ab (a9 _h)) l3)) (a8 12 (a8 11 nP5 (ab (a9 (a7 (a7 (a7 yX (ai (4) 12)) nPF) nPI)))) (a8 13 (ab (a9 (a7 (a7 (a7 yZ qu) nPC) nPD))) (ab (a9 (a7 (a7 nPr nP0) nPK))))))) (a8 21 (a8 17 (a8 15 _i (a8 16 _j (ab (a9 (a7 (a7 (ao 15) (ai (16) 2)) nPa))))) (a8 19 (a8 18 gz (ab (a9 nPa))) (a8 20 (ab (a9 (a7 (a7 nPR nPQ) nPF))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 tq (ai (-64) 2)) (ai (10) 6)) (ai (4) 7)) nPY) (ai (-30) 9)) (ai (-14) 10)) (ai (-4) 11)) (ai (23) 13)) (ai (10) 14)) qo)))))) (a8 24 (a8 22 jO (a8 23 jA i_)) (a8 26 (a8 25 nPq mP) (a8 27 l5 jJ))))
private theorem qT (c:Int.Internal.Linear.Context) (h:present c nb):False:=
 sumFalse c nb
  (WD 21 (jI 529795 0xf8c010) (WD 22 (jI 132484 0xbc0043) (WD 23 (jI 795280 0x3f7f81101399c0b002c1600fc0308) (WD 24 (jI 132227 0x60a9) (WD 25 (jI 795534 0xc103e7f8005810784c5cc00c10) (WD 26 (jI 795275 0x2cc2479fc0800fa49803f286) (WD 27 (jI 799630 0x3e283025fc010cc28d46001870) (jI 795533 0x79c12fe0016054c5cc00c10))))))))
  h (by decide +kernel)
private def nh:=a8 19 (a8 9 (a8 4 (a8 2 (a8 1 iZ i5) (a8 3 xZ j3)) (a8 6 (a8 5 (ab sV) (ab (a9 (a7 (a7 nP0 nPa) nPK)))) (a8 7 (ab (a9 (a7 (a7 nP6 nPY) nPS))) (a8 8 (ab (a9 (a7 (a7 _k sO) nPI))) j5)))) (a8 14 (a8 11 (a8 10 jC nPFX) (a8 12 K_ (a8 13 (ab (a9 (a7 (a7 (a7 zx pG) nPI) nPJ))) (ab (a9 (a7 (a7 (a7 P_ l2) nPD) nPP)))))) (a8 16 (a8 15 sI sX) (a8 17 pY (a8 18 LE sW))))) (a8 29 (a8 24 (a8 21 (a8 20 (ab la) (ab (a9 (a7 nPY nPF)))) (a8 22 (ab (a9 (a7 nPX nPK))) (a8 23 (ab (aj (a9 (a7 (a7 nPM nPK) nPI)) (a9 (a7 (a7 (a7 nPZ gb) nPS) nPI)))) (ab (a9 (a7 (a7 nPM l4) nPI)))))) (a8 26 (a8 25 (ab (a9 (a7 (a7 n7 nPY) nPE))) (ab (a9 (a7 (a7 (a7 nPL (ai (4) 5)) nPa) nPA)))) (a8 27 (ab (aj (a9 (a7 nPx nPX)) (aj (a9 (a7 nP2 nPR)) (aj (a9 (a7 nPx nPS)) (a9 (a7 (a7 (a7 nPw nPM) nPK) nPI)))))) (a8 28 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 tq (ai (-64) 3)) (ai (10) 7)) i6) nPR) (ai (-30) 10)) xs) qu) (ai (23) 14)) (ai (10) 15)) j9))) qw)))) (a8 34 (a8 31 (a8 30 nPq jz) (a8 32 m_ (a8 33 jB (ab (aj (a9 (a7 (a7 (a7 (a7 nPt (aV 0)) nPX) nPV) nPD)) (a9 (a7 (a7 (a7 (a7 nPe g7) nPR) nPM) nPI))))))) (a8 36 (a8 35 ql (ab nPD7)) (a8 37 (ab nPFs) (a8 38 pA l5)))))
private theorem qU (c:Int.Internal.Linear.Context) (h:present c nh):False:=
 sumFalse c nh
  (WD 28 (jI 132229 0x161a824) (WD 29 (jI 132227 0x74c8) (WD 30 (WD 22 (jI 668559 0x7e0881e5468de7f2c0883a781890) (WD 26 (jI 398467 0x1fdca) (WD 26 (WD 31 (jI 398467 0xf438b) (WD 32 (WS 13 3 0x410107c820) (jI 664463 0x3f81a0008f8032451352048870))) (WD 26 (jI 132229 0x112b823) (WD 33 (jI 132229 0x16199c0) (jI 930703 0x4afd001305f0ac30e27e585146cc7452)))))) (WD 34 (jI 664207 0x3c0268c0011defee501c9ea51138) (WD 35 (jI 938897 0x1a07371e0e0ce06514085f9ff2f0488cec39280a18) (WD 36 (WD 37 (WD 38 (jI 263046 0x114006f8f21) (jI 664465 0x1616fc218047e83f38a18e27940f08b)) (jI 664465 0x36fc218047dbcfe71401c4f281e1105a)) (jI 799632 0x55fe08823f5797e58b003469230018f0)))))))
  h (by decide +kernel)
private def nj:=a8 12 (a8 6 (a8 3 (a8 1 iZ (a8 2 xZ nP5)) (a8 4 (ab sV) (a8 5 (ab (a9 (a7 (a7 mN nPa) nPA))) (ab (a9 (a7 (a7 sJ nPY) nPE)))))) (a8 9 (a8 7 gy (a8 8 (ab (a9 (a7 (a7 _k jF) nPJ))) j5)) (a8 10 hE (a8 11 K_ (ab (a9 (a7 (a7 (a7 (a7 nPd nPA) mW) nPJ) nPG))))))) (a8 18 (a8 15 (a8 13 sX (a8 14 (ab (a9 (a7 z8 nPS))) nPFY)) (a8 16 LE (a8 17 sW (ab sL)))) (a8 21 (a8 19 (ab (aj (a9 (a7 (a7 (a7 (a7 nPU hB) (ai (4) 12)) nPA) nPP)) (a9 (a7 (a7 (a7 hB nPM) (ai (8) 12)) nPA)))) (a8 20 (ab (a9 (a7 nPr jt))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 tq (ai (-64) 4)) (ai (10) 7)) i6) nPR) (ai (-30) 10)) xs) l2) (ai (23) 15)) (ai (10) 16)) pP))))) (a8 23 (a8 22 nPq jz) (a8 24 n8 jB))))
private theorem qV (c:Int.Internal.Linear.Context) (h:present c nj):False:=
 sumFalse c nj
  (WD 18 (jI 934546 0x42c103f2fc217e5820e74283101283d1048) (WD 21 (jI 132227 0x6068) (WD 22 (jI 132484 0xbc0043) (WD 23 (WD 24 (jI 664209 0x17c8061079f90fc7d4e4f007a11108) (WS 13 3 0x40c105c826)) (jI 664207 0x318408f2f7f900c9f251118)))))
  h (by decide +kernel)
private def nk:=a8 23 (a8 11 (a8 5 (a8 2 (a8 1 g9 gz) (a8 3 X_ (a8 4 nP5 xP))) (a8 8 (a8 6 t9 (a8 7 (ab (a9 _o)) (ab (a9 _p)))) (a8 9 (ab (a9 Y_)) (a8 10 i5 hE)))) (a8 17 (a8 14 (a8 12 _q (a8 13 (ab (a9 _r)) (ab (a9 _t)))) (a8 15 (ab (a9 (a7 tu nPC))) (a8 16 (ab (a9 (a7 ta nPF))) ut))) (a8 20 (a8 18 pY (a8 19 xt sW)) (a8 21 (ab jx) (a8 22 (ab (a9 (a7 nPR nPI))) (ab (a9 (a7 (a7 Nk nPA) nPP)))))))) (a8 34 (a8 28 (a8 25 (a8 24 (ab (a9 (a7 (a7 (a7 nPf l1) nPE) nPJ))) (ab (a9 (a7 (a7 (a7 nPQ mU) jF) nPJ)))) (a8 26 (ab (a9 (a7 (a7 (a7 U_ (ai (5) 11)) pG) (ai (-5) 16)))) (a8 27 (ab (a9 (a7 (a7 n7 nPR) nPF))) (ab (a9 (a7 (a7 (a7 nPL (ai (4) 5)) nPX) nPC)))))) (a8 31 (a8 29 _u (a8 30 (ab (aj (a9 xu) (aj xv (aj xA (a9 (a7 (a7 (a7 nPw nPQ) nPA) nPJ)))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 tq (ai (-64) 3)) (ai (10) 8)) gb) nPM) (ai (-30) 11)) (ai (-14) 12)) l2) (ai (23) 15)) (ai (10) 16)) pP))))) (a8 32 jz (a8 33 jB nPq)))) (a8 40 (a8 37 (a8 35 (ab _v) (a8 36 pA l9)) (a8 38 n5 (a8 39 (ab (aj (a9 (a7 gB nPE)) (a9 (a7 j7 nPA)))) (ab nPFm)))) (a8 43 (a8 41 (ab _w) (a8 42 qw (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPT (aV 0)) nPr) (ai (-6) 2)) (ai (16) 3)) pu) nPX) nPV) (ai (7) 11)) (ai (3) 12)) mU) jw) qx) j9)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPL g7) hx) (ai (6) 2)) (ai (-16) 3)) i6) nPR) nPM) (ai (-7) 11)) (ai (-3) 12)) pD) jH) (ai (6) 15)) g8)))))) (a8 44 (ab y2) (a8 45 sU jG)))))
private def bKJ:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem qX (c:Int.Internal.Linear.Context) (h:present c nk):False:=
 sumFalse c nk
  (bKJ 0x1f42a522b9a8fe08fc89082fc105858985848969a0a12d05280390e4c317c0d428eff0df814f73094505c1713459020301183c1e4a0001263920d5f2ab1616a4133e06667433f8bfc0c1e0f1602c28361301a619400829c986cf8d62d29657191fc11f911979bf04161626101225a68284b580721c9864f2188ac021cc408b21004038b061ede0235329001f553f184fd13827748bd29d24d239f00208522193cdb828485f2192ef2c196023871404340030ce44277906d23bf04337b294fc1827e6613168dc0a0538690717800829c906af26027ff39a3aa448200105908308100a338e091e8212081024051e04f92560156f0416164c0a000529455440d000721c8054f851233890286e1f86fe0223ec0df2800004ae4a7c040e070d8853c14c96b4028a7241dbe514e1400f87e37f0286fa80001214cba53e041c1c6c853011b500a2949072f9938df3b029c3f214400002214c5c94f8081c0e1b10a6023b480514e44367d0a4e9d3aa880578f8001f247a3f1402e4be6850e28aa0a471200206722183cec00048448919d048010122c1878d9dc21801024281cf3e45bd4b008148403df075048035f81688100ff9c0239604b4f13f0018311108055341324e0038ce4c3579042bf89f5009c8321108fdc1600fc8580719c684ef8011830437b3004048804df071048035ea11008a3e1bf005ba4c2a7505a59e8603069b001f1ba1280518a48367a9808efc008df2206b0b1268f88c060d118c57c0919800829c9066f4109040812028e33)
  h (by decide +kernel)
theorem kLR
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (tw4:(e-u)%4<=1)
 (ni:0<g->i<=e)
 (limit:g=8->8<=r->w<=r+4+i) :
 0<=14*k+4*r-4*e-10*w-g+30*i-10*b-23*v+a-(a%2)+(4*D)+4*(g-g%16)+2*z+2*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=r:=by clear * - rn;omega
  have f7:0<=i+k:=by clear * - ki;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f12:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f13:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f14:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f15:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f16:0<=15+(16)*(g/16)+(-g):=by clear * -;omega
  have f17:0<=g:=by clear * - g0;omega
  have f18:0<=(-g):=by clear * - g0;omega
  have f19:0<=i+r+(-w):=by clear * - wi;omega
  have f20:0<=(-1)+(-2)*(a/2)+(-4)*D+(-64)*(g/16)+(10)*b+(4)*e+g+(-30)*i+(-14)*k+(-4)*r+(23)*v+(10)*w+(-2)*z:=by clear * - bad g0;omega
  have f21:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f22:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f23:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f24:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f25:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f26:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f27:(0<=(-u)\/0<=(-1)+u):=by clear * -;omega
  exact qT (a8 8 (a8 4 (a8 2 (a8 1 (ab (a/2)) (ab D)) (a8 3 (ab (g/16)) (ab ((r-e)/2)))) (a8 6 (a8 5 (ab (u/2)) (ab a)) (a8 7 (ab b) (ab e)))) (a8 12 (a8 10 (a8 9 (ab g) (ab i)) (a8 11 (ab k) (ab r))) (a8 14 (a8 13 (ab u) (ab v)) (a8 15 (ab w) (ab z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f14:0<=1+D:=by clear * - lo;omega
  have f15:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f16:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f17:0<=(-8)+g:=by clear * - ge gd;omega
  have f18:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=(-g)+r:=by clear * - far;omega
  have f22:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have f23:0<=i+(2)*r+(-w):=by clear * - far;omega
  have f24:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f25:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - tw4;omega
  have f26:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f27:0<=(-1)+(-2)*(a/2)+(-4)*D+(-64)*(g/16)+(10)*b+(2)*e+g+(-30)*i+(-14)*k+(-4)*r+(23)*v+(10)*w+(-2)*z:=by clear * - bad ge;omega
  have f28:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f29:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f30:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f31:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f32:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f33:(0<=(-3)+(-(a/2))+(-g)+(-i)+w\/0<=2+(a/2)+g+i+(-w)):=by clear * -;omega
  have f34:(0<=(-u)\/0<=(-1)+u):=by clear * -;omega
  have f35:(0<=8+(-w)\/0<=(-9)+w):=by clear * -;omega
  have f36:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f37:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f38:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  exact qU (a8 8 (a8 4 (a8 2 (a8 1 (ab (a/2)) (ab D)) (a8 3 (ab (g/8)) (ab (g/16)))) (a8 6 (a8 5 (ab ((r-e)/2)) (ab ((e-u)/4))) (a8 7 (ab a) (ab b)))) (a8 12 (a8 10 (a8 9 (ab e) (ab g)) (a8 11 (ab i) (ab k))) (a8 14 (a8 13 (ab r) (ab u)) (a8 15 (ab v) (a8 16 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f34,f35⟩,⟨f36,⟨f37,f38⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=r:=by clear * - rn;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f11:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f12:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f13:0<=1+(2)*(n/2)+(-n):=by clear * -;omega
  have f14:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f15:0<=(-8)+g:=by clear * - ge gd;omega
  have f16:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f17:0<=(-u):=by clear * - near;omega
  have f18:(0<=(-a)+(-2)*g+(4)*n+r+w\/0<=(-2)*g+i+(8)*n+r):=by clear * - near;omega
  have f19:0<=D+(-2)*(n/2):=by clear * - near;omega
  have f20:0<=(-1)+(-2)*(a/2)+(-4)*D+(-64)*(g/16)+(10)*b+(2)*e+g+(-30)*i+(-14)*k+(-4)*r+(23)*v+(10)*w+(-2)*z:=by clear * - bad ge;omega
  have f21:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f22:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f23:(0<=1+(-D)\/0<=(-2)+D):=by clear * -;omega
  have f24:(0<=(-(n/2))\/0<=(-1)+(n/2)):=by clear * -;omega
  exact qV (a8 9 (a8 4 (a8 2 (a8 1 (ab (a/2)) (ab D)) (a8 3 (ab (g/8)) (ab (n/2)))) (a8 6 (a8 5 (ab (g/16)) (ab ((r-e)/2))) (a8 7 (ab a) (a8 8 (ab b) (ab e))))) (a8 13 (a8 11 (a8 10 (ab g) (ab i)) (a8 12 (ab k) (ab n))) (a8 15 (a8 14 (ab r) (ab u)) (a8 16 (ab v) (a8 17 (ab w) (ab z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f14:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f15:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f16:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f17:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f18:0<=(-8)+g:=by clear * - ge gd;omega
  have f19:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f20:0<=(-z):=by clear * - zz;omega
  have f21:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f23:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f24:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f25:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f26:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f27:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - tw4;omega
  have f28:(0<=(-g)\/0<=e+(-i)):=by clear * - ni;first|omega|(by_contra! tmp;have a0:=ni (by omega);omega)
  have f29:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f30:0<=(-1)+(-2)*(a/2)+(-4)*D+(-64)*(g/16)+(10)*b+(2)*e+g+(-30)*i+(-14)*k+(-4)*r+(23)*v+(10)*w+(-2)*z:=by clear * - bad ge;omega
  have f31:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f32:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f33:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f34:(0<=10+(-w)\/0<=(-11)+w):=by clear * -;omega
  have f35:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have f36:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f37:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f38:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have f39:(0<=3+(-u)\/0<=(-4)+u):=by clear * -;omega
  have f40:(0<=6+(-k)\/0<=(-7)+k):=by clear * -;omega
  have f41:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f42:(0<=(-2)+(-(a/2))+D+(-6)*(g/8)+(16)*(g/16)+(-2)*b+(-e)+(-g)+(7)*i+(3)*k+(2)*r+(2)*u+(-6)*v+(-2)*w\/0<=1+(a/2)+(-D)+(6)*(g/8)+(-16)*(g/16)+(2)*b+e+g+(-7)*i+(-3)*k+(-2)*r+(-2)*u+(6)*v+(2)*w):=by clear * -;omega
  have f43:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f44:(0<=(-u)\/0<=(-1)+u):=by clear * -;omega
  have f45:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  exact qX (a8 9 (a8 4 (a8 2 (a8 1 (ab (a/2)) (ab D)) (a8 3 (ab (g/8)) (ab (g/16)))) (a8 6 (a8 5 (ab ((r-e)/2)) (ab ((e-u)/4))) (a8 7 (ab (u/2)) (a8 8 (ab a) (ab b))))) (a8 13 (a8 11 (a8 10 (ab e) (ab g)) (a8 12 (ab i) (ab k))) (a8 15 (a8 14 (ab r) (ab u)) (a8 16 (ab v) (a8 17 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩,⟨⟨f28,⟨f29,f30⟩⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩,⟨⟨⟨f34,⟨f35,f36⟩⟩,⟨f37,⟨f38,f39⟩⟩⟩,⟨⟨f40,⟨f41,f42⟩⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩⟩⟩
private def qC:=a8 27 (a8 13 (a8 6 (a8 3 (a8 1 gy (a8 2 nP9 hE)) (a8 4 nPEt (a8 5 g9 (ab (a9 sS))))) (a8 9 (a8 7 (ab (a9 (a7 (a7 nP0 nPd) nPD))) (a8 8 (ab (a9 (a7 (a7 nP6 nPQ) nPI))) nP5)) (a8 11 (a8 10 nPDX (ab (a9 (a7 (a7 zO pg) nPN)))) (a8 12 gz j6)))) (a8 20 (a8 16 (a8 14 nPE5 (a8 15 (ab (a9 (a7 (ai (-8) 7) nPo))) (ab (a9 (a7 (ai (8) 7) nPm))))) (a8 18 (a8 17 (ab (a9 (a7 (a7 (a7 yR qt) nPN) nPm))) (ab (a9 (a7 (a7 (a7 yS li) nPO) nPo)))) (a8 19 sI (ab (a9 (a7 tu nPP)))))) (a8 23 (a8 21 (ab (a9 (a7 jN nPP))) (a8 22 (ab (a9 (a7 ta nPJ))) zW)) (a8 25 (a8 24 (ab (a9 (a7 n7 nPP))) (ab (a9 (a7 xi nPJ)))) (a8 26 pY (ab (aj (a9 (a7 (a7 (a7 nPa yY) nPC) n6)) (a9 (a7 (a7 jw nPI) n6))))))))) (a8 41 (a8 34 (a8 30 (a8 28 (ab (aj (a9 (a7 (a7 mU nPD) pW)) (a9 (a7 (a7 (a7 zx nPA) nPD) nPN)))) (a8 29 gK (ab sQ))) (a8 32 (a8 31 nPEv (ab yV)) (a8 33 (ab (aj mR (aj (a9 (a7 nPB nPA)) (a9 (a7 nPT nPY))))) iZ))) (a8 37 (a8 35 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 y3 jQ) (ai (21) 11)) (ai (4) 12)) (ai (-26) 13)) (ai (-15) 14)) qx) (ai (26) 17)) (ai (7) 18)) nPm))) (a8 36 jG jz)) (a8 39 (a8 38 nPq jA) (a8 40 mP qe)))) (a8 48 (a8 44 (a8 42 pA (a8 43 n9 sU)) (a8 46 (a8 45 ql (ab (aj (a9 (a7 (a7 (a7 sT nPf) nPd) nPC)) (a9 (a7 (a7 (a7 nPZ nPk) nPQ) nPF))))) (a8 47 (ab I_) (ab (aj (a9 (a7 sT nPf)) (a9 (a7 nPZ nPk))))))) (a8 51 (a8 49 (ab (aj (a9 (a7 nPB nPN)) (a9 nPO))) (a8 50 _x (ab ya))) (a8 53 (a8 52 (ab (aj (a9 (a7 nPT nPJ)) (a9 (a7 nPL nPP)))) (ab (aj (a9 x_) (a9 nPC)))) (a8 54 i_ t8)))))
private def yN:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem ul (c:Int.Internal.Linear.Context) (h:present c qC):False:=
 sumFalse c qC
  (WD 35 (yN 0x912a64e7e7f19a611d01c04324c8c1500d993800c328e099e834a57b3e8794707e112900644a3009ece4648bc18ac806600388e4431724fab917e051f80202ccb249127578c8339aa00fc90540b001263910ddefc6784707e112900644a3009ece4648bc18ac806600388e44317a4fbd7e11a401896700aefb0cd032068c00288e3c257a85c1ebf08ba00cf00aefb0cd0116d034600144720143d6e840f5f846b006398346015df630d2800a238f099e040f61c9face000c3c382496678c0fcc19eba300c43900a9ee5e1de8803c55c0fc1095800c180cc0ac34bb88e88db8700e24910c9cf03b0037bc090230080184e2c197c4e2fc086900060543316a7cc11d0a800a348e099ec2a5c5f810d2000c18198b53e608e8540051a4704cf69c78df01fd9044020158040180e301c71f3d0701be247c8c872dc008138b071efc6784707e112900644a3009ece4648bc18ac806600388e4431747b00950040584039cfc84fb3402052100f7794b002048302dda24f8f80202cc52482f024e423bc642142700815007e482a05800a31c9072f2a61fe0e17f829c0c1e8515097f47f373d8283214007f902000929c886ae7e427d9a010290807bbca58010241816e2b) (WD 40 (yN 0x908f6012a0080b08073caa437b85f9003b98f82fa3e42c868900959492b2033001c2724183cc9cd1780bf02849f2101665924249c03f90e71553e2241502c00518e403571fc1fe0e17f9183d0a2a12fc03fb9ec14190a194ef204001253910d5da0bf02849f2101665924249ede321ce2aa7c4482a05800a31c8064f6b258cda04a01facd3f042fc8066d0be8f9a78421492b204038ce402e750e2011fe80478483128d01006138c079efd9dfc2406780577c96cd204ae9359040288e3c277671e3027d9044022032601006038d075df7f78413de38010618400802852341d7b941e7e47f0613f220e6e84f4e43f367a38833781800208724183d6c161670530fc10bf2019b42fa3e69e629266c038ce3c287c5f091a94fe0617f210399d0bf7e2b368d10a6e82020a7201738ce8414da9a7f061ae441cdd0d514a3f367a017d9c00721c8062e55013fe010bf2001a259a0dd5e25330516839267001ca720183afe6ab1fe0e2d70307a14548bf47f371b88c1419008f90c800829c906ee7e427d9a010290807bbca58010241816e23) (WD 26 (yN 0x353699525529c5c1e5f1f8480cf00ee19a022c3a9034600144720143decfa1e51c1f89001d9692500fd9c8c917848959019800e13910c5f1148f7ece53f0490809a2229263ca7d3a31124152345d400000831c906ef58566fb4a793f048033600fe793ea8e308a5805a0030ce442e7c8378971fc1200cd804f60b80dcf036a870200146722153baf812f123e46410c620100409c6838f0204ed82ad2c5c0ae17e640b1da4c204109599282b9480ac2c001c892219ba0d8840416015e5f8cf08e0fd801c08b492c13391922f0912b2033001c2724183c62f8fe7f8321070f24a6801fbf2e2a94700acb8d080621c9062ea66f9defc05000c550c023571e5c5a011d16533801ca52017bbca58010241816efaa5c11400816100d7bd286fc443c9f8480c4cc9992bcae07c8e91b00fc6c00388e402f7794b002048302dc7e1c06f891f232086310080204e341d73f213ecd008148403de552bd59f54810260ff8e63e5fec60f0193c548327f2f15a54f80da5e350f800729c986ae7e427d9a010290807bbfb2b0463ccc841c28d18d09fd3f2e2a26d008259d80721c9062e3be298731200302b427e8ae3c7874458a519a67001c872217bd4b82280102c201af3235fe6ac4f97f06220e1ce3c255df8f0d4110828ec0030d2443173f213ecd008148403dec68988c0ad1fca8cbc4fe0621038dc3473f170aa200822ce601c892219b9f909f668040a4201ef049fb1c6794340504401029160cb92f9282b9ce4088186e008030a46038f92612e3c0e1bf051102c769302b8008465664a0ae5202b0b0007224906ae7e427d9a010290807bbaf812f123e46410c620100409c6838f026409cfaa6b1f07f0fe3fd8c1e0327891063f2388d327a0717907800729c9868f52e08a0040b0806be8b0983b7968fc3f9907010671e1c429258092a018691e153dc262f2df1de1e1f3000c0019118d1002ee9c2d009f4500e53910c9c6b47ae1e0fd801870334bce980990005760d46600310e442f7205af0f439c811030943401006148d079e7bdf0ef05703f3001800461a2009dc783a890504cc8ec00391248357d1384c0ef0fc1fc1888382ccb873896012459cc038d2382a74f7be1de0ae07e02200180ec8c347771e0ea2414133300e44910cdc4157c3e838cf28680a08802052301c73f213ecd008148403de63ea8a66f9defc05000c550c023571e5c5a011d16533801ca52017bd4b82280102c201aea77be1de3f0044000c150642342b83c2e0b5142e4001ca92018b9f909f668040a4201eef296004090605ba0b380a80101c201ce5f) (yN 0x1a9b4cbd29f54810364e156962e0570bf32058ed26102084acc9415ca405616000e44910cded7f83c2383f600765a49403f6723245e12256406600384e4431741b108082c02bd7e233e3fc19083879253400fdf97154a380565c6840310e4831717e4f3e3fc190838513804f7e5c5528d38565c681a800c43920c9ea5c11400816100d7810362d7f83c9fb0312b25a4972381f23245e08981800711c885ae8362101058057dfe0f27e12030c0ac96925c8e07c8c9178226080711c885ae37f389f812003000332624a72b8f1e1d00ee8001c871e16bbca58010241816e27fcb897ec202ccb248c2061cde520ce4102a9f1120a8160024c7241bb9f909f668040a4201ef2af4c80fa054d93876fa359f87c3fd8c1e6f12003ff89c46993d038bc83c00394e483474dbe84e2e05703f30018cc347771e0ea241413323b000e44910c9d06c42020b00afa970450020584035c6fe713f024006076244c6995c78f0e804f29266c0390e402f7b950df84e5c4fc09001899931a6571e3c3a011e4290c00390e44307b1a27260ede5a3f0fe0c441c39c7873896024a8061a47050e275df231b815c0fc04400309989868eee3c1d44828a01c8922193902a7d9ce4088184a1a008030a46038f0c372608a0040b0c0838a6bbe1529c3f0044000c3908d0ae0f0b82d450b900072a48062efaa1df14d9f8480c0ad6011d5c0f91d23a852946699c00711c8060f52e08a0040b0806b8a6bdf1f0044000c150642342b83c2e0b8402d0b900072a48062e7e427d9a010290807b93fe5c852080b314920bcd87379483380a4aa7c4482a05800931c906cef296004090605ba0b380a80101c201ce3d))))
  h (by decide +kernel)
private def qE:=a8 21 (a8 10 (a8 5 (a8 2 (a8 1 g9 i5) (a8 3 nP5 (a8 4 xP t9))) (a8 7 (a8 6 (ab (a9 _o)) (ab (a9 _p))) (a8 8 (ab (a9 xR)) (a8 9 (ab (a9 (a7 (a7 J_ jF) nPJ))) j5)))) (a8 15 (a8 12 (a8 11 hE (ab (a9 (a7 (ai (-8) 2) nPM)))) (a8 13 _q (a8 14 (ab (a9 _r)) (ab (a9 _t))))) (a8 18 (a8 16 sI (a8 17 (ab (a9 (a7 (a7 nPr mN) nPC))) Z_)) (a8 19 sX (a8 20 pY xt))))) (a8 31 (a8 26 (a8 23 (a8 22 sW (ab jx)) (a8 24 (ab (a9 (a7 nPV nPA))) (a8 25 (ab (aj (a9 (a7 (a7 lf nPA) nPP)) (a9 (a7 (a7 lf nPQ) nPA)))) (ab (aj (a9 _b) (a9 (a7 (a7 (a7 nPZ l1) nPE) nPJ))))))) (a8 28 (a8 27 gz (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 y3 z5) (ai (19) 9)) (ai (4) 10)) (ai (-26) 11)) (ai (-15) 12)) (ai (-6) 13)) (ai (26) 15)) (ai (7) 16)) nPG)))) (a8 29 nPq (a8 30 jz mP)))) (a8 36 (a8 33 (a8 32 (ab (aj (a9 (a7 jL nPJ)) (a9 (a7 l8 nPP)))) n5) (a8 34 (ab nPD4) (a8 35 m_ (ab y2)))) (a8 39 (a8 37 jG (a8 38 (ab (aj (a9 (a7 (a7 nPw nPW) nPX)) (a9 (a7 (a7 nP1 nPb) nPR)))) (ab _y))) (a8 40 (ab (aj (a9 (a7 nPx nPJ)) (a9 (a7 nPv nPP)))) (a8 41 sP (ab xz))))))
private theorem um (c:Int.Internal.Linear.Context) (h:present c qE):False:=
 sumFalse c qE
  (WD 24 (WD 28 (jI 132227 0x6509) (WD 29 (jI 934801 0x15e241009c92b3713e55ccf9a091f15577a54c2a800) (WD 30 (WD 31 (WD 32 (jI 803473 0x38ce1410b496c17e315c02a44ab00bc85658) (WD 33 (WD 34 (WD 35 (WD 36 (WD 37 (jI 132229 0x14409a6) (jI 398221 0x1050b1c7e2b928801701)) (WD 37 (jI 132229 0x14409a6) (jI 934801 0x298673e45615c778100033d2f2773c26c5213c19b))) (WD 37 (jI 132229 0x14409a6) (WD 36 (WD 38 (WD 39 (jI 934801 0x159535e6ae3bc080019e9793b9e1362909e0cd338) (WD 40 (jI 664464 0x333baac3e14400d9f6f934627b067798) (jI 397963 0xe29eace04fa919a1))) (jI 803728 0x3b8a6bc95a100033d2f3f0e1365227866b38)) (jI 803727 0x2c338e0f262100036f3f23104506219b)))) (jI 398470 0x3c292c4044)) (jI 656018 0x1b4cfc1810e850df9e3c1a3007b26979830))) (WD 34 (WD 33 (WD 38 (jI 397963 0xf009baa047a91985341) (WD 25 (jI 803728 0x3bbf0f65da100030ceb4bcfc384d5e9c619b) (WD 41 (WS 13 3 0x4149098822) (WD 37 (jI 799634 0x7396027806005aa5a0f802c0b8024f0a5643040) (jI 668562 0xe6faff006015f00582e00d3c5c35243040))))) (jI 803730 0xbe25b705020b6be8c2b801b111569289664158b0)) (jI 934799 0x8fa6020e201467ecfda008f1a5970e060))) (jI 799375 0xfd608e402abf207e02324e803e5bc1d30)))) (jI 660112 0xe973e1e3e13e013003429481c35))
  h (by decide +kernel)
private def qF:=a8 24 (a8 12 (a8 6 (a8 3 nPFh (a8 4 hE (a8 5 (ab (a9 (a7 uY nPG))) yQ))) (a8 9 (a8 7 (ab (a9 (a7 (a7 jN nPV) nPD))) (a8 8 (ab (a9 (a7 (a7 qm nPM) nPI))) nP5)) (a8 10 (ab (a9 (a7 (a7 M_ pg) nPN))) (a8 11 i5 j6)))) (a8 18 (a8 15 (a8 13 zS (a8 14 zV (ab (a9 (a7 (a7 (a7 (a7 nPE nPD) qt) nPN) nPm))))) (a8 16 (ab (a9 (a7 (a7 (a7 (a7 nPA nPI) li) nPO) nPo))) (a8 17 ut (ab (a9 (a7 nP0 nPC)))))) (a8 21 (a8 19 (ab (a9 (a7 xT nPF))) (a8 20 (ab (a9 (a7 pO sJ))) H_)) (a8 22 (ab pJ) (a8 23 (ab (a9 (a7 nPM nPG))) jC))))) (a8 36 (a8 30 (a8 27 (a8 25 (ab la) (a8 26 (ab qj) (ab (aj (a9 (a7 (a7 (a7 (a7 nPk i7) mW) nPD) nPO)) (a9 (a7 (a7 (a7 i7 nPK) (ai (8) 14)) nPD)))))) (a8 28 (ab yV) (a8 29 (ab (a9 (a7 nPr nP0))) (ab (a9 (a7 (a7 xl nPM) nPC)))))) (a8 33 (a8 31 (ab (a9 (a7 (a7 LI nPV) nPF))) (a8 32 nP9 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 tg (ai (-16) 1)) (ai (-32) 5)) (ai (-4) 9)) (ai (19) 10)) (ai (4) 11)) (ai (-26) 12)) (ai (-15) 13)) qx) (ai (26) 17)) (ai (7) 18)) nPm))))) (a8 34 l5 (a8 35 (ab yb) nPq)))) (a8 42 (a8 39 (a8 37 (ab ya) (a8 38 (ab _z) jB)) (a8 40 n9 (a8 41 jJ (ab (aj (a9 sH) (a9 uV)))))) (a8 45 (a8 43 (ab (aj (a9 (a7 nPB nPE)) (a9 nPA))) (a8 44 (ab nPFc) qe)) (a8 46 ql (a8 47 m_ ps)))))
private def bKL:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 6 1 1
private theorem uo (c:Int.Internal.Linear.Context) (h:present c qF):False:=
 sumFalse c qF
  (bKL 0xd234450fd216afa417a6007df2fc054895778a2c880f500c42930bfe642b121b17c2910595f1e044677c2f402a222adf132100f480621c905ff6be023be2401d3e23019e3e0f648896672a945240284e482dfa128e0f8240193e40cf1f1ce011a29b944094a64028ce482bf4f6c52b07c44000e8f86605dc9b27c0f474d93e00c13920bbc82ec009f929442c840100e2c18fb540fc925fa900391e0f90a787c1f62444599b508d440304e4c2ffb9ffa63cf829081645f3221997c4bd00b2011a99c4a46a2020a7241a7ca3f1edfe284c841c4fc1fb5f87e0fdd838e8e1c5bc0c000e43930cfef0fc1f807ffe104c841c4fc1fcf1113f07e8c5cf0bc1ade06000721ca071edb34c11400816100df10f057bfa120031f0f0669bcf0f3603173018f19800c43930c3e854b8f8163f211c427905108707882010291a107f9a5364ff4240063e1e6be7879a818b081c50ad0080621c9861e42b04b88a2840a8688200c29160d7905d8013f2528859080201c5831e823e02a0040708077dfa51a1041625e17c9119af85f402a222563d244ac4000721c9867f3a85c1ff00fe7f0a8205833dbca483172bc5e804c804aa0098c3f2a901262930ebe158a9f694d90fda40647daf87e0b188d21a50ad02018472215f90ac12e228a102a1a208030a45835e2886e61000e008090e097afdb0bf6a2e2082c97e19afb01b1112b04b244ac80721c885fedae0a1fa2078fd2f22e17c0e3c97f85c1a08f997f82ff41cb880f115fb3c457c80b39c9889f2bf4a1f948868103a7ddf1f8581c9a547297ca840300e442dfbcfc3fdfca09908393f9e222fd98b9e1782b781800188724177e6982280102c201bf62d5cd7c5cd2fd1e4383e04bc8ff1184439a0ff03fd983282835003fa82b001463930ffcf896fed20327c56af8fc2c62690e5605a00288e4429fb83e24c7f00fcf6160781424855c82014471c11ff8944ae10fb05000347ccc964f6610da6925a94c80601c905fe823e02a0040708077d2151c7ec2034c80064f10ce76632c3c19fb30044e61a488f19401453920e7d4fc06711c822f4521c3c840204e301df4119040814029e21bb02f5f611cc013be5f62016e058b636554dab422006114a063f1a411e14882c97c909a2f8b3005130202d1a4e2744b44000721c9865f2a654a06cbd37d240625c1f20a787c1f624222c011bd06d42018472818fd6379e524804e4c27c9295793e27dd048f81285578a54caa80000e43940e3cc943fe24232081c7e1f35f9f0f9ac062d1a1c59f8d040394e4c33f1400df228d21006138604fe713f12fa248404c09724f9486b36c09f8501227824151a4348d400000931ca07bf4290b467880b20647c805c3f87c1f63c2244050ab0ce00611c9861e24bc06711c82274405163662010271a0ff905f1300fe13d965769210024924e2080511c784de291fc1908393f3e5e220dc3f1fd18997861cb78180018872618fa08c82040a014e5d)
  h (by decide +kernel)
private def qH:=a8 25 (a8 12 (a8 6 (a8 3 (a8 1 gK (a8 2 gz jC)) (a8 4 nPEF (a8 5 yQ (ab (a9 (a7 (a7 nP0 nPV) nPC)))))) (a8 9 (a8 7 (ab (a9 (a7 (a7 nP6 nPM) nPF))) (a8 8 nPEG i5)) (a8 10 uQ (a8 11 zS zV)))) (a8 18 (a8 15 (a8 13 (ab (a9 (a7 (a7 (a7 (a7 nPE nPC) t5) nPG) nPN))) (a8 14 (ab (a9 (a7 (a7 (a7 (a7 nPA nPF) jF) nPH) nPO))) sI)) (a8 16 (ab (a9 (a7 tu nPD))) (a8 17 (ab (a9 T_)) nPFw))) (a8 21 (a8 19 ut (a8 20 nPFx nPFy)) (a8 23 (a8 22 pY H_) (a8 24 (ab mR) (ab (a9 (a7 nPM nPJ)))))))) (a8 37 (a8 31 (a8 28 (a8 26 (ab (a9 (a7 (a7 (a7 nPk i7) nPC) nPH))) (a8 27 (ab (a9 (a7 (a7 (a7 nPf jE) nPF) nPG))) nPFz)) (a8 29 (ab (a9 (a7 (a7 (a7 nPFa (ai (5) 12)) mW) (ai (-5) 17)))) (a8 30 nP9 (ab (aj (a9 nPd) (aj pB (aj (a9 (a7 nPT nPM)) (aj (a9 nPk) (aj (a9 (a7 nPB nPS)) (aj xd (aj xk (aj qg xe)))))))))))) (a8 34 (a8 32 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 y3 (ai (-4) 9)) (ai (19) 10)) (ai (4) 11)) (ai (-26) 12)) (ai (-15) 13)) (ai (-6) 14)) (ai (26) 16)) (ai (7) 17)) nPN))) (a8 33 l5 mP)) (a8 35 nPq (a8 36 t7 ps)))) (a8 43 (a8 40 (a8 38 (ab (aj (a9 (a7 (ao 11) nPG)) (a9 (a7 t6 nPH)))) (a8 39 m_ (ab (aj (a9 (a7 nPe nPI)) (a9 (a7 nPt nPD)))))) (a8 41 jz (a8 42 qw qe))) (a8 46 (a8 44 (ab N_) (a8 45 pA (ab _A))) (a8 48 (a8 47 jJ (ab (aj (a9 (a7 (a7 (a7 (a7 nPj nPS) nPE) nPD) nPP)) (a9 (a7 (a7 (a7 (a7 nPu nPK) nPA) nPI) nPJ))))) (a8 49 jB qi)))))
private def bKM:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem uq (c:Int.Internal.Linear.Context) (h:present c qH):False:=
 sumFalse c qH
  (WD 32 (bKM 0x857e38c28979a1d2f0bf4ad62a04e1664385912001c872016be246912a65ff67f11123c2887f71fa89c7ed611028c21b08f08683800929c806aff7e3012bc2c4db829a08330c890481811644fa21257225490ba5501453920f1e5a3bc27882b8310107603303647ebb91d32113c33001c272418bcaf291bd04199c8b613ed5d4f950245e120558a61540000394e48347964a8085682a40490030a4482ef4111048810028e0d) (WD 34 (WS 13 3 0x4111048810) (WD 35 (WD 36 (jI 525198 0x1e2404f24b1e0a10400214041801) (WD 39 (jI 533645 0x3ce73097289040009148406801) (jI 934546 0x15e3f22c1404c99a67428f005fcf11465156b66e))) (bKM 0x852263fdd85f9512f343a77e02b9828682cae330e1644800721c8060f78f1e4e27867e93729f91229c0108921229fa1284c639c019a1a4a0031001273920edf71001ffe783e5f2059047d0164069e1e0a92184028ce482c7bcbcaa01f9117dc1f988f447e8a64132764b045230018272016bde3c78f051f1c1b041f101a3e8880e378b42e381e18002092482b79e05440ba03051200a21a88030a4683af83c80401af0790b8035e0f200006bdeaaf00be6607e2200038808fe30121e24b08123000c44900b9e3808ff2f0b4523158ea33095800010271e113e0f202006bc1e42000d783c82c01ae579484f920cce45b09f6af1409178481555e9530aa00001ca7241a3e43c78f1e3cbd805fe2e019ae8b378194a015afe8a911282866ad8c1421200498a40357d219ff13784fe0914e0084490918fe8494f09e04c639c019a1a4a0031001473930fdef1e3cc43987fc9f3bd2b900c8a4021b2be813b91d3509ca6b8001c672419bc742ff06380beb3204c4024487d1009f24fac00867a6502b5e000494e483a78ff93e77a57201cc31290086cafa04ee474d42729ae000719c9066f83c80401af7f831c05f599006d130009121f44327ce00433d32815a3a6024a7221bbea4110081c1141080040101230197c1e40000d79982ff23f3b12845e341d52fccc0a0d01649c628702c84800411240337a0c084c415014720f93be05d8180af08008780e2c0f16c7ea3bcf4445d0bb026801453920e9f079010035e0f210006bc1e41600d7a14a60df957c20cce469f4407b94fa50c41e1702aa5e92982a80000829c906ef78f2a5678f2c5a78f1e3cbc4645df99e007647d0134f934164f32954200142724153e44170081c114108004010123019796cfcef800c419027900375e2c0a2e3449430d080621c905cf83c80401af4924fcdf803386410fa013c9f5428e3008c336018672416be0f200006baa8a0f7807e105720119d05a09e1eaee5c216906499c00729c8866fa89de0ab56fb042b10043254570344f5ec4e1bd6a1049b001263920d9eef055ab7d82158800a8064a8ae0689ebd89c37ad4209360024c7241b3e0f202006b8a1e13b8103b88a082a1a008030a4683cf43d00910040584039f079080035e0f20b006b899e02b9258f050820010a020c0080401c7046f2bf5244199c8b609f057a9f2a048bc240554bd25305500001053920d9e5d))))
  h (by decide +kernel)
theorem kLW
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i\/w+e<=r+g+i)
 (pol:g=0->w<=0\/1<=i\/2<=a)
 (tn:u=0->0<n->4*((e+n)/4)-e<=tw)
 (crn:0<=cr)
 (cre:0<g->e=1->0<a->i=0->v=0->1<=cr) :
 0<=15*k+6*r-21*e-7*w-4*g+26*i-26*v+a-(a%2)+4*(4*D)+2*(g-g%16)+z+2*(if 0<g then e else 0)+4*cr:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=e:=by clear * - en;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=r:=by clear * - rn;omega
  have f9:0<=i+k:=by clear * - ki;omega
  have f10:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f11:0<=a:=by clear * - an;omega
  have f12:0<=z:=by clear * - zn;omega
  have f13:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f14:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f15:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f16:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f17:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f18:0<=1+D:=by clear * - lo;omega
  have f19:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f20:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f21:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f22:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f23:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f24:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f25:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f26:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear * - sh;omega
  have f27:(0<=(2)*i+r+(-2)*w\/0<=(-e)+g+i+r+(-w)):=by clear * - sp;omega
  have f28:0<=g:=by clear * - g0;omega
  have f29:0<=(-g):=by clear * - g0;omega
  have f30:0<=i+r+(-w):=by clear * - wi;omega
  have f31:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f32:(0<=(-w)\/(0<=(-1)+i\/0<=(-2)+a)):=by clear * - pol g0;first|omega|(by_contra! tmp;have a0:=pol (by omega);omega)
  have f33:0<=cr:=by clear * - crn;omega
  have f34:0<=(-1)+(-2)*(a/2)+(-16)*D+(-32)*(g/16)+(-4)*cr+(21)*e+(4)*g+(-26)*i+(-15)*k+(-6)*r+(26)*v+(7)*w+(-z):=by clear * - bad g0;omega
  have f35:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f36:(0<=(-1)+(-(u/4))\/0<=(u/4)):=by clear * -;omega
  have f37:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f38:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f39:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f40:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f41:(0<=(-(z/8))\/0<=(-1)+(z/8)):=by clear * -;omega
  have f42:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  have f43:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f44:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f45:(0<=(-1)+(-(u/2))+(z/8)+(-e)+k\/0<=(u/2)+(-(z/8))+e+(-k)):=by clear * -;omega
  have f46:(0<=(-w)\/0<=(-1)+w):=by clear * -;omega
  have f47:(0<=(-1)+(-(u/2))+(z/8)\/0<=(u/2)+(-(z/8))):=by clear * -;omega
  have f48:(0<=(-1)+(-w)\/0<=w):=by clear * -;omega
  have f49:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f50:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have f51:(0<=(-2)+(-u)\/0<=1+u):=by clear * -;omega
  have f52:(0<=(-1)+(-k)\/0<=k):=by clear * -;omega
  have f53:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f54:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  exact ul (a8 10 (a8 5 (a8 2 (a8 1 (ab (a/2)) (ab D)) (a8 3 (ab (g/8)) (a8 4 (ab (g/16)) (ab ((r-e)/2))))) (a8 7 (a8 6 (ab (u/4)) (ab (u/2))) (a8 8 (ab (z/8)) (a8 9 (ab a) (ab b))))) (a8 15 (a8 12 (a8 11 (ab cr) (ab e)) (a8 13 (ab g) (a8 14 (ab i) (ab k)))) (a8 17 (a8 16 (ab r) (ab u)) (a8 18 (ab v) (a8 19 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,f33⟩⟩⟩,⟨⟨f34,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩⟩,⟨⟨⟨f41,⟨f42,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=i+k:=by clear * - ki;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f19:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f20:0<=(-8)+g:=by clear * - ge gd;omega
  have f21:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f22:0<=(-z):=by clear * - zz;omega
  have f23:0<=(-g)+r:=by clear * - far;omega
  have f24:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have f25:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have f26:0<=cr:=by clear * - crn;omega
  have f27:0<=(-1)+(-2)*(a/2)+(-16)*D+(-32)*(g/16)+(-4)*cr+(19)*e+(4)*g+(-26)*i+(-15)*k+(-6)*r+(26)*v+(7)*w+(-z):=by clear * - bad ge;omega
  have f28:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f29:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f30:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f31:(0<=9+(-w)\/0<=(-10)+w):=by clear * -;omega
  have f32:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f33:(0<=4+(-((r-e)/2))\/0<=(-5)+((r-e)/2)):=by clear * -;omega
  have f34:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f35:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f36:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f37:(0<=4+(-((r-e)/2))+(-e)\/0<=(-5)+((r-e)/2)+e):=by clear * -;omega
  have f38:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have f39:(0<=7+(-w)\/0<=(-8)+w):=by clear * -;omega
  have f40:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f41:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  exact um (a8 9 (a8 4 (a8 2 (a8 1 (ab (a/2)) (ab D)) (a8 3 (ab (g/8)) (ab (g/16)))) (a8 6 (a8 5 (ab ((r-e)/2)) (ab (u/2))) (a8 7 (ab a) (a8 8 (ab b) (ab cr))))) (a8 13 (a8 11 (a8 10 (ab e) (ab g)) (a8 12 (ab i) (ab k))) (a8 15 (a8 14 (ab r) (ab u)) (a8 16 (ab v) (a8 17 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,⟨f16,f17⟩⟩,⟨f18,⟨f19,f20⟩⟩⟩⟩⟩,⟨⟨⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩,⟨⟨f26,f27⟩,⟨f28,⟨f29,f30⟩⟩⟩⟩,⟨⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩,⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩⟩⟩⟩
 ·have tn:=tn (by omega) (by omega)
  simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=r:=by clear * - rn;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f13:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f16:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f17:0<=(-2)*(n/2)+n:=by clear * -;omega
  have f18:0<=1+(2)*(n/2)+(-n):=by clear * -;omega
  have f19:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f20:0<=(-8)+g:=by clear * - ge gd;omega
  have f21:0<=(-z):=by clear * - zz;omega
  have f22:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f23:0<=u:=by clear * - near;omega
  have f24:0<=(-u):=by clear * - near;omega
  have f25:0<=(-1)+n:=by clear * - near;omega
  have f26:(0<=(-a)+(-2)*g+(4)*n+r+w\/0<=(-2)*g+i+(8)*n+r):=by clear * - near;omega
  have f27:(0<=(-v)\/0<=(-2)+r):=by clear * - near ii iv vn;omega
  have f28:0<=D+(-2)*(n/2):=by clear * - near;omega
  have f29:0<=(-4)*((e+n)/4)+e+n:=by clear * - tn;omega
  have f30:0<=3+(4)*((e+n)/4)+(-e)+(-n):=by clear * - tn;omega
  have f31:0<=cr:=by clear * - crn;omega
  have f32:0<=(-1)+(-2)*(a/2)+(-16)*D+(-32)*(g/16)+(-4)*cr+(19)*e+(4)*g+(-26)*i+(-15)*k+(-6)*r+(26)*v+(7)*w+(-z):=by clear * - bad ge;omega
  have f33:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f34:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f35:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f36:(0<=1+(-(n/2))\/0<=(-2)+(n/2)):=by clear * -;omega
  have f37:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  have f38:(0<=(-((e+n)/4))\/0<=(-1)+((e+n)/4)):=by clear * -;omega
  have f39:(0<=(-(n/2))\/0<=(-1)+(n/2)):=by clear * -;omega
  have f40:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f41:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have f42:(0<=(-1)+(-k)\/0<=k):=by clear * -;omega
  have f43:(0<=8+(-g)\/0<=(-9)+g):=by clear * -;omega
  have f44:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f45:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f46:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f47:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  exact uo (a8 10 (a8 5 (a8 2 (a8 1 (ab (a/2)) (ab D)) (a8 3 (ab (g/8)) (a8 4 (ab ((e+n)/4)) (ab (n/2))))) (a8 7 (a8 6 (ab (g/16)) (ab ((r-e)/2))) (a8 8 (ab a) (a8 9 (ab b) (ab cr))))) (a8 15 (a8 12 (a8 11 (ab e) (ab g)) (a8 13 (ab i) (a8 14 (ab k) (ab n)))) (a8 17 (a8 16 (ab r) (ab u)) (a8 18 (ab v) (a8 19 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24,⟨f25,f26⟩⟩,⟨f27,⟨f28,f29⟩⟩⟩,⟨⟨f30,⟨f31,f32⟩⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩,⟨⟨f42,⟨f43,f44⟩⟩,⟨f45,⟨f46,f47⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f14:0<=1+D:=by clear * - lo;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f19:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f20:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f21:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f22:0<=(-8)+g:=by clear * - ge gd;omega
  have f23:0<=(-z):=by clear * - zz;omega
  have f24:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f25:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f26:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f27:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f28:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f29:0<=cr:=by clear * - crn;omega
  have f30:(0<=(-g)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/0<=(-1)+cr)))))))):=by clear * - cre;first|omega|(by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f31:0<=(-1)+(-2)*(a/2)+(-16)*D+(-32)*(g/16)+(-4)*cr+(19)*e+(4)*g+(-26)*i+(-15)*k+(-6)*r+(26)*v+(7)*w+(-z):=by clear * - bad ge;omega
  have f32:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f33:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f34:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f35:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f36:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f37:(0<=11+(-w)\/0<=(-12)+w):=by clear * -;omega
  have f38:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f39:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f40:(0<=(-1)+(-(u/4))\/0<=(u/4)):=by clear * -;omega
  have f41:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f42:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f43:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have f44:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have f45:(0<=7+(-w)\/0<=(-8)+w):=by clear * -;omega
  have f46:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f47:(0<=3+(-i)+(-k)+u+v\/0<=(-4)+i+k+(-u)+(-v)):=by clear * -;omega
  have f48:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f49:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  exact uq (a8 9 (a8 4 (a8 2 (a8 1 (ab (a/2)) (ab D)) (a8 3 (ab (g/8)) (ab (g/16)))) (a8 6 (a8 5 (ab ((r-e)/2)) (ab (u/4))) (a8 7 (ab (u/2)) (a8 8 (ab a) (ab b))))) (a8 14 (a8 11 (a8 10 (ab cr) (ab e)) (a8 12 (ab g) (a8 13 (ab i) (ab k)))) (a8 16 (a8 15 (ab r) (ab u)) (a8 17 (ab v) (a8 18 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨f37,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩⟩
private def nl:=a8 35 (a8 17 (a8 8 (a8 4 (a8 2 (a8 1 uQ j3) (a8 3 (ab (a9 (a7 tv (aV 23)))) nP5)) (a8 6 (a8 5 (ab (a9 sM)) (ab (a9 (a7 (a7 pu nPI) nPi)))) (a8 7 (ab (a9 (a7 (a7 i6 nPD) nPc))) pj))) (a8 12 (a8 10 (a8 9 (ab (a9 (a7 nPO nPo))) (ab (a9 (a7 (a7 (a7 (a7 nPF (ai (3) 18)) zt) (ai (-4) 23)) nPz)))) (a8 11 gy (ab (a9 (a7 (ai (-8) 12) hI))))) (a8 14 (a8 13 (ab (a9 (a7 (ai (8) 12) i8))) (ab (a9 (a7 (a7 (a7 (a7 nPm nPi) (ai (4) 22)) nPz) i8)))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 nPo nPc) (ai (-4) 22)) nPy) hI))) (a8 16 (ab (a9 (a7 yc nP7))) (ab (a9 (a7 i7 nP7)))))))) (a8 26 (a8 21 (a8 19 (a8 18 (ab (a9 (a7 ye nP3))) _B) (a8 20 _C (ab (a9 (a7 jQ nP7))))) (a8 23 (a8 22 (ab (a9 (a7 ty nP3))) (ab (a9 (a7 (a7 (ao 15) (ai (16) 7)) nPG)))) (a8 24 hE (a8 25 (ab jx) (ab (a9 (a7 (a7 nPO nPi) nPz))))))) (a8 30 (a8 28 (a8 27 (ab (a9 (a7 (a7 (ai (-4) 9) nPD) nP3))) (ab (a9 (a7 (a7 (a7 nPj (ai (4) 9)) nPI) nP7)))) (a8 29 (ab (a9 (a7 nPp nPO))) (ab (a9 (a7 (a7 (a7 nPp nPA) j9) nPh))))) (a8 32 (a8 31 (ab (a9 (a7 (a7 (a7 nPn nPE) g8) nPg))) (ab (a9 (a7 nPP nPO)))) (a8 33 (ab (a9 (a7 (a7 nP0 nPI) nPP))) (a8 34 (ab (a9 (a7 (a7 nP6 nPD) nPJ))) (ab (a9 (a7 nPJ nPi))))))))) (a8 52 (a8 43 (a8 39 (a8 37 (a8 36 pU (ab (a9 (a7 nPL nPh)))) (a8 38 (ab (a9 (a7 (a7 qs nPJ) nPi))) (ab (a9 (a7 (a7 na nPP) nPc))))) (a8 41 (a8 40 tD nP8) (a8 42 (ab (a9 (a7 (a7 nPp jN) nPz))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 mO nPn) nPI) nPJ) nPH) pZ) nPz)))))) (a8 47 (a8 45 (a8 44 (ab (a9 (a7 (a7 nPn qm) nPy))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 tL (ai (3) 5)) (ai (-32) 7)) (ai (6) 15)) nPH) (ai (-12) 18)) uZ) (ai (-8) 20)) (ai (11) 23)) (ai (5) 24))))) (a8 46 nPq _D)) (a8 49 (a8 48 (ab I_) jO) (a8 50 i_ (a8 51 (ab zB) sP))))) (a8 61 (a8 56 (a8 54 (a8 53 (ab zj) (ab uH)) (a8 55 qi qe)) (a8 58 (a8 57 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPB nPp) nPY) nPD) j9) (ai (-3) 18)) nPCx) nPc) (ai (3) 23)) nPy)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPn nPa) nPI) g8) (ai (3) 18)) zt) nPi) (ai (-3) 23)) nPz)))) (ab (aj (a9 (aV 23)) (a9 (a7 nPB (aO 23)))))) (a8 59 jA (a8 60 (ab (aj (a9 (a7 nPT nPz)) (a9 (a7 nPL nPy)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPl nPn) (ai (6) 7)) nPI) nPO) nPi) (ai (-2) 23)) nPz)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 uw nPp) (ai (-6) 7)) nPD) nPN) nPc) (ai (2) 23)) nPy)))))))) (a8 65 (a8 63 (a8 62 (ab zp) (ab (aj (a9 (a7 (a7 (a7 (a7 nPT lf) nPS) nPN) nP7)) (a9 (a7 (a7 (a7 (a7 nPL l1) nPK) nPO) nP3))))) (a8 64 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 nPT hB) nPK) nPN) nPc) nP3) nPy)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 nPL gb) nPS) nPO) nPi) nP7) nPz)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 xp nPl) (ai (3) 7)) hB) nPK) nPI) nPJ) nPO) nPo) nP3) (aV 23))) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (aV 0) nPs) (ai (-3) 7)) gb) nPS) nPD) nPP) nPN) nPm) nP7) (aO 23))))))) (a8 67 (a8 66 (ab (aj (a9 (a7 (a7 (a7 (a7 nPB l7) hB) nPQ) nP3)) (a9 (a7 (a7 (a7 j8 gb) nPd) nP7)))) (ab (aj (a9 (a7 (a7 (a7 (a7 nPB nPf) nPX) nPM) nPd)) (a9 (a7 (a7 (a7 nPk nPR) nPV) nPQ))))) (a8 68 (ab (aj (a9 (a7 xR nP3)) (a9 (a7 (a7 tj nPS) nP7)))) (a8 69 (ab yb) (ab _F)))))))
private def bKN:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 7 1 1
private theorem rL (c:Int.Internal.Linear.Context) (h:present c nl):False:=
 sumFalse c nl
  (bKN 0xb4b8bcc0c90c3f021ff383e1040154510d134e70c711008554014472816ff8087bf3604e09c2810aa9292c318d888881031c808a03080721ca86dffd002c0102b0606fe3a08191002034201fec0c4c8cd0cfc087fe058164800c98c58669c7061d2a8c200144920167b53d3a19117e058164800c98fb934040880051247047e5f4d47c0bf39200aa28b00475cc300b8aa6d001447261678ea800ff8bfcf93818ba9a9adb58f88080185279507000721ca067ee510980efcbf840144e2fbea198b4e2ce8aa6500146722157bd3a453f0a0fd57267fd0800100978570f350aa3680051a47857e7805736d0bf08e0bc9890db1111a24e4237011124312c04043001c872c1d7d07f52e4dddfa10002012f087e3c3cd42545680061a4785be2b2ee9a43f4b87c1000804b8662d79f3e2014672014f9d2a980b07e0b87180b30151024201b0808143e00051a4985fed08c151fc9260442111162404dc7a406d4181900186726167b5482c41f92d200c7006fdb1d568104400511c804bed8dd0cfee828ff15c88006810087e34e2c0c2d2a8da0014692016fff208887f1964c042847c78115162384848102188200a80061a4a86be989163fa02403f280478204723db0a22014272213fb73839437e03fe07e25920032a29619a71c1874aa2d80051248057eeccfbe82550586e2881fe8700c04fc675783c390e4281146e0202020a9241d7ba08185260fcd0200e04b30a343922a8005124784befc61830a07e7010099220f142a109200144920137ba1c249214fd9881003f008e202f8e0050947847ef0f431aadf816059200326320cd877260014491c127be3f404142431381e6384b21e10403a0040b08c594360050a4884ffec0a8451017a29ce208009000c291c0f7e0360148802034201ffc602e596126037d1c010e808e00c071a107e828e030b56532b11c320083d18040246843fc11fb1d6041046600c090e0b7bc0047e1bb025e80030a4382de24401409202420a3007fb84e00c291a0ff9e4208598115006f8414b880201c783bf08b19c1320040b0c087ff400b0040ac181be42682d080040b0a07fe3a08191002034201fe826e0280040708077a0b482640a014e4f)
  h (by decide +kernel)
private def nv:=a8 27 (a8 13 (a8 6 (a8 3 (a8 1 nP5 (a8 2 g9 pj)) (a8 4 (ab (a9 (a7 sM nPc))) (a8 5 gK (ab sN)))) (a8 9 (a8 7 (ab (a9 (a7 (a7 pu nPS) nPH))) (a8 8 (ab (a9 (a7 (a7 i6 nPK) nPG))) (ab (a9 (a7 (a7 (a7 (a7 nPd (ai (3) 15)) g8) (ai (-4) 20)) nPh))))) (a8 11 (a8 10 iZ pC) (a8 12 (ab (a9 (a7 (ai (8) 5) nPF))) (ab (a9 (a7 (a7 (a7 (a7 nPJ nPH) (ai (4) 19)) nPh) nP3))))))) (a8 20 (a8 16 (a8 14 (ab (a9 (a7 (a7 (a7 (a7 nPP nPG) uZ) nPg) nP7))) (a8 15 qA (ab (a9 (a7 (a7 nPl hB) nPo))))) (a8 18 (a8 17 (ab (a9 (a7 (a7 nPL gb) nPm))) (ab (a9 (a7 gW nPV)))) (a8 19 (ab (a9 (a7 sR l7))) (ab (a9 (a7 nPv nPC)))))) (a8 23 (a8 21 (ab xw) (a8 22 z7 (ab (a9 (a7 nPK nPc))))) (a8 25 (a8 24 (ab (a9 (a7 nPF nPH))) (ab (aj (a9 (a7 (a7 nPD nPH) nPh)) (a9 (a7 (a7 (a7 nPM jw) nPG) nPh))))) (a8 26 (ab (a9 (a7 (a7 (a7 nPZ nPM) pD) nPN))) (ab (a9 (a7 (a7 (a7 nPU nPV) mU) nPO)))))))) (a8 41 (a8 34 (a8 30 (a8 28 (ab (a9 (a7 (a7 nP0 nPS) nPA))) (a8 29 (ab (a9 (a7 (a7 nP6 nPK) nPE))) (ab (a9 (a7 nPE nPH))))) (a8 32 (a8 31 uQ (ab (a9 tv))) (a8 33 (ab (a9 (a7 (a7 qs nPE) nPH))) (ab (a9 (a7 (a7 na nPA) nPG)))))) (a8 37 (a8 35 nP8 (a8 36 (ab (a9 (a7 (a7 (a7 (a7 (a7 yf nPS) nPE) nPC) pE) nPh))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 tL (ai (3) 6)) (ai (-32) 7)) nPC) (ai (-12) 15)) li) (ai (-8) 17)) (ai (11) 20)) (ai (5) 21)))))) (a8 39 (a8 38 nPq (ab (aj (a9 (a7 nPj nPa)) (a9 (a7 nPu nPY))))) (a8 40 t7 jJ)))) (a8 48 (a8 44 (a8 42 (ab (aj (a9 (a7 gD nPJ)) (a9 (a7 hC nPP)))) (a8 43 sP (ab (aj (a9 yg) (a9 (a7 nPT nPo)))))) (a8 46 (a8 45 n5 (ab (aj (a9 (a7 nPT nPm)) (a9 (a7 nPL nPo))))) (a8 47 (ab W_) jO))) (a8 51 (a8 49 (ab (aj (a9 (a7 (ao 13) nPU)) (a9 (a7 L_ nPZ)))) (a8 50 (ab zj) _G)) (a8 53 (a8 52 (ab (aj (a9 (a7 jL nPF)) (a9 (a7 l8 nPC)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 g7 ju) nPb) nPU) (ai (16) 7)) nPF) (ai (6) 15)) g8) (ai (3) 17)) (ai (-5) 20)) (ai (-2) 21))) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPB (aV 0)) jt) nPW) nPZ) (ai (-16) 7)) nPC) qx) j9) (ai (-3) 17)) (ai (5) 20)) (ai (2) 21)))))) (a8 54 (ab (aj (a9 (a7 jK nPG)) (a9 (a7 nP2 nPH)))) (ab (aj (a9 (a7 nPw nPJ)) (a9 (a7 nP1 nPP)))))))))
private def bKO:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 6 1 1
private theorem rY (c:Int.Internal.Linear.Context) (h:present c nv):False:=
 sumFalse c nv
  (bKO 0x12a64eb57298bb140e0c02f82f8b92110245065052cf84019c19c9472561125815a00414e5c41fbd80817013f040b7245816ff2783de306d82e00288e4429fc59334017e8b0214282547829fe787364cd1305c00519c9055f40607c2e0234247902e17007a48d44832157c478609aa00370290030ca5c3afd1ab656160800ffcdad91823104a4525470134195f8502f05e4c6ca54944829800e4397103cb180779340e30c100a18133f89c0e50414dc002052502cf10208bc057c51410143442fac414a385082000823950aff028f84004f8ee020c8b848602404af8217030115243d2405200310e5c39f88c000184444002058804fde2c1008f6440358b14b9f360d080024ab020400200e502df162b8582001064a059fc706344861c040b000824920abf007468050f0608010162015ff00fd01215a980f9c32410420940820008239209bd856b0780271c8690027091b06c29455f0818b2255214201c28218018852c1bfa0b0856410014e27b8f146160548923988884877e6e172482c120e080a8b304028001ca72c1e7d0a4e26c130c0810200596163d5f9e1cd8b284ad4b00186728177d436e1b233084203a35ce00bfe9e1e00fce328c5b900a22960bfeb180010041c680202c3025e2fcf106558f0705050231482c401779ff7e3e961a16222a55402751d001ca530207985c4c20244b30c3101f38668c08a621000411ca051e3c3584a004090a077a094822409014e2d)
  h (by decide +kernel)
private def nw:=a8 26 (a8 13 (a8 6 (a8 3 (a8 1 j3 (a8 2 iZ pj)) (a8 4 g9 (a8 5 (ab (a9 (a7 (a7 nPE4 (ai (-4) 20)) nPh))) nP9))) (a8 9 (a8 7 pC (a8 8 (ab (a9 (a7 (ai (8) 4) nPE))) (ab (a9 (a7 (a7 (a7 (a7 nPI nPH) (ai (4) 19)) nPh) nP3))))) (a8 11 (a8 10 (ab (a9 (a7 (a7 (a7 (a7 nPD nPG) uZ) nPg) nP7))) nPDp) (a8 12 (ab (a9 (a7 zu nPJ))) (ab (a9 (a7 y9 i6))))))) (a8 19 (a8 16 (a8 14 (ab (a9 (a7 nPv nPA))) (a8 15 (ab (a9 y8)) (ab (a9 (a7 nPQ nPc))))) (a8 17 j6 (a8 18 (ab pJ) (ab qg)))) (a8 22 (a8 20 (ab (aj (a9 (a7 (a7 (a7 (a7 nPX pD) qt) nPH) nPg)) (a9 (a7 (a7 (a7 pD nPC) (ai (8) 16)) nPH)))) (a8 21 (ab (a9 (a7 nPl j8))) (ab (a9 (a7 (a7 (a7 nPn nPX) l4) nPO))))) (a8 24 (a8 23 (ab (a9 (a7 nPS nPH))) (ab (a9 tv))) (a8 25 (ab (a9 (a7 (a7 na nPK) nPG))) nP8))))) (a8 39 (a8 32 (a8 29 (a8 27 (ab (a9 (a7 (a7 nPp jN) nPh))) (a8 28 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 mO nPn) nPd) nPS) nPA) pE) nPh))) (ab (a9 (a7 (a7 nPn qm) nPg))))) (a8 30 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 tL (ai (3) 5)) (ai (-32) 8)) nPA) (ai (-12) 14)) jF) (ai (-8) 17)) (ai (11) 20)) (ai (5) 21)))) (a8 31 nPq (ab V_)))) (a8 35 (a8 33 mP (a8 34 jO IO)) (a8 37 (a8 36 (ab tN) (ab _H)) (a8 38 nPE6 sU)))) (a8 46 (a8 42 (a8 40 pA (a8 41 (ab _A) (ab nPE3))) (a8 44 (a8 43 (ab zD) (ab (aj (a9 (a7 (a7 nPw nPU) nPh)) (a9 (a7 (a7 nP1 nPZ) nPg))))) (a8 45 (ab (aj (a9 nP3) (a9 (a7 nPB nP7)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 gD l6) nPl) uv) (ai (8) 8)) nPE) (ai (3) 14)) nPD) nPH) (ai (-3) 20)) nPh)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hC pN) nPs) (ai (4) 4)) (ai (-8) 8)) nPA) (ai (-3) 14)) nPI) nPG) (ai (3) 20)) nPg))))))) (a8 49 (a8 47 (ab yb) (a8 48 (ab zG) (ab (aj (a9 (a7 nPw nPG)) (a9 (a7 nP1 nPH)))))) (a8 51 (a8 50 (ab uH) (ab ya)) (a8 52 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPW nPU) nPf) zI) jw) nPD) nPH) nPm) nPc) nPh)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 y8 nPZ) nPk) z5) jH) nPI) nPG) nPo) nPi) nPg)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 z1 nPS) nPF) nPI) pZ) nPg)) (a9 (a7 (a7 (a7 (a7 (a7 nPU nPK) nPC) nPD) xf) nPh)))))))))
private def bKP:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 6 1 1
private theorem s1 (c:Int.Internal.Linear.Context) (h:present c nw):False:=
 sumFalse c nw
  (bKP 0x9a0429cf2f4cef08e802c05840c4f278fcd000410214100824920a3f40b41df100055589c9e607ce0825580040a47849f6961027801020040b1009fe66dc080403491d80050000004048e073ece5e880057728a1738009801852341df40f102880a029e1f6cc854c8482c245c500be280be13e084444141800581000410e5837f4109080832029d04041820b00a778f8c10160588de9e7ed0010821020800208e4423f810a246914a55ea9907e40375202001e8823017a2f9a4a2128400208a5429f7a6c4dcb24014c1032f94be32c20c00cb100823950a7ee584803fd50160588327b03e32411822820008239309ff00d42f264c08936141872e24bf1c883020c21404400519cb05ff5b1243e2f6a80512c5c2c65f607c6582182c65880411ca857f494995a7440224a2c2837e807832644acb0010072815790ca202faf1c18b007f3c334bc01ede3f99f2870a0cca54380072149871f304803fe0907570304460d060f011febf9fe3cbc7c2028a840310e5436f322394a8b52001100fd97eb8be197001c695100a33920b3c5809d2694808007a208d5d17cd41104081100208a582bf9843aa02c0b1064f4f3f19200210420420104726137d4ad62d5ca0401f7128518144a023204803f3c9003ccc082e201000c42940cfd478d3a2d4800400fd97eb8be197005459144028ce482bf68017d01584a9aa452004038c067d0a443c057102047e980a6e0a40204e3820f80031c0020584037c8450f0747035b07e2c3d5f9fe3ccc6c28a83800310e482df24c1710196727a79f8c900118408200082392097e54e1fd7067be9e0e5e0079c9c7c30cbaf1fe047f803e4642822a214c00e52960f3e81001be9825801e491c00c72d7e74430421091022005194b05ff27e017d202801e106095f50f868f93d9c1664d32014452c17fcc9c3c8bed202801e10612f51f01f007a5108c22010452c15f8f2004f480a00784184bd47c07c7c9442308804114b057e22130bac90053040c3341f0487c6a4834ca0d2014472816f8a31ceaf1c1a399455133c334bc01ede3f99f2870a214a5438007214a873f28c28208009987063c19bf5f105f3d59b0e2cf0b2018852a187a084840419014e82020c1058053a078814405014e4d)
  h (by decide +kernel)
private def nx:=a8 34 (a8 17 (a8 8 (a8 4 (a8 2 (a8 1 jC gK) (a8 3 pU (ab (a9 (a7 yh nPh))))) (a8 6 (a8 5 gy (ab (a9 sH))) (a8 7 (ab (a9 (a7 (a7 hB nPE) nPO))) (ab (a9 (a7 (a7 gb nPA) nPN)))))) (a8 12 (a8 10 (a8 9 (ab (a9 (a7 (a7 (a7 (a7 nPS (ai (3) 16)) pE) (ai (-4) 21)) nP3))) g9) (a8 11 qB (ab (a9 (a7 (ai (-8) 5) nPD))))) (a8 14 (a8 13 (ab (a9 (a7 (ai (8) 5) nPI))) (ab (a9 (a7 (a7 (a7 (a7 nPG nPO) (ai (4) 20)) nP3) (aV 23))))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 nPH nPN) (ai (-4) 20)) nP7) (aO 23)))) (a8 16 qA (ab (a9 (a7 (a7 nPl lf) nPi)))))))) (a8 25 (a8 21 (a8 19 (a8 18 (ab (a9 (a7 (a7 nPL l1) nPc))) (ab (a9 (a7 gW nPd)))) (a8 20 yi (ab xw))) (a8 23 (a8 22 (ab (a9 (aV 23))) (ab (a9 (a7 nPA nPh)))) (a8 24 (ab (a9 (a7 (a7 (a7 nPd qo) nPO) nP7))) (ab (a9 (a7 (a7 (a7 nPQ pS) nPN) nP3)))))) (a8 29 (a8 27 (a8 26 (ab (a9 (a7 (a7 (a7 nPP n6) (ai (-4) 21)) nP3))) (ab (a9 (a7 (a7 (a7 (a7 (a7 nPe pD) t5) (ai (5) 16)) (ai (4) 18)) (ai (-5) 22))))) (a8 28 (ab (a9 (a7 (a7 (a7 nPZ nPQ) jH) nPm))) (ab (a9 (a7 (a7 (a7 nPU nPd) jw) nPo))))) (a8 31 (a8 30 (ab (a9 (a7 (a7 nP0 nPE) nPC))) (ab (a9 (a7 (a7 nP6 nPA) nPF)))) (a8 32 j6 (a8 33 (ab (a9 yg)) (ab (a9 (a7 (a7 qs nPF) nPO))))))))) (a8 51 (a8 42 (a8 38 (a8 36 (a8 35 (ab (a9 (a7 (a7 na nPC) nPN))) tD) (a8 37 nP8 (ab (a9 (a7 (a7 nPZ j8) nP3))))) (a8 40 (a8 39 (ab (a9 (a7 (a7 (a7 (a7 (a7 yf nPE) nPF) nPD) n6) nP3))) (ab (a9 (a7 (a7 nPU l7) nP7)))) (a8 41 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 tL (ai (3) 6)) (ai (-32) 8)) nPD) (ai (-12) 16)) pg) (ai (-8) 18)) (ai (11) 21)) (ai (5) 22)))) (ab uH)))) (a8 46 (a8 44 (a8 43 n8 qp) (a8 45 (ab _J) nPq)) (a8 48 (a8 47 t7 l9) (a8 49 (ab (aj (a9 (a7 (a7 (a7 (a7 y_ nPW) nPX) nPE) nPO)) (a9 (a7 (a7 (a7 (a7 nPr nPb) nPR) nPA) nPN)))) (a8 50 l5 (ab (aj (a9 (a7 nPj nPG)) (a9 (a7 nPu nPH))))))))) (a8 59 (a8 55 (a8 53 (a8 52 ql (ab nPF1)) (a8 54 n9 qi)) (a8 57 (a8 56 (ab tk) (ab (aj (a9 sS) (a9 (a7 nPT nPQ))))) (a8 58 (ab (aj (a9 (a7 (a7 (a7 nPB (ai (6) 5)) nPX) nPc)) (a9 (a7 (a7 (ai (-6) 5) nPR) nPi)))) (ab (aj (a9 (a7 nPu nPk)) (a9 (a7 nPj nPf))))))) (a8 63 (a8 61 (a8 60 jA (ab (aj (a9 (a7 nPe nPc)) (a9 (a7 nPt nPi))))) (a8 62 (ab _K) m_)) (a8 65 (a8 64 (ab _L) (ab zN)) (a8 66 (ab (aj (a9 (a7 (ao 15) nPG)) (a9 (a7 yW nPH)))) (a8 67 (ab (aj (a9 (a7 l8 nPk)) (a9 (a7 jL nPf)))) (ab (aj (a9 (a7 (ao 12) nPU)) (a9 (a7 xm nPZ))))))))))
private def bKQ:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 7 1 1
private theorem s2 (c:Int.Internal.Linear.Context) (h:present c nx):False:=
 sumFalse c nx
  (bKQ 0x292d31302b2f2e33628d9563a31364dc228c91430ff93e0fbe4838e4e0a400619ca867ef8fd00af80fe475d47091c91da0a2082c0bc08ea5e4ee0eee4580e8c4d6a3a0810020a72c21fc14234160cf81fec82aa42130c7e1e3f1b848252f1b058c4a4e82380082249875f0da805f9a3f017e05b8a17ade0b9ae230000e89a4bbe0505c1730bb65b16202cc728217a1012ff34000379ebc9c1d8eb910800409c7849e307c460439614191114118315e70ce24353c62014472816ff60ac06f3b17e5508698478445058292c2d901478cac286000721ca86fe33d9c3f04c120134674c2e8e3c0ba60ce85334410160014492819fc3fc258743111139123325824be1ed80e2004293c385000721ca869ec8ccd0bd78df93416b053524032119f4e22324204b20412001c872818fb53610c13c8e4f8dfd9ed10c10acd189e1108c7c10b8180888da260a080821cb079edc4f783e3df76442aa4646a380234f042e060222968227880290020872c1cfbb393f16f13f15f17775f27097c179e01c5a09f0ff071e857ce036480378007224a87fef4df24203dd009e4d042004318200c071a10790ea993dfe516d03162992027ffb35902c00511c8853ef44524776abf35f2636442aa464421065630f0025f362218ac250020872a1d7a86d6c684fcffb2340244a246a40204633e007c4c6402fb000721ca86feecf07c35a61db768a0007e868a22e50b0de0fc650691d0a5494018672a1b78f8e0e427031c5fc180050a80409c683deb805e98ee7e3b88026001f46948ba8b1bc3f1f5a86a3a29a4c018652c1cfb42f5e37e4d05ac14d4900c8467d3888c90812c8104800721ca063ed4d8228083b9e327ecfbd0941f73f40e94103a200538c30122bbe048a7112374c729101c202ce72e267b74faf1a7d91e8482398820d06b160045af021380c023a320cc4c440a000929cb87fee040118205980140afa28644e0186b120f7b93a0a05ec1e2fc91be81215e4b8a74e8950c5fa62c4cdaa5c00619cb06bea1e1643fb5f2227f400463f3e7e9622f062cf6606231ae78360020872c1d79d22a01bd009cb422010026c08030146841e58b0b2c0b625f011c91604c01025180f7c808e7023c20fd1441458d8880409c603fe2e4e05702523005e02390ac4010271a0ffda1ac380102c201be8312149044053a0b4824409014ea82e1e06588e007ef1f01628028612810400104724147ac099c90a4a4c54e709af811d48114b6882c00409ca053eb4b9333b188a2933847e023cd324010271c0ffb037320245a3c005051046044dcafc799898c8182818e9a01880721cb86ff686b0e0040b0806fa0b4824409014e4d)
  h (by decide +kernel)
theorem kLS
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (mm:Mid72 i k r e w g a M)
 (fct:a+M=2*fer+sy)
 (ferLo:-i<=fer)
 (ferPar:fer%2=e)
 (ferHi:fer<=r)
 (syLo:0<=sy)
 (syHi:sy<=1)
 (contact1:M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)<=2*r-e-a)
 (contact2:(M-w)%2=0) :
 0<=4*k+8*r-6*e-5*w-g+12*i-11*v+a-(a%2)+(4*D)+2*(g-g%16)+6*(if 0<g then e else 0)-3*M:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f3:0<=e:=by clear * - en;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=i+k:=by clear * - ki;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f12:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f13:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=(-2)*(a/2)+a:=by clear * -;omega
  have f19:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f20:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f21:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f22:0<=15+(16)*(g/16)+(-g):=by clear * -;omega
  have f23:0<=g:=by clear * - g0;omega
  have f24:0<=(-g):=by clear * - g0;omega
  have f25:0<=i+r+(-w):=by clear * - wi;omega
  have f26:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f27:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f28:0<=M+i:=by clear * - mr;omega
  have f29:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f30:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f31:0<=fer+i:=by clear * - ferLo;omega
  have f32:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f33:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f34:0<=(-fer)+r:=by clear * - ferHi;omega
  have f35:0<=sy:=by clear * - syLo;omega
  have f36:0<=1+(-sy):=by clear * - syHi;omega
  have f37:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f38:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f39:0<=((r-fer)/2)+(-2)*(((r-fer)/2)/2):=by clear * -;omega
  have f40:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f41:0<=M+(-2)*((M-w)/2)+(-w):=by clear * -;omega
  have f42:0<=(-2)*(((r-fer)/2)/2)+(-M)+(-e)+(-fer)+g+(2)*r+(-w):=by clear * - contact1;omega
  have f43:0<=(-M)+(2)*((M-w)/2)+w:=by clear * - contact2;omega
  have f44:0<=(-1)+(-2)*(a/2)+(-4)*D+(3)*M+(-32)*(g/16)+(6)*e+g+(-12)*i+(-4)*k+(-8)*r+(11)*v+(5)*w:=by clear * - bad g0;omega
  have f45:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f46:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f47:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f48:(0<=(-1)+(-(((r-fer)/2)/2))\/0<=(((r-fer)/2)/2)):=by clear * -;omega
  have f49:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  have f50:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f51:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f52:(0<=(-((r-fer)/2))\/0<=(-1)+((r-fer)/2)):=by clear * -;omega
  have f53:(0<=1+(-r)\/0<=(-2)+r):=by clear * -;omega
  have f54:(0<=(-fer)\/0<=(-1)+fer):=by clear * -;omega
  have f55:(0<=(-1)+(-((M-w)/2))\/0<=((M-w)/2)):=by clear * -;omega
  have f56:(0<=(-1)+M+((r-e)/2)+e+(-2)*fer+(-3)*i+(-2)*k+(-r)+(3)*v+w\/0<=(-M)+(-((r-e)/2))+(-e)+(2)*fer+(3)*i+(2)*k+r+(-3)*v+(-w)):=by clear * -;omega
  have f57:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f58:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f59:(0<=(-2)+(-w)\/0<=1+w):=by clear * -;omega
  have f60:(0<=D+(-M)+(6)*(g/16)+(-e)+i+r+(-2)*v+(-w)\/0<=(-1)+(-D)+M+(-6)*(g/16)+e+(-i)+(-r)+(2)*v+w):=by clear * -;omega
  have f61:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f62:(0<=(-2)+(-2)*(u/4)+(-(z/8))+(-i)+u\/0<=1+(2)*(u/4)+(z/8)+i+(-u)):=by clear * -;omega
  have f63:(0<=(-2)+(-2)*((e-u)/4)+(z/8)+(-i)+(-r)+(-u)+w\/0<=1+(2)*((e-u)/4)+(-(z/8))+i+r+u+(-w)):=by clear * -;omega
  have f64:(0<=(-1)+(a/2)+D+(3)*(g/16)+(-2)*((e-u)/4)+(z/8)+(-e)+(-fer)+i+k+(-u)+(-v)\/0<=(-(a/2))+(-D)+(-3)*(g/16)+(2)*((e-u)/4)+(-(z/8))+e+fer+(-i)+(-k)+u+v):=by clear * -;omega
  have f65:(0<=(-1)+(2)*(g/16)+(-2)*((e-u)/4)+(u/2)+(-u)\/0<=(-2)*(g/16)+(2)*((e-u)/4)+(-(u/2))+u):=by clear * -;omega
  have f66:(0<=(-1)+(g/16)+(-((e-u)/4))+(u/4)+(-(u/2))\/0<=(-(g/16))+((e-u)/4)+(-(u/4))+(u/2)):=by clear * -;omega
  have f67:(0<=(u/2)+(z/8)+(-u)\/0<=(-1)+(-(u/2))+(-(z/8))+u):=by clear * -;omega
  have f68:(0<=3+(-((M-w)/2))\/0<=(-4)+((M-w)/2)):=by clear * -;omega
  have f69:(0<=(u/2)+(-(z/8))\/0<=(-1)+(-(u/2))+(z/8)):=by clear * -;omega
  exact rL (a8 13 (a8 6 (a8 3 (a8 1 (ab (a/2)) (a8 2 (ab ((r-fer)/2)) (ab (((r-fer)/2)/2)))) (a8 4 (ab D) (a8 5 (ab (fer/2)) (ab M)))) (a8 9 (a8 7 (ab ((M-w)/2)) (a8 8 (ab (g/16)) (ab ((r-e)/2)))) (a8 11 (a8 10 (ab ((e-u)/4)) (ab (u/4))) (a8 12 (ab (u/2)) (ab (z/8)))))) (a8 19 (a8 16 (a8 14 (ab a) (a8 15 (ab b) (ab e))) (a8 17 (ab fer) (a8 18 (ab g) (ab i)))) (a8 22 (a8 20 (ab k) (a8 21 (ab r) (ab sy))) (a8 24 (a8 23 (ab u) (ab v)) (a8 25 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨f41,f42⟩⟩⟩,⟨⟨⟨f43,f44⟩,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩⟩,⟨⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,⟨f59,f60⟩⟩⟩⟩,⟨⟨⟨f61,f62⟩,⟨f63,f64⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=e:=by clear * - en;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f14:0<=1+D:=by clear * - lo;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f19:0<=(-8)+g:=by clear * - ge gd;omega
  have f20:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f21:0<=(-z):=by clear * - zz;omega
  have f22:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f23:0<=(-g)+r:=by clear * - far;omega
  have f24:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have f25:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f26:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f27:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f28:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f29:0<=(-fer)+r:=by clear * - ferHi;omega
  have f30:0<=sy:=by clear * - syLo;omega
  have f31:0<=1+(-sy):=by clear * - syHi;omega
  have f32:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f33:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f34:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f35:0<=(-2)*(((r-fer)/2)/2)+(-M)+(-e)+(-fer)+g+(2)*r+(-w):=by clear * - contact1;omega
  have f36:0<=(-1)+(-2)*(a/2)+(-4)*D+(3)*M+(-32)*(g/16)+g+(-12)*i+(-4)*k+(-8)*r+(11)*v+(5)*w:=by clear * - bad ge;omega
  have f37:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f38:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f39:(0<=2+(-(fer/2))\/0<=(-3)+(fer/2)):=by clear * -;omega
  have f40:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f41:(0<=6+(-k)\/0<=(-7)+k):=by clear * -;omega
  have f42:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f43:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have f44:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f45:(0<=(-2)+(-u)\/0<=1+u):=by clear * -;omega
  have f46:(0<=7+(-fer)\/0<=(-8)+fer):=by clear * -;omega
  have f47:(0<=(-1)+(-(((r-fer)/2)/2))\/0<=(((r-fer)/2)/2)):=by clear * -;omega
  have f48:(0<=13+(-M)\/0<=(-14)+M):=by clear * -;omega
  have f49:(0<=(-((r-fer)/2))\/0<=(-1)+((r-fer)/2)):=by clear * -;omega
  have f50:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f51:(0<=9+(-g)\/0<=(-10)+g):=by clear * -;omega
  have f52:(0<=(a/2)+(2)*D+(fer/2)+(-M)+(16)*(g/16)+(-g)+(6)*i+(2)*k+(3)*r+(-5)*v+(-2)*w\/0<=(-1)+(-(a/2))+(-2)*D+(-(fer/2))+M+(-16)*(g/16)+g+(-6)*i+(-2)*k+(-3)*r+(5)*v+(2)*w):=by clear * -;omega
  have f53:(0<=8+(-r)\/0<=(-9)+r):=by clear * -;omega
  have f54:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  exact rY (a8 11 (a8 5 (a8 2 (a8 1 (ab (a/2)) (ab ((r-fer)/2))) (a8 3 (ab (((r-fer)/2)/2)) (a8 4 (ab D) (ab (fer/2))))) (a8 8 (a8 6 (ab (g/8)) (a8 7 (ab M) (ab (g/16)))) (a8 9 (ab ((r-e)/2)) (a8 10 (ab (u/2)) (ab a))))) (a8 17 (a8 14 (a8 12 (ab b) (a8 13 (ab e) (ab fer))) (a8 15 (ab g) (a8 16 (ab i) (ab k)))) (a8 20 (a8 18 (ab r) (a8 19 (ab sy) (ab u))) (a8 21 (ab v) (a8 22 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,f33⟩⟩⟩,⟨⟨f34,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩⟩,⟨⟨⟨f41,⟨f42,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=e:=by clear * - en;omega
  have f4:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f5:0<=a:=by clear * - an;omega
  have f6:0<=z:=by clear * - zn;omega
  have f7:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f8:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f9:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f10:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f11:0<=1+(2)*(n/2)+(-n):=by clear * -;omega
  have f12:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f13:0<=(-8)+g:=by clear * - ge gd;omega
  have f14:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f15:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f16:0<=u:=by clear * - near;omega
  have f17:0<=(-u):=by clear * - near;omega
  have f18:0<=(-1)+n:=by clear * - near;omega
  have f19:(0<=(-a)+(-2)*g+(4)*n+r+w\/0<=(-2)*g+i+(8)*n+r):=by clear * - near;omega
  have f20:0<=D+(-2)*(n/2):=by clear * - near;omega
  have f21:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f22:0<=(-fer)+r:=by clear * - ferHi;omega
  have f23:0<=1+(-sy):=by clear * - syHi;omega
  have f24:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f25:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f26:0<=M+(-2)*((M-w)/2)+(-w):=by clear * -;omega
  have f27:0<=(-2)*(((r-fer)/2)/2)+(-M)+(-e)+(-fer)+g+(2)*r+(-w):=by clear * - contact1;omega
  have f28:0<=(-M)+(2)*((M-w)/2)+w:=by clear * - contact2;omega
  have f29:0<=(-1)+(-2)*(a/2)+(-4)*D+(3)*M+(-32)*(g/16)+g+(-12)*i+(-4)*k+(-8)*r+(11)*v+(5)*w:=by clear * - bad ge;omega
  have f30:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f31:(0<=2+(-D)\/0<=(-3)+D):=by clear * -;omega
  have f32:(0<=(-1)+(-((r-fer)/2))\/0<=((r-fer)/2)):=by clear * -;omega
  have f33:(0<=(-1)+(-(((r-fer)/2)/2))\/0<=(((r-fer)/2)/2)):=by clear * -;omega
  have f34:(0<=1+(-((M-w)/2))\/0<=(-2)+((M-w)/2)):=by clear * -;omega
  have f35:(0<=2+(-fer)\/0<=(-3)+fer):=by clear * -;omega
  have f36:(0<=2+(-n)\/0<=(-3)+n):=by clear * -;omega
  have f37:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have f38:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f39:(0<=(-(n/2))\/0<=(-1)+(n/2)):=by clear * -;omega
  have f40:(0<=7+(-r)\/0<=(-8)+r):=by clear * -;omega
  have f41:(0<=6+(-M)\/0<=(-7)+M):=by clear * -;omega
  have f42:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  have f43:(0<=4+(-((M-w)/2))+(-w)\/0<=(-5)+((M-w)/2)+w):=by clear * -;omega
  have f44:(0<=(-z)\/0<=(-1)+z):=by clear * -;omega
  have f45:(0<=6+(((r-fer)/2)/2)+D+(-4)*(g/8)+(8)*(g/16)+(-g)+(3)*i+k+r+(-3)*v+(-w)\/0<=(-7)+(-(((r-fer)/2)/2))+(-D)+(4)*(g/8)+(-8)*(g/16)+g+(-3)*i+(-k)+(-r)+(3)*v+w):=by clear * -;omega
  have f46:(0<=3+(-((M-w)/2))\/0<=(-4)+((M-w)/2)):=by clear * -;omega
  have f47:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f48:(0<=4+(-r)\/0<=(-5)+r):=by clear * -;omega
  have f49:(0<=1+(-v)\/0<=(-2)+v):=by clear * -;omega
  have f50:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f51:(0<=(-(g/8))+(-((M-w)/2))+(n/2)+(4)*(g/16)+(2)*i+k+r+(-u)+(-v)+(-w)\/0<=(-1)+(g/8)+((M-w)/2)+(-(n/2))+(-4)*(g/16)+(-2)*i+(-k)+(-r)+u+v+w):=by clear * -;omega
  have f52:(0<=(-1)+((M-w)/2)+(-fer)+(-i)+(-k)+(2)*v+w\/0<=(-((M-w)/2))+fer+i+k+(-2)*v+(-w)):=by clear * -;omega
  exact s1 (a8 11 (a8 5 (a8 2 (a8 1 (ab (a/2)) (ab ((r-fer)/2))) (a8 3 (ab (((r-fer)/2)/2)) (a8 4 (ab D) (ab (g/8))))) (a8 8 (a8 6 (ab M) (a8 7 (ab ((M-w)/2)) (ab (n/2)))) (a8 9 (ab (g/16)) (a8 10 (ab a) (ab b))))) (a8 17 (a8 14 (a8 12 (ab e) (a8 13 (ab fer) (ab g))) (a8 15 (ab i) (a8 16 (ab k) (ab n)))) (a8 20 (a8 18 (ab r) (a8 19 (ab sy) (ab u))) (a8 21 (ab v) (a8 22 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=e:=by clear * - en;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f19:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f20:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f21:0<=(-z):=by clear * - zz;omega
  have f22:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f23:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f24:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f25:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f26:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f27:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f28:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f29:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f30:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f31:0<=sy:=by clear * - syLo;omega
  have f32:0<=1+(-sy):=by clear * - syHi;omega
  have f33:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f34:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f35:0<=((r-fer)/2)+(-2)*(((r-fer)/2)/2):=by clear * -;omega
  have f36:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f37:0<=M+(-2)*((M-w)/2)+(-w):=by clear * -;omega
  have f38:0<=(-2)*(((r-fer)/2)/2)+(-M)+(-e)+(-fer)+g+(2)*r+(-w):=by clear * - contact1;omega
  have f39:0<=(-M)+(2)*((M-w)/2)+w:=by clear * - contact2;omega
  have f40:0<=(-1)+(-2)*(a/2)+(-4)*D+(3)*M+(-32)*(g/16)+g+(-12)*i+(-4)*k+(-8)*r+(11)*v+(5)*w:=by clear * - bad ge;omega
  have f41:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have f42:(0<=1+(-((r-fer)/2))\/0<=(-2)+((r-fer)/2)):=by clear * -;omega
  have f43:(0<=(-(((r-fer)/2)/2))\/0<=(-1)+(((r-fer)/2)/2)):=by clear * -;omega
  have f44:(0<=4+(-((r-e)/2))\/0<=(-5)+((r-e)/2)):=by clear * -;omega
  have f45:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f46:(0<=2+(-(fer/2))\/0<=(-3)+(fer/2)):=by clear * -;omega
  have f47:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f48:(0<=(-1)+(-((r-fer)/2))+(-(fer/2))+(-((r-e)/2))+(-e)+r\/0<=((r-fer)/2)+(fer/2)+((r-e)/2)+e+(-r)):=by clear * -;omega
  have f49:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f50:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have f51:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f52:(0<=2+(-((r-fer)/2))\/0<=(-3)+((r-fer)/2)):=by clear * -;omega
  have f53:(0<=(-(fer/2))\/0<=(-1)+(fer/2)):=by clear * -;omega
  have f54:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f55:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f56:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have f57:(0<=(-1)+(6)*(g/8)+(-((r-e)/2))+(-u)\/0<=(-6)*(g/8)+((r-e)/2)+u):=by clear * -;omega
  have f58:(0<=(-4)+(-((M-w)/2))\/0<=3+((M-w)/2)):=by clear * -;omega
  have f59:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f60:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f61:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f62:(0<=1+(-(((r-fer)/2)/2))\/0<=(-2)+(((r-fer)/2)/2)):=by clear * -;omega
  have f63:(0<=4+(-((r-fer)/2))\/0<=(-5)+((r-fer)/2)):=by clear * -;omega
  have f64:(0<=1+(-(g/16))\/0<=(-2)+(g/16)):=by clear * -;omega
  have f65:(0<=15+(-k)\/0<=(-16)+k):=by clear * -;omega
  have f66:(0<=(-10)+(-((M-w)/2))\/0<=9+((M-w)/2)):=by clear * -;omega
  have f67:(0<=12+(-M)\/0<=(-13)+M):=by clear * -;omega
  exact s2 (a8 12 (a8 6 (a8 3 (a8 1 (ab (a/2)) (a8 2 (ab ((r-fer)/2)) (ab (((r-fer)/2)/2)))) (a8 4 (ab D) (a8 5 (ab (fer/2)) (ab (g/8))))) (a8 9 (a8 7 (ab M) (a8 8 (ab ((M-w)/2)) (ab (g/16)))) (a8 10 (ab ((r-e)/2)) (a8 11 (ab (u/2)) (ab a))))) (a8 18 (a8 15 (a8 13 (ab b) (a8 14 (ab e) (ab fer))) (a8 16 (ab g) (a8 17 (ab i) (ab k)))) (a8 21 (a8 19 (ab r) (a8 20 (ab sy) (ab u))) (a8 22 (ab v) (a8 23 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨f27,f28⟩⟩,⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f34,f35⟩,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩,⟨⟨⟨f42,f43⟩,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,⟨f49,f50⟩⟩⟩⟩⟩,⟨⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩,⟨⟨⟨f59,f60⟩,⟨f61,f62⟩⟩,⟨⟨f63,f64⟩,⟨f65,⟨f66,f67⟩⟩⟩⟩⟩⟩⟩
private def nB:=a8 50 (a8 25 (a8 12 (a8 6 (a8 3 (a8 1 pj (a8 2 j3 (ab (a9 (a7 nPF nPi))))) (a8 4 (ab (a9 fh)) (a8 5 (ab (a9 (a7 (a7 nPL nPc) nP4))) hE))) (a8 9 (a8 7 (ab (a9 (a7 nPL nPG))) (a8 8 (ab (a9 (a7 (a7 pu nPG) hI))) (ab (a9 (a7 (a7 i6 nPH) i8))))) (a8 10 tQ (a8 11 (ab (a9 (a7 nPi nPg))) (ab (a9 (a7 (a7 (a7 (a7 nPF (ai (3) 20)) (ai (2) 21)) (ai (-4) 28)) ja))))))) (a8 18 (a8 15 (a8 13 gy (a8 14 (ab (a9 (aO 30))) (ab (a9 (a7 (ai (-8) 12) (aO 30)))))) (a8 16 (ab (a9 (a7 (ai (8) 12) (aV 30)))) (a8 17 (ab (a9 (a7 (a7 (a7 (a7 nPh hI) (ai (4) 27)) ja) (aV 30)))) (ab (a9 (a7 (a7 (a7 (a7 nPg i8) (ai (-4) 27)) (aO 29)) (aO 30))))))) (a8 21 (a8 19 qA (a8 20 (ab (a9 (a7 yc hJ))) (ab (a9 (a7 i7 hJ))))) (a8 23 (a8 22 (ab (a9 (a7 ye gN))) _B) (a8 24 _C (ab (a9 (a7 jQ hJ)))))))) (a8 37 (a8 31 (a8 28 (a8 26 (ab (a9 (a7 ty gN))) (a8 27 (ab (a9 (a7 (a7 (ao 15) (ai (16) 7)) nPm))) j6)) (a8 29 (ab pJ) (a8 30 (ab (a9 (a7 (a7 nPi hI) ja))) (ab (a9 (a7 (a7 (ai (-4) 9) nPH) gN)))))) (a8 34 (a8 32 (ab (a9 (a7 (a7 (a7 nPj (ai (4) 9)) nPG) hJ))) (a8 33 (ab (a9 (a7 nPp nPi))) jC)) (a8 35 pC (a8 36 (ab (a9 nPy)) qB)))) (a8 43 (a8 40 (a8 38 (ab (a9 (a7 (a7 (a7 nPp nPA) pW) i9))) (a8 39 (ab (a9 (a7 (a7 (a7 nPn nPE) n6) hK))) (ab (a9 (a7 (a7 nP0 nPG) nPO))))) (a8 41 (ab (a9 (a7 (a7 nP6 nPH) nPN))) (a8 42 (ab (a9 (a7 nPN hI))) (ab (a9 hK))))) (a8 46 (a8 44 (ab (a9 (a7 nPL i9))) (a8 45 (ab (a9 (a7 (a7 qs nPN) hI))) (ab (a9 (a7 (a7 na nPO) i8))))) (a8 48 (a8 47 tD nP8) (a8 49 (ab (a9 (a7 (a7 sR qm) (aO 29)))) (ab (a9 (a7 T_ ja))))))))) (a8 75 (a8 62 (a8 56 (a8 53 (a8 51 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 _M (ai (-113888) 7)) (ai (4356) 14)) (ai (-1636) 15)) (ai (-8791) 16)) (ai (15905) 17)) (ai (6077) 19)) (ai (-67175) 20)) (ai (-31262) 21)) (ai (-3687) 22)) (ai (-1201) 23)) (ai (-6722) 24)) (ai (-16234) 25)) (ai (62481) 28)) (ai (23567) 29)) (ai (-2) 30)))) (a8 52 (ab (aj (a9 (aV 30)) (a9 (a7 nPB (aO 30))))) _D)) (a8 54 n5 (a8 55 nPq (ab (aj (a9 (a7 nPt gN)) (a9 (a7 nPe hJ))))))) (a8 59 (a8 57 (ab nPFn) (a8 58 (ab zB) l5)) (a8 60 (ab (aj (a9 (a7 (a7 xp nPN) nPc)) (a9 (a7 (a7 (aV 0) nPO) nPi)))) (a8 61 _G _x)))) (a8 68 (a8 65 (a8 63 (ab zD) (a8 64 (ab (aj (a9 (a7 nPu ja)) (a9 (a7 nPj (aO 29))))) qp)) (a8 66 (ab (aj (a9 (a7 (a7 (a7 z0 xf) nPh) fh)) (a9 (a7 (a7 (a7 nPp pZ) nPg) nP4)))) (a8 67 n9 (ab (aj (a9 (a7 (a7 (a7 sT (ai (-3) 20)) (ai (-2) 21)) (ai (2) 28))) (a9 (a7 (a7 (a7 nPZ (ai (3) 20)) (ai (2) 21)) (ai (-2) 28)))))))) (a8 71 (a8 69 (ab (aj (a9 (a7 (a7 (a7 nPB xf) nPh) fh)) (a9 (a7 (a7 pZ nPg) nP4)))) (a8 70 (ab (aj (a9 yj) (a9 hJ))) (ab (aj (a9 (a7 nPT nPU)) (a9 (a7 nPL nPZ)))))) (a8 73 (a8 72 _d (ab (aj (a9 nP4) (a9 (a7 nPB fh))))) (a8 74 (ab zG) i_))))) (a8 87 (a8 81 (a8 78 (a8 76 (ab (aj (a9 (a7 nPB nPh)) (a9 nPg))) (a8 77 jB (ab _K))) (a8 79 (ab (aj (a9 (a7 nPB nPI)) (a9 nPD))) (a8 80 (ab (aj (a9 (a7 (a7 nPc nPh) (ai (3) 27))) (a9 (a7 (a7 xj nPg) (ai (-3) 27))))) (ab _N)))) (a8 84 (a8 82 jA (a8 83 (ab (aj (a9 (a7 nPj i8)) (a9 (a7 nPu hI)))) (ab (aj (a9 (a7 nPt nPU)) (a9 (a7 nPe nPZ)))))) (a8 85 (ab (aj (a9 (a7 (a7 nPe nPa) nPG)) (a9 (a7 (a7 nPt nPY) nPH)))) (a8 86 (ab (aj sN (a9 (a7 nPT nPK)))) l9)))) (a8 93 (a8 90 (a8 88 jG (a8 89 (ab (aj (a9 (a7 nPT ja)) (a9 (a7 nPL (aO 29))))) jJ)) (a8 91 (ab (aj (a9 (a7 nPe gN)) (a9 (a7 nPt hJ)))) (a8 92 (ab (aj (a9 (a7 (a7 nPc nPh) fh)) (a9 (a7 (a7 xj nPg) nP4)))) (ab _F)))) (a8 96 (a8 94 (ab (aj (a9 (a7 nPw gN)) (a9 (a7 nP1 hJ)))) (a8 95 (ab (aj (a9 (a7 nPe nPd)) (a9 (a7 nPt nPQ)))) t8)) (a8 98 (a8 97 (ab (aj (a9 (a7 nPT nPX)) (a9 (a7 nPL nPR)))) qe) (a8 99 (ab tN) (ab (aj (a9 (a7 nPe nPh)) (a9 (a7 nPt nPg))))))))))
private def bKR:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 15 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 1 2
private theorem s3 (c:Int.Internal.Linear.Context) (h:present c nB):False:=
 sumFalse c nB
  (WD 51 (bKR 0x686a7ed3f80000cc60cc601792c069043998044ad0cc64fda7c4101bcd4aae004c5ef3a1fb4e0fdae2ab872901007b007a77914817ccba0055a94024d2971e0ed8dce0e4ecf0f50d151d015128205f3013f31f902af00dfbcdfe912b9004d000060663c0cc7a998f2663e2663c0961869070733602256efe4005ef34331e6055c0bd3bc005551e8216205f20a37060b0008181cf004de7364b1c817ce4a757c80abd74eae1de6ff2fccf1002680000c0331e0198f3d3ab8c4b0c0d20e0399b044ad80663c4f90005ef3400ab80bd3bc00154be8203817c022158a58000409c12648e3c49978bde7dac92790cf00964931de6fe46e82c97ba800008066380663856493896493712c2069060399a0895a0198e2214da0bde505ef3c57bc971300889329de9d1405808127a4d12277c94909ea084a840d180be0260007a663c023ef37e912a600003318198d4cc64cc71331812c034820e660112b5fc082f7886633003817bae0002a3d0db103441470705813030398022d39b220ee52670f6781e86eebde7a663d1bcdf9225460000198c06632998c4cc70998c04b0069040e6600895a65c1085ef08663197bce20014729034b30bd04231030c4d1a0045a936451e32a136677300f00331f9bcdf90557660000cc7c0258403483007334044ad30c4f402f7981c05eeb80251e86cc4d9903276d0581301b4ec008992587238b20670f6781e86eebde78331d9bcdf9557460000198d84b0069040e6600895a655ac85ef105ef3880051640089f7e2f4108c40c319aa80116a4b0ea7a22f79c00073ae4412068f379bf2557460000066304d98b12c00d2080e66044ac09b305fb5817bc500025f4349f10056fb158121022e4951b4f394950a283a0820840008c0080d100b9e09468200081a100e393a9821ecf23d0dc0cc6755d95b96f0aae80676f37f800012ab94aae255744aae012c01a41039982256319afe17bc42ab8d6e5b9000402bd18427a084a2062844bc01271cd1147a4a6b8218fdac10f6791e86e0605bbaaecadcb780dede6ff00000335fc155ca55712aba2557009600d2081ccc112b22f7885571adcb720008057a3084f4109440c56f578024e39a22cea92a1de010840e08b01480080b180e1dca4043d9e47a1b822518557756e5bc06f6f37f80000aae05572aab8aaba2aae0258069041ccc0112b58b82117bc45571adcb7200100ae146149e8213103144d1a00934e68893a14dbd995e3f20011cdbc06fa6d3f467044803dc80020265604cad4995926571265603848276282b340ce0891cd90995991cdba7bfe4f81446b1658803d82798828c8204856c01379cd9267e66a0820b58ba5030501006058a06ce331e2817c85ef3c047148b66f37e912a57ba00000198c0cc6a66326638998c09601a41073300895acae4d17bc4331997bce6f78bca4418ac62e800b2a10045a734411da3a5c04f1ca4e47a1da61c025bcdfa6717ac000066303318072933ca4468e96c9601a4107330044ad066321703a2f78013c5ef3c000b3c38d27a084c40c80934e60833c81367f82f79f08536864147bcdf955742ae4d85ee800000198c0663592c01a4103998022568198c77bc417bce37bc29cf2e65726916d82462c788116a4b8f478c98bdd7a3e0065a2532779bf905577126b9620800cc7e012c300d20e00e66c044ad9862c900bde70784328f3e93135ca017675057ec80da29002464961d8f24369d82f4e817bcf8198f66f37f255761d77a05eea000020198ec12c2069060399a0895a3f0dc05ef282f79e2bde4b89806d77811988901602049e92c3c1e6a79d0ce2c6891361905ef3c0cc766f37e4aae8c00000cc6c12c00d2080e66044ac45ef105ef397ed22fdac2b2013e2020a78027b7c008b92546f3984cd59740000202c30247a0e4a3f244001ff711430dc41006148d080f252c2916894bb20817c82f79fbbcdf9557457ba0000006630198d64b0069040e6600895a0663115c9a17bc417bce37bc2f29083e20a2e802045a92c399e8201f7512c0184e14113e24eb47940f84080202c402a7423911482a029f10fda7c0ab528198f4ef37f25576300020198ec12c2069060399a0895a45ef292f79e3fb4c5fb5c2b2040ee607f10435e98429e42049e928371cf86500cc7d00a55ef37e3c42abb27ed79000331c067025840690601ccd02256c0bde4047702f75c0a956b2062c943f6bd225442982200890e58733e47a8050080102c302077e86888a8ebde7e6663e533f7b848defc9bcdfe4aaee3000300cc7b04b0c0d20e0399b044ad8891bde092c005ef340bde7c8cb24465a21da800c0be1e59c014eae00290496200e8472229054053dfb4f8156a50331e5f8823de6fe4aaec600040331d825840d20c07334112b48bde525ef3c7f698bf6b8564081dcc16bd30853c84093d2506e3b4019f80c01000202430267c8f500a010020586040ff0a83f1063de6ff255771800180663c0331eb12c30348380e66c112b60198f1af79a4bde7d0001c3e8200005507ed39ec000048e0a004e0928391c81a7f8de6feaaea081a300000cc60cc601792c069043998022568663040d3e8803d97bc009c2f79c081a700bf29001718a5d040be65d00156a5009b4a587b3de20a4aa000102c30207ff401a0081583034e83821b9054053e77912aba1f10780000cc60cc601792c0690439980895a198c0f88200f2080de6803e5ef3a3f69c3f6bbca40803d805d02f99740156a5008b4a58743a0d882e40c014f41570160020384038e59) (WD 54 (WS 13 3 0x41b105c818) (WD 67 (jI 132486 0xc8f500a01) (WD 57 (jI 529795 0xff401a) (WD 52 (jI 131972 0x4157016) (WD 65 (jI 2286741 0x331c27c2abef37e4aae84f88300004000000663609600690407330225601f0aa6bde24bde762ad543162002901f880a44a6853aa0) (WD 71 (jI 2556822 0xf855eccc7c027ef37fa55771205f30f864000060331e019c4b0c1a41c0e66c2256d17bcd8f855d17bcf97c2a4da80049602817c07706496700a7570) (WD 68 (jI 2245782 0xf11f0ca00cc7cef37e4155d89f1062000331f0096100d20c01ccd0112b502f7987017bae0252ad64062c9000a5447c4152254414c110) (WD 58 (bKR 0x3c4c17bcfa00aa7de6fe4aaec240a8c0001800008066380663ac4b081a4180e66822568063889f15017bc8087f9f21c0a803b98257ea053ab00127a4a8ea7ae150ffa286060040586048f643f6bf9fda7e04b956a50663c027ef37f4aaecc00080cc700ce25841a4181ccd0895a8bde59fb4fa2f79e7f698fed7259020ee60fe208d7a6214f22049e72c3e9c40b210cc20780cbd51fb5fc087156a50663c023fed3f86f37f4aaecc00080cc700ce25841a4181ccd0895a8bde48fda7f0bde79fda63fb5c964083b983f88235e98853c881379cb0fc794a840d1809f98f00de01f2de6fd2254c00006630331a998c998e26630258069041ccc0225690038fc082f78866342f79c000547a1b62068828dcd009845813030398022d39b220f48f88312f44e800f6ef37e4aae8c00000cc60198d625801a4101ccc08958033189f0202f788001c05eeb800025f4345f10100260d8120a7540045c92e3b9e7b94820f437717bcfa87b3f2379bf2aae8c000033180cc6b25803482073300112b40cc6021ecf10b8210bde202f79c4002b1a28d01e82118818486714009b525c7f3d74c2f79e71e7008e026a007e5bcdfd238e240aac800206638198ea63c931e6263c812c21a418399a02256c801e3f1605ef2863ca8006a3cfa588155114920afd903012c01271cd9167b2b418983a2f79e7d0df80e526027e63c043b79bf489530000198c0cc6a66326638998c09601a4107330044ad66b1645ef10cc662f79c8f43b23d0df7290696627a084c40c513468024d39c24cf20214db83e05f28e6de033ccaf1f90001de9b4fd19c11200f72000809958132b526564995c499580e1209d8a0acd03382247364265664736e9eff8be0521ac596200f609e620a32081215b004de7384e1e68bdd74bde7809e40d1acc78a05f203bef37e912a600003318198d4cc64cc71331812c034820e660112b58fdae2f78866332f79c8005794883158c5d001c42e008b4e68853bd492f75d2f79e033e63c0607301ff79bf489512068c80000cc6066353319331c4cc604b00d2083998044ad7f020bde2198ccbde7200151e86d881a221de402611604c81169cd91271c7ba064ac41041ec4083060d881006048e08ce6828e041efe28e6df3f6052995ca745874da7e5006424ea5e2000804cad8384813b140acd019c1091cd904736e483c4283dc43803a62752e63c2e222b40a204de92e421c40d1f3034fc0572916e731e021dbcdfa44a980000cc6066353319331c4cc604b00d208399802256b200f62f788663340d3e440d3910346f948818ac4902f94ba002c6da00934e6c8f3d1591f0cbcccf65d2f79f01bccc7d8ee0dd6f37fa55771205f3200060331e019c4b0c1a41c0e66c2256c5dc1897bcd933d963e150be1916d40024b0140be2cb38053ab801381cc114781a3ee17bce053e069fc8de6fcaaba300000cc60331ac9600d2081ccc0044ad03318081a7c4401ec2f78a081a71081a33e521462974040be497400156a50026d49720cf3564fdafc67791cb8c4818f6ae7c41c9bcdf92aba30000033180663589600690407330225600cc60f8804bde193bc890bde71fda43fb589ca433b4222e802049c930401cf1c041ea42404043c0185a20183d8480a9341e78ca408030a430287b2fdafc67791f0af4d3a754066398f8839379bf2557460000066360960069040733022560fc4025ef0c9de4485ef38fed21fdac4b2000499fc0a781024e4971f0e3553fd829d5a0817c80bde7d52ecf91bcdf9557460000198c0663592c01a410399800895a0663014bb388aa1385ef1017bce21aaa621aa9e7ca4290d929ae80204da930439c70936bd8fa0b817c89959002f8a9b4fca00c84be43c40010099580995ac709027628159a033820400b8a39b248e6dc0002959858c5f21c41fc0046535009bd25c813cb404d40d1aec24e037807c9bcdfa7b69ec00006630331a1d8494ec24c9d84924b00d20839980225683ca22000e21fb5c5ef14ec24b17bce0002bca448598a4817ca5d0081269cd11271f0280677ed7d803e5bcdfa2a64d8000033180cc627ed79fdac1fb547ed444b0069040e660895826190001c97bc57ed4cbde70000a970433e181cf941603124b0c9022e39b228f589693a08208400e0080d0e0a9eb97bcf1741017baf013c202c4468bf810e6f37e924ded80000cc6066342345f48d17e48d17c92c034820e660044ad04824e83163c5ef148d17d05ef39bde0dee8e2064ba014fc4322c003009b4e709b3fc7df021e1422814d038018030a4603a71f9a09f7f54c5a209318580e88421232322542512100a34930c4e3b) (bKR 0x134ed29016986027a068f401f0de6fd112a600000cc6033189034660681198cad301198c04b0069040e6608958df0205ef0c0070198d0bde70000afa1a88779004c3604860720045c738459eaae0be43f01de76214caf5263e9013c02f85369fa33826000809958132b526564995c499580e1209d8a0acd03382247363002e04cac57c87d11cdb917c7b22f90eaaf720940a9a50248b88409bce709a3d40abd801f816939813e331ffb79bfd2257300060663c0cc78663f1663e4663d0cc7812c30d20e0e66c044addfc800bde68663cc0ab817a77800aa20134c7a0858b49c835a4182c00206073c01379ce93a7a2ac81a70007997bce05fef37e955d3000006630198c02f89600d2081ccc112b00cc64f7f82f7801bc0012f438e069076d8802a1b02829d50022e3961d0f217579803141ff9268c008090a091e63c047cbdd730133b79bf2aae8481a3100000cc60331ac9600d2081ccc0112b40cc62f8102f7880038400251e86cc40d10edb905813014eac008b525c773df633d0dceaba00079c729342f75c0bfef37ec0000198c0663592c01a4103998022568198c45c1085ef10007080051ca4096b162f4108c40c386fe80116a4b8f471f02cc2d51001ec2f75e1235bc2941de6fd0f88310000cc60cc66294496000d20c01ccd0112b43318c2f79800e100252e084c7c4120abd4896191022b4981f0f84f5898cf43b00078198ea1640d0bde702ffbcdf9557460000198d84b0069040e6600895a655aa85ef1a0012d900254618bd04231030e4f220045a92a389cc4de000f0331c03fcbde78314d682903de6fcaaba13f69c40000331b09600d2081ccc0112b52f78d00088ab5531fb4d4894d02b28008b52547138f437e0cc702a30f1ca0aee1640e53521812f6f37e555d180000663612c01a41039980112b445461899f910bde21941588f43b11e86ed64019e82118818519aa80126a4c1107198e2003d85ef3c004ca5d4c7bcdf92aba126ccc400000cc6c12c00d2080e66044ac362780bde1c007100025f434736616c0906d3a0022e4961c8ec58ef180bfaa122204a9c9c8008091c0f9fd0df87a1de3d0dfd0e52705ef3ecc780876f37e912a600003318198d4cc64cc71331812c034820e6600895acd62c8bde2198d47a1d91e86fb948226fec9e8213103144d1a00934e70913fbffc03f3e05f64736fa6578fc8000ef4da7e8ce089007b9000404cac0995a932b24cae24cac070904ec50566819c11239b2132b67bfe2f81486b1658803d82798828c8204856c01379cd92a71ca4c003ccbde767a1dacc78bd04203bef37e912a600003318198d4cc64cc71331812c034820e660112b59703a2f788663008e0015e520937f6e206299538022d39a210e7a1dfc00f00e52698983ecc780876f37e912a600003318198d4cc64cc71331812c034820e6600895acd62c8bde2198cde87791e87647a1bee520d2cc4f41098818a268d0049a738479ed30f814e0cc7f6d31fc1bcdfa44a980000cc606630cc78b31c8cc686630258069041ccc00895ac534ac5ef0cb4c7c198d02f79c05a6390b4c36fdc407c4122d272424c238ebe009b4e70943c0d1aec24c07776124007c379bf50182b0000198c0cc600fdd84964b00d2083998044ad066321fb5c5ef0c00ea5ef38000af2912548b2817ca5d0081169cc0fa72f1052530010020587048f4d58fdaf40a17d19f6c0970f86f37e82abb60000331c55c02f812c20348300e668112b455cc2f7960752f79c0054ae0963f6b9a509a00a48c012045272e3b9e8ad931eacba0d0bde7b2070a04b807e1bcdfd557660008198e0663805f2584348307334044ad8331c896198bde4c00f6000d620725d04493839b85900938e5c7b3f98525ef398a7572cc74007c1bcdf9557427c41880000663612c01a4103998022569852817bc1801cc00129518663e209962922435d88116a4b0e67b090152683cf194810061486050f7074e2f3c68846aede9e821d00f81bcdf9557460000198c0663592c01a41039980112b40cc63bde0c00e274e2e42f79c474e088e9c533bbfa21abb4473979c40c4049a932439df4e602ff25c412800c01852241938e126d7b1f41702f9132b3005f05369f94019097c87880020132b0132b58e1204ec502b34067042473618017291cdb800052b30b18be43883e0008ca6a0137a4b90278b707940ce0f0810061588058e37))))))))))
  h (by decide +kernel)
private def nC:=a8 35 (a8 17 (a8 8 (a8 4 (a8 2 (a8 1 j6 gy) (a8 3 _O (ab (a9 hJ)))) (a8 6 (a8 5 _P (ab (a9 yh))) (a8 7 (ab (a9 _Q)) (ab (a9 _S))))) (a8 12 (a8 10 (a8 9 (ab (a9 _T)) gK) (a8 11 (ab (a9 (aO 29))) _U)) (a8 14 (a8 13 (ab (a9 _V)) (ab (a9 _W))) (a8 15 qA (a8 16 _X _Y))))) (a8 26 (a8 21 (a8 19 (a8 18 _Z (ab (a9 (a7 jQ hK)))) (a8 20 (ab (a9 (a7 ty i9))) yi)) (a8 23 (a8 22 nPGl (ab (a9 ja))) (a8 24 nPGm (a8 25 (ab (a9 (a7 nPN nPy))) (ab (a9 (a7 (a7 nPo (ai (2) 24)) nP4))))))) (a8 30 (a8 28 (a8 27 (ab nPGn) nPGo) (a8 29 nP5 pU)) (a8 32 (a8 31 qB pC) (a8 33 nPGp (a8 34 nPGq (ab (a9 (a7 nPH nPo))))))))) (a8 53 (a8 44 (a8 39 (a8 37 (a8 36 (ab (a9 nPGr)) (ab (a9 nPGs))) (a8 38 tQ nPGt)) (a8 41 (a8 40 (ab nPGu) (ab (a9 nPGv))) (a8 42 (ab (a9 nPGw)) (a8 43 nP8 (ab (a9 nPGx)))))) (a8 48 (a8 46 (a8 45 (ab nPGy) (ab (a9 nPGz))) (a8 47 (ab nPG0) (ab zr))) (a8 50 (a8 49 qw (ab tk)) (a8 51 (ab nPG1) (a8 52 nPq (ab (aj (a9 (a7 jL nP4)) (a9 (a7 l8 fh))))))))) (a8 62 (a8 57 (a8 55 (a8 54 (ab (aj (a9 (a7 nPL i9)) (a9 (a7 nPT hK)))) jG) (a8 56 i_ (ab _L))) (a8 59 (a8 58 (ab _J) (ab _N)) (a8 60 (ab (aj (a9 (a7 jL nPc)) (a9 (a7 l8 nPi)))) (a8 61 (ab (aj (a9 (a7 nPEB i9)) (a9 (a7 (a7 nPt nPV) hK)))) jA)))) (a8 66 (a8 64 (a8 63 (ab (aj (a9 (a7 (a7 (a7 pO nPb) nPP) nPG)) (a9 (a7 (a7 (a7 (a7 nPT l6) nPW) nPJ) nPH)))) (ab (aj (a9 (a7 (ao 12) nP4)) (a9 (a7 xm fh))))) (a8 65 l5 l9)) (a8 68 (a8 67 (ab nPG2) qi) (a8 69 (ab nPG3) (a8 70 (ab tN) n9))))))
private def yO:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 15 3),(WS 14 3)].getD i (WS 12 2)) (WS 12 2) 7 1 3
private theorem s4 (c:Int.Internal.Linear.Context) (h:present c nC):False:=
 sumFalse c nC
  (WD 44 (WD 39 (yO 0x686868bc379be00016632cc60cc4de3944a004d12825801a419ccc0895a10c0189ba6b8f85e9a6f37eaae4bde700780093d0ec215140a8960543484804185323b9ec0c4c84a93f09cfa64aa340487c00024053e40abb4053e40abb4055d800f1ff394aa321ff38177488349848028abb29f566a945084a8998b05fc6ad5476b0f12a4e6309e886006ce7d0013b6ec820d318052253a511f1cdf06ed1dda90004086208950218822540894007998e5dda46638258469061ccd044ad803cb8178b72f379bf955d4bde7b1cd8de6c473e517d743764478da69e3869098045c53a479e7011a08a0040b0a079f40458478a0040b0c081e8aa0000b06051ebc35b1e00016632cc60cc4de3944a004d12825801a419ccc0895a10c1189b83a57007ef37eaae4bde783d000093d0ec215140a8960543484804185323b1efa0e1600c2b06069f069054030e11) (WD 49 (jI 132485 0x3808d045) (WD 51 (WS 13 3 0x4199044812) (WD 39 (WS 12 2 0x84e82a) (WD 39 (yO 0xbcdd04f10f809ecc6712a80002cc62cc60662a6626960034831ccc044ad0cc623137022c76cbcf4cc64bde75978000227a1d5aec20542581506073004187323c1e8412179050052f04f10f809eb41f712a80002cc62cc6066285a0f260734960034831ccc044ad0cc623137022c76cbcf4cc64bde75978000227a1d47b61205425815204187323d9e8412179050052ed0d4d8686868c8dce0a7d4c35bd3815721297e0006398f1cc789361904a284c4ac4d6f4a89584b0c0690780e66e0895b843180c5e1604d1de6fe82abba5ef3e00aa23c41d1e821c580041a4270049a736479ee4d6f4c5e3f502ae5297c00018998f1331e0ef9c4945092256844ac09618690707336044adc08630c5e060134779bfa55764bde7c00551f10647a0849ade98580041a4270049e736471ee8ec7a1b9130ecde3d000e529700000998c4cc6033132250af1c889404b00d2083998044ad021802ad66b79be955c45ef380008f880e61c37ef07a084c40c7235b0045a738431ef0f42f79d12a255e3d000e0a7fb329700000998c4cc6033132250af1c889404b00d20839980895a0430189e2251dade6fa557180047c4047a1b253fd85813069090041a738431ef8fd00cf00003fe19040800809100b1ff890d1812f3f228808a110201447180f1ecfc88663831307b12b0f43bf1730f994b800004cc6c44a11189112809601a4107330044ad021832df6207a1b9379be955c2f43bc8f43b3e2042e61e43c3798818a5f030049a738471e79ae416039cc008070e099e40f0c32104805cef4108130ecde3d3d0ef529700000998c4cc6033132250af1c889404b00d2083998044ad0218067e459e86e5bcdf4aae22f79c1e8767c40730e1bf79440c447010045a738441e6da062f79f55743c42f4a5c0000998c998c0cc5198cb6d02b46aa198c92c0690439980895a331c25a6e00f29fed6f37c0265ef3a53ffbe20530e4ebe98a7d4c20a2045a538451e5ef3e5e38a0938c8cf652e00004cc64cc606624862a06600130cc12580d2087330225687fc006f79bf1328af79e8338f10083494542a6467883ea9a1f42ea08041a538431f49898c0040b08069e41a405e102c05bf069054030e83621a9040052e2f7de175040bc7a4c7744a5e000398ce630cc4a74066001333065801a4181ccd0895a7fc006f79bf4ca4bde74bdf60f1042f7faa99b44c772f93543c9a0416536409f89b8112b614de894bc0007319cc6198931f2804d98a96006906073342256998c01bde6fd98d2f79e1e2080049e875429bc0a89605445a3804165323b1e2b) (yO 0x6868689c9d0027acfc066bc7004c0004cc64cc60662433000b866092c0690439980225687fc023e8a894884f57a379be93d6784ca417bce04f59bbcd556150a8027a2311740cd29804da536459edcf908d4d8c90cfcbc663803f00f2895111579de6f80001663007ecc68960034831ccc044ad0cc60313d23c417bcdf4cc6200e0bdd7000287a1b31560330204c258130607300418734401ee04a286663ea9b0cc2f5930157b094bf00018b31e64d8652256251ea52256096180d20f1ccd8112b7043180c5e160268ef37f555d882ae0bd3bc00aa23c41d1e821c580041a4270049c7384a1ee528a1998fa2f59302257c855ec252fc00062cc7944ae68958331e68958258603483c7336044adc10c6031785809a3bcdfd557620ab82f4ef002a88f10747a08497ac98580041a4270049c73a4b9ee9f890d1812f3f228808a110201447180f1ecc737a0840b20662560bde7bc4c1d4a5c000026636225088c4889404b00d2083998044ad0218067e459e86e5bcdf4aae12f79c9e8767c4076401bf79440c447010045a738449ecfc88663b44ac17bcf789838b734d00004cc6c44a11189112809601a41073300895a0430425205ac2c1e86e5bcdf4aae12f79c9e876779a8b73491f454c40c663a90045a738459f5e63019ef79e82f1e379cec000e631cc60cc44cc299819600348301ccd044ad1ff023e8a52904f44427abcef37d4ca15ef394f5991bcda1561e8ba05d4100416736419e331c01fbde7c89514127291280004cc600f998c0132580d20873302256866344979889a66f37e33195ef3d0671bcd106928a855488883ea9a1f430398041a534401e83621a9040052f0c55ff8cc768958a0cfdacaed00004cc6c44a11189112809601a4107330112b4086084a47bcdf4aae25ef3983386f3420d228a852595d441f52687d069090041a736411f10cc7ab31c023a0cfcd5746912400013319b31c0cc646632331892c034820e6602256866395fd0ab421bcdfabde730670de6841a45150a5488441f52687d053ab0041a738439f159c02f6701215b732b804791abf800214cac01fa6568709009d8b159a00ce0909959592252cc05369f50061239b7248d5c0a6d3048d8ca0005891ec4999ed2049c730421f18cc780861998e011d067f8000266363318998c8cc604b00d20839980895acbc0605042595d1bcdf4aae25ef3983386f3420d228a85846fb2687d06d3b0041a734401e4303221612a0040b0e091e3137007e63805712a452270001663007d98c0134b0034833998112b466346a498cb466f37e6634bde786f3600093d0eb48880a89605448d5804185303c1e79ae416039cc008070e099ede09105220d000060080b120b9e44ae0001cc6398c198894ffe33129600348301ccd044ad198c0626f146b2379beb3192f79d0de6c00113d0ea10a890542581505a0f00416730391e7cc60000b06059e8aa0000b06051ebc9c9cdd047887c04e2f1f01180016632cc60cc400f44a378e912825801a419ccc0895a10c1189b822c7007b2f3eaae4bde7b2f000093d0ec9c040a8960543484804185343f9e8412179050052ede09105220d000060080b120b9e2256f79be0000e631cc60cc44458f19894b001a4180e66822568cc612980626f379beb3192f79d80113d0ea10a890542581505a0f00416730389e7cc60000b06059efa0e1600c2b06069f069054030e37)))))) (yO 0xc4686868ccd8c8e8e564f05a63d44aa00004cc6019c9601a4107330112b4fbfcac4824100de6fa33192f79d6f34000227a1d25a6385815060730041a72a349efd007a1dfefdcaa2550000266300ce4b00d20839980112b48d62ca1e82101e86e08200379be4f43bc198c82f79c07a1d9de69bf7048d7d5440c7e6a004da72e3d9ff890d1812f3f228808a110201447180f1ed62c80bd12a3d0ef3193f80004cc601992c0690439980895a01357a143d0dc20806f37e331a2f79c3d0edde68026c64fa44cdb10333a308045a52c3b1f69396bde7a44a842a6ec000266300ce4b00d2083998044ad2a695b2d30c10401bcdf466312f79c9698e779a4fdc2b861049845e250045a72c389e5ef3e44a85eeb85c3380004cc601992c069043998112b5f811b11ad1a0de6fc6632bde74002779a8f436dc3100989604c30398041a52e369ef7ffe338248a4dc0008932b00cc70909d8a159a0ce08007e16e5b6845369f899583dffea39b75eff8a6d21f029358b2c5265f20094641090ad8049e52e3d1e8332089024052e8aa0000b06051ebd042485f0258000998c0332580d2087330112b6f7f8718801e4c57caae45ef3c98a0001044a03d0ed70c202a22c0a830398045a528339e8412179050052efa0e1600c2b06069f069054030e7011a08a0040b0a079e1b))
  h (by decide +kernel)
private def nF:=a8 18 (a8 9 (a8 4 (a8 2 (a8 1 nP5 nP9) (a8 3 qB (ab (a9 (a7 sM (aV 23)))))) (a8 6 (a8 5 (ab sN) pU) (a8 7 (ab (a9 (a7 (a7 (a7 (a7 nPX (ai (3) 15)) g8) (ai (-4) 23)) nPz))) (a8 8 gz tQ)))) (a8 13 (a8 11 (a8 10 (ab (a9 (a7 (ai (-8) 3) nPC))) (ab (a9 (a7 (ai (8) 3) nPF)))) (a8 12 (ab (a9 (a7 (a7 (a7 (a7 nPJ nPg) (ai (4) 22)) nPz) i8))) zW)) (a8 15 (a8 14 (ab (a9 (a7 ta nPN))) (ab (a9 (a7 xo l7)))) (a8 16 (ab (a9 z2)) (a8 17 z7 (ab (aj (a9 (a7 (a7 (a7 (a7 nPa jH) (ai (4) 18)) nPg) nPy)) (a9 (a7 (a7 (a7 jH nPD) (ai (8) 18)) nPg))))))))) (a8 27 (a8 22 (a8 20 (a8 19 (ab (a9 tu)) (ab (a9 (a7 nPb nPD)))) (a8 21 g9 hE)) (a8 24 (a8 23 pj j6) (a8 25 (ab (a9 (a7 nPA nPD))) (a8 26 (ab (a9 (a7 (a7 mO nPS) nPA))) (ab (a9 (a7 (a7 sK nPK) nPE))))))) (a8 31 (a8 29 (a8 28 (ab (a9 (a7 nPE nPg))) (ab (a9 (a7 (a7 y9 sJ) nPy)))) (a8 30 (ab (a9 (a7 (a7 mN nPM) nPz))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPB (ai (-5470) 0)) (ai (-24308) 1)) (ai (-113888) 7)) (ai (4356) 9)) (ai (-1636) 10)) (ai (-8791) 11)) (ai (4265) 12)) (ai (6077) 14)) (ai (-67175) 15)) (ai (-31262) 16)) (ai (-3687) 17)) (ai (-1201) 19)) (ai (-6722) 20)) (ai (-16234) 21)) (ai (62481) 23)) (ai (23567) 24)) (ai (-2) 25)))))) (a8 33 (a8 32 nPq jO) (a8 34 ps (a8 35 (ab _z) jz)))))
private theorem s5 (c:Int.Internal.Linear.Context) (h:present c nF):False:=
 sumFalse c nF
  (WD 17 (jI 2285977 0x6630663004896034821ccc44ac0cc617bce5ef048fbd9c579bcdf17bce2ab891f4006bde123f913584f4d832e10a80019249af9244860) (WD 31 (WS 13 3 0x40f903080e) (WD 32 (WD 33 (jI 2687640 0x2e513d40190000404cac099580261c2413b14159a067040265604736e401e8f7ff10caef0a6d3e200f7d3dff372880f814eb16131fa005761fcf051901) (jI 2421401 0x11cdbc3ec0e401900008132b04cacfd813f6040e1213b142b3419c10132b08e6dd3dffe619714da7e7bfe239b17c0a4d62c8401ec2bdf2fc80051905)) (WD 34 (jI 2687640 0x17289e40190000404cac099580261c2413b14159a067040265604736e401e8f7ff10caef0a6d3e08e6dd3dff372880f814eb16131fa005761fcf051901) (WD 35 (WD 33 (jI 132483 0xccd) (jI 2421401 0x7d8131cdbcc7ea200c8000409958a3d818fd163f4470909d8a159a0ce0828f604736eb3eaf30cb8a6d3f67d511cd8e7db2758bc48d88d02c85c05d)) (WD 33 (jI 132483 0xccd) (jI 2151064 0xcc737bcf0854655740000198cc2a0c2a092c069043998112b55ef3a833f0821e6f37e8338bde1834945429e58441f50d0fa1b4ec)))))))
  h (by decide +kernel)
private def nH:=a8 53 (a8 26 (a8 13 (a8 6 (a8 3 (a8 1 j6 (a8 2 gy _O)) (a8 4 (ab (a9 hJ)) (a8 5 _P jC))) (a8 9 (a8 7 (ab (a9 yh)) (a8 8 (ab (a9 _Q)) (ab (a9 _S)))) (a8 11 (a8 10 (ab (a9 _T)) gK) (a8 12 (ab (a9 (aO 29))) (ab (a9 (a7 (ai (-8) 5) nPO))))))) (a8 19 (a8 16 (a8 14 _U (a8 15 (ab (a9 _V)) (ab (a9 _W)))) (a8 17 qA (a8 18 _X (ab (a9 (a7 i7 hK)))))) (a8 22 (a8 20 _Y (a8 21 (ab (a9 (a7 tb nPK))) _Z)) (a8 24 (a8 23 (ab (a9 (a7 (ai (-16) 8) nPO))) yi) (a8 25 nPGl (ab (a9 ja))))))) (a8 39 (a8 32 (a8 29 (a8 27 nPGm (a8 28 (ab (a9 (a7 (a7 (a7 nPS pW) nPy) fh))) (ab (a9 (a7 (a7 (a7 nPK n6) nPz) nP4))))) (a8 30 (ab (a9 (a7 (a7 (a7 nPo (ai (2) 24)) (ai (-4) 27)) nP4))) (a8 31 (ab (a9 (a7 (a7 (a7 (a7 (a7 nPe j9) (ai (4) 18)) (ai (5) 19)) (ai (4) 24)) (ai (-5) 28)))) (ab (aj (a9 gN) xd))))) (a8 35 (a8 33 (ab (aj (a9 gN) sN)) (a8 34 (ab (a9 (a7 (a7 jQ nPP) i9))) (ab (a9 (a7 (a7 ty nPJ) hK))))) (a8 37 (a8 36 (ab nPGn) nPGo) (a8 38 nP5 (ab (aj mR (aj la (aj (a9 xg) (aj sQ (aj (a9 (a7 nPB nPm)) (aj xc (aj (a9 yj) (aj (a9 yk) (a9 (a7 nPB nPD))))))))))))))) (a8 46 (a8 42 (a8 40 pU (a8 41 qB pC)) (a8 44 (a8 43 (ab (aj (a9 nPE) (aj (a9 uV) (aj (a9 (a7 gB nPc)) (aj (a9 (a7 hC nPi)) (aj (a9 ym) (aj (a9 (a7 nPv nPy)) (aj (a9 (a7 (ao 12) nP4)) (aj (a9 (a7 L_ fh)) (aj tR (aj ub (aj (a9 (a7 nPj nPS)) (aj (a9 (a7 nP1 nPK)) (a9 (a7 nPB nPg))))))))))))))) (ab (aj (a9 (a7 nPB nPm)) (aj xc (aj (a9 yj) (aj (a9 yk) (aj (a9 (a7 gD nPc)) (aj (a9 (a7 nPv nPi)) (aj (a9 ym) (aj (a9 (a7 nPv nPy)) (aj la (aj (a9 xg) (aj (a9 (a7 (ao 11) nP4)) (aj (a9 (a7 xm fh)) (aj tR (aj ub (aj (a9 (a7 nPe nPS)) (aj (a9 (a7 nPu nPK)) (a9 (a7 nPB (aO 23))))))))))))))))))))) (a8 45 (ab (aj (a9 (a7 gD nPc)) (aj (a9 (a7 nPv nPi)) (aj (a9 (a7 gB nPz)) (aj (a9 (a7 hC nPy)) (aj xk (aj qg (aj tR (aj ub (aj sQ (aj (a9 (a7 nPT nPK)) (a9 (a7 nPB nP7))))))))))))) nPGp))) (a8 49 (a8 47 nPGq (a8 48 (ab (a9 nPGr)) (ab (a9 nPGs)))) (a8 51 (a8 50 (ab (a9 (a7 nPG nPy))) tQ) (a8 52 nPGt (ab nPGu))))))) (a8 79 (a8 66 (a8 59 (a8 56 (a8 54 (ab (aj (a9 (a7 nPH nPz)) (aj mR (aj (a9 xg) (aj la (aj (a9 (a7 (a7 (a7 nPL pW) nPm) nPy)) (a9 (a7 nPB hI)))))))) (a8 55 (ab (a9 nPGv)) (ab (a9 nPGw)))) (a8 57 tD (a8 58 nP8 (ab (a9 nPGx))))) (a8 62 (a8 60 (ab nPGy) (a8 61 (ab (a9 nPGz)) (ab nPG0))) (a8 64 (a8 63 mP jO) (a8 65 (ab (aj (a9 (a7 nPB nPV)) (a9 nPM))) nPq)))) (a8 72 (a8 69 (a8 67 jG (a8 68 (ab nPG1) (ab (aj (a9 (a7 (ao 11) nP4)) (a9 (a7 t6 fh)))))) (a8 70 (ab (aj (a9 (a7 (ao 17) nPF)) (a9 (a7 (aW (ao 18)) nPC)))) (a8 71 (ab (aj (a9 (a7 gB nPG)) (a9 (a7 j7 nPH)))) (ab (aj (a9 (a7 yP i9)) (a9 (a7 (a7 nPT nPM) hK))))))) (a8 75 (a8 73 qw (a8 74 (ab zr) (ab tN))) (a8 77 (a8 76 (ab zp) l9) (a8 78 (ab nPG2) jB))))) (a8 92 (a8 85 (a8 82 (a8 80 (ab (aj (a9 (a7 gB nPc)) (a9 (a7 j7 nPi)))) (a8 81 (ab nPG3) m_)) (a8 83 (ab nPG4) (a8 84 (ab (aj (a9 ym) (a9 (a7 hC nPy)))) (ab tk)))) (a8 88 (a8 86 (ab (aj (a9 (a7 nPT nPV)) (a9 (a7 nPL nPM)))) (a8 87 qp (ab (aj (a9 (a7 nPL nPG)) (a9 (a7 nPT nPH)))))) (a8 90 (a8 89 n9 jJ) (a8 91 (ab (aj (a9 (a7 gB nPz)) (a9 (a7 j7 nPy)))) ql)))) (a8 99 (a8 95 (a8 93 (ab (aj (a9 (a7 nPe nPX)) (a9 (a7 nPt nPR)))) (a8 94 i_ (ab nPG5))) (a8 97 (a8 96 (ab nPE2) (ab (aj (a9 (a7 nPj nPd)) (a9 (a7 nPu nPQ))))) (a8 98 (ab (aj (a9 (a7 (ao 16) nPz)) (a9 (a7 zq nPy)))) (ab (aj (a9 (a7 jK hx)) (a9 (a7 nP2 nPr))))))) (a8 102 (a8 100 (ab (aj (a9 (a7 jK i9)) (a9 (a7 nP2 hK)))) (a8 101 (ab nPFd) (ab nPFZ))) (a8 104 (a8 103 (ab zN) (ab (aj (a9 (a7 nPx nPX)) (a9 (a7 nPv nPR))))) (a8 105 (ab (aj (a9 (a7 nPx hx)) (a9 (a7 nPv nPr)))) (ab nPDw)))))))
private def gi:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 16 4),(WS 15 3)].getD i (WS 13 3)) (WS 13 3) 7 1 3
private theorem s6 (c:Int.Internal.Linear.Context) (h:present c nH):False:=
 sumFalse c nH
  (WD 59 (WD 52 (gi 0x10498fd00d5aa1acc7f07fce2000823fe6cbfb623fe683fe662ee810692090043576466b31fb8d124302e908b05fc3b5873acc61160a3acda10d420338f94759b9435b3d228ed10951600520734492f090d25303bc2f80af0064532b8800212656ce60c4995a132b31c2413b14159a0e704604f818ee8532b997a6fc8e6dd17a61000a25b9652d00263db2484208fb020049e73040ae84c224905c050f18989898989898991081f101244018e9a0102b0e0a2f2c23801a608f515911e877b331c40001198c0238cc607c318cc66258034820733044aca2c31669f920860021a5407a1b91bcdf2557205ef380f43b23075a02ba206404dc73244af29204e03c3b1ee0039e6388000b318047663027f293b1e966334b001a418e6602256807eaae443006a4b5bcdf355c8bde7000225e9d67a1ba6a9925813069090041873441ae9560246c84e9cf0606ee3d0ef6331c4000086636e7342198c703710663309600690407330225653d0425c4594af21f43626f37c8aae4bde61e8747535005722064049e73444ae200c17e9004be013759c4a01c89100eaea124ca53768f43bf6cc7c40018998f008e663c07accd998f325861a41c1ccd80895b808e3d042443189e86f80ef60de6fe555da17bcf83d0ef3bcdda1519c40f15c2f5004de732472e808ee6fa7a1dec6638800010cc6c4cac4331a0663309600690407330131ea844ac92188844bf446492f4362379be455725ef30f43a22aad38854191031d7c6004de732422f081098031f09900c031f29152053e878484db43fe62004ea0008017c909b492136d17740834904802024d1915764c28a626ad43ed225160be4d5a90ed61c00048932d6b2628bbeea83b862204e072e422e3d59214fdb7828978d059762d5b47d00018023d12f0744bc3041ac05be680c9a005e6ef83c18197f0b268000756c3130a87c8959094c5586ada23b12c00473563b48ee364056472e482e222c5a368a2200770a9019a013e90d6014071a132e34786343c9e8671f287a1ded98e20001331804733180c4a85998cc9601a41073300f4b9c0112b40470cfc8a07a1b90de6f9557202f79c03d0ec8ded9742a043d04262064051a73247af099000031f27dc7d72b8043d0efc8aaee2198f88000620cc780470663c3491030663cc12c301a41c0399b09f8c80895b007e7a080496244f4378ef37ecbde783d0ee228754f08546622078dc2f4005a47324caf099018031f11214c11e022b2e1e877b331c40001198c0238cc607c30c5642331989600d2081ccc02384a22566a7e4821801e82101e86e46f37c955c817bce03d0ec8c1d680ae8818c700004dc734472f2d29018e688d14e1c0502a9c02060146b140fae3d5881a3c20d0f2790ce3e487a1de6198e1000008331a0198c0312a1306631825800690401ccc0104b98112b233f203e82007a1b0ef37842ab88bde607a1d08ded968440c4052093248ae80fe0e1c3d86c9238419a0146b120e2e32a6a2d1e187a1de6cc70800026634198c0b76e9998c64b0069040e660412e602256c88600f41081e86e01de0379be2aae217bce07a1d8ef3551030bd58a0045a932422f43aba7a1de447019663880004cc6cab6bc998d0cc664b00d208399842256807e7ab1484b3323d0dc091c106f37d6344c5ef381e876779ad0a82b85ea22064049a732422e53453876b0f05e0664ff9c4001047fcd97f6c47fcd07fccc5dd020d24120086aec8027e34491817488b05f50d42476b0eb598c22c14759b44ce3e529a611ad9e928ed109516004e073449ae759b982f0330534ce0ff9c4001047fcd97f6c47fcd07fccc5dd020d24120086aec894d31b1a248c0ba44582fa86a10759b9476b0e7598c22c14759b44ce3e69ad9e928ed109516004e07364b2eea4a031e008070807af099060031e84120a9028050e3b) (WD 77 (jI 2143129 0x5b3780fe0007318e63166266610cc24b001a4180e66922568ff8011d0a6ea0b92379be42abb17bce86f364008243fc1e8750854502a12c0a8473c8) (WD 65 (WS 13 3 0x4209054814) (WD 71 (WD 67 (WD 78 (WD 64 (WD 38 (WS 12 2 0x84c830) (WD 38 (gi 0x13c90cc6e0b9388386b30010e638731c2cc6333121989258401a41c01ccd82bcc70112b61ff28252027a2326f37e2e8442f79e2417240379b8905d110ab0ef17605f21e00498934462ed0d108d14944be43f98000005f79e238a62af895919800344b2ee4b314f2598a7592e54c972a106b42df360c9a10749e8783043d8ba011c208878543faa62af49b320c2a18a6d38293640848d7a67183266c6720522736512f2d30331c9ee07c102f39ec0702f79e0aae8c00008cc61331c2331b44b0034820399808540225600cc68802490f9105ef394b86297140cd2804ff0a897651fbb02049c932422f4d6b5002656acf9be2c2e801f9bf6384736f80004027c384813b140acd00c7e819c100239006243a879200c3239b74514210ea02514e396faaa388330e2204e072c40af645600ffc13f4a809e51222188200c0716102f689d50428c80c0cc65a1187c34d6902c0af80aae8c000004fc12c00348200e6606054808959146401b00002c09855dfef4080b1c17bcc2b02a10aeff4c440d2056092c422e402df9a097a55aa51222188200c07180faed130331c379a628948f869339d7bcc17bce0155d1800004198c2198e106636825800690401ccc010a80112b00198d08b9a46d7a22f7994000407ed209b7828bce94629d020520932462f4d51220782575a70d7c0472f75c2f79f0000598c598c4cc48661466112c0034831ccc2225687fc007ebc6237d8aa7a3cd57197bce4004453d164fc892440da0bae47d891e1c0045873847af0161d100040d08072e8e9f8d04be8a9a524442b10200c09180fae40c947d006bc01662142b10200c09180fae4ddbbb4058f017ec0afc26f260008cea8399d50729d506c9d50613aa0c2584348307334215100895b189492023ba44191604f0998860de6fc97406b02be45815cef367103a47e6e863cd9604dc7364eaecd860000b0605aed0d1414532be08736701bd9c57e200ce6000b12657a10e6cccd311669888384b09d8b82b34c18fd619c130c0ba004706f89d369fd99c57d239b7cb38ac29b4e2ce4307b0301a1e4ee796c49de662000000522736502e85122810e4050ebfb652a2c02bcf39f814c0b6000849958932b1730684cad099598e1209d8a0acd018fd06704009f6534855d1429b4fa65ea09e73e88e6dc89e738a6d22279e648333693d6891a6b5204de7364c2f2b7c08f0001663166313312487f8198419844b001a418e66010a88225687fc007ebc6705c91bcdf355c8bde74379b200229f8da961527d851e28004187323e2ecd860000b0605af0d1098031f0d1060031e29) (gi 0xd14d2490cc7d2d9bf96ad53000411ff311ff310ff9307fc407fc4177408349048021abb2027f0008f2d3668b05fc3b58736cde32d2416cf20fd480319054a69842db6d226edd0a5100052073449aed0d0d1446fd57bcc47fdd55dc041f7f2000308cc788d946e23651b1e60e2f307104b0c0d20e0399b0c4ad83fe78307de593e90a0a58083cc26f37f617bcf8107d846815e471280e3bd3cfd681bb08005209364eaf08d4d4d5502d03f015d5287d6ca6e239b7c0008532b14cac49952132944ca4384804ec58acd04670485fd801fa35694da7cc01868e6dd4ade03edd4caea264f249681f2410a4896c124b6c413b1d0049c7384d2ed4d50d50d0031ff397822800040b0c082f00eac100040d08072f0d5018031f0d5060031f0d4301fe79f688e6de200c818fd74000849958932b1132a2bfb48995a132b31c2413b14159a0e704263f4c995ca2db05369fa8e6dd4ac70a6d232b344dc90d258424a9848fb020049e7384aae4fe1e03bf59b982f0330534ce8001047fcc6fedc57f6d07fcd07fccc5dd020d24120086aec894d31b1a248c0ba44582fa86a10759b9476b0e7598c22c14759b44ce3e69ad9e928ed109516004e07384f2e80ff98bfe6a484e202baee8020d260240148abb287fcd54501d5a8ccd5644582f9d5a90ed61d08b0590024498a555554406b08dc36820d31004dc72c3c2f0d1014031f09403f527dec0df9034fc0aae98000083318833197d0b9401ea401ea025800d20807330912b04350803f79d9240d11de6f4a45b05ef3140d31223a96394842150302f841740156a4004e07364a2ed498d4d4d4d5503eaedffcc033d315c5ef3e00004cc6266319958998c0b8178cc664b00d20839984895a027886083bc1bcdf2aae35ef3a8e686f34639e28beb27d5d6478d269e3069090041a73846ae9898989899755932bf331c8ae0a03fd315c5ef3e00004cc6a663014124cac4cc664b00d20839980895a02b886083bc1bcdf2aae35ef3a8e686f34639e28beba478d269e3069090041a73643ae7fcf47d5d01fe98ae2f79f000026631265799958998c01f998cc9601a4107330112b405710c10778379be555c6bde751cd0de68c73c517d6a1504478d269e3069090041a73645ae4905603290c0040d0c092e4c1c2ba65109464511084008140908020100b1c13af09900c031f48b5a884cac023b3e6fadfb1c4736f8001009f384804ec58acd00b0ba819c12023c01894da7cc01868e6dd5142043a84d14e265bed63f4428e24930e32049c72c3faf74510ed0c23954457870460040b1a0dae4905603290c0040d0c092f099000031e7d07d098031e338f95ff36d0f27e3d0ef8aae980004cc6266319958998c01f998cc9601a410733006e4840112b687a085067e4503d0dc86f37e0c4c1c02f79c83d0ec8ded9742a0e20621eac50051a7364aae3fe6019d02a043b58791552740041ff98ffcc7fe62484da02fddd0041a4c048029157651ff310554974531abb19ba9088b05f20d5aaced61c802444582d93145d06108dc31844f9f004da7364c2f0d50d0031f0d5018031f0d5060031e5b206440080d08072e7d5d01fedb522f79e50a8e80002663133188cc45ff246634331992c034820e6612256a8543086083bc1bcdf2aae35ef3a8e686f34639e28beba478d269e3069090041a73844ae43ac88e260080b0a082f09645600ffc13f4a809e51222188200c0716102f692567ef023f0461e7012601029120caf2d6d482c0a82f34c7bfd8cc6c4f399e7bbe97bce17bcf155d3000009f258069041ccc22256808feff46f37e97bcecab79200111e87542a080546045a72c3aaed0d0d05813c5b3cfcbdd785ef3e06b8d9a1bcddc6f37715e6ec8bcdd52f375012c301a41c0399b12256c3b05589ddaca0ba30de6fc840d125ef3c708de6e67a1b908546339b084e7fa604449364a2e434229a060050ecd860000b0605af7120f2c0e0040d08072e9051e2c0040708072e88180c641406a49c06f1f27a9d0f27e3d0ef8aae980004cc62663119898661033084b00d208399840895a0ff800fc33f2281e86e4379bf06260e017bce41e87646f6cba15021e8218051a7364c2e8e9f8d04be8a9a524442b10200c09180fae402df9a097a55aa51222188200c07180fae9021fe16097c4b703e2488903482010471a11af0d1060031e59))) (WD 84 (jI 525199 0x480cef543824e4959514240214241881) (jI 2556828 0x2433180cfbd68aa9420f5502800144995c4995c44cacc265502655070942762c159a4738240bfb4af68941be0e9b4fc8ae42239b7967150a6d3167211343c9248662f3cb449de64110cc8))) (jI 2556827 0x1dac3e29a67677f624b40fd800208ff988ff9887fc983fe203fe20bba041a4824010d5d9013f80a9a634b4d91219888b05f4fd48b6cde1160a36cf226320b4b6db49376e852880)) (jI 263813 0xc3a0071603)) (WD 52 (WS 12 2 0x868830) (WD 64 (WD 53 (gi 0xf8fd313e8fc00750aaec003866388000b31a84cae998d198cd2c0034831ccc22256e0d40109ece6398fc9f8bde700022fc863d0daefe2428f48b026053ab004587343f2f197111294d208c8c8d32be156e221f04eadc0198f88008731d198e2132bc731c72c201a41c0399b12256c4fa9f7431028280aa4077a0de6fc42abb45ef3c0ab42379b99e31ae56be8094a200458936462fb02590b060040b0c082f08d0130805c103407bf08d060031e806fdc047e188fcda014290e0b2e82b734d24df2b18410cbbc6098a57e26295e07fce2000410ff9afdd5083fe63977820ff9985dd01069204802155d920988a92f56225e00884c5172bd0b3c8d5a93b58601314ac85e859015caa26405a273651af042560120020aa6803060100d100daf2c215100ffa1e4f8f4b9834784bd0ee18bd35f43b80331c4000020663008e06630bc5398198cc096001a4100733088958023b3f208f4362ded9790557217bcc0f43a3bdb25085413d04042206405627364fae2fe08032c012f804c2225fcda446020891411af20f7c0a7f43be969a4bf43be198f100044cc75995c8cc74331cc9610d20c1ccd1112b601ff43c221881ff4b07a1bc077a0de6fcaaba85ef3c1e8773bcdaa41ef91038b614d0049c736492eaa514010c0040d0a082e7a1de143abc11c061e8778663880004cc6aab6bd198d0cc664b00d208399842256807e7ab1484b3323d0dc091c106f37d6344c5ef381e876779ad0a82b85ea22064049a734452e83f21f10e4050e83e21b90c4050e1d) (WD 90 (WD 82 (jI 394638 0x27702561612304098862630f8083) (jI 2413718 0x2a0e77331a9e877a8a79307a1de4000013f258034820733042256b9eac51f9a847a1b8084f90379be5f3518bde701e8763bcd342a0570bd422062)) (WD 53 (WS 12 2 0x86a830) (WD 53 (WS 12 2 0x86a80c) (WD 38 (WS 12 2 0x84c830) (WD 44 (WD 73 (WD 82 (jI 2413467 0x5a07f015dae3fe6b8fe800036b51cdad472b5a8d96b5185ad4612c034820e6610895a38c4c808f0b25c8d71b0ad0241bcdf2aae417bce06b8f9de699d18a150352bbc39d0509bc2) (WD 92 (jI 131972 0x4828f16) (gi 0xa9593c8cd0d0d08c8c331c03388a679b6a67d6d4ce8000598d8cc54cc4480de5258001a418e661044ad132a06d0cf9df08b6a548de6f9aae40bde705b5324168d5ba31010a891ade93378404d873445af6150e020903060040d0a082f294d32bcb31c4632560436ee027e16c3cb235ff3235fd00004cc6011ccc6532b1331808bc8d12c034820e66102256e061e3a10c08c8d6c86f37caab9017bce0646be4685fb03192ac3d04262064051a7384f2f81889580a054f21c020600c0d120daf2c95188826578b31cc1e86e679bc2015f1615b59e20073001c40000998d066314cac2663192c01a410399820895b0156b2228210de6f8aab8817bce000108c97ac0f18d8c40c404da936492f15a207f19da7027f1a091302c850014691811aee67ef89d8f61c208e3844832c40060102922122e4234092103405ce4cae011d2405005d801720008532b6352ea09954265448b4da384804ec58acd0467048730401facec6bac745369f30062239b7000288a6d367e68563f448b884993892049c73446aecd860000b0605aea8a8a8a8a8a8a8a8a8a8a979bb7a9c7fcf661a7df8b7d593b37d59390001210ff9cc1b637600ff9901ff3089303889200a00bba40834989576500bfb65efeec4b84c046faa8444582fc950a41f6b0e01beac911a960f813115312a89c405e493454ae82797c2731d71c78206140c58e0102b1a10aebe31da3d99e020b1100613015448246018891a132e3812ff89d8f73826844832ce01029180fae42a4092103405cf0a9060031efc5f67ed3e116134e1d0481260144918102e699b58702404870e0080b120bae7e33b4f64f0216091302d10106014691810af9c4a20e0040d08072f0a90b0031f0a913c031e4b84000050805af08d060031e2a17f19da7043e06411302d10186014691811af294d508c8c8cff9c615100cf1313fa2627d000023318ccae2995a0cc6833180c8d5a12c01a4103998625612a5cf00fc21812262300ef00de6f92ab902f79c1131396f34d7ef142a084a2850dd6204dc7384b2ee020903060040d0a082e4234092103405cf08d060031eff9c4598f60436ee027e16c3cb235ff3235fd000023318ccae2995a0cc68331808bc8d09600d2081ccc312b3030f1d043023235b21bcdf2557202f79c0c8d7c8d0bf60598f587a084a2064051c7384eaf042560120020aa6803060100d100daf2d0a888c5e9dffce015c7a5ce034786343c9e47a1df87a1de80001198c665714cad06634198cc4b0069040e6618958023867e4503d0dc86f37c955c80bde700f43b237b65a854107a084a2064051c7384f2e3a07f19da7027f1a06411302d246014691811af3cd0d0d1608c8c8c663008e2299e6fadbf5f5b7a0000087223bb29bc0258069041ccc20895a4e3c372ab88beb5c8de6f9557205ef382fadb20b46ace8c50a811ade9804da72c3e2f50e020903060040d0a082f28d4d50d50d0031e895b800040b0806ae234c532c028153d11c02060146b120eaf2c2ba225e6e7fe6011c3d0dd9fa7780af8b15b59e400ec00720000998c4cc62331433193fe44cc651030258069041ccc20895a023855acc1bcdf2aae40bde700011192f5a0ae21e821804da73a4c2f15a207f19da7027f1a091302c850014691811ae4234092103405cf08d060031ff6d4663f4efd40cc6880c79e23522fd86a45f9000011fa77187e9df1fd3b865df21088180096000d20801ccc1112b03f4ee708149a5a9150b79bc20aae217bcc1a917088441550fb6a2017ef0bd040805a2936532f98c053c00084a18b9450c89600d2081ccc12256c2ab8705c90de6f8aab88bde72de6840021515f942a04a2dd1405b849180041a928352ecd860000b0605af79d614ac3fe7466a4bf8bb136bb3b136b90001280e868b713ff5d12a89c0177481069301200a155d94dfa77896b3e08ec4c6888b05f92d67c3ed61c03b136a237aa8f02622a6805e492c492e82797c2731d71c78206140c58e0102b1a10ae2a17f19da7043e06411302d10186014691811ae5f))) (jI 529294 0x3e4f607027d2043848414a8b1b31)) (WD 44 (WD 88 (WD 86 (jI 263815 0x141dc41062906) (WD 92 (jI 131972 0x4828f16) (WD 52 (WD 38 (WS 12 2 0x84c868) (WD 38 (WS 12 2 0x84c80c) (WD 53 (WS 12 2 0x86a868) (WD 38 (gi 0xd47d07d098031f253154b66ffc4582fc92d25eed5aa3000408ff9847fcc21ff2307fc203fe105dd010692048020d5d9009fc045b37f5969b50ed61c6d9bc32d240b67903f52006320a465a19216db6889bb7414a20005209364f2f757d818d9589984a27c047cc6037c5576c000e631cc62cc401fb3159600348301ccd025c0895a331b0f33cdcb39447e5ef3a1288900227a1d41aed4f39525815054db004167323faece2be0b00ba331a331c06fd574c00026631331a09b8186635258069041ccc1eff00895a0cc600ff13693d63f0bde7427ac4800443d0e916016c054216054091ab0049a73444ae4293803280e0040d0c092ee65473e877f7fe780dfaaee6000c4cc78998f1198e2663d5ff38998f325861a41c1ccd88895be91c009a49a44b33c9e86f96f37fc5ef3e0f43bcef372c68e2e654658525d5d4578881e404de7384daf845ef3e779d0bde7e87fcf81be2abbd80062cc78b31e26638b31e15dea7fce2cc79a58603483c7336244adf2e7810af0e63e7bcdfeaf79f6379bc800e27a1de90c4f25815c14eaf0049c7384aaf2c8e61d4736f57f6c043b78df0493cc04f80326000849958932b1132a24cad57f68932b31c2413b14159a014f70ce0800fed9e0915f36f45f51cdb9000a2de88cb729a04184b6b449083b2049e7384daf9d1562c0e0040d08072e5bfc09f93023f0461e328948e6010291610ae5b37f825a4bc67f0c043e2c17f4d5aa3000408ff9847fcc21ff211ff32a7f0847fcc62ee8083490240106aec932d3672d9bf90ed61c6d9bc32d240b67902b59806320a406d4216db6889bb741e9e40052093852ae6f45e37f6ce017d14da7f500646000824cac24cac2265424cac04c088bfb424cac6384813b140acd039c104005c629ec0ef202995d44736e000142de8862dca6a3be622210761f604004de9384caf7d8185898d919598378df4017021e4617b0010ccac665629953265213291c2404ec58159a499c122fecc5b3c98af9ef45e85fc71cdb800288de8ad6e53431faab6b44a10760f5050045a73443ae6a123e063ed300cc601e877d1eac5c0df155d30000009feac441eac59f562404b001a4100e66122560f5624f4102d62c27a1b17105bf2f7983d0e887105a87cd4831f690d77262206405607344cae3b2e180cc707a1dfa427ce06fd3c998000804f427c284f91427c409610348301ccd144ad0427c635091008205e86e26f37e8f9acef79c3d0ec4de6d0ecb84a7fbca972030440e404e07344aae4ef3316057c4cc43041eabb30004684619a11864f1f34ea8313aa0c25843483073340ba00112b63bf02808e9f0fc9604f2de6ff17bcf05815cef367103942a230c264170956049c734492ef583e0995c0873644736fa839b7037d3b1dd80028932b8932ba91a62a41cdb24698b070942762c159a4738240a05d404706f83a6d3f5f60648e6de99c5429b4c59c844d0f2527263acf2d127799204e073851ae4007943290c0040d0c092e864817bcfab5ddc0df6909d80011198e2331c43319de2025aeecde20412c20d20c0e668c4ad0d5d0deb0441290af751de6fd53ab25ef3caf7916f36789809ae5f58c69980b02045e73849ae5b37f825a4bc45288e043e2c17f4d5aa3000408ff9847fcc21ff235a8515288856a1482ee8083490240106aec80f4f28969b396cdfc876b0e36cde1969205b3c8344b40319052f85e10b6db444ddba20520938532e2511e546a7021f79bf015cd213600008cc623318866275369146a66a6d412c01a410399862560c3459e671172da9d532f79d251020008fa1c46252a3ce54d8142045c734442e84c224905c050f308d812f5b51e01fd574c0002663133188cc4843cec0661033021e87689601a410733005a758044ad07fc41e8214156ab06f37f05ef3a192ed200131308d910311dacb004da734472e3ec01f20018e63c731e2cc715b46a4cc68663102694b0c0690780e66e04b1282256e3fe600fc62a2b82e8e379bf90aaef17bcf800388de6f67a085085478580045151f0049a736472e2f) (gi 0x9898988125317d9d8099986f1bf405e03dc8033600219958ccac532a64ca42652384809d8b02b34833824dfd98b679315f3de8be805c23987000511bd150bf816e53431faab6b44a10760f5050045a73645afcc54c631a7f45ef3f045c00062198f10cc788331cb13600066340331a04b0c0d20e0399b044ad887fccd53fc42f4e060c7117bac5fba1f22abb3bde7897bcc7f7426c4c11e62a2a02c42f82400562738502e6f3be07b870d7b001c731f1cc7c598f3331d0cc74961c06907c073378830ff044ade3fe762433124a58ef1a3bcdfe5d0b31bcef08649e379d11bcdf6732a2842a3e1448882d777004dc7364b2e2d9bfc12d25e04be2c17f4d5aa3000408ff9847fcc21ff2307fc203fe105dd010692048020d5d9009fc112d3672d9bf90ed61c6d9bc32d240b67903f52006320a4a698216db6889bb7414a2000520936502e5bfc0efc08fc11878ca2510126010291610ae4a23c097de6fc057baf980004cc62663119898661033084b00d2083998444ad07fc6f338972d820065ef3a9440800447a1d50a823ce548b02a051a90045a7323fae84c224905c050e69221d0cc7c033c9f71f23d0eff0f43bf4000188331ed833600198e80663a0258603483807336244ad804cae7168f11e8201258913d0de3bcdf8855768bde783d0ee228754ee9220822078d7644005a473651ae9925317d9d818d9528536c80d7916600ce000a24cae24cae226564ad180132a8132a8384a13b160acd219c1225fdaa67144dc1c74da7e5006511cdbd536988005896e599536c301011210831536c004e0734492f8999289f049c5576c000e631cc62cc4ccc219849600348301ccd044ad3ff18799e6e59ca23f2f79d09444801020007a1d421514f39525815051a9004167323cae6715f05805d198c05fc47803380004cc62663411d72066283314258069041ccc0112b4a65401fe26d27ac7955720bde7427ac4800443d0e916016c05421605408b470049a734462e4293803280e0040d0c092fcca8e7d0efc10faaee6000c4cc78998f1198e6198d0331a12c30d20e0e66c044adc9ff3571cc0a64527b3989e86f96f37fc5ef3e0f43bcef372c68e2e65465b513d6940f8881e404de7364aafbc6ed7bafabde7e07b8aaef60031cc78e63c598e436f0331a198d258603483c07337044adcffcd4e84028ac4ccacf79bfd5ef3e400e2379bd9e86f21bc6da8bff25813c14eaf0049a7384a2f51b7a733e04fba17c057aae980004cc62663119896634033081984258069041ccc044ad27fc008e4ca3a457b4e67a5ef399cc85228673628db72546d64ebd26baf053ab0041a73847ae5bfc0efc08fc11878ca2510126010291610ae4a23c097de6fc057baf980004cc62663119898661033084b00d2083998044ad27fc6f338972d820065ef3a9440800447a1d50a823ce548b02a051a90045a7323fae84c224905c050e539557fce019f1e71e02f800413fe6dcb6407fca0ff9126295a2ee80106931200802aeca57f69a622a4ce2d14ae088b05f2d5a9076b0e8868fa40049a9ca4aa262628350051e73247af099080031f09900c031f25317d9d81986f1bf405e03dc8033600219958ccac532a64ca42652384809d8b02b3483d41419c122fecc5b3c98af9ef45f402e11cc3800288de8a85fc0b729a18fd55b5a25083b2045a73645afa6371cc87f4bde7c11700022331c4663886632e76200cc50198a09610690607334063d3c44ad01ff2a56e845e392f751aabdf25574c5ef3caf7911557b7898074c695e9d280b0204de7384aaf2198f338af81eea9426000a24cae24cae2265657b440132a8132a8384a13b160acd2044332338240bfb4023837c1d369f915c81338af48e6de59c5429b4c59c844d0f2492198bcf2d127799204e07384fae5bfc0efc08fc11878ca2510126010291610ae4a23c097de6fc057baf980004cc62663119898661033084b00d2083998051a90225683fe3799c4b96c10032f79d4a20400223d0ea85411e72a458152045a7323fae84c224905c050e539557fce019f1e71e02f800413fe6dcb6407fca0ff9126295a2ee8010693120081f61be02aeca17f6ace2d14ae088b05f2d5a9076b0e8868fa40049a9ca24c4549aa264051e73247af099000031e39))))) (gi 0xd4d4d0d10d10d4031e8eba7015c6909e82aec0ab900062cc78b31e2663923fca8247b148eba6491ec6258601a41e399b1112b704f5a201f93504a01341061fc379bf9aaed0bde7c00aa21bcdec7a08527d8dc16001204dc738502ecd860000b0605ae7d801f2000c198f1663d0e73f808e0269258603483c7336244adc331ea8250d5766a40fc6f37f355da2f79f000388de6f67a085441a858004373430049c7303f2ed0d12531819d8d8998378df4017021e4617b0010ccac66562995118fd4132949948e1202762c0acd24ce0917f662d9e4c57cf7a2f42fe38e6dc001446f456b729db6b44a10760f5050045a73443ae343c9f20f43bc06320b93949016f155d1800004198c20cc620c4a840242bd0d62c18e520758b08096001a41007330489581b9207cfc80fa0801e86c2ded97b2f7981e87421bdb2d08818463440056093650ae6260f0e65464bde7c03f76cbb02deabb300044cc71331c4e98649fc80829d0ced97494e884b0869060e668844ad85cf18d0f2484a423d0de4de6fe8bde791e8773bcd804f93ee311038e346004dc7384faf843d60f92433111cdbe01fab9180b780333000512657126571132b18f8701f5e32b9111f5e41c2509d8b056691ce09045b6008e0df074da7f51cdbd338a853698b39089a1e4dcf2d1277991f606004e073850af7d2c4730ea39b78378de04ffa82009f185cc0010932b126562265458fd004ca5099483848276282b341ce0805fd9ad9e0915f3a6d3e817f1239b7200145bd1196e53ab6b449083b2049e73649af90265604730e51cdbc3bfb80efc2e5180023b1fa58e1204ec502b340e7043de6e081651d369f202ca24736e20014311a865b94d57a3089083b023d1e0049e92c3f2fa1a4e9143f027e599661492c4c3d8010291a102e86923410e4050eb8fb2f04a98312012f02183a8c6010491a112ec6416c7a1df0ded97b193c9ec6f37fc00001066308331840cc42218010cb7d18c9e4c72df48096001a41007330489581a3c27cfc80fa0801e86c6155c21898382f7985e874237b65518c82a0881848e000052093a54ae968ef2f79f027f79bf80ae29e8d800226638998e2331896fc10198a866284b0869060e6688895b07fcb12d1f2f100deea8a45117bcf37bca8c4c104b4763f7432202c47e400049c736492f7c2d9bfc12d25e04be2c17f4d5aa3000408ff9847fcc21ff21534c003fe141ff082ee8083490240106aec804fe08969b396cdfc876b0e36cde1969205b3c81fa90031905516db6889bb7414a2000520936502e4a23c097de6fc057baf980004cc6266311988c2a00330a1984258069041ccc2225683fe3799c4b96c10032f79d4a20400223d0ed3ce548b02a051a90045a7323fae84c224905c050e4a8a04b1b9c4331d95b51ee2aba300000833194db39c170387637215c0e0bd0e8812c00348200e660912b0189c8eab541f41016f37997bcc592ec1000140881864bbc004e093246aec9e4e043bd0efcf43bd00004cc6266311988d31070c6414196fb4c9e4c996fb84b00d20839984225683478601f99f9127a0840f4370bb9041bcdf2aae417bce07a1d9de680578818847010049a7384eaecd860000b0605ae29)))) (WD 35 (WS 12 2 0x846830) (WD 83 (jI 2417562 0x7fcfc6c36605780062cc78b31e2663a331e5ff38b31e0f43bd258603483c7336244adf03bc0aada490c6008096f37f355da2f79f4379bc800e00fd879181103e6767b8) (WD 52 (gi 0x98989898d4d498988c8c8124cc6e9eb3dc652b30000b318598c266273312a580034830e6608895a0cc6016cddc29ff36f37cba6c65ef39def0000423d0e96bb080a822c0a806ce6004589323faf7f6c03bec36780be000849958932b1132a24cad57f68932b02dcb343848276282b341ce089bc1084c23468b945369f2803108e6dd12bd69000a808307d8b0b30b1585f1004de73447ae70d7035c004731c731c598c6ba14386b35d009eb3a96101a41c073364895b03bc082e4a9e88e1291ef37e42abb8bde7a1bcdc80188ab0e946d22ec20f7b0045873441ae99283fe7b608bb000184cc784cc78466384cc78210c91ff384cc781e877912c3069070399b0112b726c366889a807a08464bd8f79bf8aabb22f79f2de6e1000e8881e18d58e0049e93447af25f3dd2940860f1c02460102b120cafff3c037eafe0ce81f017c0018998f1331e2331c4cc7abfe71331e07a1de8961869070733602256ebd8b28f4108c5348de6fe555da17bcfa27b732001d015d9c40f15c2f5004de734482eff9c08700ec01c8000e631cc62cc4731a87fcce6307a1ba9600348301ccd0d60d044ad2de0daaf8b28608ef06f37c855762f79c00111bcde15c6220733b390041673842af2530998194378da003f007fff3c05bd577300062663c4cc788cc71331e18d2d1ff38998f325861a41c1ccd8112b700fcb9e0216a1663e7bcdfe801f05eebe00038ef3733d0de5bc6990c8f25813c14eaf0049e73a4faf0c93cbde7e01fffcf016f55dcc0018998f1331e2331c4cc7abfe71331e64b0c34838399b02256e01f973c02bf32598f8deeb1de6ff57bcf9bde63bcdccc4c18219266d459403ef24058c14eaf0049e73a50ae379afbffcfaf79bff555de300070998f84cc7c2331e1331f02f7491ff3c2663e325870690781ccdc02256f7323016e729c6f35e45ef3f16f35137a281da940440255dfc308cbf9436024005209364e2eff9ee513f5d946000398c398c2cc4398ca1ff31cc6396001a418073341e72a044ad71e678dcb1ca23c77d917bce42511100213d0e90ae2160540c34600416934402e84c224905c050e204908461034064f09900c031f25319d81bcef807e3fe7e06b800e398f8e63e2cc78e63e0101a07fcf9cc7ce58701a41f01ccde0d213c112b7e0ef408b2f4a18e3bc68ef37f90aaef6379de10c93c6f3a2379bece6546beb97928911204dc7384f2e2b59ec958fef7f6d716dbf500646000824cac24cac2265424cac152988bfb424cac6384813b140acd01f60419c112995c7b65c64ac7e44736e32b1c036c832b3423724235acc62584222a612204de93a502e379ab9ff3af79bfd33dd1800108cc708cc70866308cc729ff308cc7189610348301ccd04f1a044ad3cf5809e2030490197bcf400061f43a06f34171f024f6e6360542049e934462e84c224905c050e265700efb0d9f017c0028a65714cae24cacb373a132b22dcb3a384a013b17159a423d84e033826132badbd803a040670514da7e600ca11cdbd12bd6c800b6544599cc2e4051e73247aeeb9f021c04ec02720020ffcc7fe62ff911d53318d81abb103ae79abb1ddd0041a4c048029157650a7c5c4f29671888b05f20d5ab0ed61c002444582d93145d06108dc3183e265004da7384aaf0d50d0031f099000031ed4d47d07d098031f3154ff9f1379afe379bff555de300070998f84cc7c2331e1331f2bfe784cc7c64b0e0d20f0399b8444ade6379af2323016e72a8bde7e2de6a26f4503b52808804a42bbdb2dfc308cbf9436024005209364eaf7d9d8198de77c06f2fedc0b7200cd800429958a65624ca8a6561d6125fda299599c2404ec58acd04ce09cf339138cef79afd1cdbade68400509f6c16e59a0400a10820ab4b0045c734452e25a418f583fd17bcf807eff9c05baabb300022331c4663886631198e02578587fcc46639896106906073340247fa2256ade9d2f0dc4bdd465a3ff42f79e57bc88968fde260112d20d80b001cb550051e73a51ae48663cce2be01fdfdb80b780333000512657126571132b12657023afd8bfb624cae6384a13b160acd208b6c19c12013c1be0e9b4fd99c57a4736f2ce2a14da62ce42268792490cc5e796893bcc828175004e073a542e5bfc0efc08fc11878ca2510126010291610aec1a4fedff3f1756e3f86f37ff555df18003c2663f0998fc2331f0998fc085c31d1ff3e1331f8c961e0d20f81ccde0663f802256f91d5b8f3856283aa1830ead4702f79fc03ab7188c1a4f3fd9b1dd5ec00da77e005a293857ae7fcd02611bab6a3e02bd574c0002663133188cc44cc6aff91331803d0ed12c034820e66006272802256d0f410a055aac64bb7e05ef3a0c9769000a02b8e20621eac50051a734462eff9f021c03ec01f20018e63c731e2cc715b46ab31e41ff3ce63c009a52c301a41e0399b81ac1a0895b808e31515c17471bcdfc855778bde7c001c46f37b3d0428576858004555070049a7384baf0d50d0031f099018031f0990d0031e43) (gi 0xd4d0d0d50d50d0031e417fcc5ff313fe448fcfc0ff8a3fe22ee8020d260240148abb289fc152b7175cccd6ec44582f9d5a90ed61d08b0590024498a555bb8406b08dc36844c71004dc73241ae417fcc5ff313fe488fcfc0ff883fe22ee8020d260240148abb289fc152b7175cccd6ec44582f9d5a90ed61d08b0590024498a555bb8406b08dc36820d31004dc73241aecd860000b0605af50d0d12531782d8a6b32b5ef3bfc0020ccac332b0a654e9952b84804ec580acd22670484cacbe671138ce146a16f35e43b079c736e4379a880142b72cad3ac284208109e60045a93242af7d81859515984a27c06f80602dc5576c000e631cc62cc443a9a04ba201012e92c0069060399a4895a37db0f33cdcb39447e5ef3a1288900227a1daf39525815053ab00416734402e73ddf0179a7328a1603318e00013096001a410073302895883dfe0cdc00aade784f7f897bcc2ab780800105e870379a439bd60ac0a0279c80049eb2a3c2f7bcfcd642ae3e83025e192401f80018cfec8cfec8a7f624fec931f4133fb2625860d20e07336312b6c76e857d680e1f342f758ef37f301fc6bde7caf798b79b9e260aa0d553016214418004a07384e2f0d5ac100040d08072e446dc17bcfbffcebb9e7f555d8c0010998e1331c23318415d1198e27fcc26638c961069060733422256dc91fe8b31e1bdd422487d4bde78def2124846313055e95d8880b1014eae0049c9384baeb66ff04b497b4fe1ae2c17f4d5aa3000408ff9847fcc21ff21036a10ff9893f8423fe631774041a4812008357649969b396cdfc876b0e36cde1969205b3c815acc031905516db6889bb741e9e400520938512e9447b4035ef37f4155d98000e630e630b31083a9a025c8804025c92c001a4180399a2225686fb30799e372d45ef3904a22200423d0ea9e72a22c0a80a75600456934422e84c224905c050e56c700af85a2f017c00209ff313fe623fe45132be03fe287fc126295a2ee80106931200842aeca13f82cfc613ae62988a948b05f2d5a9076b0e8842a240049ab634aa262628350051e7344aae417fcc5ff313fe46ddc023f3f03fe20ff88bba00834980900522aeca27f054adc5d73335bb11160be756a43b587422c164009126295a06b08dc36820d31004dc73241aecd860000b0605af00eac100040d08072e21))))) (WD 35 (WS 12 2 0x846830) (WD 82 (jI 2413467 0x5a07f015dae3fe6b8fe800036b51cdad472b5a8d96b5185ad4612c034820e6610895a38c4c808f0b25c8d71b0ad0241bcdf2aae417bce06b8f9de699d18a150352bbc39d0509bc2) (WD 92 (jI 131972 0x4828f16) (WD 93 (gi 0x141452531543f20fbb79afe379bff4aaef18001c2331f08cc7c2198f1c252c5f9070c252c8258703483c073370c4adc13c6b16f35c6969209e20d45ef3f1379a88de8a0a757808804a48764f233a0f8e5fc82052293650af7d8185898d919599289f049c5d7ec000e631cc62cc4ccc219849600348301ccd244ad1ff18799e6e59ca23d10035ef3a1288900227a1d421514f39525815051a9004167323cafcf77e0bcd3c0cc7626e07037e51e98001009f370084dc0ccdc0412c20d20c0e668c4ad09b8000fdeffa55bcfa1f8062f79e855bcc80031f43a22f34ec02a8d8150a164004de732472fd970c0663831307a2f79f4427ce06fd3c998000804f427c284f91427c409610348301ccd144ad0427c635091008205e86e26f37e8f9acaf79c7d0ec4de6d0ecb84a7fbca972030440e404e07364d2e4ef32202c71331095ef3d5d0406fd574c000342309a11849e3cd46414ba015190612c034820e661112b479546023a7c3e4b0272de6fd2f79c96056779a71032e248c47da0c3eb6045a7384aaef583e0995c0873644736fa839b7037d3b1dd80028932b8932ba91a62a41cdb24698b070942762c159a4738240a05d404706f83a6d3f5f60648e6de99c5429b4c59c844d0f2527263acf2d127799204e073851ae4007943290c0040d0c092e864817bcfab5ddc0df6909d80011198e2331c43319de2025aeecde20412c20d20c0e668c4ad0d5d0deb0441290af751de6fd53ab25ef3caf7916f36789809ae5f58c69980b02045e73849ae5b37f825a4bc45288e043e2c17f4d5aa3000408ff9847fcc21ff235a8515288856a1482ee8083490240106aec80f4f28969b396cdfc876b0e36cde1969205b3c8344b40319052f85e10b6db444ddba20520938532e6f45f2017d14da7f5185c6000824cac24cac2265461328813288384813b140acd039c1005fd82005c96cf02457cc0bf864736e000142de8862dca64c78845b5a22210761ea08004de9364a2e84c224905c050f1b35602f8331c0c4a87b43c9e7d0eea155d0f43b90000040cc6989502f187911b354f8c3d0096001a41007330889583d2e600fd9f9047a1b16f37b17bcc0f43a3bdb228671192389cbd040422064052273851ae85122810e4050e4097603280e0040d0c092e1b) (WD 44 (WS 12 2 0x8588b4) (WD 52 (WD 38 (WS 12 2 0x84c868) (WD 38 (WS 12 2 0x84c80c) (WD 53 (WS 12 2 0x86a868) (WD 43 (WS 12 2 0x856800) (WD 38 (gi 0xd5253154ff9f3b79afe379bff555de300070998f84cc7c2331e1331f2bfe784cc7c64b0e0d20f0399b8444ade6379af2323016e72a8bde7e2de6a26f4503b52808804a42bbdb2dfc308cbf9436024005209364eaf7d9d818d95984a27c047cc6037c5576c000e631cc62cc401fb3159600348301ccd025c0895a331b0f33cdcb39447e5ef3a1288900227a1d41aed4f39525815054db004167323fae6721f05b3cc801d7fe6037eaba600013318998c46622663016a371ff226633258069041ccc012b34044ad011f13c93d7bf0bde70001113d7ac3d0d916cf2c04c21604c09e790049a73849aee65473e877f7fe780dfaaee6000c4cc78998f1198e2663d5ff38998f325861a41c1ccd88895be91c009a49a44b33c9e86f96f37fc5ef3e0f43bcef372c68e2e654658525d5d4578881e404de7384dae90cc6deb07d4736fabfb701bf00666000a24cae24cae2265624cae0475fb17f6c4995cc70942762c159a4116d833824027837c1d369fd4736f4ce2a14da62ce42268792490cc5e796893bcc828175004e073a52ae5b37f825a4bc67f0c043e2c17f4d5aa3000408ff9847fcc21ff211ff32a7f0847fcc62ee8083490240106aec932d3672d9bf90ed61c6d9bc32d240b67902b59806320a406d4216db6889bb741e9e40052093852ae5bfc0efc08fc11878ca2510126010291610ae3301c7e31f93cf12c37fc0fa3dff4c04dc60008c23983c23983c21cc1c23983c04b43f5a23f2708e60f18a8e303b14702067b05c28d04d43b1112c37e6d5760008949883f66d1044afbf00d5a4f8044b0de21980e3d2648f0825005600666938602e84c224905c050e3fe780d5763025e4fb8f91e877f4557701e877e8000310663c4198f10331c4198f0d4c7103fe710663cc12c301a41c0399b09f8c80895b007e7a080496244f4378ef37ecbde783d0ee228754eeabb0822078dc2f4005a473a58ae2ee4ec00000b0a072e15) (WD 38 (WS 12 2 0x84c800) (WD 53 (jI 2548884 0x1ff3014f0010e484e36bba0041a4c024014455d9594500ead433355908b05f1d5a8876b0e422c1620048498a54aaaa101ac11b86d048f8b0) (WD 38 (gi 0x13d253154ff9f3b79afe379bff555de300070998f84cc7c2331e1331f2bfe784cc7c64b0e0d20f0399b804f1ae02256f31bcd79cb4905e20d45ef3f16f35137a280490c04402521c24f919d07c465fca205209364faf785b14c4cac043ef3be03b80086656332b14ca951a9132aae1202762c0acd2084f3067048995af99c89c677bcd7a1d83dc736e86f35200515b9668200508412045a732422f9d818d9589984a27c047cc6037c50b6c000e631cc62cc401fb3159600348301ccd054db044ad198d8799e6e59ca23c89745ef3a1288900227a1d41aed4f39525815204167323fae6715f05805d0cc674508198e03fc0001198c46634137030663512c01a4103998048d5889580663007ec4da4f58f2f7fa0bde7427ac480023e8708b00b60150d8142049c734452eef0baff9e049c0018998f1331e332bc4cc78389f6331e64b0c34838399b03484e0895be03bc185e044319ef37f2aaed17bcfade6e2001c4f43b9ef0a6c347c960572049e73445ae51223980b1f4bde7ebfe780ff00062663c4cc788cc71331eaff9c4cc7992c30d20e0e66c06909c0895be03bc09c7f2443189604f96f37f2aaeccbde7c960579de6e7103c14488ca880fae0fdf604de73a50ae4324f57bcfe87fcfc0ff001c731f1cc7c598f1cc7c020340ff9f398f9cb0e03483e0399bc1a42782256fc1de81165e9431c778d1de6ff2155ded7bcfcef3a2379bece6546beb97928911204dc7384e2e2eb4f4737d7fcc043f7bc03b80004cc6266311988998c0b8171ff226633258069041ccc06909044ad013c43079eef2aae14737a5ef398e6867b8639e28beb25d696478d269e32041a73a4a2f7c5bfc0efc08fc11878ca2510126010291610ae37a2f14cace02fa29b4febc811800414cac2995849953932a53848013b16159a003fa6c033824132b0802e40b6791457ca0e5908e6dc00050ef44316e532a13045b5a2221076204dc9364a2e84c224905c050e8c8d98c8d71fa8a6780be000027d2c0034831ccc173b08112b492863aab91bcdf355c85ef3a168d48008ba31042a25ade9337840458728352f78a8a8a8a8a8a8a8a8a8a8a8a99c00ec132bc96e59c08faa08211e42b34c00e12c04ec5c7fa3b406704c557cf505a0648adf34e9b4fc8adf34d1cdbc85369c6cd6e19621985e404c89283d2e2943410048259a01060100b100cae42a42f1050050e42a4092103405cf0a9060031e7f424c19881064402060146b100d2eaae84fda7933188f43b023e00040bb0325c0e812c01a41039981e97380895b84100379bec5ef396f34200118fda64f4108c40c4045a928372f0a908c031f9c4a20e0040d08072f9c00ec132bc0a7aa08211e56e59c00e12c04ec5c02b34c3fa3b406704c557cf505a0648adf34e9b4fc8adf34d1cdbc85369c6cd6e19621985e404c89283d2f0a913c031e4b84000050805ae33801d932b88b72ce047c00150208479661700e1282762c0acd2085a8e8670484abe7a96818215be69a9b4fc856f9a64736f2a6d308005996e196805209283eaed1e1c7fcc0c641604be8793c8f43bf0f43bd00004cc6266311988998c062f4f1ff226633258069041ccc03d2e70044ad011c33f2281e86e4379be437243017bce01e87646f6cb46320a83d04262064051a73a52ae4234092103405ce2c57767b00d792282128688200c29180fae37) (gi 0x9898ac8d308c7fcc043cf59f015e5cd3000046631198c43311198d4ff91198cc4b0069040e6608958ad9b007ea7fa17bc241b98bde780008fa1c40571005436050433a0049c732412e7fcc043eae8f80ae1a426c0001198c466310cc4466353fe44663312c01a410399822562124eba13ce6769d409e3534ea985ef3c00047d0e202b889e894d814204dc732432eacac81ff3c0355d8c07f93ee3f81e877f83d0efd0000620cc788331e2066388331e1a98e207fce20cc798258603483807336044adaca6ec47a080496244f4378a8754f90aaed17bcf07a1dc428754eeabb0822078dc2f4005e473a582ead58acacacacacacad786d453a6574f4c33e85b967b16e59e4000824cacc0d43a809952099520e1204ec502b340670409cc118b70ca20831a9202b085b94e3133b791695184736e016e5988899db4cc2c2cf7c0055e9344d2eacacacad32b81f0d5198e013e9823f07a1df87a1de80000866350cc6197f509958866313482212c047330225650f410953f2408607d0d8b075bc8aae4bde61e87443075b47c321103147000051e7384b2e42b42f1054050e2657018950e8663804fd0f27e07a1df83d0ef4000020cc6a0cc6018bd3c132b106631d1e1104b001a4100e66022565f4103cfc827a1b16f6cbc855722f7983d0e886f6cb4312a1822063eac400560738502f0ad0130805c103407bf0ad060031eaf26c7307009fc8ccbf08961bf112c37a000408e60d8177be401b70c5792006dc29fc408a8e01d8a20819e09a87090180c44a4c4eb34445afe4112bee6075c3c9809901ab49c044b0d9103ae1015d3246405e273654af32bc5bb77598e01dfd0efde877a0000998d4cc60b9f1c9958998c5a3c324b00d2083998044adaf410c10c09e86e03bc0de6f9557217bce0f43b3bcd55bb76440c5eac50045a738472f0ad018031f0ad0d0031fff3804fddec3f098a57e26295e8001047fcd813d4a80ff940ff92a3e81177408349048020abb212fed31311527212c495c082628b98056de4d5a901dac38098a564402b680aeaa2636308005a07344eaf9c4230e0040d08072e29cacce60e9a71cbfc00101398328684039f388a72a10d08088961b12a3807628820678009a8744b1e8644a4c46545023332472d61e2c04c40d5a4e41cb58440045132461162a5a005a09324bae22b2abfe7009f4c11f83d0efc3d0ef4000043318a657126562198c32feb0663309600690407330225650f410953f2408607d0d8b075bc8aae4bde61e87443075b515921103147000051e7384bae687fd20ff99616067d06681dd86681dc8000444d0f08345e020bba00834900900402aec8a13115227ab104356a16680814b712f10d5a88ed6183340e084b712a9a1fe41544c405e492e49ae802fed8087e6547e16e59f8b72cf4000849958932b1132a24cad57f68932b11aaec48e1209d8a0acd03382283a48a83190500e2d7a0b729cc4025e5006204736e02dcb3222012e04186cc2c42a74b0055e73851af0810ac031f0ad00c031f253154ff9f3b79afe379bff555de300070998f84cc7c2331e1331f2bfe784cc7c64b0e0d20f0399b8044ade8379af2323016e72a8bde7e2de6a26f4503b52808804a42bbdb2dfc308cbf9436024005209364eaf818d95986f1be802eabfb01be4019b0010ccac6656299530e5997f403968e1202762c0acd20ce0934f762d9e4c57cf7a2fd1cdb800288de8ad6e5342bfcab6b44a10760fb030045a73645afd16f83985c807025e0007318e6316624305a8330866125800690601ccd022569ff8aef86f1a71c9e4155d85ef38002238e4b1e86c8e616c1308b0260690900456736422e732a39f43bfbff3c06fd577300062663c4cc788cc71331eaff9c4cc7992c30d20e0e66c044adc03f91c009a49a44b33c9e86f96f37fc5ef3e0f43bcef372c68e2e654658525d5d4578881e404de7384f2f0c93d5ef3faff9f01bf55de6000e2663e2663e2331e2663e0aef68ff9e2663e64b0e1a41e0e66e044ade01f973c84b150b31f89bc68ef37fd5ef3f26f3a3bcde6732a34f563c94488829d5f004e07384faf7c5b37f825a4bc67f0c043e2c17f4d5aa3000408ff9847fcc21ff211ff32a7f0847fcc62ee8083490240102aec952d3672d9bf90ed61c6d9bc32d240b67902b59806320a406d4216db6889bb741e9e40052093852ae6f45e24cace017d14da7f500646000824cac24cac22654e2654a384813b140acd019c1024cac2005c603941622824cad44736e000142de8862dca649a00458a822210761f604004de9364a2e84c224905c050e204908461034064f3d319da1a4663e356ac027932bf03fc0018998f5331e0e27d26578998f13484e49618690707336044adc03f03bc185e044319ef37f2aaed17bcfade6e2001c4f43b955aa6c347c960572049e73448ae86923410e4050fff3c0ef0b829e000c4cc78998f1995e2663c1c4fb198f13484e49618690707336044adc03f03bc185e044319ef37f2aaed17bcfade6e2001c4f43b9ef0a6c347c960572049e734472fbcd52ff9c043f79bfd33dd1800108cc708cc70866308cc729ff308cc70cf1a089610348301ccd044ad44f5809e2030490197bcf400061f43a06f34171f024f6e6360542049e934472e59f949ff31098a5659c00ff000447c6f41fe18e25dd000834984802002aecaf457c2d5a89138378b56a2076b0e422706880091acfc11311523544c4055e92a3f2e2c57767b00d792282128688200c29180fae815125307fce043ca27c057eca60007318e631662398d43fe67319cb001a4180e66879ca82256807e3ccf372ce511e77da2f79d0944480113d0ea15c85815061a300416734412e84c224905c050eff980475b3cc057ce43c801d800e400013318998c4662266357fc8998cc9601a410733016ad2044ad9ab73c4f096a369bcdf2aae42f79c000449ebd63d0d92d9e68b02609e790045a73a4a2e3fe7008ee6546033bd0efe7a1df40008998e266388cc62663abfe62663992c21a418399a127dc602256e03bc468792425211e86f26f37e555d417bcf03d0ee779b43995127381ae2071091c1004dc73a502f081098031f09900c031e53))))))))) (WD 52 (jI 1411 0x66c3) (WD 52 (jI 2524310 0x7fcf44e62710220909b680bba4041a4c024014455d9580a29c41ab54ccd4e422c17c41ab550ed61c024222c1664c51640aa9258411b863024d190) (WD 86 (gi 0xb0b111317f6f809fde17e02b93437b0005126571e60f17307426574265731c2509d8b056691ce09631fa040721a6b132f4df4b40268e6de8bd344002c4b72ce902cd92108314202004e073247af294d3c8c806fdc047e188fcda014290e0b2e8c3fe7e03bec7f7ed8fef40018b31e22657e42657e331e8cc79a58601a41e399b1112b72bb1d69b1a7c83bc443189b1f596f37f355da17bcf8363fb21bcdedb3c2fb94e8d2115281004dc7364b2f50e020903060040d0a082e9898989898989827f0e219778c415b9a6926f958c211314afc4c52bd0001043fe62bfb712feda07fcd03fe661774041a481200815764a2622a4bd58897802213145caf42cf2356a4ed61804c52b217a16665de14aa26405a2738532f099080031f09900c031e9fc3cdc3a847cd9898a56aab69f01dc001047fcc6fedc57f6d07fcd07fccc5dd020d24120080628351576484c454957c320a7c3782ebc9ab52076b0e83c175200124b874aaa26405607344aaf099000031e37e73a2423e99a0142b0e0aaf099018031f0161d100040d08072f08d0130805c103407bfa76cc137890a110610200c09140d2f042560120020aa6803060100d100daf2c215110c5e9dbfe7009fa1e4f80f4b9c03478683d0efc1e877a00002198c532b8932b40cc68198cc25801a4101ccc28958023833f22bd0d8b7b65e455725ef30f43a21bdb2d215040f410922064055e73850ae2fe08032c012f804c2225fcda446020891411aeb0b0b07cb0b0d4d50d50d0031e7fcf815e15721ad52c2ae40031cc78e63c598e28130d663c83fe79cc784b0cc690780e66e4895b809e863102684187f1bcdfc855778bde7c015446f37b3d042857685800447f950049a7384b2e654d747fcf01dfd0ef4d1e1bf43bd00004cc622657999588e87a8cc6866302581e9041ccc22256809e21807a0841e86e03bc0de6f9557217bce0f43b3bcd5654d6440c5eac50045a73849af0a8ebff3e01dfd0efd3531cbf43bf400062331e332be2995e8331e8331e1ff4a425860d20e07336312b600ffd04048404c9e86f840d8f0de6fe4aaed0bde7c1e87796f37542a34440f15c2f5004e0738502f0b107c031eca9ae8ff9e03bfa1de9a3c37e877a0000998c44caf332b4331a198cc9601a41073308895b4743d621805cf8c1e86e03bc0de6f9557217bce0f43b3bcd5654d6440c5eac50045a738482f0a8ebff3e01dfd0efd3531ca55770f43bf400062331e332be2995e8331e8331e081b1e84b0c1a41c0e66c6256c01ffa0809080993d0df2de6ff8bde7c1e87796f372d4e9242a34440f15c2f5004e0738502f0b1060031ea124f7fe7c03bfa1dfa4a6ed7e877e8000c4663c6657c532bd0663d0663c3fe9484b0c1a41c0e66c6256c01ffa080843189e86f8077b06f37f2557685ef3e0f43bcb79ba94249c440f15c2f5004e0738502e8d860000b0605af51317f6f013fbc2f80af0064c0010932b1e60e2e60d0995a132b31c2413b14159a0e704604f818ee8532b997a6fc8e6dd17a61000a25b9652d00263db2484208fb020049e732442e8c8c81ff3c4412e7807f0a21fe07a1dfc1e877d000044198e24caf1132ba0331d0198e6096101a418073344895a297c2286001c1f387d0420f4371497bfe42aba8bde707a1d88497bfa104b9e0881c6a604005a273852aeff9e03beb8ffb5c7f4000133188995e665686634331992c034820e661112b4af0329ade98218135c6c07781bcdf2aae42f79c1ae3e779a674628541a6f04558f0045a736442ee020903060040d0a082f08d0130805c103407bed4d50d50d0031ff397822800040b0c082f78423100040d08072e45) (WD 53 (WD 44 (gi 0x1512531a581858d98378df4017599580df1e40d80086656332b14ca88a193532aae1202762c0acd24ce09132b62d9e4c57cf7a2f21cb48e6dc001446f456b729db6b44a10760fe9b0045a73443af98f29baefd0f43be097800088663ad24280331a8331a04b081a4180e668a25680995aa29801b510077c88436563d0dc56ef9f22aba97bce1e876216ef980ae440e28e020056073247ae331eabde7955a82f79f03de299300044cc75854406635198d09610d20c1ccd12256c2656d9c5084a47bcdf91040d7bcf7bcd8800627a1dd6740c960560af790045c734432e331e00fcab7717bcf813e821f80af55d980022663ac2a20331a8cc684b0869060e668912b6132b63f6948cc637ba8def3f57bcf37bc8def266260dce56c901620a7570045c73446ae6461e1a72f97129010fde6ff535b4600042331c55e642af30ce250a25840d20c07334312b40331d0788005d08a4560069cbc8bde78b4e5134e90929215205923ca20109480049e93448af54b66ffc4582fc92d25eed5aa3000408ff9847fcc21ff2132d0c803fe141ff082ee8083490240106aec804fe022d9bfacb4da876b0e36cde1969205b3c81fa90031905516db6889bb7414a20005209364f2f7d8185958d983fe729f47e801e03dd2093000046631995c532b142a086634198cc4b0069040e661895801fc778258e9fe4e20d49800e05eeb8000447e43f43551e353604856fe0045c73644ae3fe72a608f88aca23d0ef04bc0000866314cae24cac42384a8331a0663309600690407330a256653f24086003d0423d0d8b075bc8aae4bde61e87443075b515921103147000051e736492e3fe7eceeeb95eebeaf79f822e000c4cc78932bf332bd0cc7a198f325861a41c1ccd8912b7c077830c2088630711e5bcdfcaabb35ef3e40038ef3733d0de7bba9b7e7f25813c1a4270049e7384c2f0d5ac100040d08072e7fcf3e8e702f79f027f73cfe955d8c00084663866578532b850a888663906638c4b081a4180e66862569c91fe8998f0af750c90f297bcf15ef2112423c4c057a5763016014eac0049e9364aae9fc3e1acc7e0f66ef025f160bfa6ad518002047fcc37f6e15fdb0a9a6087fcc83fe631774041a4812008357649c68939acc7c876b0e3acc61f66e06b36821a840338f951ad9e88a3b4412a2c00520936502e6f45e22fece017d14da7f500646000824cac24cac226542af900072c817f40072c8384813b140acd039c10053dc2005c96cf02457d44736e000142de8862dca6a5b5a22210761f604004de9384cae84c224905c050e8c8c331c033a299e75c7fdae3fa0001663573cec198a998a2580069063998444ad132a0b276e77c16b7a41ae365bcdf355c85ef3835c7c8b46add19a6f04558f00458734422ee020903060040d0a082e4234092103405cf78423100040d08072e23) (gi 0xb0b0b11129508c8c70d14f59fd3d67d0008e638e638b318abcc70662a66292c201a41c0399b22256c7fc82433100fc94813d11827abe5bcdf9055770bde7827ace4379bb0ab0e01fc5d80b5dd0049873648aee020903060040d0a082f2531958d5da5986f1bf2005ebbfb6cf43ec000a14cae14cae1265644cae44cae3384a02762e159a426704d98fd010440486b59ef45f1803248e6de0002c3bd146b729d4830d8a10770303f60049e93448ae995c5d30cf916e59f6e60d867818000824caca207f79132b2132b18e1204ec502b340e7043020c6a480ac02dc32805b94e3133b78a00c204736e016e5988899db4cc2c342840055e93249ae5fdbfd2cd23c0c7bb1d40338002e24caf8f307e2e60f8aac1244cafa132be6384b84ec5e0acd38e704ecc0ba163d9a1648d82ccc234da7f94019d11cdbf0b3488d369e65061e807fb6df04000200564734512e29b67590000f84ec77e0002e12657c24caf844caf092ca2089964b132c90709704ec5e05669c39c1382bfb92a4330297c540a4d580a6a90d369fe28033911cdbf029b6434da78cacbf57f36682056493450ae243319338af031d5280067000a2995c532b8932b2132aa26550e12809d8b8acd223382617f680470df002f68aa9b4fcc01944736f39c5405369ce7211343c9248662cc668493bcc822199004de7364eaede6b031f79bf917b3a0338004598e2cc7133188480d03315198a2584034838e6688895b0ff95d3910a60db55d42f79f000623d0ec06f35805511605614740049a732422e84c224905c050e204908461034064e234c532c028153d11c02060146b120eaf614d5125317d81859598944f80df98c05b8a16d8001cc6398c598886bb6b3159600348301ccd244ad198d8799e6e59ca23c89745ef3a1288900227a1daf39525815054db004167323e2e6715f02d9bf9ff36ead180000998c266308cc4866313fe42663192c01a41039982112b63136116a2253d63c555c417bce427ac4400210f43a22d9bcc5ab3885815013ce60049a936482f0d5ac100040d08072e446dc17bcfbffcebb9e7f555d8c0010998e1331c23318415d1198e27fcc26638c961069060733422256dc91fe8b31e1bdd422487d4bde78def2124846313055e95d8880b1014eae0049c9384baeb66ff04b497b4fe1ae2c17f4d5aa3000408ff9847fcc21ff21036a10ff9893f8423fe631774041a4812008357649969b396cdfc876b0e36cde1969205b3c815acc031905516db6889bb741e9e400520938512e2511fdff3805fde6fe02ba30e60008998e266388cc6866393fe62663992c21a418399a22256f015c1d61099eaa64ca17bcf52888800623d0ee9d6c322c0ac0c08b0049c734452e84c224905c050f481f4013f8264a18601029120c2f00eac100040d08072f3028df95460209021e004860142d120e2f2c312a11265708663a743c9f0f562068f0883d0ef60f43bc8000020cc65f18d10331884cac20cc6304b000d20803998244ac8cfc80fa0801e86c2ded9788557117bcc0f43a10ded968440c405609364e2f9bf8434025f03227f2d24601869120eaf317da1a581858d984a27c047806037c5576c000e631cc62cc443a9a04ba201012e92c0069060399a4895a37db0f33cdcb39447e5ef3a1288900227a1daf39525815053ab00416734402e331ca6ebbe87a1de02b89fbfc0b72aba600004331a8583445311309fbf9a622812c00d2080e66144ac165d5820c6a265697a1b15bbe7ebde61e87442ddf202788c2d41103131a20051e7344b2e663d57bcf2ab505ef3e01fa08602deabb300044cc75a5cc0a74320844a74425843483073344895b0b9e3671421291ef37f57bcf7bcd8800627a1dd6740c960560a7570045c73646ae331e00fcab7717bcf813e821f80af55d980022663ac2a20331a8cc684b0869060e668912b6132b63f6948cc637ba8def3f57bcf37bc8def266260dce56c901620a7570045c73446aeff9d0b00bf041b37812f8b05fd356a8c001023fe65534c007fc943fe482ee8083490240106aec805fda88d05396017c876b0e36016183660580a81f42c0312a15160ee889a1e415084005209344d2e86923410e4050eb47ccbb49284a42c80860f1c02460102b1a11ae4a23c998c043ef37e02bd0b4c0002663133188cc45aeca3315258069041ccc222568331b799c4b96a09742f79d4a20400223d0ed3ce548b02a054db0045a7323fae8f7fb9d007092388fcd0006014291c0f2eb0b0b1602ddba226578b31dde8779347867e8779000026632bc636466314cac2663012c07a410399822256c88600f41081e86e01de0379be2aae217bce07a1d8ef3551030bd58a0045a936472f245dc83c8f43bd0c6415557407a1de80002663133188cc44412e60330a19812581e9041ccc2044ad07fc008e1797301e82100f43721bcdfc0bde700f43b42b6a5216fdd00fe20621dacb0051a7364d2f895089a5f5c4331d9a1e4f11e877a8aae807a1de4000010663295557c358b0634beb1d62c082580c690401ccc1225606e481f3f203e82007a1b0ef37997bcc0f43a11bdb2d0881846344005209364e2ecc777a1de589509fa1de40000998cb04b980cc4a3310b041244b0069040e6608895a099542e61e0f41081e86e170bc8379be2aae217bce07a1d8ef3551030baf320045a934452f245dc83c8f43bd0c6415557407a1de80002663133188cc44412e60330a1984258069041ccc2044ad07fc008e1797301e82100f43721bcdfc0bde700f43b42b6a5216fdd00fe20621dacb0051a7364d2ec4a84c331d9a1e4f11e877a8aae807a1de400001066328825cc00cc4a06621d2fa1025800690401ccc12256004ca9f3f203e82007a1b0ef37997bcc0f43a11bdb2d088187af30005209344aaecc73331dde87796254257ba587a1de40000998cafe55a998c570bc912c01a4103998222568198d0b98783d04207a1b8b79be4b323997bce07a1d8ef3551030bbbfa0045a93445af0b1060031f0b10d4031e8d860000b0605ae53)) (WD 53 (jI 2548634 0x3fe700ee013b004e40020bfe6a478120ff953fe5177401069301200a455d945fdaa8908cae066840222c17cead4876b0e000911160b64c516b1082030846e18c2249d8) (WS 12 2 0x86a868))))))))))))))))))) (jI 263556 0xd78d06))))))) (WD 65 (WS 13 3 0x4209054814) (WD 64 (WD 66 (jI 2560663 0x799a1978191cd034000421ff3011c2ee81069209004557648e68000da9a55586004582fc86a10f334376b0cb598c22c14b59b4e71f0017d6cf1a3b4025458) (WD 38 (WS 12 2 0x84c830) (WD 38 (gi 0x1710d113144b7e9b128c00104995808f8e1204ec502b3404526067043eb3108e311aad2f109f244736e4ab482001425b9655ad488908410209ee0049e92839af4d508c8c8c2427c047d71fe8000b31808f4b000d20c73303b806044ad2bc0ce44a16b7a41ae366052f355c85ef3835c7c8814add19a6f04558f0045872a38aee020903060040d0a082f08d0130805c103407bf08d060031f0161d100040d08072f2d29042560120020aa6803060100d100daf9c7cc07fd4247c7ab1068f0b07a1df400004198c047825800d20807330912b0047d62c1f41007a1b17105bc855722f7983d0e887105b4338f9322bc422064056072c422f9bf8434025f03227f2d24601869120eaf7fd7817edc908c4c1c2f79e2aba60001331808f258069041ccc04b318112b404f33183d0420f43710d806f37e97bce4f43b3bcd55ff5e440c5eac50045a72e3f2e29a29c76b0f0bc0cc01e000847fcc0471774106921200839a00abb2009e9a55161809160bf4350a3b587b598c45829d66d2671f201735b3d4a3b444a8b004e052c412e5ead2a0082862d46024600c2b140dae17) (gi 0x9898989898990d7111303613f1c22abb3010663811f04b080d20c0399a044ad700d48109ec4198e6e48f65ef381087244cf43642ac52851e89604c0a7560040692a37af3c811ff8e46060204f930a06060142d140eaf2ca4680670f43752af3e04ece403f003a80004cc6023c9601a410733002256d1bb75318d12250d95499a2bcaab902f79c0004433456a9192206404da72c3caf4d508c8c8cb86401f9213e023bd75f40001198c04789600d2081ccc112b11db968f581622517ae63029792ab90bde71eba8c0a46f298ae18a6a7869080045c72c3baee020903060040d0a082f08d0130805c103407bf08d060031e3ce685f996ac6cf808e3d0efa00004331808f09600690407330225650f410953f221128bd0d8b20ebc8aae4bde61e8744320eb1e7329103147000051e72c3e2f9bf8434025f03227f2d24601869120eae5905fe13824f0340817ef02ca0501c6018691a132e42c97817eb2c1a31307c2f79f824266000c4cc7808f25861a41c1ccd80895b808e2162a041089ba1783d0df2de6fe50d8997bcf93d0ef3bcdd50b25e440f16a001004de72e452f43abc0c77a1de44701b0000998c04792c034820e6600895a0239eac53f3511e86e0427c8379beb1a262f79c0f43b3bcd450eae55ab8ab85ea22064049a72c3eae534538ed61e17819803c00108ff9808e2ee820d2424010abb200ae9a55161809160bf4350a3b587b598c45829d66d2671f339a0235b3d4a3b444a8b004e052c3fae7d0d11508124a25bddb128c00104995808f8e1204ec502b34035a910ce087d66211c623a6d3e213e488e6dc95690400284b72c945262108410209ee0049e92839ae4af90e8506046450e0102b120c2f081098031fde7650520c10800c2b0e0a2edff047a1df924266000c4cc7808f25861a41c1ccd82727f8112b700fcc8584082123d0df2de6fe50d8a17bcf83d0ef3bcddae199c40f1489b5004de72a3d2ea68a70ed61e1ab54c001047fcc0478bba041a48240101ad9e8abb2586a13a69522c3011160bf4ed61d6b31845828eb36899c7ca7340428ed109516004e072c3f2f07d098031f09900c031f11690d713144b7e9b128c00104995808f8e1204ec502b340104f70ce087d66211c62355a5e213e488e6dc95690400284b72c94526135a911210822049e92839af294d508c8c8cd71b00fc909f011c007500004663011e25803482073306908112b0b56ec2250bd725029792ab90bde700008c0a47e868eb8c6f700d8122045c72c3aaee020903060040d0a082f08d0130805c103407bf08d060031e79cd0bf32d58d9f011c7a1df400008663011e12c00d2080e66011791844acca7e4422517a1b1641d79155c97bcc3d0e88641d63ce630f410922064051e72c3eaf042560120020aa6803060100d100dae2e1910c2b7c06fd4247ce8f0b07a1df400004198c047825800d2080733007a5ce08958023eb1613d0d8b882de42ab917bcc1e87443882da2e185e820222064056072c42ae9051e2c0040708072e5860232fbbc2f79f824266000c4cc7808f25861a41c1ccd88895b808e20851bcdfca1b132f79f44e3a6379b8938f1932161570cc44c3b430af6929941204de72c40ae4a930c0048600c2d0a092f0c7c9a8c4c1c2f79e2aba60001331808f258069041ccc0956c8112b403f2ffac998c4f43710d806f37e97bce4f43b3bcd6b86122f1a22064045a72c3aaf710d43818f23fdc4736f10064c0010932b011e3848276282b340fb0219c10027932b082f42ca2829b4fd4736ea563853691959a26e48490d4366bc5c953092049e72e41af2063b9504bc92b2a28480428483102010071c12af099000031f7125318144b7c0f7aaef300071331f011e4b0e1a41e0e66e244adf886c43f1a84cc7c54474779bfe944b78365cf0a25a3bcde66ff829d40c9a853c937c0829d5f004e072c40ae403c7e74da7fd5006786000b824cafa2384b813b1780acd3839c138c6b3d0564e88e201e3c44736fc280788480908118388031cf0443e208502f582250c040ddce8005a4b2a45ae84c224905c050f0cce3e604bea123e8f43bc8aae9800008331808f04b001a4100e660dc9002256008fac583e8200f4363bcdecbde60f43a23882da338f9322bc422063eac40052072c412f4d70ca0a8539e7d3d4bdd705ef3c155d180001198c047c4b0034820399812b30225643e0446f37d4bde710004255c29fa1a15c30601306c09013cf20045c92e3eae8a4d008e3ec803fe5aae4736f13b1d803c00088995808e1c2413b14159a16704009e42b525b1d29b4fcfb0291cdbd3ce614da4cf3c94199aa293001e9eb45d35a204a052e44af3c8df8fc0f437cf013b3998040331c08f804b0801a41800e66882256b8f5628899519136b480de6f9092ed93802f75c04206f3688df8e293bc24b85ea00440e404c892e42af0cb0b704be1923020812600c29140d2f2063b9504bc92b2a28480428483102010071c12af099018031e5b)))) (jI 2691990 0x6ad50d663fa0002087fcc04785dd01069204802155d919acc7ea9a54ac30008b05fddac316b31822c145acda086a10ce3e11e66856b67868ed004a8b0))))
  h (by decide +kernel)
theorem kLT
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8->8<=r->w<=r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0<=cr)
 (cre:0<g->e=1->0<a->i=0->v=0->1<=cr)
 (markn:0<=mark)
 (puren:0<=pure)
 (outn:0<=out)
 (ma1:b=1->k=6->r=7->w=13->g=8->a=4->1<=mark)
 (pu1:i=0->v=0->k=7->r=7->e=1->w=12->g=8->a=3->1<=pure)
 (ou1:k=7->r=6->e=0->g=8->a=1->1<=out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i<=fer)
 (ferPar:fer%2=e)
 (ferHi:fer<=r)
 (syLo:0<=sy)
 (syHi:sy<=1)
 (sy0:fer<r->0<g->e=0->r<2*g->sy=0)
 (sy1:fer<r->0<g->e=1->r<2*g+i-1->sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)<=ch)
 (contact2:M-(M-w)%2<=ch) :
 0<=31262*k+16234*r-15905*e-23567*w-6077*g+67175*i-4356*b-62481*v+2735*a-2735*(a%2)+6077*(4*D)+7118*(g-g%16)+2*z+11640*(if 0<g then e else 0)+8791*cr+3687*mark+6722*pure+1201*out+1636*ch:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=r:=by clear * - rn;omega
  have f10:0<=i+k:=by clear * - ki;omega
  have f11:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f13:0<=z:=by clear * - zn;omega
  have f14:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f15:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f16:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f17:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f18:0<=1+D:=by clear * - lo;omega
  have f19:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f20:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f21:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f22:0<=(-2)*(a/2)+a:=by clear * -;omega
  have f23:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f24:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f25:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f26:0<=15+(16)*(g/16)+(-g):=by clear * -;omega
  have f27:0<=g:=by clear * - g0;omega
  have f28:0<=(-g):=by clear * - g0;omega
  have f29:0<=i+r+(-w):=by clear * - wi;omega
  have f30:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f31:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f32:0<=M+i:=by clear * - mr;omega
  have f33:0<=cr:=by clear * - crn;omega
  have f34:0<=mark:=by clear * - markn;omega
  have f35:0<=pure:=by clear * - puren;omega
  have f36:0<=out:=by clear * - outn;omega
  have f37:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f38:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f39:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f40:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f41:0<=(-fer)+r:=by clear * - ferHi;omega
  have f42:0<=sy:=by clear * - syLo;omega
  have f43:0<=1+(-sy):=by clear * - syHi;omega
  have f44:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f45:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f46:0<=((r-fer)/2)+(-2)*(((r-fer)/2)/2):=by clear * -;omega
  have f47:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f48:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f49:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f50:0<=(-1)+(-5470)*(a/2)+(-24308)*D+(-113888)*(g/16)+(4356)*b+(-1636)*ch+(-8791)*cr+(15905)*e+(6077)*g+(-67175)*i+(-31262)*k+(-3687)*mark+(-1201)*out+(-6722)*pure+(-16234)*r+(62481)*v+(23567)*w+(-2)*z:=by clear * - bad g0;omega
  have f51:(0<=(-z)\/0<=(-1)+z):=by clear * -;omega
  have f52:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f53:(0<=(-((e-u)/4))\/0<=(-1)+((e-u)/4)):=by clear * -;omega
  have f54:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f55:(0<=(-3)+(-u)\/0<=2+u):=by clear * -;omega
  have f56:(0<=(-2)+(-(u/2))\/0<=1+(u/2)):=by clear * -;omega
  have f57:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f58:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have f59:(0<=(-1)+(a/2)+(-fer)+(-i)\/0<=(-(a/2))+fer+i):=by clear * -;omega
  have f60:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f61:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f62:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have f63:(0<=(-4)+(-w)\/0<=3+w):=by clear * -;omega
  have f64:(0<=(-(((r-fer)/2)/2))\/0<=(-1)+(((r-fer)/2)/2)):=by clear * -;omega
  have f65:(0<=(-1)+(-M)+(-2)*i+(-k)+v\/0<=M+(2)*i+k+(-v)):=by clear * -;omega
  have f66:(0<=(-(fer/2))\/0<=(-1)+(fer/2)):=by clear * -;omega
  have f67:(0<=(-1)+(-((M-w)/2))+(-3)*i+(-2)*k+(2)*v\/0<=((M-w)/2)+(3)*i+(2)*k+(-2)*v):=by clear * -;omega
  have f68:(0<=(-1)+(-2)*i+(-k)+v\/0<=(2)*i+k+(-v)):=by clear * -;omega
  have f69:(0<=(-1)+(-u)\/0<=u):=by clear * -;omega
  have f70:(0<=(-2)+(-((M-w)/2))\/0<=1+((M-w)/2)):=by clear * -;omega
  have f71:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f72:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f73:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f74:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  have f75:(0<=(-1)+(-k)\/0<=k):=by clear * -;omega
  have f76:(0<=(-D)\/0<=(-1)+D):=by clear * -;omega
  have f77:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f78:(0<=(-1)+(-ch)\/0<=ch):=by clear * -;omega
  have f79:(0<=(-i)+(-k)+(3)*u\/0<=(-1)+i+k+(-3)*u):=by clear * -;omega
  have f80:(0<=(-u)\/0<=(-1)+u):=by clear * -;omega
  have f81:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f82:(0<=3+(-r)\/0<=(-4)+r):=by clear * -;omega
  have f83:(0<=(-3)+(-((M-w)/2))\/0<=2+((M-w)/2)):=by clear * -;omega
  have f84:(0<=2+(-((r-e)/2))+(-e)\/0<=(-3)+((r-e)/2)+e):=by clear * -;omega
  have f85:(0<=1+(-(z/8))\/0<=(-2)+(z/8)):=by clear * -;omega
  have f86:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  have f87:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f88:(0<=(-2)+(-w)\/0<=1+w):=by clear * -;omega
  have f89:(0<=(-(z/8))\/0<=(-1)+(z/8)):=by clear * -;omega
  have f90:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f91:(0<=(-i)+(-k)+v\/0<=(-1)+i+k+(-v)):=by clear * -;omega
  have f92:(0<=(u/2)+(-(z/8))\/0<=(-1)+(-(u/2))+(z/8)):=by clear * -;omega
  have f93:(0<=4+(-u)\/0<=(-5)+u):=by clear * -;omega
  have f94:(0<=2+(-(u/2))\/0<=(-3)+(u/2)):=by clear * -;omega
  have f95:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  have f96:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have f97:(0<=(-1)+(-((M-w)/2))\/0<=((M-w)/2)):=by clear * -;omega
  have f98:(0<=2+(-(z/8))\/0<=(-3)+(z/8)):=by clear * -;omega
  have f99:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  exact s3 (a8 15 (a8 7 (a8 3 (a8 1 (ab (a/2)) (a8 2 (ab ((r-fer)/2)) (ab (((r-fer)/2)/2)))) (a8 5 (a8 4 (ab D) (ab (fer/2))) (a8 6 (ab M) (ab ((M-w)/2))))) (a8 11 (a8 9 (a8 8 (ab (g/16)) (ab ((r-e)/2))) (a8 10 (ab ((e-u)/4)) (ab (u/4)))) (a8 13 (a8 12 (ab (u/2)) (ab (z/8))) (a8 14 (ab a) (ab b))))) (a8 23 (a8 19 (a8 17 (a8 16 (ab ch) (ab cr)) (a8 18 (ab e) (ab fer))) (a8 21 (a8 20 (ab g) (ab i)) (a8 22 (ab k) (ab mark)))) (a8 27 (a8 25 (a8 24 (ab out) (ab pure)) (a8 26 (ab r) (ab sy))) (a8 29 (a8 28 (ab u) (ab v)) (a8 30 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨f37,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f50,⟨f51,f52⟩⟩,⟨f53,⟨f54,f55⟩⟩⟩,⟨⟨f56,⟨f57,f58⟩⟩,⟨f59,⟨f60,f61⟩⟩⟩⟩,⟨⟨⟨f62,⟨f63,f64⟩⟩,⟨f65,⟨f66,f67⟩⟩⟩,⟨⟨f68,⟨f69,f70⟩⟩,⟨⟨f71,f72⟩,⟨f73,f74⟩⟩⟩⟩⟩,⟨⟨⟨⟨f75,⟨f76,f77⟩⟩,⟨f78,⟨f79,f80⟩⟩⟩,⟨⟨f81,⟨f82,f83⟩⟩,⟨f84,⟨f85,f86⟩⟩⟩⟩,⟨⟨⟨f87,⟨f88,f89⟩⟩,⟨f90,⟨f91,f92⟩⟩⟩,⟨⟨f93,⟨f94,f95⟩⟩,⟨⟨f96,f97⟩,⟨f98,f99⟩⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f14:0<=1+D:=by clear * - lo;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f19:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f20:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f21:0<=(-8)+g:=by clear * - ge gd;omega
  have f22:0<=(-z):=by clear * - zz;omega
  have f23:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f24:0<=(-g)+r:=by clear * - far;omega
  have f25:0<=i+(2)*r+(-w):=by clear * - far;omega
  have f26:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f27:0<=M+i:=by clear * - mr;omega
  have f28:0<=cr:=by clear * - crn;omega
  have f29:0<=mark:=by clear * - markn;omega
  have f30:0<=pure:=by clear * - puren;omega
  have f31:0<=out:=by clear * - outn;omega
  have f32:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f33:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f34:0<=fer+i:=by clear * - ferLo;omega
  have f35:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f36:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f37:0<=sy:=by clear * - syLo;omega
  have f38:0<=1+(-sy):=by clear * - syHi;omega
  have f39:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear * - sy0;first|omega|(by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f40:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f41:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f42:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f43:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f44:(0<=(-2)*(((r-fer)/2)/2)+(-M)+a+ch+(-fer)+g+(-w)\/0<=a+ch+e+(-2)*r):=by clear * - contact1;omega
  have f45:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f46:0<=(-1)+(-5470)*(a/2)+(-24308)*D+(-113888)*(g/16)+(4356)*b+(-1636)*ch+(-8791)*cr+(4265)*e+(6077)*g+(-67175)*i+(-31262)*k+(-3687)*mark+(-1201)*out+(-6722)*pure+(-16234)*r+(62481)*v+(23567)*w+(-2)*z:=by clear * - bad ge;omega
  have f47:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f48:(0<=3+(-(fer/2))\/0<=(-4)+(fer/2)):=by clear * -;omega
  have f49:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f50:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f51:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f52:(0<=9+(-w)\/0<=(-10)+w):=by clear * -;omega
  have f53:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have f54:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f55:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  have f56:(0<=4+(-((r-fer)/2))\/0<=(-5)+((r-fer)/2)):=by clear * -;omega
  have f57:(0<=4+(-((r-e)/2))\/0<=(-5)+((r-e)/2)):=by clear * -;omega
  have f58:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f59:(0<=9+(-k)\/0<=(-10)+k):=by clear * -;omega
  have f60:(0<=2+(u/4)+(-u)\/0<=(-3)+(-(u/4))+u):=by clear * -;omega
  have f61:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f62:(0<=1+(-(((r-fer)/2)/2))+(fer/2)+e+(-fer)\/0<=(-2)+(((r-fer)/2)/2)+(-(fer/2))+(-e)+fer):=by clear * -;omega
  have f63:(0<=12+(-w)\/0<=(-13)+w):=by clear * -;omega
  have f64:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have f65:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f66:(0<=7+(-w)\/0<=(-8)+w):=by clear * -;omega
  have f67:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f68:(0<=3+(-((r-fer)/2))\/0<=(-4)+((r-fer)/2)):=by clear * -;omega
  have f69:(0<=2+(-a)\/0<=(-3)+a):=by clear * -;omega
  have f70:(0<=(-(fer/2))\/0<=(-1)+(fer/2)):=by clear * -;omega
  exact s4 (a8 15 (a8 7 (a8 3 (a8 1 (ab (a/2)) (a8 2 (ab ((r-fer)/2)) (ab (((r-fer)/2)/2)))) (a8 5 (a8 4 (ab D) (ab (fer/2))) (a8 6 (ab (g/8)) (ab M)))) (a8 11 (a8 9 (a8 8 (ab ((M-w)/2)) (ab (g/16))) (a8 10 (ab ((r-e)/2)) (ab (u/4)))) (a8 13 (a8 12 (ab (u/2)) (ab a)) (a8 14 (ab b) (ab ch))))) (a8 22 (a8 18 (a8 16 (ab cr) (a8 17 (ab e) (ab fer))) (a8 20 (a8 19 (ab g) (ab i)) (a8 21 (ab k) (ab mark)))) (a8 26 (a8 24 (a8 23 (ab out) (ab pure)) (a8 25 (ab r) (ab sy))) (a8 28 (a8 27 (ab u) (ab v)) (a8 29 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨f41,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,f45⟩,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩,⟨⟨⟨⟨f53,f54⟩,⟨f55,f56⟩⟩,⟨⟨f57,f58⟩,⟨f59,⟨f60,f61⟩⟩⟩⟩,⟨⟨⟨f62,f63⟩,⟨f64,f65⟩⟩,⟨⟨f66,f67⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=r:=by clear * - rn;omega
  have f6:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f7:0<=a:=by clear * - an;omega
  have f8:0<=z:=by clear * - zn;omega
  have f9:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f10:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f11:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f12:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f13:0<=1+(2)*(n/2)+(-n):=by clear * -;omega
  have f14:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f15:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f16:0<=(-u):=by clear * - near;omega
  have f17:(0<=(-a)+(-2)*g+(4)*n+r+w\/0<=(-2)*g+i+(8)*n+r):=by clear * - near;omega
  have f18:0<=D+(-2)*(n/2):=by clear * - near;omega
  have f19:0<=M+i:=by clear * - mr;omega
  have f20:0<=cr:=by clear * - crn;omega
  have f21:0<=mark:=by clear * - markn;omega
  have f22:0<=pure:=by clear * - puren;omega
  have f23:0<=out:=by clear * - outn;omega
  have f24:0<=fer+i:=by clear * - ferLo;omega
  have f25:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f26:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f27:0<=(-fer)+r:=by clear * - ferHi;omega
  have f28:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f29:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f30:0<=(-1)+(-5470)*(a/2)+(-24308)*D+(-113888)*(g/16)+(4356)*b+(-1636)*ch+(-8791)*cr+(4265)*e+(6077)*g+(-67175)*i+(-31262)*k+(-3687)*mark+(-1201)*out+(-6722)*pure+(-16234)*r+(62481)*v+(23567)*w+(-2)*z:=by clear * - bad ge;omega
  have f31:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f32:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  have f33:(0<=(-(n/2))\/0<=(-1)+(n/2)):=by clear * -;omega
  have f34:(0<=1+(-n)\/0<=(-2)+n):=by clear * -;omega
  have f35:(0<=(-1)+(-((M-w)/2))\/0<=((M-w)/2)):=by clear * -;omega
  exact s5 (a8 13 (a8 6 (a8 3 (a8 1 (ab (a/2)) (a8 2 (ab D) (ab (fer/2)))) (a8 4 (ab (g/8)) (a8 5 (ab M) (ab ((M-w)/2))))) (a8 9 (a8 7 (ab (n/2)) (a8 8 (ab (g/16)) (ab a))) (a8 11 (a8 10 (ab b) (ab ch)) (a8 12 (ab cr) (ab e))))) (a8 19 (a8 16 (a8 14 (ab fer) (a8 15 (ab g) (ab i))) (a8 17 (ab k) (a8 18 (ab mark) (ab n)))) (a8 22 (a8 20 (ab out) (a8 21 (ab pure) (ab r))) (a8 24 (a8 23 (ab u) (ab v)) (a8 25 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f13:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f16:0<=1+D:=by clear * - lo;omega
  have f17:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f18:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f19:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f20:0<=(-2)*(a/2)+a:=by clear * -;omega
  have f21:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f22:0<=(-16)*(g/16)+g:=by clear * -;omega
  have f23:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f24:0<=(-8)+g:=by clear * - ge gd;omega
  have f25:0<=(-z):=by clear * - zz;omega
  have f26:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f27:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f28:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f29:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f30:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f31:(0<=(-v)\/0<=(-1)+a):=by clear * - high ii iv vn;omega
  have f32:(0<=(-v)\/0<=1+(-a)):=by clear * - high ii iv vn;omega
  have f33:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f34:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f35:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f36:0<=M+i:=by clear * - mr;omega
  have f37:0<=cr:=by clear * - crn;omega
  have f38:(0<=(-g)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/0<=(-1)+cr)))))))):=by clear * - cre;first|omega|(by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f39:0<=mark:=by clear * - markn;omega
  have f40:0<=pure:=by clear * - puren;omega
  have f41:0<=out:=by clear * - outn;omega
  have f42:(0<=(-b)\/(0<=(-2)+b\/(0<=5+(-k)\/(0<=(-7)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=12+(-w)\/(0<=(-14)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=3+(-a)\/(0<=(-5)+a\/0<=(-1)+mark)))))))))))):=by clear * - ma1;first|omega|(by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43:(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/(0<=6+(-k)\/(0<=(-8)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=(-e)\/(0<=(-2)+e\/(0<=11+(-w)\/(0<=(-13)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=2+(-a)\/(0<=(-4)+a\/0<=(-1)+pure)))))))))))))))):=by clear * - pu1;first|omega|(by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f44:(0<=6+(-k)\/(0<=(-8)+k\/(0<=5+(-r)\/(0<=(-7)+r\/(0<=(-1)+(-e)\/(0<=(-1)+e\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-a)\/(0<=(-2)+a\/0<=(-1)+out)))))))))):=by clear * - ou1;first|omega|(by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f45:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f46:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f47:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f48:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f49:0<=(-fer)+r:=by clear * - ferHi;omega
  have f50:0<=sy:=by clear * - syLo;omega
  have f51:0<=1+(-sy):=by clear * - syHi;omega
  have f52:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear * - sy0;first|omega|(by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-2)+e\/(0<=(-e)\/(0<=1+(-2)*g+(-i)+r\/0<=(-1)+sy))))):=by clear * - sy1;first|omega|(by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have f54:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f55:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f56:0<=((r-fer)/2)+(-2)*(((r-fer)/2)/2):=by clear * -;omega
  have f57:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f58:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f59:(0<=(-2)*(((r-fer)/2)/2)+(-M)+a+ch+(-fer)+g+(-w)\/0<=a+ch+e+(-2)*r):=by clear * - contact1;omega
  have f60:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f61:0<=(-1)+(-5470)*(a/2)+(-24308)*D+(-113888)*(g/16)+(4356)*b+(-1636)*ch+(-8791)*cr+(4265)*e+(6077)*g+(-67175)*i+(-31262)*k+(-3687)*mark+(-1201)*out+(-6722)*pure+(-16234)*r+(62481)*v+(23567)*w+(-2)*z:=by clear * - bad ge;omega
  have f62:(0<=(-1)+(-((r-fer)/2))\/0<=((r-fer)/2)):=by clear * -;omega
  have f63:(0<=(-1)+(-(((r-fer)/2)/2))\/0<=(((r-fer)/2)/2)):=by clear * -;omega
  have f64:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f65:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f66:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f67:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f68:(0<=11+(-w)\/0<=(-12)+w):=by clear * -;omega
  have f69:(0<=17+(-ch)\/0<=(-18)+ch):=by clear * -;omega
  have f70:(0<=5+(-fer)\/0<=(-6)+fer):=by clear * -;omega
  have f71:(0<=1+(-((e-u)/4))+(-u)\/0<=(-2)+((e-u)/4)+u):=by clear * -;omega
  have f72:(0<=3+(-(fer/2))\/0<=(-4)+(fer/2)):=by clear * -;omega
  have f73:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f74:(0<=2+(-a)\/0<=(-3)+a):=by clear * -;omega
  have f75:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f76:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f77:(0<=7+(-w)\/0<=(-8)+w):=by clear * -;omega
  have f78:(0<=(-D)\/0<=(-1)+D):=by clear * -;omega
  have f79:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f80:(0<=3+(-((r-fer)/2))\/0<=(-4)+((r-fer)/2)):=by clear * -;omega
  have f81:(0<=1+(-(((r-fer)/2)/2))\/0<=(-2)+(((r-fer)/2)/2)):=by clear * -;omega
  have f82:(0<=2+(-ch)\/0<=(-3)+ch):=by clear * -;omega
  have f83:(0<=6+(-r)\/0<=(-7)+r):=by clear * -;omega
  have f84:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f85:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have f86:(0<=(-(((r-fer)/2)/2))\/0<=(-1)+(((r-fer)/2)/2)):=by clear * -;omega
  have f87:(0<=1+(-fer)\/0<=(-2)+fer):=by clear * -;omega
  have f88:(0<=(-(fer/2))\/0<=(-1)+(fer/2)):=by clear * -;omega
  have f89:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have f90:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have f91:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f92:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f93:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  have f94:(0<=1+(-(a/2))\/0<=(-2)+(a/2)):=by clear * -;omega
  have f95:(0<=2+(-(g/8))\/0<=(-3)+(g/8)):=by clear * -;omega
  have f96:(0<=3+(-(u/2))\/0<=(-4)+(u/2)):=by clear * -;omega
  have f97:(0<=16+(-r)\/0<=(-17)+r):=by clear * -;omega
  have f98:(0<=8+(-((r-fer)/2))\/0<=(-9)+((r-fer)/2)):=by clear * -;omega
  have f99:(0<=8+(-u)\/0<=(-9)+u):=by clear * -;omega
  have f100:(0<=15+(-ch)\/0<=(-16)+ch):=by clear * -;omega
  have f101:(0<=8+(-((r-e)/2))\/0<=(-9)+((r-e)/2)):=by clear * -;omega
  have f102:(0<=1+(-(g/16))\/0<=(-2)+(g/16)):=by clear * -;omega
  have f103:(0<=7+(-((r-e)/2))\/0<=(-8)+((r-e)/2)):=by clear * -;omega
  have f104:(0<=7+(-((r-fer)/2))\/0<=(-8)+((r-fer)/2)):=by clear * -;omega
  have f105:(0<=3+(-(((r-fer)/2)/2))\/0<=(-4)+(((r-fer)/2)/2)):=by clear * -;omega
  exact s6 (a8 15 (a8 7 (a8 3 (a8 1 (ab (a/2)) (a8 2 (ab ((r-fer)/2)) (ab (((r-fer)/2)/2)))) (a8 5 (a8 4 (ab D) (ab (fer/2))) (a8 6 (ab (g/8)) (ab M)))) (a8 11 (a8 9 (a8 8 (ab ((M-w)/2)) (ab (g/16))) (a8 10 (ab ((r-e)/2)) (ab ((e-u)/4)))) (a8 13 (a8 12 (ab (u/2)) (ab a)) (a8 14 (ab b) (ab ch))))) (a8 22 (a8 18 (a8 16 (ab cr) (a8 17 (ab e) (ab fer))) (a8 20 (a8 19 (ab g) (ab i)) (a8 21 (ab k) (ab mark)))) (a8 26 (a8 24 (a8 23 (ab out) (ab pure)) (a8 25 (ab r) (ab sy))) (a8 28 (a8 27 (ab u) (ab v)) (a8 29 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f53,⟨f54,f55⟩⟩,⟨f56,⟨f57,f58⟩⟩⟩,⟨⟨f59,⟨f60,f61⟩⟩,⟨⟨f62,f63⟩,⟨f64,f65⟩⟩⟩⟩,⟨⟨⟨f66,⟨f67,f68⟩⟩,⟨f69,⟨f70,f71⟩⟩⟩,⟨⟨f72,⟨f73,f74⟩⟩,⟨⟨f75,f76⟩,⟨f77,f78⟩⟩⟩⟩⟩,⟨⟨⟨⟨f79,⟨f80,f81⟩⟩,⟨f82,⟨f83,f84⟩⟩⟩,⟨⟨f85,⟨f86,f87⟩⟩,⟨⟨f88,f89⟩,⟨f90,f91⟩⟩⟩⟩,⟨⟨⟨f92,⟨f93,f94⟩⟩,⟨⟨f95,f96⟩,⟨f97,f98⟩⟩⟩,⟨⟨f99,⟨f100,f101⟩⟩,⟨⟨f102,f103⟩,⟨f104,f105⟩⟩⟩⟩⟩⟩⟩
private def nJ:=a8 18 (a8 9 (a8 4 (a8 2 (a8 1 iZ j5) (a8 3 nPFp jC)) (a8 6 (a8 5 (ab sV) (ab (a9 (a7 (a7 jt nPa) nPC)))) (a8 7 (ab (a9 (a7 (a7 ju nPY) nPF))) (a8 8 j3 nPFq)))) (a8 13 (a8 11 (a8 10 (ab (a9 (a7 (a7 nPFr li) nPG))) l3) (a8 12 (ab (a9 (a7 qr nPX))) (ab (a9 (a7 (ai (-8) 4) nPO))))) (a8 15 (a8 14 (ab (a9 (a7 (ai (8) 4) nPN))) (ab (a9 (a7 (a7 (a7 (a7 nPd nPC) t5) nPG) nPN)))) (a8 16 (ab (a9 (a7 (a7 (a7 (a7 nPQ nPF) jF) nPH) nPO))) (a8 17 _j nP8))))) (a8 27 (a8 22 (a8 20 (a8 19 nP9 (ab (a9 (a7 (a7 nPM nPC) nPG)))) (a8 21 (ab (aj jx (aj (a9 (a7 nPB nPM)) (a9 (a7 nPT nPp))))) (ab (aj (a9 nPa) (a9 (a7 nPV nPJ)))))) (a8 24 (a8 23 i5 gK) (a8 25 gy (a8 26 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 uc (ai (8) 6)) (ai (-11) 7)) (ai (11) 8)) (ai (-30) 10)) xs) qu) (ai (-9) 13)) (ai (-6) 14)) (ai (17) 16)) (ai (13) 17)))) jO)))) (a8 31 (a8 29 (a8 28 nPq l9) (a8 30 jA jG)) (a8 33 (a8 32 nPFo (ab _y)) (a8 34 (ab (aj (a9 (a7 nP0 nPD)) (a9 (a7 (a7 nPB nP6) nPI)))) (a8 35 t8 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 pV nPl) nPU) (ai (3) 10)) nPQ) nPJ) nPG)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPB (ai (-8) 2)) nPs) nPZ) (ai (-3) 10)) nPd) nPP) nPH)))))))))
private theorem s7 (c:Int.Internal.Linear.Context) (h:present c nJ):False:=
 sumFalse c nJ
  (WD 26 (jI 529540 0x3ee03d4b) (WD 27 (jI 132227 0x68aa) (WD 28 (jI 934540 0x141c5f802018a4a013b002f40088) (WD 29 (jI 132484 0xd40044) (WD 20 (WD 21 (WS 12 2 0x82a838) (WD 30 (WD 31 (jI 934542 0x30d9717e00806281080cf52842e4c4) (WD 32 (WD 33 (jI 263304 0xc804071011c5) (jI 263304 0xc00246043103)) (jI 1205133 0x5d1f0bfc061181e158c4015d0054eb1385f0))) (jI 934542 0x3459717e0080628109801da842e534))) (WD 20 (WD 21 (WS 12 2 0x82a838) (jI 1411 0x203)) (WD 34 (WS 13 3 0x4111050820) (WD 21 (WS 12 2 0x82a838) (WD 35 (jI 525452 0xb078008030a08b0350407141) (jI 529545 0x147d89081020040))))))))))
  h (by decide +kernel)
private def nR:=a8 17 (a8 8 (a8 4 (a8 2 (a8 1 nP9 l3) (a8 3 (ab (a9 (a7 nPn nPR))) nP5)) (a8 6 (a8 5 (ab (a9 (a7 uN nPI))) i5) (a8 7 (ab (a9 (a7 (a7 (a7 (a7 nPn (ai (3) 9)) l1) jF) nPJ))) (ab uC)))) (a8 12 (a8 10 (a8 9 hE O_) (a8 11 (ab (a9 (a7 (a7 (a7 (a7 nPV nPA) mW) nPJ) nPG))) (ab (a9 (a7 (a7 (a7 (a7 nPM nPE) sO) nPP) nPH))))) (a8 14 (a8 13 (ab (a9 (a7 jt nPC))) (ab (a9 (a7 z8 nPF)))) (a8 15 nPEz (a8 16 nP8 Q_))))) (a8 26 (a8 21 (a8 19 (a8 18 (ab xb) (ab jx)) (a8 20 (ab (a9 (a7 nPf nPI))) (ab (a9 (a7 nPa nPA))))) (a8 23 (a8 22 (ab (aj (a9 (a7 (a7 nPR nPA) nPJ)) (a9 (a7 (a7 (a7 nPb i6) nPE) nPJ)))) (ab (a9 (a7 (a7 nPR mU) nPJ)))) (a8 24 (ab (aj (a9 (a7 nPx nPa)) (aj (a9 (a7 nP2 nPY)) (aj xA (a9 (a7 (a7 (a7 nPw nPR) nPA) nPJ)))))) (a8 25 j5 g9)))) (a8 30 (a8 28 (a8 27 gK (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 uc (ai (8) 5)) (ai (-11) 6)) (ai (-7) 7)) (ai (-30) 9)) (ai (-14) 10)) (ai (-4) 11)) (ai (-9) 12)) (ai (-6) 13)) (ai (17) 15)) (ai (13) 16))))) (a8 29 nPq jB)) (a8 32 (a8 31 n8 (ab nPG4)) (a8 33 (ab _v) (a8 34 (ab nPG5) n5)))))
private theorem s8 (c:Int.Internal.Linear.Context) (h:present c nR):False:=
 sumFalse c nR
  (WD 21 (WD 28 (jI 132227 0x74c7) (jI 799373 0x70011182b5003efb7c04786254048)) (WD 28 (jI 132227 0x74c7) (WD 29 (jI 795282 0xfc1e008982a00f55f117d3f672441aa5410) (WD 30 (WD 23 (WS 12 2 0x82e820) (WD 23 (jI 398467 0xf6349) (WD 23 (jI 1411 0x870) (WD 31 (WD 32 (jI 1069715 0x1e51f42220e2a8e096344490c5f8728f225688007a890c) (WD 33 (WD 34 (jI 664461 0x20c09078fc047593430442c41) (jI 934547 0x3f16e71be80806291a8ba30d4be1aade696004e4ba)) (jI 799631 0x38205ec0110c0acc37cdf9468934ec91))) (jI 938898 0x23d8422070a8784e06068442e37e0e5114110d4220))))) (jI 799632 0x3f4008860549061431df0d09624600d0)))))
  h (by decide +kernel)
private def nU:=a8 9 (a8 4 (a8 2 (a8 1 gz (ab uC)) (a8 3 j3 j5)) (a8 6 (a8 5 gK (ab (a9 (a7 (a7 nPFt sO) nPI)))) (a8 7 (ab uy) (a8 8 jC _c)))) (a8 14 (a8 11 (a8 10 (ab (a9 (a7 (a7 (a7 (a7 nPX nPK) pG) nPI) nPJ))) nPEy) (a8 12 nP8 (a8 13 (ab (a9 LT)) (ab (a9 nPE))))) (a8 16 (a8 15 l3 iZ) (a8 17 g9 (a8 18 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 uc (ai (8) 4)) (ai (-11) 5)) (ai (-7) 6)) (ai (-30) 8)) (ai (-14) 9)) jQ) (ai (-9) 11)) (ai (-6) 12)) (ai (17) 14)) (ai (13) 15)))) nPq))))
private theorem s9 (c:Int.Internal.Linear.Context) (h:present c nU):False:=
 sumFalse c nU
  (WD 18 (jI 132227 0x5c66) (jI 799377 0xe002230543e517d628648846094010))
  h (by decide +kernel)
private def n_:=a8 28 (a8 14 (a8 7 (a8 3 (a8 1 g9 (a8 2 i5 nPDj)) (a8 5 (a8 4 hE nPFU) (a8 6 t9 (ab (a9 (a7 R_ nPD)))))) (a8 10 (a8 8 (ab (a9 (a7 Sz nPI))) nPFW) (a8 12 (a8 11 j6 S_) (a8 13 (ab (a9 (a7 (a7 (a7 (a7 nPS nPD) qt) nPN) nPm))) (ab (a9 (a7 (a7 (a7 (a7 nPK nPI) li) nPO) nPo))))))) (a8 21 (a8 17 (a8 15 (ab (a9 (a7 mN nPP))) (a8 16 nPEu (ab (a9 (a7 tb nPZ))))) (a8 19 (a8 18 sX nP8) (a8 20 xt (ab pJ)))) (a8 24 (a8 22 (ab (a9 (a7 nPR nPG))) (a8 23 (ab (a9 (a7 (a7 (a7 nPU lf) nPD) nPO))) (ab (a9 (a7 (a7 (a7 nPZ l1) nPI) nPN))))) (a8 26 (a8 25 (ab (a9 (a7 (a7 (a7 nPQ pS) pg) nPN))) (ab (a9 (a7 (a7 (a7 U_ (ai (5) 11)) t5) (ai (-5) 18))))) (a8 27 (ab (a9 (a7 (a7 uv nPR) nPJ))) (ab (a9 (a7 (a7 Ne nPX) nPP)))))))) (a8 42 (a8 35 (a8 31 (a8 29 _u (a8 30 (ab (aj (a9 xu) (aj xv (aj (a9 (a7 nPx nPI)) (a9 (a7 (a7 (a7 nPw nPQ) nPD) nPN)))))) gz)) (a8 33 (a8 32 (ab (aj pB (aj (a9 nPX) (aj (a9 (a7 nPT nPR)) (aj (a9 nPU) (aj (a9 tj) (aj (a9 (a7 nPB nPQ)) (aj (a9 (a7 nPB nPG)) (aj (a9 (a7 nPB nPH)) zE))))))))) gy) (a8 34 j3 (ab (aj (a9 (a7 gD nPS)) (aj (a9 (a7 nPv nPK)) (aj (a9 (a7 gB nPI)) (aj (a9 (a7 hC nPD)) (aj (a9 (a7 nPB nPX)) (aj xe (aj (a9 xu) (aj xv (aj (a9 nPU) (aj (a9 Im) qj)))))))))))))) (a8 38 (a8 36 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 uc (ai (8) 7)) (ai (-11) 8)) (ai (-7) 9)) (ai (-30) 11)) (ai (-14) 12)) l2) (ai (-9) 14)) qx) (ai (17) 17)) (ai (13) 18)))) (a8 37 i_ nPq)) (a8 40 (a8 39 (ab xz) (ab (aj (a9 (a7 gB nPI)) (a9 (a7 j7 nPD))))) (a8 41 (ab _H) (ab V_))))) (a8 49 (a8 45 (a8 43 qp (a8 44 (ab (aj (a9 (a7 jL nPN)) (a9 (a7 l8 nPO)))) (ab (aj (a9 (a7 gB nPS)) (a9 (a7 j7 nPK)))))) (a8 47 (a8 46 (ab (aj (a9 (a7 (a7 (a7 (a7 nPx nPs) nPX) j9) nPH)) (a9 (a7 (a7 (a7 (a7 nPv nPl) nPR) g8) nPG)))) l9) (a8 48 IO (ab y2)))) (a8 53 (a8 51 (a8 50 t8 (ab (aj (a9 (a7 (ao 11) nPN)) (a9 (a7 t6 nPO))))) (a8 52 (ab (aj (a9 (a7 nPj nPJ)) (a9 (a7 nPu nPP)))) (ab _w))) (a8 55 (a8 54 (ab (aj (a9 (a7 (a7 (a7 jL nPs) nPX) j9)) (a9 (a7 (a7 (a7 l8 nPl) nPR) g8)))) (ab (aj (a9 (a7 (a7 (a7 (a7 nPu (aV 0)) nPV) nPD) g8)) (a9 (a7 (a7 (a7 (a7 nPj g7) nPM) nPI) j9))))) (a8 56 (ab (aj (a9 (a7 (ao 32) nPN)) (a9 (a7 (aW (ao 33)) nPO)))) (ab (aj (a9 (a7 (ao 16) nPS)) (a9 (a7 zq nPK)))))))))
private def bKU:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem sb (c:Int.Internal.Linear.Context) (h:present c n_):False:=
 sumFalse c n_
  (WD 36 (WD 37 (WS 13 3 0x4129044812) (WD 38 (jI 1073811 0x17f27221b02676007c5111a477e5fcb8742e051700271346040) (WD 39 (WD 28 (WS 12 2 0x838826) (WD 40 (jI 394124 0x710d01dd2a932490d0c41) (jI 934802 0x3784f2e203006342c67244742417e68a88ae2872))) (WD 41 (jI 131972 0x480ff15) (WD 42 (WD 40 (bKU 0xacf9f58258607f33f0448c3895e71d2ff0e84e3c09ca2d0a1800e43920c9f69f3e7cf9f3e3723a220488605403f497c2421408f1c4e55000c33910b1e2422843e66d69a4861454201447180ebe0fa01806bdec02d424fccf8030060f45318a97f06900e1060302e40188726183f138716a17c018031a009e00a0bf0054b4586c204a880721c9060f41890bc822028e2c3a95ff13866800900182a05334468b5f0199a3aa5c5200e4028c7261cbe0fa00006b881f80140e23ed20418050a45832f79019b0040584035ee22ad16013a406e9ce51a1240208a301d7c1c41300d7b05e001f99f00600c24298c50afe0d241c2401fb8ab0018872418bdc5a8171c95c61010ac41006148a061ec32c14f4284025020080b120bbe0e209806bc1f41300d744c8f8788462071a803fe8342208f0bf68f11158f408aa121801053930e5e25) (bKU 0x2f62c8e9d3adf9afe0c3f03624c842e160d8e00579dfc366579dc8430472201263920e5ee1f3ecd4f95ed5ff828b502e3040881d23c018a485317bf94c7d80475e402ce7221dbf53e7cfae1ef944f3025b67f7f84c6cc13cb68cd44389b47d7c071b68fa92a0fb9a5100b41c9886f7cf9f41f42e00d74a43109840061585041f07d00c035f42e897216fb0462070b71516a1937c19240d092a197900729c9064fd9383f00afd7e473e0415804c3a036170469228c9fc8a224f0f8d414e402ce7241fbe1702083340081618107c1f40000d783e85e01af07d014035c7143ff13f7040604fd98d8c0c030d22c207e68bca769bfc10560130280d803818234750228b5fc8a3ac023a7201673910edfa3510f30258300202c2820f8017080420c3002058804de3087fe27e210920985fa61d601849160fbe0fa09806bc1c41300d73f853d8b008148403df07504c035d3a1e3d6df811881c6aa41e8343611e2fe6c56011de29a00394e48357a0c485e4110147891224489122448913497fc4c03780924e200408c54da180345afc6886b89338d400514e4c387c2242f00d7bfe2601bc0492710068100315368600d16bf1a21ae24ce35001453930e1e7ce3de6160102b08083e11209806ba524efc088c6fa01852011807895a8802d11b8ad7c0799b8daa4418f8a3000c41c9886f3223000058302df4255f90df80804e84407155440c04d06c587c0e6d8861808e78cc002cc7241ebe11213806bc24fe262830034100315330604cf81ae512671a800929c885ef13f11c2428205f406b00a148a065e43)) (WD 55 (jI 930957 0x4cbf4e1011106115542ccc43b00180) (WD 56 (jI 934800 0x14140479888918712bb00a3a57e156c88653901) (jI 934800 0x280973111230e257601474afc2ad9523b841c0)))))))) (jI 1205139 0x2ff020d8098ec65fb14a9077c268b83a0b83217178266918080))
  h (by decide +kernel)
theorem kLU
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (pol:g=0->w<=0\/1<=i\/2<=a)
 (src:g=0->e=1->i+v=0)
 (ni:0<g->i<=e)
 (limit:g=8->8<=r->w<=r+4+i)
 (crn:0<=cr)
 (cre:0<g->e=1->0<a->i=0->v=0->1<=cr)
 (markn:0<=mark)
 (outn:0<=out)
 (ou1:k=7->r=6->e=0->g=8->a=1->1<=out) :
 0<=14*k+6*r-11*e-13*w+30*i-8*b-17*v+4*a-4*(a%2)+6*(g-g%16)+18*(if 0<g then e else 0)+11*cr+4*mark+9*out:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=i+k:=by clear * - ki;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f13:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f14:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f16:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f17:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f18:0<=g:=by clear * - g0;omega
  have f19:0<=i+r+(-w):=by clear * - wi;omega
  have f20:(0<=(-w)\/(0<=(-1)+i\/0<=(-2)+a)):=by clear * - pol g0;first|omega|(by_contra! tmp;have a0:=pol (by omega);omega)
  have f21:(0<=(-e)\/0<=(-i)+(-v)):=by clear * - src g0 en eu;first|omega|(by_contra! tmp;have a0:=src (by omega) (by omega);omega)
  have f22:0<=cr:=by clear * - crn;omega
  have f23:0<=mark:=by clear * - markn;omega
  have f24:0<=out:=by clear * - outn;omega
  have f25:0<=(-1)+(-8)*(a/2)+(-96)*(g/16)+(8)*b+(-11)*cr+(11)*e+(-30)*i+(-14)*k+(-4)*mark+(-9)*out+(-6)*r+(17)*v+(13)*w:=by clear * - bad g0;omega
  have f26:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f27:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f28:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f29:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f30:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f31:(0<=(-1)+(-w)\/0<=w):=by clear * -;omega
  have f32:(0<=1+(-r)\/0<=(-2)+r):=by clear * -;omega
  have f33:(0<=(-2)*(z/8)+u\/0<=(-1)+(2)*(z/8)+(-u)):=by clear * -;omega
  have f34:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  have f35:(0<=(8)*(g/16)+((r-e)/2)+(-b)+(3)*i+k+(-v)+(-w)\/0<=(-1)+(-8)*(g/16)+(-((r-e)/2))+b+(-3)*i+(-k)+v+w):=by clear * -;omega
  exact s7 (a8 9 (a8 4 (a8 2 (a8 1 (ab (a/2)) (ab (g/8))) (a8 3 (ab (g/16)) (ab ((r-e)/2)))) (a8 6 (a8 5 (ab (z/8)) (ab a)) (a8 7 (ab b) (a8 8 (ab cr) (ab e))))) (a8 14 (a8 11 (a8 10 (ab g) (ab i)) (a8 12 (ab k) (a8 13 (ab mark) (ab out)))) (a8 16 (a8 15 (ab r) (ab u)) (a8 17 (ab v) (a8 18 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f7:0<=a:=by clear * - an;omega
  have f8:0<=z:=by clear * - zn;omega
  have f9:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f10:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f11:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f12:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f13:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f14:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f15:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f16:0<=(-8)+g:=by clear * - ge gd;omega
  have f17:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f18:0<=(-z):=by clear * - zz;omega
  have f19:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f20:0<=(-g)+r:=by clear * - far;omega
  have f21:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have f22:0<=i+(2)*r+(-w):=by clear * - far;omega
  have f23:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f24:0<=cr:=by clear * - crn;omega
  have f25:0<=mark:=by clear * - markn;omega
  have f26:0<=out:=by clear * - outn;omega
  have f27:0<=(-1)+(-8)*(a/2)+(-96)*(g/16)+(8)*b+(-11)*cr+(-7)*e+(-30)*i+(-14)*k+(-4)*mark+(-9)*out+(-6)*r+(17)*v+(13)*w:=by clear * - bad ge;omega
  have f28:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f29:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f30:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f31:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f32:(0<=10+(-w)\/0<=(-11)+w):=by clear * -;omega
  have f33:(0<=1+(-(a/2))\/0<=(-2)+(a/2)):=by clear * -;omega
  have f34:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  exact s8 (a8 9 (a8 4 (a8 2 (a8 1 (ab (a/2)) (ab (g/8))) (a8 3 (ab (g/16)) (ab (u/2)))) (a8 6 (a8 5 (ab a) (ab b)) (a8 7 (ab cr) (a8 8 (ab e) (ab g))))) (a8 13 (a8 11 (a8 10 (ab i) (ab k)) (a8 12 (ab mark) (ab out))) (a8 15 (a8 14 (ab r) (ab u)) (a8 16 (ab v) (a8 17 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=e:=by clear * - en;omega
  have f4:0<=r:=by clear * - rn;omega
  have f5:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f6:0<=a:=by clear * - an;omega
  have f7:0<=z:=by clear * - zn;omega
  have f8:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f9:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f10:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f11:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f12:0<=(-8)+g:=by clear * - ge gd;omega
  have f13:0<=(-u):=by clear * - near;omega
  have f14:0<=cr:=by clear * - crn;omega
  have f15:0<=mark:=by clear * - markn;omega
  have f16:0<=out:=by clear * - outn;omega
  have f17:0<=(-1)+(-8)*(a/2)+(-96)*(g/16)+(8)*b+(-11)*cr+(-7)*e+(-30)*i+(-14)*k+(-4)*mark+(-9)*out+(-6)*r+(17)*v+(13)*w:=by clear * - bad ge;omega
  have f18:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  exact s9 (a8 8 (a8 4 (a8 2 (a8 1 (ab (a/2)) (ab (g/8))) (a8 3 (ab (g/16)) (ab a))) (a8 6 (a8 5 (ab b) (ab cr)) (a8 7 (ab e) (ab g)))) (a8 12 (a8 10 (a8 9 (ab i) (ab k)) (a8 11 (ab mark) (ab out))) (a8 14 (a8 13 (ab r) (ab u)) (a8 15 (ab v) (a8 16 (ab w) (ab z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f14:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f15:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f16:0<=(-2)*(a/2)+a:=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f19:0<=(-8)+g:=by clear * - ge gd;omega
  have f20:0<=(-z):=by clear * - zz;omega
  have f21:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f23:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f24:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f25:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f26:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f27:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f28:(0<=(-g)\/0<=e+(-i)):=by clear * - ni;first|omega|(by_contra! tmp;have a0:=ni (by omega);omega)
  have f29:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f30:0<=cr:=by clear * - crn;omega
  have f31:(0<=(-g)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/0<=(-1)+cr)))))))):=by clear * - cre;first|omega|(by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f32:0<=mark:=by clear * - markn;omega
  have f33:0<=out:=by clear * - outn;omega
  have f34:(0<=6+(-k)\/(0<=(-8)+k\/(0<=5+(-r)\/(0<=(-7)+r\/(0<=(-1)+(-e)\/(0<=(-1)+e\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-a)\/(0<=(-2)+a\/0<=(-1)+out)))))))))):=by clear * - ou1;first|omega|(by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f35:0<=(-1)+(-8)*(a/2)+(-96)*(g/16)+(8)*b+(-11)*cr+(-7)*e+(-30)*i+(-14)*k+(-4)*mark+(-9)*out+(-6)*r+(17)*v+(13)*w:=by clear * - bad ge;omega
  have f36:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f37:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f38:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f39:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have f40:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f41:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f42:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f43:(0<=9+(-w)\/0<=(-10)+w):=by clear * -;omega
  have f44:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f45:(0<=7+(-((r-e)/2))+(-e)+(-2)*u+v\/0<=(-8)+((r-e)/2)+e+(2)*u+(-v)):=by clear * -;omega
  have f46:(0<=(-cr)\/0<=(-1)+cr):=by clear * -;omega
  have f47:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have f48:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f49:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  have f50:(0<=11+(-w)\/0<=(-12)+w):=by clear * -;omega
  have f51:(0<=3+(-u)\/0<=(-4)+u):=by clear * -;omega
  have f52:(0<=6+(-k)\/0<=(-7)+k):=by clear * -;omega
  have f53:(0<=9+(-((r-e)/2))+(-e)+(-2)*u\/0<=(-10)+((r-e)/2)+e+(2)*u):=by clear * -;omega
  have f54:(0<=(-4)+(-(a/2))+(-g)+r+(2)*u\/0<=3+(a/2)+g+(-r)+(-2)*u):=by clear * -;omega
  have f55:(0<=32+(-w)\/0<=(-33)+w):=by clear * -;omega
  have f56:(0<=16+(-k)\/0<=(-17)+k):=by clear * -;omega
  exact sb (a8 10 (a8 5 (a8 2 (a8 1 (ab (a/2)) (ab (g/8))) (a8 3 (ab (g/16)) (a8 4 (ab ((r-e)/2)) (ab ((e-u)/4))))) (a8 7 (a8 6 (ab (u/2)) (ab a)) (a8 8 (ab b) (a8 9 (ab cr) (ab e))))) (a8 15 (a8 12 (a8 11 (ab g) (ab i)) (a8 13 (ab k) (a8 14 (ab mark) (ab out)))) (a8 17 (a8 16 (ab r) (ab u)) (a8 18 (ab v) (a8 19 (ab w) (ab z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f51,f52⟩⟩,⟨⟨f53,f54⟩,⟨f55,f56⟩⟩⟩⟩⟩⟩
private abbrev aC:=aO 13
private abbrev b7:=aO 8
private abbrev aP:=ao 1
private abbrev aX:=aV 13
private abbrev aY:=aV 17
private abbrev aS:=aO 10
private abbrev bo:=aV 10
private abbrev eJ:=ai (-2) 3
private abbrev aG:=aO 15
private abbrev e8:=ai (2) 3
private abbrev aA:=aV 15
private abbrev av:=aO 14
private abbrev aH:=aV 8
private abbrev jR:=ai (3) 13
private abbrev cw:=ai (2) 14
private abbrev ij:=ai (-4) 17
private abbrev aI:=aV 18
private abbrev aZ:=aO 7
private abbrev ci:=aO 20
private abbrev bF:=aV 20
private abbrev aw:=aV 14
private abbrev aq:=aO 16
private abbrev ap:=aV 16
private abbrev aN:=aO 18
private abbrev bD:=aO 1
private abbrev eB:=ai (-2) 5
private abbrev dj:=ai (2) 5
private abbrev uk:=ai (2) 0
private abbrev aT:=aV 7
private abbrev aL:=aV 11
private abbrev aF:=ao 2
private abbrev fi:=ai (-4) 4
private abbrev o0:=ai (4) 4
private abbrev jS:=ao 16
private abbrev aB:=aO 12
private abbrev aJ:=aO 9
private abbrev cx:=ai (-2) 2
private abbrev bt:=aO 19
private abbrev dk:=ai (2) 2
private abbrev al:=aO 11
private abbrev il:=ai (-2) 12
private abbrev b9:=aV 19
private abbrev zR42:=ai (-6) 0
private abbrev gS:=aV 0
private abbrev bQ:=aO 0
private abbrev bE:=aV 3
private abbrev bu:=aO 3
private abbrev bf:=aV 4
private abbrev a_:=aO 4
private abbrev aR:=aV 5
private abbrev bj:=aO 5
private abbrev ba:=ao 3
private abbrev bx:=aV 6
private abbrev bA:=aO 6
private abbrev cH:=ai (2) 13
private abbrev bW:=aV 1
private abbrev eK:=ai (-2) 13
private abbrev eL:=ai (-2) 14
private abbrev dp:=ai (2) 4
private abbrev dU:=ai (-2) 4
private abbrev aM:=aV 9
private abbrev gT:=ai (2) 10
private abbrev lj:=ai (-4) 13
private abbrev dB:=ai (2) 11
private abbrev aQ:=aV 12
private abbrev lk:=ai (3) 11
private abbrev eC:=ai (2) 12
private abbrev gV:=ai (-4) 16
private abbrev aK:=aO 17
private abbrev bH:=aO 2
private abbrev dC:=ai (-2) 9
private abbrev eM:=ai (-2) 10
private abbrev bZ:=ai (2) 16
private abbrev o1:=ai (-4) 19
private abbrev dD:=aO 22
private abbrev dA:=aV 22
private abbrev eN:=ai (-2) 8
private abbrev jc:=ai (2) 8
private abbrev gh:=ai (2) 17
private abbrev bJ:=aO 21
private abbrev jT:=ai (-4) 14
private abbrev cN:=aV 21
private abbrev bM:=aV 2
private abbrev bV:=ao 4
private abbrev dF:=ai (2) 7
private abbrev e7:=ai (-2) 7
private abbrev eD:=ai (-2) 15
private abbrev im:=ai (2) 19
private abbrev eF:=ai (2) 15
private abbrev je:=ai (2) 6
private abbrev eH:=ai (-2) 6
private abbrev o2:=ai (3) 10
private abbrev zR92:=ai (-4) 0
private abbrev jV:=ai (4) 9
private abbrev eQ:=ai (-2) 17
private abbrev bI:=ao 5
private abbrev jW:=ai (-3) 5
private abbrev jg:=ai (-8) 2
private abbrev hN:=ai (8) 2
private abbrev hO:=ao 8
private abbrev cj:=ao 6
private abbrev bl:=ao 7
private abbrev dH:=ai (2) 1
private abbrev hP:=ai (4) 5
private abbrev cP:=ai (-4) 5
private abbrev io:=ai (4) 10
private abbrev dI:=ai (-2) 11
private abbrev ip:=ai (3) 12
private abbrev cy:=ai (-2) 16
private abbrev iu:=ai (-2) 0
private abbrev fk:=ai (2) 9
private abbrev cQ:=ao 10
private abbrev fo:=ao 11
private abbrev dJ:=ao 9
private abbrev gl:=ao 12
private abbrev e9:=ai (-2) 1
private abbrev hQ:=ai (-8) 1
private abbrev ee:=ai (8) 1
private abbrev bG:=aO 23
private abbrev bq:=aV 23
private abbrev bN:=aV 27
private abbrev dK:=aO 25
private abbrev cm:=aV 25
private abbrev se:=a9 aC
private abbrev yu:=a9 b7
private abbrev eR:=a7 aP aX
private abbrev sj:=a9 aS
private abbrev gm:=a7 aP bo
private abbrev yv:=a9 aG
private abbrev sk:=a9 aZ
private abbrev zR130:=a9 ci
private abbrev ll:=a7 av aA
private abbrev zR132:=a7 aP bD
private abbrev cB:=a7 aP uk
private abbrev dV:=a9 aL
private abbrev cq:=a9 aY
private abbrev aD:=aW aF
private abbrev ef:=aW jS
private abbrev o3:=a9 aJ
private abbrev ak:=aW aP
private abbrev zR140:=a9 bQ
private abbrev zR141:=a9 bE
private abbrev yw:=a9 bo
private abbrev hR:=a9 a_
private abbrev yz:=a9 bj
private abbrev aU:=aW ba
private abbrev zR146:=a9 bf
private abbrev bO:=a9 aA
private abbrev zR148:=a9 bx
private abbrev lm:=a9 aX
private abbrev ji:=a7 aP aM
private abbrev o4:=a7 aP bx
private abbrev o5:=a9 bu
private abbrev ss:=a9 aq
private abbrev fs:=a9 aT
private abbrev o6:=a9 al
private abbrev o7:=a9 bA
private abbrev jk:=a7 aP aL
private abbrev su:=a7 aP aH
private abbrev yA:=a9 av
private abbrev yB:=a9 bt
private abbrev eT:=a9 b9
private abbrev cO:=a9 ap
private abbrev yC:=a9 aH
private abbrev lq:=a9 aQ
private abbrev iy:=a7 aP aA
private abbrev iz:=a7 aP aQ
private abbrev lr:=a7 aP bM
private abbrev o8:=a9 aM
private abbrev iI:=a7 ba bM
private abbrev bm:=aW bV
private abbrev zR171:=a9 bD
private abbrev ls:=a9 aB
private abbrev zR173:=a7 aT o2
private abbrev yD:=a9 aK
private abbrev jl:=a7 bx dC
private abbrev lv:=a7 bQ bD
private abbrev bK:=aW bI
private abbrev be:=aW hO
private abbrev lw:=a7 ba o0
private abbrev bC:=aW cj
private abbrev jm:=a7 ba bE
private abbrev cT:=aW bl
private abbrev zR183:=a9 aN
private abbrev dW:=a9 aI
private abbrev iJ:=a7 ba hP
private abbrev fu:=a7 aP bE
private abbrev iK:=a7 aF bW
private abbrev hS:=a7 aP gS
private abbrev dL:=aW fo
private abbrev bP:=aW dJ
private abbrev zR191:=a7 aP aT
private abbrev hT:=aW gl
private abbrev fv:=a7 aP bW
private abbrev go:=a7 aP aR
private abbrev ly:=a7 ba aL
private abbrev iL:=a7 aP je
private abbrev dY:=aW cQ
private abbrev fz:=a7 aP bf
private abbrev lz:=a7 bD cx
private abbrev iM:=a7 bl aY
private abbrev jo:=a7 aP dH
private abbrev lS:=a7 bI b9
private abbrev dZ:=ab se
private abbrev c9:=ab yu
private abbrev cU:=ab sj
private abbrev yE:=a9 gm
private abbrev bL:=ab yv
private abbrev cW:=ab sk
private abbrev fD:=ab zR130
private abbrev zR210:=a9 zR132
private abbrev zR211:=a7 aD aG
private abbrev cv:=ab o3
private abbrev eg:=a7 ak zR42
private abbrev lT:=a7 ak ci
private abbrev lU:=a7 ak gS
private abbrev sv:=a7 ak bu
private abbrev zR217:=a7 ak aS
private abbrev eh:=a7 ak bf
private abbrev lV:=a7 ak aR
private abbrev yF:=a7 ak a_
private abbrev zR221:=a7 ak aG
private abbrev hU:=a7 ak bE
private abbrev yG:=a7 ak bA
private abbrev yH:=a7 ak aC
private abbrev o9:=a7 ak bW
private abbrev gp:=a9 o4
private abbrev eU:=ab ss
private abbrev hV:=ab yz
private abbrev cF:=ab o6
private abbrev cZ:=ab o7
private abbrev yI:=a9 su
private abbrev e5:=ab yA
private abbrev ei:=ab yB
private abbrev sx:=a7 ak bH
private abbrev yJ:=a7 ak b7
private abbrev zR236:=a7 ak aB
private abbrev zR237:=a9 lr
private abbrev yK:=a7 aD bH
private abbrev zR239:=a7 ak aJ
private abbrev lW:=a7 ak bt
private abbrev iN:=a7 bm bH
private abbrev sB:=a7 ak bD
private abbrev dM:=ab ls
private abbrev lX:=a7 zR173 dB
private abbrev fH:=ab yD
private abbrev zR246:=a7 cB bx
private abbrev hW:=a7 ak al
private abbrev hY:=a7 ak zR92
private abbrev fM:=a7 ak bM
private abbrev lY:=a7 ak aX
private abbrev zR251:=a7 ak bj
private abbrev iO:=a7 ak bQ
private abbrev jp:=a7 bm bu
private abbrev di:=ab zR183
private abbrev iP:=a7 aD bu
private abbrev lZ:=a7 ak aK
private abbrev iQ:=a7 aU bD
private abbrev iR:=a7 ak aq
private abbrev iS:=a7 ak aZ
private abbrev l_:=a7 cB aH
private abbrev m8:=a7 lr e8
private abbrev fN:=a9 zR191
private abbrev iT:=a7 aD aZ
private abbrev iU:=a7 aD bD
private abbrev iV:=a7 aD bj
private abbrev m9:=a7 be al
private abbrev zR267:=a7 fv dk
private abbrev jr:=a7 aD bA
private abbrev ma:=a7 ak av
private abbrev mb:=a7 aD a_
private abbrev iW:=a7 ak aA
private abbrev zR272:=a7 ak aN
private abbrev iX:=a7 bP aK
private abbrev mf:=a7 ak aI
private abbrev hZ:=ab yE
private abbrev el:=ab zR210
private abbrev eo:=a9 zR211
private abbrev zR278:=a9 lU
private abbrev yL:=a9 sv
private abbrev sC:=a9 zR217
private abbrev zR281:=a9 eh
private abbrev zR282:=a9 lV
private abbrev sD:=a9 yF
private abbrev i0:=a9 zR221
private abbrev zR285:=a9 yG
private abbrev sF:=a9 yH
private abbrev eV:=ab yI
private abbrev dN:=a9 sx
private abbrev zR289:=a9 yJ
private abbrev zR290:=a9 zR236
private abbrev zR291:=a9 yK
private abbrev yM:=a9 zR239
private abbrev zR293:=a9 o9
private abbrev eW:=a9 sB
private abbrev zR295:=a9 zR246
private abbrev i1:=a9 zR251
private abbrev mi:=a7 lU bW
private abbrev zR298:=a9 hU
private abbrev zR299:=a9 zR267
private abbrev gq:=a9 zR272
private abbrev zR301:=aj zR278 zR140
private abbrev zR302:=aj zR141 yL
private abbrev zR303:=aj yw sC
private abbrev zR304:=aj zR281 hR
private abbrev zR305:=aj zR282 yz
private abbrev zR306:=aj zR146 sD
private abbrev iY:=aj bO i0
private abbrev zR308:=aj zR148 zR285
private abbrev zR309:=aj lm sF
private abbrev zR310:=aj yC zR289
private abbrev zR311:=aj lq zR290
private abbrev zR312:=aj zR237 zR291
private abbrev zR313:=aj o8 yM
private abbrev zR314:=aj zR293 zR171
private abbrev i2:=ab zR295
private abbrev zR316:=aj zR298 o5
private abbrev fb:=ab zR299
private abbrev bB:=ab zR301
private abbrev fQ:=ab zR302
private abbrev dP:=ab zR303
private abbrev ep:=ab zR304
private abbrev ew:=ab zR305
private abbrev gr:=ab zR306
private abbrev fW:=ab zR308
private abbrev gx:=ab zR309
private abbrev e6:=ab zR310
private abbrev i3:=ab zR311
private abbrev dQ:=ab zR312
private abbrev i4:=ab zR313
private abbrev eA:=ab zR314
private abbrev g6:=ab zR316
private def mj:Lean.RArray Formula:=(a8 24 (a8 12 (a8 6 (a8 3 (a8 1 dZ (a8 2 c9 (ab (a9 (a7 eR aY))))) (a8 4 cU (a8 5 hZ (ab (a9 (a7 (a7 eJ bo) aG)))))) (a8 9 (a8 7 (ab (a9 (a7 (a7 e8 aS) aA))) (a8 8 bL (ab (a9 (a7 aC av))))) (a8 10 (ab (a9 (a7 (a7 (a7 (a7 aH jR) cw) ij) aI))) (a8 11 cW fD)))) (a8 18 (a8 15 (a8 13 (ab (a9 (a7 (ai (-64) 6) ci))) (a8 14 (ab (a9 (a7 (ai (64) 6) bF))) (ab (a9 (a7 (a7 (a7 (a7 aw aG) aq) aI) bF))))) (a8 16 (ab (a9 (a7 (a7 (a7 ll ap) aN) ci))) (a8 17 el (ab (a9 (a7 (a7 bD eB) aq)))))) (a8 21 (a8 19 (ab (a9 (a7 (a7 aP dj) ap))) (a8 20 (ab (a9 (a7 cB aT))) (ab dV))) (a8 22 (ab (a9 (a7 (a7 aC aG) aI))) (a8 23 (ab (aj cq eo)) (ab (a9 (a7 (a7 fi aS) aq)))))))) (a8 36 (a8 30 (a8 27 (a8 25 (ab (a9 (a7 (a7 (a7 aP o0) bo) ap))) (a8 26 (ab (a9 (a7 ef aB))) cv)) (a8 28 (ab (a9 (a7 (a7 (a7 (a7 cx aS) aB) aq) bt))) (a8 29 (ab (a9 (a7 (a7 (a7 aP dk) bo) ap))) (ab (aj (a9 (a7 (a7 (a7 (a7 bo al) il) ap) b9)) (a9 (a7 (a7 (a7 aS aL) aq) bt))))))) (a8 33 (a8 31 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-255) 1)) (ai (-24) 8)) (ai (-10) 9)) (ai (186) 10)) (ai (285) 11)) (ai (-900) 13)) (ai (-285) 14)) (ai (-441) 15)) (ai (882) 17)) (ai (153) 18)) (ai (-30) 19)) (ai (-30) 20)))) (a8 32 (ab (aj (a9 bF) (a9 lT))) bB)) (a8 34 fQ (a8 35 dP ep)))) (a8 42 (a8 39 (a8 37 ew (a8 38 (ab (aj (a9 (a7 aU b9)) (a9 (a7 aF bt)))) gr)) (a8 40 (ab iY) (a8 41 (ab (aj (a9 (a7 hU aG)) (a9 (a7 bu aA)))) fW))) (a8 45 (a8 43 (ab (aj (a9 (a7 (aW (ao 56)) b9)) (a9 (a7 (ao 55) bt)))) (a8 44 (ab (aj (a9 (a7 aD aI)) (a9 (a7 aP aN)))) gx)) (a8 46 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bD bu) aL) cH) cw) aA) ap) (ai (-3) 17)) aN) ci)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 o9 bE) al) eK) eL) aG) aq) (ai (3) 17)) aI) bF)))) (a8 47 (ab (aj (a9 (a7 eh (ai (16) 6))) (a9 (a7 a_ (ai (-16) 6))))) (ab (aj (a9 (a7 (a7 (a7 sv dp) aR) aA)) (a9 (a7 (a7 (a7 bE dU) bj) aG))))))))))
private theorem qI (c:Int.Internal.Linear.Context) (h:present c mj):False:=
 sumFalse c mj
  (WD 31 (WD 29 (WS 22 18 0x1320e80083c16e0e05b8360140d03d83236c0a0018261fe0804c81c16e0580181436c0409000e042021b900403000aa0000) (WD 32 (WS 13 3 0x410104c814) (WD 33 (WD 22 (WD 34 (WD 35 (WS 21 16 0xb702304211372058030400781d0020f00a0685b8303fc141fe080990385b8166d80824003818004e7000) (WD 36 (WS 14 5 0x1048811884420b8824) (WS 21 15 0x3fc120d8089b902c0182003c0e8ff07c0083c0281a36c0a8ff0507f8224740f24003818004e7000))) (WD 37 (WS 21 14 0xff095b902c0182023a0e8ff07c0083c0281a36c0a8ff0408e81e480073ae02018004e7000) (WD 38 (WD 36 (WD 39 (WD 40 (WS 13 4 0x8282139018808) (WS 13 4 0x828211101c80a)) (WS 20 16 0xd904e250489502c030400f03a0083c050347f828128247f8200381c12816490126c00855002e7000)) (WD 39 (WD 40 (WS 13 4 0x8282139018808) (WS 13 4 0x828211101c80a)) (WS 22 17 0xd904e3fc1224804c0981109502c00c1000f03a0020f0050342480c07f8281fe0880381c04a05849012154008e7000))) (WS 22 16 0x8e81300f04a6e40b0030401fe0f80083c0140d08e82e36c0a88e8281fe0808e81e240038eb808030008e7000)))) (WS 13 4 0x4164109018808)) (WS 22 15 0x33f0420181001e03a0040f00a0340de0a8ff0283fc0801e01e1fe0499f80a31e0197400425e00b42000)))) (WD 22 (WD 41 (WS 18 3 0x20052020f8081a) (WD 32 (WS 13 3 0x410104c814) (WD 42 (WD 39 (WD 29 (WS 25 18 0x9907403d8540018205b8014837205800083c04c81c02640d800a0680db02803fc1001320700b70300db01004800700420200180040e7000) (WD 43 (WD 34 (WS 21 14 0xd80885b8560781d00c103720580083c0281a1fe0a0ff0400f01e3fc083ae0381800542800) (WD 40 (WS 13 4 0x8282139018808) (WS 13 4 0x828211101c80a))) (WD 44 (WD 40 (WS 13 4 0x8282139018808) (WD 45 (WS 19 13 0x7f85ab10a03c0e818203a82c01078140d2dc157081cf901db0028600167800) (WD 46 (WS 14 9 0x205c2160856213883020708182040806) (WD 47 (WS 13 5 0x105e417209101c80a) (WS 14 12 0x417a05c216985060b082a20a0822407881a2038800))))) (WD 40 (WS 13 4 0x8282139018808) (WS 21 15 0x360141ce0b00f03a018206e40b001078050342dc151fe0a0ff0400f01e3fc083f0038d80140c002))))) (WD 29 (WS 25 18 0x9907409004e01ec2a000c102dc00a41b902c00041e02640e013206c00503406d81401fe08009903805b81806d80800420200180040e7000) (WD 45 (WS 20 13 0xff05a1e03aa084e060407502c0103c0a034b702ae101c7f80a5880818002cf000) (WS 22 15 0x6f05a0780ea0e84e018101e302c0040f00a0345b80a16e020234078b70120de0310f80833c00a3d000)))) (WD 40 (WS 23 16 0x6ba0a0078150030207800522700580040f00501a00a82a23a0503fc0800f00c08e81235d0189a2020534011ce000) (WS 23 16 0x2e80a0078150030207800522700580040f00501a00a82a23a0503fc0800f00c08e8124d101c2e8028534011ce000))))) (WD 29 (WS 22 18 0x1320e89002c16e0f80083c16e0e05b8360140d03d83236c0a0018261fe0804c81c006050db010042021b900403000aa0000) (WD 32 (WS 13 3 0x410104c814) (WD 33 (WS 13 4 0x82120b1018808) (WS 22 15 0x1b00420181001e03a31e0b00103c0280d03782a3fc0a0ff0200780787f8123600297400425e00b42000))))))
  h (by decide +kernel)
private def mq:Lean.RArray Formula:=(a8 8 (a8 4 (a8 2 (a8 1 cv (ab hR)) (a8 3 (ab (a9 (a7 ji aX))) (ab gp))) (a8 6 (a8 5 (ab (a9 (a7 (a7 (a7 (a7 bf (ai (3) 9)) gT) lj) aw))) (ab o5)) (a8 7 eU el))) (a8 12 (a8 10 (a8 9 (ab (a9 (a7 cB bE))) (ab (a9 (a7 (aW (ao 64)) aZ)))) (a8 11 (ab (a9 (a7 aT al))) (ab (a9 (a7 (a7 aJ dB) aw))))) (a8 14 (a8 13 hV (ab (a9 (a7 (a7 (a7 (a7 cx bA) b7) aB) aG)))) (a8 15 (ab (a9 (a7 (a7 (a7 aP dk) bx) aQ))) (a8 16 (ab (aj fs (a9 (a7 aZ (ai (-4) 8))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-255) 1)) (ai (-24) 4)) (ai (-10) 5)) (ai (186) 6)) (ai (285) 7)) (ai (-900) 9)) (ai (-285) 10)) (ai (-441) 11)) (ai (882) 13)) (ai (153) 14)) (ai (-30) 15)) (ai (-30) 16)))))))))
private theorem qL (c:Int.Internal.Linear.Context) (h:present c mq):False:=
 sumFalse c mq
  (WD 15 (WS 12 2 0x81e812) (WS 22 17 0x781e0040801e01c0780680a01802a059a40141fe048030103fc0381e00c00c0288e8082e80193800429a00b06000))
  h (by decide +kernel)
private def ms:Lean.RArray Formula:=(a8 16 (a8 8 (a8 4 (a8 2 (a8 1 cF cZ) (a8 3 (ab (a9 (a7 jk ap))) eV)) (a8 6 (a8 5 (ab (a9 (a7 (a7 dU aH) av))) (ab (a9 (a7 (a7 dp b7) aw)))) (a8 7 e5 (ab (a9 (a7 (a7 (a7 (a7 bx lk) eC) gV) aY)))))) (a8 12 (a8 10 (a8 9 hV ei) (a8 11 (ab (a9 (a7 (ai (-64) 2) aJ))) (ab (a9 (a7 (a7 (a7 (a7 aQ av) aG) aY) b9))))) (a8 14 (a8 13 (ab (a9 (a7 (a7 (a7 (a7 aB aw) aA) aK) bt))) (ab (a9 (a7 cB aR)))) (a8 15 (ab dN) (ab eT))))) (a8 24 (a8 20 (a8 18 (a8 17 (ab (a9 (a7 b7 ap))) bL) (a8 19 (ab bO) (ab (aj (a9 (a7 (a7 (a7 (a7 aR dC) aC) av) aK)) (a9 (a7 (a7 (a7 dC al) cH) av)))))) (a8 22 (a8 21 (ab (aj cO (a9 (a7 aD av)))) (ab (a9 (a7 (a7 (a7 bD aM) al) av)))) (a8 23 (ab (a9 (a7 ef aS))) cW))) (a8 28 (a8 26 (a8 25 (ab (a9 (a7 (a7 (a7 eJ b7) aS) aN))) (ab (a9 (a7 (a7 (a7 aP e8) aH) aX)))) (a8 27 (ab (aj (a9 (a7 (a7 (a7 (a7 aH aJ) eM) aA) aI)) (a9 (a7 (a7 (a7 b7 aM) aG) aN)))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-255) 1)) (ai (-24) 6)) (ai (-10) 7)) (ai (186) 8)) (ai (285) 9)) (ai (-900) 11)) (ai (-285) 12)) (ai (-441) 14)) (ai (882) 16)) (ai (153) 17)) (ai (-30) 18)) (ai (-30) 19)))))) (a8 30 (a8 29 bB ep) (a8 31 e6 (a8 32 i3 gr))))))
private theorem qM (c:Int.Internal.Linear.Context) (h:present c ms):False:=
 sumFalse c ms
  (WD 19 (WD 20 (WD 26 (WS 27 20 0x183068060c0a00864130002836021906404320c000c817007682c04fb054000c09219000e000781a018902c0432050087c090114010038d01c043e01810140100f9000) (WD 28 (WS 13 3 0x40e1034810) (WD 29 (WS 13 4 0x81d2031014806) (WD 30 (WS 20 15 0x1283cb303a030380f03495028008360502e7f82a1282403816128124900e598085500267800) (WD 31 (WS 20 15 0x6783e1003cf803a030380f0340b028008360502e7f82a100221001e1f0186b80e7c00877802) (WS 21 15 0x36c0f842074030380781a6e40a00106c0502e3fc1516e0909902c5b8120840416e0181800542800)))))) (WD 28 (WS 13 3 0x40e1034810) (WD 32 (WS 13 4 0x82020a1014806) (WD 26 (WS 27 20 0x183068003c0e00864130002836021906404320c000c817007682c04fb054000c09219000e00c48160219028043e04808640801c680e021f00c060c010101401027c000) (WS 20 15 0xf034b304003038008360502e7f82a1282403816128124900e59808128069500455002fc800))))) (WD 26 (WS 20 18 0xa40345982600836b3032b30300502e9502c7f82aa0822470200181a0381612812018104900e4e004550025c000) (WD 28 (WS 13 3 0x40e1034810) (WD 30 (WS 21 14 0x202078030380781a0020d80a05c7f82a094122540800702c1281224807166030aa00467800) (WD 29 (WS 13 4 0x81d2031014806) (WD 31 (WS 23 15 0xbd60fb6f01d07b03c02a0701a40d001c1b02302e6f90541ec0883d80f0e40185f701cdbc0201080234f802) (WD 20 (WS 21 15 0x6e40a1b607c2103a0181c03c0d00106c0502e3fc1516e0909902c5b8120840416e0181800542800) (WD 32 (WS 13 4 0x82020a1014806) (WS 20 15 0xb3040030380f034008360502e7f82a1282403816128124900e59808128069500455002fc800)))))))))
  h (by decide +kernel)
private def my:Lean.RArray Formula:=(a8 40 (a8 20 (a8 10 (a8 5 (a8 2 (a8 1 bL cU) (a8 3 (ab (a9 (a7 bo aG))) (a8 4 ei (ab (a9 (a7 iy b9)))))) (a8 7 (a8 6 (ab (a9 iz)) (ab (a9 (a7 (a7 dU aQ) aK)))) (a8 8 (ab (a9 (a7 (a7 dp aB) aY))) (a8 9 (ab (a9 (a7 (a7 (a7 (a7 bo (ai (3) 15)) bZ) o1) bF))) cv)))) (a8 15 (a8 12 (a8 11 (ab (a9 dD)) (ab (a9 (a7 (ai (-64) 2) aC)))) (a8 13 (ab (a9 (a7 (ai (64) 2) aX))) (a8 14 (ab (a9 (a7 (a7 (a7 (a7 ap aK) aN) bF) dA))) (ab (a9 (a7 (a7 (a7 (a7 aq aY) aI) ci) dD)))))) (a8 17 (a8 16 el (ab (a9 (a7 (a7 bD eN) aN)))) (a8 18 (ab (a9 (a7 eN aN))) (a8 19 (ab (a9 (a7 (a7 aP jc) aI))) (ab (a9 (a7 cB aM)))))))) (a8 30 (a8 25 (a8 22 (a8 21 (ab (a9 (a7 (ai (-4) 7) aN))) (ab (a9 (a7 (a7 ba (ai (4) 7)) aI)))) (a8 23 (ab (a9 (a7 (aW (ao 64)) aC))) (a8 24 (ab dN) (ab (a9 dD))))) (a8 27 (a8 26 (ab (a9 dA)) (ab (a9 (a7 aB b9)))) (a8 28 (ab (a9 (a7 (a7 (a7 aM eK) aK) ci))) (a8 29 (ab (a9 (a7 (a7 (a7 aJ cH) aY) bF))) (ab (a9 (a7 (a7 (a7 aG gh) o1) bF))))))) (a8 35 (a8 32 (a8 31 (ab (a9 (a7 (a7 (a7 (a7 (a7 aF il) (ai (4) 13)) (ai (5) 15)) (ai (4) 17)) (ai (-5) 20)))) (ab (a9 (a7 (a7 (ai (-4) 6) aB) aN)))) (a8 33 (ab (a9 (a7 (a7 (a7 aP (ai (4) 6)) aQ) aI))) (a8 34 (ab (a9 (a7 (ai (-16) 5) av))) (ab (a9 (a7 (ai (16) 5) aw)))))) (a8 37 (a8 36 (ab (a9 (a7 ef av))) cF) (a8 38 (ab (a9 (a7 (a7 al aX) (ai (4) 14)))) (a8 39 (ab (aj (a9 (a7 aX (ai (4) 14))) (aj (a9 (a7 aC (ai (-12) 14))) (a9 (a7 al aX))))) (ab (a9 (a7 (a7 (a7 (a7 eJ aB) av) aN) bJ))))))))) (a8 60 (a8 50 (a8 45 (a8 42 (a8 41 (ab (a9 (a7 (a7 (a7 aP e8) aQ) aI))) (ab (aj lm (a9 (a7 aC jT))))) (a8 43 (ab (aj (a9 (a7 (a7 (a7 aQ aC) aI) cN)) (a9 (a7 (a7 (a7 (a7 aB aX) eL) aN) bJ)))) (a8 44 (ab (aj (a9 (a7 (a7 (a7 (a7 aQ aC) cw) aI) cN)) (a9 (a7 (a7 (a7 (a7 aB aX) jT) aN) bJ)))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-255) 1)) (ai (-24) 10)) (ai (-10) 11)) (ai (186) 12)) (ai (285) 13)) (ai (-900) 15)) (ai (-285) 16)) (ai (-441) 17)) (ai (882) 19)) (ai (153) 20)) (ai (-30) 21)) (ai (-30) 22))))))) (a8 47 (a8 46 bB (ab (aj (a9 (a7 (ao 40) ap)) (a9 (a7 (aW (ao 41)) aq))))) (a8 48 (ab (aj (a9 (a7 (ao 21) bf)) (a9 (a7 (aW (ao 22)) a_)))) (a8 49 i3 (ab (aj (a9 (a7 (ao 19) bx)) (a9 (a7 (aW (ao 20)) bA)))))))) (a8 55 (a8 52 (a8 51 (ab (aj (a9 (a7 (ao 19) aT)) (a9 (a7 (aW (ao 20)) aZ)))) (ab (aj (a9 ji) (a9 (a7 aD aJ))))) (a8 53 (ab (aj (a9 (a7 (ao 83) bF)) (a9 (a7 (aW (ao 84)) ci)))) (a8 54 (ab (aj (a9 (a7 (aW (ao 18)) cN)) (a9 (a7 (ao 17) bJ)))) dQ))) (a8 57 (a8 56 (ab (aj (a9 (a7 (ao 79) aH)) (a9 (a7 (aW (ao 80)) b7)))) i4) (a8 58 (ab (aj (a9 (a7 aF aR)) (a9 (a7 aU bj)))) (a8 59 (ab (aj (a9 (a7 (ao 89) aY)) (a9 (a7 (aW (ao 90)) aK)))) (ab iY)))))) (a8 70 (a8 65 (a8 62 (a8 61 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (ao 54) (ai (-32) 2)) a_) aB) aY) bt)) (a9 (a7 (a7 (a7 (a7 (a7 (aW (ao 55)) (ai (32) 2)) bf) aQ) aK) b9)))) (ab (aj (a9 (a7 (ao 39) bE)) (a9 (a7 (aW (ao 40)) bu))))) (a8 63 (ab (aj (a9 (a7 (ao 45) aY)) (a9 (a7 (aW (ao 46)) aK)))) (a8 64 (ab (aj eT (a9 lW))) (ab (aj (a9 (a7 (ao 22) bf)) (a9 (a7 (aW (ao 23)) a_))))))) (a8 67 (a8 66 (ab (aj (a9 (a7 (ao 39) aH)) (a9 (a7 (aW (ao 40)) b7)))) (ab (aj (a9 (a7 (ao 128) ap)) (a9 (a7 (aW (ao 129)) aq))))) (a8 68 (ab (aj (a9 (a7 (ao 127) aH)) (a9 (a7 (aW (ao 128)) b7)))) (a8 69 (ab (aj (a9 (a7 (ao 64) bf)) (a9 (a7 (aW (ao 65)) a_)))) (ab (aj (a9 iI) (a9 iN))))))) (a8 75 (a8 72 (a8 71 (ab (aj (a9 (a7 (a7 ak dF) aH)) (a9 (a7 e7 b7)))) (ab (aj (a9 (a7 yG aT)) (a9 (a7 bx aZ))))) (a8 73 eA (a8 74 (ab (aj (a9 (a7 (a7 (a7 (a7 b7 aS) eD) ap) im)) (a9 (a7 (a7 (a7 (a7 (a7 ak aH) bo) eF) aq) (ai (-2) 19))))) (ab (aj (a9 bW) eW))))) (a8 78 (a8 76 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (3) 6)) aS) aX) (ai (-3) 15)) ap) aY) im) ci)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (ai (-3) 6) bo) aC) (ai (3) 15)) aq) aK) (ai (-2) 19)) bF)))) (a8 77 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 a_ (ai (3) 7)) aS) eD) ap) aY) (ai (3) 19))) (a9 (a7 (a7 (a7 (a7 (a7 (a7 eh (ai (-3) 7)) bo) eF) aq) aK) (ai (-3) 19))))) (ab (aj (a9 (a7 (ao 85) bx)) (a9 (a7 (aW (ao 86)) bA)))))) (a8 79 (ab (aj (a9 (a7 hU je)) (a9 (a7 bu eH)))) (a8 80 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 ak aT) aX) aA) bt) ci)) (a9 (a7 (a7 (a7 (a7 aZ aC) aG) b9) bF)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aD bf) bA) aT) aX) aA) bt) ci)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aP a_) bx) aZ) aC) aG) b9) bF)))))))))))
private theorem qN (c:Int.Internal.Linear.Context) (h:present c my):False:=
 sumFalse c my
  (WD 42 (WD 41 (WS 12 2 0x85282c) (WD 45 (WS 13 3 0x416904c812) (WD 46 (WS 24 17 0x38705c00605a00785200105801e05001e04e00a0481b903624d82c0ff01e01e0141b90122520100ba00a37200894800626a002) (WD 47 (WS 16 13 0x805e205c085220542050204e20362030182c201a2012400e200a) (WD 48 (WD 49 (WS 24 19 0xe1c06201b06001e05a02585200505809605009604e03204838704051603641d03047582c4fb01e38701a51601248c0100f60065040023f0000) (WD 51 (WD 52 (WS 23 19 0x12301a23a03154906000c0b401e1480082c01e05003c09c0281208e81f2d60366e40683fc0ca43c160ff01e23a038b580480c001384000) (WD 53 (WD 54 (WS 18 6 0x801b0206a021482050081380818) (WD 55 (WS 29 20 0x387037475801b007440c0001e05a0012c2900014160012c0a0009604e0019024014580d8070e04804fb01e01c380d011d6058083a02805160120246008003d80180a0800403f0000) (WD 56 (WD 57 (WD 38 (WD 58 (WD 59 (WS 20 16 0x307605074e006c0085202054020500204e03036020340201a038160201403012010100600601002) (WS 24 19 0x7e007666006c03606003c05a27285270e05400a05883a05083a04e06404aa2c0369f601e70e01a01981683a014a2c0129180101ec006a08002)) (WS 27 18 0xe1c3a012804c9cc00e4002a1c00f9030000605a00020b0007814000f027000a04a09cc088002a0e009c01a00ff01e003c028023a04005340101d8800)) (WD 38 (WS 26 19 0x31584c298c1b80c305a707c1500208587fb8141fee04e051412a10f03612080d05318206cb80796ed81a6af205210f0127638040ac10068268009998000) (WS 24 19 0x7d04c0fb06e04b05a2b185294f05400c858ac6050ac604ecb703603a03407d820bf601e8d181aa48814cb7012b5e0102a1006c8a0029d8000))) (WS 22 19 0x1980720361800f05a228149c385400a1620e85083a1381904806610a8b03683a0c27d81e70e06a8b0129180407b006a08009f8000)) (WS 24 19 0xa2c07066006c03606003c05a20e85270e05400a05883a05083a04e064048a2c03683a0309f601e70e01a0198169180101ec006a080027e0000)))) (WD 54 (WD 59 (WD 60 (WS 14 11 0x207861d906a61a105440c101a40608104030802) (WS 28 17 0x387078bd6006c001e06a000a866000605a0001058000a048000a838010983400ff01e0132018001e014008e81001c380e035880600a680201d8800)) (WS 26 17 0x2fb876db001b005b86a04801780db05c000c16804c854000216000504801fe0d007f81e01320680db018016e05009000c04e602000c002)) (WS 26 17 0x228006c083a1a800d860003c1681c3854000a1600190480a2c0d827d81e070e06808a016083a05028b012091804007b0060a080081f8000)))) (WS 24 18 0xa2c06603606003c05a20e85270e05400a05883a05083a04e064048a2c03601982c9f601e70e01a83a0149180101ec006a080027e0000))) (WD 49 (WS 23 19 0x175818800c3003d85c0180b403c1480102c03c05007809c050120bac201fc8363600587f8078bac0d1b18143f90246e4040f48011dd000) (WD 52 (WD 60 (WD 59 (WD 61 (WS 14 4 0x41ea062214083e) (WD 50 (WD 62 (WS 19 15 0x61f0203201876040f0060d808184002e06058040a8080d018120102004030080500802) (WD 54 (WD 64 (WS 13 4 0x84021f101c80a) (WS 27 20 0x6c810124801b004a032003c07a000c0b4001e14800082c001e04e001409003680d001281500ff01e000e034049206001280a009201003640180140020055001021e000)) (WS 21 15 0x5801b0080c80507800c1b0040a802034030160080a006048010200280c0140500c0200100401800))) (WD 64 (WD 63 (WD 65 (WS 14 4 0x420a06420a0824) (WS 24 19 0x3fc0826e407e07807a4908682d786090f05e00c05a00f05200205803c04e0140481248361fe0321fe02023a01c12481248780c030002708000)) (WS 16 16 0x407ea0803076085220542050204e3036382c201a201430121010500e300a1002)) (WS 23 18 0x2dd8402490780150d03fc1800302d0078520020b00781400f02700a0481fe03c4920600f00a08e810804018e0402053401559800)))) (WS 24 18 0x93f0762490780990680ff0605bb05e11d05c00605a00785200105801e05001e04e00a0480ff01e12481801e01440200c5bb008018002)) (WS 23 21 0x4560787770d0f301880602d00f0520040b00f01401e0270140481e607c8e80d85b8191fe01e1e60388ac0591d0090a381045601c0f002869c0151d800)) (WD 65 (WS 24 19 0x93608247586801805a01e05200405807805007804e02804824903649b0243fc01e49b01a5130142490124878102e800a4560064e7802079800) (WD 54 (WS 27 20 0xfb400d803fc20807383400ff06000fc0bc000c168025829011d05400010b004b0140096027000504800ff04002760680fb40c00ac814012c02000fc03004f80300a2002) (WD 55 (WS 29 20 0x387037475801b0003c0b40025852000282c00258140012c09c0032048028b01b00e1c09009f603c038701a023ac0b010740500a2c024048c01001d1005003d80180a0800403f0000) (WD 57 (WD 38 (WS 28 20 0x1da84cc5a007204fb06e0270060000f05a04410540002858048c050048c04e001904a0c5a044028b036020e830027d82001c381a028b0120246010007b006028200201f8000) (WD 38 (WS 26 19 0x31584c298c1b8482060030c169c1f0540082161fee0507fb813814504a843c0d85318206cb80796ed81a6af205210f012763804063f0068268009998000) (WS 22 20 0x641301b06ee801b00f05a21c149d105400a1621c05087013a8b03683a0c00d8209c0079c381a03a05a8b0129180407b006a08009f8000))) (WS 22 19 0x19807203c1688a05270e1500285883a1420e84e06412019842a2c0da0e8309f6079c381aa2c04a460100360287b006a08009f8000)))))))))))) (WD 38 (WD 48 (WD 45 (WS 13 3 0x416904c812) (WD 59 (WD 70 (WS 13 3 0x4231050824) (WD 71 (WS 14 4 0x823886020f882a) (WD 72 (WD 73 (WS 14 9 0x2092424083a40c902040708106010800) (WS 21 19 0x3fc24b6011cd808c2a03b00c168050980f0540042c014128d80801803a1e01b1fe0c0270487f81e3840d0f00494a00d0b002)) (WS 21 15 0x3fc2400c0b4d806002826078150020b00a04a57c1d1e00d83c038780123fc085280192f00556000)))) (WS 21 15 0x5581d80c0b4d806002826078150020b00a04a57c1d1e00d9fe03c1e01c3c0091fe0429400c97802))) (WD 45 (WS 13 3 0x416904c812) (WD 73 (WD 63 (WD 71 (WD 74 (WD 75 (WS 15 10 0x204b303e207860e9819301c10204029c020800) (WS 16 14 0x20964894608e607e909210363032182a4820301c1012201050041000)) (WS 21 15 0x3fc2500c0b40504c0f02a00416014094af83a3c01b078070f00247f8106c0055280192f00556000)) (WD 74 (WD 76 (WS 15 10 0x204c20605074c0c9814301c10208031c020800) (WS 15 13 0x20985129823a8490860308040c9410101c202040390021000)) (WS 21 15 0x3fc2500c0b40504c0f02a00416014094af83a3c01b078070f00247f8106c0055280192f00556000))) (WS 21 17 0xa507e7f84900c168050980f0540042c0141292f0743c0363fc191fe0811d0383c0123fc081b0028e700936800)) (WD 63 (WD 51 (WD 75 (WS 14 10 0x825909260f883c20e9032209101c2029004) (WD 71 (WD 56 (WD 59 (WD 79 (WS 14 9 0x209e41c109240e103020a88244069002) (WS 21 18 0x3cc13c6c076f3047060258060b40284c0782a0021600a0946783e9d81b19e0c8ff03c7681c9d80934e028ba00c24002)) (WD 79 (WS 16 12 0xc09e50765070607e1060083c50383030302a301a18101802) (WS 21 18 0x3fc13dfe08e0182d00a1301e0a800858028251fe0f8300753b0363fc191fe0791d0393b01275c05150021f200c0c002))) (WD 79 (WD 80 (WS 13 13 0x10a044f223912c86643f20e106082a40d2039014802) (WS 22 19 0x14a0a08e82794a08e51c2480605a0141301e0540041600a04a4c80c08e82a28e090ff01e450068750102940303300a75000887000)) (WS 21 18 0x3fc13d3b070ff04700c168050980f0540042c014128ff07c1803a9d81b1fe0c8ff03c8e81c75c05150021f200c0c002))) (WD 70 (WS 13 3 0x4231050824) (WS 22 19 0x1aa08cd50238ab09200c1686906000a1300f0540021600504a3541002d03a0f00d87f82011a068558140f004815010294018cc002)))) (WS 20 17 0x618663307e870920284c0f054008580504a1203c600364383001826438247f81e3481a1e0104800ab1002)) (WS 21 17 0xf907e7f84900c168050980f0540042c014128300743c0363fc181fe090ff03c7081a1e0091b0028a80110b002))))) (WD 45 (WS 13 3 0x416904c812) (WD 70 (WS 13 3 0x4231050824) (WD 38 (WD 43 (WS 22 18 0x70e158a304c03c1680285883a1420e84e064129aa846a2c0da7d81e70e06a0e814a2c04a460100360287b006a08009f8000) (WD 78 (WS 13 3 0x42710a083e) (WD 67 (WS 26 18 0x107421804b0560ac613000f05a000a16001904a846811828b036083a09027d81e070e06820e8140a2c048246010087002807b0060a080081f8000) (WD 66 (WS 23 18 0x1538422980860780ac0301680102c01404a14008c80a0e87a81b14c0322980402c8078c400e0f50123590206c002bec0031dc802) (WD 73 (WD 76 (WS 23 21 0x32409803c0acff02300602d00205803c0a00781380a02500a0466790744100d91e81905d0283fc0409e4070820091728103240189b0018c0c0243a800) (WD 79 (WD 56 (WS 15 11 0xc1c304f10922074c0e0c150822203440508084000) (WS 23 19 0x8841c2fd04902d0560240b400c1601682802d04e03c09403c11826c1e27f03a44206cb400c97e81032a01c6270207000294f4026a4800)) (WS 16 13 0x309e10988092103a183640324022401c18121810080e080a5804))) (WD 68 (WS 23 19 0x608222528490aa8840b40ac0481680182c01e04a1e008c5080e8b7c1b2528304a5048bf4078fc40d16f81218201cd24029fe0034ed002) (WD 69 (WS 26 18 0xf5002281b00880240248090086007815800605a000416000a04a014011807f83a03fc07801e01c03d4060037810036003008a006037e00813e000) (WD 56 (WD 48 (WD 59 (WS 22 21 0x13c0764b01802008acb42483009c0541580905a0061601804e03c128180400a00e8c403665a0917e81e606068008166ba050c401273c01b51002) (WS 22 20 0xf881da580601002286009c0a81581205a00c1603004e0781283004079a0e988036bf40782a01c0040583001462004996810e78019de802)) (WD 71 (WD 77 (WS 28 21 0x79a09a083a08ea26008a005009c0023056000f05a0002858002804e001904a028b036020e82a027d81e01c381a0289816020e814028b0120246010021c00a007b006028200201f8000) (WD 79 (WS 14 9 0x209e41c109240e082a209101a4051002) (WS 22 20 0x8762780089a8762381009c01c1580305a0021600804e0141287f83e0360e9500361fe0c87f81e23a071500123ae0286900840e0180c002))) (WS 24 22 0x9dc08e14b06002008a1f109203009c0150564ee08c00905a00185801804e00f04a28f04007703a0c403617e8200e381a0008161108140c401204f0101cf006264002))) (WD 79 (WD 59 (WS 24 21 0x4040762a987006008a98709209009c03f05600485804804e02d04a04804002803c29c03600d8264c382447b81e48481a00181650b81433400a38d0069f3002) (WS 25 21 0x1fe407686504f005a1c01401140f009c03482b001e1600f009c04b04a03c02009220f08650540168263bc40f0f2606800502c4aa814308c08052c02a4b60106c5802)) (WS 22 22 0xf8827ab98700802283009c054159f108c0061601804e03c128180401dc0eab50363820c8048263e20808601e4360700081613c0412c00a73c01873002)))))))))) (WD 73 (WS 22 19 0x1fe0920281300605a03c1500105803c1400f04e03c1192283a2080d8f00323fc0810e01c208049068103240293600637e0126a800) (WD 59 (WS 21 19 0x1a01da1c1240504c0182d01e150010b00785003c2701e1181c074410364741821c090ff03c7f81a208091920293600d1a002) (WS 20 18 0xa60760504c0305a0785400858078500784e078465183a410367f81e0781c0781441012438106480a9b0064f802))))))))
  h (by decide +kernel)
theorem kLY {j:ℕ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:6<=j)
 (tw4:(e+u)%4<=1)
 (lower:g<=0\/height<=g)
 (cd:g<=height\/3*height<=g\/g<=c)
 (cn:0<=c)
 (cg:g-height<=c)
 (es:4*h=height)
 (hh:16<=h)
 (hs:16∣h)
 (yl:-h-(e+u)%2<=y)
 (ny0:u=0->0<n->n-h-(n+e)%2<=y)
 (roundG:e+u+y<=g\/g+2*h<=e+u+y)
 (round2:e+u+y<=g+2*h\/g+4*h<=e+u+y)
 (rMinus:e+u+y<=g-2*h\/g<=e+u+y) :
 0<=285*k+441*r-186*e-153*w-285*g+900*i+24*b-882*v+3*a-3*(a%2)+255*(1*D)+10*c+30*z+30*y:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd:64∣z:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f3:0<=e:=by clear * - en;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=i+k:=by clear * - ki;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(-64)*(z/64)+z:=by clear * - zd;omega
  have f13:0<=(64)*(z/64)+(-z):=by clear * - zd;omega
  have f14:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f16:0<=1+D:=by clear * - lo;omega
  have f17:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f18:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f19:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f20:0<=(-g):=by clear * - g0;omega
  have f21:0<=i+r+(-w):=by clear * - wi;omega
  have f22:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f23:0<=(-4)*((e+u)/4)+e+u:=by clear * - tw4;omega
  have f24:0<=1+(4)*((e+u)/4)+(-e)+(-u):=by clear * - tw4;omega
  have f25:0<=(-16)+h:=by clear * - hh;omega
  have f26:0<=c:=by clear * - cn;omega
  have f27:0<=(-2)*((e+u)/2)+e+h+u+y:=by clear * - yl;omega
  have f28:0<=1+(2)*((e+u)/2)+(-e)+(-u):=by clear * - yl;omega
  have f29:(0<=(-e)+g+(-2)*h+(-u)+(-y)\/0<=e+(-g)+u+y):=by clear * - rMinus;omega
  have f30:0<=(-1)+(-6)*(a/2)+(-255)*D+(-24)*b+(-10)*c+(186)*e+(285)*g+(-900)*i+(-285)*k+(-441)*r+(882)*v+(153)*w+(-30)*y+(-30)*z:=by clear * - bad g0;omega
  have f31:(0<=(-z)\/0<=(-1)+z):=by clear * -;omega
  have f32:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f33:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  have f34:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f35:(0<=(-1)+(-((e+u)/4))\/0<=((e+u)/4)):=by clear * -;omega
  have f36:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f37:(0<=(-3)+(-y)\/0<=2+y):=by clear * -;omega
  have f38:(0<=(-((e+u)/4))\/0<=(-1)+((e+u)/4)):=by clear * -;omega
  have f39:(0<=(-r)\/0<=(-1)+r):=by clear * -;omega
  have f40:(0<=(-1)+(-((r-e)/2))+r\/0<=((r-e)/2)+(-r)):=by clear * -;omega
  have f41:(0<=(-(z/64))\/0<=(-1)+(z/64)):=by clear * -;omega
  have f42:(0<=(-56)+(-y)\/0<=55+y):=by clear * -;omega
  have f43:(0<=(-2)+(-w)\/0<=1+w):=by clear * -;omega
  have f44:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f45:(0<=D+((r-e)/2)+(-g)+(2)*i+(2)*k+(-r)+(-u)+(-3)*v+w+z\/0<=(-1)+(-D)+(-((r-e)/2))+g+(-2)*i+(-2)*k+r+u+(3)*v+(-w)+(-z)):=by clear * -;omega
  have f46:(0<=(-1)+(-((e+u)/4))+(16)*(z/64)\/0<=((e+u)/4)+(-16)*(z/64)):=by clear * -;omega
  have f47:(0<=(-1)+((r-e)/2)+(2)*((e+u)/4)+(-(u/2))+(-r)\/0<=(-((r-e)/2))+(-2)*((e+u)/4)+(u/2)+r):=by clear * -;omega
  exact qI (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf ((e+u)/2)) (.branch 4 (.leaf ((r-e)/2)) (.leaf ((e+u)/4))))) (.branch 7 (.branch 6 (.leaf (u/2)) (.leaf (z/64))) (.branch 8 (.leaf a) (.branch 9 (.leaf b) (.leaf c))))) (.branch 15 (.branch 12 (.branch 11 (.leaf e) (.leaf g)) (.branch 13 (.leaf h) (.branch 14 (.leaf i) (.leaf k)))) (.branch 18 (.branch 16 (.leaf r) (.branch 17 (.leaf u) (.leaf v))) (.branch 19 (.leaf w) (.branch 20 (.leaf y) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24,⟨f25,f26⟩⟩,⟨f27,⟨f28,f29⟩⟩⟩,⟨⟨f30,⟨f31,f32⟩⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩,⟨⟨f42,⟨f43,f44⟩⟩,⟨f45,⟨f46,f47⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f5:0<=a:=by clear * - an;omega
  have f6:0<=z:=by clear * - zn;omega
  have f7:0<=1+D:=by clear * - lo;omega
  have f8:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f9:0<=(-64)+g:=by clear * - ge gd;omega
  have f10:0<=(-g)+r:=by clear * - far;omega
  have f11:0<=i+(2)*r+(-w):=by clear * - far;omega
  have f12:0<=c:=by clear * - cn;omega
  have f13:0<=(-2)*((e+u)/2)+e+h+u+y:=by clear * - yl;omega
  have f14:0<=1+(2)*((e+u)/2)+(-e)+(-u):=by clear * - yl;omega
  have f15:(0<=(-g)\/0<=g+(-4)*h):=by clear * - lower es;omega
  have f16:0<=(-1)+(-6)*(a/2)+(-255)*D+(-24)*b+(-10)*c+(186)*e+(285)*g+(-900)*i+(-285)*k+(-441)*r+(882)*v+(153)*w+(-30)*y+(-30)*z:=by clear * - bad ge;omega
  exact qL (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf ((e+u)/2)) (.leaf a))) (.branch 6 (.branch 5 (.leaf b) (.leaf c)) (.branch 7 (.leaf e) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf h) (.leaf i)) (.branch 11 (.leaf k) (.leaf r))) (.branch 14 (.branch 13 (.leaf u) (.leaf v)) (.branch 15 (.leaf w) (.branch 16 (.leaf y) (.leaf z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩
 ·have ny:=ny0 (by omega) (by omega)
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=r:=by clear * - rn;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(-64)*(g/64)+g:=by clear * - gd;omega
  have f11:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f12:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f13:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f14:0<=(-1)+(g/64):=by clear * - ge gd;omega
  have f15:0<=(-z):=by clear * - zz;omega
  have f16:0<=e+(-v):=by clear * - ve iv ii en vn;omega
  have f17:0<=u:=by clear * - near;omega
  have f18:0<=(-u):=by clear * - near;omega
  have f19:(0<=(-a)+(-2)*g+n+r+w\/0<=(-2)*g+i+(2)*n+r):=by clear * - near;omega
  have f20:(0<=(-v)\/0<=(-2)+r):=by clear * - near ii iv vn;omega
  have f21:0<=D+(-g)+i+r:=by clear * - near;omega
  have f22:0<=(-16)+h:=by clear * - hh;omega
  have f23:0<=c:=by clear * - cn;omega
  have f24:0<=(-2)*((n+e)/2)+e+h+y:=by clear * - ny;omega
  have f25:0<=1+(2)*((n+e)/2)+(-e)+(-n):=by clear * - ny;omega
  have f26:(0<=(-e)+g+(-2)*h+(-u)+(-y)\/0<=e+(-g)+u+y):=by clear * - rMinus;omega
  have f27:0<=(-1)+(-6)*(a/2)+(-255)*D+(-24)*b+(-10)*c+(186)*e+(285)*g+(-900)*i+(-285)*k+(-441)*r+(882)*v+(153)*w+(-30)*y+(-30)*z:=by clear * - bad ge;omega
  have f28:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f29:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f30:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f31:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f32:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  exact qM (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/64)) (.branch 4 (.leaf ((n+e)/2)) (.leaf ((r-e)/2))))) (.branch 7 (.branch 6 (.leaf a) (.leaf b)) (.branch 8 (.leaf c) (.branch 9 (.leaf e) (.leaf g))))) (.branch 15 (.branch 12 (.branch 11 (.leaf h) (.leaf i)) (.branch 13 (.leaf k) (.branch 14 (.leaf n) (.leaf r)))) (.branch 17 (.branch 16 (.leaf u) (.leaf v)) (.branch 18 (.leaf w) (.branch 19 (.leaf y) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-64)*(g/64)+g:=by clear * - gd;omega
  have f12:0<=(64)*(g/64)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f18:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f19:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f20:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f21:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f22:0<=(-64)+g:=by clear * - ge gd;omega
  have f23:0<=(-1)+(g/64):=by clear * - ge gd;omega
  have f24:0<=z:=by clear * - zz;omega
  have f25:0<=(-z):=by clear * - zz;omega
  have f26:0<=e+(-v):=by clear * - ve iv ii en vn;omega
  have f27:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f28:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f29:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f30:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f31:0<=(-4)*((e+u)/4)+e+u:=by clear * - tw4;omega
  have f32:0<=1+(4)*((e+u)/4)+(-e)+(-u):=by clear * - tw4;omega
  have f33:0<=(-16)*(h/16)+h:=by clear * - hs;omega
  have f34:0<=(16)*(h/16)+(-h):=by clear * - hs;omega
  have f35:0<=(-16)+h:=by clear * - hh;omega
  have f36:0<=c:=by clear * - cn;omega
  have f37:0<=c+(-g)+(4)*h:=by clear * - cg es;omega
  have f38:(0<=(-g)+(4)*h\/(0<=g+(-12)*h\/0<=c+(-g))):=by clear * - cd es;omega
  have f39:0<=(-2)*((e+u)/2)+e+h+u+y:=by clear * - yl;omega
  have f40:0<=1+(2)*((e+u)/2)+(-e)+(-u):=by clear * - yl;omega
  have f41:(0<=(-g)\/0<=g+(-4)*h):=by clear * - lower es;omega
  have f42:(0<=(-e)+g+(-u)+(-y)\/0<=e+(-g)+(-2)*h+u+y):=by clear * - roundG;omega
  have f43:(0<=(-e)+g+(2)*h+(-u)+(-y)\/0<=e+(-g)+(-4)*h+u+y):=by clear * - round2;omega
  have f44:0<=(-1)+(-6)*(a/2)+(-255)*D+(-24)*b+(-10)*c+(186)*e+(285)*g+(-900)*i+(-285)*k+(-441)*r+(882)*v+(153)*w+(-30)*y+(-30)*z:=by clear * - bad ge;omega
  have f45:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f46:(0<=40+(-k)\/0<=(-41)+k):=by clear * -;omega
  have f47:(0<=21+(-((r-e)/2))\/0<=(-22)+((r-e)/2)):=by clear * -;omega
  have f48:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f49:(0<=19+(-((e+u)/4))\/0<=(-20)+((e+u)/4)):=by clear * -;omega
  have f50:(0<=19+(-(u/4))\/0<=(-20)+(u/4)):=by clear * -;omega
  have f51:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have f52:(0<=83+(-w)\/0<=(-84)+w):=by clear * -;omega
  have f53:(0<=(-18)+(-y)\/0<=17+y):=by clear * -;omega
  have f54:(0<=1+(-(g/64))\/0<=(-2)+(g/64)):=by clear * -;omega
  have f55:(0<=79+(-(u/2))\/0<=(-80)+(u/2)):=by clear * -;omega
  have f56:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have f57:(0<=2+(-(h/16))\/0<=(-3)+(h/16)):=by clear * -;omega
  have f58:(0<=89+(-r)\/0<=(-90)+r):=by clear * -;omega
  have f59:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f60:(0<=54+(-32)*(g/64)+((r-e)/2)+e+(-r)+v\/0<=(-55)+(32)*(g/64)+(-((r-e)/2))+(-e)+r+(-v)):=by clear * -;omega
  have f61:(0<=39+(-((e+u)/2))\/0<=(-40)+((e+u)/2)):=by clear * -;omega
  have f62:(0<=45+(-r)\/0<=(-46)+r):=by clear * -;omega
  have f63:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f64:(0<=22+(-((r-e)/2))\/0<=(-23)+((r-e)/2)):=by clear * -;omega
  have f65:(0<=39+(-(u/2))\/0<=(-40)+(u/2)):=by clear * -;omega
  have f66:(0<=128+(-k)\/0<=(-129)+k):=by clear * -;omega
  have f67:(0<=127+(-(u/2))\/0<=(-128)+(u/2)):=by clear * -;omega
  have f68:(0<=64+(-((r-e)/2))\/0<=(-65)+((r-e)/2)):=by clear * -;omega
  have f69:(0<=3+(-(g/64))\/0<=(-4)+(g/64)):=by clear * -;omega
  have f70:(0<=(-1)+(2)*(u/4)+(-(u/2))\/0<=(-2)*(u/4)+(u/2)):=by clear * -;omega
  have f71:(0<=(-1)+((e+u)/4)+(-(u/4))\/0<=(-((e+u)/4))+(u/4)):=by clear * -;omega
  have f72:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f73:(0<=(u/2)+b+(-2)*i+(-k)+(2)*v\/0<=(-1)+(-(u/2))+(-b)+(2)*i+k+(-2)*v):=by clear * -;omega
  have f74:(0<=(-D)\/0<=(-1)+D):=by clear * -;omega
  have f75:(0<=(-1)+(3)*((e+u)/4)+b+(-g)+(-3)*i+(-k)+(-r)+(2)*v+w\/0<=(-3)*((e+u)/4)+(-b)+g+(3)*i+k+r+(-2)*v+(-w)):=by clear * -;omega
  have f76:(0<=((r-e)/2)+(3)*(u/4)+b+(-2)*i+(-k)+(-r)+(3)*v\/0<=(-1)+(-((r-e)/2))+(-3)*(u/4)+(-b)+(2)*i+k+r+(-3)*v):=by clear * -;omega
  have f77:(0<=85+(-((e+u)/4))\/0<=(-86)+((e+u)/4)):=by clear * -;omega
  have f78:(0<=(-1)+(-((e+u)/2))+(2)*((e+u)/4)\/0<=((e+u)/2)+(-2)*((e+u)/4)):=by clear * -;omega
  have f79:(0<=(-1)+(-(u/4))+(-g)+(-i)+v+w\/0<=(u/4)+g+i+(-v)+(-w)):=by clear * -;omega
  have f80:(0<=(-2)+(-((r-e)/2))+((e+u)/4)+(-(u/4))+(-g)+(-i)+v+w\/0<=1+((r-e)/2)+(-((e+u)/4))+(u/4)+g+i+(-v)+(-w)):=by clear * -;omega
  exact qN (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/64)) (.branch 4 (.leaf ((e+u)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf (h/16)) (.branch 7 (.leaf ((e+u)/4)) (.leaf (u/4)))) (.branch 9 (.leaf (u/2)) (.branch 10 (.leaf a) (.leaf b))))) (.branch 17 (.branch 14 (.branch 12 (.leaf c) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf h) (.branch 16 (.leaf i) (.leaf k)))) (.branch 20 (.branch 18 (.leaf r) (.branch 19 (.leaf u) (.leaf v))) (.branch 21 (.leaf w) (.branch 22 (.leaf y) (.leaf z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f40,f41⟩,⟨f42,⟨f43,f44⟩⟩⟩,⟨⟨f45,f46⟩,⟨f47,⟨f48,f49⟩⟩⟩⟩,⟨⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩,⟨⟨f55,f56⟩,⟨f57,⟨f58,f59⟩⟩⟩⟩⟩,⟨⟨⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩,⟨⟨⟨f70,f71⟩,⟨f72,⟨f73,f74⟩⟩⟩,⟨⟨f75,⟨f76,f77⟩⟩,⟨f78,⟨f79,f80⟩⟩⟩⟩⟩⟩⟩
private def jX:Lean.RArray Formula:=(a8 26 (a8 13 (a8 6 (a8 3 (a8 1 cU (a8 2 cW (ab (a9 (a7 aT aS))))) (a8 4 bL (a8 5 (ab (a9 (a7 gm aA))) c9))) (a8 9 (a8 7 eV (a8 8 (ab (a9 (a7 (a7 cx aH) aB))) (ab (a9 (a7 (a7 dk b7) aQ))))) (a8 11 (a8 10 dM (ab (a9 (a7 aS al)))) (a8 12 (ab (a9 (a7 (a7 lX (ai (-4) 15)) ap))) cZ)))) (a8 19 (a8 16 (a8 14 fH (a8 15 (ab (a9 (a7 (ai (-8) 5) aK))) (ab (a9 (a7 (ai (8) 5) aY))))) (a8 17 (ab (a9 (a7 (a7 (a7 (a7 aL aB) cw) ap) aY))) (a8 18 (ab (a9 (a7 (a7 (a7 (a7 al aQ) eL) aq) aK))) el))) (a8 22 (a8 20 (ab (a9 (a7 (a7 bD dU) av))) (a8 21 (ab (a9 (a7 dU av))) (ab (a9 (a7 (a7 aP dp) aw))))) (a8 24 (a8 23 i2 (ab (aj (a9 (a7 (a7 jl al) bZ)) (a9 (a7 (a7 dB aQ) bZ))))) (a8 25 cv (ab o8)))))) (a8 39 (a8 32 (a8 29 (a8 27 (ab (a9 (a7 (a7 aS aB) ap))) (a8 28 (ab (aj bO (a9 (a7 aD aB)))) (ab (aj bO (aj (a9 (a7 hW bZ)) (a9 (a7 (a7 (a7 aD dB) aQ) bZ))))))) (a8 30 (ab (a9 (a7 (a7 (a7 ba (ai (4) 3)) aH) av))) (a8 31 (ab (a9 (a7 aF aC))) (ab (a9 (a7 (a7 (a7 (ai (-4) 3) b7) aC) aw)))))) (a8 35 (a8 33 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hY (ai (-4) 1)) dF) (ai (7) 8)) jV) (ai (-17) 10)) (ai (-7) 11)) (ai (-4) 12)) lj) (ai (14) 15)) bZ) eQ))) (a8 34 (ab (aj (a9 fM) (a9 bH))) (ab (aj (a9 lY) se)))) (a8 37 (a8 36 dP bB) (a8 38 (ab (aj (a9 aR) i1)) ep)))) (a8 45 (a8 42 (a8 40 fQ (a8 41 (ab (aj (a9 (a7 fM aw)) (a9 (a7 bH av)))) e6)) (a8 43 (ab (aj (a9 (a7 (a7 (a7 (a7 lv aH) aS) aB) aC)) (a9 (a7 (a7 (a7 (a7 mi b7) bo) aQ) aX)))) (a8 44 (ab (aj (a9 (a7 (a7 hU a_) aw)) (a9 (a7 (a7 bu bf) av)))) (ab (aj dV (a9 hW)))))) (a8 48 (a8 46 (ab iY) (a8 47 (ab (aj (a9 (a7 bV aQ)) (a9 (a7 bK aB)))) (ab (aj (a9 (a7 aF aL)) (a9 (a7 aU al)))))) (a8 50 (a8 49 (ab (aj (a9 (a7 bM aw)) (a9 (a7 sx av)))) g6) (a8 51 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 iO bD) (ai (-3) 3)) jW) aT) aH) aM) gT) aC) av) aA)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 gS bW) (ai (3) 3)) (ai (3) 5)) aZ) b7) aJ) eM) aX) aw) aG)))) (ab (aj (a9 bM) dN))))))))
private theorem ob (c:Int.Internal.Linear.Context) (h:present c jX):False:=
 sumFalse c jX
  (WD 33 (WS 13 4 0x821204902080c) (WD 34 (WD 23 (WD 35 (WD 36 (WS 13 3 0x4121058818) (WD 37 (WD 38 (WD 39 (WD 40 (WS 14 10 0x814084620b9030408101a2060814404100c) (WD 41 (WD 28 (WD 42 (WS 16 11 0xa05430387852182e28407032501a1818801630028800) (WD 43 (WS 14 11 0x20562151050413084820f083a209880e2028800) (WS 14 11 0x20562150852414304c212083ec0a88262038800))) (WD 28 (WD 42 (WS 15 15 0xa150c1c4852c0986120820183c806520a8c1318207034e058c014000) (WS 16 14 0x285418382852a04c2848283c782a28262820281a0816200608021000)) (WS 17 15 0xa0e070a5204c102402100407820325815080989040581a0c0b0402010045000))) (WD 43 (WS 16 17 0x805610525050404c20480840203c203a203220260822081a1816280e100808025000) (WD 44 (WS 15 11 0x6160429105080946118411081e102c20390030802) (WD 45 (WS 16 16 0x705a48582050804c20480840203c2032402a20241020201a100e280c10047800) (WD 46 (WD 28 (WS 12 2 0x83885a) (WD 28 (WD 48 (WS 15 10 0x2830183840b46119410281a102ca0414060802) (WS 14 6 0x418085c214a04c40a880e)) (WS 15 6 0x41c085c809880a8810101a))) (WS 15 16 0x50b881590272048108080f1019102a4048208840d1816701840204015000))))))) (WS 19 16 0x8009c201202c170804404080400f818180802410040300682c0c07016050287803018010a800)) (WD 44 (WD 43 (WS 14 5 0x2056413083a60a080a) (WS 16 15 0x40563858404cc04a384610442042103e08341822181e1016100e40061002)) (WD 27 (WD 48 (WD 43 (WS 17 18 0x240ac2060381b16160209820480817021004078483a3c14080986040401a080c0404020087800) (WS 16 17 0x8056a06070364858c04c2048c0420840203e203220261020201a100e480c10047800)) (WD 49 (WS 18 18 0x501884060380d8085820132404a101201040100f0503a220d0403210098682212078200e080106800) (WS 17 16 0xc03110180606c185820260812080880840301f080c8404c101a080b08038f0185800))) (WD 48 (WS 14 6 0x41808368131028204080c) (WD 49 (WD 50 (WS 16 11 0x806478362040603a78347022301e3816600878026000) (WD 41 (WD 47 (WS 16 17 0x185e10522064a0620836404ca04a2048203c103a203220260822081e081618041000) (WS 17 17 0x485e2c2908190c0c410363025101201080403c2019100a8804c1020100d2402060092800)) (WD 51 (WS 13 4 0x83320d902080c) (WS 17 18 0x40cc4852e0315012840900840101e1c0e8906820321015080987044281e08071c0202008a000)))) (WS 17 17 0x18062283010130409040440420180f840642026041102068302c280e38060402010045000)))))) (WS 18 16 0xa0128a048060b940420a100a03c1c0c8a02414070181820058a00e1e03030080c0095800))) (WD 40 (WS 14 11 0x205020b9030408101a2060814404100c2020806) (WD 38 (WS 16 17 0x804c505050460840203c2032102c402a20240822081a10181816280e100c10080802) (WD 36 (WS 13 3 0x4121058818) (WD 49 (WS 16 17 0xa0624048304cc04690421040403c283a183440321826282420222816480e40080802) (WS 16 17 0x80622048404c1050504640420840203e203220260822081a1816280e300c10080802)))))) (WD 36 (WS 13 3 0x4121058818) (WD 40 (WS 14 7 0x205020b9042408101a204080c) (WD 37 (WD 27 (WD 49 (WS 17 16 0xe0311c0da809420480420080f0e07448341019080907044281e08090e02820083000) (WD 38 (WD 48 (WS 14 8 0x418204c20b902a408101a204080c) (WS 16 17 0x5060404c8062103620480840203e2032402a20260822081a1816280e300c08024000)) (WD 48 (WD 44 (WD 35 (WS 15 15 0x6118c2c104c40c501288280844107c20a0411081e102c20390030802) (WS 16 17 0x4046404c806210361050204840420840203e203220260822081a1816280e300c0802)) (WS 16 17 0x48582060404c80627036204840420840203e203220261020201a100e480c10047800)) (WS 17 17 0x5060202660188206c2048202202100c07c20321013020881034181614071c03010044000)))) (WD 51 (WS 13 4 0x83320d902080c) (WD 48 (WS 14 7 0x2060419882e408101a204080c) (WD 43 (WS 17 17 0x100562830081201080203c201d080c8c0502026041102068302c280e18050402010045000) (WD 38 (WS 16 16 0x804c506020480840203c2032602a20260822081a1816280e100c100808025000) (WD 49 (WD 50 (WS 16 13 0x8064f0662040603a78347022301e3816780e780a600878026000) (WD 41 (WD 47 (WS 16 18 0x185e2064c062304c1066a04a2048203c183a2032182608240822081e0816080e18041000) (WS 17 17 0x485e242908190c0c420663025101201080403c2019100902040201a08072402060092800)) (WS 17 17 0x4852e0310819a809420480420080f0e07448341019080907044281e08071c0202008a000))) (WS 15 17 0x7062a098415a8332048108080f9019202610442068c0b280e601840204015000))))))) (WS 17 15 0x401288090082e48210410080784032201208070602c480e1406080202004a000))))) (WD 38 (WD 23 (WD 36 (WS 13 3 0x4121058818) (WD 40 (WS 17 17 0x150502024200ba009840440820300c18054402674104206900303816340a2a04230181802) (WS 16 16 0x50502048804c204408402032602a20260822081a1816280e100c100808025000))) (WS 17 16 0x141748130408808401019040b120542024241016068203018161c060402010045000)) (WD 36 (WS 13 3 0x4121058818) (WD 37 (WD 44 (WS 15 17 0x3058809481230262044e08421010191028404c608840f2816701cc018c011000) (WD 27 (WS 15 15 0x1c0d942c2048809881110210840406880c90131022201ca0308025800) (WD 51 (WS 13 4 0x83320d902080c) (WS 15 16 0xa0cc81210262044108080c8813102410442068c0b280e201840204015000)))) (WS 16 15 0x804a20482044404208402032202a2026101c10161814200e180c30087000))))))
  h (by decide +kernel)
private def jY:Lean.RArray Formula:=(a8 20 (a8 10 (a8 5 (a8 2 (a8 1 cU cW) (a8 3 bL (a8 4 (ab (a9 (a7 gm aA))) eV))) (a8 7 (a8 6 (ab (a9 (a7 (a7 eJ aH) aB))) (ab (a9 (a7 (a7 e8 b7) aQ)))) (a8 8 (ab (a9 (a7 aS al))) (a8 9 (ab (a9 (a7 (a7 lX (ai (-4) 15)) ap))) cZ)))) (a8 15 (a8 12 (a8 11 fH (ab (a9 (a7 jg aJ)))) (a8 13 (ab (a9 (a7 hN aM))) (a8 14 (ab (a9 (a7 (a7 (a7 (a7 aL aB) cw) ap) aY))) (ab (a9 (a7 (a7 (a7 (a7 al aQ) eL) aq) aK)))))) (a8 17 (a8 16 el (ab (a9 (a7 (a7 bD eB) av)))) (a8 18 (ab (a9 (a7 (a7 aP dj) aw))) (a8 19 i2 (ab (a9 (a7 be aJ)))))))) (a8 30 (a8 25 (a8 22 (a8 21 (ab cq) (ab (a9 (a7 aM aB)))) (a8 23 (ab (aj (a9 (a7 (a7 dC aB) aq)) (a9 (a7 (a7 dC aS) aB)))) (a8 24 (ab (a9 (a7 (a7 lw aH) av))) (ab (a9 (a7 aF aC)))))) (a8 27 (a8 26 (ab (a9 (a7 (a7 (a7 fi b7) aC) aw))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hY (ai (-4) 1)) dF) (ai (7) 8)) jV) (ai (-17) 10)) (ai (-7) 11)) (ai (-4) 12)) lj) (ai (14) 15)) bZ) eQ)))) (a8 28 bB (a8 29 (ab (aj (a9 (a7 bI ap)) (a9 (a7 bC aq)))) (ab (aj (a9 (a7 ak aw)) yA)))))) (a8 35 (a8 32 (a8 31 ew ep) (a8 33 (ab (aj (a9 jm) (a9 jp))) (a8 34 dQ (ab (aj (a9 (a7 cj aL)) (a9 (a7 cT al))))))) (a8 37 (a8 36 e6 (ab (aj (a9 aR) i1))) (a8 38 eA (a8 39 dP (ab iY)))))))
private theorem oc (c:Int.Internal.Linear.Context) (h:present c jY):False:=
 sumFalse c jY
  (WD 22 (WD 27 (WS 13 3 0x40d9048812) (WD 28 (WS 15 12 0x507100da01610348061009a00f20147021c020c016800) (WD 29 (WS 15 14 0x201d2838806c80b081a4030803c806a00a4810e01100114013800) (WD 30 (WS 13 3 0x40f1074822) (WD 31 (WD 32 (WS 13 5 0x10404152099018808) (WD 33 (WD 34 (WD 35 (WS 15 14 0x2c233040806c60b081a40302055008a010201470206028c016800) (WD 36 (WS 14 5 0x1048211a03e20b8822) (WD 37 (WD 38 (WD 39 (WS 17 17 0x104e102440108a0802036041a080c02040101e040e080601028181014050402010044000) (WS 14 13 0x204e613104a8120846611104020a102020708102028802)) (WS 17 17 0x504c102440108a0802036041a080c02040101e040e0806010281810140504020200c0802)) (WS 17 17 0x104a102440108a0802036041a080c02040081c100c020503020280a08040401810045000)))) (WS 17 14 0x308900422020080d810682030100f0806020281010100506020600c8800)) (WS 16 13 0xc0424036182c10344030282a401e181620143810700818026800))) (WS 16 16 0x803e203c2036182c0834203210261020101e081a181420105808100410022800)))))) (WS 15 13 0x202c106880c10131024403c40508091010301ce0218035000))
  h (by decide +kernel)
private def jZ:Lean.RArray Formula:=(a8 29 (a8 14 (a8 7 (a8 3 (a8 1 cU (a8 2 cW (ab (a9 (a7 aT aS))))) (a8 5 (a8 4 eU (ab (a9 (a7 gm ap)))) (a8 6 c9 eV))) (a8 10 (a8 8 (ab (a9 (a7 (a7 dU aH) aC))) (a8 9 (ab (a9 (a7 (a7 dp b7) aX))) dZ)) (a8 12 (a8 11 (ab (a9 (a7 (a7 lX gV) aY))) cZ) (a8 13 di (ab (a9 (a7 jg aJ))))))) (a8 21 (a8 17 (a8 15 (ab (a9 (a7 hN aM))) (a8 16 (ab (a9 (a7 (a7 (a7 (a7 aL aC) eF) aY) aI))) (ab (a9 (a7 (a7 (a7 (a7 al aX) eD) aK) aN))))) (a8 19 (a8 18 i2 (ab dN)) (a8 20 (ab dW) (ab (a9 (a7 b7 ap)))))) (a8 25 (a8 23 (a8 22 bL (ab bO)) (a8 24 (ab (aj (a9 (a7 (a7 (a7 jl eC) aC) aK)) (a9 (a7 (a7 (a7 dC aS) (ai (4) 12)) aC)))) (ab (aj cO (a9 (a7 aD aC)))))) (a8 27 (a8 26 (ab (a9 (a7 (a7 (a7 dH aM) aS) aC))) (ab (a9 (a7 (a7 iJ aH) aG)))) (a8 28 (ab (a9 (a7 aF av))) (ab (a9 (a7 (a7 (a7 cP b7) av) aA)))))))) (a8 44 (a8 36 (a8 32 (a8 30 (ab (a9 (a7 (a7 (ai (-4) 3) b7) av))) (a8 31 (ab (a9 (a7 (a7 (a7 ba (ai (4) 3)) aH) aQ))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hY (ai (-4) 1)) dF) (ai (7) 8)) jV) (ai (-17) 10)) (ai (-7) 11)) lj) jT) (ai (14) 16)) gh) (ai (-2) 18)))))) (a8 34 (a8 33 e6 bB) (a8 35 ep (ab (aj (a9 fu) (a9 iP)))))) (a8 40 (a8 38 (a8 37 (ab (aj cq (a9 lZ))) dQ) (a8 39 ew (ab (aj (a9 (a7 bV aL)) (a9 (a7 bK al)))))) (a8 42 (a8 41 gr (ab (aj (a9 (a7 (a7 (a7 (a7 bW (ai (4) 2)) a_) bo) aX)) (a9 (a7 (a7 (a7 (a7 sB (ai (-4) 2)) bf) aS) aC))))) (a8 43 (ab (aj (a9 (a7 bI aQ)) (a9 (a7 bC aB)))) (ab (aj (a9 (a7 ba aX)) (a9 (a7 bm aC)))))))) (a8 51 (a8 47 (a8 45 (ab (aj (a9 iK) (a9 iQ))) (a8 46 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 iO bD) dk) eN) aM) gT) al) av) eD) aK) aN)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 gS bW) cx) jc) aJ) eM) aL) aw) eF) aY) aI)))) (ab (aj (a9 (a7 bu aH)) (a9 (a7 hU b7)))))) (a8 49 (a8 48 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aD bQ) bD) (ai (4) 2)) eJ) aT) aH) io) al) aQ) aC) av) eF) gV) eQ) aI)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hS bW) (ai (-4) 2)) e8) aZ) b7) (ai (-4) 10)) aL) aB) aX) aw) eD) (ai (4) 16)) gh) aN)))) (ab (aj (a9 bW) eW))) (a8 50 (ab (aj (a9 (a7 ba bf)) (a9 (a7 bm a_)))) (ab (aj cO (a9 iR)))))) (a8 55 (a8 53 (a8 52 (ab (aj dV (a9 hW))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 lv a_) aH) aM) io) dB) aC) av) aG) gV) aY)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 mi bf) b7) aJ) (ai (-4) 10)) dI) aX) aw) aA) (ai (4) 16)) aK))))) (a8 54 (ab (aj (a9 (a7 sx bE)) (a9 (a7 bM bu)))) (ab (aj (a9 (a7 aP aY)) (a9 (a7 aD aK)))))) (a8 57 (a8 56 (ab (aj fs (a9 iS))) dP) (a8 58 (ab (aj (a9 (a7 aF aY)) (a9 (a7 aU aK)))) (ab (aj (a9 (a7 aF bf)) (a9 (a7 aU a_))))))))))
private theorem og (c:Int.Internal.Linear.Context) (h:present c jZ):False:=
 sumFalse c jZ
  (WD 23 (WD 32 (WS 18 18 0x46100482e0a0f8903c240e81036140c8102c80090502202078401a16060981624050100610008a800) (WD 33 (WS 13 3 0x4109044816) (WD 34 (WS 13 4 0x822204902080c) (WD 35 (WD 36 (WS 19 18 0x48241c046040840e10024170083e12078080e808190702a0504d000901c100801a0902c1c02008020d800) (WD 37 (WD 38 (WS 14 4 0x813084020d082c) (WD 40 (WS 20 19 0x2505058046020420c02e0083e1803c0203a010320f02cb80240781e1701a088180c0160581412810090081800604802) (WD 41 (WS 13 6 0x20a4840419206901c800) (WD 42 (WD 43 (WS 19 19 0x22158302a060520c0a01810830170183e0c078180e82816480240503c180682c0c060160d0282a030280303802) (WD 44 (WD 45 (WS 14 11 0x205a416105220f902a607881860508104020802) (WD 46 (WS 14 10 0x817085a2161052210883a40908202070810) (WD 47 (WS 14 13 0x205e60b883e40f102c608101a606181620310064008800) (WD 48 (WS 16 16 0x30605052804c2042083e2038302a40240820201c081818142810800c10080802) (WD 49 (WS 17 19 0x1418830c0185e782e06108305c483c0c1d080b3c048281e180d04060302c2014140840030400c0802) (WS 14 13 0x1062218085a813304a210883820a8820207080e4031000)))))) (WS 16 16 0x605828566042302e183e603c603a102c081e381830165814a80c100628029000))) (WD 50 (WS 16 18 0x1064205420523050804a2042083e203c203a102a0820201c08181814080e300c08022000) (WS 17 18 0x90c8405420294012890904042081f100f08074402c100f100708030481410082403010102802)))))) (WS 18 18 0x80128a042120b8283e240f0903a040d85032040b0081e10068581812058901446030100610008a800))) (WS 16 18 0xc04640446042182e183e303c603a3032102a0820281818165014200eb80c100820028800))))) (WD 34 (WS 13 4 0x822204902080c) (WD 51 (WD 36 (WD 41 (WD 52 (WS 14 10 0x81a1052619883e20c9020206980e4019004) (WD 33 (WS 13 3 0x4109044816) (WD 53 (WS 16 13 0x806a105208480866082e203c0832102a08260820181a080e280a) (WS 14 16 0x81a884221a08522120866811083a20c982a2098820205100e2008800)))) (WD 33 (WS 13 3 0x4109044816) (WD 52 (WS 17 17 0x14068102108149409148669822020b8b07c203c101d480a9004d3020080e4a038600cb004) (WD 53 (WS 17 15 0x581a810d00842042906120305c603c041d0a0a84050102608100a0681020280a) (WS 14 15 0x206a21a08422149048419b04420ea82a409902020708144038802))))) (WD 41 (WS 14 10 0xc148848419983260a181a205180ee018802) (WD 33 (WS 13 3 0x4109044816) (WD 50 (WD 53 (WS 19 16 0x900d408190402108052030cc1a0b8101f1a03c10074140a814100501a030301a050200802802) (WD 40 (WD 52 (WD 54 (WD 55 (WS 15 10 0x1437606810916198c1f30201028c038c065006) (WS 16 16 0x586e486c806a7064204220529044083e203a702a28263820201c380e200c6804)) (WS 15 12 0x90d881a3828083ee058a079c0c1014502100314047806)) (WD 54 (WD 56 (WS 15 16 0x60e021a1035084210a4c199822083a50544098810081c3028403a0031802) (WS 14 14 0x61c186c21a206a8190842214b04420ea82a4099020207100e)) (WS 14 11 0x186c814202c407901820510104031808e018802))) (WS 16 16 0x5050806a20423066083e203a1032302a08261820101c2814280e300c30061802))) (WS 14 6 0xe19084841988146020802))))) (WD 33 (WS 13 3 0x4109044816) (WD 32 (WD 53 (WD 57 (WS 19 16 0x90e5001a810210482e0107c480f0101d010320e054320a01413038201003416018080202000) (WD 41 (WD 58 (WS 14 13 0x2074c14987260ca02c20a101e6069018205080ea018802) (WS 14 16 0x81d3840810882e20fa03c80e903240a90282080818605100e200a800)) (WS 15 16 0x40a461ca4202042105c20f901e203a2058207880e1818402840408031002))) (WS 16 14 0x806ac84020424866083e203a1032202c7028101e101c201810046800)) (WD 40 (WD 24 (WD 53 (WS 19 17 0x6006a0e06034140702002042090cc1a0b8041f1a03c04074040c810160101e1803408060340801004) (WD 41 (WS 13 6 0x20a4840419206901c800) (WS 16 15 0x2052806a703020424866083e203a202c101e201c20181010680c10045800))) (WS 13 4 0x418414102080c)) (WD 41 (WS 13 6 0x20a4840419206901c800) (WD 36 (WD 53 (WS 19 17 0x4006a09090081482420020420905c020f8901e0203a0e0541c0a01413038200e03404040080201000) (WS 16 16 0x806a4848205290502042083e203a702a702828263820201c380e900c10045800)) (WD 43 (WD 53 (WS 20 17 0xc006a0c856020522b84002042048660c82e0083e3203c0203a0202c0101e1701a02018010100700801004) (WD 50 (WS 16 16 0x1064806a205230502042083e203a102a0820201c08181814080e500c08022000) (WS 14 9 0x3864415984880b101e40608146020802))) (WD 53 (WD 49 (WS 18 17 0x3062a01a820521010020420c0b8083e300f0203a040a80820100680818060502810040200802) (WD 39 (WS 15 17 0x184ea0c5014a021102e207d00f201d302a3040807040c3814101da030c011800) (WS 16 17 0x304e20522042082e083e203c203a102c081e101c181808141010480c500808049000))) (WS 16 16 0x806a185620522042083e203a102a0820201c081818141010680c100808023000)))))))))))
  h (by decide +kernel)
private def j_:Lean.RArray Formula:=(a8 33 (a8 16 (a8 8 (a8 4 (a8 2 (a8 1 dM cv) (a8 3 (ab (a9 (a7 aM aB))) fH)) (a8 6 (a8 5 (ab (a9 (a7 iz aY))) hZ) (a8 7 (ab (a9 (a7 (a7 dU bo) av))) (ab (a9 (a7 (a7 dp aS) aw)))))) (a8 12 (a8 10 (a8 9 (ab (a9 (a7 (a7 (a7 (a7 aM ip) cH) ij) aI))) c9) (a8 11 ei (ab (a9 (a7 jg al))))) (a8 14 (a8 13 (ab (a9 (a7 hN aL))) (ab (a9 (a7 (a7 (a7 (a7 aX av) bZ) aI) b9)))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 aC aw) cy) aN) bt))) el)))) (a8 24 (a8 20 (a8 18 (a8 17 (ab (a9 (a7 (a7 bD e7) aq))) (ab (a9 (a7 e7 aq)))) (a8 19 (ab (a9 (a7 (a7 aP dF) ap))) (ab (a9 (a7 iu b7))))) (a8 22 (a8 21 (ab (a9 l_)) (ab (a9 (a7 (ai (-4) 6) aq)))) (a8 23 (ab (a9 (a7 (a7 ba (ai (4) 6)) ap))) (ab (a9 (a7 (ai (-16) 3) al)))))) (a8 28 (a8 26 (a8 25 (ab (a9 m8)) (ab dN)) (a8 27 (ab eT) (ab (a9 (a7 aS aY))))) (a8 30 (a8 29 (ab (a9 (a7 (a7 (a7 aH dI) av) aN))) (ab (a9 (a7 (a7 (a7 b7 dB) aw) aI)))) (a8 31 (ab (a9 (a7 (a7 (a7 aB cw) ij) aI))) (a8 32 (ab (a9 (a7 (a7 (a7 (a7 (a7 aF eM) (ai (4) 11)) (ai (5) 12)) (ai (4) 14)) (ai (-5) 18)))) (ab (a9 (a7 (a7 iJ bo) aq))))))))) (a8 49 (a8 41 (a8 37 (a8 35 (a8 34 (ab (a9 (a7 aF aG))) (ab (a9 (a7 (a7 (a7 cP aS) aG) ap)))) (a8 36 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hY (ai (-4) 1)) fk) (ai (7) 10)) (ai (4) 11)) (ai (-17) 12)) (ai (-7) 13)) jT) (ai (-4) 15)) (ai (14) 17)) (ai (2) 18)) (ai (-2) 19)))) eA)) (a8 39 (a8 38 (ab (aj cO (a9 iR))) (ab (aj (a9 (a7 ak aT)) sk))) (a8 40 e6 dP))) (a8 45 (a8 43 (a8 42 bB (ab (aj (a9 (a7 cQ aw)) (a9 (a7 dL av))))) (a8 44 (ab (aj (a9 (a7 hO aI)) (a9 (a7 bP aN)))) (ab (aj (a9 (a7 aD aR)) (a9 (a7 aP bj)))))) (a8 47 (a8 46 fW i3) (a8 48 (ab (aj (a9 (a7 aF bf)) (a9 (a7 aU a_)))) fQ)))) (a8 57 (a8 53 (a8 51 (a8 50 (ab (aj (a9 (a7 jS aL)) (a9 (a7 (aW (ao 17)) al)))) (ab (aj (a9 (a7 aF aT)) (a9 (a7 aU aZ))))) (a8 52 (ab (aj (a9 (a7 bI aX)) (a9 (a7 bC aC)))) ew)) (a8 55 (a8 54 (ab (aj fs (a9 iS))) (ab (aj (a9 (a7 cj aX)) (a9 (a7 cT aC))))) (a8 56 (ab (aj (a9 (a7 ba bf)) (a9 (a7 bm a_)))) (ab (aj fN (a9 iT)))))) (a8 61 (a8 59 (a8 58 (ab (aj (a9 (a7 (ao 18) aI)) (a9 (a7 (aW (ao 19)) aN)))) (ab (aj (a9 (a7 ba aT)) (a9 (a7 bm aZ))))) (a8 60 (ab (aj (a9 (a7 bI bf)) (a9 (a7 bC a_)))) (ab (aj cq (a9 lZ))))) (a8 63 (a8 62 (ab (aj (a9 (a7 fo aX)) (a9 (a7 hT aC)))) (ab (aj (a9 (a7 aU aR)) (a9 (a7 aF bj))))) (a8 64 (ab (aj (a9 (a7 (a7 (a7 (a7 eh al) aQ) aX) gh)) (a9 (a7 (a7 (a7 (a7 a_ aL) aB) aC) eQ)))) (a8 65 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 aU (ai (8) 3)) al) aw) ap) aK)) (a9 (a7 (a7 (a7 (a7 (a7 aF (ai (-8) 3)) aL) av) aq) aY)))) (ab (aj (a9 (a7 aF bM)) (a9 (a7 aU bH)))))))))))
private theorem oi (c:Int.Internal.Linear.Context) (h:present c j_):False:=
 sumFalse c j_
  (WD 36 (WD 37 (WD 38 (WD 41 (WS 13 3 0x4149050812) (WD 42 (WS 20 17 0xc854060521a04c01846060420c038900320d0240601e0681a12016098140c012088100a80a0d00605802) (WS 16 16 0x28546052204c1846604230381024601e081a381430125810a80a100628029000))) (WS 13 4 0x8262129090820)) (WD 41 (WS 13 3 0x4149050812) (WD 40 (WD 43 (WS 18 14 0xa1587050301481046101084038800c84026100784016080503810060086800) (WD 39 (WD 44 (WD 46 (WD 47 (WS 16 10 0x305e085c1850083c0838803210160812180e2006) (WD 48 (WS 20 19 0xb00601405e1c0580484e020520084602042070400483a0d83602834580300201e0381c0b0180a00c068060100407800) (WD 42 (WS 17 8 0xc2a4018010b8083c041c040b810242006) (WD 49 (WS 15 13 0x106250a9c1420291046808460e200f20143024e040c016800) (WS 17 14 0x40c5505060290c1198084283c381c30078c028701254082801890051000))))) (WD 47 (WS 16 10 0x305e1850083c0838803210160812180e08082806) (WS 15 15 0x817b02e605080a4411a021083c4071007900a2012702040310031802))) (WS 17 15 0x4016050acb05020290411880882038200f080688028201224081001850043800)) (WD 44 (WD 48 (WD 50 (WD 51 (WD 46 (WS 16 14 0x305c28664058084e10400838103608348032081c1016101050061002) (WS 16 17 0x285c2064284e3850084620421838803210281024201e081a10161814201010061002)) (WS 17 18 0xa0cc606480300213950a020520423081081070703640180c090403c181a080c0a05020087800)) (WS 23 18 0x7e0324e00600580a00801482d0240090460480840260f80fc1e00203a05a0689c00c00101407e02007e03813806009002038000)) (WS 18 15 0x200601c139505030148304630108283c1c0e0202e3007860142a040a006120091000)) (WS 17 15 0x40160409c2856582810148208c4044101c100784034401424081001850043800)))) (WD 48 (WD 52 (WD 43 (WD 45 (WD 53 (WS 14 5 0x106a81a08502100824) (WD 54 (WD 55 (WS 16 8 0x106e08560838803210160812080e080a) (WS 14 10 0x41b886c81a8856214104820d1020207080c)) (WS 17 19 0x141b180b500601029021184084083840180c0b0404820200c0d04060502808121c051c0202008e800))) (WS 19 18 0xe02d0a056040a40211810210583805069200c8381502024040400e070480b05812070141c02008020e800)) (WD 53 (WS 14 5 0x106a81a08502100824) (WD 50 (WD 44 (WS 14 5 0x205841908502100824) (WD 54 (WD 47 (WS 20 19 0x1905e180580e0640605201846060440c03890032070240601e0681a12016098140c012088100c80e1d00a0d00605802) (WD 39 (WD 51 (WD 46 (WD 45 (WS 18 14 0x20168185c04138285680180103a400c0202c040682018040500810080180802) (WS 17 13 0x405a04330213840bd00600828020e8106880300815020702030100c)) (WS 20 19 0xe85c0484e1405e0e06ab006006850020520504800846020420483a0283458030070200381c0b0180a00c0700801004)) (WD 56 (WS 17 11 0x81c010cc084e082b401801074803008120206820300814) (WS 17 14 0x40e0084e102f021b200c010500824020e8106880300810020702030100c))) (WD 55 (WD 56 (WS 17 15 0x101c0a0dc184e0c1c600c84048101a180b040501020280e140506020700c0802) (WS 20 20 0x160701305e0386c10058800600704801046040440203a0183440030020280b0200381c08018038100980c0180a0180206800)) (WS 20 18 0xc06e100580806a038568006001046040440203a4003002028040200801802014038100600c0500a0180206800)))) (WS 19 18 0x6c3618058800c0181480c230604402078040e100180601e0603410060300a010122101444020180226800))) (WS 23 18 0x7e0324e00600400a41681200482302404201307c07e0f00101d02d0344e00600080a03f01003f01c09c0300b002809002038000)))) (WS 16 17 0x80682052104a0846204418388032201e081a1016181418122010580a100610022800)) (WD 57 (WS 19 14 0x143940060080a4041182021040380805c10078100a04012070201c0280c0106800) (WD 49 (WD 39 (WD 58 (WS 17 16 0xd03a02138e0c4c872302906118c084083a681218078d034981444082a029a00c5802) (WD 46 (WD 59 (WD 42 (WS 17 8 0xc2a0217200c0083c041c040b810242006) (WD 60 (WD 61 (WD 63 (WS 13 8 0x83f21710708124082039014802) (WD 64 (WS 13 9 0x108043f21d90b88384172069028812) (WS 16 8 0x1080087a084e8060083a0834081c1006))) (WS 15 15 0xe1eb83c3054209d01890290846408440e901220202028e0288027800)) (WS 17 10 0x40f03076042e4018010780838081702048301c180a))) (WS 17 17 0x14076703a1213960c420522824021184084483a381b0a0d0e040381c50060202820087800)) (WD 42 (WS 17 8 0xc2a401801078083808170204810102806) (WD 62 (WS 16 16 0xc07c5054885c184e50622052084620423040183a0834201e181c1010080a3008) (WS 17 17 0x1807c142a2417140e860520c231811060705020080f02068702830122c0842028200c2802))))) (WD 63 (WS 19 15 0x1701fa402760060480a42411920210283e90070180b9200f120149b020b803b40053b802) (WD 46 (WD 59 (WS 18 9 0x90760a170284ec0180083e0a0e0302e12038380a) (WD 64 (WS 17 16 0x80402c1f9109c40620c3904118808468384017080a0803c801a500a08040b018180a) (WS 18 16 0x1c200b0761418b80600611860420c0e808340c0a0601e0e070381016030500a02008f000))) (WS 19 15 0xee170d83f0c84ec00c0901484823240420507c320e030172401e24028480406c062c80a)))) (WD 65 (WS 15 3 0x102084310818) (WD 63 (WS 18 16 0x881f9008230148304630108283c600e0c01e08058601460049b8104403a600a280195802) (WS 18 14 0xd01fb008290148904690108283e90078601648050581068032000a32013b800))))))))) (WD 41 (WS 13 3 0x4149050812) (WD 52 (WD 48 (WD 55 (WD 56 (WD 46 (WS 17 15 0x617080e0506e0c1c600c84048101a180b040503024081014070a028400c0802) (WS 16 17 0x285c20702052204808462042183880321024081a1016181418122010380a10061002)) (WD 45 (WS 14 4 0x816907020b0822) (WD 50 (WD 44 (WD 51 (WD 47 (WS 18 19 0x1705ef016180640814820480211820423c100583c100e00834c00c8c0240607060161004810102e0393006) (WS 19 18 0xb82f0c066580b1801803029060480308c1810858200c03605068c00c02c0e06018110202e030c80305802)) (WS 18 19 0x5066a8161b06440180305208120084608108a840020e07036200c0082636090181a040602814040107800)) (WD 63 (WS 16 19 0x507e8058405a205220480846204440388032102a081a1016181440124810280e800a10063802) (WS 16 18 0x307e8058405a20522048084620448032102a081a101618140810180c400a100608043800))) (WS 23 18 0x7e0324e00600400a40901200482302404201307c07e0f00101d02d0344e00600080a03f01103f01c09c0300b002809002038000)))) (WS 18 18 0x141ba0060101a02052081200846081081040040d900300207020180205018100a030100a020084000)) (WD 63 (WS 18 16 0x881fa006030148c0480c118c0420a0f18038080b8601460049b8104403a600a280195802) (WD 39 (WS 19 15 0x16139f83f60060480a4901204823240420507c160e83017120143f0186a02890023b800) (WD 59 (WS 21 15 0xee1d81e09c1187eac0300281481409002846050210100f81e0701582e0280a0540383d01405004) (WS 17 14 0xc0ec284e483f30149809030466021020f85070601430081e03190155800))))) (WS 16 17 0x40682052204808461044104218388032081a1016181418122010480a100610022800))))
  h (by decide +kernel)
theorem kLN
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0->0<n->4*((e+n)/4)-e<=tw) :
 0<=7*k+4*r-7*e-2*w-4*g+17*i-2*b-14*v+2*a-2*(a%2)+2*(2*D)+2*z+4*tw:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=r:=by clear * - rn;omega
  have f10:0<=i+k:=by clear * - ki;omega
  have f11:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f13:0<=z:=by clear * - zn;omega
  have f14:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f15:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f16:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f17:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f18:0<=1+D:=by clear * - lo;omega
  have f19:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f20:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f21:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f22:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f23:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear * - sh;omega
  have f24:0<=g:=by clear * - g0;omega
  have f25:0<=(-g):=by clear * - g0;omega
  have f26:0<=i+r+(-w):=by clear * - wi;omega
  have f27:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f28:(0<=(-v)\/(0<=(-1)+k+(2)*w\/0<=(-2)+(2)*k+(-r)+(2)*w)):=by clear * - thr vn ii iv;first|omega|(by_contra! tmp;have a0:=thr (by omega);omega)
  have f29:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f30:0<=2+tw:=by clear * - tl;omega
  have f31:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have f32:0<=(-1)+(-4)*(a/2)+(-4)*D+(2)*b+(7)*e+(4)*g+(-17)*i+(-7)*k+(-4)*r+(-4)*tw+(14)*v+(2)*w+(-2)*z:=by clear * - bad g0;omega
  have f33:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f34:(0<=(-1)+(-tw)\/0<=tw):=by clear * -;omega
  have f35:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f36:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f37:(0<=(-(z/8))\/0<=(-1)+(z/8)):=by clear * -;omega
  have f38:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f39:(0<=(-((e-u)/4))\/0<=(-1)+((e-u)/4)):=by clear * -;omega
  have f40:(0<=(-1)+(-((r-e)/2))+(-u)\/0<=((r-e)/2)+u):=by clear * -;omega
  have f41:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f42:(0<=(a/2)+D+(-e)+i+r+tw\/0<=(-1)+(-(a/2))+(-D)+e+(-i)+(-r)+(-tw)):=by clear * -;omega
  have f43:(0<=(-1)+(-((e-u)/4))+(u/2)+(-u)\/0<=((e-u)/4)+(-(u/2))+u):=by clear * -;omega
  have f44:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f45:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f46:(0<=4+(-r)\/0<=(-5)+r):=by clear * -;omega
  have f47:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have f48:(0<=(-((r-e)/2))+(-u)\/0<=(-1)+((r-e)/2)+u):=by clear * -;omega
  have f49:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f50:(0<=(-1)+(a/2)+D+(-3)*((e-u)/4)+(-3)*(z/8)+(-b)+(-e)+(-g)+(2)*i+tw+u+(-v)\/0<=(-(a/2))+(-D)+(3)*((e-u)/4)+(3)*(z/8)+b+e+g+(-2)*i+(-tw)+(-u)+v):=by clear * -;omega
  have f51:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  exact ob (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf ((r-e)/2)) (.leaf ((e-u)/4)))) (.branch 6 (.branch 5 (.leaf (u/2)) (.leaf (z/8))) (.branch 7 (.leaf a) (.branch 8 (.leaf b) (.leaf e))))) (.branch 13 (.branch 11 (.branch 10 (.leaf g) (.leaf i)) (.branch 12 (.leaf k) (.leaf r))) (.branch 15 (.branch 14 (.leaf tw) (.leaf u)) (.branch 16 (.leaf v) (.branch 17 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩,⟨⟨f45,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f51⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=i+k:=by clear * - ki;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f19:0<=(-8)+g:=by clear * - ge gd;omega
  have f20:0<=(-z):=by clear * - zz;omega
  have f21:0<=(-g)+r:=by clear * - far;omega
  have f22:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have f23:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f24:0<=2+tw:=by clear * - tl;omega
  have f25:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have f26:0<=(-1)+(-4)*(a/2)+(-4)*D+(2)*b+(7)*e+(4)*g+(-17)*i+(-7)*k+(-4)*r+(-4)*tw+(14)*v+(2)*w+(-2)*z:=by clear * - bad ge;omega
  have f27:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f28:(0<=5+(-w)\/0<=(-6)+w):=by clear * -;omega
  have f29:(0<=(-1)+(-u)\/0<=u):=by clear * -;omega
  have f30:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f31:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f32:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f33:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f34:(0<=6+(-k)\/0<=(-7)+k):=by clear * -;omega
  have f35:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f36:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f37:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f38:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f39:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  exact oc (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/8)) (.leaf ((r-e)/2)))) (.branch 6 (.branch 5 (.leaf ((e-u)/4)) (.leaf (u/2))) (.branch 7 (.leaf a) (.branch 8 (.leaf b) (.leaf e))))) (.branch 13 (.branch 11 (.branch 10 (.leaf g) (.leaf i)) (.branch 12 (.leaf k) (.leaf r))) (.branch 15 (.branch 14 (.leaf tw) (.leaf u)) (.branch 16 (.leaf v) (.branch 17 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩
 ·have tn:=tn (by omega) (by omega)
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=r:=by clear * - rn;omega
  have f10:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f11:0<=a:=by clear * - an;omega
  have f12:0<=z:=by clear * - zn;omega
  have f13:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f14:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f15:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f16:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=u:=by clear * - near;omega
  have f22:0<=(-u):=by clear * - near;omega
  have f23:(0<=(-a)+(-2)*g+(2)*n+r+w\/0<=(-2)*g+i+(4)*n+r):=by clear * - near;omega
  have f24:(0<=(-v)\/0<=(-2)+r):=by clear * - near ii iv vn;omega
  have f25:0<=(2)*D+(-g)+i+r:=by clear * - near;omega
  have f26:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f27:0<=2+tw:=by clear * - tl;omega
  have f28:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have f29:0<=(-4)*((e+n)/4)+e+tw:=by clear * - tn;omega
  have f30:0<=3+(4)*((e+n)/4)+(-e)+(-n):=by clear * - tn;omega
  have f31:0<=(-1)+(-4)*(a/2)+(-4)*D+(2)*b+(7)*e+(4)*g+(-17)*i+(-7)*k+(-4)*r+(-4)*tw+(14)*v+(2)*w+(-2)*z:=by clear * - bad ge;omega
  have f32:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f33:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f34:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f35:(0<=1+(-((e+n)/4))\/0<=(-2)+((e+n)/4)):=by clear * -;omega
  have f36:(0<=(-w)\/0<=(-1)+w):=by clear * -;omega
  have f37:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f38:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f39:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f40:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  have f41:(0<=(-D)+(4)*(g/8)+((r-e)/2)+(-i)+(-r)\/0<=(-1)+D+(-4)*(g/8)+(-((r-e)/2))+i+r):=by clear * -;omega
  have f42:(0<=5+(-n)\/0<=(-6)+n):=by clear * -;omega
  have f43:(0<=3+(-r)\/0<=(-4)+r):=by clear * -;omega
  have f44:(0<=2+(-D)\/0<=(-3)+D):=by clear * -;omega
  have f45:(0<=(-1)+(a/2)+D+(2)*(g/8)+(-2)*e+(-g)+(2)*i+k+tw+(-2)*u+w+z\/0<=(-(a/2))+(-D)+(-2)*(g/8)+(2)*e+g+(-2)*i+(-k)+(-tw)+(2)*u+(-w)+(-z)):=by clear * -;omega
  have f46:(0<=((e+n)/4)+(-e)\/0<=(-1)+(-((e+n)/4))+e):=by clear * -;omega
  have f47:(0<=(-2)+(a/2)+D+(4)*(g/8)+(-2)*((e+n)/4)+(-b)+(-e)+(4)*i+k+(-n)+r+tw+(2)*u+(-4)*v+(-2)*w+(-z)\/0<=1+(-(a/2))+(-D)+(-4)*(g/8)+(2)*((e+n)/4)+b+e+(-4)*i+(-k)+n+(-r)+(-tw)+(-2)*u+(4)*v+(2)*w+z):=by clear * -;omega
  have f48:(0<=(-D)\/0<=(-1)+D):=by clear * -;omega
  have f49:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f50:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f51:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f52:(0<=(a/2)+D+((r-e)/2)+(-e)+(-g)+(4)*i+(2)*k+r+tw+u+(-4)*v+(-w)\/0<=(-1)+(-(a/2))+(-D)+(-((r-e)/2))+e+g+(-4)*i+(-2)*k+(-r)+(-tw)+(-u)+(4)*v+w):=by clear * -;omega
  have f53:(0<=(-1)+(g/8)+(-((e+n)/4))\/0<=(-(g/8))+((e+n)/4)):=by clear * -;omega
  have f54:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  have f55:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f56:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f57:(0<=2+(-w)\/0<=(-3)+w):=by clear * -;omega
  have f58:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  exact og (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/8)) (.leaf ((e+n)/4)))) (.branch 6 (.branch 5 (.leaf ((r-e)/2)) (.leaf ((e-u)/4))) (.branch 7 (.leaf a) (.branch 8 (.leaf b) (.leaf e))))) (.branch 14 (.branch 11 (.branch 10 (.leaf g) (.leaf i)) (.branch 12 (.leaf k) (.branch 13 (.leaf n) (.leaf r)))) (.branch 16 (.branch 15 (.leaf tw) (.leaf u)) (.branch 17 (.leaf v) (.branch 18 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩,⟨⟨⟨⟨f29,⟨f30,f31⟩⟩,⟨⟨f32,f33⟩,⟨f34,f35⟩⟩⟩,⟨⟨⟨f36,f37⟩,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩,⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f18:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f19:0<=(-2)*(a/2)+a:=by clear * -;omega
  have f20:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f21:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f22:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f23:0<=(-16)*(g/16)+g:=by clear * -;omega
  have f24:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f25:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f26:0<=(-z):=by clear * - zz;omega
  have f27:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f28:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f29:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f30:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f31:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f32:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f33:0<=2+tw:=by clear * - tl;omega
  have f34:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have f35:0<=(-1)+(-4)*(a/2)+(-4)*D+(2)*b+(7)*e+(4)*g+(-17)*i+(-7)*k+(-4)*r+(-4)*tw+(14)*v+(2)*w+(-2)*z:=by clear * - bad ge;omega
  have f36:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f37:(0<=(-u)\/0<=(-1)+u):=by clear * -;omega
  have f38:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f39:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have f40:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f41:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f42:(0<=10+(-r)\/0<=(-11)+r):=by clear * -;omega
  have f43:(0<=8+(-w)\/0<=(-9)+w):=by clear * -;omega
  have f44:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have f45:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have f46:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f47:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f48:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f49:(0<=16+(-g)\/0<=(-17)+g):=by clear * -;omega
  have f50:(0<=2+(-(u/2))\/0<=(-3)+(u/2)):=by clear * -;omega
  have f51:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f52:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f53:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f54:(0<=6+(-k)\/0<=(-7)+k):=by clear * -;omega
  have f55:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f56:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  have f57:(0<=18+(-w)\/0<=(-19)+w):=by clear * -;omega
  have f58:(0<=3+(-(u/2))\/0<=(-4)+(u/2)):=by clear * -;omega
  have f59:(0<=5+(-((r-e)/2))\/0<=(-6)+((r-e)/2)):=by clear * -;omega
  have f60:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f61:(0<=11+(-k)\/0<=(-12)+k):=by clear * -;omega
  have f62:(0<=(-3)+(-((e-u)/4))\/0<=2+((e-u)/4)):=by clear * -;omega
  have f63:(0<=(-1)+(-((r-e)/2))+g+(-i)+(-k)+(2)*v\/0<=((r-e)/2)+(-g)+i+k+(-2)*v):=by clear * -;omega
  have f64:(0<=(-3)+(8)*(g/16)+g+(-r)+(-u)+v\/0<=2+(-8)*(g/16)+(-g)+r+u+(-v)):=by clear * -;omega
  have f65:(0<=2+(-(g/8))\/0<=(-3)+(g/8)):=by clear * -;omega
  exact oi (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/8)) (.branch 4 (.leaf (g/16)) (.leaf ((r-e)/2))))) (.branch 7 (.branch 6 (.leaf ((e-u)/4)) (.leaf (u/4))) (.branch 8 (.leaf (u/2)) (.branch 9 (.leaf a) (.leaf b))))) (.branch 15 (.branch 12 (.branch 11 (.leaf e) (.leaf g)) (.branch 13 (.leaf i) (.branch 14 (.leaf k) (.leaf r)))) (.branch 17 (.branch 16 (.leaf tw) (.leaf u)) (.branch 18 (.leaf v) (.branch 19 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f33,f34⟩,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩,⟨⟨⟨f41,f42⟩,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩⟩,⟨⟨⟨⟨f49,f50⟩,⟨f51,f52⟩⟩,⟨⟨f53,f54⟩,⟨f55,f56⟩⟩⟩,⟨⟨⟨f57,f58⟩,⟨f59,f60⟩⟩,⟨⟨f61,f62⟩,⟨f63,⟨f64,f65⟩⟩⟩⟩⟩⟩⟩
private def ka:Lean.RArray Formula:=(a8 26 (a8 13 (a8 6 (a8 3 (a8 1 cF (a8 2 cW (ab (a9 (a7 aT al))))) (a8 4 bL (a8 5 (ab (a9 (a7 jk aA))) c9))) (a8 9 (a8 7 eV (a8 8 (ab (a9 (a7 (a7 e9 aH) aC))) (ab (a9 (a7 (a7 dH b7) aX))))) (a8 11 (a8 10 dZ (ab (a9 (a7 al aB)))) (a8 12 (ab (a9 (a7 (a7 (a7 (a7 aT lk) eC) (ai (-4) 15)) ap))) cZ)))) (a8 19 (a8 16 (a8 14 (ab (a9 (a7 (ai (-8) 5) aK))) (a8 15 (ab (a9 (a7 (ai (8) 5) aY))) (ab (a9 (a7 (a7 (a7 (a7 aQ aC) cw) ap) aY))))) (a8 17 (ab (a9 (a7 (a7 (a7 (a7 aB aX) eL) aq) aK))) (a8 18 (ab (a9 (a7 aP bQ))) (ab (a9 (a7 (a7 bQ dU) av)))))) (a8 22 (a8 20 (ab (a9 (a7 (a7 aP dp) aw))) (a8 21 (ab (a9 (a7 (ai (-4) 3) av))) (ab (a9 (a7 (a7 ba (ai (4) 3)) aw))))) (a8 24 (a8 23 (ab (aj (a9 (a7 (a7 jl aB) bZ)) (a9 (a7 (a7 eC aX) bZ)))) (ab (aj (a9 (a7 (a7 dB aC) cy)) (a9 (a7 (a7 (a7 (a7 aH aJ) al) aC) ap))))) (a8 25 cv (ab o8)))))) (a8 39 (a8 32 (a8 29 (a8 27 (ab (a9 (a7 (a7 al aC) ap))) (a8 28 (ab (aj bO (a9 (a7 aD aC)))) (ab (aj bO cO)))) (a8 30 (ab (a9 (a7 (a7 (ai (-4) 2) b7) aw))) (a8 31 (ab (a9 (a7 (a7 (a7 aP (ai (4) 2)) aH) av))) (ab (a9 (a7 aF aS)))))) (a8 35 (a8 33 (ab (aj (a9 (a7 (a7 ak (ai (-4) 3)) av)) sj)) (a8 34 (ab (aj (a9 (a7 (a7 aF (ai (4) 3)) aw)) (a9 (a7 aP aS)))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-12) 0)) (ai (21) 7)) (ai (18) 8)) (ai (12) 9)) (ai (-16) 10)) (ai (-45) 11)) (ai (-16) 12)) (ai (-14) 13)) (ai (36) 15)) (ai (5) 16)))))) (a8 37 (a8 36 eA e6) (a8 38 (ab (aj (a9 (a7 (a7 bH bu) aH)) (a9 (a7 (a7 fM bE) b7)))) (ab (aj (a9 (a7 aP ap)) (a9 (a7 aD aq)))))))) (a8 46 (a8 42 (a8 40 (ab (aj (a9 eR) (a9 (a7 aD aC)))) (a8 41 (ab (aj (a9 (a7 (a7 hU bj) aJ)) (a9 (a7 (a7 bu aR) aM)))) i3)) (a8 44 (a8 43 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 lv aT) aH) aM) aS) aq)) (a9 (a7 (a7 (a7 (a7 (a7 mi aZ) b7) aJ) bo) ap)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 lv aT) aS) al) aB) aA)) (a9 (a7 (a7 (a7 (a7 (a7 mi aZ) bo) aL) aQ) aG))))) (a8 45 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 lv aT) fk) aS) dB) eD) cy)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 mi aZ) dC) bo) dI) eF) bZ)))) bB))) (a8 49 (a8 47 (ab (aj (a9 (a7 (a7 ak aQ) eF)) (a9 (a7 aB eD)))) (a8 48 (ab (aj dV (a9 hW))) (ab (aj (a9 (a7 a_ eB)) (a9 (a7 eh dj)))))) (a8 51 (a8 50 (ab (aj (a9 (a7 bV aX)) (a9 (a7 bK aC)))) (ab (aj (a9 (a7 (a7 (a7 aD bM) bE) b7)) (a9 (a7 (a7 (a7 aP bH) bu) aH))))) (a8 52 (ab (aj cO (a9 iR))) (ab (aj (a9 bW) eW))))))))
private theorem oj (c:Int.Internal.Linear.Context) (h:present c ka):False:=
 sumFalse c ka
  (WD 35 (WS 13 4 0x823204902080c) (WD 36 (WD 32 (WD 33 (WD 37 (WS 14 4 0x812884020e980a) (WS 14 4 0x8128842612083c)) (WD 22 (WD 37 (WS 14 4 0x812884020e980a) (WD 38 (WD 27 (WD 39 (WD 40 (WS 21 16 0x8802806c1382a0580804204824002111d80644402a030130180904403c2201a0a80c02a0581201021006) (WS 19 17 0x400502406d001284021348481208c02110801e0a83474060180983012080201003812038540201800)) (WS 18 13 0x2304e400d8302ca010ad0480a111803278099e0240c0612816880117000)) (WD 40 (WS 18 16 0x8014030360c0b08042241200844800c8802a18098602410078401a0c0604816180103000) (WS 19 16 0x800a03c0d854264004a10084e412004221003c7406018098301208020100384802054021e000))) (WS 16 12 0x884c80429048084470346032602660244016300810066804))) (WD 40 (WS 19 15 0x1e01404016080421209002113f0191e02a0c04c18090780f0f01a0702c10020380209000) (WD 28 (WS 19 16 0x2407100140402110040090902411804220a83474060180983012080201003812038540201800) (WD 27 (WS 19 15 0x480d8541c4005010084401004824008447406018098301208020100383c04854020c000) (WS 19 15 0x3c0d8541c4005010084401004824008447406018098301208020100384802054021e000)))))) (WD 27 (WD 22 (WD 41 (WD 42 (WS 15 8 0xc0a841490200844806920598075000) (WD 43 (WS 18 12 0x90159805476148982c10101c048401181044440c89818380389004) (WD 44 (WS 17 12 0xec2c14158d0a9d02c302032123008c1844cc1974062a01cd804) (WD 45 (WD 46 (WS 17 12 0xe82e20160206d00401024581181088a03070114a058e01d1008) (WD 47 (WD 48 (WS 14 12 0x818085e216885620d8840211883440908202070804) (WS 16 15 0x8060185e285c1058305640402048203040264022201e201a281420104004)) (WS 16 12 0x985e805c20368040484890460844283460326022480ea804))) (WS 19 12 0x580b41c160982b0103664080181222023018440806456058a80724004))))) (WS 17 12 0x4029480d9008048484823021105068603230111203950089800)) (WD 43 (WS 16 12 0x605680362040384850460844183460321016580e38048800) (WD 48 (WS 19 15 0x110180802b1803650080081221023018441a068480c9101211020220382e058c80724004) (WS 20 15 0xc80600f0561c82c030361f04019848010440c0327f0261b0243201e3201a0c0160781018004)))) (WS 16 12 0x70368040904808446032602660242816301480088004c000))) (WD 23 (WD 27 (WD 33 (WD 40 (WD 22 (WD 49 (WD 47 (WD 50 (WS 14 4 0x819084220f180c) (WS 16 12 0x8064085e1062082c80506048203a7032101e101a08180814)) (WD 50 (WS 14 4 0x819084220f180c) (WS 21 17 0x1180640482f0600b2300a0a5048014220a00f88c075060320f0130780904603c2301a0c00c0660581800c1b004))) (WS 18 12 0x8c188302c400d82844a00f980327808830184a05ad00c880117000)) (WS 19 14 0x4016780503c084100d804220803efc06418088780f0f01a0702c24030380205000)) (WD 48 (WD 32 (WD 43 (WD 45 (WD 51 (WS 16 11 0x2866205a8056a036604608446032700e200c2804c000) (WS 16 15 0x7866405a60568060c036602e0844203e603240242020201c300e600c4804)) (WS 20 15 0xc05a2004080050240360a82e0184827046010441003e74030100201001c1380e1500403000)) (WD 47 (WS 15 16 0x20bc4158820206080a040d84170848408c40fa0181024204040704071004) (WD 38 (WS 18 16 0x2a130c05e28100c060a0141203618121e04602110803e880c0602420080801c3c038a804) (WS 18 14 0x4e130a0403018280503c0b80844200fa203018090802020070900c48020a804)))) (WS 19 16 0x20080601828028240361505c0612138230104488060500a0601210020200384e038a80203000)) (WS 14 5 0x1060814203020a0826))) (WD 42 (WS 16 11 0xc05440424036482e3848704610448016980e1004b000) (WD 32 (WD 40 (WD 22 (WD 50 (WS 14 4 0x819083c20a980c) (WS 18 16 0xe0190482ce01408042841200844380eb503218088701e1c0684818120581814180101800)) (WS 19 14 0x40167805010084100d804227e0323c05418088780f0f01a0702c24030380205000)) (WS 20 15 0x800502004010042240360a82e018482704601044740300c022100201001c1380e1500403000)) (WD 48 (WS 19 15 0x1001812020140544806c020ba782301044400648009080101001c3b01c22031600203002) (WD 22 (WD 44 (WS 17 16 0x302c1e0b200c0204004220c0c9004c401e200d1e060302c181418071803060081800) (WS 20 15 0x30058ec060580400284442030760264e0223b01e3b01a31816180104500c0c0063300409000)) (WS 18 14 0x200b3c0602010040360211060327809860223c078f01a0e058900c1c0105000)))))) (WD 43 (WD 41 (WD 22 (WD 32 (WD 40 (WD 33 (WS 19 16 0x2008500140241604852180ac04110201f430321003c20068240c060160c01c3003018020c000) (WS 16 13 0x4042082c8852c05680361044b03208186016600ec00c3004c000)) (WS 17 15 0x60140c080c052302b1c0d81088203e90180c08060385816180718031400c1002)) (WS 16 13 0x4040082c8852c05680361044b03208186016600ec00c3004c000)) (WS 16 12 0x182cc052605658360844203e60325816300e600ca0061002)) (WD 47 (WD 32 (WD 50 (WS 14 4 0x819083c20a980c) (WD 40 (WS 17 16 0xa0285019090a460560c1b241201088203e281d680c8503c281a18073002090098000) (WD 28 (WS 18 15 0x18038801408040301587836120b81044100f9403010080401c18038c00c24010f000) (WD 52 (WS 13 4 0x83420d902080c) (WS 19 15 0x781a0541c40050200801812004220803e740601808840100801c1e01c4802054021e000))))) (WD 48 (WS 16 14 0xc06080408836182e0844603260243020301c2816900c80088004c000) (WD 46 (WD 22 (WS 14 8 0x20b285c817903020610164021002) (WS 14 7 0x82cc17105e20d90168021002)) (WS 16 15 0x785ca0605040305630360844603280263024281e281a180e780c7804c000)))) (WS 18 12 0xac17840523015858360a0b81044100f8c03218038c00c600209004))) (WD 52 (WS 13 4 0x83420d902080c) (WD 48 (WS 18 15 0x2c060b41a100560e0b8584802111803e180c960242c080b01c1a058e80e200214004) (WD 32 (WD 40 (WD 22 (WD 50 (WS 14 4 0x819083c20a980c) (WS 18 17 0x38064120b38050841200844200f8e03ad40c8602618090701e1c0684818120581814180101800)) (WD 33 (WS 20 16 0x360420f82cd805009056008441103ede0320f0260f0241b01e1b01a06816048100d80c010080d004) (WS 19 15 0x44108581648060120d0241580422060326604c3c090900f1201a0d02c2403008040d004))) (WS 14 5 0x2050210106080c0826)) (WD 22 (WS 20 14 0xc02c600408a06828056038441203252026520240c01829816010143100e0e00c48004) (WS 17 12 0x10164410360d090560422180c9e04cf024340b240382010d004))))))) (WD 50 (WS 14 4 0x819083c20a980c) (WD 22 (WD 32 (WD 40 (WS 18 16 0xe0140482ce0192104802110803e380eb503218088701e1c0684818120581814180101800) (WD 28 (WS 19 15 0x480e20028100401505c181204823008441007cbe0c03011080201003812038540201800) (WD 27 (WS 19 15 0x480da0028100401505c181204823008441007cbe0c03011080201003812038540201800) (WD 52 (WS 13 4 0x83420d902080c) (WS 19 15 0x781a0541c40050200801812004220803e740601808840100801c1e01c4802054021e000))))) (WD 27 (WD 42 (WS 17 12 0x882a180d8e080c82e582406111b0641022600b2203850090800) (WD 52 (WD 48 (WS 18 15 0x2006028151203648100082e9c1180844420c9002420080801c3a038400c520101800) (WS 15 13 0x406040d020b08182026203c406840c0814202040304040806)) (WS 19 13 0x460682006ca01001816028443006478088180c128164601c28031100217000))) (WD 52 (WS 13 4 0x83420d902080c) (WS 19 13 0x46068500800c0b01422180323c0440c060940b2300e1401840021100227000)))) (WD 49 (WD 40 (WS 16 9 0x80500862082c80646048203a8032101e101a) (WD 28 (WD 32 (WS 19 15 0x40100901c400501505c181204823008441007cbe0c03011080201003812038540201800) (WS 19 15 0x20100901c400501505c181204823008445f060400a03011080201003812038540201800)) (WD 48 (WD 52 (WD 27 (WD 32 (WS 18 16 0x2810120363018280502a0b86048241180844200f9783018090802020070480e2a0101800) (WS 21 16 0x400204800d9800c1080500bc162a00b89109061046040221080a0c0048510202880e0c20395000818000)) (WS 13 4 0x41b41a102080c)) (WS 18 16 0x781a0c0602a0e28050181200844200fa2030280a0602420080801c3c03920082a011e000)) (WS 14 5 0x1060814203020a0826)))) (WS 16 12 0x7862082c0844803e6032602660243816900c400870049000)))))))
  h (by decide +kernel)
private def kb:Lean.RArray Formula:=(a8 19 (a8 9 (a8 4 (a8 2 (a8 1 cU (ab (a9 (a7 bx aS)))) (a8 3 e5 (ab (a9 (a7 gm aw))))) (a8 6 (a8 5 (ab fN) (ab (a9 (a7 (a7 cx aT) aB)))) (a8 7 (ab (a9 (a7 (a7 dk aZ) aQ))) (a8 8 (ab (a9 (a7 aS al))) (ab (a9 (a7 (a7 (a7 (a7 bx o2) dB) jT) aA))))))) (a8 14 (a8 11 (a8 10 eU (ab (a9 (a7 hQ b7)))) (a8 12 (ab (a9 (a7 ee aH))) (a8 13 (ab (a9 (a7 (a7 (a7 (a7 aL aB) cH) aA) ap))) (ab (a9 (a7 (a7 (a7 (a7 al aQ) eK) aG) aq)))))) (a8 16 (a8 15 (ab (a9 (a7 (a7 bQ eB) aC))) (ab (a9 (a7 (a7 aP dj) aX)))) (a8 17 (ab (a9 (a7 fi aC))) (a8 18 (ab (a9 (a7 lw aX))) (ab (a9 (a7 be b7)))))))) (a8 28 (a8 23 (a8 21 (a8 20 (ab cO) (ab (a9 (a7 aZ aw)))) (a8 22 (ab (a9 (a7 aH aB))) (ab (aj (a9 (a7 (a7 eN aB) aG)) (a9 (a7 (a7 eN aS) aB)))))) (a8 25 (a8 24 (ab (a9 (a7 (a7 (ai (-4) 3) aZ) aX))) (ab (a9 (a7 (a7 (a7 aP (ai (4) 3)) aT) aC)))) (a8 26 (ab (a9 (a7 aF aJ))) (a8 27 (ab (aj (a9 (a7 bl aH)) (aj (a9 (a7 bP b7)) (aj lm (aj (a9 (a7 o0 aX)) (aj (a9 (a7 (a7 aD fi) aC)) o3)))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-12) 0)) (ai (21) 6)) (ai (16) 7)) (ai (12) 8)) (ai (-16) 9)) (ai (-45) 10)) (ai (-16) 11)) (ai (-14) 12)) (ai (36) 14)) (ai (5) 15)))))))) (a8 33 (a8 30 (a8 29 (ab (aj (a9 (a7 aF aL)) (a9 (a7 aU al)))) (ab (aj (a9 iI) (a9 iN)))) (a8 31 (ab (aj (a9 fv) (a9 iU))) (a8 32 gr ew))) (a8 35 (a8 34 gx g6) (a8 36 ep (a8 37 (ab (aj (a9 (a7 bV aX)) (a9 (a7 bK aC)))) (ab (aj (a9 go) (a9 iV)))))))))
private theorem ol (c:Int.Internal.Linear.Context) (h:present c kb):False:=
 sumFalse c kb
  (WD 22 (WD 28 (WS 17 12 0x581c1c0b0106c8032401218078c038981040041c01b60081002) (WD 29 (WS 13 5 0x103a4152091018808) (WD 30 (WD 31 (WD 32 (WS 16 14 0xa0401838482c083680323024b01e601c281828124810800860023000) (WD 26 (WS 12 2 0x834824) (WD 26 (WS 15 3 0x20d201e0816) (WD 26 (WS 18 14 0xd00d3c040600b02836a00c9202478070b0182c0499810a0020c0046c0089000) (WD 26 (WS 20 15 0x340343c040d003e1802c0283628032120241e01c0b0180b01219810280080c0041b00209000) (WD 26 (WD 33 (WS 18 14 0xd010bc040600b02836a00c9202478070b0182c0499810a0020c0046c0089000) (WD 34 (WS 18 18 0x40110803ec00f1003a020d88032100c0402804098202218078601c0406860160e040800a1c0085000) (WD 35 (WS 14 3 0x20462108822) (WS 14 5 0x2046811083420b8808)))) (WS 17 14 0x10069803c581d060b0106c601e300e0c0588020580a140408018d0046000))))))) (WD 36 (WD 37 (WS 14 4 0x412a03e208081e) (WS 18 15 0xc04a10123003c400e80836200c8102618070101a1805838102002840061c0089000)) (WS 18 15 0x2048c00f1003a020d8803204098601e18070101a1805838102002840061c0089000))) (WS 17 13 0x1403c0c16020d90064582a300f1807050284010400408018d0046000)))) (WS 16 12 0x702c083680328024601e601c2810300e8008800680025000))
  h (by decide +kernel)
private def kc:Lean.RArray Formula:=(a8 22 (a8 11 (a8 5 (a8 2 (a8 1 cv hV) (a8 3 (ab (a9 (a7 aR aJ))) (a8 4 e5 (ab (a9 (a7 ji aw)))))) (a8 8 (a8 6 (ab gp) (a8 7 (ab (a9 (a7 (a7 cx bx) aB))) (ab (a9 (a7 (a7 dk bA) aQ))))) (a8 9 dM (a8 10 (ab (a9 (a7 (a7 (a7 (a7 aR (ai (3) 9)) gT) jT) aA))) (ab hR))))) (a8 16 (a8 13 (a8 12 eU (ab (a9 (a7 hQ aZ)))) (a8 14 (ab (a9 (a7 ee aT))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 bo aB) cH) aA) ap))) (ab (a9 (a7 (a7 (a7 (a7 aS aQ) eK) aG) aq)))))) (a8 19 (a8 17 (ab (a9 (a7 (a7 bQ eJ) aC))) (a8 18 (ab (a9 (a7 (a7 aP e8) aX))) (ab eW))) (a8 20 (ab cO) (a8 21 (ab (a9 (a7 bA aw))) dZ))))) (a8 33 (a8 27 (a8 24 (a8 23 (ab lm) (ab (aj (a9 (a7 (a7 (a7 (a7 bf e7) dB) aB) aG)) (a9 (a7 (a7 (a7 e7 aJ) (ai (4) 11)) aB))))) (a8 25 (ab (aj (a9 aw) (a9 (a7 aD aB)))) (a8 26 (ab (a9 (a7 (a7 (a7 uk aT) aJ) aB))) (ab (a9 (a7 (a7 aF b7) aL)))))) (a8 30 (a8 28 (ab (aj (a9 ly) (a9 (a7 aU b7)))) (a8 29 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-12) 0)) (ai (21) 5)) (ai (16) 6)) (ai (12) 7)) (ai (-16) 8)) (ai (-45) 9)) (ai (-16) 10)) (ai (-14) 12)) (ai (36) 14)) (ai (5) 15)))) (ab (aj (a9 aR) i1)))) (a8 31 g6 (a8 32 e6 (ab (aj (a9 hS) (a9 (a7 aD bQ)))))))) (a8 39 (a8 36 (a8 34 i4 (a8 35 dQ (ab (aj (a9 (a7 hO aT)) (a9 (a7 bP aZ)))))) (a8 37 dP (a8 38 (ab (aj (a9 (a7 aF gS)) (a9 (a7 aU bQ)))) (ab (aj (a9 iy) eo))))) (a8 42 (a8 40 (ab (aj (a9 fM) (a9 bH))) (a8 41 (ab (aj (a9 fv) (a9 iU))) fW)) (a8 43 (ab (aj (a9 (a7 bl aL)) (a9 m9))) (a8 44 (ab (aj (a9 iK) (a9 iQ))) (ab (aj (a9 bM) dN))))))))
private theorem on (c:Int.Internal.Linear.Context) (h:present c kc):False:=
 sumFalse c kc
  (WD 23 (WD 30 (WS 13 3 0x40f1054822) (WS 19 17 0x1403c1805c060e0c01a04032280594009050100501c1403014058600a0e8123001410018880203000)) (WD 31 (WS 18 15 0xc03e140b80838500d03032080a810280409b80240407870180e048900a0c0207004) (WD 27 (WD 32 (WS 17 14 0x14080803e041c200c840541028081340090203c20181c092402860107004) (WD 29 (WD 33 (WD 34 (WS 16 8 0x104408422036082e80241018080e080a) (WD 35 (WS 17 13 0x604680221c0e8c080803e041c080a8204c101e1c092003080110000) (WS 18 14 0x28118303a181020036200f8802e020e0202a100a01026040783812300284004))) (WS 18 15 0x80421c0e94036200f8502e020e03032080a81026e0090101e1c0603812200284008)) (WD 36 (WS 16 12 0x1848083a2036082e102a08268024081e1018081220084006) (WS 18 13 0xa848660e86036200f8182e020e03032140b0281c0a058800a480224004)))) (WD 24 (WD 37 (WS 17 14 0x140941030401b020e10064202a081340090203c20181c092002860107004) (WD 38 (WD 39 (WS 13 4 0x827204101c80a) (WD 36 (WD 33 (WD 35 (WS 17 14 0x608c4042482440139006c08381819200a8804c401e340920031000c4004) (WD 40 (WS 15 3 0x10140423081a) (WS 17 16 0x402828109e091004e1017020e100683032601518098c03c1018440920032000c2004))) (WD 40 (WS 17 15 0x60140a085004e2426280c1006c08381819200a8804c401e180d0804900188804) (WD 41 (WS 16 15 0x50528050604e4030202e083880343032202a1026101e10183812300c7004) (WD 42 (WS 16 11 0x205480500848084c082e102a0826081e101808080806) (WD 43 (WS 17 16 0xc02b2015080a49042c0272a13240600838401a0c0ca00548026400f0c0698018a804) (WS 16 15 0x8056604e4030202e083880343032202a1026101e10183812300c500a7004)))))) (WD 40 (WS 17 15 0x601415090304e9018200d81070303228160a070603428160c061a02950089000) (WS 17 15 0x201414090084c9018080b8107080341819100b040381018100b2002950087000)))) (WD 40 (WS 18 14 0xc0140c04c181288036020e0e02c1c070601a1c05878122002830083c0183004) (WD 36 (WD 42 (WS 20 15 0x2805415048a80500c02e0083808034030321002a080260801e150180a8120800a1800830006) (WD 43 (WS 17 15 0x6015900a8784c041c200d06064802c200e0c068802c601240050c021200c4804) (WS 16 15 0x8056484c202e083880343032402c201c101820165012800a300850065804))) (WS 16 15 0x30488050304c4030202e083880343032402c201c101820163812800a7004))))) (WD 44 (WS 13 4 0x82c20c101c80a) (WD 40 (WS 17 15 0x6014140b08036041c0c0c840541026080f0c0687024500c180510020e0086000) (WD 42 (WS 18 15 0xc054e0140502e020e080340c0c8202a04098101e1c0603812200284008200101002) (WD 43 (WS 17 16 0xc02b2015140b00838401a0c0c840541026080f0c0687024500c180510021a0086002) (WS 16 16 0x80566058202e083880343032202a1026101e10183812300c500a4008b0044002)))))))))
  h (by decide +kernel)
private def kf:Lean.RArray Formula:=(a8 41 (a8 20 (a8 10 (a8 5 (a8 2 (a8 1 dM c9) (a8 3 (ab (a9 (a7 aH aB))) (a8 4 eU (ab (a9 (a7 iz ap)))))) (a8 7 (a8 6 (ab (a9 ji)) (ab (a9 (a7 (a7 eJ aM) av)))) (a8 8 (ab (a9 (a7 (a7 e8 aJ) aw))) (a8 9 (ab (a9 (a7 (a7 (a7 (a7 aH ip) cH) gV) aY))) cW)))) (a8 15 (a8 12 (a8 11 di (ab (a9 (a7 hQ aS)))) (a8 13 (ab (a9 (a7 ee bo))) (a8 14 (ab (a9 (a7 (a7 (a7 (a7 aX av) eF) aY) aI))) (ab (a9 (a7 (a7 (a7 (a7 aC aw) eD) aK) aN)))))) (a8 17 (a8 16 (ab (a9 (a7 (a7 bQ eH) aG))) (ab (a9 (a7 iL aA)))) (a8 18 (ab (a9 (a7 cP aG))) (a8 19 (ab (a9 (a7 iJ aA))) (ab (a9 (a7 (ai (-16) 2) aS)))))))) (a8 30 (a8 25 (a8 22 (a8 21 fb (ab (a9 (a7 be aS)))) (a8 23 (ab eW) (a8 24 (ab dW) (ab (a9 (a7 aJ ap)))))) (a8 27 (a8 26 (ab (a9 (a7 (a7 (a7 aT eM) av) aK))) (ab (a9 (a7 (a7 (a7 aB cw) gV) aY)))) (a8 28 (ab (a9 (a7 (a7 (a7 (a7 (a7 aF dC) io) (ai (5) 12)) (ai (4) 14)) (ai (-5) 17)))) (a8 29 (ab (aj cO (a9 iS))) (ab (a9 (a7 (a7 fi aJ) aA))))))) (a8 35 (a8 32 (a8 31 (ab (a9 (a7 (a7 (a7 aP o0) aM) aG))) (ab (a9 (a7 aF al)))) (a8 33 (ab (aj (a9 (a7 (a7 ak cP) aG)) (a9 (a7 aP al)))) (a8 34 (ab (aj (a9 (a7 bl bo)) (aj (a9 (a7 bP aS)) (aj bO (aj (a9 (a7 hP aA)) (aj (a9 (a7 (a7 aD cP) aG)) o6)))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-12) 0)) (ai (21) 8)) (ai (16) 9)) (ai (12) 10)) (ai (-16) 11)) (ai (-45) 12)) (ai (-16) 13)) (ai (-14) 14)) (ai (36) 16)) (ai (5) 17))))))) (a8 38 (a8 36 (ab (aj (a9 aR) i1)) (a8 37 (ab (aj (a9 (a7 ak bx)) o7)) ew)) (a8 39 (ab (aj (a9 (a7 bl aw)) (a9 (a7 be av)))) (a8 40 i3 (ab (aj (a9 jm) (a9 jp))))))))) (a8 61 (a8 51 (a8 46 (a8 43 (a8 42 ep (ab (aj (a9 fv) (a9 iU)))) (a8 44 (ab (aj (a9 (a7 bI aw)) (a9 (a7 bC av)))) (a8 45 (ab (aj (a9 (a7 (a7 (a7 aU bE) aM) av)) (a9 (a7 (a7 (a7 aF bu) aJ) aw)))) e6))) (a8 48 (a8 47 (ab (aj (a9 (a7 aD bf)) (a9 (a7 aP a_)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 bm (ai (3) 5)) aQ) aX) aG) (ai (3) 16))) (a9 (a7 (a7 (a7 (a7 (a7 ba jW) aB) aC) aA) (ai (-3) 16)))))) (a8 49 (ab (aj gp (a9 jr))) (a8 50 (ab (aj (a9 bM) dN)) (ab (aj (a9 (a7 (ao 29) aY)) (a9 (a7 (aW (ao 30)) aK)))))))) (a8 56 (a8 53 (a8 52 (ab (aj (a9 (a7 bI bE)) (a9 (a7 bC bu)))) (ab (aj (a9 (a7 aU bf)) (a9 (a7 aF a_))))) (a8 54 i4 (a8 55 (ab (aj (a9 (a7 jS bo)) (a9 (a7 (aW (ao 17)) aS)))) (ab (aj (a9 (a7 gl aX)) (a9 (a7 (aW (ao 13)) aC))))))) (a8 58 (a8 57 (ab (aj (a9 iK) (a9 iQ))) (ab (aj (a9 (a7 cQ aX)) (a9 (a7 dL aC))))) (a8 59 (ab (aj (a9 (a7 hO aA)) (a9 (a7 bP aG)))) (a8 60 (ab (aj cO (a9 iR))) (ab (aj (a9 (a7 (a7 (a7 bC aS) aG) aY)) (a9 (a7 (a7 (a7 bI bo) aA) aK))))))))) (a8 71 (a8 66 (a8 63 (a8 62 (ab (aj (a9 (a7 bm bf)) (a9 (a7 ba a_)))) (ab (aj (a9 (a7 jS aX)) (a9 (a7 (aW (ao 17)) aC))))) (a8 64 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bm bQ) dH) aH) dC) al) aB) bZ)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ba gS) e9) b7) fk) aL) aQ) cy)))) (a8 65 (ab (aj (a9 (a7 bm bj)) (a9 (a7 ba aR)))) (ab (aj (a9 (a7 hO bE)) (a9 (a7 bP bu))))))) (a8 68 (a8 67 (ab (aj (a9 (a7 ba bW)) (a9 (a7 bm bD)))) dQ) (a8 69 (ab (aj (a9 (a7 (ao 21) aA)) (a9 (a7 (aW (ao 22)) aG)))) (a8 70 bB (ab (aj (a9 (a7 cQ bE)) (a9 (a7 dL bu)))))))) (a8 76 (a8 73 (a8 72 (ab (aj (a9 (a7 bV bW)) (a9 (a7 bK bD)))) (ab (aj (a9 (a7 (ao 26) aA)) (a9 (a7 (aW (ao 27)) aG))))) (a8 74 (ab (aj (a9 (a7 (ao 40) bo)) (a9 (a7 (aW (ao 41)) aS)))) (a8 75 (ab (aj (a9 (a7 (ao 13) bE)) (a9 (a7 (aW (ao 14)) bu)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bl uk) bu) (ai (-3) 8)) aM) bo) dB) (ai (6) 12)) cH) av) gV) aY)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 be iu) bE) (ai (3) 8)) aJ) aS) dI) (ai (-6) 12)) eK) aw) (ai (4) 16)) aK))))))) (a8 79 (a8 77 (ab (aj (a9 (a7 (ao 27) aA)) (a9 (a7 (aW (ao 28)) aG)))) (a8 78 (ab (aj (a9 (a7 dJ aX)) (a9 (a7 dY aC)))) (ab (aj (a9 (a7 eh aR)) (a9 (a7 a_ bj)))))) (a8 80 (ab (aj (a9 (a7 bl bE)) (a9 (a7 be bu)))) (a8 81 (ab (aj (a9 (a7 (a7 (a7 (a7 (ai (-6) 1) aJ) aQ) aw) aK)) (a9 (a7 (a7 (a7 (a7 (a7 ak (ai (6) 1)) aM) aB) av) aY)))) (ab (aj (a9 go) (a9 iV))))))))))
private theorem oo (c:Int.Internal.Linear.Context) (h:present c kf):False:=
 sumFalse c kf
  (WD 35 (WD 36 (WS 18 15 0x2c0480a112803e600c9202ad0081e01e2c068b014600499810a0028c0066c0109000) (WD 37 (WS 20 16 0xd004a3c048028442803e180321202a340241e01e0b01a0b01418012198102800a0c0061b00409000) (WD 38 (WD 40 (WD 41 (WS 17 15 0x28148a0a12046141e060c860544824080d0405030240810140706020700c0802) (WS 16 13 0x8052284c203a1832302a101a101418120810200a180838060802)) (WS 13 5 0x105042620c1018806)) (WD 40 (WS 13 4 0x828213101c80a) (WD 41 (WD 42 (WS 18 18 0xc0151005240140804602110803e100f04030040b8202418080601e0407060180e040800c1c0105000) (WS 20 18 0x90054a0052f8046028442803e2803c180323e0241e0201e01e0b01a120160b01418012198100c0061b00409000)) (WD 33 (WS 12 2 0x84282a) (WD 32 (WD 42 (WD 33 (WS 15 3 0x210a02a0818) (WD 33 (WS 14 3 0x842210204a) (WD 33 (WS 12 2 0x842840) (WD 33 (WS 14 5 0x842814a04a20e880a) (WS 16 16 0x8042805260500844203a30326020601e101a101430124810300c700a60043000))))) (WS 20 17 0x9005458052028442803e1603a180321e0201e01e0b01a120160b01418012198103e00a0c0061b00409000)) (WS 16 16 0x8040805260500844203a30326020601e101a101430124810300c700a60043000)))))))) (WD 41 (WD 43 (WD 44 (WS 13 5 0x105842b20c101c806) (WD 32 (WD 33 (WS 12 2 0x84282a) (WD 33 (WS 14 7 0x1042615883420c88122022806) (WD 33 (WS 14 3 0x8422102046) (WD 33 (WS 12 2 0x842840) (WD 33 (WD 46 (WS 19 17 0x4005c200b01c15804220803e20078360d018190802e0c04018078400e0301210018060212c030a804) (WS 14 5 0x205c210a04620e880a)) (WD 45 (WS 18 13 0x685a20109a05602110a834300c9202a18080601e3004840102002a8006) (WD 46 (WS 18 17 0x2805c2010840581c1580844280f090340c0c8502e18080601e14070301206040200c600189004) (WS 16 13 0x805c085a2856203a1832302a101a101418120810200a18083806)))))))) (WD 46 (WS 19 16 0x800b820100782b0084420078360d01819080301005c18080300f0801c06024060216c030a804) (WD 33 (WS 12 2 0x84282a) (WD 33 (WS 14 7 0x1042615883420c88122022806) (WD 33 (WS 14 3 0x8428118822) (WD 47 (WS 16 9 0x805e60566834702e6022701c081040060802) (WD 33 (WS 16 13 0x1842205e205c4056083a2032402a201a20142012080a20088006) (WD 33 (WS 14 5 0x842817204620e880a) (WS 19 16 0x10085a0170d82b0084434074540c92015060200c03c34068680a150121502088028480421006)))))))))) (WD 48 (WS 14 4 0x41820462088820) (WD 32 (WD 33 (WS 12 2 0x84282a) (WD 44 (WD 33 (WD 42 (WS 15 3 0x101504210818) (WD 46 (WD 47 (WD 49 (WS 13 3 0x41890a8828) (WD 50 (WD 51 (WD 52 (WD 53 (WS 19 17 0x706a800d07819804220803e20078360d018190802e0c04018078400e030121e01c060212c030a804) (WD 39 (WD 54 (WS 19 15 0x281b050354006801088200f8801e010360b068200b830100601e1003810018540201800) (WS 14 9 0x106c213b06620d0832204980e602a006)) (WD 54 (WS 19 15 0x281b00c270a06a800d002110401f1003c0206c160d04017060200c03c2007020030a804) (WD 56 (WS 15 3 0x101c04360818) (WS 16 10 0x807030660834083210160812180e180a08082806))))) (WS 17 15 0x201a0a0cd8054101d060c820343016080a060481020280e240506020700c0802)) (WD 56 (WD 39 (WD 28 (WD 52 (WS 18 17 0x8068080e30070401980844200f8203c080c0102e18080601e0407060180e040800c1c0105000) (WD 53 (WS 18 15 0xd86ad81a0e03808138a05e801507840360e82032080b8201c100582012100404002) (WD 57 (WD 58 (WS 16 11 0x6874206aa0384066605e4840202e201c2010200c2002) (WS 14 11 0x107461c886a613906620b881c204080c8018802)) (WS 18 17 0xa872501a12038c01c0906602110803e140e8602018078281a18060281412030880a2a010c000)))) (WD 58 (WD 57 (WS 18 13 0x3872101d018381413b0062101783040060c8182e0c098181c0c0403002) (WD 59 (WS 15 6 0x303b207270e88178c202000) (WS 20 16 0xc076160741803890054028442803e180321e0201e01e0b01a120160b014198102800a1b00409000))) (WD 57 (WS 17 12 0x1439041d01070304e8031020c8105c1026040e04040800c1002) (WD 59 (WD 52 (WS 18 17 0x8068081db0070401980844200f8203c080c0102e18080601e0407060180e040800c1c0105000) (WS 18 17 0x14068481d8a872c01c0906602110803e140e8602018078281a18060281412030880a2a010c000)) (WD 55 (WD 60 (WS 13 6 0x20f086e41c20c905c81c) (WS 20 15 0xe0780406e1b07680062008440803e08026060200601e0701a07014098100800a0700801004)) (WD 52 (WS 18 16 0xa01a0e076c01c00844200f8a03c180d02030140b8602018078501c180601810240103000) (WS 19 17 0x4c068330dc120e0c038010442007c4c0e824190c0201803c26068180c098144601490020a8023c000))))))) (WS 23 18 0x998274900703600cc0a01780f02000d8441b007c0200c8118170a202014403c08c0704900c0080120dd020360030520040ad004)) (WS 19 14 0x200380586401088200f83819060200c03c200583809040101001408020340206000))) (WD 56 (WS 20 13 0xd007014864010441003e038360c0200c01e1a018080100900a09808058060d004) (WD 61 (WD 62 (WD 39 (WD 64 (WS 16 10 0x8080204e207c20400834102e101c081040060802) (WD 65 (WS 17 16 0x284148200309ca07ac0380a0f030644824080d0c0582028181204080a038400c0802) (WS 16 18 0x9082a080487ce07a0844803e383c3032082e28246020601e081c30126010480c60064804))) (WD 64 (WD 53 (WS 19 16 0x100d5c0200d83e1c04001088200f8481a030321c05c18080300f0e01c060242a04090044e006) (WD 66 (WS 17 12 0x8042041ab0100307c3020020d81068302e180e0806060105006) (WS 19 17 0x4808408100361f00820008441007c1e0c80417060200c03c02070480b078121502020028480421006))) (WS 20 18 0xf80800904ea007a90070028442803e2803c180323e0241e0201e01e0b01a120160b01418012198100c0061b004))) (WD 64 (WD 66 (WS 19 16 0xa0109002008020008441007c040d82c1a0802e0c04018078400e0a0180c01410018540201800) (WD 67 (WS 13 3 0x4219108828) (WD 53 (WD 68 (WS 20 16 0x160882806a90084028442803e180321e0201e01e0b01a120160b01418012198100c0061b00409000) (WS 17 15 0x822200d41044801f120d0c064102e601030078203860123c0830019b0084800)) (WD 68 (WD 63 (WD 28 (WD 69 (WS 20 16 0x608a3c0382407e160882006a90086028440403e18032090260b01a090160b014180121981009002) (WD 70 (WS 24 17 0xcc08c01e08a04207e098088a3808600804403e03e08a0320a382604c01a01081604c01408a01206601006600e06200a00c008) (WS 16 14 0x608c608a20880844803e3032101a101430124810300c500a60043000))) (WD 59 (WS 19 15 0xc01d8c01c1e07e2c110501aaa042028441407c600c8580d120161602866040180106000) (WS 20 16 0xc076180381608890084028442803e180321e0201e01e0b01a120160b014198102800a1b00409000))) (WD 70 (WS 17 17 0x508c043f082232108083e0c1902080103c101a180b040503024081014070e02820104006) (WS 17 15 0x2c23180fc0844a01f060ca4041201e180c060488020580cd4055801a50084000))) (WD 63 (WD 70 (WS 19 16 0x8a118301f90044010440807c720d03c191002e200380c0583c092280e3501412021d40309004) (WD 28 (WD 45 (WD 39 (WD 69 (WD 71 (WS 19 15 0x10023810451403820118201f810441006a01088040b8080e060180702020030080104000) (WD 72 (WS 20 16 0x160909008e028442803e180321e0201e01e0b01a120160b01418012198102800a0c0061b00409000) (WD 73 (WS 18 15 0x1e092c02401844600f84036360d02032600b9202048079801c08049000a7e0102800) (WD 74 (WS 16 8 0x90943092284e083628322812480e380a) (WD 75 (WS 14 12 0xc25a09480e084480f98326049010a03280a2011000) (WS 15 12 0x612d80f841b2832c04180794093010301ce02b0020800)))))) (WD 71 (WS 18 14 0xc0238608a100e1008c082200844200f8102e0407060180e040800c1c0105000) (WS 19 13 0x3008e6c11412112401f0403609068980c8300b260124802100029d4020b800))) (WS 16 14 0x904e685a208c0844803e183430326020601e30124010100c700a4006)) (WD 71 (WS 18 15 0x3c08e14169003840230607e08220c06a02110203e040b8101c180603810200306004) (WD 72 (WS 20 16 0x160909008e0905a028442803e180321e0201e01e0b01a120160b01418012198102800a0c00624004) (WD 73 (WS 16 14 0x6092a090305a0844803e6034502e6020601e501c1810800ac006c004) (WD 76 (WS 18 15 0x1609848248905a0a112803e600c9e02078078b01a2c051801266042800a3001a4004) (WS 17 15 0x826090b41044801f120d0c064102e601030078203860123c0840029800d2004)))))) (WD 71 (WS 18 16 0xd0238808c081f8608802110603e0c0d0302e10080401e0c07060180a040400c180104000) (WS 19 14 0x180472603809089200f8201b048344c064d8081b00f060164802100029d4020b800)))) (WS 19 15 0xa01f88044008446007c040d82c1a0802e5c040b8078400e0a018ac01550019940201800)))))) (WS 19 17 0x70080120f9401e804220803e280780c0c860181c0240c04018078200d040140602406040480209000))) (WS 18 15 0x2007a121900844200f8803a0c0c8602018078401a10050301218041000a180184804))))) (WD 53 (WD 58 (WS 20 16 0x160742806a90054028442803e180321e0201e01e0b01a120160b01418012198100c0061b00409000) (WS 17 15 0x3e1d200d5205e0822400f8c064d8246010300790034801430090c043c00d2004)) (WD 78 (WS 14 4 0x827086a20f0824) (WS 17 16 0xf84e2417be0b810400422200f860646020300f10068802830120c0820029e00c9004)))) (WS 20 17 0x5805c90054028442803e1603a180321e0201e01e0b01a120160b01418012198103e00a0c0061b00409000))) (WD 33 (WS 14 3 0x8422102046) (WD 33 (WS 12 2 0x842840) (WD 33 (WD 78 (WD 49 (WS 23 18 0x3b003124009c0540ac9001180242204803e1200780400d80741a06803009005cec00a01b01003601e0900381d80602f40200d800) (WD 51 (WS 17 12 0x183340188c138183c041a020c8204c182404090603810102806) (WD 61 (WD 56 (WS 19 16 0xa00e1001e804220803e20078040d82c1a0a0301005c18080300f0801c1403038018540201800) (WD 67 (WD 64 (WS 20 18 0x40080a00864009c008440803e1003c01036058340a0300802e50028060200601e0801c0a0180e0060a80401800) (WD 65 (WS 21 19 0xd8208d0101200704604e0021101007c2303c0a8190f40900c0400601e0680d0900581a028150120540806c0381201021006) (WS 19 19 0x4020b00430807a1013802110401f0403c08060040b98014020240c04018078080e060180702020030380205000))) (WD 70 (WS 17 12 0x184640218c138183c041a020c8204c182404090603810102806) (WS 17 16 0x1046702701088803e381e060d06064702430101807860244010080610018d0082800)))) (WD 56 (WD 52 (WS 18 18 0x201a3007040198809c02110803e100f04030040b8202418080601e0407060180e040800c1c0105000) (WS 21 18 0xb00d1200627c04e00a1105007c2803c0c0190480987c0481e0200f00f02c06816028180120cc080300183600809000)) (WS 20 18 0x900705807af809c028442803e2803c180323e0241e0201e01e0b01a120160b01418012198100c0061b00409000))))) (WS 14 4 0x827084220e880a)) (WD 49 (WS 19 18 0x3003108042180b01010080230084403068080b98014060200c03c08070300c030100c01c080283c0204800) (WD 52 (WD 56 (WS 19 17 0x70070c00d0601080c221803c1f068080c86017120202403c30070700c020120c02080018cc0208800) (WS 17 14 0x200e180420c22160d140652020900f080594024c010c0054001a70086800)) (WS 21 17 0x58068900310a0108050881603a0c0190480983c0401e01e0580d02c05030024198101f0050300183600809000))))))) (WS 13 4 0x82c215901880a))) (WD 44 (WD 33 (WS 12 2 0x84282a) (WD 33 (WD 49 (WS 16 4 0x8062084240280818) (WD 28 (WD 77 (WS 20 14 0xb09a8006208040008440703208026060200601e07012098100800a070081b00601004) (WD 58 (WS 16 15 0x8074909ac0388040084430326020601e401a401430121810800a90049000) (WD 39 (WD 52 (WD 56 (WS 18 16 0xc01c28068201000844280f06034080c0502e18080601e14070601806040e006240103000) (WD 53 (WS 17 14 0x300d50070c02006110b068a032901048078402ca01260084001a70086800) (WD 78 (WS 14 4 0x827086a20f0824) (WD 61 (WD 67 (WD 62 (WD 79 (WS 16 14 0x609e187cc07a8070204e303c20340832182e181c10160812300e8006) (WS 15 13 0x109e30f901ea04e086a309c20b8811081c102020310030802)) (WS 22 15 0x4807ca80218a2038120100048440260d8190325400a0360200d80782a0180640483500a17a0103c800)) (WD 68 (WS 21 16 0xb04448021850080028440c0190480983c0401e01e0580d02c0503002419810140050300183600809000) (WS 17 15 0x822200801044081b060d10064102e601030078203880123c0838029b0082800))) (WS 20 17 0x5807a9007028040028441603a180321e0201e01e0b01a120160b01418012198103e00a0c0061b00409000))))) (WD 51 (WS 17 12 0x1033101a011350062081d020c8204c081a040a02048201c200a) (WD 57 (WS 14 12 0x61c906681a184e61d083a20b881c204080c8018802) (WS 18 16 0x241ca0068300e0804002110803a0c0c8602018078401a10050301206041000a240109000)))) (WD 52 (WD 56 (WS 18 16 0xc01c280680c138804002110a03c180d02030140b8602018078501c180601810380189004) (WD 67 (WD 79 (WS 16 10 0x309e80700834083210160812180e180a08082806) (WS 18 16 0x2c27b0086101382038201000844060c9802818080601e0c060181210040580c0a0286804)) (WS 18 14 0x80218684e601001844160d0a03208099202048078a01230041800a400193804))) (WS 18 16 0x801a0904e24268c038201000844200e8303218080601e1006840140c0481810400289004))))) (WD 52 (WD 53 (WS 18 14 0x601a8a038801898040061105834280c8202648081201e3004100064e0106800) (WD 51 (WS 19 17 0x1e066800d0280e0402000844200780e0d8181a0a0321005c18080300f0801c1e01c2202014030a804) (WD 60 (WD 56 (WS 19 17 0x600700c0f0301984035280681008002110501e048341005c18080300f0801c1803018030540207800) (WD 67 (WD 62 (WD 39 (WS 19 14 0x38270b07c800e01c0e04020008440e06418080300f080161302020028a00301004) (WD 79 (WS 16 10 0x309e80700838083408321016180e180a08082806) (WS 18 16 0x2c278604ec02181838201000844060c9802818080601e0c060401016030280a080206804))) (WS 18 15 0x407c8021820382010008440a0d02032400a0602018078201808040800a220105800)) (WS 19 14 0x30043260389008012110201b048344c06418099b0103601e4802100029d4020b800))) (WS 19 16 0xb40f15019a0034680400d088400f0181b4e0209c03c94069280a4681054018a0029800342004)))) (WS 21 17 0x580680c01c48018850080028440b01d0600c82404c1e0200f00f02c06816028198101f0050300183600809000)))) (WD 49 (WD 40 (WD 28 (WD 69 (WD 80 (WD 47 (WS 19 14 0x402f0b0a02c07170188402c038360e05cb80a030110701c1c03002040200700802) (WD 33 (WS 16 11 0x384218a008566052183c902c101a1014081020060802) (WD 33 (WS 21 17 0x300422002f0d6280120b008040004224440b00c0400601e1c00d018060700280480e1c8052b80181500801800) (WD 33 (WS 20 18 0x10042070a012038ec06210058080404004600844038360802e76028060200601e0801c140180800e0a80401800) (WS 19 15 0x201080c50020389c0c4441600422270280c04018078300c040101101c04028340205800))))) (WD 33 (WS 13 4 0x421222a0c081e) (WD 46 (WS 20 18 0x4005c0a8a01203825050de0620804017056008441003c0802e6f028060200601e0801c060181280e0a80401800) (WD 33 (WD 81 (WS 14 5 0x20a2210888a418081e) (WS 14 5 0x20a2817083a208880a)) (WD 33 (WS 14 5 0x842817204620e880a) (WS 21 18 0x300841005c030500500e2d00c42c05812030006110080740702e5a0140480780e03812018044080580382e0080d000)))))) (WS 19 16 0x8114100e3003110058100801018004220102e6005008078080e060180702020038380205000)) (WD 33 (WS 20 16 0x5c04218038280403c060a0052028442803c180321202a1e01e0b01a0b014198100c0061b00409000) (WD 46 (WS 19 18 0x2002e0c050c00c42010004221003c15068080c04017300280c04018078400e060180c01c68018540201800) (WD 33 (WD 81 (WS 18 16 0x8028880420c0e0605820100c06002110303218078101a0405048100c038500a180103000) (WS 14 5 0x20a2817083a208880a)) (WD 33 (WS 14 5 0x842817204620e880a) (WS 18 16 0x201082038801888058021100834080c9002818080601e08060401010038400a1a0103800)))))) (WS 19 16 0x200a18018840200406001088040b98014040200c03c04070300c038101001810020380209000)) (WD 77 (WS 20 14 0xb09a8006208040008440703208026060200601e07012098100800a070081b00601004) (WD 52 (WD 56 (WS 18 16 0xc01c28068201000844280f06034080c0502e18080601e14070601806040e006240103000) (WD 53 (WS 17 14 0x300d50070c02006110b068a032901048078402ca01260084001a70086800) (WD 79 (WS 16 10 0x309e80700834083210160812180e180a08082806) (WD 78 (WS 14 4 0x827086a20f0824) (WD 61 (WD 67 (WS 19 19 0x180218803d0809c1813c2010004220203c03068080b98014020220c04018078100e0601806020180303c0204800) (WD 68 (WS 21 16 0xb04448021850080028440c0190480983c0401e01e0580d02c0503002419810140050300183600809000) (WS 17 15 0x822200801044081b060d10064102e601030078203880123c0838029b0082800))) (WS 20 17 0x5807a9007028040028441603a180321e0201e01e0b01a120160b01418012198103e00a0c0061b00409000)))))) (WD 51 (WS 17 12 0x1033101a011350062081d020c8204c081a040a02048201c200a) (WD 57 (WS 16 14 0x307280668040084430326020601e30125810400c400a400650041000) (WD 54 (WD 28 (WS 16 14 0x2038306cb0668040084418326020601e18124010580c280a68044000) (WS 16 16 0x30386066806880400844203a30326020601e101a10144810300c700a60043000)) (WS 17 16 0x1836061ca80d080400422140e890646020300f0a06850284812240834028c0083000))))))))) (WS 13 4 0x82c215901880a))))) (WS 14 5 0x2052811883a208880a)))
  h (by decide +kernel)
theorem kLO
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i\/w+e<=r+g+i)
 (hp:HPass g u n ht)
 (hh3:g=0->u%4=3-> -1<=ht)
 (tw4:(e-u)%4<=1) :
 0<=16*k+14*r-18*e-5*w-12*g+45*i-21*b-36*v+6*(2*D)+16*ht+2*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩:=hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=r:=by clear * - rn;omega
  have f10:0<=i+k:=by clear * - ki;omega
  have f11:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f13:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f14:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f15:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f16:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f17:0<=1+D:=by clear * - lo;omega
  have f18:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f19:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f20:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f21:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f22:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear * - sh;omega
  have f23:(0<=(2)*i+r+(-2)*w\/0<=(-e)+g+i+r+(-w)):=by clear * - sp;omega
  have f24:0<=g:=by clear * - g0;omega
  have f25:0<=(-g):=by clear * - g0;omega
  have f26:0<=i+r+(-w):=by clear * - wi;omega
  have f27:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f28:(0<=(-v)\/0<=(-w)):=by clear * - z3 ii vn iv;omega
  have f29:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f30:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - tw4;omega
  have f31:0<=2+ht:=by clear * - hl;omega
  have f32:(0<=(-1)+(-4)*(u/4)+u\/0<=ht):=by clear * - h0 g0;first|omega|(by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f33:(0<=2+(4)*(u/4)+(-u)\/0<=1+ht):=by clear * - hh3 g0;first|omega|(by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f34:0<=(-1)+(-12)*D+(21)*b+(18)*e+(12)*g+(-16)*ht+(-45)*i+(-16)*k+(-14)*r+(36)*v+(5)*w:=by clear * - bad g0;omega
  have f35:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f36:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f37:(0<=((e-u)/4)+(u/4)+(-e)\/0<=(-1)+(-((e-u)/4))+(-(u/4))+e):=by clear * -;omega
  have f38:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  have f39:(0<=1+(-r)\/0<=(-2)+r):=by clear * -;omega
  have f40:(0<=(-1)+(-(u/4))+(z/8)+g\/0<=(u/4)+(-(z/8))+(-g)):=by clear * -;omega
  have f41:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f42:(0<=D+((r-e)/2)+(-b)+(-e)+(-g)+ht+w\/0<=(-1)+(-D)+(-((r-e)/2))+b+e+g+(-ht)+(-w)):=by clear * -;omega
  have f43:(0<=D+((r-e)/2)+(-b)+ht+i+k+(-v)\/0<=(-1)+(-D)+(-((r-e)/2))+b+(-ht)+(-i)+(-k)+v):=by clear * -;omega
  have f44:(0<=D+((r-e)/2)+(-b)+(2)*g+ht+(2)*i+(-2)*v+(-2)*w\/0<=(-1)+(-D)+(-((r-e)/2))+b+(-2)*g+(-ht)+(-2)*i+(2)*v+(2)*w):=by clear * -;omega
  have f45:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f46:(0<=(-1)+(-k)+(2)*v\/0<=k+(-2)*v):=by clear * -;omega
  have f47:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f48:(0<=(u/2)+(-2)*(z/8)\/0<=(-1)+(-(u/2))+(2)*(z/8)):=by clear * -;omega
  have f49:(0<=4+(-r)\/0<=(-5)+r):=by clear * -;omega
  have f50:(0<=(-2)+(-((e-u)/4))+(-(u/4))+e\/0<=1+((e-u)/4)+(u/4)+(-e)):=by clear * -;omega
  have f51:(0<=(-w)\/0<=(-1)+w):=by clear * -;omega
  have f52:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  exact oj (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf ((r-e)/2))) (.branch 3 (.leaf ((e-u)/4)) (.leaf (u/4)))) (.branch 6 (.branch 5 (.leaf (u/2)) (.leaf (z/8))) (.branch 7 (.leaf a) (.branch 8 (.leaf b) (.leaf e))))) (.branch 13 (.branch 11 (.branch 10 (.leaf g) (.leaf ht)) (.branch 12 (.leaf i) (.leaf k))) (.branch 15 (.branch 14 (.leaf r) (.leaf u)) (.branch 16 (.leaf v) (.branch 17 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=i+k:=by clear * - ki;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f14:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f15:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f16:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f17:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f18:0<=(-8)+g:=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=(-g)+r:=by clear * - far;omega
  have f22:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have f23:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f24:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - tw4;omega
  have f25:0<=2+ht:=by clear * - hl;omega
  have f26:(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear * - hs;first|omega|(by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f27:0<=(-1)+(-12)*D+(21)*b+(16)*e+(12)*g+(-16)*ht+(-45)*i+(-16)*k+(-14)*r+(36)*v+(5)*w:=by clear * - bad ge;omega
  have f28:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have f29:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f30:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f31:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have f32:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f33:(0<=(-u)\/0<=(-1)+u):=by clear * -;omega
  have f34:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f35:(0<=(-1)+(-(u/4))\/0<=(u/4)):=by clear * -;omega
  have f36:(0<=4+(-u)\/0<=(-5)+u):=by clear * -;omega
  have f37:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  exact ol (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/8))) (.branch 3 (.leaf ((r-e)/2)) (.leaf ((e-u)/4)))) (.branch 6 (.branch 5 (.leaf (u/4)) (.leaf (u/2))) (.branch 7 (.leaf b) (.leaf e)))) (.branch 12 (.branch 10 (.branch 9 (.leaf g) (.leaf ht)) (.branch 11 (.leaf i) (.leaf k))) (.branch 14 (.branch 13 (.leaf r) (.leaf u)) (.branch 15 (.leaf v) (.branch 16 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩⟩,⟨⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩,⟨⟨f33,f34⟩,⟨f35,⟨f36,f37⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=r:=by clear * - rn;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f13:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=u:=by clear * - near;omega
  have f22:0<=(-u):=by clear * - near;omega
  have f23:(0<=(-a)+(-2)*g+(2)*n+r+w\/0<=(-2)*g+i+(4)*n+r):=by clear * - near;omega
  have f24:(0<=(-v)\/0<=(-2)+r):=by clear * - near ii iv vn;omega
  have f25:0<=(2)*D+(-g)+i+r:=by clear * - near;omega
  have f26:0<=2+ht+(-n):=by clear * - hn;omega
  have f27:(0<=3+(-n)\/0<=(-3)+ht):=by clear * - hn;omega
  have f28:0<=(-1)+(-12)*D+(21)*b+(16)*e+(12)*g+(-16)*ht+(-45)*i+(-16)*k+(-14)*r+(36)*v+(5)*w:=by clear * - bad ge;omega
  have f29:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f30:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f31:(0<=(-ht)\/0<=(-1)+ht):=by clear * -;omega
  have f32:(0<=1+(-D)\/0<=(-2)+D):=by clear * -;omega
  have f33:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f34:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have f35:(0<=8+(-g)\/0<=(-9)+g):=by clear * -;omega
  have f36:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f37:(0<=2+(-D)\/0<=(-3)+D):=by clear * -;omega
  have f38:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  have f39:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f40:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f41:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f42:(0<=7+(-n)\/0<=(-8)+n):=by clear * -;omega
  have f43:(0<=2+(-(g/8))\/0<=(-3)+(g/8)):=by clear * -;omega
  have f44:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  exact on (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/8))) (.branch 3 (.leaf ((r-e)/2)) (.leaf (u/2)))) (.branch 6 (.branch 5 (.leaf a) (.leaf b)) (.branch 7 (.leaf e) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf ht) (.leaf i)) (.branch 11 (.leaf k) (.leaf n))) (.branch 14 (.branch 13 (.leaf r) (.leaf u)) (.branch 15 (.leaf v) (.branch 16 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩,⟨⟨⟨f33,⟨f34,f35⟩⟩,⟨f36,⟨f37,f38⟩⟩⟩,⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f18:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f19:0<=(-16)*(g/16)+g:=by clear * -;omega
  have f20:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f21:0<=(-8)+g:=by clear * - ge gd;omega
  have f22:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f23:0<=(-z):=by clear * - zz;omega
  have f24:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f25:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f26:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f27:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f28:(0<=(-v)\/0<=(-1)+a):=by clear * - high ii iv vn;omega
  have f29:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f30:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - tw4;omega
  have f31:0<=2+ht:=by clear * - hl;omega
  have f32:(0<=(-1)+(-4)*(u/4)+u\/0<=1+ht):=by clear * - h1;first|omega|(by_contra! tmp;have a0:=h1 (by omega);omega)
  have f33:(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear * - hs;first|omega|(by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f34:0<=(-1)+(-12)*D+(21)*b+(16)*e+(12)*g+(-16)*ht+(-45)*i+(-16)*k+(-14)*r+(36)*v+(5)*w:=by clear * - bad ge;omega
  have f35:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have f36:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f37:(0<=(-1)+(-(u/4))\/0<=(u/4)):=by clear * -;omega
  have f38:(0<=7+(-r)\/0<=(-8)+r):=by clear * -;omega
  have f39:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f40:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f41:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f42:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f43:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have f44:(0<=(-3)+(-((r-e)/2))+(-e)+r\/0<=2+((r-e)/2)+e+(-r)):=by clear * -;omega
  have f45:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f46:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have f47:(0<=(-4)+(3)*(u/4)+(-i)+(-k)+u+(3)*v\/0<=3+(-3)*(u/4)+i+k+(-u)+(-3)*v):=by clear * -;omega
  have f48:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  have f49:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f50:(0<=29+(-w)\/0<=(-30)+w):=by clear * -;omega
  have f51:(0<=5+(-((r-e)/2))\/0<=(-6)+((r-e)/2)):=by clear * -;omega
  have f52:(0<=(-3)+(-((e-u)/4))\/0<=2+((e-u)/4)):=by clear * -;omega
  have f53:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f54:(0<=16+(-g)\/0<=(-17)+g):=by clear * -;omega
  have f55:(0<=12+(-k)\/0<=(-13)+k):=by clear * -;omega
  have f56:(0<=2+(-(g/8))\/0<=(-3)+(g/8)):=by clear * -;omega
  have f57:(0<=10+(-k)\/0<=(-11)+k):=by clear * -;omega
  have f58:(0<=8+(-u)\/0<=(-9)+u):=by clear * -;omega
  have f59:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f60:(0<=(-6)+g+u+(-w)\/0<=5+(-g)+(-u)+w):=by clear * -;omega
  have f61:(0<=(-4)+(-((e-u)/4))\/0<=3+((e-u)/4)):=by clear * -;omega
  have f62:(0<=16+(-k)\/0<=(-17)+k):=by clear * -;omega
  have f63:(0<=(-4)+D+(2)*(g/8)+(-b)+(-2)*e+ht+i+(2)*v\/0<=3+(-D)+(-2)*(g/8)+b+(2)*e+(-ht)+(-i)+(-2)*v):=by clear * -;omega
  have f64:(0<=(-4)+(u/4)\/0<=3+(-(u/4))):=by clear * -;omega
  have f65:(0<=8+(-((r-e)/2))\/0<=(-9)+((r-e)/2)):=by clear * -;omega
  have f66:(0<=3+(-(g/8))\/0<=(-4)+(g/8)):=by clear * -;omega
  have f67:(0<=1+(-(g/16))\/0<=(-2)+(g/16)):=by clear * -;omega
  have f68:(0<=21+(-u)\/0<=(-22)+u):=by clear * -;omega
  have f69:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f70:(0<=10+(-((r-e)/2))\/0<=(-11)+((r-e)/2)):=by clear * -;omega
  have f71:(0<=4+(-(g/8))\/0<=(-5)+(g/8)):=by clear * -;omega
  have f72:(0<=26+(-u)\/0<=(-27)+u):=by clear * -;omega
  have f73:(0<=40+(-g)\/0<=(-41)+g):=by clear * -;omega
  have f74:(0<=13+(-((r-e)/2))\/0<=(-14)+((r-e)/2)):=by clear * -;omega
  have f75:(0<=7+(2)*D+((r-e)/2)+(-3)*b+(-e)+(-g)+(2)*ht+(6)*i+(2)*k+r+(-4)*v+(-w)\/0<=(-8)+(-2)*D+(-((r-e)/2))+(3)*b+e+g+(-2)*ht+(-6)*i+(-2)*k+(-r)+(4)*v+w):=by clear * -;omega
  have f76:(0<=27+(-u)\/0<=(-28)+u):=by clear * -;omega
  have f77:(0<=9+(-k)\/0<=(-10)+k):=by clear * -;omega
  have f78:(0<=(-1)+(-((e-u)/4))+(-(u/4))\/0<=((e-u)/4)+(u/4)):=by clear * -;omega
  have f79:(0<=7+(-((r-e)/2))\/0<=(-8)+((r-e)/2)):=by clear * -;omega
  have f80:(0<=(-6)*(g/8)+e+(-i)+(-r)+w\/0<=(-1)+(6)*(g/8)+(-e)+i+r+(-w)):=by clear * -;omega
  have f81:(0<=1+(-(u/4))\/0<=(-2)+(u/4)):=by clear * -;omega
  exact oo (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/8))) (.branch 3 (.leaf (g/16)) (.leaf ((r-e)/2)))) (.branch 6 (.branch 5 (.leaf ((e-u)/4)) (.leaf (u/4))) (.branch 7 (.leaf (u/2)) (.branch 8 (.leaf a) (.leaf b))))) (.branch 14 (.branch 11 (.branch 10 (.leaf e) (.leaf g)) (.branch 12 (.leaf ht) (.branch 13 (.leaf i) (.leaf k)))) (.branch 16 (.branch 15 (.leaf r) (.leaf u)) (.branch 17 (.leaf v) (.branch 18 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨f38,⟨f39,f40⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f41,f42⟩,⟨f43,⟨f44,f45⟩⟩⟩,⟨⟨f46,f47⟩,⟨f48,⟨f49,f50⟩⟩⟩⟩,⟨⟨⟨f51,f52⟩,⟨f53,⟨f54,f55⟩⟩⟩,⟨⟨f56,f57⟩,⟨f58,⟨f59,f60⟩⟩⟩⟩⟩,⟨⟨⟨⟨f61,f62⟩,⟨f63,⟨f64,f65⟩⟩⟩,⟨⟨f66,f67⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩,⟨⟨⟨f71,f72⟩,⟨f73,⟨f74,f75⟩⟩⟩,⟨⟨f76,⟨f77,f78⟩⟩,⟨f79,⟨f80,f81⟩⟩⟩⟩⟩⟩⟩
private def kg:Lean.RArray Formula:=(a8 25 (a8 12 (a8 6 (a8 3 (a8 1 dZ (a8 2 cv (ab (a9 (a7 aM aC))))) (a8 4 di (a8 5 (ab (a9 (a7 eR aI))) cU))) (a8 9 (a8 7 hZ (a8 8 (ab (a9 (a7 (a7 eJ bo) aG))) (ab (a9 (a7 (a7 e8 aS) aA))))) (a8 10 bL (a8 11 (ab (a9 (a7 aC av))) (ab (a9 (a7 (a7 (a7 (a7 aM jR) cw) (ai (-4) 18)) b9))))))) (a8 18 (a8 15 (a8 13 c9 (a8 14 (ab (a9 (a7 ee aL))) (ab (a9 (a7 (ai (-8) 7) ci))))) (a8 16 (ab (a9 (a7 (ai (8) 7) bF))) (a8 17 (ab (a9 (a7 (a7 (a7 (a7 aw aG) gh) b9) bF))) (ab (a9 (a7 (a7 (a7 ll eQ) bt) ci)))))) (a8 21 (a8 19 (ab (a9 (a7 aP bQ))) (a8 20 (ab (a9 (a7 (a7 bQ eH) aK))) (ab (a9 (a7 iL aY))))) (a8 23 (a8 22 (ab (a9 (a7 cP aK))) (ab (a9 (a7 iJ aY)))) (a8 24 fb (ab (aj (a9 (a7 (a7 (a7 aH dI) av) im)) (a9 (a7 (a7 cw aA) im))))))))) (a8 37 (a8 31 (a8 28 (a8 26 cF (a8 27 (ab dV) (ab (a9 (a7 (a7 aC aG) b9))))) (a8 29 (ab (aj dW eo)) (a8 30 (ab (aj dW eT)) (ab (aj bO (aj eo (aj eT (a9 (a7 aD bt))))))))) (a8 34 (a8 32 (ab (a9 (a7 (a7 fi aS) aY))) (a8 33 (ab (a9 (a7 (a7 lw bo) aK))) (ab (a9 (a7 aF aq))))) (a8 35 (ab (a9 (a7 (a7 (a7 fi aS) aq) aY))) (a8 36 (ab (a9 (a7 aF aB))) (ab (aj (a9 (a7 (a7 ak cP) aK)) ls)))))) (a8 43 (a8 40 (a8 38 (ab (aj (a9 (a7 (a7 aF hP) aY)) (a9 (a7 aP aB)))) (a8 39 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-62) 0)) (ai (-256) 2)) (ai (71) 9)) (ai (52) 10)) (ai (58) 11)) (ai (-56) 12)) (ai (-292) 13)) (ai (-100) 14)) (ai (-75) 15)) (ai (-12) 16)) (ai (208) 18)) (ai (50) 19)))) bB)) (a8 41 (ab (aj (a9 fM) (a9 bH))) (a8 42 g6 (ab (aj (a9 (a7 (a7 bj aT) aX)) (a9 (a7 (a7 lV aZ) aC))))))) (a8 46 (a8 44 (ab (aj (a9 (a7 a_ bj)) (a9 (a7 eh aR)))) (a8 45 gx (ab (aj eT (a9 lW))))) (a8 48 (a8 47 (ab (aj (a9 aw) (a9 ma))) (ab (aj (a9 (a7 lV aZ)) (a9 (a7 bj aT))))) (a8 49 (ab (aj (a9 (a7 (a7 bu dp) bA)) (a9 (a7 (a7 hU dU) bx)))) fQ))))))
private theorem oq (c:Int.Internal.Linear.Context) (h:present c kg):False:=
 sumFalse c kg
  (WD 39 (WD 30 (WD 36 (WD 40 (WS 16 4 0x80500832402e081a) (WD 41 (WS 13 4 0x829204902080c) (WD 42 (WD 28 (WS 21 17 0x68038c802a0d0149000a06404806c1e0021303808c060422581b0740d03e048320221900f06803847009b3800) (WS 12 2 0x83883c)) (WD 28 (WD 37 (WD 44 (WS 20 17 0xa48583204a68038c805434052800500d83c0084c1c046060421d0341f024190201901c4b0141a00e23804) (WD 24 (WD 45 (WS 20 15 0x7d05a320306e8586803834052800500084c1c04606042470321f024320180b8121a00e23804) (WD 46 (WD 47 (WS 15 9 0x405e10b4412841e0820103820504040806) (WS 15 8 0x80bc21708240836104420784040806)) (WS 20 14 0x3205c558586803834052800500d83c0084c1c04606042190361d0341f0241a00e23804))) (WD 46 (WD 47 (WS 16 6 0x805e0830204a083c1020101c) (WS 15 8 0x80bc21708240836104420784040806)) (WS 20 14 0x3205cbd85834052800500d83c0084c1c04606042190361d0341f0241a00e6800823804)))) (WD 47 (WD 24 (WS 16 11 0x830805e103c1032202c1020101c0818081408080806) (WS 16 6 0x830805e083c202c1020101c)) (WS 21 17 0x1b385e0e0251a00e0470a834052400281901201b0780084c0302112c0d83a0681f024190110c80783401c23804))) (WS 12 2 0x83883c))))) (WD 41 (WS 13 4 0x829204902080c) (WD 43 (WD 48 (WS 13 6 0x20c083c42720f904c80e) (WS 14 5 0x1060815905220a8828)) (WD 42 (WD 28 (WD 40 (WS 16 4 0x80500832402e081a) (WS 21 17 0x800503401c640153200ac1c04800426018108c80804b0360e81a07c090640443201e0640912802847009b3800)) (WS 12 2 0x83883c)) (WD 47 (WD 24 (WS 16 11 0x830805e103c1032202c1020101c0818081408080806) (WS 16 6 0x830805e083c202c1020101c)) (WS 22 18 0x86e1788b8546401581c048002130060421901004b0360540d04002e07c090320220c80780801a0320484a00a1a002023804)))))) (WD 28 (WD 41 (WS 13 4 0x829204902080c) (WD 40 (WS 16 4 0x80500832402e081a) (WD 36 (WD 48 (WD 30 (WD 42 (WS 21 19 0x6401500d0780c06032024200140d00700084c0e0230181109606c1d0340c81407c098640443201e0300706803047009b3800) (WD 44 (WD 37 (WS 20 19 0x3204aa4858c80540683c0c06080050680380084c1c046060441d034190281f026190201901c4b0140600e1a00c23804) (WD 43 (WS 20 18 0xc80561c04aa4858c80540c83c80050680380084c060442c03e1d0341f0281f026190201901c4b0144c00c23804) (WS 20 16 0x680561c04a0583c4006080050040380104e0084c060441d0341a02c20026190162000e0a8043c800))) (WS 20 15 0x3c8581f83c0c06080050040380084c1c046060441d0340602619024190160600e1a00c0a804))) (WD 24 (WD 30 (WD 44 (WD 42 (WS 21 19 0x640150960787b06032024200140680a4680380f4270021303808c060441bc1f0740d07b04c320221900f15e03847009fe800) (WD 37 (WS 22 17 0x9604a9601521d8580320c1000503400e00104c0e01180c0420840d03e02412c0804b01c032060a28140d003047004) (WD 43 (WS 22 18 0x9601583804a9601521d8580320c1000503400e00104c0301108a03e0840d03e02412c0804b01c032060a281432803047004) (WS 20 19 0x680561c04a2c05440060800501a0380104e0084c060441d0342502c20026058200581c13816108142000e100040b000)))) (WS 20 17 0x6e8587d03c32030170608005034052680380084c1c046060440583e470320b82613824320182580e23804)) (WD 47 (WS 22 16 0x9601787083c4001400104c0e01180c0420e80d09602c0f80904b02012c070578160d00308e0060420081d800) (WS 21 19 0x6401780d0780c06032024200140d00700084c0e023018110a306c1d03403013064090640443201e03007068030470081d000))) (WD 30 (WD 42 (WS 21 19 0x640150960787b06032024200140680a4680380f4270021303808c060441bc1f0740d07b04c320221900f15e03847009fe800) (WD 46 (WS 13 8 0x82e40f106106042720f904c80e) (WS 23 19 0x7fa171ba02a05983c0c00c10001408d829340038008098380118180220e80341ba0580c00986401206e8200dd0382f60382140611c004))) (WD 47 (WS 22 16 0x9601787083c4001400104c0e01180c0420e80d09602c0f80904b02012c070578160d00308e0060420081d800) (WS 21 19 0x6401780d0780c06032024200140d00700084c0e023018110a306c1d03403013064090640443201e03007068030470081d000))))) (WD 43 (WS 14 5 0x205641808484148828) (WD 42 (WS 21 17 0x1900543402b128121000a068038004260701180c0841a0402581b0740d03e048320221900f03204847009b3800) (WD 47 (WD 24 (WD 37 (WS 22 20 0x30012823830c0017875060200140680380021301c0460181083a8400a80c83a82807c09060020180070238181ba0503a81006803023804) (WD 49 (WS 23 18 0x5e03101c04a08e0610701784002800084c00c0841c40c88381601f02410704020e0702380c02381604f0281780403c006026006) (WS 20 17 0x340621c04a5c05e80050320380084c060421d0341702c1f0240b8200b81c0d816228141a00e1600431000))) (WS 16 9 0x830805e10600840202c08281020101c0810)) (WS 21 17 0x1b385e11c2a1a015894090800503401c0021303808c060420d02012c0d83a0681f024190110c80781902423804))))) (WD 43 (WD 30 (WS 20 14 0x2583c180561c04880050040380084c060441d0340602a1f024190162000c0a8043c800) (WD 30 (WD 48 (WD 42 (WS 21 19 0x640150f60c04b03c0e024200140680a4680380f4270021300c0883783e0e81a1900a87b04c320221900f15e03847009fe800) (WS 23 18 0xf202a1e40561f8091200141150291160380090980d81102181f10503422e0480f20801e40e0a481616b0284540382700609b004)) (WS 14 5 0x1060815905220a8828)) (WS 20 15 0x2583c180561c04880050040380084c06044258361d0340602a1f024190162000c0a80417000))) (WD 30 (WS 20 12 0x2583c1c04880050040380084c060421d0341f024190161a00c0a8043c800) (WD 49 (WD 42 (WS 21 17 0x190054c802b070121000a06803800426018108c80804b0360e81a07c090640443201e0640912802847009b3800) (WD 30 (WD 47 (WD 24 (WS 22 18 0x8e0c30005e1d41881c04820014068038002130060420a80c8c002c07c09060020180070238181ba0503a81015203023804) (WS 16 8 0x830805e1062202c1020101c0810080c)) (WS 21 18 0x3fd0bc4b03c3742a25018b200ac1c048400281a00e00109806042320200740d03e048320221900f2860489402023804)) (WS 20 14 0x3c83c2e0621c04880050040380084c060423c8361d0341f02419016170103100c0a804))) (WS 20 13 0x4b0621c04880050040380084c060421d0341f024190162580e0b80a0a8043c800))))))) (WD 40 (WS 16 4 0x80500832402e081a) (WD 36 (WD 49 (WS 13 4 0x83120e102080c) (WD 37 (WD 42 (WD 29 (WS 21 17 0x6803ac802a064188c809080050004260701180c0844b0360e81a07c090640443201e0640703603047009b3800) (WS 22 17 0x4b03a64015034062190120800500f60e00084c070118060420740d01f0240c80883201e0680386800808e01266800)) (WD 44 (WD 24 (WS 22 17 0x2683080e162580542581290005000413038046030108130320f80904b02012c070268180d0058208140d003013004) (WS 22 16 0x960c2178589601509604a2001400084c070118060420740d01f02412c0804b01c0640581a00c0100200a804)) (WS 20 13 0x4085834062800500b8380084c1c046060421d0341f024190161a00e040080a804))) (WS 20 13 0x1c04a34062800500b8380084c060421d0341f024190161a00e040080a80440800))) (WS 20 12 0x1c04880050258380084c060421d0341f024190161a00c040080a80440800))))) (WD 36 (WD 40 (WS 16 4 0x80500832402e081a) (WD 46 (WD 41 (WS 13 4 0x829204902080c) (WD 42 (WS 15 7 0x1015042e1048106c208840f3800) (WD 47 (WD 24 (WD 37 (WS 22 17 0x9604a09a0c20385e152151000500f81380104c0e01180c04204c0c84b02012c070268180d0058208140d003013004) (WS 22 17 0x3804a09a0c20385e152151000500f81380104c030108130322580b04b02012c070268180d0058208140d003013004)) (WS 24 16 0xb783094005e0d505c18005005d04e00184c05404601204205703425002c12802012801c09201604e00c110006027802)) (WS 23 17 0x5ec05e0320a422e1704002817b04803e09c0021300e0230060421ad06c0740d05ec110bd81e01901c03603034004023804)))) (WD 41 (WS 13 4 0x829204902080c) (WD 42 (WD 29 (WS 21 17 0x6803ac802a064149000a0640480f8270021303808c060422581b0740d0640443201e0640703603047009b3800) (WD 28 (WS 21 17 0x6803806c1d640150680a4800503202407c138010981c046030210f60d83a068320221900f06803847009c1000) (WS 22 16 0x15e0e04b03a640150800501901201f04e0021301c0460181081d0340c80883201e0680306800808e01266800))) (WD 28 (WS 22 17 0x2d8038ab0150af0526ce173800503641380384c3101182a0421660d8cb0342ac0b0558201560705780e17a030f8804) (WD 37 (WS 20 16 0x3204a0c838c80544b05c800501f04e0084c1c046060421d034190201901c1a00c68008238040e800) (WS 20 12 0x1c04a25838800501f04e0084c060421d034190161a00c040080a80440800))))))) (WD 40 (WS 16 4 0x80500832402e081a) (WD 41 (WS 13 4 0x829204902080c) (WD 28 (WD 46 (WD 42 (WD 43 (WS 20 16 0x180561a03840052800501c0481f04e0084c06044058361d0340602a138160b0142000e1000437000) (WS 15 9 0x405680a821708200836104420788053800)) (WS 23 17 0x1e405422c07075014a400280fc04822e09c0121301b0211050340f20580f20801e40e0a481616b0280ac0487500709b004)) (WS 20 14 0x3205c6803819052800501c0481f04e0084c06042190361d0340c80e0d80c2380455800)) (WS 20 12 0x25838800501c0481f04e0084c060421d034190161a00c040080a80440800))))))
  h (by decide +kernel)
private def kh:Lean.RArray Formula:=(a8 26 (a8 13 (a8 6 (a8 3 (a8 1 cF (a8 2 cW (ab (a9 (a7 aT al))))) (a8 4 eU (a8 5 (ab (a9 (a7 jk ap))) c9))) (a8 9 (a8 7 eV (a8 8 (ab (a9 (a7 (a7 eJ aH) aC))) (ab (a9 (a7 (a7 e8 b7) aX))))) (a8 11 (a8 10 (ab (a9 (a7 (a7 (a7 (a7 aT lk) eC) gV) aY))) di) (a8 12 (ab (a9 (a7 hQ aJ))) (ab (a9 (a7 ee aM))))))) (a8 19 (a8 16 (a8 14 (ab (a9 (a7 (a7 (a7 (a7 aQ aC) eF) aY) aI))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 aB aX) eD) aK) aN))) (ab (a9 (a7 aP bQ))))) (a8 17 (ab (a9 (a7 (a7 bQ eH) aG))) (a8 18 (ab (a9 (a7 iL aA))) (ab (a9 (a7 cP aG)))))) (a8 22 (a8 20 (ab (a9 (a7 iJ aA))) (a8 21 fb (ab (a9 (a7 be aJ))))) (a8 24 (a8 23 (ab eW) (ab dW)) (a8 25 (ab (a9 (a7 b7 ap))) (ab (a9 (a7 aM aC)))))))) (a8 39 (a8 32 (a8 29 (a8 27 (ab (aj (a9 (a7 (a7 dC aC) aK)) (a9 (a7 (a7 dC al) aC)))) (a8 28 (ab (a9 (a7 (a7 al cH) aY))) (ab (a9 (a7 (a7 fi b7) aA))))) (a8 30 (ab (a9 (a7 (a7 lw aH) aG))) (a8 31 (ab (a9 (a7 aF av))) (ab (a9 (a7 (a7 (a7 fi b7) av) aA)))))) (a8 35 (a8 33 (ab (a9 (a7 aF aS))) (a8 34 (ab (aj (a9 (a7 bl aM)) (aj (a9 (a7 bP aJ)) (aj bO (aj (a9 (a7 hP aA)) (aj (a9 (a7 (a7 aD cP) aG)) sj)))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-62) 0)) (ai (-256) 2)) (ai (71) 7)) (ai (-9) 8)) (ai (58) 9)) (ai (-56) 10)) (ai (-292) 11)) (ai (-100) 12)) (ai (-75) 13)) (ai (-12) 14)) (ai (208) 16)) (ai (50) 17)))))) (a8 37 (a8 36 (ab (aj (a9 (a7 ba aQ)) (a9 (a7 bm aB)))) (ab (aj (a9 (a7 bV bE)) (a9 (a7 bK bu))))) (a8 38 fW (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 aF bQ) e9) (ai (4) 2)) aM) al) aC)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 aU gS) dH) (ai (-4) 2)) aJ) aL) aX)))))))) (a8 46 (a8 42 (a8 40 (ab (aj (a9 (a7 aD bf)) (a9 (a7 aP a_)))) (a8 41 (ab (aj (a9 (a7 (ao 15) aY)) (a9 (a7 ef aK)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 be bW) dk) dB) aB) cy)) (a9 (a7 (a7 (a7 (a7 (a7 bl bD) cx) dI) aQ) bZ)))))) (a8 44 (a8 43 (ab (aj (a9 fv) (a9 iU))) (ab (aj (a9 (a7 (a7 jm aH) aq)) (a9 (a7 (a7 jp b7) ap))))) (a8 45 (ab (aj cO (a9 iR))) (ab (aj (a9 go) (a9 iV)))))) (a8 49 (a8 47 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 bE a_) jW) aH) aw) aG)) (a9 (a7 (a7 (a7 (a7 (a7 sv bf) (ai (3) 5)) b7) av) aA)))) (a8 48 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-6) 1)) dk) aR) aA) aq) aK)) (a9 (a7 (a7 (a7 (a7 (a7 (ai (6) 1) cx) bj) aG) ap) aY)))) (ab (aj (a9 (a7 aF bx)) (a9 (a7 aU bA)))))) (a8 51 (a8 50 (ab (aj (a9 aR) i1)) (ab (aj (a9 (a7 (a7 bI e9) bx)) (a9 (a7 (a7 bC dH) bA))))) (a8 52 (ab (aj (a9 jm) (a9 jp))) (ab (aj (a9 (a7 cQ aY)) (a9 (a7 dL aK))))))))))
private theorem os (c:Int.Internal.Linear.Context) (h:present c kh):False:=
 sumFalse c kh
  (WD 26 (WD 35 (WS 21 14 0x11c08c4703400c22150100240782983206c181e20a9800505d01e0c00c24804a3b00c27802) (WD 36 (WD 37 (WS 19 18 0x29025090482508c560d004221c0400c078580aa0014290223e03c52068400c1481434024120404c023a800) (WD 38 (WS 17 13 0x1f04c042270100c07868322418420a840508018c809020195009d800) (WD 39 (WD 40 (WD 41 (WS 18 14 0xc8149905002111c040180f25832100c1082a380a1f01e20060080a8e010a800) (WD 42 (WD 43 (WS 13 7 0x41590648304152041010800) (WD 44 (WD 45 (WD 46 (WS 14 8 0x817104820f983c60c982a6099810) (WD 47 (WS 13 14 0x30bc85a42a6131065828413607a03501880a204900c802) (WD 48 (WD 33 (WS 12 2 0x84282a) (WD 33 (WS 15 3 0x210a02a0818) (WD 33 (WS 14 5 0x842813883a20c0806) (WD 33 (WS 14 6 0x210a05a813883a20c0806) (WD 33 (WD 49 (WS 14 6 0x818a04e20e88302098806) (WS 14 4 0x81888424180822)) (WS 19 13 0x1c04201088180f12c190403080058220aa00141f01e320240202854023c800)))))) (WS 22 20 0x3b01812c05e0601717405a1a0160020441c01000603a5480c80c0303200b84282a8b00a076020018078c801c26e0580c00e238011ba000)))) (WS 15 11 0x1016882c085210a020c8417082a1050409040e1000)) (WS 15 10 0x82c105680a82130814081e103020384060800))) (WS 23 18 0x2ac02a04b05032009c3441200042201c04000c07c1a80e86001903202e08005007c0781900e0a30160d10201a002011c020d6800))) (WD 42 (WD 41 (WS 21 15 0xc814a100a80e84c00824002110380800603c0c81b00a0c8080602b02816c0f0a40600102023804) (WD 50 (WS 15 13 0x406430a0613041930284044607880d1018202820490030802) (WD 43 (WS 13 7 0x41590648304152041010800) (WS 15 15 0x4159032185280a84130819082e7050408040e0812101c20304012800)))) (WS 15 6 0x202a104810642058408080c))) (WD 42 (WD 49 (WD 47 (WS 13 14 0x30bc86242a6131065828413607a03501880a204900c802) (WD 43 (WS 13 7 0x41590648304152041010800) (WD 44 (WD 46 (WS 15 13 0x205cc09c6131825203e506440a98141826304040408061800) (WS 22 19 0xc05c1d01612c05e5401883c04e3e0128020441c01000c03e5600c8c802e1220aa2c0281f0080c801c26e0580600e238011ba000)) (WS 15 10 0x82c105680a82130814081e103020384060800)))) (WD 51 (WS 13 5 0x106641920a902080c) (WD 52 (WS 21 19 0x12c1a1a60cda80629c02a06013824098008440e0200180f8d00603202e320141a80906203c3201c1780c1a60384700880800) (WS 17 16 0xc341019b00a8804e1826080e0c050301e080d0c0602028081210070801810041800)))) (WS 15 6 0x202a104810642058408080c))))) (WS 19 14 0x108240084438080180f0a81915030800507c078400c190122101c4401854023c800))) (WS 19 13 0x258340108870100301e048306c055000a0f80f080183202402018540217000))
  h (by decide +kernel)
private def kj:Lean.RArray Formula:=(a8 15 (a8 7 (a8 3 (a8 1 cU (a8 2 (ab (a9 (a7 bx aS))) eU)) (a8 5 (a8 4 (ab (a9 (a7 gm ap))) (ab fN)) (a8 6 (ab (a9 (a7 (a7 dU aT) aC))) (ab (a9 (a7 (a7 dp aZ) aX)))))) (a8 11 (a8 9 (a8 8 dZ (ab (a9 (a7 (a7 (a7 (a7 bx o2) dB) gV) aY)))) (a8 10 hV di)) (a8 13 (a8 12 (ab (a9 (a7 hQ b7))) (ab (a9 (a7 ee aH)))) (a8 14 (ab (a9 (a7 (a7 (a7 (a7 aL aC) eF) aY) aI))) (ab (a9 (a7 aP bQ))))))) (a8 22 (a8 18 (a8 16 (ab (a9 (a7 fv e8))) (a8 17 (ab eW) (ab (a9 (a7 aZ ap))))) (a8 20 (a8 19 (ab bO) (ab (aj (a9 (a7 (a7 (a7 (a7 aR eN) eC) aC) aK)) (a9 (a7 (a7 (a7 eN aS) (ai (4) 12)) aC))))) (a8 21 (ab (a9 (a7 (a7 (a7 uk aH) aS) aC))) (ab (a9 (a7 aF av)))))) (a8 26 (a8 24 (a8 23 (ab (a9 (a7 (a7 (ai (-4) 2) aZ) av))) (ab (a9 (a7 (a7 (a7 ba (ai (4) 2)) aT) aQ)))) (a8 25 (ab (a9 (a7 (a7 aF aJ) aQ))) (ab (aj (a9 (a7 ba aQ)) (a9 (a7 aU aJ)))))) (a8 28 (a8 27 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-62) 0)) (ai (-256) 3)) (ai (71) 6)) (ai (-9) 7)) (ai (58) 8)) (ai (-56) 9)) (ai (-292) 10)) (ai (-100) 11)) (ai (-75) 13)) (ai (-12) 14)) (ai (208) 16)) (ai (50) 17)))) (ab (aj (a9 bM) dN))) (a8 29 ep (ab (aj (a9 fv) (a9 iU))))))))
private theorem ot (c:Int.Internal.Linear.Context) (h:present c kj):False:=
 sumFalse c kj
  (WD 19 (WS 21 18 0x5404c018342a0180480a8550503802406c117f00818003c0801c0e00d09e058380282a0122c8080e6010230046f000) (WD 27 (WS 21 15 0x3600d82c04c008340e0180f00b80c0580f8281d4114d00808003c1e8160c8080da0101500417000) (WD 25 (WS 21 15 0xf00c83006c160260041a0700c00c0580f8289a0101000783d02c1901000c04010018150041b000) (WD 28 (WS 13 4 0x81c2039018808) (WD 29 (WS 19 15 0xb00e8581c1c0323006c020d030160f82808045000786c0c190102101c1602854012d000) (WS 19 16 0x880742c0e0c01b0702601068700c030160f8280804500078040b190101301c16028540126000))))))
  h (by decide +kernel)
private def kk:Lean.RArray Formula:=(a8 42 (a8 21 (a8 10 (a8 5 (a8 2 (a8 1 dM c9) (a8 3 (ab (a9 (a7 aH aB))) (a8 4 fH (ab (a9 (a7 iz aY)))))) (a8 7 (a8 6 (ab (a9 ji)) (ab (a9 (a7 (a7 eJ aM) av)))) (a8 8 (ab (a9 (a7 (a7 e8 aJ) aw))) (a8 9 (ab (a9 (a7 (a7 (a7 (a7 aH ip) cH) ij) aI))) cW)))) (a8 15 (a8 12 (a8 11 ei (ab (a9 (a7 hQ aS)))) (a8 13 (ab (a9 (a7 ee bo))) (a8 14 (ab (a9 (a7 (a7 (a7 (a7 aX av) bZ) aI) b9))) (ab (a9 (a7 (a7 (a7 (a7 aC aw) cy) aN) bt)))))) (a8 18 (a8 16 (ab (a9 (a7 aP bQ))) (a8 17 (ab (a9 (a7 (a7 bQ eH) aq))) (ab (a9 (a7 eH aq))))) (a8 19 (ab (a9 (a7 iL ap))) (a8 20 (ab (a9 (a7 cP aq))) (ab (a9 (a7 iJ ap)))))))) (a8 31 (a8 26 (a8 23 (a8 22 (ab (a9 (a7 (ai (-16) 2) aS))) fb) (a8 24 (ab (a9 (a7 be aS))) (a8 25 (ab eW) (ab eT)))) (a8 28 (a8 27 (ab (a9 (a7 aJ aY))) (ab (a9 (a7 (a7 (a7 aT eM) av) aN)))) (a8 29 (ab (a9 (a7 (a7 (a7 aZ gT) aw) aI))) (a8 30 (ab (a9 (a7 (a7 (a7 aB cw) ij) aI))) (ab (a9 (a7 (a7 (a7 (a7 (a7 aF dC) io) (ai (5) 12)) (ai (4) 14)) (ai (-5) 18)))))))) (a8 36 (a8 33 (a8 32 (ab (a9 (a7 (a7 fi aJ) ap))) (ab (a9 (a7 (a7 lw aM) aq)))) (a8 34 (ab (a9 (a7 aF aG))) (a8 35 (ab (a9 (a7 (a7 (a7 fi aJ) aG) ap))) (ab (a9 (a7 aF al)))))) (a8 39 (a8 37 (ab (aj (a9 (a7 (a7 ak cP) aq)) (a9 (a7 aP al)))) (a8 38 (ab (aj (a9 (a7 bl bo)) (aj (a9 (a7 bP aS)) (aj cO (aj (a9 (a7 hP ap)) (aj (a9 (a7 (a7 aD cP) aq)) o6)))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-62) 0)) (ai (-256) 2)) (ai (71) 8)) (ai (-9) 9)) (ai (58) 10)) (ai (-56) 11)) (ai (-292) 12)) (ai (-100) 13)) (ai (-75) 14)) (ai (-12) 15)) (ai (208) 17)) (ai (50) 18)))))) (a8 40 (ab (aj (a9 aR) i1)) (a8 41 (ab (aj (a9 (a7 bl aI)) (a9 (a7 be aN)))) (ab (aj (a9 (a7 aP ap)) (a9 (a7 aD aq)))))))))) (a8 63 (a8 52 (a8 47 (a8 44 (a8 43 fW (ab (aj (a9 (a7 aD bf)) (a9 (a7 aP a_))))) (a8 45 (ab (aj (a9 (a7 bl aw)) (a9 (a7 be av)))) (a8 46 i3 (ab (aj (a9 jm) (a9 jp)))))) (a8 49 (a8 48 i4 (ab (aj (a9 (a7 ba aX)) (a9 (a7 bm aC))))) (a8 50 (ab (aj (a9 (a7 cj aX)) (a9 (a7 cT aC)))) (a8 51 (ab (aj (a9 (a7 aD aA)) (a9 (a7 aP aG)))) (ab (aj (a9 fv) (a9 iU))))))) (a8 57 (a8 54 (a8 53 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 iO (ai (-7) 1)) (ai (4) 2)) aH) eC) av)) (a9 (a7 (a7 (a7 (a7 (a7 gS (ai (7) 1)) (ai (-4) 2)) b7) il) aw)))) (ab (aj fN (a9 iT)))) (a8 55 (ab (aj (a9 bM) dN)) (a8 56 (ab (aj (a9 (a7 cQ aw)) (a9 (a7 dL av)))) (ab (aj (a9 (a7 aU bf)) (a9 (a7 aF a_))))))) (a8 60 (a8 58 (ab (aj (a9 (a7 bI bx)) (a9 (a7 bC bA)))) (a8 59 (ab (aj (a9 (a7 bI bE)) (a9 (a7 bC bu)))) (ab (aj (a9 (a7 fo aX)) (a9 (a7 hT aC)))))) (a8 61 (ab (aj cq (a9 lZ))) (a8 62 (ab (aj (a9 iK) (a9 iQ))) (ab (aj (a9 (a7 cQ ap)) (a9 (a7 dL aq))))))))) (a8 73 (a8 68 (a8 65 (a8 64 (ab (aj (a9 (a7 jS ap)) (a9 (a7 (aW (ao 17)) aq)))) (ab (aj (a9 (a7 (ao 30) aI)) (a9 (a7 (aW (ao 31)) aN))))) (a8 66 (ab (aj (a9 (a7 (ao 15) aX)) (a9 (a7 ef aC)))) (a8 67 (ab (aj (a9 (a7 ba bW)) (a9 (a7 bm bD)))) (ab (aj (a9 (a7 hO bE)) (a9 (a7 bP bu))))))) (a8 70 (a8 69 (ab (aj (a9 (a7 (a7 (aW (ao 13)) aR) aq)) (a9 (a7 (a7 gl bj) ap)))) (ab (aj (a9 (a7 bm bj)) (a9 (a7 ba aR))))) (a8 71 dQ (a8 72 (ab (aj (a9 (a7 (ao 26) aX)) (a9 (a7 (aW (ao 27)) aC)))) (ab (aj (a9 (a7 (ao 40) bo)) (a9 (a7 (aW (ao 41)) aS)))))))) (a8 78 (a8 75 (a8 74 (ab (aj (a9 (a7 aF bx)) (a9 (a7 aU bA)))) (ab (aj (a9 (a7 bI aX)) (a9 (a7 bC aC))))) (a8 76 bB (a8 77 (ab (aj (a9 (a7 bI aw)) (a9 (a7 bC av)))) (ab (aj (a9 (a7 aF bE)) (a9 (a7 aU bu))))))) (a8 81 (a8 79 (ab (aj (a9 (a7 (a7 (a7 aP (ai (3) 5)) aq) aI)) (a9 (a7 (a7 (a7 aD jW) ap) aN)))) (a8 80 (ab (aj (a9 (a7 eh aR)) (a9 (a7 a_ bj)))) (ab (aj gp (a9 jr))))) (a8 82 (ab (aj (a9 (a7 (a7 (a7 (a7 aF bj) aw) cy) aN)) (a9 (a7 (a7 (a7 (a7 aU aR) av) bZ) aI)))) (a8 83 (ab (aj (a9 (a7 bl bx)) (a9 (a7 be bA)))) (ab (aj (a9 (a7 bl aX)) (a9 (a7 be aC)))))))))))
private theorem ou (c:Int.Internal.Linear.Context) (h:present c kk):False:=
 sumFalse c kk
  (WD 39 (WD 40 (WS 19 15 0x9614004261c0460c084960d8241a3602e800587c078400c25812320200201854023c800) (WD 41 (WS 19 17 0x360523c0a002130e023060421506c120d200161f01e3603420060d80a0a8124d020da01818011e800) (WD 42 (WS 13 3 0x41510a4824) (WD 43 (WS 14 6 0x815a04e210083420a0806) (WD 44 (WD 45 (WS 16 12 0x185a2858804e1836302e2028101a10141812081020060802) (WD 46 (WD 47 (WS 16 14 0x285e505c804e1836302e2028101a101418120810280e180838060802) (WD 48 (WS 21 18 0x1310c00485e1f02a0021303808c060421a81b03e0c8aa05c4002c0f81003e07010030350122ec0821a0232900c3a002) (WS 21 18 0xab0c00485e6b42d0221623809c0084c0e0230181081506c4002c2381407c078470340801811c0a02a048d001023804))) (WS 13 5 0x105c42c20d1018806))) (WD 46 (WS 13 4 0x82e216101c80a) (WD 49 (WD 47 (WD 50 (WS 20 20 0x270641485e2805cb40563e0540084c1c0462d0440a8364002c1f0200701a08018070140a8121c8101400c0a0060700435800) (WD 51 (WD 52 (WS 17 13 0x1f068683318190d0b0084ce023120d04059d018c8080201a90049000) (WD 53 (WS 23 19 0x12c1a8228346b106600c0c831c1704202c0c80540010980701182581c0680340640643280b03201003201c16603018e030344020b3800) (WS 20 16 0xc06a14068280549004e0c0360b82e2802c24028140200801a0c816080140401010006100040c000))) (WS 20 20 0xc00660185e180563e054dc04e0084c1c04606044168364002c370281f0200f01a100160f01416812208101a006030042d800))) (WD 52 (WS 21 19 0x6401a1100bc1b8624d82e0181500d0996c0462702102e0d8030642002c01810006072c40300b812a90081360322900454000) (WS 18 17 0x180682e179705ca01387836c00b0a02860078501a3c05850141e04828102e030a006560113000))) (WS 20 18 0x3c062d804e0084c1c046060420a836048344002c360281f01e1b01a080181b0140a81208810418081b0049f000)))))))) (WD 36 (WD 37 (WS 12 2 0x84a82e) (WD 37 (WD 51 (WS 15 3 0x101984250818) (WD 54 (WS 13 3 0x41b10cc82c) (WD 45 (WD 55 (WS 16 8 0x186e085a8066083a0836101608122006) (WD 57 (WD 47 (WD 58 (WS 13 4 0x83a21790dc80e) (WD 52 (WS 20 19 0xf80684f074140722006c0404ce004630042078364b8340a0240501ad90180501407812ca8102780c35806a680240800) (WD 59 (WS 18 14 0x1c1d88068241d2006c0e0d848342007870160e0483810120312806120101000) (WS 23 18 0x9343b10806818e0bcc281ca9003600104c07008c0301084841b0d003430a0485180786140d0e7016185028242048a78021e5000)))) (WD 59 (WD 61 (WD 62 (WD 52 (WS 20 17 0x9b0681a07c1685e1406ced0660284c8c0461e042138360d01a6a0180d0141381283810060066d00219800) (WS 16 14 0x2868207ca06c68661836281e101a3016101418120810200620041800)) (WS 17 10 0xa0f9007a143b0417810dc285a041e0a0c850382018)) (WS 21 15 0x5c01e8960ec0485e14c2d2001b0010981c046030210960d83e03c2e01612c090fa0412400c1b002)) (WD 60 (WS 20 17 0x26078280760485e5c0728006c0084c1c046060420e8362e0241f01e1701a170140e81210810130044d800) (WS 20 17 0x2e8780c0728006c0084c1c046060420a03a0e83604834060241f01e0301a030140e8121a810090042f800)))) (WD 61 (WS 24 17 0xd4007a4b007230006c00304c0a804602404203e83c08983a09803412c03219e0220ba02012c01c1a801804e0060d50040d5000) (WD 63 (WD 64 (WS 21 15 0x96202e00f48006c004260701180c084258360241a07c0785c02c258120c808002018150083c800) (WD 65 (WS 14 6 0x420888061688108018802) (WD 66 (WD 67 (WD 47 (WD 68 (WS 14 3 0x208861f8828) (WS 17 12 0x20440c178c10c1882c03d04120306c181a180b060503024300e)) (WD 68 (WS 14 3 0x208861f8828) (WD 60 (WD 69 (WS 13 3 0x6229110848) (WS 20 18 0x7d08ad00787d0880905e88084a28820104c380460c0420c8368002c3e01e3e81a210183e8140c81247004dd000)) (WS 14 7 0x20788218880216883a403900a)))) (WS 20 14 0x4b086a80840084c1c046060422a0344002c1f01e1d018190102580c260060a8043c800)) (WS 20 17 0xc00841e07e0084c1c0460604216836048344002c1f01e0f01a100160f01416812208101e806030042d800)))) (WD 66 (WS 24 16 0xbc008425807e00304c0a804602404203e83c08983a09803412c03218002c0ba01e12c01c1a801804e0060d50040d5000) (WD 70 (WS 13 3 0x423110882c) (WD 71 (WS 20 14 0x608e8008c0084c1c046060420b83a0e836048341f01e0e8121c0103a806078042b000) (WD 72 (WS 20 14 0x2a0904b08e0104c380460c0422583a090348002c3e01e100180c810010063a8049e800) (WS 19 15 0x1024004261c0460c084320e8641b04834800587c078400c0c81232020ca018540230000))))))))) (WD 61 (WS 20 15 0x2007a3005a8006c0084c1c046060420c83a0c836048341f01e040180c81219010328060a804) (WD 69 (WD 66 (WS 22 17 0x2a0084960228cc85a2581200204c1c0118180421c20e81203412c0c90002c1f00784b01c1d00603e8104b80184f804) (WS 19 15 0x80211802d0084c3808c18108641d0c83609069000b0f80f04018190246404194030a804)) (WS 20 18 0x7808ac007a2d85a0084c1c0460604216836048344002c1e0281f01e0f01a100160f01416812208101e80603004)))))) (WD 37 (WS 14 3 0x84a212204e) (WD 37 (WS 12 2 0x84a848) (WD 37 (WD 73 (WS 14 4 0x424884a8138824) (WD 51 (WD 52 (WD 47 (WS 21 18 0x8b0bc1b868ff43301c248c10958204e004260701180c0840f03c3401a0c80c812058038201900e1640601000808000) (WD 60 (WS 21 17 0x680781142f06e1a3fd0ccc8092004260701180c0840f03c190190240b0c1044038201900e1640601000808000) (WS 21 18 0x1b50f04f868dd43325c248410948204e014262301183c0845103a0b41a0d80c9420584b8201b00e244060c4020c4000))) (WD 49 (WD 45 (WS 17 12 0x182d0c18a00ccc092041e020e82068303230110c07040303006) (WD 50 (WD 56 (WS 17 12 0xc0380c18a00cc6040041e020e8e0683032180e080606010c006) (WD 47 (WD 74 (WS 17 12 0x184a40198c095804e041e020e820683032180e0806060106006) (WS 23 17 0x12c09410c0bcba01c04b03231305ab000cc5d0248018260a80461740880320f02bc1d18002c174040380060890040d5004)) (WS 24 18 0x9805e11f05abc006617409219e04a67804e00304c0a804602404203e83c08983a12c03218002c0ba02012c01c1a801804a0080d5004))) (WD 74 (WS 17 12 0x184a40198c095804e041e020e820683032180e0806060106006) (WS 22 17 0x678940481911285aee0198ba092006130540460380f03383a0a60d02e8323000b05d0200ba0708f0181020206a804)))) (WD 75 (WS 24 17 0x19e096bc00664b009200304c0a804602404203e83c08983a09803412c03218002c25802012c01c1a801804e0060d50040d5000) (WD 50 (WD 56 (WS 24 17 0x9600700ba096bc006600304c0a804602404427c04003e83c08983a2f003412c03218002c12c01c1a80182a60060d50040d5000) (WD 47 (WD 76 (WS 15 11 0x426082f407020c821888220836205c206840a0812) (WS 20 17 0xc8989585ec80702c0641f0964b062a80660084c1c04632044680344002c1901a1d01819014238046e800)) (WD 76 (WS 21 15 0x434260090bc1f096190310021303808c060423741d1560d92c05c4002c0400c15604aa400c23804) (WD 60 (WD 53 (WS 22 15 0x1906a1a01e03e8980121781f0960c818a380660021301c046018108190381000b04f01808e0106e800) (WS 24 15 0x5786a3a80780a585e1170961c206284006600484c0fc04603604203e83c05783624002c15001813f8042aa000)) (WS 21 18 0x1880f00485e1f434782199761240684a0d0270021303808c060422581d0c80c97a0585d8201900e074060c400862000))))) (WD 76 (WS 21 18 0x1dc13006064114310f8248010981c0463741d1180d8090680f8323b8171000b03e0400f81c0400c11804aad00c23804) (WD 60 (WD 53 (WS 22 15 0x1906a18e1e03e8980181901f0960c818a380660021301c0460640e0048341000b04f01808e0106e800) (WD 46 (WS 22 16 0x52c170a006ab601e02a0643642595e062be01980384c3101184303c2800d9c002c25c060a580e3e2011b6800) (WS 22 15 0xb305c018190670960c818848068ac01980084c0701180503c1a00d0d002c0c40605980c1ae0109d800))) (WS 21 17 0xc8878030321762587d0d1e086632025640138010981c0462581d0120d064064bd02c1900e074060c400862000))))))) (WD 52 (WS 19 15 0x1741a208330184ca808c48108341d068361b068180b2500c06812960206e019ec0114800) (WD 54 (WS 13 3 0x41b10cc82c) (WD 55 (WS 22 15 0x9006e2001b2e00660021301c0460181083c83a0f20d80483407c0785c0160f2048190103ca0180a804) (WD 58 (WD 59 (WD 45 (WD 62 (WS 20 14 0x1007cb806c140680c0360682a1401e0801a11816080140c0120401010006100040c000) (WD 61 (WS 17 11 0x401e8a0f8285a143b081d030dc083c14190a0704030100e) (WS 16 12 0x807a185a107610740836101608120810080e080a20060802))) (WS 20 15 0x2e05a0c0748006c0084c1c046060420e83a0e8361f01e0e812190100600e0180a360060a804)) (WS 20 15 0x32076700748006c0084c1c046060422783a0e8361f01e0e8123800e3380a360062380447000)) (WD 61 (WS 14 10 0xe1e907481b086820d081e20308062010800) (WD 69 (WD 70 (WS 25 17 0x178008c4b004509601280060980a804601202100fa0f011307409803409601935000b017403c12c01c0d400c01380181aa0080d5000) (WD 71 (WS 20 14 0x608e8008c0084c1c046060420b83a0e836048341f01e0e8121c0103a806078042b000) (WD 72 (WS 20 14 0x2a0904b08e0104c380460c0422583a090348002c3e01e100180c810010063a8049e800) (WS 19 15 0x1024004261c0460c084320e8641b04834800587c078400c0c81232020ca018540230000)))) (WD 64 (WS 21 15 0x96203600f40084c0e0230181084b06c048342001607c0785c02c258120c808002018150083c800) (WD 66 (WD 67 (WD 65 (WD 45 (WS 14 6 0x616908222008108018802) (WS 23 19 0x36a168168432a008a9300f400a1304602301e0420fc06c5000b05401409b01e0a80341ac0582a00a07e01214e02005a0384a00300a804)) (WD 60 (WS 21 19 0x1a01e0a71040908610042430228010981c046030210220d880058430280f80f086068180302181404409012038470086e800) (WS 16 12 0x387820861880808a2028101a10140810100e100a18080802))) (WS 20 14 0x4b086a80840084c1c046060422a0344002c1f01e1d018190102580c260060a8043c800)) (WS 20 18 0xc00847808a0084c1c0460604216836048344002c1e0281f01e0f01a100160f01416812208101e806030042d800))))))))))) (WD 43 (WD 73 (WD 77 (WS 15 12 0x6134c24b02b1840107420d88171824102460384042806) (WD 51 (WD 74 (WD 45 (WS 15 12 0x30b4625084d4056208060d0419081c10202031c030802) (WS 20 14 0x3c85aa80664b09a1c04a0084c060422a0344002c1f01e1d018190102580c260060a804)) (WS 21 19 0x12c251500cc1909a89049570158380940084c0302115c100d00684002c4481207c078320341d0180c80a032030470086e800)) (WS 20 18 0xc00663c0921c04a0084c0604216836048344002c1e0241f01e0f01a100160f01416812208101e806030042d800))) (WD 76 (WS 21 18 0x152130c80920e0250021300c0846e83a11c1b0120d06406440030150171000b08a0441f0201900e08e04aad00c23804) (WD 51 (WS 26 17 0x24e00660138260e1009207e012800904c01b01080c883c056e0e81e20340e100c848002c136808822e0200e1007052c01809fc01027f000) (WD 54 (WS 13 3 0x41b10cc82c) (WD 68 (WD 63 (WS 14 3 0x187e8220828) (WD 67 (WD 66 (WS 22 17 0x320084130218c807e0e01280104c0301080e83c1360e8640322000b03e01e190070740180980386600611c01047000) (WS 22 16 0xc80211200860701280084c0181083c83a0f20d84002c07c0785c0160f2048190102400388b80a3b80180a804)) (WS 19 16 0x1810c70128042606042150742a0d8541a4002c3e03c200605409190100c018c2018540232000))) (WD 61 (WS 20 15 0x2007a8006c1c04a0084c060420c83a0c836048341f01e040180c81219010328060a80430000) (WD 69 (WS 13 3 0x6229110848) (WS 20 18 0x1e08a8007a1e0888006c1c04a0084c0604216836048341f01e0f01a100160f01416812208101e806030042d800)))))))) (WD 76 (WS 20 18 0x85898a80561c04a0084c060442403e2783a47036400307102e4002c1f01e1501a1501447012238102580ac4006) (WD 77 (WS 13 4 0x84d226101c80a) (WD 51 (WS 20 17 0xa80664b09a980561c04a260489804e0084c060442003e040344002c1f01e1d018190102580c0a8043c800) (WS 20 18 0xc0066780561c04a0084c060441803e168364002c1f01e0f01a100160f01416812208101980a1a006030042d800)))))))))) (WD 49 (WD 60 (WD 48 (WS 15 12 0x50c1013841b0832205c409840e08122020c0238031002) (WD 51 (WD 45 (WD 73 (WD 76 (WS 15 12 0x51310248c2d1836605c809080d1014302420410030802) (WD 43 (WD 37 (WS 12 2 0x84a82e) (WD 37 (WS 15 3 0x212a0330818) (WD 37 (WS 14 5 0x84a815884020d0806) (WD 37 (WD 79 (WS 14 5 0x209e212884020d0806) (WS 14 5 0x209e81590922098824)) (WD 37 (WS 14 4 0x21290928138824) (WD 74 (WS 15 11 0x625202b089830b4410081a0832103820418030802) (WS 20 17 0x4b0941c04a0c89864092a8066638780084c06042048344002c320241f01e1901a1d01819014238046e800))))))) (WD 46 (WD 47 (WS 16 14 0x485e505c8056185a203e1836302e101a101418120810280e20060802) (WD 77 (WS 13 4 0x84d226101c80a) (WD 80 (WS 14 4 0x428204e2098824) (WD 74 (WS 20 19 0x258943e0a06409a3085e18056a80661c0480084c060440c8324002c1f0200c81c1d018258103200c2e0060200221800) (WS 20 19 0x4b0941909a4405642092a8066680781c0480084c060440b03e4002c210241f01e1901a1d018190140c80c238046e800))))) (WS 20 17 0x4b05ca8056a8066040781c048a804e0084c060442403e4002c2a0261f01e1d018190102580c0a8043c800)))) (WS 17 12 0x60490c16a00cc3062041e020e82068303230110c07040303006)) (WD 74 (WD 37 (WS 12 2 0x84a82e) (WD 37 (WS 15 3 0x212a0330818) (WD 37 (WS 14 3 0x84a8138826) (WD 73 (WD 77 (WD 81 (WS 16 10 0x80a26060083a2026701a70140810200860060802) (WD 37 (WS 16 10 0x84a20a2809a70922036402e38242012400e400a) (WD 37 (WS 14 4 0x21290928138824) (WD 43 (WS 15 12 0xc0acc2698491840107420d88171824102460384042806) (WS 19 20 0x300ac70128f04d480924f0b40213030221f8365405d000b120121f01e2a03420060a80a1f812470203c038840526006))))) (WD 80 (WS 14 4 0x428204e2098824) (WD 43 (WD 79 (WD 37 (WS 14 5 0x84a827884020d0806) (WD 37 (WS 14 4 0x21290928138824) (WS 20 15 0x1c04a4b09a3c85aa80660084c060422a0344002c1f0241f0201d018190102580c260060a804))) (WS 14 5 0x209e81590922098824)) (WS 23 20 0xa180ac8b82811a84d20a85a7b00cc3f01200242603604421a07c0840d92001611702002c03430c0600b00a0210121d802046a03004003053804)))) (WS 20 17 0xea0924f894a80661c0480084c060423003a048343a8324002c560221f0203a81c1d0182381008808f3006))))) (WS 23 14 0x9604a20105ab000cc3781e05402400304c0480840320f02bc1d0340343000582e80787000c0d5004))) (WS 21 15 0x6c0198960c41c048004260181084b06c048342001607c0785c02c258121f4080a60218000c1b002))) (WS 15 12 0xe0f0a18a0270836106440b8813081c102440418041002)) (WD 56 (WD 70 (WD 51 (WS 24 17 0xbc00669600700a804800304c02404225804003e83c08983a2f003412c03218002c0ba01e12c01c1a80182a60060d50040d5000) (WD 54 (WS 13 3 0x41b10cc82c) (WD 55 (WS 23 14 0x4803764006c0380900021300302103c83a07906c0120d02e01501f01e0790240640407940300a804) (WD 61 (WS 20 13 0xe807a2586e8006c1c0480084c06042048341f01e1d01819010008060a8043c800) (WD 63 (WD 65 (WS 23 15 0x57c20b2803d40006c1c00900101301802102983a1b206c0900d07c00f0ca0161b20245de041b400305b802) (WD 68 (WS 14 3 0x208861f8828) (WD 60 (WD 67 (WD 79 (WD 69 (WS 16 13 0x208a409e208620880882807a10400836081a101608140812100e) (WS 19 19 0x11c2288843680788e11156208e0240084c0c0842a0da00161f01e47034200611c0a0a8121101c100291c026e800)) (WD 75 (WD 82 (WS 21 20 0x7d0520c0279a00f0a2882880460e0120020980c0440641b4200b01804c7d0241f00f0fa068420303e8140640900c0288e008dd000) (WS 13 4 0x85222590fc820)) (WS 20 17 0x3e0963009e0c082380480104c0c0440183c1683a180368002c0c02610018180122c0103a0061b00467000))) (WS 21 14 0x9610d5008c0e0240021300c0842a0347401607c0783a0301901012c06098018150083c800)) (WS 19 15 0xca1e1003d1c0480109818108641d0c83609069000b0f80f040181902464040540230000)))) (WS 25 16 0x12c03f5e0023015009000304c01202100fa0f011307409803409601935000b017403c12c01c0d400c01380181aa0080d5000)))))) (WS 19 15 0x100230e0240084c0c084320e8641b04834400587c078200c0c81232020ca018540230000)) (WD 77 (WS 22 16 0x868268320620701200084c0181086e83a1560d89602e1000b01f01e020060558124340390880a54801823804) (WD 54 (WD 43 (WD 73 (WS 21 19 0x44824ab80ad5006c0c84d12c188380900084c0302115c100d0068e802c4481207c078320341d0180c80a032030470086e800) (WD 53 (WS 23 19 0xae1a8250496c006c18e13407e1880e02400084c00c0840ae0e03401a0128327400580180880f81001281c0e803018e03011c0206e800) (WD 47 (WS 25 19 0xc1a1780c80d422e092a9803603601c02a30c40fc04800242600d81100af0780640361d401a01c20c99b005811702003840e066c06027f00822d000) (WD 60 (WS 25 18 0x4100f00ce85e09b04942c01b019c1340ac862046024000a13003c08402883c026c1926600b013604004d81c09980c019c03016300815e000) (WS 23 18 0xa403c0f80920d00ad5001b03802400204c0300840681003841d02c034096064e800b03e01004b01c0e80300fa04027c020cc800))))) (WD 80 (WS 21 19 0x388280600ad1006c514310e0120020980c0440641b4200b0e20483e01e1f40d0840607d0280c812018053400208e009ad000) (WD 75 (WD 37 (WS 12 2 0x84a82e) (WD 37 (WS 16 4 0x84a806c402c0818) (WD 37 (WS 13 4 0x425225a140820) (WD 37 (WD 78 (WD 60 (WS 23 21 0x1a00782ac13800e2587f8505180564d01341c01200102601804425c07c0a80d86401910002c20104c1fe0806400e0200180540244d0030470021ba000) (WD 83 (WS 15 12 0x414c81e104e08962141026901a2032304c208100e200c) (WS 21 18 0x9614cc8056a8036064268380900084c030220b00f9d00581f01e0c80d074060320280c80c108051a002047008d6800))) (WS 23 18 0x4d04e07384a0f40ad5001b0470310700480040980601100341f3a002c0f803c2580683a00c0960140d0020032028130020ea000)) (WD 37 (WS 14 5 0x84a815a04e20f880a) (WS 21 18 0x380940c0a00c02b5401b01613420062004260181102007404034740160180803203c1d01804808016030350084c800)))))) (WS 21 18 0x3e12c18056a803600c268540c41c0480042601811021074e802c0180d074060060280581000c060400203c00863000)))) (WS 21 17 0x18006c3c03807012001098060440c01f05a0d8200541f01e0780d03c0502d024208100cc05068018060082d800)))))))
  h (by decide +kernel)
theorem kLP
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (hp:HPass g u n ht)
 (hh3:g=0->u%4=3-> -1<=ht)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0->0<n->4*((e+n)/4)-e<=tw) :
 0<=100*k+75*r-52*e-50*w-58*g+292*i-71*b-208*v+31*(2*D)+16*(g-g%16)+56*ht+61*(if 0<g then e else 0)+12*tw:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩:=hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=r:=by clear * - rn;omega
  have f10:0<=i+k:=by clear * - ki;omega
  have f11:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f13:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f14:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f15:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f16:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f17:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f18:0<=1+D:=by clear * - lo;omega
  have f19:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f20:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f21:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f22:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f23:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f24:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear * - sh;omega
  have f25:0<=g:=by clear * - g0;omega
  have f26:0<=(-g):=by clear * - g0;omega
  have f27:0<=i+r+(-w):=by clear * - wi;omega
  have f28:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f29:(0<=(-v)\/0<=(-w)):=by clear * - z3 ii vn iv;omega
  have f30:(0<=(-r)\/(0<=(-2)+r\/(0<=(-w)\/0<=(-2)+w))):=by clear * - sm;first|omega|(by_contra! tmp;have a0:=sm (by omega) (by omega);omega)
  have f31:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f32:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f33:0<=2+tw:=by clear * - tl;omega
  have f34:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have f35:0<=2+ht:=by clear * - hl;omega
  have f36:(0<=(-1)+(-4)*(u/4)+u\/0<=ht):=by clear * - h0 g0;first|omega|(by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f37:(0<=2+(4)*(u/4)+(-u)\/0<=1+ht):=by clear * - hh3 g0;first|omega|(by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f38:0<=(-1)+(-62)*D+(-256)*(g/16)+(71)*b+(52)*e+(58)*g+(-56)*ht+(-292)*i+(-100)*k+(-75)*r+(-12)*tw+(208)*v+(50)*w:=by clear * - bad g0;omega
  have f39:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f40:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f41:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f42:(0<=(u/4)+(-(z/8))+(-i)\/0<=(-1)+(-(u/4))+(z/8)+i):=by clear * -;omega
  have f43:(0<=((e-u)/4)+(u/4)\/0<=(-1)+(-((e-u)/4))+(-(u/4))):=by clear * -;omega
  have f44:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f45:(0<=(-w)\/0<=(-1)+w):=by clear * -;omega
  have f46:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f47:(0<=(-1)+(-(u/4))+(z/8)\/0<=(u/4)+(-(z/8))):=by clear * -;omega
  have f48:(0<=((r-e)/2)+(2)*((e-u)/4)+(u/2)\/0<=(-1)+(-((r-e)/2))+(-2)*((e-u)/4)+(-(u/2))):=by clear * -;omega
  have f49:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  exact oq (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/8))) (.branch 3 (.leaf (g/16)) (.branch 4 (.leaf ((r-e)/2)) (.leaf ((e-u)/4))))) (.branch 7 (.branch 6 (.leaf (u/4)) (.leaf (u/2))) (.branch 8 (.leaf (z/8)) (.branch 9 (.leaf a) (.leaf b))))) (.branch 15 (.branch 12 (.branch 11 (.leaf e) (.leaf g)) (.branch 13 (.leaf ht) (.branch 14 (.leaf i) (.leaf k)))) (.branch 18 (.branch 16 (.leaf r) (.branch 17 (.leaf tw) (.leaf u))) (.branch 19 (.leaf v) (.branch 20 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨f37,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f19:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f20:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f21:0<=(-8)+g:=by clear * - ge gd;omega
  have f22:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f23:0<=(-z):=by clear * - zz;omega
  have f24:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f25:0<=(-g)+r:=by clear * - far;omega
  have f26:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have f27:0<=i+(2)*r+(-w):=by clear * - far;omega
  have f28:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f29:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f30:0<=2+tw:=by clear * - tl;omega
  have f31:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have f32:0<=2+ht:=by clear * - hl;omega
  have f33:(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear * - hs;first|omega|(by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f34:0<=(-1)+(-62)*D+(-256)*(g/16)+(71)*b+(-9)*e+(58)*g+(-56)*ht+(-292)*i+(-100)*k+(-75)*r+(-12)*tw+(208)*v+(50)*w:=by clear * - bad ge;omega
  have f35:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have f36:(0<=4+(-((r-e)/2))\/0<=(-5)+((r-e)/2)):=by clear * -;omega
  have f37:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f38:(0<=2+D+(-2)*(g/8)+(4)*(g/16)+(-g)+i+r\/0<=(-3)+(-D)+(2)*(g/8)+(-4)*(g/16)+g+(-i)+(-r)):=by clear * -;omega
  have f39:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have f40:(0<=15+(-w)\/0<=(-16)+w):=by clear * -;omega
  have f41:(0<=(-8)+(-(g/8))+(2)*(g/16)+(2)*i+k+(-2)*v\/0<=7+(g/8)+(-2)*(g/16)+(-2)*i+(-k)+(2)*v):=by clear * -;omega
  have f42:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f43:(0<=3+(-((r-e)/2))+(-e)+v\/0<=(-4)+((r-e)/2)+e+(-v)):=by clear * -;omega
  have f44:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f45:(0<=1+(-(u/4))\/0<=(-2)+(u/4)):=by clear * -;omega
  have f46:(0<=(-((r-e)/2))+((e-u)/4)+(-3)*(u/4)+(-e)+(-tw)+u\/0<=(-1)+((r-e)/2)+(-((e-u)/4))+(3)*(u/4)+e+tw+(-u)):=by clear * -;omega
  have f47:(0<=(-1)+(-6)*(g/8)+(2)*(g/16)+(-(u/4))+(-u)+v+w\/0<=(6)*(g/8)+(-2)*(g/16)+(u/4)+u+(-v)+(-w)):=by clear * -;omega
  have f48:(0<=2+(-(u/2))\/0<=(-3)+(u/2)):=by clear * -;omega
  have f49:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have f50:(0<=5+(-2)*(g/8)+(-(u/2))\/0<=(-6)+(2)*(g/8)+(u/2)):=by clear * -;omega
  have f51:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f52:(0<=10+(-w)\/0<=(-11)+w):=by clear * -;omega
  exact os (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/8))) (.branch 3 (.leaf (g/16)) (.leaf ((r-e)/2)))) (.branch 6 (.branch 5 (.leaf ((e-u)/4)) (.leaf (u/4))) (.branch 7 (.leaf (u/2)) (.branch 8 (.leaf b) (.leaf e))))) (.branch 14 (.branch 11 (.branch 10 (.leaf g) (.leaf ht)) (.branch 12 (.leaf i) (.branch 13 (.leaf k) (.leaf r)))) (.branch 16 (.branch 15 (.leaf tw) (.leaf u)) (.branch 17 (.leaf v) (.branch 18 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have tn:=tn (by omega) (by omega)
  simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=1+D:=by clear * - lo;omega
  have f15:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f16:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f17:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f18:0<=(-u):=by clear * - near;omega
  have f19:(0<=(-a)+(-2)*g+(2)*n+r+w\/0<=(-2)*g+i+(4)*n+r):=by clear * - near;omega
  have f20:0<=(2)*D+(-g)+i+r:=by clear * - near;omega
  have f21:0<=2+tw:=by clear * - tl;omega
  have f22:0<=(-4)*((e+n)/4)+e+tw:=by clear * - tn;omega
  have f23:0<=3+(4)*((e+n)/4)+(-e)+(-n):=by clear * - tn;omega
  have f24:0<=2+ht+(-n):=by clear * - hn;omega
  have f25:(0<=3+(-n)\/0<=(-3)+ht):=by clear * - hn;omega
  have f26:0<=(-1)+(-62)*D+(-256)*(g/16)+(71)*b+(-9)*e+(58)*g+(-56)*ht+(-292)*i+(-100)*k+(-75)*r+(-12)*tw+(208)*v+(50)*w:=by clear * - bad ge;omega
  have f27:(0<=(-((e+n)/4))\/0<=(-1)+((e+n)/4)):=by clear * -;omega
  have f28:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f29:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  exact ot (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/8))) (.branch 3 (.leaf ((e+n)/4)) (.leaf (g/16)))) (.branch 6 (.branch 5 (.leaf ((r-e)/2)) (.leaf a)) (.branch 7 (.leaf b) (.branch 8 (.leaf e) (.leaf g))))) (.branch 14 (.branch 11 (.branch 10 (.leaf ht) (.leaf i)) (.branch 12 (.leaf k) (.branch 13 (.leaf n) (.leaf r)))) (.branch 16 (.branch 15 (.leaf tw) (.leaf u)) (.branch 17 (.leaf v) (.branch 18 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f16,f17⟩⟩,⟨⟨f18,f19⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f22,f23⟩,⟨f24,f25⟩⟩,⟨⟨f26,f27⟩,⟨f28,f29⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f18:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f19:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f20:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f21:0<=(-16)*(g/16)+g:=by clear * -;omega
  have f22:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f23:0<=(-8)+g:=by clear * - ge gd;omega
  have f24:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f25:0<=(-z):=by clear * - zz;omega
  have f26:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f27:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f28:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f29:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f30:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f31:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f32:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f33:0<=2+tw:=by clear * - tl;omega
  have f34:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have f35:0<=2+ht:=by clear * - hl;omega
  have f36:(0<=(-1)+(-4)*(u/4)+u\/0<=1+ht):=by clear * - h1;first|omega|(by_contra! tmp;have a0:=h1 (by omega);omega)
  have f37:(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear * - hs;first|omega|(by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f38:0<=(-1)+(-62)*D+(-256)*(g/16)+(71)*b+(-9)*e+(58)*g+(-56)*ht+(-292)*i+(-100)*k+(-75)*r+(-12)*tw+(208)*v+(50)*w:=by clear * - bad ge;omega
  have f39:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have f40:(0<=7+(-w)\/0<=(-8)+w):=by clear * -;omega
  have f41:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have f42:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f43:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have f44:(0<=7+(-r)\/0<=(-8)+r):=by clear * -;omega
  have f45:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f46:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f47:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f48:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have f49:(0<=6+(-k)\/0<=(-7)+k):=by clear * -;omega
  have f50:(0<=(-2)+(-tw)\/0<=1+tw):=by clear * -;omega
  have f51:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f52:(0<=(-1)+D+(-7)*(g/8)+(4)*(g/16)+(-b)+(2)*i+r\/0<=(-D)+(7)*(g/8)+(-4)*(g/16)+b+(-2)*i+(-r)):=by clear * -;omega
  have f53:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have f54:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f55:(0<=10+(-r)\/0<=(-11)+r):=by clear * -;omega
  have f56:(0<=(-3)+(-((e-u)/4))\/0<=2+((e-u)/4)):=by clear * -;omega
  have f57:(0<=5+(-(u/2))\/0<=(-6)+(u/2)):=by clear * -;omega
  have f58:(0<=5+(-((r-e)/2))\/0<=(-6)+((r-e)/2)):=by clear * -;omega
  have f59:(0<=11+(-k)\/0<=(-12)+k):=by clear * -;omega
  have f60:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f61:(0<=2+(-(g/8))\/0<=(-3)+(g/8)):=by clear * -;omega
  have f62:(0<=10+(-u)\/0<=(-11)+u):=by clear * -;omega
  have f63:(0<=16+(-u)\/0<=(-17)+u):=by clear * -;omega
  have f64:(0<=30+(-w)\/0<=(-31)+w):=by clear * -;omega
  have f65:(0<=15+(-k)\/0<=(-16)+k):=by clear * -;omega
  have f66:(0<=3+(-(g/8))\/0<=(-4)+(g/8)):=by clear * -;omega
  have f67:(0<=8+(-((r-e)/2))\/0<=(-9)+((r-e)/2)):=by clear * -;omega
  have f68:(0<=(-13)+(-(u/4))+u\/0<=12+(u/4)+(-u)):=by clear * -;omega
  have f69:(0<=(-4)+(u/4)\/0<=3+(-(u/4))):=by clear * -;omega
  have f70:(0<=1+(-(g/16))\/0<=(-2)+(g/16)):=by clear * -;omega
  have f71:(0<=26+(-k)\/0<=(-27)+k):=by clear * -;omega
  have f72:(0<=40+(-g)\/0<=(-41)+g):=by clear * -;omega
  have f73:(0<=2+(-(u/2))\/0<=(-3)+(u/2)):=by clear * -;omega
  have f74:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f75:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f76:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have f77:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f78:(0<=1+(3)*(u/4)+u+(-w)\/0<=(-2)+(-3)*(u/4)+(-u)+w):=by clear * -;omega
  have f79:(0<=(-1)+(-((e-u)/4))+(-(u/4))\/0<=((e-u)/4)+(u/4)):=by clear * -;omega
  have f80:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  have f81:(0<=2+(u/4)+(-r)+(-2)*u+w\/0<=(-3)+(-(u/4))+r+(2)*u+(-w)):=by clear * -;omega
  have f82:(0<=7+(-(u/2))\/0<=(-8)+(u/2)):=by clear * -;omega
  have f83:(0<=7+(-k)\/0<=(-8)+k):=by clear * -;omega
  exact ou (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/8))) (.branch 3 (.leaf (g/16)) (.branch 4 (.leaf ((r-e)/2)) (.leaf ((e-u)/4))))) (.branch 7 (.branch 6 (.leaf (u/4)) (.leaf (u/2))) (.branch 8 (.leaf a) (.branch 9 (.leaf b) (.leaf e))))) (.branch 15 (.branch 12 (.branch 11 (.leaf g) (.leaf ht)) (.branch 13 (.leaf i) (.branch 14 (.leaf k) (.leaf r)))) (.branch 17 (.branch 16 (.leaf tw) (.leaf u)) (.branch 18 (.leaf v) (.branch 19 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,⟨f16,f17⟩⟩,⟨f18,⟨f19,f20⟩⟩⟩⟩⟩,⟨⟨⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩,⟨⟨f26,f27⟩,⟨f28,⟨f29,f30⟩⟩⟩⟩,⟨⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩,⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f42,f43⟩,⟨f44,⟨f45,f46⟩⟩⟩,⟨⟨f47,f48⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩,⟨⟨⟨f52,f53⟩,⟨f54,⟨f55,f56⟩⟩⟩,⟨⟨f57,⟨f58,f59⟩⟩,⟨f60,⟨f61,f62⟩⟩⟩⟩⟩,⟨⟨⟨⟨f63,f64⟩,⟨f65,⟨f66,f67⟩⟩⟩,⟨⟨f68,f69⟩,⟨f70,⟨f71,f72⟩⟩⟩⟩,⟨⟨⟨f73,f74⟩,⟨f75,⟨f76,f77⟩⟩⟩,⟨⟨f78,⟨f79,f80⟩⟩,⟨f81,⟨f82,f83⟩⟩⟩⟩⟩⟩⟩
private def kl:Lean.RArray Formula:=(a8 26 (a8 13 (a8 6 (a8 3 (a8 1 dZ (a8 2 (ab (a9 (a7 aM aC))) fH)) (a8 4 (ab (a9 (a7 eR aY))) (a8 5 cU hZ))) (a8 9 (a8 7 (ab (a9 (a7 (a7 eJ bo) aG))) (a8 8 (ab (a9 (a7 (a7 e8 aS) aA))) bL)) (a8 11 (a8 10 (ab (a9 (a7 aC av))) (ab (a9 (a7 (a7 (a7 (a7 aM jR) cw) ij) aI)))) (a8 12 c9 (ab (a9 (a7 (ai (-8) 7) bt))))))) (a8 19 (a8 16 (a8 14 (ab (a9 (a7 (ai (8) 7) b9))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 aw aG) bZ) aI) b9))) (ab (a9 (a7 (a7 (a7 ll cy) aN) bt))))) (a8 17 el (a8 18 (ab (a9 (a7 (a7 bD eH) aq))) (ab (a9 (a7 iL ap)))))) (a8 22 (a8 20 (ab (a9 l_)) (a8 21 (ab (a9 (a7 iJ ap))) (ab (a9 (a7 (a7 (ao 15) (ai (16) 2)) aL))))) (a8 24 (a8 23 (ab (aj (a9 (a7 (a7 (a7 aH dI) av) (ai (2) 18))) (a9 (a7 (a7 cw aA) (ai (2) 18))))) (ab (aj (a9 (a7 (a7 cH aG) (ai (-2) 18))) (a9 (a7 (a7 (a7 (a7 bo al) aC) aG) aI))))) (a8 25 cF (ab dV)))))) (a8 39 (a8 32 (a8 29 (a8 27 (ab (a9 (a7 (a7 aC aG) aI))) (a8 28 (ab (aj cq eo)) (ab (aj cq dW)))) (a8 30 (ab (a9 (a7 (a7 fi aS) ap))) (a8 31 (ab (a9 (a7 (a7 (a7 aP o0) bo) aq))) (ab (a9 (a7 aF aB)))))) (a8 35 (a8 33 (ab (aj (a9 (a7 (a7 ak cP) aq)) ls)) (a8 34 (ab (aj (a9 (a7 (a7 aF hP) ap)) (a9 (a7 aP aB)))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak iu) (ai (-12) 1)) (ai (-32) 2)) (ai (22) 9)) (ai (6) 10)) (ai (15) 11)) (ai (-24) 12)) (ai (-50) 13)) (ai (-15) 14)) (ai (-21) 15)) (ai (44) 17)) (ai (7) 18)))))) (a8 37 (a8 36 g6 (ab (aj (a9 fM) (a9 bH)))) (a8 38 bB eA)))) (a8 46 (a8 42 (a8 40 (ab (aj (a9 iP) (a9 fu))) (a8 41 i4 dP)) (a8 44 (a8 43 (ab (aj (a9 (a7 (a7 bf (ai (3) 5)) ap)) (a9 (a7 (a7 yF jW) aq)))) (ab (aj (a9 (a7 a_ bj)) (a9 (a7 eh aR))))) (a8 45 (ab (aj (a9 iy) eo)) (ab (aj (a9 (a7 lY aN)) (a9 (a7 aC aI))))))) (a8 49 (a8 47 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 sB dk) aM) bo) aL) aB) cH) av) aG) eQ)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bW cx) aJ) aS) al) aQ) eK) aw) aA) gh)))) (a8 48 (ab (aj (a9 (a7 (a7 bA e7) aX)) (a9 (a7 (a7 (a7 ak bx) dF) aC)))) (ab (aj (a9 (a7 (a7 eh bx) aZ)) (a9 (a7 (a7 a_ bA) aT)))))) (a8 51 (a8 50 fQ (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aD dk) aM) aL) aB) cH) av) aG) eQ)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aP cx) aJ) al) aQ) eK) aw) aA) gh))))) (a8 52 (ab (aj (a9 (a7 (a7 (a7 (a7 yK (ai (-4) 7)) aG) aq) aY)) (a9 (a7 (a7 (a7 (a7 lr (ai (4) 7)) aA) ap) aK)))) (ab (aj (a9 (a7 bj aT)) (a9 (a7 lV aZ))))))))))
private theorem ov (c:Int.Internal.Linear.Context) (h:present c kl):False:=
 sumFalse c kl
  (WD 32 (WD 35 (WS 13 4 0x823204101c80a) (WD 36 (WS 16 3 0x80480830082a) (WD 37 (WS 13 3 0x412904c816) (WD 38 (WD 23 (WD 39 (WS 17 14 0x2a09c104a802402111807c783230100e0501024a80c3c0420018f004e800) (WD 22 (WD 40 (WD 41 (WD 27 (WD 42 (WS 14 4 0x815184020f0808) (WD 33 (WD 43 (WS 13 4 0xc2b21510a483a) (WS 14 4 0x815884220f0808)) (WD 43 (WS 13 4 0xc2b21510a483a) (WD 44 (WD 45 (WS 13 3 0x41690b082e) (WD 46 (WS 15 12 0xf0b8216a421703630984128824084460692021c013000) (WD 47 (WD 48 (WS 14 6 0x818105e20f08242021000) (WS 15 16 0x80c0217302b0842206c6130824083c106820c8c142022103c20684080802)) (WD 48 (WS 20 18 0xfc060150580c042160360b0500e02c0104a10048008443f03c1483084024060221f81c1f8180e016190123c008) (WS 19 19 0x160180702f5805618084580d858281f04c0209440120302300844160681e0c8b014250220f03c1e06820080300c))))) (WS 19 16 0x690b0f0159e02124036010581412a8024028441e078920c878141e0200102c4a051240121000))))) (WD 48 (WD 33 (WD 43 (WS 20 20 0xd0056d006012852058500e02c1f04e0104a1004834040008440c03e1483068024060201a01c1a0180e01605814088120f80e) (WS 14 4 0x815884220f0808)) (WS 19 19 0x3010a4030108360b0a0160b0f0270104a2009002110901e038304804818080480e090180b02c16050780708800)) (WS 18 17 0x3c060320d920522c140582e60130104a401200844300f8f03a1e0c9e0221e078781a5801a4000))) (WD 43 (WD 48 (WS 20 20 0xd0060d0056058500e02c1f04e0104a1004834040008440c03e148306e024060221a01c1a0180e01605814088120f80e1280a) (WD 28 (WD 45 (WS 18 17 0x1905a580e3c060480b9804c04129004802110c03e3c0e8783278088781e1e069200a2c0083000) (WS 18 17 0xb05a580e3c06060130104a40122404602110c03e3c0e8783278088781e1e069200c2c0083000)) (WD 27 (WS 18 17 0x160362c0e3c06060130104a40122404602110c03e3c0e8783278088781e1e069200c2c008e000) (WD 46 (WS 17 14 0xf0b830361c1c481583098104a0824121001088483e241d1c0187004d800) (WD 49 (WS 13 4 0x83120d901c80a) (WS 15 17 0x206210b820e2030184c209020f881d08324044207840d100c101440184011800)))))) (WS 14 4 0x815885220f0828))) (WD 33 (WD 43 (WD 48 (WS 19 19 0x150182a02b15850070580412880241504001088300f80419300240c0442a070540c038161d0240c028b00320802) (WD 45 (WS 18 17 0x1905af01819050480b9804c04129004802110c03e3c0e8783278088781e1e069200a5801a4002) (WS 18 17 0xb05af0181905060130104a40122404602110c03e3c0e8783278088781e1e069200c5801a4002))) (WS 14 4 0x815884220f0808)) (WD 45 (WS 18 13 0x2a85a60109b850540b8204a8012010443c0c8c0201e050600a3801aa002) (WD 49 (WD 48 (WS 16 14 0x80602062082c203c10304024101c101808160812100e100808060804) (WS 18 17 0x3c0602c168c04264141804c0412900489011808443c0e8783278088781e1e069200c5801a4002)) (WS 19 15 0x1a4189e02145050010581412a8024028444906478080040b128146901896021200369802))))) (WD 48 (WS 16 9 0x8060082c104e203c4024101c1018080e1808) (WD 27 (WD 45 (WS 18 17 0x1905a580dbc060480b9804c04129004802110c03e3c0e8783278088781e1e069200a2c0083000) (WS 18 17 0xb05a580dbc06060130104a40122404602110c03e3c0e8783278088781e1e069200c2c0083000)) (WD 49 (WS 13 4 0x83120d901c80a) (WD 28 (WS 18 18 0x580e19062f0180582e60130104a401200844300f8f03a1e0c9e0221e078781a32030580a2c0083000) (WS 18 17 0xb0389018bc06060130104a401200844300f8f03a1e0c9e0221e078781a4803160062c00a4000))))))) (WD 39 (WS 17 14 0x2a09c104a802402111807c783230100e0501024a80c3c0420018f004e800) (WD 48 (WD 22 (WD 42 (WS 14 4 0x815184020f0808) (WD 33 (WD 43 (WS 19 20 0xb40ac781504416780601209c041288024008441807c260c21012060221e0383c060440b0581406024120383c0505802) (WS 14 4 0x815884220f0808)) (WS 20 18 0x180420c82ca80600204a20048010442a03c0a030600240c0221501c150180c8160b01401812240080b00204800))) (WS 16 9 0x82c8060104e203c4024101c1018080e1808)) (WD 27 (WS 18 17 0x16036f0180b02e60130104a40120e04602110c03e3c0e9283278088781e1e068700c2c0083000) (WD 49 (WS 13 4 0x83120d901c80a) (WD 28 (WS 18 17 0x160383818bc0602c0b9804c04129004802110c03e3c0e9283278088781e1e068700c2c0083000) (WS 18 17 0xb0389018bc06060130104a401200844300f8f03a1e0c9e0221e078781a4803160062c00a4000))))))) (WD 42 (WS 14 4 0x815184020f0808) (WD 23 (WD 45 (WD 49 (WS 13 5 0x106282d20b901c80a) (WD 28 (WD 46 (WS 17 14 0x300b9c038c831160b8809500481022600f8c06430146406620222004f000) (WS 14 11 0x105c818885a413204840f9032205100c2008800)) (WS 12 3 0x83885a800))) (WD 47 (WD 27 (WD 22 (WD 44 (WD 43 (WD 50 (WS 15 12 0xf0c9c0d9c2d604c209441230230844907cc031c013000) (WD 51 (WS 13 8 0x83321910b483e4192079034802) (WD 52 (WS 14 9 0x2068219905620d9054212104620e880c) (WS 20 20 0xe0068e00563f0580782c2c0361805e0204a200487c046010441803e3803a0c0221601c16018078161d8123e00c1600216800)))) (WD 33 (WS 14 4 0x210a05620f0808) (WD 49 (WD 48 (WS 14 8 0x8181062417883c20908102039000) (WD 46 (WS 16 14 0xc05cc062c042e036204a804810445834303218149810600e88027800) (WD 52 (WS 14 15 0x30682171060210b05640d904820f083420c8822207881a2040802) (WS 21 20 0x920340b81881808468056078160580d8180bc0104a0802400211034078168303181401808843038218180780b0680482e01c0b002)))) (WS 13 4 0x8312161018808)))) (WS 17 16 0x6c2c580d980bc685a0825401201088c03e3c1918088603c301a24090c0296004f000)) (WD 49 (WD 52 (WD 51 (WS 16 15 0xf0667036b05a604c104a104860460844c03e7832781e781a300cb0023000) (WS 15 9 0x1866c0d060d902a1848208c20e8808080c)) (WS 16 8 0x80681062082c2028101c1018080e080a)) (WS 18 17 0x3f062120b2c03660179605a0812a004804111803e3c0c8c02218078601a7e031980858009e000))) (WD 49 (WS 13 4 0x83120d901c80a) (WD 33 (WD 51 (WS 16 15 0xf0666062b05a604c104a10480844c03e7832781e781a300c7006b002a000) (WD 52 (WS 15 10 0x3034186620c440d902a184810742030c031800) (WS 19 18 0x2203411042240c45c0d9202f0304a6009006111201f168322404402078040d0b0141201858018b0014e000))) (WS 18 17 0x2404248189703608179104c0c12b004806111683204088081e02068b0142403160065800ac000)))) (WD 39 (WS 17 14 0x2a09c604c0825401201088c03e3c190e0501024a80c3c0420018f004e800) (WD 22 (WD 51 (WS 20 17 0xb00664e05e6405a4204c0b04a10046058448403e52832270244481e4481a070140800c1900a2600672002) (WD 52 (WS 15 11 0x181a0833105e40a84120823083a104820404061006) (WD 33 (WS 20 17 0x2a042a80680c82c0c04c0204a20048010441803e0a0301501c150180c8160b014018120600a0b00204800) (WS 20 17 0x18042a80680c82c0c04c0204a20048010440a0302a0281501c150180c8160b014018120600a0b00204800)))) (WD 51 (WS 20 17 0xb00664e05e6405a4204c0b04a10046058448403e52832270244481e4481a070140800c1900a2600672002) (WD 48 (WS 16 9 0x8060082c104e203c4024101c1018080e1808) (WD 49 (WD 43 (WD 52 (WS 14 11 0x28686158860219885e2121046410083a2030806) (WS 16 9 0x806880561062082c203a101c1018080e280a)) (WS 16 12 0xa05610628060082c805e083c2828101c1018080e80068004)) (WS 21 18 0x1ae0c52806012416320178b00b40804a40024010110c007c4a03a1e0190c00881a0380d01835c060260216000c58002)))))))) (WD 27 (WD 33 (WD 43 (WD 52 (WS 18 18 0xf01a1e056580d8b02e78150604c041290048381180844300f8f03a4a0c8781e1e068700c2c0083000) (WS 17 18 0x380d1c056b01b1813020950048702302111807c703a3c190e0707030b01238060c02960043000)) (WS 14 4 0x815884220f0808)) (WD 22 (WD 44 (WD 46 (WS 16 13 0x605c6042a036104a404808443834183218121010300850023000) (WD 52 (WS 16 16 0xc068185c18423036102e4054184c30483046103a08342832181e181a180c1802) (WS 19 18 0x26034020580605830108b01b0604c0209440120302300844030644c0a04c0e098180602c3804818060b002))) (WS 17 13 0xa8586021200d8c098104a802402110f064381404090c028f0046800)) (WD 49 (WD 46 (WS 17 14 0x180b8c0620c163010a806c204a4024041114068303234081803940046000) (WD 52 (WS 16 16 0xc068185c18423036102e4054184c30483046103a08342832181e181a180c1802) (WS 16 8 0x80681062082c2028101c1018080e080a))) (WS 19 14 0x3f8310082c90084b00d920260604ac00900c1116819160147f018b6021600128000)))) (WD 33 (WD 43 (WD 49 (WS 13 4 0x83120d901c80a) (WD 51 (WD 28 (WS 19 18 0xa81c010667c0c508158b02a1204c06094bc1200c222403e2c0745a0c8040f0081a160287c030b00114000) (WS 17 15 0x2c0e1e0cc606230260412820900844601f1e0c8f03c781a18061c01960055000)) (WD 47 (WS 19 19 0x90178883362062f00aca015018254104803088900f9401d168322404402078040d0b014620189c018b0015f000) (WD 22 (WD 48 (WS 19 20 0x900c0160b0183136056240a81813008251004801088300f81c182402412038240602c0b0581403018060282c0103000) (WS 22 20 0x9301800502c4e0179da0620fc1581505405c1297004802e1111403e2a00e8a28322280880481c01206005016158050ed00c288018a7002)) (WS 15 13 0x182c80bd019a831785650a9012141d20246038c0614064006))))) (WS 14 4 0x815884220f0808)) (WD 49 (WS 13 4 0x83120d901c80a) (WS 17 14 0xc0c4c0423c1b181302095004804221e0c870280812180620018f004e800)))))))))) (WD 37 (WS 13 3 0x412904c816) (WD 47 (WD 35 (WS 13 4 0x823204101c80a) (WD 40 (WD 36 (WS 16 3 0x80480830082a) (WD 27 (WS 18 17 0x1a03680121185030119805e0812980400411088343c0c8c02218078601a12050c810180334000) (WS 19 16 0x4006cc0120b0280205e06094901000c22168322204848088040f0081a1602824028b00342000))) (WS 19 17 0x3c8501808c6017810251804002088220d068190202a1804418078300d048141902018030d0034e002))) (WD 48 (WD 22 (WS 21 18 0x320593e0600482f010128600800204427c1e0600c008054bb8240c0110a807054030190160b00a00c0488701016002) (WS 21 17 0x2002cd40300a8178060942404000c221a80f0270640302a7d8120480887f0383f8180580a1840202c00c16002)) (WD 35 (WS 13 4 0x823204101c80a) (WD 36 (WS 16 3 0x80480830082a) (WS 17 17 0x10048a0237018200bc104a602002110e074783230110207010303014100928031400c8002)))))))
  h (by decide +kernel)
private def ko:Lean.RArray Formula:=(a8 28 (a8 14 (a8 7 (a8 3 (a8 1 dZ (a8 2 (ab (a9 (a7 aM aC))) fH)) (a8 5 (a8 4 (ab (a9 (a7 eR aY))) hZ) (a8 6 (ab (a9 (a7 (a7 dU bo) aG))) (ab (a9 (a7 (a7 dp aS) aA)))))) (a8 10 (a8 8 (ab (a9 (a7 aC av))) (a8 9 (ab (a9 (a7 (a7 (a7 (a7 aM jR) cw) ij) aI))) c9)) (a8 12 (a8 11 ei (ab (a9 (a7 jg al)))) (a8 13 (ab (a9 (a7 hN aL))) (ab (a9 (a7 (a7 (a7 (a7 aw aG) bZ) aI) b9))))))) (a8 21 (a8 17 (a8 15 (ab (a9 (a7 (a7 (a7 ll cy) aN) bt))) (a8 16 el (ab (a9 (a7 (a7 bD e7) aq))))) (a8 19 (a8 18 (ab (a9 (a7 e7 aq))) (ab (a9 (a7 (a7 aP dF) ap)))) (a8 20 (ab (a9 l_)) (ab (a9 (a7 (ai (-4) 6) aq)))))) (a8 24 (a8 22 (ab (a9 (a7 (a7 ba (ai (4) 6)) ap))) (a8 23 (ab (a9 m8)) (ab (a9 m9)))) (a8 26 (a8 25 (ab dN) (ab eT)) (a8 27 (ab (a9 (a7 aS aY))) (ab (a9 (a7 aL aG)))))))) (a8 42 (a8 35 (a8 31 (a8 29 (ab (aj (a9 (a7 (a7 dI aG) aN)) (a9 (a7 (a7 dI aC) aG)))) (a8 30 (ab (a9 (a7 (a7 aC eF) aI))) (ab (a9 (a7 (a7 cP aS) ap))))) (a8 33 (a8 32 (ab (a9 (a7 (a7 (a7 aP hP) bo) aq))) (ab (a9 (a7 aF aB)))) (a8 34 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak iu) (ai (-12) 1)) (ai (-32) 3)) (ai (22) 9)) (ai (6) 10)) (ai (15) 11)) (ai (-24) 12)) (ai (-50) 13)) (ai (-15) 14)) (ai (-21) 15)) (ai (44) 17)) (ai (7) 18)))) bB))) (a8 38 (a8 36 (ab (aj (a9 (a7 ba bf)) (a9 (a7 bm a_)))) (a8 37 i4 gx)) (a8 40 (a8 39 (ab (aj fs (a9 iS))) (ab (aj (a9 (a7 bV aw)) (a9 (a7 bK av))))) (a8 41 ew (ab (aj fN (a9 iT))))))) (a8 49 (a8 45 (a8 43 dQ (a8 44 (ab (aj (a9 (a7 dJ aA)) (a9 (a7 dY aG)))) (ab (aj (a9 (a7 fo aI)) (a9 (a7 hT aN)))))) (a8 47 (a8 46 dP eA) (a8 48 (ab (aj (a9 (a7 aD aR)) (a9 (a7 aP bj)))) (ab (aj (a9 (a7 (a7 (a7 ak jW) bA) ap)) (a9 (a7 (a7 (ai (3) 5) bx) aq))))))) (a8 53 (a8 51 (a8 50 (ab (aj (a9 (a7 jS aI)) (a9 (a7 (aW (ao 17)) aN)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (aW (ao 15)) bD) bM) e8) a_) aM) aL) eC) cH) aG) aY) aN)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (ao 14) bW) bH) eJ) bf) aJ) al) il) eK) aA) aK) aI))))) (a8 52 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 ba eB) aJ) aS) aX) aw) aK)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 bm dj) aM) bo) aC) av) aY)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aF bD) (ai (5) 3)) a_) (ai (-3) 9)) dI) ip) (ai (7) 13)) cw) eF) (ai (-6) 17)) aI)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aU bW) (ai (-5) 3)) bf) (ai (3) 9)) dB) (ai (-3) 12)) (ai (-7) 13)) eL) eD) (ai (6) 17)) aN)))))) (a8 55 (a8 54 (ab (aj gp (a9 jr))) (ab (aj (a9 (a7 (a7 (a7 (a7 ak dj) aT) bo) aq)) (a9 (a7 (a7 (a7 eB aZ) aS) ap))))) (a8 56 (ab (aj (a9 (a7 aU aR)) (a9 (a7 aF bj)))) (ab (aj (a9 (a7 hO ap)) (a9 (a7 bP aq))))))))))
private theorem ow (c:Int.Internal.Linear.Context) (h:present c ko):False:=
 sumFalse c ko
  (WD 28 (WD 34 (WS 13 3 0x411104c812) (WD 35 (WS 13 5 0x104641b20b9018808) (WD 36 (WD 37 (WD 38 (WS 16 18 0xe04c58483046104458380842c040482e802cd0246020381a101838145810180a18088800) (WD 39 (WS 16 18 0x884ec04ce04610440842c040683640343032802c6020301c10186810700a800448021000) (WD 40 (WD 41 (WS 19 19 0xfc14b10280b04e0208c0411004210c0403107c1a0d8b01a0802c4b048180801c0d01018070280202858010e000) (WD 42 (WD 43 (WD 44 (WD 45 (WS 19 18 0x282d08858d00a860149b023020440208460100d01a060322005830080300e0f018090206c0288c0113000) (WD 46 (WS 18 18 0x24170b058d0151e05290118104402108c0403c0d07832200b0f0201e07078184802870062c0095000) (WS 20 18 0x1105c0105a9c054020524004603044018422404016034008321802c010200081c168180b0102000a1600214000))) (WD 45 (WD 47 (WD 48 (WS 14 5 0x206060f983420a1804) (WD 49 (WD 50 (WS 16 13 0xc064b86240462044104210362034402c20187810800a28021000) (WD 46 (WD 51 (WS 13 11 0x619a0bd04a82340f906481c4082029009002) (WD 52 (WS 20 17 0xb8068340660c0646805e2585aa1046380441c042900404183658034a4024a402001816a680a180023c000) (WD 53 (WS 16 17 0x806a10683066605e58541046304010363034282c202a10241020101a101810144000) (WD 54 (WS 13 5 0x106c41e20d1048804) (WS 20 19 0xc006c8006a080685805c1806280060dd85a2d046180400d83630034100321402c600201001c028181280a1800220000))))) (WS 18 18 0x48170405e4616990460c110184290100103e4e0d96034020c9802c0207030182c040c80a580094000))) (WS 19 14 0x58311405ad00a80811008211804015074380d080160c01e1e0301e040740102800))) (WS 19 18 0x3602f1e05a200b0d015060290204a040900411004210c04036078200b030100a81a0f0302a05048080e004)) (WD 52 (WS 19 15 0x801a0282d02858b00a8c811850220504230080180d0e00f0b0180b020a4028440101000) (WD 51 (WS 16 17 0x40661068105a0858d854104870463040203e1032282c101e101c20182810300a3802) (WD 47 (WD 55 (WS 18 17 0x3c06e1015b405404110084230100f03e2c0e8c0341e0c8802c18078781c1e060a0062c008d000) (WD 49 (WD 56 (WS 16 16 0x2070605e30661068105ad854304630403034282c101e101a20181014100a4000) (WS 16 16 0x407030621068d8549046304040342032282c101e201c2018400a200630026000)) (WS 16 17 0x1862806e1068d85430463040203c282c101e101a201810141810100a100818021000))) (WS 16 17 0x805e10681858d85430463040203c282c101e101a201810141810100a100818021000)))))) (WS 20 17 0x200569c05402052030440184224040008321802c010201101e0081c168180b0100900816006160022a000)) (WS 19 17 0x64054040a40c1100c21240404006c020c8c016010202203c020704c0b0b0101201058018b0012a000))) (WS 14 5 0x2050413083c2088808)))) (WS 18 15 0x2704a3a1211046081100838041098040300d82834400b0c01e08060781022028b806)) (WS 18 15 0x1a848341182044020e0104260100e036020d10030400b0c01e1e040680a3601a9002)))) (WS 16 15 0xa8380842c0408030d82e802c0826601e08123810080e3008800678024000))
  h (by decide +kernel)
private def kp:Lean.RArray Formula:=(a8 17 (a8 8 (a8 4 (a8 2 (a8 1 cF (ab (a9 (a7 aT al)))) (a8 3 eU (ab (a9 (a7 jk ap))))) (a8 6 (a8 5 eV (ab (a9 (a7 (a7 dU aH) av)))) (a8 7 (ab (a9 (a7 (a7 dp b7) aw))) e5))) (a8 12 (a8 10 (a8 9 (ab (a9 (a7 (a7 (a7 (a7 aT lk) eC) gV) aY))) cZ) (a8 11 di (ab (a9 (a7 jg aJ))))) (a8 14 (a8 13 (ab (a9 (a7 hN aM))) (ab (a9 (a7 (a7 (a7 (a7 aQ av) eF) aY) aI)))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 aB aw) eD) aK) aN))) (a8 16 (ab (a9 (a7 (a7 bD eB) aG))) (ab (a9 (a7 (a7 aP dj) aA)))))))) (a8 25 (a8 21 (a8 19 (a8 18 i2 (ab (a9 m8))) (a8 20 (ab dN) (ab dW))) (a8 23 (a8 22 (ab (a9 (a7 b7 ap))) bL) (a8 24 (ab bO) (ab (aj (a9 (a7 (a7 (a7 jl cH) av) aK)) (a9 (a7 (a7 (a7 dC al) (ai (4) 13)) av))))))) (a8 29 (a8 27 (a8 26 (ab (a9 (a7 (a7 (a7 dH aM) al) av))) (ab (a9 (a7 (a7 aF aS) aX)))) (a8 28 (ab (aj (a9 (a7 ba aX)) (a9 (a7 aU aS)))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak iu) (ai (-12) 1)) (ai (-32) 3)) (ai (22) 7)) (ai (6) 8)) (ai (15) 9)) (ai (-24) 10)) (ai (-50) 11)) (ai (-15) 12)) (ai (-21) 14)) (ai (44) 16)) (ai (7) 17)))))) (a8 31 (a8 30 bB (ab (aj (a9 fz) (a9 mb)))) (a8 32 ep (a8 33 (ab (aj (a9 (a7 ba bW)) (a9 (a7 bm bD)))) dQ))))))
private theorem ox (c:Int.Internal.Linear.Context) (h:present c kp):False:=
 sumFalse c kp
  (WD 24 (WS 20 19 0x120300183824034020321702e9402618024018220e0200e01e0b81a0f8160b814138121101009008020041000206000) (WD 27 (WD 29 (WS 13 3 0x40e9044812) (WD 30 (WS 21 18 0x280780303a3001b0840c00307024034048190040b001051bc0260c0120020706902c0b0100500604c0202c00c16002) (WS 18 18 0x700f0303a240c01838900d09032040b0502a020a3c02660090081c12058b010380291006580093000))) (WD 31 (WS 13 4 0x81f2039018808) (WD 32 (WS 19 17 0x2e0404806c060e100190102c0105190098c0120182201038260580c090b0101201058018b0010a000) (WD 29 (WS 13 3 0x40e9044812) (WD 33 (WS 20 17 0x940420303a100403e03e2403601838010320102c1602a00828180240081c158180b0101f00a1600213000) (WS 18 18 0xf0108303a700f89030060e24034240c8102c140a8082860090081c12058b010380291006580093000)))))))
  h (by decide +kernel)
private def kq:Lean.RArray Formula:=(a8 52 (a8 26 (a8 13 (a8 6 (a8 3 (a8 1 dZ (a8 2 cv (ab (a9 (a7 aM aC))))) (a8 4 fH (a8 5 (ab (a9 (a7 eR aY))) cU))) (a8 9 (a8 7 hZ (a8 8 (ab (a9 (a7 (a7 dU bo) aG))) (ab (a9 (a7 (a7 dp aS) aA))))) (a8 11 (a8 10 (ab (a9 (a7 (a7 (a7 (a7 aM jR) cw) ij) aI))) c9) (a8 12 ei (ab (a9 (a7 jg al))))))) (a8 19 (a8 16 (a8 14 (ab (a9 (a7 hN aL))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 aw aG) bZ) aI) b9))) (ab (a9 (a7 (a7 (a7 ll cy) aN) bt))))) (a8 17 el (a8 18 (ab (a9 (a7 (a7 bD e7) aq))) (ab (a9 (a7 e7 aq)))))) (a8 22 (a8 20 (ab (a9 (a7 (a7 aP dF) ap))) (a8 21 (ab (a9 (a7 iu b7))) (ab (a9 l_)))) (a8 24 (a8 23 (ab (a9 (a7 (ai (-4) 6) aq))) (ab (a9 (a7 (a7 ba (ai (4) 6)) ap)))) (a8 25 (ab (a9 (a7 bH eJ))) (ab (a9 m8))))))) (a8 39 (a8 32 (a8 29 (a8 27 (ab (a9 m9)) (a8 28 (ab dN) (ab eT))) (a8 30 (ab (a9 (a7 aS aY))) (a8 31 (ab (a9 (a7 (a7 (a7 aH dI) aG) aN))) (ab (a9 (a7 (a7 (a7 b7 dB) aA) aI)))))) (a8 35 (a8 33 (ab (a9 (a7 (a7 (a7 aC eF) ij) aI))) (a8 34 (ab (a9 (a7 (a7 (a7 (a7 (a7 aF eM) (ai (4) 11)) (ai (5) 13)) (ai (4) 15)) (ai (-5) 18)))) (ab (a9 (a7 (a7 cP aS) ap))))) (a8 37 (a8 36 (ab (a9 (a7 (a7 (a7 aP hP) bo) aq))) (ab (a9 (a7 aF aB)))) (a8 38 (ab (aj (a9 (a7 (a7 ak (ai (-4) 6)) aq)) (a9 (a7 aP aB)))) (ab (aj (a9 (a7 bl aL)) (aj (a9 (a7 bP al)) (aj cO (aj (a9 (a7 (ai (4) 6) ap)) (aj (a9 (a7 (a7 aD (ai (-4) 6)) aq)) ls)))))))))) (a8 45 (a8 42 (a8 40 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak iu) (ai (-12) 1)) (ai (-32) 3)) (ai (22) 9)) (ai (6) 10)) (ai (15) 11)) (ai (-24) 12)) (ai (-50) 13)) (ai (-15) 14)) (ai (-21) 15)) (ai (44) 17)) (ai (7) 18)))) (a8 41 ew fW)) (a8 43 (ab (aj yI (a9 (a7 aD b7)))) (a8 44 (ab (aj (a9 gS) (a9 iO))) (ab (aj (a9 (a7 dJ aA)) (a9 (a7 dY aG))))))) (a8 48 (a8 46 (ab (aj (a9 (a7 bV bf)) (a9 (a7 bK a_)))) (a8 47 dQ (ab (aj (a9 (a7 dJ aI)) (a9 (a7 dY aN)))))) (a8 50 (a8 49 bB e6) (a8 51 (ab (aj (a9 (a7 bI aw)) (a9 (a7 bC av)))) (ab (aj (a9 (a7 bl aA)) (a9 (a7 be aG)))))))))) (a8 78 (a8 65 (a8 58 (a8 55 (a8 53 (ab (aj (a9 (a7 (a7 (a7 (a7 cT bf) eB) eH) al)) (a9 (a7 (a7 (a7 (a7 cj a_) dj) je) aL)))) (a8 54 gx i4)) (a8 56 (ab (aj (a9 (a7 bI ap)) (a9 (a7 bC aq)))) (a8 57 (ab (aj (a9 (a7 bV aw)) (a9 (a7 bK av)))) fQ))) (a8 61 (a8 59 (ab (aj (a9 (a7 ak aQ)) ls)) (a8 60 (ab (aj (a9 (a7 jS aL)) (a9 (a7 (aW (ao 17)) al)))) (ab (aj gp (a9 jr))))) (a8 63 (a8 62 (ab (aj (a9 (a7 fo aA)) (a9 (a7 hT aG)))) (ab (aj (a9 (a7 bV aT)) (a9 (a7 bK aZ))))) (a8 64 (ab (aj (a9 (a7 (ao 22) aI)) (a9 (a7 (aW (ao 23)) aN)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aP dk) aH) aL) aX) aA) gh) aN)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aD cx) b7) al) aC) aG) eQ) aI)))))))) (a8 71 (a8 68 (a8 66 (ab (aj (a9 (a7 (a7 ba (ai (3) 6)) ap)) (a9 (a7 (a7 bm (ai (-3) 6)) aq)))) (a8 67 (ab (aj (a9 (a7 dJ aw)) (a9 (a7 dY av)))) (ab (aj (a9 (a7 bI bf)) (a9 (a7 bC a_)))))) (a8 69 (ab (aj (a9 (a7 cQ ap)) (a9 (a7 dL aq)))) (a8 70 eA (ab (aj (a9 (a7 aU aR)) (a9 (a7 aF bj))))))) (a8 74 (a8 72 (ab (aj (a9 (a7 aF bM)) (a9 (a7 aU bH)))) (a8 73 (ab (aj (a9 (a7 bl bf)) (a9 (a7 be a_)))) (ab (aj (a9 (a7 bm aR)) (a9 (a7 ba bj)))))) (a8 76 (a8 75 (ab (aj (a9 (a7 (ao 20) aA)) (a9 (a7 (aW (ao 21)) aG)))) (ab (aj (a9 iP) (a9 fu)))) (a8 77 (ab (aj (a9 (a7 bK aR)) (a9 (a7 bV bj)))) (ab (aj (a9 (a7 (ao 30) aI)) (a9 (a7 (aW (ao 31)) aN))))))))) (a8 91 (a8 84 (a8 81 (a8 79 (ab (aj (a9 (a7 (a7 (ao 15) a_) aL)) (a9 (a7 (a7 ef bf) al)))) (a8 80 (ab (aj (a9 (a7 (ao 15) ap)) (a9 (a7 ef aq)))) (ab (aj (a9 (a7 ba bx)) (a9 (a7 bm bA)))))) (a8 82 (ab (aj (a9 (a7 (ao 42) aI)) (a9 (a7 (aW (ao 43)) aN)))) (a8 83 (ab (aj (a9 (a7 (ao 22) aw)) (a9 (a7 (aW (ao 23)) av)))) (ab (aj cq (a9 lZ)))))) (a8 87 (a8 85 (ab (aj (a9 (a7 (ao 21) ap)) (a9 (a7 (aW (ao 22)) aq)))) (a8 86 (ab (aj (a9 (a7 cQ aT)) (a9 (a7 dL aZ)))) (ab (aj (a9 (a7 (a7 (a7 (ao 15) aR) aS) ap)) (a9 (a7 (a7 (a7 ef bj) bo) aq)))))) (a8 89 (a8 88 (ab (aj (a9 (a7 bI bj)) (a9 (a7 bC aR)))) (ab (aj (a9 (a7 bV bM)) (a9 (a7 bK bH))))) (a8 90 (ab (aj (a9 (a7 gl aT)) (a9 (a7 (aW (ao 13)) aZ)))) (ab (aj (a9 (a7 cj bj)) (a9 (a7 cT aR)))))))) (a8 97 (a8 94 (a8 92 (ab (aj (a9 (a7 (a7 eB je) ap)) (a9 (a7 (a7 (a7 ak dj) eH) aq)))) (a8 93 (ab (aj (a9 (a7 (ao 26) aw)) (a9 (a7 (aW (ao 27)) av)))) (ab (aj (a9 (a7 bI bM)) (a9 (a7 bC bH)))))) (a8 95 (ab (aj (a9 (a7 aF bE)) (a9 (a7 aU bu)))) (a8 96 (ab (aj (a9 (a7 (ao 13) aT)) (a9 (a7 (aW (ao 14)) aZ)))) (ab (aj (a9 (a7 (ao 27) aw)) (a9 (a7 (aW (ao 28)) av))))))) (a8 100 (a8 98 (ab (aj (a9 (a7 (a7 (a7 ba dk) bf) bo)) (a9 (a7 (a7 (a7 bm cx) a_) aS)))) (a8 99 (ab (aj (a9 (a7 lV bx)) (a9 (a7 bj bA)))) (ab (aj (a9 (a7 bI aA)) (a9 (a7 bC aG)))))) (a8 102 (a8 101 (ab (aj (a9 (a7 aF bf)) (a9 (a7 aU a_)))) (ab (aj (a9 (a7 bl aw)) (a9 (a7 be av))))) (a8 103 (ab (aj fN (a9 iT))) (ab (aj (a9 (a7 bl aT)) (a9 (a7 be aZ)))))))))))
private theorem oy (c:Int.Internal.Linear.Context) (h:present c kq):False:=
 sumFalse c kq
  (WD 40 (WD 41 (WD 42 (WD 44 (WD 45 (WD 46 (WD 47 (WD 48 (WS 13 3 0x4181054814) (WD 49 (WD 50 (WD 51 (WD 52 (WS 13 7 0x41a10bc84641e20b9028810) (WS 14 7 0x1068219a0528141034203880a)) (WS 16 11 0x106608640862805c40501046083e0838081e101a100a)) (WS 20 19 0xe864010609c052640500084e0c048190460383c1603a00834080322702e060200701c0101a07016038140b0040e000)) (WS 19 19 0x4818808301d05e500a59014004270c0483208c480f0b01d078383b068200c85017060200f03c0406858020e000))) (WS 20 19 0x1a05e7405c03854800520c0500084e0c048030460403e080322002e0082a060200e81c0f81a0e8160b012080081e006)) (WS 21 20 0x9602e0d0169d00a474050004270301203a08c1603c040190e80b801054060200740e0920601d02c1681405809068040100101e006)) (WS 13 4 0x82d216101c80a)) (WS 19 19 0x2a1628029300500209c6012060230683c0c074400c8a0170102a1804010070100d040160f02826048640209000)) (WS 20 19 0x22854e00523c0500284e3c0480f0462003cfc036280323802e0282a1e0201481c1a818148161d012060061a0040c000)) (WD 37 (WD 50 (WD 52 (WD 46 (WS 18 14 0xa0170606806190c0520c1182040020f0183806078501a02050301008020a006) (WS 19 15 0x1d0170a4320084e180902a0f040190082a0c04036060580a0e0120601844021980303002)) (WD 38 (WS 12 2 0x84c834) (WD 38 (WD 46 (WS 15 3 0x10170426081a) (WS 20 20 0xec05c24068160642104a3c0520084e0c0481204407838080320082a060200781e1c818008140b0121200e0300c080081e006)) (WD 38 (WS 14 3 0x84c212a052) (WD 38 (WS 12 2 0x84c84a) (WD 38 (WS 17 14 0xe098206820326014820880842181c0c0781024100e080510020c00c0802) (WD 48 (WS 13 3 0x4181054814) (WD 53 (WS 15 12 0x60d4a1908254052107820e081a081e1028404a0031002) (WD 54 (WS 18 18 0x741b2986a10183004c041a0084a08138084436100e83c800da003260080e8143c048080e30031a006) (WD 42 (WD 55 (WD 56 (WS 15 12 0x50e041b08254052107820e081a081e102840498047006) (WS 18 17 0xe870381ba406a04180c04c02138383c100d8803218080701c0206870160e050300c58020b004)) (WS 14 13 0x206e2151068419084a211084020f9038407880e2022806)) (WS 20 15 0x740548c86ad804c0904e148426b03c78036900320902a6c0200301a438120d00c7e00882804))))))))))) (WD 38 (WS 12 2 0x84c834) (WD 38 (WD 48 (WS 13 3 0x4181054814) (WD 46 (WS 15 3 0x10170426081a) (WD 57 (WS 13 3 0x41c90b8832) (WD 42 (WD 59 (WD 60 (WS 20 18 0xa407850072d405c050600284e3c0482003c2902e1e0201481c1a81814816200141d0120f00c060061a0040c000) (WD 61 (WD 62 (WS 17 13 0x407c143d6017030782026080e0c060202c1814040906020700c0802) (WD 63 (WD 49 (WD 64 (WS 13 8 0xc40417208083e40c405200c800) (WD 65 (WS 14 4 0x820907c6128824) (WD 70 (WD 67 (WS 20 20 0x60086f008c520802c0620f87640072040600204e300483c0462603c1e03818026180221e01e1481a300101a008660062c004) (WS 13 4 0x84321e901c80a)) (WS 14 5 0x208c2209878211080c)))) (WD 68 (WS 21 18 0x46110160620603e0681e8200e52405c00830002138180901603c0301103a070490300e8160580900c030100101e006) (WD 70 (WD 67 (WS 22 20 0x2682192c08c1381883f07e1401caa405c0141800284e0f01204b0460221081b8401380f0258380780981e0220960785481813404037004) (WS 13 4 0x84321e901c80a)) (WS 14 4 0x8230888211080c)))) (WS 14 7 0x187e81d9054210103e2022806))) (WD 67 (WS 13 4 0x84321e902080c) (WD 49 (WD 70 (WS 18 18 0xf0230b062e8219d876401c8106002138c0483c118b03e580e8783818080781e74039300a2c010e000) (WS 19 19 0x4023058313a086980f0761d880390106026094021386024040441607c580e83c1c060200f03c7403858020e000)) (WD 62 (WS 17 19 0x381f0b0c4308680397017020c0084e6024160f0e04c60201c0e0e060702c58120c0706030b0083000) (WS 19 18 0xc03e40086070f4801d8442a20072040c004138c0240883e34074180e060110601e09024800388c0213000)))))) (WD 71 (WS 15 3 0x1023843b081a) (WD 72 (WS 16 10 0x3090808e0840083c101808141810180c08082806) (WD 73 (WD 74 (WD 49 (WD 75 (WS 17 9 0x100960c4a0210010788030080c0205010102806) (WD 76 (WS 21 19 0x2d02637012c0406201830006138480902d0460e8200100f82d070f4032090130480882d03c1e81a120050c8018420080d000) (WD 77 (WS 20 18 0x1d09a3c092ec08e010600084e0c0480f0461203c0c03a0783808032060200781e1c818120140a0080b00418000) (WD 78 (WS 13 7 0x427113486241f20e901c806) (WD 79 (WS 18 16 0x12278509c80258a0920a118183c400c8101c0806810160605008120a04018080e0180802) (WD 80 (WS 14 3 0x20a0227882e) (WS 21 20 0x310500982623012c058620c848004180310940084e060240261100b0800583e03c1c2500c80c0400781e0940d0320381600808800))))))) (WD 78 (WS 20 19 0x3a09c3c092ec08e0b054010600084e0c0480f0460b03e1603a0783808032060200781e1c8181d00e1300a0b0040e000) (WD 80 (WS 21 20 0xcb0500fc270590c4ae09202030008138600902b8461641e0800c8cb05c180200e80e0100683a02c1d8120fc0800c0204200c0e804) (WD 75 (WS 17 9 0x100960431062501080083c40180406010102806) (WD 76 (WS 23 19 0x2d02625c04b04809c0100c400c18000c2702404805a08c0a41000401e0168384e80640480800b40f04e81a04802018801810802001000) (WS 21 20 0x1304c460258c41401909002c2a004180310940084e060240261100b0800583e03c1c2500c80c0400781e0940d0320381600808800)))))) (WD 75 (WD 49 (WD 81 (WD 82 (WD 53 (WD 83 (WS 21 15 0x3829829145d009601030004138300901503c6c018030080360301501403c090180301d0080d000) (WS 20 15 0x220a61106a148a4e8096010600084e0c0480a83c6c030060200d8180a8140e0120300c03002)) (WS 21 15 0x6c1a829145d009601030004138300901503c6c018030080360301501403c090180301c0100e804)) (WS 19 14 0x6852070a28012c101801027300481b0803c0f0c0100f01411024300311c0219800)) (WD 84 (WS 19 16 0x6c1506a28a004b040600409cc0120781e18020360386c058780a1c8121801804020d8030f804) (WD 82 (WD 53 (WD 85 (WS 13 3 0x42a9150826) (WD 86 (WS 14 4 0x82b18a8211980c) (WS 19 18 0x8056300aa1f0d494292004b040600409cc01202022168401e078480e0c0111201e1e0286204b200313804))) (WD 69 (WD 85 (WS 13 3 0x42a9150826) (WS 20 17 0x720aa2d08a398a420096020600104e18048150400783c1c838390221c81e07814160120600c25008a5006)) (WS 19 14 0xc0450b86a021490025820300204e6009036100781e0f0141f02430030e0031c804))) (WD 85 (WS 13 3 0x42a9150826) (WD 69 (WD 87 (WS 14 6 0x82b888a42a8844208880c) (WD 88 (WS 18 18 0xf02c1c0ae10291009604180084e3012070461c10038381809860220e078781a1002860062c0107000) (WD 89 (WS 20 18 0x520b2fc0b0050600284e3c0482003c28032470261e0221481c1a81814816200141d0120f00c060061a0040c000) (WD 90 (WS 14 6 0x82d10b22228844208880c) (WD 93 (WS 20 19 0xdc0ba240b4480b21208a04062030600184e24048090461d0400403e1683818032240221681e1e81a32006210040d000) (WD 94 (WS 13 3 0x42f1174832) (WS 19 15 0x1402f030300304e9009052100b01e080324804004068b00a1681224018a00195c0212800))))))) (WD 88 (WS 18 15 0x380b030228a0a480258206004139804822100403c1c06840140a048600c4e010e800) (WD 92 (WS 19 15 0x4a2e2e0581e08aa012c1418014273c0481c080620f05c0c18814380243c031d0031b004) (WD 90 (WS 17 18 0x3816868b880583022840c0104ec0241c110a080783c80190e070702c78143009340320008b000) (WS 19 18 0x1405a3008a100c01013b00240a0463f080680f0281c400320a03c20068d00a1b8121c018f0019e40219800))))))))) (WD 84 (WS 21 17 0x290a8100317e02580a0c00284e1e0240800f1a80601e0200a40e06a0602902c1d01207806018018340080c000) (WD 87 (WS 14 4 0x82b88a8211080c) (WD 88 (WS 20 17 0xf40b0b40ae30096030600184e240482d04602042170402803a16838120201681e1e81a420062100409000) (WD 95 (WD 90 (WS 20 18 0xa40b4fc0b020062050600284e3c048290442003c280321e0201481c1a818148161d0123800c060061a0040c000) (WD 93 (WD 96 (WD 53 (WD 97 (WS 14 10 0xc30886a82c0862210083c4061810602a006) (WS 19 20 0x5c184201a8c460680b41817c0a15008300084e1809068118141f0a038100643009830110a01e190342c048b80716006)) (WS 18 19 0xa06a702ea40b42018830600613a404824118e040200f04838600c9202648088481e1a0689012680198004)) (WS 19 18 0xb460640ba98168982f81c31030600309c9012098230e04007078280e8c01925026240443e06908021c000)) (WS 20 19 0xfc0ba3c0b4700be20062050600284e3c0480f0462003c28032560261e0221481c1a818148161d012060061a0040c000))) (WS 19 18 0xa05f24062100c01013b00240504221080900f0281c400321404498080280f0801a3702438031e4020f800)))))) (WS 21 17 0x1380961004a010248060c00184e1202400411801070b4032090100020782d0340b012040060580202c0082a000))) (WS 20 18 0xa4092d408e50072050600284e3c048290442003c1e0201481c1a81814816200141d0123800c060061a0040c000))))) (WD 62 (WS 20 18 0x5207c2005450072d405c050600284e3c0482003c290261e0201481c1a818148161d0120f00c060061a0040c000) (WD 70 (WD 43 (WS 13 3 0x41590a882a) (WD 71 (WD 63 (WS 20 18 0x1587e010563c08c0d054100729405c0084e0c0480f046028400d03c0c03a07838060200781e128180b0040b800) (WD 67 (WS 22 18 0x1502184007e870238010560f0230100720021380c04803c1180f04201e0e00602001e0784381a0a80403d00809c0180b004) (WD 83 (WS 22 15 0x150a61a82184387efe02380a0562801c80504e1e01200d0420c40e83c0201fc068258120d403848804) (WS 18 17 0xe0a6101fbc08e04158c08c401c8084e30120304618100183818080181e1e0683012200102000)))) (WD 80 (WS 20 18 0xa40a0d408e0505620054500720284e3c0482003c2902e1e0201481c1a818148161d0120f00c060061a0040c000) (WD 75 (WS 20 15 0xf009612056560540904ed80480a0421f8405603c180326c0200301a438122200c8280423800) (WD 91 (WS 21 19 0xc02db7012cb40a00182b0241508a0940184e120240601180d084098400481e0700e82d070f40320901005a0783d03421004) (WD 83 (WS 23 19 0x2cc2981f05b5280964381400241581702a06804a00909c1b01200f82201d04205c07810e0e16e01903602008703c16e06809804063004) (WS 21 18 0x7814de0096640500c81280409c30048114200080f83207110032010150600803203c2201a014090300305300810800))))))) (WS 14 5 0x208c41f0844209080c))))))) (WD 48 (WS 13 3 0x4181054814) (WD 83 (WD 38 (WS 14 3 0x84c212a052) (WD 38 (WS 12 2 0x84c84a) (WD 57 (WD 58 (WD 38 (WD 65 (WD 98 (WS 14 5 0x20c42208852211880a) (WS 14 4 0x831084c211080c)) (WD 98 (WD 66 (WD 70 (WS 18 13 0x1808c0c2120072181180842021003038400c8301e08068700a0c0205006) (WD 53 (WD 64 (WD 99 (WS 14 7 0x18c621a884020f10342052006) (WS 16 8 0x10c60880a07210a6083e5032081a0800)) (WD 43 (WS 20 19 0x150560e8800086a0c0c40c082a6072300520084e0c048030460383c078385b0320b02a060200781e0f01a070060b004) (WD 52 (WS 19 14 0x483405056050d4102330039040520708c02108141e300320705c0a0a0300d04810) (WS 20 20 0x65068ca0c44b082358a6e10520284e3c0480a8420283e3883a2583815834280320282a1e0202581e0501a3280e3700411800)))) (WD 99 (WD 100 (WS 15 11 0xc3230621846108020f081a182e102860404042806) (WS 13 4 0x864231901c80a)) (WD 43 (WS 21 19 0x541583a18c0e06a0606203020b900e4160a61802900213818090030460581f01e0e1d80640b02a0301001e0783b0340b004) (WD 101 (WS 18 13 0x28ca023185082801c8f052021082838400c8281e08068100a0a0202806) (WS 19 18 0x5865010560e18c901a8e046280c4d00e40213860240304678064280b830100381c0f0340e058b0040b004)))))) (WS 20 17 0x16884240c4c80720a0a6030600184e24048090460e0400383c7c0320902e120200f81a03814210041c000)) (WS 22 18 0x870310b40826e01c8030600061382404821c1100204205c100168383d00c81202005a0781e81a2300301a00608401009000))) (WS 12 2 0x84c874)) (WD 55 (WS 17 17 0xe06e603a5829820c0e86404270e0f01068803230101c070203470161c0a0c0316008e000) (WS 21 16 0x168370901d3700e40306000c270081082e080168387a0190480802d03c1e81a028060680184200809000))) (WD 38 (WD 98 (WD 64 (WS 14 9 0x188081c904020f903020610144018800) (WD 67 (WS 16 12 0x2086088040c4a0721046083c5030102e0818101008081806) (WD 73 (WD 71 (WS 22 19 0x28b08e4b02485b08600a2005007200a1383c04812c1180a8421a40e82583800a0a81e0200960785201a0b60381580a0dc0100f000) (WD 78 (WS 19 19 0x5c273e047040920109c3012008230083e10074020e040190082a0c04002078740c038121701c060283c0207000) (WD 49 (WD 76 (WD 75 (WD 87 (WS 21 19 0x2902bbf012ce00c40283000a138780900f0461001e3500c07005c1e0200a40e06a0602902c200140e809018018340080c000) (WD 88 (WS 20 18 0xf40b0b40ae3009604062030600184e240482d0461d0400403e16838120201681e1e81a2400a32006210040d000) (WD 97 (WS 14 10 0xc30a0b0210083c4060814604180a2022806) (WS 19 17 0x140c280188081800827180482008c0e100201e100322005c30080380d040140f02428038740209800)))) (WS 21 18 0x37012cb40980203100c1800309c24048168230741000807c168387a0190480802d03c1e81a120050c8018420080d000)) (WD 75 (WS 21 19 0x7e025948130e00c40283000a138780900f0461001e3500c07005c1e0200a40e06a0602902c200140e809018018340080c000) (WS 18 17 0x2009620260509c483102846060f10032120b8101c0806810160605008120a04018080e0180802))) (WD 76 (WD 75 (WD 90 (WS 21 18 0x30169800963a031340310300c00c04e900240b81181a084288403a01e0d00b9200400301c0180b16e049590082f800) (WD 97 (WS 19 19 0x1e8309e05a10096270c40213860240f0463c0804c0f03c1c0082a0c0401e078f40c3d010920144002390030b004) (WS 20 18 0x3c0c216062a40c42a0a60304e4804829046038421303c300322902e0302a240201501a168121e00e2b80415800))) (WS 21 18 0x37012cb409800c31006138480902d0460102105c10050074168387a0190060a8240401681e0f40d1080184200809000)) (WS 21 20 0x7404c0ba1887e139960c4010270c01205708c2c83c100191960b804054180200e80e0100683a02c1d8120fc0800c0204200c0e804))))) (WD 60 (WS 20 19 0x740781e086d8072060a6050600284e3c0481703c440301d02e1e0200e81c088180e816170141a0120f00e1d00412000) (WD 63 (WD 49 (WD 71 (WS 20 20 0xec08e0b0623c0783a0863c0c410072160a6010600084e0c0480f0460b03e07838060200781e1d81a1d00e2900a0b0040e000) (WS 20 19 0xe408e1d07e3c0783c0c4100720a0a6010600084e0c0480f0461203c0c03a07838060200781e1c818120140b0040e000)) (WS 19 19 0x22188ec3f780787210de031100390104e30090781183c1e2c03a1e070040a860100f01e3901c22028b0021c000)) (WD 59 (WS 18 19 0x88762a1fb40922421b40c4401c8084e30120083e340b8082a18080681c1a058701212038180a180184004) (WD 71 (WS 15 3 0x1023843b081a) (WS 20 19 0xd408ea4092e00c4500720284e3c0480f0462003c3802e0282a1e0201481c1a81814816228141d012060061a0040c000)))))))) (WS 14 4 0x831084c211080c)) (WS 19 15 0x12013280390304e29080580f040190302a4804004068c80a1681224018a00195c0212800))))) (WD 64 (WS 15 8 0xc101029a020203e1068606200a2000) (WD 38 (WS 14 3 0x84c212a052) (WD 38 (WS 12 2 0x84c84a) (WD 38 (WD 98 (WS 14 5 0x20c4229884620e882e) (WS 14 4 0x831084c211080c)) (WS 18 18 0x90131008028298306004128405206139003c020e04036600c9202002078681a2c048900c580104000)))))))))) (WD 100 (WD 98 (WS 20 20 0x860c4370c81804a780520104e218461c8400683c0f038100320382e0102a0c0200f01e0201a078141b810008084680616004) (WD 38 (WS 12 2 0x84c834) (WD 38 (WS 14 9 0x104cc32084020f0814604180c2022806) (WD 38 (WS 14 4 0x21320c4814082c) (WD 48 (WS 13 3 0x4181054814) (WD 60 (WD 38 (WS 16 14 0x204c807850c8183c3034101c1016181408122810280c180838060802) (WD 38 (WS 14 4 0x21320c4211080c) (WS 19 20 0x18099d01e00830740c46819002138e8221603c4b068200c830100e81c020343a058b00a0b01234020e803040041e006))) (WS 19 19 0x1e01e01030370c83009404138e4200683c1e070400c8f0160c0201e03c08068340a1b8104301802022340316004))))))) (WD 91 (WD 60 (WD 57 (WD 98 (WS 13 5 0x10c445b2119074806) (WD 50 (WD 47 (WS 15 10 0x82f08648189014041e0838206840b040f0814) (WD 83 (WD 48 (WS 13 3 0x4181054814) (WD 54 (WD 53 (WD 102 (WS 14 4 0x433205220b0826) (WS 19 20 0x18198041a808300b85e54189a01caa03c150b60c1903012804273c0320c0441e0703c0d078160f0240c038400303804)) (WS 20 16 0x1b86a0e86c02060c0072290c81804a0104e0083c0e83a700320c0200e01a00814078121480e00806)) (WD 102 (WS 14 4 0x433205220b0826) (WS 19 21 0x180cc120d8081800c53280c4a00f0502d8a8641804a0209c1a0f0241d100321804410070100d040160d02826048540715804)))) (WS 14 6 0xe29885e41908126020802))) (WD 102 (WS 14 4 0x433205220b0826) (WD 51 (WD 48 (WS 13 3 0x4181054814) (WD 53 (WD 83 (WS 19 20 0x2c14c0418060660e86450189401e0a05b0c04a0109c0e0f0041a080320c0441c070080d07016070280c03058020e000) (WS 16 13 0x20a6186a286640c4807820b6183c3034101c1016181408120802)) (WS 20 21 0x4806a02060180cc1c8644e0c49c078270b6020c81804a0104e0683c100320c0220d81c0201a0d816068140100e0500c2c00816004))) (WS 19 20 0x170cc30330506278072280f0142d860250084e0107c020e220190082a0c04402078440d0381206018200203c020f000))))) (WS 21 19 0x7e01c9480f0520b61e02500a1385208c2003c0d01d3500c0050541e0200a40e06a0602902c228140e809080018340080c000)) (WD 48 (WS 13 3 0x4181054814) (WD 46 (WS 20 18 0xb805c02060780780e0c81804a0104e02842098400603a0f038100321e02c0c0200f01e1901a0700e1600406000) (WD 57 (WS 13 3 0x41c90b8832) (WD 64 (WS 13 8 0xc40417208083e40c405200c800) (WD 70 (WD 67 (WS 18 19 0x20086f02306080401c8106030128084e3c118b040180f0783818080781e06069001010030300894018b004) (WD 71 (WS 20 18 0xb408e400860408c30072030602404a0184e010461603a00838120200081e1681a0b0122000e0200a1600414000) (WD 73 (WD 79 (WS 20 18 0x3809e3c092d408e50072050603c04a0284e0f0462003c1e0201481c1a81814816200141d012060061a0040c000) (WD 72 (WS 16 10 0x3090808e0840083c101808141810180c08082806) (WD 75 (WS 19 15 0x14025830304804a0609c52100b01e080324804004068b00a1681224018a00195c0212800) (WD 76 (WS 21 17 0xb4098dc04b00c180480940184e168230081082e080168387a0190480802d03c1e81a140050680184200809000) (WD 103 (WS 13 3 0x433913c826) (WS 20 20 0x480ce90098700962409006060480b64804a0304e0e8401003c680322402c240220d01a10014168121200e100062b80418800)))))) (WS 20 19 0xa4092d408e5007205060520b63c04a0284e2003c2902c1e0201481c1a81814816200141d0120f00c060061a0040c000)))) (WS 20 19 0xa408c50072d405c520b63c04a0284e2003c2902c0282a1e0201481c1a81814816228141d0120f00c060061a0040c000))))))) (WD 38 (WS 12 2 0x84c834) (WD 57 (WD 98 (WS 23 20 0x2021893e01c80ac5b0650c80780944b01480142703584601508400a0f83701d02583854806400a0a80f01002581e0a90340ca0381b802011800) (WD 38 (WS 16 4 0x84c80724032081a) (WD 38 (WS 14 4 0x21310c422da050) (WD 38 (WS 13 4 0x42642d908880c) (WD 38 (WS 14 4 0x21320c4211080c) (WS 19 20 0x18099e01c84c5b0f0c8260a40414004270484406080020f8141c440320105418080140f0881a050241e038440206000)))))) (WD 48 (WS 13 3 0x4181054814) (WD 70 (WD 64 (WS 19 18 0x3d0403c08c020c0401c860250084e1e08d6c101501f078380c0401e078f40c50014180158801858022d000) (WD 67 (WS 18 19 0x2008618203c08c04181007230128084e3c118b040180f0783818080781e06069001010030300894018b004) (WD 71 (WS 19 19 0x110238b8430408c200e4301280427010460107c200e8041c0082a0c04002078440d038121701c060283c0207000) (WD 77 (WS 20 15 0x1489ad808e02060200721804a0104e1503c0e03a0c0201b01815014078121400c0e8040d000) (WD 73 (WD 80 (WS 20 19 0xe00a03c092fc08e050603c04a0284e0f0462003c280323802e1e0201481c1a81814816200141d012060061a0040c000) (WD 75 (WS 19 15 0x14025830304804a0609c52100b01e080324804004068b00a1681224018a00195c0212800) (WS 21 18 0x37012c5a0a02d04900c1805a16c2404a00c270081082e080168387a0190480802d03c1e81a028060680184200809000))) (WS 20 18 0xe80921f89a040603004a0204e3a0440d03c20032180201d01c0401a1d0160d0141d8124600c03008210060e804)))))) (WS 21 18 0x14811805060fc0390f01280509c290441001e3500c03c0401481c0d40c052058400281d0121c006018018340080c000))))))))) (WS 20 18 0xa40500284e3c048290442003c280361a834280320282a1e0201481c14816228141d0123800c060061a0040c000))
  h (by decide +kernel)
theorem kLQ
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i\/w+e<=r+g+i)
 (hp:HPass g u n ht)
 (hh3:g=0->u%4=3-> -1<=ht)
 (tw4:(e-u)%4<=1) :
 0<=15*k+21*r-6*e-7*w-15*g+50*i-22*b-44*v+a-(a%2)+6*(2*D)+2*(g-g%16)+24*ht:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩:=hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=e:=by clear * - en;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=r:=by clear * - rn;omega
  have f9:0<=i+k:=by clear * - ki;omega
  have f10:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f11:0<=a:=by clear * - an;omega
  have f12:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f13:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f14:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f16:0<=1+D:=by clear * - lo;omega
  have f17:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f18:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f19:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f20:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f21:0<=15+(16)*(g/16)+(-g):=by clear * -;omega
  have f22:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear * - sh;omega
  have f23:(0<=(2)*i+r+(-2)*w\/0<=(-e)+g+i+r+(-w)):=by clear * - sp;omega
  have f24:0<=g:=by clear * - g0;omega
  have f25:0<=(-g):=by clear * - g0;omega
  have f26:0<=i+r+(-w):=by clear * - wi;omega
  have f27:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f28:(0<=(-v)\/0<=(-w)):=by clear * - z3 ii vn iv;omega
  have f29:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f30:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - tw4;omega
  have f31:0<=2+ht:=by clear * - hl;omega
  have f32:(0<=(-1)+(-4)*(u/4)+u\/0<=ht):=by clear * - h0 g0;first|omega|(by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f33:(0<=2+(4)*(u/4)+(-u)\/0<=1+ht):=by clear * - hh3 g0;first|omega|(by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f34:0<=(-1)+(-2)*(a/2)+(-12)*D+(-32)*(g/16)+(22)*b+(6)*e+(15)*g+(-24)*ht+(-50)*i+(-15)*k+(-21)*r+(44)*v+(7)*w:=by clear * - bad g0;omega
  have f35:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f36:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f37:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f38:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f39:(0<=(-2)+((r-e)/2)\/0<=1+(-((r-e)/2))):=by clear * -;omega
  have f40:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f41:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f42:(0<=(-((e-u)/4))+(3)*(u/4)+(-u)\/0<=(-1)+((e-u)/4)+(-3)*(u/4)+u):=by clear * -;omega
  have f43:(0<=((e-u)/4)+(u/4)\/0<=(-1)+(-((e-u)/4))+(-(u/4))):=by clear * -;omega
  have f44:(0<=1+(-r)\/0<=(-2)+r):=by clear * -;omega
  have f45:(0<=(-1)+(-i)+w\/0<=i+(-w)):=by clear * -;omega
  have f46:(0<=(-1)+D+(2)*(g/16)+(-b)+(-e)+(-g)+ht+(2)*i+k+r+(-2)*v\/0<=(-D)+(-2)*(g/16)+b+e+g+(-ht)+(-2)*i+(-k)+(-r)+(2)*v):=by clear * -;omega
  have f47:(0<=(u/2)+(-2)*(z/8)+(-i)\/0<=(-1)+(-(u/2))+(2)*(z/8)+i):=by clear * -;omega
  have f48:(0<=(-1)+(-((e-u)/4))+(-(u/2))+(z/8)\/0<=((e-u)/4)+(u/2)+(-(z/8))):=by clear * -;omega
  have f49:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  have f50:(0<=(-2)+(2)*(g/16)+(-b)+(-g)+ht+(2)*i+k+r+(-2)*v\/0<=1+(-2)*(g/16)+b+g+(-ht)+(-2)*i+(-k)+(-r)+(2)*v):=by clear * -;omega
  have f51:(0<=(-2)+(g/16)+(-4)*(z/8)+r+u+(-v)\/0<=1+(-(g/16))+(4)*(z/8)+(-r)+(-u)+v):=by clear * -;omega
  have f52:(0<=(u/4)+(-(z/8))\/0<=(-1)+(-(u/4))+(z/8)):=by clear * -;omega
  exact ov (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/16)) (.branch 4 (.leaf ((r-e)/2)) (.leaf ((e-u)/4))))) (.branch 7 (.branch 6 (.leaf (u/4)) (.leaf (u/2))) (.branch 8 (.leaf (z/8)) (.branch 9 (.leaf a) (.leaf b))))) (.branch 15 (.branch 12 (.branch 11 (.leaf e) (.leaf g)) (.branch 13 (.leaf ht) (.branch 14 (.leaf i) (.leaf k)))) (.branch 17 (.branch 16 (.leaf r) (.leaf u)) (.branch 18 (.leaf v) (.branch 19 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=i+k:=by clear * - ki;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f18:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f19:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f20:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f21:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f22:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f23:0<=(-8)+g:=by clear * - ge gd;omega
  have f24:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f25:0<=(-z):=by clear * - zz;omega
  have f26:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f27:0<=(-g)+r:=by clear * - far;omega
  have f28:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have f29:0<=i+(2)*r+(-w):=by clear * - far;omega
  have f30:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f31:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - tw4;omega
  have f32:0<=2+ht:=by clear * - hl;omega
  have f33:0<=(-1)+(-2)*(a/2)+(-12)*D+(-32)*(g/16)+(22)*b+(6)*e+(15)*g+(-24)*ht+(-50)*i+(-15)*k+(-21)*r+(44)*v+(7)*w:=by clear * - bad ge;omega
  have f34:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f35:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f36:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f37:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f38:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f39:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f40:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f41:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  have f42:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f43:(0<=9+(-r)\/0<=(-10)+r):=by clear * -;omega
  have f44:(0<=11+(-w)\/0<=(-12)+w):=by clear * -;omega
  have f45:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f46:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f47:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have f48:(0<=(-1)+(-3)*((e-u)/4)+(u/4)+(-u)\/0<=(3)*((e-u)/4)+(-(u/4))+u):=by clear * -;omega
  have f49:(0<=16+(-w)\/0<=(-17)+w):=by clear * -;omega
  have f50:(0<=(-15)+D+(-(g/8))+(2)*(g/16)+((r-e)/2)+(-b)+(-g)+(2)*ht+(2)*i+r+(-v)+w\/0<=14+(-D)+(g/8)+(-2)*(g/16)+(-((r-e)/2))+b+g+(-2)*ht+(-2)*i+(-r)+v+(-w)):=by clear * -;omega
  have f51:(0<=3+(-2)*((e-u)/4)+b+e+(-i)+(-k)+v\/0<=(-4)+(2)*((e-u)/4)+(-b)+(-e)+i+k+(-v)):=by clear * -;omega
  have f52:(0<=2+D+(5)*(g/16)+((r-e)/2)+(-3)*b+(-2)*g+(3)*ht+(7)*i+(2)*k+(2)*r+(-6)*v+(-w)\/0<=(-3)+(-D)+(-5)*(g/16)+(-((r-e)/2))+(3)*b+(2)*g+(-3)*ht+(-7)*i+(-2)*k+(-2)*r+(6)*v+w):=by clear * -;omega
  have f53:(0<=1+(-(u/4))\/0<=(-2)+(u/4)):=by clear * -;omega
  have f54:(0<=(-1)+(2)*((e-u)/4)+(-(u/2))+(-e)+u\/0<=(-2)*((e-u)/4)+(u/2)+e+(-u)):=by clear * -;omega
  have f55:(0<=(-3)+(-((e-u)/4))\/0<=2+((e-u)/4)):=by clear * -;omega
  have f56:(0<=8+(-u)\/0<=(-9)+u):=by clear * -;omega
  exact ow (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/8)) (.branch 4 (.leaf (g/16)) (.leaf ((r-e)/2))))) (.branch 7 (.branch 6 (.leaf ((e-u)/4)) (.leaf (u/4))) (.branch 8 (.leaf (u/2)) (.branch 9 (.leaf a) (.leaf b))))) (.branch 15 (.branch 12 (.branch 11 (.leaf e) (.leaf g)) (.branch 13 (.leaf ht) (.branch 14 (.leaf i) (.leaf k)))) (.branch 17 (.branch 16 (.leaf r) (.leaf u)) (.branch 18 (.leaf v) (.branch 19 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f51,f52⟩⟩,⟨⟨f53,f54⟩,⟨f55,f56⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f19:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f20:0<=(-z):=by clear * - zz;omega
  have f21:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0<=u:=by clear * - near;omega
  have f23:0<=(-u):=by clear * - near;omega
  have f24:(0<=(-a)+(-2)*g+(2)*n+r+w\/0<=(-2)*g+i+(4)*n+r):=by clear * - near;omega
  have f25:0<=(2)*D+(-g)+i+r:=by clear * - near;omega
  have f26:0<=2+ht+(-n):=by clear * - hn;omega
  have f27:(0<=3+(-n)\/0<=(-3)+ht):=by clear * - hn;omega
  have f28:0<=(-1)+(-2)*(a/2)+(-12)*D+(-32)*(g/16)+(22)*b+(6)*e+(15)*g+(-24)*ht+(-50)*i+(-15)*k+(-21)*r+(44)*v+(7)*w:=by clear * - bad ge;omega
  have f29:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f30:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have f31:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f32:(0<=3+(-D)\/0<=(-4)+D):=by clear * -;omega
  have f33:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  exact ox (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/8)) (.leaf (g/16)))) (.branch 6 (.branch 5 (.leaf ((r-e)/2)) (.leaf (u/2))) (.branch 7 (.leaf a) (.branch 8 (.leaf b) (.leaf e))))) (.branch 14 (.branch 11 (.branch 10 (.leaf g) (.leaf ht)) (.branch 12 (.leaf i) (.branch 13 (.leaf k) (.leaf n)))) (.branch 16 (.branch 15 (.leaf r) (.leaf u)) (.branch 17 (.leaf v) (.branch 18 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨f27,f28⟩⟩,⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f13:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+(2)*u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-2)*u+w+z:=by clear * - ord;omega
  have f16:0<=1+D:=by clear * - lo;omega
  have f17:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f18:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f19:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f20:0<=(-2)*(a/2)+a:=by clear * -;omega
  have f21:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f22:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f23:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f24:0<=(g/8)+(-2)*(g/16):=by clear * - gd;omega
  have f25:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f26:0<=(-8)+g:=by clear * - ge gd;omega
  have f27:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f28:0<=(-z):=by clear * - zz;omega
  have f29:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f30:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f31:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f32:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f33:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f34:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f35:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - tw4;omega
  have f36:0<=2+ht:=by clear * - hl;omega
  have f37:(0<=(-1)+(-4)*(u/4)+u\/0<=1+ht):=by clear * - h1;first|omega|(by_contra! tmp;have a0:=h1 (by omega);omega)
  have f38:(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear * - hs;first|omega|(by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f39:0<=(-1)+(-2)*(a/2)+(-12)*D+(-32)*(g/16)+(22)*b+(6)*e+(15)*g+(-24)*ht+(-50)*i+(-15)*k+(-21)*r+(44)*v+(7)*w:=by clear * - bad ge;omega
  have f40:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f41:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have f42:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have f43:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  have f44:(0<=9+(-r)\/0<=(-10)+r):=by clear * -;omega
  have f45:(0<=4+(-((r-e)/2))\/0<=(-5)+((r-e)/2)):=by clear * -;omega
  have f46:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f47:(0<=9+(-w)\/0<=(-10)+w):=by clear * -;omega
  have f48:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f49:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have f50:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f51:(0<=7+(-r)\/0<=(-8)+r):=by clear * -;omega
  have f52:(0<=(-7)+(-((r-e)/2))+(-2)*((e-u)/4)+(-2)*(u/4)+g\/0<=6+((r-e)/2)+(2)*((e-u)/4)+(2)*(u/4)+(-g)):=by clear * -;omega
  have f53:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f54:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f55:(0<=5+(-u)\/0<=(-6)+u):=by clear * -;omega
  have f56:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f57:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f58:(0<=(-1)+(-ht)\/0<=ht):=by clear * -;omega
  have f59:(0<=16+(-g)\/0<=(-17)+g):=by clear * -;omega
  have f60:(0<=1+(-(u/4))\/0<=(-2)+(u/4)):=by clear * -;omega
  have f61:(0<=11+(-r)\/0<=(-12)+r):=by clear * -;omega
  have f62:(0<=4+(-(u/2))\/0<=(-5)+(u/2)):=by clear * -;omega
  have f63:(0<=22+(-w)\/0<=(-23)+w):=by clear * -;omega
  have f64:(0<=1+(2)*(g/8)+(-a)+(-g)+(-i)+(-r)+(2)*v+w\/0<=(-2)+(-2)*(g/8)+a+g+i+r+(-2)*v+(-w)):=by clear * -;omega
  have f65:(0<=3+(3)*(u/4)+(-u)\/0<=(-4)+(-3)*(u/4)+u):=by clear * -;omega
  have f66:(0<=9+(-k)\/0<=(-10)+k):=by clear * -;omega
  have f67:(0<=5+(-((r-e)/2))\/0<=(-6)+((r-e)/2)):=by clear * -;omega
  have f68:(0<=10+(-u)\/0<=(-11)+u):=by clear * -;omega
  have f69:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f70:(0<=(-3)+(-((e-u)/4))\/0<=2+((e-u)/4)):=by clear * -;omega
  have f71:(0<=2+(-(g/8))\/0<=(-3)+(g/8)):=by clear * -;omega
  have f72:(0<=7+(-((r-e)/2))\/0<=(-8)+((r-e)/2)):=by clear * -;omega
  have f73:(0<=(-4)+(-((e-u)/4))\/0<=3+((e-u)/4)):=by clear * -;omega
  have f74:(0<=20+(-r)\/0<=(-21)+r):=by clear * -;omega
  have f75:(0<=(-2)+(g/16)\/0<=1+(-(g/16))):=by clear * -;omega
  have f76:(0<=(-5)+(-((e-u)/4))\/0<=4+((e-u)/4)):=by clear * -;omega
  have f77:(0<=30+(-w)\/0<=(-31)+w):=by clear * -;omega
  have f78:(0<=15+((r-e)/2)+(-g)\/0<=(-16)+(-((r-e)/2))+g):=by clear * -;omega
  have f79:(0<=15+(-u)\/0<=(-16)+u):=by clear * -;omega
  have f80:(0<=3+(-(u/4))\/0<=(-4)+(u/4)):=by clear * -;omega
  have f81:(0<=42+(-w)\/0<=(-43)+w):=by clear * -;omega
  have f82:(0<=22+(-k)\/0<=(-23)+k):=by clear * -;omega
  have f83:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f84:(0<=21+(-u)\/0<=(-22)+u):=by clear * -;omega
  have f85:(0<=10+(-(u/2))\/0<=(-11)+(u/2)):=by clear * -;omega
  have f86:(0<=15+(-((e-u)/4))+e+(-u)\/0<=(-16)+((e-u)/4)+(-e)+u):=by clear * -;omega
  have f87:(0<=5+((e-u)/4)\/0<=(-6)+(-((e-u)/4))):=by clear * -;omega
  have f88:(0<=4+(-(g/8))\/0<=(-5)+(g/8)):=by clear * -;omega
  have f89:(0<=12+(-(u/2))\/0<=(-13)+(u/2)):=by clear * -;omega
  have f90:(0<=6+((e-u)/4)\/0<=(-7)+(-((e-u)/4))):=by clear * -;omega
  have f91:(0<=(-2)*((e-u)/4)+(2)*(u/4)+(-u)\/0<=(-1)+(2)*((e-u)/4)+(-2)*(u/4)+u):=by clear * -;omega
  have f92:(0<=26+(-k)\/0<=(-27)+k):=by clear * -;omega
  have f93:(0<=5+(-(g/8))\/0<=(-6)+(g/8)):=by clear * -;omega
  have f94:(0<=2+(-(g/16))\/0<=(-3)+(g/16)):=by clear * -;omega
  have f95:(0<=13+(-(u/2))\/0<=(-14)+(u/2)):=by clear * -;omega
  have f96:(0<=27+(-k)\/0<=(-28)+k):=by clear * -;omega
  have f97:(0<=3+(2)*(g/8)+(-((r-e)/2))+(-e)\/0<=(-4)+(-2)*(g/8)+((r-e)/2)+e):=by clear * -;omega
  have f98:(0<=(-1)+(-((e-u)/4))+(-(u/4))\/0<=((e-u)/4)+(u/4)):=by clear * -;omega
  have f99:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have f100:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f101:(0<=7+(-k)\/0<=(-8)+k):=by clear * -;omega
  have f102:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  have f103:(0<=7+(-(u/2))\/0<=(-8)+(u/2)):=by clear * -;omega
  exact oy (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/8)) (.branch 4 (.leaf (g/16)) (.leaf ((r-e)/2))))) (.branch 7 (.branch 6 (.leaf ((e-u)/4)) (.leaf (u/4))) (.branch 8 (.leaf (u/2)) (.branch 9 (.leaf a) (.leaf b))))) (.branch 15 (.branch 12 (.branch 11 (.leaf e) (.leaf g)) (.branch 13 (.leaf ht) (.branch 14 (.leaf i) (.leaf k)))) (.branch 17 (.branch 16 (.leaf r) (.leaf u)) (.branch 18 (.leaf v) (.branch 19 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩,⟨⟨f45,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f51⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f52,⟨f53,f54⟩⟩,⟨f55,⟨f56,f57⟩⟩⟩,⟨⟨f58,⟨f59,f60⟩⟩,⟨⟨f61,f62⟩,⟨f63,f64⟩⟩⟩⟩,⟨⟨⟨f65,⟨f66,f67⟩⟩,⟨f68,⟨f69,f70⟩⟩⟩,⟨⟨f71,⟨f72,f73⟩⟩,⟨⟨f74,f75⟩,⟨f76,f77⟩⟩⟩⟩⟩,⟨⟨⟨⟨f78,⟨f79,f80⟩⟩,⟨f81,⟨f82,f83⟩⟩⟩,⟨⟨f84,⟨f85,f86⟩⟩,⟨⟨f87,f88⟩,⟨f89,f90⟩⟩⟩⟩,⟨⟨⟨f91,⟨f92,f93⟩⟩,⟨f94,⟨f95,f96⟩⟩⟩,⟨⟨f97,⟨f98,f99⟩⟩,⟨⟨f100,f101⟩,⟨f102,f103⟩⟩⟩⟩⟩⟩⟩
private def mB:Lean.RArray Formula:=(a8 27 (a8 13 (a8 6 (a8 3 (a8 1 cU (a8 2 cW di)) (a8 4 (ab (a9 (a7 gm aI))) (a8 5 eV (ab (a9 (a7 (a7 eJ aH) aG)))))) (a8 9 (a8 7 (ab (a9 (a7 (a7 e8 b7) aA))) (a8 8 bL (ab (a9 (a7 aS al))))) (a8 11 (a8 10 (ab (a9 (a7 (a7 lX (ai (-4) 18)) b9))) cZ) (a8 12 (ab (a9 dD)) (ab (a9 (a7 (ai (-16) 5) dD))))))) (a8 20 (a8 16 (a8 14 (ab (a9 (a7 (ai (16) 5) dA))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 aL aG) aK) b9) dA))) (ab (a9 (a7 (a7 (a7 (a7 al aA) aY) bt) dD))))) (a8 18 (a8 17 el (ab (a9 (a7 (a7 bD dU) aK)))) (a8 19 (ab (a9 (a7 (a7 aP dp) aY))) i2))) (a8 23 (a8 21 (ab (aj (a9 (a7 (a7 jl al) im)) (a9 (a7 (a7 dB aA) im)))) (a8 22 (ab (a9 (a7 aS aB))) (ab (a9 (a7 aS aq))))) (a8 25 (a8 24 (ab (a9 (a7 (a7 aA aq) (ai (2) 20)))) (ab (a9 (a7 (a7 aG ap) (ai (-2) 20))))) (a8 26 fD (ab (a9 bJ))))))) (a8 40 (a8 33 (a8 30 (a8 28 (ab (a9 (a7 (a7 (a7 bA aB) cy) cN))) (a8 29 (ab (a9 (a7 (a7 aL eL) aG))) (ab (a9 (a7 (a7 (a7 aP al) cw) aA))))) (a8 31 (ab (a9 (a7 (a7 iz cH) bt))) (a8 32 (ab (a9 (a7 (a7 bH eK) b9))) cv))) (a8 36 (a8 34 (ab o8) (a8 35 (ab (a9 (a7 (a7 aS aG) b9))) (ab (aj dW eo)))) (a8 38 (a8 37 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-13) 1)) (ai (-3) 2)) (ai (-7) 7)) (ai (5) 8)) (ai (13) 9)) (ai (-39) 10)) (ai (-13) 11)) (ai (-12) 15)) (ai (33) 18)) (ai (4) 19)) (ai (-7) 22)))) eA) (a8 39 (ab (aj (a9 aR) i1)) bB)))) (a8 47 (a8 43 (a8 41 (ab (aj (a9 aw) (a9 ma))) (a8 42 (ab (aj (a9 (a7 aF aA)) (a9 (a7 aU aG)))) (ab (aj (a9 (a7 aD bM)) (a9 (a7 aP bH)))))) (a8 45 (a8 44 (ab (aj (a9 (a7 aD aX)) (a9 (a7 aP aC)))) (ab (aj (a9 (a7 aD aY)) (a9 (a7 aP aK))))) (a8 46 dP (ab (aj (a9 bF) (a9 lT)))))) (a8 50 (a8 48 g6 (a8 49 (ab (aj (a9 (a7 ak b9)) yB)) (ab (aj dV (a9 hW))))) (a8 52 (a8 51 ep gx) (a8 53 (ab (aj (a9 lY) se)) fQ))))))
private theorem qO (c:Int.Internal.Linear.Context) (h:present c mB):False:=
 sumFalse c mB
  (WD 37 (WD 38 (WD 39 (WS 13 3 0x413904c814) (WD 20 (WD 40 (WD 41 (WD 42 (WD 43 (WS 18 16 0xf415860503013820486c111a042180fa483c0c0ea482a68080e0162e048a008500199802) (WS 18 16 0x7815b18541a0a0304e021206840cc0fa403c900a868200e0586814180382808420183802)) (WD 44 (WS 13 9 0x1058429414105104041d407202c814) (WD 35 (WD 45 (WD 46 (WD 47 (WS 13 4 0x82f2039018808) (WD 48 (WS 17 20 0x78301417a108c6828182702120d080183e0c1e060d8306870321c181a0b0d0403816280a0a0287004d000) (WD 49 (WD 50 (WD 51 (WS 14 17 0x10668190862817185a20a104020f083620d102e409101c40588128010802) (WS 17 18 0xc0cce0647c31281793050604e082418100607c702468101c071c02c981468091402a60094002)) (WS 16 9 0x10640862085a804c084a08440822081e081a)) (WD 52 (WS 17 20 0x48341a188a0bc605c842302120d08868420c1f180f0306c18341817120a8304c68201c0b0a02870048800) (WS 17 15 0xc1a0d0c43060282f42118609c08481c221a108307c68201c0b0a02870050000))))) (WS 17 16 0x882e2211830a85050182702120d084283a4418220b0d040381610090a020b0045000)) (WS 16 13 0xb05a88461854304e084868426820381620122810600e28085802)) (WD 48 (WS 18 17 0x88603211868580c13b004c021206842060f8183c060a868201a078301a0a02108060e00a2800) (WD 50 (WS 17 15 0x38191f0c11046302a301384091a042381268080e0395016840928023d005c800) (WD 52 (WD 53 (WS 13 4 0x8352119018808) (WS 17 16 0x5035141a0e08c3054302704121a084283c141534080e02c681228051c019b0058000)) (WS 18 16 0x241a0b0645e118904e061213842120f8582238080581e1405870121e02158064600bb000))))))) (WS 17 16 0x442914140609c08483421060f83078283a0c151a080702c2012140422018b0054800)) (WS 19 19 0x18014044141804e080908c108601f0c03c60070220d8441a1102c07054d0080e00b210123302050021e8010b000)) (WD 40 (WD 47 (WS 13 4 0x82f2039018808) (WD 35 (WD 50 (WS 18 18 0xd8191084644140c8280c13808481a108183e060f0883a060a9b0241a081b01c7a05828080e0092000) (WD 46 (WD 52 (WS 18 22 0x241a0605c3419108461417b004c02120d0441a108183e180f01836060d0302e120a818261a088681e0c068280a0e0082000) (WS 18 19 0x306834191084614178304ec013008481c1106842060f860320c0c0302c1a088681e0c068280a0e0089800)) (WS 18 19 0x805c3419108460c13b004c0212088441a108183e060f04030100b0182a1a088681e0c06828080e0085800))) (WD 53 (WS 13 4 0x8352119018808) (WS 19 16 0x3c0d45e11814141204e060909c108481f0903c120549c080a80b110121e0147c019300158000)))) (WS 19 16 0x9a0a0220a0782702848410841e0f83c1e268380f054820808c0b1b0121901066011640109000)))) (WS 18 17 0x3804c021206842060f8183c060a818261a08038180605020120a040600e0a0208806160092000)) (WD 39 (WS 13 3 0x413904c814) (WD 47 (WS 13 4 0x82f2039018808) (WD 52 (WS 17 16 0x983428178c09cd04a08241c111a084303e641e320a8e02c681228051c019b0047000) (WD 35 (WS 16 15 0xe8463068505e304e684a08486842183e381608125810380e280a4002c800) (WD 20 (WS 16 18 0x8286046304e684a08485842183e183c08360834102c102a38163012280848066802d000) (WS 19 15 0xa0a134231204e4e0940c12138210903e12078240a8a80b110121e0107c019300158000)))))))
  h (by decide +kernel)
private def mC:Lean.RArray Formula:=(a8 12 (a8 6 (a8 3 (a8 1 c9 (a8 2 hV (ab (a9 (a7 su aX))))) (a8 4 (ab gp) (a8 5 (ab (a9 (a7 (a7 eJ bx) aB))) (ab (a9 (a7 (a7 e8 bA) aQ)))))) (a8 9 (a8 7 (ab (a9 (a7 b7 aJ))) (a8 8 (ab (a9 (a7 (a7 (a7 (a7 aR (ai (3) 8)) fk) lj) aw))) (ab hR))) (a8 10 bL (a8 11 el (ab (a9 (a7 cB bf))))))) (a8 18 (a8 15 (a8 13 (ab (a9 (a7 b7 aS))) (a8 14 (ab (a9 (a7 (a7 gm dB) av))) (ab (a9 (a7 (a7 bH dI) aw))))) (a8 16 (ab (a9 (a7 ef aZ))) (a8 17 (ab (a9 (a7 aT aB))) (ab (aj (a9 (a7 (a7 e7 aB) av)) (a9 (a7 (a7 e7 b7) aB))))))) (a8 21 (a8 19 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-13) 1)) (ai (-3) 2)) (ai (-7) 5)) (ai (5) 6)) (ai (13) 7)) (ai (-39) 8)) (ai (-13) 9)) (ai (-12) 12)) (ai (33) 13)) (ai (4) 14)) (ai (-7) 15)))) (a8 20 (ab (aj (a9 (a7 aD bM)) (a9 (a7 aP bH)))) bB)) (a8 22 (ab (aj (a9 (a7 bl bE)) (a9 (a7 be bu)))) (a8 23 (ab (aj (a9 (a7 cQ aM)) (a9 (a7 dL aJ)))) (ab (aj (a9 (a7 dY aL)) (a9 (a7 dJ al)))))))))
private theorem qP (c:Int.Internal.Linear.Context) (h:present c mC):False:=
 sumFalse c mC
  (WD 17 (WD 19 (WS 17 16 0xbc130a088204898200c0f6a0735035a818180b34050e0243010340714018e008d802) (WD 20 (WS 13 3 0x40a102c810) (WD 21 (WS 13 5 0x102a4102079014806) (WD 22 (WS 17 14 0xe058d02a60141809910442024481068051c025080e34040e01bd005c800) (WD 23 (WS 17 15 0xc0b8c05030260811040916040181a0c0c34050e024680e28031c011b0059000) (WS 17 14 0x605c482c181402088104858200c0e1a0507024100e1403320109005d000)))))) (WS 16 16 0x60220824581e181c181a18181816681438121810200e280c280688045802c000))
  h (by decide +kernel)
private def mD:Lean.RArray Formula:=(a8 20 (a8 10 (a8 5 (a8 2 (a8 1 cU cW) (a8 3 (ab (a9 (a7 gm ap))) (a8 4 eV (ab (a9 (a7 (a7 eB aH) av)))))) (a8 7 (a8 6 (ab (a9 (a7 (a7 dj b7) aw))) e5) (a8 8 (ab (a9 (a7 (a7 lX gV) aY))) (a8 9 cZ di)))) (a8 15 (a8 12 (a8 11 (ab (a9 (a7 (ai (-16) 3) aJ))) (ab (a9 (a7 (ai (16) 3) aM)))) (a8 13 (ab (a9 (a7 (a7 (a7 (a7 aL av) aG) aY) aI))) (a8 14 (ab (a9 (a7 (a7 (a7 (a7 al aw) aA) aK) aN))) i2))) (a8 17 (a8 16 (ab (a9 (a7 aS aB))) (ab (a9 (a7 (a7 iz cH) aK)))) (a8 18 (ab (a9 (a7 (a7 a_ eK) aY))) (a8 19 (ab (aj (a9 iW) (aj i0 (a9 lz)))) (ab (aj (a9 iW) (aj i0 (a9 (a7 bW dk)))))))))) (a8 30 (a8 25 (a8 22 (a8 21 (ab (a9 (a7 b7 ap))) bL) (a8 23 (ab bO) (a8 24 (ab (a9 (a7 (a7 (a7 bD aM) aS) av))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-13) 1)) (ai (-3) 4)) (ai (-7) 7)) (ai (5) 8)) (ai (13) 9)) (ai (-39) 10)) (ai (-13) 11)) (ai (-12) 14)) (ai (33) 16)) (ai (4) 17)) (ai (-7) 18))))))) (a8 27 (a8 26 ew bB) (a8 28 e6 (a8 29 dP (ab (aj (a9 (a7 ak aL)) o6)))))) (a8 35 (a8 32 (a8 31 (ab (aj dW gq)) (ab (aj (a9 (a7 ak ap)) ss))) (a8 33 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bQ dH) aZ) aH) dC) (ai (6) 10)) dB) aC) av) (ai (-5) 16)) aN)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 lU e9) aT) b7) fk) (ai (-6) 10)) dI) aX) aw) (ai (5) 16)) aI)))) (a8 34 (ab (aj cq (a9 lZ))) (ab (aj (a9 (a7 aP aw)) (a9 (a7 aD av))))))) (a8 38 (a8 36 (ab (aj (a9 (a7 aP aY)) (a9 (a7 aD aK)))) (a8 37 (ab (aj (a9 (a7 aX aY)) (a9 (a7 yH aK)))) (ab (aj (a9 (a7 ak aY)) yD)))) (a8 39 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 bD bj) aM) gT) al) cy) aN)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 o9 aR) aJ) eM) aL) bZ) aI)))) (a8 40 (ab (aj (a9 (a7 (a7 (a7 bH (ai (-8) 3)) bj) aS)) (a9 (a7 (a7 (a7 fM (ai (8) 3)) aR) bo)))) (ab (aj (a9 ly) (a9 (a7 bm al))))))))))
private theorem qQ (c:Int.Internal.Linear.Context) (h:present c mD):False:=
 sumFalse c mD
  (WD 25 (WS 13 4 0x8192031014806) (WD 18 (WS 12 2 0x82482a) (WD 18 (WS 12 2 0x82482c) (WD 26 (WS 13 3 0x40d1038810) (WD 27 (WD 28 (WD 29 (WS 17 15 0x3e0e87070a036601a080c3405c882a301118080c03c881a2c0942038d019e802) (WD 30 (WD 31 (WS 15 15 0x1a0f881d2836606820c3417082a30446080c0f081a6024a03b0014000) (WD 32 (WS 15 13 0x6040107440c0817082c2050c08840c1812101d2030c010800) (WD 33 (WS 15 13 0x1042208100d881a202e2054c0a0410081e20342038c012000) (WD 34 (WS 14 9 0x1044610a03e60e102c40610122038802) (WD 35 (WS 17 15 0x22118c088303c981b0c0d01060682e3415420a0304418200c0f1a0687004b800) (WD 36 (WS 13 5 0x104842320e104081e) (WS 15 15 0x412381b30341061a0b841548283044408080f081a6024c03b4013000))))))) (WS 16 15 0x303c103a903630340830682e082a682818221820181e081a280e60024000))) (WS 17 16 0x481c580d9206820320c184e0b85054f828241112080903c281a40092203820113002)) (WD 37 (WD 19 (WS 12 2 0x82682a) (WD 19 (WS 12 2 0x82682c) (WD 30 (WD 38 (WS 15 13 0x684c6078812981a58321060e0a0c111820303d8021c015000) (WD 39 (WS 13 12 0x827213109482441920a905081a40b2021008800) (WS 13 7 0x413904c82e40a202900c800))) (WD 39 (WS 18 18 0x9c138803c200d890344e0902032060c0282a140a0482212080481e0a06938162203948082a0113002) (WS 13 7 0x413904c82e40a202900c800))))) (WD 39 (WD 38 (WS 16 18 0xa84c504e284a38366034282418321030382c30223020301e38182816300e8808a0021000) (WD 36 (WS 15 15 0x4121026404e206c80908150820103c406900b1012101c40210020802) (WD 40 (WS 18 18 0x414040489c138c036240d13824060c0182a1208828200a078181a4e05890122603938082e0114002) (WS 16 17 0x1050d04e303468240830082a402818221820181e081a68163012280e680828046002)))) (WD 19 (WS 12 2 0x82682a) (WD 19 (WS 12 2 0x82682c) (WS 13 7 0x209a09c82e40a202900c800))))))))))
  h (by decide +kernel)
private def mI:Lean.RArray Formula:=(a8 30 (a8 15 (a8 7 (a8 3 (a8 1 cF (a8 2 cW ei)) (a8 5 (a8 4 (ab (a9 (a7 jk b9))) eV) (a8 6 (ab (a9 (a7 (a7 dU aH) aq))) (ab (a9 (a7 (a7 dp b7) ap)))))) (a8 11 (a8 9 (a8 8 (ab (a9 (a7 (a7 (a7 (a7 aT lk) eC) o1) bF))) cZ) (a8 10 (ab (a9 bG)) (ab (a9 (a7 (ai (-16) 2) aJ))))) (a8 13 (a8 12 (ab (a9 (a7 (ai (16) 2) aM))) (ab (a9 (a7 (a7 (a7 (a7 aQ aq) aN) bF) bq)))) (a8 14 (ab (a9 (a7 (a7 (a7 (a7 aB ap) aI) ci) bG))) el)))) (a8 22 (a8 18 (a8 16 (ab (a9 (a7 (a7 bD eB) aN))) (a8 17 (ab (a9 (a7 (a7 aP dj) aI))) i2)) (a8 20 (a8 19 (ab (a9 (a7 al aC))) (ab (a9 (a7 al aK)))) (a8 21 (ab (a9 (a7 (a7 ap aK) (ai (2) 21)))) (ab (a9 (a7 (a7 aq aY) (ai (-2) 21))))))) (a8 26 (a8 24 (a8 23 (ab (a9 dD)) (ab (a9 (a7 (a7 (a7 bA aC) eQ) dA)))) (a8 25 (ab (a9 (a7 (a7 aQ eD) aq))) (ab (a9 (a7 (a7 (a7 aP aB) eF) ap))))) (a8 28 (a8 27 (ab (a9 (a7 (a7 eR cw) ci))) (ab (a9 (a7 (a7 bu eL) bF)))) (a8 29 (ab (a9 (a7 (a7 eM al) aq))) (ab (a9 (a7 (a7 (a7 aP gT) aL) ap)))))))) (a8 45 (a8 37 (a8 33 (a8 31 (ab (aj dW (aj (a9 (a7 (a7 dC al) aq)) (aj (a9 (a7 (a7 (a7 aP bu) aX) aI)) (aj (a9 (a7 (a7 (a7 (a7 aP bu) aM) aS) aX)) (a9 (a7 (a7 (a7 bu bA) b7) cy))))))) (a8 32 (ab (a9 (a7 ef aJ))) (ab (a9 bq)))) (a8 35 (a8 34 (ab (a9 (a7 b7 b9))) (ab (a9 (a7 (a7 jl aq) ci)))) (a8 36 (ab (a9 (a7 (a7 (a7 bA fk) ap) bF))) (ab (a9 (a7 (a7 (a7 al bZ) o1) bF)))))) (a8 41 (a8 39 (a8 38 (ab (a9 (a7 (a7 (a7 (a7 (a7 aF eN) jV) (ai (5) 11)) (ai (4) 16)) (ai (-5) 20)))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-13) 1)) (ai (-3) 3)) (ai (-7) 7)) (ai (5) 8)) (ai (13) 9)) (ai (-39) 11)) (ai (-13) 12)) (ai (-12) 16)) (ai (33) 19)) (ai (4) 20)) (ai (-7) 23))))) (a8 40 bB (ab (aj (a9 (a7 dJ bE)) (a9 (a7 dY bu)))))) (a8 43 (a8 42 (ab (aj (a9 (a7 dJ aQ)) (a9 (a7 dY aB)))) (ab (aj (a9 (a7 bI bo)) (a9 (a7 bC aS))))) (a8 44 (ab (aj (a9 (a7 cQ aR)) (a9 (a7 dL bj)))) (ab (aj dV (a9 hW))))))) (a8 52 (a8 48 (a8 46 (ab (aj (a9 iW) yv)) (a8 47 (ab (aj (a9 (a7 bI bf)) (a9 (a7 bC a_)))) (ab (aj (a9 (a7 cj cN)) (a9 (a7 cT bJ)))))) (a8 50 (a8 49 dQ (ab (aj (a9 (a7 cQ aQ)) (a9 (a7 dL aB))))) (a8 51 (ab (aj (a9 (a7 bI cN)) (a9 (a7 bC bJ)))) (ab (aj eT (a9 lW)))))) (a8 56 (a8 54 (a8 53 (ab (aj (a9 (a7 cQ bo)) (a9 (a7 dL aS)))) (ab (aj (a9 (a7 (ao 22) aR)) (a9 (a7 (aW (ao 23)) bj))))) (a8 55 (ab (aj (a9 (a7 cQ bf)) (a9 (a7 dL a_)))) (ab (aj (a9 (a7 aF bM)) (a9 (a7 aU bH)))))) (a8 58 (a8 57 (ab (aj (a9 (a7 fo cN)) (a9 (a7 hT bJ)))) (ab (aj (a9 (a7 (ao 15) bf)) (a9 (a7 ef a_))))) (a8 59 (ab (aj (a9 (a7 jS cN)) (a9 (a7 (aW (ao 17)) bJ)))) (ab (aj (a9 iI) (a9 iN)))))))))
private theorem qR (c:Int.Internal.Linear.Context) (h:present c mI):False:=
 sumFalse c mI
  (WD 30 (WS 18 19 0x983c0a1314844220f878361e0d0782e1e0b0f0261e08a081c26061b01252041500e3202018049a0093800) (WD 30 (WS 16 18 0x983c104c2844b03e30363034302e302c60263022d01c70122810680e50087006d802b000) (WD 30 (WS 17 18 0x9078184c08242e110707c482e2416240989045381c240c3c0497020c00e3c040a012d004c800) (WD 30 (WD 39 (WS 13 3 0x4139044810) (WD 40 (WD 41 (WS 18 16 0x40148604e0c0f0104c2a110b03e060e030243407070122a040e80e140209006880115802) (WD 42 (WS 15 10 0x202a105020782120422203e307440904082004) (WD 43 (WD 44 (WD 46 (WS 13 6 0x20b885882a20e1018808) (WD 47 (WS 18 20 0x6817b005c28140904e400f0204c14110e042200e0682e1a0b0d02826090182268070e01234039800a6c0095800) (WD 48 (WS 19 19 0x140180802f0604e0607804130142201838100542009818120d01c0a02c1c04814080680e0a0101c0186c010e000) (WS 21 19 0x500180040ac1b050060270840f004098068440841c084090020401a01c0080c0500501e0240681006c070280201800c1b802)))) (WS 18 18 0xac160b0562e148604e0c0f0104c1411018380c09058203407058183204850100e03850084c018a802)) (WS 19 18 0x2502b470504209d640f030260204a3a09006119641c590240304494079480e2501a0a02452038d0043e802)))) (WD 43 (WD 41 (WS 19 14 0x188290c0503009c101302424270443407cd0070e009270106501c50022c0024e802) (WD 44 (WD 45 (WS 19 17 0x4505a220ac1814060270204c2109044110401f228321104068070440c16812220202802070013d800) (WD 48 (WD 46 (WD 49 (WS 14 11 0x10624171858211103e204080e20308088010802) (WD 50 (WD 51 (WS 18 22 0x84198c06462188505a48158604e0c0f0104c1411018380a0c0302e0c0b0602824080d01c2406100120804050081c00a5800) (WS 14 9 0x2866c170848211103e204180c6020806)) (WS 13 7 0x41920b88584152099018808))) (WS 20 16 0x1305c80060030500604e0104c02844070420d01c0801607012028100680e0980a028080d80213800)) (WS 21 21 0x1700601002b0781381e0780504c1242200c1080f0700f02e07816078098200404101c0800c05c0506602415810144070700209700424000))) (WS 18 16 0x9416088522c158305018138104c1a110582034070581832048681014038500834018c002))) (WD 48 (WS 21 15 0x4c0180340ac03050030270041300309409848030200340781a03413016010040140100e00416000) (WD 44 (WD 52 (WS 17 9 0x30688030021201088183a080a0204040081000) (WD 53 (WD 54 (WS 13 6 0x20d906842c20e1018808) (WD 55 (WD 56 (WS 19 21 0x8070a00dc601b030270303c020980a1103821018380405c080b02014010241a038140583809008100d01c300286c0111000) (WS 19 19 0x401c280370604e0607804130142201838100542009818120d01c0a02c1c04814080680e0a0101c0186c010e000)) (WS 21 19 0x5c01b8400d41e04e0781e01413049088078380781204008082038100180b80a0cc048490202880e0c80400c0189700436000))) (WD 55 (WS 22 16 0x8801b83406a0301380603c0081300384a0421200c04000c0e0060240680781a01a0880580300803800823000) (WD 51 (WD 57 (WS 17 10 0x60e5006e042c021201088101404080603030102004) (WD 58 (WS 17 20 0x903a501c9809c603c102614121408830382417120b120501824d00e38048b020d00e5005180136005d800) (WD 59 (WS 19 19 0x1401d8803a070660c09c0c0f008260284403070200a84013030241a038140583809028100d01c140206c0107000) (WS 18 17 0x1007648138903c0c13080483e110483824092701c0405150123e041380e3c020b004a200a5000)))) (WD 58 (WS 20 20 0x2407423066d006e1204e0903c0304c0e04815844048380902e0902c120282701c0d014150120c8101380e0f0082880228000) (WD 59 (WS 19 19 0x1401d8803a0604e0607804130142201838100542009818120d01c0a02c1c04814080680e0a0101c0186c010e000) (WS 18 17 0x100762c199204e240f0304c20120f844120e090249c070101454048f8104e038f008a200a5000))))))) (WS 18 17 0x2505840181204e240f0304c20120f844120e090249c070101454048f8104e038f0082c0128802)))))) (WS 18 14 0x240f0304c3e12170441c0f890229c07150125c041380e600229004a200ab000)))))
  h (by decide +kernel)
theorem kLV {j:ℕ} {m t xx0 yn H:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j)
 (mid:Middle69 i v k r e w g a)
 (mh:-i<=m)
 (th:-i<=t)
 (tx:t+2*xx0=r)
 (xxn:0<=xx0)
 (yn0:0<=yn)
 (am:a+m=2*t+yn)
 (hlow:m-(m-w)%2<=H)
 (hhi:0<u->r+i<2*g->min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a)<=H)
 (evD:u=0->D%2=0) :
 0<=13*k+12*r-5*e-4*w-13*g+39*i+7*b-33*v+3*a-3*(a%2)+13*(1*D)+7*z+3*H:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) zd
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=i+k:=by clear * - ki;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(-16)*(z/16)+z:=by clear * - zd;omega
  have f13:0<=(16)*(z/16)+(-z):=by clear * - zd;omega
  have f14:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f16:0<=1+D:=by clear * - lo;omega
  have f17:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f18:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f19:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f20:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear * - sh;omega
  have f21:0<=i+m:=by clear * - mh;omega
  have f22:0<=i+t:=by clear * - th;omega
  have f23:0<=(-r)+t+(2)*xx0:=by clear * - tx;omega
  have f24:0<=r+(-t)+(-2)*xx0:=by clear * - tx;omega
  have f25:0<=xx0:=by clear * - xxn;omega
  have f26:0<=yn:=by clear * - yn0;omega
  have f27:0<=a+m+(-2)*t+(-yn):=by clear * - am;omega
  have f28:0<=(-k)+(-2)*((r-k)/2)+r:=by clear * -;omega
  have f29:0<=1+k+(2)*((r-k)/2)+(-r):=by clear * -;omega
  have f30:0<=1+(-m)+(2)*((m-w)/2)+w:=by clear * -;omega
  have f31:0<=H+(-2)*((m-w)/2)+(-w):=by clear * - hlow;omega
  have f32:0<=g:=by clear * - g0;omega
  have f33:0<=(-g):=by clear * - g0;omega
  have f34:0<=i+r+(-w):=by clear * - wi;omega
  have f35:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f36:0<=(-1)+(-6)*(a/2)+(-13)*D+(-3)*H+(-7)*b+(5)*e+(13)*g+(-39)*i+(-13)*k+(-12)*r+(33)*v+(4)*w+(-7)*z:=by clear * - bad g0;omega
  have f37:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f38:(0<=(-(z/16))\/0<=(-1)+(z/16)):=by clear * -;omega
  have f39:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f40:(0<=(-((r-k)/2))\/0<=(-1)+((r-k)/2)):=by clear * -;omega
  have f41:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have f42:(0<=(-2)+(-H)\/0<=1+H):=by clear * -;omega
  have f43:(0<=(-2)+(-((m-w)/2))\/0<=1+((m-w)/2)):=by clear * -;omega
  have f44:(0<=(-2)+(-u)\/0<=1+u):=by clear * -;omega
  have f45:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f46:(0<=(-xx0)\/0<=(-1)+xx0):=by clear * -;omega
  have f47:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f48:(0<=(-1)+(-w)\/0<=w):=by clear * -;omega
  have f49:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f50:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have f51:(0<=(-((m-w)/2))\/0<=(-1)+((m-w)/2)):=by clear * -;omega
  have f52:(0<=(-1)+(-((m-w)/2))\/0<=((m-w)/2)):=by clear * -;omega
  have f53:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  exact qO (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf H) (.branch 4 (.leaf ((r-e)/2)) (.leaf (u/2))))) (.branch 8 (.branch 6 (.leaf (z/16)) (.branch 7 (.leaf a) (.leaf b))) (.branch 9 (.leaf e) (.branch 10 (.leaf g) (.leaf i))))) (.branch 17 (.branch 14 (.branch 12 (.leaf k) (.branch 13 (.leaf m) (.leaf ((m-w)/2)))) (.branch 15 (.leaf ((r-k)/2)) (.branch 16 (.leaf r) (.leaf t)))) (.branch 20 (.branch 18 (.leaf u) (.branch 19 (.leaf v) (.leaf w))) (.branch 21 (.leaf xx0) (.branch 22 (.leaf yn) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩,⟨⟨f33,⟨f34,f35⟩⟩,⟨⟨f36,f37⟩,⟨f38,f39⟩⟩⟩⟩,⟨⟨⟨f40,⟨f41,f42⟩⟩,⟨⟨f43,f44⟩,⟨f45,f46⟩⟩⟩,⟨⟨f47,⟨f48,f49⟩⟩,⟨⟨f50,f51⟩,⟨f52,f53⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=i+k:=by clear * - ki;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=1+D:=by clear * - lo;omega
  have f11:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f12:0<=i+m:=by clear * - mh;omega
  have f13:0<=1+(-m)+(2)*((m-w)/2)+w:=by clear * -;omega
  have f14:0<=H+(-2)*((m-w)/2)+(-w):=by clear * - hlow;omega
  have f15:0<=(-16)+g:=by clear * - ge gd;omega
  have f16:0<=(-g)+r:=by clear * - far;omega
  have f17:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have f18:0<=(-1)+(-6)*(a/2)+(-13)*D+(-3)*H+(-7)*b+(5)*e+(13)*g+(-39)*i+(-13)*k+(-12)*r+(33)*v+(4)*w+(-7)*z:=by clear * - bad ge;omega
  have f19:(0<=(-2)+(-H)\/0<=1+H):=by clear * -;omega
  have f20:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f21:(0<=7+(-((r-e)/2))\/0<=(-8)+((r-e)/2)):=by clear * -;omega
  have f22:(0<=10+(-k)\/0<=(-11)+k):=by clear * -;omega
  have f23:(0<=(-10)+(-((m-w)/2))\/0<=9+((m-w)/2)):=by clear * -;omega
  exact qP (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf H) (.leaf ((r-e)/2)))) (.branch 6 (.branch 5 (.leaf a) (.leaf b)) (.branch 7 (.leaf e) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf i) (.leaf k)) (.branch 11 (.leaf m) (.leaf ((m-w)/2)))) (.branch 14 (.branch 13 (.leaf r) (.leaf v)) (.branch 15 (.leaf w) (.leaf z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=r:=by clear * - rn;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(-16)*(g/16)+g:=by clear * - gd;omega
  have f11:0<=(16)*(g/16)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f14:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f15:0<=i+m:=by clear * - mh;omega
  have f16:0<=1+(-m)+(2)*((m-w)/2)+w:=by clear * -;omega
  have f17:0<=H+(-2)*((m-w)/2)+(-w):=by clear * - hlow;omega
  have f18:(0<=(-1)+(-u)\/(0<=(-1)+u\/0<=D+(-2)*(D/2))):=by clear * - evD;first|omega|(by_contra! tmp;have a0:=evD (by omega);omega)
  have f19:(0<=(-1)+(-u)\/(0<=(-1)+u\/0<=(-D)+(2)*(D/2))):=by clear * - evD;first|omega|(by_contra! tmp;have a0:=evD (by omega);omega)
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=u:=by clear * - near;omega
  have f22:0<=(-u):=by clear * - near;omega
  have f23:0<=D+(-g)+i+r:=by clear * - near;omega
  have f24:0<=(-1)+(-6)*(a/2)+(-13)*D+(-3)*H+(-7)*b+(5)*e+(13)*g+(-39)*i+(-13)*k+(-12)*r+(33)*v+(4)*w+(-7)*z:=by clear * - bad ge;omega
  have f25:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f26:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f27:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f28:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f29:(0<=(-1)+(-k)\/0<=k):=by clear * -;omega
  have f30:(0<=(-z)\/0<=(-1)+z):=by clear * -;omega
  have f31:(0<=(-1)+(-v)\/0<=v):=by clear * -;omega
  have f32:(0<=(a/2)+(2)*D+b+(-e)+(-2)*g+(6)*i+(2)*k+((m-w)/2)+r+(-5)*v+z\/0<=(-1)+(-(a/2))+(-2)*D+(-b)+e+(2)*g+(-6)*i+(-2)*k+(-((m-w)/2))+(-r)+(5)*v+(-z)):=by clear * -;omega
  have f33:(0<=(-w)\/0<=(-1)+w):=by clear * -;omega
  have f34:(0<=1+(-r)\/0<=(-2)+r):=by clear * -;omega
  have f35:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  have f36:(0<=(-((m-w)/2))+(-w)\/0<=(-1)+((m-w)/2)+w):=by clear * -;omega
  have f37:(0<=(-1)+(-w)\/0<=w):=by clear * -;omega
  have f38:(0<=D+((r-e)/2)+(-g)+(2)*i+k+(-2)*v+z\/0<=(-1)+(-D)+(-((r-e)/2))+g+(-2)*i+(-k)+(2)*v+(-z)):=by clear * -;omega
  have f39:(0<=(D/2)+(-8)*(g/16)+((r-e)/2)+i\/0<=(-1)+(-(D/2))+(8)*(g/16)+(-((r-e)/2))+(-i)):=by clear * -;omega
  have f40:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  exact qQ (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (D/2)) (.leaf (g/16)))) (.branch 6 (.branch 5 (.leaf H) (.leaf ((r-e)/2))) (.branch 7 (.leaf a) (.branch 8 (.leaf b) (.leaf e))))) (.branch 14 (.branch 11 (.branch 10 (.leaf g) (.leaf i)) (.branch 12 (.leaf k) (.branch 13 (.leaf m) (.leaf ((m-w)/2))))) (.branch 16 (.branch 15 (.leaf r) (.leaf u)) (.branch 17 (.leaf v) (.branch 18 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨f38,⟨f39,f40⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(-16)*(g/16)+g:=by clear * - gd;omega
  have f11:0<=(16)*(g/16)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f14:0<=1+D:=by clear * - lo;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=i+m:=by clear * - mh;omega
  have f19:0<=i+t:=by clear * - th;omega
  have f20:0<=(-r)+t+(2)*xx0:=by clear * - tx;omega
  have f21:0<=r+(-t)+(-2)*xx0:=by clear * - tx;omega
  have f22:0<=yn:=by clear * - yn0;omega
  have f23:0<=a+m+(-2)*t+(-yn):=by clear * - am;omega
  have f24:0<=(-k)+(-2)*((r-k)/2)+r:=by clear * -;omega
  have f25:0<=1+k+(2)*((r-k)/2)+(-r):=by clear * -;omega
  have f26:0<=1+(-m)+(2)*((m-w)/2)+w:=by clear * -;omega
  have f27:0<=H+(-2)*((m-w)/2)+(-w):=by clear * - hlow;omega
  have f28:0<=(-2)*((r+i)/2)+i+r:=by clear * -;omega
  have f29:0<=1+(2)*((r+i)/2)+(-i)+(-r):=by clear * -;omega
  have f30:(0<=(-u)\/(0<=(-2)*g+i+r\/(0<=1+H+(-m)+(-u)\/(0<=1+H+(-g)+((r+i)/2)+(-m)\/0<=H+a+e+(-2)*r)))):=by clear * - hhi;first|omega|(by_contra! tmp;have a0:=hhi (by omega) (by omega);omega)
  have f31:0<=(-16)+g:=by clear * - ge gd;omega
  have f32:0<=(-z):=by clear * - zz;omega
  have f33:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f34:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f35:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f36:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f37:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f38:0<=(-1)+(-6)*(a/2)+(-13)*D+(-3)*H+(-7)*b+(5)*e+(13)*g+(-39)*i+(-13)*k+(-12)*r+(33)*v+(4)*w+(-7)*z:=by clear * - bad ge;omega
  have f39:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f40:(0<=9+(-H)\/0<=(-10)+H):=by clear * -;omega
  have f41:(0<=9+(-k)\/0<=(-10)+k):=by clear * -;omega
  have f42:(0<=5+(-((r+i)/2))\/0<=(-6)+((r+i)/2)):=by clear * -;omega
  have f43:(0<=10+(-(u/2))\/0<=(-11)+(u/2)):=by clear * -;omega
  have f44:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f45:(0<=(-1)+(-((r-k)/2))\/0<=((r-k)/2)):=by clear * -;omega
  have f46:(0<=5+(-((r-e)/2))\/0<=(-6)+((r-e)/2)):=by clear * -;omega
  have f47:(0<=6+(-xx0)\/0<=(-7)+xx0):=by clear * -;omega
  have f48:(0<=1+(-(g/16))\/0<=(-2)+(g/16)):=by clear * -;omega
  have f49:(0<=10+(-k)\/0<=(-11)+k):=by clear * -;omega
  have f50:(0<=5+(-xx0)\/0<=(-6)+xx0):=by clear * -;omega
  have f51:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f52:(0<=10+(-((r+i)/2))\/0<=(-11)+((r+i)/2)):=by clear * -;omega
  have f53:(0<=22+(-(u/2))\/0<=(-23)+(u/2)):=by clear * -;omega
  have f54:(0<=10+(-((r-e)/2))\/0<=(-11)+((r-e)/2)):=by clear * -;omega
  have f55:(0<=2+(-(g/16))\/0<=(-3)+(g/16)):=by clear * -;omega
  have f56:(0<=11+(-xx0)\/0<=(-12)+xx0):=by clear * -;omega
  have f57:(0<=15+(-((r-e)/2))\/0<=(-16)+((r-e)/2)):=by clear * -;omega
  have f58:(0<=16+(-xx0)\/0<=(-17)+xx0):=by clear * -;omega
  have f59:(0<=3+(-(g/16))\/0<=(-4)+(g/16)):=by clear * -;omega
  exact qR (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (a/2)) (.branch 2 (.leaf D) (.leaf (g/16)))) (.branch 4 (.leaf H) (.branch 5 (.leaf ((r-e)/2)) (.leaf (u/2))))) (.branch 9 (.branch 7 (.leaf a) (.branch 8 (.leaf b) (.leaf e))) (.branch 10 (.leaf g) (.branch 11 (.leaf ((r+i)/2)) (.leaf i))))) (.branch 18 (.branch 15 (.branch 13 (.leaf k) (.branch 14 (.leaf m) (.leaf ((m-w)/2)))) (.branch 16 (.leaf ((r-k)/2)) (.branch 17 (.leaf r) (.leaf t)))) (.branch 21 (.branch 19 (.leaf u) (.branch 20 (.leaf v) (.leaf w))) (.branch 22 (.leaf xx0) (.branch 23 (.leaf yn) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f16,f17⟩⟩,⟨⟨f18,f19⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f22,f23⟩,⟨f24,f25⟩⟩,⟨⟨f26,f27⟩,⟨f28,f29⟩⟩⟩⟩⟩,⟨⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨⟨f33,f34⟩,⟨f35,f36⟩⟩⟩,⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,f44⟩⟩⟩⟩,⟨⟨⟨f45,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f51⟩⟩⟩,⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,f59⟩⟩⟩⟩⟩⟩
private def ks:Lean.RArray Formula:=(a8 21 (a8 10 (a8 5 (a8 2 (a8 1 bL cU) (a8 3 (ab (a9 (a7 bo aG))) (a8 4 (ab (a9 (a7 iy dA))) (ab (a9 eR))))) (a8 7 (a8 6 (ab (a9 (a7 (a7 eH aX) ci))) (ab (a9 (a7 (a7 je aC) bF)))) (a8 8 fD (a8 9 (ab (a9 (a7 aG aq))) (ab (a9 (a7 (a7 (a7 (a7 bo (ai (3) 15)) bZ) (ai (-4) 22)) bq))))))) (a8 15 (a8 12 (a8 11 cv (ab (a9 (a7 hN aw)))) (a8 13 (ab (a9 (a7 (ai (-8) 8) (aO 24)))) (a8 14 (ab (a9 (a7 (ai (8) 8) (aV 24)))) (ab (a9 (a7 (a7 (a7 (a7 ap ci) (ai (4) 21)) bq) (aV 24))))))) (a8 18 (a8 16 (ab (a9 (a7 (a7 (a7 (a7 aq bF) (ai (-4) 21)) bG) (aO 24)))) (a8 17 (ab (a9 (a7 (a7 bD e7) bJ))) (ab (a9 (a7 (a7 aP dF) cN))))) (a8 19 (ab (a9 (a7 cB aM))) (a8 20 (ab (a9 (a7 lr dj))) e5))))) (a8 31 (a8 26 (a8 23 (a8 22 (ab (a9 aw)) (ab (a9 (a7 (a7 aG ci) bq)))) (a8 24 (ab (a9 (a7 bu aG))) (a8 25 dM fH))) (a8 28 (a8 27 ei di) (a8 29 (ab (a9 (a7 (a7 fu dp) bG))) (a8 30 (ab (a9 (a7 (a7 dU al) bq))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-508) 0)) (ai (-1860) 1)) (ai (-9248) 5)) (ai (4995) 10)) (ai (-140) 11)) (ai (-769) 12)) (ai (339) 13)) (ai (465) 14)) (ai (-10000) 15)) (ai (-2483) 16)) (ai (-212) 17)) (ai (-68) 18)) (ai (-444) 19)) (ai (-1275) 20)) (ai (4950) 22)) (ai (1889) 23)))))))) (a8 36 (a8 33 (a8 32 eA bB) (a8 34 (ab (aj (a9 (a7 ak bx)) o7)) (a8 35 (ab iY) gr))) (a8 39 (a8 37 ew (a8 38 (ab (aj (a9 (a7 (a7 eh aA) bF)) (a9 (a7 (a7 a_ aG) ci)))) (ab (aj (a9 (a7 aP ap)) (a9 (a7 aD aq)))))) (a8 40 (ab (aj (a9 dA) (a9 (a7 ak dD)))) (a8 41 (ab (aj (a9 (a7 (a7 (a7 (a7 eh aS) (ai (-3) 15)) ap) (ai (2) 22))) (a9 (a7 (a7 (a7 (a7 a_ bo) (ai (3) 15)) aq) (ai (-2) 22))))) (ab (aj (a9 (a7 aZ aH)) (a9 (a7 (a7 ak aT) b7))))))))))
private theorem oz (c:Int.Internal.Linear.Context) (h:present c ks):False:=
 sumFalse c ks
  (WD 31 (WD 32 (WS 13 3 0x4101048814) (WD 33 (WS 13 4 0x8212039018808) (WD 34 (WD 35 (WD 38 (WD 39 (WD 36 (WS 16 4 0x8048082840260816) (WD 40 (WS 13 6 0x20a08384172049008800) (WD 41 (WS 15 8 0x80a42130422203e1058808040f081a) (WS 25 21 0x13ec05204602848401209be09c0fe04000041e01180e804406c0de03403501906020c01d1054d980221d101009f60704fb0300ed01227880802a60210910081e3800)))) (WS 14 8 0x813904c411a04420e082e2048802)) (WD 41 (WD 40 (WS 13 6 0x20a08384172049008800) (WD 36 (WS 16 4 0x8048082840260816) (WS 25 21 0x12100480460284e701481fc08062c03e00041e01180e804406c0de03403501906020c09e20580e882a4e701009ce0784e70340ed012054c04137c0190910086c2800))) (WS 25 23 0x4fb01489e20980fe04000041e01180e808c07002203606f01a01a80c830106004602e01c4142420099b300443a202013ec0e09f606024202c133012054c04137c01911d008bf9800))) (WD 36 (WS 16 4 0x8048082840260816) (WD 40 (WS 13 6 0x20a08384172049008800) (WD 41 (WS 25 21 0x17fc05290802402301181fc08085c03e00041e01180e804406c0de03403501906020c0afa0580e882a5ff0100bfe0785ff0340ed012054c0417dc0191a9008866800) (WS 26 22 0x517014811805090801202a604207f010000103c02300e804403606f00d00d40320c040c01d102a45c80887440200a2e07028b8181126048293810047203815300a3886010636800))))) (WD 36 (WS 16 4 0x8048082840260816) (WD 41 (WS 25 22 0x27380a521004838442203f8100c5807c00083c02301d01180e004406c0de03403501906020c008c05c4f102c07441527380804e703c27381a09980902a60209be00c88e804) (WS 25 23 0x3a8014a42009050c0440a982103f810000107804603a02301c00880d81bc06806a0320c041801180b81d1054af20221d101007500703a80301dc81217a40802a602847200c7e5004)))))) (WD 32 (WS 13 3 0x4101048814) (WD 37 (WS 13 5 0x104a41c20b905880e) (WD 36 (WS 16 4 0x8048082840260816) (WD 33 (WS 13 4 0x8212039018808) (WS 26 19 0x2a6042908012011804a07f010074403e00040f008c03a01100d81bc03403500c830103007fe0b01d102a1356048008010024203815300a3ab60106c2800))))))
  h (by decide +kernel)
private def kt:Lean.RArray Formula:=(a8 34 (a8 17 (a8 8 (a8 4 (a8 2 (a8 1 di dM) (a8 3 (ab (a9 (a7 aQ aN))) (ab (a9 (aO 26))))) (a8 6 (a8 5 (ab (a9 (a7 (a7 aP aI) (aV 26)))) (ab (a9 iy))) (a8 7 (ab (a9 (a7 (a7 dC aA) bG))) (ab (a9 (a7 (a7 fk aG) bq)))))) (a8 12 (a8 10 (a8 9 (ab (a9 (a7 (a7 (a7 (a7 aQ (ai (3) 18)) im) (ai (-4) 26)) bN))) cF) (a8 11 (ab (a9 (aO 28))) (ab (a9 (a7 (ai (-8) 5) aK))))) (a8 14 (a8 13 (ab (a9 (a7 (ai (8) 5) aY))) (ab (a9 (a7 (a7 (a7 (a7 b9 bG) (ai (4) 25)) bN) (aV 28))))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 bt bq) (ai (-4) 25)) (aO 27)) (aO 28)))) (a8 16 (ab (a9 (a7 aP bu))) (ab (a9 (a7 cB aL)))))))) (a8 25 (a8 21 (a8 19 (a8 18 (ab (a9 (a7 (ai (-4) 10) dK))) (ab (a9 (a7 (a7 ba io) cm)))) (a8 20 (ab (a9 (a7 go jc))) (ab (a9 (a7 be aK))))) (a8 23 (a8 22 (ab (a9 (aV 28))) (ab (a9 (a7 aG (aV 26))))) (a8 24 (ab (a9 (a7 aY bG))) (ab (a9 (a7 (a7 aN (ai (2) 23)) bN)))))) (a8 29 (a8 27 (a8 26 (ab (aj (a9 iM) (aj (a9 iX) (aj (a9 (a7 bl bq)) (a9 (a7 (a7 (a7 bV aN) bG) bN)))))) (ab (a9 (a7 bA aN)))) (a8 28 e5 fD)) (a8 31 (a8 30 (ab (a9 dD)) (ab (a9 bJ))) (a8 32 (ab (a9 (a7 (a7 (a7 bA al) cy) (aV 24)))) (a8 33 (ab (a9 (a7 (a7 (a7 bx aL) bZ) (aO 24)))) (ab (a9 (a7 aq aN))))))))) (a8 51 (a8 42 (a8 38 (a8 36 (a8 35 (ab (a9 (a7 (a7 dU aA) aq))) (ab (a9 (a7 (a7 dp aG) ap)))) (a8 37 (ab (a9 (aO 24))) (ab (a9 (a7 aP (aV 24)))))) (a8 40 (a8 39 (ab (aj (a9 (a7 aq bq)) (aj cq (aj i0 (aj (a9 iW) (aj (a9 (a7 eQ bG)) (a9 (aV 24)))))))) (ab (a9 (a7 (a7 e9 ap) bG)))) (a8 41 (ab (a9 (a7 (a7 jo aq) bq))) (ab (a9 lz))))) (a8 46 (a8 44 (a8 43 fb (ab (a9 (a7 (a7 o4 dF) (aO 27))))) (a8 45 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 cx bx) al) aC) ap) aK) bN)) (a9 (a7 (a7 (a7 al aC) aG) (ai (-2) 23))))) (ab (a9 (a7 (a7 e7 aC) bN))))) (a8 48 (a8 47 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-508) 0)) (ai (-1860) 3)) (ai (-9248) 8)) (ai (4995) 12)) (ai (-140) 13)) (ai (-769) 14)) (ai (339) 15)) (ai (465) 17)) (ai (-10000) 18)) (ai (-2483) 19)) (ai (-212) 20)) (ai (-68) 21)) (ai (-444) 22)) (ai (-1275) 23)) (ai (4950) 26)) (ai (1889) 27)))) bB) (a8 49 (ab (aj (a9 (a7 ba aM)) (a9 (a7 bm aJ)))) (a8 50 dQ (ab (aj (a9 go) (a9 iV)))))))) (a8 59 (a8 55 (a8 53 (a8 52 e6 dP) (a8 54 (ab (aj (a9 (a7 (a7 (a7 aD aI) b9) (ai (3) 25))) (a9 (a7 (a7 (a7 aP aN) bt) (ai (-3) 25))))) (ab (aj (a9 lS) (a9 (a7 bC bt)))))) (a8 57 (a8 56 (ab (aj (a9 (a7 aF cm)) (a9 (a7 aU dK)))) (ab iY)) (a8 58 (ab (aj (a9 (aV 26)) (a9 (a7 ak (aO 26))))) (ab (aj (a9 (a7 dJ bq)) (a9 (a7 dY bG))))))) (a8 63 (a8 61 (a8 60 (ab (aj (a9 (a7 gl bN)) (a9 (a7 (aW (ao 13)) (aO 27))))) gr) (a8 62 (ab (aj (a9 (a7 hO bN)) (a9 (a7 bP (aO 27))))) (ab (aj dW gq)))) (a8 65 (a8 64 (ab (aj (a9 (a7 bV b9)) (a9 (a7 bK bt)))) (ab (aj (a9 (a7 aP cm)) (a9 (a7 aD dK))))) (a8 66 ep (a8 67 (ab (aj (a9 (a7 bV bW)) (a9 (a7 bK bD)))) (ab (aj (a9 (a7 hO b9)) (a9 (a7 bP bt)))))))))))
private theorem oA (c:Int.Internal.Linear.Context) (h:present c kt):False:=
 sumFalse c kt
  (WD 47 (WS 13 3 0x4179040812) (WD 48 (WS 13 5 0x106041720a101c80a) (WD 49 (WD 25 (WS 12 2 0x832828) (WD 25 (WD 50 (WS 15 3 0x101904190818) (WD 51 (WS 13 3 0x41990c8826) (WD 44 (WS 26 25 0x7205890801980b8064151018800105c006816801a0560c5015018a050023012008c03e01100f01bc03a03500e030103608560c025a02e03f808074401e005c0584d9810054c0280100063aa60107c4800) (WS 25 19 0x230162ea00cc0e405e00082e01100f03780740d403818081b0a1e0c020805c6680260460101d1007819a0304d98100ef8050040019d53008752800)))) (WD 25 (WS 13 5 0x83283020b1018806) (WD 53 (WS 15 10 0x2035283220c020b1815301c102020314030802) (WD 52 (WD 50 (WD 44 (WD 60 (WS 14 7 0x107881890604150850211880c) (WD 61 (WS 25 26 0x3f70f425407804602c03601915040c000105c04602a01181400e409012a04403901f01100f03780740d403818081b00680d0a3005921002607f0101d100784ba0304d98102a080614a0019d530089c0000) (WD 62 (WD 63 (WS 14 6 0x41f987c21e88108018802) (WD 56 (WD 64 (WS 24 27 0xa820806978705e607e12a07804605806c06400085c04605402305003904809504403903e02203c0de03a06a03818083600d03468302c90802607f0203a201e2a081a12e8182a08140ca0108f7804825800) (WD 55 (WD 54 (WS 14 11 0x186c820187c418082c20a881c204080ca018802) (WS 24 26 0x7a506ccd606e98087004605806c06425406200085c1700540b805003904803903e02203c0de03a06a03818083600d0348d702c90802607f0203a201e33581a12e81833581403501098c80494f800)) (WS 24 25 0xd4e86e98087004605806c06446f86a33583225406200085c1700540b805003904803903e02203c0de03a06a03818083600d0348d702c90802607f0203a201e12e81803501098c8041aa800))) (WD 59 (WD 55 (WD 57 (WD 54 (WS 24 26 0x1fb86c28c07012a07804605806c06454106000085c04605402305003904809504403903e02203c0de03a06a03818083600d03490802607f0203a201e12e81836a8102a080c3ff0066570042e4800) (WS 24 27 0x5e606c683072a8206e12a07804605806c06400085c04605402305003904809504403903e02203c0de03a06a03818083600d03490802607f0203a201e2a081a12e8182a08140ca01001480a8f7804825800)) (WS 25 28 0x4dbc391fb81b86fc0f00d20580a20322f301800030b80d205403482802ac12037e0880ab03e03301e0a680e827c07048183601381a16a20b363004c17d02057300f07ee0687170301fb8144220081798032a01008ca4800)) (WS 25 28 0x9b303721101d82540f00460580360323bd01800010b804605401182800e412012a08803903e01101e03780e80d407018083600681a1d960b09b305490802603f8100e880789b303812e8183bd0060916021383008bff000)) (WD 55 (WS 24 27 0xa8206e2f307612a07804605806c06400085c04605402305003904809504403903e02203c0de03a06a03818083600d03490802607f0203a201e2a081a12e8182a08143bd01001480a54900660480423f800) (WD 57 (WS 25 26 0x11ae0e51be06e02302c01b0190f4a06425406200042e05c01501700a003904801c81f00880f01bc07406a0380c041b00340d08df05490802603f8100e880788df03812e81801a80802a60293190081aa800) (WD 58 (WS 17 10 0x20e820720c3b061f200d04024080d0405010200802) (WS 25 28 0x2f303a103c1c86fc0f00d20580a20327ee01a00030b80d205403482802ac12037e0880ab03e03301e0a680e827c07048183601381a6c60098fdc04817d02057300f07ee0687170301fb81442200800f602aa01008ca4800))))))) (WS 24 28 0x3af87c12a07804605819606a2c506000085c04605402305003904809504403903e02203c0de03a06a03818083600d03400d82e14e02c90802607f0203a201e13081a12101813081423a01016280c08b006787804)))) (WD 54 (WS 24 20 0x28786c0460581df06007205e00085c02203c0de03a06a03818083621a02e2528289080260460203a201e1210183b08100ef80c517006611004265800) (WD 55 (WS 26 22 0x73101b88ed86c0578160ffd06008e817800285c02a80f045603a08480e07828360d440b011a828b4a009815e02048a807873101a16940607310142d060407fe80c9618011a5d800) (WD 57 (WS 24 20 0x70f072aa286e04605838b86a30983207205e00085c02203c0de03a06a0381808360388289080260460203a201e1210180a70100ef80a91a8041e3800) (WD 59 (WS 25 22 0x11140ed36606e02302c3f181800e40bc00085c01101e03780e80d4070180836379c1613660a80710509080260230100e880789b30381210183f18060ade021383008c7e000) (WS 26 22 0xd2a1d861b072011816309806801c817800085c00880f00de03a01a80e018083600e20a090802630980900460200e8807830981a04840603098140fc60400ef80a17400101e3800)))))) (WS 25 25 0x1fe4064143c1911801881c80bc00105c04602d02301584600a811805004602402300f80880781bc03a06a01c0c040d871705d2100260460101d1007837502c4d98100a98050040019d53008752800)) (WS 26 28 0xe2e01a069503208c018807205e000217004605a0118158118054023014004604801180f802203c03780e806a03806020d838b82a00e20a090802638b80880460200e8807838b81c04840600a701002a602870f008246a0108f2800)))))) (WD 44 (WD 38 (WS 14 4 0x2132062414884e) (WD 52 (WD 38 (WS 12 2 0x84c828) (WD 38 (WD 64 (WS 25 26 0xfdc10035804c06902c06901895520c022805e000c2e01a41280d208006603c14d01d04f80e090306c13b0340144176c600980d2040ae601e0fdc0d0d8c0603f70288440102aa406103c01aa01008b90800) (WD 54 (WS 25 26 0x17210d8a2208030ac2602301602300c4ed10600b802f000417008c09404604002201e06f00e81a807030103606901a006c0b85110552100260230101d100785110382420184aec081da203244000ca25804) (WD 50 (WD 57 (WD 55 (WS 24 25 0x9f606e5f707206c06457d06c04605808c0620b805e00085c02304a02304002203c0de03a06a0381808360690349080260230203a201e27d81a12e81827d8140ed0100a980a8d4804783800) (WD 25 (WS 12 2 0x832828) (WD 25 (WS 15 3 0x20ca0320818) (WD 25 (WS 13 4 0x41921320c080c) (WS 24 26 0x5e6032d1606e68307206c06404605809505e00085c04605402305001184a01184002203c0de03a06a03818083605783434582a9080260348203a201e34581c12e8180ca0100a980a8f78041f5000))))) (WD 65 (WS 13 6 0x21048724232109014808) (WD 55 (WS 25 27 0x1fb81b88a01049b78720a203203481603480c4afa060000c2e02ac1204500880ab03e03301e0a680e827c07048183601381a16a20b363004c17d02057300f07ee0687170301fb81442200815f4032a01008ca4800) (WD 59 (WS 25 27 0x21101da6cc0dc17008203603201181601180c4eae06000042e00e412017008803903e01101e03780e80d407018083600681a1d960b09b305490802603f8100e880789b303812e8183ab8060916021383008bff000) (WD 58 (WS 17 10 0x20e818761c39401a08048101a080a0204030100802) (WD 66 (WD 60 (WD 67 (WS 14 9 0x188621d206ee1c882a20708106020802) (WS 26 28 0x211021806a078076821006c064daa01a0046058023018800085c03b414003904800d411803903e00880f00de03a01a80e018083600340d090802636a809007f0200e8807836a81a04ba06036a814037a0289ab0082706011364800)) (WS 25 28 0x7a503c26de1c82880c9fb806806902c5e601880030b8afa0522be82702ac120f4a0880ab03e03301e0a680e827c07048183601381a16a20b363004c7ee0240be8102b980783f703438b8180fdc0a2110042a01008ca4800)) (WS 25 28 0x57d0423d2820936f0e4144064fdc03403481603480c400185c2be82702ac120f4a0880ab03e03301e0a680e827c07048183601381a16a20b363004c7ee0240be8102b980783f703438b8180fdc0a2110042a01008ca4800))))))) (WS 26 26 0xb7b0191fb8068034816015605e00061700d205401a414006904201980f029a03a04f80e048183603480d05e602e6c600987ee0240348080ae601e07ee06825a81607ee05084401007f202840f0065402010b90800)))) (WD 38 (WS 12 3 0x84c82c806) (WD 38 (WS 25 26 0xafa099fb806806902c06901884500bc00185c03482501a41000cc07829a03a09f01c12060d8276068ad1828d8c0131fb80900d2040ae601e0fdc0d0d8c0603f70288440100fe405103c01aa01008b90800) (WD 25 (WS 12 2 0x832828) (WD 25 (WD 65 (WS 14 9 0x208221310462100834204900a2020806) (WD 50 (WS 15 3 0x101904190818) (WS 26 27 0x2dec0640348209fb8068034816015605e00061700d205401a414006904401980f029a03a04f80e048183603480d05e602e6c600987ee0240348080ae601e07ee06825a81607ee050844010064e02840f0065402010bf9800))) (WD 61 (WS 25 25 0x1fb87a04602602301606900c42a60600fe02f00041702300a408c04e04602001100f03780740d403818081b04600d063805c3010289080131d100784840304d98100a98060040019d530088c2000) (WD 63 (WS 25 25 0x8c207e132c3d02301301180b034806215303007f01780020b811805204602702301000880781bc03a06a01c0c040d823006831c02e1808144840098e8803c24201849d408054c03232800ca48804) (WD 64 (WS 25 25 0x138008027403f0b821e808c09808c05808c03105c01780020b804604002201e06f00e81a807030103606901a006c0ba42004c0460203a200f13800684840304e001426ac08054c029d5b008910000) (WD 54 (WD 62 (WS 14 10 0x61f186c820082e20a882820708108018802) (WS 24 24 0x28887c1fb86c02304c04605808c0621530600b805e00085c02304002203c0de03a06a0381808360690341d402e1c68289080260230203a201e12101836a8100a980c3ff006657004)) (WD 65 (WS 14 9 0x208221310462100834204900a2020806) (WD 50 (WD 55 (WD 56 (WS 24 25 0x6a08709f606e06c06457d06c02304c04605808c0620b805e00085c02304002203c0de03a06a0381808360690345f702c9080260230203a201e27d81a12e81827d8140ed0108d4804783800) (WD 58 (WD 57 (WS 24 26 0x9ab0720ed07400e870daa06e06c06417008284406c04605808c06200085c0390480b804403903e02203c0de03a06a03818083600d03490802607f0203a201e36a81a12e81836a8149c18049b9800) (WS 25 27 0x103c1c8b510e07ee06e0a203211402081a40b01a406257d030000617015609022804405581f01980f053407413e038240c1b009c0d363004c17d02057300f07ee0687170301fb81442200815f4032a01008ca4800)) (WS 25 26 0xafa0e802b8703f703705101908a01040d20580d2031000617015609022804405581f01980f053407413e038240c1b009c0d363004c17d02057300f07ee0687170301fb814422008103c01aa01008ca4800))) (WD 25 (WS 12 3 0x83282e828) (WD 59 (WS 25 27 0x21101da6cc0dc06c0640b804101181601180c4eae06000042e00e412017008803903e01101e03780e80d407018083600681a1d960b09b305490802603f8100e880789b303812e8183ab8060916021383008bff000) (WD 67 (WD 62 (WD 56 (WS 24 25 0x6a087057d032bfe06e06c06402304c04605808c0620b805e00085c02304002203c0de03a06a0381808360690345f702c2ff82a9080260230203a201e2ff81c12e8180ed0108d4804206800) (WD 57 (WS 24 26 0x5f707200e87057d032bfe06e06c06417008204605808c06200085c0390480b804403903e02203c0de03a06a03818083600d0342ff82a90802607f0203a201e2ff81c12e8180ed0108d4804262800) (WS 14 6 0x81c987c42188762040802))) (WS 25 26 0x21490f8afa032bfe037036019054c10408c05808c03100741780020b80638480a9822018e0f80880781bc03a06a01c0c040d80510685ff02a90801303be080e8803c5ff01c12e80c07680417dc0111a9004)) (WS 26 27 0x57d08601b01901700829f601a0046058023018800085c00e41200b804400e40f802203c03780e806a03806020d800d034003a0b090802627d809007f0200e8807827d81a04ba06027d81403b40405e88082352010dc8000))))) (WS 26 28 0xb0001903f90827ee01a00d205803d818800185c015c15002b85002ac1201fc84402ac0f806603c0a680e813e03812060d802703416a20b9b180261fb809017d0202b980781fb81a08740581fb814211004040f0065402010ca4800))))))))))))) (WD 51 (WD 25 (WS 12 2 0x832828) (WD 25 (WS 16 4 0x832806640260818) (WD 25 (WS 12 3 0x83282e828) (WS 26 26 0x17980c80d8066d1601a004605801c817800085c0118150023050008c10802203c03780e806a03806020d80460340d160a897402634580880460200e8807834581c04ba0600ca01002a602868300823de010866800)))) (WS 25 23 0x4bc01981180b00e405e00082e023015008c0a004604202201e06f00e81a807030103604601a07ee0c029405c8980260460101d100782260304d98100a98050040019d5300870c800)))) (WD 51 (WD 25 (WS 12 2 0x832828) (WD 25 (WS 16 4 0x832806640260818) (WD 25 (WS 13 5 0x83283020b1018806) (WD 53 (WS 15 10 0x2035283220c020b1815301c102020314030802) (WD 52 (WD 54 (WS 24 20 0x28786c0460581df06007205e00085c02203c0de03a06a03818083621a02e2528289080260460203a201e1210183b08100ef80c517006611004265800) (WD 55 (WS 26 22 0x73101b88ed86c0578160ffd06008e817800285c02a80f045603a08480e07828360d440b011a828b4a009815e02048a807873101a16940607310142d060407fe80c9618011a5d800) (WD 56 (WS 24 20 0x7fe870aa286e38b86a30983204605807205e00085c02203c0de03a06a03818083670f02c0388289080260460203a201e1210180a701091a8041e3800) (WD 57 (WS 24 20 0x70f072aa286e38b86a30983204605807205e00085c02203c0de03a06a0381808360388289080260460203a201e1210180a70100ef80a91a8041e3800) (WD 67 (WS 14 11 0x1886e1c887081b906020a881c204080c6020802) (WS 26 22 0x1a5421b098068011816007205e000217002203c03780e806a03806020d80388282420098c2602401180803a201e0c260681210180c260500a701003be02870f008246a010f87800)))))) (WS 26 21 0x2a8a0680e2e1a8309832011816007205e000217002203c03780e806a03806020d80388282420098aa282201180803a201e04840600a701003be02870f008246a0108f2800)))))) (WS 25 19 0x5d401981180b00e405e00082e01100f03780740d403818081b0a1e0c020805c6680260460101d1007819a0304d98100ef8050040019d53008752800))))))
  h (by decide +kernel)
private def ku:Lean.RArray Formula:=(a8 18 (a8 9 (a8 4 (a8 2 (a8 1 bL (ab (a9 (a7 aM aG)))) (a8 3 (ab (a9 (aO 24))) (ab (a9 iz)))) (a8 6 (a8 5 (ab (a9 bJ)) (ab (a9 (a7 (a7 (a7 (a7 aM (ai (3) 15)) bZ) (ai (-4) 24)) cm)))) (a8 7 c9 (a8 8 (ab (a9 (aO 26))) (ab (a9 (a7 (ai (-8) 3) av))))))) (a8 13 (a8 11 (a8 10 (ab (a9 (a7 (ai (8) 3) aw))) (ab (a9 (a7 (a7 (a7 (a7 ap bJ) (ai (4) 23)) cm) (aV 26))))) (a8 12 (ab (a9 l_)) (ab (a9 (a7 iL aI))))) (a8 15 (a8 14 (ab (a9 (a7 fu dF))) (ab yL)) (a8 16 (ab (a9 bq)) (a8 17 (ab (aj (a9 (a7 (a7 (a7 (a7 aH eL) (ai (4) 18)) bJ) dK)) (a9 (a7 (a7 (a7 eL aG) (ai (8) 18)) bJ)))) (ab (a9 (a7 bD eH)))))))) (a8 27 (a8 22 (a8 20 (a8 19 (ab (a9 (a7 a_ aG))) cF) (a8 21 fH fD)) (a8 24 (a8 23 ei (ab (a9 (a7 (a7 (a7 bf aH) cH) dD)))) (a8 25 (ab (a9 (a7 (a7 cx aQ) aC))) (a8 26 (ab (a9 (a7 (a7 dk aB) aX))) (ab (a9 (a7 aX bJ))))))) (a8 31 (a8 29 (a8 28 (ab (a9 (a7 aP dA))) (ab (a9 (a7 (a7 fz dj) dK)))) (a8 30 (ab (a9 (a7 (a7 eB aS) cm))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-508) 0)) (ai (-1860) 1)) (ai (-9248) 7)) (ai (4995) 9)) (ai (-140) 10)) (ai (-769) 11)) (ai (339) 12)) (ai (465) 14)) (ai (-10000) 15)) (ai (-2483) 16)) (ai (-212) 17)) (ai (-68) 19)) (ai (-444) 20)) (ai (-1275) 21)) (ai (4950) 24)) (ai (1889) 25)))))) (a8 33 (a8 32 bB fW) (a8 34 i4 (a8 35 (ab (aj (a9 fM) (a9 bH))) ew))))))
private theorem oB (c:Int.Internal.Linear.Context) (h:present c ku):False:=
 sumFalse c ku
  (WD 16 (WS 26 25 0x2b982000060f00d203a03480e006602c0a680a813e02812060980d20242b9808916201ec390071b1801a2b9806017d01611620502b9810116203843680c25ca02806680807f20188c90044f4800899c800) (WD 31 (WS 13 3 0x40f902c80c) (WD 32 (WS 27 24 0x72880800be80f8278810000183c01a407403480e0033016029a02a027c05012060980690120ae6022143c03d5170070d8c00d2788018050f0281ca2040143c07088a00a03f900c149c010a5d401067c800) (WD 33 (WD 34 (WS 28 27 0x80a004414ba84215cc04002fa03e000183c00d203a00d203820280364050032202802e006602c029a02a013e028048182620fa0240ae60220a1e01e054c01c1b1801a028781402b9812028780e202800c088a00a04f1008424c8060527004) (WD 35 (WS 24 23 0x4f10466160427440400fe03e00083c04603a2be83802202c0de02a06a0281808262be8243a20229f601e1c401c90801a27d8140e881227d80e3ab80a0a98065030045c7000) (WS 26 24 0x6901183f904454021095cc0400be80f800183c03480e81fc83407f20c006602c0a680a813e0281206098ae60221fb807854c01c6c600681fb8140ae60481fb80e2110028380808103c0121cc000))) (WS 26 23 0xb6d84257301002fa03e00060f00d203a03480e006602c0a680a813e02812060980d20242b98088a1e01e1530071b1801a0a1e0502b98120a1e03888a00a13c40201fc806149c012028002)))))
  h (by decide +kernel)
private def kv:Lean.RArray Formula:=(a8 48 (a8 24 (a8 12 (a8 6 (a8 3 (a8 1 di (a8 2 dM (ab (a9 (a7 aQ aN))))) (a8 4 (ab (a9 (aO 26))) (a8 5 (ab (a9 (a7 (a7 aP aI) (aV 26)))) bL))) (a8 9 (a8 7 (ab (a9 iy)) (a8 8 (ab (a9 (a7 (a7 eN aA) bG))) (ab (a9 (a7 (a7 jc aG) bq))))) (a8 10 (ab (a9 (a7 (a7 (a7 (a7 aQ (ai (3) 18)) im) (ai (-4) 26)) bN))) (a8 11 cF (ab (a9 (aO 28))))))) (a8 18 (a8 15 (a8 13 (ab (a9 (a7 (ai (-8) 5) aK))) (a8 14 (ab (a9 (a7 (ai (8) 5) aY))) (ab (a9 (a7 (a7 (a7 (a7 b9 bG) (ai (4) 25)) bN) (aV 28)))))) (a8 16 (ab (a9 (a7 (a7 (a7 (a7 bt bq) (ai (-4) 25)) (aO 27)) (aO 28)))) (a8 17 (ab (a9 (a7 aP bu))) (ab (a9 (a7 (a7 bu eM) dK)))))) (a8 21 (a8 19 (ab (a9 (a7 eM dK))) (a8 20 (ab (a9 (a7 (a7 aP gT) cm))) (ab (a9 (a7 cB aL))))) (a8 22 (ab (a9 (a7 go dF))) (a8 23 (ab (a9 (a7 be aK))) (ab i1)))))) (a8 36 (a8 30 (a8 27 (a8 25 (ab (a9 (aV 28))) (a8 26 (ab (a9 (a7 aG (aV 26)))) (ab (a9 (a7 (a7 (a7 aL eQ) bG) (aO 27)))))) (a8 28 (ab (a9 (a7 (a7 (a7 al gh) bq) bN))) (a8 29 (ab (a9 (a7 (a7 (a7 aN (ai (2) 23)) (ai (-4) 26)) bN))) (ab (a9 (a7 (a7 (a7 (a7 (a7 aF eD) (ai (4) 17)) (ai (5) 18)) (ai (4) 23)) (ai (-5) 27))))))) (a8 33 (a8 31 (ab (a9 (a7 (a7 (ai (-4) 9) aG) cm))) (a8 32 (ab (a9 (a7 (a7 (a7 ba jV) aA) dK))) (ab (aj (a9 iM) (aj (a9 iX) (aj (a9 (a7 bl bq)) (a9 (a7 (a7 (a7 bV aN) bG) bN)))))))) (a8 34 (ab (a9 (a7 bA aN))) (a8 35 (ab (aj cq (aj (a9 (a7 aF bq)) (aj bO (aj eo (aj (a9 (a7 aD al)) (aj (aj gq (a9 mf)) (a9 jr)))))))) e5)))) (a8 42 (a8 39 (a8 37 (ab (aj cq (aj bO (aj eo (aj dV (aj (a9 mf) (aj gq (aj (a9 (a7 ak (aV 26))) (aj (a9 (a7 ak (aO 26))) (a9 ma)))))))))) (a8 38 fD (ab (a9 dD)))) (a8 40 (ab (a9 bJ)) (a8 41 (ab (aj lq (aj (a9 (a7 aD aB)) (aj (a9 lS) (aj (a9 (a7 cT bt)) (aj (a9 (a7 cj bq)) (aj (a9 (a7 be bG)) (aj (a9 (a7 gl bN)) (aj (a9 (a7 (aW (ao 14)) (aO 27))) (aj (a9 iM) (aj (a9 iX) (aj (a9 ly) (aj (a9 (a7 bK al)) (a9 lT)))))))))))))) (ab (aj (a9 mf) (aj gq (aj (a9 (a7 ak (aV 26))) (aj (a9 (a7 ak (aO 26))) (aj (a9 (a7 cj b9)) (aj (a9 (a7 be bt)) (aj (a9 (a7 cj bq)) (aj (a9 (a7 be bG)) (aj bO (aj eo (aj (a9 (a7 fo bN)) (aj (a9 (a7 (aW (ao 13)) (aO 27))) (aj (a9 iM) (aj (a9 iX) (aj (a9 (a7 aF aL)) (aj (a9 (a7 bm al)) (a9 (a7 ak dD)))))))))))))))))))))) (a8 45 (a8 43 (ab (aj (a9 (a7 cj b9)) (aj (a9 (a7 be bt)) (aj (a9 (a7 bI bq)) (aj (a9 (a7 cT bG)) (aj (a9 iW) (aj i0 (aj (a9 iM) (aj (a9 iX) (aj dV (aj (a9 (a7 aD al)) (a9 (a7 ak bJ))))))))))))) (a8 44 (ab (a9 (a7 (a7 (a7 bA al) cy) (aV 24)))) (ab (a9 (a7 (a7 (a7 bx aL) bZ) (aO 24)))))) (a8 46 (ab (a9 (a7 aq aN))) (a8 47 (ab (a9 (a7 (a7 dU aA) aq))) (ab (a9 (a7 (a7 dp aG) ap))))))))) (a8 72 (a8 60 (a8 54 (a8 51 (a8 49 (ab (a9 (aO 24))) (a8 50 (ab (a9 (a7 aP (aV 24)))) (ab (aj (a9 (a7 aq bq)) (aj cq (aj i0 (aj (a9 iW) (aj (a9 (a7 eQ bG)) (a9 (aV 24)))))))))) (a8 52 (ab (a9 (a7 (a7 e9 ap) bG))) (a8 53 (ab (a9 (a7 (a7 jo aq) bq))) (ab (a9 lz))))) (a8 57 (a8 55 fb (a8 56 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 cx bx) al) aC) ap) aK) bN)) (a9 (a7 (a7 (a7 al aC) aG) (ai (-2) 23))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-508) 0)) (ai (-1860) 3)) (ai (-9248) 7)) (ai (4995) 12)) (ai (-140) 13)) (ai (-769) 14)) (ai (339) 15)) (ai (465) 17)) (ai (-10000) 18)) (ai (-2483) 19)) (ai (-212) 20)) (ai (-68) 21)) (ai (-444) 22)) (ai (-1275) 23)) (ai (4950) 26)) (ai (1889) 27)))))) (a8 58 (ab (aj (a9 (a7 bI aX)) (a9 (a7 bC aC)))) (a8 59 bB (ab (aj (a9 bM) dN)))))) (a8 66 (a8 63 (a8 61 (ab (aj (a9 (a7 ak aM)) o3)) (a8 62 (ab (aj (a9 (a7 aF aH)) (a9 (a7 aU b7)))) (ab (aj (a9 (a7 ak ap)) ss)))) (a8 64 (ab (aj (a9 go) (a9 iV))) (a8 65 dP dQ))) (a8 69 (a8 67 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 jW aG) ap) aY) aI) (aO 27))) (a9 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (3) 5)) aA) aq) aK) aN) bN)))) (a8 68 (ab (aj (a9 (a7 dJ bN)) (a9 (a7 dY (aO 27))))) (ab (aj (a9 (a7 aF cm)) (a9 (a7 aU dK)))))) (a8 70 i3 (a8 71 gr (ab (aj (a9 iK) (a9 iQ)))))))) (a8 84 (a8 78 (a8 75 (a8 73 (ab (aj (a9 hS) (a9 (a7 aD bQ)))) (a8 74 (ab (aj dW gq)) (ab (aj (a9 gS) (a9 iO))))) (a8 76 (ab (aj cO (a9 iR))) (a8 77 (ab (aj (a9 (aV 26)) (a9 (a7 ak (aO 26))))) g6))) (a8 81 (a8 79 (ab (aj (a9 (a7 fo bN)) (a9 (a7 hT (aO 27))))) (a8 80 (ab (aj (a9 (a7 aF gS)) (a9 (a7 aU bQ)))) (ab (aj (a9 (a7 dJ bq)) (a9 (a7 dY bG)))))) (a8 82 (ab (aj (a9 (a7 aD aM)) (a9 (a7 aP aJ)))) (a8 83 (ab (aj (a9 (a7 ba cm)) (a9 (a7 bm dK)))) (ab (aj (a9 (a7 ba aH)) (a9 (a7 bm b7)))))))) (a8 90 (a8 87 (a8 85 (ab (aj (a9 lS) (a9 (a7 bC bt)))) (a8 86 (ab (aj fN (a9 iT))) ep)) (a8 88 (ab (aj (a9 (a7 aF bo)) (a9 (a7 aU aS)))) (a8 89 (ab (aj (a9 (a7 aF aR)) (a9 (a7 aU bj)))) (ab (aj (a9 (a7 (ao 15) b9)) (a9 (a7 ef bt))))))) (a8 93 (a8 91 (ab (aj (a9 iI) (a9 iN))) (a8 92 (ab (aj (a9 (a7 (ao 20) bN)) (a9 (a7 (aW (ao 21)) (aO 27))))) (ab (aj (a9 (a7 (ao 21) bN)) (a9 (a7 (aW (ao 22)) (aO 27))))))) (a8 95 (a8 94 (ab (aj (a9 (a7 ba bo)) (a9 (a7 bm aS)))) (ab (aj fs (a9 iS)))) (a8 96 (ab (aj (a9 (a7 bl aH)) (a9 (a7 be b7)))) (ab (aj (a9 fz) (a9 mb))))))))))
private theorem oC (c:Int.Internal.Linear.Context) (h:present c kv):False:=
 sumFalse c kv
  (WD 55 (WD 57 (WD 34 (WS 12 2 0x84482c) (WD 34 (WS 14 7 0x184420e083440b08142022806) (WD 34 (WD 58 (WS 13 3 0x41d1050814) (WD 50 (WS 15 14 0x3c32307260dcc1b0c34306060ac20e841c60342065c0b18046006) (WD 59 (WS 17 14 0x3c0ec30721837481b120d03060182b020e81070603408191c0b060106006) (WD 50 (WS 12 2 0x86482c) (WD 50 (WS 12 2 0x864844) (WD 50 (WS 12 3 0x864832806) (WD 50 (WS 27 23 0x5dc41902bc03b041804405780dc00141c00af031015e05802a809c22b01302120250f050460834084050e0e81cc01b221d02cb4a005413d80a122a0100b4a01a307f024014001b81300226d6802) (WD 61 (WS 14 9 0x307a611083820d102c20518102022806) (WD 62 (WS 13 7 0x41f10c88584212051010806) (WD 63 (WD 64 (WD 65 (WS 24 27 0x2bc082dc40800fe0740a984404606e0008701a406c0d206804606004605602204e0de04c06a04a18084619703432082c90802a6e20263a20201b881c12101a1b881610b014349012379006678804334800) (WS 24 26 0x8c082b240800fe0740a984404606e0008700460600d205a04605602204e0de04c06a04a18084611903422482c90802a5920263a202016481c12101a16481608d01431f0122d10066a28042b6800)) (WD 66 (WS 15 11 0x1421083f107a50c8e11142c28421074a0d900d080e) (WD 67 (WS 26 26 0x3e6c21a6cc08002301d80fe074295211004606e00021c0046060034816804605600881380de04c01a81281808461d5c0d09ab03213660c090802e35fe0b090802a3f100903a202213660786cb01427060108f4800) (WD 68 (WD 69 (WD 70 (WS 29 27 0x10a202302ce911483c40881acc0430915020202980fc1151064015e03b013d81d04927088015e06e00014380851017822a20b000aa04e022b026008481280f0508c12af04207f981b0b4a00a824540441c6681c12e740d0719a05834a602438f5006) (WS 24 27 0x59108c6c408a8280887440801db0760a78720ed86e0008700ed8602c885c0ed85602204e0de04c06a04a18084615c03421f03220302c90802a07f0283a202212181c12101a1218162fd81246a006a8f800)) (WS 24 27 0x3e688a7bc0887440800d207c1d607a08c0760fe07404606e00087004606004605602204e0de04c06a04a18084608c03410a82c90802a3a202210681c12101a1068162f00120eb00e04180a215006ab8004)) (WS 26 26 0x3870220b220841d1020279207e1db01d83700720ed81b80008700ed81803b605600881380de04c01a81281808461bb40d0a7883211be0c090802a01fc0a03a202211be0781e681a00d40481c58080d9c01898c804))))) (WS 27 24 0xa6700fc11be1f00c4c3201530441cf20e43c141b80008380f0506c0f050d0062616002202701bc04c01a80940c041188474210c7d834242005403f80a03a2010082501809b30241ad20203624030ea9804))))))))))) (WD 34 (WS 12 2 0x84480c) (WD 58 (WS 13 3 0x41d1050814) (WD 34 (WD 50 (WS 17 14 0x2d0c810444839241b920d84868483024158407530342019540b14010e006) (WD 59 (WS 18 14 0xb41d80844121c8486e6c1b0d868121804856040e89834080c8a82c140207006) (WD 60 (WD 36 (WS 12 2 0x84882c) (WD 61 (WS 16 9 0x907a2844083a2834302c4810380c28082806) (WD 41 (WS 12 2 0x852800) (WD 50 (WS 12 2 0x86482c) (WD 63 (WD 64 (WS 24 28 0xce70802a607817884404606e00087004606c02306801186201185802204e0de04c06a04a1808460578420a983e12e03424e82c90802a07f0286738263a202017281c12101a1728163260122ed00669b804323000) (WD 65 (WD 50 (WD 36 (WS 12 2 0x848864) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 12 2 0x848844) (WD 36 (WS 12 2 0x848800) (WD 36 (WD 40 (WS 27 24 0x929f0a1c0981209ac832662807e5dc40f415e01d815e037000507002bc0c405781600aa02708ac04c08480943c1411820d021014383a073006d69400a827b0142454020301e03460fe048bb88070050006) (WD 69 (WS 27 27 0x1258e22b813024136906402801019ea01f976903d057807605780dc00141c00af031015e05802a809c22b01302120250f050460834084053e0e81cc01b0028030b4a005413d80a005001123b4020005003c60fc068c15c09176900e) (WD 40 (WS 12 4 0x850808806804) (WD 68 (WS 24 27 0x9dd88831f8487440802a607808c07617504404606e00087002306202305802204e0de04c06a04a1808460690420a983e11903422482c90802a07f0283a202216481c12101a16481631f0122d10066a2804) (WD 40 (WS 14 11 0x1850822088a219107a20c081e204880e6023806) (WD 40 (WS 25 24 0x26cc283fe81201ee0c99bc07e06783d02301d808c0dc000870011831008c16004409c0de04c03502506021180d208409c83a02e01b24200a80fe0503a202022c40d019e0393560109c1804) (WD 40 (WS 13 4 0x42821920f480e) (WD 40 (WS 29 25 0x6df050307f0440de8a12019010c91bdc07e015e03b005781b800050e000af062005782c002a813808ac098021204a03c1423008341080fd007401cc0360c1fc180b4a00a804f6050122a0200c1fc0f0a48206860ae01030c7804) (WD 40 (WS 25 26 0x10880a13660889844241ab61900d80fceae07a04603b017011008c0dc000870011831008c16004409c0de04c03502506021180d20844d983048401501fc0a07440404d981e09740d1d5c0393560109c1804) (WD 40 (WS 28 25 0x36f85026cc08812d18480660064878807e0118076008c06e000107000460620046058004404e01bc04c00d404a030104600d204203d983a00b803609b3030121002a00fe028074402009b301e133301a13560081383004) (WD 40 (WS 12 2 0x85082c) (WD 40 (WS 15 3 0x214203f081a) (WD 40 (WS 28 26 0x7e8050136608813088480ef186484ac07e1f3607a008c076004606e000087000230620023058002204e00de04c006a04a01808460069042084403604d9830090802a007f02803a202004d981e11b681a0f9b00e09ab00809c1804) (WD 40 (WD 32 (WS 12 2 0x84082c) (WD 32 (WS 15 3 0x210203f081a) (WD 32 (WS 15 8 0x9080a140832083a5068c0b14042806) (WS 25 25 0x7490408df0442a06120c580fc08c07602303700021c00460c402305801102703781300d409418084603482101700d88df06090802a03f8140e880808df03c1e681a01a80902a60311ae01098c804)))) (WD 72 (WS 28 26 0xfd0090006a050136608813088480ef186484ac07e1f3607a008c076004606e000087000230620023058002204e00de04c01808460069042084403604d9830090802a086702803a202004d981e11b681a0f9b00e09ab00809c1804) (WS 29 26 0x9ec1200212050307f0440d49e1201fcd0c9040c07e026803d00af01d802bc0dc00028700057831002bc160015409c045604c03c14230083410810ce07400af0340c1fc180b4a00a82454040183f81e131340d009a003860ae01030c7804)))))))))))))))) (WD 32 (WS 12 2 0x84082c) (WD 32 (WS 15 3 0x210203f081a) (WD 32 (WD 36 (WS 12 2 0x848806) (WD 36 (WS 14 7 0x2848610084420e083440b0808) (WD 41 (WD 72 (WS 26 27 0x3fd0901cd6148180848145c19074408098501f8b8107a02301d804606e00021c0023062008c16002204e037813006a04a01a410825a83603a20c090802a09f60a03a202203a20785e381a07e20485c080e07240207c9004) (WD 40 (WS 25 24 0x754c2807f0242ae00a430104813d8322ba01f8b9c0f411807604603700041c008c0c404605802202706f01301a80940d2042039c1d01180d24200547440201cf80d13660485ce01c010006) (WD 40 (WS 12 4 0x850808806804) (WD 40 (WS 24 27 0x4fb0500fe09007185218084829986474408068607a08c07604606e00087002306202305802204e0de04c06a04a0690420230340e883003882c90802a3a20220e881e12101a47601234300e82d00654b804) (WD 40 (WS 27 23 0x60fe14027b0484d670520f0509009c61001e5c3268dc07e05780ec05781b800143800af062015e0b002a813822b026021204a041a0840e360e805781a2d2802a24540404b0206982b80430c7804) (WD 40 (WS 13 4 0x42821920f480e) (WD 40 (WS 12 2 0x850840) (WD 40 (WS 24 27 0x27d8500fe09073585218084829986474408068607a08c07604606e00087002306202305802204e0de04c06a04a0690420230340e883003882c90802a3a20220e881e12101a1f881234300e1c90087c9004) (WD 40 (WS 17 8 0x14280810020c9007e041d0806850102806) (WD 40 (WS 12 2 0x85082c) (WD 40 (WS 15 3 0x214203f081a) (WD 40 (WS 26 27 0x27d85003f824073585206021205170641d1020261407e2e041e808c07601181b8000870008c18802305800881380de04c01a8128069042096a0d80e883024200a83a202203a20785e381a07e20485c080e07240207c9004) (WD 40 (WS 15 8 0x50a12100832083a5068c0b14042806) (WD 68 (WS 24 27 0x6a408806a0500fe0903c38521808480f086474408033407a08c07604606e00087002306202305802204e0de04c06904202303403882c90802a3a20220c081c12101a0c08162cd01219a00e1890066f4804) (WS 29 27 0x13b5022004240a004f60901a93c2901e0a1201fcd0c82454080820603f013401e805780ec015e06e0001438002bc188015e0b000aa04e022b0260083410810ce07400af0340c1fc180b4a00a82454044183f81e131340d009a003860ae01030c7804))))))))))))))) (WD 41 (WS 12 2 0x852806) (WD 41 (WS 14 7 0x2852610084420e083440b0808) (WD 41 (WD 68 (WS 26 26 0xad902203010483e76100e8808004601d8c4884402301b8001070011818804605801101381bc04c03501280d20422e420d170602c48400a80fe0281d1008890801c0908068908016257604815300c4880018a25804) (WS 27 27 0xf1182205904290180848151a0c81d10203ffe03f073307a01180ec01181b8000438002306200460b0008813806f026006a04a00d20840f3a0e802e01b0ffa030121005401fc0a01d10110ffa01e22410340e660384d580409c1804)) (WD 69 (WD 41 (WD 73 (WD 74 (WS 13 3 0x4251088828) (WD 75 (WS 13 6 0x212c89242221890b0842) (WD 76 (WS 27 22 0x182b84c015e09609ec12860fe1483c142403ac84008230c989301f815e03b015e06e00050e002a813822b026021204a02bc0840ec20e80af01a2d2802a245404047ba069863c021d10000) (WS 25 22 0x38ae13004609607f04a136614830109169984004603b174011008c0dc00087001102703781300d40940460424c041c18580d183d05890802a1d101004840681530189c1804)))) (WS 25 23 0x797c2493660a538308a180824206810023010410807e0e102202301b80020e011806c04603401101383780980d404a04602102a60e89ab07015003490801503f80a0e8804026301a)) (WD 41 (WS 13 4 0x42921920f480e) (WD 41 (WS 12 2 0x852840) (WD 41 (WS 12 2 0x852864) (WD 41 (WS 12 2 0x85280c) (WD 76 (WD 68 (WS 27 27 0x1aea2220512c450481848619408057302003f903c01a407640500880be81d0069037000187000d20c401a4160033027029a04c027c09404ec1080fe41f209103481f30586c600a857301117b181c06c60345ec605898f8092f7b006) (WD 41 (WS 26 27 0x10958527e202213560984e0c2283010483536190e8808075041e8118076031611008c06e00041c0046062011816004404e06f01300d404a034810800d83426cc0c121002a03f80a074402226cc07824201a3a8203a63e000) (WD 41 (WS 28 26 0xb37052136608809ab09809c188a0180848079904006fc864808c07e008c076004606e000087000230620023058002204e00de04c006a04a006904203d303a005c03604d9830090802a007f02803a202603a202204d981e113281a) (WD 41 (WS 12 2 0x85282c) (WD 41 (WS 15 3 0x214a03f081a) (WD 41 (WS 28 27 0x7e8052136608809ab09801808480ef186484ac07e1f3607a008c076004606e000087000230620023058002204e00de04c006a04a0069042084403604d9830090802a007f02803a202603a202204d981e11b681a0f9b00e09c1804095d800) (WD 41 (WS 25 26 0x166e0a53660884d584c27062283010912d004037e43202301d808c0dc000870011831008c16004409c0de04c03502501a41087a6074adb03426cc1819720b121005407f0281d10130e880889b303c12101a) (WS 29 27 0x1158148c1fc11030570981863c4501e0a12026bf0c91bdc07e06df03d00af01d802bc0dc00028700057831002bc160015409c021204a010682101fa00e8039806c183f8301694015009ec0a0245404c122a0220c1fc0f0a4820680dbe01c3813000)))))))) (WS 14 7 0x2898610084420e083440b0808))))))) (WD 68 (WS 27 27 0x9850220b8304509030480d7b0c8ae60200ab683d034807604a108806901b800183800d206201a40b0033013829a026027c04a04ec08400a20d1b1801502fa0282b98044104807036300d0412016212b0242ada03842a00340f9804) (WS 29 27 0x13b502206f45114078284809afc320915020237b80fc0dbe07a015e03b005781b800050e000af062005782c002a813808ac098021204a010682101fa00e8039806c183f8301694015009ec0a02454044183f81e149040d01b7c03860ae010686a004))))))))) (WD 75 (WS 26 27 0xe6b096145c19074408098501f8b8107a02301d853704401181b80008701d6218875885800881380de04c01a81281808461e7a10825a83603a20c090802a01fc0a03a202203a20785e381a07e20485c080e07240207c9004) (WD 74 (WS 13 3 0x4251088828) (WD 71 (WS 14 12 0xc23884041d887221b9868218085640d182c2020806) (WD 36 (WS 12 2 0x848806) (WD 36 (WD 68 (WS 24 27 0x9dd8882d10480fe0947440802a607808c0760f604404606e00087002306202305802204e0de04c06a04a1808460690420a983e11903422482c90802a3a202216481c12101a16481631f0126a280431f800) (WD 72 (WD 78 (WS 25 24 0x280c4e4d982208ee0900fe09402304b02301d808c0dc00087001102703781300d40941808460230210e220e008c0684d983003f41624200a87440404d981e09080d02a60313830085f8000) (WS 17 9 0x189c10480a12200fc0838081b040a040340808)) (WD 66 (WD 70 (WD 78 (WS 25 24 0x280c4e03f82426cc11047704802304b02301d808c0dc00087001102703781300d40941808460230210e220e008c0684d983003f41624200a87440404d981e09080d02a60313830085f8000) (WS 17 13 0x189c20460e12200fc1062102f0416020840838081b0806840181808)) (WD 79 (WS 16 10 0x409e808c40842040405c2036182c2028181a2000) (WD 80 (WD 82 (WS 18 12 0x8029080a060230c08440120c05c420b0801c120688016100484002) (WS 25 25 0x13660a40bc85003f827811811888a04004603b01181b80010e004605c01102703781300d409418084602302101180d09b306007e82c4840150e880809b303c12101a031c0626ac021383008aa1800)) (WS 25 23 0x11be28002009014384062c03f04601d81180dc001070023031011816008809c1bc04c06a0250c041181a40840b803690801503f80a0e880403cd01a26cc09054c031d530087c4800)))) (WS 26 26 0x25ba2111be0881b3823bdaf87e10141d81bc872080a1b80008700d9c198202860080a15802204e037813006a04a060211838603423140c846f83024200a807f0280e8808046f81e1536068035012004802098c804)))) (WD 68 (WS 24 26 0x9340881808480fe0940d209674408008c07608d04404606e00087004606004605602204e0de04c06a04a11903422482c90802a3a202216481c12101a16481631f0120a980c2d10066a2804388800) (WD 76 (WS 24 26 0x8d7098e1c08818084874904074408062c07e08c07604606e00087002306202305802204e0de04c06a04a06904205c03646f83090802a07f0283a202246f81e1e681a0350120a980c98c8041aa800) (WD 78 (WS 25 24 0x280c4e11dc2626cc11018084807f04a01182581180ec04606e00043800881381bc09806a04a0230210e220e008c0684d983003f41624200a87440404d981e09080d02a60313830085f8000) (WD 70 (WS 17 13 0x408c0c4e0e26200fc1062102f0416020840838081b0806840181808) (WD 79 (WS 28 27 0x10a209e20da08c0618898136608801808481f3608e84ac07e008c076004606e00008700f9b0660046060106d05c0046056002204e00de04c006a04a08440360fc383204d9830090802a08d002803a202004d981e11b681a09c180409c6800) (WS 25 25 0x1fc09e27384604c226060209019f08e189c2004601d81180dc001070067c3302301804e70b808c05602202706f01301a809411803409041908540b242005474402012100d1366049d530086c6800))))))))))))))))))) (WD 50 (WS 12 3 0x864832806) (WD 50 (WS 27 23 0x5edc1902bc04102bc06e000a0e015e01b015e034015404e1158098109012878282302bc042031307408e80d92268165a5002a09ec05091500805a500d183f8120718018014001a4a7c0226d6800) (WD 82 (WD 74 (WS 13 3 0x4251088828) (WD 66 (WD 36 (WS 15 11 0xe122842286420fc41e942c28421074a0d900d080e) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 12 2 0x848844) (WD 36 (WS 12 2 0x848800) (WD 36 (WD 69 (WS 25 24 0x754c4555c01201181081fc0940460322c101f8bd40f411807604603700041c01180b004404e0de026035012860208c118042040c1d08640ca4200547440201eb80d13660485ea01c229006) (WD 71 (WD 40 (WS 12 2 0x85088a) (WD 40 (WS 12 4 0x850808806804) (WD 40 (WS 17 12 0x40282023881144084403d101a0b058181a20091003900118006) (WD 40 (WS 25 26 0xe900a01a408e93442426e8290c780fc08c07602303700021c01a40d004606002302b00881381bc09806a04a0c042300d40e801a06890802a03f8140e880804dd0381e881a13740b00fe0313560109c1804) (WD 40 (WS 18 9 0x8050a02394084601e94068100e8b82c1e068c00e) (WD 40 (WS 18 8 0x10142808e502114068100e8b82c1e068c00c) (WD 40 (WS 16 9 0x4050808e40484084807a4068582c181a400e) (WD 40 (WS 26 27 0xb1a850bce02395f80843a2020011807602301b80010705e701a008c060023015804404e06f01300d404a0c0411879383a00680d01d103048400a80fe0281d100881d101e29fc0683f1012209003043e80802b2018f92004) (WD 40 (WS 12 2 0x85082c) (WD 40 (WS 15 3 0x214203f081a) (WD 40 (WS 18 11 0x8050e0238804870212807a701a0403a200d8682c2a069400e) (WD 40 (WS 19 11 0x10142404724084480d0200e8201a1982c1b03450030200404006) (WD 70 (WS 13 6 0x211908e83d21a10bc80e) (WS 28 28 0x708808c06a0050754008e537004865c4084744008008c0076046006e00080703aa00680460060384405c0460056022004e0de004c18080461c0c03a00d00340e880301c8582c908002a07f00283a200220e8801e383981a1f880121c900087c90004)))))))))))))) (WD 68 (WS 29 28 0x9a800440cde8239498a0902b54084155504a0a1a619270d81008f9907a0bc203b02f081b8002b0e019bd0661434c2c016d81384a9409811ce04a204ac230d0ae108394f06d845802a4e1b011098ca070819503426328163daec0911f320389b7a00d2823004) (WS 27 27 0x3870220e920470a818480ed80c81d10203d5e03f008c076008c0dc00021c0749033076c058004409c037813003502501808460f640841e940d8237c18090802a00fe0500e88088237c0f107881a006a02402a603046b804098c804)))) (WD 36 (WS 12 2 0x848806) (WD 36 (WD 70 (WS 17 12 0x40464012181088064202f2016100844038401b020b09035000c) (WS 18 16 0x2023100485021200a420190405c201608042200d8b82c20070781a200584012400304002)) (WD 68 (WS 28 26 0xa5540880180848619408400fe09430ed0640744080008c0760ab8044004606e000087030ed058002204e00de04c006a04a313304225ef0363a4002c090802a03a2022286c81c25b881a286c81616a3012623d80c50e10060ce1802) (WD 71 (WS 28 28 0xf4c608e1f88088030104835fc0840e88080245207a2d9a076164107216cd06e00010707a6306816cd06016cd056004404e01bc04c00d404a129303a2c9c03409b303042ca82c121002a00fe028074402209b301e168081a122900e13560081383004) (WD 70 (WS 28 28 0xe7708c216b08e1f88088030104801fc0940c3e8640e88080bc0007e0118076008c06e000107010b5866073b85e0c3e858004404e01bc04c00d404a0cca84204d58380bb283609b3030121002a074402209b301e19c201a088e80c138300401ed000) (WD 79 (WS 15 14 0x84f208c411c4210432507e20cc417042c0842206c20a080d0800) (WS 26 28 0x7f02784df08c413823830104804722103b006401002026de87e04601d808c06e00041c082706609be1703b005801101381bc04c035012843c0420c900d800803048400a80200221c9008000801e1e220684d58123ab60106c2800)))))))))))) (WD 70 (WS 24 26 0xaf508c5c08840fe09474408095187e08c07632004404606e00087057a85e02204e0de04c06a04a1808460460423660340e883090802a3a20220e881e02301a1f881206380c1c90087c9004198000) (WD 68 (WS 26 27 0x229c0883b4c2303f809474402004f107605821c827886e00081c02788601da6170278856022013837804c06a012860204613c40d04c3832212e0b242002a3a2008850501c121006850501630d6048eed8066b42010eaf000) (WS 26 26 0x3870220b220841d1020279207e1db01d83700720ed81b80008700ed81803b605600881380de04c01a81281808461bb40d0a7883211be0c090802a01fc0a03a202211be0781e681a00d40481c58080d9c01898c804))))) (WS 28 26 0x3a320a40069064945407e01a407600d206e00018700069058006604e029a04c013e04a0481846013b042040e83a036f838011403606208320e8c8301b1802a017d0280ae60260ae60220e8c81e15ed81a09228081d448040d83000))))) (WS 27 27 0xbc702087440404c2807e038708802301b8000838170206a17020cc181a18830342c004404e037809803501281808230692842096a06c07440c090801500fe0280e8804407440785e380d03f101202a60180e480207c900208aa800))) (WS 28 24 0xa67007e046f8441cf20721e0a06e00020701e0a06c0f0506807828620782858008804e037804c01a804a0602046258c84218fb034242002a01fc0280e88020104a01809b301202a600c11d880811f88061d53004)))))) (WS 25 27 0x5ca01e02f108804606e00043801181b00460d0011862008c2c00881381bc09806a04a0c0423015e108b9407812e03412741624200a80fe0503a20200b940e04840682e502c326012339c060bb4018d37008323000)))) (WD 62 (WD 60 (WD 64 (WS 24 27 0xce70802a607831187c0fe07404606e00087004606c02306833485a02204e0de04c06a04a1808460460420a983e12e03424e82c90802a6738263a202017281c12101a1728160e80143260122ed00669b804) (WD 61 (WD 71 (WS 14 9 0x308e61f186820e083440b08142022806) (WD 68 (WS 27 27 0xf920220023047425907a0e8810003f81d00230370000870008c0d8011816801102700de04c00d40940602118023021150083453e705824200a81d10110ea981c02420343aa6058a5d40a09c18124259020875803052440427a3806) (WS 26 28 0x7e2022008c08e94541e8e8808009781f01fc07402301b800107002301b007e86207b416807e85801101381bc04c0350128301046042a10909583800360d09b303048400a874402226cc07824201a4a2a0413dd80cbc00019383004))) (WD 63 (WS 26 28 0x98501f8bc707a1d1020080d07c03f81d004606e00021c004606c008c1a02a08620bbc1682a085800881380de04c01a81281808460b9a10825a83614e80c80e883024200a83a202203a20785e381a07e20485e380e0dc40187c9004) (WS 27 24 0xa6700fc07f01d073c8390f0506e00020e03c141b03c1434028786204e70b40a1e16002202701bc04c01a80940c041188c64210c7d83424200541d1008041280c04d981202a6018289802051b0030ea9804)))) (WS 25 26 0x2e500f031187c07f03a01181b80010e004606c0118340cd216804409c0de04c035025060211808c0845ca03c09701a093a0b12100543a20200b940e04840682e502c0e801419300919ce0305da00c69b804)) (WD 34 (WD 34 (WD 60 (WD 64 (WS 24 28 0xce70802a607837a8440af07c0fe07404606e00087004606c02306804606004605602204e0de04c06a04a1808460a983e12e03424e82c90802a6738263a202017281c12101a1728160a20143260122ed00669b804) (WD 59 (WS 17 14 0x3c0ec30721837481b120d03060182b020e81070603408191c0b060106006) (WD 68 (WS 24 27 0x9dd88808c0767440802a60783888440d207c0fe07404606e00087004606004605602204e0de04c06a04a1808460a983e11903422482c90802a3a202216481c12101a16481608d01431f0122d10066a2804) (WD 78 (WS 24 26 0x56a89cfc408808c0767440806610440d207c0fe07404606e00087004606004605602204e0de04c06a04a18084636583808c0344d983010a82c90802a3a20224d981e12101a0a980c3eb0069c1804) (WD 61 (WS 14 7 0x207a2270838404100c2022806) (WD 70 (WD 63 (WD 74 (WS 16 10 0x1094807e107a089c083608320828101a080e0806) (WD 75 (WS 28 28 0x1dc89600fe09484ac07e1de308c1f3607a0fc4088008c07607440800aa1844004606e0000870088a0620ef185e088a058002204e00de04c006a04a018084608d0042084403604d9830090802a03a202204d981e11b681a0f9b00e09ab00809c1804) (WD 40 (WS 27 27 0x9bb41405f344b581c07e2a221184ca81e815e03b2454080820008805781b80014380a8885e015409c1158130109025078284602bc08408860e808e81b048a8305a5005409ec0a0915011048a81e2151034276a0484ca80708ed008) (WD 40 (WS 12 4 0x850808806804) (WD 40 (WS 26 26 0x54e61408e30960ff01f913a08c4a341e9a4008802301d804606e00021c089d05e00881380de04c01a812818084601181080390361a400c090802a01fc0a03a20201a400781a081a270604894680e280a02275d806) (WD 40 (WS 25 24 0x26cc28043025b0d80fc18c08c02883d02301d9ff408804606e000438031817804409c0de04c035025060211808c0840a383a01c81b24200a80fe0503a202021740d00a20393560109c1804) (WD 40 (WS 13 6 0x10a089684641e90bc80e) (WD 40 (WS 28 26 0xf9b05084ac07e1fa008c1366088008c0760b20844004606e0000870080b0620fd005e080b058002204e00de04c006a04a01808460851042084403604d9830090802a007f02803a202004d981e11b681a107980c09ab00809c1804) (WD 40 (WS 26 26 0x4256140dd989603fc251a9b08c75041ea6cc08804601da65704402301b8001070353617804404e06f01300d404a0c0411808c04200360d09b303048400a807e8281d100809b301e0908068ea080e4d58021383004) (WD 40 (WS 18 13 0x4850c01f8808c08188405e081602042020e8203618068300c120204806) (WD 40 (WS 12 2 0x85082c) (WD 40 (WS 15 3 0x214203f081a) (WD 40 (WS 28 26 0x80b0500f3789684ac07e1de308c1f3607a1366088008c076132b844004606e00008700ef185e002204e00de04c006a04a01808460046042084403604d9830090802a007f02803a202004d981e11b681a0f9b00e09ab00809c1804) (WD 40 (WS 14 9 0x85082308624178858210900c2020806) (WD 72 (WS 28 26 0x1016090006a0500f3789684ac07e1de308c1f3607a1366088008c076132b844004606e00008700ef185e002204e00de04c01808460046042084403604d9830090802a088a02803a202004d981e11b681a0f9b00e09ab00809c1804) (WS 28 26 0x4f60900212050104f896fd7c07e1de308c025a07a60fe08802bc0763527844015e06e00028700ef185e00aa04e045604c0782846015e042088a03a015e034183f8302d2802a122a020183f81e255481a012d00e305700830c7804)))))))))))))))) (WS 27 24 0xa6700fc11be1f073c8390f0506e00020e03c141b03c1434018986203130b001101380de02600d404a060208c423a10863ec1a121002a01fc0501d1008041280c04d981202a60181ad20203624030ea9804)) (WD 32 (WS 12 2 0x84082c) (WD 63 (WD 66 (WD 32 (WS 15 3 0x210203f081a) (WD 32 (WS 18 9 0x1004050212808c50170403a200c8b82c1e0688006) (WS 29 26 0xf0b708001c0084105104640f3022018100ecb62e04403020370002c1c0088d0c0105105c022342b00bb01382628098091c04a1085823006f6108013f06c40f3030635801502ba80a09fd804040f301e0cbf00d0537c049026c010c1c2004))) (WS 26 25 0xb220849e481f91be0881db01d83700720ed81b80008700ed81803b605600881380de04c01a81281808461bb40d071183211be0c090802a01fc0a03a202011be0781e681a00d404836700a071602098c804)) (WS 29 24 0x864403f0bdb823059640e42f6e06e00028380bdb81b02f6e0d017b705c00aa027022b013008480940f0504617b7021006260e854f00685a5002a027b014091500802c8e030183f8120a158050176e0200c5700c494f804))))))))) (WS 25 27 0x5ca01e06f50880af07c07f03a01181b80010e004606c011834011818008c0ac02204e06f02601a812830108c5ca03c09701a093a0b12100543a20200b940e04840682e502c0a201419300919ce0305da00c69b804)) (WS 12 2 0x844800)) (WD 75 (WS 13 5 0x109642221890b0814) (WD 69 (WD 64 (WD 73 (WD 83 (WS 16 14 0x50a6189280801834302c4026101c1016181408122810280c20060802) (WS 24 28 0x21c0a68340800af0960fe07404606e00087004606c02306804606004605602204e0de04c06a04a18084608c03406483210a82c90802a41a0263a202010681c12101a1068162f001210e00e2798066d18043e6800)) (WS 24 27 0xa16092b9408069b88a0af0960fe07404606e00087004606c02306804606004605602204e0de04c06a04a18084612e03424e82c90802a5ca0263a202017281c12101a1728160a20143260120a980c2ed006)) (WS 24 27 0x7440801c3896e2e844bc7072c0d06e000870c0d06c60686822186222185802204e0de04c06a04a18084696c8340e883070482c90802a07f0283a20220e881e12101a1f88120a980c1c90087c900479e800)) (WS 25 24 0x4ed04511be25a11d088e7907278283700041c1e0a0d87828680c4c31062616008809c1bc04c06a0250c041198fb068a6702c90801503f80a0e8804024201a26cc09054c03002000d883804))))))))))) (WD 34 (WS 12 2 0x84482c) (WD 34 (WS 14 7 0x184420e083440b08142022806) (WD 58 (WS 13 3 0x41d1050814) (WD 50 (WD 60 (WD 64 (WS 24 28 0xf170802a60780af0640fe07404606e00087004606c02306804606004605602204e0de04c06a04a1808460a983e19703432082c90802a78b8263a20201b881c12101a1b881610b0143490123790069ad004334802) (WD 67 (WS 25 27 0x29de219d1010015e0640fe03a02301b80020e008c06c02303402301801180ac04404e0de026035012860208c0e483835381a07440c1a6605921002a3a2011074407848403458f0141f8809054c031f24008ac6800) (WD 68 (WS 24 27 0xeb008829b8867440800af0640fe07404606e00087004606c02306804606004605602204e0de04c06a04a18084608c03410a82c90802a3a20222c381c12101a2c38163ce8120a980c58f0065f3004229800) (WD 63 (WD 82 (WD 61 (WS 25 27 0x67341ea6cc1100af06407f03a01181b80010e004606c011834011818008c0ac02204e06f02601a812830108c9c68380c141a13660c05ef05890802a1d101013660782420340f68146734083640033ade00c9c1804) (WD 78 (WS 26 27 0xe6989c5e381ea6cc088057819008c06e00041c008c06c01181a008c060023015804404e06f01300d404a0c0411823883800680d0a7403226cc0c00c802e48400a80fe0281d100809b301e08a4068bc700e4e0c011154800) (WD 32 (WS 12 2 0x84082c) (WD 36 (WS 12 2 0x84882c) (WD 41 (WS 12 2 0x852800) (WD 69 (WD 41 (WS 26 25 0x2cdc052754c2289fe07a0af019011806e00081c011806c02301a0118060046015808804e0de01301a804a180811800c83a0fb20e003403409c80ca42002a07f00a0e8802012100689b301213fc039244006) (WD 73 (WD 74 (WS 30 26 0xc8d025020198920f07a272db6807e09b30220015e064002301b80001070002301b0004606800230180008c0560011013801bc04c003501280301046029520e8190003604d580c809b3030048400a81a1802801d1008009b301e176bc0681383004) (WD 83 (WD 36 (WS 17 8 0x824102985124289c803f020e840342010) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 18 9 0x10480829828920e272007e020e81036100681010) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 12 2 0x848892) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 14 7 0x204882988922270838404100c) (WD 41 (WS 12 2 0x852806) (WD 41 (WS 14 7 0x205282988922270838404100c) (WD 41 (WS 17 11 0x4148414c28920c4e401f88110083a08180407840341010) (WD 41 (WS 14 8 0x21490a622720a42070816204080c) (WD 41 (WS 17 8 0x829082985124289c803f020e840341010) (WD 41 (WS 13 4 0x429429902080c) (WD 41 (WS 17 8 0x829102985124289c803f020e840342010) (WD 41 (WS 12 2 0x85280c) (WD 41 (WS 12 2 0x85289c) (WD 41 (WS 17 8 0x1429102985125007e041d080684020100c) (WD 41 (WS 12 2 0x85282c) (WD 41 (WS 15 3 0x214a03f081a) (WD 41 (WS 18 9 0x10520829828920e272007e020e81036100681010) (WD 41 (WS 15 8 0x20a58299449189c107440d1808200c) (WD 76 (WS 28 27 0x135609801bc052030104819280a601fc0940f34892112189ccdc807e26cc088015e064008c06e0001070008c06c0046068008c060008c056004404e00d404a06f383a011803409b3030121002a074402009b301e1bfb01a0c940101383004) (WS 14 7 0x209882988922270838404100c))))))))))))))))))))))) (WD 32 (WS 15 3 0x210203f081a) (WD 32 (WS 13 5 0x84085320c901c806) (WS 24 27 0x1fe8403cd0a628a0880af06404606e00087004606c02306804606004605602204e0de04c06a04a18084600d03413d0320a283000c82c90802a07f0283a20200a281e12101a21b8121e680e7a6004391000))))) (WS 26 25 0x2cdc092754c2289fe07a0af019011806e00081c011806c02301a0118060046015808804e0de01301a804a180811800c83a0fb20e003403409c80ca42002a07f00a0e8802012100689b301213fc039244006))) (WD 84 (WS 15 11 0x62a0445107a411020c8418081e10242038c044006) (WS 27 27 0x526a2a1afe045007f07a30701486a901f810683200d206e00030e003481b003483400d206001a40ac019813814d026013e04a090308c037a0e801381a1b1802a02fa0502b9808030700e06b781a0c1c02c00fe038e808045340804)))))))) (WS 27 26 0x1c420527c1007e05780c804601b8001038011806c01180d0046018008c02b008804e06f009806a012830102303ed03a0b7707000d00d029a0190e21030484005407f00a07440100e2101e280c0340a8a049231c020878800)) (WD 81 (WD 36 (WS 15 3 0x212203f0818) (WD 36 (WS 26 24 0xfe41227f807e10681904b407406901b800307006901b00d206806901801a4056033013853404c09f0128903046226a0e02a8034d8c00a80a002857300801c701a3a3204a29a006aff20114f3800) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 28 27 0x5260483f900a2758007e106806417d0074069006e000c070069006c034806806900600690056033004e14d004c09f004a240c0460fe403e25b983807fa03403f9030d8c002a573002003f901e0c6801a38358128fb4006b1ee8045477800) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 28 27 0x54778483f900a2758007e10680640d84074069006e000c070069006c034806806900600690056033004e14d004c09f004a240c0460fe403e25b983807fa03403f9030d8c002a0526028573002003f901e0c6801a38358128fb4006b1ee804) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 28 27 0x8fb40483f900a2758007e10680640d84074069006e000c070069006c034806806900600690056033004e14d004c09f004a240c0460fe403e25b983807fa03403f9030d8c002a0526028573002003f901e0c6801a3835812b1ee8045477800) (WS 28 27 0x2a0e04835900a296d007e13240641bc807407a806e000e07007a806c03d406807a806007a805603b804e184804c0b9804a0d6403e029303a23378380f500340359030fce002a65b8020035901e0cc201a4238812870c006cef18045d2e800))))))))) (WS 25 27 0x6e2028b2080fc0af06407f03a01181b80010e004606c011834011818008c0ac02204e06f02601a812830108c6e203c0cb81a24200a87440401b881c0ffc0c06e20582160283490123c5c060de4018cf1008334800)))))) (WS 25 27 0x6e201e015e0c80fe07402303700021c008c0d8023068023030011815804409c0de04c0350250602118dc407819703419041624200a87440401b881c09080d06e20582160283490123c5c060de4018cf1008334800)) (WD 60 (WD 64 (WS 24 23 0xd570802a60780fe07404607200087002204e0de04c06a04a1808460a983e0fd03423282c90802a6ab8263a202018081c12101a1808160fd01432d01230900669480436c800) (WD 32 (WS 12 2 0x84082c) (WD 32 (WD 75 (WD 63 (WS 15 3 0x101f8420081a) (WD 81 (WD 85 (WD 50 (WS 15 3 0x219203f0818) (WD 50 (WD 86 (WD 87 (WS 14 5 0x10ae21920a220f8826) (WD 88 (WS 24 28 0x6ac0b07440ae8400ac0fe07404606e00087004606c0230680aa06242005e2ef05a0aa05802204e0de04c06a04a1808460f00421f68380640360e883090802a3a20220e881e1f681a1f88124c980c6110067c9004) (WD 89 (WD 69 (WS 26 24 0xeda22873c8b2a6702c01fc0ac03f81d004606e00021c004606c008c1a00fe05e048416802204e037813006a04a06021180460420a820d090802a0e88080412818096a05060b012069e030e81006) (WD 90 (WS 16 15 0x20b4088a10b280b010ac106c0868085e0834101808140812080c18083806) (WS 26 22 0x2302d06f68b29db02c00fe07401181b8000870011816802204e037813006a04a060211804604209f60d090802a0e880803cc81808de0505e801202a6030295808422a0183d9804))) (WS 28 25 0xe8c8b23fd20ac89180aa02fa07400d206e000187000d206c006906805068621fe905e164505a0506858006604e029a04c013e04a048184605d8842060b03804348365fa402a0ae60200bf481a21e580c04d50081d44804)))) (WS 13 4 0x856219112c85c)) (WD 65 (WS 16 11 0x6082807e1896306c1868083808341018081408082806) (WD 87 (WD 69 (WD 88 (WD 91 (WS 27 26 0x7df05b4d980a2ee680fc03f81d00230370000870008c0d8008c1a001182d002204e01bc09801a81280c0423004604226cc07c1de80d095e41904d983012100540e8808026cc0f0dc58180e68028244601898f802095d802) (WD 50 (WS 12 3 0x864832806) (WD 50 (WS 27 27 0x6bd419059b85b09c188a9b30145dcd01f933084b004606e00010e001181b0011834134206226840b0008813806f026006a04a030108c4e201089b301f137b036257906413660c0484015007f028074404013660786e2c0c0911806) (WD 73 (WS 17 16 0x144904190516d00b040570825820b01042081b100982038201a080b02048400c0802) (WS 27 27 0x153402480fd03200f00b6769f11454c028816e04b07f007404600dc00101c0118036011806803f40b00440138378026035004a180808c10a81082a601f0b10838006c068054c0c24200151d1002002a603c242006895e40929dc006))))) (WS 25 27 0x49d02c19ce15c2a60a207f03a01181b80010e004606c011834008c16804409c0de04c035025060211808c0840a983e09701a24200a8ce704c3a20200b940e04b60602e502c0e80141930090bb4018d37008311800)) (WD 86 (WS 14 9 0x10ac42ba0a2217885a20f88262020806) (WD 92 (WS 27 27 0x3e6c2e00d205609c688a0118105366028ba8203f00fe074008c0dc00021c002303000d205c008c0ac008813806f026006a04a030108c4d980f83ab81a138e83209b306024200a81d101004d981e1aff0301b2c0504f1c031388004) (WS 27 27 0x2e222e02a6056083508aa67015c08682580ff03a011806e00040e004601b004603402a605c011009c0de01300d402506020460230084006c0d121001500fd028533804c3a2008053380e048401a14ce02c3b9a048a770032054804)))) (WD 50 (WS 12 3 0x864832806) (WD 50 (WS 26 28 0x3ef81912230aea5482891688963b9a10004606e00021c004606c008c1a080b06205d616880b05800881380de04c01a81281808462144108a5483e21100d89ab03213660c090802a01fc0a056f8240e880884d981e04840689c1804) (WD 88 (WS 28 28 0x92240b009e0064706b0ae07f20a2135709602fa07400d206e000187000d206c006906809e0058006604e029a04c013e04a04818460ab204201fc83e0fbe038090e0360e8c8301b1802a2d4f8240ae60220e8c81e15a781a21f70061d4480402e3800) (WD 86 (WS 14 9 0x20ac219105e2160842205100c2020806) (WD 90 (WS 16 11 0x60b480b01896306c1868083808341018081408082806) (WD 89 (WS 26 25 0x9da0b224f82d075b0acb9002c01fc07402301b8001070104c1a820986602301803ad85c023015804404e06f01300d404a0c041182f1834096a0c921002a1d1008038601807660509c6812587a0189bc804) (WD 93 (WS 26 27 0x276c0ba2ada2c81180b466a82b007e86435182581fc07402301b8001070335417007e85801101381bc04c0350128301046042a10800d8342e080c921002a4ed809874402013b607024201a13b60581f50124638010e98800) (WS 26 27 0x15cc0ba06902d03f90ac0884192c680aa15b22582fa07403481b800187007f2170221058019813829a04c04f81284818460bcc1085c0838053c0d82b9830c5300a8ae60220ae607862981a17a60491a70065d6c0108cd000)))))))))))) (WS 24 23 0xc100aa1fc07408c06e00107008c06c04606804605a04404e1bc04c0d404a30104608c04200f03a23c83808c034c0802a74402018101a4d981213500c902006ea9804680800)) (WD 86 (WD 94 (WS 13 3 0x42f10fc82a) (WS 28 26 0x90800bc33730ac48300a207f0074023006e0004070023006c011806819b985e1ad185a011004e06f004c035004a0c040460230042120c03c05e383804ba0341d10020048301c0483016028a01415a7812311180c20d40063864804)) (WS 25 27 0x339c2b2e5014527407e32844b03f81d008c0dc000870023036008c1a0ce70b802204e06f02601a812830108c0460422e501e04b80d12100543a20200b940e04b60602e502c0e80141930090bb4018d37008334800)))) (WD 74 (WD 63 (WS 15 3 0x101f8420081a) (WD 94 (WS 13 3 0x42f10fc82a) (WD 81 (WD 87 (WS 28 27 0x26d60ae057c0a290800bc057809607f0074023006e0004070023006c011806802300600230056011004e06f004c035004a0c04046015f03e01f683a08a7034136b0261d10020048301c0483016044701415a7812094600638648041914800) (WD 88 (WS 28 27 0xed780b065b80aefce00bc014f0960de4074034e072008606e0007070008606c00430680086060008605601dc04e0c2404c05cc04a150704604a283a0e20838010c0340cb703032dc0220cb701e1daf01a1b970121f840066cfe0042c60000) (WD 93 (WS 25 27 0x2e502e92d81612100bc05784b03f81d008c0dc000870023036008c1a008c0c004605601102703781300d409418084609701a172809874404017281c096c0c05ca058144028326012054c060bb4018d3700837a800) (WD 85 (WD 70 (WD 95 (WS 27 27 0xad3c2fa6cc05d24200bc02bc12c07f01d0046037000107001180d801181a0046030008c056008809c06f013006a0250301046236d07004ba0d04d98181f880240e8804426cc07800b40a15a78102df5018ce100189c180201d6800) (WS 27 29 0x12330be1f1a119ef002a874405d07d5094124912c02301b8000838008c06c008c0d002301803e342f008c056008809c06f013006a025030104601c90700f420d80e88184ff002a09d10501d100880e880f09fe01a07e202424660387c90020ac6800)) (WS 24 28 0x15e08cd580aa7440ba0e209404606e00087004606c0230680460600af05c04605602204e0de04c06a04a1808461f68380640360058320e8830fb402a0f00283a20220e881e1f681a1f88126168067c90043df000)) (WS 24 24 0xc100aa15e09608c06e00107008c06c04606808c06008c05604404e1bc04c0d404a30104626983806e034c0802a0fe02874402018101a0540144d981215300c9b6006ea9804770800))))) (WS 28 26 0x48300a290800bc057809607f0074023006e0004070023006c011806802300600230056011004e06f004c035004a0c04046120c03c05e383804ba0341d10020048301c0483016005a01415a7812175800c20d400638648041d01800)))) (WD 94 (WS 16 4 0x80bc0840402a081a) (WD 88 (WS 26 24 0x30202c24200bc07f025015e09602301b800107002301b0046068023018008c05601101381bc04c035012830104601540e816a83804600d074402006040684d981202a40305ba0063aa60106c6800) (WD 95 (WS 27 25 0x2ca30bed60016090802f00fe04a015e09601180dc00041c0046036004606801180c0023015802202701bc04c01a80940c041184ed01c07de8340e88040358006036340a04d98122ca30205e920313bc0030ea9804) (WD 93 (WS 27 28 0x5e981741a7c2f87aa0585a500bc09ec1280dac2580af037000287002bc0d802bc1a00af030015e056015409c1158130109025078284607d30685e9809891501005e981c03d503017a6058096c0a0f14812069f01c2fec0190d980212b7800) (WD 77 (WD 85 (WS 29 27 0x628402a875c0134a1580ba00d20370000c1c003480d800d20680034831001a4160019809c053404c013e0250240c118041a084053483a0436c1c006fc0d80ce0064142b0307d9c01500be80a0a158044142b01e0fb380d011dc0486c240080d38000) (WS 24 24 0xc100aa1fc09415e09608c06e00107008c06c04606808c06008c05604404e1bc04c0d404a30104605503a16a838118034c0802a74402018101a4d98120a900c5ba006ea98046c6800)) (WS 26 25 0x1d1009a0fd82f9b200bc1fc025057809608c01b800407008c01b011806808c018023005604401386f004c0d40128c0404606a20e840383811800d3ab002a1d5806936601207ec03904e006ea98011b1a000)))))))) (WD 78 (WD 61 (WD 68 (WS 27 23 0xf9202220e683d074408001fc0e801181c8000438002204e01bc09801a81280c042314ba834535b05824200a81d10110ea981c02420343aa6058a5d40a09c181241cd02086400304de4042717806) (WS 25 23 0x3f102235ca0f474408007f03a01181c80010e002204e06f02601a812830108c9c683809e41a13660c056305890802a1d1011136607824203413c8146b94083870033ade00c9c1804)) (WD 34 (WD 50 (WS 12 2 0x86482c) (WD 50 (WS 12 2 0x864844) (WD 50 (WS 12 3 0x864832806) (WD 50 (WS 24 22 0x3e506427284422189c74408004607200087002204e0de04c06a04a18084607f0361c90320e883070482c90802a07f0283a20220e881e12101a1f88127c90045d5800) (WD 83 (WD 66 (WS 15 12 0x81088191022407a413881610212036305860690072000) (WD 68 (WS 26 23 0x2eac08888f42992718443a202001fc07402301c800107001101381bc04c035012830104630fe0d121002e5ab80b121002a1d100889da01c2768058c3f814271a04911e8104f100189bc804) (WD 71 (WD 59 (WS 24 28 0x2bc076fc40882b7844f3a07a8d009c7440800fe07404606e0008701a406c0d206804606004605602204e0de04c06a04a18084608c0349ab0324d983010a82c90802a3a20224d981e12101a79d00e9c18049c6800) (WD 42 (WS 14 9 0x854822107a227083220c081e2038806) (WD 42 (WS 24 19 0x4d98547d70444fb07a3b089c0fe07404607200087002204e0de04c06a04a1808469ab03203882c90802a3a202012101a27d80e9c18049c6800) (WD 42 (WS 13 5 0x85483d20c901c806) (WD 42 (WS 13 4 0x42a4299088810) (WD 42 (WS 12 3 0x854832806) (WD 42 (WS 12 2 0x854844) (WD 42 (WS 12 2 0x85482c) (WD 42 (WS 13 7 0x415214c84444e20d1028810) (WD 70 (WS 13 6 0x211908e83d21a10bc80e) (WD 42 (WS 26 27 0x10a8540d202301180769b3022046484475041e909589c07f01d008c06e00041c008c060069017008c05601101381bc04c035012830104600360d135603226cc0c121002a1d100809b301e0908068ea080e4e0c01138d000) (WD 42 (WS 13 7 0x215214c84444e20d2058810) (WS 25 27 0x8815034811808c0769b30440ade111b2c0f48d009c07f03a01181b80010e004606006902e01181581bc09806a04a0c042302300d13560644d983008541624200a87440404d981e09080d1b2c0393830089c6800))))))))))))) (WS 29 24 0x9c680474d98022138d010921770a64ccdc22157ee2701fc00e804600720004038271a0198044009c0de004c035002506020118d3870689ab003226cc018242000a874400404d9801e144b80c1a70e05121770209c18004)))) (WS 25 23 0x3824298a11138e880800c583a02301c80020e004404e0de026035012860208c0388362d8c1907440c24200540388283a201107440784840343f1012382407087e019f24008bab000)))))) (WD 34 (WS 12 2 0x84480c) (WD 36 (WS 12 2 0x84882c) (WD 34 (WD 74 (WS 13 3 0x4251088828) (WD 83 (WD 36 (WS 13 7 0x212214c84444e20d2058810) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 12 2 0x848844) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 24 23 0x79e8480fe0942bc84415307a55d09c74408004607200087002204e0de04c06a04a1808462bc8340e88305b182c90802a3a20220e881e12101a1f88120a980e1c90087c9004) (WD 68 (WS 26 23 0x2eac08888f42981fc09430fe110e8808002301c800107001101381bc04c035012830104630fe0d18f002c48400a8744022276807024201a27680589c6812447a04127180c4f100189bc804) (WD 36 (WS 24 23 0x9ab048fc40880fe0946ad84415307af3789c74408004607200087002204e0de04c06a04a1808466ad8344d9830d9382c90802a3a20224d981e12101a0a980e9c18049c6800) (WD 36 (WS 25 22 0x30fa090fc40889bd05303f8250e8810004607200043800881381bc09806a04a0c042322280e09b306003882c4840150e880889b303c12101a4de808299a03138300813c800) (WS 25 23 0xc04123f101101fc0941d80220a981e9fdd138e8808004603900041c008809c1bc04c06a02513560e07600689b30303e881648400a8e880449b301e12100d054c03a706008eb7800))))))))) (WS 24 22 0x6cc0a60fe0942a089c74408004607200087002204e0de04c06a04a1808461c90320e88301c402e90802a3a20220e881e0e881a1f881236600e0f380a7c90045d5800))) (WD 86 (WS 25 27 0x7bac2b1c120f450889c74404007f01d01180e400107001c4313dd6179e090b403885802202706f01301a809430104601c42100e20d83a206121002a3a201107440784840343f10123824072710030724010f92004) (WD 34 (WD 34 (WD 68 (WS 26 23 0x2ae808849c611069f07a91502004f607405781c800287002a813845604c08481287828460bd20d070382cb4a00a922a02218be0705a501a18be0582f48143cde04834f80e321c01a190004) (WS 24 22 0xfc4088cc4044eae07a88a09c7440800fe07404607200087002204e0de04c06a04a1808466ad8324d98301c402e90802a3a20224d981e0e881a75700e2fd8089c1804)) (WS 12 2 0x844800)) (WD 75 (WS 13 5 0x109642221890b0814) (WD 63 (WD 66 (WS 15 12 0x8108811203d209c40c4816101b182c303480390064000) (WD 70 (WD 77 (WS 28 24 0x1f8809a1fdd08c0c3e884832787e03b00960a0607a4d9808001fc074008c07200010700fee85e004404e01bc04c00d404a030104604d583809b3030121002a26cc02209b301e0e0f81a050300e13830040279000) (WD 68 (WD 36 (WS 13 4 0x424423112c85e) (WD 36 (WS 12 2 0x84880c) (WD 36 (WD 76 (WS 28 25 0x9ab098088a04803a209a1e6f08c86dc07e0f378961fc207a26cc08000fe074004607200008700f3785e002204e00de04c006a04a0180846088a03604d9830090802a136602404d981e11fc81a0fe100e09c180409c6800) (WS 24 21 0x3090986020883a209a0fe07404607200087002204e0de04c06a04a1808460fd03423282c90802a18081c12101a1808160fd01432d0120a980c69480436c800)) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 25 23 0x30fe12143c110ae609a2f48460bd22593c40f42fa07406903900061c05e90bc06604e14d02604f812890308c0a982cd8c0150a1e0706c603428781644500913c4038a4e00d4ba804) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 24 21 0x3090486020883a209a0fe07404607200087002204e0de04c06a04a1808460fd03423282c90802a18081c12101a1808160fd01432d0120a980c69480436c800) (WS 25 23 0x120612143c110ae609a2f48460bd22593c40f42fa07406903900061c05e90bc06604e14d02604f8128153059b1802a143c0e0d8c06850f02c88a012278807149c01a975008c3f800)))))))) (WS 28 23 0x26cc088074409a1fdd08c0c3e884832787e03b00960a0607a01fc074008c07200010700fee85e004404e01bc04c00d404a030104604d583809b3030121002a09b301e0e0f81a050300e13830040279000))) (WD 42 (WD 67 (WS 26 28 0x572a21838705415e0231d100800fe01d011806e00081c011806c02301a01180600af0170118056022013837804c06a012860204638900d00160320e880c1c1202c90800a8e880220e8807848401a2fd00509a581275820113cf000) (WD 76 (WD 68 (WD 59 (WS 25 28 0x2bc03b7030220b6b10c2a607a74404002301b80020e034806c0d203402301801180ac04404e0de026035012860208c01a03400c81648400a81fc05074402229900e0908068a6402c7728120a980729d00198210084a8000) (WD 84 (WD 83 (WD 36 (WS 26 28 0x1698120bee0a604601daeac0882ece21834808c3a202001fc07402301b800107002301801a405c023015804404e06f01300d404a0c0411811803408540b121002a1d100889da01c09080689da016271a0485f70104f100189bc804) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 27 28 0xb4c090028829808c03b2eac08822b310c0d202324dc03f0e8808003f80e802301b8000838008c06003480b8023015802202701bc04c01a80940c0411824701b121002a0e8804427680705bc80d09da016138d02401440409e200309bc804) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 24 28 0x3e684808c0767bc0881a408c1d607a7440800fe07404606e0008700460600d205c04605602204e0de04c06a04a18084608c03411383210a82c90802a3a202210681c12101a1068162f00120eb00e3288066d1804) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 12 2 0x848898) (WS 25 28 0x18082402882982300ed81408819d4430d20231d101001fc07404603700041c01180c01a405c04602b01101383780980d404a08c01a08540b242005474402221a00e090806886802c6f381202880821e001991f0085a6000)))))))) (WS 24 28 0x6b20a64cf0a808c0761a408c74408004606e0008700460600d205c04605602204e0de04c06a04a18084600d0343818320e883000c82c90802a07f0283a20220e881e12101a46001235900eb56806561804106800)) (WS 24 27 0x74a0a808c076d640889828981a408c10709c74408004606e0008700460600d205c04605602204e0de04c06a04a18084600d03402883200c82c90802a07f0283a202227081c12101a2708169c18049c6800))) (WS 14 9 0x2088215107a227083220c081e2038806)) (WS 14 6 0xe26088641508126020802))) (WD 83 (WD 42 (WD 74 (WS 27 29 0xd25094220d0a800b02982bc046679807e25f810004601b8001038011806c01180d0046018015e02e0118056011009c0de01300d402506020461356070197a0d812fc18242002a111d05025f8088285010025f81e22ee03400580413830021d6f000) (WS 25 26 0x3f81289b30545820530af023062f13808c06e00083802301b008c0d008c0600af02e023015808809c1bc04c06a0250c041189ab07011803410a81648400a8e8804024201a2c100815dc032706008eb7800)) (WD 36 (WD 42 (WS 13 5 0x85483d20c901c806) (WD 42 (WS 13 4 0x42a212214c810) (WD 42 (WS 12 3 0x854832806) (WD 42 (WS 12 2 0x854848) (WD 42 (WS 12 2 0x85482c) (WD 42 (WS 13 7 0x41510910a644e20d1028810) (WD 68 (WS 26 29 0x2eac08845661222c90a60af0230e8808007f01d008c06e00041c008c06c01181a008c060057817008c05601101381bc04c0350128301046332e0d197c02c48400a8744022276807024201a2768058bb3814271a0491648104f100189bc804) (WD 42 (WS 28 29 0x8d00540fc4088015e08c84ac07e1f7c07a074408000fe074004606e0000870004606c0023068004606000af05c0046056002204e00de04c006a04a018084608440360fc383204d9830090802a03a202204d981e11b681a0fbe00e061880609c180409c6800) (WD 42 (WS 13 7 0x21510910a644e20d2058810) (WD 59 (WS 24 28 0x2bc076022054fc40882b7848f3a07a8d009c7440800fe07404606e0008701a406c0d20680460600460560de04c06a04a18084608c0349ab0324d983010a82c90802a3a20224d981e12101a79d00e9c18049c6800) (WS 24 28 0x8c076022054fc40882b78481a408cd9607a8d009c7440800fe07404606e0008700460600d205c0460560de04c06a04a18084608c0349ab0324d983010a82c90802a3a20224d981e12101a6cb00e9c18049c6800))))))))))) (WD 36 (WS 12 2 0x84880c) (WD 74 (WD 67 (WS 24 29 0x42008615e08c38707a7440800fe07404606e00087004606c0230680460600af05c04605602204e0de04c06a04a1808461c58341c90320e883037d82c90802a3a20220e881e12101a1398141f88121c380e7c90045d5800) (WD 68 (WD 36 (WS 27 29 0x5a60485d58110456621800b05302bc08c93700fc3a202000fe03a008c06e00020e002301b0023034008c06002bc0b8023015802202701bc04c01a80940c0411824701b121002a0e8804427680705bc80d09da016138d024002c0409e200309bc804) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 26 29 0x197c048985022004b09420d023171107aae602001a406e000c1c01a406c03481a01a406010681701a4056033013853404c09f012890304600a20d0ba9832d8c00a831f828573008841201c1b180684120164256048b8880e4ff601a9f3804) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 27 29 0x13c40485d5811045662184a804a00160a6057811926e01f8744040008c06e00020e002301b0023034008c06002bc0b8023015802202701bc04c01a80940c0411824701b121002a0b4c0501d100884ed00e0b7901a13b402c271a04800580809bc804) (WS 26 29 0x602048e1f0220ba988600c825002c0a615e0231d1008004601b800207004601b008c06804601802bc05c046015808804e0de01301a804a006c0d242002a08540a0e8802229f407048401a29f4058ef1812005804151a0066052010937000)))))) (WD 36 (WS 28 29 0x8d00480fc4088015e08c84ac07e1f7c07a074408000fe074004606e0000870004606c0023068004606000af05c0046056002204e00de04c006a04a018084608440360fc383204d9830090802a03a202204d981e11b681a0fbe00e061880609c180409c6800) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 24 29 0xc7e048fc408815e08cddc07a8d009c7440800fe07404606e00087004606c0230680460600af05c04605602204e0de04c06a04a18084608c0346f38324d983010a82c90802a3a20224d981e12101a6ee00e2b78089c1804) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 28 29 0x6188480fc408810a2094015e08c84ac07e1f7c07a0744080004606e0000870004606c0023068004606000af05c0046056002204e00de04c006a04a018084608440360fc383204d9830090802a08d002803a202204d981e11b681a0fbe00e09c180409c6800) (WS 26 29 0x1808483f10220471094057823232407e4d2c1e861889c1d1020004606e00021c004606c008c1a004606002bc17004605600881380de04c01a812822b83626ac0c84d983024200a82b78280e880884d981e16160689a580e27060109c6800)))))))) (WD 84 (WD 67 (WS 25 29 0xaed8860e485407f025002c14c2bc08c74404002301b80020e008c06c02303402301802bc0b808c05602202706f01301a809430104638e81a07440c1c3e05921002a3a2011074407848403460501426ac09002c041d5b0089e2000) (WD 68 (WS 25 29 0x181408819d44307f025002c14c2bc08c74404002301b80020e008c06c02303402301802bc0b808c05602202706f01301a809430104608c01a08540b242005474402221a00e090806886802c6f381200580821e001991f0085a6000) (WS 14 9 0x208822a107a227083220c081e2038806))) (WD 36 (WS 26 29 0x4468480b002a00fe0940578233c1407e3a1c1e874408001181b800087001181b002306801181800af05c011815802204e037813006a04a06021183ba8361d240c80e883024200a83a202203a20788a381a026204874380e46fa010895802) (WD 67 (WS 26 29 0xcd388609cc2a03f809415e02317e807a744020011806e00081c011806c02301a01180600af0170118056022013837804c06a012860204608c00d0c0a0320e880c042a02c90800a8e880220e8807848401a1aa2048bf400ee89a0119c9002) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 25 26 0x22af0904d98a807f04a05782308520f43f689c02303700021c008c0d802306802303002bc17008c0ac02204e06f02601a812830108c08c03410d019042a0b12100543a202009080d0852038f220109c1804) (WD 36 (WS 12 2 0x848806) (WD 68 (WS 14 8 0x822088622a10a62070816204080c) (WD 36 (WS 25 29 0x19950487e204403f8252ac814c15e08c3a204001181b80010e004606c011834011818015e0b804605601102703781300d409418084646801c02300d09b306010a82c4840150e880889b303c12101a5590082ab20313830080f6800) (WS 25 29 0x301048fc404407f02505781190da07a77444e3a202001180dc00107004603601181a01180c015e05c04602b01101383780980d404a15bc1c04600d10f00649b303010a81648400a8e880449b301e12100d21b403a7060090d5800))))))))))))) (WS 24 28 0x7840a604608c3fc07e04604422189c74408004606e00087004606c02306802305c02204e0de04c06a04a18084603903633b8320e883090802a07f0283a20220e881e1a081a1f88123c200e1728067c90045d5800))))) (WS 29 28 0x8c5a03f01a7c2b03aee138245408000058390054c1b800050e0015306c0054c340054c180069f0b801530560055027011581300424094078284608d3c1a0122a0c05a50054027b02809150110122a0783ae3030117c81404ed409023b40204dda0082618800)))))))))) (WD 50 (WS 12 2 0x86482c) (WD 50 (WD 34 (WS 12 2 0x844864) (WD 34 (WS 12 2 0x84480c) (WD 61 (WS 14 7 0x207a2270838404100c2022806) (WD 36 (WS 12 2 0x84882c) (WD 36 (WS 12 2 0x848864) (WD 36 (WS 12 2 0x84880c) (WD 34 (WD 36 (WS 12 2 0x848844) (WD 36 (WS 12 2 0x848800) (WD 41 (WS 12 2 0x852800) (WD 32 (WD 76 (WD 68 (WS 26 22 0xbab02204a68400316110c7809c3a2020008c07200041c004404e06f01300d404a0c0411803883648400a80fe0281d100889da01c09080689da016271a04815300c4f100189bc804) (WD 74 (WS 13 3 0x4251088828) (WD 63 (WD 82 (WD 36 (WD 40 (WS 25 19 0x3aa6142bf8090ca807e0fe04a17a81e854a0c808c07200083801101383780980d404a18082302060ea4200547440201eb80d13660485ea01c010006) (WD 40 (WS 12 4 0x850808806804) (WD 40 (WS 26 22 0x54e614062c07e690022131907a238c19004607200021c002204e037813006a04a060211807f0361a400c090802a01fc0a03a20201a400781e681a270604898c80e26f2022717806) (WD 40 (WS 26 21 0x10db8509b8c121ca20a4062c2501f504002301c800107001101381bc04c035012830104600e20d921002a00e20a07440201ca207024201a1ca205815300c4d58021383004) (WD 40 (WS 13 4 0x42841e90c880e) (WD 40 (WS 12 2 0x850840) (WD 40 (WS 26 22 0x436e1426e3048062c2526cc08877341e8d9386402301c800107001101381bc04c035012830104600e20d89b303048400a80388281d100809b301e0908068ee680e4d58021383004) (WD 40 (WS 17 8 0x1428401f840801064041d0806850102806) (WD 40 (WS 12 2 0x85082c) (WD 40 (WS 15 3 0x214203f081a) (WD 40 (WS 28 22 0x88a050137184886dc07e00fe09413660881fc207a0f3786400460720000870002204e00de04c006a04a0180846088a03604d9830090802a03a202004d981e11fc81a0fe100e09ab00809c1804) (WD 40 (WS 26 21 0xc028502b2a1226cc0884b421009ea06402301c800107001101381bc04c0350128301046167a0e8b0483426cc0c121002a03f80a074402026cc07824201a4d58021383004) (WS 29 22 0x4240a03900848901e03f183f82201c080f413c886400af0390000a1c0015409c045604c03c14230202c0e804f606c183f8301694015009ec0a02454040183f81e14d640d01c0803860ae01030c7804))))))))))))) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 12 2 0x848898) (WD 41 (WS 29 22 0x11530a40782848901e03f183f822060ae1300e0407a09e4432005781c800050e000aa04e022b026008481281016074027b0360c1fc180b4a00a804f6050122a0200c1fc0f0a6b20680e0401c30c7804) (WD 41 (WS 27 22 0x4d5829018084889780fc4d9822000403d0343864037713801181c8000438002204e01bc09801a81280fa41d007f03609b306024200a803f81403a202009b303c26e206800200709c1804) (WD 41 (WS 12 2 0x852898) (WD 41 (WS 27 22 0xddc29018084889780fc69502204d584c037f07a09fe0c801181c8000438002204e01bc09801a81280fa41d007f0360d2a06024200a803f81403a20200d2a03c26e20680dfc0709c1804) (WD 41 (WS 26 20 0x8436148602048da782903f80949ab026049384004601c8002070022013837804c06a012803883a90800a8e88020369e07048401a369e05823500c9c180125ff800) (WD 41 (WS 13 4 0x42941e90c880e) (WD 41 (WS 12 2 0x852840) (WD 41 (WS 12 2 0x852864) (WD 41 (WS 12 2 0x85280c) (WD 41 (WS 12 2 0x85289c) (WD 41 (WS 27 21 0x1b7852030109111f01f800404a136608813561300cfe1900230390000870004409c037813003502501f483a00f606c13660c0484015007b028074404013660784d840d09c1804) (WD 41 (WS 12 2 0x85282c) (WD 41 (WS 15 3 0x214a03f081a) (WD 41 (WS 16 8 0x852807e107a0864089c0836101a080e) (WD 41 (WS 26 21 0xc028520c041226cc0882b2a2612d084027a819008c07200041c004404e06f01300d404a167a0e8b0483426cc0c121002a03f80a074402026cc07824201a222e021383004) (WS 29 21 0x45605203c1424421b01f809ec12860fe088182b84c014581e8209f0c8015e0720001438002a81380424094088a03a0c1fc180b4a00a82454040183f81e135940d00a2c0386dec008062e802))))))))))))))))))) (WS 27 20 0x4d98149c7a01f80fe04a13560980c080c805162700460390001070008809c06f013006a0250301046075707426cc0c09080150744020136603c41fc068a5b4020133802)) (WS 17 9 0x1807e24200a11020c8083a141a0c06050102806)))) (WS 14 5 0x2898410089c20e0808)) (WD 83 (WD 68 (WS 27 23 0x1f24022181f85300c5844535b1383a202000460390001070008809c06f013006a0250301046007106c48400a807f01407440223aa60380908068ea980b1383012303f02065ca0309bc8044e2f006) (WS 26 23 0x1f88088bfe429a6e3040031611160789c3a2020008c07200041c004404e06f01300d404a0c0411803883626cc0c121002a03f80a074402226cc07824201a5ff204194f80c4d58021383004)) (WD 74 (WS 13 3 0x4251088828) (WD 36 (WS 25 23 0x28d21203161283f80a628442002a4191d1010008c07200083801101383780980d404a18082300e20d83a206121002a01c4141d100883a203c24201a1f880907f0038724010f92004) (WD 77 (WD 36 (WS 12 2 0x848806) (WD 63 (WD 79 (WS 28 23 0x101609e86dc07e0fc409a1fc20a6058c86426cc08000460720000870002204e00de04c006a04a0180846088a03609ab03204d9830090802a088a028136602204d981e11fc81a0fe100e09c180409c6800) (WD 82 (WD 70 (WS 28 27 0x222808c00fe09e86dc07e0fc409a1fc20a626cc08000460720000870088a062111405e088a058002204e00de04c006a04a0180846088a042088a03604d9830090802a136602204d981e11fc81a0fe100e01dc80c09ab00809c18040ae7800) (WD 80 (WD 66 (WD 36 (WS 18 12 0x40120c08420281808c80290c05c420b0801c120688016100484002) (WS 25 22 0x6020901fc09e26f8530a4e1002390c804008004603900041c008809c1bc04c06a02500200c00e205921002a0100111c9008001003c24201a26ac0909be039d5b00874e800)) (WD 71 (WD 59 (WS 25 28 0x2bc03b07f02789be14c31f84008e43201002001180dc0010701a403606901a01180c008c05602202706f01301a809430104608c01a00200c042a05921002a0100111c9008001003c24201a26ac0909be039d5b0086c2800) (WD 36 (WD 96 (WS 13 6 0x218108e85321a10bc80e) (WS 24 27 0x1a40c021504808c07641a0a40fe09e1d60a611386404606e0008700460600d205c04605602204e0de04c06a04a18084608c03410a82c90802a3a202010681c12101a1068162f00120eb00e6d18043e6800)) (WS 28 28 0x210b0480c0807602c808e10a808415d409e35950a611b28401ce186402c0080060406e000b07001640680604060060405602ec04e131404c091c04a0c080340058030c6b002a01600224e8c020005801e129701a352c8121aca80ea1748044a5b800))) (WS 27 27 0x410823846804201330a001fc13d62701f87e204d26cc080008c0dc00021c002303607fe066008c0c0011815801102700de04c00d4094060211804601a082683209b306024200a89b301104d981e11cd03406120204e0c02027b000))) (WS 25 22 0x8d7140c5807e0cac2001002001180e400107002202706f01301a809430104607f01b00200c24200540fe0280100111c9008001003c3cd01a26ac09054c031d5b00884c800))) (WS 25 21 0x11be0a431603f1db010008c0e400087001102703781300d409418084603f81b235c0c88df06090802a03f8140e880808df03c1e681a01a80926020313190081f0800))) (WS 26 19 0x2e4807e0fe025078284009ce11011807200081c008804e0de01301a804a180811827383490800a8e8802005140609b30120a98030020006754c010c31800))) (WS 25 20 0x3a204d062c250b9214c24f0400c8c3202301c80020e004404e0de026035012860208c03883690801500e20a04840344d98121724070040019d5300878b000))))))))) (WD 34 (WD 34 (WD 62 (WD 94 (WS 17 14 0x20178107c083d0219011380862042c02108106c802a080d0203810100806) (WD 32 (WS 26 18 0xb361024200bc19a81101fc07402301c800107001101381bc04c03501283010460dc00e00e88341d100800e8814136604815300c3740018ea9804) (WS 26 18 0xb361024200bc19a81101fc07402301c800107001101381bc04c0350128301046028a0e00e88341d100800e8814136604815300c0a68018ea9804))) (WD 86 (WS 13 4 0x85621f10bc80c) (WD 65 (WD 40 (WS 26 26 0x754c1405780acb37011048607a09c819011806e00081c011806c02301a01180600af0170118056022013837804c06a012860204600320e83ec83800d00d242002a07f00a0e8802012100689b3012090c038fd2006) (WD 94 (WD 40 (WS 12 4 0x850808806804) (WD 40 (WS 24 23 0x443050c580bc1928447ca07a33b86474408004607200087002204e0de04c06a04a18084607f0360e8830f3402a07f0283a20220e881e1e681a41a0123e500e6bd0065a7804) (WD 77 (WD 40 (WS 26 20 0x13661435380bc41001100dd07a043019004607200021c002204e037813006a04a06021180a383a01fc0da3a402a01fc0a03a202011d206806e80e26ac0209c1804) (WD 40 (WS 13 4 0x42841e90c880e) (WD 40 (WS 30 22 0x1c081404ed409a901e02f039008440331a190c1fc080005781c80002870002a8138045604c0084812807828460202c0e8027b036060fe0c14d6402a009ec0a060fe022060fe07829ac81a0c15c02030c7804) (WD 40 (WS 26 23 0x80b0503f10268c580bc4dc6110fac07a1cb21926cc08001181c800087000881380de04c01a812818084601fc0d84d98303cd00a807f0284d980884d981e079a0687d600e26ac0209c1804) (WD 40 (WS 28 22 0x1c08500fc409a89b80bc09a6044034186426cc08000460720000870002204e00de04c006a04a018084601f583a007f03604d98304de402a007f028136602204d981e09bc81a09ab00809c1804) (WD 40 (WS 12 2 0x85082c) (WD 40 (WS 16 4 0x85080bc402a081a) (WD 40 (WS 29 23 0x202c1401f881350db80bc09b8c2207f081e81e6f0c826cc0800023039000021c0004409c00de04c003502500602118111406c04d983047f2015001fc0a026cc04404d981e08fe40d03f84038135601009c1804) (WD 40 (WS 29 22 0x4ac0a02f4c09a968405e07f7611011330c874640800069039000061c000cc09c029a04c009f025012061180a9607400d903407464182c6700a802fa0503a32022074640f058ce0683a020101d44804) (WS 30 23 0x21205013b5026a40780bc0e4021100e0407a04f22190c1fc080005781c80002870002a8138045604c01e0a118080b03a009ec0d8183f830535900a8027b028183f8088183f81e0a6b2068070200e0c15c02030c7804)))))))))) (WS 28 20 0x245409addd00bc29928442f6e07a142b06402bc0720005070015404e08ac04c042404a0f05046018983a04f6036c93802a04f6028192701a183f81217b700e0050006494f804)))) (WS 27 24 0x9fe017841a0208a79c2204b407403480dc000c1c04ec03604ec06803480c00690158066027053404c04f8094240c11844d41c02a80341c7005402800a0ae601001c701a1d190240fe403114d0032bfc804))) (WD 32 (WS 14 7 0x84082090ac219106a219885c) (WS 25 28 0x39502035cc20952a158fb18441a703257302000190e40c586e000c3817d01a85f40cc0c58602a542e03161580cc09c29a04c09f025120611801c0682b9830d8c01505f40a15cc0442b981e1b180d17a6048ab601175b004))))) (WS 12 2 0x844800)) (WD 68 (WS 26 27 0x38240880578110b8889c744020028a07404601b800207004601b008c0680118188046058022013837804c06a0128602046006c0d242002a02dc0a0e88022299c07048401a299c058ee68120a980314ee006607e01094d000) (WD 75 (WS 13 5 0x109642221890b0814) (WD 36 (WD 63 (WS 16 8 0x807e0848107a0864089c0836101a080e) (WD 32 (WS 16 8 0x1840807e083808341018081408082806) (WS 26 24 0x1cf21032a807e0af02583f807404601b800207004601b008c0680460180118056022013837804c06a01286020460d160d242002a3a200801d101804560509b30120a98030020006754c010c77800))) (WD 36 (WS 12 2 0x848800) (WD 36 (WD 82 (WD 84 (WS 27 26 0x14f9c540046096650411002301111d403d108106401fe0e802301b8000838008c06c008c0d001101380de02600d404a060208c00360d0650418121002a00fd0501d1008065040f024201a270602447500389bc8044e2f006) (WD 59 (WS 27 26 0x57803b1eaf0a866c0149236a12008c03700020700d200d80d201a008c0300118056011009c0de01300d40250602046001907400d00d121001501fc0281d10040336007024200d0cd8016018f0240a340311c7004263e804) (WD 32 (WD 63 (WS 25 25 0xccc07e04603b1b7c2a102c14926884803482201181b80010e002306201182c00881381bc09806a04a0c042300d40e80b806c90802a03f8140e8808040b0382ba81a102c0b00fe0313560109c1804) (WS 16 9 0x807e104008a820a40834081c101808160814)) (WS 25 26 0x1711081140848caa04402bc11028a0e808c06e00083802301b008c0d002306201182c01101383780980d404a18082300360d0caa06121002a02dc141d10080caa03c24201a0d7809054c0319340111d4004)))) (WD 32 (WS 26 26 0x49121026cc0a40bde1200af04405141d008c06e00041c008c06c01181a0023062008c16004404e06f01300d404a0c0411909583800360d09b303048400a805b8281d100809b301e090806815300cbc00019383004) (WS 25 26 0x17110819540a48a042402bc11028a0e808c06e00083802301b008c0d002306201182c01101383780980d404a18082300360d0caa06121002a02dc141d10080caa03c24201a0d7809054c0319340111d4004))) (WD 36 (WS 12 2 0x848806) (WD 36 (WD 83 (WS 14 7 0x20a6a12089c20e10104030808) (WD 32 (WS 13 5 0x840853212106480e) (WD 63 (WD 71 (WD 96 (WS 13 6 0x218108e85321a10bc80e) (WD 79 (WS 28 28 0x10a209e015e0c084ac07e1f7c0a606188481366088004606e0000870004606c0023068004606000af05c0046056002204e00de04c006a04a018084608440360fc383204d9830090802a08d002803a202004d981e11b681a0fbe00e09c180409c6800) (WD 59 (WS 25 25 0x5780760fe04f0c4e1009ce14c13084804603700041c06900d81a4068046030023015808809c1bc04c06a0250c0411823006812083210a81648400a8e8804024201a26cc0909ce039d530086c6800) (WS 25 25 0x1180760fe04f0d2030062708019f0a609842402301b80020e008c0600d202e023015808809c1bc04c06a0250c0411823006812083210a81648400a8e8804024201a26cc09033e039d530086c6800)))) (WS 27 26 0xeb50477abc07e237c1101ec81100230370000870008c0d83a481983b6031076c058004409c037813003502501808460f4a06c11be0c0484015007f028074404011be07883c40d00350120153018235c0204c64021233800)) (WS 26 23 0x32a807e1cf210002004802302581180440fe01d011806e00081c011806c02301a008804e0de01301a804a180811834583490800a8e88020074406022d81426cc0482a600c754c010c77800)))) (WD 63 (WD 70 (WS 16 12 0x208c807e0844107a089c0862105e08580836101a080e080c) (WD 76 (WS 29 28 0x182b84c01b5823210580fc0782848307f04401ee81e829350c8015e06e0001438005781b0015e0d0015e06001b582e00578158015409c045604c0109025021440e80082068183f8301694015009ec0a02454040183f81e135540d00f74038618f008074b800) (WD 32 (WS 14 5 0x1040a26089c20e0808) (WD 83 (WS 14 7 0x20a6a26089c20e10104030808) (WS 25 20 0x46f8530626100659130c5807e18082402301c80020e004404e0de02603501281fc06c31c83290801503f80a0e880403cd01a26cc0911be039d53008850800))))) (WD 32 (WS 16 8 0x1840807e083808341018081408082806) (WS 26 26 0x1d4210326807e180812008c09604601100800800fe01d011806e00081c011806c02301a008804e0de01301a804a0d060d001003090800a8040022392008001001e072406022981426ac0482a600c756c010c73800)))))))))))))))))) (WD 61 (WS 14 7 0x207a2270838404100c2022806) (WD 59 (WD 94 (WD 36 (WS 12 2 0x84882c) (WD 41 (WS 12 2 0x852800) (WD 74 (WS 17 11 0x42520178107a044e020d81064802a041404068101c0806) (WD 68 (WS 25 27 0x42b02205780ec3d909c3a204001181b80010e01a406c069034011818008c0ac02204e06f02601a812830108c00d03400641624200a80fe0503a20221a140e048406868502c40e012054c061a34018b670081aa800) (WD 96 (WS 14 7 0x10c081d907a41b0868217880e) (WD 82 (WD 84 (WS 28 28 0x57068a805780c0718208803f8094411107a011806e0002070011806c008c068011806002bc05c0118056008804e037804c01a804a0602046010a83a023003422b38321c60830242002a0e880201c6081e048401a2706012208880e2c26808c446006) (WD 69 (WD 73 (WD 41 (WS 12 2 0x852892) (WD 83 (WD 36 (WS 18 9 0x1048102982892802f0289c020e9002a080682010) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 19 10 0x824020a605125002f01c4e0083a0206c800a8200d01010) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 12 2 0x848892) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 14 7 0x204882988922270838404100c) (WD 41 (WS 12 2 0x852806) (WD 41 (WS 14 7 0x205282988922270838404100c) (WD 41 (WS 18 12 0x414820a60a2484088802f0189c020e81030400a8101e080681010) (WD 41 (WS 14 8 0x21490a6829089c2070816204080c) (WD 41 (WS 18 9 0x1052082982892802f0289c020e9002a080681010) (WD 41 (WS 13 4 0x429429902080c) (WD 41 (WS 18 9 0x1052102982892802f0289c020e9002a080682010) (WD 41 (WS 12 2 0x85280c) (WD 41 (WS 12 2 0x85289c) (WD 41 (WS 18 9 0x2852102982892802f0083a400a8201a08040100c) (WD 41 (WS 12 2 0x85282c) (WD 41 (WS 16 4 0x85280bc402a081a) (WD 41 (WS 19 10 0x829020a605125002f01c4e0083a0206c800a8200d01010) (WD 41 (WS 15 8 0x20a58299449189c107440d1808200c) (WD 76 (WS 29 28 0x9ab04c006f014806020901be40a6079a44900af03004d9811001fc094cdc805e0448627001180dc00010700046036001181a001180c0015e05c004602b0011013801a809406f383a008c01a026cc0c1bfb0054074402004d980f06fec0681be40201383004) (WS 14 7 0x209882988922270838404100c))))))))))))))))))))))) (WD 32 (WS 13 5 0x84085320c901c806) (WD 79 (WS 29 27 0x544c2780c3108029520a6136604453e802f00af00ec008c06e000083800d201b003480d0008c060004602b00110138037809800d404a0180823029be0d826ac06409b30305cf001502e1e0a00e8804009b301e0b9e00d052a403827060080d74800) (WS 26 27 0x4f609e25e6100b110a61308220dac07605781b800287020d01b041a068057818015e05602a813845604c08481287828460af00d023903204c20c053482cb4a00a922a02004c20785a501a2e1e04858880e9500011058000))))) (WS 27 27 0x1b9b824a08644514b60a83f4814828d03000bc03b023006e00080e00bb01b00bb03402300600a340b808c015808802706f004c06a0094301011800c81d065683800d006921000a81fc0141d100200fd203824200683f480b0cff812)) (WS 27 27 0xd7f0228a4d45418380a400fe180d5202f039b03b00d206e00030e011b41b011b43400d2060007f0b80348158033027029a04c027c094120611806f41d00270346b7805405f40a0573010060e01c0d6f0341838058e808045340804))) (WS 29 26 0x74641490e680bc041a03b003481b800030e004ec06c013b0340034818001a40ac006604e014d026004f8128090308c044303a01d201c0009c0d00d130640e8c8305126015005f40a015cc0400e8c81e0a24c0d01f9e0203a890080c48000))))))) (WS 27 24 0x9fe017841a01d825a03a01a406e00060e027601b027603401a406003480ac033013829a026027c04a120608c226a0e015401a0e3802a014005057300800e380d0e8c81207f20188a680195fe40214f3800)) (WD 70 (WD 94 (WD 50 (WS 12 2 0x86480a) (WD 50 (WS 26 26 0x3f8c19278808c213227004008002301c800107027881893c405e278816004404e06f01300d404a0c041189e20422b800d800803029dc0b121002a03f80a00200221c9008000801e09080684d5812545c030ead804) (WS 29 27 0x1e7a19200501781e7a08c0b8383d015f42700e881000046072000043803cf41780f3d0b0002204e006f026001a8128030108c079e842040ec1b003a20c11238054007f02801d1011003a2078224703401f881205c1c070118c030039201007c9004))) (WD 32 (WS 26 18 0xb361024200bc07f01d008c07200041c004404e06f01300d404a0c0411837003803a20d074402003a20504d9812054c030dd00063aa601066a000) (WS 26 18 0xb361024200bc07f01d008c07200041c004404e06f01300d404a0c041180a283803a20d074402003a20504d9812054c03029a0063aa601066a000))) (WD 32 (WD 94 (WD 82 (WD 74 (WS 17 11 0x42520178107a044e020d81064802a041404068101c0806) (WD 36 (WS 12 2 0x84882c) (WD 76 (WD 69 (WD 83 (WD 84 (WS 26 28 0x6cf42a09bc88a0be82504ec08c06901d911c07a13ac2715cc08003481b8001870034818027605c034815806604e0a6813013e04a12061181a4034241e0c82b98300c7e0b1b1802a2b980882b981e0d8c069388012223803ba26806) (WD 73 (WD 36 (WS 18 9 0x10480a24840a6802f0289c020e9002a080682010) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 19 10 0x824028920414d002f01c4e0083a0206c800a8200d01010) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 12 2 0x848892) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 12 2 0x848898) (WD 68 (WS 14 6 0x82208a8210089c2070816) (WS 29 28 0xfc404400c041201e691241c700a609ab04c007f02533720178034808c008c03b044862701d10100008c06e00008380023018003480b8008c0560022027006f013001a809406f383a008c01a026cc0c1bfb0054074402204d980f06fec0681c700201383004))))))))) (WS 27 27 0xc526248890c5408650a63a89114740426017d04a0a540a48a5017813b02300d203b00d206e00030e0034818013b02e00d205600cc09c0a6813009f025048184603b907406900d1ed60150ae6020052a0381ed606814a80b0432810))) (WS 13 5 0x10a642020c901c806)) (WD 68 (WS 24 27 0xb680882fb88a0fe0941a408c08c07616089c74408004606e0008700460600d205c04605602204e0de04c06a04a18084608c03402883210a82c90802a3a20221f181c12101a1f1816365812413806957804) (WD 84 (WS 18 13 0x28a82822200bc041e8083a060c82830400a8281e08068080e0a0204006) (WS 25 26 0x10871509c688a4d584c36a02903801780de8400a984601c41d801b0e403886e00043800e21801530b803885601102703781300d409418084600701b27a00a80fe0503a20201b500e04f40686d402d388004)))) (WS 14 5 0x2898410089c20e0808)))) (WS 31 26 0xae960525e2500bc0334e0800762023004ec03b004ec06e000120e0013b0180076202e004ec056004c809c03e7013003ba02501b0904602f8307407baa0e0007501a0325c0320ae96060e4ee00a80477014041640200ae9603c1c9dc06857cd80201a43000)) (WS 26 23 0x24200bc0a1e10034808c04601d81fc07402301b800107002301801a405c023015804404e06f01300d404a0c0411832a03804ba0d00510321d100800168141366048d090063aa60106b0000)) (WD 83 (WS 24 28 0x88b0a679e8401a408c08c07653709c74408004606e0008700460600d205c04605602204e0de04c06a04a18084600d0340e883006402e90802a07f0283a20220e881e11481a1f881244581041d00c1c90087c9004) (WD 77 (WD 36 (WS 12 2 0x84882c) (WD 36 (WS 28 28 0x25b984835cc09a228084007b708c97300800019072018b06e0003070018b06c00c5868018b06003db85c018b05600cc04e053404c027c04a0903046001c034259c03212e6030363002a02fa0284b9802212e601e06c601a0519812356f8040df3800) (WD 63 (WD 36 (WS 12 2 0x84880c) (WD 79 (WS 28 23 0x151309eb4f007e1f8809a29520a6058c8404d98080008c0720001070004404e01bc04c00d404a03010460b87836135603209b3030121002a0b8782826cc02209b301e18e001a14a900e13830040e00800) (WD 82 (WD 80 (WD 36 (WS 28 28 0xc7e04800fe09ebf8c07e0fc409a13050a609c684001a408c008c0760d7489c26cc080004606e0000870004606000d205c0046056002204e00de04c006a04a01808460bf203609ab03204d9830090802a136602204d981e191281a098280e09c1804) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 24 22 0x4e20480fe09e18b0a62a084074408004607200087002204e0de04c06a04a18084601c0320e883003882c90802a3a20220e881e12101a1f88120c580e1ad0087c9004) (WD 36 (WS 12 2 0x848806) (WD 36 (WD 66 (WS 18 12 0x3021100482028200a460230c05c420b0801c120688016100484002) (WD 96 (WS 27 24 0x2228180222821007f04f5c2a07e1f881343ab8299366040004607200010e0222817801102700de04c00d40940602118356c1904d983012100544d9808826cc0f097281a0eae01c0bf60204e0c02043a000) (WS 24 27 0x1a40c032884841a0a40fe09e1d60a608c07604606e0008700460600d205c04605602204e0de04c06a04a18084608c03411383210a82c90802a3a202010681c12101a1068162f00120eb00e6d18043e6800))) (WS 26 22 0x1e0a1204f609e2c4429881b840261020015e072000a1c00aa04e115813021204a08e40c8130830046a0b2d2802a1308088d6802004c20785a501a2e1e04858880e95000111b6000)))))) (WS 25 22 0x8d7140c5807e0cac2001002001180e400107002202706f01301a809430104607f01b00200c24200540fe0280100111c9008001003c3cd01a26ac09054c031d5b00884c800)) (WS 24 20 0x9ce0a40fe09e4f104004607200087002204e0de04c06a04a18084627383003882c90802a3a202027381e12101a1330120a980c4df00888e80474e800)))) (WS 27 28 0xc8f00fc3af210057804601b00800fe00e808c01b8002038023006c02300d008c01802bc02e0230056022009c1bc01301a80250c040460cfb06800b00c801b018484002a01b004470e008001b00f0387018043b0284d2c049d6080218e1800)))) (WS 26 25 0x15cc09a456c298627840250823031607600641c818b06e000c1c018b060128417018b056033013853404c09f012890304600700d0955832d8c00a82fa0281b18068e8c81222b6038985806aff2011766800))))))))))))) (WD 83 (WS 28 23 0x223d0a69da007801fc074008c0720001070004404e01bc04c00d404a0301046276803c0c3f83418f002c121002a074402009da01c024201a09da0160c3f81409c6812111e81039d980c13c400609bc804) (WS 25 23 0x1d4c29b1400f018b07404603900041c008809c1bc04c06a0250c04118c5007803883690801500e20a0e8804018a01c12100d0628058b3d0243a980e1e8c060c90019bc9008850000)))))))) (WD 58 (WS 13 3 0x41d1050814) (WD 36 (WS 12 2 0x84882c) (WD 64 (WS 24 22 0xdc40800fe07404606e00087002204e0de04c06a04a1808461510342da82c90802a6e20263a20201b881c12101a1b881610b0143490120ef80c379006678804334800) (WD 67 (WS 24 22 0x6928867440800fe07404606e00087002204e0de04c06a04a1808463f20340e883081c82c90802a3a20220e881e12101a3ac0141f88120ef80c1c90087c900479e800) (WD 68 (WS 24 22 0xeb008829b8867440800fe07404606e00087002204e0de04c06a04a1808460460340c482c90802a3a20222c381c12101a2c38163ce8120ef80c58f0065f3004229800) (WD 61 (WS 25 23 0x67341ea6cc1100fe07402303700021c004409c0de04c035025060211938d07013c83426cc180ac60b12100543a20261d101113660782420340f68146734083758033ade00c9c1804) (WD 94 (WD 74 (WS 29 22 0x21441290db80bc106d03d04d98220008c0dc000087000110270037813000d40940180846044501b03df60c809b30608fe402a046801400e8808009b303c11fc81a08368070174a018138300809c6800) (WD 82 (WD 41 (WS 12 2 0x852800) (WD 78 (WD 36 (WS 25 22 0x5fb0908d009c07f04a3ce81ea6cc11004606e00043800881381bc09806a04a0c042301180d13560644d983006241624200a87440404d981e09080d1e740393830089c6800) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 27 22 0x17ec2405d289c01fc1294da02f0a9a83d1366088008c0dc00021c001102700de04c00d4094060211815bc1b09ab03209b3060caf00a81d101004d981e0caf0342a6a0384e0c0209c6800) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 25 22 0x19880908d009c07f04a3ce81ea6cc11004606e00043800881381bc09806a04a0c042301180d0d5b0644d983006241624200a87440404d981e09080d1e740385fb0109c1804) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 26 22 0x1d80120af289c07f02503be07a9b3022008c06e00041c004404e06f01300d404a0c041186ad83802300d09b303006240b121002a1d100809b301e09080681df00e4e0c010cdf800) (WS 26 22 0xc04120ea289c07f025127e07a9b3022008c06e00041c004404e06f01300d404a0bf60e008c0341d800c89b303006240b121002a1d100809b301e090806893f00e4e0c01108f800)))))))) (WD 41 (WD 84 (WS 28 22 0x55a88a803f809445fd07a6c0a088011806e0002070008804e037804c01a804a060204600c483a011803420c98321b02830242002a0e880201b0281e048401a270601222fe80e2ac8808c0fe006) (WS 25 22 0xcd315118a0523200526fe02f00b20f404606e00043800881381bc09806a04a0c042301860e807206d70402a03f8140e880803200382e081a0c800b00b20393560109c1804)) (WD 84 (WS 18 12 0xc2a200bc30220083a020e010320c0c1002a0c078201a0c0206006) (WD 69 (WD 73 (WD 41 (WS 12 2 0x852806) (WD 83 (WD 36 (WS 18 9 0x10481029828920a27200bc020e9002a080682010) (WD 36 (WS 12 2 0x84880c) (WD 36 (WS 19 10 0x824020a6051240e272005e0083a0206c800a8200d01010) (WD 36 (WS 12 2 0x848800) (WD 36 (WS 12 2 0x848892) (WD 36 (WS 12 2 0x848806) (WD 36 (WS 14 7 0x204882988922270838404100c) (WD 41 (WS 14 7 0x205282988922270838404100c) (WD 41 (WS 18 12 0x414820a60a248189c802f04088020e81030400a8101e080681010) (WD 41 (WS 14 8 0x21490a622720a42070816204080c) (WD 41 (WS 18 9 0x10520829828920a27200bc020e9002a080681010) (WD 41 (WS 13 4 0x429429902080c) (WD 41 (WS 18 9 0x10521029828920a27200bc020e9002a080682010) (WD 41 (WS 12 2 0x85280c) (WD 41 (WS 12 2 0x85289c) (WD 41 (WS 18 9 0x2852102982892802f0083a400a8201a08040100c) (WD 41 (WS 12 2 0x85282c) (WD 41 (WS 16 4 0x85280bc402a081a) (WD 41 (WS 19 10 0x829020a6051240e272005e0083a0206c800a8200d01010) (WD 41 (WS 15 8 0x20a58299449189c107440d1808200c) (WD 76 (WS 29 22 0x26ac13001bc052018082405be02981bad1240fc389c00fe04a64b402f04d98110008c06e00008380011013801a809406ad83a004601a026cc0c1b6f0054074402004d980f06dbc06816f80201383004) (WS 14 7 0x209882988922270838404100c)))))))))))))))))))))) (WD 32 (WS 12 2 0x84082c) (WD 32 (WS 16 4 0x84080bc402a081a) (WD 32 (WS 13 5 0x84085320c901c806) (WD 79 (WS 29 22 0x2b3e13c05d28401535053584802f04d98110008c06e000083800110138037809800d404a018082302d060d826ac06409b3030615001502f360a00e8804009b301e0c2a00d054d403827060080dba800) (WS 26 22 0x13d82788a78402e7429829208805781b800287002a813845604c084812878284605780d012103202920c03d682cb4a00a922a02002920785a501a2f360485ce80e93e801109e000))))))) (WS 27 22 0x33ff0493eb088a201c1507f902901c804a0d3407a04600dc00101c008802706f004c06a0094301011803881d03fa838908005408c00a0e8801007f901c12100341fe40587adc09069a00e)) (WS 25 22 0x23141146698a83200526fe02f00b20f404606e00043800881381bc09806a04a0c042301860e807206d70402a03f8140e880803200382e081a0c800b00b2039356011b4b804)))))) (WS 29 21 0x3a320a48dc405e003481b800030e0006604e014d026004f8128090308c044303a01d201c002ac0d80b6f0640e8c830546e015005f40a015cc0400e8c81e0a8dc0d022e60203a890080d1a000))) (WD 93 (WS 28 21 0x1b580ba90800bc07f0074023006e0004070011004e06f004c035004a0c04046089f83803a20340dac0261d10020036b01c036b0160172014151b812077c00c299400638f08041b5d800) (WS 27 22 0xd6c05d07f007404600dc00101c008802706f004c06a009430101180c481d09a983804600680d6c0c24200150d6c0221f480400d6c07848400d11b881208d401880c0019e29c02196c800))))))))))
  h (by decide +kernel)
theorem kLx
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8->8<=r->w<=r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0<=cr)
 (cre:0<g->e=1->0<a->i=0->v=0->1<=cr)
 (markn:0<=mark)
 (puren:0<=pure)
 (outn:0<=out)
 (ma1:b=1->k=6->r=7->w=13->g=8->a=4->1<=mark)
 (pu1:i=0->v=0->k=7->r=7->e=1->w=12->g=8->a=3->1<=pure)
 (ou1:k=7->r=6->e=0->g=8->a=1->1<=out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i<=fer)
 (ferPar:fer%2=e)
 (ferHi:fer<=r)
 (syLo:0<=sy)
 (syHi:sy<=1)
 (sy0:fer<r->0<g->e=0->r<2*g->sy=0)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)<=ch)
 (contact2:M-(M-w)%2<=ch) :
 0<=2483*k+1275*r-339*e-1889*w-465*g+10000*i-4995*b-4950*v+254*a-254*(a%2)+465*(4*D)+578*(g-g%16)+769*cr+212*mark+444*pure+68*out+140*ch:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=i+k:=by clear * - ki;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f13:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f14:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f19:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f20:0<=g:=by clear * - g0;omega
  have f21:0<=(-g):=by clear * - g0;omega
  have f22:0<=i+r+(-w):=by clear * - wi;omega
  have f23:0<=M+i:=by clear * - mr;omega
  have f24:0<=cr:=by clear * - crn;omega
  have f25:0<=mark:=by clear * - markn;omega
  have f26:0<=pure:=by clear * - puren;omega
  have f27:0<=out:=by clear * - outn;omega
  have f28:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f29:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f30:0<=(-1)+(-508)*(a/2)+(-1860)*D+(-9248)*(g/16)+(4995)*b+(-140)*ch+(-769)*cr+(339)*e+(465)*g+(-10000)*i+(-2483)*k+(-212)*mark+(-68)*out+(-444)*pure+(-1275)*r+(4950)*v+(1889)*w:=by clear * - bad g0;omega
  have f31:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f32:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f33:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f34:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f35:(0<=(-((M-w)/2))\/0<=(-1)+((M-w)/2)):=by clear * -;omega
  have f36:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f37:(0<=(-1)+(-((M-w)/2))+(-i)+(-r)\/0<=((M-w)/2)+i+r):=by clear * -;omega
  have f38:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have f39:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f40:(0<=(-1)+(-((M-w)/2))+b+(-3)*i+(-k)+(2)*v\/0<=((M-w)/2)+(-b)+(3)*i+k+(-2)*v):=by clear * -;omega
  have f41:(0<=(u/2)+(-(z/8))\/0<=(-1)+(-(u/2))+(z/8)):=by clear * -;omega
  exact oz (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (a/2)) (.branch 2 (.leaf D) (.leaf (g/8)))) (.branch 4 (.leaf M) (.branch 5 (.leaf ((M-w)/2)) (.leaf (g/16))))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf (u/2)) (.leaf (z/8)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf ch))))) (.branch 18 (.branch 15 (.branch 13 (.leaf cr) (.branch 14 (.leaf e) (.leaf g))) (.branch 16 (.leaf i) (.branch 17 (.leaf k) (.leaf mark)))) (.branch 21 (.branch 19 (.leaf out) (.branch 20 (.leaf pure) (.leaf r))) (.branch 23 (.branch 22 (.leaf u) (.leaf v)) (.branch 24 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,⟨f16,f17⟩⟩,⟨f18,⟨f19,f20⟩⟩⟩⟩⟩,⟨⟨⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩,⟨⟨f26,f27⟩,⟨f28,⟨f29,f30⟩⟩⟩⟩,⟨⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩,⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f17:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f18:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f19:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f20:0<=(-8)+g:=by clear * - ge gd;omega
  have f21:0<=(-z):=by clear * - zz;omega
  have f22:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f23:0<=(-g)+r:=by clear * - far;omega
  have f24:0<=i+(2)*r+(-w):=by clear * - far;omega
  have f25:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f26:0<=M+i:=by clear * - mr;omega
  have f27:0<=cr:=by clear * - crn;omega
  have f28:0<=mark:=by clear * - markn;omega
  have f29:0<=pure:=by clear * - puren;omega
  have f30:0<=out:=by clear * - outn;omega
  have f31:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f32:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f33:0<=fer+i:=by clear * - ferLo;omega
  have f34:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f35:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f36:0<=sy:=by clear * - syLo;omega
  have f37:0<=1+(-sy):=by clear * - syHi;omega
  have f38:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear * - sy0;first|omega|(by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f39:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f40:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f41:0<=((r-fer)/2)+(-2)*(((r-fer)/2)/2):=by clear * -;omega
  have f42:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f43:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f44:(0<=(-2)*(((r-fer)/2)/2)+(-M)+a+ch+(-fer)+g+(-w)\/0<=a+ch+e+(-2)*r):=by clear * - contact1;omega
  have f45:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f46:0<=(-1)+(-508)*(a/2)+(-1860)*D+(-9248)*(g/16)+(4995)*b+(-140)*ch+(-769)*cr+(339)*e+(465)*g+(-10000)*i+(-2483)*k+(-212)*mark+(-68)*out+(-444)*pure+(-1275)*r+(4950)*v+(1889)*w:=by clear * - bad ge;omega
  have f47:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f48:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f49:(0<=1+(-(((r-fer)/2)/2))\/0<=(-2)+(((r-fer)/2)/2)):=by clear * -;omega
  have f50:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f51:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f52:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have f53:(0<=(-2)+(-i)+(-k)+(3)*u\/0<=1+i+k+(-3)*u):=by clear * -;omega
  have f54:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f55:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f56:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f57:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f58:(0<=9+(-r)\/0<=(-10)+r):=by clear * -;omega
  have f59:(0<=12+(-w)\/0<=(-13)+w):=by clear * -;omega
  have f60:(0<=(-(fer/2))\/0<=(-1)+(fer/2)):=by clear * -;omega
  have f61:(0<=8+(-w)\/0<=(-9)+w):=by clear * -;omega
  have f62:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f63:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f64:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have f65:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  have f66:(0<=4+(-((r-fer)/2))\/0<=(-5)+((r-fer)/2)):=by clear * -;omega
  have f67:(0<=8+(-k)\/0<=(-9)+k):=by clear * -;omega
  exact oA (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (a/2)) (.branch 2 (.leaf ((r-fer)/2)) (.leaf (((r-fer)/2)/2)))) (.branch 5 (.branch 4 (.leaf D) (.leaf (fer/2))) (.branch 6 (.leaf (g/8)) (.leaf M)))) (.branch 10 (.branch 8 (.leaf ((M-w)/2)) (.branch 9 (.leaf (g/16)) (.leaf ((r-e)/2)))) (.branch 12 (.branch 11 (.leaf (u/4)) (.leaf a)) (.branch 13 (.leaf b) (.leaf ch))))) (.branch 21 (.branch 17 (.branch 15 (.leaf cr) (.branch 16 (.leaf e) (.leaf fer))) (.branch 19 (.branch 18 (.leaf g) (.leaf i)) (.branch 20 (.leaf k) (.leaf mark)))) (.branch 25 (.branch 23 (.branch 22 (.leaf out) (.leaf pure)) (.branch 24 (.leaf r) (.leaf sy))) (.branch 27 (.branch 26 (.leaf u) (.leaf v)) (.branch 28 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨f27,f28⟩⟩,⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f34,f35⟩,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩,⟨⟨⟨f42,f43⟩,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,⟨f49,f50⟩⟩⟩⟩⟩,⟨⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩,⟨⟨⟨f59,f60⟩,⟨f61,f62⟩⟩,⟨⟨f63,f64⟩,⟨f65,⟨f66,f67⟩⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=r:=by clear * - rn;omega
  have f5:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f6:0<=a:=by clear * - an;omega
  have f7:0<=z:=by clear * - zn;omega
  have f8:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f9:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f10:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f11:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f12:0<=1+(2)*(n/2)+(-n):=by clear * -;omega
  have f13:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f14:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f15:0<=(-u):=by clear * - near;omega
  have f16:(0<=(-a)+(-2)*g+(4)*n+r+w\/0<=(-2)*g+i+(8)*n+r):=by clear * - near;omega
  have f17:0<=D+(-2)*(n/2):=by clear * - near;omega
  have f18:0<=M+i:=by clear * - mr;omega
  have f19:0<=cr:=by clear * - crn;omega
  have f20:0<=mark:=by clear * - markn;omega
  have f21:0<=pure:=by clear * - puren;omega
  have f22:0<=out:=by clear * - outn;omega
  have f23:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f24:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f25:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f26:0<=(-fer)+r:=by clear * - ferHi;omega
  have f27:0<=1+(-sy):=by clear * - syHi;omega
  have f28:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f29:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f30:0<=(-1)+(-508)*(a/2)+(-1860)*D+(-9248)*(g/16)+(4995)*b+(-140)*ch+(-769)*cr+(339)*e+(465)*g+(-10000)*i+(-2483)*k+(-212)*mark+(-68)*out+(-444)*pure+(-1275)*r+(4950)*v+(1889)*w:=by clear * - bad ge;omega
  have f31:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f32:(0<=(-(n/2))\/0<=(-1)+(n/2)):=by clear * -;omega
  have f33:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f34:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  have f35:(0<=(-1)+(-((M-w)/2))\/0<=((M-w)/2)):=by clear * -;omega
  exact oB (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (a/2)) (.branch 2 (.leaf D) (.leaf (fer/2)))) (.branch 4 (.leaf (g/8)) (.branch 5 (.leaf M) (.leaf ((M-w)/2))))) (.branch 9 (.branch 7 (.leaf (n/2)) (.branch 8 (.leaf (g/16)) (.leaf a))) (.branch 11 (.branch 10 (.leaf b) (.leaf ch)) (.branch 12 (.leaf cr) (.leaf e))))) (.branch 20 (.branch 16 (.branch 14 (.leaf fer) (.branch 15 (.leaf g) (.leaf i))) (.branch 18 (.branch 17 (.leaf k) (.leaf mark)) (.branch 19 (.leaf n) (.leaf out)))) (.branch 23 (.branch 21 (.leaf pure) (.branch 22 (.leaf r) (.leaf sy))) (.branch 25 (.branch 24 (.leaf u) (.leaf v)) (.branch 26 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f13:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f16:0<=1+D:=by clear * - lo;omega
  have f17:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f18:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f19:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f20:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f21:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f22:0<=(-8)+g:=by clear * - ge gd;omega
  have f23:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f24:0<=(-z):=by clear * - zz;omega
  have f25:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f26:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f27:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f28:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f29:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f30:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f31:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f32:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f33:0<=M+i:=by clear * - mr;omega
  have f34:(0<=(-g)\/(0<=2+(-r)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-2)+a\/((0<=(-1)+i\/0<=(-1)+(-i))\/0<=(-2)+M)))))):=by clear * - mo;first|omega|(by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f35:0<=cr:=by clear * - crn;omega
  have f36:(0<=(-g)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/0<=(-1)+cr)))))))):=by clear * - cre;first|omega|(by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f37:0<=mark:=by clear * - markn;omega
  have f38:0<=pure:=by clear * - puren;omega
  have f39:0<=out:=by clear * - outn;omega
  have f40:(0<=(-b)\/(0<=(-2)+b\/(0<=5+(-k)\/(0<=(-7)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=12+(-w)\/(0<=(-14)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=3+(-a)\/(0<=(-5)+a\/0<=(-1)+mark)))))))))))):=by clear * - ma1;first|omega|(by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f41:(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/(0<=6+(-k)\/(0<=(-8)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=(-e)\/(0<=(-2)+e\/(0<=11+(-w)\/(0<=(-13)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=2+(-a)\/(0<=(-4)+a\/0<=(-1)+pure)))))))))))))))):=by clear * - pu1;first|omega|(by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42:(0<=6+(-k)\/(0<=(-8)+k\/(0<=5+(-r)\/(0<=(-7)+r\/(0<=(-1)+(-e)\/(0<=(-1)+e\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-a)\/(0<=(-2)+a\/0<=(-1)+out)))))))))):=by clear * - ou1;first|omega|(by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f44:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f45:0<=fer+i:=by clear * - ferLo;omega
  have f46:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f47:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f48:0<=sy:=by clear * - syLo;omega
  have f49:0<=1+(-sy):=by clear * - syHi;omega
  have f50:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear * - sy0;first|omega|(by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f51:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f52:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f53:0<=((r-fer)/2)+(-2)*(((r-fer)/2)/2):=by clear * -;omega
  have f54:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f55:(0<=(-2)*(((r-fer)/2)/2)+(-M)+a+ch+(-fer)+g+(-w)\/0<=a+ch+e+(-2)*r):=by clear * - contact1;omega
  have f56:0<=(-1)+(-508)*(a/2)+(-1860)*D+(-9248)*(g/16)+(4995)*b+(-140)*ch+(-769)*cr+(339)*e+(465)*g+(-10000)*i+(-2483)*k+(-212)*mark+(-68)*out+(-444)*pure+(-1275)*r+(4950)*v+(1889)*w:=by clear * - bad ge;omega
  have f57:(0<=5+(-ch)\/0<=(-6)+ch):=by clear * -;omega
  have f58:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f59:(0<=(-(((r-fer)/2)/2))\/0<=(-1)+(((r-fer)/2)/2)):=by clear * -;omega
  have f60:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f61:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f62:(0<=(-1)+(-fer)\/0<=fer):=by clear * -;omega
  have f63:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f64:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f65:(0<=1+(-(((r-fer)/2)/2))\/0<=(-2)+(((r-fer)/2)/2)):=by clear * -;omega
  have f66:(0<=(-3)*(g/8)+e+(-fer)+(-g)+(-i)+w\/0<=(-1)+(3)*(g/8)+(-e)+fer+g+i+(-w)):=by clear * -;omega
  have f67:(0<=9+(-w)\/0<=(-10)+w):=by clear * -;omega
  have f68:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f69:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f70:(0<=(-(fer/2))\/0<=(-1)+(fer/2)):=by clear * -;omega
  have f71:(0<=2+(-((r-fer)/2))\/0<=(-3)+((r-fer)/2)):=by clear * -;omega
  have f72:(0<=1+(-(a/2))\/0<=(-2)+(a/2)):=by clear * -;omega
  have f73:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f74:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  have f75:(0<=(-fer)\/0<=(-1)+fer):=by clear * -;omega
  have f76:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f77:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f78:(0<=11+(-w)\/0<=(-12)+w):=by clear * -;omega
  have f79:(0<=2+(-(a/2))\/0<=(-3)+(a/2)):=by clear * -;omega
  have f80:(0<=9+(-r)\/0<=(-10)+r):=by clear * -;omega
  have f81:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have f82:(0<=3+(-u)\/0<=(-4)+u):=by clear * -;omega
  have f83:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f84:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f85:(0<=1+(-(g/16))\/0<=(-2)+(g/16)):=by clear * -;omega
  have f86:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  have f87:(0<=2+(-(u/2))\/0<=(-3)+(u/2)):=by clear * -;omega
  have f88:(0<=2+(-(g/8))\/0<=(-3)+(g/8)):=by clear * -;omega
  have f89:(0<=15+(-k)\/0<=(-16)+k):=by clear * -;omega
  have f90:(0<=3+(-(((r-fer)/2)/2))\/0<=(-4)+(((r-fer)/2)/2)):=by clear * -;omega
  have f91:(0<=20+(-w)\/0<=(-21)+w):=by clear * -;omega
  have f92:(0<=21+(-w)\/0<=(-22)+w):=by clear * -;omega
  have f93:(0<=3+(-(u/2))\/0<=(-4)+(u/2)):=by clear * -;omega
  have f94:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f95:(0<=7+(-((r-e)/2))\/0<=(-8)+((r-e)/2)):=by clear * -;omega
  have f96:(0<=1+(-(fer/2))\/0<=(-2)+(fer/2)):=by clear * -;omega
  exact oC (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (a/2)) (.branch 2 (.leaf ((r-fer)/2)) (.leaf (((r-fer)/2)/2)))) (.branch 5 (.branch 4 (.leaf D) (.leaf (fer/2))) (.branch 6 (.leaf (g/8)) (.leaf M)))) (.branch 10 (.branch 8 (.leaf (g/16)) (.branch 9 (.leaf ((r-e)/2)) (.leaf ((e-u)/4)))) (.branch 12 (.branch 11 (.leaf (u/2)) (.leaf a)) (.branch 13 (.leaf b) (.leaf ch))))) (.branch 21 (.branch 17 (.branch 15 (.leaf cr) (.branch 16 (.leaf e) (.leaf fer))) (.branch 19 (.branch 18 (.leaf g) (.leaf i)) (.branch 20 (.leaf k) (.leaf mark)))) (.branch 25 (.branch 23 (.branch 22 (.leaf out) (.leaf pure)) (.branch 24 (.leaf r) (.leaf sy))) (.branch 27 (.branch 26 (.leaf u) (.leaf v)) (.branch 28 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24,⟨f25,f26⟩⟩,⟨f27,⟨f28,f29⟩⟩⟩,⟨⟨f30,⟨f31,f32⟩⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩,⟨⟨f42,⟨f43,f44⟩⟩,⟨f45,⟨f46,f47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f48,⟨f49,f50⟩⟩,⟨f51,⟨f52,f53⟩⟩⟩,⟨⟨f54,⟨f55,f56⟩⟩,⟨f57,⟨f58,f59⟩⟩⟩⟩,⟨⟨⟨f60,⟨f61,f62⟩⟩,⟨f63,⟨f64,f65⟩⟩⟩,⟨⟨f66,⟨f67,f68⟩⟩,⟨f69,⟨f70,f71⟩⟩⟩⟩⟩,⟨⟨⟨⟨f72,⟨f73,f74⟩⟩,⟨f75,⟨f76,f77⟩⟩⟩,⟨⟨f78,⟨f79,f80⟩⟩,⟨f81,⟨f82,f83⟩⟩⟩⟩,⟨⟨⟨f84,⟨f85,f86⟩⟩,⟨f87,⟨f88,f89⟩⟩⟩,⟨⟨f90,⟨f91,f92⟩⟩,⟨⟨f93,f94⟩,⟨f95,f96⟩⟩⟩⟩⟩⟩⟩
private def kw:Lean.RArray Formula:=(a8 10 (a8 5 (a8 2 (a8 1 cv (ab (a9 (a7 aR aJ)))) (a8 3 e5 (a8 4 (ab fN) (ab (a9 (a7 (a7 eJ aT) aC)))))) (a8 7 (a8 6 (ab (a9 (a7 (a7 e8 aZ) aX))) (ab (a9 (a7 (a7 (a7 (a7 aR (ai (3) 9)) gT) jT) aA)))) (a8 8 (ab hR) (a8 9 (ab (a9 (a7 ee aH))) (ab (a9 (a7 cB bf))))))) (a8 15 (a8 12 (a8 11 fb c9) (a8 13 (ab (a9 (a7 (a7 aJ aC) aA))) (a8 14 cZ dM))) (a8 17 (a8 16 cF (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hY (ai (-32) 2)) (ai (10) 5)) (ai (-7) 6)) dF) (ai (-20) 9)) (ai (-6) 10)) aL) (ai (-17) 12)) eK) (ai (11) 14)) (ai (5) 15))))) (a8 18 bB (a8 19 (ab (aj (a9 fM) (a9 bH))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bQ hN) bu) eB) bA) jV) aS) (ai (4) 12)) eL) aA)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 lU jg) bE) dj) bx) (ai (-4) 9)) bo) (ai (-4) 12)) cw) aG)))))))))
private theorem oD (c:Int.Internal.Linear.Context) (h:present c kw):False:=
 sumFalse c kw
  (WD 17 (WS 13 3 0x408902480e) (WD 18 (WS 16 4 0x8024081640140810) (WD 19 (WS 14 9 0x2026208081e207181a20310082010802) (WS 16 11 0x102680241022401c101a0818080c080a080618020800))))
  h (by decide +kernel)
private def kx:Lean.RArray Formula:=(a8 13 (a8 6 (a8 3 (a8 1 cv (a8 2 (ab (a9 (a7 aR aJ))) e5)) (a8 4 (ab fN) (a8 5 (ab (a9 (a7 (a7 eJ aT) aC))) (ab (a9 (a7 (a7 e8 aZ) aX)))))) (a8 9 (a8 7 (ab (a9 (a7 (a7 (a7 (a7 aR (ai (3) 9)) gT) jT) aA))) (a8 8 (ab hR) (ab (a9 (a7 ee aH))))) (a8 11 (a8 10 (ab (a9 (a7 cB bf))) fb) (a8 12 (ab (a9 (a7 be b7))) (ab eW))))) (a8 19 (a8 16 (a8 14 (ab (a9 (a7 aZ aw))) (a8 15 (ab (a9 (a7 aH aC))) (ab (aj (a9 (a7 (a7 aJ aC) aA)) (a9 (a7 (a7 (a7 a_ jc) aX) aA)))))) (a8 17 cZ (a8 18 dM cF))) (a8 22 (a8 20 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hY (ai (-32) 2)) (ai (10) 5)) (ai (-7) 6)) aZ) (ai (-20) 9)) (ai (-6) 10)) aL) (ai (-17) 12)) eK) (ai (11) 14)) (ai (5) 15)))) (a8 21 bB (ab (aj (a9 jm) (a9 jp))))) (a8 24 (a8 23 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 hU bj) (ai (-3) 9)) bo) cw) aG)) (a9 (a7 (a7 (a7 (a7 (a7 bu aR) (ai (3) 9)) aS) eL) aA)))) (ab (aj (a9 fv) (a9 iU)))) (a8 25 (ab (aj fs (a9 iS))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bQ hN) bu) eB) bA) jV) aS) (ai (4) 12)) eL) aA)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 lU jg) bE) dj) bx) (ai (-4) 9)) bo) (ai (-4) 12)) cw) aG)))))))))
private theorem oE (c:Int.Internal.Linear.Context) (h:present c kx):False:=
 sumFalse c kx
  (WD 20 (WS 13 3 0x40a102480e) (WD 21 (WS 13 5 0x102a40e2059014806) (WD 15 (WD 22 (WS 13 7 0x40b103c80c4052019004800) (WS 16 14 0x102c081e2028082608248822382080188014100c0808080430020800)) (WD 23 (WD 24 (WD 25 (WS 14 10 0x80c88262090822608081a20310084010802) (WS 15 13 0x10321060207a01110202039006200a081210182028c011000)) (WS 16 16 0x1830802e101e402a0826082488223820801410122010180c2008080438022000)) (WS 16 14 0x802e101e0826082488223820201c80141012180c0806080438022000)))))
  h (by decide +kernel)
private def ky:Lean.RArray Formula:=(a8 13 (a8 6 (a8 3 (a8 1 cF (a8 2 (ab (a9 (a7 bx al))) di)) (a8 4 eV (a8 5 bL (ab (a9 (a7 (a7 (a7 (a7 bx lk) eC) (ai (-4) 18)) b9)))))) (a8 9 (a8 7 hV (a8 8 fD (ab (a9 (a7 hN bo))))) (a8 11 (a8 10 (ab (a9 (a7 (a7 (a7 (a7 aQ aG) (ai (4) 17)) b9) bF))) (ab (a9 (a7 cB aR)))) (a8 12 (ab (a9 (a7 lr dp))) (ab (a9 (a7 be aS))))))) (a8 19 (a8 16 (a8 14 (ab cq) (a8 15 (ab (a9 (a7 bu al))) cW)) (a8 17 e5 (a8 18 dZ (ab (a9 (a7 (a7 (a7 bE aR) fk) aq)))))) (a8 22 (a8 20 (ab (a9 (a7 (a7 e9 aH) aJ))) (a8 21 (ab (a9 (a7 (a7 dH b7) aM))) (ab (a9 (a7 aM aG))))) (a8 24 (a8 23 (ab (a9 (a7 aP ap))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hY (ai (-32) 4)) (ai (10) 6)) (ai (-7) 7)) b7) (ai (-20) 11)) (ai (-6) 12)) aX) (ai (-17) 14)) eD) (ai (11) 18)) (ai (5) 19))))) (a8 25 bB eA)))))
private theorem oG (c:Int.Internal.Linear.Context) (h:present c ky):False:=
 sumFalse c ky
  (WD 24 (WS 13 3 0x40c102880c) (WD 25 (WS 17 22 0x2006460300c17100b1005040240c1166081503c401c400d0c063002c20121808080388018580a080426018b0089802) (WS 17 19 0x80c8c060182e08150409830459820540f200686031801610090c040401c580a04031601130044000)))
  h (by decide +kernel)
private def kz:Lean.RArray Formula:=(a8 28 (a8 14 (a8 7 (a8 3 (a8 1 dZ (a8 2 c9 (ab (a9 (a7 aH aC))))) (a8 5 (a8 4 ei (ab (a9 (a7 eR b9)))) (a8 6 hZ (ab (a9 (a7 (a7 eB bo) aK)))))) (a8 10 (a8 8 (ab (a9 (a7 (a7 dj aS) aY))) (a8 9 (ab (a9 (a7 (a7 (a7 (a7 aH jR) cw) o1) bF))) cW)) (a8 12 (a8 11 (ab (a9 bJ)) (ab (a9 (a7 (ai (-8) 3) aB)))) (a8 13 (ab (a9 (a7 (ai (8) 3) aQ))) (ab (a9 (a7 (a7 (a7 (a7 aw aK) (ai (4) 18)) bF) cN))))))) (a8 21 (a8 17 (a8 15 (ab (a9 (a7 (a7 (a7 (a7 av aY) (ai (-4) 18)) ci) bJ))) (a8 16 (ab (a9 (a7 eH aN))) (ab (a9 (a7 iL aI))))) (a8 19 (a8 18 (ab (a9 (a7 cB aT))) (ab (a9 (a7 fu dp)))) (a8 20 (ab (a9 (a7 be aB))) (ab (a9 cN))))) (a8 24 (a8 22 (ab (a9 (a7 aS b9))) (a8 23 (ab (a9 (a7 (a7 (a7 aT il) aK) ci))) (ab (a9 (a7 (a7 (a7 aZ eC) aY) bF))))) (a8 26 (a8 25 (ab (a9 (a7 (a7 (a7 aC gh) o1) bF))) (ab (a9 (a7 (a7 (a7 (a7 (a7 aF eM) (ai (4) 12)) (ai (5) 13)) (ai (4) 17)) (ai (-5) 20))))) (a8 27 (ab (aj lq (a9 (a7 aS aX)))) cv))))) (a8 42 (a8 35 (a8 31 (a8 29 (ab (aj lq (aj yw (aj (a9 (a7 aD aS)) (aj fs (aj (a9 lY) (aj sF (aj (a9 (a7 ak b9)) (aj (a9 lW) yM))))))))) (a8 30 eU bL)) (a8 33 (a8 32 (ab (aj (a9 (a7 cj aw)) (aj (a9 (a7 be av)) (aj (a9 (a7 bI aY)) (aj (a9 (a7 cT aK)) (aj (a9 (a7 ak bo)) (aj sC (aj (a9 (a7 bl aQ)) (aj (a9 (a7 bP aB)) (aj fs (aj (a9 iT) i0))))))))))) (ab (a9 (a7 (a7 cx bo) al)))) (a8 34 (ab (a9 (a7 (a7 dk aS) aL))) (ab (a9 (a7 (a7 e9 aL) aK)))))) (a8 38 (a8 36 (ab (a9 (a7 (a7 jo al) aY))) (a8 37 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 hY (ai (-32) 4)) (ai (10) 8)) (ai (-7) 9)) aS) (ai (-20) 13)) (ai (-6) 14)) aA) (ai (-17) 16)) eQ) (ai (11) 19)) (ai (5) 20)))) bB)) (a8 40 (a8 39 (ab (aj (a9 (a7 (a7 iK bM) aX)) (a9 (a7 (a7 iQ bH) aC)))) dP) (a8 41 (ab (aj gp (a9 jr))) (ab (aj (a9 (a7 bI aY)) (a9 (a7 bC aK)))))))) (a8 49 (a8 45 (a8 43 (ab (aj (a9 (a7 aF aR)) (a9 (a7 aU bj)))) (a8 44 (ab (aj (a9 (a7 bI aw)) (a9 (a7 bC av)))) (ab (aj (a9 (a7 aF aI)) (a9 (a7 aU aN)))))) (a8 47 (a8 46 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bV bQ) (ai (-4) 3)) (ai (8) 4)) aT) aH) aJ) bo) aQ) cH) (ai (4) 16)) aK) bt)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bK gS) (ai (4) 3)) (ai (-8) 4)) aZ) b7) aM) aS) aB) eK) gV) aY) b9)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 cj eJ) o0) aR) aT) bo) aQ) bZ) aK)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 cT e8) fi) bj) aZ) aS) aB) cy) aY))))) (a8 48 (ab (aj (a9 (a7 ba aR)) (a9 (a7 bm bj)))) (ab (aj (a9 (a7 aP aI)) (a9 (a7 aD aN))))))) (a8 52 (a8 50 (ab (aj (a9 (a7 cQ bF)) (a9 (a7 dL ci)))) (a8 51 (ab (aj (a9 (a7 hO aQ)) (a9 (a7 bP aB)))) (ab (aj (a9 fu) (a9 iP))))) (a8 54 (a8 53 (ab (aj fN (a9 iT))) (ab (aj eT (a9 lW)))) (a8 55 gr (ab (aj (a9 (a7 bl aR)) (a9 (a7 be bj))))))))))
private theorem oH (c:Int.Internal.Linear.Context) (h:present c kz):False:=
 sumFalse c kz
  (WD 37 (WS 13 3 0x4129044812) (WD 26 (WS 12 2 0x834826) (WD 38 (WD 41 (WS 15 10 0x1429104c108c2108818102c404c40484054006) (WD 42 (WS 13 4 0x82a214901c80a) (WS 13 6 0x20a904c4232109019000))) (WD 40 (WD 43 (WD 41 (WD 44 (WS 15 11 0x10161429182c604c406880a181210206021c030802) (WS 14 8 0x8160852215883020a081c2022806)) (WD 42 (WS 13 4 0x82a214901c80a) (WD 44 (WD 45 (WS 14 12 0x816884820f083a60d902e60a902640610126041804) (WD 46 (WS 13 10 0x20b885a42520d904c8124072019008800) (WD 28 (WS 12 2 0x838826) (WD 28 (WD 47 (WS 15 15 0xe17a01c185c80b060d181d182c304cc09080d1014102040390030802) (WD 48 (WS 16 16 0x40602838285a084aa03a2836182c0826a0241022101a10140810480620041800) (WS 14 11 0x20604179038615983420a081c204080c8018802))) (WD 28 (WS 12 2 0x83880a) (WD 28 (WD 39 (WD 47 (WS 15 15 0xe17a027185c80b060d181d182c304cc09080d1014102040390030802) (WD 48 (WS 16 16 0x4060284e1038285a284aa03a2836182c0826a024101a10140810480620041800) (WS 16 19 0xc060905e104e0838a0565034204a0848083c883a3836082e30288024301c10185010480ce806))) (WD 48 (WS 17 19 0x301809070705c2025041202079f03a381b0a0b3c048301a100c0c0509020380c24051c018b0081000) (WD 47 (WD 49 (WD 50 (WS 14 10 0x41920604138838815085620b8828207100c) (WS 14 8 0x4191062818085620b08282070812)) (WS 17 19 0x2818960bc0838e02c081281090083c441d0e0d8105c8024380d04060e02850102c0718028a0113806)) (WS 16 19 0x405e2060184e08382856204a0848083c883a3836082e08288024081c10182810200c48062804)))) (WD 28 (WS 12 2 0x838800) (WD 48 (WS 18 19 0x1806008170e04a0e120383cfe0e98836080b09026f0090601a1c060601436040100c12028f806560108000) (WD 47 (WD 49 (WD 28 (WS 16 18 0xe0385862c06080543834204a0848083c883a3836302810268024301c1018400c58085004) (WD 28 (WS 12 2 0x838806) (WD 28 (WS 15 17 0x683840c0216882a2856109480e841b082c10502099012081c202020310040802) (WS 17 18 0xe0700862202c0815080941048081e440e8404d0024080d080602028381008060c01930083002)))) (WS 17 19 0x2818960bdc0580825021201078883a1c1b020b900480822380d04060e02850102c0718028a0113806)) (WS 16 19 0x705e806070563034104a0848083c883a3836082e202880240822201c10184010380ca8061004)))))))))) (WS 16 19 0xc0589054a0564034104a0848083c883a3836082e302880240822301c10185010480c1008f806)))) (WD 28 (WS 12 2 0x838826) (WD 39 (WD 44 (WS 16 18 0x6058404e3856104a0848083c883a3836082e382a80240822181a10181814081088044002) (WD 31 (WD 50 (WS 16 11 0x2064283ea058204e104c38340844084008322828281c) (WD 51 (WS 15 3 0x101984320818) (WS 16 13 0x8066283e2058304e3034082c0828081c10160812101040061002))) (WD 51 (WD 31 (WS 16 21 0x483e8066584ec050104c084808440840083c883a3836102e582a802410226020181a2018181450044000) (WD 31 (WS 13 6 0x107c84e82640d1088840) (WD 31 (WD 47 (WS 13 4 0x82f20f909c80e) (WS 20 19 0xe05eb80663c0580e04e028480283c2a83a11836048320502e1b82a0f02828024050220f01c1c0180700c1900402800)) (WD 31 (WS 12 3 0x83e82a806) (WD 31 (WS 12 2 0x83e84e) (WD 31 (WS 12 2 0x83e826) (WD 31 (WS 15 3 0x20fa0330818) (WD 31 (WS 19 20 0xb07d40198602c0a84e26098380d01025008481308826100041e0883a0706c160b82c1503028100480c070580c05004) (WD 31 (WD 47 (WS 16 8 0x905e283e604e28340832282c3026480e) (WS 20 19 0xe05eb80663c0580e04e028480283c2a83a11836048320502e1b82a0f02828024050220f01c1c0180700c1900402800)) (WD 52 (WS 19 20 0x90d0020fa80330c0581509c4c130701a008481308826100441d038360b05c160a8181408024020440c070580c05004) (WD 47 (WS 16 8 0x905e2868604e28340832282c3026480e) (WS 20 19 0xe05e0283eb80663c0580e04e028482a83a11836048320502e1b82a0f02828024050220f01c1c0180700c1900402800)))))))))))) (WS 18 19 0x380660a13a00502812828480a0f2a83a460d8102ca0091002010068201610050101226040a8063e0106000)))) (WD 28 (WS 12 2 0x83884e) (WD 28 (WS 12 2 0x83880a) (WD 51 (WD 28 (WD 42 (WS 18 19 0x90540c0e2006618158b04c101281048161105840040f1103a1c0d820300c0b9002418060480e0c020a004) (WD 44 (WD 45 (WS 14 12 0x816884820f083a60d902e60a902640610126041804) (WD 46 (WS 16 17 0xf05c585a3054304e3056784a0848083c083a9036282e582610187012600ea804a800) (WD 53 (WS 16 20 0x586a6058103880664856104c204a084808440840083c883a3836102e8024181a2018181450044000) (WS 16 17 0x406a105c205a40581838204aa03a2036182ca024101a10140810080c280a18041000)))) (WS 20 19 0x300582b05410838e80661384e0804a020480203c2203a0e036058301082e0c028200240c01c210181580c140040e800))) (WD 41 (WS 17 17 0xa8520c2718158a098404a08240a1105080103c881d1c0d8a0602026801208061200ca004) (WD 28 (WS 12 2 0x838800) (WD 45 (WS 14 12 0x816884820f083a60d902e60a902640610126041804) (WD 44 (WD 28 (WS 17 18 0x2a070e0584033261582090103c881d1c0d8305d002410110e068603038140409040296010a004) (WD 28 (WS 12 2 0x838806) (WD 28 (WD 47 (WS 15 17 0x205e70710160c2d184ac07460d8c161826c048406880a0810201ca0288020800) (WS 19 19 0x5c1788c1c0c058120b4a019814240283c9d0746a0d804174c024130440c068500c03014120202e030c80210000)) (WS 19 18 0xe01c22058150ac3c12820240403c88074020b83813400240104422068400c088141602010028e80212000)))) (WD 53 (WD 42 (WS 13 4 0x82a214901c80a) (WD 28 (WS 20 19 0x28380e0541b86a3c058b80660d84e028480283c2a83a11836048320502e0f02828024050220f01c1c0180700c19004) (WD 28 (WS 12 2 0x838806) (WD 28 (WS 12 2 0x83886a) (WS 20 19 0x118380e0541b86a3c058b80660d84e028480283c2a83a048320502e0f02828024050220f01c1c0180700c1900402800))))) (WD 47 (WS 16 19 0x805ec86ac05880660848083c883a38364830102e302880241022301c2018400e480a50040800) (WS 16 16 0x405e206a80660848083c883a3836102e182a8024102220181810200c38042000)))))))) (WS 18 19 0x3806680140a04a0a120283caa0e91836040b2802440080401a0805840140404898100a028a8063e0106000))))))) (WD 51 (WS 19 18 0x2c0334805003090060f0cc1d0a836040640e0c018170282a120506009018112401e1203838060780201800) (WD 54 (WS 13 3 0x41b10cc824) (WD 55 (WS 18 16 0x181bb006c181281848060f1983a2a0d81032080b0201212040300e0a02818062a0101000) (WS 19 16 0x40dc801b080250404808079100e8e01b0183201060c0090300c0c0100201818018e00208000))))))))
  h (by decide +kernel)
theorem kLB
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ni:0<g->i<=e)
 (mm:Mid72 i k r e w g a M)
 (crn:0<=cr)
 (cre:0<g->e=1->0<a->i=0->v=0->1<=cr)
 (puren:0<=pure)
 (outn:0<=out)
 (ou1:k=7->r=6->e=0->g=8->a=1->1<=out)
 (fct:a+M=2*fer+sy)
 (ferPar:fer%2=e)
 (ferHi:fer<=r)
 (syHi:sy<=1) :
 0<=6*k+2*r-2*e-5*w+20*i-10*b-11*v+2*a-2*(a%2)+2*(g-g%16)+(if 0<g then e else 0)+7*cr+17*pure+out:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f7:0<=a:=by clear * - an;omega
  have f8:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f9:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f10:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f11:0<=g:=by clear * - g0;omega
  have f12:0<=i+r+(-w):=by clear * - wi;omega
  have f13:0<=cr:=by clear * - crn;omega
  have f14:0<=pure:=by clear * - puren;omega
  have f15:0<=out:=by clear * - outn;omega
  have f16:0<=(-1)+(-4)*(a/2)+(-32)*(g/16)+(10)*b+(-7)*cr+(2)*e+(-20)*i+(-6)*k+(-out)+(-17)*pure+(-2)*r+(11)*v+(5)*w:=by clear * - bad g0;omega
  have f17:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f18:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f19:(0<=(a/2)+(8)*(g/16)+((r-e)/2)+(-2)*b+cr+(4)*i+k+(4)*pure+(-2)*v+(-w)\/0<=(-1)+(-(a/2))+(-8)*(g/16)+(-((r-e)/2))+(2)*b+(-cr)+(-4)*i+(-k)+(-4)*pure+(2)*v+w):=by clear * -;omega
  exact oD (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf (g/8))) (.branch 3 (.leaf (g/16)) (.leaf ((r-e)/2)))) (.branch 6 (.branch 5 (.leaf a) (.leaf b)) (.branch 7 (.leaf cr) (.leaf e)))) (.branch 12 (.branch 10 (.branch 9 (.leaf g) (.leaf i)) (.branch 11 (.leaf k) (.leaf out))) (.branch 14 (.branch 13 (.leaf pure) (.leaf r)) (.branch 15 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f7:0<=a:=by clear * - an;omega
  have f8:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f9:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f10:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f11:0<=(-8)+g:=by clear * - ge gd;omega
  have f12:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f13:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f14:0<=(-g)+r:=by clear * - far;omega
  have f15:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have f16:0<=cr:=by clear * - crn;omega
  have f17:0<=pure:=by clear * - puren;omega
  have f18:0<=out:=by clear * - outn;omega
  have f19:0<=(-1)+(-4)*(a/2)+(-32)*(g/16)+(10)*b+(-7)*cr+e+(-20)*i+(-6)*k+(-out)+(-17)*pure+(-2)*r+(11)*v+(5)*w:=by clear * - bad ge;omega
  have f20:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f21:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f22:(0<=(-1)+(-((r-e)/2))+b+(-3)*i+(-k)+(2)*v+w\/0<=((r-e)/2)+(-b)+(3)*i+k+(-2)*v+(-w)):=by clear * -;omega
  have f23:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f24:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f25:(0<=(a/2)+(8)*(g/16)+((r-e)/2)+(-2)*b+cr+(4)*i+k+(4)*pure+(-2)*v+(-w)\/0<=(-1)+(-(a/2))+(-8)*(g/16)+(-((r-e)/2))+(2)*b+(-cr)+(-4)*i+(-k)+(-4)*pure+(2)*v+w):=by clear * -;omega
  exact oE (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf (g/8))) (.branch 3 (.leaf (g/16)) (.leaf ((r-e)/2)))) (.branch 6 (.branch 5 (.leaf a) (.leaf b)) (.branch 7 (.leaf cr) (.leaf e)))) (.branch 12 (.branch 10 (.branch 9 (.leaf g) (.leaf i)) (.branch 11 (.leaf k) (.leaf out))) (.branch 14 (.branch 13 (.leaf pure) (.leaf r)) (.branch 15 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=r:=by clear * - rn;omega
  have f5:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f6:0<=a:=by clear * - an;omega
  have f7:0<=z:=by clear * - zn;omega
  have f8:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f9:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f10:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f11:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f12:0<=(-8)+g:=by clear * - ge gd;omega
  have f13:0<=(-u):=by clear * - near;omega
  have f14:0<=M+i:=by clear * - mr;omega
  have f15:0<=cr:=by clear * - crn;omega
  have f16:0<=pure:=by clear * - puren;omega
  have f17:0<=out:=by clear * - outn;omega
  have f18:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f19:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f20:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f21:0<=(-fer)+r:=by clear * - ferHi;omega
  have f22:0<=1+(-sy):=by clear * - syHi;omega
  have f23:0<=(-1)+(-4)*(a/2)+(-32)*(g/16)+(10)*b+(-7)*cr+e+(-20)*i+(-6)*k+(-out)+(-17)*pure+(-2)*r+(11)*v+(5)*w:=by clear * - bad ge;omega
  have f24:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f25:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  exact oG (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf (fer/2))) (.branch 3 (.leaf (g/8)) (.branch 4 (.leaf M) (.leaf (g/16))))) (.branch 7 (.branch 6 (.leaf a) (.leaf b)) (.branch 8 (.leaf cr) (.branch 9 (.leaf e) (.leaf fer))))) (.branch 15 (.branch 12 (.branch 11 (.leaf g) (.leaf i)) (.branch 13 (.leaf k) (.branch 14 (.leaf out) (.leaf pure)))) (.branch 18 (.branch 16 (.leaf r) (.branch 17 (.leaf sy) (.leaf u))) (.branch 19 (.leaf v) (.branch 20 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f15:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f19:0<=(-8)+g:=by clear * - ge gd;omega
  have f20:0<=(-z):=by clear * - zz;omega
  have f21:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f23:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f24:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f25:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f26:(0<=(-g)\/0<=e+(-i)):=by clear * - ni;first|omega|(by_contra! tmp;have a0:=ni (by omega);omega)
  have f27:0<=cr:=by clear * - crn;omega
  have f28:(0<=(-g)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/0<=(-1)+cr)))))))):=by clear * - cre;first|omega|(by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f29:0<=pure:=by clear * - puren;omega
  have f30:0<=out:=by clear * - outn;omega
  have f31:(0<=6+(-k)\/(0<=(-8)+k\/(0<=5+(-r)\/(0<=(-7)+r\/(0<=(-1)+(-e)\/(0<=(-1)+e\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=(-a)\/(0<=(-2)+a\/0<=(-1)+out)))))))))):=by clear * - ou1;first|omega|(by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f32:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f33:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f34:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f35:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f36:0<=(-1)+(-4)*(a/2)+(-32)*(g/16)+(10)*b+(-7)*cr+e+(-20)*i+(-6)*k+(-out)+(-17)*pure+(-2)*r+(11)*v+(5)*w:=by clear * - bad ge;omega
  have f37:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f38:(0<=2+(-((r-fer)/2))+(-(fer/2))+(-i)\/0<=(-3)+((r-fer)/2)+(fer/2)+i):=by clear * -;omega
  have f39:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f40:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  have f41:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have f42:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f43:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f44:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f45:(0<=4+(a/2)+(-4)*(g/8)+(8)*(g/16)+(-a)+(-b)+cr+(-e)+(-g)+(2)*i+(4)*pure+r+v\/0<=(-5)+(-(a/2))+(4)*(g/8)+(-8)*(g/16)+a+b+(-cr)+e+g+(-2)*i+(-4)*pure+(-r)+(-v)):=by clear * -;omega
  have f46:(0<=6+(-2)*(g/8)+(4)*(g/16)+(-((r-e)/2))+(-a)+(-e)+(-g)+(2)*pure+r\/0<=(-7)+(2)*(g/8)+(-4)*(g/16)+((r-e)/2)+a+e+g+(-2)*pure+(-r)):=by clear * -;omega
  have f47:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f48:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have f49:(0<=10+(-w)\/0<=(-11)+w):=by clear * -;omega
  have f50:(0<=8+(-g)\/0<=(-9)+g):=by clear * -;omega
  have f51:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f52:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have f53:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f54:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f55:(0<=7+(-((r-e)/2))\/0<=(-8)+((r-e)/2)):=by clear * -;omega
  exact oH (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf ((r-fer)/2))) (.branch 3 (.leaf (fer/2)) (.branch 4 (.leaf (g/8)) (.leaf (g/16))))) (.branch 8 (.branch 6 (.leaf ((r-e)/2)) (.branch 7 (.leaf (u/2)) (.leaf a))) (.branch 9 (.leaf b) (.branch 10 (.leaf cr) (.leaf e))))) (.branch 16 (.branch 13 (.branch 12 (.leaf fer) (.leaf g)) (.branch 14 (.leaf i) (.branch 15 (.leaf k) (.leaf out)))) (.branch 19 (.branch 17 (.leaf pure) (.branch 18 (.leaf r) (.leaf u))) (.branch 20 (.leaf v) (.branch 21 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨f49,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩⟩⟩⟩
private def kA:Lean.RArray Formula:=(a8 20 (a8 10 (a8 5 (a8 2 (a8 1 eU (ab (a9 (a7 bo aq)))) (a8 3 (ab (a9 bJ)) (a8 4 (ab (a9 eR)) (ab (a9 (a7 (a7 eN aX) bt)))))) (a8 7 (a8 6 (ab (a9 (a7 (a7 jc aC) b9))) ei) (a8 8 (ab (a9 (a7 (a7 (a7 (a7 bo (ai (3) 16)) gh) (ai (-4) 21)) dA))) (a8 9 cv (ab (a9 (a7 (ai (8) 4) aA))))))) (a8 15 (a8 12 (a8 11 (ab (a9 (a7 cB aM))) (ab (a9 (a7 fz dF)))) (a8 13 bL (a8 14 (ab bO) (ab (a9 (a7 (a7 aq bt) dA)))))) (a8 17 (a8 16 (ab (a9 (a7 bj aq))) dM) (a8 18 di (a8 19 (ab (a9 (a7 (a7 (a7 bj aJ) eL) bF))) (ab (a9 (a7 (a7 (a7 aR aM) cw) ci)))))))) (a8 30 (a8 25 (a8 22 (a8 21 (ab (a9 (a7 av aq))) (ab (a9 (a7 (a7 eJ aX) av)))) (a8 23 (ab (a9 (a7 (a7 e8 aC) aw))) (a8 24 (ab (a9 (a7 aw bt))) fD))) (a8 27 (a8 26 (ab (a9 (a7 aP bF))) (ab (a9 (a7 (a7 jo av) b9)))) (a8 28 fb (a8 29 (ab (a9 (a7 (a7 go je) dD))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 cx aR) aJ) al) aw) aG) dA)) (a9 (a7 (a7 (a7 aJ al) aC) (ai (-2) 19))))))))) (a8 35 (a8 32 (a8 31 (ab (a9 (a7 (a7 eH al) dA))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-112) 7)) (ai (43) 10)) aL) (ai (-23) 12)) jR) (ai (-80) 16)) (ai (-21) 17)) (ai (-17) 18)) (ai (-7) 19)) (ai (20) 21)) (ai (18) 22))))) (a8 33 (ab (aj (a9 (a7 ak aT)) sk)) (a8 34 bB (ab (aj (a9 (a7 ak aH)) yu))))) (a8 38 (a8 36 eA (a8 37 (ab (aj (a9 fM) (a9 bH))) (ab (aj (a9 (a7 ak bx)) o7)))) (a8 39 g6 (a8 40 gx (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 aH aS) aX) (ai (-3) 16)) aY) (ai (2) 21)) dD)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 yJ bo) aC) (ai (3) 16)) aK) (ai (-2) 21)) dA))))))))))
private theorem oI (c:Int.Internal.Linear.Context) (h:present c kA):False:=
 sumFalse c kA
  (WD 32 (WS 16 4 0x8040081840160812) (WD 33 (WS 13 3 0x4109028810) (WD 34 (WS 13 4 0x8222031014806) (WD 35 (WS 13 3 0x411906882e) (WD 36 (WS 13 3 0x412108c836) (WD 37 (WD 29 (WD 38 (WS 19 21 0x1104c0207408120082206042e0080040f808190882c0f050040988811170200403c1a070080d0a80e010102c018b00220802) (WD 39 (WS 19 20 0x409c08130081d0104a040901010b80200103e01070040a88811170200303c1c070080d010141501c58011040107800) (WD 40 (WS 13 7 0x414109c81c4072029004800) (WS 19 22 0x70280804c0207404128102401042e0080040f8041c018300805406090881117020020340a0501c07070080c00c58010cc0102000)))) (WD 38 (WS 19 19 0x4c130081d030440c085c0100081f01032130581e0a00813110222e040040783c0e0a80e0301030018b00220802) (WD 39 (WS 19 16 0x809c040e8182504042e0080040f80c1c110222e04006078480e010141501c58011040105800) (WD 40 (WS 13 7 0x414109c81c4072029004800) (WS 19 20 0x1c0a018130081d0304a02085c0100081f01838030600c0a80c12110222e04008070140a0380e0e01020018b00219802))))) (WD 39 (WS 19 15 0xa1381025010440c085c0100081f0103c220445c080340e0a80e0101058011040109800) (WD 40 (WS 13 7 0x414109c81c4072029004800) (WS 18 15 0x68500412808440c10b8040020f8083c22088b82008038380812018b004340081800)))))))))
  h (by decide +kernel)
private def kB:Lean.RArray Formula:=(a8 33 (a8 16 (a8 8 (a8 4 (a8 2 (a8 1 eU cU) (a8 3 (ab (a9 (a7 bo aq))) (ab (a9 dD)))) (a8 6 (a8 5 (ab (a9 (a7 (a7 aP ap) dA))) (ab (a9 eR))) (a8 7 (ab (a9 (a7 (a7 e7 aX) bt))) (ab (a9 (a7 (a7 dF aC) b9)))))) (a8 12 (a8 10 (a8 9 (ab (a9 (a7 (a7 (a7 (a7 bo (ai (3) 16)) gh) (ai (-4) 22)) bq))) cv) (a8 11 (ab (a9 (aO 24))) (ab (a9 (a7 (ai (-8) 4) aG))))) (a8 14 (a8 13 (ab (a9 (a7 (ai (8) 4) aA))) (ab (a9 (a7 (a7 (a7 (a7 aY bt) (ai (4) 21)) bq) (aV 24))))) (a8 15 (ab (a9 (a7 (a7 (a7 (a7 aK b9) (ai (-4) 21)) bG) (aO 24)))) (ab (a9 (a7 eN bJ))))))) (a8 24 (a8 20 (a8 18 (a8 17 (ab (a9 (a7 (a7 aP jc) cN))) (ab (a9 (a7 cB aM)))) (a8 19 (ab (a9 (a7 fz je))) (ab (a9 (a7 be aG))))) (a8 22 (a8 21 (ab sD) (ab (a9 (aV 24)))) (a8 23 (ab (a9 (a7 aC dA))) (ab (a9 (a7 aA bt)))))) (a8 28 (a8 26 (a8 25 (ab (aj (a9 (a7 (a7 aq bt) bq)) (a9 (a7 (a7 (a7 aJ eF) b9) bq)))) (ab (a9 (a7 (a7 aq im) bq)))) (a8 27 (ab (aj (a9 (a7 bl aA)) (aj (a9 (a7 bP aG)) (aj (a9 (a7 bl b9)) (a9 (a7 (a7 (a7 bV aq) bt) bq)))))) (ab (a9 (a7 bj aq))))) (a8 30 (a8 29 dM di) (a8 31 (ab (a9 (a7 (a7 (a7 bj aJ) eL) bF))) (a8 32 (ab (a9 (a7 (a7 (a7 aR aM) cw) ci))) (ab (a9 (a7 av aq))))))))) (a8 49 (a8 41 (a8 37 (a8 35 (a8 34 (ab (a9 (a7 (a7 eJ aX) av))) (ab (a9 (a7 (a7 e8 aC) aw)))) (a8 36 fD (ab (a9 (a7 aP bF))))) (a8 39 (a8 38 (ab (aj (a9 (a7 av b9)) (aj bO (aj sF (aj (a9 lY) (aj (a9 (a7 eD bt)) (a9 bF))))))) (ab (a9 (a7 (a7 e9 aw) bt)))) (a8 40 (ab (a9 (a7 (a7 jo av) b9))) (ab (a9 lz))))) (a8 45 (a8 43 (a8 42 fb (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 cx aR) aJ) al) aw) aG) bq)) (a9 (a7 (a7 (a7 aJ al) aC) (ai (-2) 19)))))) (a8 44 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-112) 6)) (ai (43) 10)) aL) (ai (-23) 12)) jR) (ai (-80) 16)) (ai (-21) 17)) (ai (-17) 18)) (ai (-7) 19)) (ai (20) 22)) (ai (18) 23)))) bB)) (a8 47 (a8 46 (ab (aj (a9 (a7 ba aT)) (a9 (a7 bm aZ)))) (ab (aj (a9 fz) (a9 mb)))) (a8 48 (ab (aj (a9 (a7 bI aY)) (a9 (a7 bC aK)))) (ab (aj (a9 (a7 fo bq)) (a9 (a7 hT bG)))))))) (a8 57 (a8 53 (a8 51 (a8 50 (ab (aj (a9 (a7 aF cN)) (a9 (a7 aU bJ)))) e6) (a8 52 fQ (ab (aj (a9 ji) (a9 (a7 aD aJ)))))) (a8 55 (a8 54 (ab (aj (a9 aw) (a9 ma))) dQ) (a8 56 (ab (aj (a9 (a7 bV bW)) (a9 (a7 bK bD)))) (ab (aj (a9 ly) (a9 (a7 bm al))))))) (a8 61 (a8 59 (a8 58 (ab (aj (a9 (a7 bV aY)) (a9 (a7 bK aK)))) (ab (aj (a9 iK) (a9 iQ)))) (a8 60 fW (ab (aj (a9 dA) (a9 (a7 ak dD)))))) (a8 63 (a8 62 (ab (aj (a9 fu) (a9 iP))) (ab (aj cO (a9 iR)))) (a8 64 (ab (aj (a9 (a7 (a7 o9 bE) aZ)) (a9 (a7 (a7 bD bu) aT)))) (a8 65 (ab (aj (a9 (a7 fo aM)) (a9 (a7 hT aJ)))) (ab (aj (a9 (a7 aF bE)) (a9 (a7 aU bu)))))))))))
private theorem oJ (c:Int.Internal.Linear.Context) (h:present c kB):False:=
 sumFalse c kB
  (WD 42 (WD 44 (WS 13 3 0x4161044812) (WD 45 (WS 13 5 0x105a417209901c80a) (WD 37 (WD 26 (WS 12 2 0x834826) (WD 26 (WD 46 (WS 15 3 0x1017041a0818) (WD 24 (WS 19 21 0x6830980b80a128102c01054020ac0414804270104602078440e8b81c0382e7004808088140b0a8100601458019040209800) (WS 18 20 0x40c2005c0a1281054041581052021381046040f1103a5c0e05832e009030220c060a8100c029600682010a800))) (WD 24 (WS 18 22 0x1a0c0284a18168205804150105604148084e04118103c440e97038020bb4028e0090202202060a8100c0316006820109800) (WD 47 (WS 18 22 0x2c17810300a128605a04150105604148084e04118103c440e97038200bb80281409b80240c08900100c032c0066c0105000) (WD 48 (WS 18 22 0x34180f05e040c0284a581681054041581052021381046040f1103a5c0e0802c800a380240c08830180c040b00ca0011f000) (WD 49 (WS 18 23 0x2c0622c18010300a1281054041581052021381046040f1103a5c0e20028e009030222c06830182c05100100c02ac0066c0105000) (WD 26 (WS 13 5 0x83482d20b1018806) (WS 18 22 0x580d2c062040c0284a04150105604148084e04118103c440e970382c0aa0028e009030222c070301814040300a980105000)))))))) (WD 50 (WD 51 (WD 46 (WD 37 (WS 12 2 0x84a826) (WD 37 (WD 52 (WD 53 (WD 54 (WS 14 7 0x206c21a884a4169052213880c) (WD 55 (WD 56 (WS 18 20 0x1a1c0f06c121a0404a10170e05a1e15010561e101103a5c0e07836e009030221e060a8101c0316006820101000) (WD 57 (WS 17 15 0x1e1c810e0204a382d0c16010ac883a5c1c700a3804890101c066801990080800) (WS 18 20 0x301c80870241b8486ad0190305a0c160085612138883a2e0e1c02870091a0201a06868140a040180c4c010d800))) (WS 19 23 0x201b81836340640c0b0061500c2b0404c0b080660e9141c0183690051500900c111a0200d03406060340a1301009014b80196c020a800))) (WS 20 26 0x806a0606801066680641305a120580305403056030520184e03046008440303c3303a4503890028a8024340200d01a030180d014260100980c5c0065b00423000)) (WS 21 25 0xd868008253401904c0b4060540302b0181480609c0184800c1f1980e914070078369001454009024044680200d00d018060340284c010098062e00196c0083e800)) (WD 37 (WS 12 3 0x84a82c806) (WD 37 (WS 20 23 0x984a680640c0580305403056030520184e018403303a450380303625026a802403022340200d01a150180d014260100900a5c0065b0041e800) (WD 54 (WS 14 7 0x206c419905a414884e211080c) (WS 20 24 0x606c0184a680641005a0f05803054030560183e3303a450380483612026a802401822340200d01a150180d014260100800c0100a5c0065b0041e800)))))) (WS 20 23 0xdc05c680640c0580305403056030520184e018403303a45038030360982ea802403022340200d01a068160d014260100900a5c0065b0041e800)) (WS 20 26 0xf066680640305a060580305403056030520184e03046078420303c3303a450380802ea802805026a802406022340200d01a0d014260100180c5c0065b00423000)) (WD 24 (WS 18 23 0x983040190405804150105604148084e02101103a5c0e01036080ab0028e0090102220078201c0406098100c0292006860107000) (WD 54 (WD 37 (WS 12 2 0x84a826) (WD 51 (WS 14 7 0x106681b105a414884e211080c) (WD 37 (WD 47 (WS 18 26 0x4a178a84a14198103050191605a04150105604148084e041182842040f1103a5c0e0282a800a380240c088a01e0a07030184a040b00cd80198804) (WD 58 (WD 49 (WS 17 22 0x2c0c42874582f020c010a80856042906138108c083c441d2e0e20051c0240c11160683030581414080602a6008d800) (WD 26 (WS 12 2 0x834826) (WD 46 (WD 26 (WS 15 3 0x20d202e0818) (WD 26 (WS 13 4 0x41a212a0b480c) (WS 17 22 0x160696062143a020c010a80856042906138108c083c441d2e0e0b0550028e01206088b038181814080602a60082800))) (WD 59 (WS 13 3 0x41d90b8824) (WS 19 20 0x800ec141d0081801054020ac0414818270104602078440e8b81c05832300480c088180c0a810060145801904020a800))))) (WD 59 (WD 26 (WS 12 2 0x834826) (WD 48 (WD 60 (WS 17 23 0x281e100c00874542f1012860cc0830402d0215010ac08520423061081078883a5c1c400a3804818220c0c10032b0092800) (WS 18 23 0x1e078161801074181981030401681054041581052041183042040f1103a5c0e0802c1009b80240c08870182a040800c820110000)) (WD 60 (WD 49 (WD 61 (WD 63 (WS 13 4 0x83f213908880c) (WS 14 11 0x107e41ea062218085e81b10522068814203880a)) (WS 19 24 0x2c0f458188743a0684a03060061500c2b018520d0980611858210183c330748a0e18014540240904416068240c0581425020b0019700212800)) (WD 26 (WS 16 4 0x834807640240818) (WD 26 (WS 13 4 0x41a212a0b480c) (WD 64 (WS 19 23 0xa201081a54062280f1001d8083a05030020a8041580829008480107c440e8b81c018362a0556009018111501c160300c029580202800) (WD 56 (WS 17 21 0x2870481a5818860e83054042b0c1483090183e441d2e0e0906c582a2014700903044581c180c0a04030153004) (WD 63 (WS 13 4 0x83f213908880c) (WD 65 (WS 17 24 0x6041181f810e03080601a5818980d808563029061206088183e441d2e0e0306c582ae014700903044581c14080c038f0153004) (WS 18 22 0x2c2085834181d0284a040c010540415810520a130104616108103c440e97038800a380240c08830182a041600682010a800)))))))) (WD 26 (WS 16 4 0x834807640240818) (WD 26 (WS 13 6 0x10690744254199098842) (WS 18 22 0x160d16078181d0284a2c198103004150105604148284c041185842040f1103a5c0e20028e009030220c060a81082010a800)))))) (WS 19 20 0x800ec281b0081801054020ac1814818270104602078440e8b81c05832300480c088180c0a810060145801904020a800)))) (WD 63 (WS 13 4 0x83f213908880c) (WD 59 (WD 60 (WD 47 (WD 62 (WS 15 12 0x30f8617a032105a105820a900f081c102020314030802) (WD 49 (WD 57 (WS 19 26 0x170390087e050cc020c360322385a010a80215804290084603084020f0441d0b83823058360a810131c02403044d80786c0e038182b02046030c40476006) (WS 17 24 0x34394018950f8087e1433020c010b40854042b02148108c1842041e220e970702026e0120608880343818200a10040c00d1804)) (WS 21 25 0xe20625d42f0081f8090608205a0102a008158040a400848008210020f8440742e0380141b02c0b8760583882a380141c00900c0443881c2b008100030c9011cf806))) (WD 26 (WS 12 2 0x834826) (WD 26 (WS 16 4 0x834807640240818) (WD 26 (WS 12 3 0x83482e826) (WD 37 (WS 12 3 0x84a82c806) (WD 37 (WS 18 22 0x161284834081f8206c080c0105404158205204109103a5c0e01036e00a06026e009030222a040100e0c029600682010a800) (WD 49 (WD 61 (WS 18 25 0x507a80189285e281e0807e3c1b0083002150085620148084606108083c220e8b838400a1c02406088801a06060801410038400a560112800) (WS 18 25 0x507a88188e85e041f810300415010560414810460c108103c440e97038800a380240c088881a0c06088141e040080e02028a0068e0116000)) (WD 64 (WS 19 25 0x2880a80c48a0d0a03c100760c0fc281b01c1801054020ac1814808230304202078440e8b81c1502a800480c088a80e080180601c0c029580202800) (WD 65 (WS 18 25 0x1d0822620080621e1289834041f8105404158105238110783e440e97038220d8202ac00a380240c088201c04060981002039180a4801a1804) (WS 18 25 0x5082042008062260d0107e0415010560414810460c108103c440e97038080ab0028e0090302208070101826040080e020292006860108800)))))))))) (WD 26 (WS 12 2 0x834826) (WD 26 (WS 16 4 0x834807640240818) (WD 26 (WS 13 5 0x83443c416905880c) (WS 18 22 0x120d18878041f81066080c0a05a041501056041481042440e97038040d8282c400a380240c08850182a040480c82010a800))))) (WS 19 22 0x2003b0607e140d8040c0082a010560c0a40411818210103c220745c0e02c1918024060440c06054080300e060145801904020a800)))))) (WD 46 (WS 20 23 0xa005c5306c0b8302c0640085400856290501484c0a8480a83e0883a0b8380b0360582a1c024018221601e0581c17818028100180a1300402800) (WD 59 (WS 13 3 0x41d90b8824) (WS 19 21 0x580760906008150102b020520209c02120041f2203a5c0700a0d844190282e8804818088440c150100c014b001a080215000))))))))) (WD 24 (WS 18 16 0x1e0c0105404159103a5c0e0182e2209b80240c088701808048a810100296006820108800) (WD 45 (WS 13 5 0x105a417209901c80a) (WD 50 (WS 19 20 0x580c830168181801854030ac660e9141c0502e1304d500902411160200b0342a0602c0a128100c018b0019700212800) (WD 47 (WS 18 20 0x4a1794064201682030041501056440e97038260b8282a3209b80240c088a01e0a07070184a040400cd80198804) (WD 49 (WS 17 17 0x16062582f040c010a80856441d2e0e18051c0240c11160684030581414080802a6008d800) (WD 26 (WS 12 2 0x834826) (WD 59 (WD 26 (WS 16 4 0x834807640240818) (WD 26 (WS 13 5 0x83482d20b1018806) (WS 17 17 0xb034b031040c010a80856441d2e0e0b054c028e01206088b038201814080802a60082800))) (WS 18 15 0x30076080c0105404159103a5c0e0583280090302210060a81010029600682010a800)))))))))
  h (by decide +kernel)
private def kC:Lean.RArray Formula:=(a8 13 (a8 6 (a8 3 (a8 1 dM (a8 2 (ab (a9 (a7 aT aB))) fH)) (a8 4 hZ (a8 5 (ab (a9 (a7 (a7 eB bo) aG))) (ab (a9 (a7 (a7 dj aS) aA)))))) (a8 9 (a8 7 bL (a8 8 (ab (a9 (a7 (a7 (a7 (a7 aT ip) cH) ij) aI))) cZ)) (a8 11 (a8 10 ei (ab (a9 (a7 ee aL)))) (a8 12 (ab (a9 (a7 (a7 (a7 (a7 aX aG) (ai (4) 16)) aI) b9))) i2)))) (a8 19 (a8 16 (a8 14 (ab (a9 (a7 fv dp))) (a8 15 (ab (a9 m9)) (ab cO))) (a8 17 (ab (a9 (a7 bH aB))) (a8 18 cv e5))) (a8 22 (a8 20 (ab (a9 (a7 m8 aN))) (a8 21 (ab (a9 (a7 (a7 eJ b7) aI))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-112) 4)) (ai (43) 7)) aH) (ai (-23) 9)) o2) (ai (-80) 12)) (ai (-21) 13)) (ai (-17) 14)) (ai (-7) 15)) (ai (20) 17)) (ai (18) 18)))))) (a8 24 (a8 23 bB ew) (a8 25 g6 gx)))))
private theorem oK (c:Int.Internal.Linear.Context) (h:present c kC):False:=
 sumFalse c kC
  (WD 22 (WS 13 3 0x40b1030810) (WD 23 (WS 13 4 0x8172031014806) (WD 24 (WD 25 (WS 19 20 0x19064200c048170902c03054060a02c13198244504416080c00f0a81ca803418058540a060123201c12022300227802) (WS 17 19 0xc0c86058082a0414020991048b8220410380787039c01a1c0b0e0507024580e0c033001200047000)) (WS 19 19 0xc0c040170902c03054060a0cc12228223403c2a072a00d06816150281a0489807040080100cb80116c0111800))))
  h (by decide +kernel)
private def kD:Lean.RArray Formula:=(a8 42 (a8 21 (a8 10 (a8 5 (a8 2 (a8 1 di dM) (a8 3 (ab (a9 (a7 aQ aN))) (a8 4 (ab (a9 (aO 24))) (ab (a9 (a7 (a7 aP aI) (aV 24))))))) (a8 7 (a8 6 bL (ab (a9 iy))) (a8 8 (ab (a9 (a7 (a7 eN aA) bJ))) (a8 9 (ab (a9 (a7 (a7 jc aG) cN))) (ab (a9 (a7 (a7 (a7 (a7 aQ (ai (3) 18)) im) (ai (-4) 24)) cm))))))) (a8 15 (a8 12 (a8 11 cF (ab (a9 (aO 26)))) (a8 13 (ab (a9 (a7 (ai (-8) 4) aK))) (a8 14 (ab (a9 (a7 (ai (8) 4) aY))) (ab (a9 (a7 (a7 (a7 (a7 b9 bJ) (ai (4) 23)) cm) (aV 26))))))) (a8 18 (a8 16 (ab (a9 (a7 (a7 (a7 (a7 bt cN) (ai (-4) 23)) dK) (aO 26)))) (a8 17 (ab (a9 (a7 eM bG))) (ab (a9 (a7 (a7 aP gT) bq))))) (a8 19 (ab (a9 (a7 cB aL))) (a8 20 (ab (a9 (a7 fz dF))) (ab (a9 (a7 be aK)))))))) (a8 31 (a8 26 (a8 23 (a8 22 (ab sD) (ab (a9 (aV 26)))) (a8 24 (ab (a9 (a7 aG (aV 24)))) (a8 25 (ab (a9 (a7 (a7 (a7 aL eQ) bJ) dK))) (ab (a9 (a7 (a7 (a7 al gh) cN) cm)))))) (a8 28 (a8 27 (ab (a9 (a7 (a7 (a7 aN (ai (2) 21)) (ai (-4) 24)) cm))) (ab (a9 (a7 (a7 (a7 (a7 (a7 aF eD) (ai (4) 17)) (ai (5) 18)) (ai (4) 21)) (ai (-5) 25))))) (a8 29 (ab (a9 (a7 (a7 (ai (-4) 9) aG) bq))) (a8 30 (ab (a9 (a7 (a7 (a7 ba jV) aA) bG))) (ab (aj cq (a9 (a7 aG aI)))))))) (a8 36 (a8 33 (a8 32 (ab (aj (a9 iM) (aj (a9 iX) (aj (a9 (a7 bl cN)) (a9 (a7 (a7 (a7 bV aN) bJ) cm)))))) (ab (a9 (a7 bj aN)))) (a8 34 (ab (aj cq (aj (a9 (a7 aF cN)) (aj bO (aj eo (aj (a9 (a7 aD al)) (aj (aj gq (a9 mf)) (a9 iV)))))))) (a8 35 e5 (ab (aj cq (aj bO (aj eo (aj dV (aj (a9 mf) (aj gq (aj (a9 (a7 ak (aV 24))) (aj (a9 (a7 ak (aO 24))) (a9 ma))))))))))))) (a8 39 (a8 37 fD (a8 38 (ab (aj lq (aj (a9 (a7 aD aB)) (aj (a9 lS) (aj (a9 (a7 cT bt)) (aj (a9 (a7 cj cN)) (aj (a9 (a7 be bJ)) (aj (a9 (a7 gl cm)) (aj (a9 (a7 (aW (ao 14)) dK)) (aj (a9 iM) (aj (a9 iX) (aj (a9 ly) (aj (a9 (a7 bK al)) (a9 lT)))))))))))))) (ab (a9 (a7 (a7 (a7 bj al) cy) dA))))) (a8 40 (ab (a9 (a7 (a7 (a7 aR aL) bZ) dD))) (a8 41 (ab (a9 (a7 (a7 eJ aA) aq))) (ab (a9 (a7 (a7 e8 aG) ap))))))))) (a8 63 (a8 52 (a8 47 (a8 44 (a8 43 (ab (a9 dD)) (ab (a9 (a7 aP dA)))) (a8 45 (ab (aj (a9 (a7 aq cN)) (aj cq (aj i0 (aj (a9 iW) (aj (a9 (a7 eQ bJ)) (a9 dA))))))) (a8 46 (ab (a9 (a7 (a7 e9 ap) bJ))) (ab (a9 (a7 (a7 jo aq) cN)))))) (a8 49 (a8 48 (ab (a9 lz)) fb) (a8 50 (ab (a9 (a7 (a7 go je) dK))) (a8 51 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 cx aR) al) aC) ap) aK) cm)) (a9 (a7 (a7 (a7 al aC) aG) (ai (-2) 21))))) (ab (a9 (a7 (a7 eH aC) cm))))))) (a8 57 (a8 54 (a8 53 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 eg (ai (-112) 7)) (ai (43) 12)) aX) (ai (-23) 14)) (ai (3) 15)) (ai (-80) 18)) (ai (-21) 19)) (ai (-17) 20)) (ai (-7) 21)) (ai (20) 24)) (ai (18) 25)))) (ab (aj (a9 bM) dN))) (a8 55 bB (a8 56 (ab (aj (a9 (a7 ak aM)) o3)) (ab (aj (a9 (a7 bm bx)) (a9 (a7 ba bA))))))) (a8 60 (a8 58 (ab (aj (a9 (a7 aF bq)) (a9 (a7 aU bG)))) (a8 59 (ab (aj (a9 fu) (a9 iP))) (ab (aj (a9 (a7 ba aH)) (a9 (a7 bm b7)))))) (a8 61 (ab (aj (a9 bW) eW)) (a8 62 (ab (aj (a9 fz) (a9 mb))) (ab (aj fs (a9 iS)))))))) (a8 73 (a8 68 (a8 65 (a8 64 (ab (aj yE (a9 (a7 aD aS)))) i3) (a8 66 fQ (a8 67 (ab (aj (a9 (a7 bI cN)) (a9 (a7 bC bJ)))) (ab (aj (a9 (a7 aF aH)) (a9 (a7 aU b7))))))) (a8 70 (a8 69 (ab (aj (a9 (a7 aF bE)) (a9 (a7 aU bu)))) (ab (aj dW gq))) (a8 71 (ab (aj (a9 bF) (a9 lT))) (a8 72 (ab iY) (ab (aj (a9 lS) (a9 (a7 bC bt)))))))) (a8 78 (a8 75 (a8 74 (ab (aj (a9 (a7 cj b9)) (a9 (a7 cT bt)))) (ab (aj (a9 dA) (a9 (a7 ak dD))))) (a8 76 (ab (aj (a9 (a7 hO aR)) (a9 (a7 bP bj)))) (a8 77 dP (ab (aj (a9 jk) (a9 (a7 aD al))))))) (a8 81 (a8 79 (ab (aj (a9 (a7 ba bW)) (a9 (a7 bm bD)))) (a8 80 dQ (ab (aj (a9 (a7 ba bo)) (a9 (a7 bm aS)))))) (a8 82 (ab (aj (a9 (a7 bl bW)) (a9 (a7 be bD)))) (a8 83 (ab (aj (a9 iI) (a9 iN))) (ab (aj (a9 (a7 bl aH)) (a9 (a7 be b7)))))))))))
private theorem oL (c:Int.Internal.Linear.Context) (h:present c kD):False:=
 sumFalse c kD
  (WD 53 (WD 54 (WS 13 3 0x41b1048814) (WD 55 (WD 50 (WD 65 (WS 15 12 0x610581a9830185c30a420d04181028102860304042806) (WD 66 (WD 57 (WS 21 24 0x820392522100a10401064030360041a0020c00085c0082a00a14002098110480b82216c0c178050380262080e01c0688202c590141580900203062010c9006) (WS 20 24 0x540723588405082010640606c01068010600085c01054028500104c110481704428034020301502c0a028380261501e0701a0080c030088f0062b004)) (WD 35 (WS 12 2 0x846828) (WD 67 (WS 13 4 0x843221102080c) (WD 30 (WS 12 2 0x83c828) (WD 58 (WS 14 7 0x1074421a06a418085c214880e) (WD 60 (WD 61 (WD 63 (WD 57 (WD 68 (WS 13 6 0x211107884321710a480e) (WD 69 (WD 59 (WD 71 (WS 15 13 0x288ea0ec622a03918306050407080b18141024a0410030802) (WD 35 (WS 12 2 0x84688e) (WD 35 (WS 12 2 0x84680c) (WD 35 (WS 21 26 0x3208c5508e028445001e8a610c01064580370181b0020d0010600042e004150050a00104c0882405c1105807417032058160e00981603c2f01a028090a6038820081b002) (WD 35 (WS 12 3 0x846804802) (WD 35 (WS 12 2 0x84688a) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 21 25 0xa40460c8441b01c80a10c050640d0360141a00a0c00285c0282a0321400a09855048398220200c05c051180260101206c070460341b0162100900a0392a00835000) (WS 21 25 0x730460c8441b01c80a10c050640d0360141a00a0c00285c0282a0321400a09855048040180b80a23004c020240d80e08c0683602c42012014072900192a00835000))))))))) (WD 72 (WS 17 22 0xb120b076143c0219010d008600c2e02150109888485c22020c8805c2028e01306090703480122c0768019b0082800) (WS 17 22 0x161216072143c0219010d008600c2e02150109888485c22020c84051c0260c1216070703458161409060326008d800))) (WS 20 25 0x3208a0f0882c0720d03c1d0860306403068030600185c03054078500304c3304845044030320c028a8026090240b01c1501a0b016250120e80e580065c004))) (WD 35 (WD 73 (WS 17 10 0x512418465039401e850780884041b0a0b0503c201a) (WD 31 (WS 12 2 0x83e828) (WD 31 (WS 15 3 0x20fa03d081a) (WD 31 (WS 19 24 0x507c4a2485c234007e050f002190043400860030b80215004260884817088020c85017020283804c0609100110801c0703420059400212802) (WS 17 22 0x1607c1846b0390a1e010c8086804300617010a8084c44242e1101064582c1014700983048581e1c0d0a04ab0082802))))) (WD 35 (WS 12 2 0x84680c) (WD 31 (WS 12 2 0x83e828) (WD 31 (WS 15 3 0x20fa03d081a) (WD 31 (WD 35 (WS 21 24 0xa0230a81ca300f4028780b84305c210010c80306c00434002180030b8008540042602212017088130320501702a0b03804c0a81e1340d02e0385000812802) (WD 35 (WS 12 3 0x846804802) (WD 68 (WS 13 6 0x211107884321710a480e) (WD 64 (WD 35 (WS 21 23 0x3d011945100190880803d0740f05210c0506402834014180050b80505406428014130aa0907304402c1b0140ca3004c0f0241280d0d20482901c6e006) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 20 24 0x80046050882d03e54072010860106401068010600085c01054028500104c110481704425034010321502c0402838026030241501e0701a0080e2b004) (WS 23 24 0x11408c078220d803941007a00c0c80181a00303000305c00c0a803c1400302606604804d06c00a0d00301904a02e0d80585400980901206c01e1580340240487c802009000)))) (WS 23 24 0x1571000642200041f1a40728000f411e0f00283200506800a0c000a1700282a00c85000a0981541203982202503600a0641a40b08c01300f0240d203c28c06832004182804))))) (WS 17 22 0x1607d6072143c0219010d008600c2e02150109888485c22020c8b0582028e01306090b03c381a14090603260082800))))))) (WS 23 24 0x7b00fd1801e80f03c00606400c0d00181800902e00605400c098198120450220290360190680180c82001707b02c2a004c048090f601007b01e16c03400604880402001800)) (WS 18 20 0x801e8507804190606c041a010600c17010540413110485c1101836040d02030e0098301a2a049a006820107800)) (WD 63 (WD 61 (WD 59 (WD 70 (WD 71 (WD 57 (WS 15 13 0x4072811d41d8c1e18306050407080b18141024a0410030802) (WD 73 (WS 17 10 0x5124a0720c47401e850780884041b0a0b0503c201a) (WS 19 26 0x94490e08e100ed001f8043c03074010c8021a0043000854030a00213044240b84401064280b810141c0260304880088400e0381a1002c10041400212802))) (WD 35 (WS 12 2 0x84688e) (WD 35 (WS 12 2 0x84680c) (WD 35 (WS 20 26 0xc8462a88ea007a008780307429086008645806e0306c008680086000854018500084c088480b8441603a0b8320582c1c0260581e1781a028121480e208040d802) (WD 35 (WS 12 2 0x846800) (WD 35 (WD 64 (WS 21 22 0x145100d70460e8470401e8520f042074028320141a00a0c01205a0282a0841400a09855048398220160d80a0651802607812094068690246e006) (WD 37 (WS 12 2 0x84a880) (WD 37 (WS 12 4 0x84a808806804) (WD 37 (WD 57 (WD 74 (WD 75 (WS 15 17 0x189680e422004475076c0e86151828184c3060c0a080e10161024a040c043806) (WS 20 23 0xb0960a8940d8461488ea007a29878008645806e00868008601485a0a84e088480b8441603a0b8320582c1c026018240581e1781a0281213004)) (WS 19 25 0x18942c0e4641180c3c090740d078342180c3201868030c0121400c261984845088060c83014540260904816070540d05816250241a03960032e004)) (WS 14 11 0x2072612888020f108620b081e204880e4023006)) (WD 75 (WD 37 (WS 20 23 0x3484a668460408e18076b007a028780f07402864028680286002854078500284c2a8483984408036028328c026078242781a0c010320086b804) (WD 37 (WS 13 4 0x425223a10c80e) (WD 37 (WS 13 4 0x42541d902080c) (WD 57 (WS 15 17 0x4072312c22004475076c0e86151828184c3060c0a080e10161024a040c043806) (WD 37 (WS 18 25 0x1284aa81c9c8463a23808780c1d1d08602190086802180085406140084c22120b844020c8a82c080a1c02606090a81e0e068e80e280215804) (WD 37 (WS 17 9 0x284a203b401e8106c201a10080403050102806) (WD 37 (WS 12 2 0x84a828) (WD 37 (WS 15 3 0x212a03d081a) (WD 37 (WS 21 25 0x1284a150390721184211d1807a0043c00c1d08410c0086400434002180010a80185000426022120170881303205416070098030480a81e1340d0840381401015804) (WD 37 (WS 16 9 0x284a90760836283030284810380c28082806) (WS 12 2 0x84a88c))))))))))) (WD 57 (WD 74 (WS 20 23 0xa8940b0960d8461488ea007a29878008645806e00868008601485a0a84e088480b8441603a0b8320582c1c026018240581e1781a0281213004) (WS 19 25 0x18942c0e44a118344701878120e8342180c3201868030c0121400c261984845088060c83014540260904816070540d05816250241a03960032e004)) (WS 21 24 0x1503904a2583908c050768c03d11e1e0010c8008680043008e168240ac1204e0442402e110260640a82c0e0130060901503c2681a014080100301401015804))))))) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 18 23 0x2c046181d81078181d01064041a010600415030500413110485c1105834040c84028e009830241c068a8120c040300c82010a800) (WD 57 (WS 19 25 0x160724508c1a2380c3c090741a10c061900c3401860030a8121400c261984803064180a2a013048240b0382a0682c0b128120d01cb0019700212800) (WS 21 25 0x6e0721cc2306623a200f4028780783a01c218050c8028680143000a1500f0a00284c1542402c0d8050641b82c4601301e0903703c3381a0640900e038be0080c800)))))))))) (WD 57 (WS 20 23 0x360722a88c028780f074028640d06c028680286002854078500284c3984404030170288c026010240d81c1181a0d81621012520064a8041a800) (WD 73 (WS 20 24 0x13092620720888cb007a098780c0741083c0086400868008600485a00854060500084c0b84406036008321882c1c026018241881e1981a0281213004) (WS 20 23 0x248922a88c160766007a028780f07402864028680286002854078500284c398440583604834028328c026078241d81a080120b010638042c800)))) (WD 31 (WS 12 2 0x83e828) (WD 31 (WS 15 3 0x20fa03d081a) (WD 31 (WS 13 5 0x83e83b20b901c806) (WD 57 (WD 68 (WS 14 7 0x108841da06a418085c214880e) (WD 72 (WS 17 23 0x1624061108076043c0219010d00860042a06140109888485c22020c8805c2028e0130609070348012200768019b0082800) (WS 17 23 0x1a24061110072043c0219010d00860042a06140109888485c22020c84051c0260c12100707034401620091801a3008a800))) (WS 17 22 0x2c0e4b03e0432141a810d030600c2e02150109888485c22020c8b059002ae01306090b03c181a14090603260082800)))))) (WS 21 24 0x8003d2101f8050c81906a0143403c1800f0b802854014260aa12073088088304601301e090840441081c0740c042058160282281203c061600189200817800)) (WD 61 (WS 23 24 0x8c00f4f601f80303203c06a00c0d00901800902e00605400c098198120450220290360190680180c82001707b02c2a004c048090f601007b01e16c03400604880402001800) (WD 62 (WS 13 3 0x41f10f4826) (WS 19 20 0x800f80419030360a06a020d018180182e010540209844120b8220183602068080c0c0130301a1502468019040207800))))))))))) (WD 66 (WD 30 (WS 12 2 0x83c828) (WD 57 (WS 20 18 0x820721883c49084008640306c00868088480b8442d0305d8281c0262081c0381a208162c814158121a80c4c006) (WS 19 18 0x150390183c3310802190183600868110902e110a01a0083015058120a0e0130a81e070340e032300315804))) (WD 67 (WS 13 4 0x843221102080c) (WD 62 (WD 30 (WS 12 2 0x83c828) (WD 35 (WS 12 2 0x846828) (WD 57 (WD 72 (WD 71 (WD 59 (WS 15 13 0x5076811d01c8c1e18306050407080b18141024a0410030802) (WD 76 (WS 19 20 0x58130581d8281e01864030d06612114220303248055500982412160220b038180682c0b128121601cb0019700217800) (WS 19 20 0xd8130981d83c472e090310780219004340884817088040c86c16018283804c06091b0100d81e070345604898074c006))) (WD 35 (WS 12 2 0x84688e) (WD 35 (WS 12 2 0x84680c) (WD 35 (WS 17 13 0x84618470224200f820864037080e81064082c4013020782034100e) (WD 35 (WS 12 2 0x846800) (WD 35 (WD 77 (WS 22 20 0x4a2681c84612a23a3807c114218008642a01b8008680221200b8440a80e81383202a0b1380260060900a81e09c0682280e02802015804) (WD 59 (WS 21 20 0x4903b0b82699a0e400864960370021a0110900b8442581d0b40c0bb0501c02600c1208207007034208160ac091240403101064806) (WS 19 19 0x581d894230508e2c0e4061900c3419848450880c0c92015540260904816070300d05816250242c03960032e004))) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 17 17 0x1c846104722241010c08641836021a11090b8440418120a3804c381a4c09100381010c004) (WS 17 18 0x1708ca07220430219040d8086844240e0a3804c0824140e0e068502c6812100740019e0085800))))))))) (WS 17 17 0xb090b0390219010d088485c22040c83051c0260c1216070703458161409080326008d800)) (WD 31 (WS 12 2 0x83e828) (WD 31 (WS 16 4 0x83e807c4026081a) (WD 35 (WD 77 (WS 22 19 0x1289a0a81ca3807c06021816884002190008680221200b84404e0c80a02e02a0b1380260060900a81e09c0680c00e05601012800) (WD 59 (WS 16 8 0x9076289a6046283c0836283030284810) (WD 31 (WS 13 5 0x83e83b20b901c806) (WS 17 17 0xb03e1023581c810c8086844242e1102064582c6015700983048581e100d0a04ab0082802)))) (WD 31 (WD 35 (WS 12 2 0x84680c) (WD 35 (WS 22 19 0x140460a81ca3807c060218168840021900306c0021a00884802e110138320280b80a82c4e00980a81e09c0680c00e0a001012802) (WD 35 (WS 12 3 0x846804802) (WD 77 (WS 22 19 0x1409a0a81ca3807c060218168840021900306c0021a00884802e110138320280b80a82c4e00980a81e09c0680c00e05601012800) (WD 59 (WD 35 (WD 37 (WS 23 19 0x1ae1285f4230d20720420790a01f0060430028640050d00aa1201cc2201283600a0640d20b15001300782406903c15006803007032008) (WD 37 (WS 12 4 0x84a808806804) (WD 37 (WS 21 19 0x2fe129ec0e44883c4d843008190040d022048170220060d8080643d82c380130180907b03c0e01a2b0091360384201151006) (WD 37 (WS 21 17 0x3484a340230241d8030798807c0143200a1a055090398440401b0140caa004c078241500d012040640106b804) (WD 37 (WS 13 5 0x84a42320f210c80e) (WD 37 (WS 12 2 0x84a83e) (WD 37 (WS 18 19 0x1284aaa11aa072380f2008602190086822120b844040c8a82c060a1c02606090a81e0e069000e280215804) (WD 37 (WS 18 9 0x284a080f8103c801f0083640098201a060201806) (WD 37 (WS 12 2 0x84a828) (WD 37 (WS 16 4 0x84a807c4026081a) (WD 37 (WS 22 19 0x1284a0f41182a0720820f23807c114218008640021a00884802e1101383202a0b1380260060900a81e09c0682280e02802015804) (WD 37 (WS 15 8 0x509520f881e08365060c0a0c041806) (WS 23 19 0xaa128298230d20720420790a01f0060430028640050d00e61100941b005032069058a8009803c1203481e0a80340180381900406b804))))))))))))) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 19 17 0x400462a07ca81c8043200868110902e110941a0103215058060a0e013018241503c0e068100615804) (WS 22 19 0x450460b41d80689a3f01c80683cf001f00306400c1a0330480520d80f0340020c03f02ca20098090240fc0785101a05a04081004)))) (WS 13 5 0x107641f20b901c806)))))) (WS 17 17 0xb03eb0390219010d088485c22040c8b0581828e01306090b03c381a14090803260082800)))))))) (WS 20 16 0x9007c030641206c0306833048450440583605030600260c01a020141f8120100c420066180414800))))) (WS 21 25 0x10806e078360501a8050d002866014310281800a0b802854014260aa1207308842038030180760a11804c1081c08c0d042058070282281224c061600189200817800))) (WD 33 (WS 12 2 0x842828) (WD 33 (WS 14 7 0x184220d083040a08142022806) (WD 54 (WS 13 3 0x41b1048814) (WD 72 (WD 50 (WD 57 (WD 67 (WS 21 23 0x4a821a080e401064030360081a8020d000856004270441202e088018402d8182f00a07004c4101c0380d104058b50282b0124a80826003065010ca806) (WD 56 (WD 33 (WD 30 (WS 12 2 0x83c828) (WD 76 (WD 65 (WD 78 (WS 16 16 0x509c50828098183c4042285c2852183030284022101c10161814081220060802) (WD 79 (WS 13 3 0x4279138860) (WS 21 23 0x28279b01300f042028320781b00a0d00285601427154120e608807840040180b80a23004c6c0220d80e08c0683602c0581421009290019850082d802))) (WS 21 26 0xba105680980e83801c1900e0d00e8620383000e1702b0a82e8500ac261dc12142088078300cc170e40a31004c150245a0110b4070620342d0163000943601a2000843002)) (WD 59 (WS 15 13 0x50763079010a03918306050407080b18141024a0410030802) (WS 15 12 0x20ed0260c1e1042312020b1010081e102420390030802)))) (WD 44 (WS 19 23 0x9e161303862072010c820240083500868260c44e1509c2608848170884a0c140141c02603048620701c0d188162b02406030c40464806) (WD 30 (WS 12 2 0x83c828) (WD 33 (WS 12 2 0x84280c) (WD 35 (WS 12 2 0x846828) (WD 33 (WD 76 (WS 22 24 0x700260298420281900a0680281800505c00a1580284e2a8120e6044032100130301880a230026078090e00220e00704601a0e0058850120780314c0064a40105b800) (WD 69 (WS 15 12 0x611502604212890106020b08142020103c404a0031002) (WD 64 (WS 22 23 0x129080612228298423801c80a0640281a00a0600141700285600a138aa0483981100c84004c0c0620288c00981e0240e00704601a0e0058850120780314c006) (WD 59 (WS 15 13 0x50761100610a03918306050407080b08125020a030c043806) (WS 21 24 0x2983b17c2282f07844072030320181a00c0c00305c00c2b006138cc0908a04403c200360c8900555002609012044070420341101623c090a60394c00cba804))))) (WD 44 (WS 12 2 0x858828) (WD 44 (WD 33 (WD 33 (WD 76 (WS 22 24 0x7002605b8420281903c06c0281a00a0600141700285600a138aa0483981100c84004c0c0620288c0098e00220e00704601a0e00580b8142140481e00c53001929004) (WD 59 (WD 77 (WD 61 (WS 23 25 0x46007a09b13454026037c2107f05821410c008190060360020680040c00041700042b00084e0440900b81100142004c0320540581c00985401002a01e13403421403814004056004) (WS 24 24 0xbc007a25207620807200206400c06c00206800206000105c00085600084e02204802e0440028400b603007002608201c16a0180820160b481405601212901012f00c064808194806)) (WS 22 24 0x2ea26a520768201c8020640081a00206000417000856002138220480b8110028402d80c1780281c0098060242080700e01a208058560124a40412f00c19202194806)) (WS 21 24 0x2983b11e1082f0b044072030320181a00c0c00305c00c2b006138cc0908a04403c200360c8120515002609012044070540341101623c090a60394c00cba804))) (WS 12 2 0x842800)) (WD 76 (WS 21 25 0x1380981742114c1c0080c80406814c31010180040b80105600827110120b80880903218015380098180489c0221380e0580684e02c3d81206006298018dd00819000) (WD 35 (WS 12 2 0x846858) (WD 35 (WS 12 2 0x84680c) (WD 55 (WD 61 (WD 35 (WS 16 12 0x846807a40981058208608900832082c2020081e101a100e) (WD 35 (WS 12 2 0x846800) (WD 35 (WD 64 (WS 20 23 0x5d88085846048420b8582908620072030640606a03068018560184e3304845044078321802aa8026090240801c1201a08016238121480e52006) (WD 77 (WS 22 24 0x9a268390468c01e8a80980061083f058210218010640181b00206a0041a0008560021381104805c110260320540b0380261500801501e1340684200e0500202b004) (WD 65 (WS 14 7 0x208222688422159052213900c) (WD 59 (WS 16 18 0x70766082108030708072186218543050184c18303028201c201610123810080c30087006) (WS 17 23 0x181d821046880042108160c0e408640835021a010a088485c22040c90055c0260c12060705034181630090c039c00d6004))))) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 20 22 0xc90461e04206858390701308601064410900206a010681c862008560084e1104817044028320802a38026030240601a2b0120980e31008) (WS 18 21 0x170460610868584c218106420240206a041a008560213910480a0c8802ae0098302418068e8122603a6006720108000)))))) (WS 20 24 0xf007a1806e028421e072020641a09002068020600105c008560084e220482e0440603a0903070026060240601c10018060160d814250126c00631004)) (WS 14 5 0x206e4260838208080c)))))) (WD 44 (WS 12 3 0x85882e806) (WD 44 (WS 19 21 0x13858040c844240103402060020b8021580427220485c0880a10024197002a38051c009830121d8120c01938019c4020c800) (WD 33 (WD 33 (WD 76 (WS 22 24 0x7002605b84200a1600a0640f01b00a0680281800505c00a138aa0483981100c84004c0c0620288c0098e00220e00704601a0e00580b8142140481e00c53001929004) (WD 59 (WD 77 (WD 61 (WS 23 25 0x46007a09b134540260774210008580fe0784282180103200c06c0040d00081800082e00084e0440900b81100142004c0320540581c00985401002a01e13403421403814004056004) (WS 24 24 0xbc007a25207600085820807200206400c06c00206800206000105c00084e02204802e0440028400b603007002608201c16a0180820160b481405601212901012f00c064808194806)) (WS 21 23 0x17626a540ec0085882039004190040d401068004270441202e088018402d8180e00a96a05038026018121040708202c2b0124a80826003065010ca806)) (WS 20 23 0x290762f042018580b83c20072030640606a030680184e3304845044048400783203028a8026090240801c1501a08016238121480e520065d804))) (WS 12 2 0x842800)) (WD 55 (WD 78 (WD 76 (WS 20 25 0xa40981806e178420105829070020640406a02068148620104e220482e0440603a05032020287002606024520221301c0e01a130161e81252006448040d002) (WD 59 (WD 61 (WD 65 (WS 16 15 0x2082807a409808420858208608901052084e0832082c2020081e101a100e) (WS 20 25 0x5f082670762e07082072008640106a0086817062178542f8501784c088480b84416830300281c026018242081c0381a2081615812338100580c1880864806)) (WS 22 23 0x2f007a2501d80089c00210882072002190008680021800085c0221200b8440b60c01c0260060902081c16a060208160ba050158121280404b80c06202064806)) (WS 19 24 0x600edd02600c21008582a078041919c480206a020d002138882417044050643a0b040153802606048e8080740f0601a3a0246003b00030e004))) (WS 20 24 0x5a09c3006e1b8421785804064250901806c04068040602b05a1784e440485c0440c03a0c0320302ce00260301e1c01a078143b0129c006710041e000)) (WS 21 24 0x9803705e108020b029070010320101a8040d014862008270881205c0884c038028190400a8e004c060240980e0300682602c1e812290061480186f0080d000))))))))))))) (WD 35 (WS 12 2 0x846828) (WD 76 (WD 79 (WD 59 (WS 20 25 0x2f0760a09e80098010640606c01068060600305c010540104c1104817044118302902838026400221001c0701a100160f81412812178101a80c3600618804) (WS 20 25 0xf0761909e6c098028640d06c028680f0600785c028540284c2a8483984404030170288c02601024360220d81c1181a0d816210120780e520064a8041a800)) (WD 33 (WS 21 23 0x3c1081413cd8098028320781b00a0d00285601427154120e608807840040180b80a23004c6c0220d80e08c0683602c05814210092900192a0082d800) (WD 33 (WS 12 2 0x84280c) (WD 33 (WS 21 23 0x521081413cd8098028320141a0050ac0284e2a8241cc1100f08008030170144600981e0486c0220d80e08c0683602c42012078062900192a0082d800) (WD 33 (WD 33 (WS 21 23 0xb61081413cd8098028320781b00a0d00285601427154120e608807840040180b80a23004c6c0220d80e08c0683602c058142100903c0314800c95004) (WS 12 2 0x842800)) (WS 19 24 0x10084c4278e04c01864120d8061a0b82f0b85a0d0ac1a138cc2422844090655009870110381c150340e058040a1181209018a0019780214800)))))) (WD 55 (WD 30 (WS 12 2 0x83c828) (WD 61 (WD 59 (WD 33 (WS 15 13 0x4042a0ec60f203918306050407080b18141024a0410030802) (WD 33 (WS 12 2 0x84280c) (WD 33 (WS 20 20 0x2f0429507601070820720086800866088480b8442d8305e8281c026018242081c0381a20816158124a8104c00c1880864806) (WD 35 (WS 15 13 0x4046a0ec60f203918306050407080b18141024a0410030802) (WD 71 (WS 15 13 0x408ea0ec60f203918306050407080b18141024a0410030802) (WD 35 (WS 12 2 0x84680c) (WD 35 (WS 16 12 0x846108e807a4098208608900832082c2020081e101a100e) (WD 35 (WS 12 2 0x846800) (WD 77 (WD 35 (WS 21 21 0x1c84608c4d07e23a280f45409800838108218010d0008660442402e110260640a82c0e013006090540400a81e1300d0840381401015804) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 20 21 0xc90460089a2508eec09802070500865e89001068010661104817044038321d82c3802603024760201d81e0701a2b0122800e31008) (WD 33 (WD 33 (WS 18 20 0x38109704602268588e081c11086201c810680419910480e0cb80260c090201c1c06820162e048880e68019f804) (WS 12 2 0x842800)) (WS 20 23 0x4842450460189a0e08e2e0861c072030640606a03068018560184e3304809032a8026090240701c1501a07016230121700e500065e00429000))))) (WS 20 20 0x2f09a9507601070820720086800866088480b8442d8305e8281c026018242081c0381a20816158124a8104c00c1880864806)))))))))) (WS 19 21 0x1a076170790026008381b890010d00219844240b84403064200b020151c0260304880080400f0301a1e02434039900306804)) (WS 20 20 0xf807a1806e040701c0721a8900c06c0206802066220482e0440603a08830700260581c110180581608814250126c00631004))) (WS 14 5 0x206e4260838208080c)))))) (WS 21 21 0x110072008322142400a0d80206a008340021580109c110480b8220061000306c22834220160e0098010484401e0380d0ac048b90117e806)) (WD 55 (WD 30 (WS 12 2 0x83c828) (WD 57 (WD 76 (WS 20 20 0x980982806e028640f06c028682a848398440a03a060301d8288c0264c0221081c1181a108160381422812580064900417800) (WD 67 (WS 21 20 0x490433341ca580dc00864018360021a0110900b8442581d0b40c0bb0501c0261040e00e0684102c2c8140ac091240403101064806) (WD 61 (WD 35 (WS 12 2 0x846828) (WD 59 (WD 77 (WD 64 (WD 71 (WS 15 13 0x408ea0ed01c8c1e18306050407080b18141024a0410030802) (WD 35 (WS 12 2 0x84688e) (WD 35 (WS 12 2 0x84680c) (WD 35 (WS 16 12 0x846108e807a2086409808900832082c2020081e101a100e) (WD 35 (WS 12 2 0x846800) (WD 35 (WS 20 19 0x858461188e5d8800d89a3b08620072030641206c0306833048450440a832a80260801c1501a08016238121d80e52006) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 21 20 0x820230f8238621000d89a4a043490260060c8858900903600c1a06609045044054190920b15004c920201240f054068a00244a00e) (WS 17 17 0xb846144702269210c08643c480c1b010d088481c14700987034901224076801990080800))))))))) (WS 21 20 0x1e84005026a380f4450862a04c0820f0010c80306c00434022120170881383205416070098540400a81e1380d08a0381401052804)) (WS 20 19 0x2e09a92076820720086400868088480b8442d0305d8281c026018242081c0381a2081615812490104b00c1880864806)) (WS 18 20 0x5c1db0098260f008645e240086822120b844040c8602c300a9c02606091802018078201a38048b80eb80187804))) (WS 21 19 0x4201e8540e42006e0103205e240180d802068110240b8110100740983038013022070260300881603c0a094048d800c31004)))) (WS 22 18 0x8b01c80103c0081910d0900301b0020680881202e0440120d8448340080c08b02c1c00988b01e038068560122f0022fe006))) (WS 21 19 0x4201b8050c80f06c014340aa1207308842038030180760a11804c1081c08c0d0420580702822812260061600189200817800))) (WD 76 (WS 18 20 0xa0260a890021a008660218888482e1100840060c8082870098182450088501c0e06850160a048180c4c010d000) (WD 55 (WD 44 (WS 14 4 0x216206a417885a) (WD 35 (WS 12 2 0x846828) (WD 44 (WS 12 2 0x858828) (WD 30 (WS 12 2 0x83c828) (WD 50 (WD 67 (WS 20 21 0xa508601064150900606c0206a01068008560084e11048170440184023834128302b028380260701a12014528105580c7a0062b004) (WD 61 (WD 78 (WD 63 (WD 35 (WD 77 (WD 44 (WS 12 2 0x858846) (WD 44 (WS 12 3 0x85882e806) (WD 44 (WS 18 20 0x60160e89a5c118106454240206a041a008560213910485c1101840440c9402e500a380260c090701aac0123800) (WD 57 (WS 18 22 0xc01c80858162697046801e8106484240606c081a810680213910485c1101840140c9402ee0098c01c2c068c016ac0123800) (WD 65 (WS 21 24 0x268410a81c8270b0128468c03d108218010c80183c018360041a8010d02685209c270221201708814040098190280b8150581c0260540f09a0684201c15804) (WS 21 24 0x18410a81c8281351807a21043002190060d80106a00434002150030a00084c0442402e110260642102e054160700981503c2681a1080705c0182b00812800)))))) (WD 31 (WS 12 2 0x83e828) (WD 31 (WS 15 3 0x20fa03d081a) (WD 59 (WS 16 8 0x9076289a6046283c0836283030284810) (WD 57 (WD 58 (WS 18 23 0x5074781c8e04618270086448240106a021a0305c0a14888482e1100840040c8a02e200a9c02606090781c0a06878169e0112002) (WS 17 22 0x60e9007204321a24020d40868042a06140109888485c22020ca0055c0260c12100703034401620091801b8008a802)) (WD 31 (WS 13 5 0x83e83b20b901c806) (WS 18 21 0x1483eb01c8304604190206a041a008560213910485c11018400a0c8b02c040a380260c090b01e1c0685012ac0105002))))))) (WD 35 (WS 12 2 0x84680c) (WD 33 (WD 44 (WS 12 2 0x858842) (WD 44 (WS 12 3 0x85882e806) (WD 44 (WS 21 24 0x14c2c048109100fc0606403034018180060b80185600c27198121140880784006c191700a2a004c1202422011044070540341101623c0929801a0400847802) (WD 35 (WD 57 (WS 18 22 0xc01c85846021617042801e8106484240606c081a810680213910485c1101840140c9402ee0098c01c2c068c016ac0123800) (WS 22 23 0x5407209a118008588c01e8840860041900606c0081a8010680021381104805c110018400980c83f02e0540b0380260540784d01a1080382b0060ac01023800)) (WD 35 (WS 12 2 0x846800) (WD 35 (WS 12 3 0x84684283c) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 12 3 0x84684282e) (WD 57 (WS 18 21 0x260725c11808580c108106452240206a041a0084e4412018400a0c8802ae0098302426070601a260585012980119800) (WD 59 (WD 73 (WS 17 11 0xa24940e41042803d042185078083614160a0784034080e) (WS 20 24 0x3a892270762e04601058188428407e020640406a020680104e2204803040008360a034050327002606024420221081c0e01a1081613810908043a802)) (WS 23 22 0xa83b1a40720e608c00a16010c2144807a00a0c80281a80283400284e0aa09001e10011c1b00c8320c805c1a40b08c01300f0240d203c2b0068054070d7004))))))))))) (WD 33 (WS 12 2 0x84280c) (WD 44 (WD 65 (WD 57 (WD 59 (WD 33 (WS 14 10 0x210a07681c889020c10282070816404100c) (WD 33 (WD 33 (WS 18 23 0x1c0422c1da40720227008644e240306c021a008600217088482e1100840020c0402870098901c0e068901616040700c280215804) (WS 12 2 0x842800)) (WS 18 23 0x1842301db2072041917890181b0206a041a008560213910485c11008301c0a3802632070701a32058501218040900c98011b000))) (WS 13 6 0x20ed08284e21710a480e)) (WD 35 (WS 21 23 0x7a118a80e430058f003d198218020c80206a008340021580109c110480b8220061000a068210320a8160e0098060481501e2180d0cc038560081e800) (WD 35 (WS 12 2 0x846800) (WD 35 (WD 37 (WS 20 20 0x4084a7e046070829007a018641f8900306a0186802856038520284e198482284404040040360583254026048241c81a1e008) (WD 37 (WS 12 4 0x84a808806804) (WD 37 (WS 12 2 0x84a890) (WD 37 (WS 18 24 0x42129a8461420b007e401e80864041a808680615828520613888482e11020400a0c9c02606091802218070581a18058400c280215804) (WD 37 (WS 13 4 0x425216210c80e) (WD 37 (WS 21 23 0x841281408c2a072238414601e8010c80106a00434048158470a41204e0442402e110250801303205416070098030480a81e1340d0940301401015804) (WD 37 (WS 19 23 0x8e129bc2354072370b0f421808320206a020d0021580427110482e0880610014191502c10054e009818121501e0c0347a038a0042b004) (WD 37 (WS 16 17 0x104a2082407e807a089008561052084e084008322022081c101a0816100c08080806) (WD 37 (WS 12 2 0x84a828) (WD 37 (WS 15 3 0x212a03d081a) (WD 37 (WS 22 23 0x2384a0de118540720fc1623007a210218010640081a8010680021580084e04412017044006100260320540b03802600c0901501e1340684200e0500202b004) (WD 37 (WS 14 9 0x84a8208856414884e210100c2020806) (WS 20 20 0x1984a3d846070829007a018641f8900306a0186802856038520284e2284404040040360583254026048241c81a1e00840804))))))))))))) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 19 22 0x110232a07236105a01e804320106a010d01c1586c290704e110902e1103c200b034100642a0b0e013018241503c42068780615804) (WS 22 23 0x730463701c82e8589a01e8290860141900a06a0141a00285600a1385504801e100148360320c83702c4600980f0240dc0787001a0640481480e2f801019000))))))) (WD 31 (WS 12 2 0x83e828) (WD 31 (WS 15 3 0x20fa03d081a) (WD 35 (WS 19 22 0x382303082130b1201e89843008640b1200c1b0083500868010a80614004260884817088180c8e0130c81a050242603898020d800) (WD 35 (WS 12 2 0x846800) (WD 35 (WD 57 (WS 17 21 0x1407268230227010c8a89004340218010b888485c22021002064802ae01306090a038281a280b0a04830193004) (WD 31 (WD 37 (WS 20 21 0x6b84a0c03ed20460f08210058b007a02864348900506a0286802854078500284c2a8483984408036028328c026078242781a32008) (WD 37 (WS 12 4 0x84a808806804) (WD 37 (WS 12 2 0x84a890) (WD 37 (WS 18 24 0x40128383e68118308204162c07e02190106a021a0085406140084c22120b844020d8083270098182458088581c0e0685816280215804) (WD 37 (WS 13 4 0x425216210c80e) (WD 37 (WS 12 2 0x84a83e) (WD 37 (WS 18 24 0x4a12aa0727211830823a161d08602190106a021a0085406140084c22120b844020c8a82c080a1c02606090a81e0e068e80e280215804) (WD 37 (WS 17 8 0x1425080f820b1007a041b0806850102806) (WD 37 (WS 12 2 0x84a828) (WD 37 (WS 15 3 0x212a03d081a) (WD 37 (WS 21 24 0x94250a81c83908c030821082c4601e88410c00864008350021a0010a80185000426022120170881303205416070098030480a81e1340d0840381401015804) (WD 37 (WS 15 8 0x509520f881e08365060c0a0c041806) (WS 20 21 0x2a84a0c03e768460f082b007a028641003c348900506a0286802854078500284c3984408036028328c026078242781a320086b804))))))))))))) (WS 18 21 0x1483eb01c8504604190206a041a008560213910485c11018400a0c8b02c200ab80260c090b01e1806850120c0326004))) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 19 23 0x13011860411807e040c8101a81034020540c0a00813110242e0440d068080ca0015700260c04830088180e0601a0602c5a049fc0216800) (WD 73 (WD 57 (WS 17 22 0x240e4b8460841021912120106a043402141109008400819040a3804c1824240e0e068902c301208060801bd008c002) (WS 21 24 0x500390322487308c0f0821082c5801e81810c028640283500a1a0050a807850014260aa1201b06c02832140162300980f0482801e1ec0d0320480c01c5f004)) (WS 20 21 0x3189267846130820f058c007a048640906a0486802854098500284c4c848020400983606832fc0260d8243781a16812ab00448000)))))))))) (WD 65 (WD 44 (WS 12 3 0x85882e806) (WD 44 (WS 19 23 0x52161484100864b00dc041a804340a856290a42a13844240b84416080580e85c190582c2a050700980c120581e070340a048980202800) (WD 59 (WD 57 (WD 33 (WS 14 10 0x210a07281d889020c10282070816404100c) (WD 33 (WD 33 (WS 18 23 0x37842e81c8a0760216010648e240206a041a0084e441217044061002832040a380260c090e81c1c068e81614040800c50022b004) (WS 12 2 0x842800)) (WS 18 23 0x4842981c8385830208106452240606c081a8106818148384e4412170440a0c81028e0098981c1c068981614048900c98011b000))) (WS 20 23 0x2a0720f8583d082f007a33086008640106a008681e8520f84e088480b8441004002834108320a82c1c026018240a81e2181a1980e0680c15804)) (WS 13 6 0x20ed08284e21710a480e)))) (WD 35 (WD 57 (WS 19 24 0x80e42211818416007a2810c021905c480306c020d4021a0042a0185001098221205c22078321405c70098080e0f81a0202c28038ac0212800) (WS 21 24 0x15039050118061051807a21043002190060d80106a00434002150030a00084c0442402e110260642102e054160700981503c2681a1080705c0182b00812800)) (WD 35 (WS 12 2 0x846800) (WD 35 (WD 31 (WS 12 2 0x83e828) (WD 31 (WS 15 3 0x20fa03d081a) (WD 64 (WS 17 21 0x12880e0230c20a00f40864101e1224020d40868042a06140109888485c22040d81065c0260c121606860242006) (WD 70 (WD 57 (WS 17 21 0x1407268230227010c8a89004340218010b888485c22021002064802ae01306090a038281a280b0a04830193004) (WD 31 (WD 37 (WS 12 2 0x84a880) (WD 37 (WS 12 4 0x84a808806804) (WD 37 (WS 12 2 0x84a890) (WD 37 (WS 20 21 0x3484a0c03e768460f082b007a028641003c0506a0286802854078500284c2a8483984408036028328c026078242781a320086b804) (WD 37 (WS 13 5 0x84a423421907880e) (WD 37 (WS 12 2 0x84a83e) (WD 37 (WS 18 24 0x4a12aa072ac11830827421808643a0f0106a021a0085406140084c22120b844020c8a82c080a1c02606090a81e0e068e80e280215804) (WD 37 (WS 17 8 0x1425080fa00f4103c041b0806830101806) (WD 37 (WS 12 2 0x84a828) (WD 37 (WS 15 3 0x212a03d081a) (WD 37 (WS 21 24 0x94250a81c87b08c030828c03d108218010c82103c008350021a0010a80185000426022120170881303205416070098030480a81e1340d0840381401015804) (WD 37 (WS 15 8 0x509520f881e08365060c0a0c041806) (WS 12 2 0x84a88c))))))))))))) (WS 18 21 0x1483eb01c8504604190206a041a008560213910485c11018400a0c8b02c040a380260c090b01e1c06850120c0326004))) (WS 17 21 0x888c4c230c20a00f40864101e1224020d40868042a061401098b844081b020cb804c18242c0d0c048400d2804))))) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 19 23 0x13011860411807e040c8101a81034020540c0a00813110242e0440d068080c84014700260c04830088180e0e01a0602c5a049fc0216800) (WD 73 (WD 59 (WD 69 (WD 77 (WS 19 22 0x404d0b84606105c01e8c0430086415120041a8043400854030a0021304424088321405c700980c121181a1801c08028ac0212800) (WD 57 (WS 17 24 0xc03902268a0ecb8461841021917120106a04340215030a0084c44240c0a3804c1824300e0e068c02c281214080a0326008d800) (WS 16 12 0xe072189a508a40763892807a10361830382c381e101a2010))) (WS 20 22 0x6a88a18076398460f082b007a028640403c348900506a0286802854078500284c2a84808036028328c026078242781a0c010320086b804)) (WS 17 21 0x907624492e118210408641c1e041a810d0085044240210020641028e0130609070347812240750019c0086800)) (WS 17 22 0x10124b8460841501f900f408640835021a010a088480420020d82065c0260c12280885038481a140b0a04a6008a800))))))))))))) (WS 21 23 0x5401fb400f402064020350081a0020ac0104e110240b8110060800d83601c1a0140c82a05c2a02c38013018091500402a01e2100d014020ac00805000)) (WS 20 24 0x2989ca007a008640606e2909800868008601485a0a8560a84e088480b8440b0400183a0b8320582c1c02601824148200581e1781a028121580402802)) (WD 62 (WS 13 3 0x41f10f4826) (WD 69 (WD 33 (WD 44 (WS 12 2 0x858842) (WD 44 (WS 12 3 0x85882e806) (WD 44 (WS 22 20 0x7a16004042a801f00606404c240060680181800305c0061580184e1981208a04401e100070360360c8120240d60485e00633201048800) (WD 65 (WD 80 (WS 20 24 0x380a0020820105807042e007c020640c06c02068020600105c010520104e220482e0440304003834010301c0220701c0701618812480063d80412800) (WD 81 (WS 20 24 0x620a2a80a06308200858348420308a7007c010640606c01068010603185c318520084e11048170440184026834008301502c540201501e860062b004) (WD 82 (WS 13 3 0x4291144860) (WS 19 24 0x814860280e0410805828084081906036020681c0a42013910242e044140802e0d030190302ce004c30080180f0e01a270255001a14020d800)))) (WS 21 22 0x5a1055007c048320a41b0120d0090600242e0241502d0a00904c4c82433c1101c06c0b8300bc175400980d0482a01a2f40937601a490084a000))))) (WD 33 (WS 12 2 0x84280c) (WD 33 (WS 22 21 0x3f842a801f0120640481a0120600241700485601213932048678110168400700d8170300080baa00260d80905401a2f40498e0069240107d800) (WD 80 (WS 21 23 0x1c0283800f8040640c0360101a0080c00205c0082b004138880905c044028200020d80b068030301c0110380701c02c3101205806228018f600825000) (WD 33 (WD 33 (WS 12 2 0x84288a) (WS 12 2 0x842800)) (WD 81 (WD 65 (WD 83 (WS 21 23 0x48c2980614403042fc05011e22aa00f8030640903600c1a0060c00305c198241141104306c0f034224180fc0b1f80403f01e20c0a246040af01881004) (WS 13 6 0x214d08285121710a480e)) (WS 21 22 0x5a1055007c048320a41b0120d0090600242e0241502d0a00904c4c82433c1101c06c0b8300bc175400980d0482a01a2f40937601a490084a000)) (WS 20 21 0x150a209042030641206c03068030600905a060560604e33048450440383602032a80261501a010141f8120200c42006618041e800))))))) (WS 21 21 0x5a08ae003e030190900d80c06806030018170060ac0304e660244501101e0800f83604c1a0240c38004c3801a3f0090140325c00d86004))))) (WD 62 (WD 63 (WD 57 (WS 17 17 0x1607204322c24010d088485c22040c83051c0260c1216070703458161409080326008d800) (WD 31 (WS 12 2 0x83e828) (WD 31 (WS 16 4 0x83e807c4026081a) (WD 31 (WD 35 (WD 66 (WS 14 8 0x621084620f083420c10282052006) (WD 59 (WD 73 (WS 18 11 0x2892022101846281ca007c0a0f008360a0b100260a078201a) (WS 19 20 0x25124141d874234007e010c8021a044240b84402064280b860151c0260304880088400e0201a1002c0a041400212802)) (WS 13 5 0x107641f20b901c806))) (WD 66 (WS 19 18 0xc04224072010c806240183600868110902e110941a0083012058120a0e0130901e0703408032000315804) (WD 35 (WS 12 2 0x84680c) (WD 35 (WS 21 18 0x2308c1b084150397a01f0010c80306c0043402212017088028340881902a0b22004c0a81e1100d0080302b00810000) (WD 35 (WS 12 2 0x846800) (WD 35 (WD 67 (WS 13 4 0x843221102080c) (WD 37 (WS 21 16 0x35c253601180907d8807c014320180f06912002868154240e61101006c05032a801301e0905403432008) (WD 37 (WS 12 4 0x84a808806804) (WD 37 (WS 12 2 0x84a890) (WD 37 (WS 19 20 0x2509410218e4230483e800fc0219004340884817088040c80c141c0260304880088400e0381a1002c08038500415804) (WD 37 (WS 13 5 0x84a843211907880e) (WD 37 (WS 12 2 0x84a83e) (WD 37 (WS 18 19 0x1284a8021aa846a81c80864380f0086822120b844040c8a82c060a1c02606090a81e0e069000e280215804) (WD 37 (WS 18 9 0x284a080fa007c040f0083640098201a060201806) (WD 37 (WS 12 2 0x84a828) (WD 37 (WS 16 4 0x84a807c4026081a) (WD 37 (WS 22 19 0x1284a1142183d0460a81ca3807c0021902083c0021a00884802e1101383202a0b1380260060900a81e09c0682280e02802015804) (WD 37 (WS 15 8 0x509520f881e08365060c0a0c041806) (WS 21 16 0x154251b21180907d8807c014320180f069120028681cc220200d80a0655002603c120a8068640106b804)))))))))))))) (WD 35 (WS 12 2 0x846806) (WD 35 (WS 19 17 0x400462a07ca81c8043200868110902e110941a0103215058060a0e013018241503c0e068100615804) (WS 23 18 0x228230f00728e00f800c1900183403304802806c01a0d00301901c02e078058b800980481203c01e0b80340060483fc02001800))))))))) (WS 17 17 0xb03eb0390219010d088485c22040c8b0581828e01306090b03c381a14090803260082800))))) (WS 23 19 0x7801fa3803e0030640060d00cc1202282201403600d0680180c80e01703c02c5c004c0240907801003c01e0b80340060483fc02001800)) (WS 20 16 0x9007c030641206c0306833048450440583605030600260c01a020141f8120100c420067600414802))))))) (WS 14 5 0x206e4260838208080c))))))))
  h (by decide +kernel)
theorem kLL
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ni:0<g->i<=e)
 (limit:g=8->8<=r->w<=r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0<=cr)
 (cre:0<g->e=1->0<a->i=0->v=0->1<=cr)
 (markn:0<=mark)
 (ma1:b=1->k=6->r=7->w=13->g=8->a=4->1<=mark)
 (fct:a+M=2*fer+sy)
 (ferLo:-i<=fer)
 (ferPar:fer%2=e)
 (ferHi:fer<=r)
 (syLo:0<=sy)
 (syHi:sy<=1)
 (sy0:fer<r->0<g->e=0->r<2*g->sy=0)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)<=ch)
 (contact2:M-(M-w)%2<=ch) :
 0<=21*k+7*r-3*e-18*w+80*i-43*b-20*v+3*a-3*(a%2)+7*(g-g%16)+23*cr+17*mark+ch:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=r:=by clear * - rn;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f10:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f11:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f12:0<=g:=by clear * - g0;omega
  have f13:0<=(-g):=by clear * - g0;omega
  have f14:0<=i+r+(-w):=by clear * - wi;omega
  have f15:0<=M+i:=by clear * - mr;omega
  have f16:0<=cr:=by clear * - crn;omega
  have f17:0<=mark:=by clear * - markn;omega
  have f18:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f19:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f20:0<=fer+i:=by clear * - ferLo;omega
  have f21:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f22:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f23:0<=(-fer)+r:=by clear * - ferHi;omega
  have f24:0<=sy:=by clear * - syLo;omega
  have f25:0<=1+(-sy):=by clear * - syHi;omega
  have f26:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f27:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f28:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f29:(0<=(-2)*(((r-fer)/2)/2)+(-M)+a+ch+(-fer)+g+(-w)\/0<=a+ch+e+(-2)*r):=by clear * - contact1;omega
  have f30:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f31:0<=(-1)+(-6)*(a/2)+(-112)*(g/16)+(43)*b+(-ch)+(-23)*cr+(3)*e+(-80)*i+(-21)*k+(-17)*mark+(-7)*r+(20)*v+(18)*w:=by clear * - bad g0;omega
  have f32:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f33:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f34:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f35:(0<=(-1)+(-((r-fer)/2))\/0<=((r-fer)/2)):=by clear * -;omega
  have f36:(0<=(-1)+(-(((r-fer)/2)/2))\/0<=(((r-fer)/2)/2)):=by clear * -;omega
  have f37:(0<=(-1)+(-((M-w)/2))\/0<=((M-w)/2)):=by clear * -;omega
  have f38:(0<=(-1)+(-(fer/2))\/0<=(fer/2)):=by clear * -;omega
  have f39:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f40:(0<=(-((r-e)/2))+b+(-e)+(-3)*i+(-k)+(2)*v+w\/0<=(-1)+((r-e)/2)+(-b)+e+(3)*i+k+(-2)*v+(-w)):=by clear * -;omega
  exact oI (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf ((r-fer)/2))) (.branch 3 (.leaf (((r-fer)/2)/2)) (.branch 4 (.leaf (fer/2)) (.leaf (g/8))))) (.branch 8 (.branch 6 (.leaf M) (.branch 7 (.leaf ((M-w)/2)) (.leaf (g/16)))) (.branch 9 (.leaf ((r-e)/2)) (.branch 10 (.leaf a) (.leaf b))))) (.branch 17 (.branch 14 (.branch 12 (.leaf ch) (.branch 13 (.leaf cr) (.leaf e))) (.branch 15 (.leaf fer) (.branch 16 (.leaf g) (.leaf i)))) (.branch 20 (.branch 18 (.leaf k) (.branch 19 (.leaf mark) (.leaf r))) (.branch 21 (.leaf sy) (.branch 22 (.leaf v) (.leaf w)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨f38,⟨f39,f40⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f12:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f15:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f19:0<=(-8)+g:=by clear * - ge gd;omega
  have f20:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f21:0<=(-z):=by clear * - zz;omega
  have f22:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f23:0<=(-g)+r:=by clear * - far;omega
  have f24:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have f25:0<=i+(2)*r+(-w):=by clear * - far;omega
  have f26:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f27:0<=M+i:=by clear * - mr;omega
  have f28:0<=cr:=by clear * - crn;omega
  have f29:0<=mark:=by clear * - markn;omega
  have f30:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f31:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f32:0<=fer+i:=by clear * - ferLo;omega
  have f33:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f34:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f35:0<=sy:=by clear * - syLo;omega
  have f36:0<=1+(-sy):=by clear * - syHi;omega
  have f37:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear * - sy0;first|omega|(by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f38:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f39:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f40:0<=((r-fer)/2)+(-2)*(((r-fer)/2)/2):=by clear * -;omega
  have f41:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f42:(0<=(-2)*(((r-fer)/2)/2)+(-M)+a+ch+(-fer)+g+(-w)\/0<=a+ch+e+(-2)*r):=by clear * - contact1;omega
  have f43:0<=(-1)+(-6)*(a/2)+(-112)*(g/16)+(43)*b+(-ch)+(-23)*cr+(3)*e+(-80)*i+(-21)*k+(-17)*mark+(-7)*r+(20)*v+(18)*w:=by clear * - bad ge;omega
  have f44:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f45:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f46:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f47:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f48:(0<=11+(-w)\/0<=(-12)+w):=by clear * -;omega
  have f49:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f50:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f51:(0<=(-(fer/2))\/0<=(-1)+(fer/2)):=by clear * -;omega
  have f52:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have f53:(0<=(-fer)\/0<=(-1)+fer):=by clear * -;omega
  have f54:(0<=1+(-(((r-fer)/2)/2))\/0<=(-2)+(((r-fer)/2)/2)):=by clear * -;omega
  have f55:(0<=4+(-((r-fer)/2))\/0<=(-5)+((r-fer)/2)):=by clear * -;omega
  have f56:(0<=3+(-ch)\/0<=(-4)+ch):=by clear * -;omega
  have f57:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f58:(0<=2+(-((r-fer)/2))\/0<=(-3)+((r-fer)/2)):=by clear * -;omega
  have f59:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f60:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f61:(0<=1+(-(fer/2))\/0<=(-2)+(fer/2)):=by clear * -;omega
  have f62:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f63:(0<=(-1)+(-((r-fer)/2))+(-(fer/2))+((r-e)/2)\/0<=((r-fer)/2)+(fer/2)+(-((r-e)/2))):=by clear * -;omega
  have f64:(0<=11+(-a)\/0<=(-12)+a):=by clear * -;omega
  have f65:(0<=2+(-(fer/2))\/0<=(-3)+(fer/2)):=by clear * -;omega
  exact oJ (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (a/2)) (.branch 2 (.leaf ((r-fer)/2)) (.leaf (((r-fer)/2)/2)))) (.branch 4 (.leaf (fer/2)) (.branch 5 (.leaf (g/8)) (.leaf M)))) (.branch 9 (.branch 7 (.leaf (g/16)) (.branch 8 (.leaf ((r-e)/2)) (.leaf (u/2)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf ch))))) (.branch 18 (.branch 15 (.branch 13 (.leaf cr) (.branch 14 (.leaf e) (.leaf fer))) (.branch 16 (.leaf g) (.branch 17 (.leaf i) (.leaf k)))) (.branch 21 (.branch 19 (.leaf mark) (.branch 20 (.leaf r) (.leaf sy))) (.branch 23 (.branch 22 (.leaf u) (.leaf v)) (.branch 24 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f33,f34⟩,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩,⟨⟨⟨f41,f42⟩,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩⟩,⟨⟨⟨⟨f49,f50⟩,⟨f51,f52⟩⟩,⟨⟨f53,f54⟩,⟨f55,f56⟩⟩⟩,⟨⟨⟨f57,f58⟩,⟨f59,f60⟩⟩,⟨⟨f61,f62⟩,⟨f63,⟨f64,f65⟩⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=r:=by clear * - rn;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f11:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f12:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f13:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f14:0<=(-8)+g:=by clear * - ge gd;omega
  have f15:0<=(-u):=by clear * - near;omega
  have f16:0<=M+i:=by clear * - mr;omega
  have f17:0<=cr:=by clear * - crn;omega
  have f18:0<=mark:=by clear * - markn;omega
  have f19:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f20:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f21:0<=(-1)+(-6)*(a/2)+(-112)*(g/16)+(43)*b+(-ch)+(-23)*cr+(3)*e+(-80)*i+(-21)*k+(-17)*mark+(-7)*r+(20)*v+(18)*w:=by clear * - bad ge;omega
  have f22:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f23:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f24:(0<=(-1)+(-((M-w)/2))\/0<=((M-w)/2)):=by clear * -;omega
  have f25:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  exact oK (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf (g/8))) (.branch 3 (.leaf M) (.branch 4 (.leaf ((M-w)/2)) (.leaf (g/16))))) (.branch 7 (.branch 6 (.leaf ((r-e)/2)) (.leaf a)) (.branch 8 (.leaf b) (.branch 9 (.leaf ch) (.leaf cr))))) (.branch 15 (.branch 12 (.branch 11 (.leaf e) (.leaf g)) (.branch 13 (.leaf i) (.branch 14 (.leaf k) (.leaf mark)))) (.branch 17 (.branch 16 (.leaf r) (.leaf u)) (.branch 18 (.leaf v) (.branch 19 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=1+(-e):=by clear * - eu;omega
  have f7:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f8:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(-8)*(g/8)+g:=by clear * - gd;omega
  have f13:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f16:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f19:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f20:0<=(-8)+g:=by clear * - ge gd;omega
  have f21:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f22:0<=(-z):=by clear * - zz;omega
  have f23:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f24:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f25:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f26:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f27:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f28:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f29:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f30:(0<=(-g)\/0<=e+(-i)):=by clear * - ni;first|omega|(by_contra! tmp;have a0:=ni (by omega);omega)
  have f31:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f32:0<=M+i:=by clear * - mr;omega
  have f33:(0<=(-g)\/(0<=2+(-r)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-2)+a\/((0<=(-1)+i\/0<=(-1)+(-i))\/0<=(-2)+M)))))):=by clear * - mo;first|omega|(by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f34:0<=cr:=by clear * - crn;omega
  have f35:(0<=(-g)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=(-1)+(-v)\/(0<=(-1)+v\/0<=(-1)+cr)))))))):=by clear * - cre;first|omega|(by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f36:0<=mark:=by clear * - markn;omega
  have f37:(0<=(-b)\/(0<=(-2)+b\/(0<=5+(-k)\/(0<=(-7)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=12+(-w)\/(0<=(-14)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=3+(-a)\/(0<=(-5)+a\/0<=(-1)+mark)))))))))))):=by clear * - ma1;first|omega|(by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f38:0<=M+a+(-2)*fer+(-sy):=by clear * - fct;omega
  have f39:0<=(-M)+(-a)+(2)*fer+sy:=by clear * - fct;omega
  have f40:0<=(-2)*(fer/2)+(-e)+fer:=by clear * - ferPar;omega
  have f41:0<=(2)*(fer/2)+e+(-fer):=by clear * - ferPar;omega
  have f42:0<=sy:=by clear * - syLo;omega
  have f43:0<=1+(-sy):=by clear * - syHi;omega
  have f44:(0<=fer+(-r)\/(0<=(-g)\/(0<=(-1)+e\/(0<=(-1)+(-e)\/(0<=(-2)*g+r\/0<=(-sy)))))):=by clear * - sy0;first|omega|(by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f45:0<=(-2)*((r-fer)/2)+(-fer)+r:=by clear * -;omega
  have f46:0<=1+(2)*((r-fer)/2)+fer+(-r):=by clear * -;omega
  have f47:0<=((r-fer)/2)+(-2)*(((r-fer)/2)/2):=by clear * -;omega
  have f48:0<=1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2):=by clear * -;omega
  have f49:0<=1+(-M)+(2)*((M-w)/2)+w:=by clear * -;omega
  have f50:(0<=(-2)*(((r-fer)/2)/2)+(-M)+a+ch+(-fer)+g+(-w)\/0<=a+ch+e+(-2)*r):=by clear * - contact1;omega
  have f51:0<=(-2)*((M-w)/2)+ch+(-w):=by clear * - contact2;omega
  have f52:0<=(-1)+(-6)*(a/2)+(-112)*(g/16)+(43)*b+(-ch)+(-23)*cr+(3)*e+(-80)*i+(-21)*k+(-17)*mark+(-7)*r+(20)*v+(18)*w:=by clear * - bad ge;omega
  have f53:(0<=(-(((r-fer)/2)/2))\/0<=(-1)+(((r-fer)/2)/2)):=by clear * -;omega
  have f54:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f55:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have f56:(0<=(-4)+(-((M-w)/2))\/0<=3+((M-w)/2)):=by clear * -;omega
  have f57:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f58:(0<=1+(-(fer/2))\/0<=(-2)+(fer/2)):=by clear * -;omega
  have f59:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f60:(0<=(-((r-fer)/2))\/0<=(-1)+((r-fer)/2)):=by clear * -;omega
  have f61:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f62:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f63:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  have f64:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f65:(0<=(-(fer/2))\/0<=(-1)+(fer/2)):=by clear * -;omega
  have f66:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have f67:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f68:(0<=2+(-(fer/2))\/0<=(-3)+(fer/2)):=by clear * -;omega
  have f69:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f70:(0<=(-mark)\/0<=(-1)+mark):=by clear * -;omega
  have f71:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f72:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have f73:(0<=6+(-k)\/0<=(-7)+k):=by clear * -;omega
  have f74:(0<=(-sy)\/0<=(-1)+sy):=by clear * -;omega
  have f75:(0<=8+(-M)\/0<=(-9)+M):=by clear * -;omega
  have f76:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f77:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have f78:(0<=3+(-((r-fer)/2))\/0<=(-4)+((r-fer)/2)):=by clear * -;omega
  have f79:(0<=1+(-(((r-fer)/2)/2))\/0<=(-2)+(((r-fer)/2)/2)):=by clear * -;omega
  have f80:(0<=3+(-(u/2))\/0<=(-4)+(u/2)):=by clear * -;omega
  have f81:(0<=7+(-((r-fer)/2))\/0<=(-8)+((r-fer)/2)):=by clear * -;omega
  have f82:(0<=3+(-(((r-fer)/2)/2))\/0<=(-4)+(((r-fer)/2)/2)):=by clear * -;omega
  have f83:(0<=7+(-((r-e)/2))\/0<=(-8)+((r-e)/2)):=by clear * -;omega
  exact oL (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (a/2)) (.branch 2 (.leaf ((r-fer)/2)) (.leaf (((r-fer)/2)/2)))) (.branch 4 (.leaf (fer/2)) (.branch 5 (.leaf (g/8)) (.leaf M)))) (.branch 9 (.branch 7 (.leaf ((M-w)/2)) (.branch 8 (.leaf (g/16)) (.leaf ((r-e)/2)))) (.branch 11 (.branch 10 (.leaf ((e-u)/4)) (.leaf (u/2))) (.branch 12 (.leaf a) (.leaf b))))) (.branch 20 (.branch 16 (.branch 14 (.leaf ch) (.branch 15 (.leaf cr) (.leaf e))) (.branch 18 (.branch 17 (.leaf fer) (.leaf g)) (.branch 19 (.leaf i) (.leaf k)))) (.branch 23 (.branch 21 (.leaf mark) (.branch 22 (.leaf r) (.leaf sy))) (.branch 25 (.branch 24 (.leaf u) (.leaf v)) (.branch 26 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,⟨f16,f17⟩⟩,⟨f18,⟨f19,f20⟩⟩⟩⟩⟩,⟨⟨⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩,⟨⟨f26,f27⟩,⟨f28,⟨f29,f30⟩⟩⟩⟩,⟨⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩,⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f42,f43⟩,⟨f44,⟨f45,f46⟩⟩⟩,⟨⟨f47,f48⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩,⟨⟨⟨f52,f53⟩,⟨f54,⟨f55,f56⟩⟩⟩,⟨⟨f57,⟨f58,f59⟩⟩,⟨f60,⟨f61,f62⟩⟩⟩⟩⟩,⟨⟨⟨⟨f63,f64⟩,⟨f65,⟨f66,f67⟩⟩⟩,⟨⟨f68,f69⟩,⟨f70,⟨f71,f72⟩⟩⟩⟩,⟨⟨⟨f73,f74⟩,⟨f75,⟨f76,f77⟩⟩⟩,⟨⟨f78,⟨f79,f80⟩⟩,⟨f81,⟨f82,f83⟩⟩⟩⟩⟩⟩⟩
private def kF:Lean.RArray Formula:=(a8 10 (a8 5 (a8 2 (a8 1 cZ (ab (a9 (a7 bE bA)))) (a8 3 (ab (a9 (a7 o4 aL))) (a8 4 (ab hR) cv))) (a8 7 (a8 6 (ab (a9 (a7 (a7 (a7 (a7 bE (ai (3) 6)) dF) (ai (-4) 11)) aQ))) (ab (a9 (a7 (ai (8) 0) aR)))) (a8 8 (ab (a9 (a7 jg aC))) (a8 9 (ab (a9 (a7 hN aX))) (ab (a9 (a7 (a7 (a7 (a7 aT aJ) io) aQ) aX))))))) (a8 15 (a8 12 (a8 11 (ab (a9 (a7 (a7 (a7 (a7 aZ aM) (ai (-4) 10)) aB) aC))) (ab (a9 (a7 hS dH)))) (a8 13 hV (a8 14 (ab (a9 (a7 (a7 bA aJ) aQ))) c9))) (a8 18 (a8 16 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-16) 1)) e8) bf) (ai (-6) 6)) (ai (-3) 7)) eN) dC) (ai (8) 11)) ip))) (a8 17 eA (ab (aj dV (a9 hW))))) (a8 19 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 cx bu) (ai (-3) 6)) aT) aM) (ai (-3) 10)) lk) eC) aC)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak dk) bE) (ai (3) 6)) aZ) aJ) o2) (ai (-3) 11)) il) aX)))) (a8 20 (ab (aj (a9 (a7 aF aT)) (a9 (a7 aU aZ)))) g6)))))
private theorem oM (c:Int.Internal.Linear.Context) (h:present c kF):False:=
 sumFalse c kF
  (WD 16 (WS 16 4 0x802008184016080c) (WD 17 (WS 17 10 0x30450020080f080703034180a04040401810080802) (WD 18 (WS 16 12 0x202408228020081e101c181a18120810280a080608040802) (WD 19 (WD 20 (WS 18 12 0x40a06024e0080381e1c070301a12050180e0a020380628010a000) (WS 18 12 0x40a03026180901022a0080281e1407048140603838080a0183004)) (WS 18 12 0xa098202480080201e10070381a06050080e08018a00408008a800)))))
  h (by decide +kernel)
private def kL:Lean.RArray Formula:=(a8 17 (a8 8 (a8 4 (a8 2 (a8 1 cZ (ab o5)) (a8 3 (ab (a9 (a7 bE bA))) cF)) (a8 6 (a8 5 (ab (a9 (a7 o4 aL))) (ab (a9 fz))) (a8 7 (ab (a9 (a7 (a7 cx bf) aJ))) (ab (a9 (a7 (a7 dk a_) aM)))))) (a8 12 (a8 10 (a8 9 (ab (a9 (a7 (a7 (a7 (a7 bE (ai (3) 6)) dF) (ai (-4) 11)) aQ))) dZ) (a8 11 (ab (a9 (a7 (ai (8) 0) aR))) (ab (a9 (a7 (a7 (a7 (a7 aT aJ) io) aQ) aX))))) (a8 14 (a8 13 (ab (a9 (a7 (a7 (a7 (a7 aZ aM) (ai (-4) 10)) aB) aC))) (ab (a9 (a7 hS dH)))) (a8 15 (ab (aj (a9 (a7 (a7 bA aJ) aQ)) (aj (a9 (a7 (a7 (a7 (a7 bf dj) je) aJ) il)) (a9 (a7 (a7 (a7 (a7 (a7 bV fi) (ai (8) 5)) (ai (10) 6)) (ai (8) 9)) (ai (-10) 12)))))) (a8 16 (ab (a9 (a7 be bj))) (ab lm)))))) (a8 25 (a8 21 (a8 19 (a8 18 (ab (a9 (a7 a_ aL))) (ab (a9 (a7 aR aJ)))) (a8 20 (ab (aj (a9 (a7 bl aR)) (aj (a9 (a7 bP bj)) (aj (a9 (a7 bl aM)) (a9 (a7 (a7 (a7 bV bA) aJ) aQ)))))) c9)) (a8 23 (a8 22 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-16) 1)) e8) bf) (ai (-6) 6)) (ai (-3) 7)) eN) dC) (ai (8) 11)) ip))) (ab (aj (a9 (a7 aF bo)) (a9 (a7 aU aS))))) (a8 24 (ab (aj (a9 hS) (a9 (a7 aD bQ)))) (ab (aj (a9 iI) (a9 iN)))))) (a8 29 (a8 27 (a8 26 (ab (aj (a9 (a7 gl aQ)) (a9 (a7 (aW (ao 13)) aB)))) (ab (aj (a9 (a7 dJ aM)) (a9 (a7 dY aJ))))) (a8 28 fQ gr)) (a8 31 (a8 30 fW (ab (aj dV (a9 hW)))) (a8 32 (ab (aj (a9 (a7 ba bo)) (a9 (a7 bm aS)))) (a8 33 (ab (aj (a9 (a7 (a7 (a7 bV bM) bf) al)) (a9 (a7 (a7 (a7 bK bH) a_) aL)))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bV zR92) ee) bM) bE) (ai (3) 6)) aZ) b7) fk) gT) (ai (-4) 11)) il)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bK (ai (4) 0)) hQ) bH) bu) (ai (-3) 6)) aT) aH) dC) eM) (ai (4) 11)) eC))))))))))
private theorem oN (c:Int.Internal.Linear.Context) (h:present c kL):False:=
 sumFalse c kL
  (WD 22 (WS 15 12 0x405820a881408241044407a00d0816102820488080806) (WD 14 (WS 15 14 0xc0e202c105440a04110820103d006840c0814102060204021000) (WD 19 (WS 12 2 0x82681e) (WD 19 (WD 23 (WS 15 3 0x100b84130814) (WD 14 (WS 17 12 0xc0e300b84054402814120e08a00340814180804020100c1004) (WS 19 12 0x3038c00b8501514028100484008a800d040141e02014020080305004))) (WD 19 (WS 12 3 0x82682481e) (WD 24 (WS 13 5 0x1030412207901c80a) (WD 25 (WS 15 15 0xc0ca818602c105440a18111820103d0068c0c0814501840208023000) (WD 26 (WD 27 (WD 28 (WS 15 13 0x3838206c20d1813602c105440a20111820103d0068c0c0814) (WD 29 (WD 30 (WS 15 13 0x403c107040d841a3026c05820a88141820103d0068c0c0814) (WD 31 (WS 15 9 0x403e407860e881a1832202c40484080802) (WS 15 14 0x301f08381068c09841510283040207a00d1818102900208023000))) (WS 15 14 0x201d0838206c20d1813602c105440a0c10081e8034606040a4008))) (WS 15 14 0x141b0834604d80b041510281044608040f401a30302051c043804)) (WD 32 (WS 13 6 0x20808344112039010800) (WD 31 (WD 30 (WD 33 (WS 13 7 0x410905482040f206102880e) (WS 15 11 0x410881e1826405840a0411401a102020304040804)) (WS 15 12 0x207880f8820082a2050207a00d081610282048808080c)) (WS 15 14 0x101f1826105440a04110820103d006840c0814102060204021000)))))))))))
  h (by decide +kernel)
private def kN:Lean.RArray Formula:=(a8 5 (a8 2 (a8 1 (ab o5) cW) (a8 3 (ab (a9 (a7 (a7 (a7 (a7 bM (ai (3) 4)) dj) (ai (-4) 9)) bo))) (a8 4 cF (ab (a9 (a7 (a7 (a7 (a7 aR aZ) (ai (4) 8)) bo) aL)))))) (a8 7 (a8 6 (ab (a9 (a7 hS dH))) (ab (a9 iO))) (a8 8 (ab yC) (a8 9 cZ (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-16) 1)) dk) bE) (ai (-6) 4)) jW) eH) e7) (ai (8) 9)) o2)))))))
private theorem oO (c:Int.Internal.Linear.Context) (h:present c kN):False:=
 sumFalse c kN
  (WS 15 10 0x4091010401d00320050808100c40104010800)
  h (by decide +kernel)
private def kV:Lean.RArray Formula:=(a8 22 (a8 11 (a8 5 (a8 2 (a8 1 c9 hV) (a8 3 (ab (a9 (a7 aR b7))) (a8 4 dZ (ab (a9 (a7 su aX)))))) (a8 8 (a8 6 (ab gp) (a8 7 (ab (a9 (a7 (a7 cx bx) al))) (ab (a9 (a7 (a7 dk bA) aL))))) (a8 9 (ab (a9 (a7 (a7 (a7 (a7 aR (ai (3) 8)) fk) lj) aw))) (a8 10 (ab hR) bL)))) (a8 16 (a8 13 (a8 12 (ab (a9 (a7 (ai (8) 0) aT))) (ab (a9 (a7 (a7 (a7 (a7 aM al) (ai (4) 12)) aw) aA)))) (a8 14 (ab (a9 (a7 (a7 (a7 (a7 aJ aL) (ai (-4) 12)) av) aG))) (a8 15 (ab (a9 (a7 eJ aB))) (ab (a9 (a7 (a7 aP e8) aQ)))))) (a8 19 (a8 17 (ab (a9 (a7 hS dH))) (a8 18 (ab (a9 (a7 be aZ))) (ab (a9 iO)))) (a8 20 (ab bO) (a8 21 (ab (a9 (a7 bA aX))) (ab (a9 (a7 (a7 (a7 bf e7) al) av)))))))) (a8 33 (a8 27 (a8 24 (a8 23 (ab (a9 (a7 (a7 (a7 a_ dF) aL) aw))) (ab (a9 (a7 (a7 (a7 b7 dB) lj) aw)))) (a8 25 (ab (a9 (a7 (a7 (a7 (a7 (a7 aF eH) (ai (4) 7)) (ai (5) 8)) (ai (4) 11)) (ai (-5) 14)))) (a8 26 (ab (aj fs (a9 (a7 bA aH)))) (ab (aj (a9 (a7 bl aT)) (aj (a9 (a7 bP aZ)) (aj (a9 (a7 bl aL)) (a9 (a7 (a7 (a7 bV b7) al) aw))))))))) (a8 30 (a8 28 cU (a8 29 (ab (aj (a9 aR) (aj (a9 iV) (aj (a9 (a7 bI aM)) (aj (a9 (a7 cT aJ)) (aj (a9 (a7 cj aL)) (aj (a9 m9) (aj (a9 (a7 gl aw)) (aj (a9 (a7 (aW (ao 14)) av)) (aj (a9 (a7 bl aT)) (aj (a9 (a7 bP aZ)) (aj (a9 (a7 ba bf)) (aj (a9 (a7 bK a_)) sC))))))))))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ak (ai (-16) 1)) dj) bx) (ai (-6) 8)) (ai (-3) 9)) eM) dI) (ai (8) 13)) (ai (3) 14)))))) (a8 31 (ab (aj (a9 (a7 dJ aw)) (a9 (a7 dY av)))) (a8 32 (ab (aj (a9 bW) eW)) (ab (aj (a9 (a7 aF aQ)) (a9 (a7 aU aB)))))))) (a8 39 (a8 36 (a8 34 (ab (aj (a9 (a7 aF bM)) (a9 (a7 aU bH)))) (a8 35 e6 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bI ee) bM) aR) jc) aJ) aS) al) il) eK) aw)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 bC hQ) bH) bj) eN) aM) bo) aL) eC) cH) av)))))) (a8 37 (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 aF dH) bM) bx) b7) cH)) (a9 (a7 (a7 (a7 (a7 (a7 aU e9) bH) bA) aH) eK)))) (a8 38 (ab (aj (a9 (a7 cj aM)) (a9 (a7 cT aJ)))) (ab (aj (a9 fz) (a9 mb)))))) (a8 42 (a8 40 (ab (aj (a9 (a7 cj aL)) (a9 (a7 cT al)))) (a8 41 gx fW)) (a8 43 (ab (aj (a9 iI) (a9 iN))) (a8 44 (ab (aj (a9 fu) (a9 iP))) (ab (aj (a9 (a7 (a7 (a7 (a7 (a7 (a7 aP (ai (4) 1)) bH) bA) b7) eC) aw)) (a9 (a7 (a7 (a7 (a7 (a7 (a7 aD (ai (-4) 1)) bM) bx) aH) il) av))))))))))
private theorem oP (c:Int.Internal.Linear.Context) (h:present c kV):False:=
 sumFalse c kV
  (WD 25 (WS 12 2 0x832822) (WD 30 (WS 16 13 0x383c103a2036202a102850228020101620121810100808042000) (WD 31 (WD 32 (WD 33 (WS 15 13 0x5042808060a9811101820286048408280e50146021c030802) (WD 34 (WD 35 (WS 13 9 0x104642220f107481840a204101c802) (WS 16 14 0x204610448040083c2036102880248020101810141810100c30060804)) (WS 15 12 0x208841090201032107440da012402010302050808080c))) (WD 33 (WS 16 14 0x70426040083a1036302e182640244020181a380e300a100890061004) (WD 34 (WD 36 (WS 15 13 0x7048c089810301f083a206cc0ba01418263034e0390041004) (WD 26 (WS 12 2 0x834822) (WD 26 (WS 16 4 0x834803e40200816) (WD 37 (WS 17 13 0x284a0824041114081e03e0419020c0504d0020140d0805810182006) (WD 38 (WS 18 14 0x6130184a0c1202042880f8083a040d8182c6008030160a0302006040105000) (WD 39 (WS 15 7 0x121394261844206420c14153022) (WD 40 (WD 41 (WD 42 (WS 13 4 0x82a214909c80e) (WD 26 (WS 13 5 0x83482a20a1018806) (WS 15 14 0xc1a18501088810041d1036105020984114020103420584080804))) (WS 17 14 0x30a440500425021108081803e041d040d810601026801004068402c1004)) (WD 26 (WS 14 8 0x20d20504121024408080c2029000) (WD 43 (WD 44 (WS 14 10 0xc16204820e9036609981aa03200a4011000) (WS 16 14 0x305880566050083a10362028a024a020401e281828142010180e1002)) (WS 17 15 0x60158a068203a201b020c060503026801030070603420160c081c02050084800)))))))))) (WD 43 (WD 28 (WS 20 15 0x50381d044010421e0409803e090320283a050360303007826600200781a0c0160080c14008) (WD 28 (WS 12 4 0x838808806804) (WD 28 (WS 18 13 0x283804108a040800f81832020c0282640080281a08058080c040201006) (WD 28 (WS 16 14 0x1838805638440832083a103640244020401e10181014081020080804) (WD 28 (WS 13 5 0x838422410906480c) (WD 44 (WS 15 11 0xc1618222042807c20e881b18263034a0320041004) (WD 28 (WD 26 (WS 12 2 0x834822) (WD 26 (WS 16 4 0x834803e40200816) (WD 26 (WS 12 2 0x834838) (WS 15 13 0x183440888100419083a206c209a0124020103420410040804)))) (WD 28 (WS 13 8 0x41c216208884282020ca049020) (WD 28 (WD 26 (WS 12 2 0x834822) (WD 26 (WS 16 4 0x834803e40200816) (WD 26 (WS 18 9 0x20340a0e2003e040c80830400802016060201806) (WS 15 14 0xc1a2044408020c841d1036104c208a010081a102c20410040804)))) (WD 28 (WS 12 2 0x838822) (WD 28 (WS 16 4 0x838803e40200816) (WD 28 (WS 16 11 0x8380858184418421040e03e1032082c80201016080c) (WD 28 (WD 26 (WS 12 2 0x834822) (WD 26 (WS 16 4 0x834803e40200816) (WD 26 (WS 15 8 0x9068a0e081908305054c088c041806) (WS 15 14 0xc1a2044408020c841d1036104c208a010081a102c20410040804)))) (WS 20 15 0x503818044010421e0409803e090320283a0303007826600200781a0c0160080c1400805004)))))))))))))) (WS 20 16 0x3c05618044010429803e090320283a050360303007826600201e01c0781a0c0160080c1400805004))))) (WS 17 12 0x801f060c8607460360418080b850510020100b12040900c1804))))
  h (by decide +kernel)
theorem kLM
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ni:0<g->i<=e)
 (limit:g=8->8<=r->w<=r+4+i)
 (markn:0<=mark)
 (ma1:b=1->k=6->r=7->w=13->g=8->a=4->1<=mark) :
 0<=3*k+2*r+e-3*w+6*i-2*b-8*v+(g-g%16)+2*mark:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f3:0<=e:=by clear * - en;omega
  have f4:0<=r:=by clear * - rn;omega
  have f5:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f6:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f7:0<=(-8)*(z/8)+z:=by clear * - zd;omega
  have f8:0<=(8)*(z/8)+(-z):=by clear * - zd;omega
  have f9:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f10:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f11:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f12:0<=g:=by clear * - g0;omega
  have f13:0<=i+r+(-w):=by clear * - wi;omega
  have f14:0<=mark:=by clear * - markn;omega
  have f15:0<=(-1)+(-16)*(g/16)+(2)*b+(-e)+(-6)*i+(-3)*k+(-2)*mark+(-2)*r+(8)*v+(3)*w:=by clear * - bad g0;omega
  have f16:(0<=(-1)+(-(g/16))\/0<=(g/16)):=by clear * -;omega
  have f17:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f18:(0<=(-2)*(z/8)+b+(-3)*i+(-k)+(-r)+(-3)*u+(3)*v+(2)*w+z\/0<=(-1)+(2)*(z/8)+(-b)+(3)*i+k+r+(3)*u+(-3)*v+(-2)*w+(-z)):=by clear * -;omega
  have f19:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have f20:(0<=(-1)+(-b)\/0<=b):=by clear * -;omega
  exact oM (.branch 7 (.branch 3 (.branch 1 (.leaf (g/8)) (.branch 2 (.leaf (g/16)) (.leaf (z/8)))) (.branch 5 (.branch 4 (.leaf b) (.leaf e)) (.branch 6 (.leaf g) (.leaf i)))) (.branch 10 (.branch 8 (.leaf k) (.branch 9 (.leaf mark) (.leaf r))) (.branch 12 (.branch 11 (.leaf u) (.leaf v)) (.branch 13 (.leaf w) (.leaf z))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,⟨f16,f17⟩⟩,⟨f18,⟨f19,f20⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f11:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f12:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f13:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f14:(0<=i+r+(-w)\/(0<=(-e)+(2)*g+(2)*i+r+(-2)*w\/0<=4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)):=by clear * - ml;omega
  have f15:0<=(-8)+g:=by clear * - ge gd;omega
  have f16:0<=(-z):=by clear * - zz;omega
  have f17:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f18:0<=(-g)+r:=by clear * - far;omega
  have f19:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f20:0<=mark:=by clear * - markn;omega
  have f21:0<=(-1)+(-16)*(g/16)+(2)*b+(-e)+(-6)*i+(-3)*k+(-2)*mark+(-2)*r+(8)*v+(3)*w:=by clear * - bad ge;omega
  have f22:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f23:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have f24:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f25:(0<=12+(-w)\/0<=(-13)+w):=by clear * -;omega
  have f26:(0<=9+(-r)\/0<=(-10)+r):=by clear * -;omega
  have f27:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have f28:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f29:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f30:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f31:(0<=3+(-u)\/0<=(-4)+u):=by clear * -;omega
  have f32:(0<=4+(-((r-e)/2))+(-e)+v\/0<=(-5)+((r-e)/2)+e+(-v)):=by clear * -;omega
  have f33:(0<=4+(-4)*(g/8)+(8)*(g/16)+(-((r-e)/2))+(-b)+(3)*i+k+mark+(2)*r+(2)*u+(-4)*v+(-2)*w\/0<=(-5)+(4)*(g/8)+(-8)*(g/16)+((r-e)/2)+b+(-3)*i+(-k)+(-mark)+(-2)*r+(-2)*u+(4)*v+(2)*w):=by clear * -;omega
  exact oN (.branch 7 (.branch 3 (.branch 1 (.leaf (g/8)) (.branch 2 (.leaf (g/16)) (.leaf ((r-e)/2)))) (.branch 5 (.branch 4 (.leaf b) (.leaf e)) (.branch 6 (.leaf g) (.leaf i)))) (.branch 10 (.branch 8 (.leaf k) (.branch 9 (.leaf mark) (.leaf r))) (.branch 12 (.branch 11 (.leaf u) (.leaf v)) (.branch 13 (.leaf w) (.leaf z))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨f27,f28⟩⟩,⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩⟩
 ·have f0:0<=e:=by clear * - en;omega
  have f1:0<=r:=by clear * - rn;omega
  have f2:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f3:0<=z:=by clear * - zn;omega
  have f4:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f5:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f6:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f7:0<=(-u):=by clear * - near;omega
  have f8:0<=mark:=by clear * - markn;omega
  have f9:0<=(-1)+(-16)*(g/16)+(2)*b+(-e)+(-6)*i+(-3)*k+(-2)*mark+(-2)*r+(8)*v+(3)*w:=by clear * - bad ge;omega
  exact oO (.branch 6 (.branch 3 (.branch 1 (.leaf (g/8)) (.branch 2 (.leaf (g/16)) (.leaf b))) (.branch 4 (.leaf e) (.branch 5 (.leaf i) (.leaf k)))) (.branch 9 (.branch 7 (.leaf mark) (.branch 8 (.leaf r) (.leaf u))) (.branch 10 (.leaf v) (.branch 11 (.leaf w) (.leaf z))))) ⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(8)*(g/8)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+(4)*u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-4)*u+w+z:=by clear * - ord;omega
  have f14:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f15:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f16:0<=1+(-(g/8))+(2)*(g/16):=by clear * - gd;omega
  have f17:0<=(-8)+g:=by clear * - ge gd;omega
  have f18:0<=(-1)+(g/8):=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f22:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f23:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f24:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f25:(0<=(-g)\/0<=e+(-i)):=by clear * - ni;first|omega|(by_contra! tmp;have a0:=ni (by omega);omega)
  have f26:(0<=7+(-g)\/(0<=(-9)+g\/(0<=7+(-r)\/0<=4+i+r+(-w)))):=by clear * - limit;first|omega|(by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f27:0<=mark:=by clear * - markn;omega
  have f28:(0<=(-b)\/(0<=(-2)+b\/(0<=5+(-k)\/(0<=(-7)+k\/(0<=6+(-r)\/(0<=(-8)+r\/(0<=12+(-w)\/(0<=(-14)+w\/(0<=7+(-g)\/(0<=(-9)+g\/(0<=3+(-a)\/(0<=(-5)+a\/0<=(-1)+mark)))))))))))):=by clear * - ma1;first|omega|(by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f29:0<=(-1)+(-16)*(g/16)+(2)*b+(-e)+(-6)*i+(-3)*k+(-2)*mark+(-2)*r+(8)*v+(3)*w:=by clear * - bad ge;omega
  have f30:(0<=9+(-w)\/0<=(-10)+w):=by clear * -;omega
  have f31:(0<=(-(g/16))\/0<=(-1)+(g/16)):=by clear * -;omega
  have f32:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have f33:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have f34:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f35:(0<=5+(8)*(g/16)+(-((r-e)/2))+(-b)+(2)*i+k+mark+r+(-2)*u+(-2)*v+(-w)\/0<=(-6)+(-8)*(g/16)+((r-e)/2)+b+(-2)*i+(-k)+(-mark)+(-r)+(2)*u+(2)*v+w):=by clear * -;omega
  have f36:(0<=2+(2)*(g/16)+(-((r-e)/2))+(-e)+i+(2)*v\/0<=(-3)+(-2)*(g/16)+((r-e)/2)+e+(-i)+(-2)*v):=by clear * -;omega
  have f37:(0<=6+(-k)\/0<=(-7)+k):=by clear * -;omega
  have f38:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have f39:(0<=6+(-r)\/0<=(-7)+r):=by clear * -;omega
  have f40:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f41:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f42:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have f43:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  have f44:(0<=1+(4)*(g/16)+((r-e)/2)+e+i+(2)*u+(-w)\/0<=(-2)+(-4)*(g/16)+(-((r-e)/2))+(-e)+(-i)+(-2)*u+w):=by clear * -;omega
  exact oP (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (g/8)) (.leaf (g/16))) (.branch 3 (.leaf ((r-e)/2)) (.leaf (u/2)))) (.branch 6 (.branch 5 (.leaf a) (.leaf b)) (.branch 7 (.leaf e) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf i) (.leaf k)) (.branch 11 (.leaf mark) (.leaf r))) (.branch 14 (.branch 13 (.leaf u) (.leaf v)) (.branch 15 (.leaf w) (.leaf z))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩,⟨⟨⟨f33,⟨f34,f35⟩⟩,⟨f36,⟨f37,f38⟩⟩⟩,⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.T60
