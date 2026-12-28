import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open Lean (RArray)
open Int.Internal.Linear
private abbrev a8 {α:Type}:= @RArray.branch α
private abbrev a9 {α:Type}:= @RArray.leaf α
private abbrev al:=Expr.var
private abbrev am:=Expr.num
private abbrev nj:=Expr.mulL
private abbrev a7:=Expr.add
private abbrev nk:=Expr.sub
private abbrev ao:=Expr.neg
private abbrev nl:=Formula.le
private abbrev nv:=Formula.lt
private abbrev aj:=Formula.alt
private abbrev nw:=Formula.both
private abbrev ab:=Formula.le (.num 0)
private abbrev nx (e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private abbrev ai (t:ℤ) (i:ℕ):=Expr.mulL t (.var i)
private abbrev ak (i:ℕ):=Expr.neg (.var i)
private abbrev nPT:=al 10
private abbrev nP6:=a9 (ab nPT)
private abbrev nPV:=ak 7
private abbrev ci:=a9 (ab (a7 nPV nPT))
private abbrev nPF:=am 1
private abbrev nPH:=ak 8
private abbrev aP:=a9 (ab (a7 nPF nPH))
private abbrev nP7:=ai (-2) 3
private abbrev nPB:=al 12
private abbrev ji:=a9 (ab (a7 (a7 nP7 nPH) nPB))
private abbrev nPx:=ai (2) 3
private abbrev nPI:=al 8
private abbrev nPG:=ak 12
private abbrev jk:=a9 (ab (a7 (a7 nPx nPI) nPG))
private abbrev cj:=a9 (ab nPB)
private abbrev nPD:=al 11
private abbrev jl:=a9 (ab (a7 nPT nPD))
private abbrev nPu:=ai (2) 11
private abbrev hQ:=a7 (a7 nPV (ai (3) 10)) nPu
private abbrev dV:=ai (-4) 14
private abbrev nPN:=ak 15
private abbrev g6:=a9 (ab (a7 (a7 hQ dV) nPN))
private abbrev nPe:=al 6
private abbrev nP1:=a9 (ab nPe)
private abbrev b9:=ai (-4) 5
private abbrev nPR:=al 16
private abbrev nPJ:=ak 16
private abbrev nPK:=ak 11
private abbrev nPC:=al 13
private abbrev g7:=a9 (ab (a7 (a7 (a7 (a7 nPK nPB) nPC) nPN) nPJ))
private abbrev nPO:=ak 13
private abbrev nPP:=al 15
private abbrev g8:=a9 (ab (a7 (a7 (a7 (a7 nPD nPG) nPO) nPP) nPR))
private abbrev nPZ:=al 1
private abbrev ba:=ai (-2) 4
private abbrev aQ:=ai (2) 4
private abbrev cm:=a7 nPF (ai (2) 0)
private abbrev nPi:=ak 6
private abbrev nP8:=a9 (ab (a7 cm nPi))
private abbrev nPQ:=ak 9
private abbrev nPE:=al 9
private abbrev nP9:=a9 (ab nPE)
private abbrev be:=ab nPQ
private abbrev hR:=a7 nPT nPB
private abbrev nPA:=ao nPF
private abbrev aC:=a7 nPA (ai (-2) 0)
private abbrev g9:=ai (-16) 2
private abbrev bf:=ai (3) 9
private abbrev dW:=a7 nPA (ak 0)
private abbrev nPk:=al 0
private abbrev nPf:=a9 (aj (ab dW) (ab nPk))
private abbrev gb:=aj (ab (a7 nPA (ak 2))) (ab (al 2))
private abbrev nPo:=ak 3
private abbrev hS:=a7 nPA nPo
private abbrev nPg:=al 3
private abbrev cq:=a9 (aj (ab hS) (ab nPg))
private abbrev nPp:=ak 1
private abbrev hT:=a7 nPA nPp
private abbrev dY:=a9 (aj (ab hT) (ab nPZ))
private abbrev gh:=ab (a7 nPA nPD)
private abbrev aR:=a9 (aj (ab nPK) gh)
private abbrev nPa:=al 4
private abbrev aS:=ai (-2) 5
private abbrev nPW:=ak 4
private abbrev cv:=a7 nPA nPW
private abbrev aT:=ai (2) 5
private abbrev nPb:=al 7
private abbrev nPv:=a9 (ab nPb)
private abbrev dZ:=a8 1 nP6 nPv
private abbrev nPL:=al 14
private abbrev bj:=a9 (ab nPL)
private abbrev gi:=a9 (ab (a7 (a7 ba nPH) nPB))
private abbrev gl:=a9 (ab (a7 (a7 aQ nPI) nPG))
private abbrev aU:=a9 (ab nPR)
private abbrev e5:=ai (4) 2
private abbrev jm:=a9 (ab (a7 e5 nPQ))
private abbrev jo:=a7 (a7 nPZ aS) nPC
private abbrev hU:=a9 (ab (a7 (a7 nPF aT) nPO))
private abbrev gm:=a7 nPF (ak 2)
private abbrev cw:=a9 (ab (a7 gm nPx))
private abbrev nPq:=am 4
private abbrev nPm:=ao nPq
private abbrev bl:=a9 (ab (a7 nPm nPE))
private abbrev hV:=a7 nPA (al 2)
private abbrev cx:=a9 (ab hV)
private abbrev e6:=a9 (ab nPJ)
private abbrev jp:=a9 (ab (a7 nPQ nPB))
private abbrev aV:=ai (-2) 9
private abbrev aD:=ai (2) 9
private abbrev go:=a7 (a7 nPe aD) nPG
private abbrev jr:=a7 (a7 aC (ai (-2) 1)) (ai (-16) 3)
private abbrev jt:=a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 jr (ai (7) 7)) nPI) bf) (ai (-25) 10)) (ai (-12) 11)) (ai (-3) 12)) (ai (18) 14)) (ai (6) 15)
private abbrev nPU:=am 2
private abbrev nPS:=ao nPU
private abbrev bm:=a9 (aj (ab (a7 nPF nPW)) (ab (a7 nPS nPa)))
private abbrev nPX:=am 3
private abbrev hW:=aj (ab (a7 nPX nPN)) (ab (a7 nPm nPP))
private abbrev gp:=a7 nPS nPC
private abbrev nPc:=ak 5
private abbrev nPh:=al 5
private abbrev aW:=a9 (aj (ab nPc) (ab (a7 nPA nPh)))
private abbrev nPd:=ao nPX
private abbrev gq:=aj (ab (a7 nPU nPK)) (ab (a7 nPd nPD))
private abbrev gr:=ab (a7 nPS (al 2))
private abbrev aX:=a9 (aj (ab gm) gr)
private abbrev gx:=aj (ab (ak 0)) (ab (a7 nPA nPk))
private abbrev hY:=a8 1 nP9 nP1
private abbrev gy:=a9 (ab (a7 nPi nPE))
private abbrev ju:=a8 2 hY (a8 3 gy bj)
private abbrev gz:=a7 nPF nPV
private abbrev jw:=a7 (a7 ba nPV) nPB
private abbrev jx:=a8 7 (a9 (ab (a7 (a7 aQ nPb) nPG))) cj
private abbrev nP2:=ai (2) 10
private abbrev jz:=a7 (a7 nPi bf) nP2
private abbrev jA:=a7 (a7 jz dV) nPN
private abbrev e7:=a9 (ab nPh)
private abbrev hZ:=a9 (ab (a7 e5 nPH))
private abbrev nPY:=ak 10
private abbrev i0:=a9 (ab (a7 (a7 (a7 (a7 nPY nPB) nPC) nPN) nPJ))
private abbrev i1:=a9 (ab (a7 (a7 (a7 (a7 nPT nPG) nPO) nPP) nPR))
private abbrev i2:=a9 (ab (a7 cm nPc))
private abbrev i3:=a9 (ab (a7 nPm nPI))
private abbrev nPy:=a9 (ab nPC)
private abbrev cy:=ab nPO
private abbrev nP3:=ai (-2) 8
private abbrev jB:=a7 (a7 nPc nP3) nPD
private abbrev jC:=aj (ab (a7 (a7 jB nPB) nPP)) (ab (a7 (a7 (a7 nP3 nPE) nPu) nPB))
private abbrev jE:=a9 (ab (a7 (a7 (a7 nPZ nPH) nPE) nPB))
private abbrev nPs:=ao (am 5)
private abbrev i4:=ab (a7 nPs nPI)
private abbrev gB:=ab (a7 nPA nPR)
private abbrev i5:=ab (a7 nPA nPJ)
private abbrev i6:=ab (a7 nPX nPK)
private abbrev bo:=ao (am 6)
private abbrev jF:=a9 (aj (ab (a7 nPX nPH)) (aj i4 (aj gB (aj i5 (aj i6 (ab (a7 bo nPZ)))))))
private abbrev gD:=a7 nPS nPZ
private abbrev jG:=aj (ab (a7 nPX nPH)) (aj i4 (aj gB (aj i5 (ab gD))))
private abbrev bq:=ai (3) 8
private abbrev bt:=a9 (aj be (ab (a7 nPA nPE)))
private abbrev cB:=ab nPa
private abbrev gK:=aj (ab cv) cB
private abbrev e8:=ab (a7 nPA nPT)
private abbrev gN:=aj (ab nPY) e8
private abbrev jH:=aj (ab (a7 nPF nPN)) (ab (a7 nPS nPP))
private abbrev nPM:=ak 14
private abbrev i7:=ab (a7 nPA nPL)
private abbrev e9:=a9 (aj (ab nPM) i7)
private abbrev gS:=a7 nPF nPY
private abbrev jJ:=a9 (ab (a7 gS nPM))
private abbrev bu:=a9 (ab nPI)
private abbrev i8:=a8 6 bu aP
private abbrev i9:=a7 nPi aV
private abbrev gT:=a7 i9 nPB
private abbrev nP4:=ai (2) 12
private abbrev cF:=ai (4) 9
private abbrev jK:=a7 (a7 nPU nP3) cF
private abbrev jL:=a7 (a7 jK (ai (5) 10)) (ai (4) 12)
private abbrev jN:=aj (ab (a7 nPq nPG)) (ab (a7 nPs nPB))
private abbrev ij:=ab (a7 nPU nPG)
private abbrev cH:=a9 (aj ij (ab (a7 nPd nPB)))
private abbrev jO:=aj (ab (a7 nPq nPQ)) (ab (a7 nPs nPE))
private abbrev bx:=ai (-2) 10
private abbrev bA:=a9 (aj (ab nPo) (ab (a7 nPA nPg)))
private abbrev aY:=a9 (ab nPD)
private abbrev il:=a9 (ab (a7 nPV nPD))
private abbrev nPz:=a9 (ab nPP)
private abbrev ee:=a7 nPF nPK
private abbrev gV:=a9 (ab (a7 ee nPN))
private abbrev bB:=ai (-2) 2
private abbrev bC:=ai (2) 2
private abbrev jQ:=a9 (ab (a7 nPD nPB))
private abbrev aF:=ai (-4) 15
private abbrev im:=a9 (ab (a7 (a7 (a7 (a7 nPV (ai (3) 11)) nP4) aF) nPJ))
private abbrev nPj:=al 17
private abbrev nPl:=ak 17
private abbrev gW:=a9 (ab (a7 (a7 (a7 (a7 nPG nPC) nPL) nPJ) nPl))
private abbrev hx:=a9 (ab (a7 (a7 (a7 (a7 nPB nPO) nPM) nPR) nPj))
private abbrev ef:=ai (-2) 16
private abbrev aZ:=ab nPN
private abbrev eg:=ai (-4) 3
private abbrev eh:=ai (4) 3
private abbrev io:=a9 (ab (a7 nPU nPT))
private abbrev hB:=ai (-5) 13
private abbrev cN:=ai (4) 16
private abbrev jR:=aj (ab (a7 nPU nPO)) (ab (a7 nPd nPC))
private abbrev hC:=a7 nPA nPZ
private abbrev cO:=ai (-2) 11
private abbrev hE:=ai (-2) 12
private abbrev a_:=ai (2) 15
private abbrev cP:=ai (-2) 15
private abbrev ei:=a7 nPS nPg
private abbrev ip:=a7 nPF nPo
private abbrev iu:=a7 nPF nPG
private abbrev iy:=aj (ab iu) (ab (a7 nPS nPB))
private abbrev aG:=a9 (aj (ab nPH) (ab (a7 nPA nPI)))
private abbrev el:=a9 (aj aZ (ab (a7 nPA nPP)))
private abbrev cQ:=a7 nPF nPp
private abbrev jS:=a9 (ab (a7 (a7 nP7 nPH) nPC))
private abbrev jT:=a9 (ab (a7 (a7 nPx nPI) nPO))
private abbrev eo:=a9 (ab nPj)
private abbrev iz:=a9 (ab (a7 (ai (-4) 1) nPE))
private abbrev ep:=ai (4) 1
private abbrev es:=a9 (ab (a7 ep nPQ))
private abbrev jV:=a8 12 (a8 11 nP1 eo) (a8 13 iz es)
private abbrev iI:=a9 (ab (a7 b9 nPL))
private abbrev iJ:=a7 nPX (ai (4) 5)
private abbrev iK:=a9 (ab (a7 iJ nPM))
private abbrev bD:=a9 (ab (a7 cQ bC))
private abbrev jW:=a7 (a7 nPq (ai (-4) 8)) (ai (8) 9)
private abbrev bE:=a9 (ab hC)
private abbrev cT:=a9 (ab nPl)
private abbrev hI:=a9 (ab (a7 nPI nPN))
private abbrev jX:=a9 (ab (a7 (a7 (ai (-4) 4) nPI) nPM))
private abbrev jY:=a7 (a7 nPF (ai (4) 4)) nPH
private abbrev jZ:=a9 (ab (a7 jY nPL))
private abbrev j_:=aj (ab (a7 (a7 nPA b9) nPL)) (ab (a7 nPF nPT))
private abbrev ka:=aj (ab (a7 nPX nPQ)) (aj (ab (a7 nPs nPE)) (aj (ab nPM) (aj (ab (a7 (ai (4) 5) nPM)) (aj (ab (a7 (a7 nPS b9) nPL)) (ab nPT)))))
private abbrev kb:=a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aC g9) (ai (7) 7)) bq) cF) (ai (-6) 10)) (ai (-24) 11)) (ai (-8) 12)) hB) (ai (16) 15)) cN))
private abbrev ew:=a9 (aj (ab cQ) (ab gD))
private abbrev kc:=aj (ab (a7 nPU nPo)) (ab (a7 nPd nPg))
private abbrev iL:=a7 nPA nPa
private abbrev bF:=a9 (aj (ab nPW) (ab iL))
private abbrev kf:=aj (ab (a7 nPX nPJ)) (ab (a7 nPm nPR))
private abbrev eA:=a9 (aj (ab (a7 nPA nPc)) (ab nPh))
private abbrev kg:=aj (ab (a7 (a7 nPa nPh) nPH)) (ab (a7 (a7 cv nPc) nPI))
private abbrev b7:=ao (am 7)
private abbrev cU:=a9 (aj (ab ip) (ab ei))
private abbrev kh:=aj (ab (a7 (am 6) nPM)) (ab (a7 b7 nPL))
private abbrev hJ:=aj (ab (a7 nPF nPc)) (ab (a7 nPS nPh))
private abbrev cW:=ab (a7 nPF nPi)
private abbrev kj:=a9 (ab (a7 cm nPW))
private abbrev cZ:=ai (-2) 7
private abbrev eB:=ai (4) 7
private abbrev di:=ai (4) 15
private abbrev iM:=a7 nPm nPB
private abbrev kk:=aj (ab (a7 nPX nPG)) (ab iM)
private abbrev kl:=aj (ab gS) (ab (a7 nPS nPT))
private abbrev iN:=ab (a7 nPA nPe)
private abbrev bG:=a9 (aj (ab nPi) iN)
private abbrev bH:=ai (2) 13
private abbrev ko:=a9 (ab (a7 (a7 (a7 nPD bH) aF) nPJ))
private abbrev kp:=a9 (aj (ab (ak 2)) (ab hV))
private abbrev iO:=aj (ab (a7 nPX nPc)) (ab (a7 nPm nPh))
private abbrev dj:=ai (-2) 13
private abbrev eC:=ao (am 13)
private abbrev kq:=a9 (aj cW (ab (a7 nPS nPe)))
private abbrev iP:=a9 (ab (a7 nPH nPD))
private abbrev iQ:=a7 nPF nPQ
private abbrev eD:=ab iQ
private abbrev ks:=a7 (a7 ba nPQ) nPC
private abbrev kt:=a7 (a7 aQ nPE) nPO
private abbrev ku:=a7 (a7 nPH (ai (3) 11)) nP4
private abbrev hK:=ai (-4) 16
private abbrev nPn:=al 18
private abbrev nPr:=ak 18
private abbrev iR:=a9 (ab (a7 cm nPV))
private abbrev iS:=a9 (ab (a7 cQ nPx))
private abbrev kv:=a9 (ab (a7 nPU nPL))
private abbrev hN:=ab (a7 nPA nPY)
private abbrev kw:=a7 (a7 aC (ak 2)) (ai (-16) 3)
private abbrev iT:=a7 nPA nPM
private abbrev kx:=aj (ab nPG) (ab (a7 nPA nPB))
private abbrev dk:=ai (-4) 11
private abbrev eF:=ai (4) 11
private abbrev bI:=ai (2) 8
private abbrev iU:=aj (ab nPJ) gB
private abbrev iV:=a7 nPS nPj
private abbrev ky:=aj (ab (a7 nPF nPl)) (ab iV)
private abbrev kz:=a9 (ab (a7 gS nPN))
private abbrev kA:=a7 (a7 hQ aF) nPJ
private abbrev kB:=a9 (ab (a7 (a7 (a7 (a7 nPK nPB) nPL) nPJ) nPl))
private abbrev kC:=a9 (ab (a7 (a7 (a7 (a7 nPD nPG) nPM) nPR) nPj))
private abbrev iW:=a7 hR nPJ
private abbrev kD:=a7 (a7 iJ nPH) nPL
private abbrev hO:=a9 (ab (a7 nPU nPC))
private abbrev kF:=a9 (ab (a7 (a7 (a7 b9 nPI) nPC) nPM))
private abbrev iX:=a9 (ab (a7 (al 2) nPT))
private abbrev kL:=aj ij (aj (ab nPH) (aj (ab (a7 nPS nPI)) (aj (ab (a7 nPS nPe)) (aj (aj e8 hN) gr))))
private abbrev kN:=aj (ab (a7 nPA nPH)) (aj (ab (a7 nPA nPI)) (aj hN (aj e8 (aj cW (aj (ab (a7 nPd nPe)) gr)))))
private abbrev kV:=ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 kw (ai (6) 7)) bq) aD) (ai (-21) 10)) (ai (-6) 11)) (ai (-5) 12)) dj) (ai (16) 15)) (ai (5) 16))
private abbrev l1:=aj i6 (ab (a7 nPm nPD))
private abbrev l2:=aj (ab (a7 nPS nPc)) (ab (a7 nPF nPh))
private abbrev iY:=a7 nPF nPk
private abbrev l3:=aj (ab ee) (ab (a7 nPS nPD))
private abbrev bJ:=a9 (aj (ab nPV) (ab (a7 nPA nPb)))
private abbrev hP:=a7 nPA nPi
private abbrev l4:=aj (ab (a7 nPU nPp)) (ab (a7 nPd nPZ))
private abbrev iZ:=a9 (ab (a7 nPF nPZ))
private abbrev i_:=a7 (a7 nPA (ai (-4) 0)) (ai (-4) 1)
private abbrev l5:=a9 (ab (a7 iQ nPO))
private abbrev l6:=a7 (a7 jz (ai (-4) 13)) nPM
private abbrev l7:=a7 (a7 (a7 (a7 nPY nPD) nPB) nPM) nPN
private abbrev l8:=a7 (a7 (a7 (a7 nPT nPK) nPG) nPL) nPP
private abbrev l9:=a9 (ab (a7 (a7 nPF aQ) nPG))
private abbrev la:=a9 (ab (a7 nPb nPO))
private abbrev lf:=a7 (a7 (a7 (a7 (a7 i_ (ai (-24) 3)) (ai (6) 6)) (ai (-6) 7)) (ai (6) 8)) (ai (-19) 9)
private abbrev li:=a9 (ab (a7 e5 nPY))
private abbrev eH:=ai (-2) 6
private abbrev j3:=a7 nPm nPT
private abbrev lj:=a7 (a7 (a7 nPA eh) nPE) nPY
private abbrev lk:=a7 (a7 eg nPQ) nPT
private abbrev j5:=a9 (ab iY)
private abbrev ll:=a7 (a7 nPH nPE) nPT
private abbrev j6:=a7 (a7 nPA (ai (-41) 0)) g9
private abbrev lm:=a9 (ab (a7 gz nPK))
private abbrev lq:=a7 (a7 (a7 (a7 nPW (ai (3) 7)) bI) dk) nPG
private abbrev lr:=a9 (ab (a7 ep nPi))
private abbrev ls:=a7 (a7 ll nPG) nPO
private abbrev lv:=a7 (a7 (a7 (a7 nPI nPQ) nPY) nPB) nPC
private abbrev j7:=a7 nPm nPe
private abbrev lw:=a9 (ab (a7 nPh nPK))
private abbrev ly:=ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 j6 (ai (-3) 4)) (ai (-15) 5)) (ai (41) 6)) (ai (-100) 7)) (ai (-41) 8)) (ai (-41) 9)) (ai (100) 11)) (ai (11) 12)) (ai (-85) 13))
private abbrev lz:=a9 (aj cy (ab (a7 nPA nPC)))
private abbrev lS:=aj (ab (a7 nPF (ak 0))) (ab (a7 nPS nPk))
private abbrev j8:=aj (ab (a7 nPU nPH)) (ab (a7 nPd nPI))
private abbrev lT:=aj (ab (a7 nPU (ak 2))) (ab (a7 nPd (al 2)))
private abbrev aH:=al 20
private abbrev nPt:=ak 20
private abbrev nPw:=ak 21
private abbrev aI:=al 19
private abbrev nP0:=ak 19
private abbrev nP5:=al 21
private abbrev eJ:=ai (-4) 7
private abbrev j9:=a9 (ab (a7 gm aQ))
private abbrev ja:=a7 (a7 (a7 nPA (ai (-8) 0)) nPp) nPo
private abbrev lU:=a9 (ab (a7 nPY nPL))
private abbrev lV:=a9 (ab (a7 (a7 nPF nPM) nP0))
private abbrev lW:=a7 (a7 aS nPK) nPR
private abbrev lX:=a7 (a7 aT nPD) nPJ
private abbrev lY:=a7 (a7 (a7 (a7 nPY (ai (3) 14)) a_) (ai (-4) 19)) nPt
private abbrev lZ:=ab (a7 (ai (-4) 2) nPB)
private abbrev l_:=a9 (ab (a7 e5 nPG))
private abbrev m8:=a7 (a7 (a7 (a7 nPN nPR) nPn) nPt) nPw
private abbrev m9:=a7 (a7 (a7 (a7 nPP nPJ) nPr) aH) nP5
private abbrev ma:=a9 (ab (a7 (a7 nPZ nP3) nPn))
private abbrev mb:=a9 (ab (a7 (a7 nPF bI) nPr))
private abbrev mf:=a9 (ab (a7 cm nPQ))
private abbrev mi:=a9 (ab (a7 eJ nPn))
private abbrev mj:=a9 (ab (a7 (a7 nPX eB) nPr))
private abbrev jc:=a7 (a7 nPL nPR) nPt
private abbrev mq:=a9 (ab (a7 nPD nP0))
private abbrev ms:=a7 (a7 nPQ hE) nPR
private abbrev my:=a7 (a7 nPE nP4) nPJ
private abbrev mB:=a7 (a7 (a7 nPX (ai (4) 6)) nPK) nPn
private abbrev mC:=a9 (ab (a7 nPU nPj))
private abbrev mD:=a9 (ab (a7 (a7 (a7 (ai (-4) 6) nPD) nPj) nPr))
private abbrev mI:=a9 (aj (ab (a7 nPX nPG)) (aj (ab (a7 nPs nPB)) (aj (ab nPr) (aj (ab (a7 eB nPr)) (aj (ab (a7 (a7 nPS eJ) nPn)) (ab nPC))))))
private abbrev mN:=a9 (aj (ab nP0) eD)
private abbrev mO:=a9 (ab (a7 nPg nPL))
private abbrev mP:=aj (ab (a7 nPA nPK)) (aj gh (aj (ab iT) (aj i7 (aj eD (aj (ab (a7 nPd nPE)) (ab ei))))))
private abbrev mR:=a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ja (ai (-64) 4)) (ai (14) 10)) nPD) (ai (9) 12)) (ai (-3) 13)) (ai (-66) 14)) (ai (-19) 15)) (ai (-21) 16)) (ai (-6) 17)) (ai (52) 19)) (ai (17) 20)
private abbrev mU:=aj (ab (a7 nPS nPi)) (ab (a7 nPF nPe))
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 28000000
set_option maxRecDepth 18000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugQ
variable {i b v k r e w g a z u n D c h y ht tw M cr height mark pure out ch fer sy:ℤ}
private def dp:=a8 13 (a8 6 (a8 3 (a8 1 nP6 (a8 2 ci aP)) (a8 4 ji (a8 5 jk cj))) (a8 9 (a8 7 jl (a8 8 g6 nP1)) (a8 11 (a8 10 (a9 (ab (a7 b9 nPR))) (a9 (ab (a7 (ai (4) 5) nPJ)))) (a8 12 g7 g8)))) (a8 20 (a8 16 (a8 14 (a9 (ab (a7 (a7 nPZ ba) nPC))) (a8 15 (a9 (ab (a7 (a7 nPF aQ) nPO))) nP8)) (a8 18 (a8 17 (a9 (ab (a7 (a7 (am 7) (ai (8) 2)) nPQ))) nP9) (a8 19 (a9 be) (a9 (ab (a7 hR nPN)))))) (a8 23 (a8 21 (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aC (ai (-2) 1)) g9) (ai (7) 7)) nPI) bf) (ai (-25) 10)) (ai (-12) 11)) (ai (-3) 12)) (ai (18) 14)) (ai (6) 15)))) (a8 22 nPf (a9 gb))) (a8 25 (a8 24 cq dY) (a8 26 aR (a9 (aj (ab (a7 nPa aS)) (ab (a7 cv aT))))))))
private theorem eV (c:Int.Internal.Linear.Context) (h:present c dp):False:=
 sumFalse c dp
  (WD 21 (jI 132227 0x54c8) (WD 22 (jI 398723 0x790010) (WD 23 (jI 131716 0x408e0a) (WD 24 (WD 25 (WD 26 (jI 656016 0x7440a067c1812214026e1cba4204291) (jI 664208 0x1763f3092c01e6998c51110292444)) (jI 664462 0xb387e304202de1aa2414490e8)) (jI 664205 0x318fcc220580ad10b0292444)))))
  h (by decide +kernel)
private def dA:=a8 16 (a8 8 (a8 4 (a8 2 dZ (a8 3 ci bj)) (a8 6 (a8 5 aP gi) (a8 7 gl g6))) (a8 12 (a8 10 (a8 9 nP1 aU) (a8 11 jm g7)) (a8 14 (a8 13 g8 (a9 (ab jo))) (a8 15 hU nP8)))) (a8 24 (a8 20 (a8 18 (a8 17 cw bl) (a8 19 cx e6)) (a8 22 (a8 21 jp (a9 (aj (ab (a7 (ai (-5) 9) (ai (4) 12))) (ab (a7 (a7 aV nPB) nPP))))) (a8 23 (a9 (aj (ab (a7 hR nPN)) (ab (a7 go nPN)))) (a9 (ab jt))))) (a8 28 (a8 26 (a8 25 nPf bm) (a8 27 (a9 hW) (a9 (aj (ab (a7 nPF nPO)) (ab gp))))) (a8 30 (a8 29 aW (a9 gq)) (a8 31 aX (a9 gx)))))
private theorem eW (c:Int.Internal.Linear.Context) (h:present c dA):False:=
 sumFalse c dA
  (WD 21 (WD 24 (jI 132227 0x60c8) (jI 668301 0x70ca5f887ef1c017be62f19bc)) (WD 25 (jI 132229 0x1412824) (WD 24 (jI 132227 0x60c8) (WD 26 (jI 397967 0x11103003d4f62aad1b06c) (WD 27 (jI 799377 0x1461c70c9004dfbc734714b5598e028c) (WD 28 (jI 132227 0x418e) (WD 29 (jI 529041 0xb0f4411c928fa269e8ed00) (WD 30 (WD 22 (jI 533391 0x305bc304210fe70c92a25249e8) (WD 31 (jI 664464 0x8605bc5084d6f8830c89489489318) (jI 397966 0x1005e4a5df628ad1b06c))) (jI 394124 0xf48093e4836a028068)))))))))
  h (by decide +kernel)
private def dB:=a8 17 (a8 8 (a8 4 ju (a8 6 (a8 5 (a9 (ab gz)) (a9 (ab jw))) jx)) (a8 12 (a8 10 (a8 9 (a9 (ab jA)) e7) (a8 11 aU hZ)) (a8 14 (a8 13 i0 i1) (a8 15 i2 (a8 16 cw i3))))) (a8 25 (a8 21 (a8 19 (a8 18 cx e6) (a8 20 nPy (a9 cy))) (a8 23 (a8 22 (a9 jC) jE) (a8 24 jF (a9 jG)))) (a8 29 (a8 27 (a8 26 (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 jr (ai (7) 6)) nPb) bq) (ai (-25) 9)) (ai (-12) 10)) (ai (-3) 12)) (ai (18) 14)) (ai (6) 15)))) nPf) (a8 28 bt (a9 gK))) (a8 31 (a8 30 aX bm) (a8 32 (a9 gN) (a8 33 (a9 jH) e9)))))
private def n8:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 1
private theorem fb (c:Int.Internal.Linear.Context) (h:present c dB):False:=
 sumFalse c dB
  (n8 0xa972e5cb973a68e071180adec5683602e00184e3019fd000440020584037db224008120c0bf68e07260600ff803d6b246c1b00184a341dfd000440020584037db224008120c0bf78d09c05473ec5683602e00184e3019f6c89002048302fda3628806101f807eb60b02006138d06bdf3060c183a89fac10c166093ea1862d149e8008238f087e040b9e4c0833a8faa1428a2c8c18c00519c7847f097a018408a3dcad842a00184e341af46070dc80021a1ea10a84d30800a138f083e0c2050067830824019d21422e090008121c10f830820019d3da4200a884c840100e2c15f6c89002048302fe0ba05006782e824019dd3470388c056f62b41b017000c27180cfe8002200102c201bed912004090605f9a9658020241819f05d040033ae60b972e70b9a3a1c4602b7b15a0d80b8006138c067c7260600ff803d6b246c1b00184a341df6c89002048302fd83060d241024206014f027a5090508082d0298115e00310e442bf6c89002048302fe0c2050067830824019e0150809840527882409821c1eb810c31460030ce442afd000440020584037e0ba05006782e824019da3874388c056f62b41b017000c27180cf9a9658020241819fa000880040b0806fb6448010241817f061040033c1741000ce55)
  h (by decide +kernel)
private def dC:=a8 20 (a8 10 (a8 5 (a8 2 dZ (a8 3 ci (a8 4 bj jJ))) (a8 7 i8 (a8 8 gi (a8 9 gl g6)))) (a8 15 (a8 12 (a8 11 nP1 aU) (a8 13 jm (a8 14 g7 g8))) (a8 17 (a8 16 (a9 (ab jo)) hU) (a8 18 nP8 (a8 19 cw bl))))) (a8 30 (a8 25 (a8 22 (a8 21 e6 (a9 (ab (a7 gT nPP)))) (a8 23 (a9 (ab (a7 go nPN))) (a8 24 (a9 (ab (a7 (a7 (a7 nPT nP4) dV) nPN))) (a9 (ab (a7 jL (ai (-5) 15))))))) (a8 27 (a8 26 (a9 (ab jt)) nPf) (a8 28 (a9 gq) (a8 29 (a9 jN) (a9 (aj (ab (a7 (am 5) nPO)) (ab (a7 bo nPC)))))))) (a8 35 (a8 32 (a8 31 cH (a9 gN)) (a8 33 aW (a8 34 bm e9))) (a8 37 (a8 36 (a9 (aj (ab (a7 nPU nPc)) (ab (a7 nPd nPh)))) (a9 jO)) (a8 38 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 dW nPa) nPb) nPQ) bx) nPK) (ai (2) 14)) nPP)) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPk nPW) nPV) nPE) nP2) nPD) (ai (-2) 14)) nPN)))) (a8 39 aX bA)))))
private theorem fh (c:Int.Internal.Linear.Context) (h:present c dC):False:=
 sumFalse c dC
  (WD 26 (jI 132227 0x60ca) (WD 27 (WD 28 (WD 29 (WD 30 (jI 398471 0x158106814093) (WD 31 (WD 32 (jI 394124 0x612991a8a248405641) (WD 33 (jI 263051 0x133685011c0008b21) (jI 664466 0x8c1e036c609818beb0c7102128934fe61))) (jI 803473 0x219805585003c95f6c591160410932a9e22))) (jI 934545 0x79331c19c223c9fae1c797220e6357e81)) (jI 533135 0x488c20078bee35906657c0cc)) (WD 33 (WD 31 (WD 30 (jI 263303 0x9810581b3) (WD 29 (WD 34 (jI 803730 0x238f3c1920c04c0bc4c0c700c30005c64f4638) (jI 660368 0xec77a012c965507984a2582c3a5f62)) (WD 34 (WD 35 (WS 13 3 0x4119074820) (WD 36 (jI 918416 0x98098b21ea4218a1202022dd94e8487644b3d512) (jI 668808 0xa28c6180a2a0511c6))) (jI 926354 0x6f96684bec2525017a3ee305ee42b2ae803c6e)))) (jI 795280 0x5356803d798499447dc6b2152ad8f86e)) (WD 36 (WD 37 (jI 132231 0x788708442) (jI 398223 0x4157d89bcc25272a6300f8)) (WD 38 (WS 14 3 0x204c2120818) (WD 39 (WS 13 3 0x4139098824) (jI 529039 0x1e03381123b1420b8a60a4)))))))
  h (by decide +kernel)
theorem kUO
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (flat:g=4->z=0->u=0->2<=D/\(4<=n->6<=D)) :
 0<=12*k+3*r-e-6*w-3*g+25*i-7*b-18*v+a-(a%2)+2*(1*D)+2*(g-g%8):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=(-b)+i:=by clear * - bi;omega
  have f2:0<=1+(-e):=by clear * - eu;omega
  have f3:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f4:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f5:0<=r:=by clear * - rn;omega
  have f6:0<=i+k:=by clear * - ki;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=(-4)*(z/4)+z:=by clear * - zd;omega
  have f10:0<=(4)*(z/4)+(-z):=by clear * - zd;omega
  have f11:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f12:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f13:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f14:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f15:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f16:0<=7+(8)*(g/8)+(-g):=by clear * -;omega
  have f17:0<=g:=by clear * - g0;omega
  have f18:0<=(-g):=by clear * - g0;omega
  have f19:0<=i+r+(-w):=by clear * - wi;omega
  have f20:0<=(-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w:=by clear * - bad g0;omega
  have f21:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f22:(0<=(-1)+(-(g/8))\/0<=(g/8)):=by clear * -;omega
  have f23:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f24:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have f25:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have f26:(0<=(u/2)+(-2)*(z/4)\/0<=(-1)+(-(u/2))+(2)*(z/4)):=by clear * -;omega
  exact eV (a8 8 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/8)) (a9 ((r-e)/2)))) (a8 6 (a8 5 (a9 (u/2)) (a9 (z/4))) (a8 7 (a9 a) (a9 b)))) (a8 12 (a8 10 (a8 9 (a9 e) (a9 g)) (a8 11 (a9 i) (a9 k))) (a8 14 (a8 13 (a9 r) (a9 u)) (a8 15 (a9 v) (a8 16 (a9 w) (a9 z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=a:=by clear * - an;omega
  have f9:0<=z:=by clear * - zn;omega
  have f10:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f11:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f12:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f13:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f14:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f15:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f16:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f17:0<=(-4)+g:=by clear * - ge gd;omega
  have f18:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=(-g)+r:=by clear * - far;omega
  have f21:(0<=(-5)*g+(4)*r\/0<=(-2)*g+r+w):=by clear * - far;omega
  have f22:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have f23:0<=(-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w:=by clear * - bad ge;omega
  have f24:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f25:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have f26:(0<=3+(-w)\/0<=(-4)+w):=by clear * -;omega
  have nB:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have nJ:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have nC:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have nH:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have nF:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  exact eW (a8 8 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a9 (g/8)))) (a8 6 (a8 5 (a9 ((r-e)/2)) (a9 (u/2))) (a8 7 (a9 a) (a9 b)))) (a8 12 (a8 10 (a8 9 (a9 e) (a9 g)) (a8 11 (a9 i) (a9 k))) (a8 14 (a8 13 (a9 r) (a9 u)) (a8 15 (a9 v) (a8 16 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,nB⟩⟩,⟨⟨nJ,nC⟩,⟨nH,nF⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f14:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f15:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f16:0<=(-4)+g:=by clear * - ge gd;omega
  have f17:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f18:0<=(-z):=by clear * - zz;omega
  have f19:0<=u:=by clear * - near;omega
  have f20:0<=(-u):=by clear * - near;omega
  have f21:(0<=(-a)+(-2)*g+n+r+w\/0<=(-2)*g+i+(2)*n+r):=by clear * - near;omega
  have f22:0<=D+(-g)+i+r:=by clear * - near;omega
  have f23:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-1)+z\/(0<=(-1)+(-z)\/(0<=3+(-n)\/0<=(-6)+D))))):=by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f24:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-1)+z\/(0<=(-1)+(-z)\/0<=(-2)+D)))):=by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f25:0<=(-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w:=by clear * - bad ge;omega
  have f26:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nB:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have nJ:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have nC:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have nH:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have nF:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have nR:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  have nU:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  exact fb (a8 8 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a9 (g/8)))) (a8 6 (a8 5 (a9 ((r-e)/2)) (a9 a)) (a8 7 (a9 b) (a9 e)))) (a8 12 (a8 10 (a8 9 (a9 g) (a9 i)) (a8 11 (a9 k) (a9 n))) (a8 14 (a8 13 (a9 r) (a9 u)) (a8 15 (a9 v) (a8 16 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨nB,nJ⟩⟩,⟨⟨nC,nH⟩,⟨nF,⟨nR,nU⟩⟩⟩⟩⟩⟩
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
  have f12:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f19:0<=(-4)+g:=by clear * - ge gd;omega
  have f20:0<=(-z):=by clear * - zz;omega
  have f21:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f22:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f23:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f24:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f25:0<=(-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w:=by clear * - bad ge;omega
  have f26:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nB:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have nJ:(0<=4+(-r)\/0<=(-5)+r):=by clear * -;omega
  have nC:(0<=5+(-u)\/0<=(-6)+u):=by clear * -;omega
  have nH:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have nF:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have nR:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have nU:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have o0:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have o2:(0<=2+(-(u/2))\/0<=(-3)+(u/2)):=by clear * -;omega
  have o3:(0<=4+(-g)\/0<=(-5)+g):=by clear * -;omega
  have o1:(0<=(-1)+(-(a/2))+((r-e)/2)+b+(-g)+(-2)*i+(-k)+(2)*v+w\/0<=(a/2)+(-((r-e)/2))+(-b)+g+(2)*i+k+(-2)*v+(-w)):=by clear * -;omega
  have o4:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have n_:(0<=(-(g/8))\/0<=(-1)+(g/8)):=by clear * -;omega
  exact fh (a8 8 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a9 (g/8)))) (a8 6 (a8 5 (a9 ((r-e)/2)) (a9 (u/2))) (a8 7 (a9 a) (a9 b)))) (a8 12 (a8 10 (a8 9 (a9 e) (a9 g)) (a8 11 (a9 i) (a9 k))) (a8 14 (a8 13 (a9 r) (a9 u)) (a8 15 (a9 v) (a8 16 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨nB,⟨nJ,nC⟩⟩⟩⟩,⟨⟨⟨nH,nF⟩,⟨nR,⟨nU,o0⟩⟩⟩,⟨⟨o2,o3⟩,⟨o1,⟨o4,n_⟩⟩⟩⟩⟩⟩
private def dD:=a8 23 (a8 11 (a8 5 (a8 2 (a8 1 aY nPv) (a8 3 il (a8 4 nPz gV))) (a8 8 (a8 6 bu (a8 7 aP (a9 (ab (a7 (a7 bB nPH) nPC))))) (a8 9 (a9 (ab (a7 (a7 bC nPI) nPO))) (a8 10 nPy jQ)))) (a8 17 (a8 14 (a8 12 im (a8 13 nP1 (a9 (ab (a7 b9 nPj))))) (a8 15 (a9 (ab (a7 (ai (4) 5) nPl))) (a8 16 gW hx))) (a8 20 (a8 18 nP8 (a8 19 (a9 (ab (a7 (a7 nPX (ai (4) 4)) nPM))) (a9 (ab (a7 (a7 (am 7) (ai (8) 1)) nPQ))))) (a8 21 (a9 (aj (ab (a7 (a7 nPu nPC) ef)) (ab (a7 (a7 (a7 (a7 nPH nPE) nPD) nPC) nPJ)))) (a8 22 nP9 (a9 be)))))) (a8 34 (a8 28 (a8 25 (a8 24 (a9 (aj (ab nPR) (ab (a7 nPB nPR)))) (a9 (aj aZ (ab gp)))) (a8 26 (a9 (ab (a7 (a7 eg nPI) nPM))) (a8 27 (a9 (ab (a7 (a7 (a7 nPF eh) nPH) nPL))) io))) (a8 31 (a8 29 (a9 (aj (ab (a7 (a7 nPA (ai (-4) 4)) nPL)) (ab nPT))) (a8 30 (a9 (aj (ab (a7 (a7 nPU (ai (4) 4)) nPM)) (ab (a7 nPF nPT)))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aC (ai (-16) 1)) (ai (7) 7)) bq) cF) (ai (-6) 10)) (ai (-24) 11)) (ai (-8) 12)) hB) (ai (16) 15)) cN))))) (a8 32 dY (a8 33 (a9 gb) nPf)))) (a8 40 (a8 37 (a8 35 (a9 jR) (a8 36 (a9 (aj (ab (a7 hC (al 2))) (ab (a7 nPp (ak 2))))) (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 hV nP7) aS) nPI) cO) hE) a_)) (ab (a7 (a7 (a7 (a7 (a7 (a7 (ak 2) nPx) aT) nPH) nPu) nP4) cP)))))) (a8 38 (a9 (aj (ab (a7 (a7 ei (ai (-3) 4)) nPL)) (ab (a7 (a7 ip (ai (3) 4)) nPM)))) (a8 39 (a9 iy) (a9 (aj (ab (a7 (a7 (a7 hC nPD) nPB) cP)) (ab (a7 (a7 (a7 nPp nPK) nPG) a_))))))) (a8 43 (a8 41 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 nPp nPo) nPc) nPK) nPG) nPP)) (ab (a7 (a7 (a7 (a7 (a7 hC nPg) nPh) nPD) nPB) nPN)))) (a8 42 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 nPA nPg) (ai (-3) 5)) cO) nPO) nPL) nPR)) (ab (a7 (a7 (a7 (a7 (a7 nPo (ai (3) 5)) nPu) nPC) nPM) nPJ)))) aG)) (a8 44 (a9 (aj (ab (a7 nPa nPc)) (ab (a7 cv nPh)))) (a8 45 el (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 cQ nPa) nPc) nPQ) nPK) nPG) nPP)) (ab (a7 (a7 (a7 (a7 (a7 (a7 gD nPW) nPh) nPE) nPD) nPB) nPN)))))))))
private def mW:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem fi (c:Int.Internal.Linear.Context) (h:present c dD):False:=
 sumFalse c dD
  (WD 28 (WD 31 (jI 398723 0x7a4093) (WD 32 (jI 132484 0xd80046) (WD 33 (WS 13 3 0x4109044818) (WD 23 (mW 0x2209043f004b4d5921c1880041245036ec1d087e0016891d5921c1880041245036f188e63c11800816140f7914255683abcab17c230248427440180136b06c11c1423d1a201063910c9e6289d3a5c46cb0292a008e8a49c4fa41f0014471c123d8b57e01ffc5a311218411ac1c4231f2b4b8dd4c45f27d2b90020a7221abe0a4e10d0060902802024502cefaf04f804a80b9301dc131c001007180fbce7a71ae6290023844315a058006138e079c774924056324067531800180e2c1b74e616e1852451984be83071b71b30800a338f095c9cbe2048074964958057ccf90a200288e342371b67801fc450040386049f29088022840081220117752235051fc5050f0211670f2f238727a209742e0014072013bff14243c08459c3cac861c9e902dd0b800501c804ef5a3ad36001117a0015600ce0a0604c204d4880310e442a750bad26f6a1071c73c74484808e010471a103aeb44d6a10734f1d20002380411c603ae99456005ec02be6929431001047160ebe5211004508010244022f22528acd7a8e2226038bf8195cb61307b239475f14088f6401ca722183d08d48fcc08c4082a00f0a4a9a24d0a60988028ce40257987827c0255e5c980ae0c131c001007180fb902529a4242082a34973d00850683100519c804ae3af09268048a48e796033898c000c071e10b8b968c5040e1c38f0e84a8041245838f30f0428f0095793220339463800200e301f78d4aa568f4b9e24578054109f101b11245212c59e200c33910a9f3c30d28304b1f008e4165f138c0f2396923480394e402c7a10c121ca21244be0213525c1c06423ca8aa842be401c072017bcead60240029abcf0c91c0e600c29180db9e73c51b9870c848030a4482ce715b761a19262063600c07160c3f56bc6674d909c400301c502cf3a811c2bb2f1e02404a3010e100da0608c55a3100721c8056e46006c8a0040b0a07b8ee92480ac6480cea63000301c5836f9e1920c0080b08073e5211004508010244022e4f) (mW 0x4412087e00969ab2438310008248a06de3302398f046002058503de4509c636b6830007e1205c00807160c3a874c4a4118015804e2a022898c000c07200fbcc3c13e012af2e4c05706098e0008038c07deb09daf48b001069806d06322e186000519c7846f48fcc08c4082a00f0a4a9a24d0a60988028ce40257204a53484841054692e7a010a0d06200a3390095e61e0851e012af264406728c7000401c603ef52b7ddea086012e67963a8093c34a400411c8044f9e1869418258f804720b2f89c60791cb491a401ca720163acfce882212ce5b63a88d2000411c703cea2756c930039c4081108004048a059f39e20d704204704010122816770addcc1846124293006138c061e756c930039c4081108004048a059cf39e28dcc386424018522416738adbb0d0c931031b006038b061d6510642899a362c401812241777499456005ec02be6929431001047160ebc8a16943f013c982146820e28e5f2d38f5847ca92f400619c8056e27c04f5f080791c262bf37c912633109dc93cb59a3001ca720193a793c7c20240605186f809ecfa214400519c704ae46006c8a0040b0a07be5211004508010244022e31))))) (mW 0x427d5201420987c00ad75634a4188004124583afb0008c0040b0806b9210fc00ad75614b41880041245036ef4812600c2b0606ba08482240c015e09))
  h (by decide +kernel)
private def dF:=a8 28 (a8 14 (a8 7 (a8 3 (a8 1 aY (a8 2 nPv il)) (a8 5 (a8 4 nPz gV) i8)) (a8 10 (a8 8 jS (a8 9 jT im)) jV)) (a8 21 (a8 17 (a8 15 gW (a8 16 hx nP8)) (a8 19 (a8 18 iI iK) (a8 20 bD (a9 (aj (ab (a7 (a7 nPD nPC) nPJ)) (aj (ab (a7 (a7 (a7 (a7 nPH aD) nPu) nPC) ef)) (ab (a7 (a7 (a7 jW (ai (10) 11)) (ai (8) 13)) (ai (-10) 16))))))))) (a8 24 (a8 22 bl (a8 23 bE cT)) (a8 26 (a8 25 hI (a9 (ab (a7 nPQ nPC)))) (a8 27 (a9 (aj (ab (a7 (a7 aV nPC) nPR)) (ab (a7 (a7 aV nPD) nPC)))) jX))))) (a8 42 (a8 35 (a8 31 (a8 29 jZ (a8 30 io (a9 j_))) (a8 33 (a8 32 (a9 ka) kb) (a8 34 nPf ew))) (a8 38 (a8 36 (a9 kc) (a8 37 bF aG)) (a8 40 (a8 39 aR (a9 kf)) (a8 41 eA (a9 kg))))) (a8 49 (a8 45 (a8 43 cH (a8 44 aW (a9 (aj (ab (a7 (am 6) nPJ)) (ab (a7 b7 nPR)))))) (a8 47 (a8 46 (a9 jN) el) (a8 48 (a9 (aj (ab (a7 (a7 (a7 nPW (ai (3) 5)) nPI) nPM)) (ab (a7 (a7 (a7 iL (ai (-3) 5)) nPH) nPL)))) cU))) (a8 52 (a8 50 (a9 (aj (ab (a7 nPq nPJ)) (ab (a7 nPs nPR)))) (a8 51 (a9 (aj (ab (a7 (a7 (a7 nPS (ai (3) 4)) nPc) nPL)) (ab (a7 (a7 (a7 nPF (ai (-3) 4)) nPh) nPM)))) (a9 (aj cB (ab cv))))) (a8 54 (a8 53 (a9 kh) (a9 (aj (ab (a7 (a7 (a7 (am 6) nPo) aQ) nPc)) (ab (a7 (a7 (a7 b7 nPg) ba) nPh))))) (a8 55 (a9 (aj (ab (a7 (am 5) nPG)) (ab (a7 bo nPB)))) (a9 hJ))))))
private def n5:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem fk (c:Int.Internal.Linear.Context) (h:present c dF):False:=
 sumFalse c dF
  (WD 26 (WD 30 (WD 31 (WS 12 2 0x83e82a) (WD 31 (WD 33 (WS 13 3 0x4109040814) (WD 34 (WS 14 3 0x204420f881a) (jI 533387 0xb84025b4d7e0b28e188))) (WD 33 (WS 13 3 0x4109040814) (WD 35 (WD 36 (WD 31 (WD 37 (jI 668560 0x8cf64800e3497959e9c08f1e0ec7c81) (WD 40 (jI 263557 0x62019c492) (WS 14 3 0x205020f883c))) (n5 0x7cf84005d4b85f53ca386200208e2c1afd09982c04f8c4025b55f53c64880208e2c1cf9b06602300102c281ffa52a221c1818230020243021f9d6ab60b19355cbdb3728509fc4c610ec0278a5cf048084ea27c4e4284e738a1ea0910b00020c7241cfcfe31360b809f4b78200aa1f1ca873e27ee4c300030ce482efbf8c482e033f0200aa26392e39f16a0a8e15400519c9059f6012218030408086004058905ffa85914060d6ed65068c20f0580c1602018891a137f7c22b1801016100efa8508c67c13dc459e120411dc0813d51d6088a302001c891c16fca17c39c8af02002a820e5e544c1640028d23825f8b6f818030b0780c0202158151052079a04f4d1700050249061f2124408039444890a6004058a067fda40b8c0080b08077ef6839b365f135c0802abcf9f16a651f3860800c33900a3e4261dcb12360104b0a097f7c22b1801016100ef9b06602300102c281ff1929d84e04015009fc21c0631109f3860800c33900a7f73266c192384d03020e28228200809180cfcd833011800816140ffde39af9108a5d9010f4a8a0a351080519c6847fed205c6004058403bf7aa60c55942858279e8f7ce82fabfc93e9093a3752803f00e538d0a7f438d1be505d5f89d24946aa007e014671a117d4330bc0e19bd8097014022444c398b205ce612d4245080418e4834fe4cccf94409240080b0a087c4005019029c420980100e2817ff6902e300202c201df471363e0bf6fd35ab8140451139dcee7715aa6ca0b2800e53920cfe6c19808c0040b0a07fc69137311004f061865965b9840208e3420fef8456300202c201dfb4ea4690054a1f0a3c033a13e70c10018671a11fee5e30824b8580be043042bb007f008238b07ffbe1158c0080b08077dfbf8c69001c6932b8de79f12c8f0c20028ce4026fd4ad6142825520b1fc9d016f800a048705fe4b04373216b000c290e09fe803e5a000812180efdc3f2fdd5640150e4641f1c4a9e7c48057c28400619c885bf1f0bc9ca28045b41f878cf047214d30800a239109ff0c661008e2084a52e42008071a0d7f4832b1401016100ef99ee3c1d9200a8119177c09cf0337cb8f01d83e4080719c9061f83e83c018e5d)) (jI 668561 0x1f8ec90054782f2b3d3811e3c1d39a7c81)) (WD 34 (jI 533389 0x261e10097147dcf14b42188) (jI 533387 0xb84025b4d7e0b28e188)))))) (n5 0x853a30b2802b8abea78c90c400411c5835fc1110e0c0c118010121810fe6a92a6849c0400569d4ccc510860002012301ffd6514944293f33f75b5cf048082e8ce69f1390a139ce287a82442c000831c906ff1b8fcbf6ed6f0400d1e67c72a1cf89fb930c000c33920b3fb9409fe8402bea5cf048082eaa7c4e4284e338ce287a82442c000831c886ffff1b015e96f0400d53e3950e3c789fb930c000c33910afefe2ab87dd2e0400d264fce8c18b3098610014672414fc53fb1ae0400d57c725c71e3c5a84c300028ce4427f9f0bc95608025c01f878cf087008e698400511c8051f7e1782001a162440018382078d9796110100a34900a7ee5f049e06023642fe820e22302e66083e0010092214fcd833011800816140ff928802ad1b852e0279a2646000401c603ff4109040814029e1d)) (jI 394124 0xaa939e82280693458))
  h (by decide +kernel)
private def dH:=a8 17 (a8 8 (a8 4 (a8 2 (a8 1 nP9 e7) (a8 3 (a9 (ab (a7 nPc nPE))) bj)) (a8 6 (a8 5 (a9 cW) (a9 (ab (a7 (a7 nP7 nPi) nPB)))) (a8 7 (a9 (ab (a7 (a7 nPx nPe) nPG))) cj))) (a8 12 (a8 10 (a8 9 (a9 (ab (a7 (a7 (a7 (a7 nPc bf) nP2) dV) nPN))) (a9 cB)) (a8 11 aU (a9 (ab (a7 ep nPV))))) (a8 14 (a8 13 i0 i1) (a8 15 kj (a8 16 bD (a9 (ab (a7 nPm nPb)))))))) (a8 26 (a8 21 (a8 19 (a8 18 bE e6) (a8 20 nPy (a9 cy))) (a8 23 (a8 22 (a9 gh) (a9 (aj (ab (a7 (a7 (a7 (a7 nPW cZ) nPD) nPB) nPP)) (ab (a7 (a7 (a7 cZ nPE) nPu) nPB))))) (a8 24 (a9 (ab (a7 (a7 nPU nPI) nPK))) (a8 25 (a9 (aj i6 (ab (a7 nPd nPI)))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aC g9) (ai (7) 5)) (ai (3) 6)) eB) (ai (-6) 8)) (ai (-24) 9)) (ai (-8) 10)) (ai (-5) 12)) (ai (16) 14)) di))))))) (a8 30 (a8 28 (a8 27 (a9 kk) cU) (a8 29 nPf (a9 kl))) (a8 32 (a8 31 (a9 (aj (ab (a7 nPq nPV)) (ab (a7 nPs nPb)))) bG) (a8 33 bA (a8 34 aG cq)))))
private theorem fo (c:Int.Internal.Linear.Context) (h:present c dH):False:=
 sumFalse c dH
  (WD 22 (WD 26 (jI 393873 0x806957739c0b598a00f47030) (WD 27 (jI 132484 0x813044) (WD 28 (jI 132227 0x7489) (WD 29 (jI 533138 0x2221685642200e1e85307d1fa1) (WD 30 (WD 31 (jI 668561 0x14603222b881821d07d406102075a318) (jI 529293 0x108c2642b2baf723a4a2988)) (jI 668561 0x14203222b8818223ea03081039d1a318)))))) (WD 24 (WD 32 (jI 525198 0x1f00b0a2238d0e02003265892) (WD 28 (jI 132227 0x7489) (WD 33 (jI 533388 0x34481984c78587ece1870) (jI 394124 0x22b28160ce7e692470)))) (WD 28 (jI 132227 0x7489) (WD 34 (jI 132484 0xe80044) (jI 394125 0x2d2806081bb298052478)))))
  h (by decide +kernel)
private def dI:=a8 33 (a8 16 (a8 8 (a8 4 (a8 2 (a8 1 aY nPv) (a8 3 il nPz)) (a8 6 (a8 5 gV aP) (a8 7 jS jT))) (a8 12 (a8 10 (a8 9 im nP1) (a8 11 eo iz)) (a8 14 (a8 13 es gW) (a8 15 hx nP8)))) (a8 24 (a8 20 (a8 18 (a8 17 iI iK) (a8 19 bD bl)) (a8 22 (a8 21 cT hI) (a8 23 (a9 (ab (a7 (a7 i9 nPC) nPR))) (a9 (ab (a7 (a7 (a7 nPe aD) nPO) nPJ)))))) (a8 28 (a8 26 (a8 25 ko (a9 (ab (a7 (a7 (a7 jK (ai (5) 11)) (ai (4) 13)) (ai (-5) 16))))) (a8 27 (a9 (aj aZ iN)) jX)) (a8 30 (a8 29 jZ io) (a8 31 (a9 j_) (a8 32 (a9 ka) kb)))))) (a8 50 (a8 41 (a8 37 (a8 35 (a8 34 (a9 iy) nPf) (a8 36 ew kp)) (a8 39 (a8 38 (a9 (aj (ab (a7 (am 14) nPM)) (ab (a7 (ao (am 15)) nPL)))) (a9 kc)) (a8 40 (a9 (aj (ab (a7 nPm nPW)) (ab (a7 nPX nPa)))) (a9 (aj (ab (a7 (am 11) nPJ)) (ab (a7 (ao (am 12)) nPR))))))) (a8 45 (a8 43 (a8 42 (a9 (aj (ab (a7 cQ (al 2))) (ab (a7 gD (ak 2))))) (a9 (aj (ab (a7 (am 9) nPO)) (ab (a7 (ao (am 10)) nPC))))) (a8 44 (a9 (aj (ab (a7 nPX nPo)) (ab (a7 nPm nPg)))) (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (am 11) nPb) nPE) cO) nPO) nPM)) (ab (a7 (a7 (a7 (a7 (a7 (ao (am 12)) nPV) nPQ) nPu) nPC) nPL)))))) (a8 47 (a8 46 (a9 iO) (a9 kg)) (a8 48 (a9 (aj (ab (a7 (am 8) nPO)) (ab (a7 (ao (am 9)) nPC)))) (a8 49 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 hT bC) nPI) aV) nPK) nPB) dj) (ai (2) 16))) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPZ bB) nPH) aD) nPD) nPG) bH) ef)))) (a9 (aj (ab (a7 (am 12) nPQ)) (ab (a7 eC nPE))))))))) (a8 58 (a8 54 (a8 52 (a8 51 bG aG) (a8 53 (a9 (aj (ab (a7 nPs nPW)) (ab (a7 nPq nPa)))) (a9 (aj (ab (a7 (am 17) nPJ)) (ab (a7 (ao (am 18)) nPR)))))) (a8 56 (a8 55 (a9 (aj (ab (a7 nPq nPo)) (ab (a7 nPs nPg)))) (a9 (aj (ab (a7 bo nPW)) (ab (a7 (am 5) nPa))))) (a8 57 aR e9))) (a8 62 (a8 60 (a8 59 cU (a9 gK)) (a8 61 eA (a9 jR))) (a8 64 (a8 63 (a9 kh) kq) (a8 65 (a9 (aj (ab (a7 (a7 (a7 nPS nPW) nPc) nPI)) (ab (a7 (a7 (a7 nPF nPa) nPh) nPH)))) (a8 66 cH (a9 (aj (ab (a7 nPS nPW)) (ab (a7 nPF nPa))))))))))
private def je:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 7 1 2
private theorem fs (c:Int.Internal.Linear.Context) (h:present c dI):False:=
 sumFalse c dI
  (WD 30 (WD 31 (WS 12 2 0x83e826) (WD 31 (je 0x1111921293b0892a1401016100efa92b2c2d2e2f30312a36373c4e04f96628ca91df102ca10325300e079c400511c9059ff029ce65713498c7ee27506a39f869e8008139109ff2d1010a0040d08077d91ba1a60be6e17296807f31491dc155ba4a2ff651999e629c2080414e4839fb334352a1fcb3908150f201f27010f000712a2f8808051a48857f34834864018e66a27f340239103c293ec0f1e7c49024786100146724167c5f1846aac03f110250b3c141b1b3b112458e1880310e442ef9ac7e1fa3601f9105439992078f3e2482c7185800619c905df7e2c5c33c067112f16026c024664dd081993305c1c000e43920cbfc0f02a681807045a161a000c09180e7c510fc3f3ac047220a8733240f1e7c49026aa38c2c0030ce4c31fb7820b46180202c2821f1f82562ba9ca2116200ae7d0b641000a238e093e84cd03d504401040118314000c091a0f7cce5797ea79220a8734260f5e5460b32a4e7188030ce482dfff33e38992f1240162232b23e42148dc212e400621c8859f4c4e50525426ba514519288ef84289040ca54b0e38800a33910a3e384fa7f5fa241297004ec023724e38b0ea8f90201c8522177c7c02b6884b8005fcf18b085e00208e3420f9159f94425e4033a18c70c400411c603df6110188830040585043e2bbe3782412802706002bd300c2b58b1c24018851e157d04842320900a79023107c40c0177411103c812029e35) (WD 38 (je 0x11109e1d8f8f8fa7031d84020bb890a83f2031810392aa8c60028ce442afb07b0654280202c2821f83e83c018f07d03c1078055cf8f971d14be96037846fd109494012c0204e2c1cf9f09810ffb2100b9518f0a49041880041246045f463d2bd1e0904a009c1800af4c0305698a8e1200e428f0aff00cdb2983360080b08077d91c1737029fe500974189e825b85641c80208e3c24fc1421c0db00dddc07f8508610538030a4603df27e01fe6c3007fffa109d09c8a11053e2719c8409c527593885d001063920f3f89002d01fe13400788200809160d7c6808c18dec7aacf01080940e4b0f81c2e3709ba989b04840039124c37ff18505c2802034201ff7a46b6ea010a210141400083006058a06fec1007cc9b75b6dd0d1d5ab84b011e1b0b6221a4898256ab8c9505b4cd70204024c9221efcd20d21900638fc9ac4fc1cdedd9e02100281c7e2b1385c6e1374394609080072249871f6242ba031347006058604ffc614170a0080d0807fd91c1f04e1011a2db029ffe84274ca110a719c8409c5270624f98880418e4437fa40c222da4406fbed123d590b2626d113c3100619c7853f4c03c4ee7a0d5c54c0414d0b500c048a083f1860b180140a968870a0146b100d7dcd785d91e02101290c1ea276a1304a40039123427fd049e0854880498030a4382bf6f04168c30040585043f07d078031dec106220c010161410f8c0afe002b892310029680201c5837f7074f3a057c202bc017d9024ba912006138f083eec78981eea44ba92100092d103482010471c117f040639b05440d04420091149840288e3821f8808fa8d04c800020e208020245837f411103c812029e45) (je 0x110f8f8fbb882f047f6407300b853e00184e3c1dfa42e2829402713816e5e4bd479512041233490011d4541420392c144a400721c906bf66d94c19b004058403beb0b4a8282e44154020fa9200d1821e000c091c107cd63f0fd1b00fc882a1ccc903c79f1241638c2c0030ce482efcb382569394422c05f2685b20800511c6843f24b0dcb3c5811d080410023430c0008248f08ffc614170a0080d0807fc7c02b6884b8005fcf18b085e00208e3420f9159f94425e4033a18c70c400411c603df6e06168c30040585043e267e5109601fa5fb9e29484310010471a10fe0fa0f0063a77450118f20057c214482064a6a071c400519c8851f411103c812029e1d)))) (WD 61 (jI 398471 0xa093c10a910093) (WD 64 (jI 263812 0xe30a0b85) (je 0xf10488ed167031d8915d448541f9018c081c95546300146722157cf8f8f9d1f2130c8854140101a100ffa3242b3808f10dd08fec80e60170a7c00309c7841f2df310aec6019e070139782968008138e087e8242119048053d7f807fac05bc9f42c638df23001805894717c6f90b0be255eb53a631c0051ce4841fa32035fe1105601fc6f88a0840950e08b400411c804ff847e702312b02df9218d14277a42438915caad13a800a33920b7ecc28cfc31ed00ff9e80545d2c7c1c5c801c4de98b6121001c872419fc71488f1301fe7a035989f5c8117a45e1420030ce3c2afe1908308818020342823f707d66c0af12056a106f45015304c32008038f093ec91860b180140a968870a0146b100d7e1170f8f8d20d219006389c33a02fe202d921f633e12224808514698400509c9059f6242ba031347006058604fee033dbf1014a1000c36a00c29180dfd0aadc828211c018161813f8fc03f6e05f9103479992078f3e24809b244c7185800619c9063f7b04188830040585043e8c90ace023c437423fb2039805c29f000c271e107cb7cc42bb1806781c04e5e0a5a00204e3821fa090846412014f204620f881802ef07d04c031d04440f20480a7a21f1f2326077fe0881a00fe1f6a301148105a4880519c704ff3e423e3e1ec01ae880b011f2587d4b07a87e41008238e097ecdb2983360080b08077d71d1747c636a47eb808406859d878d858f85127c404028d2482efa8cac3801034201bf6e06168c30040585043ee4b8ecc22b719ca0080b0a087dc213e809064fd70101700060abe46061644a07c708030d2442df88f088097fd4be6716442008712c42b3c41d18072a46859f3aab9473b81658300b48900b4bc4b100a248e097eec5c315a594200104b0a097d90f328e67b841590872583c438de9f104020524026fba0ae0ee1bd7d83601820cb1598030a4703ff42ab720a0847006058604fe802db1012b807e2a1f009c0cc107555318014652014fcd687815807f4b1e017561f47e840208a3822fa13101102e01f8a87c027033041d554c6005194804df1874401700fa3363e013064088fc5bfa900a22900a3e3d8035d10161601fe6fa960f50fc82010471c12fe0fa098063a08881e409014f37c0df06a1126380412092189182700060392097e5f))))
  h (by decide +kernel)
theorem kUP
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i\/w+e<=r+g+i)
 (hp:HPass (2*g) u n ht)
 (ov:g=0->u%4=3-> -1<=ht)
 (og:(e-u)%4<=1) :
 0<=8*k+5*r-3*e-4*w-4*g+24*i-7*b-16*v+a-(a%2)+2*(g-g%8)+6*ht:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩:=hp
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
  have f13:0<=(-4)*(z/4)+z:=by clear * - zd;omega
  have f14:0<=(4)*(z/4)+(-z):=by clear * - zd;omega
  have f15:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f16:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f19:0<=7+(8)*(g/8)+(-g):=by clear * -;omega
  have f20:(0<=(2)*i+r+(-2)*w\/0<=(-e)+g+i+r+(-w)):=by clear * - sp;omega
  have f21:0<=g:=by clear * - g0;omega
  have f22:0<=(-g):=by clear * - g0;omega
  have f23:(0<=w\/0<=k+w):=by clear * - zero;first|omega|(by_contra! tmp;have a0:=zero (by omega);omega)
  have f24:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f25:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f26:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - og;omega
  have nB:0<=2+ht:=by clear * - hl;omega
  have n_:(0<=(-1)+(-4)*(u/4)+u\/0<=ht):=by clear * - h0 g0;first|omega|(by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have nH:(0<=2+(4)*(u/4)+(-u)\/0<=1+ht):=by clear * - ov g0;first|omega|(by_contra! tmp;have a0:=ov (by omega) (by omega);omega)
  have nJ:0<=(-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear * - bad g0;omega
  have nF:(0<=(-1)+(-(g/8))\/0<=(g/8)):=by clear * -;omega
  have nR:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have nC:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nU:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have o7:(0<=(-1)+(g/8)+((r-e)/2)\/0<=(-(g/8))+(-((r-e)/2))):=by clear * -;omega
  have o2:(0<=(-1)+((r-e)/2)+(-2)*((e-u)/4)+(-2)*(z/4)+e+(-2)*i+(-2)*k+(2)*v\/0<=(-((r-e)/2))+(2)*((e-u)/4)+(2)*(z/4)+(-e)+(2)*i+(2)*k+(-2)*v):=by clear * -;omega
  have o0:(0<=(-2)+((e-u)/4)+(-3)*(u/4)+u\/0<=1+(-((e-u)/4))+(3)*(u/4)+(-u)):=by clear * -;omega
  have o5:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have o1:(0<=(-1)+(g/8)+i+k+(-2)*v\/0<=(-(g/8))+(-i)+(-k)+(2)*v):=by clear * -;omega
  have ob:(0<=(-(g/8))+(-((e-u)/4))+(-(z/4))+(-i)+(-k)+v\/0<=(-1)+(g/8)+((e-u)/4)+(z/4)+i+k+(-v)):=by clear * -;omega
  have o3:(0<=(-1)+((e-u)/4)+(-3)*(z/4)+(-2)*i+(-r)+u+w\/0<=(-((e-u)/4))+(3)*(z/4)+(2)*i+r+(-u)+(-w)):=by clear * -;omega
  have o4:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have o8:(0<=(u/4)+(-(z/4))\/0<=(-1)+(-(u/4))+(z/4)):=by clear * -;omega
  have o9:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have o6:(0<=1+(-(g/8))+(u/4)+(-(z/4))+(-g)+(-i)+(-k)+v\/0<=(-2)+(g/8)+(-(u/4))+(z/4)+g+i+k+(-v)):=by clear * -;omega
  exact fi (a8 9 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 (g/8))) (a8 3 (a9 ((r-e)/2)) (a9 ((e-u)/4)))) (a8 6 (a8 5 (a9 (u/4)) (a9 (z/4))) (a8 7 (a9 a) (a8 8 (a9 b) (a9 e))))) (a8 13 (a8 11 (a8 10 (a9 g) (a9 ht)) (a8 12 (a9 i) (a9 k))) (a8 15 (a8 14 (a9 r) (a9 u)) (a8 16 (a9 v) (a8 17 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f24⟩,⟨f25,⟨f26,nB⟩⟩⟩,⟨⟨n_,⟨nH,nJ⟩⟩,⟨nF,⟨nR,nC⟩⟩⟩⟩,⟨⟨⟨nU,⟨o7,o2⟩⟩,⟨o0,⟨o5,o1⟩⟩⟩,⟨⟨ob,⟨o3,o4⟩⟩,⟨o8,⟨o9,o6⟩⟩⟩⟩⟩⟩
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
  have f12:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f13:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f16:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f17:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f18:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f19:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f20:(0<=i+r+(-w)\/(0<=(-e)+(2)*g+(2)*i+r+(-2)*w\/0<=4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)):=by clear * - ml;omega
  have f21:0<=(-4)+g:=by clear * - ge gd;omega
  have f22:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f23:0<=(-z):=by clear * - zz;omega
  have f24:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f25:0<=(-g)+r:=by clear * - far;omega
  have f26:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have nB:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have n_:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - og;omega
  have nH:0<=2+ht:=by clear * - hl;omega
  have nJ:(0<=(-1)+(-4)*(u/4)+u\/0<=1+ht):=by clear * - h1;first|omega|(by_contra! tmp;have a0:=h1 (by omega);omega)
  have nF:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear * - hs;first|omega|(by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have nR:0<=(-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear * - bad ge;omega
  have nC:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nU:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have o7:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have o2:(0<=(-((e-u)/4))\/0<=(-1)+((e-u)/4)):=by clear * -;omega
  have o0:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have o5:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have o1:(0<=3+(-w)\/0<=(-4)+w):=by clear * -;omega
  have ob:(0<=(-1)+(-(u/4))\/0<=(u/4)):=by clear * -;omega
  have o3:(0<=((e-u)/4)+(u/4)+(-e)\/0<=(-1)+(-((e-u)/4))+(-(u/4))+e):=by clear * -;omega
  have o4:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have o8:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have o9:(0<=6+(-w)\/0<=(-7)+w):=by clear * -;omega
  have o6:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have oi:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have oo:(0<=(-((e-u)/4))+(3)*(u/4)+e+(-u)\/0<=(-1)+((e-u)/4)+(-3)*(u/4)+(-e)+u):=by clear * -;omega
  have os:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have oj:(0<=4+(-w)\/0<=(-5)+w):=by clear * -;omega
  have ol:(0<=(-2)+(3)*((e-u)/4)+(-(u/4))+u\/0<=1+(-3)*((e-u)/4)+(u/4)+(-u)):=by clear * -;omega
  have oq:(0<=((e-u)/4)\/0<=(-1)+(-((e-u)/4))):=by clear * -;omega
  have ou:(0<=6+(-u)\/0<=(-7)+u):=by clear * -;omega
  have oc:(0<=6+(-((r-e)/2))+(2)*((e-u)/4)+(-(u/4))\/0<=(-7)+((r-e)/2)+(-2)*((e-u)/4)+(u/4)):=by clear * -;omega
  have ot:(0<=5+(-k)\/0<=(-6)+k):=by clear * -;omega
  have on:(0<=1+(-(u/4))\/0<=(-2)+(u/4)):=by clear * -;omega
  exact fk (a8 9 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 (g/4))) (a8 3 (a9 (g/8)) (a9 ((r-e)/2)))) (a8 6 (a8 5 (a9 ((e-u)/4)) (a9 (u/4))) (a8 7 (a9 a) (a8 8 (a9 b) (a9 e))))) (a8 13 (a8 11 (a8 10 (a9 g) (a9 ht)) (a8 12 (a9 i) (a9 k))) (a8 15 (a8 14 (a9 r) (a9 u)) (a8 16 (a9 v) (a8 17 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,nB⟩⟩⟩⟩⟩,⟨⟨⟨⟨n_,⟨nH,nJ⟩⟩,⟨⟨nF,nR⟩,⟨nC,nU⟩⟩⟩,⟨⟨o7,⟨o2,o0⟩⟩,⟨⟨o5,o1⟩,⟨ob,o3⟩⟩⟩⟩,⟨⟨⟨o4,⟨o8,o9⟩⟩,⟨⟨o6,oi⟩,⟨oo,os⟩⟩⟩,⟨⟨oj,⟨ol,oq⟩⟩,⟨⟨ou,oc⟩,⟨ot,on⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f14:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f15:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f16:0<=(-4)+g:=by clear * - ge gd;omega
  have f17:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f18:0<=(-z):=by clear * - zz;omega
  have f19:0<=u:=by clear * - near;omega
  have f20:0<=(-u):=by clear * - near;omega
  have f21:0<=(-1)+n:=by clear * - near;omega
  have f22:(0<=(-a)+(-2)*g+n+r+w\/0<=(-2)*g+i+(2)*n+r):=by clear * - near;omega
  have f23:0<=2+ht+(-n):=by clear * - hn;omega
  have f24:(0<=3+(-n)\/0<=(-3)+ht):=by clear * - hn;omega
  have f25:0<=(-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear * - bad ge;omega
  have f26:(0<=3+(-r)\/0<=(-4)+r):=by clear * -;omega
  have nB:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have n_:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nH:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have nJ:(0<=4+(-g)\/0<=(-5)+g):=by clear * -;omega
  have nF:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have nR:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  have nC:(0<=(-ht)\/0<=(-1)+ht):=by clear * -;omega
  have nU:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  exact fo (a8 8 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 (g/4))) (a8 3 (a9 (g/8)) (a9 ((r-e)/2)))) (a8 6 (a8 5 (a9 a) (a9 b)) (a8 7 (a9 e) (a9 g)))) (a8 12 (a8 10 (a8 9 (a9 ht) (a9 i)) (a8 11 (a9 k) (a9 n))) (a8 14 (a8 13 (a9 r) (a9 u)) (a8 15 (a9 v) (a8 16 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,nB⟩,⟨n_,nH⟩⟩,⟨⟨nJ,nF⟩,⟨nR,⟨nC,nU⟩⟩⟩⟩⟩⟩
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
  have f11:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f15:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f16:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f17:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f18:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f19:0<=(-4)+g:=by clear * - ge gd;omega
  have f20:0<=(-z):=by clear * - zz;omega
  have f21:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f23:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f24:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f25:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f26:(0<=(-v)\/0<=(-1)+a):=by clear * - high ii iv vn;omega
  have nB:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have n_:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - og;omega
  have nH:0<=2+ht:=by clear * - hl;omega
  have nJ:(0<=(-1)+(-4)*(u/4)+u\/0<=1+ht):=by clear * - h1;first|omega|(by_contra! tmp;have a0:=h1 (by omega);omega)
  have nF:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear * - hs;first|omega|(by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have nR:0<=(-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear * - bad ge;omega
  have nC:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have nU:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have o7:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have o2:(0<=(-(g/8))\/0<=(-1)+(g/8)):=by clear * -;omega
  have o0:(0<=14+(-u)\/0<=(-15)+u):=by clear * -;omega
  have o5:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have o1:(0<=(-4)+(-((e-u)/4))\/0<=3+((e-u)/4)):=by clear * -;omega
  have ob:(0<=11+(-w)\/0<=(-12)+w):=by clear * -;omega
  have o3:(0<=1+(-(g/4))+(g/8)\/0<=(-2)+(g/4)+(-(g/8))):=by clear * -;omega
  have o4:(0<=9+(-r)\/0<=(-10)+r):=by clear * -;omega
  have o8:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  have o9:(0<=11+b+g+(-2)*i+(-r)+(-u)\/0<=(-12)+(-b)+(-g)+(2)*i+r+u):=by clear * -;omega
  have o6:(0<=3+(-(u/4))\/0<=(-4)+(u/4)):=by clear * -;omega
  have oi:(0<=((e-u)/4)+(u/4)+(-e)\/0<=(-1)+(-((e-u)/4))+(-(u/4))+e):=by clear * -;omega
  have oo:(0<=8+(-r)\/0<=(-9)+r):=by clear * -;omega
  have os:(0<=(-1)+(-(g/4))+(2)*(g/8)+e+(-2)*g+(-i)+k+(-2)*r+(2)*w\/0<=(g/4)+(-2)*(g/8)+(-e)+(2)*g+i+(-k)+(2)*r+(-2)*w):=by clear * -;omega
  have oj:(0<=12+(-g)\/0<=(-13)+g):=by clear * -;omega
  have ol:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have oq:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have ou:(0<=(-5)+(-((e-u)/4))\/0<=4+((e-u)/4)):=by clear * -;omega
  have oc:(0<=17+(-w)\/0<=(-18)+w):=by clear * -;omega
  have ot:(0<=4+(-((r-e)/2))\/0<=(-5)+((r-e)/2)):=by clear * -;omega
  have on:(0<=(-6)+(-((e-u)/4))\/0<=5+((e-u)/4)):=by clear * -;omega
  have oA:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have oz:(0<=(-u)\/0<=(-1)+u):=by clear * -;omega
  have oB:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have oH:(0<=(-1)+(-((e-u)/4))\/0<=((e-u)/4)):=by clear * -;omega
  have oG:(0<=(-1)+(-(u/4))\/0<=(u/4)):=by clear * -;omega
  have oD:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have ow:(0<=6+(-u)\/0<=(-7)+u):=by clear * -;omega
  have oy:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have oE:(0<=(-2)+(-((e-u)/4))+(-(u/4))+e\/0<=1+((e-u)/4)+(u/4)+(-e)):=by clear * -;omega
  have ox:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have oC:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  exact fs (a8 9 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 (g/4))) (a8 3 (a9 (g/8)) (a9 ((r-e)/2)))) (a8 6 (a8 5 (a9 ((e-u)/4)) (a9 (u/4))) (a8 7 (a9 a) (a8 8 (a9 b) (a9 e))))) (a8 13 (a8 11 (a8 10 (a9 g) (a9 ht)) (a8 12 (a9 i) (a9 k))) (a8 15 (a8 14 (a9 r) (a9 u)) (a8 16 (a9 v) (a8 17 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,nB⟩⟩,⟨⟨n_,nH⟩,⟨nJ,⟨nF,nR⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨nC,nU⟩,⟨o7,o2⟩⟩,⟨⟨o0,o5⟩,⟨o1,ob⟩⟩⟩,⟨⟨⟨o3,o4⟩,⟨o8,o9⟩⟩,⟨⟨o6,oi⟩,⟨oo,⟨os,oj⟩⟩⟩⟩⟩,⟨⟨⟨⟨ol,oq⟩,⟨ou,oc⟩⟩,⟨⟨ot,on⟩,⟨oA,oz⟩⟩⟩,⟨⟨⟨oB,oH⟩,⟨oG,oD⟩⟩,⟨⟨ow,oy⟩,⟨oE,⟨ox,oC⟩⟩⟩⟩⟩⟩⟩
private def bK:=a8 22 (a8 11 (a8 5 (a8 2 (a8 1 aY bu) (a8 3 iP (a8 4 aU (a9 (ab (a7 ee nPJ)))))) (a8 8 (a8 6 nP9 (a8 7 (a9 eD) (a9 (ab ks)))) (a8 9 (a9 (ab kt)) (a8 10 nPy jQ)))) (a8 16 (a8 13 (a8 12 (a9 (ab (a7 (a7 ku hK) nPl))) nPv) (a8 14 (a9 (ab (a7 ep nPY))) (a8 15 (a9 (ab (a7 (ai (-4) 6) nPn))) (a9 (ab (a7 (ai (4) 6) nPr)))))) (a8 19 (a8 17 (a9 (ab (a7 (a7 (a7 (a7 nPG nPC) nPP) nPl) nPr))) (a8 18 (a9 (ab (a7 (a7 (a7 (a7 nPB nPO) nPN) nPj) nPn))) iR)) (a8 20 iS (a8 21 nP6 (a9 (ab nPY))))))) (a8 33 (a8 27 (a8 24 (a8 23 (a9 (ab (a7 (a7 nPD nPC) nPl))) (a9 (aj (ab nPJ) (ab gp)))) (a8 25 (a9 (ab (a7 (a7 iJ nPQ) nPP))) (a8 26 kv (a9 (ab (a7 (a7 (a7 b9 nPE) nPL) nPN)))))) (a8 30 (a8 28 (a9 (ab (a7 (al 2) nPD))) (a8 29 (a9 (aj (ab (a7 nPA nPG)) (aj (ab (a7 nPA nPB)) (aj cy (aj (ab gp) (aj e8 (aj hN (aj (ab (a7 nPA nPl)) (aj (ab (a7 nPA nPj)) (aj (ab (a7 nPA nPK)) (aj gh gr))))))))))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 kw (ai (6) 8)) bf) nP2) (ai (-21) 11)) (ai (-6) 12)) hB) (ai (-2) 14)) (ai (16) 16)) (ai (5) 17)))))) (a8 31 cq (a8 32 (a9 gK) nPf)))) (a8 39 (a8 36 (a8 34 (a9 (aj (ab iT) (ab nPL))) (a8 35 (a9 kx) aG)) (a8 37 aR (a8 38 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 iL nPc) (ai (3) 6)) nPI) nPE) dk) nPG) dj) nPN) cN) (ai (2) 17))) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPW nPh) (ai (-3) 6)) nPH) nPQ) eF) nPB) bH) nPP) hK) (ai (-2) 17))))) (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPA (ai (3) 3)) nP3) nPQ) eF) nP4) nPC) hK) nPl)) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (ai (-3) 3) bI) nPE) dk) hE) nPO) cN) nPj))))))) (a8 42 (a8 40 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 nPA nPx) nPh) nPe) nPD) nPB) ef)) (ab (a7 (a7 (a7 (a7 (a7 nP7 nPc) nPi) nPK) nPG) (ai (2) 16))))) (a8 41 (a9 kk) (a9 iU))) (a8 43 bF (a8 44 bt (a9 ky))))))
private def n9:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem eK (c:Int.Internal.Linear.Context) (h:present c bK):False:=
 sumFalse c bK
  (n9 0x1e3e8109754b84087e004220530e1618330008248d07df23811800816100d72082c7c021e082013e392158008238d07de22e953a83a0be46780414211e138600af3c8b3cc00611c784ef4aa56103cc2348ce0219ce33158b023800a1391089ec4c31ce10a4f28df085040074ce93b89b4e8880619c8856e80405f0be68ef86160507141d32324602bf8bb853201c872218be4702300102c201aeb92649a22c73822458c1664c93d04191e0018672214b8fd20826a291803f9765400309c6038fe033a104ab2b4d78238835001047180f3ce5e1d28cf00828413c0f09c300671651800c238f09dc7e904135148c01fcbb2a00184e301c78c9d0b3e08d440272803cb1dcc010251a0fbc8644482c7c020a482013e38b4008238d07de54c70e170f31620610020243020ee1c3870e1c387032050c3e000400d38600ce8c0010471c103c1c42400df0710000379052900f84080202c3024e321089e24224008091009bc1c41400df0710540379e090080c100202c3022e2460940bc74a216b0c9128b4010471c0fbc1c42200de3c540000b0605b92dcc4010ce01fe2e5c80309c5834ed09c12c6590da000807160abba560010241816fa8008c0040b0806bf900d46803024201ce3f)
  h (by decide +kernel)
private def bL:=a8 22 (a8 11 (a8 5 (a8 2 dZ (a8 3 ci (a8 4 nPz kz))) (a8 8 (a8 6 bu (a8 7 aP gi)) (a8 9 gl (a8 10 (a9 (ab kA)) nP1)))) (a8 16 (a8 13 (a8 12 eo iz) (a8 14 es (a8 15 kB kC))) (a8 19 (a8 17 (a9 (ab (a7 (ai (-2) 0) nPe))) (a8 18 nP8 iS)) (a8 20 (a9 (aj (ab iW) (aj (ab (a7 (a7 (a7 (a7 nPH aD) nP2) nPB) ef)) (ab (a7 (a7 (a7 jW (ai (10) 10)) (ai (8) 12)) (ai (-10) 16)))))) (a8 21 bl bE))))) (a8 33 (a8 27 (a8 24 (a8 23 cT hI) (a8 25 jp (a8 26 (a9 (aj (ab iW) (ab (a7 gT nPR)))) (a9 (aj (ab iW) (ab (a7 go nPJ))))))) (a8 30 (a8 28 (a9 (ab kD)) (a8 29 hO kF)) (a8 31 (a9 (aj aZ cW)) (a8 32 iX (a9 (aj be kL)))))) (a8 39 (a8 36 (a8 34 (a9 kN) (a8 35 (a9 kV) nPf)) (a8 37 bG (a8 38 (a9 gq) (a9 l1)))) (a8 42 (a8 40 (a9 (aj (ab (a7 nPU nPW)) (ab (a7 nPd nPa)))) (a8 41 (a9 l2) (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPS (ak 0)) nPp) nPx) nPH) nPQ) nP2) nPD) nPB) cP)) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 iY nPZ) nP7) nPI) nPE) bx) nPK) nPG) a_)))))) (a8 43 (a9 gx) (a8 44 bm ew)))))
private def n6:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem eL (c:Int.Internal.Linear.Context) (h:present c bL):False:=
 sumFalse c bL
  (WD 32 (WS 12 2 0x840828) (WD 32 (jI 1411 0x1c74) (WD 32 (n6 0x8cd2432950a142850a14c4c9aed830bef8b13e27b00fc33e75919960030ce3c267cdc104962cc26c3f782f118b7b1b2e400611c784cf5b0025710c1f6383c0e015cb2a800a138e089f49298009736b499c9a706200204e341c7ed668298c4a43ce4845c62bc5500411c7842f4d3272617e2454c24a6291d827b004f849ccfa374e8c5800e53900b9f304b814644a87603c0b36a5229d0010072011bd325e3a6403188e821248b253e49e2e060278200474bde900829c8068ff8a6038520112c2f9e34380008fd689000a339009deab103840122a204ab869b81007f3bf212014071e143c841a051a22e9430f02cdae53000200e3c217ad00712814492987e1e0700ae596c00509c7048f4c9890db190494c522ceee0009f09399f513cf480394e3c2b7885620126245570003e09b3a9c6900519c7846f5a06605028868383c0e011df25a00a138e089f085000031e10a100063933180002c1816f5420504a01458826b8d6e0239805fe8500a028f09de40e046221bc0f011a00da6800c051c0f3d081c08a5c3781e023401b4f00180a3c1f79038114a86f03c04680369a003014703cf411904481402ae2d) (WD 32 (WS 12 2 0x84080c) (WD 35 (WS 13 3 0x4119044814) (n6 0x205694d2050ad3f0b10c582013ef78167154aa11c4d3a800a23910a9ef2958fab0421885f67647492731e8008138f07de21c219103fa02038220e183404e1ce49c49690c5125001c872619bd7020824c2c284364047069600180e381f7d498993585f1e7a1a15e25c4857a005f0274646cd18d7000c348f0b1ff8c335da28fe7008e03f17aa2e670014471c123e6e187f25985b985e232de44b6cf200288e3c247aec007843f5100a64d1e0628056b5e004114884af4c4cec23a51f269296b0148008138e079f39be8102c921415358414f82a68900af45d0014672215be042040000c74c98be023a476c24a6291da0027c24e67d1b80453cf480394e4030789808e46b049891a801f04d9d185c6900519c784cf2c0470d40a21a01e073292a392a008138f089f420569f858862c1009f7bc0b38aa5508e269d400511c8854f81081000031c5cfa606e0c02b7803e264a9493a580204a44247df0802044282a9053e544804764d17c00519c784cf5ac90104595d7011e14d8058006038e07de6419608c0040b0a07bde41e42000c784ca554ac9a8588fa9080e2015fdc23152a26a7c00309c8846f690a142a50ac1a407f0152310980000201c5830f98997c17391f69213ce011c04f0fd170b96600308e382879bc23391f69211ce998909e23a46172cc00611c7850f84a0b6c010b2bae023c29b00c000c071c0fbdb1004eb4314b2cdf10c2023b64d759440288e40277c2142000c74d397e249209e66291da0027c24e67d1b804fa31600394e402d7a474ae111018a4b89c31802439a616f500501c804ef343e2441cab106d07c569b0a8008038e081e98be023a422ca413ccc523b4004f849ccfa37009f480394e40307c808e2348872644ac01e059b5291500401c7848f842800018f4ac1a407f0152310980000201c5830f4c7be2d89309fe890fe22418f24c27a4f21818ca78a3f56a3b1620024e7241dbfbc219307fa208e4413c987a796013af143a432c6400390e48317a65f890a9244e533096e001f10b4d8bb52a800c038f0a5e27084221c9962b0028666c35130010071e113c637d4909ce05864c25985f459ce644a200288e44287d16840f98047487cb15acc400409c603cf320cb046002058503de82a2101044055d5a43c1152809b9cde11d39d22bf244028ce3c257d4ac28201f8403251de168a88d000c071a0f3cc832c11800816140f7a0a8840411015784280a018e5f))))))
  h (by decide +kernel)
private def bM:=a8 18 (a8 9 (a8 4 (a8 2 dZ (a8 3 ci aU)) (a8 6 (a8 5 (a9 (ab (a7 gS nPJ))) aP) (a8 7 (a9 (ab (a7 (a7 aS nPH) nPC))) (a8 8 (a9 (ab (a7 (a7 aT nPI) nPO))) nPy)))) (a8 13 (a8 11 (a8 10 (a9 (ab (a7 (a7 hQ hK) nPl))) nP1) (a8 12 (a9 (ab nPn)) es)) (a8 15 (a8 14 (a9 (ab (a7 (a7 (a7 (a7 nPK nPC) nPP) nPl) nPr))) (a9 (ab (a7 (a7 (a7 (a7 nPD nPO) nPN) nPj) nPn)))) (a8 16 nP8 (a8 17 (a9 (ab (a7 cQ aQ))) bl))))) (a8 27 (a8 22 (a8 20 (a8 19 bE (a9 (ab nPr))) (a8 21 (a9 (ab (a7 nPI nPJ))) nPz)) (a8 24 (a8 23 (a9 aZ) (a9 (aj (ab (a7 (a7 gT nPC) nPj)) (ab (a7 (a7 (a7 aV nPT) nP4) nPC))))) (a8 25 (a9 (ab (a7 (a7 eg nPI) nPL))) (a8 26 (a9 (ab (a7 (a7 (a7 nPX eh) nPH) nPG))) iX)))) (a8 32 (a8 29 (a8 28 (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aC (ak 2)) (ai (-16) 4)) (ai (6) 7)) bq) aD) (ai (-21) 10)) (ai (-6) 11)) hB) (ai (-2) 14)) (ai (16) 16)) (ai (5) 17)))) aG) (a8 30 nPf (a8 31 cU eA))) (a8 34 (a8 33 bA (a9 l3)) (a8 35 bJ (a8 36 (a9 iU) (a9 (aj (ab nPl) (ab (a7 nPA nPj)))))))))
private theorem eM (c:Int.Internal.Linear.Context) (h:present c bM):False:=
 sumFalse c bM
  (WD 23 (WD 29 (jI 132227 0x748a) (WD 30 (jI 803731 0x30914040a090a0d39e2c27ad1d0a056f45c1c598) (jI 668304 0x5e528234b005ef98a19545674671bc))) (WD 31 (jI 132484 0xd80045) (WD 32 (WD 29 (jI 132227 0x748a) (jI 799378 0x7fa94105650546715e1f17ccb25402e86244)) (WD 29 (jI 132227 0x748a) (WD 28 (jI 668561 0x5e2b34382043458b3bd30a0c554abc338) (WD 33 (WD 34 (WD 35 (WD 36 (jI 668561 0xa87c51e15921400012546971a2555b38) (jI 525200 0xa207d191024ccdf520c49a726d30)) (jI 398219 0x1a54c8c121041541)) (jI 664209 0x2f6f2b4b6112dc017bec1665595319f6)) (jI 668559 0x2a391100048c5e50084580f9a3d8)))))))
  h (by decide +kernel)
private def bN:=a8 28 (a8 14 (a8 7 (a8 3 (a8 1 nP6 (a8 2 nPv ci)) (a8 5 (a8 4 nPz kz) i8)) (a8 10 (a8 8 gi (a8 9 gl (a9 (ab kA)))) jV)) (a8 21 (a8 17 (a8 15 kB (a8 16 kC nP8)) (a8 19 (a8 18 iS bl) (a8 20 bE cT))) (a8 24 (a8 22 hI (a8 23 (a9 (ab (a7 gT nPR))) (a9 (ab (a7 go nPJ))))) (a8 26 (a8 25 (a9 (ab (a7 (a7 (a7 nPT nP4) aF) nPJ))) (a9 (ab (a7 jL (ai (-5) 16))))) (a8 27 (a9 (aj aZ cW)) (a9 (ab kD))))))) (a8 42 (a8 35 (a8 31 (a8 29 hO (a8 30 kF iX)) (a8 33 (a8 32 (a9 (aj be kL)) (a9 (aj be (aj ij (aj (ab nPH) (aj (ab (a7 nPS nPI)) (aj iN (aj (ab hP) (aj hN (aj e8 (ab (a7 nPd (al 2))))))))))))) (a8 34 (a9 kN) (a9 kV)))) (a8 38 (a8 36 nPf (a8 37 cH bm)) (a8 40 (a8 39 (a9 l3) (a9 (aj (ab (a7 nPq nPM)) (ab (a7 nPs nPL))))) (a8 41 (a9 gN) (a9 l2))))) (a8 49 (a8 45 (a8 43 kq (a8 44 (a9 jO) ew)) (a8 47 (a8 46 el bG) (a8 48 bA (a9 (aj (ab (a7 (am 5) nPM)) (ab (a7 bo nPL))))))) (a8 53 (a8 51 (a8 50 (a9 l1) (a9 gx)) (a8 52 (a9 l4) (a9 (aj (ab (a7 nPs nPc)) (ab (a7 nPq nPh)))))) (a8 55 (a8 54 cU (a9 (aj (ab (a7 (am 16) nPJ)) (ab (a7 (ao (am 17)) nPR))))) (a8 56 (a9 (aj (ab (a7 (am 8) nPK)) (ab (a7 (ao (am 9)) nPD)))) (a9 (aj (ab (a7 nPZ nPW)) (ab (a7 hT nPa)))))))))
private def m_:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem eN (c:Int.Internal.Linear.Context) (h:present c bN):False:=
 sumFalse c bN
  (WD 31 (WS 12 2 0x83e824) (WD 31 (jI 398471 0x15810e714093) (WD 32 (WS 12 2 0x840824) (WD 35 (WS 13 3 0x4119040814) (WD 36 (jI 398471 0x16c10e714093) (WD 37 (m_ 0x263e7cfa04ea540bcbc295284007a1402fbe6296559d59c8028ca40287c0b53df1e33c900600a1b2868d0e3449214e58ba40186726163e040b90b051d8141d4a238c01469100c3eb1105780960a8a9398030a4482ef810200a87cd678f2ac100208aaaa971a25a1d17400519c9054f840850018f081000031e102050063c14690c05075288e30051a44030f84080c018f006b900040b0806be0407d02c1dae0112440a1420218030245032fa83441deea344221243a3e231cf449702782074528a892dc93e7a4024a7261dbe04081405791505e0f55031040083214c5552e344be231f348038ce4c317da1bbbdd64801064292ae971a25153ce8b000a33910a1f72160a3b0283a944718028d220187d07857a2f6a062040040c414e8949c544be12a8f000721c9860f15e45417ba06208013d0088531554b8d12f88c7cd200e33930c5f081000031e102050063d0a9091d8141d4a2383010601469120d3eb12da0e09aa2a20498030a4482ef5e13178f550c48204429aaa871e002b237cd200a33930b1f051a430141d4a238c01469100c3df41f40000c7a9091d8141d4a2383010601469120d3eb583b5c02248814284043006048a065e40b042b103405fd584c5ee86241760090a6aaa5c0051288df348028ce4c2c7c2040600c78035c80020584035f0204081020507a202a880106402bf280462217cd200a338e091e2046603bc6b69210009295882010471a103e056201ed048057d404c004d17da8028ca38237c2040000c7840814018fa121a61048ac008091409be102030063c01ae400102c201af840848018f1ac28141d4a2383010601469120d3e0fa030063c022c400102c201af56531411a1ab0d317ba502748afc9100a338f095e57) (WD 31 (m_ 0x291f759a08a82060599de985162a956619c00519c8850f850a142b17b3681781f3bf740847410290861e85828200baf0509f000c34920c1fa87c08fa08910869e108fb64011af844c20028ce3c287e4afc47d2c03f1516052588c940a5988d37ec67700ae328801262910d5f73609887cb9f807e0003c0420a9a20440a91f200a4470138aa150092949070f1846fc37cdfc22a38063184e0b898188160b92e2da6e155000e54920ddf5f047aa94500862094111540a0a011137c621da4c2110cc0020a9241bbde3bf6a02140082a360820c40082f8202840031123c2a7a0bc858411015785521621dccfc6e90106454918a0cfb4f0848f750ecb6800e43900b9f9081c05f9a012d37b9a4a5ac05200204e38217a0c88544100157c435a3be601a1968404465224047cd1e1022fd1ac52e0020891e193c5602fce907243561a62f08a9ce53207f244028ce402a795e640bdaba03011053a1310a4e000a25f4adc028e800721c9864f2bd17b57401240220a74262149c00144be95b8051d000e43930c9f62f0f80bf41042510869e108fb64011af84500519c7850f41790b082202ae6fd9d408a70412680c14ee7884bd9d2ce1d4018672015be10a000063c2141f00c72e23000058302de2b) (m_ 0x7cf9f58bd9a0408102040814380579e50428e9e1097b6401148a7c228028ce3c277e8dca8e043c02200ecf4088647673100102720113f80f008e9fb801080340841389d21680040a48048f2c92878113040a8544e3006158a06dfa87c08fa0851d3c211f6c8022914f844ce0028ce3c287b6fc59f0219181d23a0079d8b3260120059bb166a2fc0b16648bc0576660c00b4149088fe01fe8219c22a78425ed90045229f08a00a338f09df081000031e102050063da3ebe02bc38445b3489788b34522d133800a238f09dfb3449f811e8e08e6129f08e18e2f4f78c400411c884cfd45ef1d102c8104890c4825e041166d1186d0da0018091e16bd06f85e01bc015841114a2088953f80523e02ba8038ca442e798a7d6013c8018008ac4e9c9123424400619c784cf84080c018fa05e07cefdd0209d041a42187a160a0802ebc142940030d248307ea1f023e8214422a78423ed90046be1133800a338f0a1fb7e2cf810c8c0ea1d4762cc980480166ec59a8bf02c59922f015d9983002d052420bc5f33f6800a70048c888d92e23421427e108030923c2a7bc77ed40422128d8208310020502f0405380062247854f41790b082202af91a15feda10a3289dbdad94b614c400409c7842fc18882e7f48428fc001fbdae9166600204e38217c262015f6842b1c49e633696bf9080409c8046f1458057ad224544a13bd30a2c552acc36800a33900a5e57fb6842a44ede24b652d85310010271e10bdf41f40000c7c562f68f4fec7089508208c519e2820348f23c09200a14910a5e38087e0cad0c78125592fc91e6aa4d5e1940146720153d05e42c20880ab97e47f0dd3959c38f920303a9fc3919ee931c97d00821c805efe02fccc04701b4dee69296b02008138e081f92f6817b6afc066aa42850a84119007d5292989c01fc4e400e42910c5ed20d20f8063ae3700feb2a82c6e050770a2a894afc946e6828e69a57400729c906afa42011fdba100161c3d4231730571b000c2724123f13483483e018f0163fcc41830be03de65a8858a20014291c11be142850a142207017e6804b4dee69296b0148008138e085f41580be9d208486ac0044c2f74d3926e0922018672015be10a0f8063aa0d15f809eab4a03aa50d4846f387b21b2792acc900829c7862f842800018e766fd7ef3a40c521a1cd172be10712ed3966df9220186726183cb88c000160c0b7a0c883e410015783e80c018e5d))))))))
  h (by decide +kernel)
theorem kUM
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0->0<n->4*((e+n)/4)-e<=tw)
 (va:v=1->a=1)
 (mm:Mid72 i k r e w g a M) :
 0<=6*k+5*r-3*e-5*w-2*g+21*i-6*b-16*v+a-(a%2)+2*(g-g%8)+2*tw+M:=by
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
  have f13:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f14:0<=(-4)*(z/4)+z:=by clear * - zd;omega
  have f15:0<=(4)*(z/4)+(-z):=by clear * - zd;omega
  have f16:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f17:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f18:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f19:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f20:0<=g:=by clear * - g0;omega
  have f21:0<=(-g):=by clear * - g0;omega
  have f22:0<=i+r+(-w):=by clear * - wi;omega
  have f23:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f24:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have f25:0<=2+tw:=by clear * - tl;omega
  have f26:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have nB:0<=M+i:=by clear * - mr;omega
  have o1:(0<=(-1)+(-k)\/(0<=(-1)+k\/(0<=(-r)\/(0<=(-2)+r\/(0<=(-1)+g\/(0<=(-1)+(-g)\/(0<=(-1)+(-w)\/(0<=(-1)+w\/(0<=(-1)+(-i)\/(0<=(-1)+i\/0<=(-2)+M)))))))))):=by clear * - mz;first|omega|(by_contra! tmp;have a0:=mz (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have nH:0<=(-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w:=by clear * - bad g0;omega
  have nR:(0<=(-1)+(-(g/8))\/0<=(g/8)):=by clear * -;omega
  have nF:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have nU:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nC:(0<=(-1)+(-tw)\/0<=tw):=by clear * -;omega
  have n_:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have o0:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have nJ:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have o2:(0<=(-1)+((r-e)/2)+(-((e-u)/4))+(3)*(z/4)+b+e+(-4)*i+(-k)+(-2)*r+(-u)+(4)*v+(2)*w\/0<=(-((r-e)/2))+((e-u)/4)+(-3)*(z/4)+(-b)+(-e)+(4)*i+k+(2)*r+u+(-4)*v+(-2)*w):=by clear * -;omega
  have o6:(0<=(-1)+(3)*(g/8)+(-2)*b+(-e)+(4)*i+(2)*k+r+(-4)*v+(-w)\/0<=(-3)*(g/8)+(2)*b+e+(-4)*i+(-2)*k+(-r)+(4)*v+w):=by clear * -;omega
  have o3:(0<=(-1)+(2)*(g/8)+((e-u)/4)+(z/4)+i+k+(-2)*v\/0<=(-2)*(g/8)+(-((e-u)/4))+(-(z/4))+(-i)+(-k)+(2)*v):=by clear * -;omega
  have o9:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have o4:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have o5:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  have o7:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have o8:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  exact eK (a8 9 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 (g/4))) (a8 3 (a9 M) (a9 (g/8)))) (a8 6 (a8 5 (a9 ((r-e)/2)) (a9 ((e-u)/4))) (a8 7 (a9 (z/4)) (a8 8 (a9 a) (a9 b))))) (a8 14 (a8 11 (a8 10 (a9 e) (a9 g)) (a8 12 (a9 i) (a8 13 (a9 k) (a9 r)))) (a8 16 (a8 15 (a9 tw) (a9 u)) (a8 17 (a9 v) (a8 18 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨nB,⟨o1,nH⟩⟩,⟨nR,⟨nF,nU⟩⟩⟩⟩,⟨⟨⟨nC,⟨n_,o0⟩⟩,⟨nJ,⟨o2,o6⟩⟩⟩,⟨⟨o3,⟨o9,o4⟩⟩,⟨o5,⟨o7,o8⟩⟩⟩⟩⟩⟩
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
  have f12:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f13:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f16:0<=(-2)*(a/2)+a:=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f19:(0<=i+r+(-w)\/(0<=(-e)+(2)*g+(2)*i+r+(-2)*w\/0<=4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)):=by clear * - ml;omega
  have f20:0<=(-4)+g:=by clear * - ge gd;omega
  have f21:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f22:0<=(-z):=by clear * - zz;omega
  have f23:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f24:0<=(-g)+r:=by clear * - far;omega
  have f25:(0<=i+r+(-w)\/0<=(-a)+(-2)*g+r+w):=by clear * - far;omega
  have f26:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have nB:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have o1:0<=2+tw:=by clear * - tl;omega
  have nH:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have nR:(0<=(-v)\/0<=1+(-a)):=by clear * - va ii iv vn;first|omega|(by_contra! tmp;have a0:=va (by omega);omega)
  have nF:0<=M+i:=by clear * - mr;omega
  have nU:(0<=(-g)\/(0<=2+(-r)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-2)+a\/((0<=(-1)+i\/0<=(-1)+(-i))\/0<=(-2)+M)))))):=by clear * - mo;first|omega|(by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have nC:(0<=(-1)+(-e)\/(0<=(-1)+e\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=1+(-a)\/(0<=(-3)+a\/0<=(-2)+M)))))):=by clear * - me;first|omega|(by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have n_:0<=(-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w:=by clear * - bad ge;omega
  have o0:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nJ:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have o2:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have o6:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have o3:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have o9:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have o4:(0<=(-2)+(-(a/2))+(-(g/4))+(2)*(g/8)+(-e)+(-g)+(2)*i+k+r+(-2)*v\/0<=1+(a/2)+(g/4)+(-2)*(g/8)+e+g+(-2)*i+(-k)+(-r)+(2)*v):=by clear * -;omega
  have o5:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  have o7:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have o8:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  exact eL (a8 9 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 (g/4))) (a8 3 (a9 M) (a9 (g/8)))) (a8 6 (a8 5 (a9 ((r-e)/2)) (a9 ((e-u)/4))) (a8 7 (a9 a) (a8 8 (a9 b) (a9 e))))) (a8 13 (a8 11 (a8 10 (a9 g) (a9 i)) (a8 12 (a9 k) (a9 r))) (a8 15 (a8 14 (a9 tw) (a9 u)) (a8 16 (a9 v) (a8 17 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨nB,⟨o1,nH⟩⟩,⟨nR,⟨nF,nU⟩⟩⟩⟩,⟨⟨⟨nC,⟨n_,o0⟩⟩,⟨nJ,⟨o2,o6⟩⟩⟩,⟨⟨o3,⟨o9,o4⟩⟩,⟨o5,⟨o7,o8⟩⟩⟩⟩⟩⟩
 ·have tn:=tn (by omega) (by omega)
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
  have f12:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f15:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f16:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f17:0<=(-4)+g:=by clear * - ge gd;omega
  have f18:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=u:=by clear * - near;omega
  have f22:0<=(-u):=by clear * - near;omega
  have f23:(0<=(-a)+(-2)*g+n+r+w\/0<=(-2)*g+i+(2)*n+r):=by clear * - near;omega
  have f24:0<=(-4)*((e+n)/4)+e+tw:=by clear * - tn;omega
  have f25:0<=3+(4)*((e+n)/4)+(-e)+(-n):=by clear * - tn;omega
  have f26:0<=M+i:=by clear * - mr;omega
  have nB:0<=(-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w:=by clear * - bad ge;omega
  have o1:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have nH:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nR:(0<=1+(-((e+n)/4))\/0<=(-2)+((e+n)/4)):=by clear * -;omega
  have nF:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have nU:(0<=(-((e+n)/4))\/0<=(-1)+((e+n)/4)):=by clear * -;omega
  have nC:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have n_:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have o0:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have nJ:(0<=(-w)\/0<=(-1)+w):=by clear * -;omega
  exact eM (a8 9 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 (g/4))) (a8 3 (a9 M) (a9 ((e+n)/4)))) (a8 6 (a8 5 (a9 (g/8)) (a9 ((r-e)/2))) (a8 7 (a9 a) (a8 8 (a9 b) (a9 e))))) (a8 14 (a8 11 (a8 10 (a9 g) (a9 i)) (a8 12 (a9 k) (a8 13 (a9 n) (a9 r)))) (a8 16 (a8 15 (a9 tw) (a9 u)) (a8 17 (a9 v) (a8 18 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨nB,o1⟩,⟨nH,⟨nR,nF⟩⟩⟩,⟨⟨nU,nC⟩,⟨n_,⟨o0,nJ⟩⟩⟩⟩⟩⟩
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
  have f12:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f13:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f16:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f17:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f18:0<=(-4)+g:=by clear * - ge gd;omega
  have f19:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f20:0<=(-z):=by clear * - zz;omega
  have f21:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f23:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f24:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f25:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f26:(0<=(-v)\/0<=1+(-a)):=by clear * - high ii iv vn;omega
  have nB:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have o1:0<=2+tw:=by clear * - tl;omega
  have nH:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have nR:0<=M+i:=by clear * - mr;omega
  have nF:(0<=(-g)\/(0<=2+(-r)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-2)+a\/((0<=(-1)+i\/0<=(-1)+(-i))\/0<=(-2)+M)))))):=by clear * - mo;first|omega|(by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have nU:(0<=(-g)\/(0<=2+(-r)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-1)+a\/(0<=(-1)+(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/0<=(-3)+M)))))))):=by clear * - mt;first|omega|(by_contra! tmp;have a0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have nC:(0<=(-1)+(-e)\/(0<=(-1)+e\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=1+(-a)\/(0<=(-3)+a\/0<=(-2)+M)))))):=by clear * - me;first|omega|(by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have n_:0<=(-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w:=by clear * - bad ge;omega
  have o0:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nJ:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have o2:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have o6:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have o3:(0<=4+(-u)\/0<=(-5)+u):=by clear * -;omega
  have o9:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have o4:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have o5:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have o7:(0<=4+(-g)\/0<=(-5)+g):=by clear * -;omega
  have o8:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have ol:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have oc:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have oo:(0<=(-(g/8))\/0<=(-1)+(g/8)):=by clear * -;omega
  have os:(0<=5+(-u)\/0<=(-6)+u):=by clear * -;omega
  have og:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have oi:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  have oq:(0<=2+(-(g/4))\/0<=(-3)+(g/4)):=by clear * -;omega
  have ou:(0<=(-5)+(-((e-u)/4))\/0<=4+((e-u)/4)):=by clear * -;omega
  have ob:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have ot:(0<=16+(-w)\/0<=(-17)+w):=by clear * -;omega
  have on:(0<=8+(-k)\/0<=(-9)+k):=by clear * -;omega
  have oj:(0<=(g/4)+(-((r-e)/2))\/0<=(-1)+(-(g/4))+((r-e)/2)):=by clear * -;omega
  exact eN (a8 9 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 (g/4))) (a8 3 (a9 M) (a9 (g/8)))) (a8 6 (a8 5 (a9 ((r-e)/2)) (a9 ((e-u)/4))) (a8 7 (a9 a) (a8 8 (a9 b) (a9 e))))) (a8 13 (a8 11 (a8 10 (a9 g) (a9 i)) (a8 12 (a9 k) (a9 r))) (a8 15 (a8 14 (a9 tw) (a9 u)) (a8 16 (a9 v) (a8 17 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,nB⟩⟩⟩⟩⟩,⟨⟨⟨⟨o1,⟨nH,nR⟩⟩,⟨⟨nF,nU⟩,⟨nC,n_⟩⟩⟩,⟨⟨o0,⟨nJ,o2⟩⟩,⟨⟨o6,o3⟩,⟨o9,o4⟩⟩⟩⟩,⟨⟨⟨o5,⟨o7,o8⟩⟩,⟨⟨ol,oc⟩,⟨oo,os⟩⟩⟩,⟨⟨⟨og,oi⟩,⟨oq,ou⟩⟩,⟨⟨ob,ot⟩,⟨on,oj⟩⟩⟩⟩⟩⟩
private def dJ:=a8 11 (a8 5 (a8 2 (a8 1 bu (a9 (ab (a7 nPc nPI)))) (a8 3 (a9 (ab (a7 (a7 nPF nPH) nPK))) (a8 4 (a9 cW) (a9 (ab (a7 (a7 nP7 nPi) nPT)))))) (a8 8 (a8 6 (a9 (ab (a7 (a7 nPx nPe) nPY))) (a8 7 nP6 (a9 (ab (a7 nPI nPE))))) (a8 9 (a9 (ab (a7 (a7 (a7 (a7 nPc bq) aD) dk) nPG))) (a8 10 (a9 cB) iZ)))) (a8 16 (a8 13 (a8 12 kj (a9 (ab (a7 (a7 (am 7) (ai (8) 2)) nPV)))) (a8 14 nPv (a8 15 (a9 (ab nPV)) (a9 (ab (a7 (a7 nPI nPT) nPG)))))) (a8 19 (a8 17 (a9 (aj (ab nPK) (ab (a7 nPS nPT)))) (a8 18 (a9 (aj (ab (a7 (a7 (a7 nPZ nPE) nPY) nPB)) (ab (a7 (a7 (a7 nPZ nPQ) nPT) nPG)))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 i_ (ai (-24) 2)) (ai (6) 5)) (ai (2) 6)) (ai (6) 7)) (ai (-19) 8)) (ai (-8) 9)) (ai (-6) 10)) (ai (20) 11)) (ai (4) 12)))))) (a8 20 (a9 gb) (a8 21 nPf cq))))
private theorem fu (c:Int.Internal.Linear.Context) (h:present c dJ):False:=
 sumFalse c dJ
  (WD 19 (jI 398467 0xf500c) (WD 16 (WD 17 (WD 20 (jI 132227 0x6029) (WD 21 (jI 132228 0xf0023) (jI 664205 0xc62f0185c2c2c02e94ab10))) (WD 21 (jI 132228 0xf0023) (WD 20 (jI 132227 0x6029) (jI 664203 0x18c5e0313a5806d794580)))) (jI 664204 0x5e04b4b91846009a30844)))
  h (by decide +kernel)
private def dK:=a8 20 (a8 10 (a8 5 (a8 2 hY (a8 3 gy (a8 4 nPy l5))) (a8 7 (a8 6 nPv (a9 (ab l6))) (a8 8 e7 (a8 9 nPz hZ)))) (a8 15 (a8 12 (a8 11 (a9 (ab l7)) (a9 (ab l8))) (a8 13 iZ (a8 14 (a9 (ab (a7 (a7 nPZ ba) nPB))) l9))) (a8 17 (a8 16 i2 cw) (a8 18 i3 (a8 19 cx (a9 aZ)))))) (a8 30 (a8 25 (a8 22 (a8 21 la iP) (a8 23 (a9 (aj (ab (a7 (ai (-5) 8) eF)) (ab (a7 (a7 nP3 nPD) nPL)))) (a8 24 (a9 (aj (ab (a7 (a7 nPE nPD) nPM)) (ab (a7 (a7 (a7 nPh bI) nPK) nPM)))) (a9 (ab (a7 (a7 (a7 (a7 lf (ai (-8) 10)) (ai (-6) 11)) (ai (20) 13)) (ai (4) 14))))))) (a8 27 (a8 26 nPf (a9 (aj (ab (a7 nPX nPM)) (ab (a7 nPm nPL))))) (a8 28 (a9 iy) (a8 29 bF dY)))) (a8 35 (a8 32 (a8 31 (a9 (aj (ab (a7 nPU nPY)) (ab (a7 nPd nPT)))) bG) (a8 33 bt (a8 34 bJ aX))) (a8 37 (a8 36 (a9 hJ) (a9 gx)) (a8 38 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPX nPk) nPZ) bB) (ai (6) 3)) nPW) nPi) nPb) nPH) bf) nP2) nPD) (ai (-4) 13)) nPM)) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPm (ak 0)) nPp) bC) (ai (-6) 3)) nPa) nPe) nPV) nPI) (ai (-3) 9)) bx) nPK) (ai (4) 13)) nPL)))) (a8 39 aW (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPF nPZ) (ai (-3) 2)) (ai (6) 3)) nPi) nPb) nP3) bf) nPT) nPu) (ai (-3) 13))) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPS nPp) (ai (3) 2)) (ai (-6) 3)) nPe) nPV) bI) (ai (-3) 9)) nPY) cO) (ai (3) 13))))))))))
private theorem fv (c:Int.Internal.Linear.Context) (h:present c dK):False:=
 sumFalse c dK
  (WD 22 (jI 664205 0x1315dbc85e68f009e0fb194c) (WD 25 (jI 132227 0x64e7) (WD 26 (jI 533133 0x5980ad5d12e00fd4b484a4) (WD 27 (jI 787343 0x22140780c8a5777b3ca20b089615640000) (WD 28 (jI 132227 0x418e) (WD 29 (WD 30 (WD 31 (WD 32 (jI 263052 0x8c00e0846120b21) (jI 533388 0x6857009616a0bbca2c93)) (jI 533388 0x137009616a0bbca2c906a)) (WD 33 (WD 34 (WD 23 (jI 664461 0xc1b47cc00c509daef2d8b288) (WD 35 (jI 664462 0x860da3e818a6276b84b2d8b2c8) (WD 36 (WS 13 3 0x412108c81e) (jI 533387 0x6017c25859b9bbd7241148)))) (jI 533387 0x5c047c02585bbbd7241148)) (WD 37 (jI 263051 0x36e88027ad0848c30) (WD 23 (jI 533135 0x6007800fe63082af210914422) (WD 38 (jI 533135 0x10c02fcc62615790848a003c28) (WD 39 (jI 263305 0x35600541562540) (jI 664209 0x1623003d3017c6a61d8941e2445a9b98c))))))) (jI 533388 0x33c0258ca0be8b049148)))))))
  h (by decide +kernel)
private def dL:=a8 16 (a8 8 (a8 4 ju (a8 6 (a8 5 (a9 (ab (a7 iQ nPM))) (a9 (ab jw))) jx)) (a8 12 (a8 10 (a8 9 (a9 (ab (a7 nPE nPT))) (a9 (ab jA))) (a8 11 e7 aU)) (a8 14 (a8 13 hZ i0) (a8 15 i1 i2)))) (a8 24 (a8 20 (a8 18 (a8 17 cw i3) (a8 19 e6 (a9 (ab (a7 nPb nPM))))) (a8 22 (a8 21 nPy (a9 cy)) (a8 23 (a9 jC) jE))) (a8 28 (a8 26 (a8 25 jF (a9 jG)) (a8 27 (a9 (ab (a7 (a7 (a7 (a7 lf (ai (-8) 10)) (ai (-6) 12)) (ai (20) 14)) di))) bA)) (a8 30 (a8 29 nPf (a9 gN)) (a8 31 bt (a8 32 (a9 (aj (ab (a7 (a7 (a7 (a7 cv nPV) nPI) nPK) nPL)) (ab (a7 (a7 (a7 (a7 nPa nPb) nPH) nPD) nPM)))) bJ)))))
private def na:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 1
private theorem fz (c:Int.Internal.Linear.Context) (h:present c dL):False:=
 sumFalse c dL
  (na 0x163060c183070d9e7c53d0defc0c05a42004d2800208a3c20f717c27a04bd7e00b80e0815009c24400c328f097dc228008120c0bf74c993e64c9c4030cb1070d522ee2cd2440008238d073ee66e6418d67e82f621802ea5b900208a4422f708a002048302fe0ca058067832824019c604c09000812140ef70216486091610014747804003400b8864018852013fb8450010241817f065044033bc64c9f3264e1610990062f40b648da970280200e341ef708a002048302fe0ca058067832824019c604c09000812140ef148022383062428115c102284854c10b00a339109fe0ca08806762890840a21721004038b057e0c2058067830824019db3879f14f437bf030169080134a0008228f083dc228008120c0bfe41d98c006048403be0c208806760c183060e1b3cf8a7a1bdf8180b484009a500041147841ec2f005a52bdd2634c8118001467180efb8450010241817ec99326504c45442d7550ec252c382c6c6402f081a60018052215fc1940b00cf065048033c084a139432eeee13583a307c56017467200061948855f065044033c1840b00cf061048033b670f3e29e86f7e0602d210026940010451e107b8450010241817fc83b31800c0908077c1841100ce4f)
  h (by decide +kernel)
private def dM:=a8 25 (a8 12 (a8 6 (a8 3 (a8 1 aY (a8 2 bu iP)) (a8 4 nPz (a8 5 gV (a9 eD)))) (a8 9 (a8 7 (a9 (ab ks)) (a8 8 (a9 (ab kt)) (a9 (ab (a7 (a7 ku aF) nPJ))))) (a8 10 nPv (a8 11 eo (a9 (ab (a7 (ai (-4) 2) nPT))))))) (a8 18 (a8 15 (a8 13 li (a8 14 gW hx)) (a8 16 iZ (a8 17 (a9 (ab (a7 (a7 nPZ eH) nPL))) (a9 (ab (a7 (a7 nPF (ai (2) 6)) nPM)))))) (a8 21 (a8 19 iR (a8 20 iI iK)) (a8 23 (a8 22 cw (a9 (ab j3))) (a8 24 cT (a9 (ab (a7 nPE nPN)))))))) (a8 38 (a8 31 (a8 28 (a8 26 (a9 (ab (a7 (a7 (a7 nPV bx) nPC) nPR))) (a8 27 (a9 (ab (a7 (a7 (a7 nPb nP2) nPO) nPJ))) ko)) (a8 29 (a9 (ab (a7 (a7 (a7 (a7 (a7 nPU aV) (ai (4) 10)) (ai (5) 11)) (ai (4) 13)) (ai (-5) 16)))) (a8 30 (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 i_ (ai (-24) 3)) (ai (6) 8)) (ai (-6) 9)) (ai (6) 10)) (ai (-19) 11)) (ai (-8) 12)) (ai (-6) 13)) (ai (20) 15)) cN))) nPf))) (a8 34 (a8 32 (a9 kf) (a8 33 (a9 (aj (ab (a7 nPF nPM)) (ab (a7 nPS nPL)))) bG)) (a8 36 (a8 35 (a9 (aj (ab (a7 nPX nPO)) (ab (a7 nPm nPC)))) bm) (a8 37 aW aX)))) (a8 44 (a8 41 (a8 39 el (a8 40 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 nPA bB) nPK) nPO) nPP) nPR)) (ab (a7 (a7 (a7 (a7 bC nPD) nPC) nPN) nPJ)))) cH)) (a8 42 aR (a8 43 bt (a9 (aj (ab (a7 (a7 nPU nPO) nPP)) (ab (a7 (a7 nPd nPC) nPN))))))) (a8 47 (a8 45 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPU nPk) nPZ) bB) (ai (6) 3)) nPH) nPE) nPY) eF) nP4) nPC) aF) nPJ)) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPd (ak 0)) nPp) bC) (ai (-6) 3)) nPI) nPQ) nPT) dk) hE) nPO) di) nPR)))) (a8 46 bA (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 nPA eh) nPa) nPE) nPO) nPP)) (ab (a7 (a7 (a7 (a7 eg nPW) nPQ) nPC) nPN)))))) (a8 49 (a8 48 (a9 (aj (ab (a7 (a7 lj nPC) nPN)) (ab (a7 (a7 lk nPO) nPP)))) (a9 (aj (ab (a7 (a7 (a7 lj nPD) nPC) nPN)) (ab (a7 (a7 (a7 lk nPK) nPO) nPP))))) (a8 50 (a9 iO) (a9 (aj (ab (a7 (a7 nPA aT) nPi)) (ab (a7 aS nPe)))))))))
private def nb:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem fD (c:Int.Internal.Linear.Context) (h:present c dM):False:=
 sumFalse c dM
  (nb 0x3c7d02144914234c4aaa70228503aafbca920e28d8e000a338f08de55ab97b062c8703e4983e03fb003497863fe31627d90e74c3140018672417ba0c8826411015ef104087e04fc06b5924200033482014471e11bd8b006b33180201100302c402ef60c01accc840430000c0b100bb9407ec0a508046c02e86aa0520030146840e82d2129054057d89c61b4500fc325a148eca138008138e07df54d411b65100010122013781a0450020584035e94a2ea3e600e8522f59d1a04d95124b100c338e091e974e3c4de11289183147260a5606276e4c45c80390e442d7823c4a0c4144c41004048a059e50a70bf6604388749dc2d262b1282c22194430316000729c8860f4260f85c5f110c02525c5463428d1c648080519c804ceb3a2c79166022ab070c9852601fa9c00100720133d2476959808aae9a567040a008038c071c80ba5d26393009418af18b1a7d23244028ce402678c404a21060040b0a07bc894792b026c22012600c29100abcc24d5810ac104006148704de750e1c5ab86019a0174d8132b14a0008038f085e954ac50a11de30001fdd34ace081401007180fb99ba9540a8a0020243824e3227e492a02459106600c09140cbac4b7015c2091080a79880309c6036e39b600b9a136600c090e0a3afc3bc9810d1d38877172984cae0e1b8238f874801c10880729c986ae8212101044057a2140780d8a1757d3ca20b28814312b2000000601c8056e28300d4298174d12507040940010071c103b6848010241816e41)
  h (by decide +kernel)
theorem kUQ
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (flat:g=4->z=0->u=0->2<=D/\(4<=n->6<=D)) :
 0<=8*k+6*r-2*e-4*w-6*g+19*i-6*b-20*v+2*a-2*(a%2)+4*(1*D)+3*(g-g%8)+8*(if 0<g then e else 0):=by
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
  have f2:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=r:=by clear * - rn;omega
  have f7:0<=i+k:=by clear * - ki;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=1+D:=by clear * - lo;omega
  have f11:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f12:0<=7+(8)*(g/8)+(-g):=by clear * -;omega
  have f13:0<=g:=by clear * - g0;omega
  have f14:0<=(-g):=by clear * - g0;omega
  have f15:0<=i+r+(-w):=by clear * - wi;omega
  have f16:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f17:(0<=D+k+(-r)+w\/0<=D+(-k)+r+(-w)):=by clear * - zl;omega
  have f18:0<=(-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(2)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear * - bad g0;omega
  have f19:(0<=(-1)+(-(g/8))\/0<=(g/8)):=by clear * -;omega
  have f20:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f21:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  exact fu (a8 6 (a8 3 (a8 1 (a9 (a/2)) (a8 2 (a9 D) (a9 (g/8)))) (a8 4 (a9 ((r-e)/2)) (a8 5 (a9 a) (a9 b)))) (a8 9 (a8 7 (a9 e) (a8 8 (a9 g) (a9 i))) (a8 11 (a8 10 (a9 k) (a9 r)) (a8 12 (a9 v) (a9 w))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩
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
  have f9:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f10:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f11:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f12:0<=1+D:=by clear * - lo;omega
  have f13:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f14:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f15:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f16:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f17:0<=(-4)+g:=by clear * - ge gd;omega
  have f18:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=(-g)+r:=by clear * - far;omega
  have f22:(0<=(-5)*g+(4)*r\/0<=(-2)*g+r+w):=by clear * - far;omega
  have f23:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have f24:0<=(-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear * - bad ge;omega
  have f25:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f26:(0<=3+(-w)\/0<=(-4)+w):=by clear * -;omega
  have nB:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have nR:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have nF:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have nH:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have nC:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have nJ:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have n_:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have o3:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have o4:(0<=1+(-a)\/0<=(-2)+a):=by clear * -;omega
  have o1:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  have nU:(0<=3+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-(u/2))+(-b)+e+(-g)+(3)*i+(2)*k+r+(-4)*v+(-w)\/0<=(-4)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+(u/2)+b+(-e)+g+(-3)*i+(-2)*k+(-r)+(4)*v+w):=by clear * -;omega
  have o2:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have o0:(0<=1+D+(-3)*(g/4)+(6)*(g/8)+(-b)+e+(-2)*g+(3)*i+k+(2)*r+(-3)*v\/0<=(-2)+(-D)+(3)*(g/4)+(-6)*(g/8)+b+(-e)+(2)*g+(-3)*i+(-k)+(-2)*r+(3)*v):=by clear * -;omega
  exact fv (a8 8 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a9 (g/8)))) (a8 6 (a8 5 (a9 (u/2)) (a9 a)) (a8 7 (a9 b) (a9 e)))) (a8 12 (a8 10 (a8 9 (a9 g) (a9 i)) (a8 11 (a9 k) (a9 r))) (a8 14 (a8 13 (a9 u) (a9 v)) (a8 15 (a9 w) (a9 z))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨nB,⟨nR,nF⟩⟩⟩⟩,⟨⟨⟨nH,nC⟩,⟨nJ,⟨n_,o3⟩⟩⟩,⟨⟨o4,o1⟩,⟨nU,⟨o2,o0⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=i+k:=by clear * - ki;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f15:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f16:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f17:0<=(-4)+g:=by clear * - ge gd;omega
  have f18:0<=(-z):=by clear * - zz;omega
  have f19:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f20:0<=u:=by clear * - near;omega
  have f21:0<=(-u):=by clear * - near;omega
  have f22:(0<=(-a)+(-2)*g+n+r+w\/0<=(-2)*g+i+(2)*n+r):=by clear * - near;omega
  have f23:0<=D+(-g)+i+r:=by clear * - near;omega
  have f24:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-1)+z\/(0<=(-1)+(-z)\/(0<=3+(-n)\/0<=(-6)+D))))):=by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f25:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-1)+z\/(0<=(-1)+(-z)\/0<=(-2)+D)))):=by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f26:0<=(-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear * - bad ge;omega
  have nB:(0<=(-(g/8))\/0<=(-1)+(g/8)):=by clear * -;omega
  have nR:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nF:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have nH:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have nC:(0<=(-1)+(-((r-e)/2))+(-e)+g+(-n)+v\/0<=((r-e)/2)+e+(-g)+n+(-v)):=by clear * -;omega
  have nJ:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  exact fz (a8 8 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a9 (g/8)))) (a8 6 (a8 5 (a9 ((r-e)/2)) (a9 a)) (a8 7 (a9 b) (a9 e)))) (a8 12 (a8 10 (a8 9 (a9 g) (a9 i)) (a8 11 (a9 k) (a9 n))) (a8 14 (a8 13 (a9 r) (a9 u)) (a8 15 (a9 v) (a8 16 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,nB⟩⟩,⟨⟨nR,nF⟩,⟨nH,⟨nC,nJ⟩⟩⟩⟩⟩⟩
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
  have f11:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f19:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f20:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f21:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f22:0<=(-4)+g:=by clear * - ge gd;omega
  have f23:0<=(-z):=by clear * - zz;omega
  have f24:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f25:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f26:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have nB:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have nR:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have nF:0<=(-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear * - bad ge;omega
  have nH:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nC:(0<=3+(-w)\/0<=(-4)+w):=by clear * -;omega
  have nJ:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have n_:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have o3:(0<=3+(-r)\/0<=(-4)+r):=by clear * -;omega
  have o4:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have o1:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have nU:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have o2:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have o0:(0<=(-1)+(-2)*(g/4)+(-i)+(-r)+v+w\/0<=(2)*(g/4)+i+r+(-v)+(-w)):=by clear * -;omega
  have ol:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have o8:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have o9:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have oi:(0<=2+(-r)+v\/0<=(-3)+r+(-v)):=by clear * -;omega
  have oj:(0<=2+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-b)+e+(-g)+(4)*i+(2)*k+r+(-4)*v+(-w)\/0<=(-3)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+b+(-e)+g+(-4)*i+(-2)*k+(-r)+(4)*v+w):=by clear * -;omega
  have ob:(0<=(-(g/8))\/0<=(-1)+(g/8)):=by clear * -;omega
  have o5:(0<=(-1)+(4)*(g/8)+((r-e)/2)+e+(-r)+v\/0<=(-4)*(g/8)+(-((r-e)/2))+(-e)+r+(-v)):=by clear * -;omega
  have oc:(0<=(-1)+(4)*(g/8)+e+(-g)+r+(-v)\/0<=(-4)*(g/8)+(-e)+g+(-r)+v):=by clear * -;omega
  have og:(0<=(-1)+(4)*(g/8)+e+(-g)+i+r+(-v)\/0<=(-4)*(g/8)+(-e)+g+(-i)+(-r)+v):=by clear * -;omega
  have o6:(0<=3+(-(u/4))\/0<=(-4)+(u/4)):=by clear * -;omega
  have o7:(0<=(-1)+(2)*(u/4)+(-(u/2))\/0<=(-2)*(u/4)+(u/2)):=by clear * -;omega
  exact fD (a8 9 (a8 4 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a9 (g/8)))) (a8 6 (a8 5 (a9 ((r-e)/2)) (a9 (u/4))) (a8 7 (a9 (u/2)) (a8 8 (a9 a) (a9 b))))) (a8 13 (a8 11 (a8 10 (a9 e) (a9 g)) (a8 12 (a9 i) (a9 k))) (a8 15 (a8 14 (a9 r) (a9 u)) (a8 16 (a9 v) (a8 17 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,nB⟩⟩,⟨nR,⟨nF,nH⟩⟩⟩,⟨⟨nC,⟨nJ,n_⟩⟩,⟨⟨o3,o4⟩,⟨o1,nU⟩⟩⟩⟩,⟨⟨⟨o2,⟨o0,ol⟩⟩,⟨o8,⟨o9,oi⟩⟩⟩,⟨⟨oj,⟨ob,o5⟩⟩,⟨⟨oc,og⟩,⟨o6,o7⟩⟩⟩⟩⟩⟩
private def dN:=a8 18 (a8 9 (a8 4 (a8 2 dZ (a8 3 bj jJ)) (a8 6 (a8 5 aP ji) (a8 7 jk (a8 8 cj jl)))) (a8 13 (a8 11 (a8 10 g6 nP1) (a8 12 aU es)) (a8 15 (a8 14 g7 g8) (a8 16 j5 (a8 17 (a9 (ab (a7 (a7 nPk aS) nPC))) hU))))) (a8 27 (a8 22 (a8 20 (a8 19 bD (a9 (aj (ab (a7 (a7 i9 nPD) a_)) (ab (a7 (a7 nPu nPG) a_))))) (a8 21 (a9 (aj (ab (a7 (a7 nP2 nPB) cP)) (ab (a7 (a7 ll nPB) nPN)))) nP9)) (a8 24 (a8 23 (a9 be) (a9 (aj (ab nPM) (ab (a7 nPS nPB))))) (a8 25 (a9 (ab (a7 (a7 (ai (-4) 4) nPI) nPO))) (a8 26 (a9 (ab (a7 jY nPC))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 j6 (ai (-3) 7)) (ai (82) 8)) (ai (41) 9)) (ai (-100) 10)) (ai (-41) 11)) (ai (-41) 12)) (ai (100) 14)) (ai (11) 15)) (ai (-85) 16)))))))) (a8 31 (a8 29 (a8 28 cq (a9 jH)) (a8 30 eA cH)) (a8 33 (a8 32 (a9 gb) bF) (a8 34 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 nPg nPh) nPH) nPT) nPB) nPM) nPN)) (ab (a7 (a7 (a7 (a7 (a7 (a7 hS nPc) nPI) nPY) nPG) nPL) nPP)))) (a8 35 aG (a9 (aj (ab (a7 ip nPH)) (ab (a7 ei nPI)))))))))
private def nh:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun _=>((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem fH (c:Int.Internal.Linear.Context) (h:present c dN):False:=
 sumFalse c dN
  (nh 0x36509a00847a084844f4211b05cbd090880a081e59a1fe8b62f0075c00b39c7870eea12e7013a825003e64a661006128b065f2c1029c0000e180e77cba33851b1f424405a8e517524a1a88f50464b8380010038d0ade8ecf1518cc403a1681a0ab5518a386390831e00418e382d73d7778ca41160e0f5a9019e12275ce64f5a2dcf80eb8012638f0cdc664f2e91c00af145a0d0abaeb085e00300e34257f209a8c0060484039debeff70207aee888d85c3fd7d142205103d6600bdb2f01d70051ca4038774f974670a363e84880b51ca2ea4943511ea08c970700020071a15bd1d9e2a319880742d034156aa31470c721063c00831c705ae7aeef194822c1c1eb52033c244eb9cc9eb45b9f01d70024c71e19bbcd12ec0058c5c2cda82a12ba75820bc00701c684efe41351800c0908073be814787d01128d363b19464a32fb8d831020deb5b8500024c71e18bd1f0f8bd74081476d8ec27ac8a3228c9f71b0620436e14000a31c806cfe41351800c0908073ae7cea24670f3446f201a8345a82a12bd446320823001c071a13bd1d9e2a319880742d034156aa31470c721063c00831c705af01480c0040b0806b9ea8bc92a0251a1ea89067024bac99d5b2783ac00801c705cf013108e17a0212113e8846dfa1211281e59a1fe8b62f0075c00b39c706af4787d01128d363b19464a32fb8d831020deb5b8500024c71e18bfaf05e2e2d0107a8c683d2710bd009175899aad89e075800a41c786afe41351800c0908073b85b10169a54487a514062a4944a30ac0c8171010038d0add3407aec67204f50638135146390a24f50419fccca40638012338f0c9e13a1347348e0040040487049cc2f59b2ec2eb44a240054040288e301e774f8664f2e91c00af145a0d0abaeb085e00300e34257f209a8c0060484039debeff70207adb63a2236170ff5f450881440f59803ef011f0051ca4038774fa109a39a470020020243824e33279748e00578a2d06855d75842f0018071a12bf904d46003024201cef1f0f0a1804dc28ca1d4228127450d0bc00701c604afe41351800c0908073be80d5c0f0826007506316c2bcd40ea15fc2f1c66bca042024e71e1938a3cf2f5c00a34c729713d51451453ece242806c80820092148066fe41351800c0908073e6002200102c201ae51)
  h (by decide +kernel)
private def dP:=a8 14 (a8 7 (a8 3 (a8 1 nPv (a8 2 (a9 cB) aY)) (a8 5 (a8 4 lm (a9 (ab (a7 nPb nPI)))) (a8 6 (a9 (ab lq)) nPy))) (a8 10 (a8 8 lr (a8 9 (a9 (ab ls)) (a9 (ab lv)))) (a8 12 (a8 11 j5 (a9 (ab (a7 (a7 nPk nP7) nPT)))) (a8 13 (a9 (ab (a7 (a7 nPF nPx) nPY))) bD)))) (a8 21 (a8 17 (a8 15 (a9 (ab j7)) (a8 16 bE lw)) (a8 19 (a8 18 gy (a9 (aj (ab (a7 (a7 eH nPE) nPB)) (ab (a7 (a7 eH nPb) nPE))))) (a8 20 (a9 ly) lz))) (a8 24 (a8 22 bA (a8 23 aW (a9 (aj (ab (a7 nPX nPY)) (ab j3))))) (a8 26 (a8 25 aR (a9 (aj (ab (a7 nPq nPH)) i4))) (a8 27 nPf cU))))
private theorem fM (c:Int.Internal.Linear.Context) (h:present c dP):False:=
 sumFalse c dP
  (WD 18 (WD 20 (WD 21 (jI 1208975 0xfa42046d941389c1387c5995f1f3c42edc129308) (WD 22 (jI 1073807 0xb84a4231b16e2e120b94833c4975ccc00ff047c) (WD 23 (jI 934542 0x40e400b482e343a5160dd86200f370c4) (WD 24 (jI 1069710 0x2dc902cc231b6e242e9ea4975c33803cf247c) (WD 25 (WD 26 (WD 27 (jI 132227 0x4d4c) (jI 398220 0x20051ac4210461521)) (jI 1069710 0x3d6902cc231bb02e007c89475c33ab74f275c)) (jI 934541 0x4b7202a30874a308a928b7ba3d4)))))) (jI 1069709 0x2a604481f4e9b07a51c32514a4ba294)) (jI 934541 0xa2f1551d28c22a4a04a28ba17c))
  h (by decide +kernel)
private def dQ:=a8 14 (a8 7 (a8 3 (a8 1 nPv (a8 2 (a9 cB) lm)) (a8 5 (a8 4 (a9 (ab (a7 nPF nPc))) (a9 (ab (a7 (a7 nP7 nPc) nPE)))) (a8 6 (a9 (ab (a7 (a7 nPx nPh) nPQ))) nP9))) (a8 10 (a8 8 (a9 (ab lq)) (a8 9 nPy lr)) (a8 12 (a8 11 (a9 (ab ls)) (a9 (ab lv))) (a8 13 bD (a9 (ab j7)))))) (a8 21 (a8 17 (a8 15 lw (a8 16 nP6 (a9 (ab nPY)))) (a8 19 (a8 18 (a9 (ab (a7 (a7 (a7 nPk nPi) nPb) nPE))) (a9 ly)) (a8 20 aW cq))) (a8 24 (a8 22 bJ (a8 23 (a9 lS) (a9 j8))) (a8 26 (a8 25 (a9 (aj (ab (a7 nPU nPQ)) (ab (a7 nPd nPE)))) aR) (a8 27 (a9 (aj (ab (a7 nPA nPG)) (ab nPB))) (a9 (aj (ab (a7 hS nPD)) (ab (a7 nPg nPK))))))))
private theorem fN (c:Int.Internal.Linear.Context) (h:present c dQ):False:=
 sumFalse c dQ
  (WD 19 (jI 1069710 0x5d041eac82dc28b89128eb867240099e4a0) (WD 20 (jI 132228 0xe8023) (WD 21 (WD 22 (jI 1069710 0x922c8211b64702e244a3ae19c026b70f22ec) (WD 23 (WD 24 (WD 25 (jI 1069711 0x5b804c961fc107ab2251712251d70cf491e4a0) (WD 26 (jI 926607 0xcf68c80a2544378403c289415da895710668) (WD 27 (jI 262795 0x322011a0175415481) (jI 263301 0x11809244)))) (jI 934542 0xf05a08d3c0026ba9c69111a18805cdd)) (jI 922510 0x31121d004d130f308568118fe05c618))) (jI 1073807 0x384947e020f5522285c24451d7334915b9e1))))
  h (by decide +kernel)
private def dU:=a8 37 (a8 18 (a8 9 (a8 4 (a8 2 hY (a8 3 gy nPy)) (a8 6 (a8 5 l5 (a9 (ab gz))) (a8 7 (a9 (ab l6)) (a8 8 e7 nPz)))) (a8 13 (a8 11 (a8 10 (a9 (ab (a7 (ai (-4) 1) nPI))) (a9 (ab (a7 ep nPH)))) (a8 12 (a9 (ab l7)) (a9 (ab l8)))) (a8 15 (a8 14 j5 (a9 (ab (a7 (a7 nPk ba) nPB)))) (a8 16 l9 (a8 17 (a9 (ab (a7 nPZ bB))) bD))))) (a8 27 (a8 22 (a8 20 (a8 19 bE (a9 aZ)) (a8 21 la (a9 (ab (a7 jB nPL))))) (a8 24 (a8 23 (a9 (ab (a7 (a7 (a7 nPE nPu) (ai (-4) 13)) nPM))) (a9 (ab (a7 (a7 (a7 (a7 (a7 nPU cZ) (ai (4) 8)) (ai (5) 9)) eF) (ai (-5) 14))))) (a8 25 (a9 (ab (a7 (a7 eg nPb) nPG))) (a8 26 (a9 (ab (a7 (a7 (a7 nPF eh) nPV) nPB))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 j6 (ai (-3) 6)) (ai (-15) 7)) (ai (41) 8)) (ai (-100) 9)) (ai (-41) 10)) (ai (-41) 11)) (ai (100) 13)) (ai (11) 14)) (ai (-85) 15)))))))) (a8 32 (a8 29 (a8 28 (a9 kl) bG) (a8 30 (a9 gq) (a8 31 (a9 (aj (ab (a7 nPS nPo)) (ab (a7 nPF nPg)))) ew))) (a8 34 (a8 33 kp (a9 (aj (ab (a7 nPd nPo)) (ab (a7 nPU nPg))))) (a8 35 (a9 (aj (ab (a7 (a7 (a7 (a7 nPF (ai (2) 1)) nPQ) nPK) nPC)) (ab (a7 (a7 (a7 (a7 nPS (ai (-2) 1)) nPE) nPD) nPO)))) (a8 36 (a9 (aj (ab (a7 (am 8) nPH)) (ab (a7 (ao (am 9)) nPI)))) (a9 l4))))))) (a8 55 (a8 46 (a8 41 (a8 39 (a8 38 (a9 (aj (ab (a7 (am 17) nPG)) (ab (a7 (ao (am 18)) nPB)))) (a9 (aj (ab (a7 (am 6) nPY)) (ab (a7 b7 nPT))))) (a8 40 (a9 (aj (ab (a7 (a7 (a7 eC nPg) nPV) nPB)) (ab (a7 (a7 (a7 (am 12) nPo) nPb) nPG)))) (a9 (aj (ab (a7 nPs nPo)) (ab (a7 nPq nPg)))))) (a8 43 (a8 42 (a9 (aj (ab (a7 (am 7) nPW)) (ab (a7 (ao (am 8)) nPa)))) bt) (a8 44 lz (a8 45 nPf (a9 (aj (ab (a7 (a7 (a7 j7 nPI) nPQ) nPK)) (ab (a7 (a7 (a7 (a7 nPX nPi) nPH) nPE) nPD)))))))) (a8 50 (a8 48 (a8 47 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (ai (2) 0) nP3) cF) nPT) nPu) (ai (-3) 13)) di)) (ab (a7 (a7 (a7 (a7 (a7 (a7 aC bI) (ai (-4) 9)) nPY) cO) (ai (3) 13)) aF)))) (a9 (aj (ab (a7 (am 12) nPH)) (ab (a7 eC nPI))))) (a8 49 aX (a9 (aj (ab (a7 (am 12) nPW)) (ab (a7 eC nPa)))))) (a8 52 (a8 51 (a9 (aj (ab (a7 (a7 (a7 nPk nPe) nPE) a_)) (ab (a7 (a7 (a7 dW nPi) nPQ) cP)))) (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (ai (2) 1) (al 2)) nPQ) nPY) nPC) nPP)) (ab (a7 (a7 (a7 (a7 (a7 (a7 nPA (ai (-2) 1)) (ak 2)) nPE) nPT) nPO) nPN))))) (a8 53 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (ai (2) 0) (ai (3) 1)) bC) (ai (-3) 8)) cF) nP2) nPD) dj) di)) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 aC (ai (-3) 1)) bB) bq) (ai (-4) 9)) bx) nPK) bH) aF)))) (a8 54 (a9 (aj (ab (a7 (am 10) nPW)) (ab (a7 (ao (am 11)) nPa)))) (a9 (aj (ab (a7 (a7 (am 11) nPK) bH)) (ab (a7 (a7 (ao (am 12)) nPD) dj))))))))) (a8 64 (a8 59 (a8 57 (a8 56 (a9 (aj (ab (a7 (a7 (a7 (a7 (am 7) (ai (-3) 1)) nPI) nPK) nPC)) (ab (a7 (a7 (a7 (a7 (ao (am 8)) (ai (3) 1)) nPH) nPD) nPO)))) (a9 (aj (ab (a7 (a7 (a7 (a7 (am 5) (ak 0)) (ai (3) 3)) nPa) nPV)) (ab (a7 (a7 (a7 (a7 bo nPk) (ai (-3) 3)) nPW) nPb))))) (a8 58 (a9 (aj (ab (a7 (am 23) nPM)) (ab (a7 (ao (am 24)) nPL)))) (a9 (aj (ab (a7 (a7 (a7 (a7 b7 (ak 0)) nPg) nPa) nPV)) (ab (a7 (a7 (a7 (a7 (am 6) nPk) nPo) nPW) nPb)))))) (a8 61 (a8 60 bJ (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 nPk nPZ) nPe) (ai (2) 7)) (ai (-5) 8)) aV) nPK) nPO) (ai (4) 14)) di)) (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 dW nPp) nPi) cZ) (ai (5) 8)) aD) nPD) nPC) dV) aF))))) (a8 62 (a9 (aj (ab (a7 (a7 nPq nPp) nPP)) (ab (a7 (a7 nPs nPZ) nPN)))) (a8 63 (a9 (aj (ab (a7 (am 26) nPM)) (ab (a7 (ao (am 27)) nPL)))) (a9 (aj (ab (a7 (a7 (a7 (a7 (am 20) nPI) nPK) nPC) nPM)) (ab (a7 (a7 (a7 (a7 (ao (am 21)) nPH) nPD) nPO) nPL)))))))) (a8 69 (a8 66 (a8 65 (a9 (aj (ab (a7 (am 5) nPp)) (ab (a7 bo nPZ)))) (a9 lT)) (a8 67 (a9 (aj (ab (a7 (am 15) nPW)) (ab (a7 (ao (am 16)) nPa)))) (a8 68 (a9 (aj (ab (a7 (a7 (a7 (a7 (am 7) (ak 0)) nPo) nPa) nPG)) (ab (a7 (a7 (a7 (a7 (ao (am 8)) nPk) nPg) nPW) nPB)))) (a9 (aj (ab (a7 (am 6) nPp)) (ab (a7 b7 nPZ))))))) (a8 71 (a8 70 (a9 (aj (ab (a7 (am 18) nPY)) (ab (a7 (ao (am 19)) nPT)))) (a9 (aj (ab (a7 (am 37) nPG)) (ab (a7 (ao (am 38)) nPB))))) (a8 72 (a9 (aj (ab (a7 (am 18) nPW)) (ab (a7 (ao (am 19)) nPa)))) (a8 73 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 dW nPa) nPQ) nPY) bH) nPN)) (ab (a7 (a7 (a7 (a7 (a7 nPk nPW) nPE) nPT) dj) nPP)))) bF))))))
private def n7:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 1 2
private theorem fQ (c:Int.Internal.Linear.Context) (h:present c dU):False:=
 sumFalse c dU
  (WD 27 (jI 1074062 0x3e001280386ae073a0e80548a0331dc2ca761) (WD 28 (WD 29 (jI 1340302 0xf7950000f185801c315c073506444540b069d4821) (WD 30 (WD 31 (jI 1340303 0x28387aec107a1141904bda2e7e83d094d241e24b22008f8) (WD 32 (WS 13 3 0x410107c822) (WD 33 (WD 34 (jI 263304 0x89800b443090) (n7 0x8c9094b147e500aee62c413703bd07f8a3e350c137050527f25c41c70028871e1c1d4310c241401016100e3b02e3233342b3d136043826a04e0e90e6a3408d4c4e1425c1b800831c705c76a6c6e62787a7c7e80828486888a8c8e902c00406b86023c0c4c0ea1e55354019f613022a792e1c000e03900d4ec18f8e8209a220200809100b1d08e44620780a79502c40cf61810e0a4c0e91e6a3350063a9130228b848c00831c786a740f12318276320e020228161006058c07cf4dc2171bc1780a7242047821840283234d2f4253490799c44011f0028e7201e9c60828f1058090c010121c15399c14a0b3c42bc4043c04701c4c84a2390283630714402080082a4806e74209100822029e224821006e9019ca00dd944b3a4492712001ca518149d8259b009c2204a04010162417390b0f5c05fa203d2a008700944072a81505e82178a2a0831800a39c78707187602a015d1ec1bc057818e26294092391e00a8478718c84a45417b0016938f100eecf015d06117e68a027c8a556af168410c2f0412ec961ca5881e0750002d271e201dc1c9d1d9e1e8872e007eb1e86c0578132ae128970a82ce32154c05400414e40333b61004271b2af712fa0578400cecea163b85723f079c00939c6866735006ac49a7e05784d4b404fc5342acca329160368012038c0c4fd1386bcb8a16c0011f0c2a6e031c406600146720141c8219e26528c0101618123b7b2f5cc7b9bd3300870c944342a3d28f52e1099c5152815dc00a39c78727189e430b004830040587050e3c4b00df0001f8acc0764200c27160e9c450fc39f80cf6221bc7c547c20f49800310e34263e7242a83644043811c0e32cc6445139050ac61ca2010400929c806874809180af0351736213785e104800a038c088f208063b14b4010a4a00008071a0d1f1b18a016a0048c0101620153b11538813d801e3e148ef1fc82e88f3b2148cf66afe80719480607a0fe5b409f662e0d43bc42d6517a8350deb04c3900e338f0bcea0f73d7d0203d04280c81bd129b9bd01e834c1832125884023c002d091e1d9d3139414971625c0ae100cfc8290700184a28183af300b1f85c12812803382246a27721618027c29c0f3c468429118ca030800a41c887e7e01d660a006058403cf41508af7108210067044283221725ecfa10a283cce22011f0024e7201c1f898c2e0b806706c78280623e98904439d80a0669b97e40380e44343aa1e71572c405e0802730751e6a2a36a019d493044b0e5c80831480687569bc3804f04d409c1d23cd46811a989c284b8370010638e0b8eb4b840a333f0ee6078002384000c29180e1d2024ba7013c15c8ec510549e6040280e3022388887180eea96480420130d00301c683c7614109c832029ec3301d0860080b0a081c7c357013c04a00e21ce83a0152280cc770b29d840418e382f39024108c40a01773308d84b8bd420493f67a84851a7ae732719f0010010638f0c0e5f)) (jI 1180560 0x7d82789dc0211f246805e6611f1270f3846842a1794a0308)))) (n7 0x15a4147039d37021c198009e0ec4781f1a2744018c06278284681bc0049ce403a3b063e3a08268880802024402c792543fc48c05faba588046a298cf3519a8031d489811030d7101063900d4ecc6e7ad9d8151001384188f0463a0270200cdc032840ac0020c9201a1d00b1e7ecc104f8a3402cd3bacc13e14e079e2342148bc65018400520e40393a880afc2f085353a8025100e037e2ac4a02a05e834408592da28888093a4807a7156077b0c07f58805260748f1a85466a00c7522604517091801063900e0e0d))) (jI 1209230 0x1a5014019aa09a0ec8f9a8e838d4e2684e249c772)))
  h (by decide +kernel)
theorem kUR
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i\/w+e<=r+g+i)
 (o1:(e-u)%4<=1) :
 0<=41*k+41*r-82*e-11*w-41*g+100*i+3*b-100*v+41*(1*D)+2*(g-g%8)+85*z+97*(if 0<g then e else 0):=by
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
  have f4:0<=1+(-e):=by clear * - eu;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=r:=by clear * - rn;omega
  have f8:0<=i+k:=by clear * - ki;omega
  have f9:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f10:0<=a:=by clear * - an;omega
  have f11:0<=z:=by clear * - zn;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f19:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear * - sh;omega
  have f20:(0<=(2)*i+r+(-2)*w\/0<=(-e)+g+i+r+(-w)):=by clear * - sp;omega
  have f21:0<=g:=by clear * - g0;omega
  have f22:0<=(-g):=by clear * - g0;omega
  have f23:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f24:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f25:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - o1;omega
  have f26:0<=(-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(82)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear * - bad g0;omega
  have nB:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have o0:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  have nH:(0<=(-1)+(-(u/2))\/0<=(u/2)):=by clear * -;omega
  have nJ:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have nF:(0<=(-1)+(-(g/8))\/0<=(g/8)):=by clear * -;omega
  have nR:(0<=(-((e-u)/4))\/0<=(-1)+((e-u)/4)):=by clear * -;omega
  have nC:(0<=((r-e)/2)+(u/2)+(-e)+i+r+(-v)+(-w)\/0<=(-1)+(-((r-e)/2))+(-(u/2))+e+(-i)+(-r)+v+w):=by clear * -;omega
  have nU:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have n_:(0<=1+(-((r-e)/2))+(-e)\/0<=(-2)+((r-e)/2)+e):=by clear * -;omega
  exact fH (a8 8 (a8 4 (a8 2 (a8 1 (a9 D) (a9 (g/4))) (a8 3 (a9 (g/8)) (a9 ((r-e)/2)))) (a8 6 (a8 5 (a9 ((e-u)/4)) (a9 (u/2))) (a8 7 (a9 a) (a9 b)))) (a8 12 (a8 10 (a8 9 (a9 e) (a9 g)) (a8 11 (a9 i) (a9 k))) (a8 14 (a8 13 (a9 r) (a9 u)) (a8 15 (a9 v) (a8 16 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨nB,o0⟩,⟨nH,nJ⟩⟩,⟨⟨nF,nR⟩,⟨nC,⟨nU,n_⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=v:=by clear * - vn;omega
  have f3:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f4:0<=i+k:=by clear * - ki;omega
  have f5:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f6:0<=z:=by clear * - zn;omega
  have f7:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f8:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f9:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f10:0<=1+D:=by clear * - lo;omega
  have f11:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f12:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f13:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f14:0<=(-4)+g:=by clear * - ge gd;omega
  have f15:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f16:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f17:0<=(-g)+r:=by clear * - far;omega
  have f18:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have f19:0<=(-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear * - bad ge;omega
  have f20:(0<=(-z)\/0<=(-1)+z):=by clear * -;omega
  have f21:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have f22:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f23:(0<=3+(-u)\/0<=(-4)+u):=by clear * -;omega
  have f24:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f25:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have f26:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have nB:(0<=1+(-(u/2))\/0<=(-2)+(u/2)):=by clear * -;omega
  exact fM (a8 7 (a8 3 (a8 1 (a9 D) (a8 2 (a9 (g/4)) (a9 (g/8)))) (a8 5 (a8 4 (a9 (u/2)) (a9 b)) (a8 6 (a9 e) (a9 g)))) (a8 10 (a8 8 (a9 i) (a8 9 (a9 k) (a9 r))) (a8 12 (a8 11 (a9 u) (a9 v)) (a8 13 (a9 w) (a9 z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,nB⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f3:0<=1+(-e):=by clear * - eu;omega
  have f4:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f5:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f6:0<=r:=by clear * - rn;omega
  have f7:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f8:0<=z:=by clear * - zn;omega
  have f9:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f10:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f11:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f12:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f13:0<=(-4)+g:=by clear * - ge gd;omega
  have f14:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f15:0<=u:=by clear * - near;omega
  have f16:0<=(-u):=by clear * - near;omega
  have f17:0<=D+(-g)+i+r:=by clear * - near;omega
  have f18:0<=(-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear * - bad ge;omega
  have f19:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have f20:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have f21:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have f22:(0<=1+(-D)\/0<=(-2)+D):=by clear * -;omega
  have f23:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have f24:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have f25:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have f26:(0<=(-1)+(-w)\/0<=w):=by clear * -;omega
  have nB:(0<=(-1)+(-((r-e)/2))+v\/0<=((r-e)/2)+(-v)):=by clear * -;omega
  exact fN (a8 7 (a8 3 (a8 1 (a9 D) (a8 2 (a9 (g/4)) (a9 (g/8)))) (a8 5 (a8 4 (a9 ((r-e)/2)) (a9 b)) (a8 6 (a9 e) (a9 g)))) (a8 10 (a8 8 (a9 i) (a8 9 (a9 k) (a9 r))) (a8 12 (a8 11 (a9 u) (a9 v)) (a8 13 (a9 w) (a9 z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,nB⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=1+(-e):=by clear * - eu;omega
  have f6:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f7:0<=a:=by clear * - an;omega
  have f8:0<=z:=by clear * - zn;omega
  have f9:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f10:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f11:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f12:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f13:0<=1+D:=by clear * - lo;omega
  have f14:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f15:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f16:0<=(g/4)+(-2)*(g/8):=by clear * - gd;omega
  have f17:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f18:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f19:0<=(-z):=by clear * - zz;omega
  have f20:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f22:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have f23:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have f24:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have f25:0<=1+(4)*((e-u)/4)+(-e)+u:=by clear * - o1;omega
  have f26:0<=(-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear * - bad ge;omega
  have nB:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have o0:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have nH:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have nJ:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have nF:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have nR:(0<=(-(g/8))\/0<=(-1)+(g/8)):=by clear * -;omega
  have nC:(0<=(-3)+(-((e-u)/4))\/0<=2+((e-u)/4)):=by clear * -;omega
  have nU:(0<=1+(2)*(g/4)+(-i)+(-r)+v\/0<=(-2)+(-2)*(g/4)+i+r+(-v)):=by clear * -;omega
  have n_:(0<=8+(-g)\/0<=(-9)+g):=by clear * -;omega
  have oi:(0<=2+(-(g/4))\/0<=(-3)+(g/4)):=by clear * -;omega
  have o3:(0<=17+(-u)\/0<=(-18)+u):=by clear * -;omega
  have os:(0<=6+(-k)\/0<=(-7)+k):=by clear * -;omega
  have og:(0<=(-13)+((e-u)/4)+(-e)+u\/0<=12+(-((e-u)/4))+e+(-u)):=by clear * -;omega
  have oN:(0<=(-5)+(-((e-u)/4))\/0<=4+((e-u)/4)):=by clear * -;omega
  have ol:(0<=7+(-(u/2))\/0<=(-8)+(u/2)):=by clear * -;omega
  have oo:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have oI:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have oL:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have ow:(0<=(-4)+b+g+(-i)+(-r)\/0<=3+(-b)+(-g)+i+r):=by clear * -;omega
  have o6:(0<=(2)*D+(-2)*g+(4)*i+k+(2)*r+(-3)*v+(4)*z\/0<=(-1)+(-2)*D+(2)*g+(-4)*i+(-k)+(-2)*r+(3)*v+(-4)*z):=by clear * -;omega
  have oz:(0<=12+(-g)\/0<=(-13)+g):=by clear * -;omega
  have oD:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have o7:(0<=12+(-(u/2))\/0<=(-13)+(u/2)):=by clear * -;omega
  have oj:(0<=D+b+i+(2)*z\/0<=(-1)+(-D)+(-b)+(-i)+(-2)*z):=by clear * -;omega
  have oB:(0<=(2)*(g/4)+(g/8)+(-i)+(-k)+v+z\/0<=(-1)+(-2)*(g/4)+(-(g/8))+i+k+(-v)+(-z)):=by clear * -;omega
  have oJ:(0<=(2)*D+(3)*(g/4)+(2)*(g/8)+(-3)*g+(4)*i+(2)*k+r+(-2)*v+(4)*z\/0<=(-1)+(-2)*D+(-3)*(g/4)+(-2)*(g/8)+(3)*g+(-4)*i+(-2)*k+(-r)+(2)*v+(-4)*z):=by clear * -;omega
  have o2:(0<=10+(-(u/2))\/0<=(-11)+(u/2)):=by clear * -;omega
  have oE:(0<=11+(-r)+(2)*v\/0<=(-12)+r+(-2)*v):=by clear * -;omega
  have ox:(0<=7+(-3)*(g/4)+g+(-r)+v\/0<=(-8)+(3)*(g/4)+(-g)+r+(-v)):=by clear * -;omega
  have oq:(0<=5+(-D)+(3)*((e-u)/4)+(u/2)+(-e)\/0<=(-6)+D+(-3)*((e-u)/4)+(-(u/2))+e):=by clear * -;omega
  have oc:(0<=23+(-w)\/0<=(-24)+w):=by clear * -;omega
  have ot:(0<=(-7)+(-D)+((e-u)/4)+(u/2)+(-e)\/0<=6+D+(-((e-u)/4))+(-(u/2))+e):=by clear * -;omega
  have oM:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have oK:(0<=D+(g/4)+b+(2)*e+(-5)*g+(-2)*i+(-r)+(-v)+(4)*w+(4)*z\/0<=(-1)+(-D)+(-(g/4))+(-b)+(-2)*e+(5)*g+(2)*i+r+v+(-4)*w+(-4)*z):=by clear * -;omega
  have oC:(0<=4+(-(g/4))+z\/0<=(-5)+(g/4)+(-z)):=by clear * -;omega
  have o5:(0<=26+(-w)\/0<=(-27)+w):=by clear * -;omega
  have o9:(0<=20+g+(-r)+v+(-w)\/0<=(-21)+(-g)+r+(-v)+w):=by clear * -;omega
  have oH:(0<=5+(-(g/4))\/0<=(-6)+(g/4)):=by clear * -;omega
  have o8:(0<=2+(-(g/8))\/0<=(-3)+(g/8)):=by clear * -;omega
  have oy:(0<=15+(-(u/2))\/0<=(-16)+(u/2)):=by clear * -;omega
  have oA:(0<=7+(-D)+(-((e-u)/4))+(u/2)+(-u)\/0<=(-8)+D+((e-u)/4)+(-(u/2))+u):=by clear * -;omega
  have ob:(0<=6+(-(g/4))\/0<=(-7)+(g/4)):=by clear * -;omega
  have on:(0<=18+(-k)\/0<=(-19)+k):=by clear * -;omega
  have ou:(0<=37+(-u)\/0<=(-38)+u):=by clear * -;omega
  have oG:(0<=18+(-(u/2))\/0<=(-19)+(u/2)):=by clear * -;omega
  have ov:(0<=(-1)+(-D)+(u/2)+(-i)+(-k)+(2)*v+(-z)\/0<=D+(-(u/2))+i+k+(-2)*v+z):=by clear * -;omega
  have o4:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  exact fQ (a8 8 (a8 4 (a8 2 (a8 1 (a9 D) (a9 (g/4))) (a8 3 (a9 (g/8)) (a9 ((e-u)/4)))) (a8 6 (a8 5 (a9 (u/2)) (a9 a)) (a8 7 (a9 b) (a9 e)))) (a8 12 (a8 10 (a8 9 (a9 g) (a9 i)) (a8 11 (a9 k) (a9 r))) (a8 14 (a8 13 (a9 u) (a9 v)) (a8 15 (a9 w) (a9 z))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨nB,o0⟩,⟨nH,⟨nJ,nF⟩⟩⟩,⟨⟨nR,nC⟩,⟨nU,⟨n_,oi⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨o3,os⟩,⟨og,oN⟩⟩,⟨⟨ol,oo⟩,⟨oI,⟨oL,ow⟩⟩⟩⟩,⟨⟨⟨o6,oz⟩,⟨oD,o7⟩⟩,⟨⟨oj,oB⟩,⟨oJ,⟨o2,oE⟩⟩⟩⟩⟩,⟨⟨⟨⟨ox,oq⟩,⟨oc,ot⟩⟩,⟨⟨oM,oK⟩,⟨oC,⟨o5,o9⟩⟩⟩⟩,⟨⟨⟨oH,o8⟩,⟨oy,⟨oA,ob⟩⟩⟩,⟨⟨on,ou⟩,⟨oG,⟨ov,o4⟩⟩⟩⟩⟩⟩⟩
private def bO:=a8 29 (a8 14 (a8 7 (a8 3 (a8 1 nPz (a8 2 aY (a9 (ab (a7 nPK nPP))))) (a8 5 (a8 4 (a9 (ab aH)) (a9 (ab (a7 (a7 nPF nPN) nPt)))) (a8 6 cj (a9 (ab iu))))) (a8 10 (a8 8 (a9 (ab (a7 (a7 aS nPG) nPj))) (a8 9 (a9 (ab (a7 (a7 aT nPB) nPl))) eo)) (a8 12 (a8 11 (a9 (ab (a7 nPP nPR))) (a9 (ab (a7 (a7 (a7 (a7 nPK (ai (3) 15)) (ai (2) 16)) (ai (-4) 20)) nPw)))) (a8 13 nP6 (a9 (ab (a7 e5 nPO))))))) (a8 21 (a8 17 (a8 15 (a9 (ab (a7 (ai (-4) 9) (al 22)))) (a8 16 (a9 (ab (a7 cF (ak 22)))) (a9 (ab (a7 (a7 (a7 (a7 nPJ nPj) aI) nPw) (ak 22)))))) (a8 19 (a8 18 (a9 (ab (a7 (a7 (a7 (a7 nPR nPl) nP0) nP5) (al 22)))) (a9 (ab (a7 (a7 nPZ nP3) aI)))) (a8 20 (a9 (ab (a7 (a7 nPF bI) nP0))) (a9 (ab (a7 cm nPY)))))) (a8 25 (a8 23 (a8 22 (a9 (ab (a7 eJ aI))) (a9 (ab (a7 (a7 nPX eB) nP0)))) (a8 24 j9 nPy)) (a8 27 (a8 26 (a9 cy) (a9 (ab (a7 (a7 nPP nPj) nPw)))) (a8 28 (a9 (aj (ab nPt) (ab iV))) (a9 (ab (a7 (a7 (a7 nPX (ai (4) 6)) nPG) aI)))))))) (a8 44 (a8 36 (a8 32 (a8 30 (a9 (ab (a7 nPU nPn))) (a8 31 (a9 (ab (a7 (a7 (a7 (ai (-4) 6) nPB) nPn) nP0))) kv)) (a8 34 (a8 33 (a9 (aj (ab (a7 (a7 nPA eJ) aI)) (ab nPL))) (a9 (aj (ab (a7 (a7 nPU eB) nP0)) (ab (a7 nPF nPL))))) (a8 35 (a9 (ab (a7 nPg nPP))) (a9 (aj i5 (aj gB (aj (ab nPl) (aj (ab iV) (aj (ab (a7 nPA nPC)) (aj (ab (a7 nPA nPO)) (aj (ab (a7 nPA nPw)) (aj (ab (a7 nPA nP5)) (aj (ab (a7 nPA nPN)) (aj (ab (a7 nPA nPP)) (ab ei))))))))))))))) (a8 40 (a8 38 (a8 37 (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ja (ai (-64) 4)) (ai (14) 11)) (ai (7) 12)) (ai (9) 13)) (ai (-3) 14)) (ai (-66) 15)) (ai (-19) 16)) (ai (-21) 17)) (ai (-6) 18)) (ai (52) 20)) (ai (17) 21)))) nPf) (a8 39 (a9 gK) (a9 (aj (ab nPr) (ab (a7 nPA nPn)))))) (a8 42 (a8 41 eA (a9 (aj (ab (a7 nPF nPJ)) (ab (a7 nPS nPR))))) (a8 43 (a9 (aj (ab nPt) (ab (a7 nPA aH)))) (a9 (aj (ab (a7 nPF nPw)) (ab (a7 nPS nP5)))))))) (a8 51 (a8 47 (a8 45 aR (a8 46 el (a9 (aj (ab (a7 nPS nPr)) (ab (a7 nPF nPn)))))) (a8 49 (a8 48 (a9 (aj (ab nPw) (ab (a7 nPA nP5)))) (a9 ky)) (a8 50 (a9 kx) (a9 (aj (ab (a7 nPe nPE)) (ab (a7 hP nPQ))))))) (a8 55 (a8 53 (a8 52 (a9 (aj (ab (a7 nPU nPl)) (ab (a7 nPd nPj)))) (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 nPV nPE) nPD) cP) nPl) nP5)) (ab (a7 (a7 (a7 (a7 (a7 (a7 nPA nPb) nPQ) nPK) a_) nPj) nPw))))) (a8 54 (a9 (aj (ab (a7 nPA nPw)) (ab nP5))) (a9 (aj (ab (a7 (a7 (a7 (a7 nPb nPQ) nPN) nPJ) nPw)) (ab (a7 (a7 (a7 (a7 (a7 nPA nPV) nPE) nPP) nPR) nP5)))))) (a8 57 (a8 56 (a9 iU) aW) (a8 58 (a9 (aj (ab (a7 (a7 nPS nPi) nPV)) (ab (a7 (a7 nPF nPe) nPb)))) (a9 (aj (ab (a7 (a7 nPA (ai (2) 7)) nPH)) (ab (a7 cZ nPI)))))))))
private def jg:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem eQ (c:Int.Internal.Linear.Context) (h:present c bO):False:=
 sumFalse c bO
  (WD 37 (WS 13 3 0x4129050818) (WD 38 (jI 394372 0xfa01c8d) (WD 32 (WD 39 (WD 33 (WD 40 (jI 132484 0xf80046) (WD 35 (jI 799633 0x367f8e001c80486920234006361382a71b3) (WD 44 (jg 0x2346b455883373fe3c0444946cb808e880b129c1d237801c8722173db52a9a3262adb808e4e7f1c0081c086991a00061c7530b749c2500186726183c9716a8f1fc38008110a81284f30a00004a494057673a39a00390e4c377dd600affc700205021a25c91a0002147d93aa12400619c985ef9c05ffe380104820013e48d00060c22f0b96245e800c33930c1ff2f1281330c44688000c29140c3f384abf8e004121a2c1082340000bf8cd9860030ce402b7b17f1c00824345086046800c666302a400619c804efd04380bf71bf8b8084430040c466e74a2010406084f4b04264240020a7281d3e36497017dfc38008110a81286708e21400009492d33b2d1e000e43930d5f1a3468d1a36cc5b86317809fc7f8e0001a0a59c15046800346b3022cd9a20030ce503479601893d360043821469dd80411c603af2c6bc315fc1c0000090480a24e160828000301813a1436000c44940d9fab0541c0424010000101620157a07220041808d86000202c482ef84685a01af08d000035f0589de4a7013e7f13808220042703a418d8a2008300c05fa102d1145400931ca07efdc631798007eccff0e0020440a59c50428000a8ab6268cf001887281abc5324b87c2040101618127b84120041808d86000202c482ef84683001af08d064035cff1e0206a04946c4dc7011d1016259a702c200390e402c7da2ac419b9ff1e02224a365c0474405894e0e91bc00e43910b9f91b41b42300d797017dfc38008110a81286708e21400009492d33b2d1e000e43930d5fa1b41b42300d721c50f2b31ff87c03070030c00b040060e7c48ea300ce9722caac05f00105494101fab631dd322c21b4414dc39a38041245838ff0d27980684c044d2180006148c06de81c88010602361800080b120bbeb52a999a80cffe3c0444946cb808e880b12cd1373033200390e402e7e89704774f04537f0e0010125041a31150000251258c1ad27b100e34930e1e7c00f135cc3111a400c29120bbcd8619c255fc7002090d25208d00002fe5ae0030ce402b7a138bf8e004121a4a411a00319996000619c804af6d8b212e2d3411e3f870010221502509e6140000949280aecefa400721c986ef13d2bfc700209040027c91a000c1845e172ce0800c33930b9e6a40727f8f0111251b15324744058971bbc9001c8720163ed3286c48dbfce004a048d39c361100b80002bc00f806194885efa436928e3fc7002090d1ce1082340000aec12df0018672216bee289b7c7f8e00128048f384208d00002bb04b7c00619c885afbd8052c6c10c7f1c0012804868b3911a00005fcb020038ce402e7e2c98018318044011e0080b100abcc4000a10d047180101224157e1646eff1c00250090d1ce14823400011f5c00619c8056f111b66cff1c00250090d1ce0d82340000af9b2800c33910b9e5f) (jI 934801 0x132cdcff8f0111251b2e023a202c4a70748dcd5a)))) (jg 0xb0266ff8f0111053b2e023a202c4a4d5689b9ab401c872016be870d0bd9701bff8e004020454c8d00010a3e65cc04ea84900186728193f95f106d7c06fff1e02220a566b208e8808d8d918b412c062ca5d400721ca876ff8148050040584039f68ab1066e7fc78088829d97011d101625383a46f00390e442e7b6f120460020584035fba5ee1fe1c0020087439c108115000a60433630c0030d2442e7e499080110044850040588051fb23468d1a3468d1a346e8e6bc04f667f8e0000a2a8451200078f242ccb3e506000c33950d1f08d0b4035e11a00006b8a64970f84080202c3024f420e39b05045046004048a059f08d060035e11a0c806b9d021ff8e00148008e991a00321988f9406c00619c8056f40e34b8461408e0060488055f08d0dc035c9c28000160c0b78aed1e027a6cdfc5c042204028625373a510084c2636b88093614cac400829ca880ff800460020584035e29)) (jg 0x1b161fe3c044494cd47011d1016259a26e6066400721c8058fa1b06601bc9988215fc570142289019cf0464622184280508c118550e624413160051ce5045790e03794c442fe2e02110c0107373a51008203046b83a9a214cb8400829ca07aff800460020584035e07)) (jg 0x2c099bfe3c044454acb808e880b129355a26e6ad00721c805afa1c1ac05f85ff1e02222a565c04744058959a9c03775600390e44317da2ac419b9ff1e02222a565c0474405894e0e91bc00e43910b9edbc4811800816100d7ee97b87f8700080a150e704204540029810cd8c3000c34910b9f904013210022008500200101628197ece8e6bc04f667f8e0040a1a8451200078f242ccb3e505000c33950d1fd3991dafc04f679ff8f80c462b1b967c4008ec843170b8dfa8cf0de57e00414e54407a0e882a4130147f800460020584035e13))))
  h (by decide +kernel)
private def bP:=a8 25 (a8 12 (a8 6 (a8 3 (a8 1 bj (a8 2 nP6 lU)) (a8 4 (a9 (ab aI)) (a8 5 lV (a9 (ab ee))))) (a8 9 (a8 7 (a9 (ab lW)) (a8 8 (a9 (ab lX)) (a9 (ab lY)))) (a8 10 nP9 (a8 11 (a9 (ab nP5)) (a9 lZ))))) (a8 18 (a8 15 (a8 13 l_ (a8 14 (a9 (ab m8)) (a9 (ab m9)))) (a8 16 ma (a8 17 (a9 (ab (a7 nP3 nPn))) mb))) (a8 21 (a8 19 mf (a8 20 mi mj)) (a8 23 (a8 22 j9 (a9 (aj (ab jc) (aj (ab (a7 (a7 (a7 (a7 nPK nP4) (ai (2) 14)) nPR) (ai (-2) 20))) (ab (a7 (a7 (a7 (a7 (a7 nPq dk) (ai (8) 12)) (ai (10) 14)) (ai (8) 16)) (ai (-10) 20))))))) (a8 24 (a9 (ab iM)) cx))))) (a8 38 (a8 31 (a8 28 (a8 26 (a9 (ab nPw)) (a8 27 mq (a9 (ab (a7 nPG nPR))))) (a8 29 (a9 (aj (ab jc) (ab (a7 ms aH)))) (a8 30 (a9 (aj (ab jc) (ab (a7 my nPt)))) (a9 (ab mB))))) (a8 34 (a8 32 mC (a8 33 mD hO)) (a8 36 (a8 35 mI mN) (a8 37 mO (a9 mP))))) (a8 44 (a8 41 (a8 39 (a9 (ab mR)) (a8 40 nPf (a9 hJ))) (a8 42 (a9 mU) (a8 43 (a9 j8) (a9 hW)))) (a8 47 (a8 45 aX (a8 46 e9 (a9 (aj (ab gz) (ab (a7 nPS nPb)))))) (a8 49 (a8 48 dY bJ) (a8 50 (a9 (aj (ab (a7 (a7 (a7 (a7 nPm (ak 0)) eH) nPG) nPR)) (ab (a7 (a7 (a7 (a7 nPX nPk) (ai (2) 6)) nPB) nPJ)))) aG)))))
private def ni:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem eR (c:Int.Internal.Linear.Context) (h:present c bP):False:=
 sumFalse c bP
  (WD 39 (WS 13 3 0x4139048812) (ni 0x2852c88047bc5638010482a4062fafe8180c60ae55647500146728183e6027a6380104869aa18fe08fee8818505730c8ea0028ce50307ba952a54a952aa2c59633fd2604cdd8f719e2ddc0730c13fd4f02624cd7917b687cd91d760051ce483d7c631e6516981c00000631084518c560cc1237d11000121e57433473001063950f5f5af2497f0bdc24091eecba3d8ce2918a4cc09fd4ea7f809e8b9c2c00931c8874f2caa1d5ec01e10042c8a389d24cdb0e85e43c27f135785e3e00278a7180127294105e8611986400343458a107c110fd3f4c78002355942b39e2018672a1abec55e9819d88bcf8ae411b03fd781899d112d9a488cd5400821c9066f36f24f966c86019962b89e48789ca403fd1e31806138a36d11335ca26180126395109e966870000d0d30040952383f84600129ea858c8d983001c672819beb0fc3ec63c28800190a818c18c019e0fd181fc80e038e191e899c00821cb076fb98db01220080b08073e2448913044c43e960b0f84400a22de2bf079fde20c50b642caf0014472a17bc5580100c350c0081224137e54e40880202c201cf336a06148030040586049e39e18c02dc6008070c093d981832c0c010161410788663a000988434088630c7022dfa60040113cd5cae7880619ca868f84482e01aee2a56591a11a12806bacb1ff4c3c0c17cd897b770e641febc0c4d92e919c3001c872217bef1055b8556100488203212d0ea52090ad208fd46a9e809e7d986400931c8876f287647555803c40b60405129a2d53724742ab2508fe468aa8555442027fa6700147294119e241ccc1e4182c9b12f4b2534192a8ff5e460627ecf69896f001c87281c3ff0e4204204946c046088c3f9650fe9c740408ec9bf92337a00390e54387dac49a9104284b38debf069fd6008cc90c200a23920a1e2cc8a002388360969e6200c27180dbdee1321010e042385d0106f39f8c867e93042910782e052f2b11418200418e543f792e52030123412a8e005212803cfe6010095e00ba27a8dab6007194b070fa960c7a20c024a363c2e35fd380889c112a10373036e00390e483078c79259699007c004212891cd80ce247f218c40012139d34b6899400829ca87af1ec63c51003f0090d031823948833812b1fa603f2004a7aa30d932801033960f9eb1609869304c9d8f719e2ddc07233e0304ff53c09893227ecbdb43e6c900a39c907cf30a6832b1179f15c8222a8607faf031321fb25b34911a01043920d1f900ae0121a0018a9204b880fd3002000f322cf984018672a183e12a00006bd4b0b1667fa4c4993b1ee33c5bb80e61827fa9e04c499af22f6d0f9b23a4c00a39c907afabd3132b1179f15c823607faf03133a225b349119a6801043920cde63d224a88b9e2ab303fae044988a25440dc889a9001c6724183e3091c89652f200b0003e2212888e867123f90c62000909434976d119400929ca87ef58b3afbdde49838704c1179763dc67b0609fea78131264c5d97b2dddd918e60051ce4c427e3ddcc982fc181bcd88bcfb303fd78189928d92cae588cb8c00821c9870f11eeac9051040dcd1173db03fae044921b252aac44b8800e33930d1e418c30c220080b0a083cab0c000160c0b7a5c50e004121a04a11c802904acfd81004a7aa13d23656c00719ca86cf2c0cf045002058503de5f))
  h (by decide +kernel)
private def bQ:=a8 15 (a8 7 (a8 3 (a8 1 cj (a8 2 bu (a9 (ab (a7 nPH nPB))))) (a8 5 (a8 4 (a9 (ab nPn)) (a9 (ab (a7 iu nPr)))) (a8 6 (a9 eD) (a9 (ab (a7 (a7 eH nPQ) nPP)))))) (a8 11 (a8 9 (a8 8 (a9 (ab (a7 (a7 (ai (2) 6) nPE) nPN))) nPz) (a8 10 (a9 (ab (a7 (a7 (a7 (a7 nPH (ai (3) 12)) bH) (ai (-4) 18)) nP0))) nPv)) (a8 13 (a8 12 (a9 (ab aH)) li) (a8 14 (a9 (ab (a7 (a7 (a7 (a7 nPO nPP) nPj) nP0) nPt))) iR)))) (a8 23 (a8 19 (a8 17 (a8 16 (a9 (ab (a7 gm aT))) (a9 (ab j3))) (a8 18 cx (a9 (ab (a7 nPE nPr))))) (a8 21 (a8 20 cT (a9 (aj (ab (a7 (a7 (a7 (a7 nPV bx) nPL) nPP) aI)) (ab (a7 (a7 (a7 bx nPB) (ai (2) 14)) nPP))))) (a8 22 (a9 (ab (a7 (a7 (a7 nPZ nPY) nPB) nPP))) (a9 (ab (a7 (a7 (ai (-4) 4) nPE) nPR)))))) (a8 27 (a8 25 (a8 24 (a9 (ab (a7 (a7 (a7 nPX (ai (4) 4)) nPQ) nPM))) (a9 (ab (a7 (a7 nPU nPD) nPM)))) (a8 26 (a9 (aj (ab (a7 nPX nPM)) (ab (a7 nPd nPD)))) (a9 (ab (a7 nPg nPB))))) (a8 29 (a8 28 (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ja (ai (-64) 5)) (ai (14) 8)) nPE) (ai (9) 10)) (ai (-3) 11)) (ai (-66) 12)) (ai (-19) 13)) (ai (-21) 15)) (ai (-6) 16)) (ai (52) 18)) (ai (17) 19)))) nPf) (a8 30 (a9 (aj (ab hP) (ab nPe))) bF))))
private theorem eT (c:Int.Internal.Linear.Context) (h:present c bQ):False:=
 sumFalse c bQ
  (WD 20 (jI 664212 0x181616011157f133f30aaa8c8e803c27a094) (WD 28 (jI 132227 0x746a) (WD 29 (jI 132484 0xd00045) (WD 30 (jI 934548 0x14eb8000481a8a0070404e1f8561fa850d802fe04d0) (WD 25 (jI 668309 0xbc6ce0001911a00e21fce3f61857b1649ac) (jI 668307 0x17959c00025403035fb0710ae32a803c9cc))))))
  h (by decide +kernel)
private def bV:=a8 35 (a8 17 (a8 8 (a8 4 (a8 2 (a8 1 bj nP6) (a8 3 lU (a9 (ab aI)))) (a8 6 (a8 5 lV aY) (a8 7 (a9 (ab ee)) (a9 (ab lW))))) (a8 12 (a8 10 (a8 9 (a9 (ab lX)) (a9 (ab lY))) (a8 11 nP9 (a9 (ab nP5)))) (a8 14 (a8 13 (a9 lZ) l_) (a8 15 (a9 (ab m8)) (a8 16 (a9 (ab m9)) ma))))) (a8 26 (a8 21 (a8 19 (a8 18 mb (a9 (ab (a7 (ai (-2) 0) nPE)))) (a8 20 mf mi)) (a8 23 (a8 22 mj j9) (a8 24 (a9 (ab iM)) (a8 25 cx (a9 (ab nPw)))))) (a8 30 (a8 28 (a8 27 mq (a9 (ab (a7 ms aH)))) (a8 29 (a9 (ab (a7 my nPt))) (a9 (ab (a7 (a7 (a7 nPL (ai (2) 16)) (ai (-4) 19)) nPt))))) (a8 32 (a8 31 (a9 (ab (a7 (a7 (a7 (a7 (a7 nPU cO) (ai (4) 12)) (ai (5) 14)) cN) (ai (-5) 20)))) mN) (a8 33 (a9 (ab mB)) (a8 34 mC mD)))))) (a8 52 (a8 43 (a8 39 (a8 37 (a8 36 hO (a9 (aj (ab (a7 (a7 nPA eJ) nPn)) (ab (a7 nPF nPC))))) (a8 38 mI mO)) (a8 41 (a8 40 (a9 (aj (ab nPG) (aj (ab (a7 nPU nPJ)) (aj (ab nPK) (aj (ab (a7 nPS nPD)) (aj (ab (a7 nPA nPE)) (aj (ab (a7 nPA nPQ)) (aj (ab iT) (aj i7 (ab (a7 nPd nPg))))))))))) (a9 mP)) (a8 42 (a9 (ab mR)) (a9 (aj (ab (a7 nPU nPJ)) (ab (a7 nPd nPR))))))) (a8 47 (a8 45 (a8 44 (a9 hJ) aX) (a8 46 bF (a9 lS))) (a8 49 (a8 48 aG (a9 (aj (ab (a7 nPU nPN)) (ab (a7 nPd nPP))))) (a8 50 nPf (a8 51 (a9 (aj (ab (a7 (am 6) nPt)) (ab (a7 b7 aH)))) e9))))) (a8 61 (a8 56 (a8 54 (a8 53 (a9 hW) bJ) (a8 55 (a9 mU) (a9 (aj (ab (a7 (a7 (a7 (a7 nPS (ak 0)) (ai (2) 7)) nPG) nPR)) (ab (a7 (a7 (a7 iY cZ) nPB) nPJ)))))) (a8 58 (a8 57 (a9 (aj (ab (a7 hP nPV)) (ab (a7 nPe nPb)))) (a9 lT)) (a8 59 (a9 (aj (ab (a7 nPX nPV)) (ab (a7 nPm nPb)))) (a8 60 (a9 (aj (ab (a7 (am 15) nPt)) (ab (a7 (ao (am 16)) aH)))) (a9 (aj (ab (a7 (am 16) nPt)) (ab (a7 (ao (am 17)) aH)))))))) (a8 65 (a8 63 (a8 62 (a9 (aj (ab (a7 (am 12) nPG)) (ab (a7 eC nPB)))) bm) (a8 64 (a9 (aj (ab (a7 nPq nPN)) (ab (a7 nPs nPP)))) (a9 j8))) (a8 67 (a8 66 dY (a9 (aj (ab (a7 (am 6) nPr)) (ab (a7 b7 nPn))))) (a8 68 (a9 (aj (ab nP0) (ab (a7 nPA aI)))) (a8 69 bt (a9 iO)))))))
private def fW:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i (WS 12 2)) (WS 12 2) 7 1 2
private theorem eU (c:Int.Internal.Linear.Context) (h:present c bV):False:=
 sumFalse c bV
  (WD 39 (WS 12 2 0x84e82e) (WD 39 (jI 398471 0x16410ec14093) (WD 39 (WD 42 (jI 398471 0x17010ec14093) (WD 43 (jI 132484 0x802788) (WD 40 (jI 1411 0x36c3) (fW 0xa0a0a0b0b4e4e8e090c578bfbc01f88e808a8da25269fcd90809491825b7c40d9001887281abd06241320500ab91edfc07639dc0e5062e2f004d6a86515ff9f2381c227f51842805f5e586da008314b08af78627a7c2fe1f7428110b12e694724f4408899604ab7c088d9000c24920c9fc0133201a00c0d08083e3a1c5e3bc701d91b04a088c38a391c597b87197f592040e28bc0565380410a58407a0c482640a01578565f65f01d8d0d2cdc12f13a8411e12f1ff3c8c0c12efd4401b59c1bd3e40125296111ec4ed6a147c7ce308c0312c3728487f81466300c25187c25180404ea9ae360580024a92a21bf80d1ee79c10ba0044284b2d206c7f901002320c690246203f8004992483a7a0c482640a01574fbff31088044a1b192899dc2201148ac04aabe10159000e44920d1e82d2161058055d724f051cc0524463248b1053a442fef1014052bcf866858200418e48367a8312f3028330acd54725c38b25014900883458d6277dabf558940511d562949c5823500a31c9882f6410044f86fe80b093329792300c348a079ed025266c718c80037708b98e76fd6200486b186ce700184726183da92921b05f382361d9000d0d007fcff8000d044d154bb10f60028ce50317b725252525713e8a9c71c73200123acddbf800121745cce33c00619c985efc011952802470c3004048a059eb29281896004090e083e12a06a20a00afc2540b040d015f7019c84c810e021000fc63004038b06de60444c181001418b060080b140cbd29292929b8f13f5cb1e39c880929db37b7f8202486c94b9b371030600390e4c357911e384286780102c3824fc011952802470c3004048a059f095090031e12884881a80afc2540b040d015f84a82e018f9e3f71c2f200145c22e639dbf064e200264212659786ce70018472c1bbd919963a2f5e0e12324221387a4c198976d3f5312010911a48a52c91680494e4c3c7880227c37f405849994bc918061a4503cfe2023c18c1d8905917aa60dcbf8830fe83cc2c4b844bf800e13920d5e5c12e0a6db222112062aa033810c817f44021b9281024dae6e6c2020a72a1e3c9c5c744110042385d5bcd6a27f3d0107809c780bc12f6b11418200418e503c7a0c482640a01575e6012b8b84b900c0e002215410933b1fa3100022ad25cd132801043930d9ec47c258077566520b22f40a224ff6111f40492aaea488825001c272a1b3d06241320500abb8e8822008470bab794fc6413f498fa020f05c021c25ed622830400831ca078f585a5f70b2212164bb4a43c9e8798489a2e12dbe08a00c13920b9e82d2161058055c75e377248472492747b21867170dcfea712409262d97a5bb6558b080498e4c3e7c2840000c785084e018e5f)))) (WD 39 (WS 12 2 0x84e80c) (WD 42 (jI 398471 0x17010ec14093) (WD 49 (WS 13 3 0x418904c814) (WD 39 (WD 43 (fW 0x666c2fade4fe6a11812160be88f9ff1044b82e4b9628d9c6200c23950d1ec8b05e119c4014751a2383010601469140ebe17c0ec08190c2214020c02016241b7cbd66c24723c39408c00928d812e0092d1fd38880812cfa11db3c8dd00821cb07ef878ce200a0eb911c600a3488061e09) (fW 0xb0b4f0f8ef814e48b4c124e8f64b032283119e3d4e24812589af7583650020c7241d3d414141414141d1c2a7c88cb11f01dc50151108cdc0401713cdb3cc60b88a0290d9be19a18c00598e504278b3d8125d25c076000004c44a24500606447249a786400024469015b488009294b084f4794338e0438024217358706271001310424c495a091c87900e23940ddfdf64834c924e8f64b032283119e3d4e24812589af7583650020c7241bbca5f220204b8804791251b200075013f56bd3888090b5b025a33e2080590e483e790025cc29415832b12f4208a553fd7898191fb4bb4e08d00721c906af850800018faf916409710f11251b28060758bd388809116c25d036002487241a3cdb0c000160c0b7b93a2447297dbfcc848e04344173c11bbf0901192c84a4461113880081a4906ef2499712e02fbfb048c024a210b63246c92dc40009512d0c6ca5800e23950ede71c32e02fcfec4121c08470bab7af029888020f03907024ba10ab1140c10024c72a21bc63c05f9fec911a6092747b2581911062369c49024b1317bac12ca00518e483d7a0b485841601576cbf3d75911201250b620c1f1ff04046c2c6c5896ae00873800c43960d9ea0d4b87c41f4171048055c93c1485244631cc122c41f2442fef1014052bcf866858200418e48367b2342f0ebcfc636e7145102101081c21d2190c1460669f28288100084609aa2422900c49c988cf6611ceebc6ee492249d1ec8619c5c373fa9c4902498b65e96ed9562c201263930f9f1001472e42008070c08bd29292929b9414141294140f13f5cb1e39c880929db37b7f8202486c94b9b371030600390e4c3578c418a606b80102c3822fe04b878047a1c29e4002390008ca12311c996245f4000024258d29d8c61a2328012539711df939691dc16f1a6410025286b3382547f0000252575a60d965001c672a1cbcf13f5cb1e39c883f91251b66f6ff040490d9297366e2080390e4c357c2840000c7472192308287004048804dee18f32f661a8f0e722424a169c0e25704b47f2630e220204b243a738372ad0020872e21bcf92e12e6bae21c841421609408a3f2ce0951fa2d20004a516a1c1b2ca00388e5c3f7a5c25c62a386320201084a120415855448be561000024305c23459400729cb87cf4850505050507097997b36d4788b9101352b3807143825a3f925871101025921d45c1b95e8010439710dee410296060080b0a083d0f31210c91a45de166f18feb890247da525089e20030ce4c307a5c04f23897a01f20224512003c4746724be864000244a100b92e8a7348ca009294b088f1c1e8e14e441fc88a95b1bb7f8202446c94a99b28200e43920c5f0a1000031c8f11e4821923485de0eafeb8902486c94a3c112e20038ce48317c2442500c784a81a882802bf09502c1034057e12a0b8063983a050844180202c3024f36c3000058302de57)) (WD 39 (WS 12 2 0x84e814) (WD 39 (WS 12 2 0x84e800) (WD 39 (fW 0x353608f87997f2d4146ce0a51023e125fc8c8a051f817cfc040914533315100829cb080f5a3cefb11aa04946c803c5527c101292504b6388200c43920b9eac75f2ddc9228e4124e8f6430ce270de2f5389204918b62f49bb62ac584028c726203d9213f1ec077e1918486020c028d2281c7a5da38e7c51c398039a0121a04b89523c00009488c236ce46d00719ca872f477da8015a0121ab4ca87e08b000488e2445036813300c33950c9e0b) (WD 36 (fW 0xd4b4e4e0e8479bfefc01f8e23920c2e179a2120ce2897fe0e038223f94e085499d83350020c72c223e3e20f08febc01f8a229a21198e010e68bfc140518c5108c330255326409da00498e58457ba3c3d3e5fcf388446a1b1003c2a49e820114894095638406c80062249064fe0099900d0060684041eb210b2ecb80ec2001f10b09511319470963fb20012a1e02b1b6001c452c1dbd6a65f07f87b7c01f8c46447858dc0644698892e8ff8301812f22c4b81bca2200494e58467bb5a851f1f38c231ac3728487f81466300c25187c25180404e90c46b8d81a00092a4a886f8e3af7f388446a1b1b046e87f41008c96237012908e0275001044920ddf3dfc7fe62111a86c400f0aa44022912809551c202b2001c892419bd58f92e01f91e92f4040a4044a7e823a2549250f0c8000488a100b897007d83486700514a58467a525252537425e5270cf3de788bf88408418e09d0e002318a285e1393a0400405e08e4adf2450cf000b3a4a896f684202bb8f823e8f25e4040c85454651c3c000121042485da68b3800e43950ede94e3e1cd1e5cc808091ab1bb878000442c849cb57241c001c872619bdc51c1de8f30e40818286b208850f00008242caca1b893c4038ce54367dec04f83d246842115e0389d252c18791ba2f288f722100417891100bc8004e2930a00a394b096f84a848018f0950351090057fb8e703401812100e7c2541700c76c685e58a2f599020d0543249a07ec80003438d23253b3666800c33960d5e949494950c5daf01df181c98a10e2020102b140e3d812a01ba20c7840e8480474e1dc27a7748fe4208411c474d9918f649413fa104c02713048fc9b57148051ce5c4f7ac0ce840278be380bd63d0dc0080912adac1e80a0104a231e899c00821ca878f223c70850cf0020587049e3392b95e9c11cb898004050aae3a170014204450a619b1ce001869281c3c40e033bb833384f2273d4f31211800820839821c03a66695c4fcf0100102b87f1111514805a0e584f7de2bbe0ed726600822a105008f0a3c00020916ad628e7880619ca86af84a848018f0950351090057fb8e703401812100e7c2541700c77e17a03793dd3ca8cc1861d23b4c103bcf20423cc28925b459ae801033920e9ecd00c12019dc1a166b2790b606082090dc3d268cc88519d4c880412332c681c88b4028a72a223c4f617e5b1c027c10909fd05a63810c028ce382578cf481271040020243824f80688284828b85fc5812c1209f681642800a348c081f0d99190ed0419231000809140b3d9c10806472e3e260010341aa8ee84088a14033639c0030d2483279009845c2fe2c0960904fac040b2140051a4704af9c60217f16c3a6041209f68164c800a348d08de33d2049c410008090e093d5980eecf8333398cc592f40bdff075c22741f274013967079fe00304e583778e0c63f2041a1ab00e97e003f8002c0564fbca7880619c985ef31df5872041a1aa768fc3283f062c001314620ec1584328a91cf100e33960f1e57) (WD 68 (fW 0x7e80585a66ba4fbbed1485a2ed29d27c41226b04a92be08a00c23920b5ee4e1148f97edf38c2312c37190100ac9fe3710c0317c4b0258c46b044366001ca92a1f3eaf94540438840505098c01816281b7ba3e5fcf388444a2b1003c2a49e820114894095638406c80062249064f1f585ece3938f97007e1084441221c10970f8ea1c12d7810041c08b5013cc98a444f80146396131ee3865c03f9ce7f620884713ab7af0620083c0e41c05e04ba10ab1140cb0024c72a213d3dfc7fe6211128ac64a2691008a4460252112f84057400391248347a0b485841601578b82480de3f27d4641685d99811427f808051f4cdccd800e13940d1e3982175e70842228963284043fa78010f00f0f00018429f1d86c60020a9281ebd798159615301bff483e0f11c4725caf3b0445c3ff0701cc4391160a091cd979c040518e4c417d80977083c7106404088952c4fd9fc000241682832054c00721c986af6611247c25c7331905a1768a48ff2121f413927a91c1ba00e13930cded4b0435e11e014750c0a238c01469120dbe0129292a18ef0f6d020e60150a980185624197a5253411833a2017c46ba49c93c01028ea08d021fd0004b38186c99c00819ca072f6c5c33a2013cbe702f78e4dc01028aa8bd3fa060209898c6cb3800e33950e5fae23f840b218448321000c29180d3c47033a0805723d9d24724b80080620222a08ea45f500484a1c03688ce00494e54417b72ca4a06258010243820f4619902011e35ad24e67000402088548c9227c51300121b18033473001063950fdf0950351050057e12a05820680afc2541700c74a4a4a863bc3db4083980542a60061589065e9494d83392b95e9c11cd858004050aadfa170014204450a619b1ce001869281c3c67a40938820010121c127aade4c880202c201cf6e594940c4b0020487041e50952f344084214c0080b120bbe12a06a20a00afc2540b040d015f84a82e018eda0980fe348862125c00807180cbd9a01b06013efae64f855e8452164be13fd44983e498018a3671880308e54367ab380ce5247c25cab31905a17a051127fb088fa02495575244480709ca870f58403bf03dbaba0209155159043fa0011148ac13d01358a1919901033940e5faea1f840b218448321000c29180d3da019ef9f0a586044494ad413fc801160f160006e849cc0310e50347b59e0f60a81048aa95902aa0fe8003c8ac27a05ae4cc80719ca066f27171d10442389d5bcd6a27f3d0107809c780bc12e842ac45065801063940f1e51) (fW 0xacb9a7848924e9764b03224188c9d09fd9060902489f65eeb05790024c7241cbda96169c9d1f06adf029c44494ac803c5527a711012934b63881b200310e48317b827bbf57cc422250d8cc0c1b24f1b0384402291a5251c0668006224a06ef42f0079c74e380ec2212212238248b4164499c25af1642010e08b50138cb293d80146296121e87971c197b9fcc40882384e96f2f014c220040f01c81c04972105584501960024c92a22bc6a93effcc42225158801e153b8440229192aa384056400391248347a0b485841601578421004fec8dd3851320c20c42845242c31025ae210b7ca204180182104d66944c611f800168395135ec9880ff1591ae0881048aa457ea08002c4252c4ab20e39e2018672a1abdc0bf72c78c724495117bc51dbf9171c48124364a58df0113060038ce54387a525252525371e27eb963c739111153b66f6ff040490d9297366e2060c00721c986af13e13e4163c63908844a6b099ec61c4c9fd6c4201098a1b40b1c90d5800e5397101f3e89351e22e42211981496871438991fd1c420109890da0517242ab0020a72c1fbdc82052c0c010161410798b7840a58180202c3024f84a816081a02bf09505c031d001debb751101022255827e201f8a30001a2a1e10371005200310e58387b3404264cd9c89c053a774264268768ee9382046866f693fe27a098bd94f8026a76ddc80cc5d00b494a89af6458873e892019ccbd6ba10442389d5bd13f499083c0e41c092e842ac45101263940fdf0be076040c86110a01060100b120dbf07019f1c1281fcaa2320b42f4327fb088fb23513f22680384e50347a33f80cf7325fcb5051294488f4497f84b051f817cfc5228a3315100829ca07af8841e3600a074e4438600a3588069e2f)))))))))))))
  h (by decide +kernel)
theorem kUN
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (hp:HPass (2*g) u n ht)
 (ox:g=0->u%4=3-> -1<=ht)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0->0<n->4*((e+n)/4)-e<=tw)
 (va:v=1->a=1)
 (mm:Mid72 i k r e w g a M) :
 0<=19*k+21*r-7*e-17*w-9*g+66*i-14*b-52*v+4*a-4*(a%2)+(1*D)+8*(g-g%8)+3*ht+6*(if 0<g then e else 0)+6*tw+M:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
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
  have f13:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f14:0<=(-4)*(z/4)+z:=by clear * - zd;omega
  have f15:0<=(4)*(z/4)+(-z):=by clear * - zd;omega
  have f16:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f17:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f18:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f19:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f20:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f21:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f22:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f23:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f24:0<=g:=by clear * - g0;omega
  have f25:0<=(-g):=by clear * - g0;omega
  have f26:0<=i+r+(-w):=by clear * - wi;omega
  have nB:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have nH:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have nC:0<=2+tw:=by clear * - tl;omega
  have nF:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have nU:0<=2+ht:=by clear * - hl;omega
  have o7:(0<=(-1)+(-4)*(u/4)+u\/0<=ht):=by clear * - h0 g0;first|omega|(by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have nR:(0<=2+(4)*(u/4)+(-u)\/0<=1+ht):=by clear * - ox g0;first|omega|(by_contra! tmp;have a0:=ox (by omega) (by omega);omega)
  have o9:0<=M+i:=by clear * - mr;omega
  have ob:(0<=(-1)+(-k)\/(0<=(-1)+k\/(0<=(-r)\/(0<=(-2)+r\/(0<=(-1)+g\/(0<=(-1)+(-g)\/(0<=(-1)+(-w)\/(0<=(-1)+w\/(0<=(-1)+(-i)\/(0<=(-1)+i\/0<=(-2)+M)))))))))):=by clear * - mz;first|omega|(by_contra! tmp;have a0:=mz (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have o2:0<=(-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+(7)*e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w:=by clear * - bad g0;omega
  have nJ:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have o6:(0<=(-1)+(-(g/8))\/0<=(g/8)):=by clear * -;omega
  have o1:(0<=(-tw)\/0<=(-1)+tw):=by clear * -;omega
  have ol:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have o4:(0<=1+(-k)\/0<=(-2)+k):=by clear * -;omega
  have o5:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have oi:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  have oj:(0<=(-b)\/0<=(-1)+b):=by clear * -;omega
  have o8:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have n_:(0<=(-2)+(-tw)\/0<=1+tw):=by clear * -;omega
  have oc:(0<=(-w)\/0<=(-1)+w):=by clear * -;omega
  have og:(0<=1+(-r)\/0<=(-2)+r):=by clear * -;omega
  have o0:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have o3:(0<=((e-u)/4)+(z/4)\/0<=(-1)+(-((e-u)/4))+(-(z/4))):=by clear * -;omega
  have ou:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have ow:(0<=(-(u/4))+(z/4)+b+(-2)*i+(-r)+w\/0<=(-1)+(u/4)+(-(z/4))+(-b)+(2)*i+r+(-w)):=by clear * -;omega
  have on:(0<=(-1)+(-w)\/0<=w):=by clear * -;omega
  have ov:(0<=(u/4)+(-(z/4))+(-i)+(-k)+(-w)\/0<=(-1)+(-(u/4))+(z/4)+i+k+w):=by clear * -;omega
  have ot:(0<=(-k)\/0<=(-1)+k):=by clear * -;omega
  have oq:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  have oo:(0<=(-2)+(-((e-u)/4))+(-(u/4))\/0<=1+((e-u)/4)+(u/4)):=by clear * -;omega
  have os:(0<=(-1)+(2)*(u/4)+(-(u/2))\/0<=(-2)*(u/4)+(u/2)):=by clear * -;omega
  exact eQ (a8 11 (a8 5 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a8 4 (a9 M) (a9 (g/8))))) (a8 8 (a8 6 (a9 ((r-e)/2)) (a8 7 (a9 ((e-u)/4)) (a9 (u/4)))) (a8 9 (a9 (u/2)) (a8 10 (a9 (z/4)) (a9 a))))) (a8 17 (a8 14 (a8 12 (a9 b) (a8 13 (a9 e) (a9 g))) (a8 15 (a9 ht) (a8 16 (a9 i) (a9 k)))) (a8 20 (a8 18 (a9 r) (a8 19 (a9 tw) (a9 u))) (a8 21 (a9 v) (a8 22 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨nB,nH⟩⟩⟩⟩⟩,⟨⟨⟨⟨nC,⟨nF,nU⟩⟩,⟨⟨o7,nR⟩,⟨o9,ob⟩⟩⟩,⟨⟨⟨o2,nJ⟩,⟨o6,o1⟩⟩,⟨⟨ol,o4⟩,⟨o5,oi⟩⟩⟩⟩,⟨⟨⟨oj,⟨o8,n_⟩⟩,⟨⟨oc,og⟩,⟨o0,o3⟩⟩⟩,⟨⟨⟨ou,ow⟩,⟨on,ov⟩⟩,⟨⟨ot,oq⟩,⟨oo,os⟩⟩⟩⟩⟩⟩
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
  have f11:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=(-2)*(u/2)+u:=by clear * -;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f19:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f20:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f21:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f22:(0<=i+r+(-w)\/(0<=(-e)+(2)*g+(2)*i+r+(-2)*w\/0<=4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)):=by clear * - ml;omega
  have f23:0<=(-4)+g:=by clear * - ge gd;omega
  have f24:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f25:0<=(-z):=by clear * - zz;omega
  have f26:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have nB:0<=(-g)+r:=by clear * - far;omega
  have nH:(0<=i+r+(-w)\/0<=(-a)+(-2)*g+r+w):=by clear * - far;omega
  have nC:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have nF:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have nU:0<=2+tw:=by clear * - tl;omega
  have o7:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have nR:0<=2+ht:=by clear * - hl;omega
  have o9:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear * - hs;first|omega|(by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have ob:(0<=(-v)\/0<=1+(-a)):=by clear * - va ii iv vn;first|omega|(by_contra! tmp;have a0:=va (by omega);omega)
  have o2:0<=M+i:=by clear * - mr;omega
  have nJ:(0<=(-1)+(-e)\/(0<=(-1)+e\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=1+(-a)\/(0<=(-3)+a\/0<=(-2)+M)))))):=by clear * - me;first|omega|(by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have o6:0<=(-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w:=by clear * - bad ge;omega
  have o1:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have ol:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have o4:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have o5:(0<=2+(-(u/2))\/0<=(-3)+(u/2)):=by clear * -;omega
  have oi:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have oj:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have o8:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have n_:(0<=1+(-(u/4))\/0<=(-2)+(u/4)):=by clear * -;omega
  have oc:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have og:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have o0:(0<=(-4)+(-(a/2))+(-2)*((e-u)/4)+(-g)+r\/0<=3+(a/2)+(2)*((e-u)/4)+g+(-r)):=by clear * -;omega
  have o3:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  exact eR (a8 11 (a8 5 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a8 4 (a9 M) (a9 (g/8))))) (a8 8 (a8 6 (a9 ((r-e)/2)) (a8 7 (a9 ((e-u)/4)) (a9 (u/4)))) (a8 9 (a9 (u/2)) (a8 10 (a9 a) (a9 b))))) (a8 16 (a8 13 (a8 12 (a9 e) (a9 g)) (a8 14 (a9 ht) (a8 15 (a9 i) (a9 k)))) (a8 19 (a8 17 (a9 r) (a8 18 (a9 tw) (a9 u))) (a8 20 (a9 v) (a8 21 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,nB⟩⟩,⟨nH,⟨nC,nF⟩⟩⟩,⟨⟨nU,⟨o7,nR⟩⟩,⟨⟨o9,ob⟩,⟨o2,nJ⟩⟩⟩⟩,⟨⟨⟨o6,⟨o1,ol⟩⟩,⟨o4,⟨o5,oi⟩⟩⟩,⟨⟨oj,⟨o8,n_⟩⟩,⟨⟨oc,og⟩,⟨o0,o3⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have tn:=tn (by omega) (by omega)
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
  have f12:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f15:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f16:0<=(-4)+g:=by clear * - ge gd;omega
  have f17:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f18:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f19:0<=(-u):=by clear * - near;omega
  have f20:(0<=(-a)+(-2)*g+n+r+w\/0<=(-2)*g+i+(2)*n+r):=by clear * - near;omega
  have f21:0<=D+(-g)+i+r:=by clear * - near;omega
  have f22:0<=(-4)*((e+n)/4)+e+tw:=by clear * - tn;omega
  have f23:0<=3+(4)*((e+n)/4)+(-e)+(-n):=by clear * - tn;omega
  have f24:0<=2+ht+(-n):=by clear * - hn;omega
  have f25:(0<=3+(-n)\/0<=(-3)+ht):=by clear * - hn;omega
  have f26:0<=M+i:=by clear * - mr;omega
  have nB:0<=(-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w:=by clear * - bad ge;omega
  have nH:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nC:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by clear * -;omega
  have nF:(0<=(-((e+n)/4))\/0<=(-1)+((e+n)/4)):=by clear * -;omega
  exact eT (a8 10 (a8 5 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a8 4 (a9 M) (a9 ((e+n)/4))))) (a8 7 (a8 6 (a9 (g/8)) (a9 ((r-e)/2))) (a8 8 (a9 a) (a8 9 (a9 b) (a9 e))))) (a8 15 (a8 12 (a8 11 (a9 g) (a9 ht)) (a8 13 (a9 i) (a8 14 (a9 k) (a9 n)))) (a8 18 (a8 16 (a9 r) (a8 17 (a9 tw) (a9 u))) (a8 19 (a9 v) (a8 20 (a9 w) (a9 z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨⟨f15,f16⟩,⟨f17,f18⟩⟩,⟨⟨f19,f20⟩,⟨f21,f22⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f25,f26⟩⟩,⟨⟨nB,nH⟩,⟨nC,nF⟩⟩⟩⟩⟩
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
  have f12:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f13:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f14:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=(-2)*(a/2)+a:=by clear * -;omega
  have f19:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f20:0<=(-4)*(u/4)+u:=by clear * -;omega
  have f21:0<=3+(4)*(u/4)+(-u):=by clear * -;omega
  have f22:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f23:0<=(-4)+g:=by clear * - ge gd;omega
  have f24:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f25:0<=(-z):=by clear * - zz;omega
  have f26:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have nB:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have nH:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have nC:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have nF:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have nU:(0<=(-v)\/0<=1+(-a)):=by clear * - high ii iv vn;omega
  have o7:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have nR:0<=2+tw:=by clear * - tl;omega
  have o9:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have ob:0<=2+ht:=by clear * - hl;omega
  have o2:(0<=(-1)+(-4)*(u/4)+u\/0<=1+ht):=by clear * - h1;first|omega|(by_contra! tmp;have a0:=h1 (by omega);omega)
  have nJ:(0<=3+(-g)\/(0<=(-5)+g\/(0<=(-u)\/(0<=(4)*(u/4)+(-u)\/(0<=(-2)+(-4)*(u/4)+u\/0<=ht))))):=by clear * - hs;first|omega|(by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have o6:0<=M+i:=by clear * - mr;omega
  have o1:(0<=(-g)\/(0<=2+(-r)\/(0<=(-e)\/(0<=(-2)+e\/(0<=(-1)+a\/(0<=(-1)+(-a)\/(0<=(-1)+(-i)\/(0<=(-1)+i\/0<=(-3)+M)))))))):=by clear * - mt;first|omega|(by_contra! tmp;have a0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have ol:(0<=(-1)+(-e)\/(0<=(-1)+e\/(0<=(-1)+(-i)\/(0<=(-1)+i\/(0<=1+(-a)\/(0<=(-3)+a\/0<=(-2)+M)))))):=by clear * - me;first|omega|(by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have o4:0<=(-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w:=by clear * - bad ge;omega
  have o5:(0<=2+(-r)\/0<=(-3)+r):=by clear * -;omega
  have oi:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have oj:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have o8:(0<=(-(g/8))\/0<=(-1)+(g/8)):=by clear * -;omega
  have n_:(0<=1+(-(a/2))\/0<=(-2)+(a/2)):=by clear * -;omega
  have oc:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have og:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have o0:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have o3:(0<=6+(-w)\/0<=(-7)+w):=by clear * -;omega
  have ou:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have ow:(0<=3+(-k)\/0<=(-4)+k):=by clear * -;omega
  have on:(0<=(-(u/4))\/0<=(-1)+(u/4)):=by clear * -;omega
  have ov:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have ot:(0<=(-2)+(-(a/2))+(2)*(u/4)+(-g)+r\/0<=1+(a/2)+(-2)*(u/4)+g+(-r)):=by clear * -;omega
  have oq:(0<=(-1)+(-((e-u)/4))+(-(u/4))\/0<=((e-u)/4)+(u/4)):=by clear * -;omega
  have oo:(0<=2+(-(g/4))\/0<=(-3)+(g/4)):=by clear * -;omega
  have os:(0<=3+(-(u/4))\/0<=(-4)+(u/4)):=by clear * -;omega
  have oJ:(0<=15+(-w)\/0<=(-16)+w):=by clear * -;omega
  have oI:(0<=16+(-w)\/0<=(-17)+w):=by clear * -;omega
  have oG:(0<=12+(-g)\/0<=(-13)+g):=by clear * -;omega
  have oy:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have oA:(0<=4+(-k)\/0<=(-5)+k):=by clear * -;omega
  have oH:(0<=2+(-(u/2))\/0<=(-3)+(u/2)):=by clear * -;omega
  have oz:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have oD:(0<=6+(-u)\/0<=(-7)+u):=by clear * -;omega
  have oE:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have oB:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have oC:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by clear * -;omega
  exact eU (a8 11 (a8 5 (a8 2 (a8 1 (a9 (a/2)) (a9 D)) (a8 3 (a9 (g/4)) (a8 4 (a9 M) (a9 (g/8))))) (a8 8 (a8 6 (a9 ((r-e)/2)) (a8 7 (a9 ((e-u)/4)) (a9 (u/4)))) (a8 9 (a9 (u/2)) (a8 10 (a9 a) (a9 b))))) (a8 16 (a8 13 (a8 12 (a9 e) (a9 g)) (a8 14 (a9 ht) (a8 15 (a9 i) (a9 k)))) (a8 19 (a8 17 (a9 r) (a8 18 (a9 tw) (a9 u))) (a8 20 (a9 v) (a8 21 (a9 w) (a9 z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,nB⟩,⟨nH,nC⟩⟩,⟨⟨nF,nU⟩,⟨o7,⟨nR,o9⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨ob,o2⟩,⟨nJ,o6⟩⟩,⟨⟨o1,ol⟩,⟨o4,o5⟩⟩⟩,⟨⟨⟨oi,oj⟩,⟨o8,n_⟩⟩,⟨⟨oc,og⟩,⟨o0,⟨o3,ou⟩⟩⟩⟩⟩,⟨⟨⟨⟨ow,on⟩,⟨ov,ot⟩⟩,⟨⟨oq,oo⟩,⟨os,⟨oJ,oI⟩⟩⟩⟩,⟨⟨⟨oG,oy⟩,⟨oA,oH⟩⟩,⟨⟨oz,oD⟩,⟨oE,⟨oB,oC⟩⟩⟩⟩⟩⟩⟩
private abbrev av:=al 11
private abbrev aq:=am 1
private abbrev aw:=al 13
private abbrev aJ:=al 12
private abbrev aA:=ak 17
private abbrev aK:=al 15
private abbrev aB:=ak 15
private abbrev ap:=ao aq
private def aL:Lean.RArray Formula:=(a8 19 (a8 9 (a8 4 (a8 2 (a8 1 (a9 (ab av)) (a9 (ab (al 8)))) (a8 3 (a9 (ab (a7 (ak 8) av))) (a9 (ab (al 16))))) (a8 6 (a8 5 (a9 (ab (a7 (a7 aq (ak 11)) (ak 16)))) (a9 (ab (al 9)))) (a8 7 (a9 (ab (a7 (a7 (ai (-2) 3) (ak 9)) aw))) (a8 8 (a9 (ab (a7 (a7 (ai (2) 3) (al 9)) (ak 13)))) (a9 (ab aw)))))) (a8 14 (a8 11 (a8 10 (a9 (ab (a7 av aJ))) (a9 (ab (a7 (a7 (a7 (a7 (ak 8) (ai (3) 11)) (ai (2) 12)) (ai (-4) 16)) aA)))) (a8 12 (a9 (ab (al 7))) (a8 13 (a9 (ab (a7 (ai (-4) 6) (al 18)))) (a9 (ab (a7 (ai (4) 6) (ak 18))))))) (a8 16 (a8 15 (a9 (ab (a7 (a7 (a7 (a7 (ak 12) aw) aK) aA) (ak 18)))) (a9 (ab (a7 (a7 (a7 (a7 aJ (ak 13)) aB) (al 17)) (al 18))))) (a8 17 (a9 (ab (a7 aq (al 1)))) (a8 18 (a9 (ab (a7 (a7 (al 1) (ai (-2) 5)) aK))) (a9 (ab (a7 (a7 aq (ai (2) 5)) aB)))))))) (a8 28 (a8 23 (a8 21 (a8 20 (a9 (ab (a7 (a7 aq (ai (2) 0)) (ak 7)))) (a9 (ab (a7 (a7 (am 7) (ai (8) 2)) (ak 10))))) (a8 22 (a9 (aj (ab (a7 (a7 (a7 (ak 7) (ai (-2) 10)) aJ) (ai (2) 17))) (ab (a7 (a7 (ai (2) 12) (ak 13)) (ai (2) 17))))) (a9 (ab (al 10))))) (a8 25 (a8 24 (a9 (ab (ak 10))) (a9 (ab (a7 (a7 av aw) aA)))) (a8 26 (a9 (aj (ab (ak 16)) (ab (a7 (ao (am 2)) aw)))) (a8 27 (a9 (ab (a7 (a7 (a7 (am 3) (ai (4) 4)) (ak 9)) aK))) (a9 (ab (a7 (am 2) (al 14)))))))) (a8 33 (a8 30 (a8 29 (a9 (ab (a7 (a7 (a7 (ai (-4) 4) (al 9)) (al 14)) aB))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ap (ai (-2) 0)) (ai (-3) 1)) (ai (-8) 2)) (ai (2) 8)) (ak 9)) (ai (4) 10)) (ai (-16) 11)) (ai (-7) 12)) (ai (-4) 13)) (ak 14)) (ai (13) 16)) (ai (3) 17))))) (a8 31 (a9 (aj (ab (a7 ap (ak 1))) (ab (al 1)))) (a8 32 (a9 (aj (ab (a7 ap (ak 0))) (ab (al 0)))) (a9 (aj (ab (a7 ap (ak 2))) (ab (al 2))))))) (a8 35 (a8 34 (a9 (aj (ab (ak 3)) (ab (a7 ap (al 3))))) (a9 (aj (ab aA) (ab (a7 ap (al 17)))))) (a8 36 (a9 (aj (ab (a7 (a7 (al 5) (ai (-2) 6)) (ak 11))) (ab (a7 (a7 (a7 ap (ak 5)) (ai (2) 6)) av)))) (a8 37 (a9 (aj (ab (a7 (a7 (a7 (a7 ap (al 2)) av) aJ) (ak 16))) (ab (a7 (a7 (a7 (ak 2) (ak 11)) (ak 12)) (al 16))))) (a9 (aj (ab (a7 (a7 ap (ak 4)) (ak 6))) (ab (a7 (al 4) (al 6)))))))))))
private theorem bW (c:Int.Internal.Linear.Context) (h:present c aL):False:=
 sumFalse c aL
  (WD 30 (WD 31 (WS 13 3 0x40f904c816) (WD 32 (WS 15 3 0x101004160828) (WD 34 (WD 35 (WD 25 (WS 16 16 0x683270464040103e203c083a08365030202e3822381e381a0810080a10049000) (WS 16 15 0x3832304620444040103e083a0836202e1822181e181a1014080a2808a800)) (WD 33 (WD 25 (WD 21 (WS 15 17 0x402a5064410a8236044808040f841d0836c058a090c10281c5031005880a080e) (WS 15 17 0x382ad064410b8235044808040f841d0836405ce090c10381c7030a0404071004)) (WS 15 14 0x14191042808040f841d0836405c6080c0a0812101c20204013800)) (WS 15 14 0x20214040207c20e841b202e30406050409200c501420204013800))) (WS 16 13 0x48448040203e103a10364030402e30203814100a100618021800)))) (WD 31 (WS 13 3 0x40f904c816) (WD 32 (WS 15 3 0x101004160828) (WD 25 (WD 35 (WD 36 (WS 14 13 0x3848c0c884040f983c20e883660c202e204080a4012000) (WD 37 (WS 14 9 0x204a2120832210083420c081e206880a) (WS 15 15 0x81288232832808040f881e083a107020c1017082220286048c084000))) (WS 16 16 0x7046f832c040303e483c183a1836602e3824381c38181014c0122810180a2004)) (WS 15 13 0x2032808040f8c1e083a106c80b8c0a0812101420204013800)))))
  h (by decide +kernel)
private def aM:Lean.RArray Formula:=(a8 20 (a8 10 (a8 5 (a8 2 (a8 1 (a9 (ab av)) (a9 (ab (al 8)))) (a8 3 (a9 (ab (a7 (ak 8) av))) (a8 4 (a9 (ab (al 16))) (a9 (ab (a7 (a7 aq (ak 11)) (ak 16))))))) (a8 7 (a8 6 (a9 (ab (a7 (a7 (ai (-2) 4) (ak 9)) aw))) (a9 (ab (a7 (a7 (ai (2) 4) (al 9)) (ak 13))))) (a8 8 (a9 (ab (a7 av aJ))) (a8 9 (a9 (ab (a7 (a7 (a7 (a7 (ak 8) (ai (3) 11)) (ai (2) 12)) (ai (-4) 16)) aA))) (a9 (ab (al 7))))))) (a8 15 (a8 12 (a8 11 (a9 (ab (al 18))) (a9 (ab (a7 (ai (4) 2) (ak 10))))) (a8 13 (a9 (ab (a7 (a7 (a7 (a7 (ak 12) aw) aK) aA) (ak 18)))) (a8 14 (a9 (ab (a7 (a7 (a7 (a7 aJ (ak 13)) aB) (al 17)) (al 18)))) (a9 (ab (a7 aq (al 1))))))) (a8 17 (a8 16 (a9 (ab (a7 (a7 (al 1) (ai (-2) 6)) aK))) (a9 (ab (a7 (a7 aq (ai (2) 6)) aB)))) (a8 18 (a9 (ab (a7 (a7 aq (ai (2) 0)) (ak 7)))) (a8 19 (a9 (ab (a7 (a7 aq (ak 2)) (ai (2) 3)))) (a9 (ab (a7 (ao (am 4)) (al 10))))))))) (a8 30 (a8 25 (a8 22 (a8 21 (a9 (ab (a7 ap (al 2)))) (a9 (ab (ak 18)))) (a8 23 (a9 (ab (a7 (al 9) (ak 16)))) (a8 24 (a9 (ab (a7 (ak 10) aw))) (a9 (aj (ab (a7 (a7 (ai (-2) 10) aw) (al 17))) (ab (a7 (a7 (ai (-2) 10) av) aw))))))) (a8 27 (a8 26 (a9 (aj (ab (a7 (a7 av aw) aA)) (ab (a7 (a7 (a7 (al 7) (ai (2) 10)) (ak 13)) aA)))) (a9 (ab (a7 (a7 (a7 (am 3) (ai (4) 5)) (ak 9)) aK)))) (a8 28 (a9 (ab (a7 (am 2) (al 14)))) (a8 29 (a9 (ab (a7 (a7 (a7 (ai (-4) 5) (al 9)) (al 14)) aB))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ap (ai (-2) 0)) (ai (-3) 1)) (ai (-8) 3)) (ai (2) 8)) (ak 9)) (ai (4) 10)) (ai (-16) 11)) (ai (-7) 12)) (ai (-4) 13)) (ak 14)) (ai (13) 16)) (ai (3) 17)))))))) (a8 35 (a8 32 (a8 31 (a9 (aj (ab (a7 ap (ak 0))) (ab (al 0)))) (a9 (aj (ab aB) (ab (a7 ap aK))))) (a8 33 (a9 (aj (ab (a7 (am 3) aA)) (ab (a7 (ao (am 4)) (al 17))))) (a8 34 (a9 (aj (ab (a7 (am 2) (ak 4))) (ab (a7 (ao (am 3)) (al 4))))) (a9 (aj (ab (ak 6)) (ab (a7 ap (al 6)))))))) (a8 37 (a8 36 (a9 (aj (ab (ak 9)) (ab (a7 ap (al 9))))) (a9 (aj (ab (a7 (ao (am 2)) (ak 5))) (ab (a7 aq (al 5)))))) (a8 38 (a9 (aj (ab (ak 16)) (ab (a7 ap (al 16))))) (a8 39 (a9 (aj (ab (a7 (am 2) (ak 12))) (ab (a7 (ao (am 3)) aJ)))) (a9 (aj (ab (ak 0)) (ab (a7 ap (al 0)))))))))))
private theorem bZ (c:Int.Internal.Linear.Context) (h:present c aM):False:=
 sumFalse c aM
  (WD 24 (WD 30 (WS 13 3 0x40f1044812) (WD 31 (WS 16 16 0x383e503c6830283a2836282c5826a024781c381828163814a810c00658028800) (WD 32 (WS 14 16 0xc10083e40f283020e883620b082ae09a024607081a2059810200b800) (WD 33 (WD 34 (WS 17 18 0x1c08840424420100f06060203a101b20090e040601c380c08058e028a810100640018d0040800) (WD 25 (WD 35 (WS 14 15 0x204680cb04440f083a20d982ea0b182a809181e60688164043000) (WD 36 (WS 15 16 0xc09080c881e083a106c60d0c17202c30548090c0e181a102c40404043800) (WD 37 (WS 14 15 0x284a211a032c11103c20e883660b982a809181e60688164043000) (WS 14 15 0x184a812104040f083a20e182e809181c20608162052010400a000)))) (WD 38 (WS 16 17 0x904c7044303c183a1836982e182c382a50266024381e101c381a18168010e0065002) (WD 35 (WD 36 (WD 39 (WS 16 19 0x904ee048384650322042083a08363834b82e682c382a20245022181c381a0816100c10047000) (WS 14 13 0x104e213083a20da02e20b0826809181c2059810200b800)) (WS 15 15 0x8121423204c207820e841c182e50588090c0e0818102c20508085000)) (WD 36 (WS 14 18 0x812084620c883a20d8834c0b882c20a88268090822607081a2059810200b800) (WD 37 (WS 15 14 0x14252048409840f041d0838305c8090c0e0818102c20508085000) (WS 14 15 0x184a812104040f083a20e182e809181c20608162052010400a000))))))) (WS 15 15 0xc10901e0830207440d9017282c8048c07080b38103014e018c015800))))) (WS 14 14 0x80c083a20d882c80a202680908226070812604080e2009000))
  h (by decide +kernel)
private def aN:Lean.RArray Formula:=(a8 14 (a8 7 (a8 3 (a8 1 (a9 (ab (al 9))) (a8 2 (a9 (ab (al 6))) (a9 (ab (a7 (ak 6) (al 9)))))) (a8 5 (a8 4 (a9 (ab aK)) (a9 (ab aJ))) (a8 6 (a9 (ab (a7 (a7 (a7 (a7 (ak 6) (ai (3) 9)) (ai (2) 10)) (ai (-4) 15)) (ak 16)))) (a9 (ab (al 5)))))) (a8 10 (a8 8 (a9 (ab (al 17))) (a8 9 (a9 (ab (a7 (ai (-4) 2) (al 8)))) (a9 (ab (a7 (ai (4) 2) (ak 8)))))) (a8 12 (a8 11 (a9 (ab (a7 (a7 (a7 (a7 (ak 10) aJ) (al 14)) (ak 16)) aA))) (a9 (ab (a7 (a7 (a7 (a7 (al 10) (ak 12)) (ak 14)) (al 16)) (al 17))))) (a8 13 (a9 (ab (a7 (a7 aq (ai (2) 0)) (ak 5)))) (a9 (ab (a7 (a7 aq (ak 2)) (ai (2) 4)))))))) (a8 21 (a8 17 (a8 15 (a9 (ab (a7 ap (al 2)))) (a8 16 (a9 (ab aA)) (a9 (ab (a7 (al 7) aB))))) (a8 19 (a8 18 (a9 (ab (al 14))) (a9 (ab (ak 14)))) (a8 20 (a9 (ab (a7 ap av))) (a9 (aj (ab (a7 (a7 (a7 (a7 (ak 5) (ai (-2) 8)) av) aJ) (al 16))) (ab (a7 (a7 (a7 (ai (-2) 8) (al 9)) (ai (2) 11)) aJ))))))) (a8 24 (a8 22 (a9 (ab (a7 (a7 (a7 (al 1) (ak 8)) (al 9)) aJ))) (a8 23 (a9 (ab (a7 (a7 (ai (-4) 3) (al 7)) aw))) (a9 (ab (a7 (a7 (a7 (am 3) (ai (4) 3)) (ak 7)) (ak 11)))))) (a8 26 (a8 25 (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ap (ai (-2) 0)) (ai (-3) 1)) (ai (-8) 4)) (ai (2) 6)) (ak 7)) (ai (4) 8)) (ai (-16) 9)) (ai (-7) 10)) (ai (-4) 12)) (ak 13)) (ai (13) 15)) (ai (3) 16)))) (a9 (aj (ab (a7 ap (ak 0))) (ab (al 0))))) (a8 27 (a9 (aj (ab (ak 3)) (ab (a7 ap (al 3))))) (a9 (aj (ab (a7 aq (ak 16))) (ab (a7 (ao (am 2)) (al 16))))))))))
private theorem c9 (c:Int.Internal.Linear.Context) (h:present c aN):False:=
 sumFalse c aN
  (WD 20 (WD 25 (WS 13 3 0x40c903080c) (WS 17 19 0x140c84050283014170a0b0f054082604120a0820038a01a040a06040101c200c48051801880045800)) (WD 26 (WD 27 (WS 18 19 0x5036780d04028020c0802e020b0182a0e08880200e07a001c0806808180e0587810020301806040101800) (WD 25 (WS 13 3 0x40c903080c) (WS 16 17 0x4032283610282030202e202c602a10242020801c801a1014100e780a600638022800))) (WD 25 (WS 13 3 0x40c903080c) (WS 15 15 0xc0cb01a1830305920a8411081ec0342058c09500a401020190014800))))
  h (by decide +kernel)
private def aO:Lean.RArray Formula:=(a8 28 (a8 14 (a8 7 (a8 3 (a8 1 (a9 (ab av)) (a8 2 (a9 (ab (al 8))) (a9 (ab (a7 (ak 8) av))))) (a8 5 (a8 4 (a9 (ab (al 16))) (a9 (ab (a7 (a7 aq (ak 11)) (ak 16))))) (a8 6 (a9 (ab (a7 aq (ak 9)))) (a9 (ab (a7 (a7 (ai (-2) 4) (ak 9)) aw)))))) (a8 10 (a8 8 (a9 (ab (a7 (a7 (ai (2) 4) (al 9)) (ak 13)))) (a8 9 (a9 (ab (a7 (a7 (a7 (a7 (ak 8) (ai (3) 11)) (ai (2) 12)) (ai (-4) 16)) aA))) (a9 (ab (al 7))))) (a8 12 (a8 11 (a9 (ab (al 18))) (a9 (ab (a7 (ai (-4) 2) (al 10))))) (a8 13 (a9 (ab (a7 (ai (4) 2) (ak 10)))) (a9 (ab (a7 (a7 (a7 (a7 (ak 12) aw) aK) aA) (ak 18)))))))) (a8 21 (a8 17 (a8 15 (a9 (ab (a7 (a7 (a7 (a7 aJ (ak 13)) aB) (al 17)) (al 18)))) (a8 16 (a9 (ab (a7 aq (al 1)))) (a9 (ab (a7 (a7 (al 1) (ai (-2) 6)) aK))))) (a8 19 (a8 18 (a9 (ab (a7 (a7 aq (ai (2) 6)) aB))) (a9 (ab (a7 (ai (-2) 0) (al 7))))) (a8 20 (a9 (ab (a7 (a7 aq (ai (2) 0)) (ak 7)))) (a9 (ab (a7 (a7 aq (ak 2)) (ai (2) 3))))))) (a8 24 (a8 22 (a9 (ab (a7 (ao (am 4)) (al 10)))) (a8 23 (a9 (ab (ak 18))) (a9 (ab (a7 (al 9) (ak 16)))))) (a8 26 (a8 25 (a9 (ab (a7 (a7 (a7 (ak 7) (ai (-2) 10)) aw) (al 17)))) (a9 (ab (a7 (a7 (a7 (al 7) (ai (2) 10)) (ak 13)) aA)))) (a8 27 (a9 (ab (a7 (a7 (a7 av (ai (2) 13)) (ai (-4) 16)) aA))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (am 2) (ai (-2) 9)) (ai (4) 10)) (ai (5) 11)) (ai (4) 13)) (ai (-5) 17))))))))) (a8 42 (a8 35 (a8 31 (a8 29 (a9 (ab (a7 (a7 (ai (-4) 5) (al 9)) aB))) (a8 30 (a9 (ab (a7 (a7 (a7 (am 3) (ai (4) 5)) (ak 9)) aK))) (a9 (ab (a7 (am 2) (al 14)))))) (a8 33 (a8 32 (a9 (ab (a7 (a7 (a7 (ai (-4) 5) (al 9)) (al 14)) aB))) (a9 (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (a7 ap (ai (-2) 0)) (ai (-3) 1)) (ai (-8) 3)) (ai (2) 8)) (ak 9)) (ai (4) 10)) (ai (-16) 11)) (ai (-7) 12)) (ai (-4) 13)) (ak 14)) (ai (13) 16)) (ai (3) 17))))) (a8 34 (a9 (aj (ab (a7 ap (ak 0))) (ab (al 0)))) (a9 (aj (ab (a7 (am 3) aA)) (ab (a7 (ao (am 4)) (al 17)))))))) (a8 38 (a8 36 (a9 (aj (ab (a7 aq aB)) (ab (a7 (ao (am 2)) aK)))) (a8 37 (a9 (aj (ab (ak 6)) (ab (a7 ap (al 6))))) (a9 (aj (ab (a7 (am 2) aB)) (ab (a7 (ao (am 3)) aK)))))) (a8 40 (a8 39 (a9 (aj (ab (a7 (am 2) (ak 12))) (ab (a7 (ao (am 3)) aJ)))) (a9 (aj (ab (ak 11)) (ab (a7 ap av))))) (a8 41 (a9 (aj (ab (a7 aq (ak 4))) (ab (a7 (ao (am 2)) (al 4))))) (a9 (aj (ab (ak 9)) (ab (a7 ap (al 9))))))))) (a8 49 (a8 45 (a8 43 (a9 (aj (ab (a7 (ao (am 2)) (ak 5))) (ab (a7 aq (al 5))))) (a8 44 (a9 (aj (ab (ak 7)) (ab (a7 ap (al 7))))) (a9 (aj (ab (a7 aq (ak 2))) (ab (a7 (ao (am 2)) (al 2))))))) (a8 47 (a8 46 (a9 (aj (ab (ak 0)) (ab (a7 ap (al 0))))) (a9 (aj (ab (ak 3)) (ab (a7 ap (al 3)))))) (a8 48 (a9 (aj (ab (a7 (am 4) (ak 4))) (ab (a7 (ao (am 5)) (al 4))))) (a9 (aj (ab (a7 (am 5) (ak 13))) (ab (a7 (ao (am 6)) aw))))))) (a8 52 (a8 50 (a9 (aj (ab (a7 (am 2) (ak 2))) (ab (a7 (ao (am 3)) (al 2))))) (a8 51 (a9 (aj (ab (a7 (ao (am 5)) (ak 5))) (ab (a7 (am 4) (al 5))))) (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (ao (am 3)) (ai (2) 2)) (ak 6)) (al 10)) (ak 13)) (al 16))) (ab (a7 (a7 (a7 (a7 (a7 (am 2) (ai (-2) 2)) (al 6)) (ak 10)) aw) (ak 16))))))) (a8 54 (a8 53 (a9 (aj (ab (a7 (am 3) (ak 2))) (ab (a7 (ao (am 4)) (al 2))))) (a9 (aj (ab (a7 aq (ak 3))) (ab (a7 (ao (am 2)) (al 3)))))) (a8 55 (a9 (aj (ab (a7 (a7 (a7 (a7 (a7 (a7 (a7 ap (ak 1)) (al 6)) (ak 11)) (ak 13)) aB) (ai (2) 16)) (al 17))) (ab (a7 (a7 (a7 (a7 (a7 (a7 (al 1) (ak 6)) av) aw) aK) (ai (-2) 16)) aA)))) (a9 (aj (ab (a7 ap (ak 1))) (ab (al 1))))))))))
private theorem cg (c:Int.Internal.Linear.Context) (h:present c aO):False:=
 sumFalse c aO
  (WD 33 (WS 13 3 0x410904c812) (WD 34 (WS 15 15 0xe1110211040207900c0817502a8050c07880c401270208018c015800) (WD 35 (WS 16 17 0x5046584440422040203c3030202e8028601e501a2018501430129810e00658023800) (WD 36 (WS 13 3 0x412108c822) (WD 37 (WS 16 18 0xb04af04850422840283c6830282e582aa0287820381a281838146812a810c00658028800) (WD 38 (WD 39 (WS 15 11 0xc139426084a106020b0815081c102440420031002) (WD 40 (WD 41 (WS 14 9 0x1852c14083420c102a204980e2022806) (WD 42 (WD 43 (WD 44 (WS 15 13 0x405810ad8150c29184c307440d0419182c303840608045006) (WS 16 15 0x805820541050384c083a1030082c081c201610121810080e4808a8061802)) (WS 17 19 0x1815880a850529027201088080403c081d160d0c060102c8014300898040101c200c36043000c5802)) (WS 15 18 0x302a584e60846100c1f08347060a0ab014482290406068c0c1814702580434033002))) (WS 16 17 0x5050284e204c20421040103c1830382e402830223020101818124810280c88062802))) (WD 41 (WD 40 (WS 18 17 0x2305044148384c041080840020f07034160c0982a080a0182206080081816049180e560181004) (WD 44 (WD 42 (WD 45 (WS 18 20 0x24168e054b8161505002100083c0e0e850323a0b8382c080a050260608818200e070c0182a0308006040107000) (WS 16 17 0x305a805870501040103c0830482e402808243022302030183810380c580618025800)) (WS 15 18 0x102a605860a041490261042108020f941720283044608040d201810284040c065000)) (WD 46 (WS 13 3 0x41710b0828) (WD 47 (WD 43 (WD 48 (WS 18 16 0x34180805c80160204204100103c160d06030040b830220c0808016180483810600181802) (WD 39 (WD 49 (WS 16 16 0xc0623860805c20421040103c0830102e30223020301808123810200618025800) (WD 50 (WS 18 20 0x70191b05e16148204204100103c1c0e8b834060c0702c100a030220c080701c0406018123603a1006080102800) (WD 51 (WS 14 13 0x2066613905e2149830408901a405901460488102038802) (WS 16 18 0x3066406480620856085210420840083e08380832082c20281820081c1810280608023800)))) (WS 17 15 0x3413900b8604218200c0f0706850301817200a1203c201828092a042800c4802))) (WD 50 (WS 16 18 0xe0642056f05e405c285210420840083c383a083648342030382c181e381c780eb8061004) (WD 49 (WS 19 15 0x60188b02b4805c2408424100481e038362c060400b8d80f060183f020640186c0120000) (WS 18 19 0x3006258190905644178c05c32148304206100183e100e0903012078581a30058581420040880e320185002)))) (WD 50 (WD 52 (WS 17 18 0x240d02064682f0c1083080183c041d220b810586028240f02070c030501034062401840049000) (WD 53 (WS 13 3 0x41a90d0828) (WD 54 (WS 14 8 0x81b0834408101e40690142040802) (WS 18 18 0x481b1006a301086040180f02834280c0602e240b1002824088901c10060a01242042800612009a000)))) (WS 16 19 0x8064b05e60423040203e103c4830682ec028901e201a301820144812b810580cd8065802d800)))))) (WD 54 (WS 14 8 0x81b0834408101e40690142040802) (WD 39 (WD 42 (WD 46 (WD 40 (WD 43 (WD 55 (WS 18 19 0xf06e80170e054541b05852101082040080f0383a040c0e02c600a0a822380706018040490006100107000) (WS 20 18 0x606e010569005c380541505204042020400203c0e03a0283606834010320e02c500280e01c140180400409000)) (WS 16 8 0x28569050284e08362830302a480e380a)) (WS 19 20 0x2c0a140170502a0306c1f0a408100101e0283a04064100b1801402026030440c078200e0c0180a0202c03008010e000)) (WD 49 (WS 18 18 0x4018b005c481b06052301086040180f02834280c0902c24088901c10060a01242042200612009a000) (WD 43 (WD 51 (WD 47 (WS 14 13 0x105e819984e60c102240690164051812204080e2028802) (WD 55 (WS 15 19 0x41b882f406c30a48108820103c306080b2014202240384060c092810101940184014800) (WS 15 16 0x60dc4178c292042208040f081a183080504060c09381010194018c014800))) (WD 50 (WS 16 19 0x406460663056205220421040103c103a28343032402c40283020401c40181810900608048800) (WS 16 16 0x406438669062286c20421040103e202c40280820201c08182810580608026000))) (WS 19 18 0x1182b180626c0d85c149202112040240780a0d918181b02c900506c088d80e0c01863021200186c0149000)))) (WD 40 (WD 55 (WS 16 20 0x706e8050a054d06ca04c40422040203e08383030402c80286822401c20183012400e480a4004f000) (WS 17 18 0x180dd40546026201088080403e081c0a0d0c0610028280d10060a02860125408040285005e000)) (WS 15 19 0xc14202a185220988108820103e306100a180f101a20304050c09381030184018c015800))) (WS 15 18 0x2827306c20a421310211040207820d0c18182c80506088c0e10183024a0428030802))))))))))
  h (by decide +kernel)
theorem kUL
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0->0<n->4*((e+n)/4)-e<=tw) :
 0<=7*k+4*r+e-3*w-4*g+16*i-2*b-13*v+a-(a%2)+3*(1*D)+(g-g%8)+tw:=by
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
  have f6:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f7:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f8:0<=r:=by clear * - rn;omega
  have f9:0<=i+k:=by clear * - ki;omega
  have f10:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f11:0<=a:=by clear * - an;omega
  have f12:0<=(-4)*(z/4)+z:=by clear * - zd;omega
  have f13:0<=(4)*(z/4)+(-z):=by clear * - zd;omega
  have f14:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f15:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f16:0<=1+D:=by clear * - lo;omega
  have f17:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f18:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f19:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f20:0<=7+(8)*(g/8)+(-g):=by clear * -;omega
  have f21:(0<=(-a)+(-2)*g+k+(2)*w\/0<=(2)*k+(-r)+(2)*w):=by clear * - sh;omega
  have f22:0<=g:=by clear * - g0;omega
  have f23:0<=(-g):=by clear * - g0;omega
  have f24:0<=i+r+(-w):=by clear * - wi;omega
  have f25:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 ii vn iv;omega
  have f26:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have nB:0<=2+tw:=by clear * - tl;omega
  have o2:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have nJ:0<=(-1)+(-2)*(a/2)+(-3)*D+(-8)*(g/8)+(2)*b+(-e)+(4)*g+(-16)*i+(-7)*k+(-4)*r+(-tw)+(13)*v+(3)*w:=by clear * - bad g0;omega
  have nU:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  have nH:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have n_:(0<=(-1)+(-(g/8))\/0<=(g/8)):=by clear * -;omega
  have nF:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by clear * -;omega
  have o0:(0<=(-w)\/0<=(-1)+w):=by clear * -;omega
  have o1:(0<=(u/2)+(-2)*(z/4)+(-i)\/0<=(-1)+(-(u/2))+(2)*(z/4)+i):=by clear * -;omega
  have nR:(0<=(-1)+(g/8)+i+k+(-v)\/0<=(-(g/8))+(-i)+(-k)+v):=by clear * -;omega
  have nC:(0<=(-1)+(-((e-u)/4))+(-(z/4))\/0<=((e-u)/4)+(z/4)):=by clear * -;omega
  exact bW (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/8)) (.leaf ((r-e)/2)))) (.branch 6 (.branch 5 (.leaf ((e-u)/4)) (.leaf (u/2))) (.branch 7 (.leaf (z/4)) (.branch 8 (.leaf a) (.leaf b))))) (.branch 14 (.branch 11 (.branch 10 (.leaf e) (.leaf g)) (.branch 12 (.leaf i) (.branch 13 (.leaf k) (.leaf r)))) (.branch 16 (.branch 15 (.leaf tw) (.leaf u)) (.branch 17 (.leaf v) (.branch 18 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,⟨f26,nB⟩⟩⟩⟩,⟨⟨⟨o2,nJ⟩,⟨nU,⟨nH,n_⟩⟩⟩,⟨⟨nF,o0⟩,⟨o1,⟨nR,nC⟩⟩⟩⟩⟩⟩
 ·have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=1+(-i)+(-v):=by clear * - iv;omega
  have f5:0<=(-2)*((r-e)/2)+(-e)+r:=by clear * - er;omega
  have f6:0<=(2)*((r-e)/2)+e+(-r):=by clear * - er;omega
  have f7:0<=i+k:=by clear * - ki;omega
  have f8:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f9:0<=a:=by clear * - an;omega
  have f10:0<=z:=by clear * - zn;omega
  have f11:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f12:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f13:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f14:0<=1+D:=by clear * - lo;omega
  have f15:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f16:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f17:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f18:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f19:0<=(-4)+g:=by clear * - ge gd;omega
  have f20:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f21:0<=(-z):=by clear * - zz;omega
  have f22:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f23:0<=(-g)+r:=by clear * - far;omega
  have f24:(0<=(-2)*g+r+w\/0<=(-2)*g+i+r):=by clear * - far;omega
  have f25:(0<=i+r+(-w)\/0<=a+(2)*g+(-r)+(-w)):=by clear * - far;omega
  have f26:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have nB:0<=2+tw:=by clear * - tl;omega
  have o2:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have nJ:0<=(-1)+(-2)*(a/2)+(-3)*D+(-8)*(g/8)+(2)*b+(-e)+(4)*g+(-16)*i+(-7)*k+(-4)*r+(-tw)+(13)*v+(3)*w:=by clear * - bad ge;omega
  have nU:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have nH:(0<=(-u)\/0<=(-1)+u):=by clear * -;omega
  have n_:(0<=3+(-w)\/0<=(-4)+w):=by clear * -;omega
  have nF:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by clear * -;omega
  have o0:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have o1:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have nR:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have nC:(0<=(-v)\/0<=(-1)+v):=by clear * -;omega
  have o4:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have o3:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  exact bZ (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/4)) (.leaf (g/8)))) (.branch 6 (.branch 5 (.leaf ((r-e)/2)) (.leaf ((e-u)/4))) (.branch 7 (.leaf (u/2)) (.branch 8 (.leaf a) (.leaf b))))) (.branch 14 (.branch 11 (.branch 10 (.leaf e) (.leaf g)) (.branch 12 (.leaf i) (.branch 13 (.leaf k) (.leaf r)))) (.branch 16 (.branch 15 (.leaf tw) (.leaf u)) (.branch 17 (.leaf v) (.branch 18 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨nB,⟨o2,nJ⟩⟩⟩⟩,⟨⟨⟨nU,nH⟩,⟨n_,⟨nF,o0⟩⟩⟩,⟨⟨o1,nR⟩,⟨nC,⟨o4,o3⟩⟩⟩⟩⟩⟩
 ·have tn:=tn (by omega) (by omega)
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=b:=by clear * - bn;omega
  have f2:0<=(-b)+i:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=r:=by clear * - rn;omega
  have f5:0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so;omega
  have f6:0<=a:=by clear * - an;omega
  have f7:0<=z:=by clear * - zn;omega
  have f8:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f9:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f10:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f11:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f12:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f13:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f14:0<=(-1)+(g/4):=by clear * - ge gd;omega
  have f15:0<=(-z):=by clear * - zz;omega
  have f16:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f17:0<=u:=by clear * - near;omega
  have f18:0<=(-u):=by clear * - near;omega
  have f19:0<=(-1)+n:=by clear * - near;omega
  have f20:(0<=(-a)+(-2)*g+n+r+w\/0<=(-2)*g+i+(2)*n+r):=by clear * - near;omega
  have f21:0<=D+(-g)+i+r:=by clear * - near;omega
  have f22:0<=(-4)*((e+n)/4)+e+tw:=by clear * - tn;omega
  have f23:0<=3+(4)*((e+n)/4)+(-e)+(-n):=by clear * - tn;omega
  have f24:0<=(-1)+(-2)*(a/2)+(-3)*D+(-8)*(g/8)+(2)*b+(-e)+(4)*g+(-16)*i+(-7)*k+(-4)*r+(-tw)+(13)*v+(3)*w:=by clear * - bad ge;omega
  have f25:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have f26:(0<=(-((e+n)/4))\/0<=(-1)+((e+n)/4)):=by clear * -;omega
  have nB:(0<=1+(-w)\/0<=(-2)+w):=by clear * -;omega
  exact c9 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/4)) (.leaf ((e+n)/4)))) (.branch 6 (.branch 5 (.leaf (g/8)) (.leaf a)) (.branch 7 (.leaf b) (.branch 8 (.leaf e) (.leaf g))))) (.branch 13 (.branch 11 (.branch 10 (.leaf i) (.leaf k)) (.branch 12 (.leaf n) (.leaf r))) (.branch 15 (.branch 14 (.leaf tw) (.leaf u)) (.branch 16 (.leaf v) (.branch 17 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,nB⟩⟩⟩⟩⟩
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
  have f11:0<=(-4)*(g/4)+g:=by clear * - gd;omega
  have f12:0<=(4)*(g/4)+(-g):=by clear * - gd;omega
  have f13:0<=(-k)+r+u+(-w)+(-z):=by clear * - ord;omega
  have f14:0<=k+(-r)+(-u)+w+z:=by clear * - ord;omega
  have f15:0<=1+D:=by clear * - lo;omega
  have f16:0<=D+(-2)*(u/2)+u:=by clear * - lo;omega
  have f17:0<=1+(2)*(u/2)+(-u):=by clear * -;omega
  have f18:0<=(-2)*(a/2)+a:=by clear * -;omega
  have f19:0<=1+(2)*(a/2)+(-a):=by clear * -;omega
  have f20:0<=1+(-(g/4))+(2)*(g/8):=by clear * - gd;omega
  have f21:0<=(-4)+g:=by clear * - ge gd;omega
  have f22:0<=(-z):=by clear * - zz;omega
  have f23:0<=e+(-v):=by clear * - ve iv ii en vn;first|omega|(by_contra! tmp;have a0:=ve (by omega);omega)
  have f24:0<=(-a)+(-2)*g+r+w:=by clear * - high;omega
  have f25:0<=a+(2)*g+(-r)+(-w):=by clear * - high;omega
  have f26:0<=i+(2)*r+(-4)*v+(-w):=by clear * - high;omega
  have nB:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - high;omega
  have o2:0<=(-4)*((e-u)/4)+e+(-u):=by clear * -;omega
  have nJ:0<=3+(4)*((e-u)/4)+(-e)+u:=by clear * -;omega
  have nU:0<=2+tw:=by clear * - tl;omega
  have nH:0<=(-4)*((e-u)/4)+e+tw+(-u):=by clear * - tc;omega
  have n_:0<=(-1)+(-2)*(a/2)+(-3)*D+(-8)*(g/8)+(2)*b+(-e)+(4)*g+(-16)*i+(-7)*k+(-4)*r+(-tw)+(13)*v+(3)*w:=by clear * - bad ge;omega
  have nF:(0<=(-1)+(-(a/2))\/0<=(a/2)):=by clear * -;omega
  have o0:(0<=3+(-w)\/0<=(-4)+w):=by clear * -;omega
  have o1:(0<=1+(-u)\/0<=(-2)+u):=by clear * -;omega
  have nR:(0<=(-(u/2))\/0<=(-1)+(u/2)):=by clear * -;omega
  have nC:(0<=2+(-u)\/0<=(-3)+u):=by clear * -;omega
  have o4:(0<=2+(-k)\/0<=(-3)+k):=by clear * -;omega
  have o3:(0<=(-i)\/0<=(-1)+i):=by clear * -;omega
  have ot:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by clear * -;omega
  have o9:(0<=(-e)\/0<=(-1)+e):=by clear * -;omega
  have ob:(0<=(-2)+(-((e-u)/4))\/0<=1+((e-u)/4)):=by clear * -;omega
  have oo:(0<=(-a)\/0<=(-1)+a):=by clear * -;omega
  have os:(0<=1+(-(g/4))\/0<=(-2)+(g/4)):=by clear * -;omega
  have oc:(0<=(-(a/2))\/0<=(-1)+(a/2)):=by clear * -;omega
  have o6:(0<=(-(g/8))\/0<=(-1)+(g/8)):=by clear * -;omega
  have oi:(0<=4+(-((r-e)/2))\/0<=(-5)+((r-e)/2)):=by clear * -;omega
  have ol:(0<=5+(-r)\/0<=(-6)+r):=by clear * -;omega
  have o7:(0<=2+(-(g/4))\/0<=(-3)+(g/4)):=by clear * -;omega
  have o8:(0<=(-5)+(-((e-u)/4))\/0<=4+((e-u)/4)):=by clear * -;omega
  have oj:(0<=(-3)+(2)*(g/4)+(-(u/2))+g+(-r)+v\/0<=2+(-2)*(g/4)+(u/2)+(-g)+r+(-v)):=by clear * -;omega
  have oq:(0<=3+(-(g/4))\/0<=(-4)+(g/4)):=by clear * -;omega
  have o5:(0<=1+(-(g/8))\/0<=(-2)+(g/8)):=by clear * -;omega
  have on:(0<=(-1)+(-D)+(u/2)+(-i)+(-r)+(-u)+(2)*v+w\/0<=D+(-(u/2))+i+r+u+(-2)*v+(-w)):=by clear * -;omega
  have og:(0<=(-1)+(-D)\/0<=D):=by clear * -;omega
  exact cg (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (a/2)) (.leaf D)) (.branch 3 (.leaf (g/4)) (.leaf (g/8)))) (.branch 6 (.branch 5 (.leaf ((r-e)/2)) (.leaf ((e-u)/4))) (.branch 7 (.leaf (u/2)) (.branch 8 (.leaf a) (.leaf b))))) (.branch 14 (.branch 11 (.branch 10 (.leaf e) (.leaf g)) (.branch 12 (.leaf i) (.branch 13 (.leaf k) (.leaf r)))) (.branch 16 (.branch 15 (.leaf tw) (.leaf u)) (.branch 17 (.leaf v) (.branch 18 (.leaf w) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,nB⟩⟩⟩⟩⟩,⟨⟨⟨⟨o2,⟨nJ,nU⟩⟩,⟨⟨nH,n_⟩,⟨nF,o0⟩⟩⟩,⟨⟨o1,⟨nR,nC⟩⟩,⟨⟨o4,o3⟩,⟨ot,o9⟩⟩⟩⟩,⟨⟨⟨ob,⟨oo,os⟩⟩,⟨⟨oc,o6⟩,⟨oi,ol⟩⟩⟩,⟨⟨o7,⟨o8,oj⟩⟩,⟨⟨oq,o5⟩,⟨on,og⟩⟩⟩⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.T60
