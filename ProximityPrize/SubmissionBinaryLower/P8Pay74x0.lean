import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open Lean (RArray)
open Int.Internal.Linear
private abbrev pZB {α : Type} := @RArray.branch α
private abbrev pZL {α : Type} := @RArray.leaf α
private abbrev pZV := Expr.var
private abbrev pZK := Expr.num
private abbrev pZM := Expr.mulL
private abbrev pZA := Expr.add
private abbrev pZS := Expr.sub
private abbrev pZN := Expr.neg
private abbrev pZF := Formula.le
private abbrev pZT := Formula.lt
private abbrev pZO := Formula.alt
private abbrev pZP := Formula.both
private abbrev pZQ := Formula.le (.num 0)
private abbrev pZH (e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private abbrev pZC (t:ℤ) (i:ℕ) := Expr.mulL t (.var i)
private abbrev pZD (i:ℕ) := Expr.neg (.var i)
private abbrev nPT:=pZV 10
private abbrev nP6:=pZL (pZQ nPT)
private abbrev nPV:=pZD 7
private abbrev nPAp:=pZL (pZQ (pZA nPV nPT))
private abbrev nPF:=pZK 1
private abbrev nPH:=pZD 8
private abbrev nPAG:=pZL (pZQ (pZA nPF nPH))
private abbrev nP7:=pZC (-2) 3
private abbrev nPB:=pZV 12
private abbrev nPC1:=pZL (pZQ (pZA (pZA nP7 nPH) nPB))
private abbrev nPx:=pZC (2) 3
private abbrev nPI:=pZV 8
private abbrev nPG:=pZD 12
private abbrev nPC2:=pZL (pZQ (pZA (pZA nPx nPI) nPG))
private abbrev nPAq:=pZL (pZQ nPB)
private abbrev nPD:=pZV 11
private abbrev nPC3:=pZL (pZQ (pZA nPT nPD))
private abbrev nPu:=pZC (2) 11
private abbrev nPB9:=pZA (pZA nPV (pZC (3) 10)) nPu
private abbrev nPBB:=pZC (-4) 14
private abbrev nPN:=pZD 15
private abbrev nPBb:=pZL (pZQ (pZA (pZA nPB9 nPBB) nPN))
private abbrev nPe:=pZV 6
private abbrev nP1:=pZL (pZQ nPe)
private abbrev nPAT:=pZC (-4) 5
private abbrev nPR:=pZV 16
private abbrev nPJ:=pZD 16
private abbrev nPK:=pZD 11
private abbrev nPC:=pZV 13
private abbrev nPBc:=pZL (pZQ (pZA (pZA (pZA (pZA nPK nPB) nPC) nPN) nPJ))
private abbrev nPO:=pZD 13
private abbrev nPP:=pZV 15
private abbrev nPBd:=pZL (pZQ (pZA (pZA (pZA (pZA nPD nPG) nPO) nPP) nPR))
private abbrev nPZ:=pZV 1
private abbrev nPAU:=pZC (-2) 4
private abbrev nPAH:=pZC (2) 4
private abbrev nPAr:=pZA nPF (pZC (2) 0)
private abbrev nPi:=pZD 6
private abbrev nP8:=pZL (pZQ (pZA nPAr nPi))
private abbrev nPQ:=pZD 9
private abbrev nPE:=pZV 9
private abbrev nP9:=pZL (pZQ nPE)
private abbrev nPAV:=pZQ nPQ
private abbrev nPCA:=pZA nPT nPB
private abbrev nPA:=pZN nPF
private abbrev nPAA:=pZA nPA (pZC (-2) 0)
private abbrev nPBe:=pZC (-16) 2
private abbrev nPAW:=pZC (3) 9
private abbrev nPBC:=pZA nPA (pZD 0)
private abbrev nPk:=pZV 0
private abbrev nPf:=pZL (pZO (pZQ nPBC) (pZQ nPk))
private abbrev nPBf:=pZO (pZQ (pZA nPA (pZD 2))) (pZQ (pZV 2))
private abbrev nPo:=pZD 3
private abbrev nPCB:=pZA nPA nPo
private abbrev nPg:=pZV 3
private abbrev nPAs:=pZL (pZO (pZQ nPCB) (pZQ nPg))
private abbrev nPp:=pZD 1
private abbrev nPCC:=pZA nPA nPp
private abbrev nPBD:=pZL (pZO (pZQ nPCC) (pZQ nPZ))
private abbrev nPBg:=pZQ (pZA nPA nPD)
private abbrev nPAI:=pZL (pZO (pZQ nPK) nPBg)
private abbrev nPa:=pZV 4
private abbrev nPAJ:=pZC (-2) 5
private abbrev nPW:=pZD 4
private abbrev nPAt:=pZA nPA nPW
private abbrev nPAK:=pZC (2) 5
private abbrev nPb:=pZV 7
private abbrev nPv:=pZL (pZQ nPb)
private abbrev nPBE:=pZB 1 nP6 nPv
private abbrev nPL:=pZV 14
private abbrev nPAX:=pZL (pZQ nPL)
private abbrev nPBh:=pZL (pZQ (pZA (pZA nPAU nPH) nPB))
private abbrev nPBi:=pZL (pZQ (pZA (pZA nPAH nPI) nPG))
private abbrev nPAL:=pZL (pZQ nPR)
private abbrev nPBF:=pZC (4) 2
private abbrev nPC4:=pZL (pZQ (pZA nPBF nPQ))
private abbrev nPC5:=pZA (pZA nPZ nPAJ) nPC
private abbrev nPCD:=pZL (pZQ (pZA (pZA nPF nPAK) nPO))
private abbrev nPBj:=pZA nPF (pZD 2)
private abbrev nPAu:=pZL (pZQ (pZA nPBj nPx))
private abbrev nPq:=pZK 4
private abbrev nPm:=pZN nPq
private abbrev nPAY:=pZL (pZQ (pZA nPm nPE))
private abbrev nPCE:=pZA nPA (pZV 2)
private abbrev nPAv:=pZL (pZQ nPCE)
private abbrev nPBG:=pZL (pZQ nPJ)
private abbrev nPC6:=pZL (pZQ (pZA nPQ nPB))
private abbrev nPAM:=pZC (-2) 9
private abbrev nPAB:=pZC (2) 9
private abbrev nPBk:=pZA (pZA nPe nPAB) nPG
private abbrev nPC7:=pZA (pZA nPAA (pZC (-2) 1)) (pZC (-16) 3)
private abbrev nPC8:=pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPC7 (pZC (7) 7)) nPI) nPAW) (pZC (-25) 10)) (pZC (-12) 11)) (pZC (-3) 12)) (pZC (18) 14)) (pZC (6) 15)
private abbrev nPU:=pZK 2
private abbrev nPS:=pZN nPU
private abbrev nPAZ:=pZL (pZO (pZQ (pZA nPF nPW)) (pZQ (pZA nPS nPa)))
private abbrev nPX:=pZK 3
private abbrev nPCF:=pZO (pZQ (pZA nPX nPN)) (pZQ (pZA nPm nPP))
private abbrev nPBl:=pZA nPS nPC
private abbrev nPc:=pZD 5
private abbrev nPh:=pZV 5
private abbrev nPAN:=pZL (pZO (pZQ nPc) (pZQ (pZA nPA nPh)))
private abbrev nPd:=pZN nPX
private abbrev nPBm:=pZO (pZQ (pZA nPU nPK)) (pZQ (pZA nPd nPD))
private abbrev nPBn:=pZQ (pZA nPS (pZV 2))
private abbrev nPAO:=pZL (pZO (pZQ nPBj) nPBn)
private abbrev nPBo:=pZO (pZQ (pZD 0)) (pZQ (pZA nPA nPk))
private abbrev nPCG:=pZB 1 nP9 nP1
private abbrev nPBp:=pZL (pZQ (pZA nPi nPE))
private abbrev nPC9:=pZB 2 nPCG (pZB 3 nPBp nPAX)
private abbrev nPBq:=pZA nPF nPV
private abbrev nPDA:=pZA (pZA nPAU nPV) nPB
private abbrev nPDB:=pZB 7 (pZL (pZQ (pZA (pZA nPAH nPb) nPG))) nPAq
private abbrev nP2:=pZC (2) 10
private abbrev nPDC:=pZA (pZA nPi nPAW) nP2
private abbrev nPDD:=pZA (pZA nPDC nPBB) nPN
private abbrev nPBH:=pZL (pZQ nPh)
private abbrev nPCH:=pZL (pZQ (pZA nPBF nPH))
private abbrev nPY:=pZD 10
private abbrev nPCI:=pZL (pZQ (pZA (pZA (pZA (pZA nPY nPB) nPC) nPN) nPJ))
private abbrev nPCJ:=pZL (pZQ (pZA (pZA (pZA (pZA nPT nPG) nPO) nPP) nPR))
private abbrev nPCK:=pZL (pZQ (pZA nPAr nPc))
private abbrev nPCL:=pZL (pZQ (pZA nPm nPI))
private abbrev nPy:=pZL (pZQ nPC)
private abbrev nPAw:=pZQ nPO
private abbrev nP3:=pZC (-2) 8
private abbrev nPDE:=pZA (pZA nPc nP3) nPD
private abbrev nPDF:=pZO (pZQ (pZA (pZA nPDE nPB) nPP)) (pZQ (pZA (pZA (pZA nP3 nPE) nPu) nPB))
private abbrev nPDG:=pZL (pZQ (pZA (pZA (pZA nPZ nPH) nPE) nPB))
private abbrev nPs:=pZN (pZK 5)
private abbrev nPCM:=pZQ (pZA nPs nPI)
private abbrev nPBr:=pZQ (pZA nPA nPR)
private abbrev nPCN:=pZQ (pZA nPA nPJ)
private abbrev nPCO:=pZQ (pZA nPX nPK)
private abbrev nPAa:=pZN (pZK 6)
private abbrev nPDH:=pZL (pZO (pZQ (pZA nPX nPH)) (pZO nPCM (pZO nPBr (pZO nPCN (pZO nPCO (pZQ (pZA nPAa nPZ)))))))
private abbrev nPBs:=pZA nPS nPZ
private abbrev nPDI:=pZO (pZQ (pZA nPX nPH)) (pZO nPCM (pZO nPBr (pZO nPCN (pZQ nPBs))))
private abbrev nPAb:=pZC (3) 8
private abbrev nPAc:=pZL (pZO nPAV (pZQ (pZA nPA nPE)))
private abbrev nPAx:=pZQ nPa
private abbrev nPBt:=pZO (pZQ nPAt) nPAx
private abbrev nPBI:=pZQ (pZA nPA nPT)
private abbrev nPBu:=pZO (pZQ nPY) nPBI
private abbrev nPDJ:=pZO (pZQ (pZA nPF nPN)) (pZQ (pZA nPS nPP))
private abbrev nPM:=pZD 14
private abbrev nPCP:=pZQ (pZA nPA nPL)
private abbrev nPBJ:=pZL (pZO (pZQ nPM) nPCP)
private abbrev nPBv:=pZA nPF nPY
private abbrev nPDK:=pZL (pZQ (pZA nPBv nPM))
private abbrev nPAd:=pZL (pZQ nPI)
private abbrev nPCQ:=pZB 6 nPAd nPAG
private abbrev nPCR:=pZA nPi nPAM
private abbrev nPBw:=pZA nPCR nPB
private abbrev nP4:=pZC (2) 12
private abbrev nPAy:=pZC (4) 9
private abbrev nPDL:=pZA (pZA nPU nP3) nPAy
private abbrev nPDM:=pZA (pZA nPDL (pZC (5) 10)) (pZC (4) 12)
private abbrev nPDN:=pZO (pZQ (pZA nPq nPG)) (pZQ (pZA nPs nPB))
private abbrev nPCS:=pZQ (pZA nPU nPG)
private abbrev nPAz:=pZL (pZO nPCS (pZQ (pZA nPd nPB)))
private abbrev nPDO:=pZO (pZQ (pZA nPq nPQ)) (pZQ (pZA nPs nPE))
private abbrev nPAe:=pZC (-2) 10
private abbrev nPAf:=pZL (pZO (pZQ nPo) (pZQ (pZA nPA nPg)))
private abbrev nPAP:=pZL (pZQ nPD)
private abbrev nPCT:=pZL (pZQ (pZA nPV nPD))
private abbrev nPz:=pZL (pZQ nPP)
private abbrev nPBK:=pZA nPF nPK
private abbrev nPBx:=pZL (pZQ (pZA nPBK nPN))
private abbrev nPAg:=pZC (-2) 2
private abbrev nPAh:=pZC (2) 2
private abbrev nPDP:=pZL (pZQ (pZA nPD nPB))
private abbrev nPAC:=pZC (-4) 15
private abbrev nPCU:=pZL (pZQ (pZA (pZA (pZA (pZA nPV (pZC (3) 11)) nP4) nPAC) nPJ))
private abbrev nPj:=pZV 17
private abbrev nPl:=pZD 17
private abbrev nPBy:=pZL (pZQ (pZA (pZA (pZA (pZA nPG nPC) nPL) nPJ) nPl))
private abbrev nPBz:=pZL (pZQ (pZA (pZA (pZA (pZA nPB nPO) nPM) nPR) nPj))
private abbrev nPBL:=pZC (-2) 16
private abbrev nPAQ:=pZQ nPN
private abbrev nPBM:=pZC (-4) 3
private abbrev nPBN:=pZC (4) 3
private abbrev nPCV:=pZL (pZQ (pZA nPU nPT))
private abbrev nPB0:=pZC (-5) 13
private abbrev nPA0:=pZC (4) 16
private abbrev nPDQ:=pZO (pZQ (pZA nPU nPO)) (pZQ (pZA nPd nPC))
private abbrev nPB1:=pZA nPA nPZ
private abbrev nPA1:=pZC (-2) 11
private abbrev nPB2:=pZC (-2) 12
private abbrev nPAR:=pZC (2) 15
private abbrev nPA2:=pZC (-2) 15
private abbrev nPBO:=pZA nPS nPg
private abbrev nPCW:=pZA nPF nPo
private abbrev nPCX:=pZA nPF nPG
private abbrev nPCY:=pZO (pZQ nPCX) (pZQ (pZA nPS nPB))
private abbrev nPAD:=pZL (pZO (pZQ nPH) (pZQ (pZA nPA nPI)))
private abbrev nPBP:=pZL (pZO nPAQ (pZQ (pZA nPA nPP)))
private abbrev nPA3:=pZA nPF nPp
private abbrev nPDR:=pZL (pZQ (pZA (pZA nP7 nPH) nPC))
private abbrev nPDS:=pZL (pZQ (pZA (pZA nPx nPI) nPO))
private abbrev nPBQ:=pZL (pZQ nPj)
private abbrev nPCZ:=pZL (pZQ (pZA (pZC (-4) 1) nPE))
private abbrev nPBR:=pZC (4) 1
private abbrev nPBS:=pZL (pZQ (pZA nPBR nPQ))
private abbrev nPDT:=pZB 12 (pZB 11 nP1 nPBQ) (pZB 13 nPCZ nPBS)
private abbrev nPCa:=pZL (pZQ (pZA nPAT nPL))
private abbrev nPCb:=pZA nPX (pZC (4) 5)
private abbrev nPCc:=pZL (pZQ (pZA nPCb nPM))
private abbrev nPAi:=pZL (pZQ (pZA nPA3 nPAh))
private abbrev nPDU:=pZA (pZA nPq (pZC (-4) 8)) (pZC (8) 9)
private abbrev nPAj:=pZL (pZQ nPB1)
private abbrev nPA4:=pZL (pZQ nPl)
private abbrev nPB3:=pZL (pZQ (pZA nPI nPN))
private abbrev nPDV:=pZL (pZQ (pZA (pZA (pZC (-4) 4) nPI) nPM))
private abbrev nPDW:=pZA (pZA nPF (pZC (4) 4)) nPH
private abbrev nPDX:=pZL (pZQ (pZA nPDW nPL))
private abbrev nPDY:=pZO (pZQ (pZA (pZA nPA nPAT) nPL)) (pZQ (pZA nPF nPT))
private abbrev nPDZ:=pZO (pZQ (pZA nPX nPQ)) (pZO (pZQ (pZA nPs nPE)) (pZO (pZQ nPM) (pZO (pZQ (pZA (pZC (4) 5) nPM)) (pZO (pZQ (pZA (pZA nPS nPAT) nPL)) (pZQ nPT)))))
private abbrev nPDa:=pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAA nPBe) (pZC (7) 7)) nPAb) nPAy) (pZC (-6) 10)) (pZC (-24) 11)) (pZC (-8) 12)) nPB0) (pZC (16) 15)) nPA0))
private abbrev nPBT:=pZL (pZO (pZQ nPA3) (pZQ nPBs))
private abbrev nPDb:=pZO (pZQ (pZA nPU nPo)) (pZQ (pZA nPd nPg))
private abbrev nPCd:=pZA nPA nPa
private abbrev nPAk:=pZL (pZO (pZQ nPW) (pZQ nPCd))
private abbrev nPDc:=pZO (pZQ (pZA nPX nPJ)) (pZQ (pZA nPm nPR))
private abbrev nPBU:=pZL (pZO (pZQ (pZA nPA nPc)) (pZQ nPh))
private abbrev nPDd:=pZO (pZQ (pZA (pZA nPa nPh) nPH)) (pZQ (pZA (pZA nPAt nPc) nPI))
private abbrev nPAS:=pZN (pZK 7)
private abbrev nPA5:=pZL (pZO (pZQ nPCW) (pZQ nPBO))
private abbrev nPDe:=pZO (pZQ (pZA (pZK 6) nPM)) (pZQ (pZA nPAS nPL))
private abbrev nPB4:=pZO (pZQ (pZA nPF nPc)) (pZQ (pZA nPS nPh))
private abbrev nPA6:=pZQ (pZA nPF nPi)
private abbrev nPDf:=pZL (pZQ (pZA nPAr nPW))
private abbrev nPA7:=pZC (-2) 7
private abbrev nPBV:=pZC (4) 7
private abbrev nPA8:=pZC (4) 15
private abbrev nPCe:=pZA nPm nPB
private abbrev nPDg:=pZO (pZQ (pZA nPX nPG)) (pZQ nPCe)
private abbrev nPDh:=pZO (pZQ nPBv) (pZQ (pZA nPS nPT))
private abbrev nPCf:=pZQ (pZA nPA nPe)
private abbrev nPAl:=pZL (pZO (pZQ nPi) nPCf)
private abbrev nPAm:=pZC (2) 13
private abbrev nPDi:=pZL (pZQ (pZA (pZA (pZA nPD nPAm) nPAC) nPJ))
private abbrev nPDj:=pZL (pZO (pZQ (pZD 2)) (pZQ nPCE))
private abbrev nPCg:=pZO (pZQ (pZA nPX nPc)) (pZQ (pZA nPm nPh))
private abbrev nPA9:=pZC (-2) 13
private abbrev nPBW:=pZN (pZK 13)
private abbrev nPDk:=pZL (pZO nPA6 (pZQ (pZA nPS nPe)))
private abbrev nPCh:=pZL (pZQ (pZA nPH nPD))
private abbrev nPCi:=pZA nPF nPQ
private abbrev nPBX:=pZQ nPCi
private abbrev nPDl:=pZA (pZA nPAU nPQ) nPC
private abbrev nPDm:=pZA (pZA nPAH nPE) nPO
private abbrev nPDn:=pZA (pZA nPH (pZC (3) 11)) nP4
private abbrev nPB5:=pZC (-4) 16
private abbrev nPn:=pZV 18
private abbrev nPr:=pZD 18
private abbrev nPCj:=pZL (pZQ (pZA nPAr nPV))
private abbrev nPCk:=pZL (pZQ (pZA nPA3 nPx))
private abbrev nPDo:=pZL (pZQ (pZA nPU nPL))
private abbrev nPB6:=pZQ (pZA nPA nPY)
private abbrev nPDp:=pZA (pZA nPAA (pZD 2)) (pZC (-16) 3)
private abbrev nPCl:=pZA nPA nPM
private abbrev nPDq:=pZO (pZQ nPG) (pZQ (pZA nPA nPB))
private abbrev nPBA:=pZC (-4) 11
private abbrev nPBY:=pZC (4) 11
private abbrev nPAn:=pZC (2) 8
private abbrev nPCm:=pZO (pZQ nPJ) nPBr
private abbrev nPCn:=pZA nPS nPj
private abbrev nPDr:=pZO (pZQ (pZA nPF nPl)) (pZQ nPCn)
private abbrev nPDs:=pZL (pZQ (pZA nPBv nPN))
private abbrev nPDt:=pZA (pZA nPB9 nPAC) nPJ
private abbrev nPDu:=pZL (pZQ (pZA (pZA (pZA (pZA nPK nPB) nPL) nPJ) nPl))
private abbrev nPDv:=pZL (pZQ (pZA (pZA (pZA (pZA nPD nPG) nPM) nPR) nPj))
private abbrev nPCo:=pZA nPCA nPJ
private abbrev nPDw:=pZA (pZA nPCb nPH) nPL
private abbrev nPB7:=pZL (pZQ (pZA nPU nPC))
private abbrev nPDx:=pZL (pZQ (pZA (pZA (pZA nPAT nPI) nPC) nPM))
private abbrev nPCp:=pZL (pZQ (pZA (pZV 2) nPT))
private abbrev nPDy:=pZO nPCS (pZO (pZQ nPH) (pZO (pZQ (pZA nPS nPI)) (pZO (pZQ (pZA nPS nPe)) (pZO (pZO nPBI nPB6) nPBn))))
private abbrev nPDz:=pZO (pZQ (pZA nPA nPH)) (pZO (pZQ (pZA nPA nPI)) (pZO nPB6 (pZO nPBI (pZO nPA6 (pZO (pZQ (pZA nPd nPe)) nPBn)))))
private abbrev nPD0:=pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDp (pZC (6) 7)) nPAb) nPAB) (pZC (-21) 10)) (pZC (-6) 11)) (pZC (-5) 12)) nPA9) (pZC (16) 15)) (pZC (5) 16))
private abbrev nPD1:=pZO nPCO (pZQ (pZA nPm nPD))
private abbrev nPD2:=pZO (pZQ (pZA nPS nPc)) (pZQ (pZA nPF nPh))
private abbrev nPCq:=pZA nPF nPk
private abbrev nPD3:=pZO (pZQ nPBK) (pZQ (pZA nPS nPD))
private abbrev nPAo:=pZL (pZO (pZQ nPV) (pZQ (pZA nPA nPb)))
private abbrev nPB8:=pZA nPA nPi
private abbrev nPD4:=pZO (pZQ (pZA nPU nPp)) (pZQ (pZA nPd nPZ))
private abbrev nPCr:=pZL (pZQ (pZA nPF nPZ))
private abbrev nPCs:=pZA (pZA nPA (pZC (-4) 0)) (pZC (-4) 1)
private abbrev nPD5:=pZL (pZQ (pZA nPCi nPO))
private abbrev nPD6:=pZA (pZA nPDC (pZC (-4) 13)) nPM
private abbrev nPD7:=pZA (pZA (pZA (pZA nPY nPD) nPB) nPM) nPN
private abbrev nPD8:=pZA (pZA (pZA (pZA nPT nPK) nPG) nPL) nPP
private abbrev nPD9:=pZL (pZQ (pZA (pZA nPF nPAH) nPG))
private abbrev nPEA:=pZL (pZQ (pZA nPb nPO))
private abbrev nPEB:=pZA (pZA (pZA (pZA (pZA nPCs (pZC (-24) 3)) (pZC (6) 6)) (pZC (-6) 7)) (pZC (6) 8)) (pZC (-19) 9)
private abbrev nPEC:=pZL (pZQ (pZA nPBF nPY))
private abbrev nPBZ:=pZC (-2) 6
private abbrev nPCt:=pZA nPm nPT
private abbrev nPED:=pZA (pZA (pZA nPA nPBN) nPE) nPY
private abbrev nPEE:=pZA (pZA nPBM nPQ) nPT
private abbrev nPCu:=pZL (pZQ nPCq)
private abbrev nPEF:=pZA (pZA nPH nPE) nPT
private abbrev nPCv:=pZA (pZA nPA (pZC (-41) 0)) nPBe
private abbrev nPEG:=pZL (pZQ (pZA nPBq nPK))
private abbrev nPEH:=pZA (pZA (pZA (pZA nPW (pZC (3) 7)) nPAn) nPBA) nPG
private abbrev nPEI:=pZL (pZQ (pZA nPBR nPi))
private abbrev nPEJ:=pZA (pZA nPEF nPG) nPO
private abbrev nPEK:=pZA (pZA (pZA (pZA nPI nPQ) nPY) nPB) nPC
private abbrev nPCw:=pZA nPm nPe
private abbrev nPEL:=pZL (pZQ (pZA nPh nPK))
private abbrev nPEM:=pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCv (pZC (-3) 4)) (pZC (-15) 5)) (pZC (41) 6)) (pZC (-100) 7)) (pZC (-41) 8)) (pZC (-41) 9)) (pZC (100) 11)) (pZC (11) 12)) (pZC (-85) 13))
private abbrev nPEN:=pZL (pZO nPAw (pZQ (pZA nPA nPC)))
private abbrev nPEO:=pZO (pZQ (pZA nPF (pZD 0))) (pZQ (pZA nPS nPk))
private abbrev nPCx:=pZO (pZQ (pZA nPU nPH)) (pZQ (pZA nPd nPI))
private abbrev nPEP:=pZO (pZQ (pZA nPU (pZD 2))) (pZQ (pZA nPd (pZV 2)))
private abbrev nPAE:=pZV 20
private abbrev nPt:=pZD 20
private abbrev nPw:=pZD 21
private abbrev nPAF:=pZV 19
private abbrev nP0:=pZD 19
private abbrev nP5:=pZV 21
private abbrev nPBa:=pZC (-4) 7
private abbrev nPCy:=pZL (pZQ (pZA nPBj nPAH))
private abbrev nPCz:=pZA (pZA (pZA nPA (pZC (-8) 0)) nPp) nPo
private abbrev nPEQ:=pZL (pZQ (pZA nPY nPL))
private abbrev nPER:=pZL (pZQ (pZA (pZA nPF nPM) nP0))
private abbrev nPES:=pZA (pZA nPAJ nPK) nPR
private abbrev nPET:=pZA (pZA nPAK nPD) nPJ
private abbrev nPEU:=pZA (pZA (pZA (pZA nPY (pZC (3) 14)) nPAR) (pZC (-4) 19)) nPt
private abbrev nPEV:=pZQ (pZA (pZC (-4) 2) nPB)
private abbrev nPEW:=pZL (pZQ (pZA nPBF nPG))
private abbrev nPEX:=pZA (pZA (pZA (pZA nPN nPR) nPn) nPt) nPw
private abbrev nPEY:=pZA (pZA (pZA (pZA nPP nPJ) nPr) nPAE) nP5
private abbrev nPEZ:=pZL (pZQ (pZA (pZA nPZ nP3) nPn))
private abbrev nPEa:=pZL (pZQ (pZA (pZA nPF nPAn) nPr))
private abbrev nPEb:=pZL (pZQ (pZA nPAr nPQ))
private abbrev nPEc:=pZL (pZQ (pZA nPBa nPn))
private abbrev nPEd:=pZL (pZQ (pZA (pZA nPX nPBV) nPr))
private abbrev nPC0:=pZA (pZA nPL nPR) nPt
private abbrev nPEe:=pZL (pZQ (pZA nPD nP0))
private abbrev nPEf:=pZA (pZA nPQ nPB2) nPR
private abbrev nPEg:=pZA (pZA nPE nP4) nPJ
private abbrev nPEh:=pZA (pZA (pZA nPX (pZC (4) 6)) nPK) nPn
private abbrev nPEi:=pZL (pZQ (pZA nPU nPj))
private abbrev nPEj:=pZL (pZQ (pZA (pZA (pZA (pZC (-4) 6) nPD) nPj) nPr))
private abbrev nPEk:=pZL (pZO (pZQ (pZA nPX nPG)) (pZO (pZQ (pZA nPs nPB)) (pZO (pZQ nPr) (pZO (pZQ (pZA nPBV nPr)) (pZO (pZQ (pZA (pZA nPS nPBa) nPn)) (pZQ nPC))))))
private abbrev nPEl:=pZL (pZO (pZQ nP0) nPBX)
private abbrev nPEm:=pZL (pZQ (pZA nPg nPL))
private abbrev nPEn:=pZO (pZQ (pZA nPA nPK)) (pZO nPBg (pZO (pZQ nPCl) (pZO nPCP (pZO nPBX (pZO (pZQ (pZA nPd nPE)) (pZQ nPBO))))))
private abbrev nPEo:=pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCz (pZC (-64) 4)) (pZC (14) 10)) nPD) (pZC (9) 12)) (pZC (-3) 13)) (pZC (-66) 14)) (pZC (-19) 15)) (pZC (-21) 16)) (pZC (-6) 17)) (pZC (52) 19)) (pZC (17) 20)
private abbrev nPEp:=pZO (pZQ (pZA nPS nPi)) (pZQ (pZA nPF nPe))
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 28000000
set_option maxRecDepth 18000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugQ
variable {i b v k r e w g a z u n D c h y ht tw M cr height mark pure out ch fer sy:ℤ}
private def tblf2waA:=pZB 13 (pZB 6 (pZB 3 (pZB 1 nP6 (pZB 2 nPAp nPAG)) (pZB 4 nPC1 (pZB 5 nPC2 nPAq))) (pZB 9 (pZB 7 nPC3 (pZB 8 nPBb nP1)) (pZB 11 (pZB 10 (pZL (pZQ (pZA nPAT nPR))) (pZL (pZQ (pZA (pZC (4) 5) nPJ)))) (pZB 12 nPBc nPBd)))) (pZB 20 (pZB 16 (pZB 14 (pZL (pZQ (pZA (pZA nPZ nPAU) nPC))) (pZB 15 (pZL (pZQ (pZA (pZA nPF nPAH) nPO))) nP8)) (pZB 18 (pZB 17 (pZL (pZQ (pZA (pZA (pZK 7) (pZC (8) 2)) nPQ))) nP9) (pZB 19 (pZL nPAV) (pZL (pZQ (pZA nPCA nPN)))))) (pZB 23 (pZB 21 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAA (pZC (-2) 1)) nPBe) (pZC (7) 7)) nPI) nPAW) (pZC (-25) 10)) (pZC (-12) 11)) (pZC (-3) 12)) (pZC (18) 14)) (pZC (6) 15)))) (pZB 22 nPf (pZL nPBf))) (pZB 25 (pZB 24 nPAs nPBD) (pZB 26 nPAI (pZL (pZO (pZQ (pZA nPa nPAJ)) (pZQ (pZA nPAt nPAK))))))))
private theorem certf2waA (c:Int.Internal.Linear.Context) (h:present c tblf2waA) : False :=
 sumFalse c tblf2waA
  (WD 21 (jI 132227 0x54c8) (WD 22 (jI 398723 0x790010) (WD 23 (jI 131716 0x408e0a) (WD 24 (WD 25 (WD 26 (jI 656016 0x7440a067c1812214026e1cba4204291) (jI 664208 0x1763f3092c01e6998c51110292444)) (jI 664462 0xb387e304202de1aa2414490e8)) (jI 664205 0x318fcc220580ad10b0292444)))))
  h (by decide +kernel)
private def tblf2waB:=pZB 16 (pZB 8 (pZB 4 (pZB 2 nPBE (pZB 3 nPAp nPAX)) (pZB 6 (pZB 5 nPAG nPBh) (pZB 7 nPBi nPBb))) (pZB 12 (pZB 10 (pZB 9 nP1 nPAL) (pZB 11 nPC4 nPBc)) (pZB 14 (pZB 13 nPBd (pZL (pZQ nPC5))) (pZB 15 nPCD nP8)))) (pZB 24 (pZB 20 (pZB 18 (pZB 17 nPAu nPAY) (pZB 19 nPAv nPBG)) (pZB 22 (pZB 21 nPC6 (pZL (pZO (pZQ (pZA (pZC (-5) 9) (pZC (4) 12))) (pZQ (pZA (pZA nPAM nPB) nPP))))) (pZB 23 (pZL (pZO (pZQ (pZA nPCA nPN)) (pZQ (pZA nPBk nPN)))) (pZL (pZQ nPC8))))) (pZB 28 (pZB 26 (pZB 25 nPf nPAZ) (pZB 27 (pZL nPCF) (pZL (pZO (pZQ (pZA nPF nPO)) (pZQ nPBl))))) (pZB 30 (pZB 29 nPAN (pZL nPBm)) (pZB 31 nPAO (pZL nPBo)))))
private theorem certf2waB (c:Int.Internal.Linear.Context) (h:present c tblf2waB) : False :=
 sumFalse c tblf2waB
  (WD 21 (WD 24 (jI 132227 0x60c8) (jI 668301 0x70ca5f887ef1c017be62f19bc)) (WD 25 (jI 132229 0x1412824) (WD 24 (jI 132227 0x60c8) (WD 26 (jI 397967 0x11103003d4f62aad1b06c) (WD 27 (jI 799377 0x1461c70c9004dfbc734714b5598e028c) (WD 28 (jI 132227 0x418e) (WD 29 (jI 529041 0xb0f4411c928fa269e8ed00) (WD 30 (WD 22 (jI 533391 0x305bc304210fe70c92a25249e8) (WD 31 (jI 664464 0x8605bc5084d6f8830c89489489318) (jI 397966 0x1005e4a5df628ad1b06c))) (jI 394124 0xf48093e4836a028068)))))))))
  h (by decide +kernel)
private def tblf2waT:=pZB 17 (pZB 8 (pZB 4 nPC9 (pZB 6 (pZB 5 (pZL (pZQ nPBq)) (pZL (pZQ nPDA))) nPDB)) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ nPDD)) nPBH) (pZB 11 nPAL nPCH)) (pZB 14 (pZB 13 nPCI nPCJ) (pZB 15 nPCK (pZB 16 nPAu nPCL))))) (pZB 25 (pZB 21 (pZB 19 (pZB 18 nPAv nPBG) (pZB 20 nPy (pZL nPAw))) (pZB 23 (pZB 22 (pZL nPDF) nPDG) (pZB 24 nPDH (pZL nPDI)))) (pZB 29 (pZB 27 (pZB 26 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPC7 (pZC (7) 6)) nPb) nPAb) (pZC (-25) 9)) (pZC (-12) 10)) (pZC (-3) 12)) (pZC (18) 14)) (pZC (6) 15)))) nPf) (pZB 28 nPAc (pZL nPBt))) (pZB 31 (pZB 30 nPAO nPAZ) (pZB 32 (pZL nPBu) (pZB 33 (pZL nPDJ) nPBJ)))))
private def bKA:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 1
private theorem certf2waT (c:Int.Internal.Linear.Context) (h:present c tblf2waT) : False :=
 sumFalse c tblf2waT
  (bKA 0xa972e5cb973a68e071180adec5683602e00184e3019fd000440020584037db224008120c0bf68e07260600ff803d6b246c1b00184a341dfd000440020584037db224008120c0bf78d09c05473ec5683602e00184e3019f6c89002048302fda3628806101f807eb60b02006138d06bdf3060c183a89fac10c166093ea1862d149e8008238f087e040b9e4c0833a8faa1428a2c8c18c00519c7847f097a018408a3dcad842a00184e341af46070dc80021a1ea10a84d30800a138f083e0c2050067830824019d21422e090008121c10f830820019d3da4200a884c840100e2c15f6c89002048302fe0ba05006782e824019dd3470388c056f62b41b017000c27180cfe8002200102c201bed912004090605f9a9658020241819f05d040033ae60b972e70b9a3a1c4602b7b15a0d80b8006138c067c7260600ff803d6b246c1b00184a341df6c89002048302fd83060d241024206014f027a5090508082d0298115e00310e442bf6c89002048302fe0c2050067830824019e0150809840527882409821c1eb810c31460030ce442afd000440020584037e0ba05006782e824019da3874388c056f62b41b017000c27180cf9a9658020241819fa000880040b0806fb6448010241817f061040033c1741000ce55)
  h (by decide +kernel)
private def tblf2waL:=pZB 20 (pZB 10 (pZB 5 (pZB 2 nPBE (pZB 3 nPAp (pZB 4 nPAX nPDK))) (pZB 7 nPCQ (pZB 8 nPBh (pZB 9 nPBi nPBb)))) (pZB 15 (pZB 12 (pZB 11 nP1 nPAL) (pZB 13 nPC4 (pZB 14 nPBc nPBd))) (pZB 17 (pZB 16 (pZL (pZQ nPC5)) nPCD) (pZB 18 nP8 (pZB 19 nPAu nPAY))))) (pZB 30 (pZB 25 (pZB 22 (pZB 21 nPBG (pZL (pZQ (pZA nPBw nPP)))) (pZB 23 (pZL (pZQ (pZA nPBk nPN))) (pZB 24 (pZL (pZQ (pZA (pZA (pZA nPT nP4) nPBB) nPN))) (pZL (pZQ (pZA nPDM (pZC (-5) 15))))))) (pZB 27 (pZB 26 (pZL (pZQ nPC8)) nPf) (pZB 28 (pZL nPBm) (pZB 29 (pZL nPDN) (pZL (pZO (pZQ (pZA (pZK 5) nPO)) (pZQ (pZA nPAa nPC)))))))) (pZB 35 (pZB 32 (pZB 31 nPAz (pZL nPBu)) (pZB 33 nPAN (pZB 34 nPAZ nPBJ))) (pZB 37 (pZB 36 (pZL (pZO (pZQ (pZA nPU nPc)) (pZQ (pZA nPd nPh)))) (pZL nPDO)) (pZB 38 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPBC nPa) nPb) nPQ) nPAe) nPK) (pZC (2) 14)) nPP)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPk nPW) nPV) nPE) nP2) nPD) (pZC (-2) 14)) nPN)))) (pZB 39 nPAO nPAf)))))
private theorem certf2waL (c:Int.Internal.Linear.Context) (h:present c tblf2waL) : False :=
 sumFalse c tblf2waL
  (WD 26 (jI 132227 0x60ca) (WD 27 (WD 28 (WD 29 (WD 30 (jI 398471 0x158106814093) (WD 31 (WD 32 (jI 394124 0x612991a8a248405641) (WD 33 (jI 263051 0x133685011c0008b21) (jI 664466 0x8c1e036c609818beb0c7102128934fe61))) (jI 803473 0x219805585003c95f6c591160410932a9e22))) (jI 934545 0x79331c19c223c9fae1c797220e6357e81)) (jI 533135 0x488c20078bee35906657c0cc)) (WD 33 (WD 31 (WD 30 (jI 263303 0x9810581b3) (WD 29 (WD 34 (jI 803730 0x238f3c1920c04c0bc4c0c700c30005c64f4638) (jI 660368 0xec77a012c965507984a2582c3a5f62)) (WD 34 (WD 35 (WS 13 3 0x4119074820) (WD 36 (jI 918416 0x98098b21ea4218a1202022dd94e8487644b3d512) (jI 668808 0xa28c6180a2a0511c6))) (jI 926354 0x6f96684bec2525017a3ee305ee42b2ae803c6e)))) (jI 795280 0x5356803d798499447dc6b2152ad8f86e)) (WD 36 (WD 37 (jI 132231 0x788708442) (jI 398223 0x4157d89bcc25272a6300f8)) (WD 38 (WS 14 3 0x204c2120818) (WD 39 (WS 13 3 0x4139098824) (jI 529039 0x1e03381123b1420b8a60a4)))))))
  h (by decide +kernel)
theorem xf2wa74
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (flat:g=4 -> z=0 -> u=0 -> 2<=D /\ (4<=n -> 6<=D)) :
 0<=12*k+3*r-e-6*w-3*g+25*i-7*b-18*v+a-(a%2)+2*(1*D)+2*(g-g%8) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= (-b)+i := by clear * - bi;omega
  have f2 : 0 <= 1+(-e) := by clear * - eu;omega
  have f3 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f4 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f5 : 0 <= r := by clear * - rn;omega
  have f6 : 0 <= i+k := by clear * - ki;omega
  have f7 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f8 : 0 <= a := by clear * - an;omega
  have f9 : 0 <= (-4)*(z/4)+z := by clear * - zd;omega
  have f10 : 0 <= (4)*(z/4)+(-z) := by clear * - zd;omega
  have f11 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f12 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f13 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f14 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f15 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f16 : 0 <= 7+(8)*(g/8)+(-g) := by clear * - ;omega
  have f17 : 0 <= g := by clear * - g0;omega
  have f18 : 0 <= (-g) := by clear * - g0;omega
  have f19 : 0 <= i+r+(-w) := by clear * - wi;omega
  have f20 : 0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w := by clear * - bad g0;omega
  have f21 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f22 : (0 <= (-1)+(-(g/8)) \/ 0 <= (g/8)) := by clear * - ;omega
  have f23 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  have f24 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ;omega
  have f25 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ;omega
  have f26 : (0 <= (u/2)+(-2)*(z/4) \/ 0 <= (-1)+(-(u/2))+(2)*(z/4)) := by clear * - ;omega
  exact certf2waA (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL (u/2)) (pZL (z/4))) (pZB 7 (pZL a) (pZL b)))) (pZB 12 (pZB 10 (pZB 9 (pZL e) (pZL g)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩
 ·have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-e) := by clear * - eu;omega
  have f5 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f8 : 0 <= a := by clear * - an;omega
  have f9 : 0 <= z := by clear * - zn;omega
  have f10 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f11 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f12 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f13 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f14 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f15 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f16 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f17 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f18 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f19 : 0 <= (-z) := by clear * - zz;omega
  have f20 : 0 <= (-g)+r := by clear * - far;omega
  have f21 : (0 <= (-5)*g+(4)*r \/ 0 <= (-2)*g+r+w) := by clear * - far;omega
  have f22 : (0 <= i+r+(-w) \/ 0 <= a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f23 : 0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w := by clear * - bad ge;omega
  have f24 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f25 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f26 : (0 <= 3+(-w) \/ 0 <= (-4)+w) := by clear * - ;omega
  have f27 : (0 <= 1+(-u) \/ 0 <= (-2)+u) := by clear * - ;omega
  have f28 : (0 <= (-(u/2)) \/ 0 <= (-1)+(u/2)) := by clear * - ;omega
  have f29 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ;omega
  have f30 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f31 : (0 <= (-(a/2)) \/ 0 <= (-1)+(a/2)) := by clear * - ;omega
  exact certf2waB (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL (u/2))) (pZB 7 (pZL a) (pZL b)))) (pZB 12 (pZB 10 (pZB 9 (pZL e) (pZL g)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,f31⟩⟩⟩⟩⟩
 ·have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-e) := by clear * - eu;omega
  have f5 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 <= r := by clear * - rn;omega
  have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 <= a := by clear * - an;omega
  have f10 : 0 <= z := by clear * - zn;omega
  have f11 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f12 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f14 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f15 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f16 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f17 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f18 : 0 <= (-z) := by clear * - zz;omega
  have f19 : 0 <= u := by clear * - near;omega
  have f20 : 0 <= (-u) := by clear * - near;omega
  have f21 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f22 : 0 <= D+(-g)+i+r := by clear * - near;omega
  have f23 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-1)+z \/ (0 <= (-1)+(-z) \/ (0 <= 3+(-n) \/ 0 <= (-6)+D))))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f24 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-1)+z \/ (0 <= (-1)+(-z) \/ 0 <= (-2)+D)))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f25 : 0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w := by clear * - bad ge;omega
  have f26 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f27 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f28 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  have f29 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f30 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f31 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ;omega
  have f32 : (0 <= 1+(-w) \/ 0 <= (-2)+w) := by clear * - ;omega
  have f33 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  exact certf2waT (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL n))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨f27,f28⟩⟩,⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩⟩
 ·have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= e := by clear * - en;omega
  have f6 : 0 <= 1+(-e) := by clear * - eu;omega
  have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 <= a := by clear * - an;omega
  have f11 : 0 <= z := by clear * - zn;omega
  have f12 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f13 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f15 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f16 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f17 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f18 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f19 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f20 : 0 <= (-z) := by clear * - zz;omega
  have f21 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f22 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f23 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f24 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f25 : 0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w := by clear * - bad ge;omega
  have f26 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f27 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ;omega
  have f28 : (0 <= 4+(-r) \/ 0 <= (-5)+r) := by clear * - ;omega
  have f29 : (0 <= 5+(-u) \/ 0 <= (-6)+u) := by clear * - ;omega
  have f30 : (0 <= 2+(-r) \/ 0 <= (-3)+r) := by clear * - ;omega
  have f31 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f32 : (0 <= (-(u/2)) \/ 0 <= (-1)+(u/2)) := by clear * - ;omega
  have f33 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f34 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f35 : (0 <= 2+(-(u/2)) \/ 0 <= (-3)+(u/2)) := by clear * - ;omega
  have f36 : (0 <= 4+(-g) \/ 0 <= (-5)+g) := by clear * - ;omega
  have f37 : (0 <= (-1)+(-(a/2))+((r-e)/2)+b+(-g)+(-2)*i+(-k)+(2)*v+w \/ 0 <= (a/2)+(-((r-e)/2))+(-b)+g+(2)*i+k+(-2)*v+(-w)) := by clear * - ;omega
  have f38 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f39 : (0 <= (-(g/8)) \/ 0 <= (-1)+(g/8)) := by clear * - ;omega
  exact certf2waL (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL (u/2))) (pZB 7 (pZL a) (pZL b)))) (pZB 12 (pZB 10 (pZB 9 (pZL e) (pZL g)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩
private def tblf2wbA:=pZB 23 (pZB 11 (pZB 5 (pZB 2 (pZB 1 nPAP nPv) (pZB 3 nPCT (pZB 4 nPz nPBx))) (pZB 8 (pZB 6 nPAd (pZB 7 nPAG (pZL (pZQ (pZA (pZA nPAg nPH) nPC))))) (pZB 9 (pZL (pZQ (pZA (pZA nPAh nPI) nPO))) (pZB 10 nPy nPDP)))) (pZB 17 (pZB 14 (pZB 12 nPCU (pZB 13 nP1 (pZL (pZQ (pZA nPAT nPj))))) (pZB 15 (pZL (pZQ (pZA (pZC (4) 5) nPl))) (pZB 16 nPBy nPBz))) (pZB 20 (pZB 18 nP8 (pZB 19 (pZL (pZQ (pZA (pZA nPX (pZC (4) 4)) nPM))) (pZL (pZQ (pZA (pZA (pZK 7) (pZC (8) 1)) nPQ))))) (pZB 21 (pZL (pZO (pZQ (pZA (pZA nPu nPC) nPBL)) (pZQ (pZA (pZA (pZA (pZA nPH nPE) nPD) nPC) nPJ)))) (pZB 22 nP9 (pZL nPAV)))))) (pZB 34 (pZB 28 (pZB 25 (pZB 24 (pZL (pZO (pZQ nPR) (pZQ (pZA nPB nPR)))) (pZL (pZO nPAQ (pZQ nPBl)))) (pZB 26 (pZL (pZQ (pZA (pZA nPBM nPI) nPM))) (pZB 27 (pZL (pZQ (pZA (pZA (pZA nPF nPBN) nPH) nPL))) nPCV))) (pZB 31 (pZB 29 (pZL (pZO (pZQ (pZA (pZA nPA (pZC (-4) 4)) nPL)) (pZQ nPT))) (pZB 30 (pZL (pZO (pZQ (pZA (pZA nPU (pZC (4) 4)) nPM)) (pZQ (pZA nPF nPT)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAA (pZC (-16) 1)) (pZC (7) 7)) nPAb) nPAy) (pZC (-6) 10)) (pZC (-24) 11)) (pZC (-8) 12)) nPB0) (pZC (16) 15)) nPA0))))) (pZB 32 nPBD (pZB 33 (pZL nPBf) nPf)))) (pZB 40 (pZB 37 (pZB 35 (pZL nPDQ) (pZB 36 (pZL (pZO (pZQ (pZA nPB1 (pZV 2))) (pZQ (pZA nPp (pZD 2))))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPCE nP7) nPAJ) nPI) nPA1) nPB2) nPAR)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZD 2) nPx) nPAK) nPH) nPu) nP4) nPA2)))))) (pZB 38 (pZL (pZO (pZQ (pZA (pZA nPBO (pZC (-3) 4)) nPL)) (pZQ (pZA (pZA nPCW (pZC (3) 4)) nPM)))) (pZB 39 (pZL nPCY) (pZL (pZO (pZQ (pZA (pZA (pZA nPB1 nPD) nPB) nPA2)) (pZQ (pZA (pZA (pZA nPp nPK) nPG) nPAR))))))) (pZB 43 (pZB 41 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPp nPo) nPc) nPK) nPG) nPP)) (pZQ (pZA (pZA (pZA (pZA (pZA nPB1 nPg) nPh) nPD) nPB) nPN)))) (pZB 42 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPA nPg) (pZC (-3) 5)) nPA1) nPO) nPL) nPR)) (pZQ (pZA (pZA (pZA (pZA (pZA nPo (pZC (3) 5)) nPu) nPC) nPM) nPJ)))) nPAD)) (pZB 44 (pZL (pZO (pZQ (pZA nPa nPc)) (pZQ (pZA nPAt nPh)))) (pZB 45 nPBP (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPA3 nPa) nPc) nPQ) nPK) nPG) nPP)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPBs nPW) nPh) nPE) nPD) nPB) nPN)))))))))
private def bKB:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem certf2wbA (c:Int.Internal.Linear.Context) (h:present c tblf2wbA) : False :=
 sumFalse c tblf2wbA
  (WD 28 (WD 31 (jI 398723 0x7a4093) (WD 32 (jI 132484 0xd80046) (WD 33 (WS 13 3 0x4109044818) (WD 23 (bKB 0x2209043f004b4d5921c1880041245036ec1d087e0016891d5921c1880041245036f188e63c11800816140f7914255683abcab17c230248427440180136b06c11c1423d1a201063910c9e6289d3a5c46cb0292a008e8a49c4fa41f0014471c123d8b57e01ffc5a311218411ac1c4231f2b4b8dd4c45f27d2b90020a7221abe0a4e10d0060902802024502cefaf04f804a80b9301dc131c001007180fbce7a71ae6290023844315a058006138e079c774924056324067531800180e2c1b74e616e1852451984be83071b71b30800a338f095c9cbe2048074964958057ccf90a200288e342371b67801fc450040386049f29088022840081220117752235051fc5050f0211670f2f238727a209742e0014072013bff14243c08459c3cac861c9e902dd0b800501c804ef5a3ad36001117a0015600ce0a0604c204d4880310e442a750bad26f6a1071c73c74484808e010471a103aeb44d6a10734f1d20002380411c603ae99456005ec02be6929431001047160ebe5211004508010244022f22528acd7a8e2226038bf8195cb61307b239475f14088f6401ca722183d08d48fcc08c4082a00f0a4a9a24d0a60988028ce40257987827c0255e5c980ae0c131c001007180fb902529a4242082a34973d00850683100519c804ae3af09268048a48e796033898c000c071e10b8b968c5040e1c38f0e84a8041245838f30f0428f0095793220339463800200e301f78d4aa568f4b9e24578054109f101b11245212c59e200c33910a9f3c30d28304b1f008e4165f138c0f2396923480394e402c7a10c121ca21244be0213525c1c06423ca8aa842be401c072017bcead60240029abcf0c91c0e600c29180db9e73c51b9870c848030a4482ce715b761a19262063600c07160c3f56bc6674d909c400301c502cf3a811c2bb2f1e02404a3010e100da0608c55a3100721c8056e46006c8a0040b0a07b8ee92480ac6480cea63000301c5836f9e1920c0080b08073e5211004508010244022e4f) (bKB 0x4412087e00969ab2438310008248a06de3302398f046002058503de4509c636b6830007e1205c00807160c3a874c4a4118015804e2a022898c000c07200fbcc3c13e012af2e4c05706098e0008038c07deb09daf48b001069806d06322e186000519c7846f48fcc08c4082a00f0a4a9a24d0a60988028ce40257204a53484841054692e7a010a0d06200a3390095e61e0851e012af264406728c7000401c603ef52b7ddea086012e67963a8093c34a400411c8044f9e1869418258f804720b2f89c60791cb491a401ca720163acfce882212ce5b63a88d2000411c703cea2756c930039c4081108004048a059f39e20d704204704010122816770addcc1846124293006138c061e756c930039c4081108004048a059cf39e28dcc386424018522416738adbb0d0c931031b006038b061d6510642899a362c401812241777499456005ec02be6929431001047160ebc8a16943f013c982146820e28e5f2d38f5847ca92f400619c8056e27c04f5f080791c262bf37c912633109dc93cb59a3001ca720193a793c7c20240605186f809ecfa214400519c704ae46006c8a0040b0a07be5211004508010244022e31))))) (bKB 0x427d5201420987c00ad75634a4188004124583afb0008c0040b0806b9210fc00ad75614b41880041245036ef4812600c2b0606ba08482240c015e09))
  h (by decide +kernel)
private def tblf2wbB:=pZB 28 (pZB 14 (pZB 7 (pZB 3 (pZB 1 nPAP (pZB 2 nPv nPCT)) (pZB 5 (pZB 4 nPz nPBx) nPCQ)) (pZB 10 (pZB 8 nPDR (pZB 9 nPDS nPCU)) nPDT)) (pZB 21 (pZB 17 (pZB 15 nPBy (pZB 16 nPBz nP8)) (pZB 19 (pZB 18 nPCa nPCc) (pZB 20 nPAi (pZL (pZO (pZQ (pZA (pZA nPD nPC) nPJ)) (pZO (pZQ (pZA (pZA (pZA (pZA nPH nPAB) nPu) nPC) nPBL)) (pZQ (pZA (pZA (pZA nPDU (pZC (10) 11)) (pZC (8) 13)) (pZC (-10) 16))))))))) (pZB 24 (pZB 22 nPAY (pZB 23 nPAj nPA4)) (pZB 26 (pZB 25 nPB3 (pZL (pZQ (pZA nPQ nPC)))) (pZB 27 (pZL (pZO (pZQ (pZA (pZA nPAM nPC) nPR)) (pZQ (pZA (pZA nPAM nPD) nPC)))) nPDV))))) (pZB 42 (pZB 35 (pZB 31 (pZB 29 nPDX (pZB 30 nPCV (pZL nPDY))) (pZB 33 (pZB 32 (pZL nPDZ) nPDa) (pZB 34 nPf nPBT))) (pZB 38 (pZB 36 (pZL nPDb) (pZB 37 nPAk nPAD)) (pZB 40 (pZB 39 nPAI (pZL nPDc)) (pZB 41 nPBU (pZL nPDd))))) (pZB 49 (pZB 45 (pZB 43 nPAz (pZB 44 nPAN (pZL (pZO (pZQ (pZA (pZK 6) nPJ)) (pZQ (pZA nPAS nPR)))))) (pZB 47 (pZB 46 (pZL nPDN) nPBP) (pZB 48 (pZL (pZO (pZQ (pZA (pZA (pZA nPW (pZC (3) 5)) nPI) nPM)) (pZQ (pZA (pZA (pZA nPCd (pZC (-3) 5)) nPH) nPL)))) nPA5))) (pZB 52 (pZB 50 (pZL (pZO (pZQ (pZA nPq nPJ)) (pZQ (pZA nPs nPR)))) (pZB 51 (pZL (pZO (pZQ (pZA (pZA (pZA nPS (pZC (3) 4)) nPc) nPL)) (pZQ (pZA (pZA (pZA nPF (pZC (-3) 4)) nPh) nPM)))) (pZL (pZO nPAx (pZQ nPAt))))) (pZB 54 (pZB 53 (pZL nPDe) (pZL (pZO (pZQ (pZA (pZA (pZA (pZK 6) nPo) nPAH) nPc)) (pZQ (pZA (pZA (pZA nPAS nPg) nPAU) nPh))))) (pZB 55 (pZL (pZO (pZQ (pZA (pZK 5) nPG)) (pZQ (pZA nPAa nPB)))) (pZL nPB4))))))
private def bKC:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem certf2wbB (c:Int.Internal.Linear.Context) (h:present c tblf2wbB) : False :=
 sumFalse c tblf2wbB
  (WD 26 (WD 30 (WD 31 (WS 12 2 0x83e82a) (WD 31 (WD 33 (WS 13 3 0x4109040814) (WD 34 (WS 14 3 0x204420f881a) (jI 533387 0xb84025b4d7e0b28e188))) (WD 33 (WS 13 3 0x4109040814) (WD 35 (WD 36 (WD 31 (WD 37 (jI 668560 0x8cf64800e3497959e9c08f1e0ec7c81) (WD 40 (jI 263557 0x62019c492) (WS 14 3 0x205020f883c))) (bKC 0x7cf84005d4b85f53ca386200208e2c1afd09982c04f8c4025b55f53c64880208e2c1cf9b06602300102c281ffa52a221c1818230020243021f9d6ab60b19355cbdb3728509fc4c610ec0278a5cf048084ea27c4e4284e738a1ea0910b00020c7241cfcfe31360b809f4b78200aa1f1ca873e27ee4c300030ce482efbf8c482e033f0200aa26392e39f16a0a8e15400519c9059f6012218030408086004058905ffa85914060d6ed65068c20f0580c1602018891a137f7c22b1801016100efa8508c67c13dc459e120411dc0813d51d6088a302001c891c16fca17c39c8af02002a820e5e544c1640028d23825f8b6f818030b0780c0202158151052079a04f4d1700050249061f2124408039444890a6004058a067fda40b8c0080b08077ef6839b365f135c0802abcf9f16a651f3860800c33900a3e4261dcb12360104b0a097f7c22b1801016100ef9b06602300102c281ff1929d84e04015009fc21c0631109f3860800c33900a7f73266c192384d03020e28228200809180cfcd833011800816140ffde39af9108a5d9010f4a8a0a351080519c6847fed205c6004058403bf7aa60c55942858279e8f7ce82fabfc93e9093a3752803f00e538d0a7f438d1be505d5f89d24946aa007e014671a117d4330bc0e19bd8097014022444c398b205ce612d4245080418e4834fe4cccf94409240080b0a087c4005019029c420980100e2817ff6902e300202c201df471363e0bf6fd35ab8140451139dcee7715aa6ca0b2800e53920cfe6c19808c0040b0a07fc69137311004f061865965b9840208e3420fef8456300202c201dfb4ea4690054a1f0a3c033a13e70c10018671a11fee5e30824b8580be043042bb007f008238b07ffbe1158c0080b08077dfbf8c69001c6932b8de79f12c8f0c20028ce4026fd4ad6142825520b1fc9d016f800a048705fe4b04373216b000c290e09fe803e5a000812180efdc3f2fdd5640150e4641f1c4a9e7c48057c28400619c885bf1f0bc9ca28045b41f878cf047214d30800a239109ff0c661008e2084a52e42008071a0d7f4832b1401016100ef99ee3c1d9200a8119177c09cf0337cb8f01d83e4080719c9061f83e83c018e5d)) (jI 668561 0x1f8ec90054782f2b3d3811e3c1d39a7c81)) (WD 34 (jI 533389 0x261e10097147dcf14b42188) (jI 533387 0xb84025b4d7e0b28e188)))))) (bKC 0x853a30b2802b8abea78c90c400411c5835fc1110e0c0c118010121810fe6a92a6849c0400569d4ccc510860002012301ffd6514944293f33f75b5cf048082e8ce69f1390a139ce287a82442c000831c906ff1b8fcbf6ed6f0400d1e67c72a1cf89fb930c000c33920b3fb9409fe8402bea5cf048082eaa7c4e4284e338ce287a82442c000831c886ffff1b015e96f0400d53e3950e3c789fb930c000c33910afefe2ab87dd2e0400d264fce8c18b3098610014672414fc53fb1ae0400d57c725c71e3c5a84c300028ce4427f9f0bc95608025c01f878cf087008e698400511c8051f7e1782001a162440018382078d9796110100a34900a7ee5f049e06023642fe820e22302e66083e0010092214fcd833011800816140ff928802ad1b852e0279a2646000401c603ff4109040814029e1d)) (jI 394124 0xaa939e82280693458))
  h (by decide +kernel)
private def tblf2wbT:=pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nP9 nPBH) (pZB 3 (pZL (pZQ (pZA nPc nPE))) nPAX)) (pZB 6 (pZB 5 (pZL nPA6) (pZL (pZQ (pZA (pZA nP7 nPi) nPB)))) (pZB 7 (pZL (pZQ (pZA (pZA nPx nPe) nPG))) nPAq))) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ (pZA (pZA (pZA (pZA nPc nPAW) nP2) nPBB) nPN))) (pZL nPAx)) (pZB 11 nPAL (pZL (pZQ (pZA nPBR nPV))))) (pZB 14 (pZB 13 nPCI nPCJ) (pZB 15 nPDf (pZB 16 nPAi (pZL (pZQ (pZA nPm nPb)))))))) (pZB 26 (pZB 21 (pZB 19 (pZB 18 nPAj nPBG) (pZB 20 nPy (pZL nPAw))) (pZB 23 (pZB 22 (pZL nPBg) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPW nPA7) nPD) nPB) nPP)) (pZQ (pZA (pZA (pZA nPA7 nPE) nPu) nPB))))) (pZB 24 (pZL (pZQ (pZA (pZA nPU nPI) nPK))) (pZB 25 (pZL (pZO nPCO (pZQ (pZA nPd nPI)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAA nPBe) (pZC (7) 5)) (pZC (3) 6)) nPBV) (pZC (-6) 8)) (pZC (-24) 9)) (pZC (-8) 10)) (pZC (-5) 12)) (pZC (16) 14)) nPA8))))))) (pZB 30 (pZB 28 (pZB 27 (pZL nPDg) nPA5) (pZB 29 nPf (pZL nPDh))) (pZB 32 (pZB 31 (pZL (pZO (pZQ (pZA nPq nPV)) (pZQ (pZA nPs nPb)))) nPAl) (pZB 33 nPAf (pZB 34 nPAD nPAs)))))
private theorem certf2wbT (c:Int.Internal.Linear.Context) (h:present c tblf2wbT) : False :=
 sumFalse c tblf2wbT
  (WD 22 (WD 26 (jI 393873 0x806957739c0b598a00f47030) (WD 27 (jI 132484 0x813044) (WD 28 (jI 132227 0x7489) (WD 29 (jI 533138 0x2221685642200e1e85307d1fa1) (WD 30 (WD 31 (jI 668561 0x14603222b881821d07d406102075a318) (jI 529293 0x108c2642b2baf723a4a2988)) (jI 668561 0x14203222b8818223ea03081039d1a318)))))) (WD 24 (WD 32 (jI 525198 0x1f00b0a2238d0e02003265892) (WD 28 (jI 132227 0x7489) (WD 33 (jI 533388 0x34481984c78587ece1870) (jI 394124 0x22b28160ce7e692470)))) (WD 28 (jI 132227 0x7489) (WD 34 (jI 132484 0xe80044) (jI 394125 0x2d2806081bb298052478)))))
  h (by decide +kernel)
private def tblf2wbL:=pZB 33 (pZB 16 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nPAP nPv) (pZB 3 nPCT nPz)) (pZB 6 (pZB 5 nPBx nPAG) (pZB 7 nPDR nPDS))) (pZB 12 (pZB 10 (pZB 9 nPCU nP1) (pZB 11 nPBQ nPCZ)) (pZB 14 (pZB 13 nPBS nPBy) (pZB 15 nPBz nP8)))) (pZB 24 (pZB 20 (pZB 18 (pZB 17 nPCa nPCc) (pZB 19 nPAi nPAY)) (pZB 22 (pZB 21 nPA4 nPB3) (pZB 23 (pZL (pZQ (pZA (pZA nPCR nPC) nPR))) (pZL (pZQ (pZA (pZA (pZA nPe nPAB) nPO) nPJ)))))) (pZB 28 (pZB 26 (pZB 25 nPDi (pZL (pZQ (pZA (pZA (pZA nPDL (pZC (5) 11)) (pZC (4) 13)) (pZC (-5) 16))))) (pZB 27 (pZL (pZO nPAQ nPCf)) nPDV)) (pZB 30 (pZB 29 nPDX nPCV) (pZB 31 (pZL nPDY) (pZB 32 (pZL nPDZ) nPDa)))))) (pZB 50 (pZB 41 (pZB 37 (pZB 35 (pZB 34 (pZL nPCY) nPf) (pZB 36 nPBT nPDj)) (pZB 39 (pZB 38 (pZL (pZO (pZQ (pZA (pZK 14) nPM)) (pZQ (pZA (pZN (pZK 15)) nPL)))) (pZL nPDb)) (pZB 40 (pZL (pZO (pZQ (pZA nPm nPW)) (pZQ (pZA nPX nPa)))) (pZL (pZO (pZQ (pZA (pZK 11) nPJ)) (pZQ (pZA (pZN (pZK 12)) nPR))))))) (pZB 45 (pZB 43 (pZB 42 (pZL (pZO (pZQ (pZA nPA3 (pZV 2))) (pZQ (pZA nPBs (pZD 2))))) (pZL (pZO (pZQ (pZA (pZK 9) nPO)) (pZQ (pZA (pZN (pZK 10)) nPC))))) (pZB 44 (pZL (pZO (pZQ (pZA nPX nPo)) (pZQ (pZA nPm nPg)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZK 11) nPb) nPE) nPA1) nPO) nPM)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZN (pZK 12)) nPV) nPQ) nPu) nPC) nPL)))))) (pZB 47 (pZB 46 (pZL nPCg) (pZL nPDd)) (pZB 48 (pZL (pZO (pZQ (pZA (pZK 8) nPO)) (pZQ (pZA (pZN (pZK 9)) nPC)))) (pZB 49 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCC nPAh) nPI) nPAM) nPK) nPB) nPA9) (pZC (2) 16))) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPZ nPAg) nPH) nPAB) nPD) nPG) nPAm) nPBL)))) (pZL (pZO (pZQ (pZA (pZK 12) nPQ)) (pZQ (pZA nPBW nPE))))))))) (pZB 58 (pZB 54 (pZB 52 (pZB 51 nPAl nPAD) (pZB 53 (pZL (pZO (pZQ (pZA nPs nPW)) (pZQ (pZA nPq nPa)))) (pZL (pZO (pZQ (pZA (pZK 17) nPJ)) (pZQ (pZA (pZN (pZK 18)) nPR)))))) (pZB 56 (pZB 55 (pZL (pZO (pZQ (pZA nPq nPo)) (pZQ (pZA nPs nPg)))) (pZL (pZO (pZQ (pZA nPAa nPW)) (pZQ (pZA (pZK 5) nPa))))) (pZB 57 nPAI nPBJ))) (pZB 62 (pZB 60 (pZB 59 nPA5 (pZL nPBt)) (pZB 61 nPBU (pZL nPDQ))) (pZB 64 (pZB 63 (pZL nPDe) nPDk) (pZB 65 (pZL (pZO (pZQ (pZA (pZA (pZA nPS nPW) nPc) nPI)) (pZQ (pZA (pZA (pZA nPF nPa) nPh) nPH)))) (pZB 66 nPAz (pZL (pZO (pZQ (pZA nPS nPW)) (pZQ (pZA nPF nPa))))))))))
private def bKD:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 7 1 2
private theorem certf2wbL (c:Int.Internal.Linear.Context) (h:present c tblf2wbL) : False :=
 sumFalse c tblf2wbL
  (WD 30 (WD 31 (WS 12 2 0x83e826) (WD 31 (bKD 0x1111921293b0892a1401016100efa92b2c2d2e2f30312a36373c4e04f96628ca91df102ca10325300e079c400511c9059ff029ce65713498c7ee27506a39f869e8008139109ff2d1010a0040d08077d91ba1a60be6e17296807f31491dc155ba4a2ff651999e629c2080414e4839fb334352a1fcb3908150f201f27010f000712a2f8808051a48857f34834864018e66a27f340239103c293ec0f1e7c49024786100146724167c5f1846aac03f110250b3c141b1b3b112458e1880310e442ef9ac7e1fa3601f9105439992078f3e2482c7185800619c905df7e2c5c33c067112f16026c024664dd081993305c1c000e43920cbfc0f02a681807045a161a000c09180e7c510fc3f3ac047220a8733240f1e7c49026aa38c2c0030ce4c31fb7820b46180202c2821f1f82562ba9ca2116200ae7d0b641000a238e093e84cd03d504401040118314000c091a0f7cce5797ea79220a8734260f5e5460b32a4e7188030ce482dfff33e38992f1240162232b23e42148dc212e400621c8859f4c4e50525426ba514519288ef84289040ca54b0e38800a33910a3e384fa7f5fa241297004ec023724e38b0ea8f90201c8522177c7c02b6884b8005fcf18b085e00208e3420f9159f94425e4033a18c70c400411c603df6110188830040585043e2bbe3782412802706002bd300c2b58b1c24018851e157d04842320900a79023107c40c0177411103c812029e35) (WD 38 (bKD 0x11109e1d8f8f8fa7031d84020bb890a83f2031810392aa8c60028ce442afb07b0654280202c2821f83e83c018f07d03c1078055cf8f971d14be96037846fd109494012c0204e2c1cf9f09810ffb2100b9518f0a49041880041246045f463d2bd1e0904a009c1800af4c0305698a8e1200e428f0aff00cdb2983360080b08077d91c1737029fe500974189e825b85641c80208e3c24fc1421c0db00dddc07f8508610538030a4603df27e01fe6c3007fffa109d09c8a11053e2719c8409c527593885d001063920f3f89002d01fe13400788200809160d7c6808c18dec7aacf01080940e4b0f81c2e3709ba989b04840039124c37ff18505c2802034201ff7a46b6ea010a210141400083006058a06fec1007cc9b75b6dd0d1d5ab84b011e1b0b6221a4898256ab8c9505b4cd70204024c9221efcd20d21900638fc9ac4fc1cdedd9e02100281c7e2b1385c6e1374394609080072249871f6242ba031347006058604ffc614170a0080d0807fd91c1f04e1011a2db029ffe84274ca110a719c8409c5270624f98880418e4437fa40c222da4406fbed123d590b2626d113c3100619c7853f4c03c4ee7a0d5c54c0414d0b500c048a083f1860b180140a968870a0146b100d7dcd785d91e02101290c1ea276a1304a40039123427fd049e0854880498030a4382bf6f04168c30040585043f07d078031dec106220c010161410f8c0afe002b892310029680201c5837f7074f3a057c202bc017d9024ba912006138f083eec78981eea44ba92100092d103482010471c117f040639b05440d04420091149840288e3821f8808fa8d04c800020e208020245837f411103c812029e45) (bKD 0x110f8f8fbb882f047f6407300b853e00184e3c1dfa42e2829402713816e5e4bd479512041233490011d4541420392c144a400721c906bf66d94c19b004058403beb0b4a8282e44154020fa9200d1821e000c091c107cd63f0fd1b00fc882a1ccc903c79f1241638c2c0030ce482efcb382569394422c05f2685b20800511c6843f24b0dcb3c5811d080410023430c0008248f08ffc614170a0080d0807fc7c02b6884b8005fcf18b085e00208e3420f9159f94425e4033a18c70c400411c603df6e06168c30040585043e267e5109601fa5fb9e29484310010471a10fe0fa0f0063a77450118f20057c214482064a6a071c400519c8851f411103c812029e1d)))) (WD 61 (jI 398471 0xa093c10a910093) (WD 64 (jI 263812 0xe30a0b85) (bKD 0xf10488ed167031d8915d448541f9018c081c95546300146722157cf8f8f9d1f2130c8854140101a100ffa3242b3808f10dd08fec80e60170a7c00309c7841f2df310aec6019e070139782968008138e087e8242119048053d7f807fac05bc9f42c638df23001805894717c6f90b0be255eb53a631c0051ce4841fa32035fe1105601fc6f88a0840950e08b400411c804ff847e702312b02df9218d14277a42438915caad13a800a33920b7ecc28cfc31ed00ff9e80545d2c7c1c5c801c4de98b6121001c872419fc71488f1301fe7a035989f5c8117a45e1420030ce3c2afe1908308818020342823f707d66c0af12056a106f45015304c32008038f093ec91860b180140a968870a0146b100d7e1170f8f8d20d219006389c33a02fe202d921f633e12224808514698400509c9059f6242ba031347006058604fee033dbf1014a1000c36a00c29180dfd0aadc828211c018161813f8fc03f6e05f9103479992078f3e24809b244c7185800619c9063f7b04188830040585043e8c90ace023c437423fb2039805c29f000c271e107cb7cc42bb1806781c04e5e0a5a00204e3821fa090846412014f204620f881802ef07d04c031d04440f20480a7a21f1f2326077fe0881a00fe1f6a301148105a4880519c704ff3e423e3e1ec01ae880b011f2587d4b07a87e41008238e097ecdb2983360080b08077d71d1747c636a47eb808406859d878d858f85127c404028d2482efa8cac3801034201bf6e06168c30040585043ee4b8ecc22b719ca0080b0a087dc213e809064fd70101700060abe46061644a07c708030d2442df88f088097fd4be6716442008712c42b3c41d18072a46859f3aab9473b81658300b48900b4bc4b100a248e097eec5c315a594200104b0a097d90f328e67b841590872583c438de9f104020524026fba0ae0ee1bd7d83601820cb1598030a4703ff42ab720a0847006058604fe802db1012b807e2a1f009c0cc107555318014652014fcd687815807f4b1e017561f47e840208a3822fa13101102e01f8a87c027033041d554c6005194804df1874401700fa3363e013064088fc5bfa900a22900a3e3d8035d10161601fe6fa960f50fc82010471c12fe0fa098063a08881e409014f37c0df06a1126380412092189182700060392097e5f))))
  h (by decide +kernel)
theorem xf2wb74
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i \/ w+e<=r+g+i)
 (hp:HPass (2*g) u n ht)
 (hh3:g=0 -> u%4=3 -> -1<=ht)
 (tw4:(e-u)%4<=1) :
 0<=8*k+5*r-3*e-4*w-4*g+24*i-7*b-16*v+a-(a%2)+2*(g-g%8)+6*ht := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩:=hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= e := by clear * - en;omega
  have f6 : 0 <= 1+(-e) := by clear * - eu;omega
  have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 <= r := by clear * - rn;omega
  have f10 : 0 <= i+k := by clear * - ki;omega
  have f11 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f12 : 0 <= a := by clear * - an;omega
  have f13 : 0 <= (-4)*(z/4)+z := by clear * - zd;omega
  have f14 : 0 <= (4)*(z/4)+(-z) := by clear * - zd;omega
  have f15 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f16 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f17 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f18 : 0 <= 3+(4)*(u/4)+(-u) := by clear * - ;omega
  have f19 : 0 <= 7+(8)*(g/8)+(-g) := by clear * - ;omega
  have f20 : (0 <= (2)*i+r+(-2)*w \/ 0 <= (-e)+g+i+r+(-w)) := by clear * - sp;omega
  have f21 : 0 <= g := by clear * - g0;omega
  have f22 : 0 <= (-g) := by clear * - g0;omega
  have f23 : (0 <= w \/ 0 <= k+w) := by clear * - zero;first | omega | (by_contra! tmp;have a0:=zero (by omega);omega)
  have f24 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f25 : 0 <= (-4)*((e-u)/4)+e+(-u) := by clear * - ;omega
  have f26 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f27 : 0 <= 2+ht := by clear * - hl;omega
  have f28 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= ht) := by clear * - h0 g0;first | omega | (by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f29 : (0 <= 2+(4)*(u/4)+(-u) \/ 0 <= 1+ht) := by clear * - hh3 g0;first | omega | (by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f30 : 0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w := by clear * - bad g0;omega
  have f31 : (0 <= (-1)+(-(g/8)) \/ 0 <= (g/8)) := by clear * - ;omega
  have f32 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  have f33 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f34 : (0 <= 2+(-r) \/ 0 <= (-3)+r) := by clear * - ;omega
  have f35 : (0 <= (-1)+(g/8)+((r-e)/2) \/ 0 <= (-(g/8))+(-((r-e)/2))) := by clear * - ;omega
  have f36 : (0 <= (-1)+((r-e)/2)+(-2)*((e-u)/4)+(-2)*(z/4)+e+(-2)*i+(-2)*k+(2)*v \/ 0 <= (-((r-e)/2))+(2)*((e-u)/4)+(2)*(z/4)+(-e)+(2)*i+(2)*k+(-2)*v) := by clear * - ;omega
  have f37 : (0 <= (-2)+((e-u)/4)+(-3)*(u/4)+u \/ 0 <= 1+(-((e-u)/4))+(3)*(u/4)+(-u)) := by clear * - ;omega
  have f38 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ;omega
  have f39 : (0 <= (-1)+(g/8)+i+k+(-2)*v \/ 0 <= (-(g/8))+(-i)+(-k)+(2)*v) := by clear * - ;omega
  have f40 : (0 <= (-(g/8))+(-((e-u)/4))+(-(z/4))+(-i)+(-k)+v \/ 0 <= (-1)+(g/8)+((e-u)/4)+(z/4)+i+k+(-v)) := by clear * - ;omega
  have f41 : (0 <= (-1)+((e-u)/4)+(-3)*(z/4)+(-2)*i+(-r)+u+w \/ 0 <= (-((e-u)/4))+(3)*(z/4)+(2)*i+r+(-u)+(-w)) := by clear * - ;omega
  have f42 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f43 : (0 <= (u/4)+(-(z/4)) \/ 0 <= (-1)+(-(u/4))+(z/4)) := by clear * - ;omega
  have f44 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f45 : (0 <= 1+(-(g/8))+(u/4)+(-(z/4))+(-g)+(-i)+(-k)+v \/ 0 <= (-2)+(g/8)+(-(u/4))+(z/4)+g+i+k+(-v)) := by clear * - ;omega
  exact certf2wbA (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/8))) (pZB 3 (pZL ((r-e)/2)) (pZL ((e-u)/4)))) (pZB 6 (pZB 5 (pZL (u/4)) (pZL (z/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL ht)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩,⟨⟨f28,⟨f29,f30⟩⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩,⟨⟨⟨f34,⟨f35,f36⟩⟩,⟨f37,⟨f38,f39⟩⟩⟩,⟨⟨f40,⟨f41,f42⟩⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩⟩⟩
 ·have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= e := by clear * - en;omega
  have f6 : 0 <= 1+(-e) := by clear * - eu;omega
  have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 <= a := by clear * - an;omega
  have f11 : 0 <= z := by clear * - zn;omega
  have f12 : 0 <= (-4)*(g/4)+g := by clear * - gd;omega
  have f13 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f14 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f16 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f17 : 0 <= (-4)*(u/4)+u := by clear * - ;omega
  have f18 : 0 <= 3+(4)*(u/4)+(-u) := by clear * - ;omega
  have f19 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f20 : (0 <= i+r+(-w) \/ (0 <= (-e)+(2)*g+(2)*i+r+(-2)*w \/ 0 <= 4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)) := by clear * - ml;omega
  have f21 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f22 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f23 : 0 <= (-z) := by clear * - zz;omega
  have f24 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f25 : 0 <= (-g)+r := by clear * - far;omega
  have f26 : (0 <= (-2)*g+r+w \/ 0 <= (-2)*g+i+r) := by clear * - far;omega
  have f27 : 0 <= (-4)*((e-u)/4)+e+(-u) := by clear * - ;omega
  have f28 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f29 : 0 <= 2+ht := by clear * - hl;omega
  have f30 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= 1+ht) := by clear * - h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f31 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-u) \/ (0 <= (4)*(u/4)+(-u) \/ (0 <= (-2)+(-4)*(u/4)+u \/ 0 <= ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f32 : 0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w := by clear * - bad ge;omega
  have f33 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f34 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f35 : (0 <= 2+(-((r-e)/2)) \/ 0 <= (-3)+((r-e)/2)) := by clear * - ;omega
  have f36 : (0 <= (-((e-u)/4)) \/ 0 <= (-1)+((e-u)/4)) := by clear * - ;omega
  have f37 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f38 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f39 : (0 <= 3+(-w) \/ 0 <= (-4)+w) := by clear * - ;omega
  have f40 : (0 <= (-1)+(-(u/4)) \/ 0 <= (u/4)) := by clear * - ;omega
  have f41 : (0 <= ((e-u)/4)+(u/4)+(-e) \/ 0 <= (-1)+(-((e-u)/4))+(-(u/4))+e) := by clear * - ;omega
  have f42 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ;omega
  have f43 : (0 <= (-(u/4)) \/ 0 <= (-1)+(u/4)) := by clear * - ;omega
  have f44 : (0 <= 6+(-w) \/ 0 <= (-7)+w) := by clear * - ;omega
  have f45 : (0 <= 4+(-k) \/ 0 <= (-5)+k) := by clear * - ;omega
  have f46 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f47 : (0 <= (-((e-u)/4))+(3)*(u/4)+e+(-u) \/ 0 <= (-1)+((e-u)/4)+(-3)*(u/4)+(-e)+u) := by clear * - ;omega
  have f48 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f49 : (0 <= 4+(-w) \/ 0 <= (-5)+w) := by clear * - ;omega
  have f50 : (0 <= (-2)+(3)*((e-u)/4)+(-(u/4))+u \/ 0 <= 1+(-3)*((e-u)/4)+(u/4)+(-u)) := by clear * - ;omega
  have f51 : (0 <= ((e-u)/4) \/ 0 <= (-1)+(-((e-u)/4))) := by clear * - ;omega
  have f52 : (0 <= 6+(-u) \/ 0 <= (-7)+u) := by clear * - ;omega
  have f53 : (0 <= 6+(-((r-e)/2))+(2)*((e-u)/4)+(-(u/4)) \/ 0 <= (-7)+((r-e)/2)+(-2)*((e-u)/4)+(u/4)) := by clear * - ;omega
  have f54 : (0 <= 5+(-k) \/ 0 <= (-6)+k) := by clear * - ;omega
  have f55 : (0 <= 1+(-(u/4)) \/ 0 <= (-2)+(u/4)) := by clear * - ;omega
  exact certf2wbB (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL ((e-u)/4)) (pZL (u/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL ht)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨f49,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-e) := by clear * - eu;omega
  have f5 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 <= r := by clear * - rn;omega
  have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 <= a := by clear * - an;omega
  have f10 : 0 <= z := by clear * - zn;omega
  have f11 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f12 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f14 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f15 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f16 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f17 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f18 : 0 <= (-z) := by clear * - zz;omega
  have f19 : 0 <= u := by clear * - near;omega
  have f20 : 0 <= (-u) := by clear * - near;omega
  have f21 : 0 <= (-1)+n := by clear * - near;omega
  have f22 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f23 : 0 <= 2+ht+(-n) := by clear * - hn;omega
  have f24 : (0 <= 3+(-n) \/ 0 <= (-3)+ht) := by clear * - hn;omega
  have f25 : 0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w := by clear * - bad ge;omega
  have f26 : (0 <= 3+(-r) \/ 0 <= (-4)+r) := by clear * - ;omega
  have f27 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f28 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f29 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ;omega
  have f30 : (0 <= 4+(-g) \/ 0 <= (-5)+g) := by clear * - ;omega
  have f31 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f32 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ;omega
  have f33 : (0 <= (-ht) \/ 0 <= (-1)+ht) := by clear * - ;omega
  have f34 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  exact certf2wbT (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL a) (pZL b)) (pZB 7 (pZL e) (pZL g)))) (pZB 12 (pZB 10 (pZB 9 (pZL ht) (pZL i)) (pZB 11 (pZL k) (pZL n))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩
 ·have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= 1+(-e) := by clear * - eu;omega
  have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 <= a := by clear * - an;omega
  have f10 : 0 <= z := by clear * - zn;omega
  have f11 : 0 <= (-4)*(g/4)+g := by clear * - gd;omega
  have f12 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f13 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f15 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f16 : 0 <= (-4)*(u/4)+u := by clear * - ;omega
  have f17 : 0 <= 3+(4)*(u/4)+(-u) := by clear * - ;omega
  have f18 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f19 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f20 : 0 <= (-z) := by clear * - zz;omega
  have f21 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f23 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f24 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f25 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f26 : (0 <= (-v) \/ 0 <= (-1)+a) := by clear * - high ii iv vn;omega
  have f27 : 0 <= (-4)*((e-u)/4)+e+(-u) := by clear * - ;omega
  have f28 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f29 : 0 <= 2+ht := by clear * - hl;omega
  have f30 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= 1+ht) := by clear * - h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f31 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-u) \/ (0 <= (4)*(u/4)+(-u) \/ (0 <= (-2)+(-4)*(u/4)+u \/ 0 <= ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f32 : 0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w := by clear * - bad ge;omega
  have f33 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ;omega
  have f34 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f35 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f36 : (0 <= (-(g/8)) \/ 0 <= (-1)+(g/8)) := by clear * - ;omega
  have f37 : (0 <= 14+(-u) \/ 0 <= (-15)+u) := by clear * - ;omega
  have f38 : (0 <= 2+(-((r-e)/2)) \/ 0 <= (-3)+((r-e)/2)) := by clear * - ;omega
  have f39 : (0 <= (-4)+(-((e-u)/4)) \/ 0 <= 3+((e-u)/4)) := by clear * - ;omega
  have f40 : (0 <= 11+(-w) \/ 0 <= (-12)+w) := by clear * - ;omega
  have f41 : (0 <= 1+(-(g/4))+(g/8) \/ 0 <= (-2)+(g/4)+(-(g/8))) := by clear * - ;omega
  have f42 : (0 <= 9+(-r) \/ 0 <= (-10)+r) := by clear * - ;omega
  have f43 : (0 <= 3+(-((r-e)/2)) \/ 0 <= (-4)+((r-e)/2)) := by clear * - ;omega
  have f44 : (0 <= 11+b+g+(-2)*i+(-r)+(-u) \/ 0 <= (-12)+(-b)+(-g)+(2)*i+r+u) := by clear * - ;omega
  have f45 : (0 <= 3+(-(u/4)) \/ 0 <= (-4)+(u/4)) := by clear * - ;omega
  have f46 : (0 <= ((e-u)/4)+(u/4)+(-e) \/ 0 <= (-1)+(-((e-u)/4))+(-(u/4))+e) := by clear * - ;omega
  have f47 : (0 <= 8+(-r) \/ 0 <= (-9)+r) := by clear * - ;omega
  have f48 : (0 <= (-1)+(-(g/4))+(2)*(g/8)+e+(-2)*g+(-i)+k+(-2)*r+(2)*w \/ 0 <= (g/4)+(-2)*(g/8)+(-e)+(2)*g+i+(-k)+(2)*r+(-2)*w) := by clear * - ;omega
  have f49 : (0 <= 12+(-g) \/ 0 <= (-13)+g) := by clear * - ;omega
  have f50 : (0 <= (-a) \/ 0 <= (-1)+a) := by clear * - ;omega
  have f51 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f52 : (0 <= (-5)+(-((e-u)/4)) \/ 0 <= 4+((e-u)/4)) := by clear * - ;omega
  have f53 : (0 <= 17+(-w) \/ 0 <= (-18)+w) := by clear * - ;omega
  have f54 : (0 <= 4+(-((r-e)/2)) \/ 0 <= (-5)+((r-e)/2)) := by clear * - ;omega
  have f55 : (0 <= (-6)+(-((e-u)/4)) \/ 0 <= 5+((e-u)/4)) := by clear * - ;omega
  have f56 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f57 : (0 <= (-u) \/ 0 <= (-1)+u) := by clear * - ;omega
  have f58 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f59 : (0 <= (-1)+(-((e-u)/4)) \/ 0 <= ((e-u)/4)) := by clear * - ;omega
  have f60 : (0 <= (-1)+(-(u/4)) \/ 0 <= (u/4)) := by clear * - ;omega
  have f61 : (0 <= 2+(-r) \/ 0 <= (-3)+r) := by clear * - ;omega
  have f62 : (0 <= 6+(-u) \/ 0 <= (-7)+u) := by clear * - ;omega
  have f63 : (0 <= 1+(-a) \/ 0 <= (-2)+a) := by clear * - ;omega
  have f64 : (0 <= (-2)+(-((e-u)/4))+(-(u/4))+e \/ 0 <= 1+((e-u)/4)+(u/4)+(-e)) := by clear * - ;omega
  have f65 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ;omega
  have f66 : (0 <= (-2)+(-((e-u)/4)) \/ 0 <= 1+((e-u)/4)) := by clear * - ;omega
  exact certf2wbL (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL ((e-u)/4)) (pZL (u/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL ht)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f33,f34⟩,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩,⟨⟨⟨f41,f42⟩,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,⟨f48,f49⟩⟩⟩⟩⟩,⟨⟨⟨⟨f50,f51⟩,⟨f52,f53⟩⟩,⟨⟨f54,f55⟩,⟨f56,f57⟩⟩⟩,⟨⟨⟨f58,f59⟩,⟨f60,f61⟩⟩,⟨⟨f62,f63⟩,⟨f64,⟨f65,f66⟩⟩⟩⟩⟩⟩⟩
private def tblf2wc0A:=pZB 22 (pZB 11 (pZB 5 (pZB 2 (pZB 1 nPAP nPAd) (pZB 3 nPCh (pZB 4 nPAL (pZL (pZQ (pZA nPBK nPJ)))))) (pZB 8 (pZB 6 nP9 (pZB 7 (pZL nPBX) (pZL (pZQ nPDl)))) (pZB 9 (pZL (pZQ nPDm)) (pZB 10 nPy nPDP)))) (pZB 16 (pZB 13 (pZB 12 (pZL (pZQ (pZA (pZA nPDn nPB5) nPl))) nPv) (pZB 14 (pZL (pZQ (pZA nPBR nPY))) (pZB 15 (pZL (pZQ (pZA (pZC (-4) 6) nPn))) (pZL (pZQ (pZA (pZC (4) 6) nPr)))))) (pZB 19 (pZB 17 (pZL (pZQ (pZA (pZA (pZA (pZA nPG nPC) nPP) nPl) nPr))) (pZB 18 (pZL (pZQ (pZA (pZA (pZA (pZA nPB nPO) nPN) nPj) nPn))) nPCj)) (pZB 20 nPCk (pZB 21 nP6 (pZL (pZQ nPY))))))) (pZB 33 (pZB 27 (pZB 24 (pZB 23 (pZL (pZQ (pZA (pZA nPD nPC) nPl))) (pZL (pZO (pZQ nPJ) (pZQ nPBl)))) (pZB 25 (pZL (pZQ (pZA (pZA nPCb nPQ) nPP))) (pZB 26 nPDo (pZL (pZQ (pZA (pZA (pZA nPAT nPE) nPL) nPN)))))) (pZB 30 (pZB 28 (pZL (pZQ (pZA (pZV 2) nPD))) (pZB 29 (pZL (pZO (pZQ (pZA nPA nPG)) (pZO (pZQ (pZA nPA nPB)) (pZO nPAw (pZO (pZQ nPBl) (pZO nPBI (pZO nPB6 (pZO (pZQ (pZA nPA nPl)) (pZO (pZQ (pZA nPA nPj)) (pZO (pZQ (pZA nPA nPK)) (pZO nPBg nPBn))))))))))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDp (pZC (6) 8)) nPAW) nP2) (pZC (-21) 11)) (pZC (-6) 12)) nPB0) (pZC (-2) 14)) (pZC (16) 16)) (pZC (5) 17)))))) (pZB 31 nPAs (pZB 32 (pZL nPBt) nPf)))) (pZB 39 (pZB 36 (pZB 34 (pZL (pZO (pZQ nPCl) (pZQ nPL))) (pZB 35 (pZL nPDq) nPAD)) (pZB 37 nPAI (pZB 38 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCd nPc) (pZC (3) 6)) nPI) nPE) nPBA) nPG) nPA9) nPN) nPA0) (pZC (2) 17))) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPW nPh) (pZC (-3) 6)) nPH) nPQ) nPBY) nPB) nPAm) nPP) nPB5) (pZC (-2) 17))))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPA (pZC (3) 3)) nP3) nPQ) nPBY) nP4) nPC) nPB5) nPl)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZC (-3) 3) nPAn) nPE) nPBA) nPB2) nPO) nPA0) nPj))))))) (pZB 42 (pZB 40 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPA nPx) nPh) nPe) nPD) nPB) nPBL)) (pZQ (pZA (pZA (pZA (pZA (pZA nP7 nPc) nPi) nPK) nPG) (pZC (2) 16))))) (pZB 41 (pZL nPDg) (pZL nPCm))) (pZB 43 nPAk (pZB 44 nPAc (pZL nPDr))))))
private def bKE:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem certf2wc0A (c:Int.Internal.Linear.Context) (h:present c tblf2wc0A) : False :=
 sumFalse c tblf2wc0A
  (bKE 0x1e3e8109754b84087e004220530e1618330008248d07df23811800816100d72082c7c021e082013e392158008238d07de22e953a83a0be46780414211e138600af3c8b3cc00611c784ef4aa56103cc2348ce0219ce33158b023800a1391089ec4c31ce10a4f28df085040074ce93b89b4e8880619c8856e80405f0be68ef86160507141d32324602bf8bb853201c872218be4702300102c201aeb92649a22c73822458c1664c93d04191e0018672214b8fd20826a291803f9765400309c6038fe033a104ab2b4d78238835001047180f3ce5e1d28cf00828413c0f09c300671651800c238f09dc7e904135148c01fcbb2a00184e301c78c9d0b3e08d440272803cb1dcc010251a0fbc8644482c7c020a482013e38b4008238d07de54c70e170f31620610020243020ee1c3870e1c387032050c3e000400d38600ce8c0010471c103c1c42400df0710000379052900f84080202c3024e321089e24224008091009bc1c41400df0710540379e090080c100202c3022e2460940bc74a216b0c9128b4010471c0fbc1c42200de3c540000b0605b92dcc4010ce01fe2e5c80309c5834ed09c12c6590da000807160abba560010241816fa8008c0040b0806bf900d46803024201ce3f)
  h (by decide +kernel)
private def tblf2wc0B:=pZB 22 (pZB 11 (pZB 5 (pZB 2 nPBE (pZB 3 nPAp (pZB 4 nPz nPDs))) (pZB 8 (pZB 6 nPAd (pZB 7 nPAG nPBh)) (pZB 9 nPBi (pZB 10 (pZL (pZQ nPDt)) nP1)))) (pZB 16 (pZB 13 (pZB 12 nPBQ nPCZ) (pZB 14 nPBS (pZB 15 nPDu nPDv))) (pZB 19 (pZB 17 (pZL (pZQ (pZA (pZC (-2) 0) nPe))) (pZB 18 nP8 nPCk)) (pZB 20 (pZL (pZO (pZQ nPCo) (pZO (pZQ (pZA (pZA (pZA (pZA nPH nPAB) nP2) nPB) nPBL)) (pZQ (pZA (pZA (pZA nPDU (pZC (10) 10)) (pZC (8) 12)) (pZC (-10) 16)))))) (pZB 21 nPAY nPAj))))) (pZB 33 (pZB 27 (pZB 24 (pZB 23 nPA4 nPB3) (pZB 25 nPC6 (pZB 26 (pZL (pZO (pZQ nPCo) (pZQ (pZA nPBw nPR)))) (pZL (pZO (pZQ nPCo) (pZQ (pZA nPBk nPJ))))))) (pZB 30 (pZB 28 (pZL (pZQ nPDw)) (pZB 29 nPB7 nPDx)) (pZB 31 (pZL (pZO nPAQ nPA6)) (pZB 32 nPCp (pZL (pZO nPAV nPDy)))))) (pZB 39 (pZB 36 (pZB 34 (pZL nPDz) (pZB 35 (pZL nPD0) nPf)) (pZB 37 nPAl (pZB 38 (pZL nPBm) (pZL nPD1)))) (pZB 42 (pZB 40 (pZL (pZO (pZQ (pZA nPU nPW)) (pZQ (pZA nPd nPa)))) (pZB 41 (pZL nPD2) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPS (pZD 0)) nPp) nPx) nPH) nPQ) nP2) nPD) nPB) nPA2)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCq nPZ) nP7) nPI) nPE) nPAe) nPK) nPG) nPAR)))))) (pZB 43 (pZL nPBo) (pZB 44 nPAZ nPBT)))))
private def bKF:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem certf2wc0B (c:Int.Internal.Linear.Context) (h:present c tblf2wc0B) : False :=
 sumFalse c tblf2wc0B
  (WD 32 (WS 12 2 0x840828) (WD 32 (jI 1411 0x1c74) (WD 32 (bKF 0x8cd2432950a142850a14c4c9aed830bef8b13e27b00fc33e75919960030ce3c267cdc104962cc26c3f782f118b7b1b2e400611c784cf5b0025710c1f6383c0e015cb2a800a138e089f49298009736b499c9a706200204e341c7ed668298c4a43ce4845c62bc5500411c7842f4d3272617e2454c24a6291d827b004f849ccfa374e8c5800e53900b9f304b814644a87603c0b36a5229d0010072011bd325e3a6403188e821248b253e49e2e060278200474bde900829c8068ff8a6038520112c2f9e34380008fd689000a339009deab103840122a204ab869b81007f3bf212014071e143c841a051a22e9430f02cdae53000200e3c217ad00712814492987e1e0700ae596c00509c7048f4c9890db190494c522ceee0009f09399f513cf480394e3c2b7885620126245570003e09b3a9c6900519c7846f5a06605028868383c0e011df25a00a138e089f085000031e10a100063933180002c1816f5420504a01458826b8d6e0239805fe8500a028f09de40e046221bc0f011a00da6800c051c0f3d081c08a5c3781e023401b4f00180a3c1f79038114a86f03c04680369a003014703cf411904481402ae2d) (WD 32 (WS 12 2 0x84080c) (WD 35 (WS 13 3 0x4119044814) (bKF 0x205694d2050ad3f0b10c582013ef78167154aa11c4d3a800a23910a9ef2958fab0421885f67647492731e8008138f07de21c219103fa02038220e183404e1ce49c49690c5125001c872619bd7020824c2c284364047069600180e381f7d498993585f1e7a1a15e25c4857a005f0274646cd18d7000c348f0b1ff8c335da28fe7008e03f17aa2e670014471c123e6e187f25985b985e232de44b6cf200288e3c247aec007843f5100a64d1e0628056b5e004114884af4c4cec23a51f269296b0148008138e079f39be8102c921415358414f82a68900af45d0014672215be042040000c74c98be023a476c24a6291da0027c24e67d1b80453cf480394e4030789808e46b049891a801f04d9d185c6900519c784cf2c0470d40a21a01e073292a392a008138f089f420569f858862c1009f7bc0b38aa5508e269d400511c8854f81081000031c5cfa606e0c02b7803e264a9493a580204a44247df0802044282a9053e544804764d17c00519c784cf5ac90104595d7011e14d8058006038e07de6419608c0040b0a07bde41e42000c784ca554ac9a8588fa9080e2015fdc23152a26a7c00309c8846f690a142a50ac1a407f0152310980000201c5830f98997c17391f69213ce011c04f0fd170b96600308e382879bc23391f69211ce998909e23a46172cc00611c7850f84a0b6c010b2bae023c29b00c000c071c0fbdb1004eb4314b2cdf10c2023b64d759440288e40277c2142000c74d397e249209e66291da0027c24e67d1b804fa31600394e402d7a474ae111018a4b89c31802439a616f500501c804ef343e2441cab106d07c569b0a8008038e081e98be023a422ca413ccc523b4004f849ccfa37009f480394e40307c808e2348872644ac01e059b5291500401c7848f842800018f4ac1a407f0152310980000201c5830f4c7be2d89309fe890fe22418f24c27a4f21818ca78a3f56a3b1620024e7241dbfbc219307fa208e4413c987a796013af143a432c6400390e48317a65f890a9244e533096e001f10b4d8bb52a800c038f0a5e27084221c9962b0028666c35130010071e113c637d4909ce05864c25985f459ce644a200288e44287d16840f98047487cb15acc400409c603cf320cb046002058503de82a2101044055d5a43c1152809b9cde11d39d22bf244028ce3c257d4ac28201f8403251de168a88d000c071a0f3cc832c11800816140f7a0a8840411015784280a018e5f))))))
  h (by decide +kernel)
private def tblf2wc0T:=pZB 18 (pZB 9 (pZB 4 (pZB 2 nPBE (pZB 3 nPAp nPAL)) (pZB 6 (pZB 5 (pZL (pZQ (pZA nPBv nPJ))) nPAG) (pZB 7 (pZL (pZQ (pZA (pZA nPAJ nPH) nPC))) (pZB 8 (pZL (pZQ (pZA (pZA nPAK nPI) nPO))) nPy)))) (pZB 13 (pZB 11 (pZB 10 (pZL (pZQ (pZA (pZA nPB9 nPB5) nPl))) nP1) (pZB 12 (pZL (pZQ nPn)) nPBS)) (pZB 15 (pZB 14 (pZL (pZQ (pZA (pZA (pZA (pZA nPK nPC) nPP) nPl) nPr))) (pZL (pZQ (pZA (pZA (pZA (pZA nPD nPO) nPN) nPj) nPn)))) (pZB 16 nP8 (pZB 17 (pZL (pZQ (pZA nPA3 nPAH))) nPAY))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 nPAj (pZL (pZQ nPr))) (pZB 21 (pZL (pZQ (pZA nPI nPJ))) nPz)) (pZB 24 (pZB 23 (pZL nPAQ) (pZL (pZO (pZQ (pZA (pZA nPBw nPC) nPj)) (pZQ (pZA (pZA (pZA nPAM nPT) nP4) nPC))))) (pZB 25 (pZL (pZQ (pZA (pZA nPBM nPI) nPL))) (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPX nPBN) nPH) nPG))) nPCp)))) (pZB 32 (pZB 29 (pZB 28 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAA (pZD 2)) (pZC (-16) 4)) (pZC (6) 7)) nPAb) nPAB) (pZC (-21) 10)) (pZC (-6) 11)) nPB0) (pZC (-2) 14)) (pZC (16) 16)) (pZC (5) 17)))) nPAD) (pZB 30 nPf (pZB 31 nPA5 nPBU))) (pZB 34 (pZB 33 nPAf (pZL nPD3)) (pZB 35 nPAo (pZB 36 (pZL nPCm) (pZL (pZO (pZQ nPl) (pZQ (pZA nPA nPj)))))))))
private theorem certf2wc0T (c:Int.Internal.Linear.Context) (h:present c tblf2wc0T) : False :=
 sumFalse c tblf2wc0T
  (WD 23 (WD 29 (jI 132227 0x748a) (WD 30 (jI 803731 0x30914040a090a0d39e2c27ad1d0a056f45c1c598) (jI 668304 0x5e528234b005ef98a19545674671bc))) (WD 31 (jI 132484 0xd80045) (WD 32 (WD 29 (jI 132227 0x748a) (jI 799378 0x7fa94105650546715e1f17ccb25402e86244)) (WD 29 (jI 132227 0x748a) (WD 28 (jI 668561 0x5e2b34382043458b3bd30a0c554abc338) (WD 33 (WD 34 (WD 35 (WD 36 (jI 668561 0xa87c51e15921400012546971a2555b38) (jI 525200 0xa207d191024ccdf520c49a726d30)) (jI 398219 0x1a54c8c121041541)) (jI 664209 0x2f6f2b4b6112dc017bec1665595319f6)) (jI 668559 0x2a391100048c5e50084580f9a3d8)))))))
  h (by decide +kernel)
private def tblf2wc0L:=pZB 28 (pZB 14 (pZB 7 (pZB 3 (pZB 1 nP6 (pZB 2 nPv nPAp)) (pZB 5 (pZB 4 nPz nPDs) nPCQ)) (pZB 10 (pZB 8 nPBh (pZB 9 nPBi (pZL (pZQ nPDt)))) nPDT)) (pZB 21 (pZB 17 (pZB 15 nPDu (pZB 16 nPDv nP8)) (pZB 19 (pZB 18 nPCk nPAY) (pZB 20 nPAj nPA4))) (pZB 24 (pZB 22 nPB3 (pZB 23 (pZL (pZQ (pZA nPBw nPR))) (pZL (pZQ (pZA nPBk nPJ))))) (pZB 26 (pZB 25 (pZL (pZQ (pZA (pZA (pZA nPT nP4) nPAC) nPJ))) (pZL (pZQ (pZA nPDM (pZC (-5) 16))))) (pZB 27 (pZL (pZO nPAQ nPA6)) (pZL (pZQ nPDw))))))) (pZB 42 (pZB 35 (pZB 31 (pZB 29 nPB7 (pZB 30 nPDx nPCp)) (pZB 33 (pZB 32 (pZL (pZO nPAV nPDy)) (pZL (pZO nPAV (pZO nPCS (pZO (pZQ nPH) (pZO (pZQ (pZA nPS nPI)) (pZO nPCf (pZO (pZQ nPB8) (pZO nPB6 (pZO nPBI (pZQ (pZA nPd (pZV 2))))))))))))) (pZB 34 (pZL nPDz) (pZL nPD0)))) (pZB 38 (pZB 36 nPf (pZB 37 nPAz nPAZ)) (pZB 40 (pZB 39 (pZL nPD3) (pZL (pZO (pZQ (pZA nPq nPM)) (pZQ (pZA nPs nPL))))) (pZB 41 (pZL nPBu) (pZL nPD2))))) (pZB 49 (pZB 45 (pZB 43 nPDk (pZB 44 (pZL nPDO) nPBT)) (pZB 47 (pZB 46 nPBP nPAl) (pZB 48 nPAf (pZL (pZO (pZQ (pZA (pZK 5) nPM)) (pZQ (pZA nPAa nPL))))))) (pZB 53 (pZB 51 (pZB 50 (pZL nPD1) (pZL nPBo)) (pZB 52 (pZL nPD4) (pZL (pZO (pZQ (pZA nPs nPc)) (pZQ (pZA nPq nPh)))))) (pZB 55 (pZB 54 nPA5 (pZL (pZO (pZQ (pZA (pZK 16) nPJ)) (pZQ (pZA (pZN (pZK 17)) nPR))))) (pZB 56 (pZL (pZO (pZQ (pZA (pZK 8) nPK)) (pZQ (pZA (pZN (pZK 9)) nPD)))) (pZL (pZO (pZQ (pZA nPZ nPW)) (pZQ (pZA nPCC nPa)))))))))
private def bKG:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem certf2wc0L (c:Int.Internal.Linear.Context) (h:present c tblf2wc0L) : False :=
 sumFalse c tblf2wc0L
  (WD 31 (WS 12 2 0x83e824) (WD 31 (jI 398471 0x15810e714093) (WD 32 (WS 12 2 0x840824) (WD 35 (WS 13 3 0x4119040814) (WD 36 (jI 398471 0x16c10e714093) (WD 37 (bKG 0x263e7cfa04ea540bcbc295284007a1402fbe6296559d59c8028ca40287c0b53df1e33c900600a1b2868d0e3449214e58ba40186726163e040b90b051d8141d4a238c01469100c3eb1105780960a8a9398030a4482ef810200a87cd678f2ac100208aaaa971a25a1d17400519c9054f840850018f081000031e102050063c14690c05075288e30051a44030f84080c018f006b900040b0806be0407d02c1dae0112440a1420218030245032fa83441deea344221243a3e231cf449702782074528a892dc93e7a4024a7261dbe04081405791505e0f55031040083214c5552e344be231f348038ce4c317da1bbbdd64801064292ae971a25153ce8b000a33910a1f72160a3b0283a944718028d220187d07857a2f6a062040040c414e8949c544be12a8f000721c9860f15e45417ba06208013d0088531554b8d12f88c7cd200e33930c5f081000031e102050063d0a9091d8141d4a2383010601469120d3eb12da0e09aa2a20498030a4482ef5e13178f550c48204429aaa871e002b237cd200a33930b1f051a430141d4a238c01469100c3df41f40000c7a9091d8141d4a2383010601469120d3eb583b5c02248814284043006048a065e40b042b103405fd584c5ee86241760090a6aaa5c0051288df348028ce4c2c7c2040600c78035c80020584035f0204081020507a202a880106402bf280462217cd200a338e091e2046603bc6b69210009295882010471a103e056201ed048057d404c004d17da8028ca38237c2040000c7840814018fa121a61048ac008091409be102030063c01ae400102c201af840848018f1ac28141d4a2383010601469120d3e0fa030063c022c400102c201af56531411a1ab0d317ba502748afc9100a338f095e57) (WD 31 (bKG 0x291f759a08a82060599de985162a956619c00519c8850f850a142b17b3681781f3bf740847410290861e85828200baf0509f000c34920c1fa87c08fa08910869e108fb64011af844c20028ce3c287e4afc47d2c03f1516052588c940a5988d37ec67700ae328801262910d5f73609887cb9f807e0003c0420a9a20440a91f200a4470138aa150092949070f1846fc37cdfc22a38063184e0b898188160b92e2da6e155000e54920ddf5f047aa94500862094111540a0a011137c621da4c2110cc0020a9241bbde3bf6a02140082a360820c40082f8202840031123c2a7a0bc858411015785521621dccfc6e90106454918a0cfb4f0848f750ecb6800e43900b9f9081c05f9a012d37b9a4a5ac05200204e38217a0c88544100157c435a3be601a1968404465224047cd1e1022fd1ac52e0020891e193c5602fce907243561a62f08a9ce53207f244028ce402a795e640bdaba03011053a1310a4e000a25f4adc028e800721c9864f2bd17b57401240220a74262149c00144be95b8051d000e43930c9f62f0f80bf41042510869e108fb64011af84500519c7850f41790b082202ae6fd9d408a70412680c14ee7884bd9d2ce1d4018672015be10a000063c2141f00c72e23000058302de2b) (bKG 0x7cf9f58bd9a0408102040814380579e50428e9e1097b6401148a7c228028ce3c277e8dca8e043c02200ecf4088647673100102720113f80f008e9fb801080340841389d21680040a48048f2c92878113040a8544e3006158a06dfa87c08fa0851d3c211f6c8022914f844ce0028ce3c287b6fc59f0219181d23a0079d8b3260120059bb166a2fc0b16648bc0576660c00b4149088fe01fe8219c22a78425ed90045229f08a00a338f09df081000031e102050063da3ebe02bc38445b3489788b34522d133800a238f09dfb3449f811e8e08e6129f08e18e2f4f78c400411c884cfd45ef1d102c8104890c4825e041166d1186d0da0018091e16bd06f85e01bc015841114a2088953f80523e02ba8038ca442e798a7d6013c8018008ac4e9c9123424400619c784cf84080c018fa05e07cefdd0209d041a42187a160a0802ebc142940030d248307ea1f023e8214422a78423ed90046be1133800a338f0a1fb7e2cf810c8c0ea1d4762cc980480166ec59a8bf02c59922f015d9983002d052420bc5f33f6800a70048c888d92e23421427e108030923c2a7bc77ed40422128d8208310020502f0405380062247854f41790b082202af91a15feda10a3289dbdad94b614c400409c7842fc18882e7f48428fc001fbdae9166600204e38217c262015f6842b1c49e633696bf9080409c8046f1458057ad224544a13bd30a2c552acc36800a33900a5e57fb6842a44ede24b652d85310010271e10bdf41f40000c7c562f68f4fec7089508208c519e2820348f23c09200a14910a5e38087e0cad0c78125592fc91e6aa4d5e1940146720153d05e42c20880ab97e47f0dd3959c38f920303a9fc3919ee931c97d00821c805efe02fccc04701b4dee69296b02008138e081f92f6817b6afc066aa42850a84119007d5292989c01fc4e400e42910c5ed20d20f8063ae3700feb2a82c6e050770a2a894afc946e6828e69a57400729c906afa42011fdba100161c3d4231730571b000c2724123f13483483e018f0163fcc41830be03de65a8858a20014291c11be142850a142207017e6804b4dee69296b0148008138e085f41580be9d208486ac0044c2f74d3926e0922018672015be10a0f8063aa0d15f809eab4a03aa50d4846f387b21b2792acc900829c7862f842800018e766fd7ef3a40c521a1cd172be10712ed3966df9220186726183cb88c000160c0b7a0c883e410015783e80c018e5d))))))))
  h (by decide +kernel)
theorem xf2wc074
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0 -> 0<n -> 4*((e+n)/4)-e<=tw)
 (va:v=1 -> a=1)
 (mm:Mid72 i k r e w g a M) :
 0<=6*k+5*r-3*e-5*w-2*g+21*i-6*b-16*v+a-(a%2)+2*(g-g%8)+2*tw+M := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= e := by clear * - en;omega
  have f6 : 0 <= 1+(-e) := by clear * - eu;omega
  have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 <= r := by clear * - rn;omega
  have f10 : 0 <= i+k := by clear * - ki;omega
  have f11 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f12 : 0 <= a := by clear * - an;omega
  have f13 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f14 : 0 <= (-4)*(z/4)+z := by clear * - zd;omega
  have f15 : 0 <= (4)*(z/4)+(-z) := by clear * - zd;omega
  have f16 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f17 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f18 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f19 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f20 : 0 <= g := by clear * - g0;omega
  have f21 : 0 <= (-g) := by clear * - g0;omega
  have f22 : 0 <= i+r+(-w) := by clear * - wi;omega
  have f23 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f24 : 0 <= 3+(4)*((e-u)/4)+(-e)+u := by clear * - ;omega
  have f25 : 0 <= 2+tw := by clear * - tl;omega
  have f26 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f27 : 0 <= M+i := by clear * - mr;omega
  have f28 : (0 <= (-1)+(-k) \/ (0 <= (-1)+k \/ (0 <= (-r) \/ (0 <= (-2)+r \/ (0 <= (-1)+g \/ (0 <= (-1)+(-g) \/ (0 <= (-1)+(-w) \/ (0 <= (-1)+w \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ 0 <= (-2)+M)))))))))) := by clear * - mz;first | omega | (by_contra! tmp;have a0:=mz (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f29 : 0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w := by clear * - bad g0;omega
  have f30 : (0 <= (-1)+(-(g/8)) \/ 0 <= (g/8)) := by clear * - ;omega
  have f31 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  have f32 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f33 : (0 <= (-1)+(-tw) \/ 0 <= tw) := by clear * - ;omega
  have f34 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ;omega
  have f35 : (0 <= (-b) \/ 0 <= (-1)+b) := by clear * - ;omega
  have f36 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f37 : (0 <= (-1)+((r-e)/2)+(-((e-u)/4))+(3)*(z/4)+b+e+(-4)*i+(-k)+(-2)*r+(-u)+(4)*v+(2)*w \/ 0 <= (-((r-e)/2))+((e-u)/4)+(-3)*(z/4)+(-b)+(-e)+(4)*i+k+(2)*r+u+(-4)*v+(-2)*w) := by clear * - ;omega
  have f38 : (0 <= (-1)+(3)*(g/8)+(-2)*b+(-e)+(4)*i+(2)*k+r+(-4)*v+(-w) \/ 0 <= (-3)*(g/8)+(2)*b+e+(-4)*i+(-2)*k+(-r)+(4)*v+w) := by clear * - ;omega
  have f39 : (0 <= (-1)+(2)*(g/8)+((e-u)/4)+(z/4)+i+k+(-2)*v \/ 0 <= (-2)*(g/8)+(-((e-u)/4))+(-(z/4))+(-i)+(-k)+(2)*v) := by clear * - ;omega
  have f40 : (0 <= 3+(-k) \/ 0 <= (-4)+k) := by clear * - ;omega
  have f41 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f42 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ;omega
  have f43 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f44 : (0 <= 1+(-w) \/ 0 <= (-2)+w) := by clear * - ;omega
  exact certf2wc0A (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL M) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL ((e-u)/4))) (pZB 7 (pZL (z/4)) (pZB 8 (pZL a) (pZL b))))) (pZB 14 (pZB 11 (pZB 10 (pZL e) (pZL g)) (pZB 12 (pZL i) (pZB 13 (pZL k) (pZL r)))) (pZB 16 (pZB 15 (pZL tw) (pZL u)) (pZB 17 (pZL v) (pZB 18 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩,⟨⟨⟨f33,⟨f34,f35⟩⟩,⟨f36,⟨f37,f38⟩⟩⟩,⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩⟩⟩⟩
 ·have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= e := by clear * - en;omega
  have f6 : 0 <= 1+(-e) := by clear * - eu;omega
  have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 <= a := by clear * - an;omega
  have f11 : 0 <= z := by clear * - zn;omega
  have f12 : 0 <= (-4)*(g/4)+g := by clear * - gd;omega
  have f13 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f14 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f16 : 0 <= (-2)*(a/2)+a := by clear * - ;omega
  have f17 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f18 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f19 : (0 <= i+r+(-w) \/ (0 <= (-e)+(2)*g+(2)*i+r+(-2)*w \/ 0 <= 4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)) := by clear * - ml;omega
  have f20 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f21 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f22 : 0 <= (-z) := by clear * - zz;omega
  have f23 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f24 : 0 <= (-g)+r := by clear * - far;omega
  have f25 : (0 <= i+r+(-w) \/ 0 <= (-a)+(-2)*g+r+w) := by clear * - far;omega
  have f26 : (0 <= i+r+(-w) \/ 0 <= a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f27 : 0 <= 3+(4)*((e-u)/4)+(-e)+u := by clear * - ;omega
  have f28 : 0 <= 2+tw := by clear * - tl;omega
  have f29 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f30 : (0 <= (-v) \/ 0 <= 1+(-a)) := by clear * - va ii iv vn;first | omega | (by_contra! tmp;have a0:=va (by omega);omega)
  have f31 : 0 <= M+i := by clear * - mr;omega
  have f32 : (0 <= (-g) \/ (0 <= 2+(-r) \/ (0 <= (-e) \/ (0 <= (-2)+e \/ (0 <= (-2)+a \/ ((0 <= (-1)+i \/ 0 <= (-1)+(-i)) \/ 0 <= (-2)+M)))))) := by clear * - mo;first | omega | (by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f33 : (0 <= (-1)+(-e) \/ (0 <= (-1)+e \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ (0 <= 1+(-a) \/ (0 <= (-3)+a \/ 0 <= (-2)+M)))))) := by clear * - me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f34 : 0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w := by clear * - bad ge;omega
  have f35 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f36 : (0 <= (-a) \/ 0 <= (-1)+a) := by clear * - ;omega
  have f37 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ;omega
  have f38 : (0 <= 3+(-k) \/ 0 <= (-4)+k) := by clear * - ;omega
  have f39 : (0 <= 2+(-((r-e)/2)) \/ 0 <= (-3)+((r-e)/2)) := by clear * - ;omega
  have f40 : (0 <= (-2)+(-((e-u)/4)) \/ 0 <= 1+((e-u)/4)) := by clear * - ;omega
  have f41 : (0 <= (-2)+(-(a/2))+(-(g/4))+(2)*(g/8)+(-e)+(-g)+(2)*i+k+r+(-2)*v \/ 0 <= 1+(a/2)+(g/4)+(-2)*(g/8)+e+g+(-2)*i+(-k)+(-r)+(2)*v) := by clear * - ;omega
  have f42 : (0 <= (-(a/2)) \/ 0 <= (-1)+(a/2)) := by clear * - ;omega
  have f43 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f44 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  exact certf2wc0B (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL M) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL ((e-u)/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL i)) (pZB 12 (pZL k) (pZL r))) (pZB 15 (pZB 14 (pZL tw) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩,⟨⟨⟨f33,⟨f34,f35⟩⟩,⟨f36,⟨f37,f38⟩⟩⟩,⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩⟩⟩⟩
 ·have tn:=tn (by omega) (by omega)
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= 1+(-e) := by clear * - eu;omega
  have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 <= r := by clear * - rn;omega
  have f9 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 <= a := by clear * - an;omega
  have f11 : 0 <= z := by clear * - zn;omega
  have f12 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f13 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f15 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f16 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f17 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f18 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f19 : 0 <= (-z) := by clear * - zz;omega
  have f20 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21 : 0 <= u := by clear * - near;omega
  have f22 : 0 <= (-u) := by clear * - near;omega
  have f23 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f24 : 0 <= (-4)*((e+n)/4)+e+tw := by clear * - tn;omega
  have f25 : 0 <= 3+(4)*((e+n)/4)+(-e)+(-n) := by clear * - tn;omega
  have f26 : 0 <= M+i := by clear * - mr;omega
  have f27 : 0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w := by clear * - bad ge;omega
  have f28 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f29 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f30 : (0 <= 1+(-((e+n)/4)) \/ 0 <= (-2)+((e+n)/4)) := by clear * - ;omega
  have f31 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  have f32 : (0 <= (-((e+n)/4)) \/ 0 <= (-1)+((e+n)/4)) := by clear * - ;omega
  have f33 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ;omega
  have f34 : (0 <= (-b) \/ 0 <= (-1)+b) := by clear * - ;omega
  have f35 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f36 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ;omega
  exact certf2wc0T (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL M) (pZL ((e+n)/4)))) (pZB 6 (pZB 5 (pZL (g/8)) (pZL ((r-e)/2))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 14 (pZB 11 (pZB 10 (pZL g) (pZL i)) (pZB 12 (pZL k) (pZB 13 (pZL n) (pZL r)))) (pZB 16 (pZB 15 (pZL tw) (pZL u)) (pZB 17 (pZL v) (pZB 18 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩⟩
 ·have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= e := by clear * - en;omega
  have f6 : 0 <= 1+(-e) := by clear * - eu;omega
  have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 <= a := by clear * - an;omega
  have f11 : 0 <= z := by clear * - zn;omega
  have f12 : 0 <= (-4)*(g/4)+g := by clear * - gd;omega
  have f13 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f14 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f16 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f17 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f18 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f19 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f20 : 0 <= (-z) := by clear * - zz;omega
  have f21 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f23 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f24 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f25 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f26 : (0 <= (-v) \/ 0 <= 1+(-a)) := by clear * - high ii iv vn;omega
  have f27 : 0 <= 3+(4)*((e-u)/4)+(-e)+u := by clear * - ;omega
  have f28 : 0 <= 2+tw := by clear * - tl;omega
  have f29 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f30 : 0 <= M+i := by clear * - mr;omega
  have f31 : (0 <= (-g) \/ (0 <= 2+(-r) \/ (0 <= (-e) \/ (0 <= (-2)+e \/ (0 <= (-2)+a \/ ((0 <= (-1)+i \/ 0 <= (-1)+(-i)) \/ 0 <= (-2)+M)))))) := by clear * - mo;first | omega | (by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f32 : (0 <= (-g) \/ (0 <= 2+(-r) \/ (0 <= (-e) \/ (0 <= (-2)+e \/ (0 <= (-1)+a \/ (0 <= (-1)+(-a) \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ 0 <= (-3)+M)))))))) := by clear * - mt;first | omega | (by_contra! tmp;have a0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f33 : (0 <= (-1)+(-e) \/ (0 <= (-1)+e \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ (0 <= 1+(-a) \/ (0 <= (-3)+a \/ 0 <= (-2)+M)))))) := by clear * - me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f34 : 0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w := by clear * - bad ge;omega
  have f35 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f36 : (0 <= 2+(-r) \/ 0 <= (-3)+r) := by clear * - ;omega
  have f37 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f38 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ;omega
  have f39 : (0 <= 4+(-u) \/ 0 <= (-5)+u) := by clear * - ;omega
  have f40 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f41 : (0 <= (-2)+(-((e-u)/4)) \/ 0 <= 1+((e-u)/4)) := by clear * - ;omega
  have f42 : (0 <= 1+(-a) \/ 0 <= (-2)+a) := by clear * - ;omega
  have f43 : (0 <= 4+(-g) \/ 0 <= (-5)+g) := by clear * - ;omega
  have f44 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f45 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f46 : (0 <= (-a) \/ 0 <= (-1)+a) := by clear * - ;omega
  have f47 : (0 <= (-(g/8)) \/ 0 <= (-1)+(g/8)) := by clear * - ;omega
  have f48 : (0 <= 5+(-u) \/ 0 <= (-6)+u) := by clear * - ;omega
  have f49 : (0 <= 3+(-k) \/ 0 <= (-4)+k) := by clear * - ;omega
  have f50 : (0 <= (-(a/2)) \/ 0 <= (-1)+(a/2)) := by clear * - ;omega
  have f51 : (0 <= 2+(-(g/4)) \/ 0 <= (-3)+(g/4)) := by clear * - ;omega
  have f52 : (0 <= (-5)+(-((e-u)/4)) \/ 0 <= 4+((e-u)/4)) := by clear * - ;omega
  have f53 : (0 <= 1+(-(g/8)) \/ 0 <= (-2)+(g/8)) := by clear * - ;omega
  have f54 : (0 <= 16+(-w) \/ 0 <= (-17)+w) := by clear * - ;omega
  have f55 : (0 <= 8+(-k) \/ 0 <= (-9)+k) := by clear * - ;omega
  have f56 : (0 <= (g/4)+(-((r-e)/2)) \/ 0 <= (-1)+(-(g/4))+((r-e)/2)) := by clear * - ;omega
  exact certf2wc0L (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL M) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL ((e-u)/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL i)) (pZB 12 (pZL k) (pZL r))) (pZB 15 (pZB 14 (pZL tw) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f51,f52⟩⟩,⟨⟨f53,f54⟩,⟨f55,f56⟩⟩⟩⟩⟩⟩
private def tblf2faA:=pZB 11 (pZB 5 (pZB 2 (pZB 1 nPAd (pZL (pZQ (pZA nPc nPI)))) (pZB 3 (pZL (pZQ (pZA (pZA nPF nPH) nPK))) (pZB 4 (pZL nPA6) (pZL (pZQ (pZA (pZA nP7 nPi) nPT)))))) (pZB 8 (pZB 6 (pZL (pZQ (pZA (pZA nPx nPe) nPY))) (pZB 7 nP6 (pZL (pZQ (pZA nPI nPE))))) (pZB 9 (pZL (pZQ (pZA (pZA (pZA (pZA nPc nPAb) nPAB) nPBA) nPG))) (pZB 10 (pZL nPAx) nPCr)))) (pZB 16 (pZB 13 (pZB 12 nPDf (pZL (pZQ (pZA (pZA (pZK 7) (pZC (8) 2)) nPV)))) (pZB 14 nPv (pZB 15 (pZL (pZQ nPV)) (pZL (pZQ (pZA (pZA nPI nPT) nPG)))))) (pZB 19 (pZB 17 (pZL (pZO (pZQ nPK) (pZQ (pZA nPS nPT)))) (pZB 18 (pZL (pZO (pZQ (pZA (pZA (pZA nPZ nPE) nPY) nPB)) (pZQ (pZA (pZA (pZA nPZ nPQ) nPT) nPG)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCs (pZC (-24) 2)) (pZC (6) 5)) (pZC (2) 6)) (pZC (6) 7)) (pZC (-19) 8)) (pZC (-8) 9)) (pZC (-6) 10)) (pZC (20) 11)) (pZC (4) 12)))))) (pZB 20 (pZL nPBf) (pZB 21 nPf nPAs))))
private theorem certf2faA (c:Int.Internal.Linear.Context) (h:present c tblf2faA) : False :=
 sumFalse c tblf2faA
  (WD 19 (jI 398467 0xf500c) (WD 16 (WD 17 (WD 20 (jI 132227 0x6029) (WD 21 (jI 132228 0xf0023) (jI 664205 0xc62f0185c2c2c02e94ab10))) (WD 21 (jI 132228 0xf0023) (WD 20 (jI 132227 0x6029) (jI 664203 0x18c5e0313a5806d794580)))) (jI 664204 0x5e04b4b91846009a30844)))
  h (by decide +kernel)
private def tblf2faB:=pZB 20 (pZB 10 (pZB 5 (pZB 2 nPCG (pZB 3 nPBp (pZB 4 nPy nPD5))) (pZB 7 (pZB 6 nPv (pZL (pZQ nPD6))) (pZB 8 nPBH (pZB 9 nPz nPCH)))) (pZB 15 (pZB 12 (pZB 11 (pZL (pZQ nPD7)) (pZL (pZQ nPD8))) (pZB 13 nPCr (pZB 14 (pZL (pZQ (pZA (pZA nPZ nPAU) nPB))) nPD9))) (pZB 17 (pZB 16 nPCK nPAu) (pZB 18 nPCL (pZB 19 nPAv (pZL nPAQ)))))) (pZB 30 (pZB 25 (pZB 22 (pZB 21 nPEA nPCh) (pZB 23 (pZL (pZO (pZQ (pZA (pZC (-5) 8) nPBY)) (pZQ (pZA (pZA nP3 nPD) nPL)))) (pZB 24 (pZL (pZO (pZQ (pZA (pZA nPE nPD) nPM)) (pZQ (pZA (pZA (pZA nPh nPAn) nPK) nPM)))) (pZL (pZQ (pZA (pZA (pZA (pZA nPEB (pZC (-8) 10)) (pZC (-6) 11)) (pZC (20) 13)) (pZC (4) 14))))))) (pZB 27 (pZB 26 nPf (pZL (pZO (pZQ (pZA nPX nPM)) (pZQ (pZA nPm nPL))))) (pZB 28 (pZL nPCY) (pZB 29 nPAk nPBD)))) (pZB 35 (pZB 32 (pZB 31 (pZL (pZO (pZQ (pZA nPU nPY)) (pZQ (pZA nPd nPT)))) nPAl) (pZB 33 nPAc (pZB 34 nPAo nPAO))) (pZB 37 (pZB 36 (pZL nPB4) (pZL nPBo)) (pZB 38 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPX nPk) nPZ) nPAg) (pZC (6) 3)) nPW) nPi) nPb) nPH) nPAW) nP2) nPD) (pZC (-4) 13)) nPM)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPm (pZD 0)) nPp) nPAh) (pZC (-6) 3)) nPa) nPe) nPV) nPI) (pZC (-3) 9)) nPAe) nPK) (pZC (4) 13)) nPL)))) (pZB 39 nPAN (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPF nPZ) (pZC (-3) 2)) (pZC (6) 3)) nPi) nPb) nP3) nPAW) nPT) nPu) (pZC (-3) 13))) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPS nPp) (pZC (3) 2)) (pZC (-6) 3)) nPe) nPV) nPAn) (pZC (-3) 9)) nPY) nPA1) (pZC (3) 13))))))))))
private theorem certf2faB (c:Int.Internal.Linear.Context) (h:present c tblf2faB) : False :=
 sumFalse c tblf2faB
  (WD 22 (jI 664205 0x1315dbc85e68f009e0fb194c) (WD 25 (jI 132227 0x64e7) (WD 26 (jI 533133 0x5980ad5d12e00fd4b484a4) (WD 27 (jI 787343 0x22140780c8a5777b3ca20b089615640000) (WD 28 (jI 132227 0x418e) (WD 29 (WD 30 (WD 31 (WD 32 (jI 263052 0x8c00e0846120b21) (jI 533388 0x6857009616a0bbca2c93)) (jI 533388 0x137009616a0bbca2c906a)) (WD 33 (WD 34 (WD 23 (jI 664461 0xc1b47cc00c509daef2d8b288) (WD 35 (jI 664462 0x860da3e818a6276b84b2d8b2c8) (WD 36 (WS 13 3 0x412108c81e) (jI 533387 0x6017c25859b9bbd7241148)))) (jI 533387 0x5c047c02585bbbd7241148)) (WD 37 (jI 263051 0x36e88027ad0848c30) (WD 23 (jI 533135 0x6007800fe63082af210914422) (WD 38 (jI 533135 0x10c02fcc62615790848a003c28) (WD 39 (jI 263305 0x35600541562540) (jI 664209 0x1623003d3017c6a61d8941e2445a9b98c))))))) (jI 533388 0x33c0258ca0be8b049148)))))))
  h (by decide +kernel)
private def tblf2faT:=pZB 16 (pZB 8 (pZB 4 nPC9 (pZB 6 (pZB 5 (pZL (pZQ (pZA nPCi nPM))) (pZL (pZQ nPDA))) nPDB)) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ (pZA nPE nPT))) (pZL (pZQ nPDD))) (pZB 11 nPBH nPAL)) (pZB 14 (pZB 13 nPCH nPCI) (pZB 15 nPCJ nPCK)))) (pZB 24 (pZB 20 (pZB 18 (pZB 17 nPAu nPCL) (pZB 19 nPBG (pZL (pZQ (pZA nPb nPM))))) (pZB 22 (pZB 21 nPy (pZL nPAw)) (pZB 23 (pZL nPDF) nPDG))) (pZB 28 (pZB 26 (pZB 25 nPDH (pZL nPDI)) (pZB 27 (pZL (pZQ (pZA (pZA (pZA (pZA nPEB (pZC (-8) 10)) (pZC (-6) 12)) (pZC (20) 14)) nPA8))) nPAf)) (pZB 30 (pZB 29 nPf (pZL nPBu)) (pZB 31 nPAc (pZB 32 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPAt nPV) nPI) nPK) nPL)) (pZQ (pZA (pZA (pZA (pZA nPa nPb) nPH) nPD) nPM)))) nPAo)))))
private def bKH:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 1
private theorem certf2faT (c:Int.Internal.Linear.Context) (h:present c tblf2faT) : False :=
 sumFalse c tblf2faT
  (bKH 0x163060c183070d9e7c53d0defc0c05a42004d2800208a3c20f717c27a04bd7e00b80e0815009c24400c328f097dc228008120c0bf74c993e64c9c4030cb1070d522ee2cd2440008238d073ee66e6418d67e82f621802ea5b900208a4422f708a002048302fe0ca058067832824019c604c09000812140ef70216486091610014747804003400b8864018852013fb8450010241817f065044033bc64c9f3264e1610990062f40b648da970280200e341ef708a002048302fe0ca058067832824019c604c09000812140ef148022383062428115c102284854c10b00a339109fe0ca08806762890840a21721004038b057e0c2058067830824019db3879f14f437bf030169080134a0008228f083dc228008120c0bfe41d98c006048403be0c208806760c183060e1b3cf8a7a1bdf8180b484009a500041147841ec2f005a52bdd2634c8118001467180efb8450010241817ec99326504c45442d7550ec252c382c6c6402f081a60018052215fc1940b00cf065048033c084a139432eeee13583a307c56017467200061948855f065044033c1840b00cf061048033b670f3e29e86f7e0602d210026940010451e107b8450010241817fc83b31800c0908077c1841100ce4f)
  h (by decide +kernel)
private def tblf2faL:=pZB 25 (pZB 12 (pZB 6 (pZB 3 (pZB 1 nPAP (pZB 2 nPAd nPCh)) (pZB 4 nPz (pZB 5 nPBx (pZL nPBX)))) (pZB 9 (pZB 7 (pZL (pZQ nPDl)) (pZB 8 (pZL (pZQ nPDm)) (pZL (pZQ (pZA (pZA nPDn nPAC) nPJ))))) (pZB 10 nPv (pZB 11 nPBQ (pZL (pZQ (pZA (pZC (-4) 2) nPT))))))) (pZB 18 (pZB 15 (pZB 13 nPEC (pZB 14 nPBy nPBz)) (pZB 16 nPCr (pZB 17 (pZL (pZQ (pZA (pZA nPZ nPBZ) nPL))) (pZL (pZQ (pZA (pZA nPF (pZC (2) 6)) nPM)))))) (pZB 21 (pZB 19 nPCj (pZB 20 nPCa nPCc)) (pZB 23 (pZB 22 nPAu (pZL (pZQ nPCt))) (pZB 24 nPA4 (pZL (pZQ (pZA nPE nPN)))))))) (pZB 38 (pZB 31 (pZB 28 (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPV nPAe) nPC) nPR))) (pZB 27 (pZL (pZQ (pZA (pZA (pZA nPb nP2) nPO) nPJ))) nPDi)) (pZB 29 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPU nPAM) (pZC (4) 10)) (pZC (5) 11)) (pZC (4) 13)) (pZC (-5) 16)))) (pZB 30 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCs (pZC (-24) 3)) (pZC (6) 8)) (pZC (-6) 9)) (pZC (6) 10)) (pZC (-19) 11)) (pZC (-8) 12)) (pZC (-6) 13)) (pZC (20) 15)) nPA0))) nPf))) (pZB 34 (pZB 32 (pZL nPDc) (pZB 33 (pZL (pZO (pZQ (pZA nPF nPM)) (pZQ (pZA nPS nPL)))) nPAl)) (pZB 36 (pZB 35 (pZL (pZO (pZQ (pZA nPX nPO)) (pZQ (pZA nPm nPC)))) nPAZ) (pZB 37 nPAN nPAO)))) (pZB 44 (pZB 41 (pZB 39 nPBP (pZB 40 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPA nPAg) nPK) nPO) nPP) nPR)) (pZQ (pZA (pZA (pZA (pZA nPAh nPD) nPC) nPN) nPJ)))) nPAz)) (pZB 42 nPAI (pZB 43 nPAc (pZL (pZO (pZQ (pZA (pZA nPU nPO) nPP)) (pZQ (pZA (pZA nPd nPC) nPN))))))) (pZB 47 (pZB 45 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPU nPk) nPZ) nPAg) (pZC (6) 3)) nPH) nPE) nPY) nPBY) nP4) nPC) nPAC) nPJ)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPd (pZD 0)) nPp) nPAh) (pZC (-6) 3)) nPI) nPQ) nPT) nPBA) nPB2) nPO) nPA8) nPR)))) (pZB 46 nPAf (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPA nPBN) nPa) nPE) nPO) nPP)) (pZQ (pZA (pZA (pZA (pZA nPBM nPW) nPQ) nPC) nPN)))))) (pZB 49 (pZB 48 (pZL (pZO (pZQ (pZA (pZA nPED nPC) nPN)) (pZQ (pZA (pZA nPEE nPO) nPP)))) (pZL (pZO (pZQ (pZA (pZA (pZA nPED nPD) nPC) nPN)) (pZQ (pZA (pZA (pZA nPEE nPK) nPO) nPP))))) (pZB 50 (pZL nPCg) (pZL (pZO (pZQ (pZA (pZA nPA nPAK) nPi)) (pZQ (pZA nPAJ nPe)))))))))
private def bKI:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem certf2faL (c:Int.Internal.Linear.Context) (h:present c tblf2faL) : False :=
 sumFalse c tblf2faL
  (bKI 0x3c7d02144914234c4aaa70228503aafbca920e28d8e000a338f08de55ab97b062c8703e4983e03fb003497863fe31627d90e74c3140018672417ba0c8826411015ef104087e04fc06b5924200033482014471e11bd8b006b33180201100302c402ef60c01accc840430000c0b100bb9407ec0a508046c02e86aa0520030146840e82d2129054057d89c61b4500fc325a148eca138008138e07df54d411b65100010122013781a0450020584035e94a2ea3e600e8522f59d1a04d95124b100c338e091e974e3c4de11289183147260a5606276e4c45c80390e442d7823c4a0c4144c41004048a059e50a70bf6604388749dc2d262b1282c22194430316000729c8860f4260f85c5f110c02525c5463428d1c648080519c804ceb3a2c79166022ab070c9852601fa9c00100720133d2476959808aae9a567040a008038c071c80ba5d26393009418af18b1a7d23244028ce402678c404a21060040b0a07bc894792b026c22012600c29100abcc24d5810ac104006148704de750e1c5ab86019a0174d8132b14a0008038f085e954ac50a11de30001fdd34ace081401007180fb99ba9540a8a0020243824e3227e492a02459106600c09140cbac4b7015c2091080a79880309c6036e39b600b9a136600c090e0a3afc3bc9810d1d38877172984cae0e1b8238f874801c10880729c986ae8212101044057a2140780d8a1757d3ca20b28814312b2000000601c8056e28300d4298174d12507040940010071c103b6848010241816e41)
  h (by decide +kernel)
theorem xf2fa74
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (flat:g=4 -> z=0 -> u=0 -> 2<=D /\ (4<=n -> 6<=D)) :
 0<=8*k+6*r-2*e-4*w-6*g+19*i-6*b-20*v+2*a-2*(a%2)+4*(1*D)+3*(g-g%8)+8*(if 0<g then e else 0) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= (-b)+i := by clear * - bi;omega
  have f2 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f3 : 0 <= 1+(-e) := by clear * - eu;omega
  have f4 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f5 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f6 : 0 <= r := by clear * - rn;omega
  have f7 : 0 <= i+k := by clear * - ki;omega
  have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 <= a := by clear * - an;omega
  have f10 : 0 <= 1+D := by clear * - lo;omega
  have f11 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f12 : 0 <= 7+(8)*(g/8)+(-g) := by clear * - ;omega
  have f13 : 0 <= g := by clear * - g0;omega
  have f14 : 0 <= (-g) := by clear * - g0;omega
  have f15 : 0 <= i+r+(-w) := by clear * - wi;omega
  have f16 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f17 : (0 <= D+k+(-r)+w \/ 0 <= D+(-k)+r+(-w)) := by clear * - zl;omega
  have f18 : 0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(2)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w := by clear * - bad g0;omega
  have f19 : (0 <= (-1)+(-(g/8)) \/ 0 <= (g/8)) := by clear * - ;omega
  have f20 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f21 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  exact certf2faA (pZB 6 (pZB 3 (pZB 1 (pZL (a/2)) (pZB 2 (pZL D) (pZL (g/8)))) (pZB 4 (pZL ((r-e)/2)) (pZB 5 (pZL a) (pZL b)))) (pZB 9 (pZB 7 (pZL e) (pZB 8 (pZL g) (pZL i))) (pZB 11 (pZB 10 (pZL k) (pZL r)) (pZB 12 (pZL v) (pZL w))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= e := by clear * - en;omega
  have f6 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f7 : 0 <= a := by clear * - an;omega
  have f8 : 0 <= z := by clear * - zn;omega
  have f9 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f10 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f11 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f12 : 0 <= 1+D := by clear * - lo;omega
  have f13 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f14 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f15 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f16 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f17 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f18 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f19 : 0 <= (-z) := by clear * - zz;omega
  have f20 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21 : 0 <= (-g)+r := by clear * - far;omega
  have f22 : (0 <= (-5)*g+(4)*r \/ 0 <= (-2)*g+r+w) := by clear * - far;omega
  have f23 : (0 <= i+r+(-w) \/ 0 <= a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f24 : 0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w := by clear * - bad ge;omega
  have f25 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f26 : (0 <= 3+(-w) \/ 0 <= (-4)+w) := by clear * - ;omega
  have f27 : (0 <= 1+(-u) \/ 0 <= (-2)+u) := by clear * - ;omega
  have f28 : (0 <= (-(u/2)) \/ 0 <= (-1)+(u/2)) := by clear * - ;omega
  have f29 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ;omega
  have f30 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ;omega
  have f31 : (0 <= (-b) \/ 0 <= (-1)+b) := by clear * - ;omega
  have f32 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f33 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f34 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f35 : (0 <= 1+(-a) \/ 0 <= (-2)+a) := by clear * - ;omega
  have f36 : (0 <= (-(a/2)) \/ 0 <= (-1)+(a/2)) := by clear * - ;omega
  have f37 : (0 <= 3+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-(u/2))+(-b)+e+(-g)+(3)*i+(2)*k+r+(-4)*v+(-w) \/ 0 <= (-4)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+(u/2)+b+(-e)+g+(-3)*i+(-2)*k+(-r)+(4)*v+w) := by clear * - ;omega
  have f38 : (0 <= (-a) \/ 0 <= (-1)+a) := by clear * - ;omega
  have f39 : (0 <= 1+D+(-3)*(g/4)+(6)*(g/8)+(-b)+e+(-2)*g+(3)*i+k+(2)*r+(-3)*v \/ 0 <= (-2)+(-D)+(3)*(g/4)+(-6)*(g/8)+b+(-e)+(2)*g+(-3)*i+(-k)+(-2)*r+(3)*v) := by clear * - ;omega
  exact certf2faB (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL (u/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL r))) (pZB 14 (pZB 13 (pZL u) (pZL v)) (pZB 15 (pZL w) (pZL z))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 <= r := by clear * - rn;omega
  have f8 : 0 <= i+k := by clear * - ki;omega
  have f9 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 <= a := by clear * - an;omega
  have f11 : 0 <= z := by clear * - zn;omega
  have f12 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f13 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f15 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f16 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f17 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f18 : 0 <= (-z) := by clear * - zz;omega
  have f19 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f20 : 0 <= u := by clear * - near;omega
  have f21 : 0 <= (-u) := by clear * - near;omega
  have f22 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f23 : 0 <= D+(-g)+i+r := by clear * - near;omega
  have f24 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-1)+z \/ (0 <= (-1)+(-z) \/ (0 <= 3+(-n) \/ 0 <= (-6)+D))))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f25 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-1)+z \/ (0 <= (-1)+(-z) \/ 0 <= (-2)+D)))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f26 : 0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w := by clear * - bad ge;omega
  have f27 : (0 <= (-(g/8)) \/ 0 <= (-1)+(g/8)) := by clear * - ;omega
  have f28 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f29 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ;omega
  have f30 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f31 : (0 <= (-1)+(-((r-e)/2))+(-e)+g+(-n)+v \/ 0 <= ((r-e)/2)+e+(-g)+n+(-v)) := by clear * - ;omega
  have f32 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  exact certf2faT (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL n))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= 1+(-e) := by clear * - eu;omega
  have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 <= a := by clear * - an;omega
  have f10 : 0 <= z := by clear * - zn;omega
  have f11 : 0 <= (-4)*(g/4)+g := by clear * - gd;omega
  have f12 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f13 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f15 : 0 <= 1+D := by clear * - lo;omega
  have f16 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f17 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f18 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f19 : 0 <= (-4)*(u/4)+u := by clear * - ;omega
  have f20 : 0 <= 3+(4)*(u/4)+(-u) := by clear * - ;omega
  have f21 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f22 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f23 : 0 <= (-z) := by clear * - zz;omega
  have f24 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f25 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f26 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f27 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f28 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f29 : 0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w := by clear * - bad ge;omega
  have f30 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f31 : (0 <= 3+(-w) \/ 0 <= (-4)+w) := by clear * - ;omega
  have f32 : (0 <= 1+(-u) \/ 0 <= (-2)+u) := by clear * - ;omega
  have f33 : (0 <= (-(u/2)) \/ 0 <= (-1)+(u/2)) := by clear * - ;omega
  have f34 : (0 <= 3+(-r) \/ 0 <= (-4)+r) := by clear * - ;omega
  have f35 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f36 : (0 <= (-(u/4)) \/ 0 <= (-1)+(u/4)) := by clear * - ;omega
  have f37 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f38 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f39 : (0 <= (-1)+(-2)*(g/4)+(-i)+(-r)+v+w \/ 0 <= (2)*(g/4)+i+r+(-v)+(-w)) := by clear * - ;omega
  have f40 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ;omega
  have f41 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f42 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f43 : (0 <= 2+(-r)+v \/ 0 <= (-3)+r+(-v)) := by clear * - ;omega
  have f44 : (0 <= 2+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-b)+e+(-g)+(4)*i+(2)*k+r+(-4)*v+(-w) \/ 0 <= (-3)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+b+(-e)+g+(-4)*i+(-2)*k+(-r)+(4)*v+w) := by clear * - ;omega
  have f45 : (0 <= (-(g/8)) \/ 0 <= (-1)+(g/8)) := by clear * - ;omega
  have f46 : (0 <= (-1)+(4)*(g/8)+((r-e)/2)+e+(-r)+v \/ 0 <= (-4)*(g/8)+(-((r-e)/2))+(-e)+r+(-v)) := by clear * - ;omega
  have f47 : (0 <= (-1)+(4)*(g/8)+e+(-g)+r+(-v) \/ 0 <= (-4)*(g/8)+(-e)+g+(-r)+v) := by clear * - ;omega
  have f48 : (0 <= (-1)+(4)*(g/8)+e+(-g)+i+r+(-v) \/ 0 <= (-4)*(g/8)+(-e)+g+(-i)+(-r)+v) := by clear * - ;omega
  have f49 : (0 <= 3+(-(u/4)) \/ 0 <= (-4)+(u/4)) := by clear * - ;omega
  have f50 : (0 <= (-1)+(2)*(u/4)+(-(u/2)) \/ 0 <= (-2)*(u/4)+(u/2)) := by clear * - ;omega
  exact certf2faL (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL (u/4))) (pZB 7 (pZL (u/2)) (pZB 8 (pZL a) (pZL b))))) (pZB 13 (pZB 11 (pZB 10 (pZL e) (pZL g)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨⟨f34,f35⟩,⟨f36,f37⟩⟩⟩⟩,⟨⟨⟨f38,⟨f39,f40⟩⟩,⟨f41,⟨f42,f43⟩⟩⟩,⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩⟩⟩⟩
private def tblf2fbA:=pZB 18 (pZB 9 (pZB 4 (pZB 2 nPBE (pZB 3 nPAX nPDK)) (pZB 6 (pZB 5 nPAG nPC1) (pZB 7 nPC2 (pZB 8 nPAq nPC3)))) (pZB 13 (pZB 11 (pZB 10 nPBb nP1) (pZB 12 nPAL nPBS)) (pZB 15 (pZB 14 nPBc nPBd) (pZB 16 nPCu (pZB 17 (pZL (pZQ (pZA (pZA nPk nPAJ) nPC))) nPCD))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 nPAi (pZL (pZO (pZQ (pZA (pZA nPCR nPD) nPAR)) (pZQ (pZA (pZA nPu nPG) nPAR))))) (pZB 21 (pZL (pZO (pZQ (pZA (pZA nP2 nPB) nPA2)) (pZQ (pZA (pZA nPEF nPB) nPN)))) nP9)) (pZB 24 (pZB 23 (pZL nPAV) (pZL (pZO (pZQ nPM) (pZQ (pZA nPS nPB))))) (pZB 25 (pZL (pZQ (pZA (pZA (pZC (-4) 4) nPI) nPO))) (pZB 26 (pZL (pZQ (pZA nPDW nPC))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCv (pZC (-3) 7)) (pZC (82) 8)) (pZC (41) 9)) (pZC (-100) 10)) (pZC (-41) 11)) (pZC (-41) 12)) (pZC (100) 14)) (pZC (11) 15)) (pZC (-85) 16)))))))) (pZB 31 (pZB 29 (pZB 28 nPAs (pZL nPDJ)) (pZB 30 nPBU nPAz)) (pZB 33 (pZB 32 (pZL nPBf) nPAk) (pZB 34 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPg nPh) nPH) nPT) nPB) nPM) nPN)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPCB nPc) nPI) nPY) nPG) nPL) nPP)))) (pZB 35 nPAD (pZL (pZO (pZQ (pZA nPCW nPH)) (pZQ (pZA nPBO nPI)))))))))
private def bKJ:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun _=>((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem certf2fbA (c:Int.Internal.Linear.Context) (h:present c tblf2fbA) : False :=
 sumFalse c tblf2fbA
  (bKJ 0x36509a00847a084844f4211b05cbd090880a081e59a1fe8b62f0075c00b39c7870eea12e7013a825003e64a661006128b065f2c1029c0000e180e77cba33851b1f424405a8e517524a1a88f50464b8380010038d0ade8ecf1518cc403a1681a0ab5518a386390831e00418e382d73d7778ca41160e0f5a9019e12275ce64f5a2dcf80eb8012638f0cdc664f2e91c00af145a0d0abaeb085e00300e34257f209a8c0060484039debeff70207aee888d85c3fd7d142205103d6600bdb2f01d70051ca4038774f974670a363e84880b51ca2ea4943511ea08c970700020071a15bd1d9e2a319880742d034156aa31470c721063c00831c705ae7aeef194822c1c1eb52033c244eb9cc9eb45b9f01d70024c71e19bbcd12ec0058c5c2cda82a12ba75820bc00701c684efe41351800c0908073be814787d01128d363b19464a32fb8d831020deb5b8500024c71e18bd1f0f8bd74081476d8ec27ac8a3228c9f71b0620436e14000a31c806cfe41351800c0908073ae7cea24670f3446f201a8345a82a12bd446320823001c071a13bd1d9e2a319880742d034156aa31470c721063c00831c705af01480c0040b0806b9ea8bc92a0251a1ea89067024bac99d5b2783ac00801c705cf013108e17a0212113e8846dfa1211281e59a1fe8b62f0075c00b39c706af4787d01128d363b19464a32fb8d831020deb5b8500024c71e18bfaf05e2e2d0107a8c683d2710bd009175899aad89e075800a41c786afe41351800c0908073b85b10169a54487a514062a4944a30ac0c8171010038d0add3407aec67204f50638135146390a24f50419fccca40638012338f0c9e13a1347348e0040040487049cc2f59b2ec2eb44a240054040288e301e774f8664f2e91c00af145a0d0abaeb085e00300e34257f209a8c0060484039debeff70207adb63a2236170ff5f450881440f59803ef011f0051ca4038774fa109a39a470020020243824e33279748e00578a2d06855d75842f0018071a12bf904d46003024201cef1f0f0a1804dc28ca1d4228127450d0bc00701c604afe41351800c0908073be80d5c0f0826007506316c2bcd40ea15fc2f1c66bca042024e71e1938a3cf2f5c00a34c729713d51451453ece242806c80820092148066fe41351800c0908073e6002200102c201ae51)
  h (by decide +kernel)
private def tblf2fbB:=pZB 14 (pZB 7 (pZB 3 (pZB 1 nPv (pZB 2 (pZL nPAx) nPAP)) (pZB 5 (pZB 4 nPEG (pZL (pZQ (pZA nPb nPI)))) (pZB 6 (pZL (pZQ nPEH)) nPy))) (pZB 10 (pZB 8 nPEI (pZB 9 (pZL (pZQ nPEJ)) (pZL (pZQ nPEK)))) (pZB 12 (pZB 11 nPCu (pZL (pZQ (pZA (pZA nPk nP7) nPT)))) (pZB 13 (pZL (pZQ (pZA (pZA nPF nPx) nPY))) nPAi)))) (pZB 21 (pZB 17 (pZB 15 (pZL (pZQ nPCw)) (pZB 16 nPAj nPEL)) (pZB 19 (pZB 18 nPBp (pZL (pZO (pZQ (pZA (pZA nPBZ nPE) nPB)) (pZQ (pZA (pZA nPBZ nPb) nPE))))) (pZB 20 (pZL nPEM) nPEN))) (pZB 24 (pZB 22 nPAf (pZB 23 nPAN (pZL (pZO (pZQ (pZA nPX nPY)) (pZQ nPCt))))) (pZB 26 (pZB 25 nPAI (pZL (pZO (pZQ (pZA nPq nPH)) nPCM))) (pZB 27 nPf nPA5))))
private theorem certf2fbB (c:Int.Internal.Linear.Context) (h:present c tblf2fbB) : False :=
 sumFalse c tblf2fbB
  (WD 18 (WD 20 (WD 21 (jI 1208975 0xfa42046d941389c1387c5995f1f3c42edc129308) (WD 22 (jI 1073807 0xb84a4231b16e2e120b94833c4975ccc00ff047c) (WD 23 (jI 934542 0x40e400b482e343a5160dd86200f370c4) (WD 24 (jI 1069710 0x2dc902cc231b6e242e9ea4975c33803cf247c) (WD 25 (WD 26 (WD 27 (jI 132227 0x4d4c) (jI 398220 0x20051ac4210461521)) (jI 1069710 0x3d6902cc231bb02e007c89475c33ab74f275c)) (jI 934541 0x4b7202a30874a308a928b7ba3d4)))))) (jI 1069709 0x2a604481f4e9b07a51c32514a4ba294)) (jI 934541 0xa2f1551d28c22a4a04a28ba17c))
  h (by decide +kernel)
private def tblf2fbT:=pZB 14 (pZB 7 (pZB 3 (pZB 1 nPv (pZB 2 (pZL nPAx) nPEG)) (pZB 5 (pZB 4 (pZL (pZQ (pZA nPF nPc))) (pZL (pZQ (pZA (pZA nP7 nPc) nPE)))) (pZB 6 (pZL (pZQ (pZA (pZA nPx nPh) nPQ))) nP9))) (pZB 10 (pZB 8 (pZL (pZQ nPEH)) (pZB 9 nPy nPEI)) (pZB 12 (pZB 11 (pZL (pZQ nPEJ)) (pZL (pZQ nPEK))) (pZB 13 nPAi (pZL (pZQ nPCw)))))) (pZB 21 (pZB 17 (pZB 15 nPEL (pZB 16 nP6 (pZL (pZQ nPY)))) (pZB 19 (pZB 18 (pZL (pZQ (pZA (pZA (pZA nPk nPi) nPb) nPE))) (pZL nPEM)) (pZB 20 nPAN nPAs))) (pZB 24 (pZB 22 nPAo (pZB 23 (pZL nPEO) (pZL nPCx))) (pZB 26 (pZB 25 (pZL (pZO (pZQ (pZA nPU nPQ)) (pZQ (pZA nPd nPE)))) nPAI) (pZB 27 (pZL (pZO (pZQ (pZA nPA nPG)) (pZQ nPB))) (pZL (pZO (pZQ (pZA nPCB nPD)) (pZQ (pZA nPg nPK))))))))
private theorem certf2fbT (c:Int.Internal.Linear.Context) (h:present c tblf2fbT) : False :=
 sumFalse c tblf2fbT
  (WD 19 (jI 1069710 0x5d041eac82dc28b89128eb867240099e4a0) (WD 20 (jI 132228 0xe8023) (WD 21 (WD 22 (jI 1069710 0x922c8211b64702e244a3ae19c026b70f22ec) (WD 23 (WD 24 (WD 25 (jI 1069711 0x5b804c961fc107ab2251712251d70cf491e4a0) (WD 26 (jI 926607 0xcf68c80a2544378403c289415da895710668) (WD 27 (jI 262795 0x322011a0175415481) (jI 263301 0x11809244)))) (jI 934542 0xf05a08d3c0026ba9c69111a18805cdd)) (jI 922510 0x31121d004d130f308568118fe05c618))) (jI 1073807 0x384947e020f5522285c24451d7334915b9e1))))
  h (by decide +kernel)
private def tblf2fbL:=pZB 37 (pZB 18 (pZB 9 (pZB 4 (pZB 2 nPCG (pZB 3 nPBp nPy)) (pZB 6 (pZB 5 nPD5 (pZL (pZQ nPBq))) (pZB 7 (pZL (pZQ nPD6)) (pZB 8 nPBH nPz)))) (pZB 13 (pZB 11 (pZB 10 (pZL (pZQ (pZA (pZC (-4) 1) nPI))) (pZL (pZQ (pZA nPBR nPH)))) (pZB 12 (pZL (pZQ nPD7)) (pZL (pZQ nPD8)))) (pZB 15 (pZB 14 nPCu (pZL (pZQ (pZA (pZA nPk nPAU) nPB)))) (pZB 16 nPD9 (pZB 17 (pZL (pZQ (pZA nPZ nPAg))) nPAi))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 nPAj (pZL nPAQ)) (pZB 21 nPEA (pZL (pZQ (pZA nPDE nPL))))) (pZB 24 (pZB 23 (pZL (pZQ (pZA (pZA (pZA nPE nPu) (pZC (-4) 13)) nPM))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPU nPA7) (pZC (4) 8)) (pZC (5) 9)) nPBY) (pZC (-5) 14))))) (pZB 25 (pZL (pZQ (pZA (pZA nPBM nPb) nPG))) (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPF nPBN) nPV) nPB))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCv (pZC (-3) 6)) (pZC (-15) 7)) (pZC (41) 8)) (pZC (-100) 9)) (pZC (-41) 10)) (pZC (-41) 11)) (pZC (100) 13)) (pZC (11) 14)) (pZC (-85) 15)))))))) (pZB 32 (pZB 29 (pZB 28 (pZL nPDh) nPAl) (pZB 30 (pZL nPBm) (pZB 31 (pZL (pZO (pZQ (pZA nPS nPo)) (pZQ (pZA nPF nPg)))) nPBT))) (pZB 34 (pZB 33 nPDj (pZL (pZO (pZQ (pZA nPd nPo)) (pZQ (pZA nPU nPg))))) (pZB 35 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPF (pZC (2) 1)) nPQ) nPK) nPC)) (pZQ (pZA (pZA (pZA (pZA nPS (pZC (-2) 1)) nPE) nPD) nPO)))) (pZB 36 (pZL (pZO (pZQ (pZA (pZK 8) nPH)) (pZQ (pZA (pZN (pZK 9)) nPI)))) (pZL nPD4))))))) (pZB 55 (pZB 46 (pZB 41 (pZB 39 (pZB 38 (pZL (pZO (pZQ (pZA (pZK 17) nPG)) (pZQ (pZA (pZN (pZK 18)) nPB)))) (pZL (pZO (pZQ (pZA (pZK 6) nPY)) (pZQ (pZA nPAS nPT))))) (pZB 40 (pZL (pZO (pZQ (pZA (pZA (pZA nPBW nPg) nPV) nPB)) (pZQ (pZA (pZA (pZA (pZK 12) nPo) nPb) nPG)))) (pZL (pZO (pZQ (pZA nPs nPo)) (pZQ (pZA nPq nPg)))))) (pZB 43 (pZB 42 (pZL (pZO (pZQ (pZA (pZK 7) nPW)) (pZQ (pZA (pZN (pZK 8)) nPa)))) nPAc) (pZB 44 nPEN (pZB 45 nPf (pZL (pZO (pZQ (pZA (pZA (pZA nPCw nPI) nPQ) nPK)) (pZQ (pZA (pZA (pZA (pZA nPX nPi) nPH) nPE) nPD)))))))) (pZB 50 (pZB 48 (pZB 47 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZC (2) 0) nP3) nPAy) nPT) nPu) (pZC (-3) 13)) nPA8)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPAA nPAn) (pZC (-4) 9)) nPY) nPA1) (pZC (3) 13)) nPAC)))) (pZL (pZO (pZQ (pZA (pZK 12) nPH)) (pZQ (pZA nPBW nPI))))) (pZB 49 nPAO (pZL (pZO (pZQ (pZA (pZK 12) nPW)) (pZQ (pZA nPBW nPa)))))) (pZB 52 (pZB 51 (pZL (pZO (pZQ (pZA (pZA (pZA nPk nPe) nPE) nPAR)) (pZQ (pZA (pZA (pZA nPBC nPi) nPQ) nPA2)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZC (2) 1) (pZV 2)) nPQ) nPY) nPC) nPP)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPA (pZC (-2) 1)) (pZD 2)) nPE) nPT) nPO) nPN))))) (pZB 53 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZC (2) 0) (pZC (3) 1)) nPAh) (pZC (-3) 8)) nPAy) nP2) nPD) nPA9) nPA8)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAA (pZC (-3) 1)) nPAg) nPAb) (pZC (-4) 9)) nPAe) nPK) nPAm) nPAC)))) (pZB 54 (pZL (pZO (pZQ (pZA (pZK 10) nPW)) (pZQ (pZA (pZN (pZK 11)) nPa)))) (pZL (pZO (pZQ (pZA (pZA (pZK 11) nPK) nPAm)) (pZQ (pZA (pZA (pZN (pZK 12)) nPD) nPA9))))))))) (pZB 64 (pZB 59 (pZB 57 (pZB 56 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZK 7) (pZC (-3) 1)) nPI) nPK) nPC)) (pZQ (pZA (pZA (pZA (pZA (pZN (pZK 8)) (pZC (3) 1)) nPH) nPD) nPO)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZK 5) (pZD 0)) (pZC (3) 3)) nPa) nPV)) (pZQ (pZA (pZA (pZA (pZA nPAa nPk) (pZC (-3) 3)) nPW) nPb))))) (pZB 58 (pZL (pZO (pZQ (pZA (pZK 23) nPM)) (pZQ (pZA (pZN (pZK 24)) nPL)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPAS (pZD 0)) nPg) nPa) nPV)) (pZQ (pZA (pZA (pZA (pZA (pZK 6) nPk) nPo) nPW) nPb)))))) (pZB 61 (pZB 60 nPAo (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPk nPZ) nPe) (pZC (2) 7)) (pZC (-5) 8)) nPAM) nPK) nPO) (pZC (4) 14)) nPA8)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPBC nPp) nPi) nPA7) (pZC (5) 8)) nPAB) nPD) nPC) nPBB) nPAC))))) (pZB 62 (pZL (pZO (pZQ (pZA (pZA nPq nPp) nPP)) (pZQ (pZA (pZA nPs nPZ) nPN)))) (pZB 63 (pZL (pZO (pZQ (pZA (pZK 26) nPM)) (pZQ (pZA (pZN (pZK 27)) nPL)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZK 20) nPI) nPK) nPC) nPM)) (pZQ (pZA (pZA (pZA (pZA (pZN (pZK 21)) nPH) nPD) nPO) nPL)))))))) (pZB 69 (pZB 66 (pZB 65 (pZL (pZO (pZQ (pZA (pZK 5) nPp)) (pZQ (pZA nPAa nPZ)))) (pZL nPEP)) (pZB 67 (pZL (pZO (pZQ (pZA (pZK 15) nPW)) (pZQ (pZA (pZN (pZK 16)) nPa)))) (pZB 68 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZK 7) (pZD 0)) nPo) nPa) nPG)) (pZQ (pZA (pZA (pZA (pZA (pZN (pZK 8)) nPk) nPg) nPW) nPB)))) (pZL (pZO (pZQ (pZA (pZK 6) nPp)) (pZQ (pZA nPAS nPZ))))))) (pZB 71 (pZB 70 (pZL (pZO (pZQ (pZA (pZK 18) nPY)) (pZQ (pZA (pZN (pZK 19)) nPT)))) (pZL (pZO (pZQ (pZA (pZK 37) nPG)) (pZQ (pZA (pZN (pZK 38)) nPB))))) (pZB 72 (pZL (pZO (pZQ (pZA (pZK 18) nPW)) (pZQ (pZA (pZN (pZK 19)) nPa)))) (pZB 73 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPBC nPa) nPQ) nPY) nPAm) nPN)) (pZQ (pZA (pZA (pZA (pZA (pZA nPk nPW) nPE) nPT) nPA9) nPP)))) nPAk))))))
private def bKK:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 1 2
private theorem certf2fbL (c:Int.Internal.Linear.Context) (h:present c tblf2fbL) : False :=
 sumFalse c tblf2fbL
  (WD 27 (jI 1074062 0x3e001280386ae073a0e80548a0331dc2ca761) (WD 28 (WD 29 (jI 1340302 0xf7950000f185801c315c073506444540b069d4821) (WD 30 (WD 31 (jI 1340303 0x28387aec107a1141904bda2e7e83d094d241e24b22008f8) (WD 32 (WS 13 3 0x410107c822) (WD 33 (WD 34 (jI 263304 0x89800b443090) (bKK 0x8c9094b147e500aee62c413703bd07f8a3e350c137050527f25c41c70028871e1c1d4310c241401016100e3b02e3233342b3d136043826a04e0e90e6a3408d4c4e1425c1b800831c705c76a6c6e62787a7c7e80828486888a8c8e902c00406b86023c0c4c0ea1e55354019f613022a792e1c000e03900d4ec18f8e8209a220200809100b1d08e44620780a79502c40cf61810e0a4c0e91e6a3350063a9130228b848c00831c786a740f12318276320e020228161006058c07cf4dc2171bc1780a7242047821840283234d2f4253490799c44011f0028e7201e9c60828f1058090c010121c15399c14a0b3c42bc4043c04701c4c84a2390283630714402080082a4806e74209100822029e224821006e9019ca00dd944b3a4492712001ca518149d8259b009c2204a04010162417390b0f5c05fa203d2a008700944072a81505e82178a2a0831800a39c78707187602a015d1ec1bc057818e26294092391e00a8478718c84a45417b0016938f100eecf015d06117e68a027c8a556af168410c2f0412ec961ca5881e0750002d271e201dc1c9d1d9e1e8872e007eb1e86c0578132ae128970a82ce32154c05400414e40333b61004271b2af712fa0578400cecea163b85723f079c00939c6866735006ac49a7e05784d4b404fc5342acca329160368012038c0c4fd1386bcb8a16c0011f0c2a6e031c406600146720141c8219e26528c0101618123b7b2f5cc7b9bd3300870c944342a3d28f52e1099c5152815dc00a39c78727189e430b004830040587050e3c4b00df0001f8acc0764200c27160e9c450fc39f80cf6221bc7c547c20f49800310e34263e7242a83644043811c0e32cc6445139050ac61ca2010400929c806874809180af0351736213785e104800a038c088f208063b14b4010a4a00008071a0d1f1b18a016a0048c0101620153b11538813d801e3e148ef1fc82e88f3b2148cf66afe80719480607a0fe5b409f662e0d43bc42d6517a8350deb04c3900e338f0bcea0f73d7d0203d04280c81bd129b9bd01e834c1832125884023c002d091e1d9d3139414971625c0ae100cfc8290700184a28183af300b1f85c12812803382246a27721618027c29c0f3c468429118ca030800a41c887e7e01d660a006058403cf41508af7108210067044283221725ecfa10a283cce22011f0024e7201c1f898c2e0b806706c78280623e98904439d80a0669b97e40380e44343aa1e71572c405e0802730751e6a2a36a019d493044b0e5c80831480687569bc3804f04d409c1d23cd46811a989c284b8370010638e0b8eb4b840a333f0ee6078002384000c29180e1d2024ba7013c15c8ec510549e6040280e3022388887180eea96480420130d00301c683c7614109c832029ec3301d0860080b0a081c7c357013c04a00e21ce83a0152280cc770b29d840418e382f39024108c40a01773308d84b8bd420493f67a84851a7ae732719f0010010638f0c0e5f)) (jI 1180560 0x7d82789dc0211f246805e6611f1270f3846842a1794a0308)))) (bKK 0x15a4147039d37021c198009e0ec4781f1a2744018c06278284681bc0049ce403a3b063e3a08268880802024402c792543fc48c05faba588046a298cf3519a8031d489811030d7101063900d4ecc6e7ad9d8151001384188f0463a0270200cdc032840ac0020c9201a1d00b1e7ecc104f8a3402cd3bacc13e14e079e2342148bc65018400520e40393a880afc2f085353a8025100e037e2ac4a02a05e834408592da28888093a4807a7156077b0c07f58805260748f1a85466a00c7522604517091801063900e0e0d))) (jI 1209230 0x1a5014019aa09a0ec8f9a8e838d4e2684e249c772)))
  h (by decide +kernel)
theorem xf2fb74
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i \/ w+e<=r+g+i)
 (tw4:(e-u)%4<=1) :
 0<=41*k+41*r-82*e-11*w-41*g+100*i+3*b-100*v+41*(1*D)+2*(g-g%8)+85*z+97*(if 0<g then e else 0) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= v := by clear * - vn;omega
  have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 <= 1+(-e) := by clear * - eu;omega
  have f5 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 <= r := by clear * - rn;omega
  have f8 : 0 <= i+k := by clear * - ki;omega
  have f9 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 <= a := by clear * - an;omega
  have f11 : 0 <= z := by clear * - zn;omega
  have f12 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f13 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f15 : 0 <= 1+D := by clear * - lo;omega
  have f16 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f17 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f18 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f19 : (0 <= (-a)+(-2)*g+k+(2)*w \/ 0 <= (2)*k+(-r)+(2)*w) := by clear * - sh;omega
  have f20 : (0 <= (2)*i+r+(-2)*w \/ 0 <= (-e)+g+i+r+(-w)) := by clear * - sp;omega
  have f21 : 0 <= g := by clear * - g0;omega
  have f22 : 0 <= (-g) := by clear * - g0;omega
  have f23 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f24 : 0 <= (-4)*((e-u)/4)+e+(-u) := by clear * - ;omega
  have f25 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f26 : 0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(82)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z := by clear * - bad g0;omega
  have f27 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  have f28 : (0 <= 1+(-w) \/ 0 <= (-2)+w) := by clear * - ;omega
  have f29 : (0 <= (-1)+(-(u/2)) \/ 0 <= (u/2)) := by clear * - ;omega
  have f30 : (0 <= 2+(-r) \/ 0 <= (-3)+r) := by clear * - ;omega
  have f31 : (0 <= (-1)+(-(g/8)) \/ 0 <= (g/8)) := by clear * - ;omega
  have f32 : (0 <= (-((e-u)/4)) \/ 0 <= (-1)+((e-u)/4)) := by clear * - ;omega
  have f33 : (0 <= ((r-e)/2)+(u/2)+(-e)+i+r+(-v)+(-w) \/ 0 <= (-1)+(-((r-e)/2))+(-(u/2))+e+(-i)+(-r)+v+w) := by clear * - ;omega
  have f34 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f35 : (0 <= 1+(-((r-e)/2))+(-e) \/ 0 <= (-2)+((r-e)/2)+e) := by clear * - ;omega
  exact certf2fbA (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL ((e-u)/4)) (pZL (u/2))) (pZB 7 (pZL a) (pZL b)))) (pZB 12 (pZB 10 (pZB 9 (pZL e) (pZL g)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= v := by clear * - vn;omega
  have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 <= i+k := by clear * - ki;omega
  have f5 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f6 : 0 <= z := by clear * - zn;omega
  have f7 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f8 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f9 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f10 : 0 <= 1+D := by clear * - lo;omega
  have f11 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f12 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f13 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f14 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f15 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f16 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f17 : 0 <= (-g)+r := by clear * - far;omega
  have f18 : (0 <= (-2)*g+r+w \/ 0 <= (-2)*g+i+r) := by clear * - far;omega
  have f19 : 0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z := by clear * - bad ge;omega
  have f20 : (0 <= (-z) \/ 0 <= (-1)+z) := by clear * - ;omega
  have f21 : (0 <= (-(u/2)) \/ 0 <= (-1)+(u/2)) := by clear * - ;omega
  have f22 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f23 : (0 <= 3+(-u) \/ 0 <= (-4)+u) := by clear * - ;omega
  have f24 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f25 : (0 <= 4+(-k) \/ 0 <= (-5)+k) := by clear * - ;omega
  have f26 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ;omega
  have f27 : (0 <= 1+(-(u/2)) \/ 0 <= (-2)+(u/2)) := by clear * - ;omega
  exact certf2fbB (pZB 7 (pZB 3 (pZB 1 (pZL D) (pZB 2 (pZL (g/4)) (pZL (g/8)))) (pZB 5 (pZB 4 (pZL (u/2)) (pZL b)) (pZB 6 (pZL e) (pZL g)))) (pZB 10 (pZB 8 (pZL i) (pZB 9 (pZL k) (pZL r))) (pZB 12 (pZB 11 (pZL u) (pZL v)) (pZB 13 (pZL w) (pZL z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f3 : 0 <= 1+(-e) := by clear * - eu;omega
  have f4 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f5 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f6 : 0 <= r := by clear * - rn;omega
  have f7 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f8 : 0 <= z := by clear * - zn;omega
  have f9 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f10 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f11 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f12 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f13 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f14 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f15 : 0 <= u := by clear * - near;omega
  have f16 : 0 <= (-u) := by clear * - near;omega
  have f17 : 0 <= D+(-g)+i+r := by clear * - near;omega
  have f18 : 0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z := by clear * - bad ge;omega
  have f19 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f20 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  have f21 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f22 : (0 <= 1+(-D) \/ 0 <= (-2)+D) := by clear * - ;omega
  have f23 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ;omega
  have f24 : (0 <= 2+(-r) \/ 0 <= (-3)+r) := by clear * - ;omega
  have f25 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f26 : (0 <= (-1)+(-w) \/ 0 <= w) := by clear * - ;omega
  have f27 : (0 <= (-1)+(-((r-e)/2))+v \/ 0 <= ((r-e)/2)+(-v)) := by clear * - ;omega
  exact certf2fbT (pZB 7 (pZB 3 (pZB 1 (pZL D) (pZB 2 (pZL (g/4)) (pZL (g/8)))) (pZB 5 (pZB 4 (pZL ((r-e)/2)) (pZL b)) (pZB 6 (pZL e) (pZL g)))) (pZB 10 (pZB 8 (pZL i) (pZB 9 (pZL k) (pZL r))) (pZB 12 (pZB 11 (pZL u) (pZL v)) (pZB 13 (pZL w) (pZL z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= 1+(-e) := by clear * - eu;omega
  have f6 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f7 : 0 <= a := by clear * - an;omega
  have f8 : 0 <= z := by clear * - zn;omega
  have f9 : 0 <= (-4)*(g/4)+g := by clear * - gd;omega
  have f10 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f11 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f12 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f13 : 0 <= 1+D := by clear * - lo;omega
  have f14 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f15 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f16 : 0 <= (g/4)+(-2)*(g/8) := by clear * - gd;omega
  have f17 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f18 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f19 : 0 <= (-z) := by clear * - zz;omega
  have f20 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f22 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f23 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f24 : 0 <= (-4)*((e-u)/4)+e+(-u) := by clear * - ;omega
  have f25 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f26 : 0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z := by clear * - bad ge;omega
  have f27 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ;omega
  have f28 : (0 <= (-b) \/ 0 <= (-1)+b) := by clear * - ;omega
  have f29 : (0 <= 2+(-r) \/ 0 <= (-3)+r) := by clear * - ;omega
  have f30 : (0 <= (-2)+(-((e-u)/4)) \/ 0 <= 1+((e-u)/4)) := by clear * - ;omega
  have f31 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f32 : (0 <= (-(g/8)) \/ 0 <= (-1)+(g/8)) := by clear * - ;omega
  have f33 : (0 <= (-3)+(-((e-u)/4)) \/ 0 <= 2+((e-u)/4)) := by clear * - ;omega
  have f34 : (0 <= 1+(2)*(g/4)+(-i)+(-r)+v \/ 0 <= (-2)+(-2)*(g/4)+i+r+(-v)) := by clear * - ;omega
  have f35 : (0 <= 8+(-g) \/ 0 <= (-9)+g) := by clear * - ;omega
  have f36 : (0 <= 2+(-(g/4)) \/ 0 <= (-3)+(g/4)) := by clear * - ;omega
  have f37 : (0 <= 17+(-u) \/ 0 <= (-18)+u) := by clear * - ;omega
  have f38 : (0 <= 6+(-k) \/ 0 <= (-7)+k) := by clear * - ;omega
  have f39 : (0 <= (-13)+((e-u)/4)+(-e)+u \/ 0 <= 12+(-((e-u)/4))+e+(-u)) := by clear * - ;omega
  have f40 : (0 <= (-5)+(-((e-u)/4)) \/ 0 <= 4+((e-u)/4)) := by clear * - ;omega
  have f41 : (0 <= 7+(-(u/2)) \/ 0 <= (-8)+(u/2)) := by clear * - ;omega
  have f42 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f43 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f44 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ;omega
  have f45 : (0 <= (-4)+b+g+(-i)+(-r) \/ 0 <= 3+(-b)+(-g)+i+r) := by clear * - ;omega
  have f46 : (0 <= (2)*D+(-2)*g+(4)*i+k+(2)*r+(-3)*v+(4)*z \/ 0 <= (-1)+(-2)*D+(2)*g+(-4)*i+(-k)+(-2)*r+(3)*v+(-4)*z) := by clear * - ;omega
  have f47 : (0 <= 12+(-g) \/ 0 <= (-13)+g) := by clear * - ;omega
  have f48 : (0 <= 1+(-(g/8)) \/ 0 <= (-2)+(g/8)) := by clear * - ;omega
  have f49 : (0 <= 12+(-(u/2)) \/ 0 <= (-13)+(u/2)) := by clear * - ;omega
  have f50 : (0 <= D+b+i+(2)*z \/ 0 <= (-1)+(-D)+(-b)+(-i)+(-2)*z) := by clear * - ;omega
  have f51 : (0 <= (2)*(g/4)+(g/8)+(-i)+(-k)+v+z \/ 0 <= (-1)+(-2)*(g/4)+(-(g/8))+i+k+(-v)+(-z)) := by clear * - ;omega
  have f52 : (0 <= (2)*D+(3)*(g/4)+(2)*(g/8)+(-3)*g+(4)*i+(2)*k+r+(-2)*v+(4)*z \/ 0 <= (-1)+(-2)*D+(-3)*(g/4)+(-2)*(g/8)+(3)*g+(-4)*i+(-2)*k+(-r)+(2)*v+(-4)*z) := by clear * - ;omega
  have f53 : (0 <= 10+(-(u/2)) \/ 0 <= (-11)+(u/2)) := by clear * - ;omega
  have f54 : (0 <= 11+(-r)+(2)*v \/ 0 <= (-12)+r+(-2)*v) := by clear * - ;omega
  have f55 : (0 <= 7+(-3)*(g/4)+g+(-r)+v \/ 0 <= (-8)+(3)*(g/4)+(-g)+r+(-v)) := by clear * - ;omega
  have f56 : (0 <= 5+(-D)+(3)*((e-u)/4)+(u/2)+(-e) \/ 0 <= (-6)+D+(-3)*((e-u)/4)+(-(u/2))+e) := by clear * - ;omega
  have f57 : (0 <= 23+(-w) \/ 0 <= (-24)+w) := by clear * - ;omega
  have f58 : (0 <= (-7)+(-D)+((e-u)/4)+(u/2)+(-e) \/ 0 <= 6+D+(-((e-u)/4))+(-(u/2))+e) := by clear * - ;omega
  have f59 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f60 : (0 <= D+(g/4)+b+(2)*e+(-5)*g+(-2)*i+(-r)+(-v)+(4)*w+(4)*z \/ 0 <= (-1)+(-D)+(-(g/4))+(-b)+(-2)*e+(5)*g+(2)*i+r+v+(-4)*w+(-4)*z) := by clear * - ;omega
  have f61 : (0 <= 4+(-(g/4))+z \/ 0 <= (-5)+(g/4)+(-z)) := by clear * - ;omega
  have f62 : (0 <= 26+(-w) \/ 0 <= (-27)+w) := by clear * - ;omega
  have f63 : (0 <= 20+g+(-r)+v+(-w) \/ 0 <= (-21)+(-g)+r+(-v)+w) := by clear * - ;omega
  have f64 : (0 <= 5+(-(g/4)) \/ 0 <= (-6)+(g/4)) := by clear * - ;omega
  have f65 : (0 <= 2+(-(g/8)) \/ 0 <= (-3)+(g/8)) := by clear * - ;omega
  have f66 : (0 <= 15+(-(u/2)) \/ 0 <= (-16)+(u/2)) := by clear * - ;omega
  have f67 : (0 <= 7+(-D)+(-((e-u)/4))+(u/2)+(-u) \/ 0 <= (-8)+D+((e-u)/4)+(-(u/2))+u) := by clear * - ;omega
  have f68 : (0 <= 6+(-(g/4)) \/ 0 <= (-7)+(g/4)) := by clear * - ;omega
  have f69 : (0 <= 18+(-k) \/ 0 <= (-19)+k) := by clear * - ;omega
  have f70 : (0 <= 37+(-u) \/ 0 <= (-38)+u) := by clear * - ;omega
  have f71 : (0 <= 18+(-(u/2)) \/ 0 <= (-19)+(u/2)) := by clear * - ;omega
  have f72 : (0 <= (-1)+(-D)+(u/2)+(-i)+(-k)+(2)*v+(-z) \/ 0 <= D+(-(u/2))+i+k+(-2)*v+z) := by clear * - ;omega
  have f73 : (0 <= (-(u/2)) \/ 0 <= (-1)+(u/2)) := by clear * - ;omega
  exact certf2fbL (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((e-u)/4)))) (pZB 6 (pZB 5 (pZL (u/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL r))) (pZB 14 (pZB 13 (pZL u) (pZL v)) (pZB 15 (pZL w) (pZL z))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩,⟨⟨⟨f46,f47⟩,⟨f48,f49⟩⟩,⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩⟩⟩,⟨⟨⟨⟨f55,f56⟩,⟨f57,f58⟩⟩,⟨⟨f59,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩⟩,⟨⟨⟨f64,f65⟩,⟨f66,⟨f67,f68⟩⟩⟩,⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩⟩⟩⟩⟩
private def tblf2fc0A:=pZB 29 (pZB 14 (pZB 7 (pZB 3 (pZB 1 nPz (pZB 2 nPAP (pZL (pZQ (pZA nPK nPP))))) (pZB 5 (pZB 4 (pZL (pZQ nPAE)) (pZL (pZQ (pZA (pZA nPF nPN) nPt)))) (pZB 6 nPAq (pZL (pZQ nPCX))))) (pZB 10 (pZB 8 (pZL (pZQ (pZA (pZA nPAJ nPG) nPj))) (pZB 9 (pZL (pZQ (pZA (pZA nPAK nPB) nPl))) nPBQ)) (pZB 12 (pZB 11 (pZL (pZQ (pZA nPP nPR))) (pZL (pZQ (pZA (pZA (pZA (pZA nPK (pZC (3) 15)) (pZC (2) 16)) (pZC (-4) 20)) nPw)))) (pZB 13 nP6 (pZL (pZQ (pZA nPBF nPO))))))) (pZB 21 (pZB 17 (pZB 15 (pZL (pZQ (pZA (pZC (-4) 9) (pZV 22)))) (pZB 16 (pZL (pZQ (pZA nPAy (pZD 22)))) (pZL (pZQ (pZA (pZA (pZA (pZA nPJ nPj) nPAF) nPw) (pZD 22)))))) (pZB 19 (pZB 18 (pZL (pZQ (pZA (pZA (pZA (pZA nPR nPl) nP0) nP5) (pZV 22)))) (pZL (pZQ (pZA (pZA nPZ nP3) nPAF)))) (pZB 20 (pZL (pZQ (pZA (pZA nPF nPAn) nP0))) (pZL (pZQ (pZA nPAr nPY)))))) (pZB 25 (pZB 23 (pZB 22 (pZL (pZQ (pZA nPBa nPAF))) (pZL (pZQ (pZA (pZA nPX nPBV) nP0)))) (pZB 24 nPCy nPy)) (pZB 27 (pZB 26 (pZL nPAw) (pZL (pZQ (pZA (pZA nPP nPj) nPw)))) (pZB 28 (pZL (pZO (pZQ nPt) (pZQ nPCn))) (pZL (pZQ (pZA (pZA (pZA nPX (pZC (4) 6)) nPG) nPAF)))))))) (pZB 44 (pZB 36 (pZB 32 (pZB 30 (pZL (pZQ (pZA nPU nPn))) (pZB 31 (pZL (pZQ (pZA (pZA (pZA (pZC (-4) 6) nPB) nPn) nP0))) nPDo)) (pZB 34 (pZB 33 (pZL (pZO (pZQ (pZA (pZA nPA nPBa) nPAF)) (pZQ nPL))) (pZL (pZO (pZQ (pZA (pZA nPU nPBV) nP0)) (pZQ (pZA nPF nPL))))) (pZB 35 (pZL (pZQ (pZA nPg nPP))) (pZL (pZO nPCN (pZO nPBr (pZO (pZQ nPl) (pZO (pZQ nPCn) (pZO (pZQ (pZA nPA nPC)) (pZO (pZQ (pZA nPA nPO)) (pZO (pZQ (pZA nPA nPw)) (pZO (pZQ (pZA nPA nP5)) (pZO (pZQ (pZA nPA nPN)) (pZO (pZQ (pZA nPA nPP)) (pZQ nPBO))))))))))))))) (pZB 40 (pZB 38 (pZB 37 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCz (pZC (-64) 4)) (pZC (14) 11)) (pZC (7) 12)) (pZC (9) 13)) (pZC (-3) 14)) (pZC (-66) 15)) (pZC (-19) 16)) (pZC (-21) 17)) (pZC (-6) 18)) (pZC (52) 20)) (pZC (17) 21)))) nPf) (pZB 39 (pZL nPBt) (pZL (pZO (pZQ nPr) (pZQ (pZA nPA nPn)))))) (pZB 42 (pZB 41 nPBU (pZL (pZO (pZQ (pZA nPF nPJ)) (pZQ (pZA nPS nPR))))) (pZB 43 (pZL (pZO (pZQ nPt) (pZQ (pZA nPA nPAE)))) (pZL (pZO (pZQ (pZA nPF nPw)) (pZQ (pZA nPS nP5)))))))) (pZB 51 (pZB 47 (pZB 45 nPAI (pZB 46 nPBP (pZL (pZO (pZQ (pZA nPS nPr)) (pZQ (pZA nPF nPn)))))) (pZB 49 (pZB 48 (pZL (pZO (pZQ nPw) (pZQ (pZA nPA nP5)))) (pZL nPDr)) (pZB 50 (pZL nPDq) (pZL (pZO (pZQ (pZA nPe nPE)) (pZQ (pZA nPB8 nPQ))))))) (pZB 55 (pZB 53 (pZB 52 (pZL (pZO (pZQ (pZA nPU nPl)) (pZQ (pZA nPd nPj)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPV nPE) nPD) nPA2) nPl) nP5)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPA nPb) nPQ) nPK) nPAR) nPj) nPw))))) (pZB 54 (pZL (pZO (pZQ (pZA nPA nPw)) (pZQ nP5))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPb nPQ) nPN) nPJ) nPw)) (pZQ (pZA (pZA (pZA (pZA (pZA nPA nPV) nPE) nPP) nPR) nP5)))))) (pZB 57 (pZB 56 (pZL nPCm) nPAN) (pZB 58 (pZL (pZO (pZQ (pZA (pZA nPS nPi) nPV)) (pZQ (pZA (pZA nPF nPe) nPb)))) (pZL (pZO (pZQ (pZA (pZA nPA (pZC (2) 7)) nPH)) (pZQ (pZA nPA7 nPI)))))))))
private def bKL:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem certf2fc0A (c:Int.Internal.Linear.Context) (h:present c tblf2fc0A) : False :=
 sumFalse c tblf2fc0A
  (WD 37 (WS 13 3 0x4129050818) (WD 38 (jI 394372 0xfa01c8d) (WD 32 (WD 39 (WD 33 (WD 40 (jI 132484 0xf80046) (WD 35 (jI 799633 0x367f8e001c80486920234006361382a71b3) (WD 44 (bKL 0x2346b455883373fe3c0444946cb808e880b129c1d237801c8722173db52a9a3262adb808e4e7f1c0081c086991a00061c7530b749c2500186726183c9716a8f1fc38008110a81284f30a00004a494057673a39a00390e4c377dd600affc700205021a25c91a0002147d93aa12400619c985ef9c05ffe380104820013e48d00060c22f0b96245e800c33930c1ff2f1281330c44688000c29140c3f384abf8e004121a2c1082340000bf8cd9860030ce402b7b17f1c00824345086046800c666302a400619c804efd04380bf71bf8b8084430040c466e74a2010406084f4b04264240020a7281d3e36497017dfc38008110a81286708e21400009492d33b2d1e000e43930d5f1a3468d1a36cc5b86317809fc7f8e0001a0a59c15046800346b3022cd9a20030ce503479601893d360043821469dd80411c603af2c6bc315fc1c0000090480a24e160828000301813a1436000c44940d9fab0541c0424010000101620157a07220041808d86000202c482ef84685a01af08d000035f0589de4a7013e7f13808220042703a418d8a2008300c05fa102d1145400931ca07efdc631798007eccff0e0020440a59c50428000a8ab6268cf001887281abc5324b87c2040101618127b84120041808d86000202c482ef84683001af08d064035cff1e0206a04946c4dc7011d1016259a702c200390e402c7da2ac419b9ff1e02224a365c0474405894e0e91bc00e43910b9f91b41b42300d797017dfc38008110a81286708e21400009492d33b2d1e000e43930d5fa1b41b42300d721c50f2b31ff87c03070030c00b040060e7c48ea300ce9722caac05f00105494101fab631dd322c21b4414dc39a38041245838ff0d27980684c044d2180006148c06de81c88010602361800080b120bbeb52a999a80cffe3c0444946cb808e880b12cd1373033200390e402e7e89704774f04537f0e0010125041a31150000251258c1ad27b100e34930e1e7c00f135cc3111a400c29120bbcd8619c255fc7002090d25208d00002fe5ae0030ce402b7a138bf8e004121a4a411a00319996000619c804af6d8b212e2d3411e3f870010221502509e6140000949280aecefa400721c986ef13d2bfc700209040027c91a000c1845e172ce0800c33930b9e6a40727f8f0111251b15324744058971bbc9001c8720163ed3286c48dbfce004a048d39c361100b80002bc00f806194885efa436928e3fc7002090d1ce1082340000aec12df0018672216bee289b7c7f8e00128048f384208d00002bb04b7c00619c885afbd8052c6c10c7f1c0012804868b3911a00005fcb020038ce402e7e2c98018318044011e0080b100abcc4000a10d047180101224157e1646eff1c00250090d1ce14823400011f5c00619c8056f111b66cff1c00250090d1ce0d82340000af9b2800c33910b9e5f) (jI 934801 0x132cdcff8f0111251b2e023a202c4a70748dcd5a)))) (bKL 0xb0266ff8f0111053b2e023a202c4a4d5689b9ab401c872016be870d0bd9701bff8e004020454c8d00010a3e65cc04ea84900186728193f95f106d7c06fff1e02220a566b208e8808d8d918b412c062ca5d400721ca876ff8148050040584039f68ab1066e7fc78088829d97011d101625383a46f00390e442e7b6f120460020584035fba5ee1fe1c0020087439c108115000a60433630c0030d2442e7e499080110044850040588051fb23468d1a3468d1a346e8e6bc04f667f8e0000a2a8451200078f242ccb3e506000c33950d1f08d0b4035e11a00006b8a64970f84080202c3024f420e39b05045046004048a059f08d060035e11a0c806b9d021ff8e00148008e991a00321988f9406c00619c8056f40e34b8461408e0060488055f08d0dc035c9c28000160c0b78aed1e027a6cdfc5c042204028625373a510084c2636b88093614cac400829ca880ff800460020584035e29)) (bKL 0x1b161fe3c044494cd47011d1016259a26e6066400721c8058fa1b06601bc9988215fc570142289019cf0464622184280508c118550e624413160051ce5045790e03794c442fe2e02110c0107373a51008203046b83a9a214cb8400829ca07aff800460020584035e07)) (bKL 0x2c099bfe3c044454acb808e880b129355a26e6ad00721c805afa1c1ac05f85ff1e02222a565c04744058959a9c03775600390e44317da2ac419b9ff1e02222a565c0474405894e0e91bc00e43910b9edbc4811800816100d7ee97b87f8700080a150e704204540029810cd8c3000c34910b9f904013210022008500200101628197ece8e6bc04f667f8e0040a1a8451200078f242ccb3e505000c33950d1fd3991dafc04f679ff8f80c462b1b967c4008ec843170b8dfa8cf0de57e00414e54407a0e882a4130147f800460020584035e13))))
  h (by decide +kernel)
private def tblf2fc0B:=pZB 25 (pZB 12 (pZB 6 (pZB 3 (pZB 1 nPAX (pZB 2 nP6 nPEQ)) (pZB 4 (pZL (pZQ nPAF)) (pZB 5 nPER (pZL (pZQ nPBK))))) (pZB 9 (pZB 7 (pZL (pZQ nPES)) (pZB 8 (pZL (pZQ nPET)) (pZL (pZQ nPEU)))) (pZB 10 nP9 (pZB 11 (pZL (pZQ nP5)) (pZL nPEV))))) (pZB 18 (pZB 15 (pZB 13 nPEW (pZB 14 (pZL (pZQ nPEX)) (pZL (pZQ nPEY)))) (pZB 16 nPEZ (pZB 17 (pZL (pZQ (pZA nP3 nPn))) nPEa))) (pZB 21 (pZB 19 nPEb (pZB 20 nPEc nPEd)) (pZB 23 (pZB 22 nPCy (pZL (pZO (pZQ nPC0) (pZO (pZQ (pZA (pZA (pZA (pZA nPK nP4) (pZC (2) 14)) nPR) (pZC (-2) 20))) (pZQ (pZA (pZA (pZA (pZA (pZA nPq nPBA) (pZC (8) 12)) (pZC (10) 14)) (pZC (8) 16)) (pZC (-10) 20))))))) (pZB 24 (pZL (pZQ nPCe)) nPAv))))) (pZB 38 (pZB 31 (pZB 28 (pZB 26 (pZL (pZQ nPw)) (pZB 27 nPEe (pZL (pZQ (pZA nPG nPR))))) (pZB 29 (pZL (pZO (pZQ nPC0) (pZQ (pZA nPEf nPAE)))) (pZB 30 (pZL (pZO (pZQ nPC0) (pZQ (pZA nPEg nPt)))) (pZL (pZQ nPEh))))) (pZB 34 (pZB 32 nPEi (pZB 33 nPEj nPB7)) (pZB 36 (pZB 35 nPEk nPEl) (pZB 37 nPEm (pZL nPEn))))) (pZB 44 (pZB 41 (pZB 39 (pZL (pZQ nPEo)) (pZB 40 nPf (pZL nPB4))) (pZB 42 (pZL nPEp) (pZB 43 (pZL nPCx) (pZL nPCF)))) (pZB 47 (pZB 45 nPAO (pZB 46 nPBJ (pZL (pZO (pZQ nPBq) (pZQ (pZA nPS nPb)))))) (pZB 49 (pZB 48 nPBD nPAo) (pZB 50 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPm (pZD 0)) nPBZ) nPG) nPR)) (pZQ (pZA (pZA (pZA (pZA nPX nPk) (pZC (2) 6)) nPB) nPJ)))) nPAD)))))
private def bKM:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem certf2fc0B (c:Int.Internal.Linear.Context) (h:present c tblf2fc0B) : False :=
 sumFalse c tblf2fc0B
  (WD 39 (WS 13 3 0x4139048812) (bKM 0x2852c88047bc5638010482a4062fafe8180c60ae55647500146728183e6027a6380104869aa18fe08fee8818505730c8ea0028ce50307ba952a54a952aa2c59633fd2604cdd8f719e2ddc0730c13fd4f02624cd7917b687cd91d760051ce483d7c631e6516981c00000631084518c560cc1237d11000121e57433473001063950f5f5af2497f0bdc24091eecba3d8ce2918a4cc09fd4ea7f809e8b9c2c00931c8874f2caa1d5ec01e10042c8a389d24cdb0e85e43c27f135785e3e00278a7180127294105e8611986400343458a107c110fd3f4c78002355942b39e2018672a1abec55e9819d88bcf8ae411b03fd781899d112d9a488cd5400821c9066f36f24f966c86019962b89e48789ca403fd1e31806138a36d11335ca26180126395109e966870000d0d30040952383f84600129ea858c8d983001c672819beb0fc3ec63c28800190a818c18c019e0fd181fc80e038e191e899c00821cb076fb98db01220080b08073e2448913044c43e960b0f84400a22de2bf079fde20c50b642caf0014472a17bc5580100c350c0081224137e54e40880202c201cf336a06148030040586049e39e18c02dc6008070c093d981832c0c010161410788663a000988434088630c7022dfa60040113cd5cae7880619ca868f84482e01aee2a56591a11a12806bacb1ff4c3c0c17cd897b770e641febc0c4d92e919c3001c872217bef1055b8556100488203212d0ea52090ad208fd46a9e809e7d986400931c8876f287647555803c40b60405129a2d53724742ab2508fe468aa8555442027fa6700147294119e241ccc1e4182c9b12f4b2534192a8ff5e460627ecf69896f001c87281c3ff0e4204204946c046088c3f9650fe9c740408ec9bf92337a00390e54387dac49a9104284b38debf069fd6008cc90c200a23920a1e2cc8a002388360969e6200c27180dbdee1321010e042385d0106f39f8c867e93042910782e052f2b11418200418e543f792e52030123412a8e005212803cfe6010095e00ba27a8dab6007194b070fa960c7a20c024a363c2e35fd380889c112a10373036e00390e483078c79259699007c004212891cd80ce247f218c40012139d34b6899400829ca87af1ec63c51003f0090d031823948833812b1fa603f2004a7aa30d932801033960f9eb1609869304c9d8f719e2ddc07233e0304ff53c09893227ecbdb43e6c900a39c907cf30a6832b1179f15c8222a8607faf031321fb25b34911a01043920d1f900ae0121a0018a9204b880fd3002000f322cf984018672a183e12a00006bd4b0b1667fa4c4993b1ee33c5bb80e61827fa9e04c499af22f6d0f9b23a4c00a39c907afabd3132b1179f15c823607faf03133a225b349119a6801043920cde63d224a88b9e2ab303fae044988a25440dc889a9001c6724183e3091c89652f200b0003e2212888e867123f90c62000909434976d119400929ca87ef58b3afbdde49838704c1179763dc67b0609fea78131264c5d97b2dddd918e60051ce4c427e3ddcc982fc181bcd88bcfb303fd78189928d92cae588cb8c00821c9870f11eeac9051040dcd1173db03fae044921b252aac44b8800e33930d1e418c30c220080b0a083cab0c000160c0b7a5c50e004121a04a11c802904acfd81004a7aa13d23656c00719ca86cf2c0cf045002058503de5f))
  h (by decide +kernel)
private def tblf2fc0T:=pZB 15 (pZB 7 (pZB 3 (pZB 1 nPAq (pZB 2 nPAd (pZL (pZQ (pZA nPH nPB))))) (pZB 5 (pZB 4 (pZL (pZQ nPn)) (pZL (pZQ (pZA nPCX nPr)))) (pZB 6 (pZL nPBX) (pZL (pZQ (pZA (pZA nPBZ nPQ) nPP)))))) (pZB 11 (pZB 9 (pZB 8 (pZL (pZQ (pZA (pZA (pZC (2) 6) nPE) nPN))) nPz) (pZB 10 (pZL (pZQ (pZA (pZA (pZA (pZA nPH (pZC (3) 12)) nPAm) (pZC (-4) 18)) nP0))) nPv)) (pZB 13 (pZB 12 (pZL (pZQ nPAE)) nPEC) (pZB 14 (pZL (pZQ (pZA (pZA (pZA (pZA nPO nPP) nPj) nP0) nPt))) nPCj)))) (pZB 23 (pZB 19 (pZB 17 (pZB 16 (pZL (pZQ (pZA nPBj nPAK))) (pZL (pZQ nPCt))) (pZB 18 nPAv (pZL (pZQ (pZA nPE nPr))))) (pZB 21 (pZB 20 nPA4 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPV nPAe) nPL) nPP) nPAF)) (pZQ (pZA (pZA (pZA nPAe nPB) (pZC (2) 14)) nPP))))) (pZB 22 (pZL (pZQ (pZA (pZA (pZA nPZ nPY) nPB) nPP))) (pZL (pZQ (pZA (pZA (pZC (-4) 4) nPE) nPR)))))) (pZB 27 (pZB 25 (pZB 24 (pZL (pZQ (pZA (pZA (pZA nPX (pZC (4) 4)) nPQ) nPM))) (pZL (pZQ (pZA (pZA nPU nPD) nPM)))) (pZB 26 (pZL (pZO (pZQ (pZA nPX nPM)) (pZQ (pZA nPd nPD)))) (pZL (pZQ (pZA nPg nPB))))) (pZB 29 (pZB 28 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCz (pZC (-64) 5)) (pZC (14) 8)) nPE) (pZC (9) 10)) (pZC (-3) 11)) (pZC (-66) 12)) (pZC (-19) 13)) (pZC (-21) 15)) (pZC (-6) 16)) (pZC (52) 18)) (pZC (17) 19)))) nPf) (pZB 30 (pZL (pZO (pZQ nPB8) (pZQ nPe))) nPAk))))
private theorem certf2fc0T (c:Int.Internal.Linear.Context) (h:present c tblf2fc0T) : False :=
 sumFalse c tblf2fc0T
  (WD 20 (jI 664212 0x181616011157f133f30aaa8c8e803c27a094) (WD 28 (jI 132227 0x746a) (WD 29 (jI 132484 0xd00045) (WD 30 (jI 934548 0x14eb8000481a8a0070404e1f8561fa850d802fe04d0) (WD 25 (jI 668309 0xbc6ce0001911a00e21fce3f61857b1649ac) (jI 668307 0x17959c00025403035fb0710ae32a803c9cc))))))
  h (by decide +kernel)
private def tblf2fc0L:=pZB 35 (pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nPAX nP6) (pZB 3 nPEQ (pZL (pZQ nPAF)))) (pZB 6 (pZB 5 nPER nPAP) (pZB 7 (pZL (pZQ nPBK)) (pZL (pZQ nPES))))) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ nPET)) (pZL (pZQ nPEU))) (pZB 11 nP9 (pZL (pZQ nP5)))) (pZB 14 (pZB 13 (pZL nPEV) nPEW) (pZB 15 (pZL (pZQ nPEX)) (pZB 16 (pZL (pZQ nPEY)) nPEZ))))) (pZB 26 (pZB 21 (pZB 19 (pZB 18 nPEa (pZL (pZQ (pZA (pZC (-2) 0) nPE)))) (pZB 20 nPEb nPEc)) (pZB 23 (pZB 22 nPEd nPCy) (pZB 24 (pZL (pZQ nPCe)) (pZB 25 nPAv (pZL (pZQ nPw)))))) (pZB 30 (pZB 28 (pZB 27 nPEe (pZL (pZQ (pZA nPEf nPAE)))) (pZB 29 (pZL (pZQ (pZA nPEg nPt))) (pZL (pZQ (pZA (pZA (pZA nPL (pZC (2) 16)) (pZC (-4) 19)) nPt))))) (pZB 32 (pZB 31 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPU nPA1) (pZC (4) 12)) (pZC (5) 14)) nPA0) (pZC (-5) 20)))) nPEl) (pZB 33 (pZL (pZQ nPEh)) (pZB 34 nPEi nPEj)))))) (pZB 52 (pZB 43 (pZB 39 (pZB 37 (pZB 36 nPB7 (pZL (pZO (pZQ (pZA (pZA nPA nPBa) nPn)) (pZQ (pZA nPF nPC))))) (pZB 38 nPEk nPEm)) (pZB 41 (pZB 40 (pZL (pZO (pZQ nPG) (pZO (pZQ (pZA nPU nPJ)) (pZO (pZQ nPK) (pZO (pZQ (pZA nPS nPD)) (pZO (pZQ (pZA nPA nPE)) (pZO (pZQ (pZA nPA nPQ)) (pZO (pZQ nPCl) (pZO nPCP (pZQ (pZA nPd nPg))))))))))) (pZL nPEn)) (pZB 42 (pZL (pZQ nPEo)) (pZL (pZO (pZQ (pZA nPU nPJ)) (pZQ (pZA nPd nPR))))))) (pZB 47 (pZB 45 (pZB 44 (pZL nPB4) nPAO) (pZB 46 nPAk (pZL nPEO))) (pZB 49 (pZB 48 nPAD (pZL (pZO (pZQ (pZA nPU nPN)) (pZQ (pZA nPd nPP))))) (pZB 50 nPf (pZB 51 (pZL (pZO (pZQ (pZA (pZK 6) nPt)) (pZQ (pZA nPAS nPAE)))) nPBJ))))) (pZB 61 (pZB 56 (pZB 54 (pZB 53 (pZL nPCF) nPAo) (pZB 55 (pZL nPEp) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPS (pZD 0)) (pZC (2) 7)) nPG) nPR)) (pZQ (pZA (pZA (pZA nPCq nPA7) nPB) nPJ)))))) (pZB 58 (pZB 57 (pZL (pZO (pZQ (pZA nPB8 nPV)) (pZQ (pZA nPe nPb)))) (pZL nPEP)) (pZB 59 (pZL (pZO (pZQ (pZA nPX nPV)) (pZQ (pZA nPm nPb)))) (pZB 60 (pZL (pZO (pZQ (pZA (pZK 15) nPt)) (pZQ (pZA (pZN (pZK 16)) nPAE)))) (pZL (pZO (pZQ (pZA (pZK 16) nPt)) (pZQ (pZA (pZN (pZK 17)) nPAE)))))))) (pZB 65 (pZB 63 (pZB 62 (pZL (pZO (pZQ (pZA (pZK 12) nPG)) (pZQ (pZA nPBW nPB)))) nPAZ) (pZB 64 (pZL (pZO (pZQ (pZA nPq nPN)) (pZQ (pZA nPs nPP)))) (pZL nPCx))) (pZB 67 (pZB 66 nPBD (pZL (pZO (pZQ (pZA (pZK 6) nPr)) (pZQ (pZA nPAS nPn))))) (pZB 68 (pZL (pZO (pZQ nP0) (pZQ (pZA nPA nPAF)))) (pZB 69 nPAc (pZL nPCg)))))))
private def bKN:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i (WS 12 2)) (WS 12 2) 7 1 2
private theorem certf2fc0L (c:Int.Internal.Linear.Context) (h:present c tblf2fc0L) : False :=
 sumFalse c tblf2fc0L
  (WD 39 (WS 12 2 0x84e82e) (WD 39 (jI 398471 0x16410ec14093) (WD 39 (WD 42 (jI 398471 0x17010ec14093) (WD 43 (jI 132484 0x802788) (WD 40 (jI 1411 0x36c3) (bKN 0xa0a0a0b0b4e4e8e090c578bfbc01f88e808a8da25269fcd90809491825b7c40d9001887281abd06241320500ab91edfc07639dc0e5062e2f004d6a86515ff9f2381c227f51842805f5e586da008314b08af78627a7c2fe1f7428110b12e694724f4408899604ab7c088d9000c24920c9fc0133201a00c0d08083e3a1c5e3bc701d91b04a088c38a391c597b87197f592040e28bc0565380410a58407a0c482640a01578565f65f01d8d0d2cdc12f13a8411e12f1ff3c8c0c12efd4401b59c1bd3e40125296111ec4ed6a147c7ce308c0312c3728487f81466300c25187c25180404ea9ae360580024a92a21bf80d1ee79c10ba0044284b2d206c7f901002320c690246203f8004992483a7a0c482640a01574fbff31088044a1b192899dc2201148ac04aabe10159000e44920d1e82d2161058055d724f051cc0524463248b1053a442fef1014052bcf866858200418e48367a8312f3028330acd54725c38b25014900883458d6277dabf558940511d562949c5823500a31c9882f6410044f86fe80b093329792300c348a079ed025266c718c80037708b98e76fd6200486b186ce700184726183da92921b05f382361d9000d0d007fcff8000d044d154bb10f60028ce50317b725252525713e8a9c71c73200123acddbf800121745cce33c00619c985efc011952802470c3004048a059eb29281896004090e083e12a06a20a00afc2540b040d015f7019c84c810e021000fc63004038b06de60444c181001418b060080b140cbd29292929b8f13f5cb1e39c880929db37b7f8202486c94b9b371030600390e4c357911e384286780102c3824fc011952802470c3004048a059f095090031e12884881a80afc2540b040d015f84a82e018f9e3f71c2f200145c22e639dbf064e200264212659786ce70018472c1bbd919963a2f5e0e12324221387a4c198976d3f5312010911a48a52c91680494e4c3c7880227c37f405849994bc918061a4503cfe2023c18c1d8905917aa60dcbf8830fe83cc2c4b844bf800e13920d5e5c12e0a6db222112062aa033810c817f44021b9281024dae6e6c2020a72a1e3c9c5c744110042385d5bcd6a27f3d0107809c780bc12f6b11418200418e503c7a0c482640a01575e6012b8b84b900c0e002215410933b1fa3100022ad25cd132801043930d9ec47c258077566520b22f40a224ff6111f40492aaea488825001c272a1b3d06241320500abb8e8822008470bab794fc6413f498fa020f05c021c25ed622830400831ca078f585a5f70b2212164bb4a43c9e8798489a2e12dbe08a00c13920b9e82d2161058055c75e377248472492747b21867170dcfea712409262d97a5bb6558b080498e4c3e7c2840000c785084e018e5f)))) (WD 39 (WS 12 2 0x84e80c) (WD 42 (jI 398471 0x17010ec14093) (WD 49 (WS 13 3 0x418904c814) (WD 39 (WD 43 (bKN 0x666c2fade4fe6a11812160be88f9ff1044b82e4b9628d9c6200c23950d1ec8b05e119c4014751a2383010601469140ebe17c0ec08190c2214020c02016241b7cbd66c24723c39408c00928d812e0092d1fd38880812cfa11db3c8dd00821cb07ef878ce200a0eb911c600a3488061e09) (bKN 0xb0b4f0f8ef814e48b4c124e8f64b032283119e3d4e24812589af7583650020c7241d3d414141414141d1c2a7c88cb11f01dc50151108cdc0401713cdb3cc60b88a0290d9be19a18c00598e504278b3d8125d25c076000004c44a24500606447249a786400024469015b488009294b084f4794338e0438024217358706271001310424c495a091c87900e23940ddfdf64834c924e8f64b032283119e3d4e24812589af7583650020c7241bbca5f220204b8804791251b200075013f56bd3888090b5b025a33e2080590e483e790025cc29415832b12f4208a553fd7898191fb4bb4e08d00721c906af850800018faf916409710f11251b28060758bd388809116c25d036002487241a3cdb0c000160c0b7b93a2447297dbfcc848e04344173c11bbf0901192c84a4461113880081a4906ef2499712e02fbfb048c024a210b63246c92dc40009512d0c6ca5800e23950ede71c32e02fcfec4121c08470bab7af029888020f03907024ba10ab1140c10024c72a21bc63c05f9fec911a6092747b2581911062369c49024b1317bac12ca00518e483d7a0b485841601576cbf3d75911201250b620c1f1ff04046c2c6c5896ae00873800c43960d9ea0d4b87c41f4171048055c93c1485244631cc122c41f2442fef1014052bcf866858200418e48367b2342f0ebcfc636e7145102101081c21d2190c1460669f28288100084609aa2422900c49c988cf6611ceebc6ee492249d1ec8619c5c373fa9c4902498b65e96ed9562c201263930f9f1001472e42008070c08bd29292929b9414141294140f13f5cb1e39c880929db37b7f8202486c94b9b371030600390e4c3578c418a606b80102c3822fe04b878047a1c29e4002390008ca12311c996245f4000024258d29d8c61a2328012539711df939691dc16f1a6410025286b3382547f0000252575a60d965001c672a1cbcf13f5cb1e39c883f91251b66f6ff040490d9297366e2080390e4c357c2840000c7472192308287004048804dee18f32f661a8f0e722424a169c0e25704b47f2630e220204b243a738372ad0020872e21bcf92e12e6bae21c841421609408a3f2ce0951fa2d20004a516a1c1b2ca00388e5c3f7a5c25c62a386320201084a120415855448be561000024305c23459400729cb87cf4850505050507097997b36d4788b9101352b3807143825a3f925871101025921d45c1b95e8010439710dee410296060080b0a083d0f31210c91a45de166f18feb890247da525089e20030ce4c307a5c04f23897a01f20224512003c4746724be864000244a100b92e8a7348ca009294b088f1c1e8e14e441fc88a95b1bb7f8202446c94a99b28200e43920c5f0a1000031c8f11e4821923485de0eafeb8902486c94a3c112e20038ce48317c2442500c784a81a882802bf09502c1034057e12a0b8063983a050844180202c3024f36c3000058302de57)) (WD 39 (WS 12 2 0x84e814) (WD 39 (WS 12 2 0x84e800) (WD 39 (bKN 0x353608f87997f2d4146ce0a51023e125fc8c8a051f817cfc040914533315100829cb080f5a3cefb11aa04946c803c5527c101292504b6388200c43920b9eac75f2ddc9228e4124e8f6430ce270de2f5389204918b62f49bb62ac584028c726203d9213f1ec077e1918486020c028d2281c7a5da38e7c51c398039a0121a04b89523c00009488c236ce46d00719ca872f477da8015a0121ab4ca87e08b000488e2445036813300c33950c9e0b) (WD 36 (bKN 0xd4b4e4e0e8479bfefc01f8e23920c2e179a2120ce2897fe0e038223f94e085499d83350020c72c223e3e20f08febc01f8a229a21198e010e68bfc140518c5108c330255326409da00498e58457ba3c3d3e5fcf388446a1b1003c2a49e820114894095638406c80062249064fe0099900d0060684041eb210b2ecb80ec2001f10b09511319470963fb20012a1e02b1b6001c452c1dbd6a65f07f87b7c01f8c46447858dc0644698892e8ff8301812f22c4b81bca2200494e58467bb5a851f1f38c231ac3728487f81466300c25187c25180404e90c46b8d81a00092a4a886f8e3af7f388446a1b1b046e87f41008c96237012908e0275001044920ddf3dfc7fe62111a86c400f0aa44022912809551c202b2001c892419bd58f92e01f91e92f4040a4044a7e823a2549250f0c8000488a100b897007d83486700514a58467a525252537425e5270cf3de788bf88408418e09d0e002318a285e1393a0400405e08e4adf2450cf000b3a4a896f684202bb8f823e8f25e4040c85454651c3c000121042485da68b3800e43950ede94e3e1cd1e5cc808091ab1bb878000442c849cb57241c001c872619bdc51c1de8f30e40818286b208850f00008242caca1b893c4038ce54367dec04f83d246842115e0389d252c18791ba2f288f722100417891100bc8004e2930a00a394b096f84a848018f0950351090057fb8e703401812100e7c2541700c76c685e58a2f599020d0543249a07ec80003438d23253b3666800c33960d5e949494950c5daf01df181c98a10e2020102b140e3d812a01ba20c7840e8480474e1dc27a7748fe4208411c474d9918f649413fa104c02713048fc9b57148051ce5c4f7ac0ce840278be380bd63d0dc0080912adac1e80a0104a231e899c00821ca878f223c70850cf0020587049e3392b95e9c11cb898004050aae3a170014204450a619b1ce001869281c3c40e033bb833384f2273d4f31211800820839821c03a66695c4fcf0100102b87f1111514805a0e584f7de2bbe0ed726600822a105008f0a3c00020916ad628e7880619ca86af84a848018f0950351090057fb8e703401812100e7c2541700c77e17a03793dd3ca8cc1861d23b4c103bcf20423cc28925b459ae801033920e9ecd00c12019dc1a166b2790b606082090dc3d268cc88519d4c880412332c681c88b4028a72a223c4f617e5b1c027c10909fd05a63810c028ce382578cf481271040020243824f80688284828b85fc5812c1209f681642800a348c081f0d99190ed0419231000809140b3d9c10806472e3e260010341aa8ee84088a14033639c0030d2483279009845c2fe2c0960904fac040b2140051a4704af9c60217f16c3a6041209f68164c800a348d08de33d2049c410008090e093d5980eecf8333398cc592f40bdff075c22741f274013967079fe00304e583778e0c63f2041a1ab00e97e003f8002c0564fbca7880619c985ef31df5872041a1aa768fc3283f062c001314620ec1584328a91cf100e33960f1e57) (WD 68 (bKN 0x7e80585a66ba4fbbed1485a2ed29d27c41226b04a92be08a00c23920b5ee4e1148f97edf38c2312c37190100ac9fe3710c0317c4b0258c46b044366001ca92a1f3eaf94540438840505098c01816281b7ba3e5fcf388444a2b1003c2a49e820114894095638406c80062249064f1f585ece3938f97007e1084441221c10970f8ea1c12d7810041c08b5013cc98a444f80146396131ee3865c03f9ce7f620884713ab7af0620083c0e41c05e04ba10ab1140cb0024c72a213d3dfc7fe6211128ac64a2691008a4460252112f84057400391248347a0b485841601578b82480de3f27d4641685d99811427f808051f4cdccd800e13940d1e3982175e70842228963284043fa78010f00f0f00018429f1d86c60020a9281ebd798159615301bff483e0f11c4725caf3b0445c3ff0701cc4391160a091cd979c040518e4c417d80977083c7106404088952c4fd9fc000241682832054c00721c986af6611247c25c7331905a1768a48ff2121f413927a91c1ba00e13930cded4b0435e11e014750c0a238c01469120dbe0129292a18ef0f6d020e60150a980185624197a5253411833a2017c46ba49c93c01028ea08d021fd0004b38186c99c00819ca072f6c5c33a2013cbe702f78e4dc01028aa8bd3fa060209898c6cb3800e33950e5fae23f840b218448321000c29180d3c47033a0805723d9d24724b80080620222a08ea45f500484a1c03688ce00494e54417b72ca4a06258010243820f4619902011e35ad24e67000402088548c9227c51300121b18033473001063950fdf0950351050057e12a05820680afc2541700c74a4a4a863bc3db4083980542a60061589065e9494d83392b95e9c11cd858004050aadfa170014204450a619b1ce001869281c3c67a40938820010121c127aade4c880202c201cf6e594940c4b0020487041e50952f344084214c0080b120bbe12a06a20a00afc2540b040d015f84a82e018eda0980fe348862125c00807180cbd9a01b06013efae64f855e8452164be13fd44983e498018a3671880308e54367ab380ce5247c25cab31905a17a051127fb088fa02495575244480709ca870f58403bf03dbaba0209155159043fa0011148ac13d01358a1919901033940e5faea1f840b218448321000c29180d3da019ef9f0a586044494ad413fc801160f160006e849cc0310e50347b59e0f60a81048aa95902aa0fe8003c8ac27a05ae4cc80719ca066f27171d10442389d5bcd6a27f3d0107809c780bc12e842ac45065801063940f1e51) (bKN 0xacb9a7848924e9764b03224188c9d09fd9060902489f65eeb05790024c7241cbda96169c9d1f06adf029c44494ac803c5527a711012934b63881b200310e48317b827bbf57cc422250d8cc0c1b24f1b0384402291a5251c0668006224a06ef42f0079c74e380ec2212212238248b4164499c25af1642010e08b50138cb293d80146296121e87971c197b9fcc40882384e96f2f014c220040f01c81c04972105584501960024c92a22bc6a93effcc42225158801e153b8440229192aa384056400391248347a0b485841601578421004fec8dd3851320c20c42845242c31025ae210b7ca204180182104d66944c611f800168395135ec9880ff1591ae0881048aa457ea08002c4252c4ab20e39e2018672a1abdc0bf72c78c724495117bc51dbf9171c48124364a58df0113060038ce54387a525252525371e27eb963c739111153b66f6ff040490d9297366e2060c00721c986af13e13e4163c63908844a6b099ec61c4c9fd6c4201098a1b40b1c90d5800e5397101f3e89351e22e42211981496871438991fd1c420109890da0517242ab0020a72c1fbdc82052c0c010161410798b7840a58180202c3024f84a816081a02bf09505c031d001debb751101022255827e201f8a30001a2a1e10371005200310e58387b3404264cd9c89c053a774264268768ee9382046866f693fe27a098bd94f8026a76ddc80cc5d00b494a89af6458873e892019ccbd6ba10442389d5bd13f499083c0e41c092e842ac45101263940fdf0be076040c86110a01060100b120dbf07019f1c1281fcaa2320b42f4327fb088fb23513f22680384e50347a33f80cf7325fcb5051294488f4497f84b051f817cfc5228a3315100829ca07af8841e3600a074e4438600a3588069e2f)))))))))))))
  h (by decide +kernel)
theorem xf2fc074
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (hp:HPass (2*g) u n ht)
 (hh3:g=0 -> u%4=3 -> -1<=ht)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0 -> 0<n -> 4*((e+n)/4)-e<=tw)
 (va:v=1 -> a=1)
 (mm:Mid72 i k r e w g a M) :
 0<=19*k+21*r-7*e-17*w-9*g+66*i-14*b-52*v+4*a-4*(a%2)+(1*D)+8*(g-g%8)+3*ht+6*(if 0<g then e else 0)+6*tw+M := by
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
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= e := by clear * - en;omega
  have f6 : 0 <= 1+(-e) := by clear * - eu;omega
  have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 <= r := by clear * - rn;omega
  have f10 : 0 <= i+k := by clear * - ki;omega
  have f11 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f12 : 0 <= a := by clear * - an;omega
  have f13 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f14 : 0 <= (-4)*(z/4)+z := by clear * - zd;omega
  have f15 : 0 <= (4)*(z/4)+(-z) := by clear * - zd;omega
  have f16 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f17 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f18 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f19 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f20 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f21 : 0 <= (-4)*(u/4)+u := by clear * - ;omega
  have f22 : 0 <= 3+(4)*(u/4)+(-u) := by clear * - ;omega
  have f23 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f24 : 0 <= g := by clear * - g0;omega
  have f25 : 0 <= (-g) := by clear * - g0;omega
  have f26 : 0 <= i+r+(-w) := by clear * - wi;omega
  have f27 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f28 : 0 <= 3+(4)*((e-u)/4)+(-e)+u := by clear * - ;omega
  have f29 : 0 <= 2+tw := by clear * - tl;omega
  have f30 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f31 : 0 <= 2+ht := by clear * - hl;omega
  have f32 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= ht) := by clear * - h0 g0;first | omega | (by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f33 : (0 <= 2+(4)*(u/4)+(-u) \/ 0 <= 1+ht) := by clear * - hh3 g0;first | omega | (by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f34 : 0 <= M+i := by clear * - mr;omega
  have f35 : (0 <= (-1)+(-k) \/ (0 <= (-1)+k \/ (0 <= (-r) \/ (0 <= (-2)+r \/ (0 <= (-1)+g \/ (0 <= (-1)+(-g) \/ (0 <= (-1)+(-w) \/ (0 <= (-1)+w \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ 0 <= (-2)+M)))))))))) := by clear * - mz;first | omega | (by_contra! tmp;have a0:=mz (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f36 : 0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+(7)*e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w := by clear * - bad g0;omega
  have f37 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f38 : (0 <= (-1)+(-(g/8)) \/ 0 <= (g/8)) := by clear * - ;omega
  have f39 : (0 <= (-tw) \/ 0 <= (-1)+tw) := by clear * - ;omega
  have f40 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  have f41 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ;omega
  have f42 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f43 : (0 <= 1+(-w) \/ 0 <= (-2)+w) := by clear * - ;omega
  have f44 : (0 <= (-b) \/ 0 <= (-1)+b) := by clear * - ;omega
  have f45 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f46 : (0 <= (-2)+(-tw) \/ 0 <= 1+tw) := by clear * - ;omega
  have f47 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ;omega
  have f48 : (0 <= 1+(-r) \/ 0 <= (-2)+r) := by clear * - ;omega
  have f49 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ;omega
  have f50 : (0 <= ((e-u)/4)+(z/4) \/ 0 <= (-1)+(-((e-u)/4))+(-(z/4))) := by clear * - ;omega
  have f51 : (0 <= 2+(-r) \/ 0 <= (-3)+r) := by clear * - ;omega
  have f52 : (0 <= (-(u/4))+(z/4)+b+(-2)*i+(-r)+w \/ 0 <= (-1)+(u/4)+(-(z/4))+(-b)+(2)*i+r+(-w)) := by clear * - ;omega
  have f53 : (0 <= (-1)+(-w) \/ 0 <= w) := by clear * - ;omega
  have f54 : (0 <= (u/4)+(-(z/4))+(-i)+(-k)+(-w) \/ 0 <= (-1)+(-(u/4))+(z/4)+i+k+w) := by clear * - ;omega
  have f55 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ;omega
  have f56 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ;omega
  have f57 : (0 <= (-2)+(-((e-u)/4))+(-(u/4)) \/ 0 <= 1+((e-u)/4)+(u/4)) := by clear * - ;omega
  have f58 : (0 <= (-1)+(2)*(u/4)+(-(u/2)) \/ 0 <= (-2)*(u/4)+(u/2)) := by clear * - ;omega
  exact certf2fc0A (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZB 4 (pZL M) (pZL (g/8))))) (pZB 8 (pZB 6 (pZL ((r-e)/2)) (pZB 7 (pZL ((e-u)/4)) (pZL (u/4)))) (pZB 9 (pZL (u/2)) (pZB 10 (pZL (z/4)) (pZL a))))) (pZB 17 (pZB 14 (pZB 12 (pZL b) (pZB 13 (pZL e) (pZL g))) (pZB 15 (pZL ht) (pZB 16 (pZL i) (pZL k)))) (pZB 20 (pZB 18 (pZL r) (pZB 19 (pZL tw) (pZL u))) (pZB 21 (pZL v) (pZB 22 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩,⟨⟨⟨⟨f29,⟨f30,f31⟩⟩,⟨⟨f32,f33⟩,⟨f34,f35⟩⟩⟩,⟨⟨⟨f36,f37⟩,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩,⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= 1+(-e) := by clear * - eu;omega
  have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 <= a := by clear * - an;omega
  have f10 : 0 <= z := by clear * - zn;omega
  have f11 : 0 <= (-4)*(g/4)+g := by clear * - gd;omega
  have f12 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f13 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f15 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f16 : 0 <= (-2)*(u/2)+u := by clear * - ;omega
  have f17 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f18 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f19 : 0 <= (-4)*(u/4)+u := by clear * - ;omega
  have f20 : 0 <= 3+(4)*(u/4)+(-u) := by clear * - ;omega
  have f21 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f22 : (0 <= i+r+(-w) \/ (0 <= (-e)+(2)*g+(2)*i+r+(-2)*w \/ 0 <= 4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)) := by clear * - ml;omega
  have f23 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f24 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f25 : 0 <= (-z) := by clear * - zz;omega
  have f26 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f27 : 0 <= (-g)+r := by clear * - far;omega
  have f28 : (0 <= i+r+(-w) \/ 0 <= (-a)+(-2)*g+r+w) := by clear * - far;omega
  have f29 : (0 <= i+r+(-w) \/ 0 <= a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f30 : 0 <= 3+(4)*((e-u)/4)+(-e)+u := by clear * - ;omega
  have f31 : 0 <= 2+tw := by clear * - tl;omega
  have f32 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f33 : 0 <= 2+ht := by clear * - hl;omega
  have f34 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-u) \/ (0 <= (4)*(u/4)+(-u) \/ (0 <= (-2)+(-4)*(u/4)+u \/ 0 <= ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f35 : (0 <= (-v) \/ 0 <= 1+(-a)) := by clear * - va ii iv vn;first | omega | (by_contra! tmp;have a0:=va (by omega);omega)
  have f36 : 0 <= M+i := by clear * - mr;omega
  have f37 : (0 <= (-1)+(-e) \/ (0 <= (-1)+e \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ (0 <= 1+(-a) \/ (0 <= (-3)+a \/ 0 <= (-2)+M)))))) := by clear * - me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f38 : 0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w := by clear * - bad ge;omega
  have f39 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f40 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f41 : (0 <= (-2)+(-((e-u)/4)) \/ 0 <= 1+((e-u)/4)) := by clear * - ;omega
  have f42 : (0 <= 2+(-(u/2)) \/ 0 <= (-3)+(u/2)) := by clear * - ;omega
  have f43 : (0 <= 3+(-k) \/ 0 <= (-4)+k) := by clear * - ;omega
  have f44 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f45 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f46 : (0 <= 1+(-(u/4)) \/ 0 <= (-2)+(u/4)) := by clear * - ;omega
  have f47 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ;omega
  have f48 : (0 <= (-(u/4)) \/ 0 <= (-1)+(u/4)) := by clear * - ;omega
  have f49 : (0 <= (-4)+(-(a/2))+(-2)*((e-u)/4)+(-g)+r \/ 0 <= 3+(a/2)+(2)*((e-u)/4)+g+(-r)) := by clear * - ;omega
  have f50 : (0 <= (-(u/2)) \/ 0 <= (-1)+(u/2)) := by clear * - ;omega
  exact certf2fc0B (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZB 4 (pZL M) (pZL (g/8))))) (pZB 8 (pZB 6 (pZL ((r-e)/2)) (pZB 7 (pZL ((e-u)/4)) (pZL (u/4)))) (pZB 9 (pZL (u/2)) (pZB 10 (pZL a) (pZL b))))) (pZB 16 (pZB 13 (pZB 12 (pZL e) (pZL g)) (pZB 14 (pZL ht) (pZB 15 (pZL i) (pZL k)))) (pZB 19 (pZB 17 (pZL r) (pZB 18 (pZL tw) (pZL u))) (pZB 20 (pZL v) (pZB 21 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨⟨f34,f35⟩,⟨f36,f37⟩⟩⟩⟩,⟨⟨⟨f38,⟨f39,f40⟩⟩,⟨f41,⟨f42,f43⟩⟩⟩,⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have tn:=tn (by omega) (by omega)
  simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= 1+(-e) := by clear * - eu;omega
  have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 <= r := by clear * - rn;omega
  have f9 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 <= a := by clear * - an;omega
  have f11 : 0 <= z := by clear * - zn;omega
  have f12 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f13 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f15 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f16 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f17 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f18 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f19 : 0 <= (-u) := by clear * - near;omega
  have f20 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f21 : 0 <= D+(-g)+i+r := by clear * - near;omega
  have f22 : 0 <= (-4)*((e+n)/4)+e+tw := by clear * - tn;omega
  have f23 : 0 <= 3+(4)*((e+n)/4)+(-e)+(-n) := by clear * - tn;omega
  have f24 : 0 <= 2+ht+(-n) := by clear * - hn;omega
  have f25 : (0 <= 3+(-n) \/ 0 <= (-3)+ht) := by clear * - hn;omega
  have f26 : 0 <= M+i := by clear * - mr;omega
  have f27 : 0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w := by clear * - bad ge;omega
  have f28 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f29 : (0 <= (-1)+(-((r-e)/2)) \/ 0 <= ((r-e)/2)) := by clear * - ;omega
  have f30 : (0 <= (-((e+n)/4)) \/ 0 <= (-1)+((e+n)/4)) := by clear * - ;omega
  exact certf2fc0T (pZB 10 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZB 4 (pZL M) (pZL ((e+n)/4))))) (pZB 7 (pZB 6 (pZL (g/8)) (pZL ((r-e)/2))) (pZB 8 (pZL a) (pZB 9 (pZL b) (pZL e))))) (pZB 15 (pZB 12 (pZB 11 (pZL g) (pZL ht)) (pZB 13 (pZL i) (pZB 14 (pZL k) (pZL n)))) (pZB 18 (pZB 16 (pZL r) (pZB 17 (pZL tw) (pZL u))) (pZB 19 (pZL v) (pZB 20 (pZL w) (pZL z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨⟨f15,f16⟩,⟨f17,f18⟩⟩,⟨⟨f19,f20⟩,⟨f21,f22⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f25,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,f30⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 <= i := by clear * - ii;omega
  have f1 : 0 <= b := by clear * - bn;omega
  have f2 : 0 <= (-b)+i := by clear * - bi;omega
  have f3 : 0 <= v := by clear * - vn;omega
  have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 <= e := by clear * - en;omega
  have f6 : 0 <= 1+(-e) := by clear * - eu;omega
  have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 <= a := by clear * - an;omega
  have f11 : 0 <= z := by clear * - zn;omega
  have f12 : 0 <= (-4)*(g/4)+g := by clear * - gd;omega
  have f13 : 0 <= (4)*(g/4)+(-g) := by clear * - gd;omega
  have f14 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f16 : 0 <= D+(-2)*(u/2)+u := by clear * - lo;omega
  have f17 : 0 <= 1+(2)*(u/2)+(-u) := by clear * - ;omega
  have f18 : 0 <= (-2)*(a/2)+a := by clear * - ;omega
  have f19 : 0 <= 1+(2)*(a/2)+(-a) := by clear * - ;omega
  have f20 : 0 <= (-4)*(u/4)+u := by clear * - ;omega
  have f21 : 0 <= 3+(4)*(u/4)+(-u) := by clear * - ;omega
  have f22 : 0 <= 1+(-(g/4))+(2)*(g/8) := by clear * - gd;omega
  have f23 : 0 <= (-4)+g := by clear * - ge gd;omega
  have f24 : 0 <= (-1)+(g/4) := by clear * - ge gd;omega
  have f25 : 0 <= (-z) := by clear * - zz;omega
  have f26 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f27 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f28 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f29 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f30 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f31 : (0 <= (-v) \/ 0 <= 1+(-a)) := by clear * - high ii iv vn;omega
  have f32 : 0 <= 3+(4)*((e-u)/4)+(-e)+u := by clear * - ;omega
  have f33 : 0 <= 2+tw := by clear * - tl;omega
  have f34 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f35 : 0 <= 2+ht := by clear * - hl;omega
  have f36 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= 1+ht) := by clear * - h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f37 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-u) \/ (0 <= (4)*(u/4)+(-u) \/ (0 <= (-2)+(-4)*(u/4)+u \/ 0 <= ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f38 : 0 <= M+i := by clear * - mr;omega
  have f39 : (0 <= (-g) \/ (0 <= 2+(-r) \/ (0 <= (-e) \/ (0 <= (-2)+e \/ (0 <= (-1)+a \/ (0 <= (-1)+(-a) \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ 0 <= (-3)+M)))))))) := by clear * - mt;first | omega | (by_contra! tmp;have a0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f40 : (0 <= (-1)+(-e) \/ (0 <= (-1)+e \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ (0 <= 1+(-a) \/ (0 <= (-3)+a \/ 0 <= (-2)+M)))))) := by clear * - me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f41 : 0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w := by clear * - bad ge;omega
  have f42 : (0 <= 2+(-r) \/ 0 <= (-3)+r) := by clear * - ;omega
  have f43 : (0 <= 1+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ;omega
  have f44 : (0 <= 1+(-(g/4)) \/ 0 <= (-2)+(g/4)) := by clear * - ;omega
  have f45 : (0 <= (-(g/8)) \/ 0 <= (-1)+(g/8)) := by clear * - ;omega
  have f46 : (0 <= 1+(-(a/2)) \/ 0 <= (-2)+(a/2)) := by clear * - ;omega
  have f47 : (0 <= (-(u/2)) \/ 0 <= (-1)+(u/2)) := by clear * - ;omega
  have f48 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ;omega
  have f49 : (0 <= (-1)+(-(a/2)) \/ 0 <= (a/2)) := by clear * - ;omega
  have f50 : (0 <= 6+(-w) \/ 0 <= (-7)+w) := by clear * - ;omega
  have f51 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ;omega
  have f52 : (0 <= 3+(-k) \/ 0 <= (-4)+k) := by clear * - ;omega
  have f53 : (0 <= (-(u/4)) \/ 0 <= (-1)+(u/4)) := by clear * - ;omega
  have f54 : (0 <= (-2)+(-((e-u)/4)) \/ 0 <= 1+((e-u)/4)) := by clear * - ;omega
  have f55 : (0 <= (-2)+(-(a/2))+(2)*(u/4)+(-g)+r \/ 0 <= 1+(a/2)+(-2)*(u/4)+g+(-r)) := by clear * - ;omega
  have f56 : (0 <= (-1)+(-((e-u)/4))+(-(u/4)) \/ 0 <= ((e-u)/4)+(u/4)) := by clear * - ;omega
  have f57 : (0 <= 2+(-(g/4)) \/ 0 <= (-3)+(g/4)) := by clear * - ;omega
  have f58 : (0 <= 3+(-(u/4)) \/ 0 <= (-4)+(u/4)) := by clear * - ;omega
  have f59 : (0 <= 15+(-w) \/ 0 <= (-16)+w) := by clear * - ;omega
  have f60 : (0 <= 16+(-w) \/ 0 <= (-17)+w) := by clear * - ;omega
  have f61 : (0 <= 12+(-g) \/ 0 <= (-13)+g) := by clear * - ;omega
  have f62 : (0 <= 1+(-(g/8)) \/ 0 <= (-2)+(g/8)) := by clear * - ;omega
  have f63 : (0 <= 4+(-k) \/ 0 <= (-5)+k) := by clear * - ;omega
  have f64 : (0 <= 2+(-(u/2)) \/ 0 <= (-3)+(u/2)) := by clear * - ;omega
  have f65 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ;omega
  have f66 : (0 <= 6+(-u) \/ 0 <= (-7)+u) := by clear * - ;omega
  have f67 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ;omega
  have f68 : (0 <= (-a) \/ 0 <= (-1)+a) := by clear * - ;omega
  have f69 : (0 <= 3+(-((r-e)/2)) \/ 0 <= (-4)+((r-e)/2)) := by clear * - ;omega
  exact certf2fc0L (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZB 4 (pZL M) (pZL (g/8))))) (pZB 8 (pZB 6 (pZL ((r-e)/2)) (pZB 7 (pZL ((e-u)/4)) (pZL (u/4)))) (pZB 9 (pZL (u/2)) (pZB 10 (pZL a) (pZL b))))) (pZB 16 (pZB 13 (pZB 12 (pZL e) (pZL g)) (pZB 14 (pZL ht) (pZB 15 (pZL i) (pZL k)))) (pZB 19 (pZB 17 (pZL r) (pZB 18 (pZL tw) (pZL u))) (pZB 20 (pZL v) (pZB 21 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨f41,f42⟩⟩⟩,⟨⟨⟨f43,f44⟩,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩⟩,⟨⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,⟨f59,f60⟩⟩⟩⟩,⟨⟨⟨f61,f62⟩,⟨f63,f64⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.T60
