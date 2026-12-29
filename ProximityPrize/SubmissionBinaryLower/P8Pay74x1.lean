import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
-- P8_FAST_CUTS_V1
private theorem _p84x1_c0 (x : ℤ) : 0 ≤ (-1)+(-x) ∨ 0 ≤ x := by omega
private theorem _p84x1_c1 (x : ℤ) : 0 ≤ (-x) ∨ 0 ≤ (-1)+x := by omega
private theorem _p84x1_ck (a b x : ℤ) (h : a + b = -1) : 0 ≤ a+(-x) ∨ 0 ≤ b+x := by omega
private theorem _p84x1_dm2 (x : ℤ) : 0 ≤ 1+(2)*(x/2)+(-x) := by omega
private theorem _p84x1_dp2 (x : ℤ) : 0 ≤ (-2)*(x/2)+x := by omega
private theorem _p84x1_dm4 (x : ℤ) : 0 ≤ 3+(4)*(x/4)+(-x) := by omega
private theorem _p84x1_dp4 (x : ℤ) : 0 ≤ (-4)*(x/4)+x := by omega
private theorem _p84x1_dm16 (x : ℤ) : 0 ≤ 15+(16)*(x/16)+(-x) := by omega
private theorem _p84x1_dp16 (x : ℤ) : 0 ≤ (-16)*(x/16)+x := by omega
private theorem _p84x1_dm4s (a b : ℤ) : 0 ≤ 3+(4)*((a-b)/4)+(-a)+b := by omega
private theorem _p84x1_dp4s (a b : ℤ) : 0 ≤ (-4)*((a-b)/4)+a+(-b) := by omega
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x1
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
private abbrev nPA:=(pZV 13)
private abbrev nPAB:=(pZL (pZQ nPA))
private abbrev nPY:=(pZV 8)
private abbrev nPAH:=(pZL (pZQ nPY))
private abbrev nPL:=(pZK 1)
private abbrev nPE:=(pZD 13)
private abbrev nPCi:=(pZA nPL nPE)
private abbrev nPG:=(pZD 17)
private abbrev nPEt:=(pZL (pZQ (pZA nPCi nPG)))
private abbrev nPM:=(pZV 10)
private abbrev nPAC:=(pZL (pZQ nPM))
private abbrev nPV:=(pZD 10)
private abbrev nPCj:=(pZA nPL nPV)
private abbrev nPCD:=(pZL (pZQ nPCj))
private abbrev nPAm:=(pZC (-2) 3)
private abbrev nPD:=(pZV 15)
private abbrev nPBB:=(pZC (2) 3)
private abbrev nPI:=(pZD 15)
private abbrev nP5:=(pZL (pZQ nPD))
private abbrev nPC:=(pZV 14)
private abbrev nPDX:=(pZL (pZQ (pZA nPA nPC)))
private abbrev nPa:=(pZD 8)
private abbrev nPAb:=(pZC (2) 14)
private abbrev nPBk:=(pZC (-4) 17)
private abbrev nPN:=(pZD 18)
private abbrev nPf:=(pZV 7)
private abbrev nPAI:=(pZL (pZQ nPf))
private abbrev nPi:=(pZV 20)
private abbrev nPBL:=(pZL (pZQ nPi))
private abbrev nPc:=(pZD 20)
private abbrev nPF:=(pZD 14)
private abbrev nPDY:=(pZA nPF nPD)
private abbrev nPP:=(pZV 16)
private abbrev nPDZ:=(pZA nPC nPI)
private abbrev nPJ:=(pZD 16)
private abbrev nPO:=(pZV 18)
private abbrev nPr:=(pZV 1)
private abbrev nPA0:=(pZL (pZQ (pZA nPL nPr)))
private abbrev nPBC:=(pZC (-2) 5)
private abbrev nPBl:=(pZC (2) 5)
private abbrev nPCk:=(pZA nPL nPBl)
private abbrev nPEu:=(pZL (pZQ (pZA nPCk nPJ)))
private abbrev nPCE:=(pZC (2) 0)
private abbrev nPAn:=(pZA nPL nPCE)
private abbrev nPk:=(pZD 7)
private abbrev nPCl:=(pZL (pZQ (pZA nPAn nPk)))
private abbrev nPd:=(pZD 11)
private abbrev nPEv:=(pZL (pZQ (pZA (pZA nPA nPD) nPN)))
private abbrev nPA1:=(pZQ nPG)
private abbrev nPe:=(pZK 2)
private abbrev nPT:=(pZN nPe)
private abbrev nPDa:=(pZO nPA1 (pZQ (pZA nPT nPD)))
private abbrev nPBM:=(pZC (-4) 4)
private abbrev nPDb:=(pZA nPL (pZC (4) 4))
private abbrev nPBm:=(pZN (pZK 16))
private abbrev nPK:=(pZV 12)
private abbrev nPR:=(pZV 9)
private abbrev nP9:=(pZL (pZQ nPR))
private abbrev nPAc:=(pZC (-2) 2)
private abbrev nPo:=(pZV 19)
private abbrev nPBV:=(pZC (2) 2)
private abbrev nPDc:=(pZA nPL nPBV)
private abbrev nPQ:=(pZV 11)
private abbrev nPDd:=(pZA nPV nPQ)
private abbrev nPBn:=(pZC (-2) 12)
private abbrev nPm:=(pZD 19)
private abbrev nPDe:=(pZA nPM nPd)
private abbrev nPB:=(pZN nPL)
private abbrev nPCm:=(pZA (pZA nPB (pZC (-30) 0)) (pZC (-144) 1))
private abbrev nPAJ:=(pZD 1)
private abbrev nPDf:=(pZA nPB nPAJ)
private abbrev nPAd:=(pZL (pZO (pZQ nPDf) (pZQ nPr)))
private abbrev nPn:=(pZD 5)
private abbrev nPDg:=(pZA nPB nPn)
private abbrev nPp:=(pZV 5)
private abbrev nPAe:=(pZL (pZO (pZQ nPDg) (pZQ nPp)))
private abbrev nPAD:=(pZV 0)
private abbrev nPq:=(pZL (pZO (pZQ (pZA nPB (pZD 0))) (pZQ nPAD)))
private abbrev nPs:=(pZD 3)
private abbrev nPBW:=(pZA nPB nPs)
private abbrev nPl:=(pZV 3)
private abbrev nPCF:=(pZQ nPl)
private abbrev nPAo:=(pZL (pZO (pZQ nPBW) nPCF))
private abbrev nPW:=(pZD 4)
private abbrev nPCn:=(pZA nPB nPW)
private abbrev nPb:=(pZV 4)
private abbrev nPCG:=(pZQ nPb)
private abbrev nPAT:=(pZL (pZO (pZQ nPCn) nPCG))
private abbrev nPCo:=(pZO (pZQ (pZA nPL nPc)) (pZQ (pZA nPT nPi)))
private abbrev nPU:=(pZD 6)
private abbrev nPZ:=(pZV 6)
private abbrev nPDh:=(pZA nPB nPZ)
private abbrev nPBD:=(pZL (pZO (pZQ nPU) (pZQ nPDh)))
private abbrev nPw:=(pZK 4)
private abbrev nPu:=(pZN nPw)
private abbrev nPj:=(pZK 3)
private abbrev nPDi:=(pZA nPB nPl)
private abbrev nPAf:=(pZL (pZO (pZQ nPs) (pZQ nPDi)))
private abbrev nPX:=(pZD 9)
private abbrev nPCp:=(pZA nPL nPX)
private abbrev nPEw:=(pZL (pZQ (pZA nPCp nPE)))
private abbrev nPCq:=(pZA nPL nPU)
private abbrev nPEx:=(pZL (pZQ (pZA nPR nPM)))
private abbrev nPA2:=(pZC (2) 10)
private abbrev nPBE:=(pZC (-4) 13)
private abbrev nPAO:=(pZL (pZQ nPP))
private abbrev nPEy:=(pZL (pZQ (pZA nPAn nPs)))
private abbrev nPDj:=(pZL (pZQ (pZA nPk nPQ)))
private abbrev nPA3:=(pZL (pZQ nPp))
private abbrev nPS:=(pZD 12)
private abbrev nPBo:=(pZC (-4) 8)
private abbrev nPCr:=(pZQ (pZA nPL nPk))
private abbrev nPDk:=(pZA nPAm nPk)
private abbrev nPDl:=(pZA nPBB nPf)
private abbrev nPA4:=(pZC (2) 11)
private abbrev nPBF:=(pZC (-4) 15)
private abbrev nPBX:=(pZL (pZQ nPO))
private abbrev nPDm:=(pZA nPQ nPE)
private abbrev nPEz:=(pZL (pZQ (pZA nPAn nPW)))
private abbrev nPA5:=(pZQ nPN)
private abbrev nPAP:=(pZL (pZQ nPC))
private abbrev nPBp:=(pZQ nPF)
private abbrev nPAp:=(pZC (-2) 8)
private abbrev nPBG:=(pZC (2) 12)
private abbrev nPBY:=(pZQ nPI)
private abbrev nPDn:=(pZA nPT nPA)
private abbrev nPE0:=(pZL (pZO nPBY (pZQ nPDn)))
private abbrev nPAq:=(pZL (pZQ nPZ))
private abbrev nPH:=(pZV 17)
private abbrev nPAQ:=(pZC (-2) 9)
private abbrev nPA6:=(pZL (pZO (pZQ nPd) (pZQ (pZA nPB nPQ))))
private abbrev nPBH:=(pZL (pZO (pZQ nPk) (pZQ (pZA nPB nPf))))
private abbrev nPBq:=(pZQ nPV)
private abbrev nPAU:=(pZL (pZO nPBq (pZQ (pZA nPB nPM))))
private abbrev nPAg:=(pZL (pZQ nPo))
private abbrev nPCH:=(pZA nPL nPI)
private abbrev nPDo:=(pZA nPL nPS)
private abbrev nPCI:=(pZQ nPDo)
private abbrev nP0:=(pZC (-2) 4)
private abbrev nP6:=(pZC (2) 4)
private abbrev nPAK:=(pZC (2) 16)
private abbrev nPBr:=(pZC (-4) 19)
private abbrev nP7:=(pZV 22)
private abbrev nPBs:=(pZL (pZQ nP7))
private abbrev nP3:=(pZD 22)
private abbrev nPAh:=(pZC (2) 8)
private abbrev nPDp:=(pZL (pZQ (pZA nPAn nPX)))
private abbrev nPDq:=(pZL (pZQ nP3))
private abbrev nPBN:=(pZC (-2) 13)
private abbrev nPAr:=(pZC (2) 13)
private abbrev nPAs:=(pZC (2) 17)
private abbrev nPBZ:=(pZC (4) 13)
private abbrev nPBt:=(pZC (-4) 6)
private abbrev nPBu:=(pZC (4) 6)
private abbrev nPAA:=(pZL (pZQ nPQ))
private abbrev nPAi:=(pZC (4) 14)
private abbrev nPE1:=(pZQ (pZA nPA (pZC (-12) 14)))
private abbrev nPg:=(pZV 21)
private abbrev nPDr:=(pZA nPL nPBB)
private abbrev nPBa:=(pZC (-4) 14)
private abbrev nPBv:=(pZA nPS nPA)
private abbrev nPAt:=(pZC (-2) 14)
private abbrev nPh:=(pZD 21)
private abbrev nPBw:=(pZA nPK nPE)
private abbrev nPCs:=(pZQ (pZA nPB nPr))
private abbrev nPDs:=(pZO (pZQ nPAJ) nPCs)
private abbrev nPBx:=(pZL (pZO nPBY (pZQ (pZA nPB nPD))))
private abbrev nPBb:=(pZQ nPm)
private abbrev nPDt:=(pZQ (pZA nPB nPo))
private abbrev nPCt:=(pZO nPBb nPDt)
private abbrev nPBy:=(pZN (pZK 17))
private abbrev nPAR:=(pZD 2)
private abbrev nPCJ:=(pZA nPL nPAR)
private abbrev nPAE:=(pZV 2)
private abbrev nPAu:=(pZL (pZO (pZQ nPCJ) (pZQ (pZA nPT nPAE))))
private abbrev nPt:=(pZN nPj)
private abbrev nPE2:=(pZO (pZQ (pZA nPe nPn)) (pZQ (pZA nPt nPp)))
private abbrev nPBz:=(pZQ nPS)
private abbrev nPDu:=(pZQ (pZA nPB nPK))
private abbrev nPAv:=(pZL (pZO nPBz nPDu))
private abbrev nPCu:=(pZN (pZK 86))
private abbrev nPDv:=(pZQ (pZA nPB nPR))
private abbrev nPBI:=(pZL (pZO (pZQ nPX) nPDv))
private abbrev nPDw:=(pZO (pZQ (pZA nPj nPAR)) (pZQ (pZA nPu nPAE)))
private abbrev nPCv:=(pZA nPL nPn)
private abbrev nPCw:=(pZO (pZQ nPCv) (pZQ (pZA nPT nPp)))
private abbrev nPAL:=(pZK 8)
private abbrev nPv:=(pZN nPAL)
private abbrev nPx:=(pZK 7)
private abbrev nPAF:=(pZK 5)
private abbrev nPAG:=(pZK 6)
private abbrev nPAV:=(pZN nPAG)
private abbrev nP1:=(pZN nPAF)
private abbrev nPAM:=(pZN nPx)
private abbrev nPB0:=(pZN (pZK 11))
private abbrev nPAW:=(pZK 9)
private abbrev nP2:=(pZN nPAW)
private abbrev nPBO:=(pZC (-2) 17)
private abbrev nPCK:=(pZC (2) 19)
private abbrev nPCx:=(pZC (-2) 19)
private abbrev nPBP:=(pZC (2) 7)
private abbrev nPAX:=(pZC (-2) 7)
private abbrev nPE3:=(pZO (pZQ (pZA nPAG nPn)) (pZQ (pZA nPAM nPp)))
private abbrev nPAj:=(pZN (pZK 10))
private abbrev nPCL:=(pZA nPL nPd)
private abbrev nPBQ:=(pZC (2) 15)
private abbrev nPE4:=(pZA (pZA nPV (pZC (3) 14)) nPBQ)
private abbrev nPB1:=(pZL (pZQ nPg))
private abbrev nPCM:=(pZC (8) 2)
private abbrev nPE5:=(pZL (pZQ (pZA nPCM nPS)))
private abbrev nPBc:=(pZC (2) 18)
private abbrev nPB2:=(pZC (-2) 18)
private abbrev nPDx:=(pZA nPL nPBP)
private abbrev nPBR:=(pZL (pZQ (pZA nPCJ nPBB)))
private abbrev nPBd:=(pZC (2) 20)
private abbrev nPCy:=(pZC (-2) 20)
private abbrev nPCz:=(pZA nPd nPK)
private abbrev nPAN:=(pZL (pZQ nPK))
private abbrev nPC0:=(pZA nPT nPP)
private abbrev nPA7:=(pZC (-4) 5)
private abbrev nPC1:=(pZA nPj (pZC (4) 5))
private abbrev nPDy:=(pZA (pZA nPB (pZC (-10) 0)) (pZC (-180) 1))
private abbrev nPDz:=(pZO (pZQ (pZA nPB nPk)) (pZQ nPf))
private abbrev nPD0:=(pZO (pZQ (pZA nPL nPh)) (pZQ (pZA nPT nPg)))
private abbrev nPC2:=(pZA nPB nPU)
private abbrev nPB3:=(pZL (pZO (pZQ nPC2) (pZQ nPZ)))
private abbrev nPD1:=(pZQ (pZA nPB nPY))
private abbrev nPBS:=(pZL (pZO (pZQ nPa) nPD1))
private abbrev nPD2:=(pZA nPB nPi)
private abbrev nPD3:=(pZO (pZQ nPc) (pZQ nPD2))
private abbrev nPCN:=(pZC (4) 8)
private abbrev nPE6:=(pZL (pZO (pZQ nPCH) (pZQ (pZA nPT nPD))))
private abbrev nPAw:=(pZQ nPJ)
private abbrev nPCO:=(pZQ (pZA nPB nPP))
private abbrev nPB4:=(pZL (pZO nPAw nPCO))
private abbrev nPCP:=(pZQ (pZA nPB nPC))
private abbrev nPCQ:=(pZL (pZO nPBp nPCP))
private abbrev nPC3:=(pZO (pZQ (pZA nPT nPn)) (pZQ (pZA nPL nPp)))
private abbrev nPB5:=(pZQ (pZA nPL nPa))
private abbrev nPC4:=(pZO nPB5 (pZQ (pZA nPT nPY)))
private abbrev nPE7:=(pZL (pZQ (pZA nPX nPA)))
private abbrev nPE8:=(pZL (pZQ (pZA nPCi nPN)))
private abbrev nPE9:=(pZL (pZQ (pZA (pZA nP0 nPV) nPD)))
private abbrev nPFA:=(pZL (pZQ (pZA (pZA nP6 nPM) nPI)))
private abbrev nPFB:=(pZA (pZA nPX (pZC (3) 13)) nPAb)
private abbrev nPFC:=(pZB 10 (pZL (pZQ (pZA (pZA nPFB (pZC (-4) 18)) nPm))) nPAH)
private abbrev nPC5:=(pZL (pZQ (pZA (pZC (-8) 2) nPQ)))
private abbrev nPC6:=(pZL (pZQ (pZA nPCM nPd)))
private abbrev nPFD:=(pZL (pZQ (pZA (pZA (pZA nPDY nPAs) nPm) nPc)))
private abbrev nPFE:=(pZL (pZQ (pZA (pZA (pZA nPDZ nPBO) nPo) nPi)))
private abbrev nPFF:=(pZL (pZQ (pZA (pZA nPr nPAX) nPH)))
private abbrev nPFG:=(pZL (pZQ (pZA nPDx nPG)))
private abbrev nPC7:=(pZL (pZQ (pZA nPAn nPa)))
private abbrev nPFH:=(pZL (pZQ (pZA nPBt nPH)))
private abbrev nPFI:=(pZL (pZQ (pZA (pZA nPj nPBu) nPG)))
private abbrev nPC8:=(pZL (pZQ (pZA nPv nPQ)))
private abbrev nPB6:=(pZL (pZQ (pZA nPB nPAE)))
private abbrev nPFJ:=(pZL (pZQ (pZA nPM nPN)))
private abbrev nPAY:=(pZC (-2) 11)
private abbrev nPFK:=(pZL (pZQ (pZA (pZA nPA7 nPM) nPG)))
private abbrev nPFL:=(pZA (pZA nPC1 nPV) nPH)
private abbrev nPFM:=(pZL (pZQ (pZA nPe nPP)))
private abbrev nPFN:=(pZA (pZA (pZA nPA7 nPM) nPP) nPG)
private abbrev nPFO:=(pZL (pZQ (pZA nPe nPK)))
private abbrev nPFP:=(pZO (pZQ (pZA nPx nPd)) (pZO (pZQ (pZA nP2 nPQ)) (pZO nPA1 (pZO (pZQ (pZA nPBu nPG)) (pZO (pZQ (pZA (pZA nPT nPBt) nPH)) (pZQ nPK))))))
private abbrev nPFQ:=(pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDy (pZC (-736) 3)) (pZC (243) 9)) (pZC (-23) 10)) (pZC (168) 11)) (pZC (-162) 12)) (pZC (-852) 13)) (pZC (-287) 14)) (pZC (-217) 15)) (pZC (-35) 16)) (pZC (597) 18)) (pZC (143) 19)) (pZC (-54) 20)))
private abbrev nPD4:=(pZO (pZQ (pZA nPw nPW)) (pZQ (pZA nP1 nPb)))
private abbrev nPFR:=(pZO (pZQ (pZA nPw nPF)) (pZQ (pZA nP1 nPC)))
private abbrev nPC9:=(pZQ (pZA nPB nPJ))
private abbrev nPD5:=(pZA nPT nPZ)
private abbrev nPBe:=(pZL (pZO (pZQ nPE) (pZQ (pZA nPB nPA))))
private abbrev nPFS:=(pZO (pZQ (pZA nPt nPn)) (pZQ (pZA nPe nPp)))
private abbrev nPFT:=(pZO (pZQ (pZA nPx nPF)) (pZQ (pZA nPv nPC)))
private abbrev nPAZ:=(pZC (-2) 6)
private abbrev nPBf:=(pZC (2) 6)
private abbrev nPCR:=(pZL (pZO (pZQ nPCq) (pZQ nPD5)))
private abbrev nPD6:=(pZO nPA5 (pZQ (pZA nPB nPO)))
private abbrev nPD7:=(pZO (pZQ (pZA nPAL nPI)) (pZQ (pZA nP2 nPD)))
private abbrev nPAk:=(pZL (pZQ nPH))
private abbrev nPFU:=(pZL (pZQ (pZA nPCL nPG)))
private abbrev nPFV:=(pZA (pZA nPk (pZC (3) 11)) nPBG)
private abbrev nPFW:=(pZB 9 (pZL (pZQ (pZA (pZA nPFV nPBk) nPN))) nPAq)
private abbrev nPFX:=(pZL (pZQ (pZA (pZC (-8) 2) nPR)))
private abbrev nPD8:=(pZL (pZQ (pZA nPCM nPX)))
private abbrev nPA8:=(pZC (-2) 16)
private abbrev nPCS:=(pZL (pZQ (pZA nPAn nPU)))
private abbrev nPFY:=(pZL (pZQ (pZA nPCJ nP6)))
private abbrev nPD9:=(pZL (pZQ (pZA nPv nPR)))
private abbrev nPCT:=(pZC (-4) 3)
private abbrev nPEA:=(pZA nPj (pZC (4) 3))
private abbrev nPEB:=(pZA nPe nPM)
private abbrev nPFZ:=(pZO (pZQ (pZA nPAL nPX)) (pZQ (pZA nP2 nPR)))
private abbrev nPBg:=(pZC (-2) 10)
private abbrev nPFa:=(pZA (pZA nPe nPBg) (pZC (4) 11))
private abbrev nPB7:=(pZC (4) 15)
private abbrev nPFb:=(pZO (pZQ (pZA nPe nPG)) (pZQ (pZA nPt nPH)))
private abbrev nPFc:=(pZO (pZQ (pZA nPAL nPd)) (pZQ (pZA nP2 nPQ)))
private abbrev nPB8:=(pZN (pZK 12))
private abbrev nPCU:=(pZN (pZK 13))
private abbrev nPFd:=(pZO (pZQ (pZA (pZK 15) nPF)) (pZQ (pZA nPBm nPC)))
private abbrev nPEC:=(pZA nPv nPf)
private abbrev nPED:=(pZA nPL nPs)
private abbrev nPFe:=(pZO (pZQ nPED) (pZQ (pZA nPT nPl)))
private abbrev nPDA:=(pZN (pZK 14))
private abbrev nPCV:=(pZL (pZO (pZQ (pZA nPe nPW)) (pZQ (pZA nPt nPb))))
private abbrev nPDB:=(pZA nPB nPAD)
private abbrev nPCW:=(pZL (pZO (pZQ (pZD 0)) (pZQ nPDB)))
private abbrev nPFf:=(pZO (pZQ (pZA nPAG nPF)) (pZQ (pZA nPAM nPC)))
private abbrev nPFg:=(pZO nPCr (pZQ (pZA nPT nPf)))
private abbrev nPEE:=(pZL (pZQ (pZA nPa nPK)))
private abbrev nPFh:=(pZB 1 nPAN (pZB 2 nPAH nPEE))
private abbrev nPEF:=(pZL (pZQ (pZA nPDo nPJ)))
private abbrev nPB9:=(pZL (pZQ nPCp))
private abbrev nPFi:=(pZA (pZA nPa (pZC (3) 12)) nPAr)
private abbrev nPBh:=(pZC (-4) 16)
private abbrev nPEG:=(pZL (pZQ (pZA (pZA nPFi nPBh) nPG)))
private abbrev nPCX:=(pZC (-2) 15)
private abbrev nPCA:=(pZL (pZQ (pZA nPL nPAD)))
private abbrev nPEH:=(pZA nPAD nPBC)
private abbrev nPEI:=(pZA nPj (pZC (4) 4))
private abbrev nPDC:=(pZA nPk nPBg)
private abbrev nPEJ:=(pZA nPT nPC)
private abbrev nPEK:=(pZA nPL nPQ)
private abbrev nPBJ:=(pZL (pZO (pZQ (pZA nPB nPAR)) (pZQ nPAE)))
private abbrev nPFm:=(pZO (pZQ (pZA nPj nPF)) (pZQ (pZA nPu nPC)))
private abbrev nPDD:=(pZO (pZQ (pZA nPj nPE)) (pZQ (pZA nPu nPA)))
private abbrev nPFn:=(pZO (pZQ (pZA nPT nPd)) (pZQ nPEK))
private abbrev nPBi:=(pZL (pZO (pZQ nPAR) (pZQ (pZA nPB nPAE))))
private abbrev nPFo:=(pZL (pZO (pZQ (pZA nPB nPG)) (pZQ nPH)))
private abbrev nPEL:=(pZO (pZQ (pZA nPe nPE)) (pZQ (pZA nPt nPA)))
private abbrev nPFp:=(pZL (pZQ (pZA nPU nPM)))
private abbrev nPFq:=(pZL (pZQ (pZA nPM nPQ)))
private abbrev nPFr:=(pZA (pZA nPU (pZC (3) 10)) nPA4)
private abbrev nPCY:=(pZC (8) 1)
private abbrev nPEM:=(pZL (pZQ (pZA nPCY nPa)))
private abbrev nPEN:=(pZA nPQ nPS)
private abbrev nP8:=(pZL (pZQ (pZA (pZA nPL nPAJ) nPBV)))
private abbrev nPEO:=(pZL (pZQ (pZA nPv nPY)))
private abbrev nPEP:=(pZA (pZA nPB (pZC (-16) 0)) (pZC (-32) 2))
private abbrev nPFs:=(pZO (pZQ (pZA nPw nPd)) (pZQ (pZA nP1 nPQ)))
private abbrev nPAa:=(pZC (2) 9)
private abbrev nPFt:=(pZA (pZA nPW (pZC (3) 8)) nPAa)
private abbrev nPFu:=(pZL (pZQ (pZA nPCY nPU)))
private abbrev nPFv:=(pZL (pZQ (pZA nPv nPZ)))
private abbrev nPDE:=(pZC (-14) 11)
private abbrev nPBT:=(pZL (pZO (pZQ (pZA nPL nPAJ)) (pZQ (pZA nPT nPr))))
private abbrev nPEQ:=(pZA nPAm nPX)
private abbrev nPER:=(pZA nPBB nPR)
private abbrev nPES:=(pZL (pZQ (pZA nPCY nPV)))
private abbrev nPET:=(pZA nPAZ nPD)
private abbrev nPDF:=(pZA nPL nPBf)
private abbrev nPFw:=(pZL (pZQ (pZA nPDF nPI)))
private abbrev nPFx:=(pZL (pZQ (pZA nPA7 nPD)))
private abbrev nPFy:=(pZL (pZQ (pZA nPC1 nPI)))
private abbrev nPDG:=(pZL (pZQ (pZA nPv nPM)))
private abbrev nPFz:=(pZL (pZQ (pZA (pZA (pZA nPK nPAb) nPBh) nPG)))
private abbrev nPEU:=(pZA (pZA nPe nPAQ) (pZC (4) 10))
private abbrev nPDH:=(pZA nPx nPV)
private abbrev nPCZ:=(pZQ (pZA nP2 nPM))
private abbrev nPEV:=(pZQ (pZA nPB nPp))
private abbrev nPDI:=(pZO (pZQ nPn) nPEV)
private abbrev nPEW:=(pZO (pZQ (pZA nPe nPs)) (pZQ (pZA nPt nPl)))
private abbrev nPF0:=(pZO (pZQ (pZA nPAF nPs)) (pZQ (pZA nPAV nPl)))
private abbrev nPF1:=(pZO (pZQ (pZA nPe nPAJ)) (pZQ (pZA nPt nPr)))
private abbrev nPBj:=(pZC (-2) 1)
private abbrev nPCa:=(pZC (-2) 0)
private abbrev nPCb:=(pZA nPB nPCa)
private abbrev nPEX:=(pZQ (pZA nPx nPE))
private abbrev nPEY:=(pZO nPEX (pZQ (pZA nPv nPA)))
private abbrev nPF2:=(pZL (pZQ (pZA nPa nPQ)))
private abbrev nPEZ:=(pZL (pZQ (pZA nPCL nPI)))
private abbrev nPEa:=(pZA nPQ nPK)
private abbrev nPF3:=(pZA (pZA (pZA (pZA nPa (pZC (3) 11)) nPBG) nPBF) nPJ)
private abbrev nPF4:=(pZL (pZQ (pZA nPCk nPF)))
private abbrev nPF5:=(pZA (pZA nPQ nPA) nPJ)
private abbrev nPDJ:=(pZA (pZA nPB (pZC (-8) 0)) (pZC (-48) 2))
private abbrev nPCc:=(pZC (4) 16)
private abbrev nPCd:=(pZC (-4) 12)
private abbrev nPF6:=(pZL (pZQ (pZA nPCY nPk)))
private abbrev nPEb:=(pZA nPL nP6)
private abbrev nPEc:=(pZL (pZQ (pZA nPk nPM)))
private abbrev nPBU:=(pZC (-4) 10)
private abbrev nPDK:=(pZA nPB nPd)
private abbrev nPF7:=(pZL (pZO (pZQ nPDK) (pZQ nPQ)))
private abbrev nPDL:=(pZO (pZQ (pZA nPj nPX)) (pZQ (pZA nPu nPR)))
private abbrev nPEd:=(pZA nPB nPF)
private abbrev nPF8:=(pZL (pZQ (pZA nPU nPR)))
private abbrev nPF9:=(pZA (pZA (pZA (pZA nPU (pZC (3) 9)) nPA2) nPBE) nPF)
private abbrev nPGA:=(pZL (pZQ (pZA nPEb nPS)))
private abbrev nPGB:=(pZL (pZQ (pZA nPAn nPn)))
private abbrev nPDM:=(pZA nPCb (pZC (-4) 1))
private abbrev nPGC:=(pZA (pZA nPk (pZC (3) 10)) nPA4)
private abbrev nPCe:=(pZL (pZO (pZQ (pZA nPj nPW)) (pZQ (pZA nPu nPb))))
private abbrev nPGD:=(pZA (pZA nP0 nPX) nPA)
private abbrev nPGE:=(pZA (pZA nP6 nPR) nPE)
private abbrev nPGF:=(pZL (pZQ (pZA nPCM nPV)))
private abbrev nPGG:=(pZA (pZA (pZA nPBv nPAi) nPJ) nPG)
private abbrev nPGH:=(pZA (pZA (pZA nPBw nPBa) nPP) nPH)
private abbrev nPDN:=(pZA nPr nPAZ)
private abbrev nPGI:=(pZL (pZO nPBq (pZQ (pZA nPR nPd))))
private abbrev nPGJ:=(pZO (pZQ (pZA (pZK 10) nPJ)) (pZQ (pZA nPB0 nPP)))
private abbrev nPGK:=(pZO (pZQ (pZA nPAG nPS)) (pZQ (pZA nPAM nPK)))
private abbrev nPCf:=(pZC (-6) 15)
private abbrev nPEe:=(pZO (pZQ (pZA nPw nPS)) (pZQ (pZA nP1 nPK)))
private abbrev nPEf:=(pZA (pZA nPCb (pZC (-16) 1)) (pZC (-32) 3))
private abbrev nPEg:=(pZA nPB nPb)
private abbrev nPCB:=(pZL (pZO (pZQ nPW) (pZQ nPEg)))
private abbrev nPGL:=(pZL (pZO nPA1 (pZQ (pZA nPB nPH))))
private abbrev nPEh:=(pZA nPL nPW)
private abbrev nPEi:=(pZO (pZQ nPEh) (pZQ (pZA nPT nPb)))
private abbrev nPGM:=(pZO (pZQ (pZA nPL nPF)) (pZQ nPEJ))
private abbrev nPEj:=(pZO (pZQ (pZA nPj nPU)) (pZQ (pZA nPu nPZ)))
private abbrev nPDO:=(pZA nPL nPN)
private abbrev nPGN:=(pZO (pZQ nPDO) (pZQ (pZA nPT nPO)))
private abbrev nPGO:=(pZO (pZQ (pZA nPx nPG)) (pZQ (pZA nPv nPH)))
private abbrev nPz:=(pZD 24)
private abbrev nPAx:=(pZV 25)
private abbrev nPA9:=(pZD 25)
private abbrev nPy:=(pZV 24)
private abbrev nPEk:=(pZA nPl nPAY)
private abbrev nPEl:=(pZA nPL nPA4)
private abbrev nPGP:=(pZL (pZQ (pZA nPCa nPA)))
private abbrev nPGQ:=(pZL (pZQ (pZA nPAn nPE)))
private abbrev nPDP:=(pZA nPj (pZC (4) 10))
private abbrev nPCC:=(pZA nPL (pZC (2) 1))
private abbrev nPDQ:=(pZL (pZQ (pZA nPr nPAc)))
private abbrev nPDR:=(pZA nPCb nPCT)
private abbrev nPGR:=(pZL (pZO (pZQ (pZA nPB nPa)) (pZQ nPY)))
private abbrev nPGS:=(pZO (pZQ nPEN) (pZQ (pZA nPDK nPK)))
private abbrev nPCg:=(pZL (pZQ (pZA nPL nPl)))
private abbrev nPEm:=(pZA nPAc nPU)
private abbrev nPEn:=(pZA nPL nPm)
private abbrev nPGT:=(pZL (pZO (pZQ (pZA nPB nPX)) (pZQ nPR)))
private abbrev nPDS:=(pZO (pZQ (pZA nPe nPS)) (pZQ (pZA nPt nPK)))
private abbrev nPGU:=(pZO (pZQ (pZA nPe nPJ)) (pZQ (pZA nPt nPP)))
private abbrev nPEo:=(pZA nPL nPJ)
private abbrev nPCh:=(pZL (pZQ (pZV 23)))
private abbrev nPEp:=(pZL (pZQ (pZA nPCv nPAh)))
private abbrev nPGV:=(pZO (pZQ (pZA nPw nPX)) (pZQ (pZA nP1 nPR)))
private abbrev nPGW:=(pZO (pZQ nPh) (pZQ (pZA nPB nPg)))
private abbrev nPGX:=(pZO (pZQ (pZA nPw nPAJ)) (pZQ (pZA nP1 nPr)))
private abbrev nPAS:=(pZV 28)
private abbrev nP4:=(pZD 28)
private abbrev nPDT:=(pZL (pZQ nPAx))
private abbrev nPBK:=(pZD 29)
private abbrev nPAy:=(pZV 27)
private abbrev nPAl:=(pZD 27)
private abbrev nPBA:=(pZD 26)
private abbrev nPAz:=(pZV 26)
private abbrev nPGY:=(pZA (pZA nPB (pZC (-5470) 0)) (pZC (-24308) 3))
private abbrev nPEq:=(pZA nPB nPAl)
private abbrev nPEr:=(pZA nPB nPAy)
private abbrev nPGZ:=(pZO (pZQ nPAl) (pZQ nPEr))
private abbrev nPGa:=(pZL (pZQ (pZA nPE nPo)))
private abbrev nPGb:=(pZL (pZQ (pZA nPEn nPAl)))
private abbrev nPGc:=(pZA (pZA nPAQ nPJ) nPy)
private abbrev nPGd:=(pZA (pZA nPAa nPP) nPz)
private abbrev nPGe:=(pZA (pZA (pZA (pZA nPE (pZC (3) 19)) nPBd) (pZC (-4) 27)) nP4)
private abbrev nPGf:=(pZL (pZQ (pZA (pZC (8) 5) nPN)))
private abbrev nPGg:=(pZA (pZA (pZA (pZA nPc nPy) (pZC (4) 26)) nP4) nPBK)
private abbrev nPGh:=(pZA (pZA (pZA (pZA nPi nPz) (pZC (-4) 26)) nPAS) (pZV 29))
private abbrev nPGi:=(pZL (pZQ (pZA nPEk nPAz)))
private abbrev nPGj:=(pZL (pZQ (pZA nPEl nPBA)))
private abbrev nPGk:=(pZL (pZQ (pZA nPAn nPS)))
private abbrev nPGl:=(pZL (pZQ (pZA nPv nPO)))
private abbrev nPGm:=(pZL (pZQ (pZA nPP nPAl)))
private abbrev nPDU:=(pZQ (pZA nPx nPN))
private abbrev nPDV:=(pZQ (pZA nP2 nPO))
private abbrev nPGn:=(pZO nPDU (pZO nPDV (pZO (pZQ (pZA nPx nPz)) (pZQ (pZA (pZA (pZA nPw nPo) nPy) nP4)))))
private abbrev nPGo:=(pZL (pZQ (pZA nPZ nPo)))
private abbrev nPGp:=(pZL (pZQ (pZA (pZA (pZA nPZ nPK) nPBO) nPA9)))
private abbrev nPGq:=(pZL (pZQ (pZA (pZA (pZA nPU nPS) nPAs) nPAx)))
private abbrev nPGr:=(pZA (pZA nP0 nPJ) nPH)
private abbrev nPGs:=(pZA (pZA nP6 nPP) nPG)
private abbrev nPGt:=(pZL (pZQ (pZA nPL nPA9)))
private abbrev nPGu:=(pZO (pZQ (pZA nPH nPz)) (pZO nPA5 (pZO nPCO (pZO nPC9 (pZO (pZQ (pZA nPB2 nPy)) (pZQ nPA9))))))
private abbrev nPGv:=(pZA (pZA nPBj nPG) nPy)
private abbrev nPGw:=(pZA (pZA nPCC nPH) nPz)
private abbrev nPGx:=(pZA (pZA nPCq nPBP) nPAS)
private abbrev nPGy:=(pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPEm nPK) nPC) nPG) nPO) nP4)) (pZQ (pZA (pZA (pZA nPK nPC) nPP) (pZC (-2) 24))))
private abbrev nPGz:=(pZA (pZA nPAX nPC) nP4)
private abbrev nPG0:=(pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPGY (pZC (-113888) 8)) (pZC (4356) 13)) (pZC (-1636) 14)) (pZC (-8791) 15)) (pZC (4265) 16)) (pZC (6077) 18)) (pZC (-67175) 19)) (pZC (-31262) 20)) (pZC (-3687) 21)) (pZC (-1201) 22)) (pZC (-6722) 23)) (pZC (-16234) 24)) (pZC (62481) 27)) (pZC (23567) 28)) (pZC (-2) 29)))
private abbrev nPG1:=(pZO (pZQ (pZA nPe nPBA)) (pZQ (pZA nPt nPAz)))
private abbrev nPG2:=(pZO (pZQ (pZA nPx nP4)) (pZQ (pZA nPv nPAS)))
private abbrev nPG3:=(pZO (pZQ (pZA nPj nPAJ)) (pZQ (pZA nPu nPr)))
private abbrev nPEs:=(pZA nPAG nPz)
private abbrev nPG4:=(pZO (pZQ (pZA nPe nPF)) (pZQ (pZA nPt nPC)))
private abbrev nPG5:=(pZO (pZQ (pZA nPL (pZD 0))) (pZQ (pZA nPT nPAD)))
private abbrev nPDW:=(pZA (pZA nPB (pZC (-8) 0)) (pZC (-96) 2))
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x1
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x1
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 28000000
set_option maxRecDepth 18000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugQ
variable {i b v k r e w g a z u n D c h y ht tw M cr height mark pure out ch fer sy:ℤ}
private def tblzhA:=(pZB 20 (pZB 10 (pZB 5 (pZB 2 (pZB 1 nPAB nPAH) (pZB 3 nPEt (pZB 4 nPAC nPCD))) (pZB 7 (pZB 6 (pZL (pZQ (pZA (pZA nPAm nPV) nPD))) (pZL (pZQ (pZA (pZA nPBB nPM) nPI)))) (pZB 8 nP5 (pZB 9 nPDX (pZL (pZQ (pZA (pZA (pZA (pZA nPa (pZC (3) 13)) nPAb) nPBk) nPN))))))) (pZB 15 (pZB 12 (pZB 11 nPAI nPBL) (pZB 13 (pZL (pZQ (pZA (pZC (-64) 6) nPi))) (pZB 14 (pZL (pZQ (pZA (pZC (64) 6) nPc))) (pZL (pZQ (pZA (pZA (pZA nPDY nPP) nPN) nPc)))))) (pZB 17 (pZB 16 (pZL (pZQ (pZA (pZA (pZA nPDZ nPJ) nPO) nPi))) nPA0) (pZB 18 (pZL (pZQ (pZA (pZA nPr nPBC) nPP))) (pZB 19 nPEu nPCl))))) (pZB 30 (pZB 25 (pZB 22 (pZB 21 (pZL (pZQ nPd)) nPEv) (pZB 23 (pZL nPDa) (pZB 24 (pZL (pZQ (pZA (pZA nPBM nPM) nPP))) (pZL (pZQ (pZA (pZA nPDb nPV) nPJ)))))) (pZB 27 (pZB 26 (pZL (pZQ (pZA nPBm nPK))) nP9) (pZB 28 (pZL (pZQ (pZA (pZA (pZA (pZA nPAc nPM) nPK) nPP) nPo))) (pZB 29 (pZL (pZQ (pZA (pZA nPDc nPV) nPJ))) (pZL (pZO (pZQ (pZA (pZA (pZA nPDd nPBn) nPJ) nPm)) (pZQ (pZA (pZA nPDe nPP) nPo)))))))) (pZB 35 (pZB 32 (pZB 31 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCm (pZC (-70) 8)) (pZC (-3) 9)) (pZC (104) 10)) (pZC (167) 11)) (pZC (-452) 13)) (pZC (-167) 14)) (pZC (-248) 15)) (pZC (503) 17)) (pZC (83) 18)) (pZC (-23) 19)) (pZC (-69) 20)))) nPAd) (pZB 33 nPAe (pZB 34 nPq nPAo))) (pZB 37 (pZB 36 nPAT (pZL nPCo)) (pZB 38 nPBD (pZB 39 (pZL (pZO (pZQ (pZA nPu nPm)) (pZQ (pZA nPj nPo)))) nPAf))))))
private def bKA:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun _=>((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem certzhA (c:Int.Internal.Linear.Context) (h:present c tblzhA) : False :=
 sumFalse c tblzhA
  (bKA 0xfa23a588f80058846ec810c23e1c76316c3808f87e96b42363410024a7201abc2fd03a63c00016404f581088f82ccb4a396d2fce3464801003900cddd428008120c0b714911f000290690d20081da1f303929112f0384f9823e4a13ed1142c080147393105fa0011000816100d7810a22c75321e059a2002835d127ce4d7c1af90319b23e709c49fc8397116a00590e403b79cacc2d43a40022102350198308a3e11f311581ab2a651d83f90024e7221cbe0782200102c201ae201000241346004091209bc894eadfebf4074800058808c7da1a423ce3c0588b4e3c0945f8d1432400620e443c72dff54203a40002c05a05a00461f683b0bd38f11615b3bd0531503450c9001a839310dcfe02c34030560c0e77528fe02e30030560c0e761febf4074023f20002c40461f68f908f28f1a616152517e3450c9001a83910f9c40200048268c0081224137e800440020584035dd428008120c0b774b0438810221041ae8935f05808626be000f340b03e50be49fc8397116a005a0e44407851234b94903a47d00016805094fb28f51ea3d294979f329001e451920090149076e34f0298e9002c42134cfda51f68f929525e9f308f9a19161930024a7221d3f4002200102c201aeea14004090605b948691a4020ec0133e60e447da48978389f30a4c50bed228b0200a3949074e2d)
  h (by decide +kernel)
private def tblzhB:=(pZB 8 (pZB 4 (pZB 2 (pZB 1 nP9 (pZL nPCG)) (pZB 3 nPEw (pZL (pZQ nPCq)))) (pZB 6 (pZB 5 nPEx (pZL (pZQ (pZA (pZA (pZA (pZA nPW (pZC (3) 9)) nPA2) nPBE) nPF)))) (pZB 7 (pZL nPCF) nPAO))) (pZB 12 (pZB 10 (pZB 9 nPA0 nPEy) (pZB 11 (pZL (pZQ (pZA (pZN (pZK 64)) nPf))) nPDj)) (pZB 14 (pZB 13 nPA3 (pZL (pZQ (pZA (pZA (pZA (pZA nPAc nPZ) nPY) nPK) nPD)))) (pZB 15 (pZL (pZQ (pZA (pZA nPDc nPU) nPS))) (pZB 16 (pZL (pZO (pZQ nPk) (pZQ (pZA nPf nPBo)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCm (pZC (-70) 4)) (pZC (-3) 5)) (pZC (104) 6)) (pZC (167) 7)) (pZC (-452) 9)) (pZC (-167) 10)) (pZC (-248) 11)) (pZC (503) 13)) (pZC (83) 14)) (pZC (-23) 15)) (pZC (-69) 16)))))))))
private theorem certzhB (c:Int.Internal.Linear.Context) (h:present c tblzhB) : False :=
 sumFalse c tblzhB
  (WD 15 (WS 12 2 0x81e814) (jI 1470865 0xc2c5b2d82c7bf12c9d88fe2273b0a5c0c33f2ab931d74e))
  h (by decide +kernel)
private def tblzhT:=(pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nPAC nPA3) (pZB 3 nP5 (pZL (pZQ (pZA nPCj nPI))))) (pZB 6 (pZB 5 nPAI (pZL nPCr)) (pZB 7 (pZL (pZQ (pZA nPDk nPA))) (pZL (pZQ (pZA nPDl nPE)))))) (pZB 12 (pZB 10 (pZB 9 nPAB (pZL (pZQ (pZA (pZA (pZA (pZA nPn (pZC (3) 10)) nPA4) nPBF) nPJ)))) (pZB 11 (pZL nPCG) nPBX)) (pZB 14 (pZB 13 (pZL (pZQ (pZA (pZA (pZA (pZA nPd nPA) nPC) nPJ) nPN))) (pZL (pZQ (pZA (pZA (pZA nPDm nPF) nPP) nPO)))) (pZB 15 nPEz (pZB 16 (pZL (pZQ (pZA (pZN (pZK 64)) nPY))) (pZL nPA5)))))) (pZB 25 (pZB 21 (pZB 19 (pZB 18 nPAP (pZL nPBp)) (pZB 20 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPW nPAp) nPK) nPA) nPP)) (pZQ (pZA (pZA (pZA nPAp nPM) nPBG) nPA)))) nPE0)) (pZB 23 (pZB 22 (pZL (pZQ (pZA (pZA (pZA nPr nPa) nPM) nPA))) (pZL (pZQ (pZA nPBm nPR)))) (pZB 24 nPAq (pZL (pZQ (pZA (pZA (pZA nPAc nPf) nPR) nPH)))))) (pZB 29 (pZB 27 (pZB 26 (pZL (pZQ (pZA (pZA nPDc nPk) nPS))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPk nPY) nPAQ) nPF) nPG)) (pZQ (pZA (pZA (pZA nPf nPa) nPC) nPH))))) (pZB 28 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCm (pZC (-70) 5)) (pZC (-3) 6)) (pZC (104) 7)) (pZC (167) 8)) (pZC (-452) 10)) (pZC (-167) 11)) (pZC (-248) 13)) (pZC (503) 15)) (pZC (83) 16)) (pZC (-23) 17)) (pZC (-69) 18)))) nPq)) (pZB 31 (pZB 30 nPAo nPA6) (pZB 32 nPBH (pZB 33 nPAU nPAf))))))
private theorem certzhT (c:Int.Internal.Linear.Context) (h:present c tblzhT) : False :=
 sumFalse c tblzhT
  (WD 19 (WD 28 (jI 132227 0x746a) (WD 29 (jI 132484 0xd00045) (WD 26 (jI 1311379 0x12a00818a27027001c0a459ea7001127119c44e27041000f5056b9d9865c) (WD 20 (WD 30 (WD 31 (jI 1328015 0x240ad8b96059820112a05af84526503a924e533a5cb2059) (WD 32 (jI 263051 0x2008202f804310f01) (jI 1340303 0x56d4e3164010442102d7c3f930d00099b27cd27110cdcb9))) (jI 1201039 0x3e60531d000588428f8fb49a74a5097ca01a6c8b1338)) (WD 33 (jI 132228 0xe3025) (jI 1340303 0x138e59004110840b5f50d00099b27cd27110c5fc972e2aa8)))))) (WD 26 (jI 1335954 0x108b24e327184079e35f538b16eb0004cd9603e60133d23f95cb8b8c) (WD 20 (WD 28 (jI 132227 0x746a) (WD 31 (jI 1196942 0x5f28b304044a81d7c7f2487802cd97cc4e3b970ad8) (WD 29 (jI 132484 0xd00045) (WD 30 (WD 32 (jI 263051 0x2008202f804310f01) (jI 1340303 0x56d4e3164010442102d7c3f930d00099b27cd27110cdcb9)) (jI 1201039 0x3e60531d000588428f8fb49a74a5097ca01a6c8b1338))))) (WD 33 (jI 132228 0xe3025) (jI 1340304 0x9c7410442102d7d433580004cd85807cd27110c5fc972e2aa8)))))
  h (by decide +kernel)
private def tblzhL:=(pZB 88 (pZB 44 (pZB 22 (pZB 11 (pZB 5 (pZB 2 (pZB 1 nP5 nPAC) (pZB 3 (pZL (pZQ (pZA nPV nPD))) (pZB 4 nPAg (pZL (pZQ (pZA nPCH nPm)))))) (pZB 8 (pZB 6 (pZL nPCI) (pZB 7 (pZL (pZQ (pZA (pZA nP0 nPS) nPH))) (pZL (pZQ (pZA (pZA nP6 nPK) nPG))))) (pZB 9 (pZL (pZQ (pZA (pZA (pZA (pZA nPV (pZC (3) 15)) nPAK) nPBr) nPc))) (pZB 10 nP9 nPBs)))) (pZB 16 (pZB 13 (pZB 12 (pZL (pZQ (pZA (pZC (-64) 2) nPA))) (pZL (pZQ (pZA (pZC (64) 2) nPE)))) (pZB 14 (pZL (pZQ (pZA (pZA (pZA (pZA nPJ nPH) nPO) nPc) nP3))) (pZB 15 (pZL (pZQ (pZA (pZA (pZA (pZA nPP nPG) nPN) nPi) nP7))) nPA0))) (pZB 19 (pZB 17 (pZL (pZQ (pZA (pZA nPr nPAp) nPO))) (pZB 18 (pZL (pZQ (pZA (pZA nPL nPAh) nPN))) nPDp)) (pZB 20 (pZL (pZQ (pZA (pZC (-4) 7) nPO))) (pZB 21 (pZL (pZQ (pZA (pZA nPj (pZC (4) 7)) nPN))) (pZL (pZQ (pZA (pZN (pZK 64)) nPA)))))))) (pZB 33 (pZB 27 (pZB 24 (pZB 23 nPDq (pZL (pZQ (pZA nPK nPm)))) (pZB 25 (pZL (pZQ (pZA (pZA (pZA nPX nPBN) nPH) nPi))) (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPR nPAr) nPG) nPc))) (pZL (pZQ (pZA (pZA (pZA nPD nPAs) nPBr) nPc)))))) (pZB 30 (pZB 28 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPe nPBn) nPBZ) (pZC (5) 15)) (pZC (4) 17)) (pZC (-5) 20)))) (pZB 29 (pZL (pZQ (pZA (pZA nPBt nPK) nPO))) (pZL (pZQ (pZA (pZA (pZA nPL nPBu) nPS) nPN))))) (pZB 31 (pZL (pZQ (pZA (pZC (-16) 5) nPC))) (pZB 32 (pZL (pZQ (pZA (pZC (16) 5) nPF))) (pZL (pZQ (pZA nPBm nPC))))))) (pZB 38 (pZB 35 (pZB 34 nPAA (pZL (pZQ (pZA nPDm nPAi)))) (pZB 36 (pZL (pZO (pZQ (pZA nPE nPAi)) (pZO nPE1 (pZQ nPDm)))) (pZB 37 (pZL (pZQ (pZA (pZA (pZA (pZA nPAm nPK) nPC) nPO) nPg))) (pZL (pZQ (pZA (pZA nPAm nPK) nPO)))))) (pZB 41 (pZB 39 (pZL (pZQ (pZA (pZA nPDr nPS) nPN))) (pZB 40 (pZL (pZO (pZQ nPE) (pZQ (pZA nPA nPBa)))) (pZL (pZO (pZQ (pZA nPE nPAi)) (pZQ (pZA nPA (pZC (-8) 14))))))) (pZB 42 (pZL (pZO (pZQ (pZA nPE (pZC (8) 14))) nPE1)) (pZB 43 (pZL (pZO (pZQ (pZA nPE (pZC (12) 14))) (pZQ (pZA nPA (pZC (-16) 14))))) (pZL (pZO (pZQ (pZA (pZA (pZA nPBv nPAt) nPN) nPh)) (pZQ (pZA (pZA nPBw nPO) nPg)))))))))) (pZB 66 (pZB 55 (pZB 49 (pZB 46 (pZB 45 (pZL (pZO (pZQ (pZA (pZA nPBv nPN) nPh)) (pZQ (pZA (pZA (pZA nPBw nPAt) nPO) nPg)))) (pZL (pZO (pZQ (pZA (pZA (pZA nPBv nPAb) nPN) nPh)) (pZQ (pZA (pZA (pZA nPBw nPBa) nPO) nPg))))) (pZB 47 (pZL (pZO (pZQ (pZA (pZA (pZA nPBv nPAi) nPN) nPh)) (pZQ (pZA (pZA (pZA nPBw (pZC (-6) 14)) nPO) nPg)))) (pZB 48 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCm (pZC (-70) 10)) (pZC (-3) 11)) (pZC (104) 12)) (pZC (167) 13)) (pZC (-452) 15)) (pZC (-167) 16)) (pZC (-248) 17)) (pZC (503) 19)) (pZC (83) 20)) (pZC (-23) 21)) (pZC (-69) 22)))) (pZL nPDs)))) (pZB 52 (pZB 50 nPq (pZB 51 (pZL (pZO (pZQ (pZA (pZK 40) nPJ)) (pZQ (pZA (pZN (pZK 41)) nPP)))) (pZL (pZO (pZQ (pZA (pZK 21) nPW)) (pZQ (pZA (pZN (pZK 22)) nPb)))))) (pZB 53 nPAU (pZB 54 (pZL (pZO (pZQ nPCp) (pZQ (pZA nPT nPR)))) (pZL (pZO (pZQ (pZA (pZK 39) nPs)) (pZQ (pZA (pZN (pZK 40)) nPl)))))))) (pZB 60 (pZB 57 (pZB 56 (pZL (pZO (pZQ (pZA (pZK 39) nPa)) (pZQ (pZA (pZN (pZK 40)) nPY)))) (pZL (pZO (pZQ (pZA (pZK 19) nPU)) (pZQ (pZA (pZN (pZK 20)) nPZ))))) (pZB 58 (pZL (pZO (pZQ (pZA (pZK 19) nPk)) (pZQ (pZA (pZN (pZK 20)) nPf)))) (pZB 59 nPAd (pZL (pZO (pZQ (pZA (pZK 46) nPG)) (pZQ (pZA (pZN (pZK 47)) nPH))))))) (pZB 63 (pZB 61 nPBx (pZB 62 (pZL (pZO (pZQ (pZA nPBm nPh)) (pZQ (pZA (pZK 15) nPg)))) (pZL (pZO (pZQ (pZA (pZK 82) nPc)) (pZQ (pZA (pZN (pZK 83)) nPi)))))) (pZB 64 (pZL nPCt) (pZB 65 (pZL (pZO (pZQ (pZA (pZK 22) nPW)) (pZQ (pZA (pZN (pZK 23)) nPb)))) (pZL (pZO (pZQ (pZA (pZK 16) nPF)) (pZQ (pZA nPBy nPC))))))))) (pZB 77 (pZB 71 (pZB 68 (pZB 67 nPAu (pZL (pZO (pZQ (pZA (pZN (pZK 33)) nPh)) (pZQ (pZA (pZK 32) nPg))))) (pZB 69 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPT (pZC (24) 2)) nPa) nPK) nPE) nPO)) (pZQ (pZA (pZA (pZA (pZA (pZA nPL (pZC (-24) 2)) nPY) nPS) nPA) nPN)))) (pZB 70 (pZL (pZO (pZQ (pZA (pZK 166) nPc)) (pZQ (pZA (pZN (pZK 167)) nPi)))) (pZL nPE2)))) (pZB 74 (pZB 72 (pZL (pZO (pZQ (pZA (pZK 88) nPG)) (pZQ (pZA (pZN (pZK 89)) nPH)))) (pZB 73 (pZL (pZO (pZQ (pZA (pZK 83) nPc)) (pZQ (pZA (pZN (pZK 84)) nPi)))) nPAv)) (pZB 75 (pZL (pZO (pZQ (pZA (pZK 85) nPc)) (pZQ (pZA nPCu nPi)))) (pZB 76 (pZL (pZO (pZQ (pZA nPT nPh)) (pZQ (pZA nPL nPg)))) (pZL (pZO (pZQ (pZA (pZK 127) nPa)) (pZQ (pZA (pZN (pZK 128)) nPY)))))))) (pZB 82 (pZB 79 (pZB 78 nPBI (pZL (pZO (pZQ (pZA (pZK 271) nPN)) (pZQ (pZA (pZN (pZK 272)) nPO))))) (pZB 80 (pZL (pZO (pZQ (pZA (pZK 67) nPW)) (pZQ (pZA (pZN (pZK 68)) nPb)))) (pZB 81 (pZL (pZO (pZQ (pZA (pZK 205) nPE)) (pZQ (pZA (pZN (pZK 206)) nPA)))) (pZL nPDw)))) (pZB 85 (pZB 83 (pZL (pZO (pZQ (pZA (pZK 85) nPU)) (pZQ (pZA nPCu nPZ)))) (pZB 84 (pZL (pZO (pZQ (pZA (pZK 21) nPF)) (pZQ (pZA (pZN (pZK 22)) nPC)))) (pZL nPCw))) (pZB 86 (pZL (pZO (pZQ (pZA (pZK 276) nPd)) (pZQ (pZA (pZN (pZK 277)) nPQ)))) (pZB 87 (pZL (pZO (pZQ (pZA nPv nPh)) (pZQ (pZA nPx nPg)))) (pZL (pZO (pZQ (pZA (pZK 330) nPE)) (pZQ (pZA (pZN (pZK 331)) nPA))))))))))) (pZB 132 (pZB 110 (pZB 99 (pZB 93 (pZB 90 (pZB 89 (pZL (pZO (pZQ (pZA (pZK 110) nPW)) (pZQ (pZA (pZN (pZK 111)) nPb)))) (pZL (pZO (pZQ (pZA (pZK 221) nPs)) (pZQ (pZA (pZN (pZK 222)) nPl))))) (pZB 91 (pZL (pZO (pZQ (pZA nPAF nPAR)) (pZQ (pZA nPAV nPAE)))) (pZB 92 (pZL (pZO (pZQ (pZA (pZK 102) nPW)) (pZQ (pZA (pZN (pZK 103)) nPb)))) (pZL (pZO (pZQ (pZA (pZK 310) nPE)) (pZQ (pZA (pZN (pZK 311)) nPA))))))) (pZB 96 (pZB 94 (pZL (pZO (pZQ (pZA nPw nPAR)) (pZQ (pZA nP1 nPAE)))) (pZB 95 (pZL (pZO (pZQ (pZA (pZK 213) nPG)) (pZQ (pZA (pZN (pZK 214)) nPH)))) (pZL (pZO (pZQ (pZA (pZK 127) nPW)) (pZQ (pZA (pZN (pZK 128)) nPb)))))) (pZB 97 (pZL (pZO (pZQ (pZA (pZK 385) nPE)) (pZQ (pZA (pZN (pZK 386)) nPA)))) (pZB 98 (pZL (pZO (pZQ (pZA (pZK 128) nPU)) (pZQ (pZA (pZN (pZK 129)) nPZ)))) (pZL (pZO (pZQ (pZA nPAG nPAR)) (pZQ (pZA nPAM nPAE)))))))) (pZB 104 (pZB 101 (pZB 100 (pZL (pZO (pZQ (pZA (pZN (pZK 31)) nPh)) (pZQ (pZA (pZK 30) nPg)))) (pZL (pZO (pZQ (pZA (pZK 221) nPW)) (pZQ (pZA (pZN (pZK 222)) nPb))))) (pZB 102 (pZL (pZO (pZQ (pZA (pZK 667) nPE)) (pZQ (pZA (pZN (pZK 668)) nPA)))) (pZB 103 (pZL (pZO (pZQ (pZA (pZK 10) nPAR)) (pZQ (pZA nPB0 nPAE)))) (pZL (pZO (pZQ (pZA (pZK 85) nPG)) (pZQ (pZA nPCu nPH))))))) (pZB 107 (pZB 105 (pZL (pZO (pZQ (pZA (pZK 42) nPU)) (pZQ (pZA (pZN (pZK 43)) nPZ)))) (pZB 106 (pZL (pZO (pZQ (pZA (pZN (pZK 21)) nPh)) (pZQ (pZA (pZK 20) nPg)))) (pZL (pZO (pZQ (pZA (pZK 169) nPa)) (pZQ (pZA (pZN (pZK 170)) nPY)))))) (pZB 108 (pZL (pZO (pZQ (pZA (pZK 85) nPW)) (pZQ (pZA nPCu nPb)))) (pZB 109 (pZL (pZO (pZQ (pZA (pZK 172) nPJ)) (pZQ (pZA (pZN (pZK 173)) nPP)))) (pZL (pZO (pZQ (pZA nPj nPn)) (pZQ (pZA nPu nPp))))))))) (pZB 121 (pZB 115 (pZB 112 (pZB 111 (pZL (pZO (pZQ (pZA (pZN (pZK 42)) nPh)) (pZQ (pZA (pZK 41) nPg)))) (pZL (pZO (pZQ (pZA (pZK 342) nPJ)) (pZQ (pZA (pZN (pZK 343)) nPP))))) (pZB 113 (pZL (pZO (pZQ (pZA (pZK 170) nPW)) (pZQ (pZA (pZN (pZK 171)) nPb)))) (pZB 114 (pZL (pZO (pZQ (pZA (pZK 341) nPa)) (pZQ (pZA (pZN (pZK 342)) nPY)))) (pZL (pZO (pZQ (pZA (pZK 512) nPd)) (pZQ (pZA (pZN (pZK 513)) nPQ))))))) (pZB 118 (pZB 116 (pZL (pZO (pZQ (pZA (pZK 512) nPE)) (pZQ (pZA (pZN (pZK 513)) nPA)))) (pZB 117 (pZL (pZO (pZQ (pZA (pZK 341) nPs)) (pZQ (pZA (pZN (pZK 342)) nPl)))) (pZL (pZO (pZQ (pZA (pZK 64) nPF)) (pZQ (pZA (pZN (pZK 65)) nPC)))))) (pZB 119 (pZL (pZO (pZQ (pZA (pZK 172) nPW)) (pZQ (pZA (pZN (pZK 173)) nPb)))) (pZB 120 (pZL (pZO (pZQ (pZA nPAL nPAR)) (pZQ (pZA nP2 nPAE)))) (pZL (pZO (pZQ (pZA nPw nPn)) (pZQ (pZA nP1 nPp)))))))) (pZB 126 (pZB 123 (pZB 122 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPj (pZC (10) 5)) nPA) nPAb) nPBO) nPCK)) (pZQ (pZA (pZA (pZA (pZA (pZA nPu (pZC (-10) 5)) nPE) nPAt) nPAs) nPCx)))) (pZL (pZO (pZQ (pZA (pZK 468) nPa)) (pZQ (pZA (pZN (pZK 469)) nPY))))) (pZB 124 (pZL (pZO (pZQ (pZA (pZK 939) nPc)) (pZQ (pZA (pZN (pZK 940)) nPi)))) (pZB 125 (pZL (pZO (pZQ (pZA (pZK 705) nPE)) (pZQ (pZA (pZN (pZK 706)) nPA)))) (pZL (pZO (pZQ (pZA (pZK 88) nPF)) (pZQ (pZA (pZN (pZK 89)) nPC))))))) (pZB 129 (pZB 127 (pZL (pZO (pZQ (pZA nPAF nPn)) (pZQ (pZA nPAV nPp)))) (pZB 128 (pZL (pZO (pZQ (pZA (pZK 255) nPk)) (pZQ (pZA (pZN (pZK 256)) nPf)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPBW nPM) nPI) nPJ) nPO) nPCK)) (pZQ (pZA (pZA (pZA (pZA (pZA nPl nPV) nPD) nPP) nPN) nPCx)))))) (pZB 130 (pZL (pZO (pZQ (pZA (pZA nPB nPBP) nPa)) (pZQ (pZA nPAX nPY)))) (pZB 131 (pZL (pZO (pZQ (pZA (pZK 512) nPs)) (pZQ (pZA (pZN (pZK 513)) nPl)))) (pZL (pZO (pZQ (pZA (pZK 256) nPU)) (pZQ (pZA (pZN (pZK 257)) nPZ)))))))))) (pZB 154 (pZB 143 (pZB 137 (pZB 134 (pZB 133 (pZL (pZO (pZQ (pZA nPDh nPk)) (pZQ (pZA nPU nPf)))) (pZL (pZO (pZQ (pZA (pZK 96) nPF)) (pZQ (pZA (pZN (pZK 97)) nPC))))) (pZB 135 (pZL nPE3) (pZB 136 (pZL (pZO (pZQ (pZA (pZK 597) nPJ)) (pZQ (pZA (pZN (pZK 598)) nPP)))) (pZL (pZO (pZQ (pZA (pZK 1195) nPN)) (pZQ (pZA (pZN (pZK 1196)) nPO))))))) (pZB 140 (pZB 138 (pZL (pZO (pZQ (pZA (pZA (pZA (pZK 597) nPAJ) nPY) nPN)) (pZQ (pZA (pZA (pZA (pZN (pZK 598)) nPr) nPa) nPO)))) (pZB 139 (pZL (pZO (pZQ (pZA (pZK 14) nPAR)) (pZQ (pZA (pZN (pZK 15)) nPAE)))) (pZL (pZO (pZQ (pZA nPx nPn)) (pZQ (pZA nPv nPp)))))) (pZB 141 (pZL (pZO (pZQ (pZA (pZK 682) nPs)) (pZQ (pZA (pZN (pZK 683)) nPl)))) (pZB 142 (pZL (pZO (pZQ (pZA (pZK 341) nPU)) (pZQ (pZA (pZN (pZK 342)) nPZ)))) (pZL (pZO (pZQ (pZA (pZK 342) nPW)) (pZQ (pZA (pZN (pZK 343)) nPb)))))))) (pZB 148 (pZB 145 (pZB 144 (pZL (pZO (pZQ (pZA (pZK 342) nPU)) (pZQ (pZA (pZN (pZK 343)) nPZ)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPY nPM) nPI) nPJ) nPCK)) (pZQ (pZA (pZA (pZA (pZA (pZA nPB nPa) nPV) nPD) nPP) nPCx))))) (pZB 146 (pZL (pZO (pZQ (pZA (pZK 851) nPN)) (pZQ (pZA (pZN (pZK 852)) nPO)))) (pZB 147 (pZL (pZO (pZQ (pZA (pZK 425) nPa)) (pZQ (pZA (pZN (pZK 426)) nPY)))) (pZL (pZO (pZQ (pZA (pZK 212) nPk)) (pZQ (pZA (pZN (pZK 213)) nPf))))))) (pZB 151 (pZB 149 (pZL (pZO (pZQ (pZA (pZK 510) nPa)) (pZQ (pZA (pZN (pZK 511)) nPY)))) (pZB 150 (pZL (pZO (pZQ (pZA (pZK 1023) nPc)) (pZQ (pZA (pZN (pZK 1024)) nPi)))) (pZL (pZO (pZQ (pZA (pZK 298) nPW)) (pZQ (pZA (pZN (pZK 299)) nPb)))))) (pZB 152 (pZL (pZO (pZQ (pZA (pZK 1024) nPd)) (pZQ (pZA (pZN (pZK 1025)) nPQ)))) (pZB 153 (pZL (pZO (pZQ (pZA (pZK 1024) nPE)) (pZQ (pZA (pZN (pZK 1025)) nPA)))) (pZL (pZO (pZQ (pZA (pZK 1366) nPc)) (pZQ (pZA (pZN (pZK 1367)) nPi))))))))) (pZB 165 (pZB 159 (pZB 156 (pZB 155 (pZL (pZO (pZQ (pZA (pZK 128) nPF)) (pZQ (pZA (pZN (pZK 129)) nPC)))) (pZL (pZO (pZQ (pZA (pZK 343) nPk)) (pZQ (pZA (pZN (pZK 344)) nPf))))) (pZB 157 (pZL (pZO (pZQ (pZA (pZK 1377) nPc)) (pZQ (pZA (pZN (pZK 1378)) nPi)))) (pZB 158 (pZL (pZO (pZQ (pZA (pZK 129) nPF)) (pZQ (pZA (pZN (pZK 130)) nPC)))) (pZL (pZO (pZQ (pZA (pZA (pZK 113) nPAE) nPF)) (pZQ (pZA (pZA (pZN (pZK 114)) nPAR) nPC))))))) (pZB 162 (pZB 160 (pZL (pZO (pZQ (pZA (pZK 693) nPa)) (pZQ (pZA (pZN (pZK 694)) nPY)))) (pZB 161 (pZL (pZO (pZQ (pZA (pZA (pZK 346) nPZ) nPa)) (pZQ (pZA (pZA (pZN (pZK 347)) nPU) nPY)))) (pZL (pZO (pZQ (pZA (pZK 1042) nPd)) (pZQ (pZA (pZN (pZK 1043)) nPQ)))))) (pZB 163 (pZL (pZO (pZQ (pZA (pZK 1042) nPE)) (pZQ (pZA (pZN (pZK 1043)) nPA)))) (pZB 164 (pZL (pZO (pZQ (pZA (pZK 16) nPAR)) (pZQ (pZA nPBy nPAE)))) (pZL (pZO (pZQ (pZA (pZA nPAL (pZC (15) 5)) nPF)) (pZQ (pZA (pZA nP2 (pZC (-15) 5)) nPC)))))))) (pZB 170 (pZB 167 (pZB 166 (pZL (pZO (pZQ (pZA (pZK 384) nPU)) (pZQ (pZA (pZN (pZK 385)) nPZ)))) (pZL (pZO (pZQ (pZA (pZN (pZK 97)) nPh)) (pZQ (pZA (pZK 96) nPg))))) (pZB 168 (pZL (pZO (pZQ (pZA (pZK 1153) nPd)) (pZQ (pZA (pZN (pZK 1154)) nPQ)))) (pZB 169 (pZL (pZO (pZQ (pZA (pZK 1153) nPE)) (pZQ (pZA (pZN (pZK 1154)) nPA)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZK 385) nPW) nPS) nPI)) (pZQ (pZA (pZA (pZA (pZN (pZK 386)) nPb) nPK) nPD))))))) (pZB 173 (pZB 171 (pZL (pZO (pZQ (pZA (pZK 144) nPF)) (pZQ (pZA (pZN (pZK 145)) nPC)))) (pZB 172 (pZL (pZO (pZQ (pZA nPAW nPn)) (pZQ (pZA nPAj nPp)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPj (pZC (5) 5)) (pZC (5) 14)) nPG) nPo)) (pZQ (pZA (pZA (pZA (pZA nPu (pZC (-5) 5)) (pZC (-5) 14)) nPH) nPm)))))) (pZB 174 (pZL (pZO (pZQ (pZA (pZK 42) nPW)) (pZQ (pZA (pZN (pZK 43)) nPb)))) (pZB 175 (pZL (pZO (pZQ (pZA (pZK 255) nPW)) (pZQ (pZA (pZN (pZK 256)) nPb)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPe nPW) (pZC (5) 5)) nPA) (pZC (5) 14)) nPBO) (pZC (3) 19))) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPt nPb) (pZC (-5) 5)) nPE) (pZC (-5) 14)) nPAs) (pZC (-3) 19)))))))))))))
private def bKB:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 16 3),(WS 15 3),(WS 14 4),(WS 13 4),(WS 18 3)].getD i (WS 12 2)) (WS 12 2) 8 1 3
private theorem certzhL (c:Int.Internal.Linear.Context) (h:present c tblzhL) : False :=
 sumFalse c tblzhL
  (WD 44 (bKB 0x4e31190cc6a129b1dc893170850f3979ca804f94d12c7e58b54f984d488e672b069801243921017361b8f874420bfbc7f03b88898b42141e7179c55329d316240a7c253084ca42398e560698009224988aba42105a9ff7d7a0b21010b2443f03ae1eb84109aa00b49c902a6104c30aa03864c28414ac407a524c4e5cfde2bf902816174468fd01dc200c4f7c846810ec30ec202d48fd2f7c1e2833cc2cf46aa4515420456924292f50313a4eb3e1afe49ea212a20084c98837c4d7e201d2b3e23d2a59e26848b3e44f482ba11a60030092629ae56281d40262007912f2bca04c8807e500471eb154e4a10902238e50680080149078b9d90484433c83ffc0878e84004c4402201265111e16208f829c1280841020470394034000b424908aba21148c2ff213c0971de464bbe10d0e9cba72b3baca700fe6115cb170e1a7e253884f0739cae0d38014539514173c2385d182423f8ce380f4cc08b5e859c201634e714721408c41211f938c03b6000309d504cdc27ce37f3139784093124c5d5e69bf815f6400616ba06961c060a023a008c484048d2402d5cf15f85d0855141d840113de3cdc30e861d080a20f15ba3e747c2f78a790b3c4eb43150408292484e5c5300060b872a09f1fbcea80742000fac180440092cf01f600c25c1425308370b3c71140e180082924c525fdd900185c99515940181620175ff836468300309610105c818d2e8b00a964404deb1220910410023c001ae0001b345f25370fe172c116a00624e48475cfcea6c4344de97a28178afbe02f6d148a41c041f0902018892218ae826d53d21c21aca14c501403284441008148f08d7401a7c2618489846e8401ac2342a12210963723e0b0ed088f14c2846c0eb800a3249084b9e05430f503ed270f2c4c0742002e21b307e43f21024c7a23c3c4249e11e17a2a284052124c485d338309749400914dc784890400093c2040209248285e40ed074400e151f8670408589e51c10228588a9c2502110707280d00040124c3f5c531d91fe016f4ee1067442b6116967b83edc061e1489423f894dd19ee73af31178387c0061d2484e5ce072c1630111004068403d73b684740c0b7a0ef100ee11485b88179564ca0463f89c927e20ac81c013f7036656c02a8000b024989cb9e070968b8982de34e440ef080e711445b84174d6462e2448ff128648e690ac801e8bf703afe5368406a924c555cac7a2671ffba20282c12097e729011e3e58aa9e252212883c1ca834801053920ed73e0ba008f8154167bdc3b0802353460290056e7a447c2f78a790b3c2874346862a080c5248890b9f900800d1900c0040d0a082e263289e083c4b0b24840024a582010471c112e3edc531ec7fc85be7710600fd115b116a47f6cf7230f1489a47f05378cf76877622f0e1f0030e726282f044f5508d3ae80c9220802510200c091e10af858073a0080b08072e317a7708339603cf1b6216894e4fa563f8b172a7e129c2139130f30e57034e0028e924232ef865c8030ebc51f160c2f1ca010491a0fafeee1dc20ce5816c36c42d03df91432a23fa044e03df814ae419f821ce15478990e2034e922252e8312091024051f09d054030e49) (WD 49 (WS 13 3 0x4189048812) (WD 51 (bKB 0x1e106c421ec208ad48a121d5a1146623f0b465b823208f820187472b18dc40499248415cfc7108bc01052c0a854a00c2b120cae94280884754f7d00a3a0488e28061a44838ba089c5e9111dd5814740a238a01469120daf1b11d6d626c24a00c0b0e0aae88f2221d46c099844a0100b100cae261a6b75d0802594102d3c3a58daa3e0b0ed043a04791fa68d83ae0024c9221f2e0d) (WD 66 (jI 1868947 0x437fe060e23a10010b24082425240810108f1e0160c304b40040470e0923418c0) (WD 35 (jI 1479314 0x21fc086b3205489008c6402200fa61b95008dafc44a080898ca8d7a5f363ed6a7192c) (WD 40 (jI 1479570 0x21fc097029224c64a11007e98672aa5926bf089208044c3de1af25f331f65a9c3258) (WD 35 (WD 45 (jI 1049234 0x3a802c401b795e4220095700fca008e3d62a9c9421204471ca0d0) (WD 42 (bKB 0x3a6bf0b21020a20840e101232a611ca4a20e241940d712f918fa2d4c192800a4248882ba48fc23eeac8408288210384048ca9847290d7c1107120ca06b897c9b53064a00290922212e962e10de211833b199671ac2827a47c03c745c038a1fc33b199de0e018287e4d5d9cfde0e65800d524889eba61049a44e36a570d47bd841586014db0a2788fd11315348c339940ff001264900e974e27940a252299505ff1080cff610425a851ae357453b88fc0b19f609d82824db8d4632c83d60024c924222f0150114c107c063ff01cc7018d380102b0c09aeb6f0f57f03fe590808244104ce0825b49be46bc3280fa81f706f818e1038256082608278003d2926282ffc010c180182f0607ae97a1c9639468572a13b6420831044ce2119526be1106226235e2e4a86a60b0e002ce92423aeacbc0ad12ca0067c7708060b31479000b39c3e3938587347e0a6c9938559714cf468c7145c20354924292e7967ab80ff1d08004593380024ca223c2c42a704a02104fc11c0e500d0002d0922212e80043fcc2c199200102b100b2e3cc06b1d2004580279c0047d5c03f2800dbc98f2c4a9c4a0844fc470e5034002d052422ae50fc0cf21b90119bbda3c5807e06b21af847e11ae25012dc7d43f177b85017d1d69d717650034072228aebe40bfac8408288210384048ca9847290d7c1107120ca06b923e8b53064a00290922222e1f) (bKB 0x5c552d0fc3f81affb74b312071c6b11ac60f038bbb1af870800bf83ba0f2951a7c485ba00248926232e9a5f30950a7eccdfb0f7a2ce21408cf943942446a442ba4cdf0d7e08c65e6278a44d66e1a060e002ce926262e8ecd1fd8cebd407f5670816844c2898423134620440a708ceb835fc0111e521f805298ce510c04003549282b2e4c3c667e047e9e7b807d2cf885c0773ebc3af091c84c31c10a9e71aff1f48a186319114cfa7ac421d6003129282d2e223f4b6dff3b800df8950804001838590859080e3183177042cf001815b6013f099400223e3ea00df84bc8204569282f2ea863085d7fc117f610405ac51de32ba24ee11f81631f604ec0a091b7154629640f5800a324908eba49908c6fc0a78ee220b38862218a8f46ae8a7711f858cfb04ec14126dc6a319641eb001244931197653307f80ffc5f814f3b080a0b425a105122929034a823f303044829414c2cf094189328768005a124c4e5ff802c0300305e0c0f5da004c301fff7ec423b14eb34742000165810df484298f00b0cb428e126148d0758005a124c4a5c50411f77bbfb00806fc76100829ab028c3ddcfe0001098668f829a6500415f441eac5160cb0007a524c535dbfa6dc0bf8ee220b38862218a8f46ae8a7711f858cfb04ec1414a8c65907ac0049124c465d24be60310ff6c5f822f3b080a0b425a105122929034a823f303044829414c2cf094189328768005a124c4b5ff81298300305e0c0f5d4583ddd45fd11ec951ef61051686d08a208b601047e822600005344f7509940c940059924c4a5d64e9dffea117e08bc76100a05a116840a22293241c9a23e3ef81120c9814c0059310733109f31990407a5250585cff2c5fd6780bf9d840505a12d08289149481a5411f981822414a0a6214189328768005a124c4b5d74bc23e1e87fa016047e3b840300b6d89ca6b044e447e016c2d084b7009c047c4fd8e3705b0001ea49213d764a103fee04047e3a10000b3624bd61c944780584040e05a0c902389f820b6231a101e8492129767fb82008fcb21010088dce9660165235e0220432144819406b8af8147d1d483240016949212975642049fd841016b1437955d14ee23f02c67d82760a0936e3518cb20f580093248880ba68fc2efb5180ff1059c43110c543a557453b50eca3f0b19f62a0936e72c83d60024892421aeb05a0da0ff3a1f801166dce3a03be02305ded608ce6c47e046b825010b71c621b150fc177b16d04bd1d1a75c176500136a490c0bba2fe42a4e063a7a01fc0401c802f81c33aa0242250de8825159e0390f442728ace20a939628021e401051c98b0bb2a9a47684f6cc20a0895888579d3404d230d7e1123227135f032098a9b538172800b4249092ba496cb85d2f168481fcd9505bc047e3b840303e2bba8f740cdd347e07c4520085417221051b8ad80c9c0041492226ae47c3caff051e3b840300b6b02c2fb94d6089c88fc02d8595096e013808f89fb1c6e0b60003d492427af92906fe0af1d20005802f022fa00bf59c9008e3c0b2020d0b4648474fc416c58d203d052424affc013c180182f0607af95823ee3097ee08302d962c13ef28d6867108fe0b618b78270047e147d2237816c4002ceb2425ae78b4d7e049cb3880b0fa6017c118dccf87a82f20bc3192edafc3e9a3c3178a2651db470b6600396724292eae582c9693dfccb60642eb202fe3b08040895b38f17092511f022449e092406127e42ed052400392924252ea03f847c00a63a7c8cd802fe1d0800016423c40209f4cf90fd8061323c0a608140540a62845070c004129282bae6870c43e0600bfacc2050224fa118442bcefa60714ed7e31712b586980a022c4290920c52002d292628aec960837611817f1d080005960417d2f5872511e016196832408e064a76c46342029092423ae8357c817f59081011161015e6a9847290d7c1107120ca06b923e8b53064a00290922222e3a2000c46446f22f220423af2911e2c454e128108408238394068002009241eae49))) (WD 58 (WD 60 (WD 53 (WD 103 (jI 927368 0x124ff144201062040b83) (WD 45 (WD 104 (jI 1868435 0x79e0979cfe0431d2008580230245a9e401394008e3cb119c14e250422042387281a0) (WD 41 (WD 77 (WD 65 (WD 63 (jI 1741970 0x8fe0298819f7cae7b31fb343a100082c2140540464789f2230991e053221c32283860) (jI 1746066 0xd7f035e2a2e3fb123f7459080421105281408335e1a6002a0925335e07d11960cd105640)) (WD 84 (WS 16 3 0x80a80882083e) (WD 82 (bKB 0x693c80a7a3f045c74400589089009145650023c78b115384a04210208e0e501a000b41c908cbb51ac3478ee044205bc7bccc037ce880224f52541291ebcc24cb9d853088ac04d1e760261002ce728262e2c00baffc217a80c8a487c104020f0c0307860204b1e162e400a4fe703090998160a0202d100dae07) (WD 93 (WD 108 (jI 1062028 0xaeffd0bc0afd01ffa00003a7a1666163) (jI 2139283 0x47ef5fffe803020f3bc20388b7105a505cc0007ed09388047f81701bfc2b7009c1ff038bc014630)) (WD 70 (jI 923013 0xff6ffe090f98b) (WD 67 (WD 98 (WD 73 (jI 1881490 0x11dfe854c332ce5d7e8967040585f4c23e8282320a6380a98525c6d7e07d30447108fdc2d1c02b2e0) (WD 95 (jI 1058187 0x178ffa44d243e3010e018181c3) (jI 2139027 0x65dfd047ec08f7c0c4258fc0478ee20195364532816011df607c098768fc29b1cb9411fb117005188))) (WD 109 (jI 923269 0x3fca7fe0243d30b) (WD 110 (WD 111 (bKB 0x7038b97065dcc07f8eb1a93c840184e2c1c5dc8e6493a1d498e10107e0cb0b0a0102b0e0baff08ce0021f0c03ff19610e3cc0102918102e51ce101c083e0e00e7f111264143c3a6c014691a142e80f09c8dc6105da200c0d0e0bae86e0043b960d80fc020f6601be1d100144c88801fecc3f6067323c22600fdb96114386002d2724272e2188ee581b00fc020fb300df874200144c4442a1bcd983f60338c8f044cedca845070c002d2924272f65ff061e009fa90f9811c060c1c6020491611ae0f) (WD 117 (jI 1610897 0x47ed75e07be59080844414c0a0845e023a46bc0441a2403a1df0000134407a70) (WD 119 (jI 792452 0x3f811f30360c) (WD 120 (jI 923525 0x7f807f9a090f260b) (WD 121 (jI 263817 0x807b530943414e4543) (WD 73 (bKB 0xcc7a3d9f0fa7e3fa01028241a110a8643a21128a45a311a8e47a4047f40a88801bf9fbc0bf877c7882de405b5017c076c4872c8fd147f89e3497ba043955fd8d97410ca003069282caec29f8a07f8da9696400807120c2e43bc43cc04f6323104ffde20e56e45aa2ea46d843904f7c3008cd22cb471b0439069d28798afd08650031072a2cae8fec23ff88ffc91ff06fecf6817f3bc20388b7105a505d09ec8c381c3ca47f894de90e051fd3bfdc62f010ca00354928302f08d22304251074075e4c0196ff530036f7e80bf8ec20110b46bf20148196eaec447c30216300ec023c8b30824c8298003d29262a2eff00ff80121e4c1601c2f0a0bae47f7f0d7f03bf1531af9b9afd02ce100b108988110a0468a6300a98925c8d7e27d30c7f2011fb89a382b2c004989262f2f112488208103c06ee47e847f41efffbc0bff7841c56e22d28ba3b424390bffba3fc4f1a4bdd021cb917c34c60031092227ae261065afc1e78fcca9940e8400102c36408011032d6a87208f002c30b4087017827d816f82041492428af02181214107c063e8fec0d7f035fc75f033f1506be00bf8b210084220a5028108a6002a09252b5e17d1447e89a20ac8003549262baff4580e280080d0807af08322084251074075e23fa08ff823fa11ff835f1fbc0bff7841c56e22d28ba3b4221cb91fe43c6917ba021ca97f62b2e810ca003509262dae8812099044051e3087faaac1204e94220840080b140e2e3cf1457e0d3bf00bf1d10021639c40240a2bb286f291e2c454e128108838394068003d0726252f01f811f4107c063e207d08f810a4064f5403f827f5bfc6284938afeabf860200d1011ae306903017e15b5f057e3151d4d4017e5024405510f5c279a8a0800f646ac62a282eab80bc77c6005716c42bb0425bd70045e72433ae79e9d15ff8fdae3b8201842d840b0a0595298cf3831f82c58345014f81298109883983958069800414b262aae261fe56bf621fe1bf7fdddfe081fc25bf85be4142fe1afa7961fe4c7ff816fe081681b7f828ffe459ff0c6ff83affc003dab26332e31) (WD 132 (bKB 0x48998fc7f42a1912964522d1a904ba611e9a4da713a9e4fa8142a251a914aa60edc7b014f9f985ee25792623d01a3b63c6671e67e4acfe59db52518338da0ba594f3f7184aac00d39c98a8bd3aa152aa55ab03e037e3f0bdfa202b16944694908e391f28f93c52f607167e95a4d961210024a72621ae400377c9a90604705060080b120d2f02ac12a8107c063fb5b050f9120057cfb614ffdaa3b84062520bbc505a80a6fb048fe3511132c00a228782664d416203129262aae2810bde8177811c051b28000c09120eae4914119d7fc2bf5301bece416a268880199afea98e54d125e01b35fc3e9c046cb3b1fba3478acb803525242b2e47f4ebfe15fd4c06fd9c4165132222a48b8d7f2a638a99125f8d7f07d3808ecb398fdc8d1e1597003527242b2e58c3b7f813e298c05f58c14b8ee20190b662fa0167be3f29262c153031f8d2a5d482926fd8d0e2324c3ba0039472a2eaeff00ffe415de481601c2f0a0bae4028c04a201030077e922808c1aff81bfd7fc24f9aff167082c5131111aa902196649789afe6d7f89f4f049f8a80e2347825de003529262e2e23fa1aff81bfd7fc24febf4167080b111310442a48ae2a408659c970ebf1b5fe3f4d127c2a038b47025de003569262eae3044179458a008090a092f63087fda630bdfdc20c56c7c082d4526cbc628fe2a560402ea6052667ee2a1e39260776002ce92627ae7f01bf9874160182f0809ae7e0813bea0259c00ab860144b100dae47f047ff02de3ff852e3be201e42de40b6a05ed1fe35b428722c3ed1fe14de88726877cdfd8a2f822c9003987262dae2c7076f9a630bdfdc20c56c77c82d45267604a6228fe2a564ea6052667ee2a1e39260776002ce926282e23fbd1aff0bbe2cc201442245284a044cd7c015010c8692ccd7c0fa516bc3404268c12ec00396922282f329a28ae8f3e8f3c2978e840042c39c2012a506f248f0b10a9c12808413f0470394034000b4249894b9f8321032b036fa82967a20101a12360a080512c7852b943c2fe807efb6891c2dfee20cad916516d20d46f1f6947f2546932c28db4897416190c00b39c989cbc9140469d7fc2dfd9c20b144c44461afe0a9021966497b1afe07d3c2d7e2a0388d1e0977800d4a488a0bc7f675ff0b7f67082c5131110a922b1afe0a9021966497b1afe07d3c2d7e2a0388d1e0977800d4a488a2bb0a7e281fe36a5a5900201c4830b8f3cd15fe03cf0a5c74400858e71009028aeca1bca478b115384a04213f08e0e501a000f41ca098bbfc03fe0048793058070bc282eb91fbbbfdfc23f81df9f01a82723f40770803105b1016280b41f601f01187223f129b0dfe2c7e2117051800115a4a0b8b9afcf1aff84efd7f41678405c444e208928239d7f8179214952325e4d7f17d3912548b5f916b9a6d1e009a000e62498bcbcb0fd204b1ff0a1ebf7def0838adc45a51747604872c8ff147f89e3c97be043920001fb4ecbe0865001884931457c287a207f8da968e32004038a0657879e21dc1ff88899eda778407116e20b4a0baa1c3c3a069d8aca2e3410e034e0a1e515fa08650018a4931517b7ffc24fc4d243e3010e018181c3010258b08d7810c090a083e031f11fdc1aff86bfc26f166201484494a15022cd7c02a04323496cd7c1f48047b5e34044d184bb001cb39214d794480fc71fd0a1ebfbdef0838adc45a51747684872c8fd147f89e3497ba043933f79d97410ca0031092426af2a85515d3cf09bc74400858e7100802bca1bca478b115384a04213f08e0e501a000b41c9088b98895f97031fa82967a20101a12360a080512c704ebd3111f015f5b5f83eff600de1d1001058c056180240adaee784c2a8f1532678cfc6450e1801149c90a0bb0a7e281fe36a5a5900201c4830bf980afa2bf099c74400858e71009028aeca33c8c78b115384a04213f08e0e501a000f41c9892b9febbff8121e9858070b4282cbc924c23fff7047ffea0531fe5834bfe3e7fb63bfc100fe10b7f09cb60a05fc3cfce147ff0be7f84c3fc68ffe0537f070690c0877f8687f828bfc0070ffc0055eb2a3f2e300d71280c200080f0a09ae8922489044051e79018f457e11b8e88010b1ce20120515d94008f1e2c454e1281084fc238394068003d072424ae5d) (WD 129 (WS 13 3 0x440904c822) (jI 263814 0xc2770e1c0c10))))))))) (jI 1475474 0xf2147e0ef8e8800b1211201228aca00478f1622a709408420411c1ca0340)))) (bKB 0x120790ccf82bffe256a023e2b1885855a1122aa441a006bfc4b3be15a1935e26d292aca27ba8b4721422800d4a490aeba497de4e6db5bf23cbeade00ad770d90254059c2002c2d3208c4688008c91194bb604cf27021afc3c5945d2841b60441e5c9f204203c0b2835ae2061e07818fafc832e09242b54c0d12043860e1420244922182ea6308dcd153dfa0b1023c3bc9911b25a03dd293ca6251fca95a7530527543ce4983bb002c872626aec29f8a07f8da9696400807120c2e09))))))) (bKB 0x901fa3fb04fe0301af21cf57f7def841e2b788b651798001ed84873647f451ff13c6c97bb43f84ecbb0432c006a524c5a5d250881613b870e06080020343026ba2048264110147d6904a852359b0ba46309e435f816ebc0af8d081bf6441144240a20ce99221a1c6be4d7c96aa473855a49d4c318319002ce72627ae6bf3f701aff3784c232f9e29d9612277b4aa2c82020888191b3d20204437861d780306944f09843251b5e07d0c68820492b2632aea63017d63022eb1809f525bb7f814e3b880642d98be805a76eaa498b054c0c7e34a97528fd8d0e2324c3ba0039472a2f2ffedffc121f31601c2b0a0a2e47e005e3f6b67f027ef9d3f6d269c61dc200c416c4058a02d269d28fc016c35b022dc778c845c1c3c004569262caf5b3047fb0076e07790e40dfef1072b722d51700ae439cad928ff29694db97da06132bf73a13068b003107262bae47f6063e3ff445d75f6f29a94778407116e20b4a0b988ff0d3848ba8e1e623fc0a6f647f455b138bc203549262caf4c602fac605ffb7f958d14901be3b880642d98be805a76eaa498b054c0c7e34a97528fd8d0e2324c3ba0039472a2daf01501104107c063e2c7c8fc217d297d9bce820022c1401411494647c28f87c04bd8ec00941900d96051c0024eb26262f15a467203901406ef1ff051c0006790e59fbc0bfef1072b722d517008fd82439c8ff28ff278f4bdfcbf7365f08650031072429aec29f8a07f8da9696400807120c2e1f)) (jI 1049234 0x3a802c400f229e57900a6300fca008e3d62a9c9421204471ca0d0))) (WD 42 (jI 1344401 0x2c8810a2108304123aa61394011daf8443890ca0d725f263e96a61928) (WD 46 (jI 1049746 0x1d10006232237917900222979488f1622a709408420411c1ca0340) (jI 1205394 0xec2080b3c2184028a52aba29dc47e058cfb04ec14126dc6a319641eb0))))) (WD 144 (jI 263049 0x614fc503fc6d4b4b2) (WD 41 (jI 1606546 0x50fc2d7399d082ce23251a2054582312d86050f950f9440a6adc3c492909c9584068) (jI 1188755 0x2930b5cc3a2a41690b444003f29683a14928f95253a64233ca827210768)))) (bKB 0xd029168a85c7aebb08202cf086100a294aae8a7711f81633ec13b05049b71a8c65910126492101734a1d10006232237917900222979488f1622a709408420411c1ca101004920f57c96964204144108182048e54c239486be088389065035c4be463e8b5310148491105734c0016232227917900226379450e28f1622a70a308420411c1ca101004920f5781420fe1e4fe1c0c780e057e865ebbf083e2b7c45b945f29fbf232da2439dcfe1843a0b8462dec0873811fd45fde28df440729250645d9d5a41480d7e13bc090c96ac8410a208814422c046558d7c4d7c4b5491cc0654cbe451f4618c4059d2484b5cd048c95da992c840848821028421308e521af8220e241940d712f918fa60290922202ec2afd2d906950a5100080b100c2e549c1475e9c217e18e21be033842e443a2d1cc2f482432905e9328859f1c8c1cb216792a4c90ca858b2034e7282d2f15a467203901406ee23ff08fe82ae43280ae77880e45b905aa0bb11fe53d930e0e1ec47f829be43868779bfdcc5e2035472429ae8812099044051e3cf04bf39fd4d143a10010b200845a27924a223c2c419c053825010820408e072820390926252e19)) (bKB 0x568a45a2a08fe3b08240c7686d00a244aa48a97a8982960a6933e3418cca0ed8009324887cbebf0b21020a20840c102472a611ca4a20e241940d712f918fa2d4c192800a4248882bc7c0e8800b119113c8bc801131bca53115384a04210208e0e501a0008024907abb41247e11f51afc2c84084882102840804a984729288389065035c4be4da983250014849110974126a616c50f8ea50fc10d890219d2c8ad1c984a6164674ccec543c90a4e7ec12b400599244465cc0201feb206be00424410814210984729288389065035c4be463e8b53064a0029092221ae782464a2d7e16420424410814210984729288389065035c4be463e8b53101484911017901afc2778131afc5908214411028845808cab1af996a923980ca997c8a3e8c318192800b3a49096baa148d65d2317cc062369c4e0753b1dcf0795720d0a8643a59148b46a6946a457ab0bf80dfd7f85ef67105944ca86a2333b9ad016125056525f5afe5f4f10561afe92268dde7d200312726292e24ac529a7693bcf085f37b194cdfb00e9c008569028698a6f6252f2af38590ca8261495118481a8c402ccb282c2eaa219ff26db031d0282824600c0b140f2eff00ffe415de481601c2f0a0bae7f103f886c180182f0809aefe689709bfc5568cd88000074a83500544014691e14ae4c8171ffc20fa4b175c3b487e088424b024840cb44024692218aeff00ff80121e4c1601c2f0a0bae3acbfe4039f0e907e00b7842820cb1c401c291e13afafcd5affc35ff0abf678417144e2224a239d7e03293125522497d4d7f89f4f425522d7e463e6928df140aa003949262f2f440ff849fd61d487d40850210024c6020491c12af02181214107c063eaafc57087fc5568cd88000074a83500544014691e14ae7cac0efd54f3e4e0e7dedf332fdef06a001c56e22d28b94f92843975548913d08720db917ca98ce44a56003109282e2e5da9ec7f82bf952d29c4a9ad5330a6927ca5489532aa6154ca54800827f440242b22222f00f6a61286829c8a860080d120caeff00ff34121e4c1601c2f0a0baf1f018fb07f00823016813f9a47894fd9a1d080041640092691184a8f0a983601a3c208226490ba4003d29282bae2c0ff013468041c0180c07060104d140fae2f301af914d0d9f045e6f0ee84f94d0740748000102c2928a0124de129655e42c815040ece36a0403549262b2fe020cfe5aa18a08c0830040040b1a0eaf207be1ffc16fa2d61d487d4085021002584020491e152e7f94ffc0487a61601c2d0a0b2ffc094c180182f0607aee0bff02e20d52e2975814583140a8d4400c2b1e13ae2f1ff489a487c6021c030303860204b1610affedffc121f31601c2b0a0a2e5e781278367fd914fe03fcdec77469f2b683b80e9c0006205b100b1402d26f6252f2af38590c322834130ecf8da8c4049892832ae5049fbc5d5d65320000822152905482150b09440100b20172e4c1dfffe20bc24b175c3b487e088424b024840cb44024692218af01501104107c063e261618fe8b3e5862432a59e8254202087216905038e10b07219ca159c24c2a58a0fc40035492226ae380f7bf87d1ffc0efe23e216fcadcabe6010b2da2873c8b8665bd821ce08fea5fde31be8432e003509242a2e3f86113ff6e0b7f5ff059f10179113c8226a08f53f691ca0595b439d2846832b422ec2fe122178fa583262003409262f2ec961abe0dfde3d03a10010b200845a5eb0e4a4584041a05a0c9023800c944108c416c4634203d092628ae55)))))))))
  h (by decide +kernel)
theorem xzh74 {j:ℕ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:6≤j)
 (tw4:(e+u)%4≤1)
 (lower:g≤0 ∨ height≤g)
 (upper:g≤height ∨ 2*height≤g)
 (gt3:g≤2*height ∨ 3*height≤g)
 (gt4:g≤3*height ∨ 4*height≤g)
 (cd:g≤height ∨ 3*height≤g ∨ g≤c)
 (cn:0≤c)
 (cg:g-height≤c)
 (es:4*h=height)
 (hh:16≤h)
 (hs:16∣h)
 (yl:-h-(e+u)%2≤y)
 (ny0:u=0 → 0<n → n-h-(n+e)%2≤y)
 (roundG:e+u+y≤g ∨ g+2*h≤e+u+y)
 (round2:e+u+y≤g+2*h ∨ g+4*h≤e+u+y)
 (rMinus:e+u+y≤g-2*h ∨ g≤e+u+y)
 (rPlus:e+u+y≤g+4*h ∨ g+6*h≤e+u+y) :
 0≤167*k+248*r-104*e-83*w-167*g+452*i+70*b-503*v+15*a-15*(a%2)+144*(1*D)+3*c+69*z+23*y := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd:64∣z:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f3 : 0 ≤ e := by clear * - en;omega
  have f4 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f5 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 ≤ r := by clear * - rn;omega
  have f8 : 0 ≤ i+k := by clear * - ki;omega
  have f9 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 ≤ a := by clear * - an;omega
  have f11 : 0 ≤ z := by clear * - zn;omega
  have f12 : 0 ≤ (-64)*(z/64)+z := by clear * - zd;omega
  have f13 : 0 ≤ (64)*(z/64)+(-z) := by clear * - zd;omega
  have f14 : 0 ≤ (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 ≤ k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f16 : 0 ≤ 1+D := by clear * - lo;omega
  have f17 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f18 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f19 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f20 : 0 ≤ (-g) := by clear * - g0;omega
  have f21 : 0 ≤ i+r+(-w) := by clear * - wi;omega
  have f22 : (0 ≤ (-v) ∨ 0 ≤ (-2)+r) := by clear * - z3 ii vn iv;omega
  have f23 : 0 ≤ (-4)*((e+u)/4)+e+u := by clear * - tw4;omega
  have f24 : 0 ≤ 1+(4)*((e+u)/4)+(-e)+(-u) := by clear * - tw4;omega
  have f25 : 0 ≤ (-16)+h := by clear * - hh;omega
  have f26 : 0 ≤ c := by clear * - cn;omega
  have f27 : 0 ≤ (-2)*((e+u)/2)+e+h+u+y := by clear * - yl;omega
  have f28 : 0 ≤ 1+(2)*((e+u)/2)+(-e)+(-u) := by clear * - yl;omega
  have f29 : (0 ≤ (-e)+g+(-2)*h+(-u)+(-y) ∨ 0 ≤ e+(-g)+u+y) := by clear * - rMinus;omega
  have f30 : 0 ≤ (-1)+(-30)*(a/2)+(-144)*D+(-70)*b+(-3)*c+(104)*e+(167)*g+(-452)*i+(-167)*k+(-248)*r+(503)*v+(83)*w+(-23)*y+(-69)*z := by clear * - bad g0;omega
  have f31 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f32 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f33 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f34 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f35 : (0 ≤ (-1)+(-((e+u)/4)) ∨ 0 ≤ ((e+u)/4)) := _p84x1_c0 _
  have f36 : (0 ≤ 1+(-z) ∨ 0 ≤ (-2)+z) := _p84x1_ck 1 (-2) _ rfl
  have f37 : (0 ≤ (-(z/64)) ∨ 0 ≤ (-1)+(z/64)) := _p84x1_c1 _
  have f38 : (0 ≤ (-4)+(-y) ∨ 0 ≤ 3+y) := _p84x1_ck (-4) 3 _ rfl
  have f39 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := _p84x1_c1 _
  exact certzhA (pZB 10 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL ((e+u)/2)) (pZB 4 (pZL ((r-e)/2)) (pZL ((e+u)/4))))) (pZB 7 (pZB 6 (pZL (u/2)) (pZL (z/64))) (pZB 8 (pZL a) (pZB 9 (pZL b) (pZL c))))) (pZB 15 (pZB 12 (pZB 11 (pZL e) (pZL g)) (pZB 13 (pZL h) (pZB 14 (pZL i) (pZL k)))) (pZB 18 (pZB 16 (pZL r) (pZB 17 (pZL u) (pZL v))) (pZB 19 (pZL w) (pZB 20 (pZL y) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩
 ·have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f3 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f4 : 0 ≤ i+k := by clear * - ki;omega
  have f5 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f6 : 0 ≤ a := by clear * - an;omega
  have f7 : 0 ≤ z := by clear * - zn;omega
  have f8 : 0 ≤ 1+D := by clear * - lo;omega
  have f9 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f10 : 0 ≤ (-64)+g := by clear * - ge gd;omega
  have f11 : 0 ≤ (-g)+r := by clear * - far;omega
  have f12 : 0 ≤ c := by clear * - cn;omega
  have f13 : 0 ≤ (-2)*((e+u)/2)+e+h+u+y := by clear * - yl;omega
  have f14 : 0 ≤ 1+(2)*((e+u)/2)+(-e)+(-u) := by clear * - yl;omega
  have f15 : (0 ≤ (-g) ∨ 0 ≤ g+(-4)*h) := by clear * - lower es;omega
  have f16 : 0 ≤ (-1)+(-30)*(a/2)+(-144)*D+(-70)*b+(-3)*c+(104)*e+(167)*g+(-452)*i+(-167)*k+(-248)*r+(503)*v+(83)*w+(-23)*y+(-69)*z := by clear * - bad ge;omega
  exact certzhB (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL ((e+u)/2)) (pZL a))) (pZB 6 (pZB 5 (pZL b) (pZL c)) (pZB 7 (pZL e) (pZL g)))) (pZB 12 (pZB 10 (pZB 9 (pZL h) (pZL i)) (pZB 11 (pZL k) (pZL r))) (pZB 14 (pZB 13 (pZL u) (pZL v)) (pZB 15 (pZL w) (pZB 16 (pZL y) (pZL z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩
 ·have ny:=ny0 (by omega) (by omega)
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 ≤ e := by clear * - en;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ r := by clear * - rn;omega
  have f9 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 ≤ a := by clear * - an;omega
  have f11 : 0 ≤ z := by clear * - zn;omega
  have f12 : 0 ≤ (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 ≤ k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f14 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f15 : 0 ≤ (-64)+g := by clear * - ge gd;omega
  have f16 : 0 ≤ (-z) := by clear * - zz;omega
  have f17 : 0 ≤ u := by clear * - near;omega
  have f18 : 0 ≤ (-u) := by clear * - near;omega
  have f19 : (0 ≤ (-a)+(-2)*g+n+r+w ∨ 0 ≤ (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f20 : (0 ≤ (-v) ∨ 0 ≤ (-2)+r) := by clear * - near ii iv vn;omega
  have f21 : 0 ≤ D+(-g)+i+r := by clear * - near;omega
  have f22 : 0 ≤ (-16)+h := by clear * - hh;omega
  have f23 : 0 ≤ c := by clear * - cn;omega
  have f24 : 0 ≤ (-2)*((n+e)/2)+e+h+y := by clear * - ny;omega
  have f25 : 0 ≤ 1+(2)*((n+e)/2)+(-e)+(-n) := by clear * - ny;omega
  have f26 : (0 ≤ (-e)+g+(-2)*h+(-u)+(-y) ∨ 0 ≤ e+(-g)+u+y) := by clear * - rMinus;omega
  have f27 : 0 ≤ (-1)+(-30)*(a/2)+(-144)*D+(-70)*b+(-3)*c+(104)*e+(167)*g+(-452)*i+(-167)*k+(-248)*r+(503)*v+(83)*w+(-23)*y+(-69)*z := by clear * - bad ge;omega
  have f28 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f29 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f30 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := _p84x1_c1 _
  have f31 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f32 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f33 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := _p84x1_c1 _
  exact certzhT (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL ((n+e)/2)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL a) (pZL b)) (pZB 7 (pZL c) (pZB 8 (pZL e) (pZL g))))) (pZB 14 (pZB 11 (pZB 10 (pZL h) (pZL i)) (pZB 12 (pZL k) (pZB 13 (pZL n) (pZL r)))) (pZB 16 (pZB 15 (pZL u) (pZL v)) (pZB 17 (pZL w) (pZB 18 (pZL y) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨f27,f28⟩⟩,⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩⟩
 ·have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ a := by clear * - an;omega
  have f10 : 0 ≤ z := by clear * - zn;omega
  have f11 : 0 ≤ (-64)*(g/64)+g := by clear * - gd;omega
  have f12 : 0 ≤ (64)*(g/64)+(-g) := by clear * - gd;omega
  have f13 : 0 ≤ (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 ≤ k+(-r)+(-u)+w+z := by clear * - ord;omega
  have f15 : 0 ≤ 1+D := by clear * - lo;omega
  have f16 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f17 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f18 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f19 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f20 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f21 : 0 ≤ (-64)+g := by clear * - ge gd;omega
  have f22 : 0 ≤ (-z) := by clear * - zz;omega
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;omega
  have f24 : 0 ≤ (-a)+(-2)*g+r+w := by clear * - high;omega
  have f25 : 0 ≤ a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f26 : 0 ≤ i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f27 : 0 ≤ 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f28 : 0 ≤ (-4)*((e+u)/4)+e+u := by clear * - tw4;omega
  have f29 : 0 ≤ 1+(4)*((e+u)/4)+(-e)+(-u) := by clear * - tw4;omega
  have f30 : 0 ≤ (-16)*(h/16)+h := by clear * - hs;omega
  have f31 : 0 ≤ (16)*(h/16)+(-h) := by clear * - hs;omega
  have f32 : 0 ≤ (-16)+h := by clear * - hh;omega
  have f33 : 0 ≤ c := by clear * - cn;omega
  have f34 : 0 ≤ c+(-g)+(4)*h := by clear * - cg es;omega
  have f35 : (0 ≤ (-g)+(4)*h ∨ (0 ≤ g+(-12)*h ∨ 0 ≤ c+(-g))) := by clear * - cd es;omega
  have f36 : 0 ≤ (-2)*((e+u)/2)+e+h+u+y := by clear * - yl;omega
  have f37 : 0 ≤ (-2)*((e+u)/2)+e+u := by clear * - yl;omega
  have f38 : 0 ≤ 1+(2)*((e+u)/2)+(-e)+(-u) := by clear * - yl;omega
  have f39 : (0 ≤ (-g) ∨ 0 ≤ g+(-4)*h) := by clear * - lower es;omega
  have f40 : (0 ≤ (-g)+(4)*h ∨ 0 ≤ g+(-8)*h) := by clear * - upper es;omega
  have f41 : (0 ≤ (-g)+(8)*h ∨ 0 ≤ g+(-12)*h) := by clear * - gt3 es;omega
  have f42 : (0 ≤ (-g)+(12)*h ∨ 0 ≤ g+(-16)*h) := by clear * - gt4 es;omega
  have f43 : (0 ≤ (-e)+g+(-2)*h+(-u)+(-y) ∨ 0 ≤ e+(-g)+u+y) := by clear * - rMinus;omega
  have f44 : (0 ≤ (-e)+g+(-u)+(-y) ∨ 0 ≤ e+(-g)+(-2)*h+u+y) := by clear * - roundG;omega
  have f45 : (0 ≤ (-e)+g+(2)*h+(-u)+(-y) ∨ 0 ≤ e+(-g)+(-4)*h+u+y) := by clear * - round2;omega
  have f46 : (0 ≤ (-e)+g+(4)*h+(-u)+(-y) ∨ 0 ≤ e+(-g)+(-6)*h+u+y) := by clear * - rPlus;omega
  have f47 : 0 ≤ (-1)+(-30)*(a/2)+(-144)*D+(-70)*b+(-3)*c+(104)*e+(167)*g+(-452)*i+(-167)*k+(-248)*r+(503)*v+(83)*w+(-23)*y+(-69)*z := by clear * - bad ge;omega
  have f48 : (0 ≤ (-D) ∨ 0 ≤ (-1)+D) := _p84x1_c1 _
  have f49 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f50 : (0 ≤ 40+(-k) ∨ 0 ≤ (-41)+k) := _p84x1_ck 40 (-41) _ rfl
  have f51 : (0 ≤ 21+(-((r-e)/2)) ∨ 0 ≤ (-22)+((r-e)/2)) := _p84x1_ck 21 (-22) _ rfl
  have f52 : (0 ≤ (-b) ∨ 0 ≤ (-1)+b) := _p84x1_c1 _
  have f53 : (0 ≤ 1+(-a) ∨ 0 ≤ (-2)+a) := _p84x1_ck 1 (-2) _ rfl
  have f54 : (0 ≤ 39+(-((e+u)/2)) ∨ 0 ≤ (-40)+((e+u)/2)) := _p84x1_ck 39 (-40) _ rfl
  have f55 : (0 ≤ 39+(-(u/2)) ∨ 0 ≤ (-40)+(u/2)) := _p84x1_ck 39 (-40) _ rfl
  have f56 : (0 ≤ 19+(-((e+u)/4)) ∨ 0 ≤ (-20)+((e+u)/4)) := _p84x1_ck 19 (-20) _ rfl
  have f57 : (0 ≤ 19+(-(u/4)) ∨ 0 ≤ (-20)+(u/4)) := _p84x1_ck 19 (-20) _ rfl
  have f58 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f59 : (0 ≤ 46+(-r) ∨ 0 ≤ (-47)+r) := _p84x1_ck 46 (-47) _ rfl
  have f60 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f61 : (0 ≤ (-16)+(-y) ∨ 0 ≤ 15+y) := _p84x1_ck (-16) 15 _ rfl
  have f62 : (0 ≤ 82+(-w) ∨ 0 ≤ (-83)+w) := _p84x1_ck 82 (-83) _ rfl
  have f63 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f64 : (0 ≤ 22+(-((r-e)/2)) ∨ 0 ≤ (-23)+((r-e)/2)) := _p84x1_ck 22 (-23) _ rfl
  have f65 : (0 ≤ 16+(-h) ∨ 0 ≤ (-17)+h) := _p84x1_ck 16 (-17) _ rfl
  have f66 : (0 ≤ 1+(-(g/64)) ∨ 0 ≤ (-2)+(g/64)) := _p84x1_ck 1 (-2) _ rfl
  have f67 : (0 ≤ (-33)+(-y) ∨ 0 ≤ 32+y) := _p84x1_ck (-33) 32 _ rfl
  have f68 : (0 ≤ (-2)+(24)*(g/64)+(-(u/2))+e+(-g)+u ∨ 0 ≤ 1+(-24)*(g/64)+(u/2)+(-e)+g+(-u)) := by clear * - ;omega
  have f69 : (0 ≤ 166+(-w) ∨ 0 ≤ (-167)+w) := _p84x1_ck 166 (-167) _ rfl
  have f70 : (0 ≤ 2+(-(h/16)) ∨ 0 ≤ (-3)+(h/16)) := _p84x1_ck 2 (-3) _ rfl
  have f71 : (0 ≤ 88+(-r) ∨ 0 ≤ (-89)+r) := _p84x1_ck 88 (-89) _ rfl
  have f72 : (0 ≤ 83+(-w) ∨ 0 ≤ (-84)+w) := _p84x1_ck 83 (-84) _ rfl
  have f73 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f74 : (0 ≤ 85+(-w) ∨ 0 ≤ (-86)+w) := _p84x1_ck 85 (-86) _ rfl
  have f75 : (0 ≤ (-2)+(-y) ∨ 0 ≤ 1+y) := _p84x1_ck (-2) 1 _ rfl
  have f76 : (0 ≤ 127+(-(u/2)) ∨ 0 ≤ (-128)+(u/2)) := _p84x1_ck 127 (-128) _ rfl
  have f77 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := _p84x1_c1 _
  have f78 : (0 ≤ 271+(-u) ∨ 0 ≤ (-272)+u) := _p84x1_ck 271 (-272) _ rfl
  have f79 : (0 ≤ 67+(-((r-e)/2)) ∨ 0 ≤ (-68)+((r-e)/2)) := _p84x1_ck 67 (-68) _ rfl
  have f80 : (0 ≤ 205+(-g) ∨ 0 ≤ (-206)+g) := _p84x1_ck 205 (-206) _ rfl
  have f81 : (0 ≤ 3+(-(g/64)) ∨ 0 ≤ (-4)+(g/64)) := _p84x1_ck 3 (-4) _ rfl
  have f82 : (0 ≤ 85+(-((e+u)/4)) ∨ 0 ≤ (-86)+((e+u)/4)) := _p84x1_ck 85 (-86) _ rfl
  have f83 : (0 ≤ 21+(-h) ∨ 0 ≤ (-22)+h) := _p84x1_ck 21 (-22) _ rfl
  have f84 : (0 ≤ 1+(-(h/16)) ∨ 0 ≤ (-2)+(h/16)) := _p84x1_ck 1 (-2) _ rfl
  have f85 : (0 ≤ 276+(-c) ∨ 0 ≤ (-277)+c) := _p84x1_ck 276 (-277) _ rfl
  have f86 : (0 ≤ (-8)+(-y) ∨ 0 ≤ 7+y) := _p84x1_ck (-8) 7 _ rfl
  have f87 : (0 ≤ 330+(-g) ∨ 0 ≤ (-331)+g) := _p84x1_ck 330 (-331) _ rfl
  have f88 : (0 ≤ 110+(-((r-e)/2)) ∨ 0 ≤ (-111)+((r-e)/2)) := _p84x1_ck 110 (-111) _ rfl
  have f89 : (0 ≤ 221+(-((e+u)/2)) ∨ 0 ≤ (-222)+((e+u)/2)) := _p84x1_ck 221 (-222) _ rfl
  have f90 : (0 ≤ 5+(-(g/64)) ∨ 0 ≤ (-6)+(g/64)) := _p84x1_ck 5 (-6) _ rfl
  have f91 : (0 ≤ 102+(-((r-e)/2)) ∨ 0 ≤ (-103)+((r-e)/2)) := _p84x1_ck 102 (-103) _ rfl
  have f92 : (0 ≤ 310+(-g) ∨ 0 ≤ (-311)+g) := _p84x1_ck 310 (-311) _ rfl
  have f93 : (0 ≤ 4+(-(g/64)) ∨ 0 ≤ (-5)+(g/64)) := _p84x1_ck 4 (-5) _ rfl
  have f94 : (0 ≤ 213+(-r) ∨ 0 ≤ (-214)+r) := _p84x1_ck 213 (-214) _ rfl
  have f95 : (0 ≤ 127+(-((r-e)/2)) ∨ 0 ≤ (-128)+((r-e)/2)) := _p84x1_ck 127 (-128) _ rfl
  have f96 : (0 ≤ 385+(-g) ∨ 0 ≤ (-386)+g) := _p84x1_ck 385 (-386) _ rfl
  have f97 : (0 ≤ 128+(-((e+u)/4)) ∨ 0 ≤ (-129)+((e+u)/4)) := _p84x1_ck 128 (-129) _ rfl
  have f98 : (0 ≤ 6+(-(g/64)) ∨ 0 ≤ (-7)+(g/64)) := _p84x1_ck 6 (-7) _ rfl
  have f99 : (0 ≤ (-31)+(-y) ∨ 0 ≤ 30+y) := _p84x1_ck (-31) 30 _ rfl
  have f100 : (0 ≤ 221+(-((r-e)/2)) ∨ 0 ≤ (-222)+((r-e)/2)) := _p84x1_ck 221 (-222) _ rfl
  have f101 : (0 ≤ 667+(-g) ∨ 0 ≤ (-668)+g) := _p84x1_ck 667 (-668) _ rfl
  have f102 : (0 ≤ 10+(-(g/64)) ∨ 0 ≤ (-11)+(g/64)) := _p84x1_ck 10 (-11) _ rfl
  have f103 : (0 ≤ 85+(-r) ∨ 0 ≤ (-86)+r) := _p84x1_ck 85 (-86) _ rfl
  have f104 : (0 ≤ 42+(-((e+u)/4)) ∨ 0 ≤ (-43)+((e+u)/4)) := _p84x1_ck 42 (-43) _ rfl
  have f105 : (0 ≤ (-21)+(-y) ∨ 0 ≤ 20+y) := _p84x1_ck (-21) 20 _ rfl
  have f106 : (0 ≤ 169+(-(u/2)) ∨ 0 ≤ (-170)+(u/2)) := _p84x1_ck 169 (-170) _ rfl
  have f107 : (0 ≤ 85+(-((r-e)/2)) ∨ 0 ≤ (-86)+((r-e)/2)) := _p84x1_ck 85 (-86) _ rfl
  have f108 : (0 ≤ 172+(-k) ∨ 0 ≤ (-173)+k) := _p84x1_ck 172 (-173) _ rfl
  have f109 : (0 ≤ 3+(-(h/16)) ∨ 0 ≤ (-4)+(h/16)) := _p84x1_ck 3 (-4) _ rfl
  have f110 : (0 ≤ (-42)+(-y) ∨ 0 ≤ 41+y) := _p84x1_ck (-42) 41 _ rfl
  have f111 : (0 ≤ 342+(-k) ∨ 0 ≤ (-343)+k) := _p84x1_ck 342 (-343) _ rfl
  have f112 : (0 ≤ 170+(-((r-e)/2)) ∨ 0 ≤ (-171)+((r-e)/2)) := _p84x1_ck 170 (-171) _ rfl
  have f113 : (0 ≤ 341+(-(u/2)) ∨ 0 ≤ (-342)+(u/2)) := _p84x1_ck 341 (-342) _ rfl
  have f114 : (0 ≤ 512+(-c) ∨ 0 ≤ (-513)+c) := _p84x1_ck 512 (-513) _ rfl
  have f115 : (0 ≤ 512+(-g) ∨ 0 ≤ (-513)+g) := _p84x1_ck 512 (-513) _ rfl
  have f116 : (0 ≤ 341+(-((e+u)/2)) ∨ 0 ≤ (-342)+((e+u)/2)) := _p84x1_ck 341 (-342) _ rfl
  have f117 : (0 ≤ 64+(-h) ∨ 0 ≤ (-65)+h) := _p84x1_ck 64 (-65) _ rfl
  have f118 : (0 ≤ 172+(-((r-e)/2)) ∨ 0 ≤ (-173)+((r-e)/2)) := _p84x1_ck 172 (-173) _ rfl
  have f119 : (0 ≤ 8+(-(g/64)) ∨ 0 ≤ (-9)+(g/64)) := _p84x1_ck 8 (-9) _ rfl
  have f120 : (0 ≤ 4+(-(h/16)) ∨ 0 ≤ (-5)+(h/16)) := _p84x1_ck 4 (-5) _ rfl
  have f121 : (0 ≤ 3+(10)*(h/16)+g+(2)*h+(-2)*r+(2)*v ∨ 0 ≤ (-4)+(-10)*(h/16)+(-g)+(-2)*h+(2)*r+(-2)*v) := by clear * - ;omega
  have f122 : (0 ≤ 468+(-(u/2)) ∨ 0 ≤ (-469)+(u/2)) := _p84x1_ck 468 (-469) _ rfl
  have f123 : (0 ≤ 939+(-w) ∨ 0 ≤ (-940)+w) := _p84x1_ck 939 (-940) _ rfl
  have f124 : (0 ≤ 705+(-g) ∨ 0 ≤ (-706)+g) := _p84x1_ck 705 (-706) _ rfl
  have f125 : (0 ≤ 88+(-h) ∨ 0 ≤ (-89)+h) := _p84x1_ck 88 (-89) _ rfl
  have f126 : (0 ≤ 5+(-(h/16)) ∨ 0 ≤ (-6)+(h/16)) := _p84x1_ck 5 (-6) _ rfl
  have f127 : (0 ≤ 255+(-(u/4)) ∨ 0 ≤ (-256)+(u/4)) := _p84x1_ck 255 (-256) _ rfl
  have f128 : (0 ≤ (-1)+(-((e+u)/2))+b+(-i)+(-k)+u+(2)*v ∨ 0 ≤ ((e+u)/2)+(-b)+i+k+(-u)+(-2)*v) := by clear * - ;omega
  have f129 : (0 ≤ (-1)+(2)*(u/4)+(-(u/2)) ∨ 0 ≤ (-2)*(u/4)+(u/2)) := by clear * - ;omega
  have f130 : (0 ≤ 512+(-((e+u)/2)) ∨ 0 ≤ (-513)+((e+u)/2)) := _p84x1_ck 512 (-513) _ rfl
  have f131 : (0 ≤ 256+(-((e+u)/4)) ∨ 0 ≤ (-257)+((e+u)/4)) := _p84x1_ck 256 (-257) _ rfl
  have f132 : (0 ≤ (-1)+((e+u)/4)+(-(u/4)) ∨ 0 ≤ (-((e+u)/4))+(u/4)) := by clear * - ;omega
  have f133 : (0 ≤ 96+(-h) ∨ 0 ≤ (-97)+h) := _p84x1_ck 96 (-97) _ rfl
  have f134 : (0 ≤ 6+(-(h/16)) ∨ 0 ≤ (-7)+(h/16)) := _p84x1_ck 6 (-7) _ rfl
  have f135 : (0 ≤ 597+(-k) ∨ 0 ≤ (-598)+k) := _p84x1_ck 597 (-598) _ rfl
  have f136 : (0 ≤ 1195+(-u) ∨ 0 ≤ (-1196)+u) := _p84x1_ck 1195 (-1196) _ rfl
  have f137 : (0 ≤ 597+(-D)+(u/2)+(-u) ∨ 0 ≤ (-598)+D+(-(u/2))+u) := by clear * - ;omega
  have f138 : (0 ≤ 14+(-(g/64)) ∨ 0 ≤ (-15)+(g/64)) := _p84x1_ck 14 (-15) _ rfl
  have f139 : (0 ≤ 7+(-(h/16)) ∨ 0 ≤ (-8)+(h/16)) := _p84x1_ck 7 (-8) _ rfl
  have f140 : (0 ≤ 682+(-((e+u)/2)) ∨ 0 ≤ (-683)+((e+u)/2)) := _p84x1_ck 682 (-683) _ rfl
  have f141 : (0 ≤ 341+(-((e+u)/4)) ∨ 0 ≤ (-342)+((e+u)/4)) := _p84x1_ck 341 (-342) _ rfl
  have f142 : (0 ≤ 342+(-((r-e)/2)) ∨ 0 ≤ (-343)+((r-e)/2)) := _p84x1_ck 342 (-343) _ rfl
  have f143 : (0 ≤ 342+(-((e+u)/4)) ∨ 0 ≤ (-343)+((e+u)/4)) := _p84x1_ck 342 (-343) _ rfl
  have f144 : (0 ≤ (u/2)+b+(-i)+(-k)+(2)*v ∨ 0 ≤ (-1)+(-(u/2))+(-b)+i+k+(-2)*v) := by clear * - ;omega
  have f145 : (0 ≤ 851+(-u) ∨ 0 ≤ (-852)+u) := _p84x1_ck 851 (-852) _ rfl
  have f146 : (0 ≤ 425+(-(u/2)) ∨ 0 ≤ (-426)+(u/2)) := _p84x1_ck 425 (-426) _ rfl
  have f147 : (0 ≤ 212+(-(u/4)) ∨ 0 ≤ (-213)+(u/4)) := _p84x1_ck 212 (-213) _ rfl
  have f148 : (0 ≤ 510+(-(u/2)) ∨ 0 ≤ (-511)+(u/2)) := _p84x1_ck 510 (-511) _ rfl
  have f149 : (0 ≤ 1023+(-w) ∨ 0 ≤ (-1024)+w) := _p84x1_ck 1023 (-1024) _ rfl
  have f150 : (0 ≤ 298+(-((r-e)/2)) ∨ 0 ≤ (-299)+((r-e)/2)) := _p84x1_ck 298 (-299) _ rfl
  have f151 : (0 ≤ 1024+(-c) ∨ 0 ≤ (-1025)+c) := _p84x1_ck 1024 (-1025) _ rfl
  have f152 : (0 ≤ 1024+(-g) ∨ 0 ≤ (-1025)+g) := _p84x1_ck 1024 (-1025) _ rfl
  have f153 : (0 ≤ 1366+(-w) ∨ 0 ≤ (-1367)+w) := _p84x1_ck 1366 (-1367) _ rfl
  have f154 : (0 ≤ 128+(-h) ∨ 0 ≤ (-129)+h) := _p84x1_ck 128 (-129) _ rfl
  have f155 : (0 ≤ 343+(-(u/4)) ∨ 0 ≤ (-344)+(u/4)) := _p84x1_ck 343 (-344) _ rfl
  have f156 : (0 ≤ 1377+(-w) ∨ 0 ≤ (-1378)+w) := _p84x1_ck 1377 (-1378) _ rfl
  have f157 : (0 ≤ 129+(-h) ∨ 0 ≤ (-130)+h) := _p84x1_ck 129 (-130) _ rfl
  have f158 : (0 ≤ 113+(g/64)+(-h) ∨ 0 ≤ (-114)+(-(g/64))+h) := by clear * - ;omega
  have f159 : (0 ≤ 693+(-(u/2)) ∨ 0 ≤ (-694)+(u/2)) := _p84x1_ck 693 (-694) _ rfl
  have f160 : (0 ≤ 346+((e+u)/4)+(-(u/2)) ∨ 0 ≤ (-347)+(-((e+u)/4))+(u/2)) := by clear * - ;omega
  have f161 : (0 ≤ 1042+(-c) ∨ 0 ≤ (-1043)+c) := _p84x1_ck 1042 (-1043) _ rfl
  have f162 : (0 ≤ 1042+(-g) ∨ 0 ≤ (-1043)+g) := _p84x1_ck 1042 (-1043) _ rfl
  have f163 : (0 ≤ 16+(-(g/64)) ∨ 0 ≤ (-17)+(g/64)) := _p84x1_ck 16 (-17) _ rfl
  have f164 : (0 ≤ 8+(15)*(h/16)+(-h) ∨ 0 ≤ (-9)+(-15)*(h/16)+h) := by clear * - ;omega
  have f165 : (0 ≤ 384+(-((e+u)/4)) ∨ 0 ≤ (-385)+((e+u)/4)) := _p84x1_ck 384 (-385) _ rfl
  have f166 : (0 ≤ (-97)+(-y) ∨ 0 ≤ 96+y) := _p84x1_ck (-97) 96 _ rfl
  have f167 : (0 ≤ 1153+(-c) ∨ 0 ≤ (-1154)+c) := _p84x1_ck 1153 (-1154) _ rfl
  have f168 : (0 ≤ 1153+(-g) ∨ 0 ≤ (-1154)+g) := _p84x1_ck 1153 (-1154) _ rfl
  have f169 : (0 ≤ 385+(-((r-e)/2))+(-e)+(-i) ∨ 0 ≤ (-386)+((r-e)/2)+e+i) := by clear * - ;omega
  have f170 : (0 ≤ 144+(-h) ∨ 0 ≤ (-145)+h) := _p84x1_ck 144 (-145) _ rfl
  have f171 : (0 ≤ 9+(-(h/16)) ∨ 0 ≤ (-10)+(h/16)) := _p84x1_ck 9 (-10) _ rfl
  have f172 : (0 ≤ 3+(5)*(h/16)+(5)*h+(-r)+v ∨ 0 ≤ (-4)+(-5)*(h/16)+(-5)*h+r+(-v)) := by clear * - ;omega
  have f173 : (0 ≤ 42+(-((r-e)/2)) ∨ 0 ≤ (-43)+((r-e)/2)) := _p84x1_ck 42 (-43) _ rfl
  have f174 : (0 ≤ 255+(-((r-e)/2)) ∨ 0 ≤ (-256)+((r-e)/2)) := _p84x1_ck 255 (-256) _ rfl
  have f175 : (0 ≤ 2+(-((r-e)/2))+(5)*(h/16)+g+(5)*h+(-2)*r+(3)*v ∨ 0 ≤ (-3)+((r-e)/2)+(-5)*(h/16)+(-g)+(-5)*h+(2)*r+(-3)*v) := by clear * - ;omega
  exact certzhL (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/64)) (pZB 4 (pZL ((e+u)/2)) (pZL ((r-e)/2))))) (pZB 8 (pZB 6 (pZL (h/16)) (pZB 7 (pZL ((e+u)/4)) (pZL (u/4)))) (pZB 9 (pZL (u/2)) (pZB 10 (pZL a) (pZL b))))) (pZB 17 (pZB 14 (pZB 12 (pZL c) (pZB 13 (pZL e) (pZL g))) (pZB 15 (pZL h) (pZB 16 (pZL i) (pZL k)))) (pZB 20 (pZB 18 (pZL r) (pZB 19 (pZL u) (pZL v))) (pZB 21 (pZL w) (pZB 22 (pZL y) (pZL z)))))) ⟨⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩,⟨⟨⟨f33,f34⟩,⟨f35,⟨f36,f37⟩⟩⟩,⟨⟨f38,⟨f39,f40⟩⟩,⟨f41,⟨f42,f43⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f44,f45⟩,⟨f46,⟨f47,f48⟩⟩⟩,⟨⟨f49,⟨f50,f51⟩⟩,⟨f52,⟨f53,f54⟩⟩⟩⟩,⟨⟨⟨f55,f56⟩,⟨f57,⟨f58,f59⟩⟩⟩,⟨⟨f60,⟨f61,f62⟩⟩,⟨f63,⟨f64,f65⟩⟩⟩⟩⟩,⟨⟨⟨⟨f66,f67⟩,⟨f68,⟨f69,f70⟩⟩⟩,⟨⟨f71,⟨f72,f73⟩⟩,⟨f74,⟨f75,f76⟩⟩⟩⟩,⟨⟨⟨f77,f78⟩,⟨f79,⟨f80,f81⟩⟩⟩,⟨⟨f82,⟨f83,f84⟩⟩,⟨f85,⟨f86,f87⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨f88,f89⟩,⟨f90,⟨f91,f92⟩⟩⟩,⟨⟨f93,⟨f94,f95⟩⟩,⟨f96,⟨f97,f98⟩⟩⟩⟩,⟨⟨⟨f99,f100⟩,⟨f101,⟨f102,f103⟩⟩⟩,⟨⟨f104,⟨f105,f106⟩⟩,⟨f107,⟨f108,f109⟩⟩⟩⟩⟩,⟨⟨⟨⟨f110,f111⟩,⟨f112,⟨f113,f114⟩⟩⟩,⟨⟨f115,⟨f116,f117⟩⟩,⟨f118,⟨f119,f120⟩⟩⟩⟩,⟨⟨⟨f121,f122⟩,⟨f123,⟨f124,f125⟩⟩⟩,⟨⟨f126,⟨f127,f128⟩⟩,⟨f129,⟨f130,f131⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f132,f133⟩,⟨f134,⟨f135,f136⟩⟩⟩,⟨⟨f137,⟨f138,f139⟩⟩,⟨f140,⟨f141,f142⟩⟩⟩⟩,⟨⟨⟨f143,f144⟩,⟨f145,⟨f146,f147⟩⟩⟩,⟨⟨f148,⟨f149,f150⟩⟩,⟨f151,⟨f152,f153⟩⟩⟩⟩⟩,⟨⟨⟨⟨f154,f155⟩,⟨f156,⟨f157,f158⟩⟩⟩,⟨⟨f159,⟨f160,f161⟩⟩,⟨f162,⟨f163,f164⟩⟩⟩⟩,⟨⟨⟨f165,f166⟩,⟨f167,⟨f168,f169⟩⟩⟩,⟨⟨f170,⟨f171,f172⟩⟩,⟨f173,⟨f174,f175⟩⟩⟩⟩⟩⟩⟩⟩
private def tblu3aA:=(pZB 31 (pZB 15 (pZB 7 (pZB 3 (pZB 1 nPAP (pZB 2 nPAC (pZL (pZQ (pZA nPV nPC))))) (pZB 5 (pZB 4 nPAg (pZL (pZQ (pZA (pZA nPL nPF) nPm)))) (pZB 6 nPAA (pZL (pZQ nPCL))))) (pZB 11 (pZB 9 (pZB 8 (pZL (pZQ (pZA (pZA nP0 nPd) nPP))) (pZL (pZQ (pZA (pZA nP6 nPQ) nPJ)))) (pZB 10 nPAO (pZL (pZQ (pZA nPC nPD))))) (pZB 13 (pZB 12 (pZL (pZQ (pZA (pZA nPE4 nPBr) nPc))) nP9) (pZB 14 nPB1 nPE5)))) (pZB 23 (pZB 19 (pZB 17 (pZB 16 (pZL (pZQ (pZA (pZC (-8) 8) nPg))) (pZL (pZQ (pZA (pZC (8) 8) nPh)))) (pZB 18 (pZL (pZQ (pZA (pZA (pZA (pZA nPI nPP) nPBc) nPc) nPh))) (pZL (pZQ (pZA (pZA (pZA (pZA nPD nPJ) nPB2) nPi) nPg))))) (pZB 21 (pZB 20 nPA0 (pZL (pZQ (pZA (pZA nPr nPAX) nPO)))) (pZB 22 (pZL (pZQ (pZA nPAX nPO))) (pZL (pZQ (pZA nPDx nPN)))))) (pZB 27 (pZB 25 (pZB 24 nPDp (pZL (pZQ (pZA (pZA nPj nPBu) nPN)))) (pZB 26 nPBR (pZL (pZO (pZQ (pZA (pZA (pZA nPX nPBn) nPD) nPBd)) (pZQ (pZA (pZA nPBQ nPJ) nPBd)))))) (pZB 29 (pZB 28 (pZL (pZO (pZQ (pZA (pZA nPAb nPP) nPCy)) (pZQ (pZA (pZA (pZA nPCz nPC) nPP) nPc)))) nPAN) (pZB 30 (pZL nPBz) (pZL (pZO nPBb (pZQ nPC0)))))))) (pZB 47 (pZB 39 (pZB 35 (pZB 33 (pZB 32 (pZL (pZO nPBb (pZQ nPc))) (pZL (pZQ (pZA (pZA nPA7 nPQ) nPN)))) (pZB 34 (pZL (pZQ (pZA (pZA nPC1 nPd) nPO))) (pZL (pZQ (pZA nPe nPH))))) (pZB 37 (pZB 36 (pZL (pZQ (pZA (pZA (pZA nPA7 nPQ) nPH) nPN))) (pZL (pZQ (pZA nPe nPA)))) (pZB 38 (pZL (pZO (pZQ (pZA (pZA nPB nPBt) nPO)) (pZQ nPA))) (pZL (pZO (pZQ (pZA (pZA nPe nPBu) nPN)) (pZQ (pZA nPL nPA))))))) (pZB 43 (pZB 41 (pZB 40 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDy (pZC (-736) 3)) (pZC (243) 10)) (pZC (236) 11)) (pZC (168) 12)) (pZC (-162) 13)) (pZC (-852) 14)) (pZC (-287) 15)) (pZC (-217) 16)) (pZC (-35) 17)) (pZC (597) 19)) (pZC (143) 20)) (pZC (-54) 21)))) nPAT) (pZB 42 nPAd (pZL nPDz))) (pZB 45 (pZB 44 nPAo (pZL nPD0)) (pZB 46 nPq nPB3)))) (pZB 55 (pZB 51 (pZB 49 (pZB 48 nPBS (pZL nPD3)) (pZB 50 (pZL (pZO (pZQ (pZA (pZA (pZA nPCn nPBo) nPN) nPg)) (pZQ (pZA (pZA (pZA nPb nPCN) nPO) nPh)))) nPA6)) (pZB 53 (pZB 52 (pZL nPCt) nPE6) (pZB 54 (pZL (pZO (pZQ (pZA nPB nPc)) (pZQ nPi))) nPBx))) (pZB 59 (pZB 57 (pZB 56 nPB4 nPAU) (pZB 58 nPCQ nPBD)) (pZB 61 (pZB 60 (pZL nPC3) (pZL (pZO (pZQ (pZA (pZK 10) nPh)) (pZQ (pZA nPB0 nPg))))) (pZB 62 (pZL nPC4) nPAe))))))
private def bKC:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 15 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 2
private theorem certu3aA (c:Int.Internal.Linear.Context) (h:present c tblu3aA) : False :=
 sumFalse c tblu3aA
  (WD 40 (jI 132484 0xf80046) (WD 41 (WD 37 (bKC 0x2a62b579e5622a1f203b313f710f2c834594540fbc04f21b80828ac6b6c02c29046912a940d80182392120e7f827d1c0102908079eb60e8db5fc97c90986dfcc043ae02871451905836d8a1db9678359ba0a8a2fc0e88005a12444438d7f293a4130dbf952c0010b5c1430914705053c3773d9c06b33a06a504c46fc100b4a4909071b1e027d1421de41225bf600250888914e9b14598b6061c6fb475966841005f0018939211cfab6085d09414206be2121b7e4d8c0005421221ca90a74d980484907eb2790660800a424908a7dcd8abaf85850d7e42636fec025431229bdd8a7804fb3875c921d8c8fae9b218b7002d2724241f81e34375022a1f274627e96160110f2ce838c03ef013c86e00105158d6d961e278d00c39c90927e42348790048d1c06be2121b7e4ebc0005421221ca90a74d98cd488f4bace0290922211fa7618310e4410c070040587050fe1436255006fa980ecc4fd2c2c443cb20d1608d03ef013c86e020c6b6cb0f93c600608e48473fa101e843c081e032e78fa0a75c08c1ca00c29120b1de002042fda301082801856241838d6dc7b2d7c848dbf60054224472a453b598d98a3d4aa6ec0a3d2645e4330400a41c988a73fc13e8e008148403cedab3c7c747a1256fc8f70c4d005424891ad87de5380468f691ebd0013f594a97c8cb5802d0524231dd1e8495bf23dc3134015092249522484ab4d6c0368f691ebd0015e0af2364005a0a484538e8f2122b7e23dc1898930002a112234a909564d6f23d923d3d0011d24485d790d9000b41c989673fc13e8e008148403cf59e3e3a3d092b7e47b8626802a12448d6c3ef29c02347b48f5e8009faca54be465ac0168292118ee8f2122b7e23dc1899002a112224a9048229c75991ec91e9e8009fd67e4364002d0724231fa3c848adf88f706260ebc001508911a548a71d6647b247a7a18d07ad3c86c8005a0e4c4639fe09f470040a4201e7416905c818029ed0e1d2105c118010121c1238c0a748023a1610a520180201c58367696ae634838b00202c201c79959d144fc516e8020794c6847dca8b3516d4362516b2dc4b5a961888c29509036006a8e444639fe09f470040a4201e7a2de01d50080a2d979446845b4a8b0113f61b1145a889016e25ad4b0c44614a8440d801ca392130e82d20b9030053eb5810ef16ff8d8fd0072a1e245d4dc8b7c204e0d8fab3e3b1d1d204a905dc7d7cd768ec4001ab392134f6ae634838b00202c201c79979e2383c018560c0d3e05168246df8d8e800284c8929d9b1ab31d8343a7ed3ac99a90805f001483910f4f8b266d0e97048adf86c74001426448ba44866c6acc760c874122f58a549f2196b002d0724211c51a011f039c811895040184e2c1a3a540858fbc35a80936f8d8d0000a1611429f3628b308f27dca1d5f7879198000a01c988a7c005ddb271b7f8d8fa030287b8b4211a4636c7a2cf97412ee943b8460254b2eec17694d980188394140e409c240018608c0040b120a9cd8fe0278adff601c0d8f9a1e245d4dc8b7c6b3e3b1cc87786f812a41771f5f35da3b100072ce484e3a0b482e40c014f3fc13e8e008148403ce57) (bKC 0x1e5ac55b5547c4c6dfc6bc802343222928010ec53c023b5c11e06b674275c60a2fc17eb002d2722211db098dbf8d7900468644528285f03e02a066b823c0d6ce849b1bf0527400b49c887e7271b7f8d7c8031a1c88b282c39a0a7c4a066bc11f035d9d14ebcdf9149d8018a39110ce8c6cd76138dbfc6c7d006343911694fb363d59e2168e6a287732a1e6a03c9aec29b300314726261cb0acebec262b7f6011a19114f6214f009f670eb975c4d62323eb91eecec860e600624e484839fe09f470040a4201e768390310813a14c0080b0e0a1c6053a4011d0b0852900c0100e2c1b3a0b482e40c014fb55b9283b2436fc9b18001286510d8014f92ceba848e8002362090c63900a32480787bdaf9246dfa6c6001286a23600a7809e59dea64740046c424631ca830028c7221f1f1546ce8f2122b7e23dc1899001a122234a909564d6f23d923d3d0c927825e4364002d0724221fa3c848adf88f706260ebc000d09111a548a71d6647b247a7a18d07ad3c86c8005a0e4c4638a2f674627e28ae8108f2d6838c03efca2b44370008a2e4cb246b6ca2e1b989549e3400c39c989876870e9082e08c008090e091cfd1088408c081429801016281839fe09f470040a4201e7416905c818029e23)) (bKC 0x315aad29e4c076627e486e611e5a068b28a81f780ae102143235b60161482348954a06c00c11c908a7a8db25087e9848dbf1ae1662003424446c0436d2876b595a13f19a1bf25e8f3800a41c98847f88b805fbe204c6dfc23b8b3880468624548287c0540b1d235b3a06f8cfc149d002d2724231c6bf021c4c6dfc9678bd001128748a1ae44160f84d000476b6e8123b2bc9f8293a005a0e48493e0127504c6dfc6bc2ce14b0008d0c88a7050a78ddd5ae46b6741a942626fc2016939210cfba1757460d6c82436fc35c1660050000684444395214e76b123d2e83f593c833040052124c483ec168047b80986dfc6ce075f00086862228e54c29e14734d65eb93ca174700169490108f605a059402384c0d616fe6ce0ebe0023432229ca98a78a38043ba3aeba794805a4e40433de788e0f0061583034ff22e67d02ca80986dfc1160b3821dc0021a1848a49530a7851c5229cd62747243b4f28805a524c4c39ee281fb70230728030a4482c7145ece8c4fc515c10dc8211e5ad071807df9456c01145c99648d6d945c37312a93c680187393130ef2e36bc4543e4076627e486e621e59068b28a81f780ae105158d6d80585208d2255281b00304724241df3a3c8f78124b7ed9900247b2849121ad83ef29c02b11ebd0013f59254be452d600c414908e74dbcec780e989fb0d9008f621e52342fd833e12eed86011bb0536004cc1008e1636d0018a292130fb1f5e22a1f203b313f2437310f2c834594540fbc0570828ac6b6c02c29046912a940d80182392120ee8f23de0492dfb6640091eca124486b60fbca700ac47af4004fd64952f914b580310524239ce89dafc0261b7f1b3840216b82861228a54c2b00a78588835afae3f2859bc005a52444539a5cad26be0246df9b310016b0a1122343a29c02bc612b1a376ac12850d494080a41c988c798a2f54578074513f30d88040f298d08fba14574002a2c72c16b4e8b00dc44614a8481b00354726269ca2f54578074513f30d88040515979446847dc02b8005458e582d69d1601b888c29509036006a8e4c503d46da23dc1236fcd98498001508911ca909b4c7006f355490123f2174600520e403c3dcbc945af9246df92ce1798008a1988fc030e5b008e91091642d99f8364a710028c724211c59266fc747c0244b7e56620013a38508888c9520c224982023f44736c493ba13c880624e484a3e36208a80202c201c7b9a0e895afc0261b7f1b38158c00216b82861228e54c29e16220d6aac00fc3f2859bc005a5248493de4a8b5f21236fcd9828300054224475814e26e011d28a00da4fad22051c80148392108eb2a66fe3a3f009896fe5670ebc00113a3c286222992a614f1980023f4639bb2382eba3ca40354726281f1b1045401016100e38a2f674627e28ae086e4110f2ce838c03efca2b6008a2e4cb246b6ca2e1b989549e3400c39c989873fc13e8e008148403ce82d20b9030053da1c3a420b823002024382471814e9004742c214a403004038b06ce43)))
  h (by decide +kernel)
private def tblu3aB:=(pZB 30 (pZB 15 (pZB 7 (pZB 3 (pZB 1 nPAB (pZB 2 nP9 nPE7)) (pZB 5 (pZB 4 nPBX nPE8) (pZB 6 nPCD nPE9))) (pZB 11 (pZB 9 (pZB 8 nPFA nPDX) nPFC) (pZB 13 (pZB 12 nPBL nPC5) (pZB 14 nPC6 nPFD)))) (pZB 22 (pZB 18 (pZB 16 nPFE (pZB 17 nPA0 nPFF)) (pZB 20 (pZB 19 nPFG nPC7) (pZB 21 nPFH nPFI))) (pZB 26 (pZB 24 (pZB 23 nPBR nPC8) (pZB 25 nPB6 (pZL (pZQ nPc)))) (pZB 28 (pZB 27 nPFJ (pZL (pZQ (pZA nPd nPD)))) (pZB 29 (pZL (pZO (pZQ (pZA (pZA nPAY nPD) nPo)) (pZQ (pZA (pZA nPAY nPA) nPD)))) (pZL (pZQ (pZA (pZA nPA nPBQ) nPm)))))))) (pZB 45 (pZB 37 (pZB 33 (pZB 31 nPFK (pZB 32 (pZL (pZQ nPFL)) nPFM)) (pZB 35 (pZB 34 (pZL (pZQ nPFN)) nPFO) (pZB 36 (pZL nPFP) (pZL nPFQ)))) (pZB 41 (pZB 39 (pZB 38 nPBI nPq) (pZB 40 (pZL (pZO (pZQ (pZA nPx nPm)) (pZQ (pZA nPv nPo)))) (pZL nPD4))) (pZB 43 (pZB 42 nPBH (pZL nPFR)) (pZB 44 nPAU nPAd)))) (pZB 53 (pZB 49 (pZB 47 (pZB 46 (pZL (pZO (pZQ (pZA (pZA (pZA nPL nPZ) nPf) nPG)) (pZQ (pZA (pZA (pZA nPT nPU) nPk) nPH)))) (pZL (pZO nPC9 (pZQ nPP)))) (pZB 48 (pZL nPC3) nPBD)) (pZB 51 (pZB 50 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPCq nPR) nPE) nPF) nPI) nPAs)) (pZQ (pZA (pZA (pZA (pZA (pZA nPD5 nPX) nPA) nPC) nPD) nPBO)))) nPBe) (pZB 52 (pZL nPFS) (pZL nPFT)))) (pZB 57 (pZB 55 (pZB 54 (pZL (pZO (pZQ (pZA (pZA (pZA nPB nPAZ) nPk) nPH)) (pZQ (pZA (pZA nPBf nPf) nPG)))) (pZL (pZO (pZQ (pZA (pZA (pZA nPAJ nPBf) nPf) nPG)) (pZQ (pZA (pZA (pZA (pZA nPB nPr) nPAZ) nPk) nPH))))) (pZB 56 nPCR nPAu)) (pZB 59 (pZB 58 (pZL (pZO (pZQ (pZA (pZA (pZA nPj nPW) nPV) nPO)) (pZQ (pZA (pZA (pZA nPu nPb) nPM) nPN)))) (pZL nPD6)) (pZB 60 (pZL nPD7) (pZL (pZO (pZQ (pZA (pZA nP1 nPW) nPD)) (pZQ (pZA (pZA nPw nPb) nPI))))))))))
private def bKD:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem certu3aB (c:Int.Internal.Linear.Context) (h:present c tblu3aB) : False :=
 sumFalse c tblu3aB
  (WD 28 (WD 37 (WD 38 (WS 13 3 0x413104c814) (WD 39 (jI 1340303 0x36104c0c68022a1cc536c65694df16feacf56c758a3d011f4a8) (WD 40 (WD 41 (jI 1336211 0x2cb8b40cf824090004a1988fc55bed6592ce4b28b44e893a256353a8988) (WD 42 (jI 1205138 0x10c8b3d12048002a19892650b0462b88b7e2ce4b3369ba36cb4988) (WD 43 (bKD 0xb059c4060990a864458d880c517a2df011c5b235947718e685002427201c3ed5cc11a346bc20c28460b240080b0c093f168d542e1220040b0806be34614455404c814300fdb1018a2f45bf56742d91aca3b8c7342801213900e1fb08ec4e934477a3d0aaf34b8f91144061236f6aa1052b507da3a3578fd00a08958acb8f9160c29a006a8e50557e4880800102c201af211a0d4824028f1a31c034403f03b280f2d93517011a88ec44fd43700444c8a0935bc4aa5e3400b19c8884fd919ce94e33c8886fea091000a85aca01602b0bac2de71924608b4e36a8c6450202d2726233f2400c400816100d7eaa170910020584035e8352119048051fef9f04c744c4d75414cc02012281b7c54a0900102c201af29074c70020585039f08d05c035c47792224db06b657c4243c80006859e412a596f823b96631c05a38865ecd4e005a0e4c467de11de3e89c5c1ad95f1090f20001a1023baf20952cb7ed98c70168e2197b35380168393119f8324f197401d812a8209e58868811a8b80468c4f8093844faa1b8018a089adc80b1a48886fcda1ad88ef9f44e2e97c42440068408eebc8254b2dfb6631c05a38865e9e42982005a0e4c457c68d1a34680c132050d08b1b1018a2f45bf56742d91aca3b8c7342801213900d5fb1ca953edc08708492295c840184e341d7e4880800102c201afd542e1220040b0806bd06a42320900a3c54a0900102c201af29074c70020585039f08d05c035c8f7807fdd23bb90483c80002a1111011eceb44f204a90e82b7aacc23c22d5eeb69400624e4c4b79837840844180202c3024f6084d01510040585041e3d) (bKD 0x2c16785a60009818d00454398a8d8d97b16fc047b63ac51ec5a7bc400a39c8078fbdaa85c24400816100d7dac1e0c0f0d01800816140f7f4d1adc8efcbe2122003420445f44f285bf6cc6380b4710cbc49b42549f2196b002d0726223c8ed56e9c09f348a10815040184e341d7a3b923004f6a868c5aac1d09500087ca0685b6a44fb350a1b8000a245403ad18e8d05278c00b49ca8a0fe9cb80d2839ffbbbdee7284310202001039484ae1da05397c3bd2706177832c82ec0f7811c8c56c800d52498a4f2684145e16dfec403b012a8411e588346513e8808660047de214111ad9145c091a89e300182493139e5a7867851c00040b0e093f82d0df7e2d21300c680109438c518001b0a2dfa9679e206b091ec34a800b3a4807efede8e006a4624fd3840ce8b88059807010808b63104eb2677c048329c0822f3c41e288a1383b56003889262a3fc181e1a0300102c281ef4019f150020384039ef004ba20040b0a073f550b84880102c201af8d1a3468dd007604aa08079641a2046a2e011a313e024e113ea86e00628226b713c6002c692221bf068d9cb87be60e080428030ac3024fe84d0828bc2dbe2cbd203b012a8208f2c41a3289f3212178008fbc4282235b228b8123513c60030692828bf36ef01f3e3f387e6a2d945d090990001a10223a233625beff09b069cd60c2d1a580148394119e95257f8fae9ad88b00ce121e4000342044a928b7c7d2598c702e8e2285a6a700290726233d2a49e7e47bc03f781163c8241e4000150888808f675a6e82b7aacc23c2a75b1b69400624e4c4b79e8011e106000102c3824fc910100020584035fb32674e27a044c03b04aa109e590d18a2ec8ec44fb2285e00889914126b7023600b19c9888f72a54fb7021c21248a5721006138d075f9220200040b0806bd8318b12540101614107908d06a4120147c307031f004068403dfc3df3070402140185618127be85468030ac181af84682e01ae3f)))) (jI 1344401 0x5f644c3180045439453000f10ec3b7f567a5b16b147aaf8af8b4a8)))) (jI 1328016 0xa0e045439116c01b080b68be8b7ea4967a16e46b89047bb4aa)) (jI 1192849 0x150c88adb1216a9bc5bea12ce85b2358808e80644c726a8))
  h (by decide +kernel)
private def tblu3aT:=(pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nPAA nPDj) (pZB 3 nPAk nPFU)) (pZB 6 (pZB 5 (pZL nPB5) (pZL (pZQ (pZA (pZA nPBC nPa) nPC)))) (pZB 7 (pZL (pZQ (pZA (pZA nPBl nPY) nPF))) nPAP))) (pZB 12 (pZB 10 nPFW (pZB 11 nPAg nPFX)) (pZB 14 (pZB 13 nPD8 (pZL (pZQ (pZA (pZA (pZA (pZA nPS nPC) nPAK) nPN) nPm)))) (pZB 15 (pZL (pZQ (pZA (pZA (pZA (pZA nPK nPF) nPA8) nPO) nPo))) (pZB 16 nPCS nPFY))))) (pZB 26 (pZB 21 (pZB 19 (pZB 18 nPD9 nPB6) (pZB 20 (pZL (pZQ (pZA nPY nPG))) nPAO)) (pZB 23 (pZB 22 (pZL nPAw) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPU nPAQ) nPAr) nPC) nPO)) (pZQ (pZA (pZA (pZA nPAQ nPQ) nPBZ) nPC))))) (pZB 24 (pZL (pZQ (pZA (pZA (pZA (pZC (2) 1) nPX) nPQ) nPC))) (pZB 25 (pZL (pZQ (pZA (pZA nPCT nPY) nPD))) (pZL (pZQ (pZA (pZA nPEA nPa) nPE))))))) (pZB 30 (pZB 28 (pZB 27 (pZL (pZQ nPEB)) (pZL (pZQ (pZA nPEB nPE)))) (pZB 29 (pZL (pZO (pZQ (pZA nPj nPE)) (pZQ (pZA nPt nPM)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDy (pZC (-736) 4)) (pZC (243) 7)) (pZC (-23) 8)) (pZC (168) 9)) (pZC (-162) 10)) (pZC (-852) 11)) (pZC (-287) 12)) (pZC (-217) 14)) (pZC (-35) 15)) (pZC (597) 17)) (pZC (143) 18)) (pZC (-54) 19)))))) (pZB 32 (pZB 31 nPq nPAf) (pZB 33 nPAe (pZB 34 (pZL nPFZ) nPAu))))))
private theorem certu3aT (c:Int.Internal.Linear.Context) (h:present c tblu3aT) : False :=
 sumFalse c tblu3aT
  (WD 22 (jI 1479316 0x10a4c8dc0ae0ae1c117d1f92721cbe5d472f8182fc482a65834b805ff22e41c54) (WD 30 (jI 132227 0x78a9) (WD 31 (jI 1610643 0xea380e80087ca282306808685f440207db089f0423089f2003500eb54e9a25413a0) (WD 28 (jI 1479571 0x68c03a00208231e523404342fa201189f0846227c800d403ad31181186541810) (WD 32 (jI 132484 0xe00044) (WD 33 (jI 1479571 0x17c1aa1a300e80083ca668086900408c513e4002891500eb422426a39502b88) (WD 34 (jI 398723 0x780a0c) (jI 1720980 0x31df7c81de593cbd0d1c0d1c21bc12757011bd13fa681eb05074d6f07415c00f255c44a4))))))))
  h (by decide +kernel)
private def tblu3aL:=(pZB 46 (pZB 23 (pZB 11 (pZB 5 (pZB 2 (pZB 1 nPAB nP9) (pZB 3 nPE7 (pZB 4 nPBX nPE8))) (pZB 8 (pZB 6 nPAC (pZB 7 nPCD nPE9)) (pZB 9 nPFA nPFC))) (pZB 17 (pZB 14 (pZB 12 nPBL (pZB 13 nPC5 nPC6)) (pZB 15 nPFD (pZB 16 nPFE nPA0))) (pZB 20 (pZB 18 nPFF (pZB 19 (pZL (pZQ (pZA nPAX nPH))) nPFG)) (pZB 21 nPC7 (pZB 22 nPFH nPFI))))) (pZB 34 (pZB 28 (pZB 25 (pZB 24 (pZL (pZQ (pZA (pZC (-16) 3) nPQ))) nPBR) (pZB 26 nPC8 (pZB 27 (pZL (pZQ nPc)) nPFJ))) (pZB 31 (pZB 29 (pZL (pZQ (pZA (pZA (pZA nPa nPAY) nPD) nPo))) (pZB 30 (pZL (pZQ (pZA (pZA (pZA nPY nPA4) nPI) nPm))) (pZL (pZQ (pZA (pZA (pZA nPA nPBQ) (pZC (-4) 18)) nPm))))) (pZB 32 (pZL (pZQ (pZA (pZA (pZA nPFa (pZC (5) 13)) nPB7) (pZC (-5) 19)))) (pZB 33 (pZL (pZO nPA5 nPD1)) (pZL (pZO nPA5 nPB5)))))) (pZB 40 (pZB 37 (pZB 35 nPFK (pZB 36 (pZL (pZQ nPFL)) nPFM)) (pZB 38 (pZL (pZQ nPFN)) (pZB 39 nPFO (pZL (pZO (pZQ (pZA (pZA nPB nPBt) nPH)) (pZQ (pZA nPL nPK))))))) (pZB 43 (pZB 41 (pZL nPFP) (pZB 42 (pZL nPFQ) nPBD)) (pZB 44 nPq (pZB 45 nPAe (pZL (pZO (pZQ (pZA nPe nPa)) (pZQ (pZA nPt nPY)))))))))) (pZB 69 (pZB 57 (pZB 51 (pZB 48 (pZB 47 (pZL nPC3) (pZL nPD4)) (pZB 49 nPBH (pZB 50 (pZL nPFb) (pZL nPD7)))) (pZB 54 (pZB 52 (pZL (pZO (pZQ (pZA nPAW nPm)) (pZQ (pZA nPAj nPo)))) (pZB 53 nPBe (pZL nPFR))) (pZB 55 (pZL nPFc) (pZB 56 (pZL (pZO (pZQ (pZA nPAL nPm)) (pZQ (pZA nP2 nPo)))) (pZL (pZO (pZQ (pZA (pZA nPAG nPW) nPG)) (pZQ (pZA (pZA nPAM nPb) nPH)))))))) (pZB 63 (pZB 60 (pZB 58 (pZL (pZO (pZQ (pZA nPAW nPd)) (pZQ (pZA nPAj nPQ)))) (pZB 59 nPAd nPAu)) (pZB 61 nPAf (pZB 62 (pZL nPFS) (pZL (pZO (pZQ (pZA nPAF nPk)) (pZQ (pZA nPAV nPf))))))) (pZB 66 (pZB 64 (pZL (pZO (pZQ (pZA nPe nPAR)) (pZQ (pZA nPt nPAE)))) (pZB 65 (pZL (pZO (pZQ (pZA (pZK 11) nPF)) (pZQ (pZA nPB8 nPC)))) (pZL (pZO (pZQ (pZA nPAF nPW)) (pZQ (pZA nPAV nPb)))))) (pZB 67 (pZL (pZO (pZQ (pZA (pZK 10) nPG)) (pZQ (pZA nPB0 nPH)))) (pZB 68 (pZL (pZO (pZQ (pZA (pZK 16) nPG)) (pZQ (pZA nPBy nPH)))) (pZL (pZO (pZQ (pZA nPx nPW)) (pZQ (pZA nPv nPb))))))))) (pZB 80 (pZB 74 (pZB 71 (pZB 70 (pZL (pZO (pZQ (pZA (pZA nPCU nPU) nPH)) (pZQ (pZA (pZA (pZK 12) nPZ) nPG)))) (pZL nPDw)) (pZB 72 (pZL nPFd) (pZB 73 (pZL (pZO (pZQ (pZA (pZK 17) nPI)) (pZQ (pZA (pZN (pZK 18)) nPD)))) (pZL (pZO (pZQ (pZA nP1 nPn)) (pZQ (pZA nPw nPp))))))) (pZB 77 (pZB 75 (pZL (pZO (pZQ (pZA (pZK 31) nPm)) (pZQ (pZA (pZN (pZK 32)) nPo)))) (pZB 76 (pZL (pZO (pZQ (pZA (pZA (pZA nP2 nPW) nPV) nPD)) (pZQ (pZA (pZA (pZA nPAL nPb) nPM) nPI)))) (pZL (pZO (pZQ (pZA nPx nPk)) (pZQ nPEC))))) (pZB 78 (pZL nPC4) (pZB 79 (pZL nPFe) (pZL (pZO (pZQ (pZA (pZK 13) nPW)) (pZQ (pZA nPDA nPb)))))))) (pZB 86 (pZB 83 (pZB 81 nPAU (pZB 82 nPCV (pZL (pZO (pZQ (pZA nPDg nPU)) (pZQ (pZA nPp nPZ)))))) (pZB 84 (pZL (pZO (pZQ (pZA nPe nPk)) (pZQ (pZA nPt nPf)))) (pZB 85 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPL nPBC) nPR) nPM) nPBN) nPF) nPO)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPT nPBl) nPX) nPV) nPAr) nPC) nPN)))) nPCW))) (pZB 89 (pZB 87 (pZL (pZO (pZQ (pZA nPAG nPG)) (pZQ (pZA nPAM nPH)))) (pZB 88 (pZL nPFf) (pZL (pZO (pZQ (pZA (pZK 12) nPm)) (pZQ (pZA nPCU nPo)))))) (pZB 90 (pZL (pZO (pZQ (pZA nPB nPS)) (pZQ nPK))) (pZB 91 nPCR (pZL nPFg))))))))
private def bKE:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 15 3),(WS 12 2),(WS 14 3),(WS 14 4)].getD i (WS 13 3)) (WS 13 3) 7 1 3
private theorem certu3aL (c:Int.Internal.Linear.Context) (h:present c tblu3aL) : False :=
 sumFalse c tblu3aL
  (WD 42 (bKE 0xacb1b0f40216520571564b45956a0e5f60c1f062d801ca35f05481d295dc5770230293100314726259eb8bc2b58d19074111c008bca068008eb609b144f9442a1b93c02246340b60f50d68fc60ed1699002d272a289ec0c4c8d8d0699267ea24c741e3c0111e5968007f6c713e7c550dcbc044891a8b603d50889581da402d0728261ee4b48934fec5ce890400091496102010491c111eec203b08721030062e203b086c1034062e62ed5247e23478088f2c68007e39227d8e3437028444c896935148c6d092f9857002ce726249ecd6803e1a2c812107700025080880238f0ede241dab318c00b469c03c08d902c886a45020312728269ed025ac74b52a65b4124015081601600f9f7bd01bac2df00fd9823d4b51f7805d2a5f2402d0526259e80e098383d514a716412130700054204487867804a91d022df24c1b66023d25aa4c19e424c10031072a279e4dc4b021e389602ba48809295882010471a119ed4d84402a8940040b0a079edce02e07a0f207afa2c82431dc001508112254807e5be4c76d98e60168902b0b4f214c1002d0728259e81026e442c004070e089e3a5aca9216e49080450c2c058e549bef13a21bac16fb967047a216c9f7b9e519820028a926251e916a029c20804f202be6200c27160e1ece43839396818900899480e401d807ea2d2b51cbf38346c00e52af828b0e96aee0460c98002c0728281e80183cba73b80488009422220e736948b462de88014b318c00b469c1a508d8795086a4502031272a281e63cc1c212060080b0c091e82b20a1028050e27) (WD 40 (WS 12 2 0x850832) (WD 40 (WD 43 (WS 13 3 0x4159050814) (WD 59 (jI 398723 0x7c8d0d) (WD 39 (bKE 0xf0f4361e2b5f810e188808594815c5592d168e7b7062d8157c145874a57715dc08c0893100394724261ef8fc852119393c45c11f2620494398abe07c8732b7e01facf56c75879047a629c530634c150028e724221e2261cff045c7620523cb968af787c275f007e86f42b1a187840d721128de304a92b5900312724269e84e2231060050ed847c7c0d78138c450e2116e002d92dfb967914d886b80047ac31a2a0e002c2920211f2d251115314cfa28a400c0b08079f1c8071c00fff0311100c0160102b140d1e2e9a22e3b07aa97018e4880450c4492a5f86b7e2e9459c997168a031e1168794cc10028c72a259ed0282cabb20ee49b7e896180c42020b29015c899c672fa5042e0c2cc0587054c099c1cc843b1d7c04904035492a2c9f1fea2dc7c10014e1020102b140c9f1829f827e1007f89409601027100c9f310c59f23fa7555be4798c0e1c817e09c401928701165da0231125408c44e8c6dfb2cf18f622d977cc23cb1e5c003d672a2f1e310d045105805cf84c4114416304c075e5cf820e1007f884a4a409601027140e9f0d6c7bc0ee1240150922047b0098f553c3d045be01fb3023d4b51e221aa72555a7917500310528271e84b0904060040d0a081f0d19393c45c11f2620494398abe07c8732b7e01facf56c75879047a629c530634c150028e724221e2261cff045c7620523cb968af787c275f007e86f42b1a187840d721128de304a92b5900312724269e84e2231060050f0d7e86b9c0cf00a4f2c468a1540698007459985751113f6074e1b86b9112ff013d3485b1189e003d67242a1f10d125302cf922f422e090fa0ac13081128708a6f01f205a2b7ecb3ced87583c811e8c51bc7031a4028e92a279e282cabb20ee49b7e896180c42020b29015c899c672fa5042e0c2cc0587054c099c1cc843b1d7c04904035492a2c9f8a3e0e2e060080d0a089f1519043e361c06f80709b084be8906003f7a3015822b1f609475162a242ade10780fdc15e2b44a06943b94003d87262d1f1d21ba014107e0738015089110a98208b116fb040b31b33b11351896681299002d0724211f2529314cfa28a400c0b08079e31040019fa8116008090e0a9e4e31171260a17a7e7c09f098804a8604534a9cbb196fc03fb3888873a08e0bb105d3ca298300312728291e5c7ba070f2f060104b0c0a1fb03cdfe9c68048400250844476c002c2b79d66384806a06c02ce536189d020312922221e4114c43105805ce5cf820e1007f884a4a409601027140e9e29fc1b395bf021c24400a844896888580d801f928598b60d39ac29b18991217002d0724239ed0430dbf73db024200450c5115c86980b1d088b3890146053012f54261684028e924211efce7f8d87797e0430c4808b29257003f4581c801fd857065b02e78af85163a5005f6108c149880314526291f003610a6fd2dfe04384e201950e245ab6020080b6015ecf2a6c4d7000408c6cf84d7100354722259f046c369bf2dfc08613201543245007c003bc015d9d5349ac000478ec000fd8063128380312524259f09f060e0feb80a78021f570b2122e60146918119e2209b4e6fe4021e3200de46810400223102018671e151e83c21d9060050e51) (bKE 0xf0f8fd2510d0347d11f239ff4bc2c0ee102c27978b466a083e18e27f7437c4d100ae1d641e180e45123c6a9b81102403549282c9ee8347d11f239fe886ff0ee102c27978b466a083e18e27f934402b875907860391448f1aa6e04408af0a003549282c9f0d2d1918cb1bd76fc0d70488005422222b52ca8ede00fd662c61d683f02540f218c0147d5d88f400312728281ebec4913eb627e8d7ae05f831c40262ca7115d9195c88c40ba839198f2fc01fb83c2cd63eab50bea4bec5bf60041a7262f9ead673fed680bf1d10213cb2d044db6d8e27c03f4372f0112246a2d80f5415acac0ed1699002d0728281f3120428220040d08071f1d477517c55f10bf4b27c09f09e201c6878917008ed30d6ff9474acf8b1a12b213281a604a910be8bb453670035672a2e9e2dc22eebc83f53d404c2010d0c22d005cf9a18b7ef6708583e5020819a00a86a5dd8aec20352926279e22f42e4b90e3e04f82710062a1c445b4c11a5876fc01facf108a3ee408e852c04c002e4a45e15133782d4403d67282e9f2c21acc7bc0ef091001a1222023dc1ea93c0390e8116f807f66023d25a47844356b211e42ea00310728289f19388bf822e3b10289e5d3457603b3044921fc03f437a438d0c36606b9ad8704a92bb500312722251e84e2231060050f0d79437ebc1f81ce0122ca642ba086e612c20623d6e5cbe60626e0e0436329e691810d6933209e03778003987282d9e29fc1b395bf021c244006848896888580d801f928598b60d39ac29b18991217002d0724239f0473d14dd89f810c3a4047ca8d000fbec4b001fa6a21baa65480fb04035ce00791ac6b131e80312526281f08fcf2cd47e118edbe021812400250a08801f6940238c5166518351853834a11b0f2973943442820354528291e47be3518d39fa2dff021c2788071a1e445d0a606ee3e8e013ecf808f7914e78d450489c7971b2e003d67242b1e77a072a67ff021c31101072922b801fda092cb7062ef15d816807780392694080888d500394724271e83c21d9060050e25)))) (WD 51 (WD 32 (jI 1610899 0x3a5c47bc0002508444323d9fdc01603a006eb0b7888f60041acc11e08b45fc3bc824c10) (WD 39 (jI 1610899 0x3a5c47bc000123d82842221ff07f700580e801bac2de3020d6608f045a823d8bc8293d0) (jI 1610899 0x3a5c47bc00015088443fe0fee00b01d0037585bc447b0020d6608f045a823d8bc8293d0))) (WD 43 (WS 13 3 0x4159050814) (WD 46 (WD 58 (WD 32 (bKE 0xf5414cf0361e2b5f810e188808594815c5592d168e7b7062d8157c145874a57715dc08c0893100394724261fae726a004fe1afc424ef81d080427942340cbe0162063c75d052ffd835cc75c084bfd5b01860003d49242a1e8443941e260080d0a089f44f05dc025cd878ad7e04b808594815c5592d168e790307c18b6055f05481d2addc08c0893100394724279ea0a134a14ca16f4d30043e50fceec808700805b1313a3ce103a5231f081a0830171ffb02c2142d9a161e3f00af1142654004187262f9f505b109f75f8021e37fb6c6804050e714fc80c1a4d3e62409f6459e24fa1a426aa344a9f62512202ce928299e4c492a053d3a303d1d4f561660010271c109f4cab474d3003fa758650fcf8a008700825b1013a4e1c03a5231f06df0830171ffb02c215689a161e3f00af114265400418728319ed18228260080d08079f4c98311d2e6d6807f9160f57e2d63809080022840111dad0f3203a0300fda600a3c1100ebd28d4401e419800039492a2e9f50a0d12a062c253b029fe7f7220a92ac8261008286322a0a9e54ff4628ace131029e16705741a70c852603129282a9e35b0477193014ff3f7072b5b9048400142322420e953fa11d959863814e1c41a48cb3c6e8202d0928289ed18228260080d08079e224117b4c1428218088000809160d9e9d48e45e057e1affa6b9f400a179611a252a80698003a14c20aea14bff90722c00e8e1b835c8425ff265c16c4313c00416928309fd2080e2e060080d0a089f09d0a0033eca10397060080b0a081e2c1418f8215c0a9812600c29120d1eecf104fd211d19393c45c11f2620494398abe07c8732b7e01facf56c75879047a629c530634c150028e724221e2261cff045c7620523cb968af787c275f007e86f42b1a187840d721128de304a92b5900312724269e84e2231060050fba014107e0738015089118a90208b116fb043b32b11351896681299002d07221f9e840532adf810f090800a842447535d990d40a60e218b05368078668002909201f9f312d25111829f827e1007f89409601027100c9e3a0c962e5d1f19fa4bb3c0908004a1008853f092a40aa47406de63a08c783ff2a7c8f20ac800312928291e98328b2435c9acf04840054202231ea89e07a025bec982247a25a23c0a1a8a26955687905d4002d092a299e730435980f81de12200542244040783d52783d022df8f2366223d25a47844356aad1e42ea0031072a289e84b0904060040d0a081f2d1ccbe2d2601ea81be4880450cc472a5f86b7e32f459c997168a031e12c8794cc10028c728239ed077b81cabcffe88d580c42020b29095c7b40672fa77a2e0c2ef065905d80b401de04721e940404403549282a9f1fea2dc7c10014e1020102b140c9e84b0904060040d0a081e6c369bf2dfc08613201543245007c003bc015d9d5349ac000478ec000fd8063128380312524259f08d08725bfb9dcc098404450e28a5a60d3acb3d1ac14e023d04308a8936c318402d0922219f003c2f1ae6713fc087077100b279711a3413606fe165d00bf0de850e0cba3e16371276c63ef200398722291efc447c056502f803f900123a201025180f1ff060e0feb80a78021f570b2122e60146918119e20040797639dc5a3f021c12200250888839cda540a8f9663182a706942361e54086a45020392726279e83c21d9060050fae7b0d7c07e07480247948681ae400f1620c7a218a2ba313c01f4361ae197e013fa30b60a1800396524299e51) (bKE 0xa1514cd8ecf148f4361e2b5f812e02165205715643521d168e790307c18b6055f0f4a57715dc08c0893100394724261ef8fc9d312c3d3d6a2fc4cb7810f67f010e01b18db88f4d328a090605960e2e45e5e2a0fe87a6008b2545f3517128399494532dc5674eada403da72c369f255b056b39fe07f8087ca26829b0b14d6c713ec1c4ad0b689e011231a1f505691580ed1699002d272a281eaefc047577c0ff04c594f35da25ee2290120522f1b1972fe8aef0319b83e15d1e5c6d91543721d25ed5003547282d9f5da9b0e033d6be057808394895c9521d16672fa2b80180d84b8316c05cf0af87a520ecaee046049310035472a2c9ea0a12ebc09768fe05782305b1e097599d652245125863803385071bcefec599b29f4cbc7cb8a85bc6fecb9cf003967262e1fd20a360c0080d08079f0a109c033e419c04bdeffe10d0f2563f91715c08700e94bec0832819703ba0387042020d810da6a1064012a44343910d0c8bdfe02bf1e467ee0045a72a381fa681ce02260080d0a089f04fd2924241e01fd6826fe07f804a8602d00b9a0ccf265bf24832093b38cdc0b63a31dd2920c0a869600312728291f2d2ff18f7f0b7f025e01150c245011ee56f017802e68d940a70744a091d9c023db92fe67998794403529262a1f1939a3f824e0892d8e675346bc360487d8674997f62c9b29e9971f2c542d7b091bfa5c5d00354722261e84e2231060050e54463debafe073800942222023db2a081049521d036f3021acc23c240b8a82a913c856e00312728279e6c002bcdfe057804a862453dd9ec405a42dfb049d9cc42706b18f3318450700352720229ed8669be96fe04b804a8624530518003bcc093b395344d631e1d81ec018c250700312724239eb8fc5bfc6ffe0478065438916651d83f00161284c03f04cecf3dfc0d718f40b8f3b89b1a40354724281e83c21d9060050e203b086c1034062f0d0e063cb8acca86f003852fa120c189a00fb80ce010e9049b036982563e609424343121a112b1571e06648003d89262f9ed4ec6c3817f5af811e0216522571d4874580e4472fb0603612e0c5b0173c2be1e957610460493100354726291ea0a0d059f02fcbfe9d2893d015c00284c88ca4c900588b7d820167ab31b305d1e9647b3e4402d0726259e3a5167c0bf5ff9457a5c000a132232932407a696fb04059eacc6cc1747a401facf3be20290728269ed18228260080d08079f4881c7b002260080d0a089fd2080e2e060080d0a089e259f51060400522c8b0f8c2010291a0f1e5b04bf0f49e5c085c24e0d24ea32b408230001c691a159eca10397060080b0a081e3b)) (bKE 0x14550d8ecf12508fd112931489c45fa45e567f130810a8718a6f01f205a2b7e514f6c3ac1e408f4628de3818d182a0028e928251ea0a0a045fa45e567f13081028708a18a6f01f205a2b7f56c3ac1e408f4628de3818d182a0028e928251fd20a360c0080d08079f0a109c033e4284261048050f8a85e406240080d0a089f14e256a045fc59fc4c204450e1151e46b7e88a684de16c268e1e406ea45c49060a8252e002ce928279e282045e417c9f9fa59ee09c2018a8701168bb465bfc88a1cec08e82ed04c010bc617816a09306003549282a9e22f22e4b4f73e45bfc567b8138401894380459a608696342287dc808e8296013000b928978524cde05a8403969282e1e36454fe4b7e366e090800a842445a210b00d94d81a71ac14d8c264242e002d0922211fb09797e1cff0e0dc188404165212b8f4580726360173c15f028b074a5d8408c0526200314924261f2c86b18f7f59b8242002a1091008f683d513c01c83a022df811e89688f04435359087905d400310928281f193822fe04fd0dfc3b0814479716897601d98112243fd21c34306cc06b956c3812a4576a00312922261e84e2231060050e2a231ef5d7f017d66021c004a1111011ed95040824a90e81b7981123c240b8a82a913c856e00312728291e83c21d9060050e203b086c1034062f483917c10180b786f3230700ff5cfd03b880593cb80d1a97902b4132b85758913fa3917bae6244ea20296c630c6003d8728309ea0a0f4854d1ee7a5c0b7599bd580ae0910012844445ad3d68bbc8740dbd51ed47845aae96ece0f214c1002d2728289ea0d4c457251c0b72cec81807fa9d2201436117630952df7822b845405b26058a36b3c96d2028472a271ed18228260080d08079f34a1554c2c8685ba98f8097b298f285801005b1189d0b384274a231f040d020c039de550b6542c119d544504ca8003989262d9e240ad426faf8025e59eeb5a000286711fc02e325be89bd09b85a1346379537892f0340028c928269e8552269050050f55582ad10164f8f807f93ae46539b28780408b6304e86e1c8f4a2c7c06df820c22cefc285a2cea91151ca8003549262d1f5ce9415081279003fc5b91673bd8008a182c02c52a5241adf92ce1684e9c1e519820028c926249ed0b5611ac0ef59eec39b0015c0928731537089142eadfb12d6c758a3da6ec18d4028e722211e3a5902406bd665260b7dc51ef000008f62a10888447b4fb802c07400dd616f447822d53c840312926289e49ba5c0b75999eac93076b4a3de000047b2a111136b449521d036f008f1e116a9d2cd9c9e440312728291e212002dea194c7891c08800608542cc601c8918139e8552269050050ea08f559f644c0972ced97807f1ee00050dc4c474d3b4b7d88d68ea6b3dacf35822b0028c726249e74bbd400975999eac05f8f7800011eca84444dad13bc8740dbcc0891e116a9d2dd9c1e424c100312728299e6b9f286e321af80144f2c234406b9ccaa01a6000e850a785750913f303a4d72122693f7616c4313c003969262c1fd2080e2e060080d0a089eca10397060080b0a081e224117b4c1428218088000809160d9edf302dd9805f1ef824802a124408f6013260b647a075816f808c47a96ab226f9449f3974f240310528291e4b)) (bKE 0x144a164e8f2dd20c0b7a1bb2b12cbc87420436817e16d8713f364089095485b0103c4904c9043402c4a002d0928291f6cd8ed9480efad7c0676c3e0086571564b4599cbec183e0c5b0173c2be0a903a52bb8aee0460493100354726291e203b086c1034062e5178f94ea2f02de6f1db4f44f20e840433408882c461227d8a2e2000a242a00eb4251749504f1a003129282b1ee1a802260080d08079f69d796181c0c0080d0a089f4cc9961e160c0080d0a089eec2b5fc6c3c83108082ca40570ab22d163397df830b60173c15f028b074a2bb857701180926200354926291ea0a10a1164033ed18228260080d08079ee89d76f02e02bef3e166626748b104840005da142122616fce6029c240a3ea10b198288101c4002d0928281f09d0a0033f6c81be222c220080d0a089ee1a802260080d08079f0a102a1054054ea0a0a144e08be37a091000a122222d56f42696968c16f807f6638c05a3f806963c8144cc00a6c5602d0728281ec78429b0c0080b0a081f4cc9961e160c0080d0a089f698cfa02260080d08079e3f13051fae12e91208001229180d102010491c131f0a102a1054054e29)))))))
  h (by decide +kernel)
theorem xu3a74
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w≤r+2*i ∨ w+e≤r+g+i)
 (hp:HPass g u n ht)
 (hh3:g=0 → u%4=3 → -1≤ht)
 (tl:-2≤tw)
 (tc:-((e-u)%4)≤tw)
 (tn:u=0 → 0<n → 4*((e+n)/4)-e≤tw) :
 0≤287*k+217*r-236*e-143*w-168*g+852*i-243*b-597*v+5*a-5*(a%2)+90*(2*D)+46*(g-g%16)+54*z+162*ht+259*(if 0<g then e else 0)+35*tw := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩:=hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f7 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i+k := by clear * - ki;omega
  have f11 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f14 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f15 : 0 ≤ (-8)*(z/8)+z := by clear * - zd;omega
  have f16 : 0 ≤ (8)*(z/8)+(-z) := by clear * - zd;omega
  have f17 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f18 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f19 : 0 ≤ 1+D := by clear * - lo;omega
  have f20 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f21 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f22 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f23 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f24 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f25 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f26 : (0 ≤ (-a)+(-2)*g+k+(2)*w ∨ 0 ≤ (2)*k+(-r)+(2)*w) := by clear * - sh;omega
  have f27 : (0 ≤ (2)*i+r+(-2)*w ∨ 0 ≤ (-e)+g+i+r+(-w)) := by clear * - sp;omega
  have f28 : 0 ≤ g := by clear * - g0;omega
  have f29 : 0 ≤ (-g) := by clear * - g0;omega
  have f30 : (0 ≤ (-v) ∨ 0 ≤ (-2)+r) := by clear * - z3 ii vn iv;omega
  have f31 : (0 ≤ (-v) ∨ 0 ≤ (-w)) := by clear * - z3 ii vn iv;omega
  have f32 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f33 : 0 ≤ 3+(4)*((e-u)/4)+(-e)+u := _p84x1_dm4s _ _
  have f34 : 0 ≤ 2+tw := by clear * - tl;omega
  have f35 : 0 ≤ (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f36 : 0 ≤ 2+ht := by clear * - hl;omega
  have f37 : (0 ≤ (-1)+(-4)*(u/4)+u ∨ 0 ≤ ht) := by clear * - h0 g0;first | omega | (by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f38 : (0 ≤ 2+(4)*(u/4)+(-u) ∨ 0 ≤ 1+ht) := by clear * - hh3 g0;first | omega | (by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f39 : 0 ≤ (-1)+(-10)*(a/2)+(-180)*D+(-736)*(g/16)+(243)*b+(236)*e+(168)*g+(-162)*ht+(-852)*i+(-287)*k+(-217)*r+(-35)*tw+(597)*v+(143)*w+(-54)*z := by clear * - bad g0;omega
  have f40 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f41 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f42 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f43 : (0 ≤ (-1)+(-(g/16)) ∨ 0 ≤ (g/16)) := _p84x1_c0 _
  have f44 : (0 ≤ 1+(-z) ∨ 0 ≤ (-2)+z) := _p84x1_ck 1 (-2) _ rfl
  have f45 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f46 : (0 ≤ (-1)+(-(u/4)) ∨ 0 ≤ (u/4)) := _p84x1_c0 _
  have f47 : (0 ≤ (-(z/8)) ∨ 0 ≤ (-1)+(z/8)) := _p84x1_c1 _
  have f48 : (0 ≤ (-w) ∨ 0 ≤ (-1)+w) := _p84x1_c1 _
  have f49 : (0 ≤ (-1)+(-((r-e)/2))+(-4)*(z/8)+(-u)+z ∨ 0 ≤ ((r-e)/2)+(4)*(z/8)+u+(-z)) := by clear * - ;omega
  have f50 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f51 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f52 : (0 ≤ 1+(-k) ∨ 0 ≤ (-2)+k) := _p84x1_ck 1 (-2) _ rfl
  have f53 : (0 ≤ (-1)+(-w) ∨ 0 ≤ w) := _p84x1_c0 _
  have f54 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := _p84x1_c1 _
  have f55 : (0 ≤ (-r) ∨ 0 ≤ (-1)+r) := _p84x1_c1 _
  have f56 : (0 ≤ (-b) ∨ 0 ≤ (-1)+b) := _p84x1_c1 _
  have f57 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f58 : (0 ≤ (-(u/4)) ∨ 0 ≤ (-1)+(u/4)) := _p84x1_c1 _
  have f59 : (0 ≤ (-2)+(-((e-u)/4)) ∨ 0 ≤ 1+((e-u)/4)) := _p84x1_ck (-2) 1 _ rfl
  have f60 : (0 ≤ 10+(-z) ∨ 0 ≤ (-11)+z) := _p84x1_ck 10 (-11) _ rfl
  have f61 : (0 ≤ 1+(-(z/8)) ∨ 0 ≤ (-2)+(z/8)) := _p84x1_ck 1 (-2) _ rfl
  have f62 : (0 ≤ (-1)+(-((e-u)/4)) ∨ 0 ≤ ((e-u)/4)) := _p84x1_c0 _
  exact certu3aA (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZB 4 (pZL (g/16)) (pZL ((r-e)/2))))) (pZB 8 (pZB 6 (pZL ((e-u)/4)) (pZB 7 (pZL (u/4)) (pZL (u/2)))) (pZB 9 (pZL (z/8)) (pZB 10 (pZL a) (pZL b))))) (pZB 16 (pZB 13 (pZB 12 (pZL e) (pZL g)) (pZB 14 (pZL ht) (pZB 15 (pZL i) (pZL k)))) (pZB 19 (pZB 17 (pZL r) (pZB 18 (pZL tw) (pZL u))) (pZB 20 (pZL v) (pZB 21 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨⟨f15,f16⟩,⟨f17,f18⟩⟩,⟨⟨f19,f20⟩,⟨f21,f22⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f25,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,f30⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f31,f32⟩,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩,⟨⟨⟨f39,f40⟩,⟨f41,f42⟩⟩,⟨⟨f43,f44⟩,⟨f45,f46⟩⟩⟩⟩,⟨⟨⟨⟨f47,f48⟩,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩,⟨⟨⟨f55,f56⟩,⟨f57,f58⟩⟩,⟨⟨f59,f60⟩,⟨f61,f62⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ i+k := by clear * - ki;omega
  have f9 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 ≤ a := by clear * - an;omega
  have f11 : 0 ≤ z := by clear * - zn;omega
  have f12 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f13 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f14 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f16 : 0 ≤ 1+D := by clear * - lo;omega
  have f17 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f18 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f19 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f20 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f21 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f22 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f23 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f24 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f25 : 0 ≤ (-z) := by clear * - zz;omega
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f27 : 0 ≤ (-g)+r := by clear * - far;omega
  have f28 : (0 ≤ (-2)*g+r+w ∨ 0 ≤ (-2)*g+i+r) := by clear * - far;omega
  have f29 : 0 ≤ i+(2)*r+(-w) := by clear * - far;omega
  have f30 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f31 : 0 ≤ 3+(4)*((e-u)/4)+(-e)+u := _p84x1_dm4s _ _
  have f32 : 0 ≤ 2+tw := by clear * - tl;omega
  have f33 : 0 ≤ (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f34 : 0 ≤ 2+ht := by clear * - hl;omega
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-u) ∨ (0 ≤ (4)*(u/4)+(-u) ∨ (0 ≤ (-2)+(-4)*(u/4)+u ∨ 0 ≤ ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f36 : 0 ≤ (-1)+(-10)*(a/2)+(-180)*D+(-736)*(g/16)+(243)*b+(-23)*e+(168)*g+(-162)*ht+(-852)*i+(-287)*k+(-217)*r+(-35)*tw+(597)*v+(143)*w+(-54)*z := by clear * - bad ge;omega
  have f37 : (0 ≤ (-b) ∨ 0 ≤ (-1)+b) := _p84x1_c1 _
  have f38 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f39 : (0 ≤ 7+(-w) ∨ 0 ≤ (-8)+w) := _p84x1_ck 7 (-8) _ rfl
  have f40 : (0 ≤ 4+(-((r-e)/2)) ∨ 0 ≤ (-5)+((r-e)/2)) := _p84x1_ck 4 (-5) _ rfl
  have f41 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f42 : (0 ≤ 4+(-k) ∨ 0 ≤ (-5)+k) := _p84x1_ck 4 (-5) _ rfl
  have f43 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f44 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f45 : (0 ≤ 1+(u/4)+(u/2)+(-u) ∨ 0 ≤ (-2)+(-(u/4))+(-(u/2))+u) := by clear * - ;omega
  have f46 : (0 ≤ (-1)+(-tw) ∨ 0 ≤ tw) := _p84x1_c0 _
  have f47 : (0 ≤ (-2)+(-((e-u)/4)) ∨ 0 ≤ 1+((e-u)/4)) := _p84x1_ck (-2) 1 _ rfl
  have f48 : (0 ≤ (-(u/4)) ∨ 0 ≤ (-1)+(u/4)) := _p84x1_c1 _
  have f49 : (0 ≤ 1+(-(u/4))+b+(-i)+(-k)+(-r)+(2)*u ∨ 0 ≤ (-2)+(u/4)+(-b)+i+k+r+(-2)*u) := by clear * - ;omega
  have f50 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f51 : (0 ≤ (-3)+(-((e-u)/4)) ∨ 0 ≤ 2+((e-u)/4)) := _p84x1_ck (-3) 2 _ rfl
  have f52 : (0 ≤ 7+(-k) ∨ 0 ≤ (-8)+k) := _p84x1_ck 7 (-8) _ rfl
  have f53 : (0 ≤ (-1)+(-2)*(u/4)+(-(u/2))+u ∨ 0 ≤ (2)*(u/4)+(u/2)+(-u)) := by clear * - ;omega
  have f54 : (0 ≤ (-D)+(2)*(u/4)+(u/2)+(-u) ∨ 0 ≤ (-1)+D+(-2)*(u/4)+(-(u/2))+u) := by clear * - ;omega
  have f55 : (0 ≤ 1+(-(u/4)) ∨ 0 ≤ (-2)+(u/4)) := _p84x1_ck 1 (-2) _ rfl
  have f56 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f57 : (0 ≤ 3+(-((r-e)/2))+(-e)+v ∨ 0 ≤ (-4)+((r-e)/2)+e+(-v)) := by clear * - ;omega
  have f58 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f59 : (0 ≤ 8+(-r) ∨ 0 ≤ (-9)+r) := _p84x1_ck 8 (-9) _ rfl
  have f60 : (0 ≤ (-5)+(-((r-e)/2))+r ∨ 0 ≤ 4+((r-e)/2)+(-r)) := by clear * - ;omega
  exact certu3aB (pZB 10 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZB 4 (pZL (g/16)) (pZL ((r-e)/2))))) (pZB 7 (pZB 6 (pZL ((e-u)/4)) (pZL (u/4))) (pZB 8 (pZL (u/2)) (pZB 9 (pZL a) (pZL b))))) (pZB 15 (pZB 12 (pZB 11 (pZL e) (pZL g)) (pZB 13 (pZL ht) (pZB 14 (pZL i) (pZL k)))) (pZB 18 (pZB 16 (pZL r) (pZB 17 (pZL tw) (pZL u))) (pZB 19 (pZL v) (pZB 20 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f16,f17⟩⟩,⟨⟨f18,f19⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f22,f23⟩,⟨f24,f25⟩⟩,⟨⟨f26,f27⟩,⟨f28,f29⟩⟩⟩⟩⟩,⟨⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨⟨f33,f34⟩,⟨f35,f36⟩⟩⟩,⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,f44⟩⟩⟩⟩,⟨⟨⟨⟨f45,f46⟩,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩,⟨⟨⟨f53,f54⟩,⟨f55,f56⟩⟩,⟨⟨f57,f58⟩,⟨f59,f60⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have tn:=tn (by omega) (by omega)
  simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f5 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 ≤ r := by clear * - rn;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ a := by clear * - an;omega
  have f10 : 0 ≤ z := by clear * - zn;omega
  have f11 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f12 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f13 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f15 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f16 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f17 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f18 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f19 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f20 : 0 ≤ u := by clear * - near;omega
  have f21 : 0 ≤ (-u) := by clear * - near;omega
  have f22 : (0 ≤ (-a)+(-2)*g+(2)*n+r+w ∨ 0 ≤ (-2)*g+i+(4)*n+r) := by clear * - near;omega
  have f23 : 0 ≤ (2)*D+(-g)+i+r := by clear * - near;omega
  have f24 : 0 ≤ (-4)*((e+n)/4)+e+tw := by clear * - tn;omega
  have f25 : 0 ≤ 3+(4)*((e+n)/4)+(-e)+(-n) := by clear * - tn;omega
  have f26 : 0 ≤ 2+ht := by clear * - hl;omega
  have f27 : 0 ≤ 2+ht+(-n) := by clear * - hn;omega
  have f28 : (0 ≤ 3+(-n) ∨ 0 ≤ (-3)+ht) := by clear * - hn;omega
  have f29 : 0 ≤ (-1)+(-10)*(a/2)+(-180)*D+(-736)*(g/16)+(243)*b+(-23)*e+(168)*g+(-162)*ht+(-852)*i+(-287)*k+(-217)*r+(-35)*tw+(597)*v+(143)*w+(-54)*z := by clear * - bad ge;omega
  have f30 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f31 : (0 ≤ (-((e+n)/4)) ∨ 0 ≤ (-1)+((e+n)/4)) := _p84x1_c1 _
  have f32 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f33 : (0 ≤ 8+(-g) ∨ 0 ≤ (-9)+g) := _p84x1_ck 8 (-9) _ rfl
  have f34 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  exact certu3aT (pZB 10 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZB 4 (pZL ((e+n)/4)) (pZL (g/16))))) (pZB 7 (pZB 6 (pZL ((r-e)/2)) (pZL a)) (pZB 8 (pZL b) (pZB 9 (pZL e) (pZL g))))) (pZB 15 (pZB 12 (pZB 11 (pZL ht) (pZL i)) (pZB 13 (pZL k) (pZB 14 (pZL n) (pZL r)))) (pZB 17 (pZB 16 (pZL tw) (pZL u)) (pZB 18 (pZL v) (pZB 19 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f7 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 ≤ a := by clear * - an;omega
  have f11 : 0 ≤ z := by clear * - zn;omega
  have f12 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f13 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f14 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f16 : 0 ≤ 1+D := by clear * - lo;omega
  have f17 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f18 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f19 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f20 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f21 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f22 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f23 : 0 ≤ (-16)*(g/16)+g := _p84x1_dp16 _
  have f24 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f25 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f26 : 0 ≤ (-z) := by clear * - zz;omega
  have f27 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f28 : 0 ≤ (-a)+(-2)*g+r+w := by clear * - high;omega
  have f29 : 0 ≤ a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f30 : 0 ≤ i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f31 : 0 ≤ 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f32 : (0 ≤ (-v) ∨ 0 ≤ (-1)+a) := by clear * - high ii iv vn;omega
  have f33 : (0 ≤ (-v) ∨ 0 ≤ 1+(-a)) := by clear * - high ii iv vn;omega
  have f34 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f35 : 0 ≤ 3+(4)*((e-u)/4)+(-e)+u := _p84x1_dm4s _ _
  have f36 : 0 ≤ 2+tw := by clear * - tl;omega
  have f37 : 0 ≤ (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f38 : 0 ≤ 2+ht := by clear * - hl;omega
  have f39 : (0 ≤ (-1)+(-4)*(u/4)+u ∨ 0 ≤ 1+ht) := by clear * - h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f40 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-u) ∨ (0 ≤ (4)*(u/4)+(-u) ∨ (0 ≤ (-2)+(-4)*(u/4)+u ∨ 0 ≤ ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f41 : 0 ≤ (-1)+(-10)*(a/2)+(-180)*D+(-736)*(g/16)+(243)*b+(-23)*e+(168)*g+(-162)*ht+(-852)*i+(-287)*k+(-217)*r+(-35)*tw+(597)*v+(143)*w+(-54)*z := by clear * - bad ge;omega
  have f42 : (0 ≤ (-(u/4)) ∨ 0 ≤ (-1)+(u/4)) := _p84x1_c1 _
  have f43 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f44 : (0 ≤ (-1)+(-((e-u)/4)) ∨ 0 ≤ ((e-u)/4)) := _p84x1_c0 _
  have f45 : (0 ≤ 2+(-a) ∨ 0 ≤ (-3)+a) := _p84x1_ck 2 (-3) _ rfl
  have f46 : (0 ≤ (-2)+(-((e-u)/4)) ∨ 0 ≤ 1+((e-u)/4)) := _p84x1_ck (-2) 1 _ rfl
  have f47 : (0 ≤ 4+(-((r-e)/2)) ∨ 0 ≤ (-5)+((r-e)/2)) := _p84x1_ck 4 (-5) _ rfl
  have f48 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f49 : (0 ≤ 2+(-u) ∨ 0 ≤ (-3)+u) := _p84x1_ck 2 (-3) _ rfl
  have f50 : (0 ≤ 8+(-r) ∨ 0 ≤ (-9)+r) := _p84x1_ck 8 (-9) _ rfl
  have f51 : (0 ≤ 9+(-w) ∨ 0 ≤ (-10)+w) := _p84x1_ck 9 (-10) _ rfl
  have f52 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f53 : (0 ≤ 4+(-k) ∨ 0 ≤ (-5)+k) := _p84x1_ck 4 (-5) _ rfl
  have f54 : (0 ≤ 8+(-g) ∨ 0 ≤ (-9)+g) := _p84x1_ck 8 (-9) _ rfl
  have f55 : (0 ≤ 8+(-w) ∨ 0 ≤ (-9)+w) := _p84x1_ck 8 (-9) _ rfl
  have f56 : (0 ≤ 6+(-((r-e)/2))+(-u) ∨ 0 ≤ (-7)+((r-e)/2)+u) := by clear * - ;omega
  have f57 : (0 ≤ 9+(-g) ∨ 0 ≤ (-10)+g) := _p84x1_ck 9 (-10) _ rfl
  have f58 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f59 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f60 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f61 : (0 ≤ (-3)+(-((e-u)/4)) ∨ 0 ≤ 2+((e-u)/4)) := _p84x1_ck (-3) 2 _ rfl
  have f62 : (0 ≤ 5+(-(u/2)) ∨ 0 ≤ (-6)+(u/2)) := _p84x1_ck 5 (-6) _ rfl
  have f63 : (0 ≤ 2+(-(g/8)) ∨ 0 ≤ (-3)+(g/8)) := _p84x1_ck 2 (-3) _ rfl
  have f64 : (0 ≤ 11+(-k) ∨ 0 ≤ (-12)+k) := _p84x1_ck 11 (-12) _ rfl
  have f65 : (0 ≤ 5+(-((r-e)/2)) ∨ 0 ≤ (-6)+((r-e)/2)) := _p84x1_ck 5 (-6) _ rfl
  have f66 : (0 ≤ 10+(-u) ∨ 0 ≤ (-11)+u) := _p84x1_ck 10 (-11) _ rfl
  have f67 : (0 ≤ 16+(-u) ∨ 0 ≤ (-17)+u) := _p84x1_ck 16 (-17) _ rfl
  have f68 : (0 ≤ 7+(-((r-e)/2)) ∨ 0 ≤ (-8)+((r-e)/2)) := _p84x1_ck 7 (-8) _ rfl
  have f69 : (0 ≤ (-13)+(-(u/4))+u ∨ 0 ≤ 12+(u/4)+(-u)) := by clear * - ;omega
  have f70 : (0 ≤ 3+(-(g/8)) ∨ 0 ≤ (-4)+(g/8)) := _p84x1_ck 3 (-4) _ rfl
  have f71 : (0 ≤ 15+(-k) ∨ 0 ≤ (-16)+k) := _p84x1_ck 15 (-16) _ rfl
  have f72 : (0 ≤ 17+(-r) ∨ 0 ≤ (-18)+r) := _p84x1_ck 17 (-18) _ rfl
  have f73 : (0 ≤ (-5)+(-((e-u)/4)) ∨ 0 ≤ 4+((e-u)/4)) := _p84x1_ck (-5) 4 _ rfl
  have f74 : (0 ≤ 31+(-w) ∨ 0 ≤ (-32)+w) := _p84x1_ck 31 (-32) _ rfl
  have f75 : (0 ≤ (-9)+(-((r-e)/2))+(-e)+r ∨ 0 ≤ 8+((r-e)/2)+e+(-r)) := by clear * - ;omega
  have f76 : (0 ≤ 7+(-(u/2)) ∨ 0 ≤ (-8)+(u/2)) := _p84x1_ck 7 (-8) _ rfl
  have f77 : (0 ≤ 1+(-a) ∨ 0 ≤ (-2)+a) := _p84x1_ck 1 (-2) _ rfl
  have f78 : (0 ≤ 1+(-(g/16)) ∨ 0 ≤ (-2)+(g/16)) := _p84x1_ck 1 (-2) _ rfl
  have f79 : (0 ≤ 13+(-((r-e)/2)) ∨ 0 ≤ (-14)+((r-e)/2)) := _p84x1_ck 13 (-14) _ rfl
  have f80 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f81 : (0 ≤ 2+(-((r-e)/2)) ∨ 0 ≤ (-3)+((r-e)/2)) := _p84x1_ck 2 (-3) _ rfl
  have f82 : (0 ≤ (-1)+(-((e-u)/4))+(-(u/4)) ∨ 0 ≤ ((e-u)/4)+(u/4)) := by clear * - ;omega
  have f83 : (0 ≤ 2+(-(u/2)) ∨ 0 ≤ (-3)+(u/2)) := _p84x1_ck 2 (-3) _ rfl
  have f84 : (0 ≤ 1+(-2)*((e-u)/4)+b+e+(-2)*i+(-k)+v ∨ 0 ≤ (-2)+(2)*((e-u)/4)+(-b)+(-e)+(2)*i+k+(-v)) := by clear * - ;omega
  have f85 : (0 ≤ (-(a/2)) ∨ 0 ≤ (-1)+(a/2)) := _p84x1_c1 _
  have f86 : (0 ≤ 6+(-u) ∨ 0 ≤ (-7)+u) := _p84x1_ck 6 (-7) _ rfl
  have f87 : (0 ≤ 6+(-k) ∨ 0 ≤ (-7)+k) := _p84x1_ck 6 (-7) _ rfl
  have f88 : (0 ≤ 12+(-w) ∨ 0 ≤ (-13)+w) := _p84x1_ck 12 (-13) _ rfl
  have f89 : (0 ≤ (-1)+(-ht) ∨ 0 ≤ ht) := _p84x1_c0 _
  have f90 : (0 ≤ 1+(-(u/4)) ∨ 0 ≤ (-2)+(u/4)) := _p84x1_ck 1 (-2) _ rfl
  have f91 : (0 ≤ 1+(-(u/2)) ∨ 0 ≤ (-2)+(u/2)) := _p84x1_ck 1 (-2) _ rfl
  exact certu3aL (pZB 10 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZB 4 (pZL (g/16)) (pZL ((r-e)/2))))) (pZB 7 (pZB 6 (pZL ((e-u)/4)) (pZL (u/4))) (pZB 8 (pZL (u/2)) (pZB 9 (pZL a) (pZL b))))) (pZB 15 (pZB 12 (pZB 11 (pZL e) (pZL g)) (pZB 13 (pZL ht) (pZB 14 (pZL i) (pZL k)))) (pZB 18 (pZB 16 (pZL r) (pZB 17 (pZL tw) (pZL u))) (pZB 19 (pZL v) (pZB 20 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩,⟨⟨f28,⟨f29,f30⟩⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩,⟨⟨⟨f34,⟨f35,f36⟩⟩,⟨f37,⟨f38,f39⟩⟩⟩,⟨⟨f40,⟨f41,f42⟩⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f46,f47⟩,⟨f48,⟨f49,f50⟩⟩⟩,⟨⟨f51,⟨f52,f53⟩⟩,⟨f54,⟨f55,f56⟩⟩⟩⟩,⟨⟨⟨f57,⟨f58,f59⟩⟩,⟨f60,⟨f61,f62⟩⟩⟩,⟨⟨f63,⟨f64,f65⟩⟩,⟨f66,⟨f67,f68⟩⟩⟩⟩⟩,⟨⟨⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩,⟨⟨f74,⟨f75,f76⟩⟩,⟨f77,⟨f78,f79⟩⟩⟩⟩,⟨⟨⟨f80,⟨f81,f82⟩⟩,⟨f83,⟨f84,f85⟩⟩⟩,⟨⟨f86,⟨f87,f88⟩⟩,⟨f89,⟨f90,f91⟩⟩⟩⟩⟩⟩⟩
private def bKF:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2),(WS 16 3),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 2
private def bKG:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2),(WS 13 3),(WS 15 3),(WS 16 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 1 3
private def tblz3A:=(pZB 26 (pZB 13 (pZB 6 (pZB 3 (pZB 1 nPAA (pZB 2 nPAH nPF2)) (pZB 4 nP5 (pZB 5 nPEZ nPB9))) (pZB 9 (pZB 7 (pZL (pZQ (pZA nPEQ nPA))) (pZB 8 (pZL (pZQ (pZA nPER nPE))) nPAB)) (pZB 11 (pZB 10 (pZL (pZQ nPEa)) (pZL (pZQ nPF3))) (pZB 12 nPAI nPAk)))) (pZB 19 (pZB 16 (pZB 14 nPES (pZB 15 (pZL (pZQ (pZA (pZC (-8) 6) nPH))) (pZL (pZQ (pZA (pZC (8) 6) nPG))))) (pZB 17 (pZL (pZQ (pZA (pZA (pZA nPBv nPAb) nPJ) nPG))) (pZB 18 (pZL (pZQ (pZA (pZA (pZA nPBw nPAt) nPP) nPH))) nPCA))) (pZB 22 (pZB 20 (pZL (pZQ (pZA nPEH nPC))) (pZB 21 (pZL (pZQ (pZA nPBC nPC))) nPF4)) (pZB 24 (pZB 23 (pZL (pZQ (pZA nPBM nPC))) (pZL (pZQ (pZA nPEI nPF)))) (pZB 25 nP8 (pZL (pZO (pZQ (pZA (pZA nPDC nPK) nPAK)) (pZQ (pZA (pZA nPBG nPE) nPAK))))))))) (pZB 39 (pZB 32 (pZB 29 (pZB 27 nPAC (pZB 28 (pZL nPBq) (pZL (pZQ nPF5)))) (pZB 30 nPE0 (pZB 31 (pZL (pZO nPBY nPAw)) (pZL (pZO nPBY (pZO (pZQ (pZA (pZA nPB nPK) nPAK)) (pZQ (pZA (pZA (pZA nPT nPBG) nPE) nPAK)))))))) (pZB 35 (pZB 33 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDJ (pZC (20) 8)) (pZC (16) 9)) (pZC (6) 10)) (pZC (-41) 11)) (pZC (-12) 12)) nPBE) (pZC (19) 15)) nPCc) nPBO))) (pZB 34 nPBI nPq)) (pZB 37 (pZB 36 nPAe nPAT) (pZB 38 nPBJ (pZL nPFb))))) (pZB 45 (pZB 42 (pZB 40 nPBD (pZB 41 nPAo nPAv)) (pZB 43 nPA6 (pZB 44 (pZL nPC3) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPl nPBt) nPd) nPS) nPC) nPBQ)) (pZQ (pZA (pZA (pZA (pZA (pZA nPBW nPBu) nPQ) nPK) nPF) nPCX))))))) (pZB 48 (pZB 46 nPB4 (pZB 47 nPBx (pZL nPDD))) (pZB 50 (pZB 49 (pZL nPFe) nPCQ) (pZB 51 (pZL nPEL) (pZL (pZO (pZQ (pZA nPED nPX)) (pZQ (pZA (pZA nPT nPl) nPR))))))))))
private def bKH:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun _=>((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem certz3A (c:Int.Internal.Linear.Context) (h:present c tblz3A) : False :=
 sumFalse c tblz3A
  (WD 33 (bKH 0x892992ff5f81fe074bc4200ce78ca06844a79926c00931c6056e2ff5f81fe074a44200ce7804128200fa9e64950024c71a1739fa05f468040a4201ef1a64e94f9becf8105808e3da78619c27c970018471a1239fa05f468040a4201eef0161e00c2b0606bce780b8e0061583035e53af0dfc49e27f018a40302e7981604842491cf224d0010548f0c1c9f57d5f3c78044a785007cbdb3201993a800390a382a73f40be8d008148403de4605800a80202c201cf2995fc45ebf00d1714848b8f8c4750a40337833000931c7058e5fe1ff47f81d091487f4fc5f3bc120942063ccf40024c71e1839fa05f468040a4201ee1b) (bKH 0x50a51a74a74313e6fc0b1160238f69e87c427c9f0018471a12bb0e07cdf8090d008fcc9b3605d1f26400619c704ce7e817d1a010290807bca758b33c7e3e99f15f1f1007c4a770d8651e03f02512714f000e44900c1cf4cf8af8f88024a3e053b86c329f1138a0003912382a7c435470020584035de641ea9f15f15f200f894de070d8653e02512714f000e448f0b9f3200af8280101c201cf886a8e0040b0806b8f3f8ef8f88029494ee231a9bc49c548006224684ef88f4cf8af8f88044a1e053b86c329f1138a0003912382a71e7f1df1f100928a9dc4635378938a9000c448d09dcfd02fa3402052100f79561f3e25264efe62e83048d7545a7c751486a44854a93e6d001063900c9c96518eff3fc8381235eafc9f8c514a2bd128a9693f36c0049ce403573eef93e80257579716758fa4e54800c338d08ddf3e8f96fa103ce2a6f571d990cbd0be4c0573e0010538e0adde4e7e4006ff37f9fe41c091af57e4fcc79c533e17cac8db001273900d1eb5c8880023f7ca7c4e2201e6eace899ba2fa27d21cd00020c71c17bdec07c8be73e2be4f0802f114f70ac2943c320cc29e001ca91e17ba009f8a80101c201cf019539a4a6907020a840201469140e398a438460240a8002024482ae3fcc077fc1c123bd7f2fc5f3bc6543fd1e64b70024c71c1739f77c9f4052aabcb8b3ac7d272a400619c6846e7ddf27d004aeaf2e2ceb1f49ca90018671a11b9fa05f468040a4201ef3ac4a64a7498721f8dfe068b898cf8d238b182992b709f4020c71e17ba9d183e07f37f8350831be2532634c3c8accadc27d00829c8062e7e817d1a010290807befa5723f53c078445f43c3796b3137b6f24a91c80711c805cf1aa4a89e1f947cbc1e2248803f388d022f3787c4c0574020a71e16bbe6e129108250018030a4502ce7e817d1a010290807b8a1443db9006790483139080309c683af519584aae0278e910902085b006138c069c9e6786a7cb008897ae5c0f94e50514ed394b0030ce442c7b12ad783fd7cf9022ab938a73e2a9e2fc506f09d00621c8054efd4f97cf902b31e6e4e266a1ebe094a74018871e1439fa05f468040a4201ee4f33c353e580444bd72e07ca72828a769ca580186722163d8644a1b809e362424087600807180cb8e2e0bd0110c41c30f98030a45834e4200e7822062020040b120aba07f80a80101c201ce59))
  h (by decide +kernel)
private def tblz3B:=(pZB 18 (pZB 9 (pZB 4 (pZB 2 (pZB 1 nPAH nPA3) (pZB 3 (pZL (pZQ (pZA nPn nPY))) nPAN)) (pZB 6 (pZB 5 nPAq (pZL (pZQ (pZA (pZA nPAm nPU) nPM)))) (pZB 7 (pZL (pZQ (pZA (pZA nPBB nPZ) nPV))) (pZB 8 (pZL (pZQ (pZA nPY nPR))) (pZL (pZQ (pZA (pZA (pZA (pZA nPn (pZC (3) 8)) nPAa) nPCd) nPE))))))) (pZB 13 (pZB 11 (pZB 10 nPAP (pZL (pZQ (pZA (pZC (-8) 1) nPf)))) (pZB 12 nPF6 (pZL (pZQ (pZA (pZA (pZA (pZA nPX nPM) nPA4) nPE) nPF))))) (pZB 15 (pZB 14 (pZL (pZQ (pZA (pZA (pZA (pZA nPR nPV) nPAY) nPA) nPC))) nPCA) (pZB 16 (pZL (pZQ (pZA (pZA nPAD nP0) nPQ))) (pZB 17 (pZL (pZQ (pZA nPEb nPd))) nP8))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 (pZL (pZQ nPEC)) (pZL nPCs)) (pZB 21 (pZL nPBp) (pZL (pZQ (pZA nPZ nPS))))) (pZB 24 (pZB 23 nPEc (pZL (pZO (pZQ (pZA (pZA nPAX nPM) nPA)) (pZQ (pZA (pZA nPAX nPY) nPM))))) (pZB 25 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDJ (pZC (20) 5)) (pZC (-3) 6)) (pZC (6) 7)) (pZC (-41) 8)) (pZC (-12) 9)) nPBU) (pZC (19) 12)) nPBZ) nPAt))) (pZB 26 (pZL (pZO (pZQ (pZA (pZK 11) nPV)) (pZQ (pZA nPB8 nPM)))) (pZL nPF0))))) (pZB 31 (pZB 29 (pZB 28 nPF7 nPBD) (pZB 30 nPAT (pZL nPDL))) (pZB 33 (pZB 32 (pZL nPEY) nPq) (pZB 34 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPj nPb) nPa) nPV) nPAY) nPK) nPA) nPC)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPu nPW) nPY) nPM) nPA4) nPS) nPE) nPF)))) (pZB 35 (pZL (pZO (pZQ (pZA nPAL nPk)) (pZQ (pZA nP2 nPf)))) nPBT))))))
private theorem certz3B (c:Int.Internal.Linear.Context) (h:present c tblz3B) : False :=
 sumFalse c tblz3B
  (WD 23 (WD 25 (WD 26 (WD 27 (WD 28 (jI 938639 0x8a2394684780136f17e798829a8a15196c92) (jI 934798 0x1c0e481e8423bd27930e1d03f88221ca88)) (WD 29 (WS 13 3 0x40e906c820) (WD 30 (jI 938895 0xa226830a2742fca42a041588814dac2dc25a) (WD 28 (WD 31 (jI 668557 0x705cbec0319540bd72425a7348) (WD 32 (WD 33 (jI 263051 0x309003f0844a99800) (WD 34 (jI 668556 0x207c047048ef1c782e50d69cc0) (WD 35 (jI 398723 0x780b0b) (jI 398470 0x3d818cb0c6)))) (jI 664461 0x3c2c0e605f6140b70121b288))) (WD 33 (jI 938895 0x3fac8acc6020e09c6c17e7e4be1648b564cd8) (WD 35 (jI 938895 0x1714f8b318080497e263f0e8b8620858d390) (jI 660364 0xbf0ac10a5e8f902e121b288))))))) (jI 132485 0x200cf043)) (jI 660109 0x4048a9edf1f4c160133c6d44)) (jI 664460 0x18c37842f47c430d1f248))
  h (by decide +kernel)
private def tblz3T:=(pZB 14 (pZB 7 (pZB 3 (pZB 1 nPAI (pZB 2 (pZL (pZQ (pZA nPW nPf))) nPAN)) (pZB 5 (pZB 4 nPA3 nPAC) (pZB 6 (pZL (pZQ (pZA nPf nPY))) (pZL (pZQ (pZA (pZA (pZA (pZA nPW (pZC (3) 7)) nPAh) nPCd) nPE)))))) (pZB 10 (pZB 8 (pZL nPCF) (pZB 9 nPAP nPFu)) (pZB 12 (pZB 11 (pZL (pZQ (pZA (pZA (pZA (pZA nPa nPM) nPA4) nPE) nPF))) (pZL (pZQ (pZA (pZA (pZA (pZA nPY nPV) nPAY) nPA) nPC)))) (pZB 13 nP8 nPFv)))) (pZB 21 (pZB 17 (pZB 15 (pZL nPBp) (pZB 16 (pZL (pZQ (pZA nPp nPS))) nPAA)) (pZB 19 (pZB 18 (pZL (pZQ nPd)) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPs nPAZ) nPAa) nPM) nPA)) (pZQ (pZA (pZA (pZA nPAZ nPf) (pZC (4) 9)) nPM))))) (pZB 20 (pZL (pZQ (pZA (pZA (pZA nPCE nPU) nPf) nPM))) (pZL (pZO (pZQ (pZA nPx nPU)) (pZO (pZQ (pZA nP2 nPZ)) (pZO nPCP (pZO (pZQ nPEd) (pZO (pZQ (pZA nPj nPX)) (pZQ (pZA nPAV nPAD))))))))))) (pZB 25 (pZB 23 (pZB 22 (pZL (pZO (pZQ (pZA nPx nPU)) (pZO (pZQ (pZA nP2 nPZ)) (pZO nPCP (pZO (pZQ nPEd) (pZQ (pZA nPT nPAD))))))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDJ (pZC (20) 4)) (pZC (-3) 5)) (pZC (6) 6)) (pZC (-41) 7)) (pZC (-12) 8)) nPBU) (pZC (19) 12)) nPBZ) nPAt)))) (pZB 24 nPBT nPBi)) (pZB 27 (pZB 26 (pZL nPEL) (pZL nPDI)) (pZB 28 nPAv (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPL (pZC (-3) 1)) (pZC (3) 2)) nPW) nPBP) nPY) nPS)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPT (pZC (3) 1)) (pZC (-3) 2)) nPb) nPAX) nPa) nPK)))))))))
private def bKI:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 5 1 1
private theorem certz3T (c:Int.Internal.Linear.Context) (h:present c tblz3T) : False :=
 sumFalse c tblz3T
  (bKI 0x4955555585f522f7003ef8cd049f5822615c4a0061947049f9704405dda8700200c290e09f9f403b7250c285c61000401c5033fa514514502c6fe463f329dfc086e04190182447904d0020a71c157edc140a2ce4310422084880409c6033e7d00edc9430a17184001007140cfa5087a037c31657b2188bcb2400fa710006214784ff051020033c1440e00ce7cc77912010290807fc1440d00cf451451423e4437339c7c0c6201178bc100602b8f000829c7053fe3d01be18b2bc4a48622f2c9003e9c40018851e13fc1440800cf0510380339f31de448040a4201ff051034033c1540800cf055038033dd817d2569c42be195027c99f15c4a0062147045e8298004090605ff89648030a41819f055034033d14605f495a710af865409f267c57128018851c117d1450be847804e57e162718d1f08801845180ffd55555102787ef873c484ef4c70d1e0fc01ebe438a20072148059f055020033c1540e00ce7c887912010290807fc1540d00cf051020033c1440e00cf7605f495a710af865409f267c57128018851c117a0a60010241817fe451200c2906067c1440d00ce47)
  h (by decide +kernel)
private def tblz3L:=(pZB 15 (pZB 7 (pZB 3 (pZB 1 nP9 (pZB 2 nPAq nPF8)) (pZB 5 (pZB 4 nPAB nPEw) (pZB 6 (pZL (pZQ nPF9)) nPA3))) (pZB 11 (pZB 9 (pZB 8 nP5 nPEM) (pZB 10 (pZL (pZQ (pZA (pZA (pZA nPDd nPBG) nPF) nPI))) (pZL (pZQ (pZA (pZA (pZA nPDe nPBn) nPC) nPD))))) (pZB 13 (pZB 12 nPCA (pZL (pZQ (pZA (pZA nPAD nP0) nPK)))) (pZB 14 (pZL (pZQ (pZA nP0 nPK))) nPGA)))) (pZB 23 (pZB 19 (pZB 17 (pZB 16 (pZL (pZQ (pZA nPCT nPK))) (pZL (pZQ (pZA nPEA nPS)))) (pZB 18 nP8 nPEO)) (pZB 21 (pZB 20 (pZL nPBY) (pZL (pZQ (pZA nPf nPE)))) (pZB 22 (pZL (pZQ (pZA (pZA (pZA nPn nPAp) nPQ) nPC))) (pZL (pZQ (pZA (pZA (pZA nPR nPA4) nPBE) nPF)))))) (pZB 27 (pZB 25 (pZB 24 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPe nPAX) nPCN) (pZC (5) 9)) (pZC (4) 11)) (pZC (-5) 14)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDJ (pZC (20) 6)) (pZC (-3) 7)) (pZC (6) 8)) (pZC (-41) 9)) (pZC (-12) 10)) (pZC (-4) 11)) (pZC (19) 13)) nPAi) nPCX)))) (pZB 26 nPBT nPCV)) (pZB 29 (pZB 28 (pZL (pZO (pZQ (pZA nPAF nPd)) (pZQ (pZA nPAV nPQ)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPAG nPs) nPZ) nPAQ) nPd)) (pZQ (pZA (pZA (pZA (pZA nPAM nPl) nPU) nPAa) nPQ))))) (pZB 30 (pZL (pZO (pZQ (pZA (pZA nPB nPBB) nPW)) (pZQ (pZA nPAm nPb)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAG nPAJ) nPBV) nPb) nPU) nPa) nPAa) nPQ) nPK) nPE) nPF)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAM nPr) nPAc) nPW) nPZ) nPY) nPAQ) nPd) nPS) nPA) nPC)))))))))
private theorem certz3L (c:Int.Internal.Linear.Context) (h:present c tblz3L) : False :=
 sumFalse c tblz3L
  (WD 25 (WD 26 (WD 27 (jI 938640 0x10e6fa04ae08d4974fe9d6c08742b931214a00f) (WD 28 (jI 533388 0x3e2b6259d91420070e9d8) (WD 29 (jI 132227 0x740e) (WD 30 (jI 525195 0x1f41909181e39b254ca0) (jI 930703 0x2a00128f60c5544e02238006302080))))) (jI 1205134 0x8f8a3c040380e2c03a247bbc1718c715ec4e0)) (jI 930446 0x378891c08d1e0172f88a38234fc850c5))
  h (by decide +kernel)
theorem xz374
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (flat:g=8 → z=0 → u=0 → 2≤D ∧ (4≤n → 6≤D)) :
 0≤12*k+4*r-16*e-4*w-6*g+41*i-20*b-19*v+4*(2*D)+3*(g-g%16)+2*z+19*(if 0<g then e else 0) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ r := by clear * - rn;omega
  have f9 : 0 ≤ i+k := by clear * - ki;omega
  have f10 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f11 : 0 ≤ a := by clear * - an;omega
  have f12 : 0 ≤ z := by clear * - zn;omega
  have f13 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f14 : 0 ≤ (-8)*(z/8)+z := by clear * - zd;omega
  have f15 : 0 ≤ (8)*(z/8)+(-z) := by clear * - zd;omega
  have f16 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f17 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f18 : 0 ≤ 1+D := by clear * - lo;omega
  have f19 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f20 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f21 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f22 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f23 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f24 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f25 : (0 ≤ (-a)+(-2)*g+k+(2)*w ∨ 0 ≤ (2)*k+(-r)+(2)*w) := by clear * - sh;omega
  have f26 : 0 ≤ g := by clear * - g0;omega
  have f27 : 0 ≤ (-g) := by clear * - g0;omega
  have f28 : 0 ≤ i+r+(-w) := by clear * - wi;omega
  have f29 : (0 ≤ (-v) ∨ 0 ≤ (-2)+r) := by clear * - z3 ii vn iv;omega
  have f30 : (0 ≤ (-v) ∨ 0 ≤ (-w)) := by clear * - z3 ii vn iv;omega
  have f31 : (0 ≤ (-v) ∨ (0 ≤ (-1)+k+(2)*w ∨ 0 ≤ (-2)+(2)*k+(-r)+(2)*w)) := by clear * - thr vn ii iv;first | omega | (by_contra! tmp;have a0:=thr (by omega);omega)
  have f32 : 0 ≤ (-1)+(-8)*D+(-48)*(g/16)+(20)*b+(16)*e+(6)*g+(-41)*i+(-12)*k+(-4)*r+(19)*v+(4)*w+(-2)*z := by clear * - bad g0;omega
  have f33 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f34 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f35 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f36 : (0 ≤ (-1)+(-(u/4)) ∨ 0 ≤ (u/4)) := _p84x1_c0 _
  have f37 : (0 ≤ (-1)+(-(g/16)) ∨ 0 ≤ (g/16)) := _p84x1_c0 _
  have f38 : (0 ≤ 2+(-z) ∨ 0 ≤ (-3)+z) := _p84x1_ck 2 (-3) _ rfl
  have f39 : (0 ≤ (-(z/8)) ∨ 0 ≤ (-1)+(z/8)) := _p84x1_c1 _
  have f40 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f41 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := _p84x1_c1 _
  have f42 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f43 : (0 ≤ (-2)+(-(u/2)) ∨ 0 ≤ 1+(u/2)) := _p84x1_ck (-2) 1 _ rfl
  have f44 : (0 ≤ ((r-e)/2)+(-4)*(z/8)+(-i)+(-k)+u+(2)*v ∨ 0 ≤ (-1)+(-((r-e)/2))+(4)*(z/8)+i+k+(-u)+(-2)*v) := by clear * - ;omega
  have f45 : (0 ≤ (-w) ∨ 0 ≤ (-1)+w) := _p84x1_c1 _
  have f46 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f47 : (0 ≤ 3+(-r) ∨ 0 ≤ (-4)+r) := _p84x1_ck 3 (-4) _ rfl
  have f48 : (0 ≤ 1+(-((r-e)/2)) ∨ 0 ≤ (-2)+((r-e)/2)) := _p84x1_ck 1 (-2) _ rfl
  have f49 : (0 ≤ (-u) ∨ 0 ≤ (-1)+u) := _p84x1_c1 _
  have f50 : (0 ≤ 2+(-r) ∨ 0 ≤ (-3)+r) := _p84x1_ck 2 (-3) _ rfl
  have f51 : (0 ≤ 1+(-((r-e)/2))+(-e) ∨ 0 ≤ (-2)+((r-e)/2)+e) := by clear * - ;omega
  exact certz3A (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/8))) (pZB 3 (pZL (g/16)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL (u/4)) (pZL (u/2))) (pZB 7 (pZL (z/8)) (pZB 8 (pZL a) (pZL b))))) (pZB 13 (pZB 11 (pZB 10 (pZL e) (pZL g)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩,⟨⟨f45,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f51⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ e := by clear * - en;omega
  have f5 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 ≤ i+k := by clear * - ki;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ z := by clear * - zn;omega
  have f10 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f11 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f12 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f14 : 0 ≤ 1+D := by clear * - lo;omega
  have f15 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f16 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f17 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f18 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f19 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f20 : 0 ≤ (-z) := by clear * - zz;omega
  have f21 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22 : 0 ≤ (-g)+r := by clear * - far;omega
  have f23 : (0 ≤ (-2)*g+r+w ∨ 0 ≤ (-2)*g+i+r) := by clear * - far;omega
  have f24 : 0 ≤ (-1)+(-8)*D+(-48)*(g/16)+(20)*b+(-3)*e+(6)*g+(-41)*i+(-12)*k+(-4)*r+(19)*v+(4)*w+(-2)*z := by clear * - bad ge;omega
  have f25 : (0 ≤ 11+(-r) ∨ 0 ≤ (-12)+r) := _p84x1_ck 11 (-12) _ rfl
  have f26 : (0 ≤ 5+(-((r-e)/2)) ∨ 0 ≤ (-6)+((r-e)/2)) := _p84x1_ck 5 (-6) _ rfl
  have f27 : (0 ≤ (-1)+(-u) ∨ 0 ≤ u) := _p84x1_c0 _
  have f28 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f29 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f30 : (0 ≤ 3+(-k) ∨ 0 ≤ (-4)+k) := _p84x1_ck 3 (-4) _ rfl
  have f31 : (0 ≤ 7+(-w) ∨ 0 ≤ (-8)+w) := _p84x1_ck 7 (-8) _ rfl
  have f32 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f33 : (0 ≤ 3+(u/2)+(-i)+(-r)+(-2)*u+v+w+z ∨ 0 ≤ (-4)+(-(u/2))+i+r+(2)*u+(-v)+(-w)+(-z)) := by clear * - ;omega
  have f34 : (0 ≤ 8+(-g) ∨ 0 ≤ (-9)+g) := _p84x1_ck 8 (-9) _ rfl
  have f35 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  exact certz3B (pZB 7 (pZB 3 (pZB 1 (pZL D) (pZB 2 (pZL (g/8)) (pZL (g/16)))) (pZB 5 (pZB 4 (pZL ((r-e)/2)) (pZL (u/2))) (pZB 6 (pZL b) (pZL e)))) (pZB 11 (pZB 9 (pZB 8 (pZL g) (pZL i)) (pZB 10 (pZL k) (pZL r))) (pZB 13 (pZB 12 (pZL u) (pZL v)) (pZB 14 (pZL w) (pZL z))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ e := by clear * - en;omega
  have f4 : 0 ≤ r := by clear * - rn;omega
  have f5 : 0 ≤ i+k := by clear * - ki;omega
  have f6 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f7 : 0 ≤ a := by clear * - an;omega
  have f8 : 0 ≤ z := by clear * - zn;omega
  have f9 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f10 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f11 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f12 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f13 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f14 : 0 ≤ (-z) := by clear * - zz;omega
  have f15 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f16 : 0 ≤ u := by clear * - near;omega
  have f17 : 0 ≤ (-u) := by clear * - near;omega
  have f18 : (0 ≤ (-a)+(-2)*g+(2)*n+r+w ∨ 0 ≤ (-2)*g+i+(4)*n+r) := by clear * - near;omega
  have f19 : 0 ≤ (2)*D+(-g)+i+r := by clear * - near;omega
  have f20 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-1)+z ∨ (0 ≤ (-1)+(-z) ∨ (0 ≤ 3+(-n) ∨ 0 ≤ (-6)+D))))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f21 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-1)+z ∨ (0 ≤ (-1)+(-z) ∨ 0 ≤ (-2)+D)))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f22 : 0 ≤ (-1)+(-8)*D+(-48)*(g/16)+(20)*b+(-3)*e+(6)*g+(-41)*i+(-12)*k+(-4)*r+(19)*v+(4)*w+(-2)*z := by clear * - bad ge;omega
  have f23 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f24 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f25 : (0 ≤ 2+(-w) ∨ 0 ≤ (-3)+w) := _p84x1_ck 2 (-3) _ rfl
  have f26 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f27 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f28 : (0 ≤ 1+(-3)*(g/8)+(3)*(g/16)+(-b)+(2)*i+k+(-v) ∨ 0 ≤ (-2)+(3)*(g/8)+(-3)*(g/16)+b+(-2)*i+(-k)+v) := by clear * - ;omega
  exact certz3T (pZB 7 (pZB 3 (pZB 1 (pZL D) (pZB 2 (pZL (g/8)) (pZL (g/16)))) (pZB 5 (pZB 4 (pZL a) (pZL b)) (pZB 6 (pZL e) (pZL g)))) (pZB 11 (pZB 9 (pZB 8 (pZL i) (pZL k)) (pZB 10 (pZL n) (pZL r))) (pZB 13 (pZB 12 (pZL u) (pZL v)) (pZB 14 (pZL w) (pZL z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f6 : 0 ≤ a := by clear * - an;omega
  have f7 : 0 ≤ z := by clear * - zn;omega
  have f8 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f9 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f10 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f11 : 0 ≤ 1+D := by clear * - lo;omega
  have f12 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f13 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f14 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f15 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f16 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f17 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f18 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f19 : 0 ≤ (-z) := by clear * - zz;omega
  have f20 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21 : 0 ≤ (-a)+(-2)*g+r+w := by clear * - high;omega
  have f22 : 0 ≤ i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f23 : 0 ≤ 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f24 : 0 ≤ (-1)+(-8)*D+(-48)*(g/16)+(20)*b+(-3)*e+(6)*g+(-41)*i+(-12)*k+(-4)*r+(19)*v+(4)*w+(-2)*z := by clear * - bad ge;omega
  have f25 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f26 : (0 ≤ 2+(-(u/2)) ∨ 0 ≤ (-3)+(u/2)) := _p84x1_ck 2 (-3) _ rfl
  have f27 : (0 ≤ 5+(-r) ∨ 0 ≤ (-6)+r) := _p84x1_ck 5 (-6) _ rfl
  have f28 : (0 ≤ 6+(-(u/4))+b+(-2)*i+(-r) ∨ 0 ≤ (-7)+(u/4)+(-b)+(2)*i+r) := by clear * - ;omega
  have f29 : (0 ≤ (-1)+(2)*(u/4)+(-(u/2)) ∨ 0 ≤ (-2)*(u/4)+(u/2)) := by clear * - ;omega
  have f30 : (0 ≤ 6+(-(g/8))+(2)*(g/16)+(u/2)+(-b)+(-g)+(2)*i+r+u+(-v)+(-w) ∨ 0 ≤ (-7)+(g/8)+(-2)*(g/16)+(-(u/2))+b+g+(-2)*i+(-r)+(-u)+v+w) := by clear * - ;omega
  exact certz3L (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/8))) (pZB 3 (pZL (g/16)) (pZL (u/4)))) (pZB 6 (pZB 5 (pZL (u/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL r))) (pZB 14 (pZB 13 (pZL u) (pZL v)) (pZB 15 (pZL w) (pZL z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨⟨f15,f16⟩,⟨f17,f18⟩⟩,⟨⟨f19,f20⟩,⟨f21,f22⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f25,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,f30⟩⟩⟩⟩⟩
private def tble8c1A:=(pZB 14 (pZB 7 (pZB 3 (pZB 1 nP9 (pZB 2 nPF8 nPAB)) (pZB 5 (pZB 4 (pZL nPCr) (pZL (pZQ (pZA nPDk nPQ)))) (pZB 6 (pZL (pZQ (pZA nPDl nPd))) nPAA))) (pZB 10 (pZB 8 nPEx (pZB 9 (pZL (pZQ nPF9)) nPA3)) (pZB 12 (pZB 11 nP5 (pZL (pZQ (pZA (pZA (pZA nPDd (pZC (4) 12)) nPF) nPI)))) (pZB 13 (pZL (pZQ (pZA (pZA (pZA nPDe nPCd) nPC) nPD))) (pZL (pZQ (pZA (pZA nPr nP0) nPK))))))) (pZB 21 (pZB 17 (pZB 15 nPGA (pZB 16 nPGB (pZL (pZQ (pZA (pZA (pZK 15) (pZC (16) 2)) nPa))))) (pZB 19 (pZB 18 nPAH (pZL (pZQ nPa))) (pZB 20 (pZL (pZQ (pZA (pZA nPR nPQ) nPF))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDM (pZC (-64) 2)) (pZC (10) 6)) (pZC (4) 7)) nPY) (pZC (-30) 9)) (pZC (-14) 10)) (pZC (-4) 11)) (pZC (23) 13)) (pZC (10) 14)) nPCX)))))) (pZB 24 (pZB 22 nPBJ (pZB 23 nPAo nPAT)) (pZB 26 (pZB 25 nPq nPAd) (pZB 27 nPAU nPAv)))))
private theorem certe8c1A (c:Int.Internal.Linear.Context) (h:present c tble8c1A) : False :=
 sumFalse c tble8c1A
  (WD 21 (jI 529795 0xf8c010) (WD 22 (jI 132484 0xbc0043) (WD 23 (jI 795280 0x3f7f81101399c0b002c1600fc0308) (WD 24 (jI 132227 0x60a9) (WD 25 (jI 795534 0xc103e7f8005810784c5cc00c10) (WD 26 (jI 795275 0x2cc2479fc0800fa49803f286) (WD 27 (jI 799630 0x3e283025fc010cc28d46001870) (jI 795533 0x79c12fe0016054c5cc00c10))))))))
  h (by decide +kernel)
private def tble8c1B:=(pZB 19 (pZB 9 (pZB 4 (pZB 2 (pZB 1 nPAC nPAI) (pZB 3 nPEc nPAP)) (pZB 6 (pZB 5 (pZL nPB5) (pZL (pZQ (pZA (pZA nP0 nPa) nPK)))) (pZB 7 (pZL (pZQ (pZA (pZA nP6 nPY) nPS))) (pZB 8 (pZL (pZQ (pZA (pZA nPGC nPBa) nPI))) nPAq)))) (pZB 14 (pZB 11 (pZB 10 nPAO nPFX) (pZB 12 nPD8 (pZB 13 (pZL (pZQ (pZA (pZA (pZA nPCz nPBZ) nPI) nPJ))) (pZL (pZQ (pZA (pZA (pZA nPEN nPBE) nPD) nPP)))))) (pZB 16 (pZB 15 nPA0 nPCS) (pZB 17 nPBR (pZB 18 nPD9 nPB6))))) (pZB 29 (pZB 24 (pZB 21 (pZB 20 (pZL nPAw) (pZL (pZQ (pZA nPY nPF)))) (pZB 22 (pZL (pZQ (pZA nPX nPK))) (pZB 23 (pZL (pZO (pZQ (pZA (pZA nPM nPK) nPI)) (pZQ (pZA (pZA (pZA nPZ nPAa) nPS) nPI)))) (pZL (pZQ (pZA (pZA nPM nPBG) nPI)))))) (pZB 26 (pZB 25 (pZL (pZQ (pZA (pZA nPA7 nPY) nPE))) (pZL (pZQ (pZA (pZA (pZA nPL (pZC (4) 5)) nPa) nPA)))) (pZB 27 (pZL (pZO (pZQ (pZA nPx nPX)) (pZO (pZQ (pZA nP2 nPR)) (pZO (pZQ (pZA nPx nPS)) (pZQ (pZA (pZA (pZA nPw nPM) nPK) nPI)))))) (pZB 28 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDM (pZC (-64) 3)) (pZC (10) 7)) nPAh) nPR) (pZC (-30) 10)) nPDE) nPCd) (pZC (23) 14)) (pZC (10) 15)) nPA8))) nPCe)))) (pZB 34 (pZB 31 (pZB 30 nPq nPAe) (pZB 32 nPAu (pZB 33 nPAf (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPt (pZD 0)) nPX) nPV) nPD)) (pZQ (pZA (pZA (pZA (pZA nPe nPAD) nPR) nPM) nPI))))))) (pZB 36 (pZB 35 nPBe (pZL nPD7)) (pZB 37 (pZL nPFs) (pZB 38 nPBH nPAU))))))
private theorem certe8c1B (c:Int.Internal.Linear.Context) (h:present c tble8c1B) : False :=
 sumFalse c tble8c1B
  (WD 28 (jI 132229 0x161a824) (WD 29 (jI 132227 0x74c8) (WD 30 (WD 22 (jI 668559 0x7e0881e5468de7f2c0883a781890) (WD 26 (jI 398467 0x1fdca) (WD 26 (WD 31 (jI 398467 0xf438b) (WD 32 (WS 13 3 0x410107c820) (jI 664463 0x3f81a0008f8032451352048870))) (WD 26 (jI 132229 0x112b823) (WD 33 (jI 132229 0x16199c0) (jI 930703 0x4afd001305f0ac30e27e585146cc7452)))))) (WD 34 (jI 664207 0x3c0268c0011defee501c9ea51138) (WD 35 (jI 938897 0x1a07371e0e0ce06514085f9ff2f0488cec39280a18) (WD 36 (WD 37 (WD 38 (jI 263046 0x114006f8f21) (jI 664465 0x1616fc218047e83f38a18e27940f08b)) (jI 664465 0x36fc218047dbcfe71401c4f281e1105a)) (jI 799632 0x55fe08823f5797e58b003469230018f0)))))))
  h (by decide +kernel)
private def tble8c1T:=(pZB 12 (pZB 6 (pZB 3 (pZB 1 nPAC (pZB 2 nPEc nP5)) (pZB 4 (pZL nPB5) (pZB 5 (pZL (pZQ (pZA (pZA nPBC nPa) nPA))) (pZL (pZQ (pZA (pZA nPBl nPY) nPE)))))) (pZB 9 (pZB 7 nPAB (pZB 8 (pZL (pZQ (pZA (pZA nPGC nPBF) nPJ))) nPAq)) (pZB 10 nPAk (pZB 11 nPD8 (pZL (pZQ (pZA (pZA (pZA (pZA nPd nPA) nPAi) nPJ) nPG))))))) (pZB 18 (pZB 15 (pZB 13 nPCS (pZB 14 (pZL (pZQ (pZA nPDr nPS))) nPFY)) (pZB 16 nPD9 (pZB 17 nPB6 (pZL nPBp)))) (pZB 21 (pZB 19 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPU nPAQ) (pZC (4) 12)) nPA) nPP)) (pZQ (pZA (pZA (pZA nPAQ nPM) (pZC (8) 12)) nPA)))) (pZB 20 (pZL (pZQ (pZA nPr nPAm))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDM (pZC (-64) 4)) (pZC (10) 7)) nPAh) nPR) (pZC (-30) 10)) nPDE) nPBE) (pZC (23) 15)) (pZC (10) 16)) nPBO))))) (pZB 23 (pZB 22 nPq nPAe) (pZB 24 nPBT nPAf)))))
private theorem certe8c1T (c:Int.Internal.Linear.Context) (h:present c tble8c1T) : False :=
 sumFalse c tble8c1T
  (WD 18 (jI 934546 0x42c103f2fc217e5820e74283101283d1048) (WD 21 (jI 132227 0x6068) (WD 22 (jI 132484 0xbc0043) (WD 23 (WD 24 (jI 664209 0x17c8061079f90fc7d4e4f007a11108) (WS 13 3 0x40c105c826)) (jI 664207 0x318408f2f7f900c9f251118)))))
  h (by decide +kernel)
private def tble8c1L:=(pZB 23 (pZB 11 (pZB 5 (pZB 2 (pZB 1 nPAA nPAH) (pZB 3 nPF2 (pZB 4 nP5 nPEZ))) (pZB 8 (pZB 6 nPB9 (pZB 7 (pZL (pZQ nPGD)) (pZL (pZQ nPGE)))) (pZB 9 (pZL (pZQ nPF3)) (pZB 10 nPAI nPAk)))) (pZB 17 (pZB 14 (pZB 12 nPGF (pZB 13 (pZL (pZQ nPGG)) (pZL (pZQ nPGH)))) (pZB 15 (pZL (pZQ (pZA nPDN nPC))) (pZB 16 (pZL (pZQ (pZA nPDF nPF))) nPCl))) (pZB 20 (pZB 18 nPBR (pZB 19 nPDG nPB6)) (pZB 21 (pZL nPA1) (pZB 22 (pZL (pZQ (pZA nPR nPI))) (pZL (pZQ (pZA (pZA nPDC nPA) nPP)))))))) (pZB 34 (pZB 28 (pZB 25 (pZB 24 (pZL (pZQ (pZA (pZA (pZA nPf nPA2) nPE) nPJ))) (pZL (pZQ (pZA (pZA (pZA nPQ nPAr) nPBF) nPJ)))) (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPEU (pZC (5) 11)) nPBZ) (pZC (-5) 16)))) (pZB 27 (pZL (pZQ (pZA (pZA nPA7 nPR) nPF))) (pZL (pZQ (pZA (pZA (pZA nPL (pZC (4) 5)) nPX) nPC)))))) (pZB 31 (pZB 29 nPGI (pZB 30 (pZL (pZO (pZQ nPDH) (pZO nPCZ (pZO nPEX (pZQ (pZA (pZA (pZA nPw nPQ) nPA) nPJ)))))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDM (pZC (-64) 3)) (pZC (10) 8)) nPAa) nPM) (pZC (-30) 11)) (pZC (-14) 12)) nPBE) (pZC (23) 15)) (pZC (10) 16)) nPBO))))) (pZB 32 nPAe (pZB 33 nPAf nPq)))) (pZB 40 (pZB 37 (pZB 35 (pZL nPGJ) (pZB 36 nPBH nPBS)) (pZB 38 nPBI (pZB 39 (pZL (pZO (pZQ (pZA nPAF nPE)) (pZQ (pZA nPAV nPA)))) (pZL nPFm)))) (pZB 43 (pZB 41 (pZL nPGK) (pZB 42 nPCe (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPT (pZD 0)) nPr) (pZC (-6) 2)) (pZC (16) 3)) nPAp) nPX) nPV) (pZC (7) 11)) (pZC (3) 12)) nPAr) nPAb) nPCf) nPA8)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPL nPAD) nPAJ) (pZC (6) 2)) (pZC (-16) 3)) nPAh) nPR) nPM) (pZC (-7) 11)) (pZC (-3) 12)) nPBN) nPAt) (pZC (6) 15)) nPAK)))))) (pZB 44 (pZL nPEe) (pZB 45 nPCQ nPA6))))))
private def bKJ:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem certe8c1L (c:Int.Internal.Linear.Context) (h:present c tble8c1L) : False :=
 sumFalse c tble8c1L
  (bKJ 0x1f42a522b9a8fe08fc89082fc105858985848969a0a12d05280390e4c317c0d428eff0df814f73094505c1713459020301183c1e4a0001263920d5f2ab1616a4133e06667433f8bfc0c1e0f1602c28361301a619400829c986cf8d62d29657191fc11f911979bf04161626101225a68284b580721c9864f2188ac021cc408b21004038b061ede0235329001f553f184fd13827748bd29d24d239f00208522193cdb828485f2192ef2c196023871404340030ce44277906d23bf04337b294fc1827e6613168dc0a0538690717800829c906af26027ff39a3aa448200105908308100a338e091e8212081024051e04f92560156f0416164c0a000529455440d000721c8054f851233890286e1f86fe0223ec0df2800004ae4a7c040e070d8853c14c96b4028a7241dbe514e1400f87e37f0286fa80001214cba53e041c1c6c853011b500a2949072f9938df3b029c3f214400002214c5c94f8081c0e1b10a6023b480514e44367d0a4e9d3aa880578f8001f247a3f1402e4be6850e28aa0a471200206722183cec00048448919d048010122c1878d9dc21801024281cf3e45bd4b008148403df075048035f81688100ff9c0239604b4f13f0018311108055341324e0038ce4c3579042bf89f5009c8321108fdc1600fc8580719c684ef8011830437b3004048804df071048035ea11008a3e1bf005ba4c2a7505a59e8603069b001f1ba1280518a48367a9808efc008df2206b0b1268f88c060d118c57c0919800829c9066f4109040812028e33)
  h (by decide +kernel)
theorem xe8c174
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (tw4:(e-u)%4≤1)
 (ni:0<g → i≤e)
 (limit:g=8 → 8≤r → w≤r+4+i) :
 0≤14*k+4*r-4*e-10*w-g+30*i-10*b-23*v+a-(a%2)+(4*D)+4*(g-g%16)+2*z+2*(if 0<g then e else 0) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f4 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f5 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f6 : 0 ≤ r := by clear * - rn;omega
  have f7 : 0 ≤ i+k := by clear * - ki;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ a := by clear * - an;omega
  have f10 : 0 ≤ z := by clear * - zn;omega
  have f11 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f12 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f13 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f14 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f15 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f16 : 0 ≤ 15+(16)*(g/16)+(-g) := _p84x1_dm16 _
  have f17 : 0 ≤ g := by clear * - g0;omega
  have f18 : 0 ≤ (-g) := by clear * - g0;omega
  have f19 : 0 ≤ i+r+(-w) := by clear * - wi;omega
  have f20 : 0 ≤ (-1)+(-2)*(a/2)+(-4)*D+(-64)*(g/16)+(10)*b+(4)*e+g+(-30)*i+(-14)*k+(-4)*r+(23)*v+(10)*w+(-2)*z := by clear * - bad g0;omega
  have f21 : (0 ≤ (-1)+(-(g/16)) ∨ 0 ≤ (g/16)) := _p84x1_c0 _
  have f22 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f23 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f24 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f25 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f26 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := _p84x1_c1 _
  have f27 : (0 ≤ (-u) ∨ 0 ≤ (-1)+u) := _p84x1_c1 _
  exact certe8c1A (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/16)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL (u/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL r))) (pZB 14 (pZB 13 (pZL u) (pZL v)) (pZB 15 (pZL w) (pZL z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f5 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f8 : 0 ≤ a := by clear * - an;omega
  have f9 : 0 ≤ z := by clear * - zn;omega
  have f10 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f11 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f12 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f14 : 0 ≤ 1+D := by clear * - lo;omega
  have f15 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f16 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f17 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f18 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f19 : 0 ≤ (-z) := by clear * - zz;omega
  have f20 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21 : 0 ≤ (-g)+r := by clear * - far;omega
  have f22 : (0 ≤ i+r+(-w) ∨ 0 ≤ a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f23 : 0 ≤ i+(2)*r+(-w) := by clear * - far;omega
  have f24 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f25 : 0 ≤ 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f27 : 0 ≤ (-1)+(-2)*(a/2)+(-4)*D+(-64)*(g/16)+(10)*b+(2)*e+g+(-30)*i+(-14)*k+(-4)*r+(23)*v+(10)*w+(-2)*z := by clear * - bad ge;omega
  have f28 : (0 ≤ 3+(-((r-e)/2)) ∨ 0 ≤ (-4)+((r-e)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f29 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f30 : (0 ≤ (-1)+(-((e-u)/4)) ∨ 0 ≤ ((e-u)/4)) := _p84x1_c0 _
  have f31 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f32 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f33 : (0 ≤ (-3)+(-(a/2))+(-g)+(-i)+w ∨ 0 ≤ 2+(a/2)+g+i+(-w)) := by clear * - ;omega
  have f34 : (0 ≤ (-u) ∨ 0 ≤ (-1)+u) := _p84x1_c1 _
  have f35 : (0 ≤ 8+(-w) ∨ 0 ≤ (-9)+w) := _p84x1_ck 8 (-9) _ rfl
  have f36 : (0 ≤ 4+(-k) ∨ 0 ≤ (-5)+k) := _p84x1_ck 4 (-5) _ rfl
  have f37 : (0 ≤ (-b) ∨ 0 ≤ (-1)+b) := _p84x1_c1 _
  have f38 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  exact certe8c1B (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZL (g/16)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL ((e-u)/4))) (pZB 7 (pZL a) (pZL b)))) (pZB 12 (pZB 10 (pZB 9 (pZL e) (pZL g)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f34,f35⟩,⟨f36,⟨f37,f38⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f4 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f5 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f6 : 0 ≤ r := by clear * - rn;omega
  have f7 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f8 : 0 ≤ a := by clear * - an;omega
  have f9 : 0 ≤ z := by clear * - zn;omega
  have f10 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f11 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f12 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f13 : 0 ≤ 1+(2)*(n/2)+(-n) := _p84x1_dm2 _
  have f14 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f15 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f16 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f17 : 0 ≤ (-u) := by clear * - near;omega
  have f18 : (0 ≤ (-a)+(-2)*g+(4)*n+r+w ∨ 0 ≤ (-2)*g+i+(8)*n+r) := by clear * - near;omega
  have f19 : 0 ≤ D+(-2)*(n/2) := by clear * - near;omega
  have f20 : 0 ≤ (-1)+(-2)*(a/2)+(-4)*D+(-64)*(g/16)+(10)*b+(2)*e+g+(-30)*i+(-14)*k+(-4)*r+(23)*v+(10)*w+(-2)*z := by clear * - bad ge;omega
  have f21 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f22 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f23 : (0 ≤ 1+(-D) ∨ 0 ≤ (-2)+D) := _p84x1_ck 1 (-2) _ rfl
  have f24 : (0 ≤ (-(n/2)) ∨ 0 ≤ (-1)+(n/2)) := _p84x1_c1 _
  exact certe8c1T (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZL (n/2)))) (pZB 6 (pZB 5 (pZL (g/16)) (pZL ((r-e)/2))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL i)) (pZB 12 (pZL k) (pZL n))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ a := by clear * - an;omega
  have f10 : 0 ≤ z := by clear * - zn;omega
  have f11 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f12 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f14 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f15 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f16 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f17 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f18 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f19 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f20 : 0 ≤ (-z) := by clear * - zz;omega
  have f21 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22 : 0 ≤ (-a)+(-2)*g+r+w := by clear * - high;omega
  have f23 : 0 ≤ a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f24 : 0 ≤ i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f25 : 0 ≤ 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f26 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f27 : 0 ≤ 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f28 : (0 ≤ (-g) ∨ 0 ≤ e+(-i)) := by clear * - ni;first | omega | (by_contra! tmp;have a0:=ni (by omega);omega)
  have f29 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f30 : 0 ≤ (-1)+(-2)*(a/2)+(-4)*D+(-64)*(g/16)+(10)*b+(2)*e+g+(-30)*i+(-14)*k+(-4)*r+(23)*v+(10)*w+(-2)*z := by clear * - bad ge;omega
  have f31 : (0 ≤ (-1)+(-((e-u)/4)) ∨ 0 ≤ ((e-u)/4)) := _p84x1_c0 _
  have f32 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f33 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f34 : (0 ≤ 10+(-w) ∨ 0 ≤ (-11)+w) := _p84x1_ck 10 (-11) _ rfl
  have f35 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := _p84x1_c1 _
  have f36 : (0 ≤ (-b) ∨ 0 ≤ (-1)+b) := _p84x1_c1 _
  have f37 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f38 : (0 ≤ 5+(-r) ∨ 0 ≤ (-6)+r) := _p84x1_ck 5 (-6) _ rfl
  have f39 : (0 ≤ 3+(-u) ∨ 0 ≤ (-4)+u) := _p84x1_ck 3 (-4) _ rfl
  have f40 : (0 ≤ 6+(-k) ∨ 0 ≤ (-7)+k) := _p84x1_ck 6 (-7) _ rfl
  have f41 : (0 ≤ 3+(-((r-e)/2)) ∨ 0 ≤ (-4)+((r-e)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f42 : (0 ≤ (-2)+(-(a/2))+D+(-6)*(g/8)+(16)*(g/16)+(-2)*b+(-e)+(-g)+(7)*i+(3)*k+(2)*r+(2)*u+(-6)*v+(-2)*w ∨ 0 ≤ 1+(a/2)+(-D)+(6)*(g/8)+(-16)*(g/16)+(2)*b+e+g+(-7)*i+(-3)*k+(-2)*r+(-2)*u+(6)*v+(2)*w) := by clear * - ;omega
  have f43 : (0 ≤ 4+(-k) ∨ 0 ≤ (-5)+k) := _p84x1_ck 4 (-5) _ rfl
  have f44 : (0 ≤ (-u) ∨ 0 ≤ (-1)+u) := _p84x1_c1 _
  have f45 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  exact certe8c1L (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZL (g/16)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL ((e-u)/4))) (pZB 7 (pZL (u/2)) (pZB 8 (pZL a) (pZL b))))) (pZB 13 (pZB 11 (pZB 10 (pZL e) (pZL g)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩,⟨⟨f28,⟨f29,f30⟩⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩,⟨⟨⟨f34,⟨f35,f36⟩⟩,⟨f37,⟨f38,f39⟩⟩⟩,⟨⟨f40,⟨f41,f42⟩⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩⟩⟩
private def tble8dA:=(pZB 27 (pZB 13 (pZB 6 (pZB 3 (pZB 1 nPAB (pZB 2 nP9 nPAk)) (pZB 4 nPEt (pZB 5 nPAA (pZL (pZQ nPCL))))) (pZB 9 (pZB 7 (pZL (pZQ (pZA (pZA nP0 nPd) nPD))) (pZB 8 (pZL (pZQ (pZA (pZA nP6 nPQ) nPI))) nP5)) (pZB 11 (pZB 10 nPDX (pZL (pZQ (pZA (pZA nPFB nPBk) nPN)))) (pZB 12 nPAH nPAg)))) (pZB 20 (pZB 16 (pZB 14 nPE5 (pZB 15 (pZL (pZQ (pZA (pZC (-8) 7) nPo))) (pZL (pZQ (pZA (pZC (8) 7) nPm))))) (pZB 18 (pZB 17 (pZL (pZQ (pZA (pZA (pZA nPDY nPCc) nPN) nPm))) (pZL (pZQ (pZA (pZA (pZA nPDZ nPBh) nPO) nPo)))) (pZB 19 nPA0 (pZL (pZQ (pZA nPDN nPP)))))) (pZB 23 (pZB 21 (pZL (pZQ (pZA nPAZ nPP))) (pZB 22 (pZL (pZQ (pZA nPDF nPJ))) nPC7)) (pZB 25 (pZB 24 (pZL (pZQ (pZA nPA7 nPP))) (pZL (pZQ (pZA nPC1 nPJ)))) (pZB 26 nPBR (pZL (pZO (pZQ (pZA (pZA (pZA nPa nPBn) nPC) nPBc)) (pZQ (pZA (pZA nPAb nPI) nPBc))))))))) (pZB 41 (pZB 34 (pZB 30 (pZB 28 (pZL (pZO (pZQ (pZA (pZA nPAr nPD) nPB2)) (pZQ (pZA (pZA (pZA nPCz nPA) nPD) nPN)))) (pZB 29 nPAN (pZL nPBz))) (pZB 32 (pZB 31 nPEv (pZL nPDa)) (pZB 33 (pZL (pZO nPA5 (pZO (pZQ (pZA nPB nPA)) (pZQ (pZA nPT nPY))))) nPAC))) (pZB 37 (pZB 35 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPEf nPBU) (pZC (21) 11)) (pZC (4) 12)) (pZC (-26) 13)) (pZC (-15) 14)) nPCf) (pZC (26) 17)) (pZC (7) 18)) nPm))) (pZB 36 nPA6 nPAe)) (pZB 39 (pZB 38 nPq nPAo) (pZB 40 nPAd nPB3)))) (pZB 48 (pZB 44 (pZB 42 nPBH (pZB 43 nPCB nPCQ)) (pZB 46 (pZB 45 nPBe (pZL (pZO (pZQ (pZA (pZA (pZA nPC2 nPf) nPd) nPC)) (pZQ (pZA (pZA (pZA nPZ nPk) nPQ) nPF))))) (pZB 47 (pZL nPD6) (pZL (pZO (pZQ (pZA nPC2 nPf)) (pZQ (pZA nPZ nPk))))))) (pZB 51 (pZB 49 (pZL (pZO (pZQ (pZA nPB nPN)) (pZQ nPO))) (pZB 50 nPGL (pZL nPEi))) (pZB 53 (pZB 52 (pZL (pZO (pZQ (pZA nPT nPJ)) (pZQ (pZA nPL nPP)))) (pZL (pZO (pZQ nPEd) (pZQ nPC)))) (pZB 54 nPAT nPCW))))))
private def bKK:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem certe8dA (c:Int.Internal.Linear.Context) (h:present c tble8dA) : False :=
 sumFalse c tble8dA
  (WD 35 (bKK 0x912a64e7e7f19a611d01c04324c8c1500d993800c328e099e834a57b3e8794707e112900644a3009ece4648bc18ac806600388e4431724fab917e051f80202ccb249127578c8339aa00fc90540b001263910ddefc6784707e112900644a3009ece4648bc18ac806600388e44317a4fbd7e11a401896700aefb0cd032068c00288e3c257a85c1ebf08ba00cf00aefb0cd0116d034600144720143d6e840f5f846b006398346015df630d2800a238f099e040f61c9face000c3c382496678c0fcc19eba300c43900a9ee5e1de8803c55c0fc1095800c180cc0ac34bb88e88db8700e24910c9cf03b0037bc090230080184e2c197c4e2fc086900060543316a7cc11d0a800a348e099ec2a5c5f810d2000c18198b53e608e8540051a4704cf69c78df01fd9044020158040180e301c71f3d0701be247c8c872dc008138b071efc6784707e112900644a3009ece4648bc18ac806600388e4431747b00950040584039cfc84fb3402052100f7794b002048302dda24f8f80202cc52482f024e423bc642142700815007e482a05800a31c9072f2a61fe0e17f829c0c1e8515097f47f373d8283214007f902000929c886ae7e427d9a010290807bbca58010241816e2b) (WD 40 (bKK 0x908f6012a0080b08073caa437b85f9003b98f82fa3e42c868900959492b2033001c2724183cc9cd1780bf02849f2101665924249c03f90e71553e2241502c00518e403571fc1fe0e17f9183d0a2a12fc03fb9ec14190a194ef204001253910d5da0bf02849f2101665924249ede321ce2aa7c4482a05800a31c8064f6b258cda04a01facd3f042fc8066d0be8f9a78421492b204038ce402e750e2011fe80478483128d01006138c079efd9dfc2406780577c96cd204ae9359040288e3c277671e3027d9044022032601006038d075df7f78413de38010618400802852341d7b941e7e47f0613f220e6e84f4e43f367a38833781800208724183d6c161670530fc10bf2019b42fa3e69e629266c038ce3c287c5f091a94fe0617f210399d0bf7e2b368d10a6e82020a7201738ce8414da9a7f061ae441cdd0d514a3f367a017d9c00721c8062e55013fe010bf2001a259a0dd5e25330516839267001ca720183afe6ab1fe0e2d70307a14548bf47f371b88c1419008f90c800829c906ee7e427d9a010290807bbca58010241816e23) (WD 26 (bKK 0x353699525529c5c1e5f1f8480cf00ee19a022c3a9034600144720143decfa1e51c1f89001d9692500fd9c8c917848959019800e13910c5f1148f7ece53f0490809a2229263ca7d3a31124152345d400000831c906ef58566fb4a793f048033600fe793ea8e308a5805a0030ce442e7c8378971fc1200cd804f60b80dcf036a870200146722153baf812f123e46410c620100409c6838f0204ed82ad2c5c0ae17e640b1da4c204109599282b9480ac2c001c892219ba0d8840416015e5f8cf08e0fd801c08b492c13391922f0912b2033001c2724183c62f8fe7f8321070f24a6801fbf2e2a94700acb8d080621c9062ea66f9defc05000c550c023571e5c5a011d16533801ca52017bbca58010241816efaa5c11400816100d7bd286fc443c9f8480c4cc9992bcae07c8e91b00fc6c00388e402f7794b002048302dc7e1c06f891f232086310080204e341d73f213ecd008148403de552bd59f54810260ff8e63e5fec60f0193c548327f2f15a54f80da5e350f800729c986ae7e427d9a010290807bbfb2b0463ccc841c28d18d09fd3f2e2a26d008259d80721c9062e3be298731200302b427e8ae3c7874458a519a67001c872217bd4b82280102c201af3235fe6ac4f97f06220e1ce3c255df8f0d4110828ec0030d2443173f213ecd008148403dec68988c0ad1fca8cbc4fe0621038dc3473f170aa200822ce601c892219b9f909f668040a4201ef049fb1c6794340504401029160cb92f9282b9ce4088186e008030a46038f92612e3c0e1bf051102c769302b8008465664a0ae5202b0b0007224906ae7e427d9a010290807bbaf812f123e46410c620100409c6838f026409cfaa6b1f07f0fe3fd8c1e0327891063f2388d327a0717907800729c9868f52e08a0040b0806be8b0983b7968fc3f9907010671e1c429258092a018691e153dc262f2df1de1e1f3000c0019118d1002ee9c2d009f4500e53910c9c6b47ae1e0fd801870334bce980990005760d46600310e442f7205af0f439c811030943401006148d079e7bdf0ef05703f3001800461a2009dc783a890504cc8ec00391248357d1384c0ef0fc1fc1888382ccb873896012459cc038d2382a74f7be1de0ae07e02200180ec8c347771e0ea2414133300e44910cdc4157c3e838cf28680a08802052301c73f213ecd008148403de63ea8a66f9defc05000c550c023571e5c5a011d16533801ca52017bd4b82280102c201aea77be1de3f0044000c150642342b83c2e0b5142e4001ca92018b9f909f668040a4201eef296004090605ba0b380a80101c201ce5f) (bKK 0x1a9b4cbd29f54810364e156962e0570bf32058ed26102084acc9415ca405616000e44910cded7f83c2383f600765a49403f6723245e12256406600384e4431741b108082c02bd7e233e3fc19083879253400fdf97154a380565c6840310e4831717e4f3e3fc190838513804f7e5c5528d38565c681a800c43920c9ea5c11400816100d7810362d7f83c9fb0312b25a4972381f23245e08981800711c885ae8362101058057dfe0f27e12030c0ac96925c8e07c8c9178226080711c885ae37f389f812003000332624a72b8f1e1d00ee8001c871e16bbca58010241816e27fcb897ec202ccb248c2061cde520ce4102a9f1120a8160024c7241bb9f909f668040a4201ef2af4c80fa054d93876fa359f87c3fd8c1e6f12003ff89c46993d038bc83c00394e483474dbe84e2e05703f30018cc347771e0ea241413323b000e44910c9d06c42020b00afa970450020584035c6fe713f024006076244c6995c78f0e804f29266c0390e402f7b950df84e5c4fc09001899931a6571e3c3a011e4290c00390e44307b1a27260ede5a3f0fe0c441c39c7873896024a8061a47050e275df231b815c0fc04400309989868eee3c1d44828a01c8922193902a7d9ce4088184a1a008030a46038f0c372608a0040b0c0838a6bbe1529c3f0044000c3908d0ae0f0b82d450b900072a48062efaa1df14d9f8480c0ad6011d5c0f91d23a852946699c00711c8060f52e08a0040b0806b8a6bdf1f0044000c150642342b83c2e0b8402d0b900072a48062e7e427d9a010290807b93fe5c852080b314920bcd87379483380a4aa7c4482a05800931c906cef296004090605ba0b380a80101c201ce3d))))
  h (by decide +kernel)
private def tble8dB:=(pZB 21 (pZB 10 (pZB 5 (pZB 2 (pZB 1 nPAA nPAI) (pZB 3 nP5 (pZB 4 nPEZ nPB9))) (pZB 7 (pZB 6 (pZL (pZQ nPGD)) (pZL (pZQ nPGE))) (pZB 8 (pZL (pZQ nPEa)) (pZB 9 (pZL (pZQ (pZA (pZA nPFV nPBF) nPJ))) nPAq)))) (pZB 15 (pZB 12 (pZB 11 nPAk (pZL (pZQ (pZA (pZC (-8) 2) nPM)))) (pZB 13 nPGF (pZB 14 (pZL (pZQ nPGG)) (pZL (pZQ nPGH))))) (pZB 18 (pZB 16 nPA0 (pZB 17 (pZL (pZQ (pZA (pZA nPr nPBC) nPC))) nPF4)) (pZB 19 nPCS (pZB 20 nPBR nPDG))))) (pZB 31 (pZB 26 (pZB 23 (pZB 22 nPB6 (pZL nPA1)) (pZB 24 (pZL (pZQ (pZA nPV nPA))) (pZB 25 (pZL (pZO (pZQ (pZA (pZA nPBg nPA) nPP)) (pZQ (pZA (pZA nPBg nPQ) nPA)))) (pZL (pZO (pZQ nPF5) (pZQ (pZA (pZA (pZA nPZ nPA2) nPE) nPJ))))))) (pZB 28 (pZB 27 nPAH (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPEf nPBo) (pZC (19) 9)) (pZC (4) 10)) (pZC (-26) 11)) (pZC (-15) 12)) (pZC (-6) 13)) (pZC (26) 15)) (pZC (7) 16)) nPG)))) (pZB 29 nPq (pZB 30 nPAe nPAd)))) (pZB 36 (pZB 33 (pZB 32 (pZL (pZO (pZQ (pZA nPAW nPJ)) (pZQ (pZA nPAj nPP)))) nPBI) (pZB 34 (pZL nPD4) (pZB 35 nPAu (pZL nPEe)))) (pZB 39 (pZB 37 nPA6 (pZB 38 (pZL (pZO (pZQ (pZA (pZA nPw nPW) nPX)) (pZQ (pZA (pZA nP1 nPb) nPR)))) (pZL nPGM))) (pZB 40 (pZL (pZO (pZQ (pZA nPx nPJ)) (pZQ (pZA nPv nPP)))) (pZB 41 nPBx (pZL nPDI)))))))
private theorem certe8dB (c:Int.Internal.Linear.Context) (h:present c tble8dB) : False :=
 sumFalse c tble8dB
  (WD 24 (WD 28 (jI 132227 0x6509) (WD 29 (jI 934801 0x15e241009c92b3713e55ccf9a091f15577a54c2a800) (WD 30 (WD 31 (WD 32 (jI 803473 0x38ce1410b496c17e315c02a44ab00bc85658) (WD 33 (WD 34 (WD 35 (WD 36 (WD 37 (jI 132229 0x14409a6) (jI 398221 0x1050b1c7e2b928801701)) (WD 37 (jI 132229 0x14409a6) (jI 934801 0x298673e45615c778100033d2f2773c26c5213c19b))) (WD 37 (jI 132229 0x14409a6) (WD 36 (WD 38 (WD 39 (jI 934801 0x159535e6ae3bc080019e9793b9e1362909e0cd338) (WD 40 (jI 664464 0x333baac3e14400d9f6f934627b067798) (jI 397963 0xe29eace04fa919a1))) (jI 803728 0x3b8a6bc95a100033d2f3f0e1365227866b38)) (jI 803727 0x2c338e0f262100036f3f23104506219b)))) (jI 398470 0x3c292c4044)) (jI 656018 0x1b4cfc1810e850df9e3c1a3007b26979830))) (WD 34 (WD 33 (WD 38 (jI 397963 0xf009baa047a91985341) (WD 25 (jI 803728 0x3bbf0f65da100030ceb4bcfc384d5e9c619b) (WD 41 (WS 13 3 0x4149098822) (WD 37 (jI 799634 0x7396027806005aa5a0f802c0b8024f0a5643040) (jI 668562 0xe6faff006015f00582e00d3c5c35243040))))) (jI 803730 0xbe25b705020b6be8c2b801b111569289664158b0)) (jI 934799 0x8fa6020e201467ecfda008f1a5970e060))) (jI 799375 0xfd608e402abf207e02324e803e5bc1d30)))) (jI 660112 0xe973e1e3e13e013003429481c35))
  h (by decide +kernel)
private def tble8dT:=(pZB 24 (pZB 12 (pZB 6 (pZB 3 nPFh (pZB 4 nPAk (pZB 5 (pZL (pZQ (pZA nPDo nPG))) nPCD))) (pZB 9 (pZB 7 (pZL (pZQ (pZA (pZA nPAZ nPV) nPD))) (pZB 8 (pZL (pZQ (pZA (pZA nPBf nPM) nPI))) nP5)) (pZB 10 (pZL (pZQ (pZA (pZA nPFi nPBk) nPN))) (pZB 11 nPAI nPAg)))) (pZB 18 (pZB 15 (pZB 13 nPC5 (pZB 14 nPC6 (pZL (pZQ (pZA (pZA (pZA (pZA nPE nPD) nPCc) nPN) nPm))))) (pZB 16 (pZL (pZQ (pZA (pZA (pZA (pZA nPA nPI) nPBh) nPO) nPo))) (pZB 17 nPCl (pZL (pZQ (pZA nP0 nPC)))))) (pZB 21 (pZB 19 (pZL (pZQ (pZA nPEb nPF))) (pZB 20 (pZL (pZQ (pZA nPCJ nPBl))) nPC8)) (pZB 22 (pZL nPBb) (pZB 23 (pZL (pZQ (pZA nPM nPG))) nPAO))))) (pZB 36 (pZB 30 (pZB 27 (pZB 25 (pZL nPAw) (pZB 26 (pZL nPCP) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPk nPAY) nPAi) nPD) nPO)) (pZQ (pZA (pZA (pZA nPAY nPK) (pZC (8) 14)) nPD)))))) (pZB 28 (pZL nPDa) (pZB 29 (pZL (pZQ (pZA nPr nP0))) (pZL (pZQ (pZA (pZA nPCT nPM) nPC)))))) (pZB 33 (pZB 31 (pZL (pZQ (pZA (pZA nPEA nPV) nPF))) (pZB 32 nP9 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCb (pZC (-16) 1)) (pZC (-32) 5)) (pZC (-4) 9)) (pZC (19) 10)) (pZC (4) 11)) (pZC (-26) 12)) (pZC (-15) 13)) nPCf) (pZC (26) 17)) (pZC (7) 18)) nPm))))) (pZB 34 nPAU (pZB 35 (pZL nPEj) nPq)))) (pZB 42 (pZB 39 (pZB 37 (pZL nPEi) (pZB 38 (pZL nPGN) nPAf)) (pZB 40 nPCB (pZB 41 nPAv (pZL (pZO (pZQ nPCi) (pZQ nPDn)))))) (pZB 45 (pZB 43 (pZL (pZO (pZQ (pZA nPB nPE)) (pZQ nPA))) (pZB 44 (pZL nPFc) nPB3)) (pZB 46 nPBe (pZB 47 nPAu nPBD))))))
private def bKL:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 6 1 1
private theorem certe8dT (c:Int.Internal.Linear.Context) (h:present c tble8dT) : False :=
 sumFalse c tble8dT
  (bKL 0xd234450fd216afa417a6007df2fc054895778a2c880f500c42930bfe642b121b17c2910595f1e044677c2f402a222adf132100f480621c905ff6be023be2401d3e23019e3e0f648896672a945240284e482dfa128e0f8240193e40cf1f1ce011a29b944094a64028ce482bf4f6c52b07c44000e8f86605dc9b27c0f474d93e00c13920bbc82ec009f929442c840100e2c18fb540fc925fa900391e0f90a787c1f62444599b508d440304e4c2ffb9ffa63cf829081645f3221997c4bd00b2011a99c4a46a2020a7241a7ca3f1edfe284c841c4fc1fb5f87e0fdd838e8e1c5bc0c000e43930cfef0fc1f807ffe104c841c4fc1fcf1113f07e8c5cf0bc1ade06000721ca071edb34c11400816100df10f057bfa120031f0f0669bcf0f3603173018f19800c43930c3e854b8f8163f211c427905108707882010291a107f9a5364ff4240063e1e6be7879a818b081c50ad0080621c9861e42b04b88a2840a8688200c29160d7905d8013f2528859080201c5831e823e02a0040708077dfa51a1041625e17c9119af85f402a222563d244ac4000721c9867f3a85c1ff00fe7f0a8205833dbca483172bc5e804c804aa0098c3f2a901262930ebe158a9f694d90fda40647daf87e0b188d21a50ad02018472215f90ac12e228a102a1a208030a45835e2886e61000e008090e097afdb0bf6a2e2082c97e19afb01b1112b04b244ac80721c885fedae0a1fa2078fd2f22e17c0e3c97f85c1a08f997f82ff41cb880f115fb3c457c80b39c9889f2bf4a1f948868103a7ddf1f8581c9a547297ca840300e442dfbcfc3fdfca09908393f9e222fd98b9e1782b781800188724177e6982280102c201bf62d5cd7c5cd2fd1e4383e04bc8ff1184439a0ff03fd983282835003fa82b001463930ffcf896fed20327c56af8fc2c62690e5605a00288e4429fb83e24c7f00fcf6160781424855c82014471c11ff8944ae10fb05000347ccc964f6610da6925a94c80601c905fe823e02a0040708077d2151c7ec2034c80064f10ce76632c3c19fb30044e61a488f19401453920e7d4fc06711c822f4521c3c840204e301df4119040814029e21bb02f5f611cc013be5f62016e058b636554dab422006114a063f1a411e14882c97c909a2f8b3005130202d1a4e2744b44000721c9865f2a654a06cbd37d240625c1f20a787c1f624222c011bd06d42018472818fd6379e524804e4c27c9295793e27dd048f81285578a54caa80000e43940e3cc943fe24232081c7e1f35f9f0f9ac062d1a1c59f8d040394e4c33f1400df228d21006138604fe713f12fa248404c09724f9486b36c09f8501227824151a4348d400000931ca07bf4290b467880b20647c805c3f87c1f63c2244050ab0ce00611c9861e24bc06711c82274405163662010271a0ff905f1300fe13d965769210024924e2080511c784de291fc1908393f3e5e220dc3f1fd18997861cb78180018872618fa08c82040a014e5d)
  h (by decide +kernel)
private def tble8dL:=(pZB 25 (pZB 12 (pZB 6 (pZB 3 (pZB 1 nPAN (pZB 2 nPAH nPAO)) (pZB 4 nPEF (pZB 5 nPCD (pZL (pZQ (pZA (pZA nP0 nPV) nPC)))))) (pZB 9 (pZB 7 (pZL (pZQ (pZA (pZA nP6 nPM) nPF))) (pZB 8 nPEG nPAI)) (pZB 10 nPBX (pZB 11 nPC5 nPC6)))) (pZB 18 (pZB 15 (pZB 13 (pZL (pZQ (pZA (pZA (pZA (pZA nPE nPC) nPB7) nPG) nPN))) (pZB 14 (pZL (pZQ (pZA (pZA (pZA (pZA nPA nPF) nPBF) nPH) nPO))) nPA0)) (pZB 16 (pZL (pZQ (pZA nPDN nPD))) (pZB 17 (pZL (pZQ nPET)) nPFw))) (pZB 21 (pZB 19 nPCl (pZB 20 nPFx nPFy)) (pZB 23 (pZB 22 nPBR nPC8) (pZB 24 (pZL nPA5) (pZL (pZQ (pZA nPM nPJ)))))))) (pZB 37 (pZB 31 (pZB 28 (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPk nPAY) nPC) nPH))) (pZB 27 (pZL (pZQ (pZA (pZA (pZA nPf nPA4) nPF) nPG))) nPFz)) (pZB 29 (pZL (pZQ (pZA (pZA (pZA nPFa (pZC (5) 12)) nPAi) (pZC (-5) 17)))) (pZB 30 nP9 (pZL (pZO (pZQ nPd) (pZO nPBq (pZO (pZQ (pZA nPT nPM)) (pZO (pZQ nPk) (pZO (pZQ (pZA nPB nPS)) (pZO nPDu (pZO nPC9 (pZO nPCO nPDv)))))))))))) (pZB 34 (pZB 32 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPEf (pZC (-4) 9)) (pZC (19) 10)) (pZC (4) 11)) (pZC (-26) 12)) (pZC (-15) 13)) (pZC (-6) 14)) (pZC (26) 16)) (pZC (7) 17)) nPN))) (pZB 33 nPAU nPAd)) (pZB 35 nPq (pZB 36 nPCV nPBD)))) (pZB 43 (pZB 40 (pZB 38 (pZL (pZO (pZQ (pZA (pZK 11) nPG)) (pZQ (pZA nPB8 nPH)))) (pZB 39 nPAu (pZL (pZO (pZQ (pZA nPe nPI)) (pZQ (pZA nPt nPD)))))) (pZB 41 nPAe (pZB 42 nPCe nPB3))) (pZB 46 (pZB 44 (pZL nPDD) (pZB 45 nPBH (pZL nPGO))) (pZB 48 (pZB 47 nPAv (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPj nPS) nPE) nPD) nPP)) (pZQ (pZA (pZA (pZA (pZA nPu nPK) nPA) nPI) nPJ))))) (pZB 49 nPAf nPB4))))))
private def bKM:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem certe8dL (c:Int.Internal.Linear.Context) (h:present c tble8dL) : False :=
 sumFalse c tble8dL
  (WD 32 (bKM 0x857e38c28979a1d2f0bf4ad62a04e1664385912001c872016be246912a65ff67f11123c2887f71fa89c7ed611028c21b08f08683800929c806aff7e3012bc2c4db829a08330c890481811644fa21257225490ba5501453920f1e5a3bc27882b8310107603303647ebb91d32113c33001c272418bcaf291bd04199c8b613ed5d4f950245e120558a61540000394e48347964a8085682a40490030a4482ef4111048810028e0d) (WD 34 (WS 13 3 0x4111048810) (WD 35 (WD 36 (jI 525198 0x1e2404f24b1e0a10400214041801) (WD 39 (jI 533645 0x3ce73097289040009148406801) (jI 934546 0x15e3f22c1404c99a67428f005fcf11465156b66e))) (bKM 0x852263fdd85f9512f343a77e02b9828682cae330e1644800721c8060f78f1e4e27867e93729f91229c0108921229fa1284c639c019a1a4a0031001273920edf71001ffe783e5f2059047d0164069e1e0a92184028ce482c7bcbcaa01f9117dc1f988f447e8a64132764b045230018272016bde3c78f051f1c1b041f101a3e8880e378b42e381e18002092482b79e05440ba03051200a21a88030a4683af83c80401af0790b8035e0f200006bdeaaf00be6607e2200038808fe30121e24b08123000c44900b9e3808ff2f0b4523158ea33095800010271e113e0f202006bc1e42000d783c82c01ae579484f920cce45b09f6af1409178481555e9530aa00001ca7241a3e43c78f1e3cbd805fe2e019ae8b378194a015afe8a911282866ad8c1421200498a40357d219ff13784fe0914e0084490918fe8494f09e04c639c019a1a4a0031001473930fdef1e3cc43987fc9f3bd2b900c8a4021b2be813b91d3509ca6b8001c672419bc742ff06380beb3204c4024487d1009f24fac00867a6502b5e000494e483a78ff93e77a57201cc31290086cafa04ee474d42729ae000719c9066f83c80401af7f831c05f599006d130009121f44327ce00433d32815a3a6024a7221bbea4110081c1141080040101230197c1e40000d79982ff23f3b12845e341d52fccc0a0d01649c628702c84800411240337a0c084c415014720f93be05d8180af08008780e2c0f16c7ea3bcf4445d0bb026801453920e9f079010035e0f210006bc1e41600d7a14a60df957c20cce469f4407b94fa50c41e1702aa5e92982a80000829c906ef78f2a5678f2c5a78f1e3cbc4645df99e007647d0134f934164f32954200142724153e44170081c114108004010123019796cfcef800c419027900375e2c0a2e3449430d080621c905cf83c80401af4924fcdf803386410fa013c9f5428e3008c336018672416be0f200006baa8a0f7807e105720119d05a09e1eaee5c216906499c00729c8866fa89de0ab56fb042b10043254570344f5ec4e1bd6a1049b001263920d9eef055ab7d82158800a8064a8ae0689ebd89c37ad4209360024c7241b3e0f202006b8a1e13b8103b88a082a1a008030a4683cf43d00910040584039f079080035e0f20b006b899e02b9258f050820010a020c0080401c7046f2bf5244199c8b609f057a9f2a048bc240554bd25305500001053920d9e5d))))
  h (by decide +kernel)
theorem xe8d74
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w≤r+2*i ∨ w+e≤r+g+i)
 (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤a)
 (tn:u=0 → 0<n → 4*((e+n)/4)-e≤tw)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr) :
 0≤15*k+6*r-21*e-7*w-4*g+26*i-26*v+a-(a%2)+4*(4*D)+2*(g-g%16)+z+2*(if 0<g then e else 0)+4*cr := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 ≤ e := by clear * - en;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ r := by clear * - rn;omega
  have f9 : 0 ≤ i+k := by clear * - ki;omega
  have f10 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f11 : 0 ≤ a := by clear * - an;omega
  have f12 : 0 ≤ z := by clear * - zn;omega
  have f13 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f14 : 0 ≤ (-8)*(z/8)+z := by clear * - zd;omega
  have f15 : 0 ≤ (8)*(z/8)+(-z) := by clear * - zd;omega
  have f16 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f17 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f18 : 0 ≤ 1+D := by clear * - lo;omega
  have f19 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f20 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f21 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f22 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f23 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f24 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f25 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f26 : (0 ≤ (-a)+(-2)*g+k+(2)*w ∨ 0 ≤ (2)*k+(-r)+(2)*w) := by clear * - sh;omega
  have f27 : (0 ≤ (2)*i+r+(-2)*w ∨ 0 ≤ (-e)+g+i+r+(-w)) := by clear * - sp;omega
  have f28 : 0 ≤ g := by clear * - g0;omega
  have f29 : 0 ≤ (-g) := by clear * - g0;omega
  have f30 : 0 ≤ i+r+(-w) := by clear * - wi;omega
  have f31 : (0 ≤ (-v) ∨ 0 ≤ (-2)+r) := by clear * - z3 ii vn iv;omega
  have f32 : (0 ≤ (-w) ∨ (0 ≤ (-1)+i ∨ 0 ≤ (-2)+a)) := by clear * - pol g0;first | omega | (by_contra! tmp;have a0:=pol (by omega);omega)
  have f33 : 0 ≤ cr := by clear * - crn;omega
  have f34 : 0 ≤ (-1)+(-2)*(a/2)+(-16)*D+(-32)*(g/16)+(-4)*cr+(21)*e+(4)*g+(-26)*i+(-15)*k+(-6)*r+(26)*v+(7)*w+(-z) := by clear * - bad g0;omega
  have f35 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f36 : (0 ≤ (-1)+(-(u/4)) ∨ 0 ≤ (u/4)) := _p84x1_c0 _
  have f37 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f38 : (0 ≤ (-1)+(-(g/16)) ∨ 0 ≤ (g/16)) := _p84x1_c0 _
  have f39 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f40 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f41 : (0 ≤ (-(z/8)) ∨ 0 ≤ (-1)+(z/8)) := _p84x1_c1 _
  have f42 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := _p84x1_c1 _
  have f43 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := _p84x1_c1 _
  have f44 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f45 : (0 ≤ (-1)+(-(u/2))+(z/8)+(-e)+k ∨ 0 ≤ (u/2)+(-(z/8))+e+(-k)) := by clear * - ;omega
  have f46 : (0 ≤ (-w) ∨ 0 ≤ (-1)+w) := _p84x1_c1 _
  have f47 : (0 ≤ (-1)+(-(u/2))+(z/8) ∨ 0 ≤ (u/2)+(-(z/8))) := by clear * - ;omega
  have f48 : (0 ≤ (-1)+(-w) ∨ 0 ≤ w) := _p84x1_c0 _
  have f49 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f50 : (0 ≤ 1+(-((r-e)/2)) ∨ 0 ≤ (-2)+((r-e)/2)) := _p84x1_ck 1 (-2) _ rfl
  have f51 : (0 ≤ (-2)+(-u) ∨ 0 ≤ 1+u) := _p84x1_ck (-2) 1 _ rfl
  have f52 : (0 ≤ (-1)+(-k) ∨ 0 ≤ k) := _p84x1_c0 _
  have f53 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f54 : (0 ≤ (-(a/2)) ∨ 0 ≤ (-1)+(a/2)) := _p84x1_c1 _
  exact certe8dA (pZB 10 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZB 4 (pZL (g/16)) (pZL ((r-e)/2))))) (pZB 7 (pZB 6 (pZL (u/4)) (pZL (u/2))) (pZB 8 (pZL (z/8)) (pZB 9 (pZL a) (pZL b))))) (pZB 15 (pZB 12 (pZB 11 (pZL cr) (pZL e)) (pZB 13 (pZL g) (pZB 14 (pZL i) (pZL k)))) (pZB 17 (pZB 16 (pZL r) (pZL u)) (pZB 18 (pZL v) (pZB 19 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,f33⟩⟩⟩,⟨⟨f34,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩⟩,⟨⟨⟨f41,⟨f42,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f5 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 ≤ i+k := by clear * - ki;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ a := by clear * - an;omega
  have f10 : 0 ≤ z := by clear * - zn;omega
  have f11 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f12 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f13 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f15 : 0 ≤ 1+D := by clear * - lo;omega
  have f16 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f17 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f18 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f19 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f20 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f21 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f22 : 0 ≤ (-z) := by clear * - zz;omega
  have f23 : 0 ≤ (-g)+r := by clear * - far;omega
  have f24 : (0 ≤ (-2)*g+r+w ∨ 0 ≤ (-2)*g+i+r) := by clear * - far;omega
  have f25 : (0 ≤ i+r+(-w) ∨ 0 ≤ a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f26 : 0 ≤ cr := by clear * - crn;omega
  have f27 : 0 ≤ (-1)+(-2)*(a/2)+(-16)*D+(-32)*(g/16)+(-4)*cr+(19)*e+(4)*g+(-26)*i+(-15)*k+(-6)*r+(26)*v+(7)*w+(-z) := by clear * - bad ge;omega
  have f28 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f29 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f30 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f31 : (0 ≤ 9+(-w) ∨ 0 ≤ (-10)+w) := _p84x1_ck 9 (-10) _ rfl
  have f32 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f33 : (0 ≤ 4+(-((r-e)/2)) ∨ 0 ≤ (-5)+((r-e)/2)) := _p84x1_ck 4 (-5) _ rfl
  have f34 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f35 : (0 ≤ 4+(-k) ∨ 0 ≤ (-5)+k) := _p84x1_ck 4 (-5) _ rfl
  have f36 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f37 : (0 ≤ 4+(-((r-e)/2))+(-e) ∨ 0 ≤ (-5)+((r-e)/2)+e) := by clear * - ;omega
  have f38 : (0 ≤ 1+(-u) ∨ 0 ≤ (-2)+u) := _p84x1_ck 1 (-2) _ rfl
  have f39 : (0 ≤ 7+(-w) ∨ 0 ≤ (-8)+w) := _p84x1_ck 7 (-8) _ rfl
  have f40 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f41 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  exact certe8dB (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZL (g/16)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL (u/2))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL cr))))) (pZB 13 (pZB 11 (pZB 10 (pZL e) (pZL g)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,⟨f16,f17⟩⟩,⟨f18,⟨f19,f20⟩⟩⟩⟩⟩,⟨⟨⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩,⟨⟨f26,f27⟩,⟨f28,⟨f29,f30⟩⟩⟩⟩,⟨⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩,⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩⟩⟩⟩
 ·have tn:=tn (by omega) (by omega)
  simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ r := by clear * - rn;omega
  have f9 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 ≤ a := by clear * - an;omega
  have f11 : 0 ≤ z := by clear * - zn;omega
  have f12 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f13 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f14 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f16 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f17 : 0 ≤ (-2)*(n/2)+n := _p84x1_dp2 _
  have f18 : 0 ≤ 1+(2)*(n/2)+(-n) := _p84x1_dm2 _
  have f19 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f20 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f21 : 0 ≤ (-z) := by clear * - zz;omega
  have f22 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f23 : 0 ≤ u := by clear * - near;omega
  have f24 : 0 ≤ (-u) := by clear * - near;omega
  have f25 : 0 ≤ (-1)+n := by clear * - near;omega
  have f26 : (0 ≤ (-a)+(-2)*g+(4)*n+r+w ∨ 0 ≤ (-2)*g+i+(8)*n+r) := by clear * - near;omega
  have f27 : (0 ≤ (-v) ∨ 0 ≤ (-2)+r) := by clear * - near ii iv vn;omega
  have f28 : 0 ≤ D+(-2)*(n/2) := by clear * - near;omega
  have f29 : 0 ≤ (-4)*((e+n)/4)+e+n := by clear * - tn;omega
  have f30 : 0 ≤ 3+(4)*((e+n)/4)+(-e)+(-n) := by clear * - tn;omega
  have f31 : 0 ≤ cr := by clear * - crn;omega
  have f32 : 0 ≤ (-1)+(-2)*(a/2)+(-16)*D+(-32)*(g/16)+(-4)*cr+(19)*e+(4)*g+(-26)*i+(-15)*k+(-6)*r+(26)*v+(7)*w+(-z) := by clear * - bad ge;omega
  have f33 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f34 : (0 ≤ 3+(-((r-e)/2)) ∨ 0 ≤ (-4)+((r-e)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f35 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f36 : (0 ≤ 1+(-(n/2)) ∨ 0 ≤ (-2)+(n/2)) := _p84x1_ck 1 (-2) _ rfl
  have f37 : (0 ≤ 1+(-w) ∨ 0 ≤ (-2)+w) := _p84x1_ck 1 (-2) _ rfl
  have f38 : (0 ≤ (-((e+n)/4)) ∨ 0 ≤ (-1)+((e+n)/4)) := _p84x1_c1 _
  have f39 : (0 ≤ (-(n/2)) ∨ 0 ≤ (-1)+(n/2)) := _p84x1_c1 _
  have f40 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f41 : (0 ≤ 1+(-k) ∨ 0 ≤ (-2)+k) := _p84x1_ck 1 (-2) _ rfl
  have f42 : (0 ≤ (-1)+(-k) ∨ 0 ≤ k) := _p84x1_c0 _
  have f43 : (0 ≤ 8+(-g) ∨ 0 ≤ (-9)+g) := _p84x1_ck 8 (-9) _ rfl
  have f44 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f45 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := _p84x1_c1 _
  have f46 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f47 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := _p84x1_c1 _
  exact certe8dT (pZB 10 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZB 4 (pZL ((e+n)/4)) (pZL (n/2))))) (pZB 7 (pZB 6 (pZL (g/16)) (pZL ((r-e)/2))) (pZB 8 (pZL a) (pZB 9 (pZL b) (pZL cr))))) (pZB 15 (pZB 12 (pZB 11 (pZL e) (pZL g)) (pZB 13 (pZL i) (pZB 14 (pZL k) (pZL n)))) (pZB 17 (pZB 16 (pZL r) (pZL u)) (pZB 18 (pZL v) (pZB 19 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24,⟨f25,f26⟩⟩,⟨f27,⟨f28,f29⟩⟩⟩,⟨⟨f30,⟨f31,f32⟩⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩,⟨⟨f42,⟨f43,f44⟩⟩,⟨f45,⟨f46,f47⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f5 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f8 : 0 ≤ a := by clear * - an;omega
  have f9 : 0 ≤ z := by clear * - zn;omega
  have f10 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f11 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f12 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f14 : 0 ≤ 1+D := by clear * - lo;omega
  have f15 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f16 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f17 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f18 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f19 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f20 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f21 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f22 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f23 : 0 ≤ (-z) := by clear * - zz;omega
  have f24 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f25 : 0 ≤ (-a)+(-2)*g+r+w := by clear * - high;omega
  have f26 : 0 ≤ a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f27 : 0 ≤ i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f28 : 0 ≤ 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f29 : 0 ≤ cr := by clear * - crn;omega
  have f30 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f31 : 0 ≤ (-1)+(-2)*(a/2)+(-16)*D+(-32)*(g/16)+(-4)*cr+(19)*e+(4)*g+(-26)*i+(-15)*k+(-6)*r+(26)*v+(7)*w+(-z) := by clear * - bad ge;omega
  have f32 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f33 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f34 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f35 : (0 ≤ 2+(-((r-e)/2)) ∨ 0 ≤ (-3)+((r-e)/2)) := _p84x1_ck 2 (-3) _ rfl
  have f36 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f37 : (0 ≤ 11+(-w) ∨ 0 ≤ (-12)+w) := _p84x1_ck 11 (-12) _ rfl
  have f38 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f39 : (0 ≤ 2+(-u) ∨ 0 ≤ (-3)+u) := _p84x1_ck 2 (-3) _ rfl
  have f40 : (0 ≤ (-1)+(-(u/4)) ∨ 0 ≤ (u/4)) := _p84x1_c0 _
  have f41 : (0 ≤ 3+(-((r-e)/2)) ∨ 0 ≤ (-4)+((r-e)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f42 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f43 : (0 ≤ 3+(-k) ∨ 0 ≤ (-4)+k) := _p84x1_ck 3 (-4) _ rfl
  have f44 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := _p84x1_c1 _
  have f45 : (0 ≤ 7+(-w) ∨ 0 ≤ (-8)+w) := _p84x1_ck 7 (-8) _ rfl
  have f46 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f47 : (0 ≤ 3+(-i)+(-k)+u+v ∨ 0 ≤ (-4)+i+k+(-u)+(-v)) := by clear * - ;omega
  have f48 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f49 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  exact certe8dL (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZL (g/16)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL (u/4))) (pZB 7 (pZL (u/2)) (pZB 8 (pZL a) (pZL b))))) (pZB 14 (pZB 11 (pZB 10 (pZL cr) (pZL e)) (pZB 12 (pZL g) (pZB 13 (pZL i) (pZL k)))) (pZB 16 (pZB 15 (pZL r) (pZL u)) (pZB 17 (pZL v) (pZB 18 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨f37,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩⟩
private def tble8dfA:=(pZB 35 (pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nPBX nPAP) (pZB 3 (pZL (pZQ (pZA nPDO (pZD 23)))) nP5)) (pZB 6 (pZB 5 (pZL (pZQ nPCH)) (pZL (pZQ (pZA (pZA nPAp nPI) nPi)))) (pZB 7 (pZL (pZQ (pZA (pZA nPAh nPD) nPc))) nPBL))) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ (pZA nPO nPo))) (pZL (pZQ (pZA (pZA (pZA (pZA nPF (pZC (3) 18)) nPCK) (pZC (-4) 23)) nPz)))) (pZB 11 nPAB (pZL (pZQ (pZA (pZC (-8) 12) nPAx))))) (pZB 14 (pZB 13 (pZL (pZQ (pZA (pZC (8) 12) nPA9))) (pZL (pZQ (pZA (pZA (pZA (pZA nPm nPi) (pZC (4) 22)) nPz) nPA9)))) (pZB 15 (pZL (pZQ (pZA (pZA (pZA (pZA nPo nPc) (pZC (-4) 22)) nPy) nPAx))) (pZB 16 (pZL (pZQ (pZA nPEk nP7))) (pZL (pZQ (pZA nPAY nP7)))))))) (pZB 26 (pZB 21 (pZB 19 (pZB 18 (pZL (pZQ (pZA nPEl nP3))) nPGP) (pZB 20 nPGQ (pZL (pZQ (pZA nPBU nP7))))) (pZB 23 (pZB 22 (pZL (pZQ (pZA nPDP nP3))) (pZL (pZQ (pZA (pZA (pZK 15) (pZC (16) 7)) nPG)))) (pZB 24 nPAk (pZB 25 (pZL nPA1) (pZL (pZQ (pZA (pZA nPO nPi) nPz))))))) (pZB 30 (pZB 28 (pZB 27 (pZL (pZQ (pZA (pZA (pZC (-4) 9) nPD) nP3))) (pZL (pZQ (pZA (pZA (pZA nPj (pZC (4) 9)) nPI) nP7)))) (pZB 29 (pZL (pZQ (pZA nPp nPO))) (pZL (pZQ (pZA (pZA (pZA nPp nPA) nPA8) nPh))))) (pZB 32 (pZB 31 (pZL (pZQ (pZA (pZA (pZA nPn nPE) nPAK) nPg))) (pZL (pZQ (pZA nPP nPO)))) (pZB 33 (pZL (pZQ (pZA (pZA nP0 nPI) nPP))) (pZB 34 (pZL (pZQ (pZA (pZA nP6 nPD) nPJ))) (pZL (pZQ (pZA nPJ nPi))))))))) (pZB 52 (pZB 43 (pZB 39 (pZB 37 (pZB 36 nPB1 (pZL (pZQ (pZA nPL nPh)))) (pZB 38 (pZL (pZQ (pZA (pZA nPBj nPJ) nPi))) (pZL (pZQ (pZA (pZA nPCC nPP) nPc))))) (pZB 41 (pZB 40 nPDQ nP8) (pZB 42 (pZL (pZQ (pZA (pZA nPp nPAZ) nPz))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPAc nPn) nPI) nPJ) nPH) nPBd) nPz)))))) (pZB 47 (pZB 45 (pZB 44 (pZL (pZQ (pZA (pZA nPn nPBf) nPy))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDR (pZC (3) 5)) (pZC (-32) 7)) (pZC (6) 15)) nPH) (pZC (-12) 18)) nPBr) (pZC (-8) 20)) (pZC (11) 23)) (pZC (5) 24))))) (pZB 46 nPq nPGR)) (pZB 49 (pZB 48 (pZL nPD6) nPBJ) (pZB 50 nPAT (pZB 51 (pZL nPDz) nPBx))))) (pZB 61 (pZB 56 (pZB 54 (pZB 53 (pZL nPDs) (pZL nPCo)) (pZB 55 nPB4 nPB3)) (pZB 58 (pZB 57 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPB nPp) nPY) nPD) nPA8) (pZC (-3) 18)) nPCx) nPc) (pZC (3) 23)) nPy)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPn nPa) nPI) nPAK) (pZC (3) 18)) nPCK) nPi) (pZC (-3) 23)) nPz)))) (pZL (pZO (pZQ (pZD 23)) (pZQ (pZA nPB (pZV 23)))))) (pZB 59 nPAo (pZB 60 (pZL (pZO (pZQ (pZA nPT nPz)) (pZQ (pZA nPL nPy)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPl nPn) (pZC (6) 7)) nPI) nPO) nPi) (pZC (-2) 23)) nPz)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPBW nPp) (pZC (-6) 7)) nPD) nPN) nPc) (pZC (2) 23)) nPy)))))))) (pZB 65 (pZB 63 (pZB 62 (pZL nPCt) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPT nPBg) nPS) nPN) nP7)) (pZQ (pZA (pZA (pZA (pZA nPL nPA2) nPK) nPO) nP3))))) (pZB 64 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPT nPAQ) nPK) nPN) nPc) nP3) nPy)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPL nPAa) nPS) nPO) nPi) nP7) nPz)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDB nPl) (pZC (3) 7)) nPAQ) nPK) nPI) nPJ) nPO) nPo) nP3) (pZD 23))) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZD 0) nPs) (pZC (-3) 7)) nPAa) nPS) nPD) nPP) nPN) nPm) nP7) (pZV 23))))))) (pZB 67 (pZB 66 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPB nPBP) nPAQ) nPQ) nP3)) (pZQ (pZA (pZA (pZA nPAX nPAa) nPd) nP7)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPB nPf) nPX) nPM) nPd)) (pZQ (pZA (pZA (pZA nPk nPR) nPV) nPQ))))) (pZB 68 (pZL (pZO (pZQ (pZA nPEa nP3)) (pZQ (pZA (pZA nPDK nPS) nP7)))) (pZB 69 (pZL nPEj) (pZL nPGS))))))))
private def bKN:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 7 1 1
private theorem certe8dfA (c:Int.Internal.Linear.Context) (h:present c tble8dfA) : False :=
 sumFalse c tble8dfA
  (bKN 0xb4b8bcc0c90c3f021ff383e1040154510d134e70c711008554014472816ff8087bf3604e09c2810aa9292c318d888881031c808a03080721ca86dffd002c0102b0606fe3a08191002034201fec0c4c8cd0cfc087fe058164800c98c58669c7061d2a8c200144920167b53d3a19117e058164800c98fb934040880051247047e5f4d47c0bf39200aa28b00475cc300b8aa6d001447261678ea800ff8bfcf93818ba9a9adb58f88080185279507000721ca067ee510980efcbf840144e2fbea198b4e2ce8aa6500146722157bd3a453f0a0fd57267fd0800100978570f350aa3680051a47857e7805736d0bf08e0bc9890db1111a24e4237011124312c04043001c872c1d7d07f52e4dddfa10002012f087e3c3cd42545680061a4785be2b2ee9a43f4b87c1000804b8662d79f3e2014672014f9d2a980b07e0b87180b30151024201b0808143e00051a4985fed08c151fc9260442111162404dc7a406d4181900186726167b5482c41f92d200c7006fdb1d568104400511c804bed8dd0cfee828ff15c88006810087e34e2c0c2d2a8da0014692016fff208887f1964c042847c78115162384848102188200a80061a4a86be989163fa02403f280478204723db0a22014272213fb73839437e03fe07e25920032a29619a71c1874aa2d80051248057eeccfbe82550586e2881fe8700c04fc675783c390e4281146e0202020a9241d7ba08185260fcd0200e04b30a343922a8005124784befc61830a07e7010099220f142a109200144920137ba1c249214fd9881003f008e202f8e0050947847ef0f431aadf816059200326320cd877260014491c127be3f404142431381e6384b21e10403a0040b08c594360050a4884ffec0a8451017a29ce208009000c291c0f7e0360148802034201ffc602e596126037d1c010e808e00c071a107e828e030b56532b11c320083d18040246843fc11fb1d6041046600c090e0b7bc0047e1bb025e80030a4382de24401409202420a3007fb84e00c291a0ff9e4208598115006f8414b880201c783bf08b19c1320040b0c087ff400b0040ac181be42682d080040b0a07fe3a08191002034201fe826e0280040708077a0b482640a014e4f)
  h (by decide +kernel)
private def tble8dfB:=(pZB 27 (pZB 13 (pZB 6 (pZB 3 (pZB 1 nP5 (pZB 2 nPAA nPBL)) (pZB 4 (pZL (pZQ (pZA nPCH nPc))) (pZB 5 nPAN (pZL nPCI)))) (pZB 9 (pZB 7 (pZL (pZQ (pZA (pZA nPAp nPS) nPH))) (pZB 8 (pZL (pZQ (pZA (pZA nPAh nPK) nPG))) (pZL (pZQ (pZA (pZA (pZA (pZA nPd (pZC (3) 15)) nPAK) (pZC (-4) 20)) nPh))))) (pZB 11 (pZB 10 nPAC nPBs) (pZB 12 (pZL (pZQ (pZA (pZC (8) 5) nPF))) (pZL (pZQ (pZA (pZA (pZA (pZA nPJ nPH) (pZC (4) 19)) nPh) nP3))))))) (pZB 20 (pZB 16 (pZB 14 (pZL (pZQ (pZA (pZA (pZA (pZA nPP nPG) nPBr) nPg) nP7))) (pZB 15 nPCg (pZL (pZQ (pZA (pZA nPl nPAQ) nPo))))) (pZB 18 (pZB 17 (pZL (pZQ (pZA (pZA nPL nPAa) nPm))) (pZL (pZQ (pZA nPAn nPV)))) (pZB 19 (pZL (pZQ (pZA nPCv nPBP))) (pZL (pZQ (pZA nPv nPC)))))) (pZB 23 (pZB 21 (pZL nPEV) (pZB 22 nPDq (pZL (pZQ (pZA nPK nPc))))) (pZB 25 (pZB 24 (pZL (pZQ (pZA nPF nPH))) (pZL (pZO (pZQ (pZA (pZA nPD nPH) nPh)) (pZQ (pZA (pZA (pZA nPM nPAb) nPG) nPh))))) (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPZ nPM) nPBN) nPN))) (pZL (pZQ (pZA (pZA (pZA nPU nPV) nPAr) nPO)))))))) (pZB 41 (pZB 34 (pZB 30 (pZB 28 (pZL (pZQ (pZA (pZA nP0 nPS) nPA))) (pZB 29 (pZL (pZQ (pZA (pZA nP6 nPK) nPE))) (pZL (pZQ (pZA nPE nPH))))) (pZB 32 (pZB 31 nPBX (pZL (pZQ nPDO))) (pZB 33 (pZL (pZQ (pZA (pZA nPBj nPE) nPH))) (pZL (pZQ (pZA (pZA nPCC nPA) nPG)))))) (pZB 37 (pZB 35 nP8 (pZB 36 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPEm nPS) nPE) nPC) nPAs) nPh))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDR (pZC (3) 6)) (pZC (-32) 7)) nPC) (pZC (-12) 15)) nPBh) (pZC (-8) 17)) (pZC (11) 20)) (pZC (5) 21)))))) (pZB 39 (pZB 38 nPq (pZL (pZO (pZQ (pZA nPj nPa)) (pZQ (pZA nPu nPY))))) (pZB 40 nPCV nPAv)))) (pZB 48 (pZB 44 (pZB 42 (pZL (pZO (pZQ (pZA nPAG nPJ)) (pZQ (pZA nPAM nPP)))) (pZB 43 nPBx (pZL (pZO (pZQ nPEn) (pZQ (pZA nPT nPo)))))) (pZB 46 (pZB 45 nPBI (pZL (pZO (pZQ (pZA nPT nPm)) (pZQ (pZA nPL nPo))))) (pZB 47 (pZL nPEY) nPBJ))) (pZB 51 (pZB 49 (pZL (pZO (pZQ (pZA (pZK 13) nPU)) (pZQ (pZA nPDA nPZ)))) (pZB 50 (pZL nPDs) nPGT)) (pZB 53 (pZB 52 (pZL (pZO (pZQ (pZA nPAW nPF)) (pZQ (pZA nPAj nPC)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAD nPBB) nPb) nPU) (pZC (16) 7)) nPF) (pZC (6) 15)) nPAK) (pZC (3) 17)) (pZC (-5) 20)) (pZC (-2) 21))) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPB (pZD 0)) nPAm) nPW) nPZ) (pZC (-16) 7)) nPC) nPCf) nPA8) (pZC (-3) 17)) (pZC (5) 20)) (pZC (2) 21)))))) (pZB 54 (pZL (pZO (pZQ (pZA nPAL nPG)) (pZQ (pZA nP2 nPH)))) (pZL (pZO (pZQ (pZA nPw nPJ)) (pZQ (pZA nP1 nPP))))))))))
private def bKO:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 6 1 1
private theorem certe8dfB (c:Int.Internal.Linear.Context) (h:present c tble8dfB) : False :=
 sumFalse c tble8dfB
  (bKO 0x12a64eb57298bb140e0c02f82f8b92110245065052cf84019c19c9472561125815a00414e5c41fbd80817013f040b7245816ff2783de306d82e00288e4429fc59334017e8b0214282547829fe787364cd1305c00519c9055f40607c2e0234247902e17007a48d44832157c478609aa00370290030ca5c3afd1ab656160800ffcdad91823104a4525470134195f8502f05e4c6ca54944829800e4397103cb180779340e30c100a18133f89c0e50414dc002052502cf10208bc057c51410143442fac414a385082000823950aff028f84004f8ee020c8b848602404af8217030115243d2405200310e5c39f88c000184444002058804fde2c1008f6440358b14b9f360d080024ab020400200e502df162b8582001064a059fc706344861c040b000824920abf007468050f0608010162015ff00fd01215a980f9c32410420940820008239209bd856b0780271c8690027091b06c29455f0818b2255214201c28218018852c1bfa0b0856410014e27b8f146160548923988884877e6e172482c120e080a8b304028001ca72c1e7d0a4e26c130c0810200596163d5f9e1cd8b284ad4b00186728177d436e1b233084203a35ce00bfe9e1e00fce328c5b900a22960bfeb180010041c680202c3025e2fcf106558f0705050231482c401779ff7e3e961a16222a55402751d001ca530207985c4c20244b30c3101f38668c08a621000411ca051e3c3584a004090a077a094822409014e2d)
  h (by decide +kernel)
private def tble8dfT:=(pZB 26 (pZB 13 (pZB 6 (pZB 3 (pZB 1 nPAP (pZB 2 nPAC nPBL)) (pZB 4 nPAA (pZB 5 (pZL (pZQ (pZA (pZA nPE4 (pZC (-4) 20)) nPh))) nP9))) (pZB 9 (pZB 7 nPBs (pZB 8 (pZL (pZQ (pZA (pZC (8) 4) nPE))) (pZL (pZQ (pZA (pZA (pZA (pZA nPI nPH) (pZC (4) 19)) nPh) nP3))))) (pZB 11 (pZB 10 (pZL (pZQ (pZA (pZA (pZA (pZA nPD nPG) nPBr) nPg) nP7))) nPDp) (pZB 12 (pZL (pZQ (pZA nPDx nPJ))) (pZL (pZQ (pZA nPEh nPAh))))))) (pZB 19 (pZB 16 (pZB 14 (pZL (pZQ (pZA nPv nPA))) (pZB 15 (pZL (pZQ nPEg)) (pZL (pZQ (pZA nPQ nPc))))) (pZB 17 nPAg (pZB 18 (pZL nPBb) (pZL nPCO)))) (pZB 22 (pZB 20 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPX nPBN) nPCc) nPH) nPg)) (pZQ (pZA (pZA (pZA nPBN nPC) (pZC (8) 16)) nPH)))) (pZB 21 (pZL (pZQ (pZA nPl nPAX))) (pZL (pZQ (pZA (pZA (pZA nPn nPX) nPBG) nPO))))) (pZB 24 (pZB 23 (pZL (pZQ (pZA nPS nPH))) (pZL (pZQ nPDO))) (pZB 25 (pZL (pZQ (pZA (pZA nPCC nPK) nPG))) nP8))))) (pZB 39 (pZB 32 (pZB 29 (pZB 27 (pZL (pZQ (pZA (pZA nPp nPAZ) nPh))) (pZB 28 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPAc nPn) nPd) nPS) nPA) nPAs) nPh))) (pZL (pZQ (pZA (pZA nPn nPBf) nPg))))) (pZB 30 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDR (pZC (3) 5)) (pZC (-32) 8)) nPA) (pZC (-12) 14)) nPBF) (pZC (-8) 17)) (pZC (11) 20)) (pZC (5) 21)))) (pZB 31 nPq (pZL nPEW)))) (pZB 35 (pZB 33 nPAd (pZB 34 nPBJ nPCR)) (pZB 37 (pZB 36 (pZL nPDS) (pZL nPGU)) (pZB 38 nPE6 nPCQ)))) (pZB 46 (pZB 42 (pZB 40 nPBH (pZB 41 (pZL nPGO) (pZL nPE3))) (pZB 44 (pZB 43 (pZL nPD0) (pZL (pZO (pZQ (pZA (pZA nPw nPU) nPh)) (pZQ (pZA (pZA nP1 nPZ) nPg))))) (pZB 45 (pZL (pZO (pZQ nP3) (pZQ (pZA nPB nP7)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAG nPAE) nPl) nPBM) (pZC (8) 8)) nPE) (pZC (3) 14)) nPD) nPH) (pZC (-3) 20)) nPh)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPAM nPAR) nPs) (pZC (4) 4)) (pZC (-8) 8)) nPA) (pZC (-3) 14)) nPI) nPG) (pZC (3) 20)) nPg))))))) (pZB 49 (pZB 47 (pZL nPEj) (pZB 48 (pZL nPD3) (pZL (pZO (pZQ (pZA nPw nPG)) (pZQ (pZA nP1 nPH)))))) (pZB 51 (pZB 50 (pZL nPCo) (pZL nPEi)) (pZB 52 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPW nPU) nPf) nPCN) nPAb) nPD) nPH) nPm) nPc) nPh)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPEg nPZ) nPk) nPBo) nPAt) nPI) nPG) nPo) nPi) nPg)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPDh nPS) nPF) nPI) nPBd) nPg)) (pZQ (pZA (pZA (pZA (pZA (pZA nPU nPK) nPC) nPD) nPCy) nPh))))))))))
private def bKP:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 6 1 1
private theorem certe8dfT (c:Int.Internal.Linear.Context) (h:present c tble8dfT) : False :=
 sumFalse c tble8dfT
  (bKP 0x9a0429cf2f4cef08e802c05840c4f278fcd000410214100824920a3f40b41df100055589c9e607ce0825580040a47849f6961027801020040b1009fe66dc080403491d80050000004048e073ece5e880057728a1738009801852341df40f102880a029e1f6cc854c8482c245c500be280be13e084444141800581000410e5837f4109080832029d04041820b00a778f8c10160588de9e7ed0010821020800208e4423f810a246914a55ea9907e40375202001e8823017a2f9a4a2128400208a5429f7a6c4dcb24014c1032f94be32c20c00cb100823950a7ee584803fd50160588327b03e32411822820008239309ff00d42f264c08936141872e24bf1c883020c21404400519cb05ff5b1243e2f6a80512c5c2c65f607c6582182c65880411ca857f494995a7440224a2c2837e807832644acb0010072815790ca202faf1c18b007f3c334bc01ede3f99f2870a0cca54380072149871f304803fe0907570304460d060f011febf9fe3cbc7c2028a840310e5436f322394a8b52001100fd97eb8be197001c695100a33920b3c5809d2694808007a208d5d17cd41104081100208a582bf9843aa02c0b1064f4f3f19200210420420104726137d4ad62d5ca0401f7128518144a023204803f3c9003ccc082e201000c42940cfd478d3a2d4800400fd97eb8be197005459144028ce482bf68017d01584a9aa452004038c067d0a443c057102047e980a6e0a40204e3820f80031c0020584037c8450f0747035b07e2c3d5f9fe3ccc6c28a83800310e482df24c1710196727a79f8c900118408200082392097e54e1fd7067be9e0e5e0079c9c7c30cbaf1fe047f803e4642822a214c00e52960f3e81001be9825801e491c00c72d7e74430421091022005194b05ff27e017d202801e106095f50f868f93d9c1664d32014452c17fcc9c3c8bed202801e10612f51f01f007a5108c22010452c15f8f2004f480a00784184bd47c07c7c9442308804114b057e22130bac90053040c3341f0487c6a4834ca0d2014472816f8a31ceaf1c1a399455133c334bc01ede3f99f2870a214a5438007214a873f28c28208009987063c19bf5f105f3d59b0e2cf0b2018852a187a084840419014e82020c1058053a078814405014e4d)
  h (by decide +kernel)
private def tble8dfL:=(pZB 34 (pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nPAO nPAN) (pZB 3 nPB1 (pZL (pZQ (pZA nPEo nPh))))) (pZB 6 (pZB 5 nPAB (pZL (pZQ nPCi))) (pZB 7 (pZL (pZQ (pZA (pZA nPAQ nPE) nPO))) (pZL (pZQ (pZA (pZA nPAa nPA) nPN)))))) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ (pZA (pZA (pZA (pZA nPS (pZC (3) 16)) nPAs) (pZC (-4) 21)) nP3))) nPAA) (pZB 11 nPCh (pZL (pZQ (pZA (pZC (-8) 5) nPD))))) (pZB 14 (pZB 13 (pZL (pZQ (pZA (pZC (8) 5) nPI))) (pZL (pZQ (pZA (pZA (pZA (pZA nPG nPO) (pZC (4) 20)) nP3) (pZD 23))))) (pZB 15 (pZL (pZQ (pZA (pZA (pZA (pZA nPH nPN) (pZC (-4) 20)) nP7) (pZV 23)))) (pZB 16 nPCg (pZL (pZQ (pZA (pZA nPl nPBg) nPi)))))))) (pZB 25 (pZB 21 (pZB 19 (pZB 18 (pZL (pZQ (pZA (pZA nPL nPA2) nPc))) (pZL (pZQ (pZA nPAn nPd)))) (pZB 20 nPEp (pZL nPEV))) (pZB 23 (pZB 22 (pZL (pZQ (pZD 23))) (pZL (pZQ (pZA nPA nPh)))) (pZB 24 (pZL (pZQ (pZA (pZA (pZA nPd nPCX) nPO) nP7))) (pZL (pZQ (pZA (pZA (pZA nPQ nPBQ) nPN) nP3)))))) (pZB 29 (pZB 27 (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPP nPBc) (pZC (-4) 21)) nP3))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPe nPBN) nPB7) (pZC (5) 16)) (pZC (4) 18)) (pZC (-5) 22))))) (pZB 28 (pZL (pZQ (pZA (pZA (pZA nPZ nPQ) nPAt) nPm))) (pZL (pZQ (pZA (pZA (pZA nPU nPd) nPAb) nPo))))) (pZB 31 (pZB 30 (pZL (pZQ (pZA (pZA nP0 nPE) nPC))) (pZL (pZQ (pZA (pZA nP6 nPA) nPF)))) (pZB 32 nPAg (pZB 33 (pZL (pZQ nPEn)) (pZL (pZQ (pZA (pZA nPBj nPF) nPO))))))))) (pZB 51 (pZB 42 (pZB 38 (pZB 36 (pZB 35 (pZL (pZQ (pZA (pZA nPCC nPC) nPN))) nPDQ) (pZB 37 nP8 (pZL (pZQ (pZA (pZA nPZ nPAX) nP3))))) (pZB 40 (pZB 39 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPEm nPE) nPF) nPD) nPBc) nP3))) (pZL (pZQ (pZA (pZA nPU nPBP) nP7)))) (pZB 41 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDR (pZC (3) 6)) (pZC (-32) 8)) nPD) (pZC (-12) 16)) nPBk) (pZC (-8) 18)) (pZC (11) 21)) (pZC (5) 22)))) (pZL nPCo)))) (pZB 46 (pZB 44 (pZB 43 nPBT nPBi) (pZB 45 (pZL nPGV) nPq)) (pZB 48 (pZB 47 nPCV nPBS) (pZB 49 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPDf nPW) nPX) nPE) nPO)) (pZQ (pZA (pZA (pZA (pZA nPr nPb) nPR) nPA) nPN)))) (pZB 50 nPAU (pZL (pZO (pZQ (pZA nPj nPG)) (pZQ (pZA nPu nPH))))))))) (pZB 59 (pZB 55 (pZB 53 (pZB 52 nPBe (pZL nPF1)) (pZB 54 nPCB nPB4)) (pZB 57 (pZB 56 (pZL nPDL) (pZL (pZO (pZQ nPCL) (pZQ (pZA nPT nPQ))))) (pZB 58 (pZL (pZO (pZQ (pZA (pZA (pZA nPB (pZC (6) 5)) nPX) nPc)) (pZQ (pZA (pZA (pZC (-6) 5) nPR) nPi)))) (pZL (pZO (pZQ (pZA nPu nPk)) (pZQ (pZA nPj nPf))))))) (pZB 63 (pZB 61 (pZB 60 nPAo (pZL (pZO (pZQ (pZA nPe nPc)) (pZQ (pZA nPt nPi))))) (pZB 62 (pZL nPGW) nPAu)) (pZB 65 (pZB 64 (pZL nPGX) (pZL nPC4)) (pZB 66 (pZL (pZO (pZQ (pZA (pZK 15) nPG)) (pZQ (pZA nPBm nPH)))) (pZB 67 (pZL (pZO (pZQ (pZA nPAj nPk)) (pZQ (pZA nPAW nPf)))) (pZL (pZO (pZQ (pZA (pZK 12) nPU)) (pZQ (pZA nPCU nPZ)))))))))))
private def bKQ:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 7 1 1
private theorem certe8dfL (c:Int.Internal.Linear.Context) (h:present c tble8dfL) : False :=
 sumFalse c tble8dfL
  (bKQ 0x292d31302b2f2e33628d9563a31364dc228c91430ff93e0fbe4838e4e0a400619ca867ef8fd00af80fe475d47091c91da0a2082c0bc08ea5e4ee0eee4580e8c4d6a3a0810020a72c21fc14234160cf81fec82aa42130c7e1e3f1b848252f1b058c4a4e82380082249875f0da805f9a3f017e05b8a17ade0b9ae230000e89a4bbe0505c1730bb65b16202cc728217a1012ff34000379ebc9c1d8eb910800409c7849e307c460439614191114118315e70ce24353c62014472816ff60ac06f3b17e5508698478445058292c2d901478cac286000721ca86fe33d9c3f04c120134674c2e8e3c0ba60ce85334410160014492819fc3fc258743111139123325824be1ed80e2004293c385000721ca869ec8ccd0bd78df93416b053524032119f4e22324204b20412001c872818fb53610c13c8e4f8dfd9ed10c10acd189e1108c7c10b8180888da260a080821cb079edc4f783e3df76442aa4646a380234f042e060222968227880290020872c1cfbb393f16f13f15f17775f27097c179e01c5a09f0ff071e857ce036480378007224a87fef4df24203dd009e4d042004318200c071a10790ea993dfe516d03162992027ffb35902c00511c8853ef44524776abf35f2636442aa464421065630f0025f362218ac250020872a1d7a86d6c684fcffb2340244a246a40204633e007c4c6402fb000721ca86feecf07c35a61db768a0007e868a22e50b0de0fc650691d0a5494018672a1b78f8e0e427031c5fc180050a80409c683deb805e98ee7e3b88026001f46948ba8b1bc3f1f5a86a3a29a4c018652c1cfb42f5e37e4d05ac14d4900c8467d3888c90812c8104800721ca063ed4d8228083b9e327ecfbd0941f73f40e94103a200538c30122bbe048a7112374c729101c202ce72e267b74faf1a7d91e8482398820d06b160045af021380c023a320cc4c440a000929cb87fee040118205980140afa28644e0186b120f7b93a0a05ec1e2fc91be81215e4b8a74e8950c5fa62c4cdaa5c00619cb06bea1e1643fb5f2227f400463f3e7e9622f062cf6606231ae78360020872c1d79d22a01bd009cb422010026c08030146841e58b0b2c0b625f011c91604c01025180f7c808e7023c20fd1441458d8880409c603fe2e4e05702523005e02390ac4010271a0ffda1ac380102c201be8312149044053a0b4824409014ea82e1e06588e007ef1f01628028612810400104724147ac099c90a4a4c54e709af811d48114b6882c00409ca053eb4b9333b188a2933847e023cd324010271c0ffb037320245a3c005051046044dcafc799898c8182818e9a01880721cb86ff686b0e0040b0806fa0b4824409014e4d)
  h (by decide +kernel)
theorem xe8df74
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (mm:Mid72 i k r e w g a M)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (contact1:M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)≤2*r-e-a)
 (contact2:(M-w)%2=0) :
 0≤4*k+8*r-6*e-5*w-g+12*i-11*v+a-(a%2)+(4*D)+2*(g-g%16)+6*(if 0<g then e else 0)-3*M := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f3 : 0 ≤ e := by clear * - en;omega
  have f4 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f5 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 ≤ r := by clear * - rn;omega
  have f8 : 0 ≤ i+k := by clear * - ki;omega
  have f9 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 ≤ a := by clear * - an;omega
  have f11 : 0 ≤ (-8)*(z/8)+z := by clear * - zd;omega
  have f12 : 0 ≤ (8)*(z/8)+(-z) := by clear * - zd;omega
  have f13 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f15 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f16 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f17 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f18 : 0 ≤ (-2)*(a/2)+a := _p84x1_dp2 _
  have f19 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f20 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f21 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f22 : 0 ≤ 15+(16)*(g/16)+(-g) := _p84x1_dm16 _
  have f23 : 0 ≤ g := by clear * - g0;omega
  have f24 : 0 ≤ (-g) := by clear * - g0;omega
  have f25 : 0 ≤ i+r+(-w) := by clear * - wi;omega
  have f26 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f27 : 0 ≤ 3+(4)*((e-u)/4)+(-e)+u := _p84x1_dm4s _ _
  have f28 : 0 ≤ M+i := by clear * - mr;omega
  have f29 : 0 ≤ M+a+(-2)*fer+(-sy) := by clear * - fct;omega
  have f30 : 0 ≤ (-M)+(-a)+(2)*fer+sy := by clear * - fct;omega
  have f31 : 0 ≤ fer+i := by clear * - ferLo;omega
  have f32 : 0 ≤ (-2)*(fer/2)+(-e)+fer := by clear * - ferPar;omega
  have f33 : 0 ≤ (2)*(fer/2)+e+(-fer) := by clear * - ferPar;omega
  have f34 : 0 ≤ (-fer)+r := by clear * - ferHi;omega
  have f35 : 0 ≤ sy := by clear * - syLo;omega
  have f36 : 0 ≤ 1+(-sy) := by clear * - syHi;omega
  have f37 : 0 ≤ (-2)*((r-fer)/2)+(-fer)+r := by clear * - ;omega
  have f38 : 0 ≤ 1+(2)*((r-fer)/2)+fer+(-r) := by clear * - ;omega
  have f39 : 0 ≤ ((r-fer)/2)+(-2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f40 : 0 ≤ 1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f41 : 0 ≤ M+(-2)*((M-w)/2)+(-w) := by clear * - ;omega
  have f42 : 0 ≤ (-2)*(((r-fer)/2)/2)+(-M)+(-e)+(-fer)+g+(2)*r+(-w) := by clear * - contact1;omega
  have f43 : 0 ≤ (-M)+(2)*((M-w)/2)+w := by clear * - contact2;omega
  have f44 : 0 ≤ (-1)+(-2)*(a/2)+(-4)*D+(3)*M+(-32)*(g/16)+(6)*e+g+(-12)*i+(-4)*k+(-8)*r+(11)*v+(5)*w := by clear * - bad g0;omega
  have f45 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f46 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f47 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f48 : (0 ≤ (-1)+(-(((r-fer)/2)/2)) ∨ 0 ≤ (((r-fer)/2)/2)) := _p84x1_c0 _
  have f49 : (0 ≤ (-1)+(-(fer/2)) ∨ 0 ≤ (fer/2)) := _p84x1_c0 _
  have f50 : (0 ≤ (-1)+(-(g/16)) ∨ 0 ≤ (g/16)) := _p84x1_c0 _
  have f51 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f52 : (0 ≤ (-((r-fer)/2)) ∨ 0 ≤ (-1)+((r-fer)/2)) := _p84x1_c1 _
  have f53 : (0 ≤ 1+(-r) ∨ 0 ≤ (-2)+r) := _p84x1_ck 1 (-2) _ rfl
  have f54 : (0 ≤ (-fer) ∨ 0 ≤ (-1)+fer) := _p84x1_c1 _
  have f55 : (0 ≤ (-1)+(-((M-w)/2)) ∨ 0 ≤ ((M-w)/2)) := _p84x1_c0 _
  have f56 : (0 ≤ (-1)+M+((r-e)/2)+e+(-2)*fer+(-3)*i+(-2)*k+(-r)+(3)*v+w ∨ 0 ≤ (-M)+(-((r-e)/2))+(-e)+(2)*fer+(3)*i+(2)*k+r+(-3)*v+(-w)) := by clear * - ;omega
  have f57 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f58 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f59 : (0 ≤ (-2)+(-w) ∨ 0 ≤ 1+w) := _p84x1_ck (-2) 1 _ rfl
  have f60 : (0 ≤ D+(-M)+(6)*(g/16)+(-e)+i+r+(-2)*v+(-w) ∨ 0 ≤ (-1)+(-D)+M+(-6)*(g/16)+e+(-i)+(-r)+(2)*v+w) := by clear * - ;omega
  have f61 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := _p84x1_c1 _
  have f62 : (0 ≤ (-2)+(-2)*(u/4)+(-(z/8))+(-i)+u ∨ 0 ≤ 1+(2)*(u/4)+(z/8)+i+(-u)) := by clear * - ;omega
  have f63 : (0 ≤ (-2)+(-2)*((e-u)/4)+(z/8)+(-i)+(-r)+(-u)+w ∨ 0 ≤ 1+(2)*((e-u)/4)+(-(z/8))+i+r+u+(-w)) := by clear * - ;omega
  have f64 : (0 ≤ (-1)+(a/2)+D+(3)*(g/16)+(-2)*((e-u)/4)+(z/8)+(-e)+(-fer)+i+k+(-u)+(-v) ∨ 0 ≤ (-(a/2))+(-D)+(-3)*(g/16)+(2)*((e-u)/4)+(-(z/8))+e+fer+(-i)+(-k)+u+v) := by clear * - ;omega
  have f65 : (0 ≤ (-1)+(2)*(g/16)+(-2)*((e-u)/4)+(u/2)+(-u) ∨ 0 ≤ (-2)*(g/16)+(2)*((e-u)/4)+(-(u/2))+u) := by clear * - ;omega
  have f66 : (0 ≤ (-1)+(g/16)+(-((e-u)/4))+(u/4)+(-(u/2)) ∨ 0 ≤ (-(g/16))+((e-u)/4)+(-(u/4))+(u/2)) := by clear * - ;omega
  have f67 : (0 ≤ (u/2)+(z/8)+(-u) ∨ 0 ≤ (-1)+(-(u/2))+(-(z/8))+u) := by clear * - ;omega
  have f68 : (0 ≤ 3+(-((M-w)/2)) ∨ 0 ≤ (-4)+((M-w)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f69 : (0 ≤ (u/2)+(-(z/8)) ∨ 0 ≤ (-1)+(-(u/2))+(z/8)) := by clear * - ;omega
  exact certe8dfA (pZB 13 (pZB 6 (pZB 3 (pZB 1 (pZL (a/2)) (pZB 2 (pZL ((r-fer)/2)) (pZL (((r-fer)/2)/2)))) (pZB 4 (pZL D) (pZB 5 (pZL (fer/2)) (pZL M)))) (pZB 9 (pZB 7 (pZL ((M-w)/2)) (pZB 8 (pZL (g/16)) (pZL ((r-e)/2)))) (pZB 11 (pZB 10 (pZL ((e-u)/4)) (pZL (u/4))) (pZB 12 (pZL (u/2)) (pZL (z/8)))))) (pZB 19 (pZB 16 (pZB 14 (pZL a) (pZB 15 (pZL b) (pZL e))) (pZB 17 (pZL fer) (pZB 18 (pZL g) (pZL i)))) (pZB 22 (pZB 20 (pZL k) (pZB 21 (pZL r) (pZL sy))) (pZB 24 (pZB 23 (pZL u) (pZL v)) (pZB 25 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨f41,f42⟩⟩⟩,⟨⟨⟨f43,f44⟩,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩⟩,⟨⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,⟨f59,f60⟩⟩⟩⟩,⟨⟨⟨f61,f62⟩,⟨f63,f64⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 ≤ e := by clear * - en;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ a := by clear * - an;omega
  have f10 : 0 ≤ z := by clear * - zn;omega
  have f11 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f12 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f14 : 0 ≤ 1+D := by clear * - lo;omega
  have f15 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f16 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f17 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f18 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f19 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f20 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f21 : 0 ≤ (-z) := by clear * - zz;omega
  have f22 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f23 : 0 ≤ (-g)+r := by clear * - far;omega
  have f24 : (0 ≤ i+r+(-w) ∨ 0 ≤ a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f25 : 0 ≤ M+a+(-2)*fer+(-sy) := by clear * - fct;omega
  have f26 : 0 ≤ (-M)+(-a)+(2)*fer+sy := by clear * - fct;omega
  have f27 : 0 ≤ (-2)*(fer/2)+(-e)+fer := by clear * - ferPar;omega
  have f28 : 0 ≤ (2)*(fer/2)+e+(-fer) := by clear * - ferPar;omega
  have f29 : 0 ≤ (-fer)+r := by clear * - ferHi;omega
  have f30 : 0 ≤ sy := by clear * - syLo;omega
  have f31 : 0 ≤ 1+(-sy) := by clear * - syHi;omega
  have f32 : 0 ≤ (-2)*((r-fer)/2)+(-fer)+r := by clear * - ;omega
  have f33 : 0 ≤ 1+(2)*((r-fer)/2)+fer+(-r) := by clear * - ;omega
  have f34 : 0 ≤ 1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f35 : 0 ≤ (-2)*(((r-fer)/2)/2)+(-M)+(-e)+(-fer)+g+(2)*r+(-w) := by clear * - contact1;omega
  have f36 : 0 ≤ (-1)+(-2)*(a/2)+(-4)*D+(3)*M+(-32)*(g/16)+g+(-12)*i+(-4)*k+(-8)*r+(11)*v+(5)*w := by clear * - bad ge;omega
  have f37 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f38 : (0 ≤ 3+(-((r-e)/2)) ∨ 0 ≤ (-4)+((r-e)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f39 : (0 ≤ 2+(-(fer/2)) ∨ 0 ≤ (-3)+(fer/2)) := _p84x1_ck 2 (-3) _ rfl
  have f40 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f41 : (0 ≤ 6+(-k) ∨ 0 ≤ (-7)+k) := _p84x1_ck 6 (-7) _ rfl
  have f42 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f43 : (0 ≤ 1+(-u) ∨ 0 ≤ (-2)+u) := _p84x1_ck 1 (-2) _ rfl
  have f44 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f45 : (0 ≤ (-2)+(-u) ∨ 0 ≤ 1+u) := _p84x1_ck (-2) 1 _ rfl
  have f46 : (0 ≤ 7+(-fer) ∨ 0 ≤ (-8)+fer) := _p84x1_ck 7 (-8) _ rfl
  have f47 : (0 ≤ (-1)+(-(((r-fer)/2)/2)) ∨ 0 ≤ (((r-fer)/2)/2)) := _p84x1_c0 _
  have f48 : (0 ≤ 13+(-M) ∨ 0 ≤ (-14)+M) := _p84x1_ck 13 (-14) _ rfl
  have f49 : (0 ≤ (-((r-fer)/2)) ∨ 0 ≤ (-1)+((r-fer)/2)) := _p84x1_c1 _
  have f50 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f51 : (0 ≤ 9+(-g) ∨ 0 ≤ (-10)+g) := _p84x1_ck 9 (-10) _ rfl
  have f52 : (0 ≤ (a/2)+(2)*D+(fer/2)+(-M)+(16)*(g/16)+(-g)+(6)*i+(2)*k+(3)*r+(-5)*v+(-2)*w ∨ 0 ≤ (-1)+(-(a/2))+(-2)*D+(-(fer/2))+M+(-16)*(g/16)+g+(-6)*i+(-2)*k+(-3)*r+(5)*v+(2)*w) := by clear * - ;omega
  have f53 : (0 ≤ 8+(-r) ∨ 0 ≤ (-9)+r) := _p84x1_ck 8 (-9) _ rfl
  have f54 : (0 ≤ 4+(-k) ∨ 0 ≤ (-5)+k) := _p84x1_ck 4 (-5) _ rfl
  exact certe8dfB (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL ((r-fer)/2))) (pZB 3 (pZL (((r-fer)/2)/2)) (pZB 4 (pZL D) (pZL (fer/2))))) (pZB 8 (pZB 6 (pZL (g/8)) (pZB 7 (pZL M) (pZL (g/16)))) (pZB 9 (pZL ((r-e)/2)) (pZB 10 (pZL (u/2)) (pZL a))))) (pZB 17 (pZB 14 (pZB 12 (pZL b) (pZB 13 (pZL e) (pZL fer))) (pZB 15 (pZL g) (pZB 16 (pZL i) (pZL k)))) (pZB 20 (pZB 18 (pZL r) (pZB 19 (pZL sy) (pZL u))) (pZB 21 (pZL v) (pZB 22 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,f33⟩⟩⟩,⟨⟨f34,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩⟩,⟨⟨⟨f41,⟨f42,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ e := by clear * - en;omega
  have f4 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f5 : 0 ≤ a := by clear * - an;omega
  have f6 : 0 ≤ z := by clear * - zn;omega
  have f7 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f8 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f9 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f10 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f11 : 0 ≤ 1+(2)*(n/2)+(-n) := _p84x1_dm2 _
  have f12 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f13 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f14 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f15 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f16 : 0 ≤ u := by clear * - near;omega
  have f17 : 0 ≤ (-u) := by clear * - near;omega
  have f18 : 0 ≤ (-1)+n := by clear * - near;omega
  have f19 : (0 ≤ (-a)+(-2)*g+(4)*n+r+w ∨ 0 ≤ (-2)*g+i+(8)*n+r) := by clear * - near;omega
  have f20 : 0 ≤ D+(-2)*(n/2) := by clear * - near;omega
  have f21 : 0 ≤ (-M)+(-a)+(2)*fer+sy := by clear * - fct;omega
  have f22 : 0 ≤ (-fer)+r := by clear * - ferHi;omega
  have f23 : 0 ≤ 1+(-sy) := by clear * - syHi;omega
  have f24 : 0 ≤ 1+(2)*((r-fer)/2)+fer+(-r) := by clear * - ;omega
  have f25 : 0 ≤ 1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f26 : 0 ≤ M+(-2)*((M-w)/2)+(-w) := by clear * - ;omega
  have f27 : 0 ≤ (-2)*(((r-fer)/2)/2)+(-M)+(-e)+(-fer)+g+(2)*r+(-w) := by clear * - contact1;omega
  have f28 : 0 ≤ (-M)+(2)*((M-w)/2)+w := by clear * - contact2;omega
  have f29 : 0 ≤ (-1)+(-2)*(a/2)+(-4)*D+(3)*M+(-32)*(g/16)+g+(-12)*i+(-4)*k+(-8)*r+(11)*v+(5)*w := by clear * - bad ge;omega
  have f30 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f31 : (0 ≤ 2+(-D) ∨ 0 ≤ (-3)+D) := _p84x1_ck 2 (-3) _ rfl
  have f32 : (0 ≤ (-1)+(-((r-fer)/2)) ∨ 0 ≤ ((r-fer)/2)) := _p84x1_c0 _
  have f33 : (0 ≤ (-1)+(-(((r-fer)/2)/2)) ∨ 0 ≤ (((r-fer)/2)/2)) := _p84x1_c0 _
  have f34 : (0 ≤ 1+(-((M-w)/2)) ∨ 0 ≤ (-2)+((M-w)/2)) := _p84x1_ck 1 (-2) _ rfl
  have f35 : (0 ≤ 2+(-fer) ∨ 0 ≤ (-3)+fer) := _p84x1_ck 2 (-3) _ rfl
  have f36 : (0 ≤ 2+(-n) ∨ 0 ≤ (-3)+n) := _p84x1_ck 2 (-3) _ rfl
  have f37 : (0 ≤ 1+(-k) ∨ 0 ≤ (-2)+k) := _p84x1_ck 1 (-2) _ rfl
  have f38 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f39 : (0 ≤ (-(n/2)) ∨ 0 ≤ (-1)+(n/2)) := _p84x1_c1 _
  have f40 : (0 ≤ 7+(-r) ∨ 0 ≤ (-8)+r) := _p84x1_ck 7 (-8) _ rfl
  have f41 : (0 ≤ 6+(-M) ∨ 0 ≤ (-7)+M) := _p84x1_ck 6 (-7) _ rfl
  have f42 : (0 ≤ 1+(-w) ∨ 0 ≤ (-2)+w) := _p84x1_ck 1 (-2) _ rfl
  have f43 : (0 ≤ 4+(-((M-w)/2))+(-w) ∨ 0 ≤ (-5)+((M-w)/2)+w) := by clear * - ;omega
  have f44 : (0 ≤ (-z) ∨ 0 ≤ (-1)+z) := _p84x1_c1 _
  have f45 : (0 ≤ 6+(((r-fer)/2)/2)+D+(-4)*(g/8)+(8)*(g/16)+(-g)+(3)*i+k+r+(-3)*v+(-w) ∨ 0 ≤ (-7)+(-(((r-fer)/2)/2))+(-D)+(4)*(g/8)+(-8)*(g/16)+g+(-3)*i+(-k)+(-r)+(3)*v+w) := by clear * - ;omega
  have f46 : (0 ≤ 3+(-((M-w)/2)) ∨ 0 ≤ (-4)+((M-w)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f47 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f48 : (0 ≤ 4+(-r) ∨ 0 ≤ (-5)+r) := _p84x1_ck 4 (-5) _ rfl
  have f49 : (0 ≤ 1+(-v) ∨ 0 ≤ (-2)+v) := _p84x1_ck 1 (-2) _ rfl
  have f50 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f51 : (0 ≤ (-(g/8))+(-((M-w)/2))+(n/2)+(4)*(g/16)+(2)*i+k+r+(-u)+(-v)+(-w) ∨ 0 ≤ (-1)+(g/8)+((M-w)/2)+(-(n/2))+(-4)*(g/16)+(-2)*i+(-k)+(-r)+u+v+w) := by clear * - ;omega
  have f52 : (0 ≤ (-1)+((M-w)/2)+(-fer)+(-i)+(-k)+(2)*v+w ∨ 0 ≤ (-((M-w)/2))+fer+i+k+(-2)*v+(-w)) := by clear * - ;omega
  exact certe8dfT (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL ((r-fer)/2))) (pZB 3 (pZL (((r-fer)/2)/2)) (pZB 4 (pZL D) (pZL (g/8))))) (pZB 8 (pZB 6 (pZL M) (pZB 7 (pZL ((M-w)/2)) (pZL (n/2)))) (pZB 9 (pZL (g/16)) (pZB 10 (pZL a) (pZL b))))) (pZB 17 (pZB 14 (pZB 12 (pZL e) (pZB 13 (pZL fer) (pZL g))) (pZB 15 (pZL i) (pZB 16 (pZL k) (pZL n)))) (pZB 20 (pZB 18 (pZL r) (pZB 19 (pZL sy) (pZL u))) (pZB 21 (pZL v) (pZB 22 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 ≤ e := by clear * - en;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ a := by clear * - an;omega
  have f10 : 0 ≤ z := by clear * - zn;omega
  have f11 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f12 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f13 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f15 : 0 ≤ 1+D := by clear * - lo;omega
  have f16 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f17 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f18 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f19 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f20 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f21 : 0 ≤ (-z) := by clear * - zz;omega
  have f22 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f23 : 0 ≤ (-a)+(-2)*g+r+w := by clear * - high;omega
  have f24 : 0 ≤ a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f25 : 0 ≤ i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f26 : 0 ≤ 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f27 : 0 ≤ M+a+(-2)*fer+(-sy) := by clear * - fct;omega
  have f28 : 0 ≤ (-M)+(-a)+(2)*fer+sy := by clear * - fct;omega
  have f29 : 0 ≤ (-2)*(fer/2)+(-e)+fer := by clear * - ferPar;omega
  have f30 : 0 ≤ (2)*(fer/2)+e+(-fer) := by clear * - ferPar;omega
  have f31 : 0 ≤ sy := by clear * - syLo;omega
  have f32 : 0 ≤ 1+(-sy) := by clear * - syHi;omega
  have f33 : 0 ≤ (-2)*((r-fer)/2)+(-fer)+r := by clear * - ;omega
  have f34 : 0 ≤ 1+(2)*((r-fer)/2)+fer+(-r) := by clear * - ;omega
  have f35 : 0 ≤ ((r-fer)/2)+(-2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f36 : 0 ≤ 1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f37 : 0 ≤ M+(-2)*((M-w)/2)+(-w) := by clear * - ;omega
  have f38 : 0 ≤ (-2)*(((r-fer)/2)/2)+(-M)+(-e)+(-fer)+g+(2)*r+(-w) := by clear * - contact1;omega
  have f39 : 0 ≤ (-M)+(2)*((M-w)/2)+w := by clear * - contact2;omega
  have f40 : 0 ≤ (-1)+(-2)*(a/2)+(-4)*D+(3)*M+(-32)*(g/16)+g+(-12)*i+(-4)*k+(-8)*r+(11)*v+(5)*w := by clear * - bad ge;omega
  have f41 : (0 ≤ 1+(-u) ∨ 0 ≤ (-2)+u) := _p84x1_ck 1 (-2) _ rfl
  have f42 : (0 ≤ 1+(-((r-fer)/2)) ∨ 0 ≤ (-2)+((r-fer)/2)) := _p84x1_ck 1 (-2) _ rfl
  have f43 : (0 ≤ (-(((r-fer)/2)/2)) ∨ 0 ≤ (-1)+(((r-fer)/2)/2)) := _p84x1_c1 _
  have f44 : (0 ≤ 4+(-((r-e)/2)) ∨ 0 ≤ (-5)+((r-e)/2)) := _p84x1_ck 4 (-5) _ rfl
  have f45 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f46 : (0 ≤ 2+(-(fer/2)) ∨ 0 ≤ (-3)+(fer/2)) := _p84x1_ck 2 (-3) _ rfl
  have f47 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f48 : (0 ≤ (-1)+(-((r-fer)/2))+(-(fer/2))+(-((r-e)/2))+(-e)+r ∨ 0 ≤ ((r-fer)/2)+(fer/2)+((r-e)/2)+e+(-r)) := by clear * - ;omega
  have f49 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f50 : (0 ≤ 3+(-k) ∨ 0 ≤ (-4)+k) := _p84x1_ck 3 (-4) _ rfl
  have f51 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f52 : (0 ≤ 2+(-((r-fer)/2)) ∨ 0 ≤ (-3)+((r-fer)/2)) := _p84x1_ck 2 (-3) _ rfl
  have f53 : (0 ≤ (-(fer/2)) ∨ 0 ≤ (-1)+(fer/2)) := _p84x1_c1 _
  have f54 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f55 : (0 ≤ 3+(-((r-e)/2)) ∨ 0 ≤ (-4)+((r-e)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f56 : (0 ≤ 1+(-a) ∨ 0 ≤ (-2)+a) := _p84x1_ck 1 (-2) _ rfl
  have f57 : (0 ≤ (-1)+(6)*(g/8)+(-((r-e)/2))+(-u) ∨ 0 ≤ (-6)*(g/8)+((r-e)/2)+u) := by clear * - ;omega
  have f58 : (0 ≤ (-4)+(-((M-w)/2)) ∨ 0 ≤ 3+((M-w)/2)) := _p84x1_ck (-4) 3 _ rfl
  have f59 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f60 : (0 ≤ 2+(-u) ∨ 0 ≤ (-3)+u) := _p84x1_ck 2 (-3) _ rfl
  have f61 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f62 : (0 ≤ 1+(-(((r-fer)/2)/2)) ∨ 0 ≤ (-2)+(((r-fer)/2)/2)) := _p84x1_ck 1 (-2) _ rfl
  have f63 : (0 ≤ 4+(-((r-fer)/2)) ∨ 0 ≤ (-5)+((r-fer)/2)) := _p84x1_ck 4 (-5) _ rfl
  have f64 : (0 ≤ 1+(-(g/16)) ∨ 0 ≤ (-2)+(g/16)) := _p84x1_ck 1 (-2) _ rfl
  have f65 : (0 ≤ 15+(-k) ∨ 0 ≤ (-16)+k) := _p84x1_ck 15 (-16) _ rfl
  have f66 : (0 ≤ (-10)+(-((M-w)/2)) ∨ 0 ≤ 9+((M-w)/2)) := _p84x1_ck (-10) 9 _ rfl
  have f67 : (0 ≤ 12+(-M) ∨ 0 ≤ (-13)+M) := _p84x1_ck 12 (-13) _ rfl
  exact certe8dfL (pZB 12 (pZB 6 (pZB 3 (pZB 1 (pZL (a/2)) (pZB 2 (pZL ((r-fer)/2)) (pZL (((r-fer)/2)/2)))) (pZB 4 (pZL D) (pZB 5 (pZL (fer/2)) (pZL (g/8))))) (pZB 9 (pZB 7 (pZL M) (pZB 8 (pZL ((M-w)/2)) (pZL (g/16)))) (pZB 10 (pZL ((r-e)/2)) (pZB 11 (pZL (u/2)) (pZL a))))) (pZB 18 (pZB 15 (pZB 13 (pZL b) (pZB 14 (pZL e) (pZL fer))) (pZB 16 (pZL g) (pZB 17 (pZL i) (pZL k)))) (pZB 21 (pZB 19 (pZL r) (pZB 20 (pZL sy) (pZL u))) (pZB 22 (pZL v) (pZB 23 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨f27,f28⟩⟩,⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f34,f35⟩,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩,⟨⟨⟨f42,f43⟩,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,⟨f49,f50⟩⟩⟩⟩⟩,⟨⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩,⟨⟨⟨f59,f60⟩,⟨f61,f62⟩⟩,⟨⟨f63,f64⟩,⟨f65,⟨f66,f67⟩⟩⟩⟩⟩⟩⟩
private def tble8dnA:=(pZB 50 (pZB 25 (pZB 12 (pZB 6 (pZB 3 (pZB 1 nPBL (pZB 2 nPAP (pZL (pZQ (pZA nPF nPi))))) (pZB 4 (pZL (pZQ nPAS)) (pZB 5 (pZL (pZQ (pZA (pZA nPL nPc) nP4))) nPAk))) (pZB 9 (pZB 7 (pZL (pZQ (pZA nPL nPG))) (pZB 8 (pZL (pZQ (pZA (pZA nPAp nPG) nPAx))) (pZL (pZQ (pZA (pZA nPAh nPH) nPA9))))) (pZB 10 nPDT (pZB 11 (pZL (pZQ (pZA nPi nPg))) (pZL (pZQ (pZA (pZA (pZA (pZA nPF (pZC (3) 20)) (pZC (2) 21)) (pZC (-4) 28)) nPBK))))))) (pZB 18 (pZB 15 (pZB 13 nPAB (pZB 14 (pZL (pZQ (pZV 30))) (pZL (pZQ (pZA (pZC (-8) 12) (pZV 30)))))) (pZB 16 (pZL (pZQ (pZA (pZC (8) 12) (pZD 30)))) (pZB 17 (pZL (pZQ (pZA (pZA (pZA (pZA nPh nPAx) (pZC (4) 27)) nPBK) (pZD 30)))) (pZL (pZQ (pZA (pZA (pZA (pZA nPg nPA9) (pZC (-4) 27)) (pZV 29)) (pZV 30))))))) (pZB 21 (pZB 19 nPCg (pZB 20 (pZL (pZQ (pZA nPEk nPAy))) (pZL (pZQ (pZA nPAY nPAy))))) (pZB 23 (pZB 22 (pZL (pZQ (pZA nPEl nPAl))) nPGP) (pZB 24 nPGQ (pZL (pZQ (pZA nPBU nPAy)))))))) (pZB 37 (pZB 31 (pZB 28 (pZB 26 (pZL (pZQ (pZA nPDP nPAl))) (pZB 27 (pZL (pZQ (pZA (pZA (pZK 15) (pZC (16) 7)) nPm))) nPAg)) (pZB 29 (pZL nPBb) (pZB 30 (pZL (pZQ (pZA (pZA nPi nPAx) nPBK))) (pZL (pZQ (pZA (pZA (pZC (-4) 9) nPH) nPAl)))))) (pZB 34 (pZB 32 (pZL (pZQ (pZA (pZA (pZA nPj (pZC (4) 9)) nPG) nPAy))) (pZB 33 (pZL (pZQ (pZA nPp nPi))) nPAO)) (pZB 35 nPBs (pZB 36 (pZL (pZQ nPy)) nPCh)))) (pZB 43 (pZB 40 (pZB 38 (pZL (pZQ (pZA (pZA (pZA nPp nPA) nPB2) nPBA))) (pZB 39 (pZL (pZQ (pZA (pZA (pZA nPn nPE) nPBc) nPAz))) (pZL (pZQ (pZA (pZA nP0 nPG) nPO))))) (pZB 41 (pZL (pZQ (pZA (pZA nP6 nPH) nPN))) (pZB 42 (pZL (pZQ (pZA nPN nPAx))) (pZL (pZQ nPAz))))) (pZB 46 (pZB 44 (pZL (pZQ (pZA nPL nPBA))) (pZB 45 (pZL (pZQ (pZA (pZA nPBj nPN) nPAx))) (pZL (pZQ (pZA (pZA nPCC nPO) nPA9))))) (pZB 48 (pZB 47 nPDQ nP8) (pZB 49 (pZL (pZQ (pZA (pZA nPCv nPBf) (pZV 29)))) (pZL (pZQ (pZA nPET nPBK))))))))) (pZB 75 (pZB 62 (pZB 56 (pZB 53 (pZB 51 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPGY (pZC (-113888) 7)) (pZC (4356) 14)) (pZC (-1636) 15)) (pZC (-8791) 16)) (pZC (15905) 17)) (pZC (6077) 19)) (pZC (-67175) 20)) (pZC (-31262) 21)) (pZC (-3687) 22)) (pZC (-1201) 23)) (pZC (-6722) 24)) (pZC (-16234) 25)) (pZC (62481) 28)) (pZC (23567) 29)) (pZC (-2) 30)))) (pZB 52 (pZL (pZO (pZQ (pZD 30)) (pZQ (pZA nPB (pZV 30))))) nPGR)) (pZB 54 nPBI (pZB 55 nPq (pZL (pZO (pZQ (pZA nPt nPAl)) (pZQ (pZA nPe nPAy))))))) (pZB 59 (pZB 57 (pZL nPFn) (pZB 58 (pZL nPDz) nPAU)) (pZB 60 (pZL (pZO (pZQ (pZA (pZA nPDB nPN) nPc)) (pZQ (pZA (pZA (pZD 0) nPO) nPi)))) (pZB 61 nPGT nPGL)))) (pZB 68 (pZB 65 (pZB 63 (pZL nPD0) (pZB 64 (pZL (pZO (pZQ (pZA nPu nPBK)) (pZQ (pZA nPj (pZV 29))))) nPBi)) (pZB 66 (pZL (pZO (pZQ (pZA (pZA (pZA nPDg nPCy) nPh) nPAS)) (pZQ (pZA (pZA (pZA nPp nPBd) nPg) nP4)))) (pZB 67 nPCB (pZL (pZO (pZQ (pZA (pZA (pZA nPC2 (pZC (-3) 20)) (pZC (-2) 21)) (pZC (2) 28))) (pZQ (pZA (pZA (pZA nPZ (pZC (3) 20)) (pZC (2) 21)) (pZC (-2) 28)))))))) (pZB 71 (pZB 69 (pZL (pZO (pZQ (pZA (pZA (pZA nPB nPCy) nPh) nPAS)) (pZQ (pZA (pZA nPBd nPg) nP4)))) (pZB 70 (pZL (pZO (pZQ nPEq) (pZQ nPAy))) (pZL (pZO (pZQ (pZA nPT nPU)) (pZQ (pZA nPL nPZ)))))) (pZB 73 (pZB 72 nPF7 (pZL (pZO (pZQ nP4) (pZQ (pZA nPB nPAS))))) (pZB 74 (pZL nPD3) nPAT))))) (pZB 87 (pZB 81 (pZB 78 (pZB 76 (pZL (pZO (pZQ (pZA nPB nPh)) (pZQ nPg))) (pZB 77 nPAf (pZL nPGW))) (pZB 79 (pZL (pZO (pZQ (pZA nPB nPI)) (pZQ nPD))) (pZB 80 (pZL (pZO (pZQ (pZA (pZA nPc nPh) (pZC (3) 27))) (pZQ (pZA (pZA nPD2 nPg) (pZC (-3) 27))))) (pZL nPGZ)))) (pZB 84 (pZB 82 nPAo (pZB 83 (pZL (pZO (pZQ (pZA nPj nPA9)) (pZQ (pZA nPu nPAx)))) (pZL (pZO (pZQ (pZA nPt nPU)) (pZQ (pZA nPe nPZ)))))) (pZB 85 (pZL (pZO (pZQ (pZA (pZA nPe nPa) nPG)) (pZQ (pZA (pZA nPt nPY) nPH)))) (pZB 86 (pZL (pZO nPCI (pZQ (pZA nPT nPK)))) nPBS)))) (pZB 93 (pZB 90 (pZB 88 nPA6 (pZB 89 (pZL (pZO (pZQ (pZA nPT nPBK)) (pZQ (pZA nPL (pZV 29))))) nPAv)) (pZB 91 (pZL (pZO (pZQ (pZA nPe nPAl)) (pZQ (pZA nPt nPAy)))) (pZB 92 (pZL (pZO (pZQ (pZA (pZA nPc nPh) nPAS)) (pZQ (pZA (pZA nPD2 nPg) nP4)))) (pZL nPGS)))) (pZB 96 (pZB 94 (pZL (pZO (pZQ (pZA nPw nPAl)) (pZQ (pZA nP1 nPAy)))) (pZB 95 (pZL (pZO (pZQ (pZA nPe nPd)) (pZQ (pZA nPt nPQ)))) nPCW)) (pZB 98 (pZB 97 (pZL (pZO (pZQ (pZA nPT nPX)) (pZQ (pZA nPL nPR)))) nPB3) (pZB 99 (pZL nPDS) (pZL (pZO (pZQ (pZA nPe nPh)) (pZQ (pZA nPt nPg)))))))))))
private def bKR:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 15 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 1 2
private theorem certe8dnA (c:Int.Internal.Linear.Context) (h:present c tble8dnA) : False :=
 sumFalse c tble8dnA
  (WD 51 (bKR 0x686a7ed3f80000cc60cc601792c069043998044ad0cc64fda7c4101bcd4aae004c5ef3a1fb4e0fdae2ab872901007b007a77914817ccba0055a94024d2971e0ed8dce0e4ecf0f50d151d015128205f3013f31f902af00dfbcdfe912b9004d000060663c0cc7a998f2663e2663c0961869070733602256efe4005ef34331e6055c0bd3bc005551e8216205f20a37060b0008181cf004de7364b1c817ce4a757c80abd74eae1de6ff2fccf1002680000c0331e0198f3d3ab8c4b0c0d20e0399b044ad80663c4f90005ef3400ab80bd3bc00154be8203817c022158a58000409c12648e3c49978bde7dac92790cf00964931de6fe46e82c97ba800008066380663856493896493712c2069060399a0895a0198e2214da0bde505ef3c57bc971300889329de9d1405808127a4d12277c94909ea084a840d180be0260007a663c023ef37e912a600003318198d4cc64cc71331812c034820e660112b5fc082f7886633003817bae0002a3d0db103441470705813030398022d39b220ee52670f6781e86eebde7a663d1bcdf9225460000198c06632998c4cc70998c04b0069040e6600895a65c1085ef08663197bce20014729034b30bd04231030c4d1a0045a936451e32a136677300f00331f9bcdf90557660000cc7c0258403483007334044ad30c4f402f7981c05eeb80251e86cc4d9903276d0581301b4ec008992587238b20670f6781e86eebde78331d9bcdf9557460000198d84b0069040e6600895a655ac85ef105ef3880051640089f7e2f4108c40c319aa80116a4b0ea7a22f79c00073ae4412068f379bf2557460000066304d98b12c00d2080e66044ac09b305fb5817bc500025f4349f10056fb158121022e4951b4f394950a283a0820840008c0080d100b9e09468200081a100e393a9821ecf23d0dc0cc6755d95b96f0aae80676f37f800012ab94aae255744aae012c01a41039982256319afe17bc42ab8d6e5b9000402bd18427a084a2062844bc01271cd1147a4a6b8218fdac10f6791e86e0605bbaaecadcb780dede6ff00000335fc155ca55712aba2557009600d2081ccc112b22f7885571adcb720008057a3084f4109440c56f578024e39a22cea92a1de010840e08b01480080b180e1dca4043d9e47a1b822518557756e5bc06f6f37f80000aae05572aab8aaba2aae0258069041ccc0112b58b82117bc45571adcb7200100ae146149e8213103144d1a00934e68893a14dbd995e3f20011cdbc06fa6d3f467044803dc80020265604cad4995926571265603848276282b340ce0891cd90995991cdba7bfe4f81446b1658803d82798828c8204856c01379cd9267e66a0820b58ba5030501006058a06ce331e2817c85ef3c047148b66f37e912a57ba00000198c0cc6a66326638998c09601a41073300895acae4d17bc4331997bce6f78bca4418ac62e800b2a10045a734411da3a5c04f1ca4e47a1da61c025bcdfa6717ac000066303318072933ca4468e96c9601a4107330044ad066321703a2f78013c5ef3c000b3c38d27a084c40c80934e60833c81367f82f79f08536864147bcdf955742ae4d85ee800000198c0663592c01a4103998022568198c77bc417bce37bc29cf2e65726916d82462c788116a4b8f478c98bdd7a3e0065a2532779bf905577126b9620800cc7e012c300d20e00e66c044ad9862c900bde70784328f3e93135ca017675057ec80da29002464961d8f24369d82f4e817bcf8198f66f37f255761d77a05eea000020198ec12c2069060399a0895a3f0dc05ef282f79e2bde4b89806d77811988901602049e92c3c1e6a79d0ce2c6891361905ef3c0cc766f37e4aae8c00000cc6c12c00d2080e66044ac45ef105ef397ed22fdac2b2013e2020a78027b7c008b92546f3984cd59740000202c30247a0e4a3f244001ff711430dc41006148d080f252c2916894bb20817c82f79fbbcdf9557457ba0000006630198d64b0069040e6600895a0663115c9a17bc417bce37bc2f29083e20a2e802045a92c399e8201f7512c0184e14113e24eb47940f84080202c402a7423911482a029f10fda7c0ab528198f4ef37f25576300020198ec12c2069060399a0895a45ef292f79e3fb4c5fb5c2b2040ee607f10435e98429e42049e928371cf86500cc7d00a55ef37e3c42abb27ed79000331c067025840690601ccd02256c0bde4047702f75c0a956b2062c943f6bd225442982200890e58733e47a8050080102c302077e86888a8ebde7e6663e533f7b848defc9bcdfe4aaee3000300cc7b04b0c0d20e0399b044ad8891bde092c005ef340bde7c8cb24465a21da800c0be1e59c014eae00290496200e8472229054053dfb4f8156a50331e5f8823de6fe4aaec600040331d825840d20c07334112b48bde525ef3c7f698bf6b8564081dcc16bd30853c84093d2506e3b4019f80c01000202430267c8f500a010020586040ff0a83f1063de6ff255771800180663c0331eb12c30348380e66c112b60198f1af79a4bde7d0001c3e8200005507ed39ec000048e0a004e0928391c81a7f8de6feaaea081a300000cc60cc601792c069043998022568663040d3e8803d97bc009c2f79c081a700bf29001718a5d040be65d00156a5009b4a587b3de20a4aa000102c30207ff401a0081583034e83821b9054053e77912aba1f10780000cc60cc601792c0690439980895a198c0f88200f2080de6803e5ef3a3f69c3f6bbca40803d805d02f99740156a5008b4a58743a0d882e40c014f41570160020384038e59) (WD 54 (WS 13 3 0x41b105c818) (WD 67 (jI 132486 0xc8f500a01) (WD 57 (jI 529795 0xff401a) (WD 52 (jI 131972 0x4157016) (WD 65 (jI 2286741 0x331c27c2abef37e4aae84f88300004000000663609600690407330225601f0aa6bde24bde762ad543162002901f880a44a6853aa0) (WD 71 (jI 2556822 0xf855eccc7c027ef37fa55771205f30f864000060331e019c4b0c1a41c0e66c2256d17bcd8f855d17bcf97c2a4da80049602817c07706496700a7570) (WD 68 (jI 2245782 0xf11f0ca00cc7cef37e4155d89f1062000331f0096100d20c01ccd0112b502f7987017bae0252ad64062c9000a5447c4152254414c110) (WD 58 (bKR 0x3c4c17bcfa00aa7de6fe4aaec240a8c0001800008066380663ac4b081a4180e66822568063889f15017bc8087f9f21c0a803b98257ea053ab00127a4a8ea7ae150ffa286060040586048f643f6bf9fda7e04b956a50663c027ef37f4aaecc00080cc700ce25841a4181ccd0895a8bde59fb4fa2f79e7f698fed7259020ee60fe208d7a6214f22049e72c3e9c40b210cc20780cbd51fb5fc087156a50663c023fed3f86f37f4aaecc00080cc700ce25841a4181ccd0895a8bde48fda7f0bde79fda63fb5c964083b983f88235e98853c881379cb0fc794a840d1809f98f00de01f2de6fd2254c00006630331a998c998e26630258069041ccc0225690038fc082f78866342f79c000547a1b62068828dcd009845813030398022d39b220f48f88312f44e800f6ef37e4aae8c00000cc60198d625801a4101ccc08958033189f0202f788001c05eeb800025f4345f10100260d8120a7540045c92e3b9e7b94820f437717bcfa87b3f2379bf2aae8c000033180cc6b25803482073300112b40cc6021ecf10b8210bde202f79c4002b1a28d01e82118818486714009b525c7f3d74c2f79e71e7008e026a007e5bcdfd238e240aac800206638198ea63c931e6263c812c21a418399a02256c801e3f1605ef2863ca8006a3cfa588155114920afd903012c01271cd9167b2b418983a2f79e7d0df80e526027e63c043b79bf489530000198c0cc6a66326638998c09601a4107330044ad66b1645ef10cc662f79c8f43b23d0df7290696627a084c40c513468024d39c24cf20214db83e05f28e6de033ccaf1f90001de9b4fd19c11200f72000809958132b526564995c499580e1209d8a0acd03382247364265664736e9eff8be0521ac596200f609e620a32081215b004de7384e1e68bdd74bde7809e40d1acc78a05f203bef37e912a600003318198d4cc64cc71331812c034820e660112b58fdae2f78866332f79c8005794883158c5d001c42e008b4e68853bd492f75d2f79e033e63c0607301ff79bf489512068c80000cc6066353319331c4cc604b00d2083998044ad7f020bde2198ccbde7200151e86d881a221de402611604c81169cd91271c7ba064ac41041ec4083060d881006048e08ce6828e041efe28e6df3f6052995ca745874da7e5006424ea5e2000804cad8384813b140acd019c1091cd904736e483c4283dc43803a62752e63c2e222b40a204de92e421c40d1f3034fc0572916e731e021dbcdfa44a980000cc6066353319331c4cc604b00d208399802256b200f62f788663340d3e440d3910346f948818ac4902f94ba002c6da00934e6c8f3d1591f0cbcccf65d2f79f01bccc7d8ee0dd6f37fa55771205f3200060331e019c4b0c1a41c0e66c2256c5dc1897bcd933d963e150be1916d40024b0140be2cb38053ab801381cc114781a3ee17bce053e069fc8de6fcaaba300000cc60331ac9600d2081ccc0044ad03318081a7c4401ec2f78a081a71081a33e521462974040be497400156a50026d49720cf3564fdafc67791cb8c4818f6ae7c41c9bcdf92aba30000033180663589600690407330225600cc60f8804bde193bc890bde71fda43fb589ca433b4222e802049c930401cf1c041ea42404043c0185a20183d8480a9341e78ca408030a430287b2fdafc67791f0af4d3a754066398f8839379bf2557460000066360960069040733022560fc4025ef0c9de4485ef38fed21fdac4b2000499fc0a781024e4971f0e3553fd829d5a0817c80bde7d52ecf91bcdf9557460000198c0663592c01a410399800895a0663014bb388aa1385ef1017bce21aaa621aa9e7ca4290d929ae80204da930439c70936bd8fa0b817c89959002f8a9b4fca00c84be43c40010099580995ac709027628159a033820400b8a39b248e6dc0002959858c5f21c41fc0046535009bd25c813cb404d40d1aec24e037807c9bcdfa7b69ec00006630331a1d8494ec24c9d84924b00d20839980225683ca22000e21fb5c5ef14ec24b17bce0002bca448598a4817ca5d0081269cd11271f0280677ed7d803e5bcdfa2a64d8000033180cc627ed79fdac1fb547ed444b0069040e660895826190001c97bc57ed4cbde70000a970433e181cf941603124b0c9022e39b228f589693a08208400e0080d0e0a9eb97bcf1741017baf013c202c4468bf810e6f37e924ded80000cc6066342345f48d17e48d17c92c034820e660044ad04824e83163c5ef148d17d05ef39bde0dee8e2064ba014fc4322c003009b4e709b3fc7df021e1422814d038018030a4603a71f9a09f7f54c5a209318580e88421232322542512100a34930c4e3b) (bKR 0x134ed29016986027a068f401f0de6fd112a600000cc6033189034660681198cad301198c04b0069040e6608958df0205ef0c0070198d0bde70000afa1a88779004c3604860720045c738459eaae0be43f01de76214caf5263e9013c02f85369fa33826000809958132b526564995c499580e1209d8a0acd03382247363002e04cac57c87d11cdb917c7b22f90eaaf720940a9a50248b88409bce709a3d40abd801f816939813e331ffb79bfd2257300060663c0cc78663f1663e4663d0cc7812c30d20e0e66c044addfc800bde68663cc0ab817a77800aa20134c7a0858b49c835a4182c00206073c01379ce93a7a2ac81a70007997bce05fef37e955d3000006630198c02f89600d2081ccc112b00cc64f7f82f7801bc0012f438e069076d8802a1b02829d50022e3961d0f217579803141ff9268c008090a091e63c047cbdd730133b79bf2aae8481a3100000cc60331ac9600d2081ccc0112b40cc62f8102f7880038400251e86cc40d10edb905813014eac008b525c773df633d0dceaba00079c729342f75c0bfef37ec0000198c0663592c01a4103998022568198c45c1085ef10007080051ca4096b162f4108c40c386fe80116a4b8f471f02cc2d51001ec2f75e1235bc2941de6fd0f88310000cc60cc66294496000d20c01ccd0112b43318c2f79800e100252e084c7c4120abd4896191022b4981f0f84f5898cf43b00078198ea1640d0bde702ffbcdf9557460000198d84b0069040e6600895a655aa85ef1a0012d900254618bd04231030e4f220045a92a389cc4de000f0331c03fcbde78314d682903de6fcaaba13f69c40000331b09600d2081ccc0112b52f78d00088ab5531fb4d4894d02b28008b52547138f437e0cc702a30f1ca0aee1640e53521812f6f37e555d180000663612c01a41039980112b445461899f910bde21941588f43b11e86ed64019e82118818519aa80126a4c1107198e2003d85ef3c004ca5d4c7bcdf92aba126ccc400000cc6c12c00d2080e66044ac362780bde1c007100025f434736616c0906d3a0022e4961c8ec58ef180bfaa122204a9c9c8008091c0f9fd0df87a1de3d0dfd0e52705ef3ecc780876f37e912a600003318198d4cc64cc71331812c034820e6600895acd62c8bde2198d47a1d91e86fb948226fec9e8213103144d1a00934e70913fbffc03f3e05f64736fa6578fc8000ef4da7e8ce089007b9000404cac0995a932b24cae24cac070904ec50566819c11239b2132b67bfe2f81486b1658803d82798828c8204856c01379cd92a71ca4c003ccbde767a1dacc78bd04203bef37e912a600003318198d4cc64cc71331812c034820e660112b59703a2f788663008e0015e520937f6e206299538022d39a210e7a1dfc00f00e52698983ecc780876f37e912a600003318198d4cc64cc71331812c034820e6600895acd62c8bde2198cde87791e87647a1bee520d2cc4f41098818a268d0049a738479ed30f814e0cc7f6d31fc1bcdfa44a980000cc606630cc78b31c8cc686630258069041ccc00895ac534ac5ef0cb4c7c198d02f79c05a6390b4c36fdc407c4122d272424c238ebe009b4e70943c0d1aec24c07776124007c379bf50182b0000198c0cc600fdd84964b00d2083998044ad066321fb5c5ef0c00ea5ef38000af2912548b2817ca5d0081169cc0fa72f1052530010020587048f4d58fdaf40a17d19f6c0970f86f37e82abb60000331c55c02f812c20348300e668112b455cc2f7960752f79c0054ae0963f6b9a509a00a48c012045272e3b9e8ad931eacba0d0bde7b2070a04b807e1bcdfd557660008198e0663805f2584348307334044ad8331c896198bde4c00f6000d620725d04493839b85900938e5c7b3f98525ef398a7572cc74007c1bcdf9557427c41880000663612c01a4103998022569852817bc1801cc00129518663e209962922435d88116a4b0e67b090152683cf194810061486050f7074e2f3c68846aede9e821d00f81bcdf9557460000198c0663592c01a41039980112b40cc63bde0c00e274e2e42f79c474e088e9c533bbfa21abb4473979c40c4049a932439df4e602ff25c412800c01852241938e126d7b1f41702f9132b3005f05369f94019097c87880020132b0132b58e1204ec502b34067042473618017291cdb800052b30b18be43883e0008ca6a0137a4b90278b707940ce0f0810061588058e37))))))))))
  h (by decide +kernel)
private def tble8dnB:=(pZB 35 (pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nPAg nPAB) (pZB 3 nPGa (pZL (pZQ nPAy)))) (pZB 6 (pZB 5 nPGb (pZL (pZQ nPEo))) (pZB 7 (pZL (pZQ nPGc)) (pZL (pZQ nPGd))))) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ nPGe)) nPAN) (pZB 11 (pZL (pZQ (pZV 29))) nPGf)) (pZB 14 (pZB 13 (pZL (pZQ nPGg)) (pZL (pZQ nPGh))) (pZB 15 nPCg (pZB 16 nPGi nPGj))))) (pZB 26 (pZB 21 (pZB 19 (pZB 18 nPGk (pZL (pZQ (pZA nPBU nPAz)))) (pZB 20 (pZL (pZQ (pZA nPDP nPBA))) nPEp)) (pZB 23 (pZB 22 nPGl (pZL (pZQ nPBK))) (pZB 24 nPGm (pZB 25 (pZL (pZQ (pZA nPN nPy))) (pZL (pZQ (pZA (pZA nPo (pZC (2) 24)) nP4))))))) (pZB 30 (pZB 28 (pZB 27 (pZL nPGn) nPGo) (pZB 29 nP5 nPB1)) (pZB 32 (pZB 31 nPCh nPBs) (pZB 33 nPGp (pZB 34 nPGq (pZL (pZQ (pZA nPH nPo))))))))) (pZB 53 (pZB 44 (pZB 39 (pZB 37 (pZB 36 (pZL (pZQ nPGr)) (pZL (pZQ nPGs))) (pZB 38 nPDT nPGt)) (pZB 41 (pZB 40 (pZL nPGu) (pZL (pZQ nPGv))) (pZB 42 (pZL (pZQ nPGw)) (pZB 43 nP8 (pZL (pZQ nPGx)))))) (pZB 48 (pZB 46 (pZB 45 (pZL nPGy) (pZL (pZQ nPGz))) (pZB 47 (pZL nPG0) (pZL nPCw))) (pZB 50 (pZB 49 nPCe (pZL nPDL)) (pZB 51 (pZL nPG1) (pZB 52 nPq (pZL (pZO (pZQ (pZA nPAW nP4)) (pZQ (pZA nPAj nPAS))))))))) (pZB 62 (pZB 57 (pZB 55 (pZB 54 (pZL (pZO (pZQ (pZA nPL nPBA)) (pZQ (pZA nPT nPAz)))) nPA6) (pZB 56 nPAT (pZL nPGX))) (pZB 59 (pZB 58 (pZL nPGV) (pZL nPGZ)) (pZB 60 (pZL (pZO (pZQ (pZA nPAW nPc)) (pZQ (pZA nPAj nPi)))) (pZB 61 (pZL (pZO (pZQ (pZA nPEB nPBA)) (pZQ (pZA (pZA nPt nPV) nPAz)))) nPAo)))) (pZB 66 (pZB 64 (pZB 63 (pZL (pZO (pZQ (pZA (pZA (pZA nPCJ nPb) nPP) nPG)) (pZQ (pZA (pZA (pZA (pZA nPT nPAE) nPW) nPJ) nPH)))) (pZL (pZO (pZQ (pZA (pZK 12) nP4)) (pZQ (pZA nPCU nPAS))))) (pZB 65 nPAU nPBS)) (pZB 68 (pZB 67 (pZL nPG2) nPB4) (pZB 69 (pZL nPG3) (pZB 70 (pZL nPDS) nPCB)))))))
private def bKS:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 15 3),(WS 14 3)].getD i (WS 12 2)) (WS 12 2) 7 1 3
private theorem certe8dnB (c:Int.Internal.Linear.Context) (h:present c tble8dnB) : False :=
 sumFalse c tble8dnB
  (WD 44 (WD 39 (bKS 0x686868bc379be00016632cc60cc4de3944a004d12825801a419ccc0895a10c0189ba6b8f85e9a6f37eaae4bde700780093d0ec215140a8960543484804185323b9ec0c4c84a93f09cfa64aa340487c00024053e40abb4053e40abb4055d800f1ff394aa321ff38177488349848028abb29f566a945084a8998b05fc6ad5476b0f12a4e6309e886006ce7d0013b6ec820d318052253a511f1cdf06ed1dda90004086208950218822540894007998e5dda46638258469061ccd044ad803cb8178b72f379bf955d4bde7b1cd8de6c473e517d743764478da69e3869098045c53a479e7011a08a0040b0a079f40458478a0040b0c081e8aa0000b06051ebc35b1e00016632cc60cc4de3944a004d12825801a419ccc0895a10c1189b83a57007ef37eaae4bde783d000093d0ec215140a8960543484804185323b1efa0e1600c2b06069f069054030e11) (WD 49 (jI 132485 0x3808d045) (WD 51 (WS 13 3 0x4199044812) (WD 39 (WS 12 2 0x84e82a) (WD 39 (bKS 0xbcdd04f10f809ecc6712a80002cc62cc60662a6626960034831ccc044ad0cc623137022c76cbcf4cc64bde75978000227a1d5aec20542581506073004187323c1e8412179050052f04f10f809eb41f712a80002cc62cc6066285a0f260734960034831ccc044ad0cc623137022c76cbcf4cc64bde75978000227a1d47b61205425815204187323d9e8412179050052ed0d4d8686868c8dce0a7d4c35bd3815721297e0006398f1cc789361904a284c4ac4d6f4a89584b0c0690780e66e0895b843180c5e1604d1de6fe82abba5ef3e00aa23c41d1e821c580041a4270049a736479ee4d6f4c5e3f502ae5297c00018998f1331e0ef9c4945092256844ac09618690707336044adc08630c5e060134779bfa55764bde7c00551f10647a0849ade98580041a4270049e736471ee8ec7a1b9130ecde3d000e529700000998c4cc6033132250af1c889404b00d2083998044ad021802ad66b79be955c45ef380008f880e61c37ef07a084c40c7235b0045a738431ef0f42f79d12a255e3d000e0a7fb329700000998c4cc6033132250af1c889404b00d20839980895a0430189e2251dade6fa557180047c4047a1b253fd85813069090041a738431ef8fd00cf00003fe19040800809100b1ff890d1812f3f228808a110201447180f1ecfc88663831307b12b0f43bf1730f994b800004cc6c44a11189112809601a4107330044ad021832df6207a1b9379be955c2f43bc8f43b3e2042e61e43c3798818a5f030049a738471e79ae416039cc008070e099e40f0c32104805cef4108130ecde3d3d0ef529700000998c4cc6033132250af1c889404b00d2083998044ad0218067e459e86e5bcdf4aae22f79c1e8767c40730e1bf79440c447010045a738441e6da062f79f55743c42f4a5c0000998c998c0cc5198cb6d02b46aa198c92c0690439980895a331c25a6e00f29fed6f37c0265ef3a53ffbe20530e4ebe98a7d4c20a2045a538451e5ef3e5e38a0938c8cf652e00004cc64cc606624862a06600130cc12580d2087330225687fc006f79bf1328af79e8338f10083494542a6467883ea9a1f42ea08041a538431f49898c0040b08069e41a405e102c05bf069054030e83621a9040052e2f7de175040bc7a4c7744a5e000398ce630cc4a74066001333065801a4181ccd0895a7fc006f79bf4ca4bde74bdf60f1042f7faa99b44c772f93543c9a0416536409f89b8112b614de894bc0007319cc6198931f2804d98a96006906073342256998c01bde6fd98d2f79e1e2080049e875429bc0a89605445a3804165323b1e2b) (bKS 0x6868689c9d0027acfc066bc7004c0004cc64cc60662433000b866092c0690439980225687fc023e8a894884f57a379be93d6784ca417bce04f59bbcd556150a8027a2311740cd29804da536459edcf908d4d8c90cfcbc663803f00f2895111579de6f80001663007ecc68960034831ccc044ad0cc60313d23c417bcdf4cc6200e0bdd7000287a1b31560330204c258130607300418734401ee04a286663ea9b0cc2f5930157b094bf00018b31e64d8652256251ea52256096180d20f1ccd8112b7043180c5e160268ef37f555d882ae0bd3bc00aa23c41d1e821c580041a4270049c7384a1ee528a1998fa2f59302257c855ec252fc00062cc7944ae68958331e68958258603483c7336044adc10c6031785809a3bcdfd557620ab82f4ef002a88f10747a08497ac98580041a4270049c73a4b9ee9f890d1812f3f228808a110201447180f1ecc737a0840b20662560bde7bc4c1d4a5c000026636225088c4889404b00d2083998044ad0218067e459e86e5bcdf4aae12f79c9e8767c4076401bf79440c447010045a738449ecfc88663b44ac17bcf789838b734d00004cc6c44a11189112809601a41073300895a0430425205ac2c1e86e5bcdf4aae12f79c9e876779a8b73491f454c40c663a90045a738459f5e63019ef79e82f1e379cec000e631cc60cc44cc299819600348301ccd044ad1ff023e8a52904f44427abcef37d4ca15ef394f5991bcda1561e8ba05d4100416736419e331c01fbde7c89514127291280004cc600f998c0132580d20873302256866344979889a66f37e33195ef3d0671bcd106928a855488883ea9a1f430398041a534401e83621a9040052f0c55ff8cc768958a0cfdacaed00004cc6c44a11189112809601a4107330112b4086084a47bcdf4aae25ef3983386f3420d228a852595d441f52687d069090041a736411f10cc7ab31c023a0cfcd5746912400013319b31c0cc646632331892c034820e6602256866395fd0ab421bcdfabde730670de6841a45150a5488441f52687d053ab0041a738439f159c02f6701215b732b804791abf800214cac01fa6568709009d8b159a00ce0909959592252cc05369f50061239b7248d5c0a6d3048d8ca0005891ec4999ed2049c730421f18cc780861998e011d067f8000266363318998c8cc604b00d20839980895acbc0605042595d1bcdf4aae25ef3983386f3420d228a85846fb2687d06d3b0041a734401e4303221612a0040b0e091e3137007e63805712a452270001663007d98c0134b0034833998112b466346a498cb466f37e6634bde786f3600093d0eb48880a89605448d5804185303c1e79ae416039cc008070e099ede09105220d000060080b120b9e44ae0001cc6398c198894ffe33129600348301ccd044ad198c0626f146b2379beb3192f79d0de6c00113d0ea10a890542581505a0f00416730391e7cc60000b06059e8aa0000b06051ebc9c9cdd047887c04e2f1f01180016632cc60cc400f44a378e912825801a419ccc0895a10c1189b822c7007b2f3eaae4bde7b2f000093d0ec9c040a8960543484804185343f9e8412179050052ede09105220d000060080b120b9e2256f79be0000e631cc60cc44458f19894b001a4180e66822568cc612980626f379beb3192f79d80113d0ea10a890542581505a0f00416730389e7cc60000b06059efa0e1600c2b06069f069054030e37)))))) (bKS 0xc4686868ccd8c8e8e564f05a63d44aa00004cc6019c9601a4107330112b4fbfcac4824100de6fa33192f79d6f34000227a1d25a6385815060730041a72a349efd007a1dfefdcaa2550000266300ce4b00d20839980112b48d62ca1e82101e86e08200379be4f43bc198c82f79c07a1d9de69bf7048d7d5440c7e6a004da72e3d9ff890d1812f3f228808a110201447180f1ed62c80bd12a3d0ef3193f80004cc601992c0690439980895a01357a143d0dc20806f37e331a2f79c3d0edde68026c64fa44cdb10333a308045a52c3b1f69396bde7a44a842a6ec000266300ce4b00d2083998044ad2a695b2d30c10401bcdf466312f79c9698e779a4fdc2b861049845e250045a72c389e5ef3e44a85eeb85c3380004cc601992c069043998112b5f811b11ad1a0de6fc6632bde74002779a8f436dc3100989604c30398041a52e369ef7ffe338248a4dc0008932b00cc70909d8a159a0ce08007e16e5b6845369f899583dffea39b75eff8a6d21f029358b2c5265f20094641090ad8049e52e3d1e8332089024052e8aa0000b06051ebd042485f0258000998c0332580d2087330112b6f7f8718801e4c57caae45ef3c98a0001044a03d0ed70c202a22c0a830398045a528339e8412179050052efa0e1600c2b06069f069054030e7011a08a0040b0a079e1b))
  h (by decide +kernel)
private def tble8dnT:=(pZB 18 (pZB 9 (pZB 4 (pZB 2 (pZB 1 nP5 nP9) (pZB 3 nPCh (pZL (pZQ (pZA nPCH (pZD 23)))))) (pZB 6 (pZB 5 (pZL nPCI) nPB1) (pZB 7 (pZL (pZQ (pZA (pZA (pZA (pZA nPX (pZC (3) 15)) nPAK) (pZC (-4) 23)) nPz))) (pZB 8 nPAH nPDT)))) (pZB 13 (pZB 11 (pZB 10 (pZL (pZQ (pZA (pZC (-8) 3) nPC))) (pZL (pZQ (pZA (pZC (8) 3) nPF)))) (pZB 12 (pZL (pZQ (pZA (pZA (pZA (pZA nPJ nPg) (pZC (4) 22)) nPz) nPA9))) nPC7)) (pZB 15 (pZB 14 (pZL (pZQ (pZA nPDF nPN))) (pZL (pZQ (pZA nPED nPBP)))) (pZB 16 (pZL (pZQ nPDi)) (pZB 17 nPDq (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPa nPAt) (pZC (4) 18)) nPg) nPy)) (pZQ (pZA (pZA (pZA nPAt nPD) (pZC (8) 18)) nPg))))))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 (pZL (pZQ nPDN)) (pZL (pZQ (pZA nPb nPD)))) (pZB 21 nPAA nPAk)) (pZB 24 (pZB 23 nPBL nPAg) (pZB 25 (pZL (pZQ (pZA nPA nPD))) (pZB 26 (pZL (pZQ (pZA (pZA nPAc nPS) nPA))) (pZL (pZQ (pZA (pZA nPBV nPK) nPE))))))) (pZB 31 (pZB 29 (pZB 28 (pZL (pZQ (pZA nPE nPg))) (pZL (pZQ (pZA (pZA nPEh nPBl) nPy)))) (pZB 30 (pZL (pZQ (pZA (pZA nPBC nPM) nPz))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPB (pZC (-5470) 0)) (pZC (-24308) 1)) (pZC (-113888) 7)) (pZC (4356) 9)) (pZC (-1636) 10)) (pZC (-8791) 11)) (pZC (4265) 12)) (pZC (6077) 14)) (pZC (-67175) 15)) (pZC (-31262) 16)) (pZC (-3687) 17)) (pZC (-1201) 19)) (pZC (-6722) 20)) (pZC (-16234) 21)) (pZC (62481) 23)) (pZC (23567) 24)) (pZC (-2) 25)))))) (pZB 33 (pZB 32 nPq nPBJ) (pZB 34 nPBD (pZB 35 (pZL nPGN) nPAe))))))
private theorem certe8dnT (c:Int.Internal.Linear.Context) (h:present c tble8dnT) : False :=
 sumFalse c tble8dnT
  (WD 17 (jI 2285977 0x6630663004896034821ccc44ac0cc617bce5ef048fbd9c579bcdf17bce2ab891f4006bde123f913584f4d832e10a80019249af9244860) (WD 31 (WS 13 3 0x40f903080e) (WD 32 (WD 33 (jI 2687640 0x2e513d40190000404cac099580261c2413b14159a067040265604736e401e8f7ff10caef0a6d3e200f7d3dff372880f814eb16131fa005761fcf051901) (jI 2421401 0x11cdbc3ec0e401900008132b04cacfd813f6040e1213b142b3419c10132b08e6dd3dffe619714da7e7bfe239b17c0a4d62c8401ec2bdf2fc80051905)) (WD 34 (jI 2687640 0x17289e40190000404cac099580261c2413b14159a067040265604736e401e8f7ff10caef0a6d3e08e6dd3dff372880f814eb16131fa005761fcf051901) (WD 35 (WD 33 (jI 132483 0xccd) (jI 2421401 0x7d8131cdbcc7ea200c8000409958a3d818fd163f4470909d8a159a0ce0828f604736eb3eaf30cb8a6d3f67d511cd8e7db2758bc48d88d02c85c05d)) (WD 33 (jI 132483 0xccd) (jI 2151064 0xcc737bcf0854655740000198cc2a0c2a092c069043998112b55ef3a833f0821e6f37e8338bde1834945429e58441f50d0fa1b4ec)))))))
  h (by decide +kernel)
private def tble8dnL:=(pZB 53 (pZB 26 (pZB 13 (pZB 6 (pZB 3 (pZB 1 nPAg (pZB 2 nPAB nPGa)) (pZB 4 (pZL (pZQ nPAy)) (pZB 5 nPGb nPAO))) (pZB 9 (pZB 7 (pZL (pZQ nPEo)) (pZB 8 (pZL (pZQ nPGc)) (pZL (pZQ nPGd)))) (pZB 11 (pZB 10 (pZL (pZQ nPGe)) nPAN) (pZB 12 (pZL (pZQ (pZV 29))) (pZL (pZQ (pZA (pZC (-8) 5) nPO))))))) (pZB 19 (pZB 16 (pZB 14 nPGf (pZB 15 (pZL (pZQ nPGg)) (pZL (pZQ nPGh)))) (pZB 17 nPCg (pZB 18 nPGi (pZL (pZQ (pZA nPAY nPAz)))))) (pZB 22 (pZB 20 nPGj (pZB 21 (pZL (pZQ (pZA nPCa nPK))) nPGk)) (pZB 24 (pZB 23 (pZL (pZQ (pZA (pZC (-16) 8) nPO))) nPEp) (pZB 25 nPGl (pZL (pZQ nPBK))))))) (pZB 39 (pZB 32 (pZB 29 (pZB 27 nPGm (pZB 28 (pZL (pZQ (pZA (pZA (pZA nPS nPB2) nPy) nPAS))) (pZL (pZQ (pZA (pZA (pZA nPK nPBc) nPz) nP4))))) (pZB 30 (pZL (pZQ (pZA (pZA (pZA nPo (pZC (2) 24)) (pZC (-4) 27)) nP4))) (pZB 31 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPe nPA8) (pZC (4) 18)) (pZC (5) 19)) (pZC (4) 24)) (pZC (-5) 28)))) (pZL (pZO (pZQ nPAl) nPDu))))) (pZB 35 (pZB 33 (pZL (pZO (pZQ nPAl) nPCI)) (pZB 34 (pZL (pZQ (pZA (pZA nPBU nPP) nPBA))) (pZL (pZQ (pZA (pZA nPDP nPJ) nPAz))))) (pZB 37 (pZB 36 (pZL nPGn) nPGo) (pZB 38 nP5 (pZL (pZO nPA5 (pZO nPAw (pZO (pZQ nPC0) (pZO nPBz (pZO (pZQ (pZA nPB nPm)) (pZO nPDt (pZO (pZQ nPEq) (pZO (pZQ nPEr) (pZQ (pZA nPB nPD))))))))))))))) (pZB 46 (pZB 42 (pZB 40 nPB1 (pZB 41 nPCh nPBs)) (pZB 44 (pZB 43 (pZL (pZO (pZQ nPE) (pZO (pZQ nPDn) (pZO (pZQ (pZA nPAF nPc)) (pZO (pZQ (pZA nPAM nPi)) (pZO (pZQ nPEs) (pZO (pZQ (pZA nPv nPy)) (pZO (pZQ (pZA (pZK 12) nP4)) (pZO (pZQ (pZA nPDA nPAS)) (pZO nPDU (pZO nPDV (pZO (pZQ (pZA nPj nPS)) (pZO (pZQ (pZA nP1 nPK)) (pZQ (pZA nPB nPg))))))))))))))) (pZL (pZO (pZQ (pZA nPB nPm)) (pZO nPDt (pZO (pZQ nPEq) (pZO (pZQ nPEr) (pZO (pZQ (pZA nPAG nPc)) (pZO (pZQ (pZA nPv nPi)) (pZO (pZQ nPEs) (pZO (pZQ (pZA nPv nPy)) (pZO nPAw (pZO (pZQ nPC0) (pZO (pZQ (pZA (pZK 11) nP4)) (pZO (pZQ (pZA nPCU nPAS)) (pZO nPDU (pZO nPDV (pZO (pZQ (pZA nPe nPS)) (pZO (pZQ (pZA nPu nPK)) (pZQ (pZA nPB (pZV 23))))))))))))))))))))) (pZB 45 (pZL (pZO (pZQ (pZA nPAG nPc)) (pZO (pZQ (pZA nPv nPi)) (pZO (pZQ (pZA nPAF nPz)) (pZO (pZQ (pZA nPAM nPy)) (pZO nPC9 (pZO nPCO (pZO nPDU (pZO nPDV (pZO nPBz (pZO (pZQ (pZA nPT nPK)) (pZQ (pZA nPB nP7))))))))))))) nPGp))) (pZB 49 (pZB 47 nPGq (pZB 48 (pZL (pZQ nPGr)) (pZL (pZQ nPGs)))) (pZB 51 (pZB 50 (pZL (pZQ (pZA nPG nPy))) nPDT) (pZB 52 nPGt (pZL nPGu))))))) (pZB 79 (pZB 66 (pZB 59 (pZB 56 (pZB 54 (pZL (pZO (pZQ (pZA nPH nPz)) (pZO nPA5 (pZO (pZQ nPC0) (pZO nPAw (pZO (pZQ (pZA (pZA (pZA nPL nPB2) nPm) nPy)) (pZQ (pZA nPB nPAx)))))))) (pZB 55 (pZL (pZQ nPGv)) (pZL (pZQ nPGw)))) (pZB 57 nPDQ (pZB 58 nP8 (pZL (pZQ nPGx))))) (pZB 62 (pZB 60 (pZL nPGy) (pZB 61 (pZL (pZQ nPGz)) (pZL nPG0))) (pZB 64 (pZB 63 nPAd nPBJ) (pZB 65 (pZL (pZO (pZQ (pZA nPB nPV)) (pZQ nPM))) nPq)))) (pZB 72 (pZB 69 (pZB 67 nPA6 (pZB 68 (pZL nPG1) (pZL (pZO (pZQ (pZA (pZK 11) nP4)) (pZQ (pZA nPB8 nPAS)))))) (pZB 70 (pZL (pZO (pZQ (pZA (pZK 17) nPF)) (pZQ (pZA (pZN (pZK 18)) nPC)))) (pZB 71 (pZL (pZO (pZQ (pZA nPAF nPG)) (pZQ (pZA nPAV nPH)))) (pZL (pZO (pZQ (pZA nPCj nPBA)) (pZQ (pZA (pZA nPT nPM) nPAz))))))) (pZB 75 (pZB 73 nPCe (pZB 74 (pZL nPCw) (pZL nPDS))) (pZB 77 (pZB 76 (pZL nPCt) nPBS) (pZB 78 (pZL nPG2) nPAf))))) (pZB 92 (pZB 85 (pZB 82 (pZB 80 (pZL (pZO (pZQ (pZA nPAF nPc)) (pZQ (pZA nPAV nPi)))) (pZB 81 (pZL nPG3) nPAu)) (pZB 83 (pZL nPG4) (pZB 84 (pZL (pZO (pZQ nPEs) (pZQ (pZA nPAM nPy)))) (pZL nPDL)))) (pZB 88 (pZB 86 (pZL (pZO (pZQ (pZA nPT nPV)) (pZQ (pZA nPL nPM)))) (pZB 87 nPBi (pZL (pZO (pZQ (pZA nPL nPG)) (pZQ (pZA nPT nPH)))))) (pZB 90 (pZB 89 nPCB nPAv) (pZB 91 (pZL (pZO (pZQ (pZA nPAF nPz)) (pZQ (pZA nPAV nPy)))) nPBe)))) (pZB 99 (pZB 95 (pZB 93 (pZL (pZO (pZQ (pZA nPe nPX)) (pZQ (pZA nPt nPR)))) (pZB 94 nPAT (pZL nPG5))) (pZB 97 (pZB 96 (pZL nPE2) (pZL (pZO (pZQ (pZA nPj nPd)) (pZQ (pZA nPu nPQ))))) (pZB 98 (pZL (pZO (pZQ (pZA (pZK 16) nPz)) (pZQ (pZA nPBy nPy)))) (pZL (pZO (pZQ (pZA nPAL nPAJ)) (pZQ (pZA nP2 nPr))))))) (pZB 102 (pZB 100 (pZL (pZO (pZQ (pZA nPAL nPBA)) (pZQ (pZA nP2 nPAz)))) (pZB 101 (pZL nPFd) (pZL nPFZ))) (pZB 104 (pZB 103 (pZL nPC4) (pZL (pZO (pZQ (pZA nPx nPX)) (pZQ (pZA nPv nPR))))) (pZB 105 (pZL (pZO (pZQ (pZA nPx nPAJ)) (pZQ (pZA nPv nPr)))) (pZL nPDw))))))))
private def bKT:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 16 4),(WS 15 3)].getD i (WS 13 3)) (WS 13 3) 7 1 3
private theorem certe8dnL (c:Int.Internal.Linear.Context) (h:present c tble8dnL) : False :=
 sumFalse c tble8dnL
  (WD 59 (WD 52 (bKT 0x10498fd00d5aa1acc7f07fce2000823fe6cbfb623fe683fe662ee810692090043576466b31fb8d124302e908b05fc3b5873acc61160a3acda10d420338f94759b9435b3d228ed10951600520734492f090d25303bc2f80af0064532b8800212656ce60c4995a132b31c2413b14159a0e704604f818ee8532b997a6fc8e6dd17a61000a25b9652d00263db2484208fb020049e73040ae84c224905c050f18989898989898991081f101244018e9a0102b0e0a2f2c23801a608f515911e877b331c40001198c0238cc607c318cc66258034820733044aca2c31669f920860021a5407a1b91bcdf2557205ef380f43b23075a02ba206404dc73244af29204e03c3b1ee0039e6388000b318047663027f293b1e966334b001a418e6602256807eaae443006a4b5bcdf355c8bde7000225e9d67a1ba6a9925813069090041873441ae9560246c84e9cf0606ee3d0ef6331c4000086636e7342198c703710663309600690407330225653d0425c4594af21f43626f37c8aae4bde61e8747535005722064049e73444ae200c17e9004be013759c4a01c89100eaea124ca53768f43bf6cc7c40018998f008e663c07accd998f325861a41c1ccd80895b808e3d042443189e86f80ef60de6fe555da17bcf83d0ef3bcdda1519c40f15c2f5004de732472e808ee6fa7a1dec6638800010cc6c4cac4331a0663309600690407330131ea844ac92188844bf446492f4362379be455725ef30f43a22aad38854191031d7c6004de732422f081098031f09900c031f29152053e878484db43fe62004ea0008017c909b492136d17740834904802024d1915764c28a626ad43ed225160be4d5a90ed61c00048932d6b2628bbeea83b862204e072e422e3d59214fdb7828978d059762d5b47d00018023d12f0744bc3041ac05be680c9a005e6ef83c18197f0b268000756c3130a87c8959094c5586ada23b12c00473563b48ee364056472e482e222c5a368a2200770a9019a013e90d6014071a132e34786343c9e8671f287a1ded98e20001331804733180c4a85998cc9601a41073300f4b9c0112b40470cfc8a07a1b90de6f9557202f79c03d0ec8ded9742a043d04262064051a73247af099000031f27dc7d72b8043d0efc8aaee2198f88000620cc780470663c3491030663cc12c301a41c0399b09f8c80895b007e7a080496244f4378ef37ecbde783d0ee228754f08546622078dc2f4005a47324caf099018031f11214c11e022b2e1e877b331c40001198c0238cc607c30c5642331989600d2081ccc02384a22566a7e4821801e82101e86e46f37c955c817bce03d0ec8c1d680ae8818c700004dc734472f2d29018e688d14e1c0502a9c02060146b140fae3d5881a3c20d0f2790ce3e487a1de6198e1000008331a0198c0312a1306631825800690401ccc0104b98112b233f203e82007a1b0ef37842ab88bde607a1d08ded968440c4052093248ae80fe0e1c3d86c9238419a0146b120e2e32a6a2d1e187a1de6cc70800026634198c0b76e9998c64b0069040e660412e602256c88600f41081e86e01de0379be2aae217bce07a1d8ef3551030bd58a0045a932422f43aba7a1de447019663880004cc6cab6bc998d0cc664b00d208399842256807e7ab1484b3323d0dc091c106f37d6344c5ef381e876779ad0a82b85ea22064049a732422e53453876b0f05e0664ff9c4001047fcd97f6c47fcd07fccc5dd020d24120086aec8027e34491817488b05f50d42476b0eb598c22c14759b44ce3e529a611ad9e928ed109516004e073449ae759b982f0330534ce0ff9c4001047fcd97f6c47fcd07fccc5dd020d24120086aec894d31b1a248c0ba44582fa86a10759b9476b0e7598c22c14759b44ce3e69ad9e928ed109516004e07364b2eea4a031e008070807af099060031e84120a9028050e3b) (WD 77 (jI 2143129 0x5b3780fe0007318e63166266610cc24b001a4180e66922568ff8011d0a6ea0b92379be42abb17bce86f364008243fc1e8750854502a12c0a8473c8) (WD 65 (WS 13 3 0x4209054814) (WD 71 (WD 67 (WD 78 (WD 64 (WD 38 (WS 12 2 0x84c830) (WD 38 (bKT 0x13c90cc6e0b9388386b30010e638731c2cc6333121989258401a41c01ccd82bcc70112b61ff28252027a2326f37e2e8442f79e2417240379b8905d110ab0ef17605f21e00498934462ed0d108d14944be43f98000005f79e238a62af895919800344b2ee4b314f2598a7592e54c972a106b42df360c9a10749e8783043d8ba011c208878543faa62af49b320c2a18a6d38293640848d7a67183266c6720522736512f2d30331c9ee07c102f39ec0702f79e0aae8c00008cc61331c2331b44b0034820399808540225600cc68802490f9105ef394b86297140cd2804ff0a897651fbb02049c932422f4d6b5002656acf9be2c2e801f9bf6384736f80004027c384813b140acd00c7e819c100239006243a879200c3239b74514210ea02514e396faaa388330e2204e072c40af645600ffc13f4a809e51222188200c0716102f689d50428c80c0cc65a1187c34d6902c0af80aae8c000004fc12c00348200e6606054808959146401b00002c09855dfef4080b1c17bcc2b02a10aeff4c440d2056092c422e402df9a097a55aa51222188200c07180faed130331c379a628948f869339d7bcc17bce0155d1800004198c2198e106636825800690401ccc010a80112b00198d08b9a46d7a22f7994000407ed209b7828bce94629d020520932462f4d51220782575a70d7c0472f75c2f79f0000598c598c4cc48661466112c0034831ccc2225687fc007ebc6237d8aa7a3cd57197bce4004453d164fc892440da0bae47d891e1c0045873847af0161d100040d08072e8e9f8d04be8a9a524442b10200c09180fae40c947d006bc01662142b10200c09180fae4ddbbb4058f017ec0afc26f260008cea8399d50729d506c9d50613aa0c2584348307334215100895b189492023ba44191604f0998860de6fc97406b02be45815cef367103a47e6e863cd9604dc7364eaecd860000b0605aed0d1414532be08736701bd9c57e200ce6000b12657a10e6cccd311669888384b09d8b82b34c18fd619c130c0ba004706f89d369fd99c57d239b7cb38ac29b4e2ce4307b0301a1e4ee796c49de662000000522736502e85122810e4050ebfb652a2c02bcf39f814c0b6000849958932b1730684cad099598e1209d8a0acd018fd06704009f6534855d1429b4fa65ea09e73e88e6dc89e738a6d22279e648333693d6891a6b5204de7364c2f2b7c08f0001663166313312487f8198419844b001a418e66010a88225687fc007ebc6705c91bcdf355c8bde74379b200229f8da961527d851e28004187323e2ecd860000b0605af0d1098031f0d1060031e29) (bKT 0xd14d2490cc7d2d9bf96ad53000411ff311ff310ff9307fc407fc4177408349048021abb2027f0008f2d3668b05fc3b58736cde32d2416cf20fd480319054a69842db6d226edd0a5100052073449aed0d0d1446fd57bcc47fdd55dc041f7f2000308cc788d946e23651b1e60e2f307104b0c0d20e0399b0c4ad83fe78307de593e90a0a58083cc26f37f617bcf8107d846815e471280e3bd3cfd681bb08005209364eaf08d4d4d5502d03f015d5287d6ca6e239b7c0008532b14cac49952132944ca4384804ec58acd04670485fd801fa35694da7cc01868e6dd4ade03edd4caea264f249681f2410a4896c124b6c413b1d0049c7384d2ed4d50d50d0031ff397822800040b0c082f00eac100040d08072f0d5018031f0d5060031f0d4301fe79f688e6de200c818fd74000849958932b1132a2bfb48995a132b31c2413b14159a0e704263f4c995ca2db05369fa8e6dd4ac70a6d232b344dc90d258424a9848fb020049e7384aae4fe1e03bf59b982f0330534ce8001047fcc6fedc57f6d07fcd07fccc5dd020d24120086aec894d31b1a248c0ba44582fa86a10759b9476b0e7598c22c14759b44ce3e69ad9e928ed109516004e07384f2e80ff98bfe6a484e202baee8020d260240148abb287fcd54501d5a8ccd5644582f9d5a90ed61d08b0590024498a555554406b08dc36820d31004dc72c3c2f0d1014031f09403f527dec0df9034fc0aae98000083318833197d0b9401ea401ea025800d20807330912b04350803f79d9240d11de6f4a45b05ef3140d31223a96394842150302f841740156a4004e07364a2ed498d4d4d4d5503eaedffcc033d315c5ef3e00004cc6266319958998c0b8178cc664b00d20839984895a027886083bc1bcdf2aae35ef3a8e686f34639e28beb27d5d6478d269e3069090041a73846ae9898989899755932bf331c8ae0a03fd315c5ef3e00004cc6a663014124cac4cc664b00d20839980895a02b886083bc1bcdf2aae35ef3a8e686f34639e28beba478d269e3069090041a73643ae7fcf47d5d01fe98ae2f79f000026631265799958998c01f998cc9601a4107330112b405710c10778379be555c6bde751cd0de68c73c517d6a1504478d269e3069090041a73645ae4905603290c0040d0c092e4c1c2ba65109464511084008140908020100b1c13af09900c031f48b5a884cac023b3e6fadfb1c4736f8001009f384804ec58acd00b0ba819c12023c01894da7cc01868e6dd5142043a84d14e265bed63f4428e24930e32049c72c3faf74510ed0c23954457870460040b1a0dae4905603290c0040d0c092f099000031e7d07d098031e338f95ff36d0f27e3d0ef8aae980004cc6266319958998c01f998cc9601a410733006e4840112b687a085067e4503d0dc86f37e0c4c1c02f79c83d0ec8ded9742a0e20621eac50051a7364aae3fe6019d02a043b58791552740041ff98ffcc7fe62484da02fddd0041a4c048029157651ff310554974531abb19ba9088b05f20d5aaced61c802444582d93145d06108dc31844f9f004da7364c2f0d50d0031f0d5018031f0d5060031e5b206440080d08072e7d5d01fedb522f79e50a8e80002663133188cc45ff246634331992c034820e6612256a8543086083bc1bcdf2aae35ef3a8e686f34639e28beba478d269e3069090041a73844ae43ac88e260080b0a082f09645600ffc13f4a809e51222188200c0716102f692567ef023f0461e7012601029120caf2d6d482c0a82f34c7bfd8cc6c4f399e7bbe97bce17bcf155d3000009f258069041ccc22256808feff46f37e97bcecab79200111e87542a080546045a72c3aaed0d0d05813c5b3cfcbdd785ef3e06b8d9a1bcddc6f37715e6ec8bcdd52f375012c301a41c0399b12256c3b05589ddaca0ba30de6fc840d125ef3c708de6e67a1b908546339b084e7fa604449364a2e434229a060050ecd860000b0605af7120f2c0e0040d08072e9051e2c0040708072e88180c641406a49c06f1f27a9d0f27e3d0ef8aae980004cc62663119898661033084b00d208399840895a0ff800fc33f2281e86e4379bf06260e017bce41e87646f6cba15021e8218051a7364c2e8e9f8d04be8a9a524442b10200c09180fae402df9a097a55aa51222188200c07180fae9021fe16097c4b703e2488903482010471a11af0d1060031e59))) (WD 84 (jI 525199 0x480cef543824e4959514240214241881) (jI 2556828 0x2433180cfbd68aa9420f5502800144995c4995c44cacc265502655070942762c159a4738240bfb4af68941be0e9b4fc8ae42239b7967150a6d3167211343c9248662f3cb449de64110cc8))) (jI 2556827 0x1dac3e29a67677f624b40fd800208ff988ff9887fc983fe203fe20bba041a4824010d5d9013f80a9a634b4d91219888b05f4fd48b6cde1160a36cf226320b4b6db49376e852880)) (jI 263813 0xc3a0071603)) (WD 52 (WS 12 2 0x868830) (WD 64 (WD 53 (bKT 0xf8fd313e8fc00750aaec003866388000b31a84cae998d198cd2c0034831ccc22256e0d40109ece6398fc9f8bde700022fc863d0daefe2428f48b026053ab004587343f2f197111294d208c8c8d32be156e221f04eadc0198f88008731d198e2132bc731c72c201a41c0399b12256c4fa9f7431028280aa4077a0de6fc42abb45ef3c0ab42379b99e31ae56be8094a200458936462fb02590b060040b0c082f08d0130805c103407bf08d060031e806fdc047e188fcda014290e0b2e82b734d24df2b18410cbbc6098a57e26295e07fce2000410ff9afdd5083fe63977820ff9985dd01069204802155d920988a92f56225e00884c5172bd0b3c8d5a93b58601314ac85e859015caa26405a273651af042560120020aa6803060100d100daf2c215100ffa1e4f8f4b9834784bd0ee18bd35f43b80331c4000020663008e06630bc5398198cc096001a4100733088958023b3f208f4362ded9790557217bcc0f43a3bdb25085413d04042206405627364fae2fe08032c012f804c2225fcda446020891411af20f7c0a7f43be969a4bf43be198f100044cc75995c8cc74331cc9610d20c1ccd1112b601ff43c221881ff4b07a1bc077a0de6fcaaba85ef3c1e8773bcdaa41ef91038b614d0049c736492eaa514010c0040d0a082e7a1de143abc11c061e8778663880004cc6aab6bd198d0cc664b00d208399842256807e7ab1484b3323d0dc091c106f37d6344c5ef381e876779ad0a82b85ea22064049a734452e83f21f10e4050e83e21b90c4050e1d) (WD 90 (WD 82 (jI 394638 0x27702561612304098862630f8083) (jI 2413718 0x2a0e77331a9e877a8a79307a1de4000013f258034820733042256b9eac51f9a847a1b8084f90379be5f3518bde701e8763bcd342a0570bd422062)) (WD 53 (WS 12 2 0x86a830) (WD 53 (WS 12 2 0x86a80c) (WD 38 (WS 12 2 0x84c830) (WD 44 (WD 73 (WD 82 (jI 2413467 0x5a07f015dae3fe6b8fe800036b51cdad472b5a8d96b5185ad4612c034820e6610895a38c4c808f0b25c8d71b0ad0241bcdf2aae417bce06b8f9de699d18a150352bbc39d0509bc2) (WD 92 (jI 131972 0x4828f16) (bKT 0xa9593c8cd0d0d08c8c331c03388a679b6a67d6d4ce8000598d8cc54cc4480de5258001a418e661044ad132a06d0cf9df08b6a548de6f9aae40bde705b5324168d5ba31010a891ade93378404d873445af6150e020903060040d0a082f294d32bcb31c4632560436ee027e16c3cb235ff3235fd00004cc6011ccc6532b1331808bc8d12c034820e66102256e061e3a10c08c8d6c86f37caab9017bce0646be4685fb03192ac3d04262064051a7384f2f81889580a054f21c020600c0d120daf2c95188826578b31cc1e86e679bc2015f1615b59e20073001c40000998d066314cac2663192c01a410399820895b0156b2228210de6f8aab8817bce000108c97ac0f18d8c40c404da936492f15a207f19da7027f1a091302c850014691811aee67ef89d8f61c208e3844832c40060102922122e4234092103405ce4cae011d2405005d801720008532b6352ea09954265448b4da384804ec58acd0467048730401facec6bac745369f30062239b7000288a6d367e68563f448b884993892049c73446aecd860000b0605aea8a8a8a8a8a8a8a8a8a8a979bb7a9c7fcf661a7df8b7d593b37d59390001210ff9cc1b637600ff9901ff3089303889200a00bba40834989576500bfb65efeec4b84c046faa8444582fc950a41f6b0e01beac911a960f813115312a89c405e493454ae82797c2731d71c78206140c58e0102b1a10aebe31da3d99e020b1100613015448246018891a132e3812ff89d8f73826844832ce01029180fae42a4092103405cf0a9060031efc5f67ed3e116134e1d0481260144918102e699b58702404870e0080b120bae7e33b4f64f0216091302d10106014691810af9c4a20e0040d08072f0a90b0031f0a913c031e4b84000050805af08d060031e2a17f19da7043e06411302d10186014691811af294d508c8c8cff9c615100cf1313fa2627d000023318ccae2995a0cc6833180c8d5a12c01a4103998625612a5cf00fc21812262300ef00de6f92ab902f79c1131396f34d7ef142a084a2850dd6204dc7384b2ee020903060040d0a082e4234092103405cf08d060031eff9c4598f60436ee027e16c3cb235ff3235fd000023318ccae2995a0cc68331808bc8d09600d2081ccc312b3030f1d043023235b21bcdf2557202f79c0c8d7c8d0bf60598f587a084a2064051c7384eaf042560120020aa6803060100d100daf2d0a888c5e9dffce015c7a5ce034786343c9e47a1df87a1de80001198c665714cad06634198cc4b0069040e6618958023867e4503d0dc86f37c955c80bde700f43b237b65a854107a084a2064051c7384f2e3a07f19da7027f1a06411302d246014691811af3cd0d0d1608c8c8c663008e2299e6fadbf5f5b7a0000087223bb29bc0258069041ccc20895a4e3c372ab88beb5c8de6f9557205ef382fadb20b46ace8c50a811ade9804da72c3e2f50e020903060040d0a082f28d4d50d50d0031e895b800040b0806ae234c532c028153d11c02060146b120eaf2c2ba225e6e7fe6011c3d0dd9fa7780af8b15b59e400ec00720000998c4cc62331433193fe44cc651030258069041ccc20895a023855acc1bcdf2aae40bde700011192f5a0ae21e821804da73a4c2f15a207f19da7027f1a091302c850014691811ae4234092103405cf08d060031ff6d4663f4efd40cc6880c79e23522fd86a45f9000011fa77187e9df1fd3b865df21088180096000d20801ccc1112b03f4ee708149a5a9150b79bc20aae217bcc1a917088441550fb6a2017ef0bd040805a2936532f98c053c00084a18b9450c89600d2081ccc12256c2ab8705c90de6f8aab88bde72de6840021515f942a04a2dd1405b849180041a928352ecd860000b0605af79d614ac3fe7466a4bf8bb136bb3b136b90001280e868b713ff5d12a89c0177481069301200a155d94dfa77896b3e08ec4c6888b05f92d67c3ed61c03b136a237aa8f02622a6805e492c492e82797c2731d71c78206140c58e0102b1a10ae2a17f19da7043e06411302d10186014691811ae5f))) (jI 529294 0x3e4f607027d2043848414a8b1b31)) (WD 44 (WD 88 (WD 86 (jI 263815 0x141dc41062906) (WD 92 (jI 131972 0x4828f16) (WD 52 (WD 38 (WS 12 2 0x84c868) (WD 38 (WS 12 2 0x84c80c) (WD 53 (WS 12 2 0x86a868) (WD 38 (bKT 0xd47d07d098031f253154b66ffc4582fc92d25eed5aa3000408ff9847fcc21ff2307fc203fe105dd010692048020d5d9009fc045b37f5969b50ed61c6d9bc32d240b67903f52006320a465a19216db6889bb7414a20005209364f2f757d818d9589984a27c047cc6037c5576c000e631cc62cc401fb3159600348301ccd025c0895a331b0f33cdcb39447e5ef3a1288900227a1d41aed4f39525815054db004167323faece2be0b00ba331a331c06fd574c00026631331a09b8186635258069041ccc1eff00895a0cc600ff13693d63f0bde7427ac4800443d0e916016c054216054091ab0049a73444ae4293803280e0040d0c092ee65473e877f7fe780dfaaee6000c4cc78998f1198e2663d5ff38998f325861a41c1ccd88895be91c009a49a44b33c9e86f96f37fc5ef3e0f43bcef372c68e2e654658525d5d4578881e404de7384daf845ef3e779d0bde7e87fcf81be2abbd80062cc78b31e26638b31e15dea7fce2cc79a58603483c7336244adf2e7810af0e63e7bcdfeaf79f6379bc800e27a1de90c4f25815c14eaf0049c7384aaf2c8e61d4736f57f6c043b78df0493cc04f80326000849958932b1132a24cad57f68932b31c2413b14159a014f70ce0800fed9e0915f36f45f51cdb9000a2de88cb729a04184b6b449083b2049e7384daf9d1562c0e0040d08072e5bfc09f93023f0461e328948e6010291610ae5b37f825a4bc67f0c043e2c17f4d5aa3000408ff9847fcc21ff211ff32a7f0847fcc62ee8083490240106aec932d3672d9bf90ed61c6d9bc32d240b67902b59806320a406d4216db6889bb741e9e40052093852ae6f45e37f6ce017d14da7f500646000824cac24cac2265424cac04c088bfb424cac6384813b140acd039c104005c629ec0ef202995d44736e000142de8862dca6a3be622210761f604004de9384caf7d8185898d919598378df4017021e4617b0010ccac665629953265213291c2404ec58159a499c122fecc5b3c98af9ef45e85fc71cdb800288de8ad6e53431faab6b44a10760f5050045a73443ae6a123e063ed300cc601e877d1eac5c0df155d30000009feac441eac59f562404b001a4100e66122560f5624f4102d62c27a1b17105bf2f7983d0e887105a87cd4831f690d77262206405607344cae3b2e180cc707a1dfa427ce06fd3c998000804f427c284f91427c409610348301ccd144ad0427c635091008205e86e26f37e8f9acef79c3d0ec4de6d0ecb84a7fbca972030440e404e07344aae4ef3316057c4cc43041eabb30004684619a11864f1f34ea8313aa0c25843483073340ba00112b63bf02808e9f0fc9604f2de6ff17bcf05815cef367103942a230c264170956049c734492ef583e0995c0873644736fa839b7037d3b1dd80028932b8932ba91a62a41cdb24698b070942762c159a4738240a05d404706f83a6d3f5f60648e6de99c5429b4c59c844d0f2527263acf2d127799204e073851ae4007943290c0040d0c092e864817bcfab5ddc0df6909d80011198e2331c43319de2025aeecde20412c20d20c0e668c4ad0d5d0deb0441290af751de6fd53ab25ef3caf7916f36789809ae5f58c69980b02045e73849ae5b37f825a4bc45288e043e2c17f4d5aa3000408ff9847fcc21ff235a8515288856a1482ee8083490240106aec80f4f28969b396cdfc876b0e36cde1969205b3c8344b40319052f85e10b6db444ddba20520938532e2511e546a7021f79bf015cd213600008cc623318866275369146a66a6d412c01a410399862560c3459e671172da9d532f79d251020008fa1c46252a3ce54d8142045c734442e84c224905c050f308d812f5b51e01fd574c0002663133188cc4843cec0661033021e87689601a410733005a758044ad07fc41e8214156ab06f37f05ef3a192ed200131308d910311dacb004da734472e3ec01f20018e63c731e2cc715b46a4cc68663102694b0c0690780e66e04b1282256e3fe600fc62a2b82e8e379bf90aaef17bcf800388de6f67a085085478580045151f0049a736472e2f) (bKT 0x9898988125317d9d8099986f1bf405e03dc8033600219958ccac532a64ca42652384809d8b02b34833824dfd98b679315f3de8be805c23987000511bd150bf816e53431faab6b44a10760f5050045a73645afcc54c631a7f45ef3f045c00062198f10cc788331cb13600066340331a04b0c0d20e0399b044ad887fccd53fc42f4e060c7117bac5fba1f22abb3bde7897bcc7f7426c4c11e62a2a02c42f82400562738502e6f3be07b870d7b001c731f1cc7c598f3331d0cc74961c06907c073378830ff044ade3fe762433124a58ef1a3bcdfe5d0b31bcef08649e379d11bcdf6732a2842a3e1448882d777004dc7364b2e2d9bfc12d25e04be2c17f4d5aa3000408ff9847fcc21ff2307fc203fe105dd010692048020d5d9009fc112d3672d9bf90ed61c6d9bc32d240b67903f52006320a4a698216db6889bb7414a2000520936502e5bfc0efc08fc11878ca2510126010291610ae4a23c097de6fc057baf980004cc62663119898661033084b00d2083998444ad07fc6f338972d820065ef3a9440800447a1d50a823ce548b02a051a90045a7323fae84c224905c050e69221d0cc7c033c9f71f23d0eff0f43bf4000188331ed833600198e80663a0258603483807336244ad804cae7168f11e8201258913d0de3bcdf8855768bde783d0ee228754ee9220822078d7644005a473651ae9925317d9d818d9528536c80d7916600ce000a24cae24cae226564ad180132a8132a8384a13b160acd219c1225fdaa67144dc1c74da7e5006511cdbd536988005896e599536c301011210831536c004e0734492f8999289f049c5576c000e631cc62cc4ccc219849600348301ccd044ad3ff18799e6e59ca23f2f79d09444801020007a1d421514f39525815051a9004167323cae6715f05805d198c05fc47803380004cc62663411d72066283314258069041ccc0112b4a65401fe26d27ac7955720bde7427ac4800443d0e916016c05421605408b470049a734462e4293803280e0040d0c092fcca8e7d0efc10faaee6000c4cc78998f1198e6198d0331a12c30d20e0e66c044adc9ff3571cc0a64527b3989e86f96f37fc5ef3e0f43bcef372c68e2e65465b513d6940f8881e404de7364aafbc6ed7bafabde7e07b8aaef60031cc78e63c598e436f0331a198d258603483c07337044adcffcd4e84028ac4ccacf79bfd5ef3e400e2379bd9e86f21bc6da8bff25813c14eaf0049a7384a2f51b7a733e04fba17c057aae980004cc62663119896634033081984258069041ccc044ad27fc008e4ca3a457b4e67a5ef399cc85228673628db72546d64ebd26baf053ab0041a73847ae5bfc0efc08fc11878ca2510126010291610ae4a23c097de6fc057baf980004cc62663119898661033084b00d2083998044ad27fc6f338972d820065ef3a9440800447a1d50a823ce548b02a051a90045a7323fae84c224905c050e539557fce019f1e71e02f800413fe6dcb6407fca0ff9126295a2ee80106931200802aeca57f69a622a4ce2d14ae088b05f2d5a9076b0e8868fa40049a9ca4aa262628350051e73247af099080031f09900c031f25317d9d81986f1bf405e03dc8033600219958ccac532a64ca42652384809d8b02b3483d41419c122fecc5b3c98af9ef45f402e11cc3800288de8a85fc0b729a18fd55b5a25083b2045a73645afa6371cc87f4bde7c11700022331c4663886632e76200cc50198a09610690607334063d3c44ad01ff2a56e845e392f751aabdf25574c5ef3caf7911557b7898074c695e9d280b0204de7384aaf2198f338af81eea9426000a24cae24cae2265657b440132a8132a8384a13b160acd2044332338240bfb4023837c1d369f915c81338af48e6de59c5429b4c59c844d0f2492198bcf2d127799204e07384fae5bfc0efc08fc11878ca2510126010291610ae4a23c097de6fc057baf980004cc62663119898661033084b00d2083998051a90225683fe3799c4b96c10032f79d4a20400223d0ea85411e72a458152045a7323fae84c224905c050e539557fce019f1e71e02f800413fe6dcb6407fca0ff9126295a2ee8010693120081f61be02aeca17f6ace2d14ae088b05f2d5a9076b0e8868fa40049a9ca24c4549aa264051e73247af099000031e39))))) (bKT 0xd4d4d0d10d10d4031e8eba7015c6909e82aec0ab900062cc78b31e2663923fca8247b148eba6491ec6258601a41e399b1112b704f5a201f93504a01341061fc379bf9aaed0bde7c00aa21bcdec7a08527d8dc16001204dc738502ecd860000b0605ae7d801f2000c198f1663d0e73f808e0269258603483c7336244adc331ea8250d5766a40fc6f37f355da2f79f000388de6f67a085441a858004373430049c7303f2ed0d12531819d8d8998378df4017021e4617b0010ccac66562995118fd4132949948e1202762c0acd24ce0917f662d9e4c57cf7a2f42fe38e6dc001446f456b729db6b44a10760f5050045a73443ae343c9f20f43bc06320b93949016f155d1800004198c20cc620c4a840242bd0d62c18e520758b08096001a41007330489581b9207cfc80fa0801e86c2ded97b2f7981e87421bdb2d08818463440056093650ae6260f0e65464bde7c03f76cbb02deabb300044cc71331c4e98649fc80829d0ced97494e884b0869060e668844ad85cf18d0f2484a423d0de4de6fe8bde791e8773bcd804f93ee311038e346004dc7384faf843d60f92433111cdbe01fab9180b780333000512657126571132b18f8701f5e32b9111f5e41c2509d8b056691ce09045b6008e0df074da7f51cdbd338a853698b39089a1e4dcf2d1277991f606004e073850af7d2c4730ea39b78378de04ffa82009f185cc0010932b126562265458fd004ca5099483848276282b341ce0805fd9ad9e0915f3a6d3e817f1239b7200145bd1196e53ab6b449083b2049e73649af90265604730e51cdbc3bfb80efc2e5180023b1fa58e1204ec502b340e7043de6e081651d369f202ca24736e20014311a865b94d57a3089083b023d1e0049e92c3f2fa1a4e9143f027e599661492c4c3d8010291a102e86923410e4050eb8fb2f04a98312012f02183a8c6010491a112ec6416c7a1df0ded97b193c9ec6f37fc00001066308331840cc42218010cb7d18c9e4c72df48096001a41007330489581a3c27cfc80fa0801e86c6155c21898382f7985e874237b65518c82a0881848e000052093a54ae968ef2f79f027f79bf80ae29e8d800226638998e2331896fc10198a866284b0869060e6688895b07fcb12d1f2f100deea8a45117bcf37bca8c4c104b4763f7432202c47e400049c736492f7c2d9bfc12d25e04be2c17f4d5aa3000408ff9847fcc21ff21534c003fe141ff082ee8083490240106aec804fe08969b396cdfc876b0e36cde1969205b3c81fa90031905516db6889bb7414a2000520936502e4a23c097de6fc057baf980004cc6266311988c2a00330a1984258069041ccc2225683fe3799c4b96c10032f79d4a20400223d0ed3ce548b02a051a90045a7323fae84c224905c050e4a8a04b1b9c4331d95b51ee2aba300000833194db39c170387637215c0e0bd0e8812c00348200e660912b0189c8eab541f41016f37997bcc592ec1000140881864bbc004e093246aec9e4e043bd0efcf43bd00004cc6266311988d31070c6414196fb4c9e4c996fb84b00d20839984225683478601f99f9127a0840f4370bb9041bcdf2aae417bce07a1d9de680578818847010049a7384eaecd860000b0605ae29)))) (WD 35 (WS 12 2 0x846830) (WD 83 (jI 2417562 0x7fcfc6c36605780062cc78b31e2663a331e5ff38b31e0f43bd258603483c7336244adf03bc0aada490c6008096f37f355da2f79f4379bc800e00fd879181103e6767b8) (WD 52 (bKT 0x98989898d4d498988c8c8124cc6e9eb3dc652b30000b318598c266273312a580034830e6608895a0cc6016cddc29ff36f37cba6c65ef39def0000423d0e96bb080a822c0a806ce6004589323faf7f6c03bec36780be000849958932b1132a24cad57f68932b02dcb343848276282b341ce089bc1084c23468b945369f2803108e6dd12bd69000a808307d8b0b30b1585f1004de73447ae70d7035c004731c731c598c6ba14386b35d009eb3a96101a41c073364895b03bc082e4a9e88e1291ef37e42abb8bde7a1bcdc80188ab0e946d22ec20f7b0045873441ae99283fe7b608bb000184cc784cc78466384cc78210c91ff384cc781e877912c3069070399b0112b726c366889a807a08464bd8f79bf8aabb22f79f2de6e1000e8881e18d58e0049e93447af25f3dd2940860f1c02460102b120cafff3c037eafe0ce81f017c0018998f1331e2331c4cc7abfe71331e07a1de8961869070733602256ebd8b28f4108c5348de6fe555da17bcfa27b732001d015d9c40f15c2f5004de734482eff9c08700ec01c8000e631cc62cc4731a87fcce6307a1ba9600348301ccd0d60d044ad2de0daaf8b28608ef06f37c855762f79c00111bcde15c6220733b390041673842af2530998194378da003f007fff3c05bd577300062663c4cc788cc71331e18d2d1ff38998f325861a41c1ccd8112b700fcb9e0216a1663e7bcdfe801f05eebe00038ef3733d0de5bc6990c8f25813c14eaf0049e73a4faf0c93cbde7e01fffcf016f55dcc0018998f1331e2331c4cc7abfe71331e64b0c34838399b02256e01f973c02bf32598f8deeb1de6ff57bcf9bde63bcdccc4c18219266d459403ef24058c14eaf0049e73a50ae379afbffcfaf79bff555de300070998f84cc7c2331e1331f02f7491ff3c2663e325870690781ccdc02256f7323016e729c6f35e45ef3f16f35137a281da940440255dfc308cbf9436024005209364e2eff9ee513f5d946000398c398c2cc4398ca1ff31cc6396001a418073341e72a044ad71e678dcb1ca23c77d917bce42511100213d0e90ae2160540c34600416934402e84c224905c050e204908461034064f09900c031f25319d81bcef807e3fe7e06b800e398f8e63e2cc78e63e0101a07fcf9cc7ce58701a41f01ccde0d213c112b7e0ef408b2f4a18e3bc68ef37f90aaef6379de10c93c6f3a2379bece6546beb97928911204dc7384f2e2b59ec958fef7f6d716dbf500646000824cac24cac2265424cac152988bfb424cac6384813b140acd01f60419c112995c7b65c64ac7e44736e32b1c036c832b3423724235acc62584222a612204de93a502e379ab9ff3af79bfd33dd1800108cc708cc70866308cc729ff308cc7189610348301ccd04f1a044ad3cf5809e2030490197bcf400061f43a06f34171f024f6e6360542049e934462e84c224905c050e265700efb0d9f017c0028a65714cae24cacb373a132b22dcb3a384a013b17159a423d84e033826132badbd803a040670514da7e600ca11cdbd12bd6c800b6544599cc2e4051e73247aeeb9f021c04ec02720020ffcc7fe62ff911d53318d81abb103ae79abb1ddd0041a4c048029157650a7c5c4f29671888b05f20d5ab0ed61c002444582d93145d06108dc3183e265004da7384aaf0d50d0031f099000031ed4d47d07d098031f3154ff9f1379afe379bff555de300070998f84cc7c2331e1331f2bfe784cc7c64b0e0d20f0399b8444ade6379af2323016e72a8bde7e2de6a26f4503b52808804a42bbdb2dfc308cbf9436024005209364eaf7d9d8198de77c06f2fedc0b7200cd800429958a65624ca8a6561d6125fda299599c2404ec58acd04ce09cf339138cef79afd1cdbade68400509f6c16e59a0400a10820ab4b0045c734452e25a418f583fd17bcf807eff9c05baabb300022331c4663886631198e02578587fcc46639896106906073340247fa2256ade9d2f0dc4bdd465a3ff42f79e57bc88968fde260112d20d80b001cb550051e73a51ae48663cce2be01fdfdb80b780333000512657126571132b12657023afd8bfb624cae6384a13b160acd208b6c19c12013c1be0e9b4fd99c57a4736f2ce2a14da62ce42268792490cc5e796893bcc828175004e073a542e5bfc0efc08fc11878ca2510126010291610aec1a4fedff3f1756e3f86f37ff555df18003c2663f0998fc2331f0998fc085c31d1ff3e1331f8c961e0d20f81ccde0663f802256f91d5b8f3856283aa1830ead4702f79fc03ab7188c1a4f3fd9b1dd5ec00da77e005a293857ae7fcd02611bab6a3e02bd574c0002663133188cc44cc6aff91331803d0ed12c034820e66006272802256d0f410a055aac64bb7e05ef3a0c9769000a02b8e20621eac50051a734462eff9f021c03ec01f20018e63c731e2cc715b46ab31e41ff3ce63c009a52c301a41e0399b81ac1a0895b808e31515c17471bcdfc855778bde7c001c46f37b3d0428576858004555070049a7384baf0d50d0031f099018031f0990d0031e43) (bKT 0xd4d0d0d50d50d0031e417fcc5ff313fe448fcfc0ff8a3fe22ee8020d260240148abb289fc152b7175cccd6ec44582f9d5a90ed61d08b0590024498a555bb8406b08dc36844c71004dc73241ae417fcc5ff313fe488fcfc0ff883fe22ee8020d260240148abb289fc152b7175cccd6ec44582f9d5a90ed61d08b0590024498a555bb8406b08dc36820d31004dc73241aecd860000b0605af50d0d12531782d8a6b32b5ef3bfc0020ccac332b0a654e9952b84804ec580acd22670484cacbe671138ce146a16f35e43b079c736e4379a880142b72cad3ac284208109e60045a93242af7d81859515984a27c06f80602dc5576c000e631cc62cc443a9a04ba201012e92c0069060399a4895a37db0f33cdcb39447e5ef3a1288900227a1daf39525815053ab00416734402e73ddf0179a7328a1603318e00013096001a410073302895883dfe0cdc00aade784f7f897bcc2ab780800105e870379a439bd60ac0a0279c80049eb2a3c2f7bcfcd642ae3e83025e192401f80018cfec8cfec8a7f624fec931f4133fb2625860d20e07336312b6c76e857d680e1f342f758ef37f301fc6bde7caf798b79b9e260aa0d553016214418004a07384e2f0d5ac100040d08072e446dc17bcfbffcebb9e7f555d8c0010998e1331c23318415d1198e27fcc26638c961069060733422256dc91fe8b31e1bdd422487d4bde78def2124846313055e95d8880b1014eae0049c9384baeb66ff04b497b4fe1ae2c17f4d5aa3000408ff9847fcc21ff21036a10ff9893f8423fe631774041a4812008357649969b396cdfc876b0e36cde1969205b3c815acc031905516db6889bb741e9e400520938512e9447b4035ef37f4155d98000e630e630b31083a9a025c8804025c92c001a4180399a2225686fb30799e372d45ef3904a22200423d0ea9e72a22c0a80a75600456934422e84c224905c050e56c700af85a2f017c00209ff313fe623fe45132be03fe287fc126295a2ee80106931200842aeca13f82cfc613ae62988a948b05f2d5a9076b0e8842a240049ab634aa262628350051e7344aae417fcc5ff313fe46ddc023f3f03fe20ff88bba00834980900522aeca27f054adc5d73335bb11160be756a43b587422c164009126295a06b08dc36820d31004dc73241aecd860000b0605af00eac100040d08072e21))))) (WD 35 (WS 12 2 0x846830) (WD 82 (jI 2413467 0x5a07f015dae3fe6b8fe800036b51cdad472b5a8d96b5185ad4612c034820e6610895a38c4c808f0b25c8d71b0ad0241bcdf2aae417bce06b8f9de699d18a150352bbc39d0509bc2) (WD 92 (jI 131972 0x4828f16) (WD 93 (bKT 0x141452531543f20fbb79afe379bff4aaef18001c2331f08cc7c2198f1c252c5f9070c252c8258703483c073370c4adc13c6b16f35c6969209e20d45ef3f1379a88de8a0a757808804a48764f233a0f8e5fc82052293650af7d8185898d919599289f049c5d7ec000e631cc62cc4ccc219849600348301ccd244ad1ff18799e6e59ca23d10035ef3a1288900227a1d421514f39525815051a9004167323cafcf77e0bcd3c0cc7626e07037e51e98001009f370084dc0ccdc0412c20d20c0e668c4ad09b8000fdeffa55bcfa1f8062f79e855bcc80031f43a22f34ec02a8d8150a164004de732472fd970c0663831307a2f79f4427ce06fd3c998000804f427c284f91427c409610348301ccd144ad0427c635091008205e86e26f37e8f9acaf79c7d0ec4de6d0ecb84a7fbca972030440e404e07364d2e4ef32202c71331095ef3d5d0406fd574c000342309a11849e3cd46414ba015190612c034820e661112b479546023a7c3e4b0272de6fd2f79c96056779a71032e248c47da0c3eb6045a7384aaef583e0995c0873644736fa839b7037d3b1dd80028932b8932ba91a62a41cdb24698b070942762c159a4738240a05d404706f83a6d3f5f60648e6de99c5429b4c59c844d0f2527263acf2d127799204e073851ae4007943290c0040d0c092e864817bcfab5ddc0df6909d80011198e2331c43319de2025aeecde20412c20d20c0e668c4ad0d5d0deb0441290af751de6fd53ab25ef3caf7916f36789809ae5f58c69980b02045e73849ae5b37f825a4bc45288e043e2c17f4d5aa3000408ff9847fcc21ff235a8515288856a1482ee8083490240106aec80f4f28969b396cdfc876b0e36cde1969205b3c8344b40319052f85e10b6db444ddba20520938532e6f45f2017d14da7f5185c6000824cac24cac2265461328813288384813b140acd039c1005fd82005c96cf02457cc0bf864736e000142de8862dca64c78845b5a22210761ea08004de9364a2e84c224905c050f1b35602f8331c0c4a87b43c9e7d0eea155d0f43b90000040cc6989502f187911b354f8c3d0096001a41007330889583d2e600fd9f9047a1b16f37b17bcc0f43a3bdb228671192389cbd040422064052273851ae85122810e4050e4097603280e0040d0c092e1b) (WD 44 (WS 12 2 0x8588b4) (WD 52 (WD 38 (WS 12 2 0x84c868) (WD 38 (WS 12 2 0x84c80c) (WD 53 (WS 12 2 0x86a868) (WD 43 (WS 12 2 0x856800) (WD 38 (bKT 0xd5253154ff9f3b79afe379bff555de300070998f84cc7c2331e1331f2bfe784cc7c64b0e0d20f0399b8444ade6379af2323016e72a8bde7e2de6a26f4503b52808804a42bbdb2dfc308cbf9436024005209364eaf7d9d818d95984a27c047cc6037c5576c000e631cc62cc401fb3159600348301ccd025c0895a331b0f33cdcb39447e5ef3a1288900227a1d41aed4f39525815054db004167323fae6721f05b3cc801d7fe6037eaba600013318998c46622663016a371ff226633258069041ccc012b34044ad011f13c93d7bf0bde70001113d7ac3d0d916cf2c04c21604c09e790049a73849aee65473e877f7fe780dfaaee6000c4cc78998f1198e2663d5ff38998f325861a41c1ccd88895be91c009a49a44b33c9e86f96f37fc5ef3e0f43bcef372c68e2e654658525d5d4578881e404de7384dae90cc6deb07d4736fabfb701bf00666000a24cae24cae2265624cae0475fb17f6c4995cc70942762c159a4116d833824027837c1d369fd4736f4ce2a14da62ce42268792490cc5e796893bcc828175004e073a52ae5b37f825a4bc67f0c043e2c17f4d5aa3000408ff9847fcc21ff211ff32a7f0847fcc62ee8083490240106aec932d3672d9bf90ed61c6d9bc32d240b67902b59806320a406d4216db6889bb741e9e40052093852ae5bfc0efc08fc11878ca2510126010291610ae3301c7e31f93cf12c37fc0fa3dff4c04dc60008c23983c23983c21cc1c23983c04b43f5a23f2708e60f18a8e303b14702067b05c28d04d43b1112c37e6d5760008949883f66d1044afbf00d5a4f8044b0de21980e3d2648f0825005600666938602e84c224905c050e3fe780d5763025e4fb8f91e877f4557701e877e8000310663c4198f10331c4198f0d4c7103fe710663cc12c301a41c0399b09f8c80895b007e7a080496244f4378ef37ecbde783d0ee228754eeabb0822078dc2f4005a473a58ae2ee4ec00000b0a072e15) (WD 38 (WS 12 2 0x84c800) (WD 53 (jI 2548884 0x1ff3014f0010e484e36bba0041a4c024014455d9594500ead433355908b05f1d5a8876b0e422c1620048498a54aaaa101ac11b86d048f8b0) (WD 38 (bKT 0x13d253154ff9f3b79afe379bff555de300070998f84cc7c2331e1331f2bfe784cc7c64b0e0d20f0399b804f1ae02256f31bcd79cb4905e20d45ef3f16f35137a280490c04402521c24f919d07c465fca205209364faf785b14c4cac043ef3be03b80086656332b14ca951a9132aae1202762c0acd2084f3067048995af99c89c677bcd7a1d83dc736e86f35200515b9668200508412045a732422f9d818d9589984a27c047cc6037c50b6c000e631cc62cc401fb3159600348301ccd054db044ad198d8799e6e59ca23c89745ef3a1288900227a1d41aed4f39525815204167323fae6715f05805d0cc674508198e03fc0001198c46634137030663512c01a4103998048d5889580663007ec4da4f58f2f7fa0bde7427ac480023e8708b00b60150d8142049c734452eef0baff9e049c0018998f1331e332bc4cc78389f6331e64b0c34838399b03484e0895be03bc185e044319ef37f2aaed17bcfade6e2001c4f43b9ef0a6c347c960572049e73445ae51223980b1f4bde7ebfe780ff00062663c4cc788cc71331eaff9c4cc7992c30d20e0e66c06909c0895be03bc09c7f2443189604f96f37f2aaeccbde7c960579de6e7103c14488ca880fae0fdf604de73a50ae4324f57bcfe87fcfc0ff001c731f1cc7c598f1cc7c020340ff9f398f9cb0e03483e0399bc1a42782256fc1de81165e9431c778d1de6ff2155ded7bcfcef3a2379bece6546beb97928911204dc7384e2e2eb4f4737d7fcc043f7bc03b80004cc6266311988998c0b8171ff226633258069041ccc06909044ad013c43079eef2aae14737a5ef398e6867b8639e28beb25d696478d269e32041a73a4a2f7c5bfc0efc08fc11878ca2510126010291610ae37a2f14cace02fa29b4febc811800414cac2995849953932a53848013b16159a003fa6c033824132b0802e40b6791457ca0e5908e6dc00050ef44316e532a13045b5a2221076204dc9364a2e84c224905c050e8c8d98c8d71fa8a6780be000027d2c0034831ccc173b08112b492863aab91bcdf355c85ef3a168d48008ba31042a25ade9337840458728352f78a8a8a8a8a8a8a8a8a8a8a8a99c00ec132bc96e59c08faa08211e42b34c00e12c04ec5c7fa3b406704c557cf505a0648adf34e9b4fc8adf34d1cdbc85369c6cd6e19621985e404c89283d2e2943410048259a01060100b100cae42a42f1050050e42a4092103405cf0a9060031e7f424c19881064402060146b100d2eaae84fda7933188f43b023e00040bb0325c0e812c01a41039981e97380895b84100379bec5ef396f34200118fda64f4108c40c4045a928372f0a908c031f9c4a20e0040d08072f9c00ec132bc0a7aa08211e56e59c00e12c04ec5c02b34c3fa3b406704c557cf505a0648adf34e9b4fc8adf34d1cdbc85369c6cd6e19621985e404c89283d2f0a913c031e4b84000050805ae33801d932b88b72ce047c00150208479661700e1282762c0acd2085a8e8670484abe7a96818215be69a9b4fc856f9a64736f2a6d308005996e196805209283eaed1e1c7fcc0c641604be8793c8f43bf0f43bd00004cc6266311988998c062f4f1ff226633258069041ccc03d2e70044ad011c33f2281e86e4379be437243017bce01e87646f6cb46320a83d04262064051a73a52ae4234092103405ce2c57767b00d792282128688200c29180fae37) (bKT 0x9898ac8d308c7fcc043cf59f015e5cd3000046631198c43311198d4ff91198cc4b0069040e6608958ad9b007ea7fa17bc241b98bde780008fa1c40571005436050433a0049c732412e7fcc043eae8f80ae1a426c0001198c466310cc4466353fe44663312c01a410399822562124eba13ce6769d409e3534ea985ef3c00047d0e202b889e894d814204dc732432eacac81ff3c0355d8c07f93ee3f81e877f83d0efd0000620cc788331e2066388331e1a98e207fce20cc798258603483807336044adaca6ec47a080496244f4378a8754f90aaed17bcf07a1dc428754eeabb0822078dc2f4005e473a582ead58acacacacacacad786d453a6574f4c33e85b967b16e59e4000824cacc0d43a809952099520e1204ec502b340670409cc118b70ca20831a9202b085b94e3133b791695184736e016e5988899db4cc2c2cf7c0055e9344d2eacacacad32b81f0d5198e013e9823f07a1df87a1de80000866350cc6197f509958866313482212c047330225650f410953f2408607d0d8b075bc8aae4bde61e87443075b47c321103147000051e7384b2e42b42f1054050e2657018950e8663804fd0f27e07a1df83d0ef4000020cc6a0cc6018bd3c132b106631d1e1104b001a4100e66022565f4103cfc827a1b16f6cbc855722f7983d0e886f6cb4312a1822063eac400560738502f0ad0130805c103407bf0ad060031eaf26c7307009fc8ccbf08961bf112c37a000408e60d8177be401b70c5792006dc29fc408a8e01d8a20819e09a87090180c44a4c4eb34445afe4112bee6075c3c9809901ab49c044b0d9103ae1015d3246405e273654af32bc5bb77598e01dfd0efde877a0000998d4cc60b9f1c9958998c5a3c324b00d2083998044adaf410c10c09e86e03bc0de6f9557217bce0f43b3bcd55bb76440c5eac50045a738472f0ad018031f0ad0d0031fff3804fddec3f098a57e26295e8001047fcd813d4a80ff940ff92a3e81177408349048020abb212fed31311527212c495c082628b98056de4d5a901dac38098a564402b680aeaa2636308005a07344eaf9c4230e0040d08072e29cacce60e9a71cbfc00101398328684039f388a72a10d08088961b12a3807628820678009a8744b1e8644a4c46545023332472d61e2c04c40d5a4e41cb58440045132461162a5a005a09324bae22b2abfe7009f4c11f83d0efc3d0ef4000043318a657126562198c32feb0663309600690407330225650f410953f2408607d0d8b075bc8aae4bde61e87443075b515921103147000051e7384bae687fd20ff99616067d06681dd86681dc8000444d0f08345e020bba00834900900402aec8a13115227ab104356a16680814b712f10d5a88ed6183340e084b712a9a1fe41544c405e492e49ae802fed8087e6547e16e59f8b72cf4000849958932b1132a24cad57f68932b11aaec48e1209d8a0acd03382283a48a83190500e2d7a0b729cc4025e5006204736e02dcb3222012e04186cc2c42a74b0055e73851af0810ac031f0ad00c031f253154ff9f3b79afe379bff555de300070998f84cc7c2331e1331f2bfe784cc7c64b0e0d20f0399b8044ade8379af2323016e72a8bde7e2de6a26f4503b52808804a42bbdb2dfc308cbf9436024005209364eaf818d95986f1be802eabfb01be4019b0010ccac6656299530e5997f403968e1202762c0acd20ce0934f762d9e4c57cf7a2fd1cdb800288de8ad6e5342bfcab6b44a10760fb030045a73645afd16f83985c807025e0007318e6316624305a8330866125800690601ccd022569ff8aef86f1a71c9e4155d85ef38002238e4b1e86c8e616c1308b0260690900456736422e732a39f43bfbff3c06fd577300062663c4cc788cc71331eaff9c4cc7992c30d20e0e66c044adc03f91c009a49a44b33c9e86f96f37fc5ef3e0f43bcef372c68e2e654658525d5d4578881e404de7384f2f0c93d5ef3faff9f01bf55de6000e2663e2663e2331e2663e0aef68ff9e2663e64b0e1a41e0e66e044ade01f973c84b150b31f89bc68ef37fd5ef3f26f3a3bcde6732a34f563c94488829d5f004e07384faf7c5b37f825a4bc67f0c043e2c17f4d5aa3000408ff9847fcc21ff211ff32a7f0847fcc62ee8083490240102aec952d3672d9bf90ed61c6d9bc32d240b67902b59806320a406d4216db6889bb741e9e40052093852ae6f45e24cace017d14da7f500646000824cac24cac22654e2654a384813b140acd019c1024cac2005c603941622824cad44736e000142de8862dca649a00458a822210761f604004de9364a2e84c224905c050e204908461034064f3d319da1a4663e356ac027932bf03fc0018998f5331e0e27d26578998f13484e49618690707336044adc03f03bc185e044319ef37f2aaed17bcfade6e2001c4f43b955aa6c347c960572049e73448ae86923410e4050fff3c0ef0b829e000c4cc78998f1995e2663c1c4fb198f13484e49618690707336044adc03f03bc185e044319ef37f2aaed17bcfade6e2001c4f43b9ef0a6c347c960572049e734472fbcd52ff9c043f79bfd33dd1800108cc708cc70866308cc729ff308cc70cf1a089610348301ccd044ad44f5809e2030490197bcf400061f43a06f34171f024f6e6360542049e934472e59f949ff31098a5659c00ff000447c6f41fe18e25dd000834984802002aecaf457c2d5a89138378b56a2076b0e422706880091acfc11311523544c4055e92a3f2e2c57767b00d792282128688200c29180fae815125307fce043ca27c057eca60007318e631662398d43fe67319cb001a4180e66879ca82256807e3ccf372ce511e77da2f79d0944480113d0ea15c85815061a300416734412e84c224905c050eff980475b3cc057ce43c801d800e400013318998c4662266357fc8998cc9601a410733016ad2044ad9ab73c4f096a369bcdf2aae42f79c000449ebd63d0d92d9e68b02609e790045a73a4a2e3fe7008ee6546033bd0efe7a1df40008998e266388cc62663abfe62663992c21a418399a127dc602256e03bc468792425211e86f26f37e555d417bcf03d0ee779b43995127381ae2071091c1004dc73a502f081098031f09900c031e53))))))))) (WD 52 (jI 1411 0x66c3) (WD 52 (jI 2524310 0x7fcf44e62710220909b680bba4041a4c024014455d9580a29c41ab54ccd4e422c17c41ab550ed61c024222c1664c51640aa9258411b863024d190) (WD 86 (bKT 0xb0b111317f6f809fde17e02b93437b0005126571e60f17307426574265731c2509d8b056691ce09631fa040721a6b132f4df4b40268e6de8bd344002c4b72ce902cd92108314202004e073247af294d3c8c806fdc047e188fcda014290e0b2e8c3fe7e03bec7f7ed8fef40018b31e22657e42657e331e8cc79a58601a41e399b1112b72bb1d69b1a7c83bc443189b1f596f37f355da17bcf8363fb21bcdedb3c2fb94e8d2115281004dc7364b2f50e020903060040d0a082e9898989898989827f0e219778c415b9a6926f958c211314afc4c52bd0001043fe62bfb712feda07fcd03fe661774041a481200815764a2622a4bd58897802213145caf42cf2356a4ed61804c52b217a16665de14aa26405a2738532f099080031f09900c031e9fc3cdc3a847cd9898a56aab69f01dc001047fcc6fedc57f6d07fcd07fccc5dd020d24120080628351576484c454957c320a7c3782ebc9ab52076b0e83c175200124b874aaa26405607344aaf099000031e37e73a2423e99a0142b0e0aaf099018031f0161d100040d08072f08d0130805c103407bfa76cc137890a110610200c09140d2f042560120020aa6803060100d100daf2c215110c5e9dbfe7009fa1e4f80f4b9c03478683d0efc1e877a00002198c532b8932b40cc68198cc25801a4101ccc28958023833f22bd0d8b7b65e455725ef30f43a21bdb2d215040f410922064055e73850ae2fe08032c012f804c2225fcda446020891411aeb0b0b07cb0b0d4d50d50d0031e7fcf815e15721ad52c2ae40031cc78e63c598e28130d663c83fe79cc784b0cc690780e66e4895b809e863102684187f1bcdfc855778bde7c015446f37b3d042857685800447f950049a7384b2e654d747fcf01dfd0ef4d1e1bf43bd00004cc622657999588e87a8cc6866302581e9041ccc22256809e21807a0841e86e03bc0de6f9557217bce0f43b3bcd5654d6440c5eac50045a73849af0a8ebff3e01dfd0efd3531cbf43bf400062331e332be2995e8331e8331e1ff4a425860d20e07336312b600ffd04048404c9e86f840d8f0de6fe4aaed0bde7c1e87796f37542a34440f15c2f5004e0738502f0b107c031eca9ae8ff9e03bfa1de9a3c37e877a0000998c44caf332b4331a198cc9601a41073308895b4743d621805cf8c1e86e03bc0de6f9557217bce0f43b3bcd5654d6440c5eac50045a738482f0a8ebff3e01dfd0efd3531ca55770f43bf400062331e332be2995e8331e8331e081b1e84b0c1a41c0e66c6256c01ffa0809080993d0df2de6ff8bde7c1e87796f372d4e9242a34440f15c2f5004e0738502f0b1060031ea124f7fe7c03bfa1dfa4a6ed7e877e8000c4663c6657c532bd0663d0663c3fe9484b0c1a41c0e66c6256c01ffa080843189e86f8077b06f37f2557685ef3e0f43bcb79ba94249c440f15c2f5004e0738502e8d860000b0605af51317f6f013fbc2f80af0064c0010932b1e60e2e60d0995a132b31c2413b14159a0e704604f818ee8532b997a6fc8e6dd17a61000a25b9652d00263db2484208fb020049e732442e8c8c81ff3c4412e7807f0a21fe07a1dfc1e877d000044198e24caf1132ba0331d0198e6096101a418073344895a297c2286001c1f387d0420f4371497bfe42aba8bde707a1d88497bfa104b9e0881c6a604005a273852aeff9e03beb8ffb5c7f4000133188995e665686634331992c034820e661112b4af0329ade98218135c6c07781bcdf2aae42f79c1ae3e779a674628541a6f04558f0045a736442ee020903060040d0a082f08d0130805c103407bed4d50d50d0031ff397822800040b0c082f78423100040d08072e45) (WD 53 (WD 44 (bKT 0x1512531a581858d98378df4017599580df1e40d80086656332b14ca88a193532aae1202762c0acd24ce09132b62d9e4c57cf7a2f21cb48e6dc001446f456b729db6b44a10760fe9b0045a73443af98f29baefd0f43be097800088663ad24280331a8331a04b081a4180e668a25680995aa29801b510077c88436563d0dc56ef9f22aba97bce1e876216ef980ae440e28e020056073247ae331eabde7955a82f79f03de299300044cc75854406635198d09610d20c1ccd12256c2656d9c5084a47bcdf91040d7bcf7bcd8800627a1dd6740c960560af790045c734432e331e00fcab7717bcf813e821f80af55d980022663ac2a20331a8cc684b0869060e668912b6132b63f6948cc637ba8def3f57bcf37bc8def266260dce56c901620a7570045c73446ae6461e1a72f97129010fde6ff535b4600042331c55e642af30ce250a25840d20c07334312b40331d0788005d08a4560069cbc8bde78b4e5134e90929215205923ca20109480049e93448af54b66ffc4582fc92d25eed5aa3000408ff9847fcc21ff2132d0c803fe141ff082ee8083490240106aec804fe022d9bfacb4da876b0e36cde1969205b3c81fa90031905516db6889bb7414a20005209364f2f7d8185958d983fe729f47e801e03dd2093000046631995c532b142a086634198cc4b0069040e661895801fc778258e9fe4e20d49800e05eeb8000447e43f43551e353604856fe0045c73644ae3fe72a608f88aca23d0ef04bc0000866314cae24cac42384a8331a0663309600690407330a256653f24086003d0423d0d8b075bc8aae4bde61e87443075b515921103147000051e736492e3fe7eceeeb95eebeaf79f822e000c4cc78932bf332bd0cc7a198f325861a41c1ccd8912b7c077830c2088630711e5bcdfcaabb35ef3e40038ef3733d0de7bba9b7e7f25813c1a4270049e7384c2f0d5ac100040d08072e7fcf3e8e702f79f027f73cfe955d8c00084663866578532b850a888663906638c4b081a4180e66862569c91fe8998f0af750c90f297bcf15ef2112423c4c057a5763016014eac0049e9364aae9fc3e1acc7e0f66ef025f160bfa6ad518002047fcc37f6e15fdb0a9a6087fcc83fe631774041a4812008357649c68939acc7c876b0e3acc61f66e06b36821a840338f951ad9e88a3b4412a2c00520936502e6f45e22fece017d14da7f500646000824cac24cac226542af900072c817f40072c8384813b140acd039c10053dc2005c96cf02457d44736e000142de8862dca6a5b5a22210761f604004de9384cae84c224905c050e8c8c331c033a299e75c7fdae3fa0001663573cec198a998a2580069063998444ad132a0b276e77c16b7a41ae365bcdf355c85ef3835c7c8b46add19a6f04558f00458734422ee020903060040d0a082e4234092103405cf78423100040d08072e23) (bKT 0xb0b0b11129508c8c70d14f59fd3d67d0008e638e638b318abcc70662a66292c201a41c0399b22256c7fc82433100fc94813d11827abe5bcdf9055770bde7827ace4379bb0ab0e01fc5d80b5dd0049873648aee020903060040d0a082f2531958d5da5986f1bf2005ebbfb6cf43ec000a14cae14cae1265644cae44cae3384a02762e159a426704d98fd010440486b59ef45f1803248e6de0002c3bd146b729d4830d8a10770303f60049e93448ae995c5d30cf916e59f6e60d867818000824caca207f79132b2132b18e1204ec502b340e7043020c6a480ac02dc32805b94e3133b78a00c204736e016e5988899db4cc2c342840055e93249ae5fdbfd2cd23c0c7bb1d40338002e24caf8f307e2e60f8aac1244cafa132be6384b84ec5e0acd38e704ecc0ba163d9a1648d82ccc234da7f94019d11cdbf0b3488d369e65061e807fb6df04000200564734512e29b67590000f84ec77e0002e12657c24caf844caf092ca2089964b132c90709704ec5e05669c39c1382bfb92a4330297c540a4d580a6a90d369fe28033911cdbf029b6434da78cacbf57f36682056493450ae243319338af031d5280067000a2995c532b8932b2132aa26550e12809d8b8acd223382617f680470df002f68aa9b4fcc01944736f39c5405369ce7211343c9248662cc668493bcc822199004de7364eaede6b031f79bf917b3a0338004598e2cc7133188480d03315198a2584034838e6688895b0ff95d3910a60db55d42f79f000623d0ec06f35805511605614740049a732422e84c224905c050e204908461034064e234c532c028153d11c02060146b120eaf614d5125317d81859598944f80df98c05b8a16d8001cc6398c598886bb6b3159600348301ccd244ad198d8799e6e59ca23c89745ef3a1288900227a1daf39525815054db004167323e2e6715f02d9bf9ff36ead180000998c266308cc4866313fe42663192c01a41039982112b63136116a2253d63c555c417bce427ac4400210f43a22d9bcc5ab3885815013ce60049a936482f0d5ac100040d08072e446dc17bcfbffcebb9e7f555d8c0010998e1331c23318415d1198e27fcc26638c961069060733422256dc91fe8b31e1bdd422487d4bde78def2124846313055e95d8880b1014eae0049c9384baeb66ff04b497b4fe1ae2c17f4d5aa3000408ff9847fcc21ff21036a10ff9893f8423fe631774041a4812008357649969b396cdfc876b0e36cde1969205b3c815acc031905516db6889bb741e9e400520938512e2511fdff3805fde6fe02ba30e60008998e266388cc6866393fe62663992c21a418399a22256f015c1d61099eaa64ca17bcf52888800623d0ee9d6c322c0ac0c08b0049c734452e84c224905c050f481f4013f8264a18601029120c2f00eac100040d08072f3028df95460209021e004860142d120e2f2c312a11265708663a743c9f0f562068f0883d0ef60f43bc8000020cc65f18d10331884cac20cc6304b000d20803998244ac8cfc80fa0801e86c2ded9788557117bcc0f43a10ded968440c405609364e2f9bf8434025f03227f2d24601869120eaf317da1a581858d984a27c047806037c5576c000e631cc62cc443a9a04ba201012e92c0069060399a4895a37db0f33cdcb39447e5ef3a1288900227a1daf39525815053ab00416734402e331ca6ebbe87a1de02b89fbfc0b72aba600004331a8583445311309fbf9a622812c00d2080e66144ac165d5820c6a265697a1b15bbe7ebde61e87442ddf202788c2d41103131a20051e7344b2e663d57bcf2ab505ef3e01fa08602deabb300044cc75a5cc0a74320844a74425843483073344895b0b9e3671421291ef37f57bcf7bcd8800627a1dd6740c960560a7570045c73646ae331e00fcab7717bcf813e821f80af55d980022663ac2a20331a8cc684b0869060e668912b6132b63f6948cc637ba8def3f57bcf37bc8def266260dce56c901620a7570045c73446aeff9d0b00bf041b37812f8b05fd356a8c001023fe65534c007fc943fe482ee8083490240106aec805fda88d05396017c876b0e36016183660580a81f42c0312a15160ee889a1e415084005209344d2e86923410e4050eb47ccbb49284a42c80860f1c02460102b1a11ae4a23c998c043ef37e02bd0b4c0002663133188cc45aeca3315258069041ccc222568331b799c4b96a09742f79d4a20400223d0ed3ce548b02a054db0045a7323fae8f7fb9d007092388fcd0006014291c0f2eb0b0b1602ddba226578b31dde8779347867e8779000026632bc636466314cac2663012c07a410399822256c88600f41081e86e01de0379be2aae217bce07a1d8ef3551030bd58a0045a936472f245dc83c8f43bd0c6415557407a1de80002663133188cc44412e60330a19812581e9041ccc2044ad07fc008e1797301e82100f43721bcdfc0bde700f43b42b6a5216fdd00fe20621dacb0051a7364d2f895089a5f5c4331d9a1e4f11e877a8aae807a1de4000010663295557c358b0634beb1d62c082580c690401ccc1225606e481f3f203e82007a1b0ef37997bcc0f43a11bdb2d0881846344005209364e2ecc777a1de589509fa1de40000998cb04b980cc4a3310b041244b0069040e6608895a099542e61e0f41081e86e170bc8379be2aae217bce07a1d8ef3551030baf320045a934452f245dc83c8f43bd0c6415557407a1de80002663133188cc44412e60330a1984258069041ccc2044ad07fc008e1797301e82100f43721bcdfc0bde700f43b42b6a5216fdd00fe20621dacb0051a7364d2ec4a84c331d9a1e4f11e877a8aae807a1de400001066328825cc00cc4a06621d2fa1025800690401ccc12256004ca9f3f203e82007a1b0ef37997bcc0f43a11bdb2d088187af30005209344aaecc73331dde87796254257ba587a1de40000998cafe55a998c570bc912c01a4103998222568198d0b98783d04207a1b8b79be4b323997bce07a1d8ef3551030bbbfa0045a93445af0b1060031f0b10d4031e8d860000b0605ae53)) (WD 53 (jI 2548634 0x3fe700ee013b004e40020bfe6a478120ff953fe5177401069301200a455d945fdaa8908cae066840222c17cead4876b0e000911160b64c516b1082030846e18c2249d8) (WS 12 2 0x86a868))))))))))))))))))) (jI 263556 0xd78d06))))))) (WD 65 (WS 13 3 0x4209054814) (WD 64 (WD 66 (jI 2560663 0x799a1978191cd034000421ff3011c2ee81069209004557648e68000da9a55586004582fc86a10f334376b0cb598c22c14b59b4e71f0017d6cf1a3b4025458) (WD 38 (WS 12 2 0x84c830) (WD 38 (bKT 0x1710d113144b7e9b128c00104995808f8e1204ec502b3404526067043eb3108e311aad2f109f244736e4ab482001425b9655ad488908410209ee0049e92839af4d508c8c8c2427c047d71fe8000b31808f4b000d20c73303b806044ad2bc0ce44a16b7a41ae366052f355c85ef3835c7c8814add19a6f04558f0045872a38aee020903060040d0a082f08d0130805c103407bf08d060031f0161d100040d08072f2d29042560120020aa6803060100d100daf9c7cc07fd4247c7ab1068f0b07a1df400004198c047825800d20807330912b0047d62c1f41007a1b17105bc855722f7983d0e887105b4338f9322bc422064056072c422f9bf8434025f03227f2d24601869120eaf7fd7817edc908c4c1c2f79e2aba60001331808f258069041ccc04b318112b404f33183d0420f43710d806f37e97bce4f43b3bcd55ff5e440c5eac50045a72e3f2e29a29c76b0f0bc0cc01e000847fcc0471774106921200839a00abb2009e9a55161809160bf4350a3b587b598c45829d66d2671f201735b3d4a3b444a8b004e052c412e5ead2a0082862d46024600c2b140dae17) (bKT 0x9898989898990d7111303613f1c22abb3010663811f04b080d20c0399a044ad700d48109ec4198e6e48f65ef381087244cf43642ac52851e89604c0a7560040692a37af3c811ff8e46060204f930a06060142d140eaf2ca4680670f43752af3e04ece403f003a80004cc6023c9601a410733002256d1bb75318d12250d95499a2bcaab902f79c0004433456a9192206404da72c3caf4d508c8c8cb86401f9213e023bd75f40001198c04789600d2081ccc112b11db968f581622517ae63029792ab90bde71eba8c0a46f298ae18a6a7869080045c72c3baee020903060040d0a082f08d0130805c103407bf08d060031e3ce685f996ac6cf808e3d0efa00004331808f09600690407330225650f410953f221128bd0d8b20ebc8aae4bde61e8744320eb1e7329103147000051e72c3e2f9bf8434025f03227f2d24601869120eae5905fe13824f0340817ef02ca0501c6018691a132e42c97817eb2c1a31307c2f79f824266000c4cc7808f25861a41c1ccd80895b808e2162a041089ba1783d0df2de6fe50d8997bcf93d0ef3bcdd50b25e440f16a001004de72e452f43abc0c77a1de44701b0000998c04792c034820e6600895a0239eac53f3511e86e0427c8379beb1a262f79c0f43b3bcd450eae55ab8ab85ea22064049a72c3eae534538ed61e17819803c00108ff9808e2ee820d2424010abb200ae9a55161809160bf4350a3b587b598c45829d66d2671f339a0235b3d4a3b444a8b004e052c3fae7d0d11508124a25bddb128c00104995808f8e1204ec502b34035a910ce087d66211c623a6d3e213e488e6dc95690400284b72c945262108410209ee0049e92839ae4af90e8506046450e0102b120c2f081098031fde7650520c10800c2b0e0a2edff047a1df924266000c4cc7808f25861a41c1ccd82727f8112b700fcc8584082123d0df2de6fe50d8a17bcf83d0ef3bcddae199c40f1489b5004de72a3d2ea68a70ed61e1ab54c001047fcc0478bba041a48240101ad9e8abb2586a13a69522c3011160bf4ed61d6b31845828eb36899c7ca7340428ed109516004e072c3f2f07d098031f09900c031f11690d713144b7e9b128c00104995808f8e1204ec502b340104f70ce087d66211c62355a5e213e488e6dc95690400284b72c94526135a911210822049e92839af294d508c8c8cd71b00fc909f011c007500004663011e25803482073306908112b0b56ec2250bd725029792ab90bde700008c0a47e868eb8c6f700d8122045c72c3aaee020903060040d0a082f08d0130805c103407bf08d060031e79cd0bf32d58d9f011c7a1df400008663011e12c00d2080e66011791844acca7e4422517a1b1641d79155c97bcc3d0e88641d63ce630f410922064051e72c3eaf042560120020aa6803060100d100dae2e1910c2b7c06fd4247ce8f0b07a1df400004198c047825800d2080733007a5ce08958023eb1613d0d8b882de42ab917bcc1e87443882da2e185e820222064056072c42ae9051e2c0040708072e5860232fbbc2f79f824266000c4cc7808f25861a41c1ccd88895b808e20851bcdfca1b132f79f44e3a6379b8938f1932161570cc44c3b430af6929941204de72c40ae4a930c0048600c2d0a092f0c7c9a8c4c1c2f79e2aba60001331808f258069041ccc0956c8112b403f2ffac998c4f43710d806f37e97bce4f43b3bcd6b86122f1a22064045a72c3aaf710d43818f23fdc4736f10064c0010932b011e3848276282b340fb0219c10027932b082f42ca2829b4fd4736ea563853691959a26e48490d4366bc5c953092049e72e41af2063b9504bc92b2a28480428483102010071c12af099000031f7125318144b7c0f7aaef300071331f011e4b0e1a41e0e66e244adf886c43f1a84cc7c54474779bfe944b78365cf0a25a3bcde66ff829d40c9a853c937c0829d5f004e072c40ae403c7e74da7fd5006786000b824cafa2384b813b1780acd3839c138c6b3d0564e88e201e3c44736fc280788480908118388031cf0443e208502f582250c040ddce8005a4b2a45ae84c224905c050f0cce3e604bea123e8f43bc8aae9800008331808f04b001a4100e660dc9002256008fac583e8200f4363bcdecbde60f43a23882da338f9322bc422063eac40052072c412f4d70ca0a8539e7d3d4bdd705ef3c155d180001198c047c4b0034820399812b30225643e0446f37d4bde710004255c29fa1a15c30601306c09013cf20045c92e3eae8a4d008e3ec803fe5aae4736f13b1d803c00088995808e1c2413b14159a16704009e42b525b1d29b4fcfb0291cdbd3ce614da4cf3c94199aa293001e9eb45d35a204a052e44af3c8df8fc0f437cf013b3998040331c08f804b0801a41800e66882256b8f5628899519136b480de6f9092ed93802f75c04206f3688df8e293bc24b85ea00440e404c892e42af0cb0b704be1923020812600c29140d2f2063b9504bc92b2a28480428483102010071c12af099018031e5b)))) (jI 2691990 0x6ad50d663fa0002087fcc04785dd01069204802155d919acc7ea9a54ac30008b05fddac316b31822c145acda086a10ce3e11e66856b67868ed004a8b0))))
  h (by decide +kernel)
theorem xe8dn74
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (puren:0≤pure)
 (outn:0≤out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1≤pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)≤ch)
 (contact2:M-(M-w)%2≤ch) :
 0≤31262*k+16234*r-15905*e-23567*w-6077*g+67175*i-4356*b-62481*v+2735*a-2735*(a%2)+6077*(4*D)+7118*(g-g%16)+2*z+11640*(if 0<g then e else 0)+8791*cr+3687*mark+6722*pure+1201*out+1636*ch := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f7 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i+k := by clear * - ki;omega
  have f11 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f14 : 0 ≤ (-8)*(z/8)+z := by clear * - zd;omega
  have f15 : 0 ≤ (8)*(z/8)+(-z) := by clear * - zd;omega
  have f16 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f17 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f18 : 0 ≤ 1+D := by clear * - lo;omega
  have f19 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f20 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f21 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f22 : 0 ≤ (-2)*(a/2)+a := _p84x1_dp2 _
  have f23 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f24 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f25 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f26 : 0 ≤ 15+(16)*(g/16)+(-g) := _p84x1_dm16 _
  have f27 : 0 ≤ g := by clear * - g0;omega
  have f28 : 0 ≤ (-g) := by clear * - g0;omega
  have f29 : 0 ≤ i+r+(-w) := by clear * - wi;omega
  have f30 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f31 : 0 ≤ 3+(4)*((e-u)/4)+(-e)+u := _p84x1_dm4s _ _
  have f32 : 0 ≤ M+i := by clear * - mr;omega
  have f33 : 0 ≤ cr := by clear * - crn;omega
  have f34 : 0 ≤ mark := by clear * - markn;omega
  have f35 : 0 ≤ pure := by clear * - puren;omega
  have f36 : 0 ≤ out := by clear * - outn;omega
  have f37 : 0 ≤ M+a+(-2)*fer+(-sy) := by clear * - fct;omega
  have f38 : 0 ≤ (-M)+(-a)+(2)*fer+sy := by clear * - fct;omega
  have f39 : 0 ≤ (-2)*(fer/2)+(-e)+fer := by clear * - ferPar;omega
  have f40 : 0 ≤ (2)*(fer/2)+e+(-fer) := by clear * - ferPar;omega
  have f41 : 0 ≤ (-fer)+r := by clear * - ferHi;omega
  have f42 : 0 ≤ sy := by clear * - syLo;omega
  have f43 : 0 ≤ 1+(-sy) := by clear * - syHi;omega
  have f44 : 0 ≤ (-2)*((r-fer)/2)+(-fer)+r := by clear * - ;omega
  have f45 : 0 ≤ 1+(2)*((r-fer)/2)+fer+(-r) := by clear * - ;omega
  have f46 : 0 ≤ ((r-fer)/2)+(-2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f47 : 0 ≤ 1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f48 : 0 ≤ 1+(-M)+(2)*((M-w)/2)+w := by clear * - ;omega
  have f49 : 0 ≤ (-2)*((M-w)/2)+ch+(-w) := by clear * - contact2;omega
  have f50 : 0 ≤ (-1)+(-5470)*(a/2)+(-24308)*D+(-113888)*(g/16)+(4356)*b+(-1636)*ch+(-8791)*cr+(15905)*e+(6077)*g+(-67175)*i+(-31262)*k+(-3687)*mark+(-1201)*out+(-6722)*pure+(-16234)*r+(62481)*v+(23567)*w+(-2)*z := by clear * - bad g0;omega
  have f51 : (0 ≤ (-z) ∨ 0 ≤ (-1)+z) := _p84x1_c1 _
  have f52 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f53 : (0 ≤ (-((e-u)/4)) ∨ 0 ≤ (-1)+((e-u)/4)) := _p84x1_c1 _
  have f54 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f55 : (0 ≤ (-3)+(-u) ∨ 0 ≤ 2+u) := _p84x1_ck (-3) 2 _ rfl
  have f56 : (0 ≤ (-2)+(-(u/2)) ∨ 0 ≤ 1+(u/2)) := _p84x1_ck (-2) 1 _ rfl
  have f57 : (0 ≤ (-1)+(-(g/16)) ∨ 0 ≤ (g/16)) := _p84x1_c0 _
  have f58 : (0 ≤ (-(u/4)) ∨ 0 ≤ (-1)+(u/4)) := _p84x1_c1 _
  have f59 : (0 ≤ (-1)+(a/2)+(-fer)+(-i) ∨ 0 ≤ (-(a/2))+fer+i) := by clear * - ;omega
  have f60 : (0 ≤ (-1)+(-((e-u)/4)) ∨ 0 ≤ ((e-u)/4)) := _p84x1_c0 _
  have f61 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f62 : (0 ≤ 1+(-k) ∨ 0 ≤ (-2)+k) := _p84x1_ck 1 (-2) _ rfl
  have f63 : (0 ≤ (-4)+(-w) ∨ 0 ≤ 3+w) := _p84x1_ck (-4) 3 _ rfl
  have f64 : (0 ≤ (-(((r-fer)/2)/2)) ∨ 0 ≤ (-1)+(((r-fer)/2)/2)) := _p84x1_c1 _
  have f65 : (0 ≤ (-1)+(-M)+(-2)*i+(-k)+v ∨ 0 ≤ M+(2)*i+k+(-v)) := by clear * - ;omega
  have f66 : (0 ≤ (-(fer/2)) ∨ 0 ≤ (-1)+(fer/2)) := _p84x1_c1 _
  have f67 : (0 ≤ (-1)+(-((M-w)/2))+(-3)*i+(-2)*k+(2)*v ∨ 0 ≤ ((M-w)/2)+(3)*i+(2)*k+(-2)*v) := by clear * - ;omega
  have f68 : (0 ≤ (-1)+(-2)*i+(-k)+v ∨ 0 ≤ (2)*i+k+(-v)) := by clear * - ;omega
  have f69 : (0 ≤ (-1)+(-u) ∨ 0 ≤ u) := _p84x1_c0 _
  have f70 : (0 ≤ (-2)+(-((M-w)/2)) ∨ 0 ≤ 1+((M-w)/2)) := _p84x1_ck (-2) 1 _ rfl
  have f71 : (0 ≤ (-1)+(-(u/2)) ∨ 0 ≤ (u/2)) := _p84x1_c0 _
  have f72 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f73 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f74 : (0 ≤ (-1)+(-(fer/2)) ∨ 0 ≤ (fer/2)) := _p84x1_c0 _
  have f75 : (0 ≤ (-1)+(-k) ∨ 0 ≤ k) := _p84x1_c0 _
  have f76 : (0 ≤ (-D) ∨ 0 ≤ (-1)+D) := _p84x1_c1 _
  have f77 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := _p84x1_c1 _
  have f78 : (0 ≤ (-1)+(-ch) ∨ 0 ≤ ch) := _p84x1_c0 _
  have f79 : (0 ≤ (-i)+(-k)+(3)*u ∨ 0 ≤ (-1)+i+k+(-3)*u) := by clear * - ;omega
  have f80 : (0 ≤ (-u) ∨ 0 ≤ (-1)+u) := _p84x1_c1 _
  have f81 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f82 : (0 ≤ 3+(-r) ∨ 0 ≤ (-4)+r) := _p84x1_ck 3 (-4) _ rfl
  have f83 : (0 ≤ (-3)+(-((M-w)/2)) ∨ 0 ≤ 2+((M-w)/2)) := _p84x1_ck (-3) 2 _ rfl
  have f84 : (0 ≤ 2+(-((r-e)/2))+(-e) ∨ 0 ≤ (-3)+((r-e)/2)+e) := by clear * - ;omega
  have f85 : (0 ≤ 1+(-(z/8)) ∨ 0 ≤ (-2)+(z/8)) := _p84x1_ck 1 (-2) _ rfl
  have f86 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := _p84x1_c1 _
  have f87 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f88 : (0 ≤ (-2)+(-w) ∨ 0 ≤ 1+w) := _p84x1_ck (-2) 1 _ rfl
  have f89 : (0 ≤ (-(z/8)) ∨ 0 ≤ (-1)+(z/8)) := _p84x1_c1 _
  have f90 : (0 ≤ 2+(-u) ∨ 0 ≤ (-3)+u) := _p84x1_ck 2 (-3) _ rfl
  have f91 : (0 ≤ (-i)+(-k)+v ∨ 0 ≤ (-1)+i+k+(-v)) := by clear * - ;omega
  have f92 : (0 ≤ (u/2)+(-(z/8)) ∨ 0 ≤ (-1)+(-(u/2))+(z/8)) := by clear * - ;omega
  have f93 : (0 ≤ 4+(-u) ∨ 0 ≤ (-5)+u) := _p84x1_ck 4 (-5) _ rfl
  have f94 : (0 ≤ 2+(-(u/2)) ∨ 0 ≤ (-3)+(u/2)) := _p84x1_ck 2 (-3) _ rfl
  have f95 : (0 ≤ (-(a/2)) ∨ 0 ≤ (-1)+(a/2)) := _p84x1_c1 _
  have f96 : (0 ≤ (-2)+(-((e-u)/4)) ∨ 0 ≤ 1+((e-u)/4)) := _p84x1_ck (-2) 1 _ rfl
  have f97 : (0 ≤ (-1)+(-((M-w)/2)) ∨ 0 ≤ ((M-w)/2)) := _p84x1_c0 _
  have f98 : (0 ≤ 2+(-(z/8)) ∨ 0 ≤ (-3)+(z/8)) := _p84x1_ck 2 (-3) _ rfl
  have f99 : (0 ≤ 2+(-k) ∨ 0 ≤ (-3)+k) := _p84x1_ck 2 (-3) _ rfl
  exact certe8dnA (pZB 15 (pZB 7 (pZB 3 (pZB 1 (pZL (a/2)) (pZB 2 (pZL ((r-fer)/2)) (pZL (((r-fer)/2)/2)))) (pZB 5 (pZB 4 (pZL D) (pZL (fer/2))) (pZB 6 (pZL M) (pZL ((M-w)/2))))) (pZB 11 (pZB 9 (pZB 8 (pZL (g/16)) (pZL ((r-e)/2))) (pZB 10 (pZL ((e-u)/4)) (pZL (u/4)))) (pZB 13 (pZB 12 (pZL (u/2)) (pZL (z/8))) (pZB 14 (pZL a) (pZL b))))) (pZB 23 (pZB 19 (pZB 17 (pZB 16 (pZL ch) (pZL cr)) (pZB 18 (pZL e) (pZL fer))) (pZB 21 (pZB 20 (pZL g) (pZL i)) (pZB 22 (pZL k) (pZL mark)))) (pZB 27 (pZB 25 (pZB 24 (pZL out) (pZL pure)) (pZB 26 (pZL r) (pZL sy))) (pZB 29 (pZB 28 (pZL u) (pZL v)) (pZB 30 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨f37,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f50,⟨f51,f52⟩⟩,⟨f53,⟨f54,f55⟩⟩⟩,⟨⟨f56,⟨f57,f58⟩⟩,⟨f59,⟨f60,f61⟩⟩⟩⟩,⟨⟨⟨f62,⟨f63,f64⟩⟩,⟨f65,⟨f66,f67⟩⟩⟩,⟨⟨f68,⟨f69,f70⟩⟩,⟨⟨f71,f72⟩,⟨f73,f74⟩⟩⟩⟩⟩,⟨⟨⟨⟨f75,⟨f76,f77⟩⟩,⟨f78,⟨f79,f80⟩⟩⟩,⟨⟨f81,⟨f82,f83⟩⟩,⟨f84,⟨f85,f86⟩⟩⟩⟩,⟨⟨⟨f87,⟨f88,f89⟩⟩,⟨f90,⟨f91,f92⟩⟩⟩,⟨⟨f93,⟨f94,f95⟩⟩,⟨⟨f96,f97⟩,⟨f98,f99⟩⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ a := by clear * - an;omega
  have f10 : 0 ≤ z := by clear * - zn;omega
  have f11 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f12 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f14 : 0 ≤ 1+D := by clear * - lo;omega
  have f15 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f16 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f17 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f18 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f19 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f20 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f21 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f22 : 0 ≤ (-z) := by clear * - zz;omega
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f24 : 0 ≤ (-g)+r := by clear * - far;omega
  have f25 : 0 ≤ i+(2)*r+(-w) := by clear * - far;omega
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f27 : 0 ≤ M+i := by clear * - mr;omega
  have f28 : 0 ≤ cr := by clear * - crn;omega
  have f29 : 0 ≤ mark := by clear * - markn;omega
  have f30 : 0 ≤ pure := by clear * - puren;omega
  have f31 : 0 ≤ out := by clear * - outn;omega
  have f32 : 0 ≤ M+a+(-2)*fer+(-sy) := by clear * - fct;omega
  have f33 : 0 ≤ (-M)+(-a)+(2)*fer+sy := by clear * - fct;omega
  have f34 : 0 ≤ fer+i := by clear * - ferLo;omega
  have f35 : 0 ≤ (-2)*(fer/2)+(-e)+fer := by clear * - ferPar;omega
  have f36 : 0 ≤ (2)*(fer/2)+e+(-fer) := by clear * - ferPar;omega
  have f37 : 0 ≤ sy := by clear * - syLo;omega
  have f38 : 0 ≤ 1+(-sy) := by clear * - syHi;omega
  have f39 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f40 : 0 ≤ (-2)*((r-fer)/2)+(-fer)+r := by clear * - ;omega
  have f41 : 0 ≤ 1+(2)*((r-fer)/2)+fer+(-r) := by clear * - ;omega
  have f42 : 0 ≤ 1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f43 : 0 ≤ 1+(-M)+(2)*((M-w)/2)+w := by clear * - ;omega
  have f44 : (0 ≤ (-2)*(((r-fer)/2)/2)+(-M)+a+ch+(-fer)+g+(-w) ∨ 0 ≤ a+ch+e+(-2)*r) := by clear * - contact1;omega
  have f45 : 0 ≤ (-2)*((M-w)/2)+ch+(-w) := by clear * - contact2;omega
  have f46 : 0 ≤ (-1)+(-5470)*(a/2)+(-24308)*D+(-113888)*(g/16)+(4356)*b+(-1636)*ch+(-8791)*cr+(4265)*e+(6077)*g+(-67175)*i+(-31262)*k+(-3687)*mark+(-1201)*out+(-6722)*pure+(-16234)*r+(62481)*v+(23567)*w+(-2)*z := by clear * - bad ge;omega
  have f47 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f48 : (0 ≤ 3+(-(fer/2)) ∨ 0 ≤ (-4)+(fer/2)) := _p84x1_ck 3 (-4) _ rfl
  have f49 : (0 ≤ 3+(-((r-e)/2)) ∨ 0 ≤ (-4)+((r-e)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f50 : (0 ≤ 2+(-u) ∨ 0 ≤ (-3)+u) := _p84x1_ck 2 (-3) _ rfl
  have f51 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f52 : (0 ≤ 9+(-w) ∨ 0 ≤ (-10)+w) := _p84x1_ck 9 (-10) _ rfl
  have f53 : (0 ≤ 1+(-u) ∨ 0 ≤ (-2)+u) := _p84x1_ck 1 (-2) _ rfl
  have f54 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f55 : (0 ≤ (-1)+(-(fer/2)) ∨ 0 ≤ (fer/2)) := _p84x1_c0 _
  have f56 : (0 ≤ 4+(-((r-fer)/2)) ∨ 0 ≤ (-5)+((r-fer)/2)) := _p84x1_ck 4 (-5) _ rfl
  have f57 : (0 ≤ 4+(-((r-e)/2)) ∨ 0 ≤ (-5)+((r-e)/2)) := _p84x1_ck 4 (-5) _ rfl
  have f58 : (0 ≤ (-v) ∨ 0 ≤ (-1)+v) := _p84x1_c1 _
  have f59 : (0 ≤ 9+(-k) ∨ 0 ≤ (-10)+k) := _p84x1_ck 9 (-10) _ rfl
  have f60 : (0 ≤ 2+(u/4)+(-u) ∨ 0 ≤ (-3)+(-(u/4))+u) := by clear * - ;omega
  have f61 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f62 : (0 ≤ 1+(-(((r-fer)/2)/2))+(fer/2)+e+(-fer) ∨ 0 ≤ (-2)+(((r-fer)/2)/2)+(-(fer/2))+(-e)+fer) := by clear * - ;omega
  have f63 : (0 ≤ 12+(-w) ∨ 0 ≤ (-13)+w) := _p84x1_ck 12 (-13) _ rfl
  have f64 : (0 ≤ (-(u/4)) ∨ 0 ≤ (-1)+(u/4)) := _p84x1_c1 _
  have f65 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f66 : (0 ≤ 7+(-w) ∨ 0 ≤ (-8)+w) := _p84x1_ck 7 (-8) _ rfl
  have f67 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f68 : (0 ≤ 3+(-((r-fer)/2)) ∨ 0 ≤ (-4)+((r-fer)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f69 : (0 ≤ 2+(-a) ∨ 0 ≤ (-3)+a) := _p84x1_ck 2 (-3) _ rfl
  have f70 : (0 ≤ (-(fer/2)) ∨ 0 ≤ (-1)+(fer/2)) := _p84x1_c1 _
  exact certe8dnB (pZB 15 (pZB 7 (pZB 3 (pZB 1 (pZL (a/2)) (pZB 2 (pZL ((r-fer)/2)) (pZL (((r-fer)/2)/2)))) (pZB 5 (pZB 4 (pZL D) (pZL (fer/2))) (pZB 6 (pZL (g/8)) (pZL M)))) (pZB 11 (pZB 9 (pZB 8 (pZL ((M-w)/2)) (pZL (g/16))) (pZB 10 (pZL ((r-e)/2)) (pZL (u/4)))) (pZB 13 (pZB 12 (pZL (u/2)) (pZL a)) (pZB 14 (pZL b) (pZL ch))))) (pZB 22 (pZB 18 (pZB 16 (pZL cr) (pZB 17 (pZL e) (pZL fer))) (pZB 20 (pZB 19 (pZL g) (pZL i)) (pZB 21 (pZL k) (pZL mark)))) (pZB 26 (pZB 24 (pZB 23 (pZL out) (pZL pure)) (pZB 25 (pZL r) (pZL sy))) (pZB 28 (pZB 27 (pZL u) (pZL v)) (pZB 29 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨f41,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,f45⟩,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩,⟨⟨⟨⟨f53,f54⟩,⟨f55,f56⟩⟩,⟨⟨f57,f58⟩,⟨f59,⟨f60,f61⟩⟩⟩⟩,⟨⟨⟨f62,f63⟩,⟨f64,f65⟩⟩,⟨⟨f66,f67⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f4 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f5 : 0 ≤ r := by clear * - rn;omega
  have f6 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f7 : 0 ≤ a := by clear * - an;omega
  have f8 : 0 ≤ z := by clear * - zn;omega
  have f9 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f10 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f11 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f12 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f13 : 0 ≤ 1+(2)*(n/2)+(-n) := _p84x1_dm2 _
  have f14 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f16 : 0 ≤ (-u) := by clear * - near;omega
  have f17 : (0 ≤ (-a)+(-2)*g+(4)*n+r+w ∨ 0 ≤ (-2)*g+i+(8)*n+r) := by clear * - near;omega
  have f18 : 0 ≤ D+(-2)*(n/2) := by clear * - near;omega
  have f19 : 0 ≤ M+i := by clear * - mr;omega
  have f20 : 0 ≤ cr := by clear * - crn;omega
  have f21 : 0 ≤ mark := by clear * - markn;omega
  have f22 : 0 ≤ pure := by clear * - puren;omega
  have f23 : 0 ≤ out := by clear * - outn;omega
  have f24 : 0 ≤ fer+i := by clear * - ferLo;omega
  have f25 : 0 ≤ (-2)*(fer/2)+(-e)+fer := by clear * - ferPar;omega
  have f26 : 0 ≤ (2)*(fer/2)+e+(-fer) := by clear * - ferPar;omega
  have f27 : 0 ≤ (-fer)+r := by clear * - ferHi;omega
  have f28 : 0 ≤ 1+(-M)+(2)*((M-w)/2)+w := by clear * - ;omega
  have f29 : 0 ≤ (-2)*((M-w)/2)+ch+(-w) := by clear * - contact2;omega
  have f30 : 0 ≤ (-1)+(-5470)*(a/2)+(-24308)*D+(-113888)*(g/16)+(4356)*b+(-1636)*ch+(-8791)*cr+(4265)*e+(6077)*g+(-67175)*i+(-31262)*k+(-3687)*mark+(-1201)*out+(-6722)*pure+(-16234)*r+(62481)*v+(23567)*w+(-2)*z := by clear * - bad ge;omega
  have f31 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f32 : (0 ≤ (-1)+(-(fer/2)) ∨ 0 ≤ (fer/2)) := _p84x1_c0 _
  have f33 : (0 ≤ (-(n/2)) ∨ 0 ≤ (-1)+(n/2)) := _p84x1_c1 _
  have f34 : (0 ≤ 1+(-n) ∨ 0 ≤ (-2)+n) := _p84x1_ck 1 (-2) _ rfl
  have f35 : (0 ≤ (-1)+(-((M-w)/2)) ∨ 0 ≤ ((M-w)/2)) := _p84x1_c0 _
  exact certe8dnT (pZB 13 (pZB 6 (pZB 3 (pZB 1 (pZL (a/2)) (pZB 2 (pZL D) (pZL (fer/2)))) (pZB 4 (pZL (g/8)) (pZB 5 (pZL M) (pZL ((M-w)/2))))) (pZB 9 (pZB 7 (pZL (n/2)) (pZB 8 (pZL (g/16)) (pZL a))) (pZB 11 (pZB 10 (pZL b) (pZL ch)) (pZB 12 (pZL cr) (pZL e))))) (pZB 19 (pZB 16 (pZB 14 (pZL fer) (pZB 15 (pZL g) (pZL i))) (pZB 17 (pZL k) (pZB 18 (pZL mark) (pZL n)))) (pZB 22 (pZB 20 (pZL out) (pZB 21 (pZL pure) (pZL r))) (pZB 24 (pZB 23 (pZL u) (pZL v)) (pZB 25 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f7 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f8 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f9 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 ≤ a := by clear * - an;omega
  have f11 : 0 ≤ z := by clear * - zn;omega
  have f12 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f13 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f14 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f16 : 0 ≤ 1+D := by clear * - lo;omega
  have f17 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f18 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f19 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f20 : 0 ≤ (-2)*(a/2)+a := _p84x1_dp2 _
  have f21 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f22 : 0 ≤ (-16)*(g/16)+g := _p84x1_dp16 _
  have f23 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f24 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f25 : 0 ≤ (-z) := by clear * - zz;omega
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f27 : 0 ≤ (-a)+(-2)*g+r+w := by clear * - high;omega
  have f28 : 0 ≤ a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f29 : 0 ≤ i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f30 : 0 ≤ 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f31 : (0 ≤ (-v) ∨ 0 ≤ (-1)+a) := by clear * - high ii iv vn;omega
  have f32 : (0 ≤ (-v) ∨ 0 ≤ 1+(-a)) := by clear * - high ii iv vn;omega
  have f33 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f34 : 0 ≤ 3+(4)*((e-u)/4)+(-e)+u := _p84x1_dm4s _ _
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f36 : 0 ≤ M+i := by clear * - mr;omega
  have f37 : 0 ≤ cr := by clear * - crn;omega
  have f38 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f39 : 0 ≤ mark := by clear * - markn;omega
  have f40 : 0 ≤ pure := by clear * - puren;omega
  have f41 : 0 ≤ out := by clear * - outn;omega
  have f42 : (0 ≤ (-b) ∨ (0 ≤ (-2)+b ∨ (0 ≤ 5+(-k) ∨ (0 ≤ (-7)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ 12+(-w) ∨ (0 ≤ (-14)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 3+(-a) ∨ (0 ≤ (-5)+a ∨ 0 ≤ (-1)+mark)))))))))))) := by clear * - ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43 : (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ 11+(-w) ∨ (0 ≤ (-13)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 2+(-a) ∨ (0 ≤ (-4)+a ∨ 0 ≤ (-1)+pure)))))))))))))))) := by clear * - pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f44 : (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 5+(-r) ∨ (0 ≤ (-7)+r ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-1)+e ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-a) ∨ (0 ≤ (-2)+a ∨ 0 ≤ (-1)+out)))))))))) := by clear * - ou1;first | omega | (by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f45 : 0 ≤ M+a+(-2)*fer+(-sy) := by clear * - fct;omega
  have f46 : 0 ≤ (-M)+(-a)+(2)*fer+sy := by clear * - fct;omega
  have f47 : 0 ≤ (-2)*(fer/2)+(-e)+fer := by clear * - ferPar;omega
  have f48 : 0 ≤ (2)*(fer/2)+e+(-fer) := by clear * - ferPar;omega
  have f49 : 0 ≤ (-fer)+r := by clear * - ferHi;omega
  have f50 : 0 ≤ sy := by clear * - syLo;omega
  have f51 : 0 ≤ 1+(-sy) := by clear * - syHi;omega
  have f52 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-e) ∨ (0 ≤ 1+(-2)*g+(-i)+r ∨ 0 ≤ (-1)+sy))))) := by clear * - sy1;first | omega | (by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have f54 : 0 ≤ (-2)*((r-fer)/2)+(-fer)+r := by clear * - ;omega
  have f55 : 0 ≤ 1+(2)*((r-fer)/2)+fer+(-r) := by clear * - ;omega
  have f56 : 0 ≤ ((r-fer)/2)+(-2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f57 : 0 ≤ 1+(-((r-fer)/2))+(2)*(((r-fer)/2)/2) := by clear * - ;omega
  have f58 : 0 ≤ 1+(-M)+(2)*((M-w)/2)+w := by clear * - ;omega
  have f59 : (0 ≤ (-2)*(((r-fer)/2)/2)+(-M)+a+ch+(-fer)+g+(-w) ∨ 0 ≤ a+ch+e+(-2)*r) := by clear * - contact1;omega
  have f60 : 0 ≤ (-2)*((M-w)/2)+ch+(-w) := by clear * - contact2;omega
  have f61 : 0 ≤ (-1)+(-5470)*(a/2)+(-24308)*D+(-113888)*(g/16)+(4356)*b+(-1636)*ch+(-8791)*cr+(4265)*e+(6077)*g+(-67175)*i+(-31262)*k+(-3687)*mark+(-1201)*out+(-6722)*pure+(-16234)*r+(62481)*v+(23567)*w+(-2)*z := by clear * - bad ge;omega
  have f62 : (0 ≤ (-1)+(-((r-fer)/2)) ∨ 0 ≤ ((r-fer)/2)) := _p84x1_c0 _
  have f63 : (0 ≤ (-1)+(-(((r-fer)/2)/2)) ∨ 0 ≤ (((r-fer)/2)/2)) := _p84x1_c0 _
  have f64 : (0 ≤ (-1)+(-((e-u)/4)) ∨ 0 ≤ ((e-u)/4)) := _p84x1_c0 _
  have f65 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f66 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f67 : (0 ≤ 2+(-u) ∨ 0 ≤ (-3)+u) := _p84x1_ck 2 (-3) _ rfl
  have f68 : (0 ≤ 11+(-w) ∨ 0 ≤ (-12)+w) := _p84x1_ck 11 (-12) _ rfl
  have f69 : (0 ≤ 17+(-ch) ∨ 0 ≤ (-18)+ch) := _p84x1_ck 17 (-18) _ rfl
  have f70 : (0 ≤ 5+(-fer) ∨ 0 ≤ (-6)+fer) := _p84x1_ck 5 (-6) _ rfl
  have f71 : (0 ≤ 1+(-((e-u)/4))+(-u) ∨ 0 ≤ (-2)+((e-u)/4)+u) := by clear * - ;omega
  have f72 : (0 ≤ 3+(-(fer/2)) ∨ 0 ≤ (-4)+(fer/2)) := _p84x1_ck 3 (-4) _ rfl
  have f73 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f74 : (0 ≤ 2+(-a) ∨ 0 ≤ (-3)+a) := _p84x1_ck 2 (-3) _ rfl
  have f75 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f76 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f77 : (0 ≤ 7+(-w) ∨ 0 ≤ (-8)+w) := _p84x1_ck 7 (-8) _ rfl
  have f78 : (0 ≤ (-D) ∨ 0 ≤ (-1)+D) := _p84x1_c1 _
  have f79 : (0 ≤ 5+(-k) ∨ 0 ≤ (-6)+k) := _p84x1_ck 5 (-6) _ rfl
  have f80 : (0 ≤ 3+(-((r-fer)/2)) ∨ 0 ≤ (-4)+((r-fer)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f81 : (0 ≤ 1+(-(((r-fer)/2)/2)) ∨ 0 ≤ (-2)+(((r-fer)/2)/2)) := _p84x1_ck 1 (-2) _ rfl
  have f82 : (0 ≤ 2+(-ch) ∨ 0 ≤ (-3)+ch) := _p84x1_ck 2 (-3) _ rfl
  have f83 : (0 ≤ 6+(-r) ∨ 0 ≤ (-7)+r) := _p84x1_ck 6 (-7) _ rfl
  have f84 : (0 ≤ 3+(-((r-e)/2)) ∨ 0 ≤ (-4)+((r-e)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f85 : (0 ≤ (-2)+(-((e-u)/4)) ∨ 0 ≤ 1+((e-u)/4)) := _p84x1_ck (-2) 1 _ rfl
  have f86 : (0 ≤ (-(((r-fer)/2)/2)) ∨ 0 ≤ (-1)+(((r-fer)/2)/2)) := _p84x1_c1 _
  have f87 : (0 ≤ 1+(-fer) ∨ 0 ≤ (-2)+fer) := _p84x1_ck 1 (-2) _ rfl
  have f88 : (0 ≤ (-(fer/2)) ∨ 0 ≤ (-1)+(fer/2)) := _p84x1_c1 _
  have f89 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := _p84x1_c1 _
  have f90 : (0 ≤ 5+(-r) ∨ 0 ≤ (-6)+r) := _p84x1_ck 5 (-6) _ rfl
  have f91 : (0 ≤ (-b) ∨ 0 ≤ (-1)+b) := _p84x1_c1 _
  have f92 : (0 ≤ 2+(-((r-e)/2)) ∨ 0 ≤ (-3)+((r-e)/2)) := _p84x1_ck 2 (-3) _ rfl
  have f93 : (0 ≤ (-1)+(-(fer/2)) ∨ 0 ≤ (fer/2)) := _p84x1_c0 _
  have f94 : (0 ≤ 1+(-(a/2)) ∨ 0 ≤ (-2)+(a/2)) := _p84x1_ck 1 (-2) _ rfl
  have f95 : (0 ≤ 2+(-(g/8)) ∨ 0 ≤ (-3)+(g/8)) := _p84x1_ck 2 (-3) _ rfl
  have f96 : (0 ≤ 3+(-(u/2)) ∨ 0 ≤ (-4)+(u/2)) := _p84x1_ck 3 (-4) _ rfl
  have f97 : (0 ≤ 16+(-r) ∨ 0 ≤ (-17)+r) := _p84x1_ck 16 (-17) _ rfl
  have f98 : (0 ≤ 8+(-((r-fer)/2)) ∨ 0 ≤ (-9)+((r-fer)/2)) := _p84x1_ck 8 (-9) _ rfl
  have f99 : (0 ≤ 8+(-u) ∨ 0 ≤ (-9)+u) := _p84x1_ck 8 (-9) _ rfl
  have f100 : (0 ≤ 15+(-ch) ∨ 0 ≤ (-16)+ch) := _p84x1_ck 15 (-16) _ rfl
  have f101 : (0 ≤ 8+(-((r-e)/2)) ∨ 0 ≤ (-9)+((r-e)/2)) := _p84x1_ck 8 (-9) _ rfl
  have f102 : (0 ≤ 1+(-(g/16)) ∨ 0 ≤ (-2)+(g/16)) := _p84x1_ck 1 (-2) _ rfl
  have f103 : (0 ≤ 7+(-((r-e)/2)) ∨ 0 ≤ (-8)+((r-e)/2)) := _p84x1_ck 7 (-8) _ rfl
  have f104 : (0 ≤ 7+(-((r-fer)/2)) ∨ 0 ≤ (-8)+((r-fer)/2)) := _p84x1_ck 7 (-8) _ rfl
  have f105 : (0 ≤ 3+(-(((r-fer)/2)/2)) ∨ 0 ≤ (-4)+(((r-fer)/2)/2)) := _p84x1_ck 3 (-4) _ rfl
  exact certe8dnL (pZB 15 (pZB 7 (pZB 3 (pZB 1 (pZL (a/2)) (pZB 2 (pZL ((r-fer)/2)) (pZL (((r-fer)/2)/2)))) (pZB 5 (pZB 4 (pZL D) (pZL (fer/2))) (pZB 6 (pZL (g/8)) (pZL M)))) (pZB 11 (pZB 9 (pZB 8 (pZL ((M-w)/2)) (pZL (g/16))) (pZB 10 (pZL ((r-e)/2)) (pZL ((e-u)/4)))) (pZB 13 (pZB 12 (pZL (u/2)) (pZL a)) (pZB 14 (pZL b) (pZL ch))))) (pZB 22 (pZB 18 (pZB 16 (pZL cr) (pZB 17 (pZL e) (pZL fer))) (pZB 20 (pZB 19 (pZL g) (pZL i)) (pZB 21 (pZL k) (pZL mark)))) (pZB 26 (pZB 24 (pZB 23 (pZL out) (pZL pure)) (pZB 25 (pZL r) (pZL sy))) (pZB 28 (pZB 27 (pZL u) (pZL v)) (pZB 29 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f53,⟨f54,f55⟩⟩,⟨f56,⟨f57,f58⟩⟩⟩,⟨⟨f59,⟨f60,f61⟩⟩,⟨⟨f62,f63⟩,⟨f64,f65⟩⟩⟩⟩,⟨⟨⟨f66,⟨f67,f68⟩⟩,⟨f69,⟨f70,f71⟩⟩⟩,⟨⟨f72,⟨f73,f74⟩⟩,⟨⟨f75,f76⟩,⟨f77,f78⟩⟩⟩⟩⟩,⟨⟨⟨⟨f79,⟨f80,f81⟩⟩,⟨f82,⟨f83,f84⟩⟩⟩,⟨⟨f85,⟨f86,f87⟩⟩,⟨⟨f88,f89⟩,⟨f90,f91⟩⟩⟩⟩,⟨⟨⟨f92,⟨f93,f94⟩⟩,⟨⟨f95,f96⟩,⟨f97,f98⟩⟩⟩,⟨⟨f99,⟨f100,f101⟩⟩,⟨⟨f102,f103⟩,⟨f104,f105⟩⟩⟩⟩⟩⟩⟩
private def tble8doA:=(pZB 18 (pZB 9 (pZB 4 (pZB 2 (pZB 1 nPAC nPAq) (pZB 3 nPFp nPAO)) (pZB 6 (pZB 5 (pZL nPB5) (pZL (pZQ (pZA (pZA nPAm nPa) nPC)))) (pZB 7 (pZL (pZQ (pZA (pZA nPBB nPY) nPF))) (pZB 8 nPAP nPFq)))) (pZB 13 (pZB 11 (pZB 10 (pZL (pZQ (pZA (pZA nPFr nPBh) nPG))) nPA3) (pZB 12 (pZL (pZQ (pZA nPCY nPX))) (pZL (pZQ (pZA (pZC (-8) 4) nPO))))) (pZB 15 (pZB 14 (pZL (pZQ (pZA (pZC (8) 4) nPN))) (pZL (pZQ (pZA (pZA (pZA (pZA nPd nPC) nPB7) nPG) nPN)))) (pZB 16 (pZL (pZQ (pZA (pZA (pZA (pZA nPQ nPF) nPBF) nPH) nPO))) (pZB 17 nPGB nP8))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 nP9 (pZL (pZQ (pZA (pZA nPM nPC) nPG)))) (pZB 21 (pZL (pZO nPA1 (pZO (pZQ (pZA nPB nPM)) (pZQ (pZA nPT nPp))))) (pZL (pZO (pZQ nPa) (pZQ (pZA nPV nPJ)))))) (pZB 24 (pZB 23 nPAI nPAN) (pZB 25 nPAB (pZB 26 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDW (pZC (8) 6)) (pZC (-11) 7)) (pZC (11) 8)) (pZC (-30) 10)) nPDE) nPCd) (pZC (-9) 13)) (pZC (-6) 14)) (pZC (17) 16)) (pZC (13) 17)))) nPBJ)))) (pZB 31 (pZB 29 (pZB 28 nPq nPBS) (pZB 30 nPAo nPA6)) (pZB 33 (pZB 32 nPFo (pZL nPGM)) (pZB 34 (pZL (pZO (pZQ (pZA nP0 nPD)) (pZQ (pZA (pZA nPB nP6) nPI)))) (pZB 35 nPCW (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPCM nPl) nPU) (pZC (3) 10)) nPQ) nPJ) nPG)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPB (pZC (-8) 2)) nPs) nPZ) (pZC (-3) 10)) nPd) nPP) nPH))))))))))
private theorem certe8doA (c:Int.Internal.Linear.Context) (h:present c tble8doA) : False :=
 sumFalse c tble8doA
  (WD 26 (jI 529540 0x3ee03d4b) (WD 27 (jI 132227 0x68aa) (WD 28 (jI 934540 0x141c5f802018a4a013b002f40088) (WD 29 (jI 132484 0xd40044) (WD 20 (WD 21 (WS 12 2 0x82a838) (WD 30 (WD 31 (jI 934542 0x30d9717e00806281080cf52842e4c4) (WD 32 (WD 33 (jI 263304 0xc804071011c5) (jI 263304 0xc00246043103)) (jI 1205133 0x5d1f0bfc061181e158c4015d0054eb1385f0))) (jI 934542 0x3459717e0080628109801da842e534))) (WD 20 (WD 21 (WS 12 2 0x82a838) (jI 1411 0x203)) (WD 34 (WS 13 3 0x4111050820) (WD 21 (WS 12 2 0x82a838) (WD 35 (jI 525452 0xb078008030a08b0350407141) (jI 529545 0x147d89081020040))))))))))
  h (by decide +kernel)
private def tble8doB:=(pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nP9 nPA3) (pZB 3 (pZL (pZQ (pZA nPn nPR))) nP5)) (pZB 6 (pZB 5 (pZL (pZQ (pZA nPCp nPI))) nPAI) (pZB 7 (pZL (pZQ (pZA (pZA (pZA (pZA nPn (pZC (3) 9)) nPA2) nPBF) nPJ))) (pZL nPCG)))) (pZB 12 (pZB 10 (pZB 9 nPAk nPEM) (pZB 11 (pZL (pZQ (pZA (pZA (pZA (pZA nPV nPA) nPAi) nPJ) nPG))) (pZL (pZQ (pZA (pZA (pZA (pZA nPM nPE) nPBa) nPP) nPH))))) (pZB 14 (pZB 13 (pZL (pZQ (pZA nPAm nPC))) (pZL (pZQ (pZA nPDr nPF)))) (pZB 15 nPEz (pZB 16 nP8 nPEO))))) (pZB 26 (pZB 21 (pZB 19 (pZB 18 (pZL nPCs) (pZL nPA1)) (pZB 20 (pZL (pZQ (pZA nPf nPI))) (pZL (pZQ (pZA nPa nPA))))) (pZB 23 (pZB 22 (pZL (pZO (pZQ (pZA (pZA nPR nPA) nPJ)) (pZQ (pZA (pZA (pZA nPb nPAh) nPE) nPJ)))) (pZL (pZQ (pZA (pZA nPR nPAr) nPJ)))) (pZB 24 (pZL (pZO (pZQ (pZA nPx nPa)) (pZO (pZQ (pZA nP2 nPY)) (pZO nPEX (pZQ (pZA (pZA (pZA nPw nPR) nPA) nPJ)))))) (pZB 25 nPAq nPAA)))) (pZB 30 (pZB 28 (pZB 27 nPAN (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDW (pZC (8) 5)) (pZC (-11) 6)) (pZC (-7) 7)) (pZC (-30) 9)) (pZC (-14) 10)) (pZC (-4) 11)) (pZC (-9) 12)) (pZC (-6) 13)) (pZC (17) 15)) (pZC (13) 16))))) (pZB 29 nPq nPAf)) (pZB 32 (pZB 31 nPBT (pZL nPG4)) (pZB 33 (pZL nPGJ) (pZB 34 (pZL nPG5) nPBI))))))
private theorem certe8doB (c:Int.Internal.Linear.Context) (h:present c tble8doB) : False :=
 sumFalse c tble8doB
  (WD 21 (WD 28 (jI 132227 0x74c7) (jI 799373 0x70011182b5003efb7c04786254048)) (WD 28 (jI 132227 0x74c7) (WD 29 (jI 795282 0xfc1e008982a00f55f117d3f672441aa5410) (WD 30 (WD 23 (WS 12 2 0x82e820) (WD 23 (jI 398467 0xf6349) (WD 23 (jI 1411 0x870) (WD 31 (WD 32 (jI 1069715 0x1e51f42220e2a8e096344490c5f8728f225688007a890c) (WD 33 (WD 34 (jI 664461 0x20c09078fc047593430442c41) (jI 934547 0x3f16e71be80806291a8ba30d4be1aade696004e4ba)) (jI 799631 0x38205ec0110c0acc37cdf9468934ec91))) (jI 938898 0x23d8422070a8784e06068442e37e0e5114110d4220))))) (jI 799632 0x3f4008860549061431df0d09624600d0)))))
  h (by decide +kernel)
private def tble8doT:=(pZB 9 (pZB 4 (pZB 2 (pZB 1 nPAH (pZL nPCG)) (pZB 3 nPAP nPAq)) (pZB 6 (pZB 5 nPAN (pZL (pZQ (pZA (pZA nPFt nPBa) nPI)))) (pZB 7 (pZL nPCF) (pZB 8 nPAO nPF6)))) (pZB 14 (pZB 11 (pZB 10 (pZL (pZQ (pZA (pZA (pZA (pZA nPX nPK) nPBZ) nPI) nPJ))) nPEy) (pZB 12 nP8 (pZB 13 (pZL (pZQ nPEC)) (pZL (pZQ nPE))))) (pZB 16 (pZB 15 nPA3 nPAC) (pZB 17 nPAA (pZB 18 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDW (pZC (8) 4)) (pZC (-11) 5)) (pZC (-7) 6)) (pZC (-30) 8)) (pZC (-14) 9)) nPBU) (pZC (-9) 11)) (pZC (-6) 12)) (pZC (17) 14)) (pZC (13) 15)))) nPq)))))
private theorem certe8doT (c:Int.Internal.Linear.Context) (h:present c tble8doT) : False :=
 sumFalse c tble8doT
  (WD 18 (jI 132227 0x5c66) (jI 799377 0xe002230543e517d628648846094010))
  h (by decide +kernel)
private def tble8doL:=(pZB 28 (pZB 14 (pZB 7 (pZB 3 (pZB 1 nPAA (pZB 2 nPAI nPDj)) (pZB 5 (pZB 4 nPAk nPFU) (pZB 6 nPB9 (pZL (pZQ (pZA nPEQ nPD)))))) (pZB 10 (pZB 8 (pZL (pZQ (pZA nPER nPI))) nPFW) (pZB 12 (pZB 11 nPAg nPES) (pZB 13 (pZL (pZQ (pZA (pZA (pZA (pZA nPS nPD) nPCc) nPN) nPm))) (pZL (pZQ (pZA (pZA (pZA (pZA nPK nPI) nPBh) nPO) nPo))))))) (pZB 21 (pZB 17 (pZB 15 (pZL (pZQ (pZA nPBC nPP))) (pZB 16 nPEu (pZL (pZQ (pZA nPCa nPZ))))) (pZB 19 (pZB 18 nPCS nP8) (pZB 20 nPDG (pZL nPBb)))) (pZB 24 (pZB 22 (pZL (pZQ (pZA nPR nPG))) (pZB 23 (pZL (pZQ (pZA (pZA (pZA nPU nPBg) nPD) nPO))) (pZL (pZQ (pZA (pZA (pZA nPZ nPA2) nPI) nPN))))) (pZB 26 (pZB 25 (pZL (pZQ (pZA (pZA (pZA nPQ nPBQ) nPBk) nPN))) (pZL (pZQ (pZA (pZA (pZA nPEU (pZC (5) 11)) nPB7) (pZC (-5) 18))))) (pZB 27 (pZL (pZQ (pZA (pZA nPBM nPR) nPJ))) (pZL (pZQ (pZA (pZA nPEI nPX) nPP)))))))) (pZB 42 (pZB 35 (pZB 31 (pZB 29 nPGI (pZB 30 (pZL (pZO (pZQ nPDH) (pZO nPCZ (pZO (pZQ (pZA nPx nPI)) (pZQ (pZA (pZA (pZA nPw nPQ) nPD) nPN)))))) nPAH)) (pZB 33 (pZB 32 (pZL (pZO nPBq (pZO (pZQ nPX) (pZO (pZQ (pZA nPT nPR)) (pZO (pZQ nPU) (pZO (pZQ nPDK) (pZO (pZQ (pZA nPB nPQ)) (pZO (pZQ (pZA nPB nPG)) (pZO (pZQ (pZA nPB nPH)) nPD1))))))))) nPAB) (pZB 34 nPAP (pZL (pZO (pZQ (pZA nPAG nPS)) (pZO (pZQ (pZA nPv nPK)) (pZO (pZQ (pZA nPAF nPI)) (pZO (pZQ (pZA nPAM nPD)) (pZO (pZQ (pZA nPB nPX)) (pZO nPDv (pZO (pZQ nPDH) (pZO nPCZ (pZO (pZQ nPU) (pZO (pZQ nPD5) nPCP)))))))))))))) (pZB 38 (pZB 36 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPDW (pZC (8) 7)) (pZC (-11) 8)) (pZC (-7) 9)) (pZC (-30) 11)) (pZC (-14) 12)) nPBE) (pZC (-9) 14)) nPCf) (pZC (17) 17)) (pZC (13) 18)))) (pZB 37 nPAT nPq)) (pZB 40 (pZB 39 (pZL nPDI) (pZL (pZO (pZQ (pZA nPAF nPI)) (pZQ (pZA nPAV nPD))))) (pZB 41 (pZL nPGU) (pZL nPEW))))) (pZB 49 (pZB 45 (pZB 43 nPBi (pZB 44 (pZL (pZO (pZQ (pZA nPAW nPN)) (pZQ (pZA nPAj nPO)))) (pZL (pZO (pZQ (pZA nPAF nPS)) (pZQ (pZA nPAV nPK)))))) (pZB 47 (pZB 46 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPx nPs) nPX) nPA8) nPH)) (pZQ (pZA (pZA (pZA (pZA nPv nPl) nPR) nPAK) nPG)))) nPBS) (pZB 48 nPCR (pZL nPEe)))) (pZB 53 (pZB 51 (pZB 50 nPCW (pZL (pZO (pZQ (pZA (pZK 11) nPN)) (pZQ (pZA nPB8 nPO))))) (pZB 52 (pZL (pZO (pZQ (pZA nPj nPJ)) (pZQ (pZA nPu nPP)))) (pZL nPGK))) (pZB 55 (pZB 54 (pZL (pZO (pZQ (pZA (pZA (pZA nPAW nPs) nPX) nPA8)) (pZQ (pZA (pZA (pZA nPAj nPl) nPR) nPAK)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPu (pZD 0)) nPV) nPD) nPAK)) (pZQ (pZA (pZA (pZA (pZA nPj nPAD) nPM) nPI) nPA8))))) (pZB 56 (pZL (pZO (pZQ (pZA (pZK 32) nPN)) (pZQ (pZA (pZN (pZK 33)) nPO)))) (pZL (pZO (pZQ (pZA (pZK 16) nPS)) (pZQ (pZA nPBy nPK))))))))))
private def bKU:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem certe8doL (c:Int.Internal.Linear.Context) (h:present c tble8doL) : False :=
 sumFalse c tble8doL
  (WD 36 (WD 37 (WS 13 3 0x4129044812) (WD 38 (jI 1073811 0x17f27221b02676007c5111a477e5fcb8742e051700271346040) (WD 39 (WD 28 (WS 12 2 0x838826) (WD 40 (jI 394124 0x710d01dd2a932490d0c41) (jI 934802 0x3784f2e203006342c67244742417e68a88ae2872))) (WD 41 (jI 131972 0x480ff15) (WD 42 (WD 40 (bKU 0xacf9f58258607f33f0448c3895e71d2ff0e84e3c09ca2d0a1800e43920c9f69f3e7cf9f3e3723a220488605403f497c2421408f1c4e55000c33910b1e2422843e66d69a4861454201447180ebe0fa01806bdec02d424fccf8030060f45318a97f06900e1060302e40188726183f138716a17c018031a009e00a0bf0054b4586c204a880721c9060f41890bc822028e2c3a95ff13866800900182a05334468b5f0199a3aa5c5200e4028c7261cbe0fa00006b881f80140e23ed20418050a45832f79019b0040584035ee22ad16013a406e9ce51a1240208a301d7c1c41300d7b05e001f99f00600c24298c50afe0d241c2401fb8ab0018872418bdc5a8171c95c61010ac41006148a061ec32c14f4284025020080b120bbe0e209806bc1f41300d744c8f8788462071a803fe8342208f0bf68f11158f408aa121801053930e5e25) (bKU 0x2f62c8e9d3adf9afe0c3f03624c842e160d8e00579dfc366579dc8430472201263920e5ee1f3ecd4f95ed5ff828b502e3040881d23c018a485317bf94c7d80475e402ce7221dbf53e7cfae1ef944f3025b67f7f84c6cc13cb68cd44389b47d7c071b68fa92a0fb9a5100b41c9886f7cf9f41f42e00d74a43109840061585041f07d00c035f42e897216fb0462070b71516a1937c19240d092a197900729c9064fd9383f00afd7e473e0415804c3a036170469228c9fc8a224f0f8d414e402ce7241fbe1702083340081618107c1f40000d783e85e01af07d014035c7143ff13f7040604fd98d8c0c030d22c207e68bca769bfc10560130280d803818234750228b5fc8a3ac023a7201673910edfa3510f30258300202c2820f8017080420c3002058804de3087fe27e210920985fa61d601849160fbe0fa09806bc1c41300d73f853d8b008148403df07504c035d3a1e3d6df811881c6aa41e8343611e2fe6c56011de29a00394e48357a0c485e4110147891224489122448913497fc4c03780924e200408c54da180345afc6886b89338d400514e4c387c2242f00d7bfe2601bc0492710068100315368600d16bf1a21ae24ce35001453930e1e7ce3de6160102b08083e11209806ba524efc088c6fa01852011807895a8802d11b8ad7c0799b8daa4418f8a3000c41c9886f3223000058302df4255f90df80804e84407155440c04d06c587c0e6d8861808e78cc002cc7241ebe11213806bc24fe262830034100315330604cf81ae512671a800929c885ef13f11c2428205f406b00a148a065e43)) (WD 55 (jI 930957 0x4cbf4e1011106115542ccc43b00180) (WD 56 (jI 934800 0x14140479888918712bb00a3a57e156c88653901) (jI 934800 0x280973111230e257601474afc2ad9523b841c0)))))))) (jI 1205139 0x2ff020d8098ec65fb14a9077c268b83a0b83217178266918080))
  h (by decide +kernel)
theorem xe8do74
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤a)
 (src:g=0 → e=1 → i+v=0)
 (ni:0<g → i≤e)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (outn:0≤out)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out) :
 0≤14*k+6*r-11*e-13*w+30*i-8*b-17*v+4*a-4*(a%2)+6*(g-g%16)+18*(if 0<g then e else 0)+11*cr+4*mark+9*out := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f5 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f6 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f7 : 0 ≤ r := by clear * - rn;omega
  have f8 : 0 ≤ i+k := by clear * - ki;omega
  have f9 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f10 : 0 ≤ a := by clear * - an;omega
  have f11 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f12 : 0 ≤ (-8)*(z/8)+z := by clear * - zd;omega
  have f13 : 0 ≤ (8)*(z/8)+(-z) := by clear * - zd;omega
  have f14 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f15 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f16 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f17 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f18 : 0 ≤ g := by clear * - g0;omega
  have f19 : 0 ≤ i+r+(-w) := by clear * - wi;omega
  have f20 : (0 ≤ (-w) ∨ (0 ≤ (-1)+i ∨ 0 ≤ (-2)+a)) := by clear * - pol g0;first | omega | (by_contra! tmp;have a0:=pol (by omega);omega)
  have f21 : (0 ≤ (-e) ∨ 0 ≤ (-i)+(-v)) := by clear * - src g0 en eu;first | omega | (by_contra! tmp;have a0:=src (by omega) (by omega);omega)
  have f22 : 0 ≤ cr := by clear * - crn;omega
  have f23 : 0 ≤ mark := by clear * - markn;omega
  have f24 : 0 ≤ out := by clear * - outn;omega
  have f25 : 0 ≤ (-1)+(-8)*(a/2)+(-96)*(g/16)+(8)*b+(-11)*cr+(11)*e+(-30)*i+(-14)*k+(-4)*mark+(-9)*out+(-6)*r+(17)*v+(13)*w := by clear * - bad g0;omega
  have f26 : (0 ≤ (-1)+(-(g/16)) ∨ 0 ≤ (g/16)) := _p84x1_c0 _
  have f27 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f28 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f29 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f30 : (0 ≤ (-k) ∨ 0 ≤ (-1)+k) := _p84x1_c1 _
  have f31 : (0 ≤ (-1)+(-w) ∨ 0 ≤ w) := _p84x1_c0 _
  have f32 : (0 ≤ 1+(-r) ∨ 0 ≤ (-2)+r) := _p84x1_ck 1 (-2) _ rfl
  have f33 : (0 ≤ (-2)*(z/8)+u ∨ 0 ≤ (-1)+(2)*(z/8)+(-u)) := by clear * - ;omega
  have f34 : (0 ≤ (-(a/2)) ∨ 0 ≤ (-1)+(a/2)) := _p84x1_c1 _
  have f35 : (0 ≤ (8)*(g/16)+((r-e)/2)+(-b)+(3)*i+k+(-v)+(-w) ∨ 0 ≤ (-1)+(-8)*(g/16)+(-((r-e)/2))+b+(-3)*i+(-k)+v+w) := by clear * - ;omega
  exact certe8doA (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/8))) (pZB 3 (pZL (g/16)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL (z/8)) (pZL a)) (pZB 7 (pZL b) (pZB 8 (pZL cr) (pZL e))))) (pZB 14 (pZB 11 (pZB 10 (pZL g) (pZL i)) (pZB 12 (pZL k) (pZB 13 (pZL mark) (pZL out)))) (pZB 16 (pZB 15 (pZL r) (pZL u)) (pZB 17 (pZL v) (pZB 18 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f7 : 0 ≤ a := by clear * - an;omega
  have f8 : 0 ≤ z := by clear * - zn;omega
  have f9 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f10 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f11 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f12 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f13 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f14 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f15 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f16 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f17 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f18 : 0 ≤ (-z) := by clear * - zz;omega
  have f19 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f20 : 0 ≤ (-g)+r := by clear * - far;omega
  have f21 : (0 ≤ i+r+(-w) ∨ 0 ≤ a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f22 : 0 ≤ i+(2)*r+(-w) := by clear * - far;omega
  have f23 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f24 : 0 ≤ cr := by clear * - crn;omega
  have f25 : 0 ≤ mark := by clear * - markn;omega
  have f26 : 0 ≤ out := by clear * - outn;omega
  have f27 : 0 ≤ (-1)+(-8)*(a/2)+(-96)*(g/16)+(8)*b+(-11)*cr+(-7)*e+(-30)*i+(-14)*k+(-4)*mark+(-9)*out+(-6)*r+(17)*v+(13)*w := by clear * - bad ge;omega
  have f28 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f29 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f30 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f31 : (0 ≤ 2+(-u) ∨ 0 ≤ (-3)+u) := _p84x1_ck 2 (-3) _ rfl
  have f32 : (0 ≤ 10+(-w) ∨ 0 ≤ (-11)+w) := _p84x1_ck 10 (-11) _ rfl
  have f33 : (0 ≤ 1+(-(a/2)) ∨ 0 ≤ (-2)+(a/2)) := _p84x1_ck 1 (-2) _ rfl
  have f34 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  exact certe8doB (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/8))) (pZB 3 (pZL (g/16)) (pZL (u/2)))) (pZB 6 (pZB 5 (pZL a) (pZL b)) (pZB 7 (pZL cr) (pZB 8 (pZL e) (pZL g))))) (pZB 13 (pZB 11 (pZB 10 (pZL i) (pZL k)) (pZB 12 (pZL mark) (pZL out))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ v := by clear * - vn;omega
  have f3 : 0 ≤ e := by clear * - en;omega
  have f4 : 0 ≤ r := by clear * - rn;omega
  have f5 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f6 : 0 ≤ a := by clear * - an;omega
  have f7 : 0 ≤ z := by clear * - zn;omega
  have f8 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f9 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f10 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f11 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f12 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f13 : 0 ≤ (-u) := by clear * - near;omega
  have f14 : 0 ≤ cr := by clear * - crn;omega
  have f15 : 0 ≤ mark := by clear * - markn;omega
  have f16 : 0 ≤ out := by clear * - outn;omega
  have f17 : 0 ≤ (-1)+(-8)*(a/2)+(-96)*(g/16)+(8)*b+(-11)*cr+(-7)*e+(-30)*i+(-14)*k+(-4)*mark+(-9)*out+(-6)*r+(17)*v+(13)*w := by clear * - bad ge;omega
  have f18 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  exact certe8doT (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/8))) (pZB 3 (pZL (g/16)) (pZL a))) (pZB 6 (pZB 5 (pZL b) (pZL cr)) (pZB 7 (pZL e) (pZL g)))) (pZB 12 (pZB 10 (pZB 9 (pZL i) (pZL k)) (pZB 11 (pZL mark) (pZL out))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ b := by clear * - bn;omega
  have f2 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ 1+(-i)+(-v) := by clear * - iv;omega
  have f5 : 0 ≤ 1+(-e) := by clear * - eu;omega
  have f6 : 0 ≤ (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
  have f7 : 0 ≤ (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
  have f8 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f9 : 0 ≤ a := by clear * - an;omega
  have f10 : 0 ≤ z := by clear * - zn;omega
  have f11 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f12 : 0 ≤ (-k)+r+(4)*u+(-w)+(-z) := by clear * - ord;omega
  have f13 : 0 ≤ k+(-r)+(-4)*u+w+z := by clear * - ord;omega
  have f14 : 0 ≤ (-2)*(u/2)+u := _p84x1_dp2 _
  have f15 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f16 : 0 ≤ (-2)*(a/2)+a := _p84x1_dp2 _
  have f17 : 0 ≤ 1+(2)*(a/2)+(-a) := _p84x1_dm2 _
  have f18 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f19 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f20 : 0 ≤ (-z) := by clear * - zz;omega
  have f21 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22 : 0 ≤ (-a)+(-2)*g+r+w := by clear * - high;omega
  have f23 : 0 ≤ a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f24 : 0 ≤ i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f25 : 0 ≤ 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f26 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f27 : 0 ≤ 3+(4)*((e-u)/4)+(-e)+u := _p84x1_dm4s _ _
  have f28 : (0 ≤ (-g) ∨ 0 ≤ e+(-i)) := by clear * - ni;first | omega | (by_contra! tmp;have a0:=ni (by omega);omega)
  have f29 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f30 : 0 ≤ cr := by clear * - crn;omega
  have f31 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f32 : 0 ≤ mark := by clear * - markn;omega
  have f33 : 0 ≤ out := by clear * - outn;omega
  have f34 : (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 5+(-r) ∨ (0 ≤ (-7)+r ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-1)+e ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-a) ∨ (0 ≤ (-2)+a ∨ 0 ≤ (-1)+out)))))))))) := by clear * - ou1;first | omega | (by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f35 : 0 ≤ (-1)+(-8)*(a/2)+(-96)*(g/16)+(8)*b+(-11)*cr+(-7)*e+(-30)*i+(-14)*k+(-4)*mark+(-9)*out+(-6)*r+(17)*v+(13)*w := by clear * - bad ge;omega
  have f36 : (0 ≤ (-1)+(-((e-u)/4)) ∨ 0 ≤ ((e-u)/4)) := _p84x1_c0 _
  have f37 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := _p84x1_c0 _
  have f38 : (0 ≤ (-(u/2)) ∨ 0 ≤ (-1)+(u/2)) := _p84x1_c1 _
  have f39 : (0 ≤ 5+(-r) ∨ 0 ≤ (-6)+r) := _p84x1_ck 5 (-6) _ rfl
  have f40 : (0 ≤ 2+(-u) ∨ 0 ≤ (-3)+u) := _p84x1_ck 2 (-3) _ rfl
  have f41 : (0 ≤ 2+(-((r-e)/2)) ∨ 0 ≤ (-3)+((r-e)/2)) := _p84x1_ck 2 (-3) _ rfl
  have f42 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f43 : (0 ≤ 9+(-w) ∨ 0 ≤ (-10)+w) := _p84x1_ck 9 (-10) _ rfl
  have f44 : (0 ≤ 5+(-k) ∨ 0 ≤ (-6)+k) := _p84x1_ck 5 (-6) _ rfl
  have f45 : (0 ≤ 7+(-((r-e)/2))+(-e)+(-2)*u+v ∨ 0 ≤ (-8)+((r-e)/2)+e+(2)*u+(-v)) := by clear * - ;omega
  have f46 : (0 ≤ (-cr) ∨ 0 ≤ (-1)+cr) := _p84x1_c1 _
  have f47 : (0 ≤ 1+(-a) ∨ 0 ≤ (-2)+a) := _p84x1_ck 1 (-2) _ rfl
  have f48 : (0 ≤ 4+(-k) ∨ 0 ≤ (-5)+k) := _p84x1_ck 4 (-5) _ rfl
  have f49 : (0 ≤ (-(a/2)) ∨ 0 ≤ (-1)+(a/2)) := _p84x1_c1 _
  have f50 : (0 ≤ 11+(-w) ∨ 0 ≤ (-12)+w) := _p84x1_ck 11 (-12) _ rfl
  have f51 : (0 ≤ 3+(-u) ∨ 0 ≤ (-4)+u) := _p84x1_ck 3 (-4) _ rfl
  have f52 : (0 ≤ 6+(-k) ∨ 0 ≤ (-7)+k) := _p84x1_ck 6 (-7) _ rfl
  have f53 : (0 ≤ 9+(-((r-e)/2))+(-e)+(-2)*u ∨ 0 ≤ (-10)+((r-e)/2)+e+(2)*u) := by clear * - ;omega
  have f54 : (0 ≤ (-4)+(-(a/2))+(-g)+r+(2)*u ∨ 0 ≤ 3+(a/2)+g+(-r)+(-2)*u) := by clear * - ;omega
  have f55 : (0 ≤ 32+(-w) ∨ 0 ≤ (-33)+w) := _p84x1_ck 32 (-33) _ rfl
  have f56 : (0 ≤ 16+(-k) ∨ 0 ≤ (-17)+k) := _p84x1_ck 16 (-17) _ rfl
  exact certe8doL (pZB 10 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/8))) (pZB 3 (pZL (g/16)) (pZB 4 (pZL ((r-e)/2)) (pZL ((e-u)/4))))) (pZB 7 (pZB 6 (pZL (u/2)) (pZL a)) (pZB 8 (pZL b) (pZB 9 (pZL cr) (pZL e))))) (pZB 15 (pZB 12 (pZB 11 (pZL g) (pZL i)) (pZB 13 (pZL k) (pZB 14 (pZL mark) (pZL out)))) (pZB 17 (pZB 16 (pZL r) (pZL u)) (pZB 18 (pZL v) (pZB 19 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f51,f52⟩⟩,⟨⟨f53,f54⟩,⟨f55,f56⟩⟩⟩⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.T60

set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq34e_0:_F:=(_le (_s _v3 _v4) (_m 2 _v2))
private abbrev _cq34e_1:_F:=(_le (_m 2 _v2) (_s _v3 _v4))
private abbrev _cq34e_2:_F:=(_le _v4 (_n 1))
private abbrev _cq34e_3:_F:=(_le (_m 4 _v9) (_a (_s (_a _v6 _v7) _v3) _v8))
private abbrev _cq34e_4:_F:=(_le (_a (_s (_a _v6 _v7) _v3) _v8) (_m 4 _v9))
private abbrev _cq34e_5:_F:=(_le (_n (-1)) _v10)
private abbrev _cq34e_6:_F:=(_le (_s (_m 2 _v11) _v9) _v10)
private abbrev _cq34e_7:_F:=(_le (_m 2 _v11) _v9)
private abbrev _cq34e_8:_F:=(_le _v9 (_a (_m 2 _v11) (_n 1)))
private abbrev _cq34e_9:_F:=(_le (_n 8) _v12)
private abbrev _cq34e_10:_F:=(_le (_m 8 _v13) _v12)
private abbrev _cq34e_11:_F:=(_le _v12 (_m 8 _v13))
private abbrev _cq34e_12:_F:=(_al (_le _v12 (_n 7)) (_al (_le (_n 9) _v12) (_al (_le _v3 (_n 7)) (_le _v8 (_a (_a _v3 (_n 4)) _v0)))))
private abbrev _cq34e_13:_F:=(_le (_a _v0 _v14) (_n 1))
private abbrev _cq34e_14:_F:=(_le (_a (_s (_m 4 _v14) (_m 3 _v0)) _v1) (_s (_m 2 _v7) _v8))
private abbrev _cq34e_15:_F:=(_le (_a _v21 (_m 2 _v22)) _v3)
private abbrev _cq34e_16:_F:=(_le _v3 (_a _v21 (_m 2 _v22)))
private abbrev _cq34e_17:_F:=(_le (_a _v8 (_m 2 _v24)) _v25)
private abbrev _cq34e_18:_F:=(_le _v22 (_a (_m 2 _v26) (_n 1)))
private abbrev _cq34e_19:_F:=(_al (_le _v3 _v21) (_al (_le (_n 1) _v4) (_al (_le (_m 2 _v12) _v3) (_le _v23 (_n 0)))))
private abbrev _cq34e_20:_F:=(_le _v8 (_s (_a (_m 2 _v12) _v5) _v3))
private abbrev _cq34e_21:_F:=(_le (_s (_a (_m 2 _v12) _v5) _v3) _v8)
private abbrev _cq34e_22:_F:=(_le _v8 (_s (_a (_m 2 _v3) _v0) (_m 4 _v14)))
private abbrev _cq34e_23:_F:=(_le (_m 5 _v8) (_a (_a (_s (_a (_m 4 _v12) (_m 4 _v3)) (_m 2 _v4)) (_m 5 _v0)) (_n 2)))
private abbrev _cq34e_24:_F:=(_le _v12 (_a (_m 16 _v15) (_n 8)))
private abbrev _cq34e_25:_F:=(_le _v5 (_a (_m 2 _v16) (_n 1)))
private abbrev _cq34e_26:_F:=(_al (_le _v3 _v21) (_al (_le _v4 (_n 0)) (_al (_le (_s (_a (_m 2 _v12) _v0) (_n 1)) _v3) (_le (_n 1) _v23))))
private abbrev _cq34e_27:_F:=(_al (_le _v14 (_n 0)) (_bo (_le _v5 (_n 1)) (_le (_n 1) _v5)))
private abbrev _cq34e_28:_F:=(_al (_le _v4 (_n 0)) (_al (_le _v5 (_n 0)) (_al (_le (_n 1) _v0) (_al (_le (_n 1) _v14) (_le (_n 1) _v17)))))
private abbrev _cq34e_29:_F:=(_al (_le _v7 (_n 6)) (_al (_le (_n 8) _v7) (_al (_le _v3 (_n 5)) (_al (_le (_n 7) _v3) (_al (_le _v4 (_n (-1))) (_al (_le (_n 1) _v4) (_al (_le _v12 (_n 7)) (_al (_le (_n 9) _v12) (_al (_le _v5 (_n 0)) (_al (_le (_n 2) _v5) (_le (_n 1) _v19)))))))))))
private abbrev _cq34e_30:_F:=(_le _v6 (_a (_m 16 _v11) (_n 8)))
private abbrev _cq34e_31:_F:=(_al (_le _v8 (_a _v3 _v0)) (_al (_le (_a (_m 2 _v8) _v4) (_a (_a _v3 (_m 2 _v12)) (_m 2 _v0))) (_le (_a (_m 10 _v8) (_m 4 _v4)) (_a (_a (_a (_m 8 _v3) (_m 8 _v12)) (_m 10 _v0)) (_n 4)))))
private abbrev _cq34e_32:_F:=(_al (_le (_m 2 _v12) (_a _v8 _v3)) (_le (_s (_m 2 _v12) _v0) _v3))
private abbrev _cq34e_33:_F:=(_al (_le _v8 (_a _v3 _v0)) (_bo (_le _v8 (_s (_a (_m 2 _v12) _v5) _v3)) (_le (_s (_a (_m 2 _v12) _v5) _v3) _v8)))
private abbrev _cq34e_34:_F:=(_al (_le _v14 (_n 0)) (_bo (_le _v5 (_n 1)) (_bo (_le (_n 1) _v5) (_le (_n 2) _v15))))
private abbrev _cq34e_35:_F:=(_al (_le _v4 (_n 0)) (_al (_le _v5 (_n 0)) (_al (_le (_n 1) _v0) (_al (_le (_n 1) _v14) (_le (_n 1) _v18)))))
private abbrev _cq34e_36:_F:=(_al (_le (_a (_s (_s (_a (_a _v15 _v8) _v21) _v5) _v12) (_m 2 _v26)) _v25) (_le (_s (_s (_m 2 _v3) _v4) _v5) _v25))
private abbrev _cq34e_37:_F:=(_al (_le (_n 1) _v4) (_al (_le (_n 1) _v0) (_al (_le _v5 (_n 1)) (_al (_le (_n 3) _v5) (_le (_n 2) _v15)))))
private abbrev _cq34e_38:_F:=(_al (_le _v3 (_n 2)) (_al (_le _v4 (_n 0)) (_al (_le (_n 2) _v5) (_al (_bo (_le (_n 1) _v0) (_le _v5 (_n 0))) (_le (_n 2) _v15)))))
private abbrev _cq34e_39:_F:=(_al (_le (_a (_s (_s (_a (_a _v20 _v8) _v21) _v5) _v12) (_m 2 _v26)) _v25) (_le (_s (_s (_m 2 _v3) _v4) _v5) _v25))
private abbrev _cq34e_40:_F:=(_al (_le (_n 1) _v4) (_al (_le (_n 1) _v0) (_al (_le _v5 (_n 1)) (_al (_le (_n 3) _v5) (_le (_n 2) _v20)))))
private abbrev _cq34e_41:_F:=(_al (_le _v3 (_n 2)) (_al (_le _v4 (_n 0)) (_al (_le (_n 2) _v5) (_al (_bo (_le (_n 1) _v0) (_le _v5 (_n 0))) (_le (_n 2) _v20)))))
private abbrev _cq34e_42:_F:=(_al (_le _v3 (_n 2)) (_al (_le _v4 (_n 0)) (_al (_le (_n 1) _v5) (_al (_le (_n 1) _v0) (_le (_n 3) _v20)))))
private abbrev _cq34e_43:_F:=(_al (_le (_s (_s (_a _v5 (_m 2 _v6)) _v7) _v3) (_m 4 _v9)) (_le (_s (_s (_m 2 _v6) _v3) _v0) (_m 8 _v9)))
private abbrev _cq34e_44:_F:=(_le (_a (_s (_m 4 _v10) (_m 3 _v0)) _v1) (_s (_m 2 _v8) _v7))
set_option maxHeartbeats 110000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D M cr mark pure out fer sy ch:ℤ}
theorem R75x189
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8 ≤ r → w ≤ r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0 ≤ cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1 ≤ cr)
 (markn:0 ≤ mark)
 (puren:0 ≤ pure)
 (outn:0 ≤ out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1 ≤ mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1 ≤ pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1 ≤ out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i ≤ fer)
 (ferPar:fer%2=e)
 (ferHi:fer ≤ r)
 (syLo:0 ≤ sy)
 (syHi:sy ≤ 1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a) ≤ ch)
 (contact2:M-(M-w)%2 ≤ ch)  (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i) (pol:g=0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (src:g=0 → e=1 → i+v=0) (ni:0<g → i ≤ e) (vm:v=1 → a=1 ∧ 2 ≤ M) :
 0 ≤ (1000009)*i+(-387640)*b+(-360789)*v+(370936)*k+(121473)*r+(-43360)*e+(-312004)*w+(-101)*g+(44984)*(a-a%2)+(103)*(4*D)+(121310)*(g-g%16)+(396578)*cr+(316209)*mark+(13869)*out+(10455)*ch := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 have mn := mm.raw
 have mo := mm.odd
 have mt3 := mm.third
 have mev := mm.even
 have mze := mm.zero

 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1) := fun p=>msm g0 p.1 p.2
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr14:4*(u-z/4) ≤ k-r+w ∧ k-r+w ≤ 4*(u-z/4) := by clear * - ord zd;omega
  have rr16:2*((u-z/4)/2)-(u-z/4) ≤ D := by clear * - lo zd;omega
  have rr17:2*((u-z/4)/2) ≤ (u-z/4) ∧ (u-z/4) ≤ 2*((u-z/4)/2)+1 := by clear * - ii zd;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr20:0 ≤ g ∧ g ≤ 0 := by clear * - g0;omega
  have rr21:w ≤ r+i := by clear * - wi;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 vn ii iv;omega
  have rr25:r-k-w ≤ 4*D ∨ k-r+w ≤ 4*D := by clear * - zl;omega
  have rr28:2*w ≤ r+2*i ∨ w+e ≤ r+g+i := by clear * - sp;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr32:0 ≤ cr := by clear * - crn;omega
  have rr33:0 ≤ mark := by clear * - markn;omega
  have rr35:0 ≤ out := by clear * - outn zd;omega
  have rr36:w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a := by clear * - pol g0;omega
  have rr37:e ≤ 0 ∨ i+v ≤ 0 := by clear * - src g0 eu;omega
  have rr38:0 ≤ M+i := by clear * - mn;omega
  have rr39:0 ≤ fer+i := by clear * - ferLo;omega
  have rr40:fer ≤ r := by clear * - ferHi;omega
  have rr41:fer+2*((r-fer)/2) ≤ r ∧ r ≤ fer+2*((r-fer)/2) := by clear * - ferPar er;omega
  have rr43:sy ≤ 1 := by clear * - syHi;omega
  have rr44:a+M ≤ 2*fer+sy ∧ 2*fer+sy ≤ a+M := by clear * - fct;omega
  have rr45:2*((M-w)/2) ≤ M-w ∧ M-w ≤ 2*((M-w)/2)+1 ∧ w+2*((M-w)/2) ≤ ch := by clear * - contact2;omega
  have rr46:2*(((r-fer)/2)/2) ≤ ((r-fer)/2) ∧ ((r-fer)/2) ≤ 2*(((r-fer)/2)/2)+1 := by clear * - contact1;omega
  have rr47:M+w+fer-a-g+2*(((r-fer)/2)/2) ≤ ch ∨ 2*r-e-a ≤ ch := by clear * - contact1;omega
  have rr49:1+(1000009)*i+(-387640)*b+(-360789)*v+(370936)*k+(121473)*r+(-43360)*e+(-312004)*w+(-101)*g+(44984)*(2*(a/2))+(103)*(4*D)+(121310)*(16*(g/16))+(396578)*cr+(316209)*mark+(13869)*out+(10455)*ch ≤ 0 := by clear * - bad g0 zd;omega
  exact _go 29 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L ((r-e)/2)) (_L r))) (_B 4 (_L e) (_B 5 (_L a) (_L k)))) (_B 9 (_B 7 (_L w) (_B 8 (_L u) (_L (z/4)))) (_B 11 (_B 10 (_L ((u-z/4)/2)) (_L D)) (_B 12 (_L g) (_L b))))) (_B 19 (_B 16 (_B 14 (_L v) (_B 15 (_L (g/16)) (_L (a/2)))) (_B 17 (_L cr) (_B 18 (_L mark) (_L out)))) (_B 22 (_B 20 (_L M) (_B 21 (_L fer) (_L ((r-fer)/2)))) (_B 24 (_B 23 (_L sy) (_L ((M-w)/2))) (_B 25 (_L ch) (_L (((r-fer)/2)/2))))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_le (_s _v2 _v3) (_m 2 _v1))) (_L (_le (_m 2 _v1) (_s _v2 _v3))))) (_B 4 (_L (_p _v4)) (_B 5 (_L (_le (_m 4 (_s _v7 _v8)) (_a (_s _v5 _v2) _v6))) (_L (_le (_a (_s _v5 _v2) _v6) (_m 4 (_s _v7 _v8))))))) (_B 9 (_B 7 (_L (_le (_s (_m 2 _v9) (_s _v7 _v8)) _v10)) (_B 8 (_L (_le (_m 2 _v9) (_s _v7 _v8))) (_L (_le (_s _v7 _v8) (_a (_m 2 _v9) (_n 1)))))) (_B 10 (_L (_al (_le (_s (_a _v4 (_m 2 _v11)) (_m 2 _v6)) _v5) (_le (_s _v2 (_m 2 _v6)) (_m 2 _v5)))) (_B 11 (_L (_le _v12 _v0)) (_L (_p _v11)))))) (_B 18 (_B 15 (_B 13 (_L (_le _v11 (_n 0))) (_B 14 (_L (_le _v6 (_a _v2 _v0))) (_L (_al (_le _v13 (_n 0)) (_bo (_le (_n 2) _v2) (_le _v6 (_n 0))))))) (_B 16 (_L (_al (_le (_s (_s _v2 _v5) _v6) (_m 4 _v10)) (_le (_a (_s _v5 _v2) _v6) (_m 4 _v10)))) (_B 17 (_L (_al (_le (_m 2 _v6) (_a _v2 (_m 2 _v0))) (_le (_a _v6 _v3) (_a (_a _v2 _v11) _v0)))) (_L (_p _v13))))) (_B 21 (_B 19 (_L (_le (_m 16 _v14) _v11)) (_B 20 (_L (_le _v11 (_a (_m 16 _v14) (_n 8)))) (_L (_le (_m 2 _v15) _v4)))) (_B 23 (_B 22 (_L (_le _v4 (_a (_m 2 _v15) (_n 1)))) (_L (_p _v16))) (_B 24 (_L (_p _v17)) (_L (_p _v18))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_al (_le _v6 (_n 0)) (_al (_le (_n 1) _v0) (_le (_n 2) _v4)))) (_B 27 (_L (_al (_le _v3 (_n 0)) (_le (_a _v0 _v13) (_n 0)))) (_L (_p (_a _v19 _v0))))) (_B 29 (_L (_p (_a _v20 _v0))) (_B 30 (_L (_le (_a _v20 (_m 2 _v21)) _v2)) (_L (_le _v2 (_a _v20 (_m 2 _v21))))))) (_B 34 (_B 32 (_L (_le _v22 (_n 1))) (_B 33 (_L (_le (_a _v4 _v19) (_a (_m 2 _v20) _v22))) (_L (_le (_a (_m 2 _v20) _v22) (_a _v4 _v19))))) (_B 35 (_L (_le (_m 2 _v23) (_s _v19 _v6))) (_B 36 (_L (_le (_s _v19 _v6) (_a (_m 2 _v23) (_n 1)))) (_L (_le (_a _v6 (_m 2 _v23)) _v24)))))) (_B 43 (_B 40 (_B 38 (_L (_le (_m 2 _v25) _v21)) (_B 39 (_L (_le _v21 (_a (_m 2 _v25) (_n 1)))) (_L (_al (_le (_a (_s (_s (_a (_a _v19 _v6) _v20) _v4) _v11) (_m 2 _v25)) _v24) (_le (_s (_s (_m 2 _v2) _v3) _v4) _v24))))) (_B 41 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 _v0)) (_m (-387640) _v12)) (_m (-360789) _v13)) (_m 370936 _v5)) (_m 121473 _v2)) (_m (-43360) _v3)) (_m (-312004) _v6)) (_m (-101) _v11)) (_m 44984 (_m 2 _v15))) (_m 103 (_m 4 _v10))) (_m 121310 (_m 16 _v14))) (_m 396578 _v16)) (_m 316209 _v17)) (_m 13869 _v18)) (_m 10455 _v24)) (_n 0))) (_B 42 (_L (_le _v3 (_n 1))) (_L (_p _v2))))) (_B 46 (_B 44 (_L (_p (_a _v5 _v0))) (_B 45 (_L (_le (_a (_s (_m 4 _v13) (_m 3 _v0)) _v12) (_s (_m 2 _v5) _v6))) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_J 9 (_J 15 (_J 26 (_J 39 (_C 14 (-1) (_V 3 0x113010b102d) (_J 25 (_J 14 (_C 0 0 (_C 15 (-1) (_V 3 0x1150103022f) (_C 23 (-1) (_V 5 0x123011b0119012e0230) (_V 17 0x581550eb02e7e683ab0428a35c0a900a960039a057c5b0e6762d0298134cc40e5c60d220396019c0a3c1dae8038d01940a30489e2c38a0752600e01d9de003ad0146b80ec015f7003af))) (_V 19 0x76ba03aa012828d70a90a35c2a328d70a6ea58029a10144d0e64d8b429804d3310e5c183488396afb80a559c3c16055438e0b50bd0e2c17a8e038a05a8910e24196124383092f3a0eb87677803ad)) (_V 21 0x581550eb02e7e683ab0428a35c0a9e8d702a651ae0a7946b829ca35c0a6c0a960039ad8b40a604d33103971834880e580afb80395019c0a3c339fec3ae07bd4e0e3a93c028c12278b0e28086e103830dc8f60e01d9de003ad)) (_J 25 (_V 21 0x16a2443ac52900aa808a146b82a751ae0a98a35c29e28d70a7146b829b0152c00e680d61903996c5a0a602699883970c1a440e58057dc03950b9f9a0e47383c0e305c38d52780a3018af7c38a010dc20e0cecef003ad) (_V 23 0x21f3660eb030a27f502a79fd40a980529003a4014a400e8c9fd42a027f50a7d3fa829e0212090e6c1fc20039a07c4c10e640a287039839e64c0e5d227660396083ca00e5516f67039104d40a3c5a4b2838da4900a30941ce838a13952d0e00058d9a004ad)))) (_C 14 (-1) (_V 3 0x113010b102d) (_J 25 (_C 15 (-1) (_V 3 0x1150103022e) (_V 17 0x581550eb02bf0f83ab0428a35c0a9c0d237039a061fb70e6762d0298134cc40e5c60d220396019c0a3c22c96038d0145240e2c489e2c38aa35c0a241abc10380057dc00eb9d9de003ad)) (_J 25 (_V 17 0x5a8910eb1ed9c2aa022851ae0a9c0691b839a03813b0e65b16829809a6620e5c306910396015f700e542e7e68391ce0f03ddc50e37283018af7c38a010dc20e0cecef003ad) (_V 17 0xde7b70eb014a330cc2a7041b130e680c7730399010ee10e60607fd43971e41aa0e580dba603951c18330e44080c28f0adeee0e37d35428b0fab610e29ed9c2890809f90e025055803ad))))) (_C 14 (-1) (_V 3 0x113010b102d) (_C 1 (-1) (_V 4 0x12a01290101022e) (_J 39 (_C 15 (-1) (_V 3 0x1150103022f) (_C 9 (-1) (_V 23 0x17e5743ac02eb610eac054b003a9022851ae0a9d46b82a628d70a78a35c29c51ae0a6db16829809a6620e5c3069103960ce2ca0e47383d439028b05db130e2946b82890f7a9c0e200f7a9c3850357820e007bd4e03b002bee00ebcecef003ad) (_C 23 (-1) (_J 25 (_V 6 0x123011b011a011901110231) (_J 25 (_V 3 0x11a01190111) (_J 16 (_V 21 0xa9600aa404a0a35c2a404c40d0e8c13103439b0a72ee0e6abee0299362d0a60134cc4397060d220e5abee029504f1990e441e0de4390670f650c05ea380e285a891038705a8910e10b512203b01d9de00eb424d9b03b1) (_V 23 0x21f3660eb030a27f502a79fd40a980529003a4014a400e8c9fd42a027f50a7d3fa829e0212090e6c1f1304399028a1c0e60e79930397489d980e5820f28039545bd9c0e441fc20039004d40a3c3a892838d0895100e30941ce838a13952d0e00058d9a004ad)))) (_J 16 (_V 18 0x8dd103ac013a090eac04a0a35c2a4362d0a60134cc4397060d220e580d6eec3910131880e419c3d94300ecbd038aa9600a080531c0380015f700ebc054b003ae1d9de00eb546b82b1) (_V 17 0xafdb03ac29b90aac04a0a35c2a4362d0a60134cc4397060d220e5815f16c391a9600a419c3c04c62038da9c50a300cab3038a01d4980e00057dc03af1d9de00eb546b82b1))))) (_C 15 (-1) (_V 3 0x1150103022f) (_J 16 (_V 18 0x2601b0eb2fe102ab012828d70a9cd8b429804d3310e5c18348839603ff170e4405697c390670f51490a2c0e287438a28d70a2748dc2820123990e00057dc03af01a46e0eb87677803ad) (_J 25 (_V 17 0x581550eb02bf0f83ab0428a35c0a9c187edc399d8b40a604d33103971834880e580d2370390019c0a3c15a5f038d0203b80e30489e2c38aa35c0a241abc10380057dc00ebdd9de003ad) (_J 25 (_V 3 0x11a01190111) (_V 17 0xde7b70eb014a330cc2a7031dcc0e64043b84398181ff50e5c7906a8396036e980e547060cc391041b130e40080c28f06c3db0e340c98f838c0fab610e29ed9c2890809f90e025055803ad))))))))) (_J 26 (_J 39 (_C 14 (-1) (_V 3 0x113010b102d) (_J 25 (_J 14 (_C 0 0 (_C 15 (-1) (_V 3 0x1150103022f) (_C 23 (-1) (_V 5 0x123011b0119012e0230) (_V 17 0x581550eb02e8b483ab0428a35c0a900a960039a057c5b0e6762d0298134cc40e5c60d220396019c0a3c1da1a038d01940a30489e2c38a0752600e01d9de003ad0146b80ec015f7003af))) (_V 19 0x768683aa012828d70a90a35c2a328d70a6ea58029a10151b0e64d8b429804d3310e5c183488396afb80a559c3c16055438e0b52590e2c17a8e038a05a95f0e2419645c383092f3a0eb87677803ad)) (_V 21 0x581550eb02e8b483ab0428a35c0a9e8d702a651ae0a7946b829ca35c0a6c0a960039ad8b40a604d33103971834880e580afb80395019c0a3c33930c3ae07ba160e3a93c028c12278b0e28086e103830dc5be0e01d9de003ad)) (_J 25 (_V 21 0x16a57c3ac535e0aa808a146b82a751ae0a98a35c29e28d70a7146b829b0152c00e680d64c83996c5a0a602699883970c1a440e58057dc03950ba2d20e47383c0e26b438d52780a3018ac4438a010dc20e0cecef003ad) (_V 23 0xb52be0eb010a0d0d02a734340a99bca02a46f280a8c34342a00d0d0a7c686829eb0690a6c0a960039a0297b90e6762d0298134cc40e5c60d22039602bee00e545d1690391019c0a3c1e0a0838d35c80a3031588838a0687dd0e01d9de003ad)))) (_C 14 (-1) (_V 3 0x113010b102d) (_J 25 (_C 15 (-1) (_V 3 0x1150103022e) (_V 17 0x581550eb02bfdd83ab0428a35c0a9c0d237039a061fb70e6762d0298134cc40e5c60d220396019c0a3c22bc8038d0145240e2c489e2c38aa35c0a241abc10380057dc00eb9d9de003ad)) (_J 25 (_V 17 0x5a95f0eb1f0d42aa022851ae0a9c0691b839a0382090e65b16829809a6620e5c306910396015f700e542e8b48391ce0f03db5b0e37283018ac4438a010dc20e0cecef003ad) (_V 17 0xde9530eb014a330cc2a7041b130e680c7a68399010ee10e60607fd43971e41aa0e580dba603951c1ea30e44080c28f0adae80e37d9c428b0fa9c50e29f0d4289080ac70e025055803ad))))) (_C 14 (-1) (_V 3 0x113010b102d) (_C 1 (-1) (_V 4 0x12a01290101022e) (_J 39 (_C 15 (-1) (_V 3 0x1150103022f) (_C 9 (-1) (_V 23 0x17e5743ac02eb610eac054b003a9022851ae0a9d46b82a628d70a78a35c29c51ae0a6db16829809a6620e5c3069103960ce2ca0e47383d439028b05db130e2946b82890f742c0e200f742c3850357820e007ba1603b002bee00ebcecef003ad) (_C 23 (-1) (_J 25 (_V 6 0x123011b011a011901110231) (_J 25 (_V 3 0x11a01190111) (_J 16 (_V 21 0x2a5802a9012828d70a901310343a304c40d0e6c29cbb839aafb80a64d8b429804d3310e5c183488396afb80a5413c6643910783790e41943017a8e038a16a2440e1c067028605a8f80e10b51f003b01d9de00eb424d9b03b1) (_V 23 0xb52be0eb010a0d0d02a734340a99bca02a46f280a8c34342a00d0d0a7c686829eb0690a6c0a5ee4399d8b40a604d33103971834880e580afb803951745a40e440a9600390019c0a3c13740838d02db480e3031588838a0687dd0e01d9de003ad)))) (_J 16 (_V 18 0x8e0483ac01393b0eac04a0a35c2a4362d0a60134cc4397060d220e580d7bcc3910130ba0e419c3d94300ec89838aa9600a080534f8380015f700ebc054b003ae1d9de00eb546b82b1) (_V 17 0xafdb03ac2a870aac04a0a35c2a4362d0a60134cc4397060d220e5815f16c391a9600a419c3c04c2e838da9c50a300cab3038a01d4980e00057dc03af1d9de00eb546b82b1))))) (_C 15 (-1) (_V 3 0x1150103022f) (_J 16 (_V 18 0x260e90eb2fad82ab012828d70a9cd8b429804d3310e5c18348839604024f0e44056644390670f51490a2c0e253c38a28d70a2748dc2820124670e00057dc03af01a46e0eb87677803ad) (_J 25 (_V 17 0x581550eb02bfdd83ab0428a35c0a9c187edc399d8b40a604d33103971834880e580d2370390019c0a3c15991038d0203b80e30489e2c38aa35c0a241abc10380057dc00ebdd9de003ad) (_J 25 (_V 3 0x11a01190111) (_V 17 0xde9530eb014a330cc2a7031e9a0e64043b84398181ff50e5c7906a8396036e980e54707a8c391041b130e40080c28f06bfd50e340c928838c0fa9c50e29f0d4289080ac70e025055803ad)))))))))) (_J 15 (_J 26 (_J 39 (_C 14 (-1) (_V 3 0x113010b102d) (_J 25 (_J 14 (_C 0 0 (_C 15 (-1) (_V 3 0x1150103022f) (_C 23 (-1) (_V 5 0x123011b0119012e0230) (_V 17 0x581550eb02e7e683ab0428a35c0a900a960039a057c5b0e6762d0298134cc40e5c60d220396019c0a3c1dae8038d01940a30489e2c38a0752600e01d9de003ad0146b80ec015f7003af))) (_V 19 0x95e610ea808a146b82a451ae0a8d46b829b0152c00e68535de03996c5a0a602699883970c1a440e58057dc0395ce0f0b02aa0e3b28302f51c038a05a8910e24057dc0383125e740eb8ecef003ad)) (_V 21 0x581550eb010a28d702a7a35c0a9946b829e51ae0a728d7029b02a5800e6b62d0298134cc40e5c60d22039602bee00e54067028f1887950eb836346c38ea4f00a30489e2c38a05cfcd0e24086e103831968900e01d9de003ad)) (_J 25 (_V 21 0x16a2443ac52900aa808a146b82a751ae0a98a35c29e28d70a7146b829b0152c00e680d61903996c5a0a602699883970c1a440e58057dc03950b9f9a0e47383c0e305c38d52780a3018af7c38a010dc20e0cecef003ad) (_V 23 0x21f3660eb030a27f502a79fd40a980529003a4014a400e8c9fd42a027f50a7d3fa829e0212090e6c1fc20039a07c4c10e640a287039839e64c0e5d227660396083ca00e5516f67039104d40a3c5a4b2838da4900a30941ce838a13952d0e00058d9a004ad)))) (_C 14 (-1) (_V 3 0x113010b102d) (_J 25 (_C 15 (-1) (_V 3 0x1150103022e) (_C 23 (-1) (_V 19 0x581550eb03a08943aa0428a35c0a9c6976683a31a5d9a0e6c0d237039a33888b0e6762d0298134cc40e5c60d220396a35c0a54067028f01940a30489e2c38a05cfcd0e2410dc203ae7677800eb4d2ecd03af) (_V 17 0x581550eb02e7e683ab0428a35c0a900a960039a057c5b0e6762d0298134cc40e5c60d220396019c0a3c1dae8038d01940a30489e2c38a0752600e0015f7003ae7677800eb4051ae03af))) (_J 25 (_V 17 0x5a8910eb1ed9c2aa022851ae0a9c0691b839a03813b0e65b16829809a6620e5c306910396015f700e542e7e68391ce0f03ddc50e37283018af7c38a010dc20e0cecef003ad) (_V 19 0xb51220eb010a09fd42a77b670a91ed9c2a37b670a6c0b35d439a0296eb0e6762d0298134cc40e5c60d22039602bee00e545cfcd0391019c0a3c1eee2838d01940a30315ef838a06870f0e01d9de003ad))))) (_C 14 (-1) (_V 3 0x113010b102d) (_C 1 (-1) (_V 4 0x12a01290101022e) (_J 39 (_C 15 (-1) (_V 3 0x1150103022f) (_C 9 (-1) (_V 23 0x1485ca0eb00fe1003a90628f50a0a9fd4282a67a850a79ea1429cf50a0a6c0514383981cf3260e5c913b30396f50a0a54c43ca8391026a0a3fdda028c0ef7860e28120f1c389407ef00e20407ef03850d95430e0203f7803b006528c0ebec6cd003ad) (_C 23 (-1) (_J 25 (_V 6 0x123011b011a011901110231) (_J 25 (_V 3 0x11a01190111) (_J 16 (_V 21 0xa9600aa404a0a35c2a404c40d0e8c13103439b0a72ee0e6abee0299362d0a60134cc4397060d220e5abee029504f1990e441e0de4390670f650c05ea380e285a891038705a8910e10b512203b01d9de00eb424d9b03b1) (_V 23 0x21f3660eb030a27f502a79fd40a980529003a4014a400e8c9fd42a027f50a7d3fa829e0212090e6c1f1304399028a1c0e60e79930397489d980e5820f28039545bd9c0e441fc20039004d40a3c3a892838d0895100e30941ce838a13952d0e00058d9a004ad)))) (_J 16 (_V 18 0x8dd103ac013a090eac04a0a35c2a4362d0a60134cc4397060d220e580d6eec3910131880e419c3d94300ecbd038aa9600a080531c0380015f700ebc054b003ae1d9de00eb546b82b1) (_V 17 0xafdb03ac29b90aac04a0a35c2a4362d0a60134cc4397060d220e5815f16c391a9600a419c3c04c62038da9c50a300cab3038a01d4980e00057dc03af1d9de00eb546b82b1))))) (_C 15 (-1) (_V 3 0x1150103022f) (_C 9 (-1) (_V 19 0xa6bbc0eb009da943a903287a850a9e8a1c2980e79930e5c489d983967a850a5464abc439101350a3c04bc28c0752ec0e280a9ff438924b6fc0e2024b6fc3850730bb0e000ca5183af58d9a00eb525b7e03b0) (_C 23 (-1) (_J 16 (_V 21 0xd2370aa404a0a35c2a7053e920e8c14fa4839b0b90cf0e68d8b429804d3310e5c18348839628d70a54183de839107d5270e419c3d943017a8e038a16a2440e1c16a244384010dc20ebc7677803ad0a7d240ec4b512203b0) (_V 19 0x16a2443ac022851ae0a9ded9c2a37b670a6db16829809a6620e5c30691039651ae0a542e7e6839101a46e0e43383c0ad2f838d01a5380e3018af7c38a028a6d0e00086e103af3b3bc00eb7db382b1)) (_J 16 (_V 18 0x8dd103ac013a090eac04a0a35c2a4362d0a60134cc4397060d220e580d6eec3910131880e419c3d94300ecbd038aa9600a080531c0380015f700ebc054b003ae1d9de00eb546b82b1) (_V 17 0xafdb03ac29b90aac04a0a35c2a4362d0a60134cc4397060d220e5815f16c391a9600a419c3c04c62038da9c50a300cab3038a01d4980e00057dc03af1d9de00eb546b82b1))))))))) (_J 26 (_J 39 (_C 14 (-1) (_V 3 0x113010b102d) (_J 25 (_J 14 (_C 0 0 (_C 15 (-1) (_V 3 0x1150103022f) (_C 23 (-1) (_V 5 0x123011b0119012e0230) (_V 17 0x581550eb02e8b483ab0428a35c0a900a960039a057c5b0e6762d0298134cc40e5c60d220396019c0a3c1da1a038d01940a30489e2c38a0752600e01d9de003ad0146b80ec015f7003af))) (_V 19 0x95d930ea808a146b82a451ae0a8d46b829b0152c00e68535de03996c5a0a602699883970c1a440e58057dc0395ce0f0b02aa0e3b28302f51c038a05a95f0e24057dc0383125e740eb8ecef003ad)) (_V 21 0x581550eb010a28d702a7a35c0a9946b829e51ae0a728d7029b02a5800e6b62d0298134cc40e5c60d22039602bee00e54067028f1887950eb8362dfc38ea4f00a30489e2c38a05d1690e24086e103831968900e01d9de003ad)) (_J 25 (_V 21 0x16a57c3ac535e0aa808a146b82a751ae0a98a35c29e28d70a7146b829b0152c00e680d64c83996c5a0a602699883970c1a440e58057dc03950ba2d20e47383c0e26b438d52780a3018ac4438a010dc20e0cecef003ad) (_V 23 0xb52be0eb010a0d0d02a734340a99bca02a46f280a8c34342a00d0d0a7c686829eb0690a6c0a960039a0297b90e6762d0298134cc40e5c60d22039602bee00e545d1690391019c0a3c1e0a0838d35c80a3031588838a0687dd0e01d9de003ad)))) (_C 14 (-1) (_V 3 0x113010b102d) (_J 25 (_C 15 (-1) (_V 3 0x1150103022e) (_C 23 (-1) (_V 19 0x581550eb03a02243aa0428a35c0a9c6976683a31a5d9a0e6c0d237039a33888b0e6762d0298134cc40e5c60d220396a35c0a54067028f01940a30489e2c38a05d1690e2410dc203ae7677800eb4d2ecd03af) (_V 17 0x581550eb02e8b483ab0428a35c0a900a960039a057c5b0e6762d0298134cc40e5c60d220396019c0a3c1da1a038d01940a30489e2c38a0752600e0015f7003ae7677800eb4051ae03af))) (_J 25 (_V 17 0x5a95f0eb1f0d42aa022851ae0a9c0691b839a0382090e65b16829809a6620e5c306910396015f700e542e8b48391ce0f03db5b0e37283018ac4438a010dc20e0cecef003ad) (_V 19 0xb52be0eb010a09c9c2a77c350a91f0d42a37c350a6c0b329c39a0297b90e6762d0298134cc40e5c60d22039602bee00e545d1690391019c0a3c1edad838d01940a3031588838a0687dd0e01d9de003ad))))) (_C 14 (-1) (_V 3 0x113010b102d) (_C 1 (-1) (_V 4 0x12a01290101022e) (_J 39 (_C 15 (-1) (_V 3 0x1150103022f) (_C 9 (-1) (_V 23 0x1485ca0eb00fe1003a90628f50a0a9fd4282a67a850a79ea1429cf50a0a6c0514383981cf3260e5c913b30396f50a0a54c43ca8391026a0a3fdda028c0ef7860e28120f1c389406ba00e20406ba03850d95430e02035d003b006528c0ebec6cd003ad) (_C 23 (-1) (_J 25 (_V 6 0x123011b011a011901110231) (_J 25 (_V 3 0x11a01190111) (_J 16 (_V 21 0x2a5802a9012828d70a901310343a304c40d0e6c29cbb839aafb80a64d8b429804d3310e5c183488396afb80a5413c6643910783790e41943017a8e038a16a2440e1c067028605a8f80e10b51f003b01d9de00eb424d9b03b1) (_V 23 0xb52be0eb010a0d0d02a734340a99bca02a46f280a8c34342a00d0d0a7c686829eb0690a6c0a5ee4399d8b40a604d33103971834880e580afb803951745a40e440a9600390019c0a3c13740838d02db480e3031588838a0687dd0e01d9de003ad)))) (_J 16 (_V 18 0x8e0483ac01393b0eac04a0a35c2a4362d0a60134cc4397060d220e580d7bcc3910130ba0e419c3d94300ec89838aa9600a080534f8380015f700ebc054b003ae1d9de00eb546b82b1) (_V 17 0xafdb03ac2a870aac04a0a35c2a4362d0a60134cc4397060d220e5815f16c391a9600a419c3c04c2e838da9c50a300cab3038a01d4980e00057dc03af1d9de00eb546b82b1))))) (_C 15 (-1) (_V 3 0x1150103022f) (_C 9 (-1) (_V 19 0xa6bbc0eb009da943a903287a850a9e8a1c2980e79930e5c489d983967a850a5464abc439101350a3c04bc28c0752ec0e280a9ff438924ad540e2024ad543850730bb0e000ca5183af58d9a00eb5256aa03b0) (_C 23 (-1) (_J 16 (_V 21 0x348dc2a9012828d70a9c14fa483a3053e920e6c2e433c39a362d0a60134cc4397060d220e58a35c295060f7a0e441f549c390650c05ea380e285a8910387019c0a1816a3e0384010dc20ebc7677803ad0a7d240ec4b51f003b0) (_V 19 0x16a57c3ac022851ae0a9df0d42a37c350a6db16829809a6620e5c30691039651ae0a542e8b4839101a46e0e43383c0acc8838d01a5380e3018ac4438a02899f0e00086e103af3b3bc00eb7e1a82b1)) (_J 16 (_V 18 0x8e0483ac01393b0eac04a0a35c2a4362d0a60134cc4397060d220e580d7bcc3910130ba0e419c3d94300ec89838aa9600a080534f8380015f700ebc054b003ae1d9de00eb546b82b1) (_V 17 0xafdb03ac2a870aac04a0a35c2a4362d0a60134cc4397060d220e5815f16c391a9600a419c3c04c2e838da9c50a300cab3038a01d4980e00057dc03af1d9de00eb546b82b1))))))))))) 45 ⟨⟨⟨⟨⟨rr0,⟨rr10.1,rr10.2⟩⟩,⟨rr11,⟨rr14.1,rr14.2⟩⟩⟩,⟨⟨rr16,⟨rr17.1,rr17.2⟩⟩,⟨rr18,⟨rr2,rr20.1⟩⟩⟩⟩,⟨⟨⟨rr20.2,⟨rr21,rr23⟩⟩,⟨rr25,⟨rr28,rr3⟩⟩⟩,⟨⟨rr30.1,⟨rr30.2,rr31.1⟩⟩,⟨⟨rr31.2,rr32⟩,⟨rr33,rr35⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr36,⟨rr37,rr38⟩⟩,⟨rr39,⟨rr41.1,rr41.2⟩⟩⟩,⟨⟨rr43,⟨rr44.1,rr44.2⟩⟩,⟨rr45.1,⟨rr45.2.1,rr45.2.2⟩⟩⟩⟩,⟨⟨⟨rr46.1,⟨rr46.2,rr47⟩⟩,⟨rr49,⟨rr6,rr7⟩⟩⟩,⟨⟨rr8,⟨rr9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:4*u ≤ z+k-r+w ∧ z+k-r+w ≤ 4*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr19:w ≤ r+i ∨ 2*w+e ≤ r+2*g+2*i ∨ 10*w+4*e ≤ 8*r+8*g+10*i+4 := by clear * - ml;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:g ≤ r := by clear * - far;omega
  have rr25:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have rr27:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - far;omega
  have rr30:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a ∧ 2 ≤ M := by clear * - vm ii iv;omega
  have rr31:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr32:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr33:0 ≤ cr := by clear * - crn;omega
  have rr34:0 ≤ mark := by clear * - markn;omega
  have rr36:0 ≤ out := by clear * - outn;omega
  have rr37:i ≤ e := by clear * - ni gpos;omega
  have rr38:g ≤ 7 ∨ 9 ≤ g ∨ r ≤ 7 ∨ w ≤ r+4+i := by clear * - limit;omega
  have rr39:e ≤ 0 ∨ a ≤ 0 ∨ 1 ≤ i ∨ 1 ≤ v ∨ 1 ≤ cr := by clear * - cre gpos eu ii vn;omega
  have rr43:0 ≤ M+i := by clear * - mn;omega
  have rr44:0 ≤ fer+i := by clear * - ferLo;omega
  have rr45:fer ≤ r := by clear * - ferHi;omega
  have rr46:fer+2*((r-fer)/2) ≤ r ∧ r ≤ fer+2*((r-fer)/2) := by clear * - ferPar er;omega
  have rr47:0 ≤ sy := by clear * - syLo;omega
  have rr48:sy ≤ 1 := by clear * - syHi;omega
  have rr49:a+M ≤ 2*fer+sy ∧ 2*fer+sy ≤ a+M := by clear * - fct;omega
  have rr50:2*((M-w)/2) ≤ M-w ∧ M-w ≤ 2*((M-w)/2)+1 ∧ w+2*((M-w)/2) ≤ ch := by clear * - contact2;omega
  have rr51:2*(((r-fer)/2)/2) ≤ ((r-fer)/2) ∧ ((r-fer)/2) ≤ 2*(((r-fer)/2)/2)+1 := by clear * - contact1;omega
  have rr52:M+w+fer-a-g+2*(((r-fer)/2)/2) ≤ ch ∨ 2*r-e-a ≤ ch := by clear * - contact1;omega
  have rr53:1 ≤ e ∨ 1 ≤ i ∨ a ≤ 1 ∨ 3 ≤ a ∨ 2 ≤ M := by clear * - mev en ii;omega
  have rr54:r ≤ 2 ∨ e ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ i ∧ a ≤ 0 ∨ 2 ≤ M := by clear * - mo gpos eu en ii an;omega
  have rr55:r ≤ 2 ∨ e ≤ 0 ∨ 1 ≤ a ∨ 1 ≤ i ∨ 3 ≤ M := by clear * - mt3 gpos eu en ii an;omega
  have rr56:r ≤ fer ∨ 1 ≤ e ∨ 2*g ≤ r ∨ sy ≤ 0 := by clear * - sy0 gpos en;omega
  have rr57:r ≤ fer ∨ e ≤ 0 ∨ 2*g+i-1 ≤ r ∨ 1 ≤ sy := by clear * - sy1 gpos eu;omega
  have rr58:1+(1000009)*i+(-387640)*b+(-360789)*v+(370936)*k+(121473)*r+(-43360)*e+(-312004)*w+(-101)*g+(44984)*(2*(a/2))+(103)*(4*D)+(121310)*(16*(g/16))+(396578)*cr+(316209)*mark+(13869)*out+(10455)*ch ≤ 0 := by clear * - bad gpos;omega
  exact _go 31 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L ((r-e)/2)))) (_B 4 (_L r) (_B 5 (_L e) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L k) (_L w))) (_B 11 (_B 10 (_L u) (_L D)) (_B 12 (_L (u/2)) (_L g))))) (_B 20 (_B 16 (_B 14 (_L (g/8)) (_B 15 (_L v) (_L M))) (_B 18 (_B 17 (_L (g/16)) (_L (a/2))) (_B 19 (_L cr) (_L mark)))) (_B 23 (_B 21 (_L out) (_B 22 (_L fer) (_L ((r-fer)/2)))) (_B 25 (_B 24 (_L sy) (_L ((M-w)/2))) (_B 26 (_L ch) (_L (((r-fer)/2)/2))))))) (_B 38 (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cq34e_0) (_L _cq34e_1))) (_B 6 (_B 5 (_L (_p _v5)) (_L (_p _v6))) (_B 7 (_L _cq34e_3) (_B 8 (_L _cq34e_4) (_L _cq34e_5))))) (_B 14 (_B 11 (_B 10 (_L _cq34e_6) (_L _cq34e_7)) (_B 12 (_L _cq34e_8) (_B 13 (_L _cq34e_31) (_L (_le _v1 _v0))))) (_B 16 (_B 15 (_L _cq34e_9) (_L _cq34e_10)) (_B 17 (_L _cq34e_11) (_B 18 (_L (_p _v6)) (_L (_le _v6 (_n 0)))))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L (_le _v14 _v4)) (_L (_le _v12 _v3))) (_B 22 (_L _cq34e_32) (_L _cq34e_33))) (_B 25 (_B 24 (_L (_p _v14)) (_L _cq34e_34)) (_B 26 (_L (_le (_m 16 _v16) _v12)) (_B 27 (_L (_le _v12 (_a (_m 16 _v16) (_n 8)))) (_L (_le (_m 2 _v17) _v5)))))) (_B 33 (_B 30 (_B 29 (_L (_le _v5 (_a (_m 2 _v17) (_n 1)))) (_L (_p _v18))) (_B 31 (_L (_p _v19)) (_B 32 (_L (_p _v20)) (_L (_le _v0 _v4))))) (_B 35 (_B 34 (_L _cq34e_12) (_L _cq34e_35)) (_B 36 (_L _cq34e_13) (_B 37 (_L (_p (_a _v15 _v0))) (_L (_p (_a _v21 _v0))))))))) (_B 57 (_B 47 (_B 42 (_B 40 (_B 39 (_L (_le _v21 _v3)) (_L _cq34e_15)) (_B 41 (_L _cq34e_16) (_L (_p _v23)))) (_B 44 (_B 43 (_L (_le _v23 (_n 1))) (_L (_le (_a _v5 _v15) (_a (_m 2 _v21) _v23)))) (_B 45 (_L (_le (_a (_m 2 _v21) _v23) (_a _v5 _v15))) (_B 46 (_L (_p _v4)) (_L (_le (_m 2 _v24) (_s _v15 _v8))))))) (_B 52 (_B 49 (_B 48 (_L (_le (_s _v15 _v8) (_a (_m 2 _v24) (_n 1)))) (_L _cq34e_17)) (_B 50 (_L (_le (_m 2 _v26) _v22)) (_B 51 (_L _cq34e_18) (_L _cq34e_36)))) (_B 54 (_B 53 (_L _cq34e_37) (_L _cq34e_38)) (_B 55 (_L (_al (_le _v3 (_n 2)) (_al (_le _v4 (_n 0)) (_al (_le (_n 1) _v5) (_al (_le (_n 1) _v0) (_le (_n 3) _v15)))))) (_B 56 (_L _cq34e_19) (_L _cq34e_26)))))) (_B 66 (_B 61 (_B 59 (_B 58 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 _v0)) (_m (-387640) _v1)) (_m (-360789) _v14)) (_m 370936 _v7)) (_m 121473 _v3)) (_m (-43360) _v4)) (_m (-312004) _v8)) (_m (-101) _v12)) (_m 44984 (_m 2 _v17))) (_m 103 (_m 4 _v10))) (_m 121310 (_m 16 _v16))) (_m 396578 _v18)) (_m 316209 _v19)) (_m 13869 _v20)) (_m 10455 _v25)) (_n 0))) (_L _cq34e_2)) (_B 60 (_L _cq34e_14) (_L _0))) (_B 63 (_B 62 (_L _0) (_L _0)) (_B 64 (_L _0) (_B 65 (_L _0) (_L _0))))) (_B 71 (_B 68 (_B 67 (_L _0) (_L _0)) (_B 69 (_L _0) (_B 70 (_L _0) (_L _0)))) (_B 73 (_B 72 (_L _0) (_L _0)) (_B 74 (_L _0) (_B 75 (_L _0) (_L _0)))))))) (_C 13 1 (_C 2 3 (_V 5 0x13a0114010e0102023d) (_C 4 0 (_C 9 2 (_J 51 (_J 21 (_C 17 (-1) (_V 3 0x11c01040240) (_C 24 (-5) (_J 22 (_J 55 (_V 21 0x2d47c0eec04e4057dc03b728d70ac005d2003afafb80ab2bee02a9c4c80a913e802a0362d0a7c134cc439e060d220e76bee029c01d9de0e6817426c3970339f10e580765e438e0315bc0e3406702880297520f07e4002be) (_J 55 (_Z 62 55) (_J 55 (_V 21 0x5a8f80eec08e54bdc2b751ae0acd46b82b228d70aa0a35c2a551ae0a91b16829f09a6620e7830691039d51ae0a700ecef039a0ba1360e5c0e2b883960407320e3818ade038d03380a200d632c380021b840f00054b003be) (_C 2 4 (_V 8 0x12f01240220011601020241033e0242) (_V 23 0xb51f00eec10e4a35c2b7a35c0ace8d702b228d70aad46b82a8cc330a9362d029f134cc40e7860d22039d7a850a701d9de039a17426c0e5c1c571039606c2880e38315bc038d06700a2297b828306da6d0e001222d83c001ff920ef8052f703c2))))) (_J 55 (_V 25 0xda66a0eec08e457d6ec3b751ae0acd46b82b20a94c40ebc2b99c83ac0ae6720ea4a35c2a80a6eac0e81b16829f09a6620e7830691039d015f700e700ecef039a2b96fe0e5c2762c03c21712a40e380ce02880ffae40e1c3feb9038501d1fa0e0454a6203c13feb900efc2f05b03be) (_J 55 (_Z 62 55) (_J 55 (_V 24 0x33b44c3bb043906c9c70ede8d702b3a35c0ac8a35c2ab28d70aa946b82a8cc330a9362d029f134cc40e7860d22039d02bee00e701d9de039a1daef80e5c09116c3960fcd600e382aef3438d06700a200cd9183870336460e142ae7ac3800cd9180efc0a96003be) (_C 22 3 (_J 52 (_Z 62 52) (_J 52 (_V 3 0x1340120013e) (_J 52 (_V 10 0x234012f012c0129022801160314010e02410443) (_J 52 (_C 2 4 (_V 13 0x13b0334032004170342060e0207020505020101083f083e0a44) (_C 17 2 (_V 14 0x12f032d012c01290228021c0116021003030241103c044506440443) (_V 25 0xa94930eec0ce5ea142b37a850ac9ea142ac7a850aa405be3c3a8a2870a7c39e64c39e1227660e7416366839a19ce4d0e5fd4282c206fbfa0e381ca85438d04d40a2010b8f8387042e3e0e14076f2838306df0d0e0042e3e03bf20560af81079403c503b7940f100992643c3))) (_C 2 4 (_V 13 0x13b0334032f0320041702070205020201010641083f053e0444) (_C 17 2 (_V 14 0x12f032d012c01290228021c0116021003030241103c044506440443) (_V 25 0x2986190eec30e5ea142b70264990ed007a8503b301ea140ec9ea142abf50a0aa00a287039f39e64c0e7922766039d1636680e699021a0397016f8f0f085c9ad838e1d74870e344d402880f20920e1c3c824838506a2f50e0c7452683803c82480efc05362c3be1079400f143517a83c4))))))) (_V 24 0xb51f03bb0139028a390edca35c2b328d70ac8052ea43af028a390eac13ae6c3a703feb90e913e802a0362d0a7c134cc439e060d220e76bee029c01d9de0e6817426c39703111a0e5811c6483900315bc0e3406702880297520f07e4002be238c900ef02800343c3)))))) (_C 26 1 (_J 22 (_V 22 0x16a3e03bb023951ae0acc07a8503b251ae0ab146b82a9f50a0aa1b16829f09a6620e7830691039da35c0a700ecef039a0ba1360e5c1069dc3968f950a541201b838e062b780e340ce02880343bb0e0005e0a03c00152c00ef80cc3303c2) (_C 9 1 (_V 24 0x2a524c3bb03397a850acc0b7c783b27a850ab1ea142a9016f8f0ea28a1c29f0e79930e78489d9839d058d9a0e68673934397f50a0b0c076f2839408d7c40e381ca85438d04d40a2010b8f8387042e3e0e141b7c34380041e500f0007f0803be10b8f80f101324c83c2) (_J 55 (_C 11 0 (_V 3 0x10b02450144) (_C 24 0 (_V 26 0x3699a83bb023915f5bb0edd46b82b351ae0ac82a53103af0ae6720eb02b99c83a928d70aa029bab03a06c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e68ae5bf839709d8b00f0c5c4a9038e03380a243feb903870ffae40e140747e83813feec80efc2f05b03be1529880f1819c02c5) (_C 26 (-1) (_V 4 0x232012801260447) (_C 7 5 (_V 11 0x13b0320041701140112010e01060101033e03480444) (_V 24 0x57ff03bb013928d70adca35c2b328d70ab8d8b429f04d3310e7818348839dafb80a7007677839a86e10a580594293a2e00a381228f038d019c0a240a28e4387028a390e141a60643800a2a800efeab142be0573390f2146b82c751ae0b180ce02c5))))) (_J 55 (_Z 62 55) (_J 55 (_V 25 0xca9020eec10e41d47a43b7a35c0ace8d702b2cc330ab8a35c2ab28d70aa946b82a8d8b40a7c4d331039e1834880e740afb8039c0767780e68727ad039702445b0e5843769038e0affde0e3419c028802ae240e1c0ab8903850c0e400e000661983c10ab8900efc0a96003be) (_C 17 0 (_V 25 0x13928d70acfd4282b228d70ab0a35c2a97a850aa0d8b429f04d3310e7818348839d0a94930e7007677839a0a42e50e5849038c3940581550e4c16a3e039294450a4017a8e038d019c0a2016a3e03860958110e0018aad43be04a2280ef04f26d83c516a3e00f100661983c2) (_C 22 2 (_C 11 0 (_V 3 0x10b02470144) (_C 24 (-4) (_V 26 0x1b4cd43bb013928d70acca35c2b2054a620ebc15cce43ac0573390ea42c3d243a80537560e80d8b429f04d3310e7818348839dafb80a7007677839a15cb7f0e5c13b1603c30b89520e38067028907fd720e1c1ff5c8385e8fd0a047fdd903bf05e0b60ef82a53103c803380b1c57d6ec3c6) (_C 26 0 (_C 24 (-2) (_V 26 0x1b4cd43bb013928d70acc587a483b2054a620ebc15cce43ac0573390ea42c3d243a80537560e80d8b429f04d3310e7818348839dafb80a7007677839a15cb7f0e5c13b1603c30b89520e38067028907fd720e1c1ff5c8385e8fd0a047fdd903bf05e0b60ef82a53103ca2beb760f240ce02c7) (_C 7 5 (_V 11 0x13b0320041701140112010e01060101033e034b0444) (_V 26 0x155c643bb043928d70ade8d702b3a35c0acb30cc2ae28d70aad46b82a8d8b40a7c4d331039e1834880e740afb8039c0767780e6809116c396a8f00a4c08e74838e1251c70e3419c02890a000d0e1c2800343851ab2120e00a01a903bf034e700ef857d6ec3cb0198660f2833802c7))) (_C 7 5 (_V 11 0x13b0320041701140112010e01060101033e034a0444) (_V 25 0x297210eec08e4a35c2b751ae0acdea142ae28d70aadb16829f09a6620e7830691039d015f700e700ecef039a0136990e5a9898293f4120a3824f53c38d03380a2413ae6c38704eb9b0e1436078038013b1a40efc07e3983be0b0f490f2a8d702c9f50a0b2019c02c7))))) (_V 26 0x8e4290b943b751ae0acd46b82b20a94930eb8290b943ab14341c0e9db16829f09a6620e7830691039d03b3bc0e6827c4dc39604c40d0e502c0aa83930b51f00e482ef4743900bd4700e340ce02880b51f00e184ac0883801529260f043155a83be5de8e80ef0a2e7983c602bee00f14b51f003c4)))))))) (_J 55 (_V 4 0x137023101270442) (_J 55 (_Z 62 55) (_J 55 (_V 25 0x283f610eec30e42a7fd03b701ea140ecc07a8503b20264990eb9ea142ab7a850aabd4282a8028a1c0e7ce7993039e489d980e7405be3c39c1636680e697bb6203972987800e387aecfc38d13500a20324c883870c93220e147e882838004c9320f043668883c0324c880efc1fc2003be) (_J 22 (_V 23 0x2d47c0eec04e4a35c2b728d70acd46b82b113c70ab8a35c2ab28d70a9cf79c2a4362d0a7c134cc439e060d220e7407677839a05d09b0e5c06c6a839601b0a20e380c56f038d019c0a2006fe20380278e0b04057dc03c0a9600afbd4282c2) (_V 23 0x5a8f80eec08e40715c43b751ae0acc19c9a03b102171f0eb80715c43ab0339340e9db16829f09a6620e7830691039d03b3bc0e682e84d83970173c30e5807be4439402694f0e3818ade038d03380a201d78c8380042e3e0f040afb803c00152c00ef83620b03c2)))))))) (_V 23 0x1485ca0eec18e7d4282b3f50a0ac9ea142a87a850a97d4282a401450e0e7c73cc9839e244ecc0e7410794039c0b1b340e68c43ca83970483c70e544cad6838e0ef7860e3426a02880715c40e1c1c57103850329460e102445f03801c57100efc0fe1003be)) (_J 22 (_V 17 0x2d47c0eec04e4a35c2b3362d0a7c134cc439e060d220e76bee029c01d9de0e6817426c39701ee480e58f79c2940217600e380c56f038d019c0a221b8428401c0d10e0348dc2be) (_C 17 (-1) (_V 3 0x11c01040241) (_C 9 1 (_V 19 0xa94930eec0ce5ea142b3a2870a7c39e64c39e1227660e7416366839a19ce4d0e5dea142c001dbca0e502174fc38e072a150e341350288042e3e0e1c10b8f838506df0d0e001079403c10276a50ef842e3e03c2) (_C 11 0 (_V 3 0x10b02430142) (_C 7 5 (_V 11 0x13b0320041701140112010e01060101033e03440442) (_V 20 0x6234c3bb013928d70accd8b429f04d3310e7818348839dafb80a7007677839aa1f70a5e1b84296cbb70a3811859438d019c0a240acc4038702b3100e141919ac3800acddc0eff48dc2be054a620f100ce02c3))))))) (_J 51 (_J 22 (_V 23 0x556010eec08e546b82b351ae0ac8a35c2a828d70a9546b82a46c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e682955683970483c70e5a97b82920361440e3819f9bc38d03380a2297b8286010dc20e100c17503800297b80efc054b003be) (_J 55 (_J 33 (_Z 14 33) (_J 33 (_V 3 0x1210110083c) (_J 33 (_V 3 0x1210114010e) (_V 24 0xc46983bb0239cc330add46b82b351ae0ac946b82ac51ae0aa4a35c2a80a94c40e85b16829f09a6620e7830691039d015f700e700ecef039a0143ee0e5ef050296052ea40e4807a47038e08c2ca0e340ce0288052ea40e1807e04838014ba900efc054b003be)))) (_J 55 (_Z 62 55) (_J 55 (_J 12 (_V 24 0x188d303bb0439a35c0ace8d702b228d70aaca35c2aa51ae0aa330cc2a4d8b40a7c4d331039e1834880e740afb8039c0767780e680a1f7039702445b0e582975203920239d20e3846165038d145d550e3019c02880a5d480e180fc0903802975200efc0a96003be) (_J 12 (_V 24 0x14198c3bb04390abd1f0ede8d702b3a35c0ac81d23003ad28d70aaca35c2aa51ae0aa330cc2a4d8b40a7c4d331039e1834880e740afb8039c0767780e6809116c39601ebc80e4c325c6839212a27d0e342f682038c06700a20325c6838602d33b0e00c971a03bf) (_V 22 0x1c4cd803bb28393d753a0edc1986603b30661980ec80661983ab0198660ea80cc3303a807f9fe0e9021dc2039fc0ffa80e7bc8354039d1b74c00e71282ac039ae898380e5c5aae383966aa1600e39ed958038d04d1690e3101802885b33d00e001cc5703be))) (_J 33 (_Z 14 33) (_J 33 (_V 3 0x1210110083c) (_J 33 (_V 3 0x1210114010e) (_C 2 5 (_V 25 0x43928d70ade8d702b3a35c0ac8a35c2ab51ae0aa330cc2a426c7390e8408cca03a0d8b40a7c4d331039e1834880e740afb8039c0767780e6809116c3961605540e4c5a8f803920239d20e385ea38038d06700a205a8f8038606234c0e096a3e003bf2101480ef8311a603c1) (_C 17 5 (_V 26 0x10e4a35c2b7a35c0ace8d702b22ec0520eb4a35c2ab51ae0aa330cc2a4d8b40a7c4d331039e1834880e74a6186439c0767780e68a42e503961605540e4c5a8f803924b54a00e405ea38038d06700a205a8f80386476b260e0c9250443805a8f800efc096a94004bc4d8e720f0a3b59303c1) (_V 22 0x2d47c03bb043928d70ade8d702b3a35c0ac8a35c2ab51ae0aa330cc2a40768bb0e8762d029f134cc40e7860d22039d278e0a701d9de039a17426c0e5d4bdc2c00768760e38315bc038d06700a201a1dd838002a5800ef814ba903c2)))))))))) (_J 22 (_V 19 0x296950eec04e4a35c2b3362d0a7c134cc439e060d220e76bee029c01d9de0e681363fc39702a7fd0e59ef3829201d9790e380d4e8c38d019c0a21ef3828686e10a10060ba838001ef380eff48dc2be) (_J 33 (_Z 14 33) (_J 33 (_V 3 0x1210110083c) (_J 33 (_V 3 0x1210114010e) (_V 19 0x188d30eec04e4a35c2b3054a620e84d8b429f04d3310e7818348839dafb80a7007677839aa1f70a5e1b842960297520e4b2edc28e0461650e3406702880297520e1bf0242800a5d480eff48dc2be))))))) (_C 9 2 (_J 51 (_J 56 (_J 22 (_V 23 0x5a8f80eecce582ba0239cc330ae146b82b351ae0ac946b82ac51ae0aa4a35c2a86c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e682e84d8397038ae20e580d851038e062b780e340ce0288bc140a10047ca838303d3500e0008f9503bd) (_J 34 (_Z 62 34) (_J 34 (_V 24 0x16a3e03bb0239cc330ae146b82b351ae0ac946b82ac51ae0aa4a35c2a802cece0e89b16829f09a6620e7830691039d015f700e700ecef039a0ba1360e5c0e2b8839603b4800e4018ade038d03380a2020d3b8383075e320e001b88b83be1069dc0ef47690003bc) (_J 34 (_V 25 0x698920eec08e730cc2b851ae0acd46b82b251ae0ab146b82a928d70aa015fbf83a26c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e683d7e78397bc140a5807a47038e053bde0e340ce028801df340e1c077cd03850386ec0e0c1df3403bf02342c0ef81c37603bd) (_J 34 (_V 25 0x698920eec08e730cc2b851ae0acd46b82b251ae0ab146b82a928d70aa03d7e783a26c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e6af05029601e91c0e3814ef7838d03380a20077cd038701df340e140e1bb0383057efe0e001df3403bf02342c0ef81c37603bd) (_V 25 0x698920eec08e730cc2b851ae0acd46b82b251ae0ab146b82a928d70aa03069103a26c5a0a7c26998839e015f700e700ecef039a0f5f9e0e5ef05029601e91c0e3814ef7838d03380a20077cd038701df340e140e1bb0383057efe0e001df3403bf02342c0ef81c37603bd)))))) (_J 56 (_Z 62 56) (_J 56 (_J 53 (_V 4 0x1380135020e0100) (_J 53 (_Z 62 53) (_J 53 (_V 24 0xa42e503bb07f0800ee830e4241e383b806cd110ed407a8503b301ea140ec9ea142ab7a850aabd4282a80264990e900a287039f39e64c0e7922766039d083ca00e7058d9a039a621e540e5c995ad038e1def0c0e344d402880e2b880e1c38ae2038524ac990e00e2b8803bf) (_J 53 (_V 23 0x1485ca0eec0fe1003ba06390483c70ee04864283b5f50a0acfd4282b27a850aa1ea142a5f50a0a9005143839f1cf3260e78913b3039d041e500e702c6cd039a310f2a0e5c4cad6838e0ef7860e3426a02880715c40e1c1c57103850329460e10715c403bf) (_J 54 (_V 4 0x1380136020e0100) (_J 54 (_Z 62 54) (_J 54 (_J 34 (_Z 62 34) (_J 34 (_Z 34 54) (_J 34 (_V 24 0xa42e503bb07f0800ee830e4241e383b806cd110ed80992643b501ea140ecc07a8503b27a850aadea142aaf50a0aa09c44c83a2028a1c0e7ce7993039e489d980e7420f28039c1636680e698879503972656b40e3877bc3038d13500a2038ae203870e2b880e14e2b8803bf) (_J 34 (_V 24 0xa42e503bb07f0800ee830e4241e383b806cd110ed80992643b501ea140ecc07a8503b27a850aadea142aaf50a0aa18879503a2028a1c0e7ce7993039e489d980e7420f28039c1636680e68995ad038e1def0c0e344d402880e2b880e1c38ae203852711320e00e2b8803bf) (_V 24 0xa42e503bb07f0800ee830e4241e383b806cd110ed80992643b501ea140ecc07a8503b27a850aadea142aaf50a0aa12276603a2028a1c0e7ce7993039e083ca00e7058d9a039a621e540e5c995ad038e1def0c0e344d402880e2b880e1c38ae203852711320e00e2b8803bf))))) (_J 54 (_V 24 0xa42e503bb07f0800ee830e4241e383b82711320ed80992643b501ea140ecc07a8503b27a850aadea142aaf50a0aa00a287039f39e64c0e7922766039d083ca00e7058d9a039a621e540e5c995ad038e1def0c0e344d402880e2b880e1c38ae2038506cd110e10e2b8803bf) (_J 22 (_V 22 0x2d47c03bb02a5800ee810e697b82b8cc330ada8d702b3a35c0ac8a35c2ab28d70aa946b82a8d8b40a7c4d331039e1834880e740afb8039c0767780e685d09b03970715c40e5820399038e0c56f00e3419c028802445b0e10213238380) (_V 24 0x33b44c3bb02a5800ee810e41b271c3b8cc330ada8d702b3a35c0ac8a35c2ab28d70aa946b82a8d8b40a7c4d331039e1834880e740afb8039c0767780e6876bbe039702445b0e583f358038e0abbcd0e3419c02880336460e1c0cd918385124fe50e003364603bf)))))))))) (_J 22 (_J 34 (_Z 62 34) (_J 34 (_J 53 (_V 3 0x1350114010e) (_J 53 (_Z 62 53) (_J 53 (_Z 34 53) (_J 53 (_V 22 0x16a3e03bbffc90ae808e40d632c3b551ae0acd46b82b228d70aa0a35c2a551ae0a91b16829f09a6620e7830691039d015f700e700ecef039a0ba1360e5c0e2b883960361440e3818ade038d03380a2004370838452f70a0e97b82bd) (_J 54 (_V 3 0x1360114010e) (_J 54 (_Z 62 54) (_J 54 (_Z 34 54) (_J 54 (_V 23 0xb51f00eec07fe483ba043907a6a00edb30cc2b5a35c0ace8d702b228d70aaca35c2aa51ae0aa362d029f134cc40e7860d22039d02bee00e701d9de039a17426c0e5c1c571039606c2880e38315bc038d06700a2009116c384a5ee0a0c052f703bd) (_C 17 (-1) (_V 3 0x11c01040240) (_C 9 1 (_V 25 0x290b940eec30e40992643b601ea140ecc07a8503b27a850aadea142aaf50a0aa005be3c3a2028a1c0e7ce7993039e489d980e7458d9a039a621e540e5c511e6038e1def0c0e344d402880e2b880e1c38ae2038509078e0e0c78269038001170e0ef8483c703bd38ae200f0441e5003c0) (_V 24 0x2ab0083bb02a5800ee810e730cc2b6a35c0ace8d702b228d70aaca35c2aa51ae0aa1ea142a2d8b40a7c4d331039e1834880e741d9de039a14aab40e5c241e38396014bdc0e481b0a2038e0cfcde0e3419c0288014bdc0e181c02c8380052f700f0415f7003c0))))))))))) (_J 34 (_V 22 0x16a3e03bbffc90ae808e546b82b351ae0ac8a35c2a828d70a9546b82a40358cb0e89b16829f09a6620e7830691039d015f700e700ecef039a0ba1360e5c0e2b883960361440e3818ade038d03380a2004370838452f70a0e97b82bd) (_J 34 (_V 23 0x5a8f80eefff242ba023951ae0ae146b82b351ae0ac946b82ac28d70aa330cc2a50ba1360e89b16829f09a6620e7830691039d015f700e700ecef039a038ae20e580d851038e062b780e340ce0288bc140a114bdc28303071d0e0297b82bd) (_V 23 0x5a8f80eefff242ba023951ae0ae146b82b351ae0ac946b82ac28d70aa330cc2a50c1a440e89b16829f09a6620e78057dc039c03b3bc0e682e84d8397038ae20e580d851038e062b780e340ce0288bc140a114bdc28303071d0e0297b82bd))))) (_J 34 (_Z 62 34) (_J 34 (_V 24 0x16a3e03bb023951ae0ae146b82b351ae0ac946b82ac28d70aa330cc2a502cece0e89b16829f09a6620e7830691039d015f700e700ecef039a0ba1360e5c0e2b8839603b4800e4018ade038d03380a201da2ec3830691ff0e001857ec3be0ed1760ef47690003bc) (_J 34 (_C 17 1 (_V 24 0x2d47c03bb0439a35c0ace8d702b228d70aaca35c2aa51ae0aa330cc2a40df0310e8b62d029f134cc40e7860d22039d0790490e701d9de039a17426c0e5c1c57103960769000e40315bc038d06700a203b45d83830c2bf60ef8768bb03bd3b48000ef0268b483c1) (_C 22 3 (_V 25 0xa42e50eec0ce5ea142b87a850acdea142b27a850ab005be3c3a80782690e8a8a1c29f0e79930e78489d9839df50a0a7016366839a1887950e5c14479838e077bc30e341350288038ae20e1c0e2b883850374300e0c38ae203bf0178100ef81ba1803bd0264990f0808d0f03c1) (_V 23 0x5a8f80eec054b003ba023951ae0acd46b82b203c8c90eac0f23243aa073fe40e9c1069dc3a40343bb0e89b16829f09a6620e7830691039d13c70a700ecef039a0ba1360e5c0e2b8839603b4800e4018ade038d03380a207690003bc0ed1760f080a5d483c1))) (_J 34 (_V 25 0xced130eec10e68d702b3a35c0ac8a35c2ab28d70aa946b82a8cc330a9076bbe03a2d8b40a7c4d331039e1834880e740afb8039c0767780e6809116c3960239d20e382aef3438d06700a200cd9183870336460e141b271c3830ab9eb0e003364603bf0424470ef8364e383bd) (_V 25 0xced130eec10e68d702b3a35c0ac8a35c2ab28d70aa946b82a8cc330a9060d2203a2d8b40a7c4d331039e02bee00e701d9de039a1daef80e5c09116c3960239d20e382aef3438d06700a200cd9183870336460e141b271c3830ab9eb0e003364603bf0424470ef8364e383bd))))))))) (_J 22 (_V 18 0xb51f03bb94500ae804e4a35c2b3362d0a7c134cc439e060d220e76bee029c01d9de0e6817426c39701ee480e580765e438e0315bc0e34067028886e10a10f79c28301c0d10e01ef382bd) (_J 34 (_Z 62 34) (_J 34 (_V 19 0x2d47c0eec04e4a35c2b30167670e88d8b429f04d3310e7818348839dafb80a7007677839a05d09b0e5c07b9203960203170e400c56f038d019c0a201069dc38303af190e000d21003be0834ee0ef44062e03bc) (_J 34 (_V 20 0xd31243bb013928d70acc0afdfc3a2362d0a7c134cc439e060d220e76bee029c01d9de0e681ebf3c39786e10a5b2edc28e029def0e340670288ef9a0a1fbe6828501c3760e0c0ef9a03bff13f0af80e1bb03bd) (_J 34 (_V 20 0xd31243bb013928d70acc1ebf3c3a2362d0a7c134cc439e060d220e76bee029c01d9de0e6a1b84296cbb70a380a77bc38d019c0a23be68287ef9a0a14070dd838302bf7f0e000ef9a03bff13f0af80e1bb03bd) (_V 20 0xd31243bb013928d70acc1834883a2362d0a7c134cc439eafb80a7007677839a07afcf0e5e1b84296cbb70a380a77bc38d019c0a23be68287ef9a0a14070dd838302bf7f0e000ef9a03bff13f0af80e1bb03bd))))))) (_J 51 (_J 22 (_V 23 0x556010eec054b003ba023951ae0acd46b82b228d70aa0a35c2a551ae0a91b16829f09a6620e7830691039d015f700e700ecef039a0a555a0e5c120f1c396a5ee0a480d851038e067e6f0e340ce0288a5ee0a180437083840305d40e000a5ee03bf) (_J 33 (_Z 14 33) (_J 33 (_V 3 0x1210110083c) (_J 33 (_V 4 0x1210103013e023d) (_J 24 (_C 2 4 (_V 25 0x8c8cc0ee810e68d702b3a35c0ac8a35c2ab28d70aa946b82a8cc330a9008cca03a326c7390e8762d029f134cc40e7860d22039d02bee00e701d9de039a13d22c0e6009116c39616a3e00e4808e74838e17a8e00e3419c028816a3e00e18188d303825a8f800efc311a603c1) (_C 17 4 (_V 26 0x10e68d702b3a35c0ac8a35c2ab28d70aa946b82a8cc330a9362d029f134cc40e7860d22039d2986190e701d9de039a1605540e60a42e5039616a3e00e492d528039017a8e00e3419c028816a3e00e191dac983832494110e016a3e003bf44c5a60ef8096a94004bc4d8e720f0a3b59303c1) (_C 22 3 (_J 56 (_V 24 0xc46983bb0152c00ee808e730cc2b851ae0acd46b82b251ae0ab146b82a928d70aa02a53103a16c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e68050fb8397bc140a5814ba9039201e91c0e38230b2838d03380a2014ba9038601f8120e0052ea403bf) (_J 56 (_Z 62 56) (_J 56 (_V 21 0x2d47c0eeea5802ba0139014ba90ee0a35c2b328d70ac8a35c2a828d70a9004fa403a1362d0a7c134cc439e060d220e76bee029c01d9de0e6817426c39786e10a580ce8c838e0315bc0e34067028803935b0e00a35c2c3) (_J 34 (_Z 62 34) (_J 34 (_V 3 0x122011b0242) (_J 34 (_V 22 0x16a3e03bb0152c00ee808e546b82b851ae0acd46b82b251ae0ab3d4282a80343bb0e881069dc3a16c5a0a7c26998839e0c1a440e744f1c29c03b3bc0e682e84d83978f950b001201b838e062b780e340ce02880198660f0c0a5d483c2) (_J 34 (_Z 24 34) (_V 24 0x9139c3bba9600ae804e4a35c2b828d70acca35c2b228d70ab1ea142a8060d220e880dd0c03a1362d0a7c134cc439e51ae0a7007677839a0392470e5c047ca839201b0a20e380e954438d019c0a20047ca8386015a130e0011f2a03bfcc330b0ef0502c2)))))))) (_V 25 0x188d30eeea5802ba013928d70acca35c2b205218b0eac14862c3aa0a1a3f0e9c1529883a4362d0a7c134cc439e060d220e76bee029c01d9de0e6a87dc29705a86c0e580a5d4839209a0360e4011859438d019c0a200a5d48386fc090a002975203bf4d01b00ef05175543c3)))) (_V 25 0x2a5800ee810e68d702b3a35c0ac8a35c2ab28d70aa946b82a81605540e8f62d029f134cc40e7860d22039d02bee00e701d9de039acc330b089b1ce4398290b940e591dac9839416a3e00e480fa5e839017a8e00e3419c028816a3e00e18ed96603805a8f800efc7d2f403bc)))))) (_J 22 (_V 19 0x296950eef48dc2ba013928d70accd8b429f04d3310e7818348839dafb80a7007677839a04d8ff0e5c0a9ff43967bce0a480765e438e0353a30e3406702887bce0a1a1b842840182ea0e0007bce03bf) (_J 33 (_Z 14 33) (_J 33 (_V 3 0x1210110083c) (_J 33 (_V 4 0x1210103013e023d) (_J 34 (_Z 62 34) (_J 34 (_V 20 0x194e303ba013928d70acc27936c3a2362d0a7c134cc439e060d220e76bee029c01d9de0e6829aef03961240e30e5016055439305a8f80e4af47029005ea380e34067028805a8f80e1825604438016a3e00efc17a3803bc) (_J 34 (_V 19 0x188d30eef48dc2ba013928d70acff0242a2054a620e84d8b429f04d3310e7818348839dafb80a7007677839aa1f70a5e1b842960297520e4b2edc28e0461650e3406702880297520e182975203bf) (_J 34 (_V 18 0xb51f03bb013928d70acc17426c3a20167670e84d8b429f04d3310e7818348839dafb80a7007677839a86e10a5b2edc28e0315bc0e340670288014ba90e0c091ec838079720af80a5d483bd) (_V 19 0x188d30eef48dc2ba013928d70acc1834883a2054a620e84d8b429f04d3310e7abee029c01d9de0e6a87dc29786e10a580a5d48392cbb70a3811859438d019c0a200a5d48386fc090a002975203bf))))))))))))) (_C 9 2 (_V 22 0x29aef03bb01fc200ee80ce5ea142b07a850abdea142a4a2870a7c39e64c39e1227660e74083ca039c058d9a0e6864abc439701b2f30e501cfd7838f0752ec0e34135028803dc900e1c0f7240385020f280e101ad8d83800f72400ef4e7ebc03bc) (_J 51 (_J 22 (_V 24 0x1558043bb0152c00ee808e546b82b351ae0ac8a35c2a828d70a9546b82a46c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e682955683970483c70e5a97b82920361440e3c19f9bc38d03380a2297b8286010dc20e100c17503800297b80ef46c28803bc) (_J 12 (_V 25 0x6234c0eec0a96003ba0439a35c0ace8d702b228d70aaca35c2aa51ae0aa330cc2a4d8b40a7c4d331039e1834880e740afb8039c0767780e680a1f7039702445b0e582975203920239d20e3c46165038d145d550e3019c02880a5d480e180fc0903802975200ef4473a403bc) (_J 12 (_V 23 0x16a3e00eede65c2ba08390146b80ecc051ae03b251ae0aad46b82aaa35c0aa00661983a401b1680e7c9a662039e3069100e7415f70039c0ecef00e68ba13603970488b60e583cbac439409ff830e3c62b78038d04d1690e303380288123d900e013ff0603bc) (_V 23 0x7133600eec1cc5703ba28390661980ecc1986603b20198660eac0661983aa0330cc0ea01fe7f83a40877080e7f03fea039ef20d500e746dd30039c4a0ab00e6ba260e039716ab8e0e58f5d4e83942d2c260e3ded958038d04d1690e3101802885b33d00e0005a584c04bc)))) (_J 22 (_V 20 0xa5a543bbd2370ae804e4a35c2b3362d0a7c134cc439e060d220e76bee029c01d9de0e681363fc39702a7fd0e59ef3829201d9790e3c0d4e8c38d019c0a21ef3828686e10a10060ba838001ef380ef43b2f203bc) (_J 12 (_V 20 0x6234c3bbd2370ae804e4a35c2b3362d0a7c134cc439e060d220e76bee029c01d9de0e6a87dc29786e10a580a5d48392cbb70a3c11859438d054a620e3006702880297520e1bf0242800a5d480ef41976e03bc) (_J 12 (_V 18 0x16a3e03bb3d070ae808e546b82b36c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e682e84d8397010dc20e580ffae439402c7590e3c18ade038d0167670e300ce0288048f640e0058eb203bc) (_V 18 0x7133603bb02988a0ee828e40661983b3021dc20e7cc0ffa839e3c83540e741b74c039c1282ac0e68e898383970544ca0e583f0da03940c7d560e3c7b656038d0167670e30406028816ccf40e018faac03bc))))))) 60 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr10.1,rr10.2⟩⟩,⟨⟨rr11,rr12⟩,⟨rr14.1,⟨rr14.2,rr15⟩⟩⟩⟩,⟨⟨⟨rr16,rr17.1⟩,⟨rr17.2,⟨rr19,rr2⟩⟩⟩,⟨⟨rr20,rr21.1⟩,⟨rr21.2,⟨rr22.1,rr22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr23,rr24⟩,⟨rr25,rr27⟩⟩,⟨⟨rr3,rr30⟩,⟨rr31.1,⟨rr31.2,rr32.1⟩⟩⟩⟩,⟨⟨⟨rr32.2,rr33⟩,⟨rr34,⟨rr36,rr37⟩⟩⟩,⟨⟨rr38,rr39⟩,⟨rr4,⟨rr43,rr44⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr45,rr46.1⟩,⟨rr46.2,rr47⟩⟩,⟨⟨rr48,rr49.1⟩,⟨rr49.2,⟨rr5,rr50.1⟩⟩⟩⟩,⟨⟨⟨rr50.2.1,rr50.2.2⟩,⟨rr51.1,⟨rr51.2,rr52⟩⟩⟩,⟨⟨rr53,rr54⟩,⟨rr55,⟨rr56,rr57⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr58,rr6⟩,⟨rr9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr26:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n := by clear * - near;omega
  have rr27:a+2*g-w-r ≤ 4*n ∨ 2*g-r-i ≤ 8*n := by clear * - near;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr32:0 ≤ cr := by clear * - crn;omega
  have rr33:0 ≤ mark := by clear * - markn;omega
  have rr35:0 ≤ out := by clear * - outn;omega
  have rr36:2*(n/2) ≤ n ∧ n ≤ 2*(n/2)+1 ∧ 2*(n/2) ≤ D := by clear * - near;omega
  have rr37:i ≤ e := by clear * - ni gpos;omega
  have rr39:e ≤ 0 ∨ a ≤ 0 ∨ 1 ≤ i ∨ 1 ≤ v ∨ 1 ≤ cr := by clear * - cre gpos eu ii vn;omega
  have rr43:0 ≤ M+i := by clear * - mn;omega
  have rr44:0 ≤ fer+i := by clear * - ferLo;omega
  have rr46:fer+2*((r-fer)/2) ≤ r ∧ r ≤ fer+2*((r-fer)/2) := by clear * - ferPar er;omega
  have rr47:0 ≤ sy := by clear * - syLo;omega
  have rr49:a+M ≤ 2*fer+sy ∧ 2*fer+sy ≤ a+M := by clear * - fct;omega
  have rr50:2*((M-w)/2) ≤ M-w ∧ M-w ≤ 2*((M-w)/2)+1 ∧ w+2*((M-w)/2) ≤ ch := by clear * - contact2;omega
  have rr57:r ≤ fer ∨ e ≤ 0 ∨ 2*g+i-1 ≤ r ∨ 1 ≤ sy := by clear * - sy1 gpos eu;omega
  have rr58:1+(1000009)*i+(-387640)*b+(-360789)*v+(370936)*k+(121473)*r+(-43360)*e+(-312004)*w+(-101)*g+(44984)*(2*(a/2))+(103)*(4*D)+(121310)*(16*(g/16))+(396578)*cr+(316209)*mark+(13869)*out+(10455)*ch ≤ 0 := by clear * - bad gpos;omega
  exact _go 29 (_B 12 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L ((r-e)/2)) (_L r))) (_B 4 (_L e) (_B 5 (_L a) (_L b)))) (_B 9 (_B 7 (_L g) (_B 8 (_L w) (_L k))) (_B 10 (_L n) (_B 11 (_L u) (_L v))))) (_B 18 (_B 15 (_B 13 (_L (g/16)) (_B 14 (_L (a/2)) (_L cr))) (_B 16 (_L mark) (_B 17 (_L out) (_L (n/2))))) (_B 21 (_B 19 (_L D) (_B 20 (_L M) (_L fer))) (_B 23 (_B 22 (_L ((r-fer)/2)) (_L sy)) (_B 24 (_L ((M-w)/2)) (_L ch)))))) (_B 23 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_le (_s _v2 _v3) (_m 2 _v1)))) (_B 3 (_L (_le (_m 2 _v1) (_s _v2 _v3))) (_B 4 (_L (_p _v4)) (_L (_le _v5 _v0))))) (_B 8 (_B 6 (_L (_le (_n 8) _v6)) (_B 7 (_L (_le _v8 (_s _v2 _v7))) (_L (_le (_s _v2 _v7) _v8)))) (_B 9 (_L (_le _v10 (_n 0))) (_B 10 (_L (_p _v10)) (_L (_le (_n 1) _v9)))))) (_B 17 (_B 14 (_B 12 (_L (_al (_le (_s (_s (_a _v4 (_m 2 _v6)) _v7) _v2) (_m 4 _v9)) (_le (_s (_s (_m 2 _v6) _v2) _v0) (_m 8 _v9)))) (_B 13 (_L (_p _v11)) (_L (_le (_m 16 _v12) _v6)))) (_B 15 (_L (_le _v6 (_a (_m 16 _v12) (_n 8)))) (_B 16 (_L (_le (_m 2 _v13) _v4)) (_L (_le _v4 (_a (_m 2 _v13) (_n 1))))))) (_B 20 (_B 18 (_L (_p _v14)) (_B 19 (_L (_p _v15)) (_L (_p _v16)))) (_B 21 (_L (_le (_m 2 _v17) _v9)) (_B 22 (_L (_le _v9 (_a (_m 2 _v17) (_n 1)))) (_L (_le (_m 2 _v17) _v18))))))) (_B 35 (_B 29 (_B 26 (_B 24 (_L (_le _v0 _v3)) (_B 25 (_L (_al (_le _v3 (_n 0)) (_al (_le _v4 (_n 0)) (_al (_le (_n 1) _v0) (_al (_le (_n 1) _v11) (_le (_n 1) _v14)))))) (_L (_p (_a _v19 _v0))))) (_B 27 (_L (_p (_a _v20 _v0))) (_B 28 (_L (_le (_a _v20 (_m 2 _v21)) _v2)) (_L (_le _v2 (_a _v20 (_m 2 _v21))))))) (_B 32 (_B 30 (_L (_p _v22)) (_B 31 (_L (_le (_a _v4 _v19) (_a (_m 2 _v20) _v22))) (_L (_le (_a (_m 2 _v20) _v22) (_a _v4 _v19))))) (_B 33 (_L (_le (_m 2 _v23) (_s _v19 _v7))) (_B 34 (_L (_le (_s _v19 _v7) (_a (_m 2 _v23) (_n 1)))) (_L (_le (_a _v7 (_m 2 _v23)) _v24)))))) (_B 41 (_B 38 (_B 36 (_L (_al (_le _v2 _v20) (_al (_le _v3 (_n 0)) (_al (_le (_s (_a (_m 2 _v6) _v0) (_n 1)) _v2) (_le (_n 1) _v22))))) (_B 37 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 _v0)) (_m (-387640) _v5)) (_m (-360789) _v11)) (_m 370936 _v8)) (_m 121473 _v2)) (_m (-43360) _v3)) (_m (-312004) _v7)) (_m (-101) _v6)) (_m 44984 (_m 2 _v13))) (_m 103 (_m 4 _v18))) (_m 121310 (_m 16 _v12))) (_m 396578 _v14)) (_m 316209 _v15)) (_m 13869 _v16)) (_m 10455 _v24)) (_n 0))) (_L (_le _v3 (_n 1))))) (_B 39 (_L (_p _v2)) (_B 40 (_L (_p (_a _v8 _v0))) (_L (_le (_a (_s (_m 4 _v11) (_m 3 _v0)) _v5) (_s (_m 2 _v8) _v7)))))) (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 45 (_L _0) (_B 46 (_L _0) (_L _0))))))) (_C 1 3 (_C 3 0 (_J 11 (_C 13 (-1) (_V 3 0x1100103022b) (_C 17 1 (_V 21 0x11ef350ea0149330cc2a2cc330a8730cc299080c0a581b2f30395010ee10e4c607fd43921e41aa0e4425055838e2c362b0e3006cbcc38b0791920e1832950c3850ba3e30e1006cbcc3830a0db80e00361e003ac06dd300eac0d3b803aa) (_C 23 (-1) (_V 19 0x783790ea0089146b82a20204a10e8408128439903380a59b16829309a6620e4830691039103b3bc0e384c2ce838c03b5020e180ecbc83850450f70e1006923c38006700ab00afb803ab0152c00ea80d97983ad) (_V 18 0xafdb03a80204a10e9c0490a35c2a2019c0a58d8b429304d3310e4818348839101d9de0e3815f16c38c01da810e180765e4385032acc0e1007526038003380ab0057dc03aba9600aa946b82ad)))) (_C 13 (-1) (_V 3 0x1100103022b) (_C 17 0 (_V 8 0x1170815010b02050101102c022a0229) (_C 23 (-1) (_V 19 0x783790ea0089146b82a20204a10e8408128439903380a59b16829309a6620e4830691039103b3bc0e384c2ce838c03b5020e180ecbc83850450f70e1006923c38006700ab00afb803ab0152c00ea80d97983ad) (_V 18 0xafdb03a80204a10e9c0490a35c2a2019c0a58d8b429304d3310e4818348839101d9de0e3815f16c38c01da810e180765e4385032acc0e1007526038003380ab0057dc03aba9600aa946b82ad))))) (_J 11 (_J 35 (_C 0 0 (_C 1 (-1) (_V 4 0x12601250101022c) (_C 13 (-1) (_V 3 0x1100103022d) (_J 24 (_Z 42 24) (_J 24 (_V 24 0x379610ea0049146b82a328d70a88a35c2a128d70a7ca35c29d28700a600670296019c0a54d8b429304d3310e4818348839101d9de0e382190bc38c670b0149ca0e1807691c3850270d70e1387f828202654f0e00070ff03ac389e0aa8057dc03ad) (_J 24 (_Z 43 24) (_J 24 (_V 24 0x379610ea0049064402a328d70a88a35c2a10c880a7c322029d1c4f0a642190bc398019c0a580670295362d0a4c134cc4392060d220e44308429001d9de0e399c2c05272838601da470e1409c35c384a9600a080924003800152c00eb0051cb83ad) (_V 24 0x379610ea0049146b82a328d70a88a35c2a128d70a7ca35c29d060d220e600670296019c0a54d8b429304d3310e48a1c029001d9de0e382190bc38c670b0149ca0e1807691c3850270d70e1387f828202654f0e00070ff03ac389e0aa8043a403ad))))))) (_V 23 0xde5843a8e1fe0a9aa5802a5012451ae0a8ca35c2a228d70a84a35c29f28d70a740670296019c0a54d8b429304d3310e48183488391afb80a4007677838e08642f0e319c2c05272838601da470e1409c35c38487480a0c09953c3ab)) (_J 35 (_Z 42 35) (_J 35 (_V 6 0x12501230205010101000229) (_C 1 (-1) (_V 4 0x12601250101022b) (_C 13 (-1) (_V 3 0x1100103022c) (_C 21 0 (_V 25 0xde5843a8012428d70a8ca35c2a228d70a84a35c29f51ae0a700670296019c0a54d8b429304d3310e4818348839128700a4007677838e08642f0e319c2c05272838601da470e1409c35c384e1fe0a0809953c38001c3fc0eace2782aaa35c0ab4043a403ac) (_V 24 0x379610ea2a5802a50124672328d70a88a35c2a1671f90500a6e447829a28700a640670296019c0a54d8b429304d3310e4818348839101d9de0e382190bc38c670b0149ca0e1807691c3850270d70e1006af043800120a00eb4057dc03ac))))))) (_J 35 (_C 0 0 (_C 1 (-1) (_V 4 0x12601250101022c) (_C 13 (-1) (_V 3 0x1100103022d) (_J 24 (_Z 42 24) (_J 24 (_V 24 0x535de03a8062401ea140e8fd4282a2f50a0a87d42829ff50a0a77d42829809a80a5826a029501450e0e4c73cc98392244ecc0e442c6cd038e3255e20e3004d428b07b9200e182c6d003850ea5d80e10153b143820e60410e002a76283ac0156850ea820f2803ad) (_J 24 (_Z 43 24) (_J 24 (_V 24 0xa6bbc03a80c2401271e0e8c07a8503a201ea140e864e3c29f938f0a74055a1439964abc40e604d4029613500a540a287039339e64c0e49227660391938f0a4058d9a038e026a0a2c3dc9003861636800e14752ec038407f0800e086da7f43800fe1000eb03d48883ad) (_V 24 0x535de03a8062401ea140e8fd4282a2f50a0a87d42829ff50a0a74913b3039809a80a5826a029501450e0e4c73cc98392f50a0a402c6cd038e3255e20e3004d428b07b9200e182c6d003850ea5d80e10153b143820e60410e002a76283ac0156850ea8194a303ad))))))) (_V 23 0x14d7780ea0153b143a603f8400e94189007a8503a3f50a0a8bd4282a1f50a0a7fd42829d09a80a5826a029501450e0e4c73cc98392244ecc0e441079403900b1b340e38c9578838c01350a2c1ee4803860b1b400e143a97603840329460e0c3981043ab)) (_J 35 (_Z 42 35) (_J 35 (_V 6 0x12501230205010101000229) (_C 0 0 (_C 1 (-1) (_V 4 0x12601250101022c) (_C 13 (-1) (_V 3 0x1100103022d) (_J 24 (_Z 42 24) (_J 24 (_C 21 0 (_V 25 0x14d7780ea01893d4282a3f50a0a8bd4282a1f50a0a7c07a85039cf50a0a6026a029609a80a540514383931cf3260e48913b303910b1b340e38c9578838c01350a2c1ee4803860b1b400e143a9760384054ec50e083981043800a9d8a0eb0055a143aa03d4280eb820f2803ad) (_V 24 0x535de03a803f8400e941893d4282a3f50a0a8bd4282a1f50a0a7c0d92c439b054ec50e6bd42829809a80a5826a029501450e0e4c73cc98392244ecc0e442c6cd038e3255e20e3004d428b07b9200e182c6d003850ea5d80e102445f038006c9620eb820f2803ad)) (_J 24 (_Z 43 24) (_J 24 (_V 21 0x14d7780ea24e3c2a50624f50a0a8bd4282a1f50a0a64c9578839809a80a5826a029501450e0e4c73cc98392244ecc0e442c6cd038e01350a2c1ee4803860b1b400e143a97603840364b10e0835acdc38006c9620eb020f2803ad) (_V 21 0x14d7780ea24e3c2a50624f50a0a8bd4282a1f50a0a64913b3039809a80a5826a029501450e0e4c73cc983920b1b340e38c9578838c01350a2c1ee4803860b1b400e143a97603840364b10e0835acdc38006c9620eb020f2803ad))))))) (_V 21 0x14d7780ea00d92c43a603f8400e941893d4282a2f50a0a87d42829909a80a5826a029501450e0e4c73cc98392244ecc0e441079403900b1b340e38c9578838c01350a2c1ee4803860b1b400e143a9760384041e500e0c35acdc3ab))))))) (_V 22 0x29aef03a8492d0a940c91ea142a27a850a85ea1429904d40a581350295a2870a4c39e64c3921227660e44083ca0390058d9a0e3864abc438c04d40a280f7240386058c6b0e141d4bb0384020f280e0c06cbcc38206b6360e000d97983a9)) 41 ⟨⟨⟨⟨⟨rr0,rr10.1⟩,⟨rr10.2,⟨rr11,rr2⟩⟩⟩,⟨⟨rr20,⟨rr24.1,rr24.2⟩⟩,⟨rr26.1,⟨rr26.2.1,rr26.2.2⟩⟩⟩⟩,⟨⟨⟨rr27,⟨rr3,rr30.1⟩⟩,⟨rr30.2,⟨rr31.1,rr31.2⟩⟩⟩,⟨⟨rr32,⟨rr33,rr35⟩⟩,⟨rr36.1,⟨rr36.2.1,rr36.2.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr37,⟨rr39,rr43⟩⟩,⟨rr44,⟨rr46.1,rr46.2⟩⟩⟩,⟨⟨rr47,⟨rr49.1,rr49.2⟩⟩,⟨rr50.1,⟨rr50.2.1,rr50.2.2⟩⟩⟩⟩,⟨⟨⟨rr57,⟨rr58,rr6⟩⟩,⟨rr7,⟨rr8,rr9⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:4*u ≤ z+k-r+w ∧ z+k-r+w ≤ 4*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - high;omega
  have rr25:w ≤ 2*r+i-4*v := by clear * - high;omega
  have rr26:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - high;omega
  have rr27:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - high ii iv;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr32:0 ≤ cr := by clear * - crn;omega
  have rr33:0 ≤ mark := by clear * - markn;omega
  have rr35:0 ≤ out := by clear * - outn;omega
  have rr36:i ≤ e := by clear * - ni gpos;omega
  have rr37:g ≤ 7 ∨ 9 ≤ g ∨ r ≤ 7 ∨ w ≤ r+4+i := by clear * - limit;omega
  have rr38:e ≤ 0 ∨ a ≤ 0 ∨ 1 ≤ i ∨ 1 ≤ v ∨ 1 ≤ cr := by clear * - cre gpos eu ii vn;omega
  have rr39:b ≤ 0 ∨ 2 ≤ b ∨ k ≤ 5 ∨ 7 ≤ k ∨ r ≤ 6 ∨ 8 ≤ r ∨ w ≤ 12 ∨ 14 ≤ w ∨ g ≤ 7 ∨ 9 ≤ g ∨ a ≤ 3 ∨ 5 ≤ a ∨ 1 ≤ mark := by clear * - ma1 bi ii iv vn rn an en eu ge;omega
  have rr41:k ≤ 6 ∨ 8 ≤ k ∨ r ≤ 5 ∨ 7 ≤ r ∨ e ≤ -1 ∨ 1 ≤ e ∨ g ≤ 7 ∨ 9 ≤ g ∨ a ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ out := by clear * - ou1 bi ii iv vn rn an en eu ge;omega
  have rr42:0 ≤ M+i := by clear * - mn;omega
  have rr43:0 ≤ fer+i := by clear * - ferLo;omega
  have rr44:fer ≤ r := by clear * - ferHi;omega
  have rr45:fer+2*((r-fer)/2) ≤ r ∧ r ≤ fer+2*((r-fer)/2) := by clear * - ferPar er;omega
  have rr46:0 ≤ sy := by clear * - syLo;omega
  have rr47:sy ≤ 1 := by clear * - syHi;omega
  have rr48:a+M ≤ 2*fer+sy ∧ 2*fer+sy ≤ a+M := by clear * - fct;omega
  have rr49:2*((M-w)/2) ≤ M-w ∧ M-w ≤ 2*((M-w)/2)+1 ∧ w+2*((M-w)/2) ≤ ch := by clear * - contact2;omega
  have rr50:2*(((r-fer)/2)/2) ≤ ((r-fer)/2) ∧ ((r-fer)/2) ≤ 2*(((r-fer)/2)/2)+1 := by clear * - contact1;omega
  have rr51:M+w+fer-a-g+2*(((r-fer)/2)/2) ≤ ch ∨ 2*r-e-a ≤ ch := by clear * - contact1;omega
  have rr52:1 ≤ e ∨ 1 ≤ i ∨ a ≤ 1 ∨ 3 ≤ a ∨ 2 ≤ M := by clear * - mev en ii;omega
  have rr53:r ≤ 2 ∨ e ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ i ∧ a ≤ 0 ∨ 2 ≤ M := by clear * - mo gpos eu en ii an;omega
  have rr54:r ≤ 2 ∨ e ≤ 0 ∨ 1 ≤ a ∨ 1 ≤ i ∨ 3 ≤ M := by clear * - mt3 gpos eu en ii an;omega
  have rr55:r ≤ fer ∨ 1 ≤ e ∨ 2*g ≤ r ∨ sy ≤ 0 := by clear * - sy0 gpos en;omega
  have rr56:r ≤ fer ∨ e ≤ 0 ∨ 2*g+i-1 ≤ r ∨ 1 ≤ sy := by clear * - sy1 gpos eu;omega
  have rr57:1+(1000009)*i+(-387640)*b+(-360789)*v+(370936)*k+(121473)*r+(-43360)*e+(-312004)*w+(-101)*g+(44984)*(2*(a/2))+(103)*(4*D)+(121310)*(16*(g/16))+(396578)*cr+(316209)*mark+(13869)*out+(10455)*ch ≤ 0 := by clear * - bad gpos;omega
  exact _go 31 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L ((r-e)/2)))) (_B 4 (_L r) (_B 5 (_L e) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L k) (_L w))) (_B 11 (_B 10 (_L u) (_L D)) (_B 12 (_L (u/2)) (_L g))))) (_B 20 (_B 16 (_B 14 (_L (g/8)) (_B 15 (_L v) (_L (g/16)))) (_B 18 (_B 17 (_L (a/2)) (_L cr)) (_B 19 (_L mark) (_L out)))) (_B 23 (_B 21 (_L M) (_B 22 (_L fer) (_L ((r-fer)/2)))) (_B 25 (_B 24 (_L sy) (_L ((M-w)/2))) (_B 26 (_L ch) (_L (((r-fer)/2)/2))))))) (_B 38 (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cq34e_0) (_L _cq34e_1))) (_B 6 (_B 5 (_L (_p _v5)) (_L (_p _v6))) (_B 7 (_L _cq34e_3) (_B 8 (_L _cq34e_4) (_L _cq34e_5))))) (_B 14 (_B 11 (_B 10 (_L _cq34e_6) (_L _cq34e_7)) (_B 12 (_L _cq34e_8) (_B 13 (_L (_le _v1 _v0)) (_L _cq34e_9)))) (_B 16 (_B 15 (_L _cq34e_10) (_L _cq34e_11)) (_B 17 (_L (_p _v6)) (_B 18 (_L (_le _v6 (_n 0))) (_L (_le _v14 _v4))))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L _cq34e_20) (_L _cq34e_21)) (_B 22 (_L _cq34e_22) (_L _cq34e_23))) (_B 25 (_B 24 (_L _cq34e_27) (_L (_p _v14))) (_B 26 (_L (_le (_m 16 _v15) _v12)) (_B 27 (_L _cq34e_24) (_L (_le (_m 2 _v16) _v5)))))) (_B 33 (_B 30 (_B 29 (_L _cq34e_25) (_L (_p _v17))) (_B 31 (_L (_p _v18)) (_B 32 (_L (_p _v19)) (_L (_le _v0 _v4))))) (_B 35 (_B 34 (_L _cq34e_12) (_L _cq34e_28)) (_B 36 (_L (_al (_le _v1 (_n 0)) (_al (_le (_n 2) _v1) (_al (_le _v7 (_n 5)) (_al (_le (_n 7) _v7) (_al (_le _v3 (_n 6)) (_al (_le (_n 8) _v3) (_al (_le _v8 (_n 12)) (_al (_le (_n 14) _v8) (_al (_le _v12 (_n 7)) (_al (_le (_n 9) _v12) (_al (_le _v5 (_n 3)) (_al (_le (_n 5) _v5) (_le (_n 1) _v18)))))))))))))) (_B 37 (_L _cq34e_13) (_L _cq34e_29))))))) (_B 57 (_B 47 (_B 42 (_B 40 (_B 39 (_L (_p (_a _v20 _v0))) (_L (_p (_a _v21 _v0)))) (_B 41 (_L (_le _v21 _v3)) (_L _cq34e_15))) (_B 44 (_B 43 (_L _cq34e_16) (_L (_p _v23))) (_B 45 (_L (_le _v23 (_n 1))) (_B 46 (_L (_le (_a _v5 _v20) (_a (_m 2 _v21) _v23))) (_L (_le (_a (_m 2 _v21) _v23) (_a _v5 _v20))))))) (_B 52 (_B 49 (_B 48 (_L (_le (_m 2 _v24) (_s _v20 _v8))) (_L (_le (_s _v20 _v8) (_a (_m 2 _v24) (_n 1))))) (_B 50 (_L _cq34e_17) (_B 51 (_L (_p _v4)) (_L (_le (_m 2 _v26) _v22))))) (_B 54 (_B 53 (_L _cq34e_18) (_L _cq34e_39)) (_B 55 (_L _cq34e_40) (_B 56 (_L _cq34e_41) (_L _cq34e_42)))))) (_B 67 (_B 62 (_B 59 (_B 58 (_L _cq34e_19) (_L _cq34e_26)) (_B 60 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 _v0)) (_m (-387640) _v1)) (_m (-360789) _v14)) (_m 370936 _v7)) (_m 121473 _v3)) (_m (-43360) _v4)) (_m (-312004) _v8)) (_m (-101) _v12)) (_m 44984 (_m 2 _v16))) (_m 103 (_m 4 _v10))) (_m 121310 (_m 16 _v15))) (_m 396578 _v17)) (_m 316209 _v18)) (_m 13869 _v19)) (_m 10455 _v25)) (_n 0))) (_B 61 (_L _cq34e_2) (_L _cq34e_14)))) (_B 64 (_B 63 (_L _0) (_L _0)) (_B 65 (_L _0) (_B 66 (_L _0) (_L _0))))) (_B 72 (_B 69 (_B 68 (_L _0) (_L _0)) (_B 70 (_L _0) (_B 71 (_L _0) (_L _0)))) (_B 74 (_B 73 (_L _0) (_L _0)) (_B 75 (_L _0) (_B 76 (_L _0) (_L _0)))))))) (_C 13 1 (_C 2 3 (_C 4 0 (_C 9 2 (_V 13 0x13d032004180314060d02070205030405020101084108400a3f) (_J 53 (_C 2 2 (_V 9 0x120041801150114020d0104030206420440) (_J 57 (_J 37 (_V 11 0x525052001160511040f05060103024214410240203e) (_J 37 (_V 24 0x8ef30cc2b951ae0ad546b82b451ae0ab946b82ab28d70aa82d47c03a56c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e6806c638396bc140a4c2c0aa839204dd1c0e3c2f51c038c03380a200580603820a385c0e002949983c002c0300efc9ba3803be) (_J 37 (_V 4 0x132012501030242) (_J 37 (_V 4 0x12501020140023f) (_J 37 (_Z 37 50) (_J 37 (_Z 64 37) (_J 37 (_Z 13 37) (_J 37 (_V 3 0x125010f083e) (_J 37 (_V 26 0x8ef30cc2b951ae0ad546b82b4182c5c0ec946b82ae51ae0aaca35c2aa13c9b60e95b16829f09a6620e7830691039d015f700e700ecef039a1485ca0e4c2c0aa83920b51f00e4496a94038f0bd4700e300ce02880b51f00e1892071838312b0220e01240e303c22d47c00f0404b54a004be) (_J 37 (_V 8 0x525052001160514060d09020c40123f) (_C 16 0 (_V 26 0x8ef30cc2b951ae0ad546b82b4182c5c0ec946b82ae51ae0aaca35c2aa6c5a0a9426998839e0c1a440e7454a49839c03b3bc0e685217283930b02aa0e482d47c039125aa500e3c2f51c038c03380a202d47c03862481c60e0c4ac08838049038c0f08b51f003c1012d528012f89e4db03c3) (_V 9 0x520051b01160514060d09020c40123f0a43)))))))))))) (_J 57 (_Z 64 57) (_J 57 (_V 5 0x139020d01020140023f) (_J 37 (_V 11 0x525052001160511040f05060103024214410240203e) (_J 37 (_V 24 0x10eca35c2b9a35c0ad68d702b428d70ab546b82aacc330a985a8f803a5d8b40a7c4d331039e1834880e740afb8039c0767780e680ce91439602445b0e4c5815503920aaf420e3c5ea38038c06700a200ba41c3821470b80e00547d443c005d20e0efd55e8403be) (_J 37 (_V 4 0x132012501030242) (_J 37 (_V 4 0x12501020140023f) (_J 37 (_Z 37 50) (_J 37 (_Z 64 37) (_J 37 (_Z 13 37) (_J 37 (_V 3 0x125010f083e) (_J 37 (_V 25 0x23b51ae0ad546b82b41760290ec8a35c2aa28d70a9d46b82a61378080e95b16829f09a6620e7830691039d015f700e700ecef039a1485ca0e4c2c0aa83920b51f00e4496a94038f0bd4700e300ce02880b51f00e188ed64c38312359d0e011dac983c22d47c00f0404b54a004be) (_J 37 (_V 8 0x525052001160514060d09020c40123f) (_C 16 (-1) (_V 3 0x11c01040243) (_C 22 2 (_C 16 0 (_C 24 (-5) (_V 14 0x3320130012e012b022a021c0113020f03030642103e024604450444) (_C 26 0 (_V 26 0x4eca35c2b5f50a0ad03058b83b228d70ab8a35c2ab7a850aa8d8b42a504d3310e7818348839d0a94930e7007677839a0a42e50e4c16055439205a8f80e444b54a038f05ea380e30067028805a8f80e1849038c3830958110e009207183c216a3e00f065aa5003be0198660f1c4f26d83c5) (_V 27 0x23b0a42e50ee546b82b52868380ecc2a524c3af0a42e50eb450d0703a96c5a0a9426998839e0c1a440e740ecef039a09f1370e4c2c0aa83920b51f00e444204a838f0bd4700e300ce02880b51f00e1813103438312b0220e002620683c22d47c00f041e45743c08409500ef945cf303c71529260f180afb803c3))) (_V 9 0x520051b01160514060d09020c40123f0a45)) (_V 26 0x4ec29aef03b928d70ad4a35c2b40a6bbc0eb452ba843a90a94930e98d8b42a5013c820e80134cc439e060d220e7407677839a0a42e50e4c16055439205a8f80e444b54a038f05ea380e30067028805a8f80e180ba10c38216a3e00f04293de83c005d0860efe5aa5003be2986190f10057dc03c3))))))))))))))))) (_C 2 2 (_V 9 0x120041801150114020d0104030206420440) (_J 37 (_V 11 0x525052001160511040f05060103024214410240203e) (_J 37 (_V 19 0x13b28d70ad416a3e03a5362d0a7c134cc439e060d220e76bee029c01d9de0e6b631c29686e10a4c1605543920297650e3c17a8e038c019c0a22c030282051c2e0e001548283c00160180efc52eca03be) (_J 37 (_V 4 0x132012501030242) (_J 37 (_V 4 0x12501020140023f) (_J 37 (_Z 37 50) (_J 37 (_Z 64 37) (_J 37 (_Z 13 37) (_J 37 (_V 3 0x125010f083e) (_J 37 (_V 21 0x13b28d70ad42fb55c3b209e4db0e94d8b429f04d3310e7818348839dafb80a7007677839a0a6bbc0e4c16055439205a8f80e444bf7fc38f05ea380e30067028805a8f80e1849038c3830958110e009207183c216a3e00f065fbfe03be) (_J 37 (_V 8 0x525052001160514060d09020c40123f) (_C 16 0 (_V 21 0x13b28d70ad42fb55c3b2362d0a94134cc439e060d220e742a524c39c01d9de0e6829aef03930581550e4816a3e039112fdff0e3c17a8e038c019c0a2016a3e03861240e30e0c2560443802481c60f085a8f803c197eff80ef84f26d83c3) (_V 9 0x520051b01160514060d09020c40123f0a43))))))))))))))) (_C 9 2 (_J 53 (_C 2 2 (_V 13 0x13d053c032407180314060d020702050304050201010a420841) (_C 1 0 (_J 58 (_C 0 0 (_C 16 (-1) (_V 3 0x11c01040245) (_C 9 1 (_V 13 0x13d053c04180314060d020702050304050201010a3f08460344) (_J 34 (_Z 64 34) (_J 34 (_V 26 0x1605543bd043b0198660eea8d702b5a35c0ad28d702aea35c0aad46b82aa19ce4d0e8b62d029f134cc40e7860d22039d0767780e68621e543930ba1360e44a9328838f12278b0e3019c02880ba1360e18b5f38c3831a5d9a0e016be7183c22ad7630f00054994404be2e84d80f1815f7003c5) (_J 34 (_Z 68 34) (_J 34 (_V 24 0x9207183bd069dc00ef028ec0ff3fc3ba0198660ed40661983b40198660eb80661983abcc330aa96be7183a2021dc20e7cc0ffa839e3c83540e744a0ab039a06e8600e507adc5038d16a46a0e3040602881069dc0e1c41a77038503b7940e1051b47838041a7700f0436e9803c5) (_V 25 0x1485ca0ef418ec0992643baf50a0ad7d4282b4f50a0abbd4282ab7a850aa8913b303a201450e0e7c73cc9839e01ea140e702c6cd039a310f2a0e60288f3038d0ef7860e3026a02880715c40e1c1c571038506e8600e0c3c13483800dd0c00f08715c403c102f0200f0011a1e03c5))))))) (_V 25 0x698920ef408ef30cc2ba51ae0ad546b82b451ae0ab946b82ab28d70aa9b16829f09a6620e7830691039d015f700e700ecef039a0f5f9e0e62f05029301e91c0e340ce028801df340e1c077cd03850386ec0e0c14ef783c3070dd80f081df3403c102342c0f002aeb703c4)) (_J 58 (_Z 64 58) (_J 58 (_V 6 0x13c013a020d01020100023f) (_J 55 (_V 4 0x137010302420140) (_J 55 (_Z 64 55) (_J 55 (_C 16 0 (_V 3 0x137011c0244) (_C 22 3 (_C 11 0 (_V 14 0x13d053c0337032407180314060d080b02070205050201010a3f1046) (_V 26 0x3d09243bd1784e40ef00cedea142ba0e09220eddea142b57a850ad1ea142ae016f8f0eaa8a1c29f0e79930e78489d9839d058d9a0e68b214943980efe2c0e508c38f838d04d40a243626a83870d89aa0e14562310382027c5f0f0cd8adf03c12b11880efc26a02c60264990f141079403c4)) (_V 10 0x33c0137012d012c0229012601200202043f0445))) (_J 55 (_V 23 0x5a8f80ef408ec09f4803c40d0f250edd46b82b551ae0ad0a35c2aa28d70a9d46b82a66c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e682e84d8398038ae20e4c0ed20038f03380a201da2ec383062b780f0c3b45d83c20615fb0f007690003be) (_J 56 (_V 4 0x138010302420140) (_J 56 (_Z 64 56) (_J 56 (_J 34 (_Z 64 34) (_J 34 (_Z 34 56) (_J 34 (_C 16 0 (_V 24 0x2d47c03bd043bcc330ade8d702b5a35c0ad0a35c2ad28d70ab146b82aa1b13540e8b62d029f134cc40e7860d22039d0790490e701d9de039a17426c0e601c57103930769000e3c19c02880ed1760e0c315bc03c31da2ec0f0830afd83c03b48000ef8268b483c4) (_V 25 0x2986190ef405362c3bc0c3b0264990edc07a8503b501ea140ed1ea142ad7a850ab3d4282aa3a89210e880a287039f39e64c0e7922766039d1636680e699021a0398016f8f0e505c9ad838d13500a203c82483870f20920e141a8bd43831d74870f0c3517a83c23c82480f0441e5003c4)) (_J 34 (_V 13 0x13d053c0338032407220314060d020702050502010108410a3f) (_C 0 0 (_C 11 0 (_V 14 0x13d053c033804180314060d080b02070205050201010a3f10450344) (_V 26 0x33b44c3bd043bcc330ade8d702b5a35c0ad0a35c2ad28d70ab146b82aa1834880e8b62d029f134cc40e780afb8039c0767780e6876bbe039802445b0e4c08e74838d0abbcd0e3019c02890336460e1c0cd91838506c9c70e0c2e18783800d938e0f08337e203c10424470f0033802c5)) (_V 25 0xced130ef410ef30cc2b7a35c0ad68d702b428d70ab4a35c2ac51ae0aa860d2203a2d8b40a7c4d331039e02bee00e701d9de039a1daef80e6009116c3930239d20e3419c02880336460e1c0cd91838506c9c70e0c2aef343c30d938e0f083364603c10424470f005907ac3c4)))))) (_J 56 (_C 16 0 (_V 24 0x2d47c03bd043b1b13540ee330cc2b7a35c0ad68d702b428d70ab4a35c2ac51ae0aab62d029f134cc40e7860d22039d0790490e701d9de039a17426c0e601c57103930769000e3c19c02880ed1760e0c315bc03c31da2ec0f0830afd83c03b48000ef8268b483c4) (_V 25 0x2986190ef405362c3bc0c3b3a89210ee00992643b701ea140ed407a8503b47a850ab5ea142acf50a0aa80a287039f39e64c0e7922766039d1636680e699021a0398016f8f0e505c9ad838d13500a203c82483870f20920e141a8bd43831d74870f0c3517a83c23c82480f0441e5003c4)) (_C 0 0 (_C 16 (-1) (_V 3 0x11c01040245) (_C 9 1 (_V 13 0x13d053c04180314060d020702050304050201010a3f08460344) (_J 23 (_J 34 (_Z 64 34) (_J 34 (_V 26 0x10ef30cc2b8a35c0ad68d702b428d70ab4a35c2ac51ae0aa8a618643a2d8b40a7c4d331039e1834880e741d9de039a1605540e5ca42e5039316a3e00e452d528038f17a8e00e3019c028816a3e00e191dac983832560440e023b59303c244c5a60f00096a94004be5a8f800f1815f7003c5) (_J 34 (_Z 68 34) (_J 34 (_Z 23 34) (_V 25 0x290b940ef430ec0992643b801ea140ed407a8503b47a850ab5ea142acf50a0aa92276603a2028a1c0e7ce7993039e016f8f0e7058d9a039a621e540e60511e6038d1def0c0e304d402880e2b880e1c38ae2038509078e0e0c782690380120f1c0f08e2b8803c101170e0f003668883c5))))) (_J 34 (_Z 64 34) (_J 34 (_Z 71 34) (_J 34 (_Z 68 34) (_J 34 (_V 13 0x13d053c042203470314060d020702050502010108410a3f0344) (_V 25 0x290b940ef430ec0992643b801ea140ed407a8503b47a850ab5ea142acf50a0aa92276603a2028a1c0e7ce7993039e016f8f0e7058d9a039a621e540e60511e6038d1def0c0e304d402880e2b880e1c38ae2038509078e0e0c782690380120f1c0f08e2b8803c101170e0f003668883c5)))))))) (_C 16 0 (_V 24 0x2d47c03bd043bcc330ae28d702b5a35c0ad0a35c2ad28d70ab146b82aad8b40a7c4d331039e1834880e741e412439c0767780e685d09b03980715c40e4c1da40038f06700a203b45d83830c56f00f0c768bb03c20c2bf60f00ed20003be09a2d20f146c4d503c4) (_V 25 0x2986190ef405362c3bc0c3b0264990ee007a8503b501ea140ed1ea142ad7a850ab3d4282aa028a1c0e7ce7993039e489d980e7458d9a039a6408680e6005be3c3941726b60e344d402880f20920e1c3c824838506a2f50e0c75d21c3c30d45ea0f08f209203c11079400f14ea24843c4)))))))))))))) (_C 16 (-1) (_V 3 0x11c01040244) (_C 9 1 (_V 13 0x13d053c032407180314060d020702050304050201430a3f0845) (_J 55 (_V 4 0x137010302420140) (_J 55 (_Z 64 55) (_J 55 (_V 13 0x13d053c0337032407180314060d020702050502014308410a3f) (_J 55 (_V 25 0x23b14d7780f1874e11c3b751ae0ad546b82b428d70aa8a35c2a751ae0a982c0aa83a46c5a0a7c26998839e0c1a440e740ecef039a1485ca0e4c2d47c039125aa500e3c2f51c038c03380a202d47c038623b5930e0c0afb803c4476b260f08898b4c3c0012d528012f8b51f003c5) (_C 16 0 (_V 26 0x10ef30cc2b7a35c0ad68d702b428d70ab4a35c2ac51ae0aa85815503a4d8b40a7c4d331039e1834880e74a6186439c0767780e68a42e5039316a3e00e452d528038f530e780e3019c028816a3e00e191dac983833b65980f0e3b59303c244c5a60f00096a94004be4d8e720f196a3e003c5) (_V 14 0x13d053c0324031b07180314060d020702050502014308410a3f0646)))))))))) (_C 2 2 (_V 13 0x13d053c032407180314060d020702050304050201010a420841) (_C 1 0 (_C 0 0 (_C 16 (-1) (_V 3 0x11c01040245) (_C 9 1 (_V 13 0x13d053c04180314060d020702050304050201010a3f08460344) (_J 34 (_Z 64 34) (_J 34 (_V 21 0x581550ef410ee8d702b519ce4d0e8b62d029f134cc40e7860d22039d0767780e6864abc43930ba1360e44abbff838f12278b0e3019c02880ba1360e18b5f38c3831a5d9a0e016be7183c22a34070f00055dffc04be2e84d80f1815f7003c5) (_J 34 (_Z 68 34) (_J 34 (_V 19 0x1240e30ef4106c4c3bc053bcc330ad4b5f38c3a2010ee10e7c607fd439e1e41aa0e7425055839a02a7fd0e503a3d5c38d0b52350e3020302880834ee0e1c20d3b838501dbca0e1028da3c38020d3b80f041b74c03c5) (_V 20 0x29aef03bd033b7a850ad4489d983a2a2870a7c39e64c39e7a850a7016366839a192af10e601631ac38d0752ec0e30135028803dc900e1c0f724038502a7fd0e0c1cc2ec380054ffa0f083dc9003c131580b000ca5183c5))))))) (_V 20 0xd31243bd013b28d70ad4d8b429f04d3310e7818348839dafb80a7007677839a07afcf0e621b84293cbb70a340670288ef9a0a1fbe6828501c3760e0c0a77bc3c30386ec0f080ef9a03c1f13f0b001575b83c4)) (_C 9 1 (_V 13 0x13d053c032407180314060d020702050304050201430a3f0844) (_C 16 0 (_V 21 0x13b28d70ad41605543a4362d0a7c134cc439e060d220e742a524c39c01d9de0e6829aef039305a8f80e444bf7fc38f14c39e0e30067028805a8f80e1849038c3830ed9660f0c9207183c2116eac0f025fbfe03be13c9b60f145a8f803c4) (_V 14 0x13d053c0324031b07180314060d020702050502014308410a3f0645)))))) (_J 53 (_C 1 0 (_J 34 (_Z 64 34) (_J 34 (_J 55 (_V 8 0x93703240220031801160514060d0504) (_J 55 (_Z 64 55) (_J 55 (_Z 34 55) (_J 55 (_V 24 0x54b003bc023b1222dc0edd46b82b551ae0ad0a35c2aa28d70a9d46b82a60790d70e89b16829f09a6620e7830691039d015f700e700ecef039a249a1a0e602f9cc4395089e990e4c2d47c03910ddbee0e3c0ce02880b51f00e182f51c03c22d47c00f05bb7dc03be) (_J 56 (_V 8 0x93803240220031801160514060d0504) (_J 56 (_Z 64 56) (_J 56 (_Z 34 56) (_J 56 (_V 25 0x2a5800ef010ec94eb083b8cc330ade8d702b5a35c0ad0a35c2ad28d70ab146b82aa0ef8d70e8b62d029f134cc40e7860d22039d02bee00e701d9de039a4934340e605f3988395113d320e4c5a8f803911bb7dc0e3c19c028816a3e00e185ea3803c25a8f800f0776fb803be) (_C 0 0 (_C 2 2 (_V 8 0x73c01160514060d0504090212440543) (_V 26 0x10ef30cc2b8a35c0ad68d702b428d70ab4a35c2ac51ae0aa88517903a2d8b40a7c4d331039e1834880e740afb8039c0767780e68160554395238a3f0e4c5a8f803914051f60e3c5ea38038c06700a205a8f8038636e7270e0c7f7bbc3805a8f800f04d1069c3c002028fb012f9b739383c4)) (_V 25 0x2a5800ef010ef30cc2b8a35c0ad68d702b428d70ab4a35c2ac51ae0aa83be35c3a2d8b40a7c4d331039e1834880e740afb8039c0767780e6924d0d039817ce620e5444f4c839316a3e00e446edf7038f06700a205a8f8038617a8e00f096a3e003c1ddbee00ef894eb083c3)))))))))) (_J 34 (_V 25 0x83b0146b80ed4051ae03b451ae0ab546b82aca35c0aa80661983a62141ac0e9130b4703a201b1680e7c9a662039e3069100e7415f70039c0ecef00e683be35c39602b23f0e541222d83932d47c00e44ddbee038f0ce00a20b51f003862f51c00f0ad47c003c118a6ae0f0006edf7004be) (_J 34 (_V 25 0x2f90050ef010ee8d702b5a35c0ad0a35c2ad28d70ab146b82aacc330a9a145e403a2d8b40a7c4d331039e1834880e740afb8039c0767780e689b1ce439502445b0e4c5a8f803910239d20e3455d6e038c06700a205a8f803862cea850e0808cca03c25a8f800f056754283bf) (_V 25 0x18f1410ef480ec146b803b5051ae00ed0051ae03ad0146b80eb00a35c03aa0661980e9b0691003a206c5a00e7e69988039e15f7000e70ecef0039a2b42860e584c659c3951222d80e4e0cf1f83919b3b880e3e9156fc38c33800a220cf1f83860758010e000833c7e04c141590c0f00136771004be))))) (_C 16 (-1) (_V 3 0x11c01040243) (_J 55 (_V 7 0x33c0937052001160514060d0504) (_J 55 (_Z 64 55) (_J 55 (_C 2 2 (_V 9 0x73c05370524051801160514060d09021244) (_J 35 (_Z 66 35) (_J 35 (_V 4 0x12401230118010c) (_J 35 (_V 11 0x13d0224032301200618011101060103014204410244) (_J 35 (_V 24 0x10ee8d702b5a35c0ad0a35c2ad28d70ab146b82aacc330a985815503a416a3e00e8f62d029f134cc40e7860d22039d02bee00e701d9de039a033a450e5809116c3930aaf420e3d087bb038c06700a200ba41c3822a760c0f0b980c2c005d20e0efd55e8403be) (_J 35 (_V 4 0x123010301400244) (_J 35 (_V 4 0x13c01230102023f) (_J 35 (_V 25 0x43ba35c0ad68d702b428d70ab4a35c2ac51ae0aab30cc2a61605540e909b1ce43a3d8b40a7c4d331039e1834880e740afb8039c0767780e6809116c39316a3e00e4408e74838d5242450e3019c028816a3e00e18828fb43833a99650f096a3e003c11dfe6d0f01051f683c4) (_J 35 (_V 9 0x23c0524052305180116040f0402083f203e) (_J 35 (_Z 13 35) (_J 35 (_V 3 0x123010f083e) (_J 35 (_V 26 0x10ee8d702b5a35c0ad0a35c2ad28d70ab146b82aacc330a985815503a426c7390e8f62d029f134cc40e7860d22039d02bee00e701d9de039a290b940e4c5a8f803914b54a00e3d49091438c06700a205a8f80386476b260e0cea65943c25a8f800f051316983c0025aa50012fa3b59303c4) (_J 35 (_V 9 0x73c05240523051801160514060d0902123f) (_V 26 0x50ec0cc3303b50330cc0ed330cc2adcc330ab00661983aa03fcff0e99b86a903a4607fd40e8c10ee1039f7906a80e7436e98039c2505580e689b1ce43960b55c70e4dc4cd803918ffbca0e3f659cf038c20300a21c4cd803860816bd0e0d8c6b703c201c4cd80130521a6bc3c0047fde5012f840b5e83c4)))))))))))))) (_J 55 (_V 24 0x54b003bc023b08f0470f101939b03b751ae0ad546b82b428d70aa8a35c2a751ae0a99b16829f09a6620e7830691039d03b3bc0e689268683980be7310e54227a643930b51f00e44376fb838f0bd4700e300ce02880b51f00e180afb803c32d47c00f05bb7dc03be) (_C 2 2 (_V 25 0x37cca50ef010ef30cc2b7a35c0ad68d702b428d70ab4a35c2ac51ae0aa81097543a4d8b40a7c4d331039e1834880e741d9de039a9438e50e60a618643957a850a505a8f8039107b7920e345ea38038c06700a205a8f803863527250e0815f7003c35a8f800f05a939283c4) (_J 35 (_Z 66 35) (_J 35 (_V 4 0x12401230118010c) (_J 35 (_V 11 0x13d0224032301200618011101060103014204410244) (_J 35 (_V 24 0x10ef30cc2b7a35c0ad68d702b428d70ab4a35c2ac51ae0aa85815503a416a3e00e8f62d029f134cc40e7860d22039d02bee00e701d9de039a033a450e5809116c3930aaf420e3d0bac7c38c06700a200ba41c3822b423f0f0b980c2c005d20e0efd55e8403be) (_J 35 (_V 4 0x123010301400244) (_J 35 (_V 4 0x13c01230102023f) (_J 35 (_V 25 0x43bcc330ade8d702b5a35c0ad0a35c2ad28d70ab146b82aa1605540e909b1ce43a3d8b40a7c4d331039e1834880e740afb8039c0767780e6809116c39316a3e00e4408e74838d530e780e3019c028816a3e00e18828fb43833b65980f096a3e003c11dfe6d0f01051f683c4) (_J 35 (_V 9 0x23c0524052305180116040f0402083f203e) (_J 35 (_Z 13 35) (_J 35 (_V 3 0x123010f083e) (_J 35 (_V 26 0x10ef30cc2b7a35c0ad68d702b428d70ab4a35c2ac51ae0aa85815503a426c7390e8f62d029f134cc40e7860d22039d02bee00e701d9de039a290b940e4c5a8f803914b54a00e3d4c39e038c06700a205a8f80386476b260e0ced96603c25a8f800f051316983c0025aa50012fa3b59303c4) (_J 35 (_V 9 0x73c05240523051801160514060d0902123f) (_V 26 0x50ec0ff3fc3b70330cc0ed40cc3303b4cc330ab730cc2ac0198660ea9b86a903a4607fd40e8c10ee1039f7906a80e7436e98039c2505580e689b1ce43960b55c70e4dc4cd803918ffbca0e3f7590ec38c20300a21c4cd803860816bd0e0d9c5f6c3c201c4cd80130521a6bc3c0047fde5012f840b5e83c4)))))))))))))))))))) (_C 2 2 (_V 20 0x30ff943bc013b28d70ad633282a4362d0a7c134cc439e060d220e76bee029c01d9de0e688a7b8439809e4db0e561b8429305a8f80e472edc28d05ea380e30067028805a8f80e182db6b838216db5c0f085a8f803c1) (_J 35 (_J 23 (_J 34 (_Z 64 34) (_J 34 (_V 21 0x13b28d70ad427936c3a2362d0a7c134cc439e060d220e76bee029c01d9de0e681605543970a6bbc0e4c16a3e039112fdff0e3c17a8e038c019c0a2016a3e03861240e30e0c2560443802481c60f085a8f803c1116eac0f025fbfe03be) (_J 34 (_V 21 0x53bcc330ad4764c603a31ad3260e88043b8439f181ff50e787906a839d036e980e7025055839a1b86a90e5c27936c39602a2650e4c7133603912398d90e3c20302881c4cd80e1808e2f03830471780f09c4cd803c111e75f0f0004731b204be) (_J 34 (_Z 23 34) (_V 21 0x53bcc330ad40affc83a31e41aa0e88043b8439f181ff50e780dba6039c0941560e686e1aa439709e4db0e580a89943931c4cd80e448e636438f1ad3260e3020302881c4cd80e1808e2f03830471780f09c4cd803c111e75f0f0004731b204be))))) (_V 21 0x43ba35c0ad762d029f134cc40e7860d22039d02bee00e701d9de039a2212170e5c160554395242d9b0e4c5a8f8039140f5520e3c5ea38038c06700a205a8f80386387f8d0e0c7f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be)) (_J 35 (_V 4 0x13c01230120010c) (_J 35 (_V 11 0x23c0523052001160511040f0506010302421441203e) (_J 35 (_J 34 (_Z 64 34) (_J 34 (_V 21 0x43ba35c0ad488485c3a2d8b40a7c4d331039e1834880e740afb8039c0767780e68160554395242d9b0e4c5a8f8039140f5520e3c5ea38038c06700a205a8f80386387f8d0e0c7f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be) (_J 34 (_V 19 0x13b28d70ad41605543a405a8f80e8c2a760c3a2362d0a7c134cc439e060d220e76bee029c01d9de0e6b631c29686e10a4c0a5d9438f05ea380e300670288b00c0a08bd2c2c00160180efc52eca03be) (_J 34 (_V 20 0x30ff943bc013b28d70ad633282a4229ee10e88d8b429f04d3310e7818348839dafb80a7007677839a09e4db0e561b8429305a8f80e472edc28d05ea380e30067028805a8f80e182db6b838216a3e00f045b6d703bf) (_V 18 0x5d91dc3bd143b0330cc0ed509a9c83a37906a80e8810ee1039f607fd40e7836e98039c2505580e682db8dc3960422320e542a26503931dce900e3d7b9fa438c20300a213b3c843800670220f03b9d2003be))))) (_J 35 (_V 4 0x123010302420140) (_J 35 (_V 4 0x13c01230102023f) (_J 35 (_J 34 (_Z 64 34) (_J 34 (_V 21 0x43ba35c0ad488485c3a2d8b40a7c4d331039e1834880e740afb8039c0767780e68160554395242d9b0e4c5a8f8039140f5520e3c5ea38038c06700a205a8f80386387f8d0e0c7f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be) (_J 34 (_V 20 0x4eca35c2b50581550e9027936c3a30ed9660e88d8b429f04d3310e7818348839dafb80a7007677839a86e10a4c16a3e0391cbb70a3417a8e038c019c0a2016a3e0386085c080e0c42e0403c216a3e00f041e27443c0) (_J 34 (_V 20 0x30ff943bc013b28d70ad633282a4229ee10e88d8b429f04d3310e7818348839dafb80a7007677839a09e4db0e561b8429305a8f80e472edc28d05ea380e30067028805a8f80e182db6b838216a3e00f045b6d703bf) (_V 20 0x1605543bd043ba35c0ad44c53683a31834880e8b62d029f134cc40e780afb8039c0767780e6b2edc296021b840e4c2e84d839112278b0e3019c02880ba1360e184cfa683831663070e0099f4d03c22e84d80f044634b03c0))))) (_J 35 (_V 9 0x23c0524052305180116040f0402083f203e) (_J 35 (_Z 13 35) (_J 35 (_V 3 0x123010f083e) (_J 35 (_J 34 (_Z 64 34) (_J 34 (_V 21 0x43ba35c0ad488485c3a2d8b40a7c4d331039e1834880e740afb8039c0767780e68160554395242d9b0e4c5a8f8039140f5520e3c5ea38038c06700a205a8f80386387f8d0e0c7f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be) (_J 34 (_V 21 0x13b28d70ad41605543a409e4db0e8c3b65983a2362d0a7c134cc439e060d220e76bee029c01d9de0e6829aef039305a8f80e444bf7fc38f05ea380e30067028805a8f80e1849038c3832481c60f085a8f803c1116eac0f025fbfe03be) (_J 34 (_V 20 0x30ff943bc013b28d70ad633282a4229ee10e88d8b429f04d3310e7818348839dafb80a7007677839a09e4db0e561b8429305a8f80e472edc28d05ea380e30067028805a8f80e182db6b838216a3e00f045b6d703bf) (_V 21 0x1b86a90ef450ec0cc3303b57906a80e8810ee1039f607fd40e7836e98039c2505580e685c3db43960a89940e4ce898383914c53680e3d6b16dc38c20300a20e8983838613e59a0e0c421b8438027cb340f0ba260e03c13198280f00098a6d004be))))) (_J 35 (_V 8 0xc3c0523052001160514060d0902123f) (_J 23 (_V 21 0x53bcc330ad40affc83a4181ff50e8c043b8439f1e41aa0e740dba6039c0941560e68631adc39709e4db0e580a89943931c4cd80e448e636438f1d93180e3020302881c4cd80e1808e2f03830471780f09c4cd803c111e75f0f0004731b204be) (_V 21 0x43ba35c0ad44d33103a3d8b40a7c60d22039d02bee00e701d9de039a2212170e5c160554395242d9b0e4c5a8f8039140f5520e3c5ea38038c06700a205a8f80386387f8d0e0c7f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be)))))))))))))))))) (_C 4 0 (_C 9 2 (_J 53 (_C 16 (-1) (_V 3 0x11c01040242) (_C 24 (-5) (_J 57 (_V 25 0xda66a0ef408ec57d6ec3b951ae0ad546b82b40a94c40ec02b99c83ae0ae6720eaca35c2aa0a6eac0e81b16829f09a6620e7830691039d015f700e700ecef039a2b96fe0e602762c03941712a40e340ce02880ffae40e1c3feb9038501d1fa0e0454a6203c33feb900f042f05b03c0) (_J 57 (_Z 64 57) (_J 57 (_V 24 0x33b44c3bd043b06c9c70ee68d702b5a35c0ad0a35c2ad28d70ab146b82aacc330a9b62d029f134cc40e7860d22039d02bee00e701d9de039a1daef80e6009116c3930fcd600e342aef3438c06700a200cd9183870336460e142ae7ac3800cd9180f040a96003c0) (_C 22 3 (_J 54 (_Z 64 54) (_J 54 (_V 3 0x13601200140) (_J 54 (_V 13 0x23603320130012e012b022a0113020f03030243063f103e0444) (_J 54 (_C 2 4 (_V 13 0x13d0336032004180314060d0207020505020101084108400a45) (_C 16 2 (_V 14 0x3320130012e012b022a021c0113020f03030243103e044606450444) (_V 25 0xa94930ef40cedea142b57a850ad1ea142ae7a850aac05be3c3aaa2870a7c39e64c39e1227660e7416366839a19ce4d0e63d42829406fbfa0e341ca85438c04d40a2010b8f8387042e3e0e14076f2838306df0d0e0042e3e03c120560b001079403c603b7940f140992643c4))) (_C 2 4 (_V 13 0x13d033603300320041802070205020201010643084105400445) (_C 16 2 (_V 14 0x3320130012e012b022a021c0113020f03030243103e044606450444) (_V 25 0x2986190ef430edea142b90264990ed807a8503b501ea140ed1ea142adf50a0aa80a287039f39e64c0e7922766039d1636680e699021a0398016f8f0e505c9ad838d1d74870e304d402880f20920e1c3c824838506a2f50e0c7452683803c82480f0405362c3c01079400f183517a83c5))))))) (_V 24 0xb51f03bd013b028a390ee4a35c2b528d70ad0052ea43b0028a390eb413ae6c3a903feb90e993e802a0362d0a7c134cc439e060d220e76bee029c01d9de0e6817426c39803111a0e4c11c64838f0315bc0e3006702880297520f0fe4002c0238c900ef82800343c4))))) (_C 26 1 (_C 9 1 (_V 25 0xa94930ef40cedea142b502df1e0ed1ea142ae7a850aac05be3c3aaa2870a7c39e64c39e1227660e7416366839a19ce4d0e63d42829406fbfa0e341ca85438c04d40a2010b8f8387042e3e0e14076f2838306df0d0e001324c83c4041e500f0881582c003b7940efc42e3e03c5) (_J 57 (_C 11 0 (_V 3 0x10b02460145) (_C 24 0 (_V 26 0x3699a83bd023b15f5bb0ee546b82b551ae0ad02a53103b00ae6720eb82b99c83ab28d70aa829bab03a06c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e68ae5bf839809d8b00e505c4a9038d03380a243feb903870ffae40e140747e83813feec80f042f05b03c01529880f1c19c02c6) (_C 26 (-1) (_V 4 0x234012a01280448) (_C 7 5 (_V 11 0x13d0320041801110106010301010240023f03490445) (_V 24 0x57ff03bd013b28d70ae4a35c2b528d70abcd8b429f04d3310e7818348839dafb80a7007677839a86e10a4c0594292a2e00a341228f038c019c0a240a28e4387028a390e141a60643800a2a800f06ab142c00573390f2546b82c851ae0b1c0ce02c6))))) (_J 57 (_Z 64 57) (_J 57 (_V 25 0xca9020ef410ec1d47a43b9a35c0ad68d702b4cc330abca35c2ad28d70ab146b82aad8b40a7c4d331039e1834880e740afb8039c0767780e68727ad039802445b0e4c43769038d0affde0e3019c028802ae240e1c0ab8903850c0e400e000661983c30ab8900f040a96003c0) (_C 16 0 (_V 26 0x4eca35c2b5f50a0ad03058b83b228d70ab8a35c2ab7a850aa8d8b429f04d3310e7818348839d0a94930e7007677839a0a42e50e4c16055439205a8f80e444b54a038f05ea380e30067028805a8f80e1849038c3830958110e000661983c42481c60efe5aa5003be13c9b60f185a8f803c5) (_C 22 2 (_C 11 0 (_V 3 0x10b02480145) (_C 24 (-4) (_V 26 0x1b4cd43bd013b28d70ad4a35c2b4054a620ec015cce43ae0573390eac2c3d243aa0537560e80d8b429f04d3310e7818348839dafb80a7007677839a15cb7f0e6013b1603940b89520e34067028907fd720e1c1ff5c8385e8fd0a047fdd903c105e0b60f002a53103c903380b2057d6ec3c7) (_C 26 0 (_C 24 (-2) (_V 26 0x1b4cd43bd013b28d70ad4587a483b4054a620ec015cce43ae0573390eac2c3d243aa0537560e80d8b429f04d3310e7818348839dafb80a7007677839a15cb7f0e6013b1603940b89520e34067028907fd720e1c1ff5c8385e8fd0a047fdd903c105e0b60f002a53103cb2beb760f280ce02c8) (_C 7 5 (_V 11 0x13d0320041801110106010301010240023f034c0445) (_V 26 0x155c643bd043b28d70ae68d702b5a35c0ad330cc2af28d70ab546b82aad8b40a7c4d331039e1834880e740afb8039c0767780e6809116c393a8f00a4808e74838d1251c70e3019c02890a000d0e1c2800343851ab2120e00a01a903c1034e700f0057d6ec3cc0198660f2c33802c8))) (_C 7 5 (_V 11 0x13d0320041801110106010301010240023f034b0445) (_V 25 0x297210ef408eca35c2b951ae0ad5ea142af28d70ab5b16829f09a6620e7830691039d015f700e700ecef039a0136990e4e9898292f4120a3424f53c38c03380a2413ae6c38704eb9b0e1436078038013b1a40f0407e3983c00b0f490f2e8d702caf50a0b2419c02c8))))) (_V 26 0x4ec17b3283b928d70ad4a35c2b40615a10ebc17b3283ad0bb0bd0ea4d8b429f04d3310e7818348839d0196af0e6c07677839a042d440e4c16055439205a8f80e441aa79838f05ea380e30067028805a8f80e182560443800c2b420f0c18aad43c0354f300ef85e29443c7048cce0f185a8f803c5))))))) (_J 57 (_V 4 0x139023301290444) (_J 57 (_Z 64 57) (_J 57 (_V 23 0x5a8f80ef408ec0ffae43b951ae0ad40ece203b30167670ebc0456e43ad0115b90eb00767103a96c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e682e84d839802237b0e4c1c5f0038d062b780e300ce0288075e320e002029b03c402cece0f0c054b003c0) (_V 24 0x16a3e03bd023b01c5710ee546b82b50672680ece73442b202171f0ebc0715c43ad0339340ea5b16829f09a6620e7830691039d03b3bc0e682e84d83980173c30e4de6f828d062b780e300ce028801ef910e0c1d78c83800d882c0f1010b8f83c302bee00f080f7c883bf))))))) (_C 16 (-1) (_V 3 0x11c01040242) (_C 9 1 (_V 20 0x2a524c3bd033b7a850ad68a1c29f0e79930e78489d9839d058d9a0e686739343987a850a501a05d438d072a150e301350288042e3e0e1c10b8f838501dbca0e0c1b7c34380041e500f0a6b6c2c003b7940efc42e3e03c3) (_C 11 0 (_V 3 0x10b02440143) (_C 7 5 (_V 11 0x13d0320041801110106010301010240023f03450443) (_V 20 0x6234c3bd013b28d70ad4d8b429f04d3310e7818348839dafb80a7007677839aa1f70a621b84293cbb70a3411859438c019c0a240acc4038702b3100e141919ac3800acddc0f0748dc2c0054a620f140ce02c4)))))) (_J 53 (_J 57 (_J 33 (_Z 13 33) (_J 33 (_V 3 0x121010f083e) (_J 33 (_V 4 0x13201210103023f) (_V 24 0xc46983bd023bcc330ae546b82b551ae0ad146b82ae51ae0aaca35c2aa0a94c40e85b16829f09a6620e7830691039d015f700e700ecef039a0143ee0e62f050293052ea40e4407a47038d08c2ca0e300ce0288052ea40e1807e04838014ba900f04054b003c0)))) (_J 57 (_Z 64 57) (_J 57 (_V 22 0xe266c03bd143b1eba9d0ee40cc3303b50330cc0ed330cc2adcc330ab00661983aa03fcff0e9810ee1039f607fd40e79e41aa039d0dba600e7094156039a744c1c0e601345a43960b55c70e4cd542c038d3db2b00e3080c02882d99e80e000e62b83c0) (_J 33 (_Z 13 33) (_J 33 (_V 3 0x121010f083e) (_J 33 (_V 4 0x13201210103023f) (_C 2 5 (_V 25 0x43b28d70ae68d702b5a35c0ad0a35c2ad51ae0aab30cc2a626c7390e8408cca03a0d8b40a7c4d331039e1834880e740afb8039c0767780e6809116c3931605540e485a8f803910239d20e345ea38038c06700a205a8f8038606234c0e08311a603c25a8f800f048405203c0) (_C 16 5 (_V 26 0x10eca35c2b9a35c0ad68d702b42ec0520ec8a35c2ad51ae0aab30cc2a6d8b40a7c4d331039e1834880e74a6186439c0767780e68a42e503931605540e485a8f803914b54a00e3c5ea38038c06700a205a8f80386476b260e0c9250443808ed64c0f096a3e003c1025aa50012f93639c83c3) (_V 22 0x2d47c03bd043b28d70ae68d702b5a35c0ad0a35c2ad51ae0aab30cc2a60768bb0e8762d029f134cc40e7860d22039d278e0a701d9de039a17426c0e614bdc2940768760e34315bc038c06700a201a1dd838002a5800f0014ba903c3))))))))) (_J 33 (_Z 13 33) (_J 33 (_V 3 0x121010f083e) (_J 33 (_V 4 0x13201210103023f) (_V 19 0x188d30ef404eca35c2b5054a620e84d8b429f04d3310e7818348839dafb80a7007677839aa1f70a621b842930297520e472edc28d0461650e3006702880297520e1bf0242800a5d480f0748dc2c0)))))) (_C 9 2 (_J 53 (_J 34 (_Z 64 34) (_J 34 (_V 23 0x5a8f80ef408ed46b82b551ae0ad0a35c2aa28d70a9d46b82a6027d200e89b16829f09a6620e7830691039d015f700e700ecef039a0ba1360e600e2b8839303b4800e3c18ade038c03380a201da2ec38306e3ad0e001857ec3c00ed1760efc7690003be) (_J 34 (_C 16 1 (_V 24 0x2d47c03bd043ba35c0ad68d702b428d70ab4a35c2ac51ae0aab30cc2a60df0310e8b62d029f134cc40e7860d22039d0790490e701d9de039a17426c0e601c57103930769000e3c315bc038c06700a203b45d838309a2d20f0830afd83c01da2ec0efced20003be) (_C 22 3 (_V 25 0xa42e50ef40cedea142b57a850ad1ea142ae7a850aac05be3c3aa0782690e8a8a1c29f0e79930e78489d9839df50a0a7016366839a1887950e6014479838d077bc30e301350288038ae20e1c0e2b883850374300e0c0992643c302343c0f0838ae203c10178100f001ba1803bf) (_V 23 0x5a8f80ef4054b003bc023b51ae0ad546b82b403c8c90eb40f23243ac073fe40ea41069dc3a60343bb0e89b16829f09a6620e7830691039d13c70a700ecef039a0ba1360e600e2b8839303b4800e3c18ade038c03380a203b45d83c30297520f087690003be))) (_J 34 (_V 25 0xced130ef410ee8d702b5a35c0ad0a35c2ad28d70ab146b82aacc330a9876bbe03a2d8b40a7c4d331039e1834880e740afb8039c0767780e6809116c3930239d20e342aef3438c06700a200cd9183870336460e141b271c3830ab9eb0e003364603c10424470f00364e383bf) (_V 25 0xced130ef410ee8d702b5a35c0ad0a35c2ad28d70ab146b82aacc330a9860d2203a2d8b40a7c4d331039e02bee00e701d9de039a1daef80e6009116c3930239d20e342aef3438c06700a200cd9183870336460e141b271c3830ab9eb0e003364603c10424470f00364e383bf))))) (_J 34 (_Z 64 34) (_J 34 (_V 19 0x2d47c0ef404eca35c2b50167670e88d8b429f04d3310e7818348839dafb80a7007677839a05d09b0e6007b9203930203170e3c0c56f038c019c0a201069dc38303af190e000d21003c00834ee0efc4062e03be) (_J 34 (_V 20 0xd31243bd013b28d70ad40afdfc3a2362d0a7c134cc439e060d220e76bee029c01d9de0e681ebf3c39886e10a4f2edc28d029def0e300670288ef9a0a1fbe6828501c3760e0c0ef9a03c1f13f0b000e1bb03bf) (_J 34 (_V 20 0xd31243bd013b28d70ad41ebf3c3a2362d0a7c134cc439e060d220e76bee029c01d9de0e6a1b84293cbb70a340a77bc38c019c0a23be68287ef9a0a14070dd838302bf7f0e000ef9a03c1f13f0b000e1bb03bf) (_V 20 0xd31243bd013b28d70ad41834883a2362d0a7c134cc439eafb80a7007677839a07afcf0e621b84293cbb70a340a77bc38c019c0a23be68287ef9a0a14070dd838302bf7f0e000ef9a03c1f13f0b000e1bb03bf)))))) (_J 53 (_J 33 (_Z 13 33) (_J 33 (_V 3 0x121010f083e) (_J 33 (_V 4 0x12101030140023f) (_J 23 (_C 2 4 (_V 25 0x8c8cc0ef010ee8d702b5a35c0ad0a35c2ad28d70ab146b82aacc330a9808cca03a426c7390e8762d029f134cc40e7860d22039d02bee00e701d9de039a13d22c0e5c09116c39316a3e00e4408e74838d17a8e00e3019c028816a3e00e18188d303820c46980f096a3e003c1) (_C 16 4 (_V 26 0x10ee8d702b5a35c0ad0a35c2ad28d70ab146b82aacc330a9b62d029f134cc40e7860d22039d2986190e701d9de039a1605540e5ca42e5039316a3e00e452d528038f17a8e00e3019c028816a3e00e191dac983832494110e023b59303c25a8f800f051316983c0025aa50012f93639c83c3) (_C 22 3 (_J 58 (_V 24 0xc46983bd0152c00ef008ef30cc2ba51ae0ad546b82b451ae0ab946b82ab28d70aa82a53103a16c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e68050fb8398bc140a4c14ba9039101e91c0e34230b2838c03380a2014ba9038601f8120e0052ea403c1) (_J 58 (_Z 64 58) (_J 58 (_V 22 0x3899b03bd80120af014ec1f86d03bacc330ad730cc2b4cc330abb30cc2ab0264990ea8043b8439f181ff50e787906a839d036e980e7025055839a1d13070e60059d9c39601d6320e4c3bb24838d0f6cac0e30203028813482e0e000ff3fc3c4) (_J 34 (_Z 64 34) (_J 34 (_V 3 0x122011b0243) (_J 34 (_V 22 0x16a3e03bd0152c00ef008ed46b82ba51ae0ad546b82b451ae0abbd4282aa0343bb0e881069dc3a16c5a0a7c26998839e0c1a440e744f1c29c03b3bc0e682e84d83988f950a501201b838d062b780e300ce02880198660f100a5d483c3) (_J 34 (_Z 23 34) (_V 24 0x9139c3bda9600af004eca35c2ba28d70ad4a35c2b428d70ab9ea142aa060d220e880dd0c03a1362d0a7c134cc439e51ae0a7007677839a0392470e60047ca839101b0a20e340e954438c019c0a20047ca8386015a130e0011f2a03c1cc330b12f0502c3)))))))) (_V 25 0x188d30ef6a5802bc013b28d70ad4a35c2b405218b0eb414862c3ac0a1a3f0ea41529883a6362d0a7c134cc439e060d220e76bee029c01d9de0e6a87dc29805a86c0e4c0a5d4839109a0360e3c11859438c019c0a200a5d48386fc090a002975203c14d01b00ef85175543c4)))) (_V 25 0x23b51ae0ad546b82b428d70aa8a35c2a751ae0a99b16829f09a6620e7830691039d015f700e700ecef039a1378080e5c5217283930b02aa0e482d47c039125aa500e3c2f51c038c03380a202d47c038623b5930e0c48d6743802d47c00f045d80a43c0476b260efc04b54a004be))))) (_J 33 (_Z 13 33) (_J 33 (_V 3 0x121010f083e) (_J 33 (_V 4 0x12101030140023f) (_J 34 (_Z 64 34) (_J 34 (_V 21 0x13b28d70ad427936c3a2362d0a7c134cc439e060d220e76bee029c01d9de0e6829aef03930581550e4816a3e039112fdff0e3c17a8e038c019c0a2016a3e03861240e30e0c25604438016a3e00f042fb55c3c02481c60efe5fbfe03be) (_J 34 (_V 19 0x188d30ef748dc2bc013b28d70ad7f0242a2054a620e84d8b429f04d3310e7818348839dafb80a7007677839aa1f70a621b842930297520e472edc28d0461650e3006702880297520e182975203c1) (_J 34 (_V 18 0xb51f03bd013b28d70ad417426c3a20167670e84d8b429f04d3310e7818348839dafb80a7007677839a86e10a4f2edc28d0315bc0e300670288014ba90e0c091ec838079720b000a5d483bf) (_V 19 0x188d30ef748dc2bc013b28d70ad41834883a2054a620e84d8b429f04d3310e7abee029c01d9de0e6a87dc29886e10a4c0a5d48391cbb70a3411859438c019c0a200a5d48386fc090a002975203c1)))))))))))) (_C 2 3 (_V 10 0x43c0120041801150114020e01040302063f103e) (_C 4 0 (_J 53 (_C 15 0 (_V 4 0x11a010e1041083e) (_C 13 2 (_V 22 0x87d7403bd0c3b01ea140ed407a8503b4f50a0aabd4282a701ea140e980a287039f39e64c0e7922766039d083ca00e720175803980ea50a583a961c39506528c0e4c3b39f038f2504d00e304d402881a674e0e01d9cf803c20163668013041f4cd83c0) (_C 2 8 (_C 16 (-1) (_V 3 0x11c01040244) (_C 11 3 (_V 26 0x2f51c03bd023b51ae0ad546b82b428d70aa8a35c2a751ae0a9815cd0c3a06c5a0a7c26998839e0c1a440e74913c583980ef7860e5076725038e315bc00e2c0ce02880c56f00e1c315bc03850ea5d80e105dc2743822ee13a0f0fb392803c23b3bc00f0478da803c062b7800f140afb803c4) (_C 24 (-17) (_V 9 0x13001260220041801150202044304400246) (_C 26 3 (_V 27 0x5a8910ef408ed46b82b501ea140ed146b82ae51ae0aafd4282aa6c5a0a7c26998839e0c1a440e74717598398042f730e568d70294ce11f4400a3818af7c38c03380a273818115da0382032f8d0e0022bb403c307a2000f08ecef003c105aa280f000cc3303c706700b140afb803c4) (_V 26 0x16a2443bd023b51ae0ad546b82af51ae0a9db16829f09a6620e7830691039d19cff60e600e305c39551ae0a533845439028e062bdf0e300ce0289ce0603b40c0e080e04ec3800768180f0c0a1c803c23b3bc00f04141b303c0a35c0b1e8d702c606700b140afb803c4))))) (_V 22 0x16a3e03bd023b51ae0ad546b82b4012a1b0ec8a35c2aa28d70a9d46b82a66c5a0a7c26998839e0c1a440e74057dc039c03b3bc0e683ce3d839851700a5b97c0295010dc20e4c18ade038c03380a200767ec38304668d0e000ecfd83c3)))) (_C 15 0 (_V 4 0x11a010e1041083e) (_V 17 0x87d740ef40cedea142b5a2870a7c39e64c39e1227660e74083ca039c0361f10e6884d4e43980ddf0a580fc3683950194a30e4c2504d038c04d40a201b5c5838022ba900f04096b9c3c0))) (_J 53 (_C 15 0 (_V 4 0x11a010e1041083e) (_J 55 (_V 4 0x13701030140023f) (_J 55 (_Z 64 55) (_J 55 (_V 22 0x19785c03bd243b1eba9d0edc16f8f03b505be3c0ed005be3c3ad016f8f0eb00b7c783aa072dcb0e981e795039fadb2e40e7b67632039d18b5e00e70b1add039ad155cc0e603b45d83960a536a0e51bc39c038c39f00a20cd69ac38001637c4013041745b03c0) (_J 55 (_V 21 0x10fae80ef40fe1003bc063b0ea50b083509303b7f50a0ad7d4282b47a850aa9ea142a7f50a0a9805143839f1cf3260e78913b3039d041e500e701d9cf839a40868e0e601da2ec3950337eb0e4c4a09a038c09a80a20ecfd803c1) (_J 56 (_V 4 0x13801030140023f) (_J 56 (_Z 64 56) (_J 56 (_J 34 (_Z 64 34) (_J 34 (_Z 34 56) (_J 34 (_V 22 0x19785c03bd243b1eba9d0ee01cb72c3b705be3c0ed416f8f03b4016f8f0eb405be3c3ac02df1e0ea8ea20d83a2079e540e7eb6cb9039ed9d8c80e7462d78039c2c6b740e6b4557303980ed1760e58294da83946f0e700e30e7c028801637c4013041745b03c0) (_J 34 (_V 22 0x87d7403bd07f0800ef030ed74ec2b80264990edc07a8503b501ea140ed1ea142ad7a850ab3d4282aa810d1c0e880a287039f39e64c0e7922766039d083ca00e703b39f039a0ed1760e5419bf583932504d00e304d402881d63b60e01d9fb003c1) (_V 22 0x19785c03bd243b1eba9d0ee01cb72c3b705be3c0ed416f8f03b4016f8f0eb405be3c3ac02df1e0eab6763203a2079e540e7eb6cb9039e18b5e00e70b1add039ad155cc0e603b45d83960a536a0e51bc39c038c39f00a20ea20d838001637c4013041745b03c0))))) (_J 56 (_V 22 0x87d7403bd07f0800ef030ec758ed83b80264990edc07a8503b501ea140ed1ea142ad7a850ab3d4282aa028a1c0e7ce7993039e489d980e7420f28039c0ece7c0e6a0434703980ed1760e5419bf583932504d00e304d402885d3b0a11d9fb003c1) (_C 13 2 (_V 23 0x65e1700ef490ec1cb72c3b805be3c0ed416f8f03b4016f8f0eb405be3c3ac02df1e0ea81e795039fadb2e40e7b67632039d18b5e00e734557303980ed1760e58294da83942c6b740e3dbc39c038c39f00a207aea743843a88360e0010a8ce004c105d16c0f00058d6e804c2) (_C 0 0 (_C 2 7 (_V 9 0x73c01160514060e05040902124405433042) (_J 34 (_Z 64 34) (_J 34 (_C 13 3 (_V 24 0x2d47c03bd043bcc330ae28d702b5a35c0ad0a35c2ad28d70ab146b82aa04d1690e8b62d029f134cc40e7860d22039d02bee00e701d9de039a17426c0e601c57103930769000e3c315bc038c06700a203b45d83830ebc640e0030afd83c03b48000f14768bb03c4) (_V 23 0x65e1700ef490ec1cb72c3b805be3c0ed416f8f03b4016f8f0eb405be3c3ac02df1e0ea81e795039fadb2e40e7b67632039d18b5e00e710a8ce039ad155cc0e603b45d83960a536a0e5058df1038e6f0e700e30e7c02881eba9d0e10ea20d838005d16c0f02c6f8803c5)) (_J 34 (_Z 67 34) (_J 34 (_V 22 0x87d7403bd07f0800ef030ec0992643b801ea140ed407a8503b47a850ab5ea142acf50a0aaa0434703a2028a1c0e7ce7993039e489d980e7420f28039c0ece7c0e683b45d8395066fd60e4c94134038c13500a2174ec2841d63b60e01d9fb003c1) (_V 23 0x21f5d00ef430ec0992643b801ea140ed407a8503b47a850ab5ea142acf50a0aa92276603a2028a1c0e7ce7993039e083ca00e7058d9a039a45c7440e600ed20039602bacc0e4c94134038c13500a201049143840b1be20e0c66bab03800a94620f0058df103c4)))))) (_V 22 0x87d7403bd07f0800ef030ec0992643b801ea140ed407a8503b47a850ab5ea142acf50a0aa80a287039f39e64c0e7922766039d083ca00e703b39f039a810d1c0e603b45d8395066fd60e4c94134038c13500a2174ec284767ec00f04758ed83c3)))))))))))) (_C 15 0 (_V 4 0x11a010e083e1041) (_V 17 0x19785c0ef424ec05be3c3b501e7950e7cadb2e439e3676320e7418b5e039c0a25d30e68d155cc398041a770e580c8f2c3941bc39c0e3039f028807e1b40e10328e38380d0ff0b01a0bec03c1)))))) 62 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr10.1,rr10.2⟩⟩,⟨⟨rr11,rr12⟩,⟨rr14.1,⟨rr14.2,rr15⟩⟩⟩⟩,⟨⟨⟨rr16,rr17.1⟩,⟨rr17.2,⟨rr2,rr20⟩⟩⟩,⟨⟨rr21.1,rr21.2⟩,⟨rr22.1,⟨rr22.2,rr23⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr24.1,rr24.2⟩,⟨rr25,rr26⟩⟩,⟨⟨rr27,rr3⟩,⟨rr30.1,⟨rr30.2,rr31.1⟩⟩⟩⟩,⟨⟨⟨rr31.2,rr32⟩,⟨rr33,⟨rr35,rr36⟩⟩⟩,⟨⟨rr37,rr38⟩,⟨rr39,⟨rr4,rr41⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr42,rr43⟩,⟨rr44,rr45.1⟩⟩,⟨⟨rr45.2,rr46⟩,⟨rr47,⟨rr48.1,rr48.2⟩⟩⟩⟩,⟨⟨⟨rr49.1,rr49.2.1⟩,⟨rr49.2.2,⟨rr5,rr50.1⟩⟩⟩,⟨⟨rr50.2,rr51⟩,⟨rr52,⟨rr53,rr54⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr55,rr56⟩,⟨rr57,⟨rr6,rr9⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem R75x191
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8 ≤ r → w ≤ r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0 ≤ cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1 ≤ cr)
 (markn:0 ≤ mark)
 (puren:0 ≤ pure)
 (outn:0 ≤ out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1 ≤ mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1 ≤ pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1 ≤ out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i ≤ fer)
 (ferPar:fer%2=e)
 (ferHi:fer ≤ r)
 (syLo:0 ≤ sy)
 (syHi:sy ≤ 1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a) ≤ ch)
 (contact2:M-(M-w)%2 ≤ ch)  (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i) (pol:g=0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (src:g=0 → e=1 → i+v=0) (ni:0<g → i ≤ e) (vm:v=1 → a=1 ∧ 2 ≤ M) :
 0 ≤ (10009)*i+(-6585)*b+(-9998)*v+(5827)*k+(2478)*r+(4881)*e+(-4177)*w+(-801)*g+(67)*(a-a%2)+(803)*(4*D)+(1265)*(g-g%16)+(3146)*mark := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 have mn := mm.raw
 have mo := mm.odd
 have mt3 := mm.third
 have mev := mm.even
 have mze := mm.zero

 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1) := fun p=>msm g0 p.1 p.2
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr14:4*(u-z/4) ≤ k-r+w ∧ k-r+w ≤ 4*(u-z/4) := by clear * - ord zd;omega
  have rr17:2*((u-z/4)/2) ≤ (u-z/4) ∧ (u-z/4) ≤ 2*((u-z/4)/2)+1 := by clear * - ii zd;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr20:0 ≤ g ∧ g ≤ 0 := by clear * - g0;omega
  have rr21:w ≤ r+i := by clear * - wi;omega
  have rr25:r-k-w ≤ 4*D ∨ k-r+w ≤ 4*D := by clear * - zl;omega
  have rr27:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w := by clear * - mz;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr33:0 ≤ mark := by clear * - markn;omega
  have rr38:1+(10009)*i+(-6585)*b+(-9998)*v+(5827)*k+(2478)*r+(4881)*e+(-4177)*w+(-801)*g+(67)*(2*(a/2))+(803)*(4*D)+(1265)*(16*(g/16))+(3146)*mark ≤ 0 := by clear * - bad g0;omega
  exact _go 22 (_B 8 (_B 4 (_B 2 (_B 1 (_L ((r-e)/2)) (_L r)) (_B 3 (_L e) (_L a))) (_B 6 (_B 5 (_L k) (_L w)) (_B 7 (_L u) (_L (z/4))))) (_B 12 (_B 10 (_B 9 (_L g) (_L b)) (_B 11 (_L i) (_L D))) (_B 14 (_B 13 (_L v) (_L (g/16))) (_B 15 (_L (a/2)) (_L mark))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_s _v1 _v2) (_m 2 _v0))) (_B 2 (_L (_le (_m 2 _v0) (_s _v1 _v2))) (_L (_p _v3)))) (_B 5 (_B 4 (_L (_le (_m 4 (_s _v6 _v7)) (_a (_s _v4 _v1) _v5))) (_L (_le (_a (_s _v4 _v1) _v5) (_m 4 (_s _v6 _v7))))) (_B 6 (_L (_al (_le (_s (_a _v3 (_m 2 _v8)) (_m 2 _v5)) _v4) (_le (_s _v1 (_m 2 _v5)) (_m 2 _v4)))) (_L (_le _v9 _v10))))) (_B 11 (_B 9 (_B 8 (_L (_p _v8)) (_L (_le _v8 (_n 0)))) (_B 10 (_L (_le _v5 (_a _v1 _v10))) (_L (_al (_le (_s (_s _v1 _v4) _v5) (_m 4 _v11)) (_le (_a (_s _v4 _v1) _v5) (_m 4 _v11)))))) (_B 13 (_B 12 (_L (_al (_le _v1 (_n 0)) (_al (_le (_n 2) _v1) (_al (_le _v5 (_n 0)) (_le (_n 2) _v5))))) (_L (_p _v12))) (_B 14 (_L (_le (_m 16 _v13) _v8)) (_L (_le _v8 (_a (_m 16 _v13) (_n 8)))))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_le (_m 2 _v14) _v3)) (_L (_le _v3 (_a (_m 2 _v14) (_n 1))))) (_B 18 (_L (_p _v15)) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 _v10)) (_m (-6585) _v9)) (_m (-9998) _v12)) (_m 5827 _v4)) (_m 2478 _v1)) (_m 4881 _v2)) (_m (-4177) _v5)) (_m (-801) _v8)) (_m 67 (_m 2 _v14))) (_m 803 (_m 4 _v11))) (_m 1265 (_m 16 _v13))) (_m 3146 _v15)) (_n 0))))) (_B 21 (_B 20 (_L (_le (_a _v10 _v12) (_n 1))) (_L (_p _v2))) (_B 22 (_L (_p _v1)) (_L (_p (_a _v4 _v10)))))) (_B 27 (_B 25 (_B 24 (_L (_le (_a (_s (_m 4 _v12) (_m 3 _v10)) _v9) (_s (_m 2 _v4) _v5))) (_L _0)) (_B 26 (_L _0) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 5 (_J 10 (_C 13 (-1) (_V 3 0x10e01071018) (_C 14 (-1) (_V 3 0x11001020219) (_C 9 0 (_V 13 0x13870a5cc858190429526220a500848625029106460a284d8428906420a2028187f8429a010c0a667880298) (_E (_s _v6 _v7) (-1) (_V 15 0x47850a5d7d542944c2a0a4c1448f5c8291a6f80a303ebc28a16b10a1ce460286132b0a150054284132b0a0804015039b029e0a64062d40398) (_C 4 (-1) (_V 8 0x11701150313070c0103031c041b011a) (_E (_s _v6 _v7) 0 (_V 14 0x6a30a5c4c442940c820a4c0448312829103230a280c842881fb20a183344284132b0a70327029a86194f100a60cd1029d) (_V 14 0x6a30a5c4c4429413110a4c04483128291068f0a300c8c28a132b0a240c8428813160a18196828386194f100a6065a029d))))))) (_C 13 (-1) (_V 3 0x10e01071018) (_C 9 0 (_C 14 (-1) (_V 3 0x1100102021a) (_V 13 0x4e1c2970cbe0a58190429526220a500848625029106460a281b5428906420a202818043029a1fe10a667880298)) (_C 14 (-1) (_V 3 0x1100102021a) (_E (_s _v6 _v7) (-1) (_V 15 0x47850a5d7d542944c2a0a4c1448f5c8291a6f80a303ebc28a16b10a1ce460286132b0a1482dc284132b0a0a0b7029b029e0a68062d40398) (_C 4 (-1) (_V 8 0x11701150313070c0103031c041b0119) (_J 11 (_V 13 0x4c44294270e0a4c0448312829106a30a2c0c8c28a0d2e0a240c8428840f90a18679829c861a27400a653c40298) (_J 11 (_E (_s _v6 _v7) 0 (_V 14 0x8bd0a5c4c44294041a0a4c04483128291021a0a2c0c8c28a03210a2043f028604710a10337429c861a4f100a60471029d) (_V 14 0x6a30a5c4c4429413110a4c04483128291068f0a300c8c28a132b0a240c8428813160a183280283861a4f100a60ca0029d)) (_J 11 (_V 13 0x1a2c29513110a509c3829301120c4a0a4434b828b03230a280c842884e270a18679829c861a346e0a653c40298) (_C 0 0 (_V 14 0x35a42973f860a4c0c48937829132b30a2c25a428a4cd40a24258c2883fc20a18e4cc28032e00a70064829aed300a61c99829d) (_E (_s _v6 _v7) 0 (_V 15 0x22f4297152b0a50106829301120c4a0a440c8c28a03210a2043f028604710a1008682810cdd0a7218693c4029811c40a7810d029d) (_V 14 0x6a30a5c4c4429413110a4c04483128291068f0a300c8c28a132b0a240c8428813160a183280283861a4f100a60ca0029e)))))))))))) (_J 10 (_C 13 (-1) (_V 3 0x10e01071018) (_C 14 (-1) (_V 3 0x11001020219) (_C 9 0 (_V 13 0x13870a5cc858190429526220a500848625029106460a284d8428906420a2028187f8429a010c0a667880298) (_C 4 (-1) (_V 7 0x217011506130e0c0105061b021a) (_E (_s _v6 _v7) 0 (_V 14 0x6a30a5c4c442940c820a4c0448312829103230a280c842881fb20a18334428433440a704cac29b0c9c0a6a18653c40298) (_V 14 0x6a30a5c4c4429413110a4c04483128291068f0a300c8c28a132b0a240c8428813160a18196828319680a7218653c40298)))))) (_C 13 (-1) (_V 3 0x10e01071018) (_C 14 (-1) (_V 3 0x11001020219) (_C 9 0 (_V 13 0x4e1c2970cbe0a58190429526220a500848625029106460a281b5428906420a2028187f8429a010c0a667880298) (_C 4 (-1) (_V 7 0x217011506130e0c0105061b021a) (_J 11 (_V 13 0x4c44294270e0a4c0448312829106a30a2c0c8c28a0d2e0a240c8428840f90a18679829b27400a6a18653c40298) (_J 11 (_E (_s _v6 _v7) 0 (_V 14 0x8bd0a5c4c44294041a0a4c04483128291021a0a2c0c8c28a03210a2043f028604710a10337429b86194f100a60471029c) (_V 14 0x6a30a5c4c4429413110a4c04483128291068f0a300c8c28a132b0a240c8428813160a18328028386194f100a60ca0029c)) (_J 11 (_V 13 0x1a2c29513110a509c3829301120c4a0a4434b828b03230a280c842884e270a18679829b346e0a6a18653c40298) (_C 0 0 (_V 14 0x35a42973f860a4c0c48937829132b30a2c25a428a4cd40a24258c2883fc20a18e4cc28032e00a6c0648299ed300a61c99829c) (_E (_s _v6 _v7) 0 (_V 15 0x22f4297152b0a50106829301120c4a0a440c8c28a03210a2043f028604710a1008682810cdd0a6e18653c4029811c40a7410d029c) (_V 14 0x6a30a5c4c4429413110a4c04483128291068f0a300c8c28a132b0a240c8428813160a18328028386194f100a60ca0029d)))))))))))) 24 ⟨⟨⟨⟨rr10.1,⟨rr10.2,rr11⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨rr18,rr2⟩⟩⟩,⟨⟨⟨rr20.1,rr20.2⟩,⟨rr21,rr25⟩⟩,⟨⟨rr27,rr3⟩,⟨rr30.1,rr30.2⟩⟩⟩⟩,⟨⟨⟨⟨rr31.1,rr31.2⟩,⟨rr33,rr38⟩⟩,⟨⟨rr4,rr5⟩,⟨rr7,rr8⟩⟩⟩,⟨⟨⟨rr9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:4*u ≤ z+k-r+w ∧ z+k-r+w ≤ 4*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr19:w ≤ r+i ∨ 2*w+e ≤ r+2*g+2*i ∨ 10*w+4*e ≤ 8*r+8*g+10*i+4 := by clear * - ml;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:g ≤ r := by clear * - far;omega
  have rr27:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - far;omega
  have rr30:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a ∧ 2 ≤ M := by clear * - vm ii iv;omega
  have rr31:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr32:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr34:0 ≤ mark := by clear * - markn;omega
  have rr37:i ≤ e := by clear * - ni gpos;omega
  have rr38:g ≤ 7 ∨ 9 ≤ g ∨ r ≤ 7 ∨ w ≤ r+4+i := by clear * - limit;omega
  have rr43:1+(10009)*i+(-6585)*b+(-9998)*v+(5827)*k+(2478)*r+(4881)*e+(-4177)*w+(-801)*g+(67)*(2*(a/2))+(803)*(4*D)+(1265)*(16*(g/16))+(3146)*mark ≤ 0 := by clear * - bad gpos;omega
  exact _go 23 (_B 9 (_B 4 (_B 2 (_B 1 (_L i) (_L a)) (_B 3 (_L z) (_L k))) (_B 6 (_B 5 (_L r) (_L w)) (_B 7 (_L u) (_B 8 (_L D) (_L (u/2)))))) (_B 13 (_B 11 (_B 10 (_L e) (_L g)) (_B 12 (_L b) (_L (g/8)))) (_B 15 (_B 14 (_L v) (_L M)) (_B 16 (_L (g/16)) (_B 17 (_L (a/2)) (_L mark)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L (_p _v2)) (_B 4 (_L (_le (_m 4 _v6) (_a (_s (_a _v2 _v3) _v4) _v5))) (_L (_le (_a (_s (_a _v2 _v3) _v4) _v5) (_m 4 _v6)))))) (_B 7 (_B 6 (_L (_le (_n (-1)) _v7)) (_L (_le (_s (_m 2 _v8) _v6) _v7))) (_B 8 (_L (_le (_m 2 _v8) _v6)) (_B 9 (_L (_le _v6 (_a (_m 2 _v8) (_n 1)))) (_L (_al (_le _v5 (_a _v4 _v0)) (_al (_le (_a (_m 2 _v5) _v9) (_a (_a _v4 (_m 2 _v10)) (_m 2 _v0))) (_le (_a (_m 10 _v5) (_m 4 _v9)) (_a (_a (_a (_m 8 _v4) (_m 8 _v10)) (_m 10 _v0)) (_n 4)))))))))) (_B 15 (_B 12 (_B 11 (_L (_le _v11 _v0)) (_L (_le (_n 8) _v10))) (_B 13 (_L (_le (_m 8 _v12) _v10)) (_B 14 (_L (_le _v10 (_m 8 _v12))) (_L (_p _v2))))) (_B 17 (_B 16 (_L (_le _v2 (_n 0))) (_L (_le _v13 _v9))) (_B 18 (_L (_le _v10 _v4)) (_B 19 (_L (_al (_le _v5 (_a _v4 _v0)) (_bo (_le _v5 (_s (_a (_m 2 _v10) _v1) _v4)) (_le (_s (_a (_m 2 _v10) _v1) _v4) _v5)))) (_L (_p _v13))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_al (_le _v13 (_n 0)) (_bo (_le _v1 (_n 1)) (_bo (_le (_n 1) _v1) (_le (_n 2) _v14))))) (_L (_le (_m 16 _v15) _v10))) (_B 23 (_L (_le _v10 (_a (_m 16 _v15) (_n 8)))) (_B 24 (_L (_le (_m 2 _v16) _v1)) (_L (_le _v1 (_a (_m 2 _v16) (_n 1))))))) (_B 27 (_B 26 (_L (_p _v17)) (_L (_le _v0 _v9))) (_B 28 (_L (_al (_le _v10 (_n 7)) (_al (_le (_n 9) _v10) (_al (_le _v4 (_n 7)) (_le _v5 (_a (_a _v4 (_n 4)) _v0)))))) (_B 29 (_L (_le (_a _v0 _v13) (_n 1))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 _v0)) (_m (-6585) _v11)) (_m (-9998) _v13)) (_m 5827 _v3)) (_m 2478 _v4)) (_m 4881 _v9)) (_m (-4177) _v5)) (_m (-801) _v10)) (_m 67 (_m 2 _v16))) (_m 803 (_m 4 _v7))) (_m 1265 (_m 16 _v15))) (_m 3146 _v17)) (_n 0))))))) (_B 35 (_B 32 (_B 31 (_L (_p _v9)) (_L (_le (_a (_s (_m 4 _v13) (_m 3 _v0)) _v11) (_s (_m 2 _v3) _v5)))) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_C 12 1 (_J 18 (_V 14 0x5b0c29f097d0a780874729429a18940a66186027882960cf00a4c277c292097d0a44347428b1caf0a2864602858601) (_C 16 (-1) (_V 3 0x11801010222) (_C 6 1 (_V 15 0x27140a7c4cac29e031d26080a6893782990ed30a589c98293132b0a44626c28b26170a28969028509df0a10277c282277c0a8c06482a2) (_C 16 0 (_V 16 0x13fd0a7c1074c4a029960590a604f1029660590a4ae88c2914c440a40cc4828fb10b52e70a28c8c028533120a0c3618280be9a0a9331202a3) (_C 8 0 (_V 3 0x10802250123) (_C 6 2 (_V 16 0x9c5029f132b0a780c74982029a24de0a643b4c29627260a4c4cac291189b0a2c985c28a25a40a18277c28409df0a0934802a64b480a9406482a4) (_J 27 (_Z 11 27) (_J 27 (_V 3 0x11b010d0820) (_J 27 (_V 3 0x11b0111010b) (_J 20 (_V 16 0x61d0a7c04750c7051e829b13110a683128299431804f10a58395c29443120a890a3c052828b139c0a2832302850a890a0ca8902a6) (_V 3 0x11701140224))))))))))) (_J 18 (_V 15 0x16c30a7c25f429e021d1ca50a686250299861809e20a5833c029309df0a4825f42910d1d0a3072bc28a19180a161805a3a02a0) (_J 9 (_V 15 0x16c30a7c25f429e021d1ca50a686250299861809e20a5833c0293097d0a44347428c1caf0a28277c28919180a161805a3a02a0) (_J 9 (_V 15 0x2d860a7c757c29e041d383e0a68c4a0299010c0a604f1029619e00a4c04302921e6b0a44438428c395e0a28256428932300a161c202a0) (_V 15 0xe39e0a7e260829e141d0119360e6bd720299053c0a618b5029681600a4c14f02927c0c0a452c3028c011ed60e282564289faf00a140961803a0))))) 32 ⟨⟨⟨⟨⟨rr0,rr11⟩,⟨rr12,⟨rr14.1,rr14.2⟩⟩⟩,⟨⟨rr15,rr16⟩,⟨rr17.1,⟨rr17.2,rr19⟩⟩⟩⟩,⟨⟨⟨rr2,rr20⟩,⟨rr21.1,⟨rr21.2,rr22.1⟩⟩⟩,⟨⟨rr22.2,rr23⟩,⟨rr24,⟨rr27,rr3⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr30,rr31.1⟩,⟨rr31.2,⟨rr32.1,rr32.2⟩⟩⟩,⟨⟨rr34,rr37⟩,⟨rr38,⟨rr4,rr43⟩⟩⟩⟩,⟨⟨⟨rr5,rr9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr27:a+2*g-w-r ≤ 4*n ∨ 2*g-r-i ≤ 8*n := by clear * - near;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr33:0 ≤ mark := by clear * - markn;omega
  have rr36:2*(n/2) ≤ n ∧ n ≤ 2*(n/2)+1 ∧ 2*(n/2) ≤ D := by clear * - near;omega
  have rr37:i ≤ e := by clear * - ni gpos;omega
  have rr43:1+(10009)*i+(-6585)*b+(-9998)*v+(5827)*k+(2478)*r+(4881)*e+(-4177)*w+(-801)*g+(67)*(2*(a/2))+(803)*(4*D)+(1265)*(16*(g/16))+(3146)*mark ≤ 0 := by clear * - bad gpos;omega
  exact _go 21 (_B 8 (_B 4 (_B 2 (_B 1 (_L ((r-e)/2)) (_L r)) (_B 3 (_L e) (_L a))) (_B 6 (_B 5 (_L b) (_L i)) (_B 7 (_L g) (_L w)))) (_B 12 (_B 10 (_B 9 (_L k) (_L n)) (_B 11 (_L v) (_L (g/16)))) (_B 14 (_B 13 (_L (a/2)) (_L mark)) (_B 15 (_L (n/2)) (_L D))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_s _v1 _v2) (_m 2 _v0))) (_B 2 (_L (_le (_m 2 _v0) (_s _v1 _v2))) (_L (_p _v3)))) (_B 5 (_B 4 (_L (_le _v4 _v5)) (_L (_le (_n 8) _v6))) (_B 6 (_L (_le _v8 (_s _v1 _v7))) (_L (_le (_s _v1 _v7) _v8))))) (_B 10 (_B 8 (_L (_al (_le (_s (_s (_a _v3 (_m 2 _v6)) _v7) _v1) (_m 4 _v9)) (_le (_s (_s (_m 2 _v6) _v1) _v5) (_m 8 _v9)))) (_B 9 (_L (_p _v10)) (_L (_le (_m 16 _v11) _v6)))) (_B 12 (_B 11 (_L _cq34e_30) (_L (_le (_m 2 _v12) _v3))) (_B 13 (_L (_le _v3 (_a (_m 2 _v12) (_n 1)))) (_L (_p _v13)))))) (_B 21 (_B 17 (_B 15 (_L (_le (_m 2 _v14) _v9)) (_B 16 (_L (_le _v9 (_a (_m 2 _v14) (_n 1)))) (_L (_le (_m 2 _v14) _v15)))) (_B 19 (_B 18 (_L (_le _v5 _v2)) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 _v5)) (_m (-6585) _v4)) (_m (-9998) _v10)) (_m 5827 _v8)) (_m 2478 _v1)) (_m 4881 _v2)) (_m (-4177) _v7)) (_m (-801) _v6)) (_m 67 (_m 2 _v12))) (_m 803 (_m 4 _v15))) (_m 1265 (_m 16 _v11))) (_m 3146 _v13)) (_n 0)))) (_B 20 (_L (_p _v2)) (_L (_le _v2 (_n 1)))))) (_B 24 (_B 22 (_L (_p _v1)) (_B 23 (_L (_p (_a _v8 _v5))) (_L (_le (_a (_s (_m 4 _v10) (_m 3 _v5)) _v4) (_s (_m 2 _v8) _v7))))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 7 (_V 16 0xce90a5c0df029603230a4c04483fb82910c8c0a40323028f0c4a0a350c3013c428a0c960a200c8c287068b0a1420582840cd00a0c0d98282) (_C 4 0 (_C 12 (-1) (_V 3 0x10c01020219) (_C 14 0 (_V 15 0x27140a5c985c2930312131c0a44969029099580a3c937828d0ed30a289c98288132b0a1c277c2852bc60a139da029a01920a64985c298) (_V 14 0x4e1c29713930a58190429506410a4c08487f8429119180a40625028d09e20a28346c28503a00a107fac28332300a680430299))) (_C 0 (-1) (_V 4 0x115011401000219) (_C 12 (-1) (_V 3 0x10c0102021a) (_C 14 0 (_V 14 0x9c50297031239330a44969029099580a3c937828d0ed30a289c98288132b0a1c277c2852bc60a10985c283e7680a6c064829a) (_V 15 0x27140a5c0c49317829125a40a40937828d0ed30a289c9828809df0a1415c02844c6d0a0c4cac2814b480a6c064829a26560a649958298)))))) 24 ⟨⟨⟨⟨rr10.1,⟨rr10.2,rr11⟩⟩,⟨⟨rr2,rr20⟩,⟨rr24.1,rr24.2⟩⟩⟩,⟨⟨rr27,⟨rr3,rr30.1⟩⟩,⟨⟨rr30.2,rr31.1⟩,⟨rr31.2,rr33⟩⟩⟩⟩,⟨⟨⟨rr36.1,⟨rr36.2.1,rr36.2.2⟩⟩,⟨⟨rr37,rr43⟩,⟨rr5,rr6⟩⟩⟩,⟨⟨rr7,⟨rr8,rr9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:4*u ≤ z+k-r+w ∧ z+k-r+w ≤ 4*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - high;omega
  have rr25:w ≤ 2*r+i-4*v := by clear * - high;omega
  have rr26:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - high;omega
  have rr27:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - high ii iv;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr33:0 ≤ mark := by clear * - markn;omega
  have rr36:i ≤ e := by clear * - ni gpos;omega
  have rr37:g ≤ 7 ∨ 9 ≤ g ∨ r ≤ 7 ∨ w ≤ r+4+i := by clear * - limit;omega
  have rr38:e ≤ 0 ∨ a ≤ 0 ∨ 1 ≤ i ∨ 1 ≤ v ∨ 1 ≤ cr := by clear * - cre gpos eu ii vn;omega
  have rr39:b ≤ 0 ∨ 2 ≤ b ∨ k ≤ 5 ∨ 7 ≤ k ∨ r ≤ 6 ∨ 8 ≤ r ∨ w ≤ 12 ∨ 14 ≤ w ∨ g ≤ 7 ∨ 9 ≤ g ∨ a ≤ 3 ∨ 5 ≤ a ∨ 1 ≤ mark := by clear * - ma1 bi ii iv vn rn an en eu ge;omega
  have rr41:k ≤ 6 ∨ 8 ≤ k ∨ r ≤ 5 ∨ 7 ≤ r ∨ e ≤ -1 ∨ 1 ≤ e ∨ g ≤ 7 ∨ 9 ≤ g ∨ a ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ out := by clear * - ou1 bi ii iv vn rn an en eu ge;omega
  have rr42:1+(10009)*i+(-6585)*b+(-9998)*v+(5827)*k+(2478)*r+(4881)*e+(-4177)*w+(-801)*g+(67)*(2*(a/2))+(803)*(4*D)+(1265)*(16*(g/16))+(3146)*mark ≤ 0 := by clear * - bad gpos;omega
  exact _go 23 (_B 9 (_B 4 (_B 2 (_B 1 (_L i) (_L b)) (_B 3 (_L ((r-e)/2)) (_L r))) (_B 6 (_B 5 (_L e) (_L a)) (_B 7 (_L z) (_B 8 (_L k) (_L w))))) (_B 13 (_B 11 (_B 10 (_L u) (_L D)) (_B 12 (_L (u/2)) (_L g))) (_B 15 (_B 14 (_L (g/8)) (_L v)) (_B 16 (_L (g/16)) (_B 17 (_L (a/2)) (_L mark)))))) (_B 23 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cq34e_0) (_B 4 (_L _cq34e_1) (_L (_p _v5))))) (_B 8 (_B 6 (_L (_p _v6)) (_B 7 (_L _cq34e_3) (_L _cq34e_4))) (_B 9 (_L _cq34e_5) (_B 10 (_L _cq34e_6) (_L _cq34e_7))))) (_B 17 (_B 14 (_B 12 (_L _cq34e_8) (_B 13 (_L (_le _v1 _v0)) (_L _cq34e_9))) (_B 15 (_L _cq34e_10) (_B 16 (_L _cq34e_11) (_L (_p _v6))))) (_B 20 (_B 18 (_L (_le _v6 (_n 0))) (_B 19 (_L (_le _v14 _v4)) (_L _cq34e_20))) (_B 21 (_L _cq34e_21) (_B 22 (_L _cq34e_22) (_L _cq34e_23)))))) (_B 35 (_B 29 (_B 26 (_B 24 (_L _cq34e_27) (_B 25 (_L (_p _v14)) (_L (_le (_m 16 _v15) _v12)))) (_B 27 (_L _cq34e_24) (_B 28 (_L (_le (_m 2 _v16) _v5)) (_L _cq34e_25)))) (_B 32 (_B 30 (_L (_p _v17)) (_B 31 (_L (_le _v0 _v4)) (_L _cq34e_12))) (_B 33 (_L (_al (_le _v1 (_n 0)) (_al (_le (_n 2) _v1) (_al (_le _v7 (_n 5)) (_al (_le (_n 7) _v7) (_al (_le _v3 (_n 6)) (_al (_le (_n 8) _v3) (_al (_le _v8 (_n 12)) (_al (_le (_n 14) _v8) (_al (_le _v12 (_n 7)) (_al (_le (_n 9) _v12) (_al (_le _v5 (_n 3)) (_al (_le (_n 5) _v5) (_le (_n 1) _v17)))))))))))))) (_B 34 (_L _cq34e_13) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 _v0)) (_m (-6585) _v1)) (_m (-9998) _v14)) (_m 5827 _v7)) (_m 2478 _v3)) (_m 4881 _v4)) (_m (-4177) _v8)) (_m (-801) _v12)) (_m 67 (_m 2 _v16))) (_m 803 (_m 4 _v10))) (_m 1265 (_m 16 _v15))) (_m 3146 _v17)) (_n 0))))))) (_B 41 (_B 38 (_B 36 (_L (_p _v4)) (_B 37 (_L _cq34e_2) (_L _cq34e_14))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0)))) (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 45 (_L _0) (_B 46 (_L _0) (_L _0))))))) (_C 13 1 (_C 16 (-1) (_V 3 0x11c01040227) (_C 9 2 (_C 2 2 (_V 13 0x1250524032107180314060d020702050304050201010a290828) (_C 0 0 (_C 2 3 (_C 4 0 (_V 13 0x12504180314060d02070205030405020101052c0a2b032a0828) (_C 9 1 (_V 13 0x125052404180314060d020702050304050201010a2b032a082d) (_C 11 0 (_V 3 0x10b022e012d) (_V 18 0x9b442a5032224de0a7724703b4c29a261a0a63244c0f7828d265a0a30969028909590a1c2564285147a0a0d36b42ac25820aa8a3d02a94b080aa12d202ae)))) (_C 9 1 (_V 16 0x9c502a526560a8c0c88982029e24de0a743b4c29a27260a6015c028d26170a30969028809df0a1c277c285132b0a0c9df02ac26560aac06482a7) (_C 16 0 (_V 18 0xce202a301220c4a0a749c5029c04f10a689c50293270e0a485b0c2914c580a3c66e428c0c8c0a205b0c28647850a0c35802804da20ab56c302ac8f0a0aac098b003a6) (_C 11 0 (_V 3 0x10b012c022e) (_V 17 0x27140a9499582a3032226080a78937829d0ed30a689c9829805700a34985c28c25a40a24277c28709df0a144cac28301920ab499582ab4d200aa12d202ae))))) (_C 1 0 (_V 17 0x26d10a940c8936b429e24de0a7724703b4c29a261a0a63244c0f7828d25a40a20256428709590a1451e8283265a0aad3a142aa28f40aa495902a8) (_C 9 1 (_V 16 0x11e142a505225f550a78f5c829d18b50a696b38298132b0a50bd9828d39180a30faf02881d3b0a1c74ec285132b0a11d3b02ac132b0aa80a782a7) (_C 16 0 (_V 18 0x4889c382a15a960a78312829d27140a7013c429a27140a4c5b0c2914c580a3c66e428c0c8c0a205b0c28647850a0d36882ad5b0c0ab23c102aa8f0a0aa4098b003a6) (_C 2 3 (_V 14 0x1250824031e031b04180314060d020702050502062d012b08280a2e) (_V 17 0x26d10a940c8936b429e24de0a7724703b4c29a261a0a63244c0f7828d265a0a30969028809590a1c2564285147a0a0ca0ac2aa25640aa0a3d02ae))))))) (_C 2 2 (_V 16 0x1aa60a90048866d02a10c4a0a7413c429a8ef60a609c5029516c30a44074028d19b90a30323028816c30a18b6dc2825b6e0aa56c302a88627) (_C 16 0 (_V 18 0xce202a301220c4a0a749c5029c04f10a689c50293270e0a485b0c2914c580a3c66e428c0c8c0a205b0c28647850a0c35802804da20aaa3c282a95b0c0aa0098b003a6) (_C 0 0 (_C 2 3 (_C 4 0 (_V 9 0x51b01160514060d0902052b0a2a072d122c) (_J 23 (_V 17 0x5223d720a7462d429ac3460a5c9c5029671cf0a464d0028f809d0a30faf028871cf0a18179428380840aac0a782aa0bca0aa4071cf03a8049a000e9acd882ad) (_V 3 0x11b0117022a))) (_J 31 (_Z 13 31) (_J 31 (_V 3 0x11f010f0826) (_J 31 (_V 4 0x123011f0103022c) (_V 16 0x18742a50122147a0a7c11dc29e0c4a0a750c7013c429a43130e9a0a482a24291014a0a344e7028c0c8c0a202a242860edd0aaca8902a8))))) (_J 32 (_V 18 0x148b0d182a1809d0a82d4dc29e3d720a74053c29c18b50a689b44296014f0a4dc73c29194d20a3cfaf028871cf0a1821002830179e50eac42002a901c73c0ea0129a403a6) (_J 32 (_V 4 0x12101200118010c) (_J 32 (_V 12 0x2210520031e021801160511040f05060103022914282026) (_J 32 (_J 31 (_Z 13 31) (_J 31 (_V 3 0x11f010f0826) (_J 31 (_V 15 0x122270e0a845b0c2a002e70a7c65f429e0c4a0a750c7013c429a03360a590c4c2e3828f19b90a3032302883ddd0aad71c02a6) (_V 14 0x18742a501220e9a0a842a242a009f10a7c4c4429e0c4a0a750c7013c429a4313014a0a344e7028c0c8c0a2063802ab)))) (_J 32 (_V 5 0x120011e0103012b0229) (_J 32 (_J 31 (_Z 13 31) (_J 31 (_V 3 0x11f010f0826) (_J 31 (_Z 31 32) (_V 16 0x18742a501220e9a0a8451e829f13110a78312829d431c04f10a690c4c2a24291014a0a344e7028c0c8c0a202a242860e570aaca8902a8)))) (_J 32 (_V 16 0x122270e0a849c502a033820a78312829d04f10a685b0c29101d00a3466e428c0c8c0a205b0c28620710a0d9fc02ab862a40e20aa56c302a8) (_J 32 (_J 31 (_Z 13 31) (_J 31 (_V 3 0x11f010f0826) (_J 31 (_V 7 0x3240520041f051e0116040f2026) (_V 16 0x18742a501220e9a0a8451e829f13110a78312829d431c04f10a690c4c2a24291014a0a344e7028c0c8c0a202a242860e570aaca8902a8)))) (_J 32 (_Z 13 32) (_J 32 (_V 3 0x120010f0826) (_J 32 (_V 18 0x122270e0a849b442a05a960a78312829d431c04f10a689c5029316c30a45316028f19b90a30323028816c30a191e142838f040aae3c282a95b0c0aa0098b003a6) (_J 32 (_J 31 (_Z 13 31) (_J 31 (_V 3 0x11f010f0826) (_J 31 (_V 7 0x3240520091f051e01160514060d) (_V 16 0x18742a501220e9a0a8451e829f13110a78312829d431c04f10a690c4c2a24291014a0a344e7028c0c8c0a202a242860e570aaca8902a8)))) (_V 18 0x148b0d182a13d720a82d4dc29e014f0a7062d429a26d10a58053c29371cf0a46534828f809d0a30faf028871cf0a182100283f9480aac42002a901c73c0ea0129a403a6)))))))))))))))))) (_C 15 0 (_V 4 0x11a010e10270826) (_C 13 2 (_V 15 0x111242a51cd90a8c1889563429e49bc0a74064829c9bbc0a6074ec2956213138a0a3d583428c4b480a2004c02849c500aa00769803a7) (_C 1 0 (_C 16 (-1) (_V 3 0x11c0104022a) (_C 11 3 (_V 18 0x11e142a54c430a8c14884c4829e3d720a756b38298132b0a505ac428e74ec0a2cfaf02881d3b0a1c74ec285132b0a13a7602ab029e0aa8e4602a9b5880aa0062d403a7) (_C 2 8 (_V 17 0x27402a501220c9a0a78312829d03210a689b0829809a40a540c8c2910c9f0a30323028903230a1819dc2820cee0ab064602ab862a034a0aa474002a7) (_C 13 3 (_V 19 0xc4402a58df70a8c1488f5c829d014f0a7062d429afa1809610a58053c2930faf0a447c4828f01680a30faf02890faf0a186f8028337c00ab1f5e02ab4e250aa7e2402ad) (_V 14 0x44490a9473642a3062255ef0a7926f029d1da60a6a65c029831161ca80a54287028e560d0a312d2028803240aa943802ad))))) (_C 2 7 (_V 10 0x3240121051801150114020e01040302062a1028) (_C 13 3 (_C 16 0 (_V 16 0x5b0c2a50222435d0a78625029d09df0a70278829a0cf00a60277c293101e0a3d351828c19180a2074ec28312b20ab203c02ab3a760aa8c25c2a9) (_C 9 8 (_V 16 0x9c502a503224c5e0a78937829d09630a689c982984c6d0a30969028809df0a1c277c285132b0a0c9df02ad01920ab099582aa26560aa55c002a7) (_V 16 0x88919002a1449c0a78625029d09e20a683cf429601f70a54b61829139540a3e2b9828c19180a20b618286b6180ab404302ac01caa00ead5dd02a9))) (_V 15 0x111242a5062272660a7926f029d01920a70769829a9bbc0a6074ec29562130a1c0a39cb9828c4b480a2004c028450e00aac73642a9))))))) 38 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr10.1,⟨rr10.2,rr11⟩⟩⟩,⟨⟨rr12,⟨rr14.1,rr14.2⟩⟩,⟨rr15,⟨rr16,rr17.1⟩⟩⟩⟩,⟨⟨⟨rr17.2,⟨rr2,rr20⟩⟩,⟨rr21.1,⟨rr21.2,rr22.1⟩⟩⟩,⟨⟨rr22.2,⟨rr23,rr24.1⟩⟩,⟨rr24.2,⟨rr25,rr26⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr27,⟨rr3,rr30.1⟩⟩,⟨rr30.2,⟨rr31.1,rr31.2⟩⟩⟩,⟨⟨rr33,⟨rr36,rr37⟩⟩,⟨rr39,⟨rr4,rr42⟩⟩⟩⟩,⟨⟨⟨rr5,⟨rr6,rr9⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem R75x192
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8 ≤ r → w ≤ r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0 ≤ cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1 ≤ cr)
 (markn:0 ≤ mark)
 (puren:0 ≤ pure)
 (outn:0 ≤ out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1 ≤ mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1 ≤ pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1 ≤ out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i ≤ fer)
 (ferPar:fer%2=e)
 (ferHi:fer ≤ r)
 (syLo:0 ≤ sy)
 (syHi:sy ≤ 1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a) ≤ ch)
 (contact2:M-(M-w)%2 ≤ ch)  (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i) (pol:g=0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (src:g=0 → e=1 → i+v=0) (ni:0<g → i ≤ e) (vm:v=1 → a=1 ∧ 2 ≤ M) :
 0 ≤ (10009)*i+(2)*b+(9640)*v+(1879)*k+(1883)*r+(-2499)*e+(-1875)*w+(-623)*g+(625)*(4*D)+(938)*(g-g%16)+(3750)*cr+(10000)*pure+(3750)*out := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 have mn := mm.raw
 have mo := mm.odd
 have mt3 := mm.third
 have mev := mm.even
 have mze := mm.zero

 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1) := fun p=>msm g0 p.1 p.2
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr14:4*(u-z/4) ≤ k-r+w ∧ k-r+w ≤ 4*(u-z/4) := by clear * - ord zd;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr20:0 ≤ g ∧ g ≤ 0 := by clear * - g0;omega
  have rr21:w ≤ r+i := by clear * - wi;omega
  have rr25:r-k-w ≤ 4*D ∨ k-r+w ≤ 4*D := by clear * - zl;omega
  have rr27:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w := by clear * - mz;omega
  have rr28:2*w ≤ r+2*i ∨ w+e ≤ r+g+i := by clear * - sp;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr32:0 ≤ cr := by clear * - crn;omega
  have rr34:0 ≤ pure := by clear * - puren zd;omega
  have rr35:0 ≤ out := by clear * - outn zd;omega
  have rr36:w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a := by clear * - pol g0;omega
  have rr37:e ≤ 0 ∨ i+v ≤ 0 := by clear * - src g0 eu;omega
  have rr38:1+(10009)*i+(2)*b+(9640)*v+(1879)*k+(1883)*r+(-2499)*e+(-1875)*w+(-623)*g+(625)*(4*D)+(938)*(16*(g/16))+(3750)*cr+(10000)*pure+(3750)*out ≤ 0 := by clear * - bad g0 zd;omega
  exact _go 20 (_B 8 (_B 4 (_B 2 (_B 1 (_L i) (_L b)) (_B 3 (_L ((r-e)/2)) (_L r))) (_B 6 (_B 5 (_L e) (_L a)) (_B 7 (_L k) (_L w)))) (_B 12 (_B 10 (_B 9 (_L u) (_L (z/4))) (_B 11 (_L g) (_L D))) (_B 14 (_B 13 (_L v) (_L (g/16))) (_B 15 (_L cr) (_B 16 (_L pure) (_L out)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p _v1)) (_L _cq34e_0))) (_B 5 (_B 4 (_L _cq34e_1) (_L (_p _v5))) (_B 6 (_L (_le (_m 4 (_s _v8 _v9)) (_a (_s _v6 _v3) _v7))) (_L (_le (_a (_s _v6 _v3) _v7) (_m 4 (_s _v8 _v9))))))) (_B 11 (_B 9 (_B 8 (_L (_al (_le (_s (_a _v5 (_m 2 _v10)) (_m 2 _v7)) _v6) (_le (_s _v3 (_m 2 _v7)) (_m 2 _v6)))) (_L (_p _v10))) (_B 10 (_L (_le _v10 (_n 0))) (_L (_le _v7 (_a _v3 _v0))))) (_B 13 (_B 12 (_L (_al (_le (_s (_s _v3 _v6) _v7) (_m 4 _v11)) (_le (_a (_s _v6 _v3) _v7) (_m 4 _v11)))) (_L (_al (_le _v3 (_n 0)) (_al (_le (_n 2) _v3) (_al (_le _v7 (_n 0)) (_le (_n 2) _v7)))))) (_B 14 (_L (_al (_le (_m 2 _v7) (_a _v3 (_m 2 _v0))) (_le (_a _v7 _v4) (_a (_a _v3 _v10) _v0)))) (_L (_p _v12)))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_le (_m 16 _v13) _v10)) (_L (_le _v10 (_a (_m 16 _v13) (_n 8))))) (_B 18 (_L (_p _v14)) (_L (_p _v15)))) (_B 21 (_B 20 (_L (_p _v16)) (_L (_al (_le _v7 (_n 0)) (_al (_le (_n 1) _v0) (_le (_n 2) _v5))))) (_B 22 (_L (_al (_le _v4 (_n 0)) (_le (_a _v0 _v12) (_n 0)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 _v0)) (_m 2 _v1)) (_m 9640 _v12)) (_m 1879 _v6)) (_m 1883 _v3)) (_m (-2499) _v4)) (_m (-1875) _v7)) (_m (-623) _v10)) (_m 625 (_m 4 _v11))) (_m 938 (_m 16 _v13))) (_m 3750 _v14)) (_m 10000 _v15)) (_m 3750 _v16)) (_n 0)))))) (_B 27 (_B 25 (_B 24 (_L _cq34e_2) (_L (_p _v3))) (_B 26 (_L (_p (_a _v6 _v0))) (_L (_le (_a (_s (_m 4 _v12) (_m 3 _v0)) _v1) (_s (_m 2 _v6) _v7))))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 7 (_J 11 (_J 21 (_C 13 (-1) (_V 3 0x1100108101b) (_V 15 0x1388299011609c30a543a9829327100a483a9829125a80a3809c428b09cc0a28099c289040704040201186b0a00ea8029b)) (_C 13 (-1) (_V 3 0x1100108101b) (_C 2 (-1) (_V 4 0x11801170102021c) (_J 13 (_J 20 (_V 15 0x4e60a64045826c82940ea60a4c9c402920ea60a4496a028e090d02710a2c09bc28909c30a0c0804888428013860a70ea8029b) (_J 20 (_V 3 0x1150114010e) (_V 16 0x9bf0a5c045813982940ea60a4c9c402920ea60a4496a028e09c80a3409c428b075d0a2013982870403020113890a002070ea8029b))) (_V 15 0x4e20a6404583a9829327100a483a9829125a80a38270c28d02710a2c242830a8289040704040201186b0a00ea8029b))))) (_J 21 (_C 13 (-1) (_V 3 0x1100108101b) (_V 15 0x2710299011609c30a543a9829327100a483a9829125a80a3809c428b04ea0a28099c289040704040201186b0a00ea8029b)) (_C 13 (-1) (_V 3 0x1100108101b) (_C 2 (-1) (_V 4 0x11801170102021c) (_C 4 0 (_V 15 0x271029901160ea60a4c9c402920ea60a4496a028e02710a2c13a828a02670a24101c1010080461ac28009c30a74ea8029b) (_E (_s _v8 _v9) (-1) (_V 16 0xeae0a64270c29701160ea60a4c9c402920ea60a4496a028e02710a2c099c289040704ea0a181010080461ac28013a80a78ea8029b) (_J 20 (_V 16 0x1160eaa0a503a9829327100a483a9829125a80a3809c428b026f0a2427202850eb20a0c08049c6428027200a7813bc29d1d640a70ea8029b) (_J 20 (_V 3 0x1150114010e) (_J 13 (_V 16 0x1d490a5c0c583ae82942bf20a4dd4c02922bf20a45c3e028e1d5c0a341d4c28b16270a203ae82870e9e0a141804ea4c2803a780a7abf8029b) (_V 16 0x11604140ea60a4c9c402920ea60a4496a028e0eae0a3409c428b11150a24101c27102850201186b0a009c4029e04eb0a74ea8029b)))))))))) (_J 11 (_C 13 (-1) (_V 3 0x1100108101b) (_C 2 (-1) (_V 4 0x11801170102021c) (_J 13 (_J 12 (_V 15 0x139829901160ea60a4c9c402920ea60a4496a028e04e20a34136428c02710a2c09bc28909c30a0c080461bc28013860a70ea8029b) (_J 12 (_V 14 0x139829a13860a5c085875302934e200a4875302915ee80a381d4428d0c470a30138828b04de0a2413a828130de0a01d50029b) (_J 12 (_V 15 0x4e60a6404583a9829327100a483a9829125a80a38243426c828c02710a2c09bc28909c30a0c0804888428013860a70ea8029b) (_V 14 0x9cc29a09c30a5c04583a9829327100a483a982912f740a38273028d0c470a3009c428b026f0a2409d42810c280a00ea8029b)))) (_V 14 0x4e60a64206004583a9829327100a483a9829125a80a38270c28d02710a2c042830c82890201186f0a00ea8029b)))) (_C 13 (-1) (_V 3 0x1100108101b) (_C 2 (-1) (_V 4 0x11801170102021c) (_J 12 (_V 15 0x272029901160ea60a4c9c402920ea60a4496a028e09bb0a3009c428b04e20a2809bc28909c30a0c080461bc28013860a70ea8029b) (_J 12 (_V 14 0xeaa0a68752429703162bf20a4dd4c02922bf20a46ae8028e0ec00a301d4c28b074d0a24081c3ac0281494d0a02bf8029b) (_J 12 (_V 15 0x161901160ea60a4c9c402920ea60a4496a028e0e940a3009c428b026f0a24136428709c30a0c08049c0c28013860a70ea8029b) (_V 14 0x139029a09c30a5c04583a9829327100a483a9829139380a3813b028c02710a2c13a828a026f0a24139828113830a00ea8029b)))))))) 27 ⟨⟨⟨⟨rr0,⟨rr1,rr10.1⟩⟩,⟨⟨rr10.2,rr11⟩,⟨rr14.1,rr14.2⟩⟩⟩,⟨⟨⟨rr18,rr20.1⟩,⟨rr20.2,rr21⟩⟩,⟨⟨rr25,rr27⟩,⟨rr28,rr3⟩⟩⟩⟩,⟨⟨⟨⟨rr30.1,rr30.2⟩,⟨rr32,rr34⟩⟩,⟨⟨rr35,rr36⟩,⟨rr37,rr38⟩⟩⟩,⟨⟨⟨rr6,rr7⟩,⟨rr8,rr9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:4*u ≤ z+k-r+w ∧ z+k-r+w ≤ 4*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr19:w ≤ r+i ∨ 2*w+e ≤ r+2*g+2*i ∨ 10*w+4*e ≤ 8*r+8*g+10*i+4 := by clear * - ml;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr24:g ≤ r := by clear * - far;omega
  have rr25:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have rr27:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - far;omega
  have rr28:w ≤ 2*r+i := by clear * - far;omega
  have rr31:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr32:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr33:0 ≤ cr := by clear * - crn;omega
  have rr35:0 ≤ pure := by clear * - puren;omega
  have rr36:0 ≤ out := by clear * - outn;omega
  have rr38:g ≤ 7 ∨ 9 ≤ g ∨ r ≤ 7 ∨ w ≤ r+4+i := by clear * - limit;omega
  have rr39:e ≤ 0 ∨ a ≤ 0 ∨ 1 ≤ i ∨ 1 ≤ v ∨ 1 ≤ cr := by clear * - cre gpos eu ii vn;omega
  have rr43:1+(10009)*i+(2)*b+(9640)*v+(1879)*k+(1883)*r+(-2499)*e+(-1875)*w+(-623)*g+(625)*(4*D)+(938)*(16*(g/16))+(3750)*cr+(10000)*pure+(3750)*out ≤ 0 := by clear * - bad gpos;omega
  exact _go 23 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L b)) (_B 3 (_L ((r-e)/2)) (_B 4 (_L r) (_L e)))) (_B 7 (_B 6 (_L z) (_L k)) (_B 8 (_L w) (_B 9 (_L u) (_L D))))) (_B 15 (_B 12 (_B 11 (_L (u/2)) (_L g)) (_B 13 (_L (g/8)) (_B 14 (_L a) (_L v)))) (_B 17 (_B 16 (_L (g/16)) (_L (a/2))) (_B 18 (_L cr) (_B 19 (_L pure) (_L out)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cq34e_0) (_B 4 (_L _cq34e_1) (_L (_p _v5))))) (_B 7 (_B 6 (_L (_le (_m 4 _v8) (_a (_s (_a _v5 _v6) _v3) _v7))) (_L (_le (_a (_s (_a _v5 _v6) _v3) _v7) (_m 4 _v8)))) (_B 8 (_L (_le (_n (-1)) _v9)) (_B 9 (_L (_le (_s (_m 2 _v10) _v8) _v9)) (_L (_le (_m 2 _v10) _v8)))))) (_B 15 (_B 12 (_B 11 (_L (_le _v8 (_a (_m 2 _v10) (_n 1)))) (_L (_al (_le _v7 (_a _v3 _v0)) (_al (_le (_a (_m 2 _v7) _v4) (_a (_a _v3 (_m 2 _v11)) (_m 2 _v0))) (_le (_a (_m 10 _v7) (_m 4 _v4)) (_a (_a (_a (_m 8 _v3) (_m 8 _v11)) (_m 10 _v0)) (_n 4))))))) (_B 13 (_L (_le (_n 8) _v11)) (_B 14 (_L (_le (_m 8 _v12) _v11)) (_L (_le _v11 (_m 8 _v12)))))) (_B 18 (_B 16 (_L (_p _v5)) (_B 17 (_L (_le _v5 (_n 0))) (_L (_le _v11 _v3)))) (_B 19 (_L (_al (_le (_m 2 _v11) (_a _v7 _v3)) (_le (_s (_m 2 _v11) _v0) _v3))) (_B 20 (_L (_al (_le _v7 (_a _v3 _v0)) (_bo (_le _v7 (_s (_a (_m 2 _v11) _v13) _v3)) (_le (_s (_a (_m 2 _v11) _v13) _v3) _v7)))) (_L (_le _v7 (_a (_m 2 _v3) _v0)))))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L (_p _v14)) (_L (_le (_m 16 _v15) _v11))) (_B 24 (_L (_le _v11 (_a (_m 16 _v15) (_n 8)))) (_B 25 (_L (_le (_m 2 _v16) _v13)) (_L (_le _v13 (_a (_m 2 _v16) (_n 1))))))) (_B 29 (_B 27 (_L (_p _v17)) (_B 28 (_L (_p _v18)) (_L (_p _v19)))) (_B 30 (_L (_al (_le _v11 (_n 7)) (_al (_le (_n 9) _v11) (_al (_le _v3 (_n 7)) (_le _v7 (_a (_a _v3 (_n 4)) _v0)))))) (_B 31 (_L (_al (_le _v4 (_n 0)) (_al (_le _v13 (_n 0)) (_al (_le (_n 1) _v0) (_al (_le (_n 1) _v14) (_le (_n 1) _v17)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 _v0)) (_m 2 _v1)) (_m 9640 _v14)) (_m 1879 _v6)) (_m 1883 _v3)) (_m (-2499) _v4)) (_m (-1875) _v7)) (_m (-623) _v11)) (_m 625 (_m 4 _v9))) (_m 938 (_m 16 _v15))) (_m 3750 _v17)) (_m 10000 _v18)) (_m 3750 _v19)) (_n 0))))))) (_B 37 (_B 34 (_B 33 (_L _cq34e_2) (_L (_le (_a (_s (_m 4 _v14) (_m 3 _v0)) _v1) (_s (_m 2 _v6) _v7)))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_C 12 1 (_J 18 (_C 0 0 (_C 2 3 (_V 5 0x1200111010c01020224) (_J 19 (_C 4 0 (_V 14 0x1d5c2a1021f1d4c0a71388029b1d4c0a681d5029768ac0a541d3c29307670a44277428c13880a1c1d6c28130de0a004e182a5) (_C 8 0 (_V 16 0x75702a130cf0a80147d24f829cc3500a6d24f829a12520a5c04c6e03950ec20a488eac28c30d40a1c581428616050a1075982816b690a0160502a6) (_C 6 4 (_V 11 0x1210415011001050103010103270426012502240323) (_C 8 1 (_V 17 0x26ec2a0011f0ea60a709c4029b0ea60a680ea829725a80a5404ec28c09c40a1c1d4c28607530a10200c08049c642800eaa0a9c409075302a8) (_V 17 0x26ec2a0011f0ea60a709c4029b0ea60a680ea829725a80a543aa829307570a4004ec28c09c40a1c1d5c28508030201186f0a00409075702a8))))) (_C 16 0 (_C 8 1 (_J 30 (_V 16 0x3aa82a1031f1d490a78afc829c75300a6cafc829a0afe0a5eae802950ec20a4449cc28c1d4c0a1c1d3c286074f0a103ac0281494d0a0074f02a7) (_J 30 (_V 19 0x13990a84147c3a1c29e493e0a730d4029b493e0a684948297010aac0e543a1c29316e70a38c350287027f0a1809fc28430cf0a0c4e8c28188b20a0027f02a7619e0a92dce02a2) (_J 30 (_Z 35 30) (_J 30 (_V 17 0xeaa0a843a1c2a0031faba00a78afc829c75300a6cafc829a0afe0a5c0ec428c1d4c0a1c1d3c286074f0a103b082830eb00a0525342801d3c0a9c76102a4) (_V 19 0x1c190a845b9c2a0061f57e40a795f9029cea600a6c0ec429915fc0a5c05495039503b10a4cea602870c280a1830a028423ab0a0c7094281964b0a00c2802a707620a991d582a4))))) (_V 20 0x11f0ea60a709c4029b0ea60a683aa829903aa0a5c96a02950eaa0a4c4e6429107570a40220028e09c40a1c1d5c28509c30a0c08049c642801d5c0a9c75502a613860a9110002a2)) (_C 8 1 (_J 30 (_V 18 0x75702a1051f30cf0a7924f829cc3500a6d24f829a0ec20a6049482970131b80e543b082a523ab0a30c35028716050a1858142841d660a05ada428058140a9c76102a6) (_J 30 (_V 3 0x11e01180226) (_J 30 (_Z 35 30) (_J 30 (_V 18 0x75702a130cf0a80147c04c6e039e493e0a730d4029b493e0a683b0829812520a5c3b082a523ab0a30c35028716050a1858142841d660a05ada428058140a9c76102a6) (_V 18 0x75702a130cf0a80147d24f829e493e0a730d4029b0ec20a6049482970131b80e543b082a523ab0a30c35028716050a1858142841d660a05ada428058140a9c76102a6))))) (_C 16 1 (_C 10 0 (_V 3 0x10a01270229) (_C 8 2 (_J 30 (_V 17 0xeaa0a840c7c752429e2bf20a71d4c029b2bf20a682bf8297aba00a543b0829112730a307530288074f0a181d3c2840eb00a0525342803a880aa8ea602a9) (_J 30 (_V 3 0x11e01180226) (_J 30 (_Z 35 30) (_J 30 (_V 18 0x3aa82a10e870a800c7eae8029e2bf20a71d4c029b2bf20a682bf829703b10a307530288074f0a181d3c2840ec20a0c3ac0281494d0a0076102a43a880aa8ea602a9) (_V 21 0x13990a84147d24f829e493e0a730d4029b0e870a644948297010aac0e543a1c29316e70a38c350288027f0a1809fc28430cf0a0c4e8c28188b20a0074382a8619e0a92dce02a23ad00aa986a02a9))))) (_V 20 0x11f0ea60a709c4029b0ea60a683aa829903aa0a5c96a02950eaa0a4c4e6429107570a40220028e09c40a1c1d5c28509c30a0c08049c642801d540aa04e182a444000a8875702aa))) (_C 8 2 (_C 2 4 (_J 30 (_V 14 0x121051e031804150325060c0206020405020101062803230a2a0829) (_J 30 (_V 3 0x11e01180228) (_J 30 (_Z 35 30) (_J 30 (_V 17 0xeaa0a843a1c2a0031faba00a78afc829c75300a6cafc829a0afe0a5c0ec428c1d4c0a1c1d3c286074f0a103b082830eb00a0525342801d840a9074f02a9) (_V 17 0xeaa0a843a1c2a0031f2bf20a78afc829c75300a6c2bf8297aba00a540ec428c1d4c0a1c1d3c286074f0a103b082830eb00a0525342801d840a9074f02a9))))) (_J 30 (_V 17 0xeaa0a840c7c3a1c29e2bf20a71d4c029b2bf20a682bf8297aba00a540ec428c1d4c0a1c1d3c286074f0a103b082830eb00a0525342801d840aa874f02a9) (_J 30 (_V 3 0x11e01180228) (_J 30 (_Z 35 30) (_J 30 (_V 17 0xeaa0a843a1c2a0031faba00a78afc829c75300a6cafc829a0afe0a5c0ec428c1d4c0a1c1d3c286074f0a103b082830eb00a0525342801d840aa874f02a9) (_V 17 0xeaa0a843a1c2a0031f2bf20a78afc829c75300a6c2bf8297aba00a540ec428c1d4c0a1c1d3c286074f0a103b082830eb00a0525342801d840aa874f02a9)))))) (_J 29 (_Z 12 29) (_J 29 (_V 3 0x11d010e0822) (_J 29 (_V 3 0x11d0111010c) (_J 30 (_V 16 0x47c270c29e0eaa0a743a9829c27100a6c3a9829a03aa0a5c96a0295081107570a40050c28c09c40a1c1d5c2850201186f0a0075702a9) (_J 30 (_V 3 0x11e01180228) (_J 30 (_Z 35 30) (_J 30 (_V 15 0x7570a84307c2a0021f68ac0a781d3c29d1d4c0a71388029b1d4c0a681d5029702760a304e2028707670a0c1d6c28130de0a003b382a4) (_V 17 0x26ec2a0011f0ea60a783aa829d0ea60a709c4029b03aa0a5c96a029507570a4004ec28c09c40a1c1d5c28508030201186f0a00409075702a9)))))))))))))) (_J 29 (_Z 12 29) (_J 29 (_V 3 0x11d010e0822) (_J 29 (_V 3 0x11d0111010c) (_V 14 0x1d5c2a113860a80087c1d3c29d1d4c0a71388029b1d4c0a681d5029768ac0a541d9c29109dd0a304e20287075b0a04c3782a3))))) (_J 11 (_V 14 0x1d5c2a113860a80087c753029c4e200a6c753029a07540a5da2b029507670a48451028c074f0a2c4e20287075b0a04a5dc280) (_J 11 (_V 14 0x3ab82a11fbd0a80107cea6029c9c400a6cea6029a0ea80a5f4560295161d0a488a2028c074f0a2c9c402870eb60a052e7c280) (_V 14 0x125982a1a6000a80507c0493e039c030d400e6c0493e039a49480a5c105ae039558a40a4a3db028c074f0a2f0d40287498e0a04064020380)))) (_J 19 (_V 15 0x7570a844e182a0021f1d4c0a71388029b1d4c0a681d5029768ac0a541d3c29307670a44277428d13880a1c1d6c28130de0a013ba02a2) (_J 30 (_J 11 (_V 15 0x7570a84087c4e1829e1d4c0a71388029b1d4c0a681d5029768ac0a541d9c29109dd0a341d3c28b13880a1c1d6c28130de0a013ba02a2) (_J 11 (_V 15 0xeae0a84107c7ef429e3a980a72710029b3a980a683aa0297d1580a5458742910c6b0a341d3c28b27100a1c3ad828161bc0a018d602a2) (_V 15 0x49660a84507e980029e0124f80e700c350039b0124f80e6925202970416b80e55629029136c80a341d3c28bc3500a1d263828101e8ac0e0006d9003a2))) (_J 30 (_V 16 0x1d5c2a113860a80087c1d3c29e1d4c0a71388029b1d4c0a681d5029768ac0a541d3c29316050a44277428d13880a1c1d6c281382d0a013ba02a2) (_J 30 (_J 11 (_V 15 0x7570a844e182a0021f30de0a78753029c4e200a6c753029a07540a5da2b029507670a44277428d074f0a2c4e20287075b0a053ba02a2) (_J 11 (_V 15 0xeae0a847ef42a0041f61bc0a78ea6029c9c400a6cea6029a0ea80a5f4560295161d0a4431ac28d074f0a2c9c402870eb60a058d602a2) (_V 15 0x49660a8698002a0141f01e8ac0e780493e039c030d400e6c0493e039a49480a5c105ae039558a40a44db2028d074f0a2f0d40287498e0a0406d9003a2))) (_J 30 (_V 15 0x1d5c2a113860a80087da2b029e1d4c0a71388029b1d4c0a681d50297074f0a5060440a3828d13880a1c1d6c28130de0a0051c02a2) (_J 11 (_V 15 0x7570a844e182a0021f1d4c0a78753029c4e200a6c1d5029768ac0a541d9c29109dd0a341d3c28b13880a1c1d6c28130de0a013ba02a2) (_J 11 (_V 15 0xeae0a847ef42a0041f3a980a78ea6029c9c400a6c3aa0297d1580a5458742910c6b0a341d3c28b27100a1c3ad828161bc0a018d602a2) (_V 15 0x49660a8698002a0141f0124f80e780493e039c030d400e6d25202970416b80e55629029136c80a341d3c28bc3500a1d263828101e8ac0e0006d9003a2))))))))) 34 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr10.1,⟨rr10.2,rr12⟩⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨rr15,⟨rr16,rr17.1⟩⟩⟩⟩,⟨⟨⟨rr17.2,rr19⟩,⟨rr20,⟨rr21.1,rr21.2⟩⟩⟩,⟨⟨rr22.1,⟨rr22.2,rr24⟩⟩,⟨rr25,⟨rr27,rr28⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr3,rr31.1⟩,⟨rr31.2,⟨rr32.1,rr32.2⟩⟩⟩,⟨⟨rr33,⟨rr35,rr36⟩⟩,⟨rr38,⟨rr39,rr43⟩⟩⟩⟩,⟨⟨⟨rr6,rr9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr26:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n := by clear * - near;omega
  have rr27:a+2*g-w-r ≤ 4*n ∨ 2*g-r-i ≤ 8*n := by clear * - near;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr32:0 ≤ cr := by clear * - crn;omega
  have rr34:0 ≤ pure := by clear * - puren;omega
  have rr35:0 ≤ out := by clear * - outn;omega
  have rr36:2*(n/2) ≤ n ∧ n ≤ 2*(n/2)+1 ∧ 2*(n/2) ≤ D := by clear * - near;omega
  have rr43:1+(10009)*i+(2)*b+(9640)*v+(1879)*k+(1883)*r+(-2499)*e+(-1875)*w+(-623)*g+(625)*(4*D)+(938)*(16*(g/16))+(3750)*cr+(10000)*pure+(3750)*out ≤ 0 := by clear * - bad gpos;omega
  exact _go 21 (_B 8 (_B 4 (_B 2 (_B 1 (_L i) (_L b)) (_B 3 (_L ((r-e)/2)) (_L r))) (_B 6 (_B 5 (_L e) (_L a)) (_B 7 (_L g) (_L w)))) (_B 12 (_B 10 (_B 9 (_L k) (_L n)) (_B 11 (_L v) (_L (g/16)))) (_B 14 (_B 13 (_L cr) (_L pure)) (_B 15 (_L out) (_B 16 (_L (n/2)) (_L D)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p _v1)) (_L _cq34e_0))) (_B 5 (_B 4 (_L _cq34e_1) (_L (_p _v5))) (_B 6 (_L (_le (_n 8) _v6)) (_L (_le _v8 (_s _v3 _v7)))))) (_B 10 (_B 8 (_L (_le (_s _v3 _v7) _v8)) (_B 9 (_L _cq34e_43) (_L (_p _v10)))) (_B 12 (_B 11 (_L (_le (_m 16 _v11) _v6)) (_L _cq34e_30)) (_B 13 (_L (_p _v12)) (_L (_p _v13)))))) (_B 21 (_B 17 (_B 15 (_L (_p _v14)) (_B 16 (_L (_le (_m 2 _v15) _v9)) (_L (_le _v9 (_a (_m 2 _v15) (_n 1)))))) (_B 19 (_B 18 (_L (_le (_m 2 _v15) _v16)) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 _v0)) (_m 2 _v1)) (_m 9640 _v10)) (_m 1879 _v8)) (_m 1883 _v3)) (_m (-2499) _v4)) (_m (-1875) _v7)) (_m (-623) _v6)) (_m 625 (_m 4 _v16))) (_m 938 (_m 16 _v11))) (_m 3750 _v12)) (_m 10000 _v13)) (_m 3750 _v14)) (_n 0)))) (_B 20 (_L _cq34e_2) (_L (_p _v3))))) (_B 24 (_B 22 (_L (_p (_a _v8 _v0))) (_B 23 (_L _cq34e_44) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 8 (_V 17 0x4da0a580a3429509c30a4c0448271029109c40a403a9828e27100a343a9828c03aa0a2ce44028902710a2013a8286061d0a1409c428404dc0a0457f8280) (_C 0 0 (_C 2 (-1) (_V 4 0x114011301020218) (_C 15 0 (_V 16 0x3aa82961d490a4c0c48753029176100a40afc828e75300a34afc828c0afe0a2eae802890ec20a201d3c28621350a143ac02813a8b0a02c620299) (_C 4 0 (_V 15 0xeaa0a542050044827102910ea60a389c4028d0ea60a300ea828b25a80a241d4c286013b0a14080461bc28009c30a684e20299) (_C 8 0 (_V 9 0x1160409010701030101011a02180317031b) (_V 16 0x9bb0a4c044827102910ea60a389c4028d0ea60a300ea828b25a80a241d4c286013b0a14200c08049c6428013880a6440603aa829b))))) (_V 16 0x98429616310a544e18293021213880a444e202901d4c0a39388028d1d4c0a301d5028b54d40a2409c42880c450a181d6028502650a04b9b4297))) 23 ⟨⟨⟨⟨rr0,⟨rr1,rr10.1⟩⟩,⟨⟨rr10.2,rr11⟩,⟨rr20,rr24.1⟩⟩⟩,⟨⟨rr24.2,⟨rr27,rr3⟩⟩,⟨⟨rr30.1,rr30.2⟩,⟨rr32,rr34⟩⟩⟩⟩,⟨⟨⟨rr35,⟨rr36.1,rr36.2.1⟩⟩,⟨⟨rr36.2.2,rr43⟩,⟨rr6,rr7⟩⟩⟩,⟨⟨rr8,⟨rr9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:4*u ≤ z+k-r+w ∧ z+k-r+w ≤ 4*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr24:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - high;omega
  have rr25:w ≤ 2*r+i-4*v := by clear * - high;omega
  have rr26:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - high;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr32:0 ≤ cr := by clear * - crn;omega
  have rr34:0 ≤ pure := by clear * - puren;omega
  have rr35:0 ≤ out := by clear * - outn;omega
  have rr36:i ≤ e := by clear * - ni gpos;omega
  have rr37:g ≤ 7 ∨ 9 ≤ g ∨ r ≤ 7 ∨ w ≤ r+4+i := by clear * - limit;omega
  have rr38:e ≤ 0 ∨ a ≤ 0 ∨ 1 ≤ i ∨ 1 ≤ v ∨ 1 ≤ cr := by clear * - cre gpos eu ii vn;omega
  have rr40:i ≤ -1 ∨ 1 ≤ i ∨ v ≤ -1 ∨ 1 ≤ v ∨ k ≤ 6 ∨ 8 ≤ k ∨ r ≤ 6 ∨ 8 ≤ r ∨ e ≤ 0 ∨ 2 ≤ e ∨ w ≤ 11 ∨ 13 ≤ w ∨ g ≤ 7 ∨ 9 ≤ g ∨ a ≤ 2 ∨ 4 ≤ a ∨ 1 ≤ pure := by clear * - pu1 bi ii iv vn rn an en eu ge;omega
  have rr41:k ≤ 6 ∨ 8 ≤ k ∨ r ≤ 5 ∨ 7 ≤ r ∨ e ≤ -1 ∨ 1 ≤ e ∨ g ≤ 7 ∨ 9 ≤ g ∨ a ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ out := by clear * - ou1 bi ii iv vn rn an en eu ge;omega
  have rr42:1+(10009)*i+(2)*b+(9640)*v+(1879)*k+(1883)*r+(-2499)*e+(-1875)*w+(-623)*g+(625)*(4*D)+(938)*(16*(g/16))+(3750)*cr+(10000)*pure+(3750)*out ≤ 0 := by clear * - bad gpos;omega
  exact _go 22 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L b)) (_B 3 (_L ((r-e)/2)) (_B 4 (_L r) (_L e)))) (_B 7 (_B 6 (_L a) (_L z)) (_B 8 (_L k) (_B 9 (_L w) (_L u))))) (_B 15 (_B 12 (_B 11 (_L D) (_L (u/2))) (_B 13 (_L g) (_B 14 (_L (g/8)) (_L v)))) (_B 17 (_B 16 (_L (g/16)) (_L (a/2))) (_B 18 (_L cr) (_B 19 (_L pure) (_L out)))))) (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p _v1)) (_L _cq34e_0))) (_B 4 (_L _cq34e_1) (_B 5 (_L (_p _v5)) (_L (_p _v6))))) (_B 9 (_B 7 (_L _cq34e_3) (_B 8 (_L _cq34e_4) (_L _cq34e_5))) (_B 10 (_L _cq34e_6) (_B 11 (_L _cq34e_7) (_L _cq34e_8))))) (_B 18 (_B 15 (_B 13 (_L _cq34e_9) (_B 14 (_L _cq34e_10) (_L _cq34e_11))) (_B 16 (_L (_p _v6)) (_B 17 (_L (_le _v6 (_n 0))) (_L _cq34e_20)))) (_B 21 (_B 19 (_L _cq34e_21) (_B 20 (_L _cq34e_22) (_L _cq34e_23))) (_B 22 (_L (_p _v14)) (_B 23 (_L (_le (_m 16 _v15) _v12)) (_L _cq34e_24)))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_le (_m 2 _v16) _v5)) (_B 26 (_L _cq34e_25) (_L (_p _v17)))) (_B 28 (_L (_p _v18)) (_B 29 (_L (_p _v19)) (_L (_le _v0 _v4))))) (_B 33 (_B 31 (_L _cq34e_12) (_B 32 (_L _cq34e_28) (_L _cq34e_13))) (_B 34 (_L (_al (_le _v0 (_n (-1))) (_al (_le (_n 1) _v0) (_al (_le _v14 (_n (-1))) (_al (_le (_n 1) _v14) (_al (_le _v7 (_n 6)) (_al (_le (_n 8) _v7) (_al (_le _v3 (_n 6)) (_al (_le (_n 8) _v3) (_al (_le _v4 (_n 0)) (_al (_le (_n 2) _v4) (_al (_le _v8 (_n 11)) (_al (_le (_n 13) _v8) (_al (_le _v12 (_n 7)) (_al (_le (_n 9) _v12) (_al (_le _v5 (_n 2)) (_al (_le (_n 4) _v5) (_le (_n 1) _v18)))))))))))))))))) (_B 35 (_L _cq34e_29) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 _v0)) (_m 2 _v1)) (_m 9640 _v14)) (_m 1879 _v7)) (_m 1883 _v3)) (_m (-2499) _v4)) (_m (-1875) _v8)) (_m (-623) _v12)) (_m 625 (_m 4 _v10))) (_m 938 (_m 16 _v15))) (_m 3750 _v17)) (_m 10000 _v18)) (_m 3750 _v19)) (_n 0))))))) (_B 42 (_B 39 (_B 37 (_L (_p _v4)) (_B 38 (_L _cq34e_2) (_L _cq34e_14))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0)))) (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))))))) (_C 13 1 (_C 9 2 (_C 2 2 (_V 13 0x1260525032007150312060c020702050304050201010a290828) (_C 0 0 (_C 2 3 (_C 4 0 (_V 13 0x12604150312060c02070205030405020101052c0a2b032a0828) (_C 9 1 (_V 13 0x126052504150312060c02070205030405020101082d0a2b032a) (_C 11 0 (_V 3 0x10b022e012d) (_J 31 (_Z 44 31) (_J 31 (_V 20 0x1230eaa0a7c3a9829c27100a6c3a9829a03aa0a5c96a02950eaa0a441d5c2901c190a38271028907570a187570283020127190a004e202ae13980ab44e642ac3ab80aa783202a7) (_J 31 (_Z 42 31) (_J 31 (_V 18 0x3aa82a60e870a940c8eae8029f2bf20a71d4c029b2bf20a682bf829703b10a307530289074f0a1c1d3c2850ec20a0c3ac0281494d0a00ea602ae1d840aa4ea202a8) (_V 18 0x3aa82a60e870a940c8cafc829f2bf20a71d4c029b0afe0a5eae8029503b10a307530289074f0a1c1d3c2850ec20a0c3ac0281494d0a00ea602ae1d840aa4ea202a8)))))))) (_C 16 0 (_C 9 1 (_J 31 (_V 17 0xeaa0a980c8c3a1c29f2bf20a71d4c029b2bf20a682bf8297aba00a540ec428c1d4c0a201d3c287074f0a143b082830eb00a0525342801d3c0ab476102ab) (_J 31 (_V 19 0x13990a98148c3a1c29f493e0a730d4029b493e0a684948297010aac0e543a1c29116e70a38c350288027f0a1c09fc28530cf0a0c4e8c28188b20a0027f02ad619e0aaedce02a7) (_J 31 (_Z 42 31) (_J 31 (_V 17 0xeaa0a983a1c2a50323aba00a7cafc829c75300a6cafc829a0afe0a5c0ec428c1d4c0a201d3c287074f0a143b082830eb00a0525342801d3c0ab476102ab) (_V 19 0x1c190a985b9c2a5062357e40a7d5f9029cea600a6c0ec429915fc0a5c05495039503b10a44ea602880c280a1c30a028523ab0a0c7094281964b0a00c2802ad07620ab11d582ab))))) (_V 20 0x13990a90048c3a9829c27100a6c3a9829a0eaa0a640ea829725a80a543aa829107570a40706428e09c40a201d5c2861d5c0a0c08049c642801d5c0ab475502ac3ab80aaf83202a7)) (_C 9 1 (_J 31 (_V 18 0x75702a6052330cf0a7d24f829cc3500a6d24f829a0ec20a6049482970131b80e543b0829223ab0a30c35028816050a1c58142851d660a05ada428058140ab476102ac) (_J 31 (_V 3 0x11f0118022c) (_J 31 (_Z 42 31) (_J 31 (_V 18 0x75702a630cf0a94148c04c6e039f493e0a730d4029b493e0a683b0829812520a5c3b0829223ab0a30c35028816050a1c58142851d660a05ada428058140ab476102ac) (_V 18 0x75702a630cf0a94148d24f829f493e0a730d4029b0ec20a6049482970131b80e543b0829223ab0a30c35028816050a1c58142851d660a05ada428058140ab476102ac))))) (_C 16 1 (_C 11 0 (_V 3 0x10b012d022f) (_J 31 (_V 18 0x3aa82a603230e870a7cafc829c75300a6cafc829a0afe0a5eae8029503b10a307530289074f0a1c1d3c2850ec20a0c3ac0281494d0a0076102ab3a880aa0ea602af) (_J 31 (_V 3 0x11f0118022c) (_J 31 (_Z 42 31) (_J 31 (_V 18 0x3aa82a60e870a940c8eae8029f2bf20a71d4c029b2bf20a682bf829703b10a307530289074f0a1c1d3c2850ec20a0c3ac0281494d0a0076102ab3a880aa0ea602af) (_V 21 0x13990a98148d24f829f493e0a730d4029b0e870a644948297010aac0e543a1c29116e70a38c350289027f0a1c09fc28530cf0a0c4e8c28188b20a0074382ae619e0aaceb402a8b7380a9d86a02af)))))) (_C 2 4 (_J 31 (_V 14 0x126051f031804150312060c0207020505020101062e032a08280a2f) (_J 31 (_V 3 0x11f0118022e) (_J 31 (_Z 42 31) (_J 31 (_V 17 0xeaa0a983a1c2a50323aba00a7cafc829c75300a6cafc829a0afe0a5c0ec428c1d4c0a201d3c287074f0a143b082830eb00a0525342801d840aac74f02a8) (_V 17 0xeaa0a983a1c2a503232bf20a7cafc829c75300a6c2bf8297aba00a540ec428c1d4c0a201d3c287074f0a143b082830eb00a0525342801d840aac74f02a8))))) (_J 31 (_V 17 0xeaa0a980c8c3a1c29f2bf20a71d4c029b2bf20a682bf8297aba00a540ec428c1d4c0a201d3c287074f0a143b082830eb00a0525342801d3c0aa076102af) (_J 31 (_V 3 0x11f0118022e) (_J 31 (_Z 42 31) (_J 31 (_V 17 0xeaa0a983a1c2a50323aba00a7cafc829c75300a6cafc829a0afe0a5c0ec428c1d4c0a201d3c287074f0a143b082830eb00a0525342801d3c0aa076102af) (_V 17 0xeaa0a983a1c2a503232bf20a7cafc829c75300a6c2bf8297aba00a540ec428c1d4c0a201d3c287074f0a143b082830eb00a0525342801d3c0aa076102af)))))))))) (_V 17 0xeaa0a983a1c2a503232bf20a71d4c029b2bf20a682bf8297aba00a540ec428c1d4c0a201d3c287074f0a143b082830eb00a0525342aa1d840aa474f02a8))) (_C 0 0 (_C 2 2 (_V 8 0x72501140512060c05040902122a0529) (_J 34 (_V 11 0x522031d01140510040e05060103022a022914282027) (_J 34 (_C 16 0 (_C 9 3 (_J 31 (_V 17 0x48c3aa82a209bb0a7c3a9829c27100a6c3a9829a03aa0a5c96a0295013b0a30271028807530a1c1d4c2850803020127190a0075302ac102a) (_J 31 (_V 19 0x88c4e642a209bb0a7c753029c4e200a6c753029a07540a5d2d4029509bb0a44440028e13880a2013ac28704eb0a144e1828304014e320a004eb02ac270c0aaa20002a7) (_J 31 (_Z 41 31) (_J 31 (_V 16 0x2b942a6270c0a94108c1e482a20101f80e7cea6029c9c400a6cea6029a02760a643aa02970ff10a4c09d829127100a202bb42816bc40a0013b02ab) (_V 20 0x22313990a88753029f1d4c0a71388029b09bb0a641d502974b500a5426ec29111000a384e2028804eb0a1c13ac28513860a0c100538c828013ac0ab04dd82ab270c0aaa20002a7))))) (_V 20 0x13990a90048c3a9829c27100a6c3a9829a0eaa0a640ea829725a80a543aa829107570a40706428e09c40a201d5c2861d5c0a0c08049c642801d5c0ab075502ab3ab80aab83202a7)) (_C 2 3 (_J 31 (_V 9 0x71f051801140512060c0902122c0a2b0529) (_J 31 (_V 3 0x11f0118022b) (_J 31 (_Z 41 31) (_J 31 (_V 15 0x44382a5012307570a890bd029f0ea60a709c4029b0ea60a680ea829707530a4c04ec28c09c40a201d2c28202011fc60a003a582ac) (_C 9 3 (_V 17 0x26ec2a501230eaa0a883a9829f0ea60a709c4029b03aa0a5c96a0295013b0a30271028807530a1c1d4c2850803020127190a0040a875302ad) (_V 18 0x4a90a94148d24f829f493e0a730d4029b12520a5ef1202950eaa0a5092cc29034810a38c35028824b30a183b482830a017a2b0a0076902aa01a4080e9e4b302ad)))))) (_J 30 (_Z 12 30) (_J 30 (_V 3 0x11e010e0827) (_J 30 (_V 4 0x124011e0103022c) (_J 31 (_V 15 0x48c1d5c2a209bb0a7c1d4c29e0ea60a709c4029b0ea60a680ea829725a80a5404ec28c09c40a20200c08047f18280102c) (_J 31 (_V 3 0x11f0118022b) (_J 31 (_Z 41 31) (_J 31 (_V 15 0x7570a98307c2a5022368ac0a7c1d3c29e1d4c0a71388029b1d4c0a681d5029702760a304e2028807670a0c1d6c28130de0a003b382ac) (_V 15 0x26ec2a5012307570a883a9829f07530a783a9829c27100a6c0ea829725a80a5404ec28c09c40a20200c08047f18280102c)))))))))) (_J 34 (_V 4 0x12401220103022a) (_J 34 (_C 2 3 (_J 31 (_V 4 0x122011f0102022b) (_J 31 (_V 18 0x9c30a94048c75702a20eaa0a7c3a9829c27100a6c3a9829a03aa0a5c96a02950eaa0a441d5c2901c190a38271028807570a1808049c642801d5c0aa383202a7) (_J 31 (_Z 41 31) (_J 31 (_V 16 0x7510a984e182a5022386180a7c753029c4e200a6c753029a07540a5c1d842930c1002760a304e202880c0607550a04c3782803028) (_J 33 (_Z 0 33) (_J 33 (_Z 41 33) (_J 33 (_Z 21 33) (_J 33 (_V 16 0x7510a984e182a5022386180a84753029f1d4c0a71388029b07540a5c1d842930c1002760a304e202880c0607550a04c3782803028) (_J 33 (_V 9 0x12601220321041501100106010103290428) (_J 33 (_C 9 3 (_V 16 0x270c2a5012308220eaa0a843a9829f0ea60a709c4029b03aa0a5c96a0295013b0a30271028807530a1c1d4c285020127190a0075302ac) (_V 17 0x4dec2a505230ed20a8924f829f493e0a730d4029b12520a5ef1202950eaa0a5092cc29034810a38c35028824b30a182805e8ac28001a4080e9e4b302ac)) (_J 33 (_Z 33 34) (_J 33 (_V 4 0x12501210102022b) (_J 33 (_V 4 0x12201210102022b) (_J 33 (_Z 33 37) (_J 33 (_V 16 0x9c30a94048c3ac82a20eaa0a843a9829f0ea60a709c4029b03aa0a5c96a029507570a4004ec28c09c40a201d5c286020127190a0075702a8) (_J 33 (_V 8 0x22505210114040e0402082b05292027) (_J 33 (_Z 12 33) (_J 33 (_V 3 0x121010e0827) (_J 33 (_V 18 0x9c30a94048c75702a20eaa0a843a9829f0ea60a709c4029b03aa0a5c96a02950eaa0a441d5c2901c190a38271028807570a1808049c642801d5c0aa383202a7) (_J 33 (_V 8 0x725052101140512060c0902122b0529) (_V 15 0x24b30a994c002a50a232c520a88061a803a1927c0a7e49f029c24a40a5c082d70395074f0a5043b828e61a80a20931c281f4560a021dc02a7))))))))))))))))))))) (_J 30 (_Z 12 30) (_J 30 (_V 3 0x11e010e0827) (_J 30 (_V 4 0x124011e0103022b) (_J 31 (_V 17 0x48c26ec29f0eaa0a783a9829c27100a6c3a9829a03aa0a5c96a029507570a4004ec28c09c40a201d5c28608030201186f0a0040ac75702a8) (_J 31 (_V 19 0x4e642a401230eaa0a7c3a9829c27100a6c3a9829a03aa0a5c96a02950eaa0a441d5c2901c190a38271028807570a187570283020127190a00eae02ab1d5c0aa383202a7) (_J 31 (_Z 41 31) (_J 31 (_V 15 0x7570a98307c2a5022368ac0a7c1d3c29e1d4c0a71388029b1d4c0a681d5029702760a304e2028807670a0c1d6c28130de0a003b382ab) (_V 17 0x26ec2a501230ea60a7c3aa829e0ea60a709c4029b03aa0a5c96a029507570a4004ec28c09c40a201d5c28608030201186f0a0040ac75702a8))))))))) (_J 34 (_Z 34 36) (_J 34 (_J 31 (_Z 31 34) (_J 31 (_V 19 0x48c4e642a20eaa0a7c3a9829c27100a6c3a9829a03aa0a5c96a02950eaa0a441d5c2901c190a38271028807570a187570283020127190a00eae02aa1d5c0aa383202a7) (_J 31 (_Z 41 31) (_J 31 (_V 16 0x7510a984e182a5022386180a7c753029c4e200a6c753029a07540a5c1d842930c1002760a304e202880c0607550a04c3782803028) (_J 33 (_Z 0 33) (_J 33 (_Z 41 33) (_J 33 (_Z 21 33) (_J 33 (_V 16 0x7510a984e182a5022386180a84753029f1d4c0a71388029b07540a5c1d842930c1002760a304e202880c0607550a04c3782803028) (_J 33 (_V 11 0x322052101140510040e05060103022a052914282027) (_J 33 (_C 9 3 (_V 17 0x26ec2a501230eaa0a843a9829f0ea60a709c4029b03aa0a5c96a0295013b0a30271028807530a1c1d4c2850803020127190a0040a875302ab) (_V 18 0x4a90a94148d24f829f493e0a730d4029b12520a5ef1202950eaa0a5092cc29034810a38c35028824b30a183b482830a017a2b0a0076902aa01a4080e9e4b302ab)) (_J 33 (_V 4 0x12201210103022a) (_J 33 (_J 30 (_Z 12 30) (_J 30 (_V 3 0x11e010e0827) (_J 30 (_Z 30 33) (_V 16 0x270c2a5012308210ea60a7c3aa829e0ea60a709c4029b03aa0a5c96a029507570a4004ec28c09c40a201d5c2860201186f0a0075702a8)))) (_J 33 (_Z 33 34) (_J 33 (_Z 33 37) (_J 33 (_V 17 0x48c13bc2a20eaa0a843a9829f0ea60a709c4029b03aa0a5c96a029507570a4004ec28c09c40a201d5c2860eb20a0c08049c642801d640aa875702a8) (_J 33 (_J 30 (_Z 12 30) (_J 30 (_V 3 0x11e010e0827) (_J 30 (_V 7 0x2220521041e0114040e05292027) (_V 16 0x270c2a5012308210ea60a7c3ac829e0ea60a709c4029b03aa0a5c96a029507570a4004ec28c09c40a201d5c286020118670a0075702a8)))) (_J 33 (_Z 12 33) (_J 33 (_V 3 0x121010e0827) (_J 33 (_V 19 0x48c4e642a20eaa0a843a9829f0ea60a709c4029b03aa0a5c96a02950eaa0a441d5c2901c190a38271028807570a187570283020127190a00eae02aa1d5c0aa383202a7) (_J 33 (_J 30 (_Z 12 30) (_J 30 (_V 3 0x11e010e0827) (_J 30 (_V 7 0x2220521091e01140512060c0529) (_V 17 0x270c2a5012304210ea60a7c3ab829e0ea60a709c4029b03aa0a5c96a0295041207570a40050c28c09c40a201d5c2860201186b0a0075702a8)))) (_V 16 0x92cc2a626ae0a94288c061a803a1927c0a7e49f029c24a40a5c082d70395074f0a5043b828e61a80a20b14828324c70a07d15828058a40aaa1dc02a7))))))))))))))))))))) (_J 34 (_Z 12 34) (_J 34 (_V 3 0x122010e0827) (_J 34 (_V 19 0x4e642a401230eaa0a883a9829c27100a6c3a9829a03aa0a5c96a02950eaa0a441d5c2901c190a38271028807570a187570283020127190a00eae02aa1d5c0aa383202a7) (_J 34 (_C 2 3 (_J 31 (_V 8 0x522071f01140512060c0902122b0529) (_J 31 (_Z 31 34) (_J 31 (_Z 41 31) (_J 31 (_V 16 0x7510a984e182a5022386180a7c753029c4e200a6c753029a07540a5c1d842930c1002760a304e202880c0607550a04c3782803028) (_C 4 0 (_V 8 0x52201140512060c0902072c122b0529) (_J 33 (_Z 0 33) (_J 33 (_Z 41 33) (_J 33 (_Z 21 33) (_J 33 (_V 16 0x7510a984e182a5022386180a84753029f1d4c0a71388029b07540a5c1d842930c1002760a304e202880c0607550a04c3782803028) (_J 33 (_V 11 0x52101140510040e05060103032c022a052914282027) (_J 33 (_C 9 3 (_V 17 0x26ec2a501230eaa0a843a9829f0ea60a709c4029b03aa0a5c96a0295013b0a30271028807530a1c1d4c2850803020127190a0040a875302ad) (_V 18 0x4a90a94148d24f829f493e0a730d4029b12520a5ef1202950eaa0a5092cc29034810a38c35028824b30a183b482830a017a2b0a0076902aa01a4080e9e4b302ad)) (_J 33 (_V 4 0x1210103012c022a) (_J 33 (_V 4 0x12501210102022b) (_J 33 (_Z 44 33) (_J 33 (_Z 33 37) (_J 33 (_V 17 0x48c3aa82a10ea60a7c3a9829c27100a6c0ea829725a80a541d5c290013b0a30271028807570a183ac8283020127190a0013bc2ac1d640aa875702a8) (_J 33 (_V 8 0x22505210114040e0402082b05292027) (_J 33 (_Z 12 33) (_J 33 (_V 3 0x121010e0827) (_J 33 (_V 19 0x48c3aa82a10ea60a7c3a9829c27100a6c0ea829725a80a543aa829107570a40706428e09c40a201d5c2861d5c0a0c08049c6428013990ab0eae02aa1d5c0aa383202a7) (_J 33 (_V 8 0x725052101140512060c0902122b0529) (_V 16 0x58142a6230f0a94188c21dc2a2ea600a855f9029f57e40a7057f0297013a040e54185029408770a48ea602880b5b0a0c58442818a230a005ad82aa)))))))))))))))))))))) (_J 30 (_Z 12 30) (_J 30 (_V 3 0x11e010e0827) (_J 30 (_V 4 0x124011e0103022b) (_J 31 (_V 17 0x48c26ec29f0eaa0a783a9829c27100a6c3a9829a03aa0a5c96a029507570a4004ec28c09c40a201d5c28608030201186f0a0040ac75702a8) (_J 31 (_Z 31 34) (_J 31 (_Z 41 31) (_J 31 (_V 15 0x7570a98307c2a5022368ac0a7c1d3c29e1d4c0a71388029b1d4c0a681d5029702760a304e2028807670a0c1d6c28130de0a003b382ab) (_V 17 0x26ec2a501230ea60a7c3aa829e0ea60a709c4029b03aa0a5c96a029507570a4004ec28c09c40a201d5c28608030201186f0a0040ac75702a8))))))))) (_C 16 0 (_V 20 0x13990a90048c3a982a227100a6c3a9829a0eaa0a640ea829725a80a543aa829107570a40706428e09c40a201d5c2861d5c0a0c08049c642801d540aaceae02aa1d5c0aa383202a7) (_C 2 3 (_J 31 (_V 9 0x71f051801140512060c0902122c0a2b0529) (_J 31 (_V 3 0x11f0118022b) (_J 31 (_Z 41 31) (_J 31 (_V 16 0x7510a984e182a502231d4c0a8a186029f4e200a6c753029a07540a5c1d842930c1002760a304e202880c0607550a04c3782803028) (_V 18 0x4a90a94148d24f82a2493e0a7f0d4029b12520a5ef1202950eaa0a5092cc29034810a38c35028824b30a183b482830a017a2b0a0076902aa92cc0aa00690203a7))))) (_J 30 (_Z 12 30) (_J 30 (_V 3 0x11e010e0827) (_J 30 (_V 4 0x124011e0103022c) (_V 17 0x26ec2a501230ea60a883aa829e27100a6c3a9829a03aa0a5c96a029507570a4004ec28c09c40a201d5c28608030201186f0a0040b075702a8))))))))))))))))) (_C 2 2 (_V 17 0x61942a501230ea60a709c4029b0ea60a680ea829760500a543aa829307570a4004ec28c09c40a201d5c2860ea20a08080475102aa186f0aa475702a8) (_V 18 0x4a90a94148d24f829cc3500a6d24f829a12520a5ef1202950eaa0a5092cc29034810a38c35028824b30a183b482830a011da40aa9e8ac2a992cc0aa00690203a7)))) (_C 15 0 (_V 4 0x117010d10280827) (_C 13 2 (_V 16 0x58142a62be40a94188d5f9029cea600a6d5f9029a013a040e541d5c2940ec60a4839a828e3a980a203b1828416110a060f5028073500aa4057f003a8) (_C 0 0 (_C 11 3 (_C 2 8 (_V 15 0x126052504150312060d080b020702050304050201010a2c102b032a3029) (_V 18 0x3aa82a60e870a940c8cafc829c75300a6cafc829a074d0a5eae802951d3c0a2c7530288074f0a1c1d3c2850ec20a0c3ac0281494d0a0076102ac3a780aacec402a8)) (_C 4 0 (_C 2 8 (_V 18 0x9cc2a601230ea60a709c4029b0ea60a6809bc2974cb80a541d4429302710a40271028902710a18135828202750a0461bc28009ac0ab43a642ac13880aac4ec02a8) (_C 13 3 (_V 19 0xc3f0a98148d24f829cc3500a6d24f829a12520a5fb51029507510a5030d4290171d0a38c3502890c350a184ee02830c490a05e8ac280b8e80ab89dc02ad0e750ab186a02ab) (_V 16 0x1d5c2a602231d4c0a71388029b1d4c0a681d5029786080a541d5c293081202860a344e202880804075b0a04c35828014300ab84e182ac))) (_C 2 7 (_V 9 0x72501140512060d05040902122d052a3029) (_C 13 3 (_J 31 (_Z 44 31) (_J 31 (_V 20 0x1230eaa0a7c3a9829c27100a6c3a9829a03aa0a5c96a02950eaa0a441d5c2901c190a384e6028a09c40a241d5c2861d5c0a0c08049c64280e0c80ab8eae02ad13990ab0eae02ab) (_J 31 (_Z 42 31) (_J 31 (_V 17 0x7510a984e182a5022386180a7c753029c4e200a6c753029a04de0a5c1d842930c10300913580a2030181d5428130de0a0180ac9d802a8) (_V 19 0xc3f0a9839d42a50523493e0a7d24f829cc3500a6c4948297ed440a541d442940c350a405c7428e30d40a2430d428613b80a0c31242817a2b0a02e3a02ae27700ab586a02ab))))) (_C 15 1 (_V 4 0x117010d082e102f) (_V 15 0x16050a98af902a5062357e40a73a98029b57e40a6839a8297013a040e541d5c2940ec60a48ea602880ec60a10584428183d40a01e4802af)))))) (_V 15 0x7570a984e182a502231d4c0a71388029b1d4c0a68133829786080a541d5c293081213880a2020101d6c28130d60aa8a1802a8))))) 39 ⟨⟨⟨⟨⟨rr0,⟨rr1,rr10.1⟩⟩,⟨rr10.2,⟨rr11,rr12⟩⟩⟩,⟨⟨rr14.1,⟨rr14.2,rr15⟩⟩,⟨rr16,⟨rr17.1,rr17.2⟩⟩⟩⟩,⟨⟨⟨rr20,⟨rr21.1,rr21.2⟩⟩,⟨rr22.1,⟨rr22.2,rr24.1⟩⟩⟩,⟨⟨rr24.2,⟨rr25,rr26⟩⟩,⟨rr3,⟨rr30.1,rr30.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr31.1,⟨rr31.2,rr32⟩⟩,⟨rr34,⟨rr35,rr36⟩⟩⟩,⟨⟨rr37,⟨rr38,rr4⟩⟩,⟨rr40,⟨rr41,rr42⟩⟩⟩⟩,⟨⟨⟨rr5,⟨rr6,rr9⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem R75x193
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8 ≤ r → w ≤ r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0 ≤ cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1 ≤ cr)
 (markn:0 ≤ mark)
 (puren:0 ≤ pure)
 (outn:0 ≤ out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1 ≤ mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1 ≤ pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1 ≤ out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i ≤ fer)
 (ferPar:fer%2=e)
 (ferHi:fer ≤ r)
 (syLo:0 ≤ sy)
 (syHi:sy ≤ 1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a) ≤ ch)
 (contact2:M-(M-w)%2 ≤ ch)  (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i) (pol:g=0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (src:g=0 → e=1 → i+v=0) (ni:0<g → i ≤ e) (vm:v=1 → a=1 ∧ 2 ≤ M) :
 0 ≤ (100009)*i+(-367)*b+(-93929)*v+(49647)*k+(24851)*r+(-7194)*e+(-38486)*w+(-8028)*g+(6822)*(a-a%2)+(8030)*(4*D)+(12798)*(g-g%16)+(23780)*cr+(175)*pure+(7546)*out+(1734)*ch := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 have mn := mm.raw
 have mo := mm.odd
 have mt3 := mm.third
 have mev := mm.even
 have mze := mm.zero

 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1) := fun p=>msm g0 p.1 p.2
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr14:4*(u-z/4) ≤ k-r+w ∧ k-r+w ≤ 4*(u-z/4) := by clear * - ord zd;omega
  have rr17:2*((u-z/4)/2) ≤ (u-z/4) ∧ (u-z/4) ≤ 2*((u-z/4)/2)+1 := by clear * - ii zd;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr20:0 ≤ g ∧ g ≤ 0 := by clear * - g0;omega
  have rr21:w ≤ r+i := by clear * - wi;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 vn ii iv;omega
  have rr25:r-k-w ≤ 4*D ∨ k-r+w ≤ 4*D := by clear * - zl;omega
  have rr28:2*w ≤ r+2*i ∨ w+e ≤ r+g+i := by clear * - sp;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr32:0 ≤ cr := by clear * - crn;omega
  have rr34:0 ≤ pure := by clear * - puren zd;omega
  have rr35:0 ≤ out := by clear * - outn zd;omega
  have rr36:w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a := by clear * - pol g0;omega
  have rr37:e ≤ 0 ∨ i+v ≤ 0 := by clear * - src g0 eu;omega
  have rr38:0 ≤ M+i := by clear * - mn;omega
  have rr39:0 ≤ fer+i := by clear * - ferLo;omega
  have rr40:fer ≤ r := by clear * - ferHi;omega
  have rr41:fer+2*((r-fer)/2) ≤ r ∧ r ≤ fer+2*((r-fer)/2) := by clear * - ferPar er;omega
  have rr43:sy ≤ 1 := by clear * - syHi;omega
  have rr44:a+M ≤ 2*fer+sy ∧ 2*fer+sy ≤ a+M := by clear * - fct;omega
  have rr45:2*((M-w)/2) ≤ M-w ∧ M-w ≤ 2*((M-w)/2)+1 ∧ w+2*((M-w)/2) ≤ ch := by clear * - contact2;omega
  have rr46:2*(((r-fer)/2)/2) ≤ ((r-fer)/2) ∧ ((r-fer)/2) ≤ 2*(((r-fer)/2)/2)+1 := by clear * - contact1;omega
  have rr47:M+w+fer-a-g+2*(((r-fer)/2)/2) ≤ ch ∨ 2*r-e-a ≤ ch := by clear * - contact1;omega
  have rr49:1+(100009)*i+(-367)*b+(-93929)*v+(49647)*k+(24851)*r+(-7194)*e+(-38486)*w+(-8028)*g+(6822)*(2*(a/2))+(8030)*(4*D)+(12798)*(16*(g/16))+(23780)*cr+(175)*pure+(7546)*out+(1734)*ch ≤ 0 := by clear * - bad g0 zd;omega
  exact _go 25 (_B 11 (_B 5 (_B 2 (_B 1 (_L i) (_L b)) (_B 3 (_L ((r-e)/2)) (_B 4 (_L r) (_L e)))) (_B 8 (_B 6 (_L a) (_B 7 (_L w) (_L k))) (_B 9 (_L g) (_B 10 (_L v) (_L D))))) (_B 17 (_B 14 (_B 12 (_L (g/16)) (_B 13 (_L (a/2)) (_L cr))) (_B 15 (_L pure) (_B 16 (_L out) (_L M)))) (_B 20 (_B 18 (_L fer) (_B 19 (_L ((r-fer)/2)) (_L sy))) (_B 21 (_L ((M-w)/2)) (_B 22 (_L ch) (_L (((r-fer)/2)/2))))))) (_B 23 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cq34e_0) (_B 4 (_L _cq34e_1) (_L (_p _v5))))) (_B 8 (_B 6 (_L (_al (_le (_s (_a _v5 (_m 2 _v8)) (_m 2 _v6)) _v7) (_le (_s _v3 (_m 2 _v6)) (_m 2 _v7)))) (_B 7 (_L (_le _v1 _v0)) (_L (_p _v8)))) (_B 9 (_L (_le _v8 (_n 0))) (_B 10 (_L (_le _v6 (_a _v3 _v0))) (_L (_al (_le _v9 (_n 0)) (_bo (_le (_n 2) _v3) (_le _v6 (_n 0))))))))) (_B 17 (_B 14 (_B 12 (_L (_al (_le (_s (_s _v3 _v7) _v6) (_m 4 _v10)) (_le (_a (_s _v7 _v3) _v6) (_m 4 _v10)))) (_B 13 (_L (_al (_le (_m 2 _v6) (_a _v3 (_m 2 _v0))) (_le (_a _v6 _v4) (_a (_a _v3 _v8) _v0)))) (_L (_p _v9)))) (_B 15 (_L (_le (_m 16 _v11) _v8)) (_B 16 (_L (_le _v8 (_a (_m 16 _v11) (_n 8)))) (_L (_le (_m 2 _v12) _v5))))) (_B 20 (_B 18 (_L (_le _v5 (_a (_m 2 _v12) (_n 1)))) (_B 19 (_L (_p _v13)) (_L (_p _v14)))) (_B 21 (_L (_p _v15)) (_B 22 (_L (_al (_le _v6 (_n 0)) (_al (_le (_n 1) _v0) (_le (_n 2) _v5)))) (_L (_al (_le _v4 (_n 0)) (_le (_a _v0 _v9) (_n 0))))))))) (_B 35 (_B 29 (_B 26 (_B 24 (_L (_p (_a _v16 _v0))) (_B 25 (_L (_p (_a _v17 _v0))) (_L (_le (_a _v0 _v9) (_n 1))))) (_B 27 (_L (_le _v17 _v3)) (_B 28 (_L (_le (_a _v17 (_m 2 _v18)) _v3)) (_L (_le _v3 (_a _v17 (_m 2 _v18))))))) (_B 32 (_B 30 (_L (_le _v19 (_n 1))) (_B 31 (_L (_le (_a _v5 _v16) (_a (_m 2 _v17) _v19))) (_L (_le (_a (_m 2 _v17) _v19) (_a _v5 _v16))))) (_B 33 (_L (_le (_m 2 _v20) (_s _v16 _v6))) (_B 34 (_L (_le (_s _v16 _v6) (_a (_m 2 _v20) (_n 1)))) (_L (_le (_a _v6 (_m 2 _v20)) _v21)))))) (_B 41 (_B 38 (_B 36 (_L (_le (_m 2 _v22) _v18)) (_B 37 (_L (_le _v18 (_a (_m 2 _v22) (_n 1)))) (_L (_al (_le (_a (_s (_s (_a (_a _v16 _v6) _v17) _v5) _v8) (_m 2 _v22)) _v21) (_le (_s (_s (_m 2 _v3) _v4) _v5) _v21))))) (_B 39 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 100009 _v0)) (_m (-367) _v1)) (_m (-93929) _v9)) (_m 49647 _v7)) (_m 24851 _v3)) (_m (-7194) _v4)) (_m (-38486) _v6)) (_m (-8028) _v8)) (_m 6822 (_m 2 _v12))) (_m 8030 (_m 4 _v10))) (_m 12798 (_m 16 _v11))) (_m 23780 _v13)) (_m 175 _v14)) (_m 7546 _v15)) (_m 1734 _v21)) (_n 0))) (_B 40 (_L _cq34e_2) (_L (_p _v3))))) (_B 44 (_B 42 (_L (_p (_a _v7 _v0))) (_B 43 (_L (_le (_a (_s (_m 4 _v9) (_m 3 _v0)) _v1) (_s (_m 2 _v7) _v6))) (_L _0))) (_B 45 (_L _0) (_B 46 (_L _0) (_L _0))))))) (_J 5 (_J 11 (_J 22 (_J 37 (_C 11 (-1) (_V 3 0x10f0107102b) (_J 21 (_J 10 (_C 0 0 (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_V 5 0x12101170115012c022e) (_V 18 0x4a530aa804981b182a21c1a0a5875e8294af135ce40a487d7828b459d0a2a01c428903860a2037ac2850deb0a112390281273f0a000c7f803ab0d8c0ab8d5302ad))) (_V 19 0x201c42a8012606c60a881b182a106c60a5c706829601fad60e5475e8294af135ce40a486a982911f5e0a2c05bba438a0125c60e1c05bc286a2910a16f4dc284017e740eb00c7f803ab)) (_V 21 0xa2910aa8089836302a50d8c0a901b1829c538e0a641b182980d8c0a5ce0d02963af40a500578293b9c80a48d5302913ebc0a2eed2c2ac0107a80e29311028827c00a127ecc2810164db0e0018ff003ab)) (_J 21 (_V 21 0xa2910aa931742a802260d8c0a9436302a406c60a714e3829906c60a60363029738340a5aa6402953af40a500578293b9c80a48d5302913ebc0a2eed2c2894c440a209f002849fb30a0418ff003ab) (_J 10 (_V 19 0x17a650ea8149887782a221de0a8487782978c820a5af52429593620a500dac29301d0740e4a14f82919cd60a2c0503e438a0282350e24b2d8288380b0a1405cce83818e0b0a003e7d803ab) (_V 19 0xa2910aa8089836302a20d8c0a854e382990d8c0a5ce0d0296354c0a54ebd0294015e0a4ee720292354c0a44faf028bc8d70ab004038838a3eb80a227ecc281016ba10e0018ff003ab))))) (_C 11 (-1) (_V 3 0x10f0107102b) (_J 21 (_C 12 (-1) (_V 3 0x1110104022c) (_J 10 (_V 18 0x24b8c2aa02260d8c0a9412f429a04bd0a6117002963af40a500578293b9c80a48faf028b92460a28045cf43891f5c0a14474028490050a04e2bc2806a980ab018ff003ab) (_V 17 0xa2910aa8089836302a5538e0a6517002963af40a500578293b9c80a4836302913ebc0a2f235c2ad011bfa0e28fae02889fb30a0405e4b43804f800ab018ff003ab))) (_J 21 (_V 17 0xa2910aa94c8c2a802260d8c0a954e3829945c00a5ac1582953af40a500578293b9c80a48d5302913ebc0a2f235c2893eb80a209f002849fb30a0418ff003ab) (_J 10 (_V 17 0x16cd90ea8149887782a5ae600a5ada0c29593620a500dac29301d0740e4a14f82919cd60a2c05dca438a02c5f10e2425e828753230a140596b838194d10a003e7d803ab) (_V 17 0xa2910aa8089836302a5538e0a65170029627c00a54ebd0294015e0a4ee720292354c0a44faf028bc8d70ab0046fe838a3eb80a227ecc28101792d0e0018ff003ab)))))) (_C 11 (-1) (_V 3 0x10f0107102b) (_C 2 (-1) (_V 4 0x12801270102022c) (_J 37 (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_J 12 (_V 22 0x28a442aa38340a9c089836302a50d8c0a900550143a106c60a701b182980161910e5c0948203963af40a500578293b9c80a48363029101fe7a0e34041ea038c3ebc0a2d31102889fb30a053e002ad063fc00eac0aa0283ae) (_V 22 0x28a442aa02260d8c0a9436302a44c5d0a841b1829c06c60a6167a4297538e0a58ebd0294015e0a4ee7202920d8c0a44e0d028c3ebc0a2f3dd028984780a227ecc28110d60a013e002ad063fc00eae62e82ae)) (_V 18 0x28a442aa0d630aa0089836302a2538e0a58ebd0294015e0a4ee7202923ebc0a2eed2c2893eb80a20e0d02839fb30a06f7882806a980ab5c1a02ac063fc00eac6c602ae))) (_C 12 (-1) (_V 3 0x1110104022d) (_J 12 (_V 18 0x26f2c2aa02260d8c0a95ba982963af40a500578293b9c80a4851ec28c3ebc0a2f06fc28923a00a20363028545c00a0e63b4281bde20a01aa602ad8b800ab018ff003ab) (_V 18 0x26f2c2aa02260d8c0a94c51429a31450a61ba982963af40a500578293b9c80a49170028c3ebc0a2e93d428969600a20363028598ed0a0632742806a980ab418ff003ab))))))) (_J 22 (_J 37 (_C 11 (-1) (_V 3 0x10f0107102b) (_J 21 (_J 10 (_C 0 0 (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_V 5 0x12101170115012c022e) (_V 19 0x16ee90ea9a2a82a904261b180a88de1429a37850a61c1a029675e80a500af02930173900e49f5e028bcf4f0a24fae02853eb80a1005a4b43815e6b0a0031fe003ab36300abb54c02ad))) (_V 19 0x106d42a8012606c60a881b182a106c60a5c70682960239920e5475e8294af135ce40a486a982911f5e0a2c05bba438a01a33e0e1c05bc286e14d0a17efcc284017e740eb00c7f803ab)) (_V 21 0x16ee90eaa9d882a904261b180a946c602a40d8c0a7036302981b180a5dc1a029675e80a500af02930173900e49aa602917d780a2d477c2ac0114600e2a62202884f800a1005a4b4381fde30a0031fe003ab)) (_J 21 (_V 21 0x16ee90eaa9d882a9c2810aa010986c602a51b180a90363029c0d8c0a606c6029770680a5ab01029575e80a500af02930173900e49aa602917d780a2d477c28998880a213e0028401692d0e0431fe003ab) (_V 19 0x1f7dd0ea8149887782a221de0a8487782978c820a5bf01429593620a500dac29301d0740e4a14f8291b4e70a36735828b0148890e25430828776c70a1407c2c83814f4f0a003e7d803ab)))) (_C 11 (-1) (_V 3 0x10f0107102b) (_C 12 (-1) (_V 3 0x1110104022c) (_V 18 0x5bba43aa68aa0aa410986c602a5529d0a694a742988b800a59d7a029402bc0a4c05ce403927d780a2fa99c2893eb80a148e8028401692d0e04a0ec280d5300ab031fe003ab)))) (_C 11 (-1) (_V 3 0x10f0107102b) (_C 2 (-1) (_V 4 0x12801270102022c) (_J 37 (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_V 23 0xe14d0aa8089836302a50d8c0a914b942a106c60a701b1829860710a5d3f202963af40a500578293b9c80a483630291f72a0a34faf028b51fc0a25311028838340a0f79bc2814f800ab5c1a02ac063fc00eae97282ae) (_V 19 0x2ddd20ea80428dc3a9082636300a8baf4029405780a4c0b9c80392faf00a2c04b36038971c60a211234285448d0a13834028302d25a0e0405930c38001aa600eb40706803ac18ff000eadb1802ae))) (_C 12 (-1) (_V 3 0x1110104022d) (_V 18 0xb77483aa010a370ea42098d8c02a5ebd00a5015e029302e7200e4bebc028b0163080e25c718288448d0a1439742840117000e0c0b4968381012e930e0006a9803ad022e000eb063fc003ab))))))) (_J 11 (_J 22 (_J 37 (_C 11 (-1) (_V 3 0x10f0107102b) (_J 21 (_J 10 (_C 0 0 (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_V 5 0x12101170115012c022e) (_V 18 0x28a442aa02260d8c0a89165c29a45970a60e0d02963af40a500578293b9c80a48faf028b538e0a2aed2c2893eb80a227ecc28124bd0a0018ff003ab1b180ab9aa602ad))) (_V 19 0x1a3730ea0089836302a20d8c0a84363029738340a580ac2283953af40a500578293b9c80a48d5302913ebc0a2c0b774838a3eb80a200b78286a2910a14d53028402fce80eb018ff003ab)) (_V 21 0xa2910aa8089836302a50d8c0a901b1829c538e0a641b182980d8c0a5ce0d02963af40a500578293b9c80a48d5302913ebc0a2eed2c2ac0107a80e29311028827c00a127ecc2810164db0e0018ff003ab)) (_J 21 (_V 21 0xa2910aa931742a802260d8c0a9436302a406c60a714e3829906c60a60363029738340a5aa6402953af40a500578293b9c80a48d5302913ebc0a2eed2c2894c440a209f002849fb30a0418ff003ab) (_J 10 (_V 21 0x145220ea810986c602a21b180a84e02c29e380b0a75c05829a53230a5dc1a0296a2a30a55d7a029402bc0a4c05ce403926a980a45f5e028ba71c0a280646b83897d700a2004fd98381666d0a0031fe003ab) (_V 19 0xa2910aa8089836302a20d8c0a854e382990d8c0a5ce0d0296354c0a54ebd0294015e0a4ee720292354c0a44faf028bc8d70ab004038838a3eb80a227ecc281016ba10e0018ff003ab))))) (_C 11 (-1) (_V 3 0x10f0107102b) (_J 21 (_C 12 (-1) (_V 3 0x1110104022c) (_C 20 (-1) (_V 19 0x2de0aa806eeb43a802260d8c0a94175c483a102d25a0e64175c4839745c00a5821fc083953af40a500578293b9c80a4836302913ebc0a2cfae02889fb30a153e002ac063fc00eac2eb8903ad) (_J 10 (_V 18 0x28a442aa02260d8c0a89165c29a45970a60e0d02963af40a500578293b9c80a48faf028b538e0a2aed2c2893eb80a227ecc28124bd0a01aa602ac063fc00eac6c602ad) (_V 17 0xa2910aa8089836302a5538e0a6517002963af40a500578293b9c80a4836302913ebc0a2f235c2ae011bfa0e28fae02889fb30a0405e4b43804f800ab018ff003ab)))) (_J 21 (_V 17 0xa2910aa94c8c2a802260d8c0a954e3829945c00a5ac1582953af40a500578293b9c80a48d5302913ebc0a2f235c2893eb80a209f002849fb30a0418ff003ab) (_J 10 (_V 21 0x145220ea810986c602a21b180a84e02c29e380b0a75c05829a53230a5dc1a0296a2a30a55d7a029402bc0a4c05ce403926a980a45f5e028ba71c0a280646b83897d700a2004fd98381666d0a0031fe003ab) (_V 17 0xa2910aa8089836302a5538e0a65170029627c00a54ebd0294015e0a4ee720292354c0a44faf028bc8d70ab0046fe838a3eb80a227ecc28101792d0e0018ff003ab)))))) (_C 11 (-1) (_V 3 0x10f0107102b) (_C 2 (-1) (_V 4 0x12801270102022c) (_J 37 (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_J 12 (_V 22 0x28a442aa38340a9c089836302a50d8c0a900550143a106c60a701b182980161910e5c0948203963af40a500578293b9c80a48363029101fe7a0e34041ea038c3ebc0a2d31102889fb30a053e002ad063fc00eac0aa0283ae) (_V 22 0x28a442aa02260d8c0a9436302a44c5d0a841b1829c06c60a6167a4297538e0a58ebd0294015e0a4ee7202920d8c0a44e0d028c3ebc0a2f3dd028984780a227ecc28110d60a013e002ad063fc00eae62e82ae)) (_V 18 0x28a442aa0d630aa0089836302a2538e0a58ebd0294015e0a4ee7202923ebc0a2eed2c2893eb80a20e0d02839fb30a06f7882806a980ab5c1a02ac063fc00eac6c602ae))) (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_J 12 (_V 19 0xa2910aa917002a702260d8c0a9405bc743a1016f1d0e5c0a05c83963af40a500578293b9c80a483630291022de40e34046fe838c3ebc0a2cfae02889fb30a053e002ad063fc00eac0b78e83ae) (_V 19 0xa2910aa8089836302a553230a854c8c297538e0a58ebd0294015e0a4ee7202920d8c0a45170028c3ebc0a2f58e828984780a227ecc2810a100a013e002ad063fc00eae99182ae)) (_V 18 0x28a442aa0d630aa0089836302a2538e0a58ebd0294015e0a4ee7202923ebc0a2eed2c2893eb80a20e0d02839fb30a06f7882806a980ab5c1a02ac063fc00eac6c602ae))))))) (_J 22 (_J 37 (_C 11 (-1) (_V 3 0x10f0107102b) (_J 21 (_J 10 (_C 0 0 (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_V 5 0x12101170115012c022e) (_V 18 0x5bba43aaa7620aa410986c602a2b4f50a6ad3d429870680a59d7a029402bc0a4c05ce403927d780a2d477c2897d700a2005a4b43811fb30a0031fe003ab36300abb54c02ad))) (_V 19 0x164b70ea0089836302a20d8c0a84363029738340a580ac2283953af40a500578293b9c80a48d5302913ebc0a2c0b774838a3eb80a200b78286e14d0a14d53028402fce80eb018ff003ab)) (_V 21 0x16ee90ea810986c602a51b180a90363029c0d8c0a606c6029770680a59d7a029402bc0a4c05ce403926a980a45f5e028bf9410ab005a04438a98880a214ec42854f800a1005a4b438101a5450e0031fe003ab)) (_J 21 (_V 21 0x16ee90eaa9d882a9c2810aa010986c602a51b180a90363029c0d8c0a606c6029770680a5ab01029575e80a500af02930173900e49aa602917d780a2d477c28998880a213e0028401692d0e0431fe003ab) (_V 21 0x1c29a0ea810986c602a21b180a85db1c29e76c70a77b63829a91df0a5dc1a0296e15f0a55d7a029402bc0a4c05ce403926a980a44053b1038d7d780a2c65182897d700a2006f37838127b10a0031fe003ab)))) (_C 11 (-1) (_V 3 0x10f0107102b) (_J 21 (_C 12 (-1) (_V 3 0x1110104022c) (_C 20 (-1) (_V 19 0x2de0aa805f3c43a802260d8c0a94175c483a102d25a0e64175c4839745c00a5821fc083953af40a500578293b9c80a4836302913ebc0a2cfae0288de6f0a153e002ac063fc00eac2eb8903ad) (_V 17 0x16ee90eaa9d882a9b4f50aa010986c602a270680a59d7a029402bc0a4c05ce403927d780a2d477c2897d700a2005a4b4381d4a80a0354c02ac0c7f800eacd8c02ad))) (_J 21 (_V 17 0x16ee90eaa9d882a9d00d0aa010986c602a58b800a5ae64029575e80a500af02930173900e49aa602917d780a2db3dc2897d700a213e0028401692d0e0431fe003ab) (_V 21 0x1c29a0ea810986c602a21b180a85db1c29e76c70a77b63829a91df0a5dc1a0296e15f0a55d7a029402bc0a4c05ce403926a980a44053b1038d7d780a2c65182897d700a2006f37838127b10a0031fe003ab))))) (_C 11 (-1) (_V 3 0x10f0107102b) (_C 2 (-1) (_V 4 0x12801270102022c) (_J 37 (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_V 23 0xe14d0aa8089836302a50d8c0a914b942a106c60a701b1829860710a5d3f202963af40a500578293b9c80a483630291f72a0a34faf028b51fc0a25311028838340a0f79bc2814f800ab5c1a02ac063fc00eae97282ae) (_V 18 0x5bba43aaa7620aa512342a804261b180a89d7a029402bc0a4c05ce403927d780a2d477c2897d700a21c1a028301692d0e0752a0280d5300ab783402ac0c7f800eacd8c02ae))) (_C 12 (-1) (_V 3 0x1110104022d) (_C 20 (-1) (_V 20 0x385342aa02260d8c0a95307c2a14c1f0a5cedd82963af40a500578293b9c80a483630291e2d80a34faf028b58c20a24fae028845c00a0f79bc2814f800ab62e002ac063fc00eae60f82ae) (_V 18 0x5bba43aaa7620aa512342a804261b180a89d7a029402bc0a4c05ce403927d780a2d477c2897d700a21c1a028301692d0e0752a0280d5300ab783402ac0c7f800eacd8c02ae))))))))) 43 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr10.1,⟨rr10.2,rr11⟩⟩⟩,⟨⟨rr18,⟨rr2,rr20.1⟩⟩,⟨rr20.2,⟨rr21,rr23⟩⟩⟩⟩,⟨⟨⟨rr25,⟨rr28,rr3⟩⟩,⟨rr30.1,⟨rr30.2,rr31.1⟩⟩⟩,⟨⟨rr31.2,⟨rr32,rr34⟩⟩,⟨rr35,⟨rr36,rr37⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr38,⟨rr39,rr4⟩⟩,⟨rr40,⟨rr41.1,rr41.2⟩⟩⟩,⟨⟨rr43,⟨rr44.1,rr44.2⟩⟩,⟨rr45.1,⟨rr45.2.1,rr45.2.2⟩⟩⟩⟩,⟨⟨⟨rr46.1,⟨rr46.2,rr47⟩⟩,⟨rr49,⟨rr6,rr7⟩⟩⟩,⟨⟨rr8,⟨rr9,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:4*u ≤ z+k-r+w ∧ z+k-r+w ≤ 4*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr19:w ≤ r+i ∨ 2*w+e ≤ r+2*g+2*i ∨ 10*w+4*e ≤ 8*r+8*g+10*i+4 := by clear * - ml;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:g ≤ r := by clear * - far;omega
  have rr25:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have rr27:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - far;omega
  have rr28:w ≤ 2*r+i := by clear * - far;omega
  have rr30:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a ∧ 2 ≤ M := by clear * - vm ii iv;omega
  have rr31:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr32:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr33:0 ≤ cr := by clear * - crn;omega
  have rr35:0 ≤ pure := by clear * - puren;omega
  have rr36:0 ≤ out := by clear * - outn;omega
  have rr37:i ≤ e := by clear * - ni gpos;omega
  have rr38:g ≤ 7 ∨ 9 ≤ g ∨ r ≤ 7 ∨ w ≤ r+4+i := by clear * - limit;omega
  have rr39:e ≤ 0 ∨ a ≤ 0 ∨ 1 ≤ i ∨ 1 ≤ v ∨ 1 ≤ cr := by clear * - cre gpos eu ii vn;omega
  have rr43:0 ≤ M+i := by clear * - mn;omega
  have rr44:0 ≤ fer+i := by clear * - ferLo;omega
  have rr46:fer+2*((r-fer)/2) ≤ r ∧ r ≤ fer+2*((r-fer)/2) := by clear * - ferPar er;omega
  have rr47:0 ≤ sy := by clear * - syLo;omega
  have rr48:sy ≤ 1 := by clear * - syHi;omega
  have rr49:a+M ≤ 2*fer+sy ∧ 2*fer+sy ≤ a+M := by clear * - fct;omega
  have rr50:2*((M-w)/2) ≤ M-w ∧ M-w ≤ 2*((M-w)/2)+1 ∧ w+2*((M-w)/2) ≤ ch := by clear * - contact2;omega
  have rr51:2*(((r-fer)/2)/2) ≤ ((r-fer)/2) ∧ ((r-fer)/2) ≤ 2*(((r-fer)/2)/2)+1 := by clear * - contact1;omega
  have rr52:M+w+fer-a-g+2*(((r-fer)/2)/2) ≤ ch ∨ 2*r-e-a ≤ ch := by clear * - contact1;omega
  have rr53:1 ≤ e ∨ 1 ≤ i ∨ a ≤ 1 ∨ 3 ≤ a ∨ 2 ≤ M := by clear * - mev en ii;omega
  have rr54:r ≤ 2 ∨ e ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ i ∧ a ≤ 0 ∨ 2 ≤ M := by clear * - mo gpos eu en ii an;omega
  have rr56:r ≤ fer ∨ 1 ≤ e ∨ 2*g ≤ r ∨ sy ≤ 0 := by clear * - sy0 gpos en;omega
  have rr57:r ≤ fer ∨ e ≤ 0 ∨ 2*g+i-1 ≤ r ∨ 1 ≤ sy := by clear * - sy1 gpos eu;omega
  have rr58:1+(100009)*i+(-367)*b+(-93929)*v+(49647)*k+(24851)*r+(-7194)*e+(-38486)*w+(-8028)*g+(6822)*(2*(a/2))+(8030)*(4*D)+(12798)*(16*(g/16))+(23780)*cr+(175)*pure+(7546)*out+(1734)*ch ≤ 0 := by clear * - bad gpos;omega
  exact _go 25 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L ((r-e)/2)))) (_B 4 (_L r) (_B 5 (_L e) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L k) (_L w))) (_B 11 (_B 10 (_L u) (_L D)) (_B 12 (_L (u/2)) (_L g))))) (_B 20 (_B 16 (_B 14 (_L (g/8)) (_B 15 (_L v) (_L M))) (_B 18 (_B 17 (_L (g/16)) (_L (a/2))) (_B 19 (_L cr) (_L pure)))) (_B 23 (_B 21 (_L out) (_B 22 (_L fer) (_L ((r-fer)/2)))) (_B 25 (_B 24 (_L sy) (_L ((M-w)/2))) (_B 26 (_L ch) (_L (((r-fer)/2)/2))))))) (_B 35 (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cq34e_0) (_L _cq34e_1))) (_B 6 (_B 5 (_L (_p _v5)) (_L (_p _v6))) (_B 7 (_L _cq34e_3) (_L _cq34e_4)))) (_B 12 (_B 10 (_B 9 (_L _cq34e_5) (_L _cq34e_6)) (_B 11 (_L _cq34e_7) (_L _cq34e_8))) (_B 14 (_B 13 (_L _cq34e_31) (_L (_le _v1 _v0))) (_B 15 (_L _cq34e_9) (_B 16 (_L _cq34e_10) (_L _cq34e_11)))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_p _v6)) (_L (_le _v6 (_n 0)))) (_B 20 (_L (_le _v14 _v4)) (_L (_le _v12 _v3)))) (_B 23 (_B 22 (_L _cq34e_32) (_L _cq34e_33)) (_B 24 (_L (_le _v8 (_a (_m 2 _v3) _v0))) (_B 25 (_L (_p _v14)) (_L _cq34e_34))))) (_B 30 (_B 28 (_B 27 (_L (_le (_m 16 _v16) _v12)) (_L (_le _v12 (_a (_m 16 _v16) (_n 8))))) (_B 29 (_L (_le (_m 2 _v17) _v5)) (_L (_le _v5 (_a (_m 2 _v17) (_n 1)))))) (_B 32 (_B 31 (_L (_p _v18)) (_L (_p _v19))) (_B 33 (_L (_p _v20)) (_B 34 (_L (_le _v0 _v4)) (_L _cq34e_12))))))) (_B 52 (_B 43 (_B 39 (_B 37 (_B 36 (_L _cq34e_35) (_L _cq34e_13)) (_B 38 (_L (_p (_a _v15 _v0))) (_L (_p (_a _v21 _v0))))) (_B 41 (_B 40 (_L _cq34e_15) (_L _cq34e_16)) (_B 42 (_L (_p _v23)) (_L (_le _v23 (_n 1)))))) (_B 47 (_B 45 (_B 44 (_L (_le (_a _v5 _v15) (_a (_m 2 _v21) _v23))) (_L (_le (_a (_m 2 _v21) _v23) (_a _v5 _v15)))) (_B 46 (_L (_p _v4)) (_L (_le (_m 2 _v24) (_s _v15 _v8))))) (_B 49 (_B 48 (_L (_le (_s _v15 _v8) (_a (_m 2 _v24) (_n 1)))) (_L _cq34e_17)) (_B 50 (_L (_le (_m 2 _v26) _v22)) (_B 51 (_L _cq34e_18) (_L _cq34e_36)))))) (_B 61 (_B 56 (_B 54 (_B 53 (_L _cq34e_37) (_L _cq34e_38)) (_B 55 (_L _cq34e_19) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 100009 _v0)) (_m (-367) _v1)) (_m (-93929) _v14)) (_m 49647 _v7)) (_m 24851 _v3)) (_m (-7194) _v4)) (_m (-38486) _v8)) (_m (-8028) _v12)) (_m 6822 (_m 2 _v17))) (_m 8030 (_m 4 _v10))) (_m 12798 (_m 16 _v16))) (_m 23780 _v18)) (_m 175 _v19)) (_m 7546 _v20)) (_m 1734 _v25)) (_n 0))))) (_B 58 (_B 57 (_L _cq34e_2) (_L _cq34e_14)) (_B 59 (_L _0) (_B 60 (_L _0) (_L _0))))) (_B 65 (_B 63 (_B 62 (_L _0) (_L _0)) (_B 64 (_L _0) (_L _0))) (_B 67 (_B 66 (_L _0) (_L _0)) (_B 68 (_L _0) (_B 69 (_L _0) (_L _0)))))))) (_C 13 1 (_C 2 3 (_V 5 0x1380114010e0102023b) (_C 4 0 (_C 9 2 (_J 51 (_J 21 (_C 17 (-1) (_V 3 0x11d0104023e) (_C 24 (-5) (_J 22 (_V 22 0x307bc2b902370d8c0acc36302b26bbb0abc1b182a806c60a99e51c2a581740a84ebd02a0015e0a7ee72029e0d8c0a758ff029b29ea0a6323b029617b80a3bebc0288bf110a075dd82bf4f800afae6a02bc) (_J 54 (_V 25 0x511dc3b901370299ef0ed81b182b306c60ac80512003af014b460eb0052d183a903630aa0091af03a11d7a0a82bc7d739029e1aa60a74c7f829b03a2f30e6004dd983c0027aa80e39f5e028801c6ff0e1c071bfc3850143080e040a24003bf071bfc0ef4098b583bc) (_J 54 (_Z 60 54) (_J 54 (_V 24 0x9df6c3b906370278110ed8a2902b328a40ac828a42ab0a290aa851482a832cd0a96c3702a0041a0a7c08b56039e9fe40a7404afd039b0145f60e6205a42960434780e380bc340388641c0a1d9070285026f410e040636603800190700ef6a2702bc) (_C 22 3 (_J 52 (_Z 60 52) (_J 52 (_V 3 0x1340121013c) (_J 52 (_V 10 0x234012f012c0129022801160314010e023f0441) (_J 52 (_C 2 4 (_V 13 0x1390334032104180340060e0207020505020101083d083c0a42) (_V 26 0x511943b9033714520acc51482b2f0320ab451482ac14520aa4f3d82a8586e0a80083429f0116ac0e793fc829d95fa0a6f1364298274e0a58ac202900178680e210bf428742fd0a140512003830140180e071b30280010bf40ef40561003ba0289000f0996682c1)) (_C 2 4 (_V 13 0x1390334032f032104180207020502020101063f083d053c0442) (_V 26 0x511943b9033714520acc51482b2f0320ab451482ac14520aa4f3d82a8586e0a80083429f0116ac0e793fc829d95fa0a6f1364298274e0a58ac202900178680e210bf428742fd0a140512003830140180e071b30280010bf40ef40561003ba0289000f0996682c1)))))) (_V 24 0x307bc2b90237f7720ad836302b30d8c0acb08042aff7720aac0785603a701c6ff0e97fde82a13af40a80057829fb9c80a78d53029d63fc0a6ca7a8298011f320e58089ab0390faf00a22fc442810184020efc04deb83bc1135600ee80f40f03c1)))))) (_C 26 1 (_J 22 (_V 22 0x60f783b904371b180ace8a402b21b180ab06c602a951480aa1d7a02a002bc0a7c05ce4039e36300a771fe029b53d40a60051fec3968d990a54052a8838e01f5e00e2005f888381470f0a01a3402be70680af0043bc03c0) (_C 9 1 (_V 24 0x57c2c3b9033714520acde7b02b214520ab051482a93cf60aa161b82a0020d0a7c045ab039e95fa0a6c04bdc439828a40b06fd0829401341e0e3805e1a038878490a1de124285015abe0e05db682809fe40af951382bc01e1240f0b2cd02c0) (_J 54 (_V 24 0x511943b9033732cd0ad851482b314520ac851482ac14520aa428a42a8586e0a80083429f0116ac0e793fc829d95fa0a6f1364298274e0a580512003940119780e3805e1a038842fd0a1d0bf42850140180e071b30280010bf40ef551382bc) (_J 54 (_Z 60 54) (_J 54 (_V 25 0x266ec0ee418dc0a67bc3b628a40acca2902b232cd0ab828a42ab0a290aa851482a8b0dc0a80106829f022d580e7a7f9029d012bf40e6c0408e839881690a5811e0d038e02f0d00e2108f8287423e0a1409794838101f3320e0196682bf0108f80ef6a2702bc) (_C 17 0 (_V 25 0x4dc1b182b328a40ac81b182ac06c60aa451482a81d7a0a82bc7d739029e015f0b0e74c7f829b01517f0e580a234c394016ee90e4f07bc2920e4f0a4005bc28d7d780a2307bc28601853a0e00062c0c3bc72780ae80a23283c30307bc0f090ef02c0) (_C 22 2 (_C 11 0 (_V 3 0x10b02450142) (_V 25 0x15f0b0ee40cdc51482b314520ac851482ac14520aa4f3d82a8586e0a80083429f0116ac0e7a57e829b012f710e60a2902c1bf420a5004d07838e0178680e25e12428778490a14056af838176da0a000d66303bd544e0af00bc3403c5659a0b127f902c3)) (_V 26 0x8dc0545fc3b60d8c0acc36302b2015f0b0eb80545fc3ab0295720e9cebd02a0015e0a7ee72029e63fc0a6c050fcc396f4850a500b77483930183de0e4805eea439002de0a37ebc02880183de0e180c29d038002be160efc0c58183bc0bdd480ee814e1c03c46a980b0c183de03c2)))))))) (_J 54 (_V 4 0x136023101270440) (_J 54 (_Z 60 54) (_J 54 (_V 25 0x2920f0ee418dc0709003b628a40acca2902b232cd0ab828a42ab0a290aa851482a8b0dc0a80106829f022d580e7879ec29d012bf40e6c06bb1839803cba80e380bc34038898840a1e62102850289750e0405c724380659a0afc040b483be0262100ef6a2702bc) (_V 23 0xc1ef0ae408dd3e942b60d8c0acc048df03b15d310ab93e942ab91be0a9cebd02a0015e0a7ee72029e63fc0a6ca7a829830680a51208028efaf00a210864284bf110a071e14280ba620afdaa602be38340af00988403c0))))))) (_V 23 0x1517f0ee40cdc51482b314520ac828a42a80a290a9851482a54f2e0a8561b82a0020d0a7c045ab039e4ff20a7657e829bf9410a6340c429501c3f60e3805e1a03885d310a1d74c42853ba00a100534c83810174c40ef68df02bc)) (_J 22 (_V 17 0xc1ef0ae408dc36302b33af40a80057829fb9c80a78d53029d63fc0a6ca7a82986abd0a59ca0429497c50a3bebc028827c00a12fc442815cc80a0117002bc) (_C 17 0 (_V 17 0xc1ef0ae408dc36302b33af40a80057829fb9c80a79e12429d63fc0a6ca7a82986abd0a58051fec39497c50a3bebc0288bf110a071e1428085fa0afd17002bc) (_C 9 1 (_V 19 0x288d30ee414dc87782b393620a800dac29f01d0740e7afd0829cf9f60a6c0be2fc398e1200af8087da838e0273580e20051fec3870147fb0e140a06a038106d40a000a24003bfae600af0147fb03c0) (_C 11 0 (_V 3 0x10b02410140) (_V 20 0x57c2c3b9033714520acd61b82a0020d0a7c045ab039e95fa0a6c04bdc439814520afafd08294011fcc0e3805e1a038978490a1de124285015abe0e05db682809fe40afc0d66303bd68a00af00bc3403c1)))))) (_J 51 (_J 22 (_V 23 0xac682b9013706c60acc1b182b203630aa00d8c2a606c60a9475e82a0af1f5ce40a786a9829d31fe0a6f40c4296c2810a4daeec2920bdc0a39f5e02886bbb0a184f8028429ab0a04ac0428001aeec0ef77a6c2bc) (_J 54 (_J 34 (_Z 14 34) (_J 34 (_V 3 0x1220110083a) (_J 34 (_V 3 0x1220114010e) (_V 25 0x13710ef0ad81b182b306c60ac81b182ac06c60aa40d8c2a80144650e8875e82a0af1f5ce40a786a9829d31fe0a6c34682960914016ee90e4f07bc2920e4f0a4005bc28d7d780a2307bc28640d50a000c1ef03bd018b030ef1c9e02ba)))) (_J 54 (_Z 60 54) (_J 54 (_V 22 0x307bc2b902378ff30ad836302b30d8c0ac80d8c2ab03630aa81b182a810ef0a94ebd02a0015e0a7ee72029e354c0a758ff029b29ea0a60c8382972b230a5b856028efaf00a22fc4428184880a00e0d02bc) (_J 34 (_Z 14 34) (_J 34 (_V 3 0x1220110083a) (_J 34 (_V 3 0x1220114010e) (_V 25 0x8dc0d8c2b60d8c0acc36302b203630aac1b182a810ef0a9409df6c3a23af40a80057829fb9c80a78d53029d63fc0a6cac8c296121402ddd20e4c060f783923e7c0a400b7828dfaf00a20060f7838681aa0a00183de03bd0316060ef007cf803ba)))))))) (_J 22 (_V 19 0x9edc2b9013706c60acc75e82a0af1f5ce40a786a9829d31fe0a6f8480296d00d0a4dca0429212a20a39f5e028872810a184f8028426480a04b99028001ca040ef7cbb42bc) (_J 34 (_Z 14 34) (_J 34 (_V 3 0x1220110083a) (_J 34 (_V 3 0x1220114010e) (_V 20 0x4dc1b182b30144650e8875e82a0af1f5ce40a786a9829d31fe0a6c4f802960914016ee90e4f07bc29215150a4005bc28d7d780a2307bc28640d50a000c1ef03bd0191c90ef2a2a02ba))))))) (_C 9 2 (_J 51 (_J 22 (_J 53 (_V 3 0x1350114010e) (_J 53 (_Z 60 53) (_J 53 (_V 23 0xc1ef0ae408dcac8c2b50d8c0acc36302b203630aac0d8c2aa06c60aa043bc2a53af40a80057829fb9c80a78d53029d63fc0a6ca7a82985d310a585ee028efaf00a21aeec283bf110a05659428033870af35dd82bb) (_J 53 (_V 22 0x307bc2b9023756020ad436302b30d8c0ac81b182a806c60a9836302a53af40a80057829fb9c80a78d53029d63fc0a6ca7a82985d310a585ee028efaf00a209f002846bbb0a0efc4428133870af35dd82bb) (_V 23 0xc1ef0ae408dc43bc2b50d8c0acc36302b203630aac0d8c2aa06c60aa0ebd02a0015e0a7ee72029e354c0a758ff029b29ea0a6174c429617b80a3bebc02882b230a11aeec283bf110a05a95028033870af35dd82bb))))) (_J 35 (_Z 60 35) (_J 35 (_V 23 0xc1ef0ae408dc36302b30d8c0ac81b182a806c60a9836302a535710a8cebd02a0015e0a7ee72029e354c0a758ff029b29ea0a6174c4296a2aa0a43ebc028801261d0e0efc44281b3330a03b7a42bc024c3a0eec1455403ba) (_J 35 (_V 26 0x9df6c3b9063728a40acca2902b20a290aac28a42aa14520aa0cb342a5018d980e8ec3702a0041a0a7c08b56039e9fe40a7404afd039b0145f60e6205a4296bbaa0a400bc340388641c0a1d90702850278110e0c09bd043810190700ef4073dd43bc04f0220eec1775403ba) (_J 35 (_V 26 0x9df6c3b9063728a40acca2902b20a290aac28a42aa14520aa0cb342a50145f60e8ec3702a0041a0a7c08b56039e9fe40a7404afd039b81690a5aeea829002f0d00e219070287641c0a1409e044383026f410e040636603800190700ef4073dd43bc04f0220eec1775403ba) (_V 26 0x9df6c3b9063728a40acca2902b20a290aac28a42aa14520aa0cb342a5022d580e8ec3702a0041a0a7e7f9029d012bf40e6c0517d839881690a5aeea829002f0d00e219070287641c0a1409e044383026f410e040636603800190700ef4073dd43bc04f0220eec1775403ba)))))) (_J 22 (_V 18 0x307bc2b902370d8c0accebd02a0015e0a7ee72029e354c0a758ff029b29ea0a61aaf429625440a3bebc028827c00a11ca04283bf110a0573202802cc10af394082bb) (_V 21 0x144650ee40cdc51482b3586e0a80083429f0116ac0e793fc829d95fa0a6f13642983ba00a58fd682900178680e210bf428742fd0a140512003830140180e071b30280010bf40ef76f802bc0289000eec07eb403ba))) (_J 51 (_J 22 (_V 23 0xac682b91c1a0ae004dc1b182b306c60ac80d8c2a803630a981b182a5c2810a9075e82a0af1f5ce40a786a9829d31fe0a6f40c42966bbb0a482f7028e7d780a21aeec28613e00a10a6ac281ed820a0006bbb03bd) (_J 34 (_Z 14 34) (_J 34 (_V 3 0x1220110083a) (_J 34 (_V 4 0x1220103013c023b) (_J 25 (_V 26 0xe0882b802370d8c0acc36302b203630aac0d8c2aa06c60aa043bc2a50277db0e88ebd02a0015e0a7ee72029e354c0a758ff029b02ddd20e64ac8c2960183de0e48fa3829002de0a37ebc02880183de0e18480e06a8280060f780ef490ec07d1c03ba) (_V 25 0x38340ae008dc36302b30d8c0ac80d8c2ab03630aa81b182a802ddd20e90ebd02a0015e0a7ee72029e354c0a758ff029b10ef0b0009df6c39902a2fe0e5813bf203940183de0e48f9f029002de0a37ebc02880183de0e1817a118380060f780ef407cf803ba)))))) (_J 22 (_V 19 0x9edc2b922e00ae004dc1b182b3d00d0a9075e82a0af1f5ce40a786a9829d31fe0a6f848029672810a484a8828e7d780a21ca0428613e00a109920281fe710a000728103bd) (_J 12 (_V 20 0x45c00ae008dc36302b302ddd20e90ebd02a0015e0a7ee72029e354c0a758ff029b27b70a58060f783922a2a0a400b7828d0288d30e33ebc02880183de0e1824100d7dcc380060f780ef40545403ba) (_J 12 (_V 21 0x2370d8c0ace6ad82a43af40a80057829fb9c80a78d53029d63fc0a6c9f0029602431c0e4c060f7839202b3060e400b7828d0144650e33ebc02880183de0e180511dc383011c600e00183de03bd0288ee0eec5660c03ba) (_J 25 (_V 21 0x2370d8c0accebd02a0015e0a7ee72029e354c0a758ff029b02ddd20e649f002960183de0e4808c51039002de0a35038428cfaf00a20060f7838681d40a0e06a8280060f780ef404fe603bc0103a80eec4628803ba) (_V 20 0x22e00ae004dc1b182b3016ee90e9075e82a0af1f5ce40a786a9829d31fe0a6c0511943990158450e580a234c394c1ef0a485454290016f0a35f5e0288c1ef0a180bd08c3800307bc0ef6a2a02ba))))))))) (_C 9 2 (_V 22 0x561143b9544e0ae00cdc51482b014520abc51482a5586e0a80083429f0116ac0e793fc829d95fa0a6c045164398b87c0a53c18828f0178680e21aaf42876abd0a153fc82840153f80e05db6828001aaf40eec1e0c403ba) (_J 51 (_J 22 (_V 24 0x2b1a0ae470682b8013706c60acc1b182b203630aa00d8c2a606c60a970a042a41d7a0a82bc7d739029e1aa60a74c7f829bd0310a59aeec2920bdc0a3df5e02886bbb0a184f8028429ab0a07b60828001aeec0eed7b802ba) (_V 23 0xc1ef0ae4e0d02b802370d8c0acc36302b203630aac0d8c2aa06c60aa043bc2a53af40a80057829fb9c80a78d53029d63fc0a6ca7a8298320e0a5cac8c2968ff30a51459428ffaf00a22fc4428184880a000a2ca03ba)) (_J 22 (_V 20 0x27b70ae48b802b8013706c60acf40342a41d7a0a82bc7d739029e1aa60a74c7f829be1200a59ca0429212a20a3df5e028872810a184f8028426480a07f9c428001ca040eee54402ba) (_V 18 0x307bc2b945c00ae008dc36302b33af40a80057829fb9c80a78d53029d63fc0a6ca7a829842fd0a5c9f002967f040a51532028ffaf00a22fc4428184880a000a99003ba))))) 58 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr10.1,rr10.2⟩⟩,⟨⟨rr11,rr12⟩,⟨rr14.1,rr14.2⟩⟩⟩,⟨⟨⟨rr15,rr16⟩,⟨rr17.1,rr17.2⟩⟩,⟨⟨rr19,rr2⟩,⟨rr20,⟨rr21.1,rr21.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr22.1,rr22.2⟩,⟨rr23,rr24⟩⟩,⟨⟨rr25,rr27⟩,⟨rr28,⟨rr3,rr30⟩⟩⟩⟩,⟨⟨⟨rr31.1,rr31.2⟩,⟨rr32.1,rr32.2⟩⟩,⟨⟨rr33,rr35⟩,⟨rr36,⟨rr37,rr38⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr39,rr4⟩,⟨rr43,rr44⟩⟩,⟨⟨rr46.1,rr46.2⟩,⟨rr47,rr48⟩⟩⟩,⟨⟨⟨rr49.1,rr49.2⟩,⟨rr5,rr50.1⟩⟩,⟨⟨rr50.2.1,rr50.2.2⟩,⟨rr51.1,⟨rr51.2,rr52⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr53,rr54⟩,⟨rr56,rr58⟩⟩,⟨⟨rr6,rr9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr26:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n := by clear * - near;omega
  have rr27:a+2*g-w-r ≤ 4*n ∨ 2*g-r-i ≤ 8*n := by clear * - near;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr32:0 ≤ cr := by clear * - crn;omega
  have rr34:0 ≤ pure := by clear * - puren;omega
  have rr35:0 ≤ out := by clear * - outn;omega
  have rr36:2*(n/2) ≤ n ∧ n ≤ 2*(n/2)+1 ∧ 2*(n/2) ≤ D := by clear * - near;omega
  have rr37:i ≤ e := by clear * - ni gpos;omega
  have rr43:0 ≤ M+i := by clear * - mn;omega
  have rr44:0 ≤ fer+i := by clear * - ferLo;omega
  have rr45:fer ≤ r := by clear * - ferHi;omega
  have rr47:0 ≤ sy := by clear * - syLo;omega
  have rr49:a+M ≤ 2*fer+sy ∧ 2*fer+sy ≤ a+M := by clear * - fct;omega
  have rr50:2*((M-w)/2) ≤ M-w ∧ M-w ≤ 2*((M-w)/2)+1 ∧ w+2*((M-w)/2) ≤ ch := by clear * - contact2;omega
  have rr57:r ≤ fer ∨ e ≤ 0 ∨ 2*g+i-1 ≤ r ∨ 1 ≤ sy := by clear * - sy1 gpos eu;omega
  have rr58:1+(100009)*i+(-367)*b+(-93929)*v+(49647)*k+(24851)*r+(-7194)*e+(-38486)*w+(-8028)*g+(6822)*(2*(a/2))+(8030)*(4*D)+(12798)*(16*(g/16))+(23780)*cr+(175)*pure+(7546)*out+(1734)*ch ≤ 0 := by clear * - bad gpos;omega
  exact _go 24 (_B 10 (_B 5 (_B 2 (_B 1 (_L i) (_L b)) (_B 3 (_L ((r-e)/2)) (_B 4 (_L r) (_L e)))) (_B 7 (_B 6 (_L a) (_L g)) (_B 8 (_L w) (_B 9 (_L k) (_L n))))) (_B 15 (_B 12 (_B 11 (_L v) (_L (g/16))) (_B 13 (_L (a/2)) (_B 14 (_L cr) (_L pure)))) (_B 18 (_B 16 (_L out) (_B 17 (_L (n/2)) (_L D))) (_B 19 (_L M) (_B 20 (_L ((M-w)/2)) (_L ch)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cq34e_0) (_L _cq34e_1))) (_B 6 (_B 5 (_L (_p _v5)) (_L (_le (_n 8) _v6))) (_B 7 (_L (_le _v8 (_s _v3 _v7))) (_L (_le (_s _v3 _v7) _v8))))) (_B 12 (_B 10 (_B 9 (_L _cq34e_43) (_L (_p _v10))) (_B 11 (_L (_le (_m 16 _v11) _v6)) (_L _cq34e_30))) (_B 14 (_B 13 (_L (_le (_m 2 _v12) _v5)) (_L (_le _v5 (_a (_m 2 _v12) (_n 1))))) (_B 15 (_L (_p _v13)) (_B 16 (_L (_p _v14)) (_L (_p _v15))))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_le (_m 2 _v16) _v9)) (_L (_le _v9 (_a (_m 2 _v16) (_n 1))))) (_B 20 (_L (_le (_m 2 _v16) _v17)) (_L (_le _v0 _v4)))) (_B 23 (_B 22 (_L (_le (_a _v0 _v10) (_n 1))) (_L (_p (_a _v18 _v0)))) (_B 24 (_L (_le (_m 2 _v19) (_s _v18 _v7))) (_B 25 (_L (_le (_s _v18 _v7) (_a (_m 2 _v19) (_n 1)))) (_L (_le (_a _v7 (_m 2 _v19)) _v20)))))) (_B 30 (_B 28 (_B 27 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 100009 _v0)) (_m (-367) _v1)) (_m (-93929) _v10)) (_m 49647 _v8)) (_m 24851 _v3)) (_m (-7194) _v4)) (_m (-38486) _v7)) (_m (-8028) _v6)) (_m 6822 (_m 2 _v12))) (_m 8030 (_m 4 _v17))) (_m 12798 (_m 16 _v11))) (_m 23780 _v13)) (_m 175 _v14)) (_m 7546 _v15)) (_m 1734 _v20)) (_n 0))) (_L _cq34e_2)) (_B 29 (_L (_p _v3)) (_L (_p (_a _v8 _v0))))) (_B 32 (_B 31 (_L _cq34e_44) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_C 4 0 (_J 8 (_V 21 0x1cffc29e1ba60a7404681b1829906c60a601b182967d780a4df5e02921d7a0a42bc3d739028e1aa60a34c7f828b61130a247d7828841b50a1945782853a040a11ca4028108400a00706829f) (_C 12 (-1) (_V 3 0x10d01040220) (_C 16 0 (_V 20 0x5611439e031a14520a64514829814520a5906882940178680e4c170f80392586e0a40083428f0116ac0e3a57e828b0114590e26e1f02886abd0a1806a3783850153f80e04225bc03a19fe40a8257c029f) (_C 19 (-1) (_V 19 0x2460429e011a06c60a658c1029863040a5a43782947d780a4c75e8290af0f5ce40a38c7f828bd71b0a25844c28612a20a164048281faf00a84d5302a0acf80a7ee1f02a2) (_V 18 0x5bba439ef9410a76d3d429c041a1b180a6407d78039375e80a400af028f0173900e3b1fe028bcf570a192a2028501692d0e0752a028003ebc00e8754c02a070680a7cd8c02a2))))) (_J 8 (_V 21 0x1cffc29e1ba60a74706829b011a06c60a641b1829806c60a59f5e02937d780a4875e8290af0f5ce40a386a9828d31fe0a2d844c2891f5e0a2106d4286515e0a14e81028472900a042100280) (_C 2 (-1) (_V 4 0x11c011b01020220) (_C 12 (-1) (_V 3 0x10d01040221) (_C 16 0 (_V 20 0x5611439e544e0a6c0c68514829914520a60514829641a20a5405e1a039305c3e00e4961b8290020d0a3c045ab038e95fa0a2c0557ec389b87c0a21aaf428601a8de0e14054fe03819fe40a84225bc03a2) (_V 20 0x5611439e031a14520a64514829814520a5805e1a0393586e0a40083428f0116ac0e3a57e828b0114590e25aaf428637e60a16e1f02830153f80e05db682809fe40a8405c3e03a0642e0a7c0bc3403a2)))))) 31 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr10.1,rr10.2⟩⟩,⟨⟨rr11,rr20⟩,⟨rr24.1,rr24.2⟩⟩⟩,⟨⟨⟨rr27,rr3⟩,⟨rr30.1,rr30.2⟩⟩,⟨⟨rr31.1,rr31.2⟩,⟨rr32,⟨rr34,rr35⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr36.1,rr36.2.1⟩,⟨rr36.2.2,rr37⟩⟩,⟨⟨rr4,rr43⟩,⟨rr50.1,⟨rr50.2.1,rr50.2.2⟩⟩⟩⟩,⟨⟨⟨rr58,rr6⟩,⟨rr7,rr8⟩⟩,⟨⟨rr9,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:4*u ≤ z+k-r+w ∧ z+k-r+w ≤ 4*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - high;omega
  have rr25:w ≤ 2*r+i-4*v := by clear * - high;omega
  have rr26:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - high;omega
  have rr27:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - high ii iv;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1 := by clear * - an;omega
  have rr32:0 ≤ cr := by clear * - crn;omega
  have rr34:0 ≤ pure := by clear * - puren;omega
  have rr35:0 ≤ out := by clear * - outn;omega
  have rr36:i ≤ e := by clear * - ni gpos;omega
  have rr37:g ≤ 7 ∨ 9 ≤ g ∨ r ≤ 7 ∨ w ≤ r+4+i := by clear * - limit;omega
  have rr38:e ≤ 0 ∨ a ≤ 0 ∨ 1 ≤ i ∨ 1 ≤ v ∨ 1 ≤ cr := by clear * - cre gpos eu ii vn;omega
  have rr39:b ≤ 0 ∨ 2 ≤ b ∨ k ≤ 5 ∨ 7 ≤ k ∨ r ≤ 6 ∨ 8 ≤ r ∨ w ≤ 12 ∨ 14 ≤ w ∨ g ≤ 7 ∨ 9 ≤ g ∨ a ≤ 3 ∨ 5 ≤ a ∨ 1 ≤ mark := by clear * - ma1 bi ii iv vn rn an en eu ge;omega
  have rr41:k ≤ 6 ∨ 8 ≤ k ∨ r ≤ 5 ∨ 7 ≤ r ∨ e ≤ -1 ∨ 1 ≤ e ∨ g ≤ 7 ∨ 9 ≤ g ∨ a ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ out := by clear * - ou1 bi ii iv vn rn an en eu ge;omega
  have rr42:0 ≤ M+i := by clear * - mn;omega
  have rr43:0 ≤ fer+i := by clear * - ferLo;omega
  have rr45:fer+2*((r-fer)/2) ≤ r ∧ r ≤ fer+2*((r-fer)/2) := by clear * - ferPar er;omega
  have rr46:0 ≤ sy := by clear * - syLo;omega
  have rr47:sy ≤ 1 := by clear * - syHi;omega
  have rr48:a+M ≤ 2*fer+sy ∧ 2*fer+sy ≤ a+M := by clear * - fct;omega
  have rr49:2*((M-w)/2) ≤ M-w ∧ M-w ≤ 2*((M-w)/2)+1 ∧ w+2*((M-w)/2) ≤ ch := by clear * - contact2;omega
  have rr50:2*(((r-fer)/2)/2) ≤ ((r-fer)/2) ∧ ((r-fer)/2) ≤ 2*(((r-fer)/2)/2)+1 := by clear * - contact1;omega
  have rr51:M+w+fer-a-g+2*(((r-fer)/2)/2) ≤ ch ∨ 2*r-e-a ≤ ch := by clear * - contact1;omega
  have rr52:1 ≤ e ∨ 1 ≤ i ∨ a ≤ 1 ∨ 3 ≤ a ∨ 2 ≤ M := by clear * - mev en ii;omega
  have rr53:r ≤ 2 ∨ e ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ i ∧ a ≤ 0 ∨ 2 ≤ M := by clear * - mo gpos eu en ii an;omega
  have rr54:r ≤ 2 ∨ e ≤ 0 ∨ 1 ≤ a ∨ 1 ≤ i ∨ 3 ≤ M := by clear * - mt3 gpos eu en ii an;omega
  have rr55:r ≤ fer ∨ 1 ≤ e ∨ 2*g ≤ r ∨ sy ≤ 0 := by clear * - sy0 gpos en;omega
  have rr56:r ≤ fer ∨ e ≤ 0 ∨ 2*g+i-1 ≤ r ∨ 1 ≤ sy := by clear * - sy1 gpos eu;omega
  have rr57:1+(100009)*i+(-367)*b+(-93929)*v+(49647)*k+(24851)*r+(-7194)*e+(-38486)*w+(-8028)*g+(6822)*(2*(a/2))+(8030)*(4*D)+(12798)*(16*(g/16))+(23780)*cr+(175)*pure+(7546)*out+(1734)*ch ≤ 0 := by clear * - bad gpos;omega
  exact _go 28 (_B 13 (_B 6 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L ((r-e)/2)))) (_B 4 (_L r) (_B 5 (_L e) (_L a)))) (_B 9 (_B 7 (_L z) (_B 8 (_L k) (_L w))) (_B 11 (_B 10 (_L u) (_L D)) (_B 12 (_L (u/2)) (_L g))))) (_B 20 (_B 16 (_B 14 (_L (g/8)) (_B 15 (_L v) (_L (g/16)))) (_B 18 (_B 17 (_L (a/2)) (_L cr)) (_B 19 (_L pure) (_L out)))) (_B 23 (_B 21 (_L M) (_B 22 (_L fer) (_L ((r-fer)/2)))) (_B 25 (_B 24 (_L sy) (_L ((M-w)/2))) (_B 26 (_L ch) (_L (((r-fer)/2)/2))))))) (_B 35 (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p _v1))) (_B 3 (_L _cq34e_0) (_L _cq34e_1))) (_B 6 (_B 5 (_L (_p _v5)) (_L (_p _v6))) (_B 7 (_L _cq34e_3) (_L _cq34e_4)))) (_B 12 (_B 10 (_B 9 (_L _cq34e_5) (_L _cq34e_6)) (_B 11 (_L _cq34e_7) (_L _cq34e_8))) (_B 14 (_B 13 (_L (_le _v1 _v0)) (_L _cq34e_9)) (_B 15 (_L _cq34e_10) (_B 16 (_L _cq34e_11) (_L (_p _v6))))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_le _v6 (_n 0))) (_L (_le _v14 _v4))) (_B 20 (_L _cq34e_20) (_L _cq34e_21))) (_B 23 (_B 22 (_L _cq34e_22) (_L _cq34e_23)) (_B 24 (_L _cq34e_27) (_B 25 (_L (_p _v14)) (_L (_le (_m 16 _v15) _v12)))))) (_B 30 (_B 28 (_B 27 (_L _cq34e_24) (_L (_le (_m 2 _v16) _v5))) (_B 29 (_L _cq34e_25) (_L (_p _v17)))) (_B 32 (_B 31 (_L (_p _v18)) (_L (_p _v19))) (_B 33 (_L (_le _v0 _v4)) (_B 34 (_L _cq34e_12) (_L _cq34e_28))))))) (_B 53 (_B 44 (_B 39 (_B 37 (_B 36 (_L _cq34e_13) (_L _cq34e_29)) (_B 38 (_L (_p (_a _v20 _v0))) (_L (_p (_a _v21 _v0))))) (_B 41 (_B 40 (_L _cq34e_15) (_L _cq34e_16)) (_B 42 (_L (_p _v23)) (_B 43 (_L (_le _v23 (_n 1))) (_L (_le (_a _v5 _v20) (_a (_m 2 _v21) _v23))))))) (_B 48 (_B 46 (_B 45 (_L (_le (_a (_m 2 _v21) _v23) (_a _v5 _v20))) (_L (_le (_m 2 _v24) (_s _v20 _v8)))) (_B 47 (_L (_le (_s _v20 _v8) (_a (_m 2 _v24) (_n 1)))) (_L _cq34e_17))) (_B 50 (_B 49 (_L (_p _v4)) (_L (_le (_m 2 _v26) _v22))) (_B 51 (_L _cq34e_18) (_B 52 (_L _cq34e_39) (_L _cq34e_40)))))) (_B 62 (_B 57 (_B 55 (_B 54 (_L _cq34e_41) (_L _cq34e_42)) (_B 56 (_L _cq34e_19) (_L _cq34e_26))) (_B 59 (_B 58 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 100009 _v0)) (_m (-367) _v1)) (_m (-93929) _v14)) (_m 49647 _v7)) (_m 24851 _v3)) (_m (-7194) _v4)) (_m (-38486) _v8)) (_m (-8028) _v12)) (_m 6822 (_m 2 _v16))) (_m 8030 (_m 4 _v10))) (_m 12798 (_m 16 _v15))) (_m 23780 _v17)) (_m 175 _v18)) (_m 7546 _v19)) (_m 1734 _v25)) (_n 0))) (_L _cq34e_2)) (_B 60 (_L _cq34e_14) (_B 61 (_L _0) (_L _0))))) (_B 66 (_B 64 (_B 63 (_L _0) (_L _0)) (_B 65 (_L _0) (_L _0))) (_B 68 (_B 67 (_L _0) (_L _0)) (_B 69 (_L _0) (_B 70 (_L _0) (_L _0)))))))) (_C 13 1 (_C 2 3 (_C 4 0 (_C 9 2 (_V 13 0x13b032004180314060d02070205030405020101083f083e0a3d) (_J 51 (_C 2 2 (_V 9 0x120041801150114020d010403020640043e) (_J 55 (_J 36 (_V 11 0x524052001160511040f050601030240143f023e203c) (_J 36 (_V 23 0x639659a0adca2902b328a40ac8a2902ac28a40aa451482a8048b9a0e92c37029f041a0a7808b56039d9fe40a7004afd039a826d0a5a0a8c2954e9c0a4c1a3ba8392025fc40e3c226828c02f0d00e201842603800632ac0ef84bf8803bc) (_J 36 (_V 4 0x130012401030240) (_J 36 (_V 4 0x1240102013e023d) (_J 36 (_Z 36 48) (_J 36 (_Z 62 36) (_J 36 (_Z 13 36) (_J 36 (_V 3 0x124010f083c) (_J 36 (_V 26 0x13910ef0adc1b182b306c60acbf7402b006c60ab01b182a903630aa00511943a41d7a0a7ebc79739029d1aa60a70c7f829a01517f0e4c05bba4392c1ef0a440a5c8838f016f0a31f5e0288c1ef0a180a234c38301853a0e001446983c00307bc0efc52e4403bc) (_J 36 (_V 8 0x524052001160514060d09020c3e123d) (_C 16 0 (_V 26 0x13910ef0adc1b182b306c60acbf7402b006c60ab01b182a903630aa075e82a4af1e5ce40a74057c2c39c31fe0a680545fc393016ee90e4b07bc2910297220e3c05bc28c7d780a2307bc2860288d30e0c0614e83800511a60f000c1ef03bf14b9100ef00a23283c1) (_V 9 0x520051b01160514060d09020c3e123d0a41)))))))))))) (_J 55 (_Z 62 55) (_J 55 (_V 5 0x137020d0102013e023d) (_J 36 (_V 11 0x524052001160511040f050601030240143f023e203c) (_J 36 (_V 24 0x28e443bc2b743bc0acd0ef02b210ef0aac87782a854ab0a941e4d583a40126c40e7c1b5829e03a0e80e740429f039c01f3ec0e6bcff4296d7af0a4c3954683920508ba0e3c395828c04e6b00e23d15c2830a1ba80e0007a2b83c00c91cd0ef8a117403bc) (_J 36 (_V 4 0x130012401030240) (_J 36 (_V 4 0x1240102013e023d) (_J 36 (_Z 36 48) (_J 36 (_Z 62 36) (_J 36 (_Z 13 36) (_J 36 (_V 3 0x124010f083c) (_J 36 (_V 25 0x4e41b182b306c60acbb3842b003630aa00d8c2a606c60a9404f67c3a41d7a0a7ebc79739029d1aa60a70c7f829a01517f0e4c05bba4392c1ef0a440a5c8838f016f0a31f5e0288c1ef0a1809df90383017b110e0013bf203c00307bc0efc52e4403bc) (_J 36 (_V 8 0x524052001160514060d09020c3e123d) (_C 16 (-1) (_V 3 0x11c01040241) (_C 22 2 (_C 16 0 (_C 24 (-5) (_V 14 0x330012e012c01290228021c0113020f03030640103c024404430442) (_C 26 0 (_V 26 0x13906c60acca2902b2fdd00ac01b182ac06c60aa451482a81d7a0a92bc79739029d015f0b0e70c7f829a01517f0e4c05bba4392c1ef0a440a5c8838f016f0a31f5e0288c1ef0a180a234c38301853a0e001446983c00307bc0efc52e4403bc43bc0b140a23283c3) (_V 27 0x23901517f0edc36302b3052ae40ec4057c2c3ad01517f0eac0a55c83a73af40a90057829eb9c80a758ff029a0143f30e4c0b77483920183de0e4409c0b838f02de0a33ebc02880183de0e1bd214283030a740e0007a4283c0060f780efc0886043be1381700ef029c3803c502be160f11aa602c1))) (_V 9 0x520051b01160514060d09020c3e123d0a43)) (_V 26 0x1390158450edc1b182b306c60ac80561143ab02a9c40e9c057c2c3a51d7a0a92bc79739029d31fe0a680545fc393016ee90e4b07bc2910297220e3c05bc28c7d780a2307bc28635430a0898bc2800307bc0efc0701183be6a860af452e4403bc055a4e0f08d5302c1))))))))))))))))) (_C 2 2 (_V 9 0x120041801150114020d010403020640043e) (_J 36 (_V 11 0x524052001160511040f050601030240143f023e203c) (_J 36 (_V 19 0x53921de0acc0f26ac3a493620a7c0dac29e01d0740e7614f829cf9f60a6a09d829663600a4c1caa3439202736e0e3c1cac28c0273580e220a8c283050dd40e000415183c006515e0ef84e6dc03bc) (_J 36 (_V 4 0x130012401030240) (_J 36 (_V 4 0x1240102013e023d) (_J 36 (_Z 36 48) (_J 36 (_Z 62 36) (_J 36 (_Z 13 36) (_J 36 (_V 3 0x124010f083c) (_J 36 (_V 21 0x4e41b182b3f70a0ac00511943a41d7a0a7ebc79739029d1aa60a70c7f829a0158450e4c05bba4392c1ef0a440a77a038f016f0a31f5e0288c1ef0a180a234c38301853a0e001446983c00307bc0efc53bd003bc) (_J 36 (_V 8 0x524052001160514060d09020c3e123d) (_C 16 0 (_V 21 0x4e41b182b3f70a0ac075e82a4af1e5ce40a74057c2c39c31fe0a68056114393016ee90e4b07bc291029de80e3c05bc28c7d780a2307bc2860288d30e0c0614e83800511a60f000c1ef03bf14ef400ef00a23283c1) (_V 9 0x520051b01160514060d09020c3e123d0a41))))))))))))))) (_C 9 2 (_J 51 (_C 2 2 (_V 13 0x13b053a032307180314060d020702050304050201010a40083f) (_C 16 (-1) (_V 3 0x11c01040241) (_C 9 1 (_V 13 0x13b053a032307180314060d0207020503040502010108420a3d) (_J 53 (_V 4 0x13501030240013e) (_J 53 (_Z 62 53) (_J 53 (_C 16 0 (_V 3 0x135011c0243) (_C 22 3 (_J 56 (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x61aa43bb5b220ae80ce4cb342b876da0ad451482b314520ac851482ac14520aa428a42a8586e0a7c083429e0116ac0e7657e829a01cde90e627df82940162900e3405e1a0389c7850a1f1e1428506d40a0806097038104967c0efc36a02bd02f0d00f167f902c3)) (_J 56 (_Z 62 56) (_J 56 (_V 6 0x13a0138020d01020100023d) (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x61aa43bb5b220ae80ce451482b876da0ad451482b314520ac851482ac3cf60aa161b829f020d0a78045ab039d95fa0a680737a43989f7e0a50058a4038d0178680e271e14287c7850a141b5028201825c0e041259f03bf0da80af40bc3403c5659a0b127f902c3))))) (_V 11 0x23a0135012b012a02270125012301180202043d0444))) (_J 53 (_V 25 0x4e40561143c302e9fa0ed41b182b306c60ac80d8c2a803630a981b182a5016ee90e8c75e829faf1e5ce40a74c7f829a01517f0e4f07bc2910297220e3c05bc28c7d780a2307bc2860277e40e0c0c1ef03c2354c0b0413bf203c0025bca0ef852e4403bc) (_J 54 (_V 4 0x13601030240013e) (_J 54 (_Z 62 54) (_J 54 (_J 34 (_Z 62 34) (_J 34 (_Z 34 54) (_J 34 (_C 16 0 (_V 26 0x8e443bc2b50d8c0acc36302b203630aac0d8c2aa06c60aa00b77483a305e8460e88ebd029f015e0a7ae72029d02ad270e718ff029a02a2fe0e4c060f78391052e440e3c0b7828cfaf00a20060f7838604efc80e0c183de03c209df900f0012de503be2972200ef013bed83c3) (_C 22 2 (_J 56 (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x57c2c3bb033932cd0ae051482b314520ac851482ac14520aa428a42a876da0a8961b829f020d0a78045ab039d95fa0a6804bdc439828a40a51d37028d0178680e25e12428778490a16fd08283015abe0e0405fa103c003598c0efdabd02be02f0d00f167f902c3)) (_J 56 (_Z 62 56) (_J 56 (_V 6 0x13a01380122020d0102023d) (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x57c2c3bb033914520ae051482b314520ac851482ac3cf60aa1db682a2586e0a7c083429e0116ac0e7657e829a012f710e60a29029474dc0a3405e1a038978490a1de124285bf420a0c056af8381017e840f000d66303bf6af40af80bc3403c5659a0b127f902c3))))) (_V 10 0x23a0135012b012a0227011b0202043d04440243))) (_J 34 (_V 13 0x13b053a0336032307220314060d0207020505020101083f0a3d) (_C 11 0 (_V 3 0x10b01420243) (_V 26 0xa8bf83bb063932cd0ad4a2902b328a40ac828a42ab0a290aa851482a8022d580e8ac37029f041a0a7879ec29c012bf40e6807ca0839847280a340bc340389ba620a1ee98828501a0620e0c0a6990381013efc0e00040b483c10340c40f001769603bff7c60af81786803c3)))))) (_J 54 (_C 16 0 (_V 26 0x8e417a1183b610ef0ad436302b30d8c0ac80d8c2ab03630aa81b182a802ddd20e8cebd029f015e0a7ae72029d02ad270e718ff029a02a2fe0e4c060f78391052e440e3c0b7828cfaf00a20060f7838604efc80e0c183de03c209df900f0012de503be2972200ef013bed83c3) (_C 22 2 (_J 56 (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x57c2c3bb033932cd0ae1db682b614520acc51482b214520ab051482a90a290aa161b829f020d0a78045ab039d95fa0a6804bdc439828a40a51d37028d0178680e25e12428778490a16fd08283015abe0e0405fa103c003598c0efdabd02be02f0d00f167f902c3)) (_J 56 (_Z 62 56) (_J 56 (_V 6 0x13a01380136020d0102023d) (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x57c2c3bb033914520ae1db682b614520acc51482b214520ab0f3d82a8586e0a7c083429e0116ac0e7657e829a012f710e60a29029474dc0a3405e1a038978490a1de124285bf420a0c056af8381017e840f000d66303bf6af40af80bc3403c5659a0b127f902c3))))) (_V 10 0x23a0135012b012a0227011b0202043d04440243))) (_J 23 (_J 34 (_Z 62 34) (_J 34 (_V 26 0x8e443bc2b60d8c0acc36302b203630aac0d8c2aa06c60aa00ab49c3a23af40a7c057829eb9c80a758ff029a02ddd20e5c0a8bf83930183de0e4414b91038f02de0a33ebc02880183de0e1813bf20383030a740e00183de03c26a980b04277e403c004b7940ef8a5c8803bc) (_J 34 (_C 16 0 (_V 26 0x8e443bc2b60d8c0acc36302b203630aac0d8c2aa06c60aa00c29d03a23af40a7c057829eb9c80a740ab49c39c63fc0a680b774839702a2fe0e4c060f78391052e440e3c0b7828cfaf00a20060f7838604efc80e0c183de03c209df900f0012de503be2972200ef013bed83c3) (_C 22 2 (_J 56 (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x57c2c3bb033932cd0ae051482b314520ac851482ac14520aa428a42a876da0a8961b829f020d0a78045ab039d95fa0a6804bdc439828a40a51d37028d0178680e25e12428778490a16fd08283015abe0e0405fa103c003598c0efdabd02be02f0d00f167f902c3)) (_J 56 (_Z 62 56) (_J 56 (_V 6 0x13a01380122020d0102023d) (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x57c2c3bb033914520ae051482b314520ac851482ac3cf60aa1db682a2586e0a7c083429e0116ac0e7657e829a012f710e60a29029474dc0a3405e1a038978490a1de124285bf420a0c056af8381017e840f000d66303bf6af40af80bc3403c5659a0b127f902c3))))) (_V 10 0x23a0136012b012a0227011b0202043d04440243))) (_J 34 (_Z 23 34) (_C 22 2 (_J 56 (_C 11 0 (_V 3 0x10b01420244) (_V 26 0x545fc3bb033932cd0ae051482b314520ac851482ac14520aa428a42a80116ac0e8961b829f020d0a78a29029c95fa0a6be50429823940a3405e1a03895d310a1d74c42850102fe0e0c0534c83819f7e0a013a702c10205fc0f000bb4b03bfaeb00af80bc3403c4)) (_J 56 (_Z 62 56) (_J 56 (_V 6 0x13a0138020d01020100023d) (_C 11 0 (_V 3 0x10b01420244) (_V 26 0x545fc3bb033914520ae051482b314520ac851482ac3cf60aa0045ab03a2586e0a7c083429e28a40a7257e829af9410a608e5028d0178680e2574c42875d310a14040bf8383014d320e067df82804e9c0b040817f03c002ed2c0efebac02be02f0d00f1196682c3))))) (_V 26 0x515d0ae804e4057c2c3b606c60acc1b182b20158450eac0561143aa02a9c40e9d73902a21d7a0a7ebc78c7f829a016ee90e5c0545fc393c1ef0a440a5c8838f016f0a31f5e0288c1ef0a18d50c28201853a0e000c1ef03c2354c0b05aa182bd14b9100ef01569383c3)))))) (_J 34 (_Z 62 34) (_J 34 (_Z 67 34) (_J 34 (_V 26 0x8e443bc2b60d8c0acc36302b203630aac0d8c2aa06c60aa00b77483a305e8460e88ebd029f015e0a7ae72029d354c0a718ff029a0277db0e5c0a8bf83930183de0e4414b91038f02de0a33ebc02880183de0e1813bf20383060f780f08277e403c004b7940ef8a5c8803bc) (_J 34 (_V 13 0x13b053a0323072203430314060d0207020505020101083f0a3d) (_C 22 2 (_J 56 (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x545fc3bb033932cd0ae051482b314520ac851482ac14520aa428a42a80116ac0e8961b829f020d0a78a29029c95fa0a6be50429823940a3405e1a03895d310a1d74c42850102fe0e0c0534c83819f7e0a013a702c10205fc0f000bb4b03bfaeb00af80bc3403c5)) (_J 56 (_Z 62 56) (_J 56 (_V 6 0x13a0138020d01020100023d) (_C 11 0 (_V 3 0x10b01420245) (_V 26 0x545fc3bb033914520ae051482b314520ac851482ac3cf60aa0045ab03a2586e0a7c083429e28a40a7257e829af9410a608e5028d0178680e2574c42875d310a14040bf8383014d320e067df82804e9c0b040817f03c002ed2c0efebac02be02f0d00f1596682c4))))) (_V 9 0x23a0136012b012a022701430202043d0444)))))))))))))))))) (_C 2 2 (_V 13 0x13b053a032307180314060d020702050304050201010a40083f) (_C 16 (-1) (_V 3 0x11c01040241) (_C 9 1 (_V 13 0x13b083a032004180314060d020702050304050201010a3d0842) (_C 16 0 (_J 34 (_Z 62 34) (_J 34 (_J 23 (_V 21 0x4e41b182b3015f0b0e8875e829faf1e5ce40a74c7f829a016ee90e5c056114393c1ef0a440a77a038f016f0a31f5e0288c1ef0a180a234c38301853a0e00d5302c10511a60f000997cc3be14ef400ef00c1ef03c2) (_Z 68 34)) (_J 34 (_V 21 0x4e41b182b3016ee90e8c0bd08c3a21d7a0a7ebc79739029d015f0b0e70c7f829a0158450e4f07bc291029de80e3c05bc28c7d780a2307bc2860288d30e0c1446983c00265f30ef853bd003bc0288ca0f0c0c1ef03c2) (_J 34 (_V 13 0x13b053a032307220314060d02070205030405020101083f0a3d) (_C 11 0 (_V 3 0x10b02440142) (_V 21 0x158450eec0ce451482b30116ac0e8961b829f020d0a78514829c95fa0a6804516439837e60a3405e1a03896abd0a1daaf4285e1200a0c054fe03818b2c0a01dd002c101c2400f000c8d703bf78800af80bc3403c4)))))) (_C 11 0 (_V 3 0x10b02440142) (_V 21 0x186a90eedbdd02ba033914520acd61b829f020d0a78045ab039d76da0a6e57e829a01cde90e622cb0294014e3e0e3405e1a0389c7850a1f1e1428506d40a0806097038104967c0efc36a02bd02f0d00f100636603c3))))))) (_J 51 (_C 16 (-1) (_V 3 0x11c01040240) (_J 53 (_V 8 0x93503230220031801160514060d0504) (_J 53 (_Z 62 53) (_J 53 (_C 2 2 (_V 8 0xc3a0535052001160514060d09021241) (_C 16 1 (_J 23 (_J 34 (_Z 62 34) (_J 34 (_Z 34 53) (_J 34 (_V 26 0x8e436302b30d8c0ac80d8c2ab03630aa81b182a810ef0a940be6143a23af40a7c057829eb9c80a740ab49c39c63fc0a680b774839702a2fe0e4c060f78391052e440e3c0b7828cfaf00a20060f7838604efc80e0c277e403c1060f780efc12de503be2972200ef013bed83c2) (_J 34 (_Z 23 34) (_V 26 0x8e436302b30d8c0ac80d8c2ab03630aa81b182a810ef0a96e7202a23af40a7c057829e354c0a718ff029a02ddd20e5df97c2962b230a4c060f7839102380a0e3c0b7828cfaf00a20060f783867e710a0e06a8280fce20b04183de03bf0142fb0ef84701403bc))))) (_Z 23 53)) (_V 25 0x114d7d0ee828e50ef02b343bc0ac843bc2ab10ef0aa887782a854ab0a943954683a30126c40e7c1b5829e03a0e80e743f4bc039b01f3ec0e68175d5c3961005bd0e501e4d583910924b60e34395828c04e6b00e201e4d583861be3270e087935603bf37c64e0ef486eb603c2))) (_J 53 (_V 24 0x151382ba03390190eb0f0407e53c3b514520acc51482b20a290aa028a42a614520a9561b829f020d0a78045ab039d95fa0a68164b543980277e40e5405f2643930245cd0e440b567838f044d0a3005e1a03880245cd0e1a7f902c00917340efc5ab3c03bc) (_J 54 (_V 7 0x33a0936052001160514060d0504) (_J 54 (_Z 62 54) (_J 54 (_C 2 2 (_V 9 0x73a05360523051801160514060d09021241) (_J 23 (_J 34 (_Z 62 34) (_J 34 (_Z 34 54) (_J 34 (_C 16 1 (_V 26 0x8e443bc2b50d8c0acc36302b203630aac0d8c2aa06c60aa00c29d03a23af40a7c057829eb9c80a740ab49c39c63fc0a680b774839702a2fe0e4c060f78391052e440e3c0b7828cfaf00a20060f7838604efc80e0c183de03bf04b7940ef8a5c8803bc04efb60f08277e403c1) (_V 25 0x3fb320ee818e4cb342b528a40acca2902b20a290aac28a42aa14520aa00f51383a3b0dc0a7c106829e022d580e7413b0d439b012bf40e681314a03970297220e58142ac0394048b9a0e44226828c02f0d00e20122e683860880da0e0848b9a03bf1101b40ef42c60c83c2)) (_J 34 (_Z 23 34) (_V 26 0x8e443bc2b50d8c0acc36302b203630aac0d8c2aa06c60aa2e7202a23af40a7c057829e354c0a718ff029a02ddd20e5df97c2962b230a4c060f7839102380a0e3c0b7828cfaf00a20060f783867e710a0e4a64280060f780efc050bec3be11c0500ef3f3882c1))))) (_V 26 0x10e487782b51b180acc6c602b206c60aac1b182aa0d8c0aa1d7a029f02bc0a7805ce4039d6a980a731fe029a0380cd0e5c05bba439503d7130e4c0c1ef0391077eb60e3c16f028c01f5e00e200c1ef03860592d50e0c1297fc3800c1ef00efc1489b43be3bf5b00ef02c96a83c1))) (_J 54 (_C 2 2 (_V 25 0x34fe10ee808e575342b610ef0ad436302b30d8c0ac80d8c2ab03630aa81b182a83af40a7c057829eb9c80a758ff029a07d6ca0e600ab49c3950a290a50060f783912c0a0a340b7828cfaf00a20060f783860317ad0e09aa602c0060f780efc18bd683c1) (_C 16 1 (_V 26 0x8e417a1183b610ef0ad436302b30d8c0ac80d8c2ab03630aa81b182a802ddd20e8cebd029f015e0a7ae72029d02ad270e718ff029a02a2fe0e4c060f78391052e440e3c0b7828cfaf00a20060f7838604efc80e0c183de03bf04b7940ef8a5c8803bc04efb60f08277e403c1) (_V 25 0x3fb320ee818e41314a03b632cd0ad4a2902b328a40ac828a42ab0a290aa851482a80899760e8ec37029f041a0a7808b56039d04ec350e6c04afd039a0297220e58142ac0394048b9a0e44226828c02f0d00e20122e683860880da0e0848b9a03bf1101b40ef42c60c83c2))) (_C 0 0 (_C 2 2 (_V 8 0x73a01160514060d0504090212420541) (_J 23 (_J 34 (_Z 62 34) (_J 34 (_V 26 0x8e443bc2b60d8c0acc36302b203630aac0d8c2aa06c60aa00ab49c3a23af40a7c057829eb9c80a758ff029a02ddd20e5c0a8bf83930183de0e4414b91038f02de0a33ebc02880183de0e1813bf20383030a740e01aa602c0060f780efc12de503be2972200ef0277e403c2) (_J 34 (_Z 65 34) (_J 34 (_Z 23 34) (_V 26 0x8e443bc2b60d8c0acc36302b203630aac0d8c2aa06c60aa2e7202a23af40a7c057829e354c0a718ff029a02ddd20e5df97c2962b230a4c060f7839102380a0e3c0b7828cfaf00a20060f783867e710a0e4a64280060f780efc050bec3be11c0500ef3f3882c2))))) (_V 26 0x10e487782b61b180acc6c602b206c60aac1b182aa0d8c0aa1d7a029f02bc0a7805ce4039d6a980a731fe029a0380cd0e5c05bba439503d7130e4c0c1ef0391077eb60e3c16f028c01f5e00e200c1ef03860592d50e0c1297fc3800c1ef00efc1489b43be3bf5b00ef02c96a83c2))) (_C 2 2 (_V 25 0x34fe10ee808e443bc2b60d8c0acc36302b203630aac0d8c2aa06c60aa0ebd029f015e0a7ae72029d63fc0a681f5b2839802ad270e5428a42940183de0e44b02828d02de0a33ebc02880183de0e180c5eb43826a980b00183de03bf062f5a0f0975342c1) (_V 26 0x8e443bc2b60d8c0acc36302b203630aac0d8c2aa06c60aa00b77483a33af40a7c057829eb9c80a74d53029c63fc0a69f97c2962b230a4c060f7839102380a0e3c0b7828cfaf00a20060f783867e710a0c183de03bf0142fb0ef84701403bcfce20b080dc1ac3c1)))))))))))) (_C 2 2 (_V 20 0x229bb0ee804e41b182b31d7a0a7ebc79739029d1aa60a70c7f829a04a5ff0e600614e83952cf50a5307bc2916c8c0a3405bc28c7d780a2307bc28640d50a10081b6c382040db60f000c1ef03bf) (_J 23 (_J 34 (_Z 62 34) (_J 34 (_V 21 0x4e41b182b30144650e8875e829faf1e5ce40a746a9829c31fe0a6805bba43970158450e4f07bc291029de80e3c05bc28c7d780a2307bc2860288d30e0c0614e83800511a60f000c1ef03bf0265f30ef853bd003bc) (_J 34 (_V 21 0x4e41b182b340d50a8875e829faf1e5ce40a746a9829c31fe0a6805bba439740e10a584f80293c1ef0a4404628838f016f0a31f5e0288c1ef0a1903a828381d40b000c1ef03bf9fcc0af82314403bc) (_J 34 (_Z 23 34) (_V 21 0x4e41b182b35ce40a8875e829faf1e1aa60a70c7f829a016ee90e5d038429613e00a4f07bc2910118a20e3c05bc28c7d780a2307bc28640ea0a0d035428081d40b000c1ef03bf9fcc0af82314403bc))))) (_V 21 0x4391b180acdd7a029f02bc0a7805ce4039d6a980a731fe029a03a2ab0e5c05bba439503f22b0e4c0c1ef03910799ce0e3c16f028c01f5e00e200c1ef038605d6910e0c1297fc3800bad220f00307bc03bf054b110ef8f339c03bc)))))) (_C 4 0 (_C 9 2 (_J 51 (_C 16 (-1) (_V 3 0x11c01040240) (_C 24 (-5) (_J 55 (_V 25 0x511dc3bb01390299ef0edc1b182b306c60ac80512003ae014b460eb0052d183a903630aa0091af03a01d7a0a7ebc79739029d1aa60a70c7f829a03a2f30e6004dd98394027aa80e35f5e028801c6ff0e1c071bfc3850143080e040a24003c1071bfc0efc098b583be) (_J 55 (_Z 62 55) (_J 55 (_V 24 0x9df6c3bb06390278110edca2902b328a40ac828a42ab0a290aa851482a832cd0a96c37029f041a0a7808b56039d9fe40a7004afd039a0145f60e6205a42930434780e340bc340388641c0a1d9070285026f410e040636603800190700efea2702be) (_C 22 3 (_J 52 (_Z 62 52) (_J 52 (_V 3 0x1340120013e) (_J 52 (_V 13 0x2340330012e012c012902280113020f03030241063d103c0442) (_J 52 (_C 2 4 (_V 13 0x13b0334032004180314060d0207020505020101083f083e0a43) (_V 26 0x511943bb033914520acc51482b2f0320ac051482ac14520aa4f3d82a8586e0a7c083429e0116ac0e753fc829c95fa0a6b1364298274e0a4cac2028f0178680e210bf428742fd0a140512003830140180e071b30280010bf40efc0561003bc0289000f0d96682c2)) (_C 2 4 (_V 13 0x13b0334032e0320041802070205020201010641083f053e0443) (_V 26 0x511943bb033914520acc51482b2f0320ac051482ac14520aa4f3d82a8586e0a7c083429e0116ac0e753fc829c95fa0a6b1364298274e0a4cac2028f0178680e210bf428742fd0a140512003830140180e071b30280010bf40efc0561003bc0289000f0d96682c2)))))) (_V 24 0x307bc2bb0239f7720adc36302b30d8c0acb08042aef7720aac0785603a701c6ff0e97fde82a03af40a7c057829eb9c80a74d53029c63fc0a68a7a8298011f320e4c089ab038ffaf00a22fc442810184020f0404deb83be1135600ef00f40f03c2))))) (_C 26 1 (_C 9 1 (_V 25 0x15f0b0eec0ce451482b379ec0ac9abd02b014520ab051482a93cf60aa161b829f020d0a78045ab039d95fa0a6804bdc439828a40a51d37028d0178680e21e12428778490a16fd08283015abe0e05db68280cb340b0a7f902c0017e840ef40784903c3) (_J 55 (_V 26 0x511943bb033932cd0adc51482b314520acbc0c82b014520ab051482a90a290aa161b829f020d0a78045ab039d4ff20a7257e829ac4d90a609d382932b080a3c05e1a038842fd0a1d0bf42850144800e0c050060381c6cc0a00042fd03bf0289000ef40561003bc) (_J 55 (_Z 62 55) (_J 55 (_V 25 0x266ec0eec18e40a67bc3b728a40acca2902b232cd0ab428a42ab0a290aa851482a8b0dc0a7c106829e022d580e767f9029c012bf40e680408e839881690a4c11e0d038d02f0d00e2108f8287423e0a1409794838101f3320e0196682c10108f80efea2702be) (_C 16 0 (_V 26 0x13906c60acca2902b2fdd00ac01b182ac06c60aa451482a81d7a0a7ebc79739029d015f0b0e70c7f829a01517f0e4c05bba4392c1ef0a440a5c8838f016f0a31f5e0288c1ef0a180a234c38301853a0e010ef02c20511a60ef452e4403bc0288ca0f100c1ef03c3) (_C 22 2 (_C 11 0 (_V 3 0x10b02460143) (_V 26 0x57c2c3bb033914520acc51482b26af40ac051482ac14520aa4f3d82a8586e0a7c083429e0116ac0e7657e829a012f710e60a29029474dc0a3405e1a038978490a1de124285bf420a0c056af838176da0a000d66303bf017e840ef40bc3403c6659a0b167f902c4)) (_V 26 0xce409d2043b714520acc51482b20288d30eb409d2043ab04d4b00e9d61b829f020d0a78045ab039df4850a6e57e829a016baa0e4c1132ec3920245cd0e440acf0038f044d0a3005e1a03880245cd0e18123eb83800511a60f041284243be159e000ef026f6c83c50288ee0f10245cd03c3))))))) (_J 55 (_V 4 0x137023101270442) (_J 55 (_Z 62 55) (_J 55 (_V 23 0x183de0eec10e4071bfc3b71b180acda5902b142fd0ab49f942ab27e50aa8d2c82a775e80a7c0af029e0173900e75aa6029cc7f80a694f5029877650a4c0b3a9038d01f5e00e2005f888381018f0a0e000423e03c285fa0b05c1a02be) (_V 24 0x307bc2bb023943c90adc36302b3f40c0ac46f202b051550ab50f242ab7a060a9cebd029f015e0a7ae72029d63fc0a68a7a82980bdc0a4febc02882a610a114ff0283bf110a071e142800203300f0a8aa82c16a980b029fe02bd))))))) (_C 16 0 (_V 19 0xc1ef0aec08e436302b301023b0ec0ebd029f015e0a7ae72029d78490a718ff029a29ea0a61aaf4293b0360a3febc02880147fb0e0efc44281c7850a0217e82c0028ff60ef41606c03bc) (_C 9 1 (_V 19 0x288d30eec14e487782b393620a7c0dac29e01d0740e76fd0829bf9f60a680be2fc398e1200a50087da838d0273580e20051fec3870147fb0e140a06a038106d40a00147fb03c10289000f02b9802be) (_C 11 0 (_V 3 0x10b01410242) (_V 21 0x15f0b0eec0ce451482b356a20ac161b829f020d0a78045ab039d95fa0a6804bdc439814520a51822828d0178680e25e12428778490a16fd08283015abe0e05db682809fe40b000d66303bf017e840ef40bc3403c2))))) (_J 51 (_J 55 (_J 33 (_Z 13 33) (_J 33 (_V 3 0x121010f083c) (_J 33 (_V 4 0x13001210103023d) (_V 26 0x13910ef0adc1b182b306c60ac81b182ac06c60aa40d8c2a80144650e8475e829faf1e5ce40a746a9829c31fe0a683468293016ee90e4b07bc2910e580a3c05bc28c7d780a2307bc286090340d50a000c1ef03bf018afa0ef848f5cb002bc)))) (_J 55 (_Z 62 55) (_J 55 (_V 22 0xf26ac3bb0a3903fc130edd0ef02b343bc0ac843bc2ab10ef0aa887782a854ab0a94049b1039f06d60a780e83a039d010a7c0e7007cfb039ad1920a60c838296d7af0a4c17dca038d04e6b00e200eed543810296a80e02d3a02be) (_J 33 (_Z 13 33) (_J 33 (_V 3 0x121010f083c) (_J 33 (_V 4 0x13001210103023d) (_V 26 0x8e40d8c2b70d8c0acc36302b203630aac1b182a810ef0a9409df6c3a13af40a7c057829eb9c80a74d53029c63fc0a68ac8c29302ddd20e48060f783913e8e0a3c0b7828cfaf00a20060f78386120381aa0a00183de03bf0315f40ef890f407d1c03bc))))))) (_J 33 (_Z 13 33) (_J 33 (_V 3 0x121010f083c) (_J 33 (_V 4 0x13001210103023d) (_V 21 0x4e41b182b30144650e8475e829faf1e5ce40a746a9829c31fe0a684f80293016ee90e4b07bc291151e0a3c05bc28c7d780a2307bc286090340d50a000c1ef03bf0191c00ef848f6a3c02bc)))))) (_C 9 2 (_J 51 (_J 34 (_Z 62 34) (_J 34 (_V 23 0xc1ef0aec08e436302b30d8c0ac81b182a806c60a9836302a535710a88ebd029f015e0a7ae72029d354c0a718ff029a29ea0a6174c4293a2aa0a3febc028801261d0e0efc44281b3330a03b7a42be024c3a0ef41455403bc) (_J 34 (_V 26 0x9df6c3bb063928a40acca2902b20a290aac28a42aa14520aa0cb342a5018d980e8ac37029f041a0a7808b56039d9fe40a7004afd039a0145f60e6205a4293bbaa0a3c0bc340388641c0a1d90702850278110e0c09bd043810190700efc073dd43be04f0220ef41775403bc) (_J 34 (_V 26 0x9df6c3bb063928a40acca2902b20a290aac28a42aa14520aa0cb342a50145f60e8ac37029f041a0a7808b56039d9fe40a7004afd039a81690a4eeea828f02f0d00e219070287641c0a1409e044383026f410e040636603800190700efc073dd43be04f0220ef41775403bc) (_V 26 0x9df6c3bb063928a40acca2902b20a290aac28a42aa14520aa0cb342a5022d580e8ac37029f041a0a7a7f9029c012bf40e680517d839881690a4eeea828f02f0d00e219070287641c0a1409e044383026f410e040636603800190700efc073dd43be04f0220ef41775403bc))))) (_V 21 0x144650eec0ce451482b3586e0a7c083429e0116ac0e753fc829c95fa0a6b13642983ba00a4cfd6828f0178680e210bf428742fd0a140512003830140180e071b30280010bf40eff6f802be0289000ef407eb403bc)) (_J 51 (_J 33 (_Z 13 33) (_J 33 (_V 3 0x121010f083c) (_J 33 (_V 4 0x1210103013e023d) (_J 23 (_V 26 0xe0882ba02390d8c0acc36302b203630aac0d8c2aa06c60aa043bc2a50277db0e84ebd029f015e0a7ae72029d354c0a718ff029a02ddd20e5cac8c2930183de0e44fa3828f02de0a33ebc02880183de0e18480e06a8280060f780efc90f407d1c03bc) (_V 25 0x4e41b182b306c60ac80d8c2a803630a981b182a51d7a0a7ebc79739029d1aa60a70c7f829a013d9f0e5c0545fc393016ee90e4b07bc2910297220e3c05bc28c7d780a2307bc2860277e40e0c05ec443800307bc0effb3842be04efc80ef452e4403bc))))) (_J 23 (_V 21 0x4e41b182b31d7a0a7ebc79739029d1aa60a70c7f829a016ee90e5d038429613e00a4f07bc2910118a20e3c05bc28c7d780a2307bc28640ea0a0d03542800307bc0efe7f302be81d40af42314403bc) (_V 21 0x4e41b182b31d7a0a7ebc79739029d1aa60a70c7f829a0144650e5c056114393016ee90e4b07bc291029de80e3c05bc28c7d780a2307bc2860288d30e0c0614e83800307bc0effdc282be0511a60ef453bd003bc)))))) (_C 4 0 (_J 51 (_C 15 0 (_V 4 0x11a010e103e083c) (_C 13 2 (_V 22 0x917343bb063928a40acca2902b214520aa051482a628a40a96c37029f041a0a7808b56039d9fe40a701458c839801261d0e543a28294c7b80a3c0bc34038885ca0a1008f4cc381f37c0a0018f7003bf12bf400efaa2702bd) (_C 2 8 (_C 16 (-1) (_V 3 0x11c01040241) (_C 11 3 (_V 15 0x13b032004180314060e080b020702050304050201010a40303f083d1042) (_C 24 (-17) (_V 9 0x12e012502200418011502020440043d0243) (_C 26 3 (_V 26 0x28a442bb02390d8c0acd45202b20d8c0ab036302a928a40aa0ebd029f015e0a7ae72029d16140a680c17f8398d6630a546c602943ebc0a47ebc02893ebc0a1a79602829fb30a053cf0280013cb00f00137a003bed68c0af61de02c401f5e00f09aa602c1) (_V 25 0xa2910aec08e436302b30d8c0ab436302a63af40a7c057829eb9c80a74c4b029a02999e0e62ed2c2950d8c0a50faf0291faf00a24faf028683400a0a7ecc2815cc80a00041a003c0032d000efaedd02bd1b180b106c602c301f5e00f09aa602c1))))) (_C 13 3 (_V 24 0xf26ac3bb0a3943bc0acd0ef02b203472b0ec043bc2ab10ef0aa887782a854ab0a94049b1039f06d60a780e83a039d010a7c0e7007cfb039ad1920a60c838296d7af0a4c0803f838f04e6b00e200ff04c38303bb550e040a5aa038007f8260f00401fc03c1) (_C 15 1 (_V 4 0x11a010e10420841) (_V 21 0x245cd0eec18e4a2902b328a40ac851482a814520a98a2902a5b0dc0a7c106829e022d580e767f9029cc7b80a681458c839801261d0e543a2829402f0d00e221728284023d330e07cdf0280a89c0af4190f003c2)))))) (_C 15 0 (_V 4 0x11a010e103e083c) (_C 13 2 (_V 18 0x917343bb063928a40acec37029f041a0a7808b56039d9fe40a701676a83980147fb0e541f10294aca00a3c0bc3403887f040a1008f4cc381010e940e001594003bf12bf400efb45002bd) (_C 16 (-1) (_V 3 0x11c01040240) (_C 11 3 (_V 21 0x288d30eec14e487782b393620a7c0dac29e01d0740e740be2fc398e1200a500495d038e051fec0e2c09cd603880147fb0e1c051fec385bf420a100a06a038106d40a000429f03c0092ba00efc3e7d803beae600af428ff603c1) (_V 20 0x590243bb04391b180acdd7a029f02bc0a7805ce4039dc7f80a680a44b0398202e0a5abcac2951b180a50fea8291fea80a27dce02883faa0a180579343819e780a0354c02c04b240af407f5403c1)))))) (_J 51 (_C 15 0 (_V 4 0x11a010e103e083c) (_J 56 (_V 22 0x1b459c3bb12390130ce0ee1e7b02b379ec0ac9e7b02ac79ec0aa4f3d82a80212940e7c313829e0688080e74077eb039c018bf40e6805e4e83980147fb0e580c84b839408d2700e2010340838406b7990e066f182801f7e800efa58882bd) (_J 56 (_Z 61 56) (_J 56 (_V 23 0x3c9ab0eeed3a02ba0a3903fc130ee10ef02b343bc0ac843bc2ab10ef0aa887782a854ab0a94049b1039f06d60a780e83a039d010a7c0e734648298320e0a5b5ebc29304033c0e38139ac038803bb550e041a4aec3801f3ec00ef88067803bc) (_C 13 2 (_V 23 0x6d1670eec48e5e7b02b879ec0acde7b02b279ec0ab0f3d82a80130ce0e98084a5039f0c4e0a781a202039d01dfac0e7005e4e839801261d0e5809df603940257280e3c2349c03880363ac0e101ade64381144e0a004ae5003bf383dc00ef949982bd) (_C 2 7 (_V 10 0x33a0123051801150114020e01040302103f0640) (_C 13 3 (_J 34 (_Z 61 34) (_J 34 (_J 53 (_V 4 0x1350103013d0240) (_J 53 (_Z 61 53) (_J 53 (_Z 34 53) (_J 53 (_V 23 0xc1ef0aec08e6cccc2b50d8c0acc36302b206c60aa01b182a60d8c0a94d5c42a23af40a7c057829eb9c80a74d53029c63fc0a68a7a82985d310a4e8aa828ffaf00a20049874383bf110a07b7a42bd0515500f040930e83c0) (_J 54 (_V 4 0x1360103013d0240) (_J 54 (_Z 61 54) (_J 54 (_Z 34 54) (_J 54 (_V 24 0x307bc2bb0239c7850ad843bc2b50d8c0acc36302b203630aac0d8c2aa06c60aa0c8382a23af40a7c057829eb9c80a74d53029c63fc0a68a7a82985d310a4e8aa828ffaf00a20049874383bf110a07b7a42bd0515500f040930e83c0) (_C 16 (-1) (_V 3 0x11c01040242) (_V 24 0x307bc2bb023910ef0ad836302b30d8c0ac80d8c2ab03630aa81b182a8675a0a88ebd029f015e0a7ae72029d63fc0a68a7a82985d310a4e8aa828ffaf00a20049874383bf110a071e14280ede90af5aa602c20515500f040930e83c0)))))))))) (_J 34 (_C 16 0 (_V 24 0x307bc2bb02390d8c0acc36302b203630aac0d8c2aa06c60aa043bc2a5b6960a88ebd029f015e0a7ae72029d675a0a718ff029a29ea0a6174c4293a2aa0a3febc028801261d0e0efc44281ede90af590702c20515500f040930e83c0) (_C 22 8 (_C 9 8 (_V 25 0x15f0b0eec0ce451482b814520acc51482b214520ab0f3d82a876da0a8961b829f020d0a78045ab039d211e0a6804bdc439828a40a5005e1a038878490a1de124285bf420a0c056af8381074dc00ef9abd02bd01e1240f1196682c39fe40b0805fa103c0) (_V 25 0x33914520ae051482b314520ac851482ac3cf60aa00e8d0c3a30415d00e8961b829f020d0a78045ab039d95fa0a6b289c2962a5e0a54a2902940245cd0e440acf0038f044d0a3005e1a03880245cd0e180500003bd0917340f1196682c39fe40b085678003c1)) (_V 23 0x183de0eedc1a02ba04391b180acc6c602b2012ce30eac04b38c3aa023eae0e9c051fec3a5470f0a89d7a029f02bc0a7805ce4039d57690a6f1fe029a53d40a62e9882930145540e3c07d780388017e220e041261d03c30184020f0828aa803c1))) (_J 34 (_V 22 0x917343bba89c0ae818e4a2902b828a40acca2902b228a40ab051482a8659a0a981458c83a2b0dc0a7c106829e022d580e767f9029cc7b80a680498743950e8a0a500bc3403885d260a1008f4cc381cad80a00190f003be) (_V 24 0xf26ac3bb0a3943bc0acd0ef02b210ef0aac43bc2aa21de0aa152ac2a503a0e80e88049b1039f06d60a780429f039c01f3ec0e6b4648298320e0a5b5ebc2930200fe0e3c139ac038803fc130e0c0eed543810296a80e000d1cac3bd1007f00f041fe0983c0))))) (_C 15 1 (_V 4 0x11a010e10420841) (_V 22 0x1b459c3bb123979ec0ae1e7b02b379ec0ac9e7b02ac3cf60aa004c3383a60212940e7c313829e0688080e74077eb039c0257280e6805e4e839801261d0e5809df6039408d2700e200d8eb038406b7990e04513828052660af44b2d003c2))))))))) (_C 15 0 (_V 4 0x11a010e103e083c) (_C 13 2 (_V 18 0x1b459c3bb123979ec0acc084a5039f0c4e0a781a202039d01dfac0e7005e4e83980147fb0e580a9d083940205e00e3c2349c0388040d020e101ade643819bc60a0040bc003bf383dc00ef870d82bd) (_C 2 7 (_V 10 0x33a0123051801150114020e01040302103f0640) (_J 34 (_Z 61 34) (_J 34 (_C 13 3 (_V 19 0xc1ef0aec08e436302b342fd0a88ebd029f015e0a7ae72029d354c0a718ff029a29ea0a61aaf4293b0360a3febc02880147fb0e0efc44281c7850a000408ec3bd0581b00f040a3fd83c0) (_V 18 0x1b459c3bb123979ec0acc084a5039f0c4e0a781a202039d01dfac0e700e0f7039a01793a0e60051fec39602a7420e5005f7f038e08d2700e2010340838406b7990e066f182801c360af42fbf803c1)) (_J 34 (_V 18 0x307bc2bb06160ae808e436302b36f6a0a88ebd029f015e0a7ae72029d354c0a718ff029a018a560e61606c29512a20a4febc0288151e0a10fea8283bf110a05fd502c0) (_J 34 (_V 17 0x245cd0eef45002ba063928a40acc1676a83a2b0dc0a7c106829e022d580e767f9029caca00a68051fec39507c40a500bc3403887f040a1008f4cc381010e940e001fd5003be) (_V 18 0x917343bb063928a40acc08b5603a2b0dc0a7c106829e9fe40a7004afd039a7dbe0a61606c29678500a500bc340388ef900a12fbf8283023d330e0678202809df40af405f7f03c0))))))))))) 60 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr10.1,rr10.2⟩⟩,⟨⟨rr11,rr12⟩,⟨rr14.1,rr14.2⟩⟩⟩,⟨⟨⟨rr15,rr16⟩,⟨rr17.1,rr17.2⟩⟩,⟨⟨rr2,rr20⟩,⟨rr21.1,⟨rr21.2,rr22.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr22.2,rr23⟩,⟨rr24.1,rr24.2⟩⟩,⟨⟨rr25,rr26⟩,⟨rr27,⟨rr3,rr30.1⟩⟩⟩⟩,⟨⟨⟨rr30.2,rr31.1⟩,⟨rr31.2,rr32⟩⟩,⟨⟨rr34,rr35⟩,⟨rr36,⟨rr37,rr38⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr4,rr41⟩,⟨rr42,rr43⟩⟩,⟨⟨rr45.1,rr45.2⟩,⟨rr46,⟨rr47,rr48.1⟩⟩⟩⟩,⟨⟨⟨rr48.2,rr49.1⟩,⟨rr49.2.1,rr49.2.2⟩⟩,⟨⟨rr5,rr50.1⟩,⟨rr50.2,⟨rr51,rr52⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr53,rr54⟩,⟨rr55,rr56⟩⟩,⟨⟨rr57,rr6⟩,⟨rr9,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
