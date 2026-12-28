import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.IntSum73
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
private abbrev nPFj:=(pZL (pZQ (pZA (pZA (pZA (pZA nPE nPC) nPBQ) nPG) nPN)))
private abbrev nPCX:=(pZC (-2) 15)
private abbrev nPFk:=(pZL (pZQ (pZA (pZA (pZA (pZA nPA nPF) nPCX) nPH) nPO)))
private abbrev nPCA:=(pZL (pZQ (pZA nPL nPAD)))
private abbrev nPEH:=(pZA nPAD nPBC)
private abbrev nPEI:=(pZA nPj (pZC (4) 4))
private abbrev nPDC:=(pZA nPk nPBg)
private abbrev nPEJ:=(pZA nPT nPC)
private abbrev nPFl:=(pZL (pZQ (pZA nPe nPQ)))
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
private def tblu3bA:=(pZB 26 (pZB 13 (pZB 6 (pZB 3 nPFh (pZB 4 nPAO (pZB 5 nPEF nP9))) (pZB 9 (pZB 7 nPB9 (pZB 8 (pZL (pZQ (pZA (pZA nPAc nPX) nPC))) (pZL (pZQ (pZA (pZA nPBV nPR) nPF))))) (pZB 11 (pZB 10 nPAP (pZL (pZQ (pZA nPK nPA)))) (pZB 12 nPEG nPAI)))) (pZB 19 (pZB 16 (pZB 14 (pZL (pZQ (pZA (pZC (-8) 6) nPO))) (pZB 15 (pZL (pZQ (pZA (pZC (8) 6) nPN))) nPFj)) (pZB 17 nPFk (pZB 18 nPCA (pZL (pZQ (pZA nPEH nPD)))))) (pZB 22 (pZB 20 (pZL (pZQ (pZA nPCk nPI))) (pZB 21 (pZL (pZQ (pZA nPBM nPD))) (pZL (pZQ (pZA nPEI nPI))))) (pZB 24 (pZB 23 (pZL (pZQ (pZA (pZA (pZK 15) (pZC (16) 1)) nPV))) (pZL (pZO (pZQ (pZA (pZA nPDC nPA) nPAs)) (pZQ (pZA (pZA nPAr nPF) nPAs))))) (pZB 25 nPAC (pZL nPBq)))))) (pZB 39 (pZB 32 (pZB 29 (pZB 27 (pZL (pZQ (pZA (pZA nPK nPC) nPG))) (pZB 28 (pZL (pZO nPAw (pZQ nPEJ))) (pZL (pZO nPAw nPA1)))) (pZB 30 (pZL (pZO nPBp (pZO (pZQ nPEJ) (pZO nPA1 (pZQ (pZA nPT nPH)))))) (pZB 31 (pZL (pZQ (pZA (pZA nPCT nPR) nPI))) (pZL (pZQ (pZA (pZA (pZA nPL (pZC (4) 3)) nPX) nPD)))))) (pZB 35 (pZB 33 nPFl (pZB 34 (pZL (pZO (pZQ (pZA (pZA nPB nPBM) nPD)) (pZQ nPQ))) (pZL (pZO (pZQ (pZA (pZA nPe (pZC (4) 4)) nPI)) (pZQ nPEK))))) (pZB 37 (pZB 36 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPB (pZC (-16) 0)) (pZC (-32) 1)) (pZC (40) 8)) (pZC (9) 9)) (pZC (11) 10)) (pZC (-8) 11)) (pZC (-69) 12)) (pZC (-9) 13)) (pZC (-14) 14)) (pZC (27) 16)) (pZC (4) 17)))) nPBJ) (pZB 38 (pZL nPFm) nPAd)))) (pZB 46 (pZB 42 (pZB 40 (pZL nPDD) (pZB 41 nPAv nPBI)) (pZB 44 (pZB 43 nPq (pZL nPFn)) (pZB 45 nPBi (pZL (pZO (pZQ (pZA nPDf nPM)) (pZQ (pZA nPr nPV))))))) (pZB 49 (pZB 47 (pZL (pZO (pZQ (pZA (pZA (pZA nPl nPb) nPF) nPH)) (pZQ (pZA (pZA (pZA nPBW nPW) nPC) nPG)))) (pZB 48 nPFo (pZL (pZO (pZQ (pZA nPl nPb)) (pZQ (pZA nPBW nPW)))))) (pZB 51 (pZB 50 (pZL nPEL) (pZL (pZO (pZQ (pZA nPBW nPU)) (pZQ (pZA nPl nPZ))))) (pZB 52 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPAc nPb) nPU) nPX) nPC)) (pZQ (pZA (pZA (pZA (pZA (pZA nPB nPBV) nPW) nPZ) nPR) nPF)))) (pZL (pZO (pZQ (pZA (pZA nPB nP6) nPn)) (pZQ (pZA nP0 nPp))))))))))
private def bKF:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2),(WS 16 3),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 2
private theorem certu3bA (c:Int.Internal.Linear.Context) (h:present c tblu3bA) : False :=
 sumFalse c tblu3bA
  (WD 36 (jI 132484 0xe80046) (WD 33 (WD 27 (bKF 0xa11176654f015fc408176705a1a80502a6ef1152454930ea7868c6aa01463900e0f3047d784fc49c000e0235350c051fc10182bd90093c80391240313fda04b0040ac181a79949806499f98b810276b87410153f00054d172c680418e382d3e645f958090127e41009d2780a8245ce78628628150118e2f9880147201474910f8f1f4aa27e24e0007011b6028fe080c15ec8006a29e401c8920189fed0258020560c0d3e0da08c850040584038ebb30a9eaa7807fe2044b89534e0b43500a9788a922a498753c189635500a31c887a79847919fc27e24e00125070808d430147f04060af6a9e401c8922199fed0258020560c0d3e645f517c03f90810938917aa01500949e3146282a046717c1714200a3a0147392100f3047919d544fc49c0024a0e101e028fe080c15eccd453c80391244343fda04b0040ac181a75d3330a9e0338bf4112e8e0c03509533785e42a48a9261d4f0d194f1e080a31c88787b11f89e9fa01230e86a302801ff840c2bda026f1e201c8720179e7400fc48c004e43503051fce018240818880722468507c8e9d3a8ca0910460020586040ffe0df67e2b60013f070e83026a347f04060ba2b12072201c89221a1ee5011800816100d38c1b51020052400202c382873e401e42412250061488050ff6812c0102b06069ec4c8822f53f4204ed70e820293f00054c8b2c145a0c92024c71c179f06d0464280202c201c763b45ea7e8416027160ae1d040527e000a991722d064901263900d0ff6812c0102b06069dd4c74ea3282441180081618103ce801f8918009c86a060a3f9c030481031100e448d0a0f9311381f52fc526010970920182a1180f784408859099d0568808324806c7b94b33f8ec01fe013d8c022d8b00409c603873c471228cc045d80061489058e7e785f2768d53c3085c38319f00144918109f2c34408002a41c01016201539f200f21209128030a440287b940460020584034ff6812c0102b06069eb60bd90f1f018a1e5042280185224163a3f3803f032366a302084bc3c606124e09bc7880721c805a7b5884011c0c27e2e701c0cd48a4a03e0f469a240e44039123c2e3e43c3e022120018a0400c006158a068e78008f9c042038a00c2b100b1e0169e0c820b00cb9ad1020054380202c30247890890ac033f06d0464280202c201c735a20400a870040586048e5d) (bKF 0x2658c8bb054f389c04fbe4088b81a5402a84c4b5e3506a08c6383a86c800a39c80707712afc2a10545f9048055fa330d49c9d536600400e30283e61f2fd0c761e197e0760081489064e47a6f6b74fd009f871d1c2a007fe1030ac2cd4a796f001c8722199decd53abfa0a2781789e172504402df53275129f1e44049ce3c323c4c0bbcf8ed153fd060f934c6838278bfc6e1b81c068c846147a2024c7241c1d8ed17a9fa1027060984d040527e000a9916ae1a2c24e40498e40343e0da08c850040584038f985deaef68a9fe8327c4bba6838bf8dc370380d1e020f16849f400498e483a3b823d37b5ba7e804fc38e8e15003ff081856166a53cb7800e43910ccfcbf355d5fa085105c4f170a0007f78002011871253c782020c7221a9c47d9f9009c046720c051fc10184400d453c5540039123c2e3e0902300102c201a7fb40960081583034e1b)) (bKF 0x2664b1babf200b9e8fe53000b4280a0c717a0018891a131db60902300102c201a7a04e5f946005d686801ffa980020c2474018871a131ea3cdf946005d6868037980020c26f09c80621c684c75d807c673b070495864200285224183e61f2f9da761e197a0960081489064fa12c47a35233f24e005c808d4605312981857ba9e7c00390e48313a0d0828413015fc03e3798e644d0025ac30020d0014291a0f9f37cbe67324eb00f0c0085b05b0040a4683e7d09623d1a919f927002e4046a3029894c0c2bdd6f1e201c8724189d06841420980af88fb3f200b848d30147f04060923801a8a78aa8007224785c7fb40960081583034e1b)))
  h (by decide +kernel)
private def tblu3bB:=(pZB 19 (pZB 9 (pZB 4 (pZB 2 (pZB 1 nPAC nPAq) (pZB 3 nPFp nPAP)) (pZB 6 (pZB 5 (pZL (pZQ (pZA nPCj nPF))) nPAI) (pZB 7 (pZL nPCr) (pZB 8 (pZL (pZQ (pZA nPDk nPK))) (pZL (pZQ (pZA nPDl nPS))))))) (pZB 14 (pZB 11 (pZB 10 nPFq (pZL (pZQ (pZA (pZA nPFr nPBa) nPI)))) (pZB 12 nPAO (pZB 13 nPEM (pZL (pZQ (pZA (pZA (pZA nPCz nPAr) nPI) nPJ)))))) (pZB 16 (pZB 15 (pZL (pZQ (pZA (pZA (pZA nPEN nPBN) nPD) nPP))) nPCA) (pZB 17 (pZL (pZQ (pZA nPEH nPA))) (pZB 18 (pZL (pZQ (pZA nPCk nPE))) nP8))))) (pZB 28 (pZB 23 (pZB 21 (pZB 20 nPEO (pZL nPAw)) (pZB 22 (pZL (pZQ (pZA nPf nPF))) nPEE)) (pZB 25 (pZB 24 (pZL (pZO (pZQ (pZA (pZA nPAp nPK) nPD)) (pZQ (pZA (pZA nPAp nPM) nPK)))) (pZL (pZQ (pZA (pZA nPBM nPf) nPE)))) (pZB 26 (pZL (pZQ (pZA (pZA nPDb nPk) nPA))) (pZB 27 (pZL (pZQ (pZA nPe nPR))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPEP (pZC (40) 6)) (pZC (-10) 7)) (pZC (11) 8)) (pZC (-8) 9)) (pZC (-69) 10)) (pZC (-9) 11)) (pZC (-14) 12)) (pZC (27) 14)) nPB7))))))) (pZB 33 (pZB 30 (pZB 29 nPAT (pZL (pZO (pZQ (pZA nPAL nPS)) (pZQ (pZA nP2 nPK))))) (pZB 31 nPAU (pZB 32 (pZL nPFs) (pZL (pZO (pZQ (pZA nPAW nPI)) (pZQ (pZA nPAj nPD))))))) (pZB 35 (pZB 34 (pZL nPDD) (pZL nPCw)) (pZB 36 (pZL (pZO (pZQ (pZA (pZA (pZA (pZD 0) nPW) nPp) nPE)) (pZQ (pZA (pZA (pZA nPDB nPb) nPn) nPA)))) (pZB 37 (pZL (pZO (pZQ (pZA nPj nPs)) (pZQ (pZA nPu nPl)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nP1 nPl) nP6) nPn) nPA)) (pZQ (pZA (pZA (pZA (pZA nPw nPs) nP0) nPp) nPE))))))))))
private theorem certu3bB (c:Int.Internal.Linear.Context) (h:present c tblu3bB) : False :=
 sumFalse c tblu3bB
  (WD 23 (WD 28 (WD 29 (WD 30 (WD 31 (jI 398220 0x50a7d481001066b21) (WD 32 (jI 1069712 0x180050f021e08716435901a1f5f1023009d3e9cc) (WD 33 (jI 132486 0x80004f04b) (WD 34 (WS 13 3 0x4111084822) (WD 35 (jI 263303 0x306031202c3) (WD 36 (jI 132229 0x1d12826) (WD 37 (jI 132229 0x1721927) (jI 930450 0x18473803e817803cd439015f094f01a4661f486d55e4)))))))) (jI 930448 0x3cbc205e14aa1c800f8bf2f80d2320134b56)) (jI 930448 0xf9c205e146a1c80afcbe0348c804d2d55e4)) (jI 1074064 0x35e0409c750a8e804fa4f968090682330c880a39488)) (jI 803469 0x3ad32529ebd09300009818eb0))
  h (by decide +kernel)
private def tblu3bT:=(pZB 12 (pZB 6 (pZB 3 (pZB 1 nPAH (pZB 2 (pZL (pZQ (pZA nPW nPY))) nPA3)) (pZB 4 nPAA (pZB 5 (pZL (pZQ (pZA (pZA nPFt nPBE) nPF))) (pZL nPCF)))) (pZB 9 (pZB 7 nP5 (pZB 8 (pZL (pZQ (pZA (pZC (-8) 1) nPZ))) nPFu)) (pZB 10 (pZL (pZQ (pZA (pZA (pZA (pZA nPX nPQ) nPBG) nPF) nPI))) (pZB 11 (pZL (pZQ (pZA (pZA (pZA (pZA nPR nPd) nPBn) nPC) nPD))) nP8)))) (pZB 18 (pZB 15 (pZB 13 nPFv (pZB 14 (pZL nPBY) (pZL (pZQ (pZA nPp nPE))))) (pZB 16 nPAN (pZB 17 (pZL nPBz) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPs nPAZ) nPA2) nPQ) nPC)) (pZQ (pZA (pZA (pZA nPAZ nPY) (pZC (4) 10)) nPQ))))))) (pZB 21 (pZB 19 (pZL (pZQ (pZA (pZA (pZA nPCE nPU) nPY) nPQ))) (pZB 20 (pZL (pZQ (pZA nPe nPf))) (pZL (pZQ (pZA (pZA nPe nPf) nPV))))) (pZB 23 (pZB 22 (pZL (pZO (pZQ (pZA nPj nPV)) (pZQ (pZA nPt nPf)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPEP (pZC (40) 4)) (pZC (-10) 5)) (pZC (11) 6)) (pZC (-8) 7)) (pZC (-69) 8)) (pZC (-9) 9)) nPDE) (pZC (27) 13)) nPAi)))) (pZB 24 (pZL (pZO (pZQ (pZA nPw (pZD 0))) (pZQ (pZA nP1 nPAD)))) nPBT)))))
private theorem certu3bT (c:Int.Internal.Linear.Context) (h:present c tblu3bT) : False :=
 sumFalse c tblu3bT
  (WD 17 (jI 1069713 0x84960413c90a9b12089f5412542436742ae184) (WD 21 (jI 926352 0x20ce17a5e12a839008a2f810b0078ca0d508c) (WD 23 (jI 930447 0x14205f1ac41c80af80d003c641f00d510c) (WD 24 (jI 1057679 0x35e0be2017d4072012f80482c320aa006a83c8) (jI 926352 0x23d897a5e05a83902be0a4320c80d50f4)))))
  h (by decide +kernel)
private def tblu3bL:=(pZB 39 (pZB 19 (pZB 9 (pZB 4 (pZB 2 (pZB 1 nPAN nPAH) (pZB 3 nPEE nPAO)) (pZB 6 (pZB 5 nPEF nP9) (pZB 7 nPB9 (pZB 8 (pZL (pZQ (pZA nPEQ nPC))) (pZL (pZQ (pZA nPER nPF))))))) (pZB 14 (pZB 11 (pZB 10 nPEG nPAI) (pZB 12 nPBX (pZB 13 (pZL (pZQ (pZA (pZC (-8) 1) nPM))) nPES))) (pZB 16 (pZB 15 nPFj nPFk) (pZB 17 nPCA (pZB 18 (pZL (pZQ (pZA (pZA nPAD nPAZ) nPD))) (pZL (pZQ nPET))))))) (pZB 29 (pZB 24 (pZB 21 (pZB 20 nPFw nPFx) (pZB 22 nPFy (pZB 23 (pZL (pZQ (pZA (pZC (-16) 2) nPM))) nP8))) (pZB 26 (pZB 25 nPDG (pZL nPCs)) (pZB 27 (pZL nPA5) (pZB 28 (pZL (pZQ (pZA nPR nPJ))) (pZL (pZQ (pZA (pZA nPDC nPC) nPH))))))) (pZB 34 (pZB 31 (pZB 30 (pZL (pZQ (pZA (pZA (pZA nPf nPA2) nPF) nPG))) nPFz) (pZB 32 (pZL (pZQ (pZA (pZA (pZA nPEU (pZC (5) 12)) nPAi) (pZC (-5) 17)))) (pZB 33 (pZL (pZQ (pZA (pZA nPBM nPR) nPI))) (pZL (pZQ (pZA (pZA nPDb nPX) nPD)))))) (pZB 36 (pZB 35 nPFl (pZL (pZO (pZQ (pZA (pZA nPB nPA7) nPD)) (pZQ nPEK)))) (pZB 37 (pZL (pZO (pZQ nPDH) (pZO nPCZ (pZO nPBY (pZO (pZQ (pZA (pZC (4) 5) nPI)) (pZO (pZQ (pZA (pZA nPT nPA7) nPD)) (pZQ nPQ))))))) (pZB 38 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPEP (pZC (40) 8)) (pZC (-10) 9)) (pZC (11) 10)) (pZC (-8) 11)) (pZC (-69) 12)) (pZC (-9) 13)) (pZC (-14) 14)) (pZC (27) 16)) (pZC (4) 17)))) nPAT)))))) (pZB 59 (pZB 49 (pZB 44 (pZB 41 (pZB 40 nPCR nPAv) (pZB 42 (pZL nPFg) (pZB 43 (pZL (pZO (pZQ (pZA nPw nPs)) (pZQ (pZA nP1 nPl)))) (pZL (pZO (pZQ (pZA nPAW nPG)) (pZQ (pZA nPAj nPH))))))) (pZB 46 (pZB 45 (pZL (pZO (pZQ (pZA nPw nPE)) (pZQ (pZA nP1 nPA)))) (pZL (pZO (pZQ (pZA nPAL nPV)) nPCZ))) (pZB 47 (pZL nPFT) (pZB 48 (pZL nPDI) (pZL (pZO (pZQ (pZA nPAG nPE)) (pZQ (pZA nPAM nPA)))))))) (pZB 54 (pZB 51 (pZB 50 (pZL nPEW) (pZL (pZO (pZQ (pZA nPb nPp)) (pZQ (pZA nPCn nPn))))) (pZB 52 (pZL nPFf) (pZB 53 nPBT nPBi))) (pZB 56 (pZB 55 (pZL (pZO (pZQ (pZA (pZK 18) nPE)) (pZQ (pZA (pZN (pZK 19)) nPA)))) (pZL (pZO (pZQ (pZA (pZK 10) nPF)) (pZQ (pZA nPB0 nPC))))) (pZB 57 (pZL nPF0) (pZB 58 (pZL (pZO (pZQ (pZA (pZK 16) nPV)) (pZQ (pZA nPBy nPM)))) nPBH))))) (pZB 69 (pZB 64 (pZB 61 (pZB 60 (pZL (pZO (pZQ (pZA (pZK 10) nPI)) (pZQ (pZA nPB0 nPD)))) (pZL (pZO (pZQ (pZA (pZK 11) nPI)) (pZQ (pZA nPB8 nPD))))) (pZB 62 (pZL (pZO (pZQ (pZA (pZK 18) nPV)) (pZQ (pZA (pZN (pZK 19)) nPM)))) (pZB 63 nPq (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPs (pZC (3) 4)) (pZC (3) 5)) nPX) nPM) nPF)) (pZQ (pZA (pZA (pZA (pZA (pZA nPDi (pZC (-3) 4)) (pZC (-3) 5)) nPR) nPV) nPC))))))) (pZB 66 (pZB 65 (pZL nPF1) (pZL (pZO (pZQ (pZA nPx nPs)) (pZQ (pZA nPv nPl))))) (pZB 67 (pZL (pZO (pZQ (pZA nPu nPW)) (pZQ (pZA nPj nPb)))) (pZB 68 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPb nPp) nPE) nPD) nPP)) (pZQ (pZA (pZA (pZA (pZA nPCn nPn) nPA) nPI) nPJ)))) (pZL (pZO (pZQ (pZA nP1 nPW)) (pZQ (pZA nPw nPb)))))))) (pZB 74 (pZB 71 (pZB 70 (pZL (pZO (pZQ (pZA (pZK 25) nPV)) (pZQ (pZA (pZN (pZK 26)) nPM)))) (pZL (pZO (pZQ (pZA nPAL nPs)) (pZQ (pZA nP2 nPl))))) (pZB 72 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPj nPCE) nPBj) (pZC (4) 2)) nPl) nPBo) nPR) nPV) nPQ) (pZC (6) 12)) nPC) nPJ)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPu nPCa) (pZC (2) 1)) (pZC (-4) 2)) nPs) nPCN) nPX) nPM) nPd) (pZC (-6) 12)) nPF) nPP)))) (pZB 73 nPAu (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCE nPAJ) (pZC (4) 2)) nPBo) nPR) nPQ) (pZC (5) 12)) nPP)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPCb nPr) (pZC (-4) 2)) nPCN) nPX) nPd) (pZC (-5) 12)) nPJ))))))) (pZB 76 (pZB 75 (pZL (pZO (pZQ (pZA (pZK 13) nPs)) (pZQ (pZA nPDA nPl)))) (pZL nPEY)) (pZB 77 (pZL (pZO (pZQ (pZA nPBj nPp)) (pZQ (pZA (pZA nPB (pZC (2) 1)) nPn)))) (pZB 78 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPj nPAD) nPr) nPBV) nPAp) nPV) (pZC (3) 12)) nPC) nPJ)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPu (pZD 0)) nPAJ) nPAc) nPAh) nPM) (pZC (-3) 12)) nPF) nPP)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZC (-3) 1) nPl) nP6) nPU) nPa) nPK) nPD) nPJ)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPB (pZC (3) 1)) nPs) nP0) nPZ) nPY) nPS) nPI) nPP)))))))))))
private def bKG:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2),(WS 13 3),(WS 15 3),(WS 16 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 1 3
private theorem certu3bL (c:Int.Internal.Linear.Context) (h:present c tblu3bL) : False :=
 sumFalse c tblu3bL
  (WD 38 (WD 39 (bKG 0xa0910d72214eb506254027dea49f2d0122d05411af41474020c7221a0ea8a35f88a57ab40c96bf6ff2bf4781627834110d069d1992cf0020c7241c0eac83182e1f100deb8922029882010471a0f8eb0b4880921a0841009000809140b0eb9a10100668621c013810d357e6827cc402ba7939001c8720178e222741a8a0401400809120a8e96b2f940403008e4056662010271a0e8e0d) (WD 47 (jI 263556 0xcec4112) (WD 36 (WS 12 2 0x848830) (WD 44 (jI 1065873 0x42c1f902751589071228f5f1711215821c2689d852) (WD 35 (WD 45 (bKG 0xa0c88fa8f9aa7c824f023900508e6225f3f8fc6223009eaf09f4020a7241b8e909090904f88106cd00384948a88a79f8f9890a90cf40188722158fb41990c0080b08070f09108c031e8ddb0fc80432ea812401ebe50023008a84cf40188722160f0910b4031e90909090c88fd1f6a00f843d11d00a239915f006fe2246013abc4fbf0020a5221b0ec55f0ab6d2862102e159568e00057a821680022998352354f80020c7261c0e5c12087682a2a4e600c29120b8ec4c8a4ccf8167959e380e1049c1642306a582c14f34f02c08949e031e33c0024e9221e0e8a5204a012410974860102b100c8e4788f31e515e1813811bc17f105ede1022a8ed2427939001c87261a8fb41990c0080b08070e5c12087682a2a4e600c29120b8f09108c031e4244139048052f0910b4031e21) (bKG 0xd0d4d9212528d607f823e1223f400575a3fc8fd4c80081d1a39123494f0028a71e1b0eb07c7f04bcfb080c80aefdc4216411fc9d0018271c150ef047c7419060378a9115431e00100716100e4f811f0021c09cd44424dbf79310b302792d001c871c160edca0e0f50104c9106bce8fd6be4912105396a062327c75213e2d05e0340a81197a028e4024c9241f0e90f01bc8f4087093c090d05194013581215f6f809091920027e0b7887f602ca722210e2bade4fc8425a1e12d170c10fd8fc8c5008090f411a401c8922198fde10fd2ff84890a2bc77071597e708710340ec88583524024c91e1a8e2040087a1034063f3a3593fe279443ea02ed1fa802226a67211a401c291c160e278402ff9d1044f1a42a5fcaa0201325411a401ca91c160ee0c9011114501af023f5e0338853ad4189a7cea89f2d0122d05411af41472910020c7241e8f191d21012011141058064ef801411f34e7a45180e6001027180e0ef05041e3001da6401034780c2e00100918110e2627cefec7946844622c434040800108c2020186920158e3fbb736205815250b710201049160e0e9fb9ac8fe03fc22794002ed7c53100080e87c023449e0020a91e1a0ef0f4fce90d1c213c4af002007080d0103737860001844f17200188922178ebc2023fb485001215d2d6104820104918108f0105086bcd1e06b88538ea75213f89f2d0bc0d0541190644028e4910024c7221c8f0c6b04f80d521eef0212983c351a09f37c3000c3002041227c4e60020a9261d8f9a83b3504d2a08020200809180c8e50f031412f860cc00c290e0b0e2040087a1034063f58530905000523029000c0b120c8e2b8158c9791ff29bf81c24dc1f849b89c1954ff0152980cb224d12620028e922200eac7f89ff2dff0709be1f84df11835acff1544a82b05c17c9108a0a0024c9241f0ee4816f120488150a89c600c2b120c8ee866c2cee4dfe1effc1b137c44200f839b5efc6f711f419d2be18a84002d291e1f0eec8f0c02ec27c334bfc07f0c9f3681828c027fe11b4eb3f2b10020c7201c0e622677ee5cd422c104000244496102018491c128ea2fd408f821402460102b100b8e83521a105c052e2034085a1034063e45)) (bKG 0xa8d0d524e1010521049e3861a2ea188000809140b8f111cc848af9ffdbfd268020d38d8538a7250b81410020211812474001889281c0f3538202d276b87027f0c8f904012514ed88e0014291e140e20059e818845188000409140b8e55c81ce807e330c64424000807180e0e218da3035f400cec4022289ba068960014291a130e37fb47ea301be18be223c880d1c64fff7e118fea8891744fcfe0028c7221d8e21d1855a4e047e0c0a2c99d0c091122804e4018691c158e9fb9ac8fe03fc21798002ed7c53100080e87c023449e0020a91e1a0f20b15c198420085ac6820308d06c0820104b1c130e3c11f0e4148180de14908a5150e20140716118e83521a105c052ed7caacb0c117ba440117d5016c00904c3225532b83544f2002049221b8ed47ff015cb9c0223d138a8576a7d540080b832088d88c4028e71c198e9090a0c95fa47d23fbe4117888e401421cc4499fdf088e402795e09f4024a7221c0f308f02de1f447d898de80272899112fcf140005004338e844f4024a7241c0e23e08ffc822f30050aa111687c88efe11127809e6709f4020a7201a8eb835fc2aec610bc03f0e40507d405b00882c19611aa479002447201a0ee8c4c8307d1678fa259e0278414e3644618868584d5fa782c1d4af86e90c799e002ce724210f30909030e047f135f4c388804fc88c3e630be245f58032988b4223a14221247b0024a728210e6044241980e0080b0c090e42f023d525cfa18f015c4fc840a609c989aa466fb3c8d09e03428d4400a3990002ce726238e47e06b94e02f862f99003113e232fc88f7f84624fda45324fcfe0024c7221e0f088d1080140e9e8870c0146b100d0ec4c8c48be847811e447809e008e289983f810493f1e040c8b19c8138b80028c7261f0f0cf88d3d68f002e64048801e8800860086004f17200188920168ead2d0021c690fb11c05f009d463b34bf3ca4b130009e780024a71e190f1d31a0023ff584013d30840e3a0042898a00144720130e3c04043cc10588062c18a00c2b160e0ec0762896f9e408218a03a8321adf382c0870b00024a91c160f303f7184fe43c30081ec881027eb840a54e0184920140ff110e0240600588062c38600c2b180e8f00cf0ea571c81ed41a822501fa8c9124a92193cb900186724188e3c09f99702b84144f9090c608a31820142920128e5c12087682a2a4e600c29120b8e4244139048052e7e031e91a0102b08080e49)))))) (jI 1074066 0x35e0429c753a893e1e04fb4f94fa689a0a82320c880a39488))
  h (by decide +kernel)
theorem xu3b74
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (hp:HPass g u n ht)
 (hh3:g=0 → u%4=3 → -1≤ht)
 (tw4:(e-u)%4≤1) :
 0≤9*k+14*r-9*e-4*w-11*g+69*i-40*b-27*v+8*(2*D)+2*(g-g%16)+8*ht+19*(if 0<g then e else 0) := by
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
  have f13 : 0 ≤ (-8)*(z/8)+z := by clear * - zd;omega
  have f14 : 0 ≤ (8)*(z/8)+(-z) := by clear * - zd;omega
  have f15 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f16 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f17 : 0 ≤ 1+D := by clear * - lo;omega
  have f18 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f19 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f20 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f21 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f22 : 0 ≤ 15+(16)*(g/16)+(-g) := _p84x1_dm16 _
  have f23 : (0 ≤ (-a)+(-2)*g+k+(2)*w ∨ 0 ≤ (2)*k+(-r)+(2)*w) := by clear * - sh;omega
  have f24 : 0 ≤ g := by clear * - g0;omega
  have f25 : 0 ≤ (-g) := by clear * - g0;omega
  have f26 : 0 ≤ i+r+(-w) := by clear * - wi;omega
  have f27 : (0 ≤ (-v) ∨ 0 ≤ (-2)+r) := by clear * - z3 ii vn iv;omega
  have f28 : (0 ≤ (-v) ∨ 0 ≤ (-w)) := by clear * - z3 ii vn iv;omega
  have f29 : (0 ≤ (-r) ∨ (0 ≤ (-2)+r ∨ (0 ≤ (-w) ∨ 0 ≤ (-2)+w))) := by clear * - sm;first | omega | (by_contra! tmp;have a0:=sm (by omega) (by omega);omega)
  have f30 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f31 : 0 ≤ 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f32 : 0 ≤ 2+ht := by clear * - hl;omega
  have f33 : (0 ≤ (-1)+(-4)*(u/4)+u ∨ 0 ≤ ht) := by clear * - h0 g0;first | omega | (by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f34 : (0 ≤ 2+(4)*(u/4)+(-u) ∨ 0 ≤ 1+ht) := by clear * - hh3 g0;first | omega | (by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f35 : 0 ≤ (-1)+(-16)*D+(-32)*(g/16)+(40)*b+(9)*e+(11)*g+(-8)*ht+(-69)*i+(-9)*k+(-14)*r+(27)*v+(4)*w := by clear * - bad g0;omega
  have f36 : (0 ≤ (-1)+(-((r-e)/2)) ∨ 0 ≤ ((r-e)/2)) := _p84x1_c0 _
  have f37 : (0 ≤ 3+(-r) ∨ 0 ≤ (-4)+r) := _p84x1_ck 3 (-4) _ rfl
  have f38 : (0 ≤ (-1)+(-(g/16)) ∨ 0 ≤ (g/16)) := _p84x1_c0 _
  have f39 : (0 ≤ 3+(-k) ∨ 0 ≤ (-4)+k) := _p84x1_ck 3 (-4) _ rfl
  have f40 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f41 : (0 ≤ (-e) ∨ 0 ≤ (-1)+e) := _p84x1_c1 _
  have f42 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f43 : (0 ≤ (-2)+(-ht) ∨ 0 ≤ 1+ht) := _p84x1_ck (-2) 1 _ rfl
  have f44 : (0 ≤ (-((r-e)/2)) ∨ 0 ≤ (-1)+((r-e)/2)) := _p84x1_c1 _
  have f45 : (0 ≤ (-1)+(-(g/16))+g ∨ 0 ≤ (g/16)+(-g)) := by clear * - ;omega
  have f46 : (0 ≤ ((e-u)/4)+(u/4)+(-r)+w ∨ 0 ≤ (-1)+(-((e-u)/4))+(-(u/4))+r+(-w)) := by clear * - ;omega
  have f47 : (0 ≤ (-1)+(-w) ∨ 0 ≤ w) := _p84x1_c0 _
  have f48 : (0 ≤ ((e-u)/4)+(u/4) ∨ 0 ≤ (-1)+(-((e-u)/4))+(-(u/4))) := by clear * - ;omega
  have f49 : (0 ≤ 2+(-k) ∨ 0 ≤ (-3)+k) := _p84x1_ck 2 (-3) _ rfl
  have f50 : (0 ≤ (-1)+(-((e-u)/4))+(-(z/8)) ∨ 0 ≤ ((e-u)/4)+(z/8)) := by clear * - ;omega
  have f51 : (0 ≤ (-2)*((r-e)/2)+(u/4)+(-(z/8))+(-e)+r ∨ 0 ≤ (-1)+(2)*((r-e)/2)+(-(u/4))+(z/8)+e+(-r)) := by clear * - ;omega
  have f52 : (0 ≤ (-1)+(2)*(u/4)+(-(u/2)) ∨ 0 ≤ (-2)*(u/4)+(u/2)) := by clear * - ;omega
  exact certu3bA (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/16))) (pZB 3 (pZL ((r-e)/2)) (pZL ((e-u)/4)))) (pZB 6 (pZB 5 (pZL (u/4)) (pZL (u/2))) (pZB 7 (pZL (z/8)) (pZB 8 (pZL a) (pZL b))))) (pZB 14 (pZB 11 (pZB 10 (pZL e) (pZL g)) (pZB 12 (pZL ht) (pZB 13 (pZL i) (pZL k)))) (pZB 16 (pZB 15 (pZL r) (pZL u)) (pZB 17 (pZL v) (pZB 18 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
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
  have f9 : 0 ≤ i+k := by clear * - ki;omega
  have f10 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f11 : 0 ≤ z := by clear * - zn;omega
  have f12 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f13 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f14 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f15 : 0 ≤ 1+D := by clear * - lo;omega
  have f16 : 0 ≤ D+(-2)*(u/2)+u := by clear * - lo;omega
  have f17 : 0 ≤ 1+(2)*(u/2)+(-u) := _p84x1_dm2 _
  have f18 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f19 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f20 : 0 ≤ (-z) := by clear * - zz;omega
  have f21 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22 : 0 ≤ (-g)+r := by clear * - far;omega
  have f23 : (0 ≤ (-2)*g+r+w ∨ 0 ≤ (-2)*g+i+r) := by clear * - far;omega
  have f24 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f25 : 0 ≤ 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f26 : 0 ≤ 2+ht := by clear * - hl;omega
  have f27 : 0 ≤ (-1)+(-16)*D+(-32)*(g/16)+(40)*b+(-10)*e+(11)*g+(-8)*ht+(-69)*i+(-9)*k+(-14)*r+(27)*v+(4)*w := by clear * - bad ge;omega
  have f28 : (0 ≤ (-1)+(-((e-u)/4)) ∨ 0 ≤ ((e-u)/4)) := _p84x1_c0 _
  have f29 : (0 ≤ 8+(-r) ∨ 0 ≤ (-9)+r) := _p84x1_ck 8 (-9) _ rfl
  have f30 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f31 : (0 ≤ 4+(-k) ∨ 0 ≤ (-5)+k) := _p84x1_ck 4 (-5) _ rfl
  have f32 : (0 ≤ 9+(-w) ∨ 0 ≤ (-10)+w) := _p84x1_ck 9 (-10) _ rfl
  have f33 : (0 ≤ 3+(-u) ∨ 0 ≤ (-4)+u) := _p84x1_ck 3 (-4) _ rfl
  have f34 : (0 ≤ 1+(-(u/2)) ∨ 0 ≤ (-2)+(u/2)) := _p84x1_ck 1 (-2) _ rfl
  have f35 : (0 ≤ (-D)+(-((e-u)/4))+(u/2)+(-u) ∨ 0 ≤ (-1)+D+((e-u)/4)+(-(u/2))+u) := by clear * - ;omega
  have f36 : (0 ≤ 3+(-((r-e)/2)) ∨ 0 ≤ (-4)+((r-e)/2)) := _p84x1_ck 3 (-4) _ rfl
  have f37 : (0 ≤ (-5)+((r-e)/2)+(2)*((e-u)/4)+(-(u/2))+u ∨ 0 ≤ 4+(-((r-e)/2))+(-2)*((e-u)/4)+(u/2)+(-u)) := by clear * - ;omega
  exact certu3bB (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/8))) (pZB 3 (pZL (g/16)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL ((e-u)/4)) (pZL (u/2))) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL ht)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩⟩,⟨⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩,⟨⟨f33,f34⟩,⟨f35,⟨f36,f37⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  simp only [if_pos (show 0<g by omega)] at bad
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ (-b)+i := by clear * - bi;omega
  have f2 : 0 ≤ e := by clear * - en;omega
  have f3 : 0 ≤ r := by clear * - rn;omega
  have f4 : 0 ≤ (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
  have f5 : 0 ≤ a := by clear * - an;omega
  have f6 : 0 ≤ z := by clear * - zn;omega
  have f7 : 0 ≤ (-8)*(g/8)+g := by clear * - gd;omega
  have f8 : 0 ≤ (8)*(g/8)+(-g) := by clear * - gd;omega
  have f9 : 0 ≤ (-k)+r+(2)*u+(-w)+(-z) := by clear * - ord;omega
  have f10 : 0 ≤ k+(-r)+(-2)*u+w+z := by clear * - ord;omega
  have f11 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f12 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f13 : 0 ≤ (-z) := by clear * - zz;omega
  have f14 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f15 : 0 ≤ u := by clear * - near;omega
  have f16 : 0 ≤ (-u) := by clear * - near;omega
  have f17 : (0 ≤ (-a)+(-2)*g+(2)*n+r+w ∨ 0 ≤ (-2)*g+i+(4)*n+r) := by clear * - near;omega
  have f18 : 0 ≤ (2)*D+(-g)+i+r := by clear * - near;omega
  have f19 : 0 ≤ 2+ht := by clear * - hl;omega
  have f20 : 0 ≤ 2+ht+(-n) := by clear * - hn;omega
  have f21 : (0 ≤ 3+(-n) ∨ 0 ≤ (-3)+ht) := by clear * - hn;omega
  have f22 : 0 ≤ (-1)+(-16)*D+(-32)*(g/16)+(40)*b+(-10)*e+(11)*g+(-8)*ht+(-69)*i+(-9)*k+(-14)*r+(27)*v+(4)*w := by clear * - bad ge;omega
  have f23 : (0 ≤ 4+(-D) ∨ 0 ≤ (-5)+D) := _p84x1_ck 4 (-5) _ rfl
  have f24 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  exact certu3bT (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/8))) (pZB 3 (pZL (g/16)) (pZL a))) (pZB 6 (pZB 5 (pZL b) (pZL e)) (pZB 7 (pZL g) (pZL ht)))) (pZB 12 (pZB 10 (pZB 9 (pZL i) (pZL k)) (pZB 11 (pZL n) (pZL r))) (pZB 14 (pZB 13 (pZL u) (pZL v)) (pZB 15 (pZL w) (pZL z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩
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
  have f20 : 0 ≤ (-4)*(u/4)+u := _p84x1_dp4 _
  have f21 : 0 ≤ 3+(4)*(u/4)+(-u) := _p84x1_dm4 _
  have f22 : 0 ≤ (-16)*(g/16)+g := _p84x1_dp16 _
  have f23 : 0 ≤ 1+(-(g/8))+(2)*(g/16) := by clear * - gd;omega
  have f24 : 0 ≤ (-8)+g := by clear * - ge gd;omega
  have f25 : 0 ≤ (-1)+(g/8) := by clear * - ge gd;omega
  have f26 : 0 ≤ (-z) := by clear * - zz;omega
  have f27 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f28 : 0 ≤ (-a)+(-2)*g+r+w := by clear * - high;omega
  have f29 : 0 ≤ a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f30 : 0 ≤ i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f31 : 0 ≤ 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f32 : 0 ≤ (-4)*((e-u)/4)+e+(-u) := _p84x1_dp4s _ _
  have f33 : 0 ≤ 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f34 : 0 ≤ 2+ht := by clear * - hl;omega
  have f35 : (0 ≤ (-1)+(-4)*(u/4)+u ∨ 0 ≤ 1+ht) := by clear * - h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f36 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-u) ∨ (0 ≤ (4)*(u/4)+(-u) ∨ (0 ≤ (-2)+(-4)*(u/4)+u ∨ 0 ≤ ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f37 : 0 ≤ (-1)+(-16)*D+(-32)*(g/16)+(40)*b+(-10)*e+(11)*g+(-8)*ht+(-69)*i+(-9)*k+(-14)*r+(27)*v+(4)*w := by clear * - bad ge;omega
  have f38 : (0 ≤ (-1)+(-((e-u)/4)) ∨ 0 ≤ ((e-u)/4)) := _p84x1_c0 _
  have f39 : (0 ≤ 1+(-(u/2)) ∨ 0 ≤ (-2)+(u/2)) := _p84x1_ck 1 (-2) _ rfl
  have f40 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := _p84x1_c1 _
  have f41 : (0 ≤ 1+(-a) ∨ 0 ≤ (-2)+a) := _p84x1_ck 1 (-2) _ rfl
  have f42 : (0 ≤ 4+(-((r-e)/2)) ∨ 0 ≤ (-5)+((r-e)/2)) := _p84x1_ck 4 (-5) _ rfl
  have f43 : (0 ≤ 9+(-w) ∨ 0 ≤ (-10)+w) := _p84x1_ck 9 (-10) _ rfl
  have f44 : (0 ≤ 4+(-k) ∨ 0 ≤ (-5)+k) := _p84x1_ck 4 (-5) _ rfl
  have f45 : (0 ≤ 8+(-g) ∨ 0 ≤ (-9)+g) := _p84x1_ck 8 (-9) _ rfl
  have f46 : (0 ≤ 7+(-r) ∨ 0 ≤ (-8)+r) := _p84x1_ck 7 (-8) _ rfl
  have f47 : (0 ≤ (-(u/4)) ∨ 0 ≤ (-1)+(u/4)) := _p84x1_c1 _
  have f48 : (0 ≤ 6+(-k) ∨ 0 ≤ (-7)+k) := _p84x1_ck 6 (-7) _ rfl
  have f49 : (0 ≤ 2+(-((r-e)/2)) ∨ 0 ≤ (-3)+((r-e)/2)) := _p84x1_ck 2 (-3) _ rfl
  have f50 : (0 ≤ ((e-u)/4)+(u/4) ∨ 0 ≤ (-1)+(-((e-u)/4))+(-(u/4))) := by clear * - ;omega
  have f51 : (0 ≤ 6+(-r) ∨ 0 ≤ (-7)+r) := _p84x1_ck 6 (-7) _ rfl
  have f52 : (0 ≤ 1+(-(g/8)) ∨ 0 ≤ (-2)+(g/8)) := _p84x1_ck 1 (-2) _ rfl
  have f53 : (0 ≤ (-(g/16)) ∨ 0 ≤ (-1)+(g/16)) := _p84x1_c1 _
  have f54 : (0 ≤ 18+(-k) ∨ 0 ≤ (-19)+k) := _p84x1_ck 18 (-19) _ rfl
  have f55 : (0 ≤ 10+(-r) ∨ 0 ≤ (-11)+r) := _p84x1_ck 10 (-11) _ rfl
  have f56 : (0 ≤ 5+(-((r-e)/2)) ∨ 0 ≤ (-6)+((r-e)/2)) := _p84x1_ck 5 (-6) _ rfl
  have f57 : (0 ≤ 16+(-g) ∨ 0 ≤ (-17)+g) := _p84x1_ck 16 (-17) _ rfl
  have f58 : (0 ≤ (-a) ∨ 0 ≤ (-1)+a) := _p84x1_c1 _
  have f59 : (0 ≤ 10+(-u) ∨ 0 ≤ (-11)+u) := _p84x1_ck 10 (-11) _ rfl
  have f60 : (0 ≤ 11+(-u) ∨ 0 ≤ (-12)+u) := _p84x1_ck 11 (-12) _ rfl
  have f61 : (0 ≤ 18+(-g) ∨ 0 ≤ (-19)+g) := _p84x1_ck 18 (-19) _ rfl
  have f62 : (0 ≤ (-1)+(-D) ∨ 0 ≤ D) := _p84x1_c0 _
  have f63 : (0 ≤ (-((r-e)/2))+(3)*((e-u)/4)+(3)*(u/4)+(-e)+g+(-r) ∨ 0 ≤ (-1)+((r-e)/2)+(-3)*((e-u)/4)+(-3)*(u/4)+e+(-g)+r) := by clear * - ;omega
  have f64 : (0 ≤ 2+(-(g/8)) ∨ 0 ≤ (-3)+(g/8)) := _p84x1_ck 2 (-3) _ rfl
  have f65 : (0 ≤ 7+(-((r-e)/2)) ∨ 0 ≤ (-8)+((r-e)/2)) := _p84x1_ck 7 (-8) _ rfl
  have f66 : (0 ≤ (-4)+(-((e-u)/4)) ∨ 0 ≤ 3+((e-u)/4)) := _p84x1_ck (-4) 3 _ rfl
  have f67 : (0 ≤ ((e-u)/4)+(u/4)+(-k)+u+v ∨ 0 ≤ (-1)+(-((e-u)/4))+(-(u/4))+k+(-u)+(-v)) := by clear * - ;omega
  have f68 : (0 ≤ (-5)+(-((e-u)/4)) ∨ 0 ≤ 4+((e-u)/4)) := _p84x1_ck (-5) 4 _ rfl
  have f69 : (0 ≤ 25+(-g) ∨ 0 ≤ (-26)+g) := _p84x1_ck 25 (-26) _ rfl
  have f70 : (0 ≤ 8+(-((r-e)/2)) ∨ 0 ≤ (-9)+((r-e)/2)) := _p84x1_ck 8 (-9) _ rfl
  have f71 : (0 ≤ 3+(2)*D+(-2)*(g/8)+(4)*(g/16)+((r-e)/2)+(-4)*b+e+(-g)+ht+(6)*i+r+(-v) ∨ 0 ≤ (-4)+(-2)*D+(2)*(g/8)+(-4)*(g/16)+(-((r-e)/2))+(4)*b+(-e)+g+(-ht)+(-6)*i+(-r)+v) := by clear * - ;omega
  have f72 : (0 ≤ 1+(-(g/16)) ∨ 0 ≤ (-2)+(g/16)) := _p84x1_ck 1 (-2) _ rfl
  have f73 : (0 ≤ (2)*D+(-(g/8))+(4)*(g/16)+(-4)*b+e+ht+(5)*i+v ∨ 0 ≤ (-1)+(-2)*D+(g/8)+(-4)*(g/16)+(4)*b+(-e)+(-ht)+(-5)*i+(-v)) := by clear * - ;omega
  have f74 : (0 ≤ 13+(-((r-e)/2)) ∨ 0 ≤ (-14)+((r-e)/2)) := _p84x1_ck 13 (-14) _ rfl
  have f75 : (0 ≤ 7+(-k) ∨ 0 ≤ (-8)+k) := _p84x1_ck 7 (-8) _ rfl
  have f76 : (0 ≤ (-2)*(g/8)+(u/4) ∨ 0 ≤ (-1)+(2)*(g/8)+(-(u/4))) := by clear * - ;omega
  have f77 : (0 ≤ 3+D+(g/8)+(2)*(g/16)+(-2)*b+(-g)+(3)*i+r+(-v) ∨ 0 ≤ (-4)+(-D)+(-(g/8))+(-2)*(g/16)+(2)*b+g+(-3)*i+(-r)+v) := by clear * - ;omega
  have f78 : (0 ≤ (-3)*(g/8)+((r-e)/2)+(2)*((e-u)/4)+(-(u/2))+(-b)+i+u+(-v) ∨ 0 ≤ (-1)+(3)*(g/8)+(-((r-e)/2))+(-2)*((e-u)/4)+(u/2)+b+(-i)+(-u)+v) := by clear * - ;omega
  exact certu3bL (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/8))) (pZB 3 (pZL (g/16)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL ((e-u)/4)) (pZL (u/4))) (pZB 7 (pZL (u/2)) (pZB 8 (pZL a) (pZL b))))) (pZB 14 (pZB 11 (pZB 10 (pZL e) (pZL g)) (pZB 12 (pZL ht) (pZB 13 (pZL i) (pZL k)))) (pZB 16 (pZB 15 (pZL r) (pZL u)) (pZB 17 (pZL v) (pZB 18 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f34,f35⟩,⟨f36,⟨f37,f38⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f39,f40⟩,⟨f41,⟨f42,f43⟩⟩⟩,⟨⟨f44,f45⟩,⟨f46,⟨f47,f48⟩⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f51,⟨f52,f53⟩⟩⟩,⟨⟨f54,f55⟩,⟨f56,⟨f57,f58⟩⟩⟩⟩⟩,⟨⟨⟨⟨f59,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩,⟨⟨f64,f65⟩,⟨f66,⟨f67,f68⟩⟩⟩⟩,⟨⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩,⟨⟨f74,f75⟩,⟨f76,⟨f77,f78⟩⟩⟩⟩⟩⟩⟩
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

open ProximityPrize.SubmissionBinaryLower.CutSumF
set_option linter.all false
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
  exact _go 120 (_B 13 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (b)) (_L (v)))) (_B 4 (_L (e)) (_B 5 (_L (r)) (_L (k))))) (_B 9 (_B 7 (_L (w)) (_B 8 (_L ((r-e)/2)) (_L (a)))) (_B 11 (_B 10 (_L (u)) (_L (z/4))) (_B 12 (_L ((u-z/4)/2)) (_L (D)))))) (_B 19 (_B 16 (_B 14 (_L (g)) (_B 15 (_L (g/16)) (_L (a/2)))) (_B 17 (_L (cr)) (_B 18 (_L (mark)) (_L (out))))) (_B 22 (_B 20 (_L (M)) (_B 21 (_L (fer)) (_L ((r-fer)/2)))) (_B 24 (_B 23 (_L (sy)) (_L ((M-w)/2))) (_B 25 (_L (ch)) (_L ((r-fer)/2/2))))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_v 1) (_v 0))) (_L (_le (_n 0) (_v 2))))) (_B 4 (_L (_le (_v 3) (_n 1))) (_B 5 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_a (_v 5) (_v 0))))))) (_B 9 (_B 7 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))) (_B 8 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))))) (_B 10 (_L (_le (_n 0) (_v 8))) (_B 11 (_L (_le (_m 4 (_s (_v 9) (_v 10))) (_a (_s (_v 5) (_v 4)) (_v 6)))) (_L (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 4 (_s (_v 9) (_v 10))))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_s (_m 2 (_v 11)) (_s (_v 9) (_v 10))) (_v 12))) (_B 14 (_L (_le (_m 2 (_v 11)) (_s (_v 9) (_v 10)))) (_L (_le (_s (_v 9) (_v 10)) (_a (_m 2 (_v 11)) (_n 1)))))) (_B 16 (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 13))) (_m 2 (_v 6))) (_v 5)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 5))))) (_B 17 (_L (_le (_n 0) (_v 13))) (_L (_le (_v 13) (_n 0)))))) (_B 21 (_B 19 (_L (_le (_v 6) (_a (_v 4) (_v 0)))) (_B 20 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_n 2) (_v 4)) (_le (_v 6) (_n 0))))) (_L (_al (_le (_s (_s (_v 4) (_v 5)) (_v 6)) (_m 4 (_v 12))) (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 4 (_v 12))))))) (_B 23 (_B 22 (_L (_al (_le (_m 2 (_v 6)) (_a (_v 4) (_m 2 (_v 0)))) (_le (_a (_v 6) (_v 3)) (_a (_a (_v 4) (_v 13)) (_v 0))))) (_L (_le (_m 16 (_v 14)) (_v 13)))) (_B 24 (_L (_le (_v 13) (_a (_m 16 (_v 14)) (_n 8)))) (_L (_le (_m 2 (_v 15)) (_v 8)))))))) (_B 38 (_B 31 (_B 28 (_B 26 (_L (_le (_v 8) (_a (_m 2 (_v 15)) (_n 1)))) (_B 27 (_L (_le (_n 0) (_v 16))) (_L (_le (_n 0) (_v 17))))) (_B 29 (_L (_le (_n 0) (_v 18))) (_B 30 (_L (_al (_le (_v 6) (_n 0)) (_al (_le (_n 1) (_v 0)) (_le (_n 2) (_v 8))))) (_L (_al (_le (_v 3) (_n 0)) (_le (_a (_v 0) (_v 2)) (_n 0))))))) (_B 34 (_B 32 (_L (_le (_n 0) (_a (_v 19) (_v 0)))) (_B 33 (_L (_le (_n 0) (_a (_v 20) (_v 0)))) (_L (_le (_v 20) (_v 4))))) (_B 36 (_B 35 (_L (_le (_a (_v 20) (_m 2 (_v 21))) (_v 4))) (_L (_le (_v 4) (_a (_v 20) (_m 2 (_v 21)))))) (_B 37 (_L (_le (_v 22) (_n 1))) (_L (_le (_a (_v 8) (_v 19)) (_a (_m 2 (_v 20)) (_v 22)))))))) (_B 44 (_B 41 (_B 39 (_L (_le (_a (_m 2 (_v 20)) (_v 22)) (_a (_v 8) (_v 19)))) (_B 40 (_L (_le (_m 2 (_v 23)) (_s (_v 19) (_v 6)))) (_L (_le (_s (_v 19) (_v 6)) (_a (_m 2 (_v 23)) (_n 1)))))) (_B 42 (_L (_le (_a (_v 6) (_m 2 (_v 23))) (_v 24))) (_B 43 (_L (_le (_m 2 (_v 25)) (_v 21))) (_L (_le (_v 21) (_a (_m 2 (_v 25)) (_n 1))))))) (_B 47 (_B 45 (_L (_al (_le (_a (_s (_s (_a (_a (_v 19) (_v 6)) (_v 20)) (_v 8)) (_v 13)) (_m 2 (_v 25))) (_v 24)) (_le (_s (_s (_m 2 (_v 4)) (_v 3)) (_v 8)) (_v 24)))) (_B 46 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 (_v 0))) (_m (-387640) (_v 1))) (_m (-360789) (_v 2))) (_m 370936 (_v 5))) (_m 121473 (_v 4))) (_m (-43360) (_v 3))) (_m (-312004) (_v 6))) (_m (-101) (_v 13))) (_m 44984 (_m 2 (_v 15)))) (_m 103 (_m 4 (_v 12)))) (_m 121310 (_m 16 (_v 14)))) (_m 396578 (_v 16))) (_m 316209 (_v 17))) (_m 13869 (_v 18))) (_m 10455 (_v 24))) (_n 0))) (_L _0))) (_B 49 (_B 48 (_L _0) (_L _0)) (_B 50 (_L _0) (_L _0))))))) (_J 15 (_J 20 (_J 30 (_J 44 (_E (_v 14) (-1) (_V 3 0x1170110102e) (_J 29 (_J 19 (_E (_v 0) 0 (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 23) (-1) (_V 5 0x128011f011d012f0231) (_V 17 0x581550e182e7e68385042da35c0aa40a960039e057c5b0e7762d029c134cc40e6c60d22039a019c0a501dae8039201940a44489e2c3810752600e01d9de003ae0146b80ec415f7003b0))) (_V 19 0x76ba0384012d28d70aa4a35c2a828d70a7ea58029e10144d0e74d8b429c04d3310e6c18348839aafb80a659c501605543930b50bd0e4017a8e038105a8910e3c196124389092f3a0ebc7677803ae)) (_V 21 0x581550e182e7e68385042da35c0ab28d702ab51ae0a8d46b82a0a35c0a7c0a960039e0ce7fb0e7762d029c134cc40e6c60d22039a02bee00e64067029407bd4e0e4e93c029112278b0e04086e103890dc8f60e01d9de003ae)) (_J 29 (_V 21 0x16a24438652900a1008b546b82ac51ae0aaca35c2a328d70a8146b829f0152c00e780d619039d6c5a0a7026998839b0c1a440e68057dc03990b9f9a0e0b38500e305c39252780a4418af7c381010dc20e24ecef003ae) (_V 23 0x21f3660e1830b67f502ac9fd40aac0529003a9014a400ea09fd42a527f50a913fa82a30212090e7c1fc20039e07c4c10e740a287039c39e64c0e6d22766039a083ca00e6516f67038204d40a505a4b28392a4900a44941ce838113952d0e00058d9a004ae)))) (_E (_v 14) (-1) (_V 3 0x1170110102e) (_J 29 (_E (_v 15) (-1) (_V 3 0x1190109022f) (_V 17 0x581550e182bf0f8385042da35c0ab00d237039e061fb70e7762d029c134cc40e6c60d22039a019c0a5022c9603920145240e40489e2c381a35c0a3c1abc10380057dc00ebdd9de003ae)) (_J 29 (_V 17 0x5a8910e19ed9c284022d51ae0ab00691b839e03813b0e75b16829c09a6620e6c30691039a015f700e642e7e68382ce1403ddc50e4b284418af7c381010dc20e24ecef003ae) (_V 17 0xde7b70e1814b730cc2ac041b130e780c773039d010ee10e70607fd439b1e41aa0e680dba603991c18330e08080c2940adeee0e4bd3542900fab610e05ed9c28f0809f90e025055803ae))))) (_E (_v 14) (-1) (_V 3 0x1170110102e) (_E (_v 7) (-1) (_V 4 0x10401030107022f) (_J 44 (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 11) (-1) (_V 23 0x17e57438602eb610e14054b00383022d51ae0ab146b82ab28d70a8ca35c2a051ae0a7db16829c09a6620e6c30691039a0ce2ca0e0b3851439029005db130e0546b828f0f7a9c0e380f7a9c38b0357820e007bd4e03b102bee00ec0ecef003ae) (_E (_v 23) (-1) (_J 29 (_V 6 0x128011f011e011d01020232) (_J 29 (_V 3 0x11e011d0102) (_J 21 (_V 21 0xa9600a0c04b4a35c2a904c40d0ea013103439f0a72ee0e7abee029d362d0a70134cc439b060d220e6abee029904f1990e081e0de43956714651105ea380e045a891038d05a8910e28b512203b11d9de00eb824d9b03b2) (_V 23 0x21f3660e1830b67f502ac9fd40aac0529003a9014a400ea09fd42a527f50a913fa82a30212090e7c1f130439d028a1c0e70e7993039b489d980e6820f28039945bd9c0e081fc20039504d40a503a89283920895100e44941ce838113952d0e00058d9a004ae)))) (_J 21 (_V 18 0x8dd10386013a090e1404b4a35c2a9362d0a70134cc439b060d220e680d6eec3820131880e559c5194440ecbd0381a9600a200531c0380015f700ec0054b003af1d9de00eb946b82b2) (_V 17 0xafdb038629b90a1404b4a35c2a9362d0a70134cc439b060d220e6815f16c382a9600a559c5004c620392a9c50a440cab3038101d4980e00057dc03b01d9de00eb946b82b2))))) (_E (_v 15) (-1) (_V 3 0x11901090230) (_J 21 (_V 18 0x2601b0e1afe10285012d28d70ab0d8b429c04d3310e6c18348839a03ff170e0805697c395671451490a400e287438128d70a3f48dc2880123990e00057dc03b001a46e0ebc7677803ae) (_J 29 (_V 17 0x581550e182bf0f8385042da35c0ab0187edc39dd8b40a704d331039b1834880e680d2370395019c0a5015a5f03920203b80e44489e2c381a35c0a3c1abc10380057dc00ec1d9de003ae) (_J 29 (_V 3 0x11e011d0102) (_V 17 0xde7b70e1814b730cc2ac031dcc0e74043b8439c181ff50e6c7906a839a036e980e647060cc382041b130e54080c29406c3db0e480c98f83910fab610e05ed9c28f0809f90e025055803ae))))))))) (_J 30 (_J 44 (_E (_v 14) (-1) (_V 3 0x1170110102e) (_J 29 (_J 19 (_E (_v 0) 0 (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 23) (-1) (_V 5 0x128011f011d012f0231) (_V 17 0x581550e182e8b48385042da35c0aa40a960039e057c5b0e7762d029c134cc40e6c60d22039a019c0a501da1a039201940a44489e2c3810752600e01d9de003ae0146b80ec415f7003b0))) (_V 19 0x76868384012d28d70aa4a35c2a828d70a7ea58029e10151b0e74d8b429c04d3310e6c18348839aafb80a659c501605543930b52590e4017a8e038105a95f0e3c19645c389092f3a0ebc7677803ae)) (_V 21 0x581550e182e8b48385042da35c0ab28d702ab51ae0a8d46b82a0a35c0a7c0a960039ed8b40a704d331039b1834880e680afb80399019c0a5033930c3af07ba160e4e93c029112278b0e04086e103890dc5be0e01d9de003ae)) (_J 29 (_V 21 0x16a57c386535e0a1008b546b82ac51ae0aaca35c2a328d70a8146b829f0152c00e780d64c839d6c5a0a7026998839b0c1a440e68057dc03990ba2d20e0b38500e26b439252780a4418ac44381010dc20e24ecef003ae) (_V 23 0xb52be0e1810b4d0d02ac34340aadbca02a96f280aa034342a50d0d0a9068682a3b0690a7c0a960039e0297b90e7762d029c134cc40e6c60d22039a02bee00e645d1690382019c0a501e0a0839235c80a443158883810687dd0e01d9de003ae)))) (_E (_v 14) (-1) (_V 3 0x1170110102e) (_J 29 (_E (_v 15) (-1) (_V 3 0x1190109022f) (_V 17 0x581550e182bfdd8385042da35c0ab00d237039e061fb70e7762d029c134cc40e6c60d22039a019c0a5022bc803920145240e40489e2c381a35c0a3c1abc10380057dc00ebdd9de003ae)) (_J 29 (_V 17 0x5a95f0e19f0d4284022d51ae0ab00691b839e0382090e75b16829c09a6620e6c30691039a015f700e642e8b48382ce1403db5b0e4b284418ac44381010dc20e24ecef003ae) (_V 17 0xde9530e1814b730cc2ac041b130e780c7a6839d010ee10e70607fd439b1e41aa0e680dba603991c1ea30e08080c2940adae80e4bd9c42900fa9c50e05f0d428f080ac70e025055803ae))))) (_E (_v 14) (-1) (_V 3 0x1170110102e) (_E (_v 7) (-1) (_V 4 0x10401030107022f) (_J 44 (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 11) (-1) (_V 23 0x17e57438602eb610e14054b00383022d51ae0ab146b82ab28d70a8ca35c2a051ae0a7db16829c09a6620e6c30691039a0ce2ca0e0b3851439029005db130e0546b828f0f742c0e380f742c38b0357820e007ba1603b102bee00ec0ecef003ae) (_E (_v 23) (-1) (_J 29 (_V 6 0x128011f011e011d01020232) (_J 29 (_V 3 0x11e011d0102) (_J 21 (_V 21 0x2a580283012d28d70aa41310343a804c40d0e7c29cbb839eafb80a74d8b429c04d3310e6c18348839aafb80a6413c6643820783790e55944417a8e038116a2440e34067028c05a8f80e28b51f003b11d9de00eb824d9b03b2) (_V 23 0xb52be0e1810b4d0d02ac34340aadbca02a96f280aa034342a50d0d0a9068682a3b0690a7c0a5ee439dd8b40a704d331039b1834880e680afb803991745a40e080a9600395019c0a5013740839202db480e443158883810687dd0e01d9de003ae)))) (_J 21 (_V 18 0x8e04838601393b0e1404b4a35c2a9362d0a70134cc439b060d220e680d7bcc3820130ba0e559c5194440ec898381a9600a200534f8380015f700ec0054b003af1d9de00eb946b82b2) (_V 17 0xafdb03862a870a1404b4a35c2a9362d0a70134cc439b060d220e6815f16c382a9600a559c5004c2e8392a9c50a440cab3038101d4980e00057dc03b01d9de00eb946b82b2))))) (_E (_v 15) (-1) (_V 3 0x11901090230) (_J 21 (_V 18 0x260e90e1afad8285012d28d70ab0d8b429c04d3310e6c18348839a04024f0e08056644395671451490a400e253c38128d70a3f48dc2880124670e00057dc03b001a46e0ebc7677803ae) (_J 29 (_V 17 0x581550e182bfdd8385042da35c0ab0187edc39dd8b40a704d331039b1834880e680d2370395019c0a501599103920203b80e44489e2c381a35c0a3c1abc10380057dc00ec1d9de003ae) (_J 29 (_V 3 0x11e011d0102) (_V 17 0xde9530e1814b730cc2ac031e9a0e74043b8439c181ff50e6c7906a839a036e980e64707a8c382041b130e54080c29406bfd50e480c92883910fa9c50e05f0d428f080ac70e025055803ae)))))))))) (_J 20 (_J 30 (_J 44 (_E (_v 14) (-1) (_V 3 0x1170110102e) (_J 29 (_J 19 (_E (_v 0) 0 (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 23) (-1) (_V 5 0x128011f011d012f0231) (_V 17 0x581550e182e7e68385042da35c0aa40a960039e057c5b0e7762d029c134cc40e6c60d22039a019c0a501dae8039201940a44489e2c3810752600e01d9de003ae0146b80ec415f7003b0))) (_V 19 0x95e610e1008b546b82a951ae0aa146b829f0152c00e78535de039d6c5a0a7026998839b0c1a440e68057dc0399ce140b02aa0e4f28442f51c038105a8910e3c057dc0389125e740ebcecef003ae)) (_V 21 0x581550e1810b68d702aca35c0aad46b82a351ae0a828d7029f02a5800e78621e5439dd8b40a704d331039b1834880e680afb80399019c0a5036346c393a4f00a44489e2c38105cfcd0e3c086e103891968900e01d9de003ae)) (_J 29 (_V 21 0x16a24438652900a1008b546b82ac51ae0aaca35c2a328d70a8146b829f0152c00e780d619039d6c5a0a7026998839b0c1a440e68057dc03990b9f9a0e0b38500e305c39252780a4418af7c381010dc20e24ecef003ae) (_V 23 0x21f3660e1830b67f502ac9fd40aac0529003a9014a400ea09fd42a527f50a913fa82a30212090e7c1fc20039e07c4c10e740a287039c39e64c0e6d22766039a083ca00e6516f67038204d40a505a4b28392a4900a44941ce838113952d0e00058d9a004ae)))) (_E (_v 14) (-1) (_V 3 0x1170110102e) (_J 29 (_E (_v 15) (-1) (_V 3 0x1190109022f) (_E (_v 23) (-1) (_V 18 0x1605543860d3b6d0e1010b68d702a91a5d9a0ea069766839f02a5800e78cb94bc39dd8b40a704d331039b1834880e68067029401940a44489e2c38105cfcd0e3c15f7003af7677800eb8cdd1f03b0) (_V 17 0x581550e182e7e68385042da35c0aa40a960039e057c5b0e7762d029c134cc40e6c60d22039a019c0a501dae8039201940a44489e2c3810752600e0015f7003af7677800eb8051ae03b0))) (_J 29 (_V 17 0x5a8910e19ed9c284022d51ae0ab00691b839e03813b0e75b16829c09a6620e6c30691039a015f700e642e7e68382ce1403ddc50e4b284418af7c381010dc20e24ecef003ae) (_V 19 0xb51220e1810b49fd42ac7b670aa5ed9c2a87b670a7c0b35d439e0296eb0e7762d029c134cc40e6c60d22039a02bee00e645cfcd0382019c0a501eee2839201940a44315ef838106870f0e01d9de003ae))))) (_E (_v 14) (-1) (_V 3 0x1170110102e) (_E (_v 7) (-1) (_V 4 0x10401030107022f) (_J 44 (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 11) (-1) (_V 23 0x1485ca0e180fe100383062df50a0ab3d4282ab7a850a8dea142a0f50a0a7c05143839c1cf3260e6c913b3039af50a0a64c43ca8382026a0a53dda02910ef7860e04120f1c38f407ef00e38407ef038b0d95430e0203f7803b106528c0ec2c6cd003ae) (_E (_v 23) (-1) (_J 29 (_V 6 0x128011f011e011d01020232) (_J 29 (_V 3 0x11e011d0102) (_J 21 (_V 21 0xa9600a0c04b4a35c2a904c40d0ea013103439f0a72ee0e7abee029d362d0a70134cc439b060d220e6abee029904f1990e081e0de43956714651105ea380e045a891038d05a8910e28b512203b11d9de00eb824d9b03b2) (_V 23 0x21f3660e1830b67f502ac9fd40aac0529003a9014a400ea09fd42a527f50a913fa82a30212090e7c1f130439d028a1c0e70e7993039b489d980e6820f28039945bd9c0e081fc20039504d40a503a89283920895100e44941ce838113952d0e00058d9a004ae)))) (_J 21 (_V 18 0x8dd10386013a090e1404b4a35c2a9362d0a70134cc439b060d220e680d6eec3820131880e559c5194440ecbd0381a9600a200531c0380015f700ec0054b003af1d9de00eb946b82b2) (_V 17 0xafdb038629b90a1404b4a35c2a9362d0a70134cc439b060d220e6815f16c382a9600a559c5004c620392a9c50a440cab3038101d4980e00057dc03b01d9de00eb946b82b2))))) (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 11) (-1) (_V 19 0xa6bbc0e1809da94383032d7a850ab28a1c29c0e79930e6c489d9839a7a850a6464abc438201350a5004bc2910752ec0e040a9ff438f24b6fc0e3824b6fc38b0730bb0e000ca5183b058d9a00eb925b7e03b1) (_E (_v 23) (-1) (_J 21 (_V 21 0xd2370a0c04b4a35c2ac053e920ea014fa4839f0b90cf0e78d8b429c04d3310e6c18348839a28d70a64183de838207d5270e559c51944417a8e038116a2440e3416a24438a010dc20ec07677803ae0a7d240ec8b512203b1) (_V 19 0x16a244386022d51ae0ab1ed9c2a87b670a7db16829c09a6620e6c30691039a51ae0a642e7e6838201a46e0e5738500ad2f839201a5380e4418af7c381028a6d0e00086e103b03b3bc00ebbdb382b2)) (_J 21 (_V 18 0x8dd10386013a090e1404b4a35c2a9362d0a70134cc439b060d220e680d6eec3820131880e559c5194440ecbd0381a9600a200531c0380015f700ec0054b003af1d9de00eb946b82b2) (_V 17 0xafdb038629b90a1404b4a35c2a9362d0a70134cc439b060d220e6815f16c382a9600a559c5004c620392a9c50a440cab3038101d4980e00057dc03b01d9de00eb946b82b2))))))))) (_J 30 (_J 44 (_E (_v 14) (-1) (_V 3 0x1170110102e) (_J 29 (_J 19 (_E (_v 0) 0 (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 23) (-1) (_V 5 0x128011f011d012f0231) (_V 17 0x581550e182e8b48385042da35c0aa40a960039e057c5b0e7762d029c134cc40e6c60d22039a019c0a501da1a039201940a44489e2c3810752600e01d9de003ae0146b80ec415f7003b0))) (_V 19 0x95d930e1008b546b82a951ae0aa146b829f0152c00e78535de039d6c5a0a7026998839b0c1a440e68057dc0399ce140b02aa0e4f28442f51c038105a95f0e3c057dc0389125e740ebcecef003ae)) (_V 21 0x581550e1810b68d702aca35c0aad46b82a351ae0a828d7029f02a5800e7b62d029c134cc40e6c60d22039a02bee00e6406702941887950ebc362dfc393a4f00a44489e2c38105d1690e3c086e103891968900e01d9de003ae)) (_J 29 (_V 21 0x16a57c386535e0a1008b546b82ac51ae0aaca35c2a328d70a8146b829f0152c00e780d64c839d6c5a0a7026998839b0c1a440e68057dc03990ba2d20e0b38500e26b439252780a4418ac44381010dc20e24ecef003ae) (_V 23 0xb52be0e1810b4d0d02ac34340aadbca02a96f280aa034342a50d0d0a9068682a3b0690a7c0a960039e0297b90e7762d029c134cc40e6c60d22039a02bee00e645d1690382019c0a501e0a0839235c80a443158883810687dd0e01d9de003ae)))) (_E (_v 14) (-1) (_V 3 0x1170110102e) (_J 29 (_E (_v 15) (-1) (_V 3 0x1190109022f) (_E (_v 23) (-1) (_V 18 0x1605543860d39d10e1010b68d702a91a5d9a0ea069766839f02a5800e78cb94bc39dd8b40a704d331039b1834880e68067029401940a44489e2c38105d1690e3c15f7003af7677800eb8cdd1f03b0) (_V 17 0x581550e182e8b48385042da35c0aa40a960039e057c5b0e7762d029c134cc40e6c60d22039a019c0a501da1a039201940a44489e2c3810752600e0015f7003af7677800eb8051ae03b0))) (_J 29 (_V 17 0x5a95f0e19f0d4284022d51ae0ab00691b839e0382090e75b16829c09a6620e6c30691039a015f700e642e8b48382ce1403db5b0e4b284418ac44381010dc20e24ecef003ae) (_V 19 0xb52be0e1810b49c9c2ac7c350aa5f0d42a87c350a7c0b329c39e0297b90e7762d029c134cc40e6c60d22039a02bee00e645d1690382019c0a501edad839201940a443158883810687dd0e01d9de003ae))))) (_E (_v 14) (-1) (_V 3 0x1170110102e) (_E (_v 7) (-1) (_V 4 0x10401030107022f) (_J 44 (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 11) (-1) (_V 23 0x1485ca0e180fe100383062df50a0ab3d4282ab7a850a8dea142a0f50a0a7c05143839c1cf3260e6c913b3039af50a0a64c43ca8382026a0a53dda02910ef7860e04120f1c38f406ba00e38406ba038b0d95430e02035d003b106528c0ec2c6cd003ae) (_E (_v 23) (-1) (_J 29 (_V 6 0x128011f011e011d01020232) (_J 29 (_V 3 0x11e011d0102) (_J 21 (_V 21 0x2a580283012d28d70aa41310343a804c40d0e7c29cbb839eafb80a74d8b429c04d3310e6c18348839aafb80a6413c6643820783790e55944417a8e038116a2440e34067028c05a8f80e28b51f003b11d9de00eb824d9b03b2) (_V 23 0xb52be0e1810b4d0d02ac34340aadbca02a96f280aa034342a50d0d0a9068682a3b0690a7c0a5ee439dd8b40a704d331039b1834880e680afb803991745a40e080a9600395019c0a5013740839202db480e443158883810687dd0e01d9de003ae)))) (_J 21 (_V 18 0x8e04838601393b0e1404b4a35c2a9362d0a70134cc439b060d220e680d7bcc3820130ba0e559c5194440ec898381a9600a200534f8380015f700ec0054b003af1d9de00eb946b82b2) (_V 17 0xafdb03862a870a1404b4a35c2a9362d0a70134cc439b060d220e6815f16c382a9600a559c5004c2e8392a9c50a440cab3038101d4980e00057dc03b01d9de00eb946b82b2))))) (_E (_v 15) (-1) (_V 3 0x11901090230) (_E (_v 11) (-1) (_V 19 0xa6bbc0e1809da94383032d7a850ab28a1c29c0e79930e6c489d9839a7a850a6464abc438201350a5004bc2910752ec0e040a9ff438f24ad540e3824ad5438b0730bb0e000ca5183b058d9a00eb9256aa03b1) (_E (_v 23) (-1) (_J 21 (_V 21 0x348dc283012d28d70ab014fa483a8053e920e7c2e433c39e362d0a70134cc439b060d220e68a35c299060f7a0e081f549c395651105ea380e045a891038d019c0a3016a3e038a010dc20ec07677803ae0a7d240ec8b51f003b1) (_V 19 0x16a57c386022d51ae0ab1f0d42a87c350a7db16829c09a6620e6c30691039a51ae0a642e8b4838201a46e0e5738500acc8839201a5380e4418ac4438102899f0e00086e103b03b3bc00ebbe1a82b2)) (_J 21 (_V 18 0x8e04838601393b0e1404b4a35c2a9362d0a70134cc439b060d220e680d7bcc3820130ba0e559c5194440ec898381a9600a200534f8380015f700ec0054b003af1d9de00eb946b82b2) (_V 17 0xafdb03862a870a1404b4a35c2a9362d0a70134cc439b060d220e6815f16c382a9600a559c5004c2e8392a9c50a440cab3038101d4980e00057dc03b01d9de00eb946b82b2))))))))))) 46 ⟨⟨⟨⟨⟨rr0,⟨rr2,rr3⟩⟩,⟨rr6,⟨rr7,rr8⟩⟩⟩,⟨⟨rr9,⟨rr10.1,rr10.2⟩⟩,⟨rr11,⟨rr14.1,rr14.2⟩⟩⟩⟩,⟨⟨⟨rr16,⟨rr17.1,rr17.2⟩⟩,⟨rr18,⟨rr20.1,rr20.2⟩⟩⟩,⟨⟨rr21,⟨rr23,rr25⟩⟩,⟨⟨rr28,rr30.1⟩,⟨rr30.2,rr31.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr31.2,⟨rr32,rr33⟩⟩,⟨rr35,⟨rr36,rr37⟩⟩⟩,⟨⟨rr38,⟨rr39,rr40⟩⟩,⟨⟨rr41.1,rr41.2⟩,⟨rr43,rr44.1⟩⟩⟩⟩,⟨⟨⟨rr44.2,⟨rr45.1,rr45.2.1⟩⟩,⟨rr45.2.2,⟨rr46.1,rr46.2⟩⟩⟩,⟨⟨rr47,⟨rr49,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 13 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (b)) (_L (v)))) (_B 4 (_L (e)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (r)) (_B 8 (_L ((r-e)/2)) (_L (a)))) (_B 11 (_B 10 (_L (z)) (_L (u))) (_B 12 (_L (D)) (_L (u/2)))))) (_B 20 (_B 16 (_B 14 (_L (g)) (_B 15 (_L (g/8)) (_L (M)))) (_B 18 (_B 17 (_L (g/16)) (_L (a/2))) (_B 19 (_L (cr)) (_L (mark))))) (_B 23 (_B 21 (_L (out)) (_B 22 (_L (fer)) (_L ((r-fer)/2)))) (_B 25 (_B 24 (_L (sy)) (_L ((M-w)/2))) (_B 26 (_L (ch)) (_L ((r-fer)/2/2))))))) (_B 38 (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_v 1) (_v 0))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 7 (_L (_le (_v 3) (_n 1))) (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))))))) (_B 14 (_B 11 (_B 10 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_v 9))) (_B 13 (_L (_le (_m 4 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))) (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 4 (_v 10))))))) (_B 16 (_B 15 (_L (_le (_g (_n 1)) (_v 11))) (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11)))) (_B 17 (_L (_le (_m 2 (_v 12)) (_v 10))) (_B 18 (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1)))) (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_al (_le (_a (_m 2 (_v 5)) (_v 3)) (_a (_a (_v 6) (_m 2 (_v 13))) (_m 2 (_v 0)))) (_le (_a (_m 10 (_v 5)) (_m 4 (_v 3))) (_a (_a (_a (_m 8 (_v 6)) (_m 8 (_v 13))) (_m 10 (_v 0))) (_n 4))))))))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L (_le (_n 8) (_v 13))) (_L (_le (_m 8 (_v 14)) (_v 13)))) (_B 22 (_L (_le (_v 13) (_m 8 (_v 14)))) (_L (_le (_n 0) (_v 9))))) (_B 25 (_B 24 (_L (_le (_v 9) (_n 0))) (_L (_le (_v 2) (_v 3)))) (_B 26 (_L (_le (_v 13) (_v 6))) (_B 27 (_L (_al (_le (_m 2 (_v 13)) (_a (_v 5) (_v 6))) (_le (_s (_m 2 (_v 13)) (_v 0)) (_v 6)))) (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_bo (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6))) (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5))))))))) (_B 33 (_B 30 (_B 29 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_bo (_le (_n 1) (_v 8)) (_le (_n 2) (_v 15)))))) (_L (_le (_m 16 (_v 16)) (_v 13)))) (_B 31 (_L (_le (_v 13) (_a (_m 16 (_v 16)) (_n 8)))) (_B 32 (_L (_le (_m 2 (_v 17)) (_v 8))) (_L (_le (_v 8) (_a (_m 2 (_v 17)) (_n 1))))))) (_B 35 (_B 34 (_L (_le (_n 0) (_v 18))) (_L (_le (_n 0) (_v 19)))) (_B 36 (_L (_le (_n 0) (_v 20))) (_B 37 (_L (_le (_v 0) (_v 3))) (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 6) (_n 7)) (_le (_v 5) (_a (_a (_v 6) (_n 4)) (_v 0))))))))))))) (_B 57 (_B 47 (_B 42 (_B 40 (_B 39 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 2)) (_le (_n 1) (_v 18))))))) (_L (_le (_n 0) (_a (_v 15) (_v 0))))) (_B 41 (_L (_le (_n 0) (_a (_v 21) (_v 0)))) (_L (_le (_v 21) (_v 6))))) (_B 44 (_B 43 (_L (_le (_a (_v 21) (_m 2 (_v 22))) (_v 6))) (_L (_le (_v 6) (_a (_v 21) (_m 2 (_v 22)))))) (_B 45 (_L (_le (_n 0) (_v 23))) (_B 46 (_L (_le (_v 23) (_n 1))) (_L (_le (_a (_v 8) (_v 15)) (_a (_m 2 (_v 21)) (_v 23)))))))) (_B 52 (_B 49 (_B 48 (_L (_le (_a (_m 2 (_v 21)) (_v 23)) (_a (_v 8) (_v 15)))) (_L (_le (_m 2 (_v 24)) (_s (_v 15) (_v 5))))) (_B 50 (_L (_le (_s (_v 15) (_v 5)) (_a (_m 2 (_v 24)) (_n 1)))) (_B 51 (_L (_le (_a (_v 5) (_m 2 (_v 24))) (_v 25))) (_L (_le (_m 2 (_v 26)) (_v 22)))))) (_B 54 (_B 53 (_L (_le (_v 22) (_a (_m 2 (_v 26)) (_n 1)))) (_L (_al (_le (_a (_s (_s (_a (_a (_v 15) (_v 5)) (_v 21)) (_v 8)) (_v 13)) (_m 2 (_v 26))) (_v 25)) (_le (_s (_s (_m 2 (_v 6)) (_v 3)) (_v 8)) (_v 25))))) (_B 55 (_L (_al (_le (_n 1) (_v 3)) (_al (_le (_n 1) (_v 0)) (_al (_le (_v 8) (_n 1)) (_al (_le (_n 3) (_v 8)) (_le (_n 2) (_v 15))))))) (_B 56 (_L (_al (_le (_v 6) (_n 2)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 8)) (_al (_bo (_le (_n 1) (_v 0)) (_le (_v 8) (_n 0))) (_le (_n 2) (_v 15))))))) (_L (_al (_le (_v 6) (_n 2)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 1) (_v 8)) (_al (_le (_n 1) (_v 0)) (_le (_n 3) (_v 15)))))))))))) (_B 66 (_B 61 (_B 59 (_B 58 (_L (_al (_le (_v 6) (_v 21)) (_al (_le (_n 1) (_v 3)) (_al (_le (_m 2 (_v 13)) (_v 6)) (_le (_v 23) (_n 0)))))) (_L (_al (_le (_v 6) (_v 21)) (_al (_le (_v 3) (_n 0)) (_al (_le (_s (_a (_m 2 (_v 13)) (_v 0)) (_n 1)) (_v 6)) (_le (_n 1) (_v 23))))))) (_B 60 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 (_v 0))) (_m (-387640) (_v 1))) (_m (-360789) (_v 2))) (_m 370936 (_v 4))) (_m 121473 (_v 6))) (_m (-43360) (_v 3))) (_m (-312004) (_v 5))) (_m (-101) (_v 13))) (_m 44984 (_m 2 (_v 17)))) (_m 103 (_m 4 (_v 11)))) (_m 121310 (_m 16 (_v 16)))) (_m 396578 (_v 18))) (_m 316209 (_v 19))) (_m 13869 (_v 20))) (_m 10455 (_v 25))) (_n 0))) (_L _0))) (_B 63 (_B 62 (_L _0) (_L _0)) (_B 64 (_L _0) (_B 65 (_L _0) (_L _0))))) (_B 71 (_B 68 (_B 67 (_L _0) (_L _0)) (_B 69 (_L _0) (_B 70 (_L _0) (_L _0)))) (_B 73 (_B 72 (_L _0) (_L _0)) (_B 74 (_L _0) (_B 75 (_L _0) (_L _0)))))))) (_E (_v 14) 1 (_E (_v 7) 3 (_V 5 0x106011901130108023d) (_E (_v 3) 0 (_E (_v 10) 2 (_J 53 (_J 26 (_E (_v 17) (-1) (_V 3 0x120010a0240) (_E (_v 24) (-5) (_J 27 (_J 57 (_V 21 0x2d47c0e1c04ec057dc03b928d70ac805d2003b1afb80abebee02acc4c80a9d3e802a4362d0a8c134cc43a2060d220e86bee02a001d9de0e7817426c3830339f10e6c0765e43930315bc0e08067028e0297520f07e4002be) (_J 57 (_Z 62 57) (_J 57 (_V 21 0x5a8f80e1c08ed4bdc2b951ae0ad546b82b428d70aaca35c2a851ae0a9db1682a309a6620e883069103a151ae0a800ecef039e0ba1360e0c0e2b8839b0407320e4c18ade038203380a380d632c380021b840f00054b003be) (_E (_v 7) 4 (_V 8 0x13101270224011b01080241033e0242) (_V 23 0xb51f00e1c10eca35c2b9a35c0ad68d702b428d70ab946b82abcc330a9f62d02a3134cc40e8860d2203a17a850a801d9de039e17426c0e0c1c571039b06c2880e4c315bc038206700a3a97b828906da6d0e001222d83c001ff920ef8052f703c2))))) (_J 57 (_V 23 0x6d3350e1c04ec2b99c83b928d70ac815cce43b10573390ebc15cce43ac0537560e90d8b42a304d3310e881834883a1afb80a8007677839e15cb7f0e0c130e043c20b607b0e4c067028e07fd720e341ff5c838be8fd0a042a53103c11ff5c80efc1782d83be) (_J 57 (_Z 62 57) (_J 57 (_V 24 0x33b44c387043b06c9c70ee68d702b5a35c0ad0a35c2ae28d70ab546b82abcc330a9f62d02a3134cc40e8860d2203a102bee00e801d9de039e1daef80e0c09116c39b0fcd600e4c2aef3438206700a380cd91838d0336460e2c2ae7ac3800cd9180efc0a96003be) (_E (_v 22) 3 (_J 54 (_Z 62 54) (_J 54 (_V 3 0x1360124013e) (_J 54 (_V 10 0x2360131012f012c022b011b0319011302410443) (_J 54 (_E (_v 7) 4 (_V 13 0x10703360324040303420613020d020b05080101083f083e0a44) (_E (_v 17) 2 (_V 14 0x1310305012f012c022b0220011b021503090241103c044506440443) (_V 25 0xa94930e1c0cedea142b57a850ad1ea142af7a850ab005be3c3aba2870a8c39e64c3a21227660e8416366839e19ce4d0e0fd4282c206fbfa0e4c1ca85438204d40a3810b8f838d042e3e0e2c076f2838906df0d0e0042e3e03bf20560af81079403c503b7940f100992643c3))) (_E (_v 7) 4 (_V 13 0x1070336033103240403020d020b020801010641083f053e0444) (_E (_v 17) 2 (_V 14 0x1310305012f012c022b0220011b021503090241103c044506440443) (_V 25 0x2986190e1c30edea142b90264990ed807a8503b501ea140ed1ea142aef50a0aac0a28703a339e64c0e892276603a11636680e799021a0383016f8f0f085c9ad83931d74870e084d4028e0f20920e343c824838b06a2f50e247452683803c82480efc05362c3be1079400f143517a83c4))))))) (_V 24 0xb51f0387013b028a390ee4a35c2b528d70ad0052ea43b1028a390eb813ae6c3aa03feb90e9d3e802a4362d0a8c134cc43a2060d220e86bee02a001d9de0e7817426c38303111a0e6c11c6483950315bc0e08067028e0297520f07e4002be238c900ef02800343c3)))))) (_E (_v 26) 1 (_J 27 (_V 22 0x16a3e0387023b51ae0ad407a8503b451ae0abd46b82acf50a0aadb1682a309a6620e883069103a1a35c0a800ecef039e0ba1360e0c1069dc39b8f950a681201b8393062b780e080ce028e0343bb0e0005e0a03c00152c00ef80cc3303c2) (_E (_v 10) 1 (_V 24 0x2a524c387033b7a850ad40b7c783b47a850abdea142ac016f8f0eae8a1c2a30e79930e88489d983a1058d9a0e78673934383f50a0b0c076f2839908d7c40e4c1ca85438204d40a3810b8f838d042e3e0e2c1b7c34380041e500f0007f0803be10b8f80f101324c83c2) (_J 57 (_E (_v 12) 0 (_V 3 0x11102450144) (_E (_v 24) 0 (_V 24 0x1b4cd4387013b0ae6720ee4a35c2b20573390ec415cce43af0573390eb014dd583a4362d0a8c134cc43a2060d220e86bee02a001d9de0e78572dfc38304c3810f0c2d81ec393019c0a3c1ff5c838d07fd720e2fa3f42811ff7640efc1782d83be0a94c40f180ce02c5) (_E (_v 26) (-1) (_V 4 0x234012b01290447) (_E (_v 4) 5 (_V 11 0x10703240403011901170113010c0101033e03480444) (_V 24 0x57ff0387013b28d70ae4a35c2b528d70ac0d8b42a304d3310e881834883a1afb80a8007677839e86e10a6c0594298a2e00a4c1228f0382019c0a3c0a28e438d028a390e2c1a60643800a2a800efeab142be0573390f2146b82c751ae0b180ce02c5))))) (_J 57 (_Z 62 57) (_J 57 (_V 20 0xcc43c387013b01d1130ee4a35c2b2362d0a8c134cc43a2060d220e86bee02a001d9de0e781d0b9c383afb80a6c1070bc39302b9290e08067028eb9260a36e49828b02f5f30e0146b82c102e4980efea5802be) (_E (_v 17) 0 (_V 25 0x13b28d70ad7d4282b428d70abca35c2ac7a850aacd8b42a304d3310e881834883a10a94930e8007677839e0a42e50e6c49038c3990581550e6016a3e039794450a5417a8e0382019c0a3816a3e038c0958110e0018aad43be04a2280ef04f26d83c516a3e00f100661983c2) (_E (_v 22) 2 (_E (_v 12) 0 (_V 3 0x11102470144) (_E (_v 24) (-4) (_V 26 0x1b4cd4387013b28d70ad4a35c2b4054a620ec415cce43af0573390eb02c3d243ab0537560e90d8b42a304d3310e881834883a1afb80a8007677839e15cb7f0e0c13b1603c30b89520e4c067028f07fd720e341ff5c838be8fd0a047fdd903bf05e0b60ef82a53103c803380b1c57d6ec3c6) (_E (_v 26) 0 (_E (_v 24) (-2) (_V 26 0x1b4cd4387013b28d70ad4587a483b4054a620ec415cce43af0573390eb02c3d243ab0537560e90d8b42a304d3310e881834883a1afb80a8007677839e15cb7f0e0c13b1603c30b89520e4c067028f07fd720e341ff5c838be8fd0a047fdd903bf05e0b60ef82a53103ca2beb760f240ce02c7) (_E (_v 4) 5 (_V 11 0x10703240403011901170113010c0101033e034b0444) (_V 26 0x155c64387043b28d70ae68d702b5a35c0ad330cc2b028d70ab946b82abd8b40a8c4d33103a21834880e840afb803a00767780e7809116c39ba8f00a6008e7483931251c70e0819c028f0a000d0e3428003438b1ab2120e00a01a903bf034e700ef857d6ec3cb0198660f2833802c7))) (_E (_v 4) 5 (_V 11 0x10703240403011901170113010c0101033e034a0444) (_V 25 0x297210e1c08eca35c2b951ae0ad5ea142b028d70ab9b1682a309a6620e883069103a1015f700e800ecef039e0136990e6e9898298f4120a4c24f53c38203380a3c13ae6c38d04eb9b0e2c36078038013b1a40efc07e3983be0b0f490f2a8d702c9f50a0b2019c02c7))))) (_V 26 0x8ec290b943b951ae0ad546b82b40a94930ec0290b943ae14341c0ea9b1682a309a6620e883069103a103b3bc0e7827c4dc39b04c40d0e642c0aa83980b51f00e5c2ef4743950bd4700e080ce028e0b51f00e304ac0883801529260f043155a83be5de8e80ef0a2e7983c602bee00f14b51f003c4)))))))) (_J 57 (_V 4 0x1390233012a0442) (_J 57 (_Z 62 57) (_J 57 (_V 19 0xa42e50e1c0cec0812843b97a850aca8a1c2a30e79930e88489d983a1058d9a0e78621e543830995ad0e4c1def0c38204d40a380e2b8838d038ae20e2c1e09a4380f50a0b041079403c00e2b880efc07f0803be) (_J 27 (_V 23 0x2d47c0e1c04eca35c2b928d70ad546b82b313c70ac0a35c2ae28d70aa8f79c2a7362d0a8c134cc43a2060d220e8407677839e05d09b0e0c06c6a839b01b0a20e4c0c56f0382019c0a3806fe20380278e0b04057dc03c0a9600afbd4282c2) (_V 23 0x5a8f80e1c08ec0715c43b951ae0ad419c9a03b302171f0ec00715c43ae0339340ea9b1682a309a6620e883069103a103b3bc0e782e84d83830173c30e6c07be4439902694f0e4c18ade038203380a381d78c8380042e3e0f040afb803c00152c00ef83620b03c2)))))))) (_V 23 0x1485ca0e1c18efd4282b5f50a0ad1ea142ab7a850aa3d4282a701450e0e8c73cc983a2244ecc0e841079403a00b1b340e78c43ca83830483c70e684cad683930ef7860e0826a028e0715c40e341c571038b0329460e282445f03801c57100efc0fe1003be)) (_J 27 (_V 17 0x2d47c0e1c04eca35c2b5362d0a8c134cc43a2060d220e86bee02a001d9de0e7817426c38301ee480e6cf79c2990217600e4c0c56f0382019c0a3a1b8428a01c0d10e0348dc2be) (_E (_v 17) (-1) (_V 3 0x120010a0241) (_E (_v 10) 1 (_V 19 0xa94930e1c0cedea142b5a2870a8c39e64c3a21227660e8416366839e19ce4d0e0dea142c001dbca0e642174fc393072a150e08135028e042e3e0e3410b8f838b06df0d0e001079403c10276a50ef842e3e03c2) (_E (_v 12) 0 (_V 3 0x11102430142) (_E (_v 4) 5 (_V 11 0x10703240403011901170113010c0101033e03440442) (_V 20 0x6234c387013b28d70ad4d8b42a304d3310e881834883a1afb80a8007677839ea1f70a0e1b8429bcbb70a4c118594382019c0a3c0acc4038d02b3100e2c1919ac3800acddc0eff48dc2be054a620f100ce02c3))))))) (_J 53 (_J 27 (_V 23 0x556010e1c08ed46b82b551ae0ad0a35c2ab28d70aa146b82a76c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e782955683830483c70e6e97b82970361440e4c19f9bc38203380a3a97b828c010dc20e280c17503800297b80efc054b003be) (_J 57 (_J 37 (_Z 19 37) (_J 37 (_V 3 0x1250115083c) (_J 37 (_V 3 0x12501190113) (_V 24 0xc4698387023bcc330ae546b82b551ae0ad146b82af51ae0ab0a35c2ab0a94c40e95b1682a309a6620e883069103a1015f700e800ecef039e0143ee0e0ef05029b052ea40e5c07a47039308c2ca0e080ce028e052ea40e3007e04838014ba900efc054b003be)))) (_J 57 (_Z 62 57) (_J 57 (_J 18 (_V 24 0x188d30387043ba35c0ad68d702b428d70ab8a35c2ad51ae0aaf30cc2a7d8b40a8c4d33103a21834880e840afb803a00767780e780a1f7038302445b0e6c2975203970239d20e4c461650382145d550e4819c028e0a5d480e300fc0903802975200efc0a96003be) (_J 18 (_V 24 0x14198c387043b0abd1f0ee68d702b5a35c0ad01d230038528d70ab8a35c2ad51ae0aaf30cc2a7d8b40a8c4d33103a21834880e840afb803a00767780e7809116c39b01ebc80e60325c6839712a27d0e082f682039206700a38325c6838c02d33b0e00c971a03bf) (_V 22 0x1c4cd80387283b3d753a0ee41986603b50661980ed00661983ae0198660eb40cc3303ab07f9fe0e9c21dc203a3c0ffa80e8bc835403a11b74c00e81282ac039ee898380e0c5aae3839b6aa1600e4ded958038204d1690e49018028e5b33d00e001cc5703be))) (_J 37 (_Z 19 37) (_J 37 (_V 3 0x1250115083c) (_J 37 (_V 3 0x12501190113) (_E (_v 7) 5 (_V 25 0x43b28d70ae68d702b5a35c0ad0a35c2ae51ae0aaf30cc2a726c7390e9408cca03a4d8b40a8c4d33103a21834880e840afb803a00767780e7809116c39b1605540e605a8f803970239d20e4c5ea38038206700a385a8f8038c06234c0e216a3e003bf2101480ef8311a603c1) (_E (_v 17) 5 (_V 26 0x10eca35c2b9a35c0ad68d702b42ec0520e14a35c2ae51ae0aaf30cc2a7d8b40a8c4d33103a21834880e84a618643a00767780e78a42e5039b1605540e605a8f803974b54a00e545ea38038206700a385a8f8038c476b260e249250443805a8f800efc096a94004bc4d8e720f0a3b59303c1) (_V 22 0x2d47c0387043b28d70ae68d702b5a35c0ad0a35c2ae51ae0aaf30cc2a70768bb0e9762d02a3134cc40e8860d2203a1278e0a801d9de039e17426c0e0d4bdc2c00768760e4c315bc038206700a381a1dd838002a5800ef814ba903c2)))))))))) (_J 27 (_V 19 0x296950e1c04eca35c2b5362d0a8c134cc43a2060d220e86bee02a001d9de0e781363fc38302a7fd0e6def3829701d9790e4c0d4e8c382019c0a39ef3828c86e10a28060ba838001ef380eff48dc2be) (_J 37 (_Z 19 37) (_J 37 (_V 3 0x1250115083c) (_J 37 (_V 3 0x12501190113) (_V 19 0x188d30e1c04eca35c2b5054a620e94d8b42a304d3310e881834883a1afb80a8007677839ea1f70a0e1b8429b0297520e5f2edc2930461650e08067028e0297520e33f0242800a5d480eff48dc2be))))))) (_E (_v 10) 2 (_J 53 (_J 58 (_J 27 (_V 23 0x5a8f80e1cce58286023bcc330ae946b82b551ae0ad146b82af51ae0ab0a35c2ab6c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e782e84d8383038ae20e6c0d8510393062b780e080ce028ebc140a28047ca838903d3500e0008f9503bd) (_J 38 (_Z 62 38) (_J 38 (_V 24 0x16a3e0387023bcc330ae946b82b551ae0ad146b82af51ae0ab0a35c2ab02cece0e99b1682a309a6620e883069103a1015f700e800ecef039e0ba1360e0c0e2b8839b03b4800e5418ade038203380a3820d3b8389075e320e001b88b83be1069dc0ef47690003bc) (_J 38 (_V 25 0x698920e1c08ef30cc2ba51ae0ad546b82b451ae0abd46b82ac28d70aac15fbf83a66c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e783d7e78383bc140a6c07a470393053bde0e080ce028e01df340e34077cd038b0386ec0e241df3403bf02342c0ef81c37603bd) (_J 38 (_V 25 0x698920e1c08ef30cc2ba51ae0ad546b82b451ae0abd46b82ac28d70aac3d7e783a66c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e7af05029b01e91c0e4c14ef7838203380a38077cd038d01df340e2c0e1bb0389057efe0e001df3403bf02342c0ef81c37603bd) (_V 25 0x698920e1c08ef30cc2ba51ae0ad546b82b451ae0abd46b82ac28d70aac3069103a66c5a0a8c2699883a2015f700e800ecef039e0f5f9e0e0ef05029b01e91c0e4c14ef7838203380a38077cd038d01df340e2c0e1bb0389057efe0e001df3403bf02342c0ef81c37603bd)))))) (_J 58 (_Z 62 58) (_J 58 (_J 55 (_V 4 0x13a013702130100) (_J 55 (_Z 62 55) (_J 55 (_V 24 0xa42e5038707f0800e1830ec241e383ba06cd110edc07a8503b501ea140ed1ea142ae7a850ab7d4282ab0264990e9c0a28703a339e64c0e892276603a1083ca00e8058d9a039e621e540e0c995ad03931def0c0e084d4028e0e2b880e3438ae2038b24ac990e00e2b8803bf) (_J 55 (_V 23 0x1485ca0e1c0fe100386063b0483c70ee84864283b7f50a0ad7d4282b47a850aadea142a8f50a0a9c0514383a31cf3260e88913b303a1041e500e802c6cd039e310f2a0e0c4cad683930ef7860e0826a028e0715c40e341c571038b0329460e28715c403bf) (_J 56 (_V 4 0x13a013802130100) (_J 56 (_Z 62 56) (_J 56 (_J 38 (_Z 62 38) (_J 38 (_Z 38 56) (_J 38 (_V 24 0xa42e5038707f0800e1830ec241e383ba06cd110ee00992643b701ea140ed407a8503b47a850ab9ea142adf50a0aac9c44c83a6028a1c0e8ce799303a2489d980e8420f2803a01636680e798879503832656b40e4c77bc3038213500a3838ae2038d0e2b880e2ce2b8803bf) (_J 38 (_V 24 0xa42e5038707f0800e1830ec241e383ba06cd110ee00992643b701ea140ed407a8503b47a850ab9ea142adf50a0aad8879503a6028a1c0e8ce799303a2489d980e8420f2803a01636680e78995ad03931def0c0e084d4028e0e2b880e3438ae2038b2711320e00e2b8803bf) (_V 24 0xa42e5038707f0800e1830ec241e383ba06cd110ee00992643b701ea140ed407a8503b47a850ab9ea142adf50a0aad2276603a6028a1c0e8ce799303a2083ca00e8058d9a039e621e540e0c995ad03931def0c0e084d4028e0e2b880e3438ae2038b2711320e00e2b8803bf))))) (_J 56 (_V 24 0xa42e5038707f0800e1830ec241e383ba2711320ee00992643b701ea140ed407a8503b47a850ab9ea142adf50a0aac0a28703a339e64c0e892276603a1083ca00e8058d9a039e621e540e0c995ad03931def0c0e084d4028e0e2b880e3438ae2038b06cd110e28e2b8803bf) (_J 27 (_V 22 0x2d47c038702a5800e1810ee97b82bacc330ae28d702b5a35c0ad0a35c2ae28d70ab546b82abd8b40a8c4d33103a21834880e840afb803a00767780e785d09b03830715c40e6c2039903930c56f00e0819c028e02445b0e28213238380) (_V 24 0x33b44c38702a5800e1810ec1b271c3bacc330ae28d702b5a35c0ad0a35c2ae28d70ab546b82abd8b40a8c4d33103a21834880e840afb803a00767780e7876bbe038302445b0e6c3f35803930abbcd0e0819c028e0336460e340cd91838b124fe50e003364603bf)))))))))) (_J 27 (_J 38 (_Z 62 38) (_J 38 (_J 55 (_V 3 0x13701190113) (_J 55 (_Z 62 55) (_J 55 (_Z 38 55) (_J 55 (_V 22 0x16a3e0387ffc90a1808ec0d632c3b751ae0ad546b82b428d70aaca35c2a851ae0a9db1682a309a6620e883069103a1015f700e800ecef039e0ba1360e0c0e2b8839b0361440e4c18ade038203380a3804370838a52f70a2697b82bd) (_J 56 (_V 3 0x13801190113) (_J 56 (_Z 62 56) (_J 56 (_Z 38 56) (_J 56 (_V 23 0xb51f00e1c07fe48386043b07a6a00ee330cc2b7a35c0ad68d702b428d70ab8a35c2ad51ae0aaf62d02a3134cc40e8860d2203a102bee00e801d9de039e17426c0e0c1c571039b06c2880e4c315bc038206700a3809116c38aa5ee0a24052f703bd) (_E (_v 17) (-1) (_V 3 0x120010a0240) (_E (_v 10) 1 (_V 25 0x290b940e1c30ec0992643b801ea140ed407a8503b47a850ab9ea142adf50a0aac05be3c3a6028a1c0e8ce799303a2489d980e8458d9a039e621e540e0c511e603931def0c0e084d4028e0e2b880e3438ae2038b09078e0e2478269038001170e0ef8483c703bd38ae200f0441e5003c0) (_V 24 0x2ab00838702a5800e1810ef30cc2b8a35c0ad68d702b428d70ab8a35c2ad51ae0aadea142a6d8b40a8c4d33103a21834880e841d9de039e14aab40e0c241e3839b014bdc0e5c1b0a203930cfcde0e0819c028e014bdc0e301c02c8380052f700f0415f7003c0))))))))))) (_J 38 (_V 22 0x16a3e0387ffc90a1808ed46b82b551ae0ad0a35c2ab28d70aa146b82a70358cb0e99b1682a309a6620e883069103a1015f700e800ecef039e0ba1360e0c0e2b8839b0361440e4c18ade038203380a3804370838a52f70a2697b82bd) (_J 38 (_V 23 0x5a8f80e1fff24286023b51ae0ae946b82b551ae0ad146b82af28d70aaf30cc2a80ba1360e99b1682a309a6620e883069103a1015f700e800ecef039e038ae20e6c0d8510393062b780e080ce028ebc140a294bdc28903071d0e0297b82bd) (_V 23 0x5a8f80e1fff24286023b51ae0ae946b82b551ae0ad146b82af28d70aaf30cc2a80c1a440e99b1682a309a6620e88057dc03a003b3bc0e782e84d8383038ae20e6c0d8510393062b780e080ce028ebc140a294bdc28903071d0e0297b82bd))))) (_J 38 (_Z 62 38) (_J 38 (_V 24 0x16a3e0387023b51ae0ae946b82b551ae0ad146b82af28d70aaf30cc2a802cece0e99b1682a309a6620e883069103a1015f700e800ecef039e0ba1360e0c0e2b8839b03b4800e5418ade038203380a381da2ec3890691ff0e001857ec3be0ed1760ef47690003bc) (_J 38 (_E (_v 17) 1 (_V 24 0x2d47c0387043ba35c0ad68d702b428d70ab8a35c2ad51ae0aaf30cc2a70df0310e9b62d02a3134cc40e8860d2203a10790490e801d9de039e17426c0e0c1c571039b0769000e54315bc038206700a383b45d83890c2bf60ef8768bb03bd3b48000ef0268b483c1) (_E (_v 22) 3 (_V 25 0xa42e50e1c0cedea142ba7a850ad5ea142b47a850abc05be3c3ab0782690e9a8a1c2a30e79930e88489d983a1f50a0a8016366839e1887950e0c144798393077bc30e08135028e038ae20e340e2b8838b0374300e2438ae203bf0178100ef81ba1803bd0264990f0808d0f03c1) (_V 23 0x5a8f80e1c054b00386023b51ae0ad546b82b403c8c90eb80f23243ad073fe40ea81069dc3a70343bb0e99b1682a309a6620e883069103a113c70a800ecef039e0ba1360e0c0e2b8839b03b4800e5418ade038203380a387690003bc0ed1760f080a5d483c1))) (_J 38 (_V 25 0xced130e1c10ee8d702b5a35c0ad0a35c2ae28d70ab546b82abcc330a9c76bbe03a6d8b40a8c4d33103a21834880e840afb803a00767780e7809116c39b0239d20e4c2aef3438206700a380cd91838d0336460e2c1b271c3890ab9eb0e003364603bf0424470ef8364e383bd) (_V 25 0xced130e1c10ee8d702b5a35c0ad0a35c2ae28d70ab546b82abcc330a9c60d2203a6d8b40a8c4d33103a202bee00e801d9de039e1daef80e0c09116c39b0239d20e4c2aef3438206700a380cd91838d0336460e2c1b271c3890ab9eb0e003364603bf0424470ef8364e383bd))))))))) (_J 27 (_V 18 0xb51f038794500a1804eca35c2b5362d0a8c134cc43a2060d220e86bee02a001d9de0e7817426c38301ee480e6c0765e43930315bc0e08067028e86e10a28f79c28901c0d10e01ef382bd) (_J 38 (_Z 62 38) (_J 38 (_V 19 0x2d47c0e1c04eca35c2b50167670e98d8b42a304d3310e881834883a1afb80a8007677839e05d09b0e0c07b92039b0203170e540c56f0382019c0a381069dc38903af190e000d21003be0834ee0ef44062e03bc) (_J 38 (_V 20 0xd3124387013b28d70ad40afdfc3a6362d0a8c134cc43a2060d220e86bee02a001d9de0e781ebf3c38386e10a6f2edc293029def0e08067028eef9a0a37be6828b01c3760e240ef9a03bff13f0af80e1bb03bd) (_J 38 (_V 20 0xd3124387013b28d70ad41ebf3c3a6362d0a8c134cc43a2060d220e86bee02a001d9de0e7a1b8429bcbb70a4c0a77bc382019c0a3bbe6828def9a0a2c070dd838902bf7f0e000ef9a03bff13f0af80e1bb03bd) (_V 20 0xd3124387013b28d70ad41834883a6362d0a8c134cc43a2afb80a8007677839e07afcf0e0e1b8429bcbb70a4c0a77bc382019c0a3bbe6828def9a0a2c070dd838902bf7f0e000ef9a03bff13f0af80e1bb03bd))))))) (_J 53 (_J 27 (_V 23 0x556010e1c054b00386023b51ae0ad546b82b428d70aaca35c2a851ae0a9db1682a309a6620e883069103a1015f700e800ecef039e0a555a0e0c120f1c39ba5ee0a5c0d8510393067e6f0e080ce028ea5ee0a3004370838a0305d40e000a5ee03bf) (_J 37 (_Z 19 37) (_J 37 (_V 3 0x1250115083c) (_J 37 (_V 4 0x1250109013e023d) (_J 28 (_E (_v 7) 4 (_V 25 0x8c8cc0e1810ee8d702b5a35c0ad0a35c2ae28d70ab546b82abcc330a9c08cca038426c7390e9762d02a3134cc40e8860d2203a102bee00e801d9de039e13d22c0e7009116c39b16a3e00e5c08e74839317a8e00e0819c028e16a3e00e30188d303885a8f800efc311a603c1) (_E (_v 17) 4 (_V 26 0x10ee8d702b5a35c0ad0a35c2ae28d70ab546b82abcc330a9f62d02a3134cc40e8860d2203a12986190e801d9de039e1605540e70a42e5039b16a3e00e5d2d528039517a8e00e0819c028e16a3e00e311dac983892494110e016a3e003bf44c5a60ef8096a94004bc4d8e720f0a3b59303c1) (_E (_v 22) 3 (_J 58 (_V 24 0xc46983870152c00e1808ef30cc2ba51ae0ad546b82b451ae0abd46b82ac28d70aac2a53103a56c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e78050fb8383bc140a6c14ba9039701e91c0e4c230b2838203380a3814ba9038c01f8120e0052ea403bf) (_J 58 (_Z 62 58) (_J 58 (_V 21 0x2d47c0e1ea580286013b014ba90ee8a35c2b528d70ad0a35c2ab28d70a9c04fa403a5362d0a8c134cc43a2060d220e86bee02a001d9de0e7817426c38386e10a6c0ce8c83930315bc0e08067028e03935b0e00a35c2c3) (_J 38 (_Z 62 38) (_J 38 (_V 3 0x126011f0242) (_J 38 (_V 22 0x16a3e03870152c00e1808ed46b82ba51ae0ad546b82b451ae0abfd4282ab0343bb0e981069dc3a56c5a0a8c2699883a20c1a440e844f1c2a003b3bc0e782e84d83838f950b001201b8393062b780e080ce028e0198660f0c0a5d483c2) (_J 38 (_Z 28 38) (_V 24 0x9139c387a9600a1804eca35c2ba28d70ad4a35c2b428d70abdea142ab060d220e980dd0c03a5362d0a8c134cc43a251ae0a8007677839e0392470e0c047ca839701b0a20e4c0e9544382019c0a38047ca838c015a130e0011f2a03bfcc330b0ef0502c2)))))))) (_V 25 0x188d30e1ea580286013b28d70ad4a35c2b405218b0eb814862c3ad0a1a3f0ea81529883a7362d0a8c134cc43a2060d220e86bee02a001d9de0e7a87dc28305a86c0e6c0a5d4839709a0360e54118594382019c0a380a5d4838cfc090a002975203bf4d01b00ef05175543c3)))) (_V 25 0x2a5800e1810ee8d702b5a35c0ad0a35c2ae28d70ab546b82ab1605540e1362d02a3134cc40e8860d2203a102bee00e801d9de039ecc330b089b1ce439c290b940e6d1dac9839916a3e00e5c0fa5e839517a8e00e0819c028e16a3e00e30ed96603805a8f800efc7d2f403bc)))))) (_J 27 (_V 19 0x296950e1f48dc286013b28d70ad4d8b42a304d3310e881834883a1afb80a8007677839e04d8ff0e0c0a9ff439b7bce0a5c0765e43930353a30e08067028e7bce0a321b8428a0182ea0e0007bce03bf) (_J 37 (_Z 19 37) (_J 37 (_V 3 0x1250115083c) (_J 37 (_V 4 0x1250109013e023d) (_J 38 (_Z 62 38) (_J 38 (_V 20 0x194e30386013b28d70ad427936c3a6362d0a8c134cc43a2060d220e86bee02a001d9de0e7829aef039b1240e30e6416055439805a8f80e5ef47029505ea380e08067028e05a8f80e3025604438016a3e00efc17a3803bc) (_J 38 (_V 19 0x188d30e1f48dc286013b28d70ad7f0242a6054a620e94d8b42a304d3310e881834883a1afb80a8007677839ea1f70a0e1b8429b0297520e5f2edc2930461650e08067028e0297520e302975203bf) (_J 38 (_V 18 0xb51f0387013b28d70ad417426c3a60167670e94d8b42a304d3310e881834883a1afb80a8007677839e86e10a6f2edc2930315bc0e08067028e014ba90e24091ec838079720af80a5d483bd) (_V 19 0x188d30e1f48dc286013b28d70ad41834883a6054a620e94d8b42a304d3310e8abee02a001d9de0e7a87dc28386e10a6c0a5d48397cbb70a4c118594382019c0a380a5d4838cfc090a002975203bf))))))))))))) (_E (_v 10) 2 (_V 22 0x29aef038701fc200e180cedea142b27a850ac5ea142a7a2870a8c39e64c3a21227660e84083ca03a0058d9a0e7864abc438301b2f30e641cfd783940752ec0e08135028e03dc900e340f724038b020f280e281ad8d83800f72400ef4e7ebc03bc) (_J 53 (_J 27 (_V 24 0x1558043870152c00e1808ed46b82b551ae0ad0a35c2ab28d70aa146b82a76c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e782955683830483c70e6e97b82970361440e5019f9bc38203380a3a97b828c010dc20e280c17503800297b80ef46c28803bc) (_J 18 (_V 25 0x6234c0e1c0a9600386043ba35c0ad68d702b428d70ab8a35c2ad51ae0aaf30cc2a7d8b40a8c4d33103a21834880e840afb803a00767780e780a1f7038302445b0e6c2975203970239d20e50461650382145d550e4819c028e0a5d480e300fc0903802975200ef4473a403bc) (_J 18 (_V 23 0x16a3e00e1de65c286083b0146b80ed4051ae03b451ae0ab946b82ada35c0aac0661983a701b1680e8c9a66203a23069100e8415f7003a00ecef00e78ba13603830488b60e6c3cbac439909ff830e5062b78038204d1690e48338028e123d900e013ff0603bc) (_V 23 0x7133600e1c1cc570386283b0661980ed41986603b40198660eb80661983ad0330cc0eac1fe7f83a70877080e8f03fea03a2f20d500e846dd3003a04a0ab00e7ba260e038316ab8e0e6cf5d4e83992d2c260e51ed958038204d1690e49018028e5b33d00e0005a584c04bc)))) (_J 27 (_V 20 0xa5a54387d2370a1804eca35c2b5362d0a8c134cc43a2060d220e86bee02a001d9de0e781363fc38302a7fd0e6def3829701d9790e500d4e8c382019c0a39ef3828c86e10a28060ba838001ef380ef43b2f203bc) (_J 18 (_V 20 0x6234c387d2370a1804eca35c2b5362d0a8c134cc43a2060d220e86bee02a001d9de0e7a87dc28386e10a6c0a5d48397cbb70a50118594382054a620e48067028e0297520e33f0242800a5d480ef41976e03bc) (_J 18 (_V 18 0x16a3e03873d070a1808ed46b82b56c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e782e84d8383010dc20e6c0ffae439902c7590e5018ade03820167670e480ce028e048f640e0058eb203bc) (_V 18 0x71336038702988a0e1828ec0661983b5021dc20e8cc0ffa83a23c83540e841b74c03a01282ac0e78e898383830544ca0e6c3f0da03990c7d560e507b65603820167670e48406028e16ccf40e018faac03bc))))))) 60 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,⟨rr9,rr10.1⟩⟩⟩⟩,⟨⟨⟨rr10.2,rr11⟩,⟨rr12,⟨rr14.1,rr14.2⟩⟩⟩,⟨⟨rr15,rr16⟩,⟨rr17.1,⟨rr17.2,rr19⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr20,rr21.1⟩,⟨rr21.2,rr22.1⟩⟩,⟨⟨rr22.2,rr23⟩,⟨rr24,⟨rr25,rr27⟩⟩⟩⟩,⟨⟨⟨rr30,rr31.1⟩,⟨rr31.2,⟨rr32.1,rr32.2⟩⟩⟩,⟨⟨rr33,rr34⟩,⟨rr36,⟨rr37,rr38⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr39,rr43⟩,⟨rr44,rr45⟩⟩,⟨⟨rr46.1,rr46.2⟩,⟨rr47,⟨rr48,rr49.1⟩⟩⟩⟩,⟨⟨⟨rr49.2,rr50.1⟩,⟨rr50.2.1,⟨rr50.2.2,rr51.1⟩⟩⟩,⟨⟨rr51.2,rr52⟩,⟨rr53,⟨rr54,rr55⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr56,rr57⟩,⟨rr58,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 13 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (b)) (_L (v)))) (_B 4 (_L (e)) (_B 5 (_L (r)) (_L (k))))) (_B 9 (_B 7 (_L (w)) (_B 8 (_L ((r-e)/2)) (_L (a)))) (_B 11 (_B 10 (_L (u/2)) (_L (u))) (_B 12 (_L (g)) (_L (g/8)))))) (_B 20 (_B 16 (_B 14 (_L (n)) (_B 15 (_L (g/16)) (_L (a/2)))) (_B 18 (_B 17 (_L (cr)) (_L (mark))) (_B 19 (_L (out)) (_L (n/2))))) (_B 23 (_B 21 (_L (D)) (_B 22 (_L (M)) (_L (fer)))) (_B 25 (_B 24 (_L ((r-fer)/2)) (_L (sy))) (_B 26 (_L ((M-w)/2)) (_L (ch))))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_v 1) (_v 0))) (_L (_le (_n 0) (_v 2))))) (_B 4 (_L (_le (_v 3) (_n 1))) (_B 5 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_a (_v 5) (_v 0))))))) (_B 9 (_B 7 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))) (_B 8 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))))) (_B 10 (_L (_le (_n 0) (_v 8))) (_B 11 (_L (_le (_m 2 (_v 9)) (_v 10))) (_L (_le (_v 10) (_a (_m 2 (_v 9)) (_n 1)))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_n 8) (_v 11))) (_B 14 (_L (_le (_m 8 (_v 12)) (_v 11))) (_L (_le (_v 11) (_m 8 (_v 12)))))) (_B 16 (_L (_le (_v 5) (_s (_v 4) (_v 6)))) (_B 17 (_L (_le (_s (_v 4) (_v 6)) (_v 5))) (_L (_le (_v 10) (_n 0)))))) (_B 21 (_B 19 (_L (_le (_n 0) (_v 10))) (_B 20 (_L (_le (_n 1) (_v 13))) (_L (_al (_le (_s (_s (_a (_v 8) (_m 2 (_v 11))) (_v 6)) (_v 4)) (_m 4 (_v 13))) (_le (_s (_s (_m 2 (_v 11)) (_v 4)) (_v 0)) (_m 8 (_v 13))))))) (_B 23 (_B 22 (_L (_le (_m 16 (_v 14)) (_v 11))) (_L (_le (_v 11) (_a (_m 16 (_v 14)) (_n 8))))) (_B 24 (_L (_le (_m 2 (_v 15)) (_v 8))) (_L (_le (_v 8) (_a (_m 2 (_v 15)) (_n 1))))))))) (_B 38 (_B 31 (_B 28 (_B 26 (_L (_le (_n 0) (_v 16))) (_B 27 (_L (_le (_n 0) (_v 17))) (_L (_le (_n 0) (_v 18))))) (_B 29 (_L (_le (_m 2 (_v 19)) (_v 13))) (_B 30 (_L (_le (_v 13) (_a (_m 2 (_v 19)) (_n 1)))) (_L (_le (_m 2 (_v 19)) (_v 20)))))) (_B 34 (_B 32 (_L (_le (_v 0) (_v 3))) (_B 33 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 2)) (_le (_n 1) (_v 16))))))) (_L (_le (_n 0) (_a (_v 21) (_v 0)))))) (_B 36 (_B 35 (_L (_le (_n 0) (_a (_v 22) (_v 0)))) (_L (_le (_a (_v 22) (_m 2 (_v 23))) (_v 4)))) (_B 37 (_L (_le (_v 4) (_a (_v 22) (_m 2 (_v 23))))) (_L (_le (_n 0) (_v 24))))))) (_B 44 (_B 41 (_B 39 (_L (_le (_a (_v 8) (_v 21)) (_a (_m 2 (_v 22)) (_v 24)))) (_B 40 (_L (_le (_a (_m 2 (_v 22)) (_v 24)) (_a (_v 8) (_v 21)))) (_L (_le (_m 2 (_v 25)) (_s (_v 21) (_v 6)))))) (_B 42 (_L (_le (_s (_v 21) (_v 6)) (_a (_m 2 (_v 25)) (_n 1)))) (_B 43 (_L (_le (_a (_v 6) (_m 2 (_v 25))) (_v 26))) (_L (_al (_le (_v 4) (_v 22)) (_al (_le (_v 3) (_n 0)) (_al (_le (_s (_a (_m 2 (_v 11)) (_v 0)) (_n 1)) (_v 4)) (_le (_n 1) (_v 24))))))))) (_B 47 (_B 45 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 (_v 0))) (_m (-387640) (_v 1))) (_m (-360789) (_v 2))) (_m 370936 (_v 5))) (_m 121473 (_v 4))) (_m (-43360) (_v 3))) (_m (-312004) (_v 6))) (_m (-101) (_v 11))) (_m 44984 (_m 2 (_v 15)))) (_m 103 (_m 4 (_v 20)))) (_m 121310 (_m 16 (_v 14)))) (_m 396578 (_v 16))) (_m 316209 (_v 17))) (_m 13869 (_v 18))) (_m 10455 (_v 26))) (_n 0))) (_B 46 (_L _0) (_L _0))) (_B 49 (_B 48 (_L _0) (_L _0)) (_B 50 (_L _0) (_L _0))))))) (_E (_v 7) 3 (_E (_v 3) 0 (_J 20 (_E (_v 15) (-1) (_V 3 0x1180109022f) (_E (_v 19) 1 (_V 21 0x11ef350e1814b330cc2aacc330aa730cc2a1080c0a781b2f3039d010ee10e6c607fd439a1e41aa0e642505583962c362b0e0806cbcc3940791920e3c32950c38c0ba3e30e0406cbcc3890a0db80e00361e003b006dd300ebc0d3b803ae) (_E (_v 25) (-1) (_V 19 0x783790e1808b146b82aa0204a10ea40812843a103380a79b16829b09a6620e6830691039903b3bc0e584c2ce838203b5020e3c0ecbc838c0450f70e0406923c38006700ac00afb803af0152c00eb80d97983b1) (_V 18 0xafdb03860204a10e1404b0a35c2aa019c0a78d8b429b04d3310e6818348839901d9de0e5815f16c38201da810e3c0765e438c032acc0e0407526038003380ac0057dc03afa9600ab946b82b1)))) (_E (_v 15) (-1) (_V 3 0x1180109022f) (_E (_v 19) 0 (_V 8 0x11f081d0114020c01071030022e022d) (_E (_v 25) (-1) (_V 19 0x783790e1808b146b82aa0204a10ea40812843a103380a79b16829b09a6620e6830691039903b3bc0e584c2ce838203b5020e3c0ecbc838c0450f70e0406923c38006700ac00afb803af0152c00eb80d97983b1) (_V 18 0xafdb03860204a10e1404b0a35c2aa019c0a78d8b429b04d3310e6818348839901d9de0e5815f16c38201da810e3c0765e438c032acc0e0407526038003380ac0057dc03afa9600ab946b82b1))))) (_J 20 (_J 43 (_E (_v 0) 0 (_E (_v 7) (-1) (_V 4 0x104010301070230) (_E (_v 15) (-1) (_V 3 0x11801090231) (_J 32 (_Z 46 32) (_J 32 (_V 24 0x379610e1804b146b82ab28d70aa8a35c2a928d70a9ca35c2a528700a80067029e019c0a74d8b429b04d3310e6818348839901d9de0e582190bc38267140149ca0e3c07691c38c0270d70e0787f828802654f0e00070ff03b0389e0ab8057dc03b1) (_J 32 (_Z 47 32) (_J 32 (_V 24 0x379610e1804b064402ab28d70aa8a35c2a90c880a9c32202a51c4f0a842190bc3a0019c0a78067029d362d0a6c134cc439a060d220e64308429801d9de0e599c5005272838f01da470e3009c35c381a9600a200924003800152c00ec0051cb83b1) (_V 24 0x379610e1804b146b82ab28d70aa8a35c2a928d70a9ca35c2a5060d220e80067029e019c0a74d8b429b04d3310e68a1c029801d9de0e582190bc38267140149ca0e3c07691c38c0270d70e0787f828802654f0e00070ff03b0389e0ab8043a403b1))))))) (_V 23 0xde584386e1fe0a12a580283012c51ae0aaca35c2aa28d70aa4a35c2a728d70a94067029e019c0a74d8b429b04d3310e68183488399afb80a6007677839608642f0e099c5005272838f01da470e3009c35c38187480a2409953c3af)) (_J 43 (_Z 46 43) (_J 43 (_V 6 0x103012b020c01070100022d) (_E (_v 7) (-1) (_V 4 0x10401030107022f) (_E (_v 15) (-1) (_V 3 0x11801090230) (_E (_v 23) 0 (_V 25 0xde584386012c28d70aaca35c2aa28d70aa4a35c2a751ae0a90067029e019c0a74d8b429b04d3310e6818348839928700a6007677839608642f0e099c5005272838f01da470e3009c35c381e1fe0a2009953c38001c3fc0ebce2782aea35c0ac4043a403b0) (_V 24 0x379610e1aa580283012c672b28d70aa8a35c2a9672790500a8e44782a228700a84067029e019c0a74d8b429b04d3310e6818348839901d9de0e582190bc38267140149ca0e3c07691c38c0270d70e0406af043800120a00ec4057dc03b0))))))) (_J 43 (_E (_v 0) 0 (_E (_v 7) (-1) (_V 4 0x104010301070230) (_E (_v 15) (-1) (_V 3 0x11801090231) (_J 32 (_Z 46 32) (_J 32 (_V 24 0x535de0386062c01ea140eafd4282aaf50a0aa7d4282a7f50a0a97d4282a009a80a7826a029d01450e0e6c73cc9839a244ecc0e642c6cd03963255e20e0804d429407b9200e3c2c6d0038c0ea5d80e04153b143880e60410e002a76283b00156850eb820f2803b1) (_J 32 (_Z 47 32) (_J 32 (_V 24 0xa6bbc03860c2c01271e0eac07a8503aa01ea140ea64e3c2a7938f0a94055a143a164abc40e804d4029e13500a740a287039b39e64c0e69227660399938f0a6058d9a0396026a0a503dc90038f1636800e30752ec038107f0800e206da7f43800fe1000ec03d48883b1) (_V 24 0x535de0386062c01ea140eafd4282aaf50a0aa7d4282a7f50a0a94913b303a009a80a7826a029d01450e0e6c73cc9839af50a0a602c6cd03963255e20e0804d429407b9200e3c2c6d0038c0ea5d80e04153b143880e60410e002a76283b00156850eb8194a303b1))))))) (_V 23 0x14d7780e18153b1438403f8400e0c18b007a8503abf50a0aabd4282a9f50a0a9fd4282a509a80a7826a029d01450e0e6c73cc9839a244ecc0e641079403980b1b340e58c9578838201350a501ee48038f0b1b400e303a97603810329460e243981043af)) (_J 43 (_Z 46 43) (_J 43 (_V 6 0x103012b020c01070100022d) (_E (_v 0) 0 (_E (_v 7) (-1) (_V 4 0x104010301070230) (_E (_v 15) (-1) (_V 3 0x11801090231) (_J 32 (_Z 46 32) (_J 32 (_E (_v 23) 0 (_V 25 0x14d7780e1818b3d4282abf50a0aabd4282a9f50a0a9c07a8503a4f50a0a8026a029e09a80a7405143839b1cf3260e68913b303990b1b340e58c9578838201350a501ee48038f0b1b400e303a9760381054ec50e203981043800a9d8a0ec0055a143ae03d4280ec820f2803b1) (_V 24 0x535de038603f8400e0c18b3d4282abf50a0aabd4282a9f50a0a9c0d92c43a3054ec50e8bd4282a009a80a7826a029d01450e0e6c73cc9839a244ecc0e642c6cd03963255e20e0804d429407b9200e3c2c6d0038c0ea5d80e042445f038006c9620ec820f2803b1)) (_J 32 (_Z 47 32) (_J 32 (_V 21 0x14d7780e1a4e3c283062cf50a0aabd4282a9f50a0a84c957883a009a80a7826a029d01450e0e6c73cc9839a244ecc0e642c6cd039601350a501ee48038f0b1b400e303a97603810364b10e2035acdc38006c9620ec020f2803b1) (_V 21 0x14d7780e1a4e3c283062cf50a0aabd4282a9f50a0a84913b303a009a80a7826a029d01450e0e6c73cc9839a0b1b340e58c9578838201350a501ee48038f0b1b400e303a97603810364b10e2035acdc38006c9620ec020f2803b1))))))) (_V 21 0x14d7780e180d92c438403f8400e0c18b3d4282aaf50a0aa7d4282a109a80a7826a029d01450e0e6c73cc9839a244ecc0e641079403980b1b340e58c9578838201350a501ee48038f0b1b400e303a9760381041e500e2435acdc3af))))))) (_V 22 0x29aef0386492d0a0c0cb1ea142aa7a850aa5ea142a104d40a78135029da2870a6c39e64c39a1227660e64083ca0398058d9a0e5864abc438204d40a4c0f724038f058c6b0e301d4bb0381020f280e2406cbcc38806b6360e000d97983ad)) 45 ⟨⟨⟨⟨⟨rr0,⟨rr2,rr3⟩⟩,⟨rr6,⟨rr7,rr8⟩⟩⟩,⟨⟨rr9,⟨rr10.1,rr10.2⟩⟩,⟨rr11,⟨rr17.1,rr17.2⟩⟩⟩⟩,⟨⟨⟨rr20,⟨rr21.1,rr21.2⟩⟩,⟨rr24.1,⟨rr24.2,rr26.1⟩⟩⟩,⟨⟨rr26.2.1,⟨rr26.2.2,rr27⟩⟩,⟨⟨rr30.1,rr30.2⟩,⟨rr31.1,rr31.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr32,⟨rr33,rr35⟩⟩,⟨rr36.1,⟨rr36.2.1,rr36.2.2⟩⟩⟩,⟨⟨rr37,⟨rr39,rr43⟩⟩,⟨⟨rr44,rr46.1⟩,⟨rr46.2,rr47⟩⟩⟩⟩,⟨⟨⟨rr49.1,⟨rr49.2,rr50.1⟩⟩,⟨rr50.2.1,⟨rr50.2.2,rr57⟩⟩⟩,⟨⟨rr58,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 13 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (b)) (_L (v)))) (_B 4 (_L (e)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (r)) (_B 8 (_L ((r-e)/2)) (_L (a)))) (_B 11 (_B 10 (_L (z)) (_L (u))) (_B 12 (_L (D)) (_L (u/2)))))) (_B 20 (_B 16 (_B 14 (_L (g)) (_B 15 (_L (g/8)) (_L (g/16)))) (_B 18 (_B 17 (_L (a/2)) (_L (cr))) (_B 19 (_L (mark)) (_L (out))))) (_B 23 (_B 21 (_L (M)) (_B 22 (_L (fer)) (_L ((r-fer)/2)))) (_B 25 (_B 24 (_L (sy)) (_L ((M-w)/2))) (_B 26 (_L (ch)) (_L ((r-fer)/2/2))))))) (_B 38 (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_v 1) (_v 0))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 7 (_L (_le (_v 3) (_n 1))) (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))))))) (_B 14 (_B 11 (_B 10 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_v 9))) (_B 13 (_L (_le (_m 4 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))) (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 4 (_v 10))))))) (_B 16 (_B 15 (_L (_le (_g (_n 1)) (_v 11))) (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11)))) (_B 17 (_L (_le (_m 2 (_v 12)) (_v 10))) (_B 18 (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1)))) (_L (_le (_n 8) (_v 13)))))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L (_le (_m 8 (_v 14)) (_v 13))) (_L (_le (_v 13) (_m 8 (_v 14))))) (_B 22 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 9) (_n 0))))) (_B 25 (_B 24 (_L (_le (_v 2) (_v 3))) (_L (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6))))) (_B 26 (_L (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5))) (_B 27 (_L (_le (_v 5) (_s (_a (_m 2 (_v 6)) (_v 0)) (_m 4 (_v 2))))) (_L (_le (_m 5 (_v 5)) (_a (_a (_s (_a (_m 4 (_v 13)) (_m 4 (_v 6))) (_m 2 (_v 3))) (_m 5 (_v 0))) (_n 2)))))))) (_B 33 (_B 30 (_B 29 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_le (_n 1) (_v 8))))) (_L (_le (_m 16 (_v 15)) (_v 13)))) (_B 31 (_L (_le (_v 13) (_a (_m 16 (_v 15)) (_n 8)))) (_B 32 (_L (_le (_m 2 (_v 16)) (_v 8))) (_L (_le (_v 8) (_a (_m 2 (_v 16)) (_n 1))))))) (_B 35 (_B 34 (_L (_le (_n 0) (_v 17))) (_L (_le (_n 0) (_v 18)))) (_B 36 (_L (_le (_n 0) (_v 19))) (_B 37 (_L (_le (_v 0) (_v 3))) (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 6) (_n 7)) (_le (_v 5) (_a (_a (_v 6) (_n 4)) (_v 0))))))))))))) (_B 57 (_B 47 (_B 42 (_B 40 (_B 39 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 2)) (_le (_n 1) (_v 17))))))) (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 2) (_v 1)) (_al (_le (_v 4) (_n 5)) (_al (_le (_n 7) (_v 4)) (_al (_le (_v 6) (_n 6)) (_al (_le (_n 8) (_v 6)) (_al (_le (_v 5) (_n 12)) (_al (_le (_n 14) (_v 5)) (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 8) (_n 3)) (_al (_le (_n 5) (_v 8)) (_le (_n 1) (_v 18)))))))))))))))) (_B 41 (_L (_al (_le (_v 4) (_n 6)) (_al (_le (_n 8) (_v 4)) (_al (_le (_v 6) (_n 5)) (_al (_le (_n 7) (_v 6)) (_al (_le (_v 3) (_g (_n 1))) (_al (_le (_n 1) (_v 3)) (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 2) (_v 8)) (_le (_n 1) (_v 19))))))))))))) (_L (_le (_n 0) (_a (_v 20) (_v 0)))))) (_B 44 (_B 43 (_L (_le (_n 0) (_a (_v 21) (_v 0)))) (_L (_le (_v 21) (_v 6)))) (_B 45 (_L (_le (_a (_v 21) (_m 2 (_v 22))) (_v 6))) (_B 46 (_L (_le (_v 6) (_a (_v 21) (_m 2 (_v 22))))) (_L (_le (_n 0) (_v 23))))))) (_B 52 (_B 49 (_B 48 (_L (_le (_v 23) (_n 1))) (_L (_le (_a (_v 8) (_v 20)) (_a (_m 2 (_v 21)) (_v 23))))) (_B 50 (_L (_le (_a (_m 2 (_v 21)) (_v 23)) (_a (_v 8) (_v 20)))) (_B 51 (_L (_le (_m 2 (_v 24)) (_s (_v 20) (_v 5)))) (_L (_le (_s (_v 20) (_v 5)) (_a (_m 2 (_v 24)) (_n 1))))))) (_B 54 (_B 53 (_L (_le (_a (_v 5) (_m 2 (_v 24))) (_v 25))) (_L (_le (_m 2 (_v 26)) (_v 22)))) (_B 55 (_L (_le (_v 22) (_a (_m 2 (_v 26)) (_n 1)))) (_B 56 (_L (_al (_le (_a (_s (_s (_a (_a (_v 20) (_v 5)) (_v 21)) (_v 8)) (_v 13)) (_m 2 (_v 26))) (_v 25)) (_le (_s (_s (_m 2 (_v 6)) (_v 3)) (_v 8)) (_v 25)))) (_L (_al (_le (_n 1) (_v 3)) (_al (_le (_n 1) (_v 0)) (_al (_le (_v 8) (_n 1)) (_al (_le (_n 3) (_v 8)) (_le (_n 2) (_v 20)))))))))))) (_B 67 (_B 62 (_B 59 (_B 58 (_L (_al (_le (_v 6) (_n 2)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 8)) (_al (_bo (_le (_n 1) (_v 0)) (_le (_v 8) (_n 0))) (_le (_n 2) (_v 20))))))) (_L (_al (_le (_v 6) (_n 2)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 1) (_v 8)) (_al (_le (_n 1) (_v 0)) (_le (_n 3) (_v 20)))))))) (_B 60 (_L (_al (_le (_v 6) (_v 21)) (_al (_le (_n 1) (_v 3)) (_al (_le (_m 2 (_v 13)) (_v 6)) (_le (_v 23) (_n 0)))))) (_B 61 (_L (_al (_le (_v 6) (_v 21)) (_al (_le (_v 3) (_n 0)) (_al (_le (_s (_a (_m 2 (_v 13)) (_v 0)) (_n 1)) (_v 6)) (_le (_n 1) (_v 23)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 (_v 0))) (_m (-387640) (_v 1))) (_m (-360789) (_v 2))) (_m 370936 (_v 4))) (_m 121473 (_v 6))) (_m (-43360) (_v 3))) (_m (-312004) (_v 5))) (_m (-101) (_v 13))) (_m 44984 (_m 2 (_v 16)))) (_m 103 (_m 4 (_v 11)))) (_m 121310 (_m 16 (_v 15)))) (_m 396578 (_v 17))) (_m 316209 (_v 18))) (_m 13869 (_v 19))) (_m 10455 (_v 25))) (_n 0)))))) (_B 64 (_B 63 (_L _0) (_L _0)) (_B 65 (_L _0) (_B 66 (_L _0) (_L _0))))) (_B 72 (_B 69 (_B 68 (_L _0) (_L _0)) (_B 70 (_L _0) (_B 71 (_L _0) (_L _0)))) (_B 74 (_B 73 (_L _0) (_L _0)) (_B 75 (_L _0) (_B 76 (_L _0) (_L _0)))))))) (_E (_v 14) 1 (_E (_v 7) 3 (_E (_v 3) 0 (_E (_v 10) 2 (_V 13 0x1070324040303190612020d020b030a05080101084108400a3f) (_J 55 (_E (_v 7) 2 (_V 9 0x1240403011a01190212010a030806420440) (_J 59 (_J 40 (_V 11 0x5280524011b05160414050c0109024214410240203e) (_J 40 (_V 24 0x8f730cc2bb51ae0add46b82b651ae0ac546b82ae28d70ab42d47c03a86c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e7806c63839bbc140a602c0aa839704dd1c0e502f51c038203380a380580603880a385c0e002949983c002c0300efc9ba3803be) (_J 40 (_V 4 0x105012801090242) (_J 40 (_V 4 0x12801080140023f) (_J 40 (_Z 40 5) (_J 40 (_Z 64 40) (_J 40 (_Z 18 40) (_J 40 (_V 3 0x1280114083e) (_J 40 (_V 26 0x8f730cc2bb51ae0add46b82b6182c5c0e1546b82b151ae0ab8a35c2ad13c9b60ea1b1682a309a6620e883069103a1015f700e800ecef039e1485ca0e602c0aa83970b51f00e5896a9403940bd4700e080ce028e0b51f00e3092071838912b0220e01240e303c22d47c00f0404b54a004be) (_J 40 (_V 8 0x5280524011b0519061209080c40123f) (_E (_v 16) 0 (_V 26 0x8f730cc2bb51ae0add46b82b6182c5c0e1546b82b151ae0ab8a35c2ad6c5a0aa02699883a20c1a440e8454a4983a003b3bc0e785217283980b02aa0e5c2d47c039625aa500e502f51c038203380a382d47c038c2481c60e244ac08838049038c0f08b51f003c1012d528012f89e4db03c3) (_V 9 0x524051f011b0519061209080c40123f0a43)))))))))))) (_J 59 (_Z 64 59) (_J 59 (_V 5 0x13b021201080140023f) (_J 40 (_V 11 0x5280524011b05160414050c0109024214410240203e) (_J 40 (_V 24 0x10f4a35c2bba35c0ade8d702b628d70ac146b82adcc330aa45a8f803a8d8b40a8c4d33103a21834880e840afb803a00767780e780ce91439b02445b0e605815503970aaf420e505ea38038206700a380ba41c3881470b80e00547d443c005d20e0efd55e8403be) (_J 40 (_V 4 0x105012801090242) (_J 40 (_V 4 0x12801080140023f) (_J 40 (_Z 40 5) (_J 40 (_Z 64 40) (_J 40 (_Z 18 40) (_J 40 (_V 3 0x1280114083e) (_J 40 (_V 25 0x23d51ae0add46b82b61760290e14a35c2ad28d70aa946b82a91378080ea1b1682a309a6620e883069103a1015f700e800ecef039e1485ca0e602c0aa83970b51f00e5896a9403940bd4700e080ce028e0b51f00e308ed64c38912359d0e011dac983c22d47c00f0404b54a004be) (_J 40 (_V 8 0x5280524011b0519061209080c40123f) (_E (_v 16) (-1) (_V 3 0x120010a0243) (_E (_v 22) 2 (_E (_v 16) 0 (_E (_v 24) (-5) (_V 14 0x30501330131012e022d02200118021403090642103e024604450444) (_E (_v 26) 0 (_V 26 0x4f4a35c2b7f50a0ad83058b838528d70ac4a35c2ae7a850ab4d8b42a804d3310e881834883a10a94930e8007677839e0a42e50e6016055439705a8f80e584b54a039405ea380e08067028e05a8f80e3049038c3890958110e009207183c216a3e00f065aa5003be0198660f1c4f26d83c5) (_V 27 0x23d0a42e50eed46b82b72868380ed42a524c3b20a42e50ec050d0703ac6c5a0aa02699883a20c1a440e840ecef039e09f1370e602c0aa83970b51f00e584204a83940bd4700e080ce028e0b51f00e3013103438912b0220e002620683c22d47c00f041e45743c08409500ef945cf303c71529260f180afb803c3))) (_V 9 0x524051f011b0519061209080c40123f0a45)) (_V 26 0x4f429aef03bb28d70adca35c2b60a6bbc0ec052ba843ac0a94930ea4d8b42a8013c820e90134cc43a2060d220e8407677839e0a42e50e6016055439705a8f80e584b54a039405ea380e08067028e05a8f80e300ba10c38816a3e00f04293de83c005d0860efe5aa5003be2986190f10057dc03c3))))))))))))))))) (_E (_v 7) 2 (_V 9 0x1240403011a01190212010a030806420440) (_J 40 (_V 11 0x5280524011b05160414050c0109024214410240203e) (_J 40 (_V 19 0x13d28d70adc16a3e03a8362d0a8c134cc43a2060d220e86bee02a001d9de0e7b631c29b86e10a601605543970297650e5017a8e0382019c0a3ac030288051c2e0e001548283c00160180efc52eca03be) (_J 40 (_V 4 0x105012801090242) (_J 40 (_V 4 0x12801080140023f) (_J 40 (_Z 40 5) (_J 40 (_Z 64 40) (_J 40 (_Z 18 40) (_J 40 (_V 3 0x1280114083e) (_J 40 (_V 21 0x13d28d70adc2fb55c38509e4db0ea0d8b42a304d3310e881834883a1afb80a8007677839e0a6bbc0e6016055439705a8f80e584bf7fc39405ea380e08067028e05a8f80e3049038c3890958110e009207183c216a3e00f065fbfe03be) (_J 40 (_V 8 0x5280524011b0519061209080c40123f) (_E (_v 16) 0 (_V 21 0x13d28d70adc2fb55c385362d0aa0134cc43a2060d220e842a524c3a001d9de0e7829aef03980581550e5c16a3e039612fdff0e5017a8e0382019c0a3816a3e038c1240e30e242560443802481c60f085a8f803c197eff80ef84f26d83c3) (_V 9 0x524051f011b0519061209080c40123f0a43))))))))))))))) (_E (_v 10) 2 (_J 55 (_E (_v 7) 2 (_V 13 0x10705060304070303190612020d020b030a050801010a420841) (_E (_v 1) 0 (_J 60 (_E (_v 0) 0 (_E (_v 16) (-1) (_V 3 0x120010a0245) (_E (_v 10) 1 (_V 13 0x1070506040303190612020d020b030a050801010a3f08460344) (_J 38 (_Z 64 38) (_J 38 (_V 26 0x160554387043d0198660ef28d702b7a35c0ada8d702b1a35c0ab946b82ad19ce4d0e9b62d02a3134cc40e8860d2203a10767780e78621e543980ba1360e58a9328839412278b0e0819c028e0ba1360e30b5f38c3891a5d9a0e016be7183c22ad7630f00054994404be2e84d80f1815f7003c5) (_J 38 (_Z 68 38) (_J 38 (_V 24 0x920718387069dc00e1828f40ff3fc3bc0198660edc0661983b60198660ec40661983aecc330ab56be7183a6021dc20e8cc0ffa83a23c83540e844a0ab039e06e8600e647adc5039216a46a0e08406028e1069dc0e3441a77038b03b7940e2851b47838041a7700f0436e9803c5) (_V 25 0x1485ca0e1c18f40992643bcf50a0adfd4282b6f50a0ac7d4282ae7a850ab4913b303a601450e0e8c73cc983a201ea140e802c6cd039e310f2a0e0c288f303920ef7860e0826a028e0715c40e341c571038b06e8600e243c13483800dd0c00f08715c403c102f0200f0011a1e03c5))))))) (_V 25 0x698920e1c08f730cc2bc51ae0add46b82b651ae0ac546b82ae28d70ab5b1682a309a6620e883069103a1015f700e800ecef039e0f5f9e0e0ef05029801e91c0e480ce028e01df340e34077cd038b0386ec0e2414ef783c3070dd80f081df3403c102342c0f002aeb703c4)) (_J 60 (_Z 64 60) (_J 60 (_V 6 0x106013c021201080100023f) (_J 57 (_V 4 0x139010902420140) (_J 57 (_Z 64 57) (_J 57 (_E (_v 16) 0 (_V 3 0x13901200244) (_E (_v 22) 3 (_E (_v 12) 0 (_V 14 0x1070506033903040703031906120811020d020b050801010a3f1046) (_V 26 0x3d09243871784e40e180cf5ea142bc0e09220ee5ea142b77a850ad9ea142b1016f8f0eb68a1c2a30e79930e88489d983a1058d9a0e78b214943830efe2c0e648c38f839204d40a3c3626a838d0d89aa0e2c562310388027c5f0f0cd8adf03c12b11880efc26a02c60264990f141079403c4)) (_V 10 0x30601390130012f022c012901240208043f0445))) (_J 57 (_V 23 0x5a8f80e1c08f409f4803c40d0f250ee546b82b751ae0ad8a35c2ad28d70aa946b82a96c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e782e84d8383038ae20e600ed20039403380a381da2ec389062b780f0c3b45d83c20615fb0f007690003be) (_J 58 (_V 4 0x13a010902420140) (_J 58 (_Z 64 58) (_J 58 (_J 38 (_Z 64 38) (_J 38 (_Z 38 58) (_J 38 (_E (_v 16) 0 (_V 24 0x2d47c0387043dcc330ae68d702b7a35c0ad8a35c2b028d70abd46b82ad1b13540e9b62d02a3134cc40e8860d2203a10790490e801d9de039e17426c0e0c1c57103980769000e5019c028e0ed1760e24315bc03c31da2ec0f0830afd83c03b48000ef8268b483c4) (_V 25 0x2986190e1c05362c3860c3d0264990ee407a8503b701ea140ed9ea142b07a850abfd4282ad3a89210e980a28703a339e64c0e892276603a11636680e799021a0383016f8f0e645c9ad839213500a383c824838d0f20920e2c1a8bd43891d74870f0c3517a83c23c82480f0441e5003c4)) (_J 38 (_V 13 0x1070506033a0304072603190612020d020b0508010108410a3f) (_E (_v 0) 0 (_E (_v 12) 0 (_V 14 0x1070506033a0403031906120811020d020b050801010a3f10450344) (_V 26 0x33b44c387043dcc330ae68d702b7a35c0ad8a35c2b028d70abd46b82ad1834880e9b62d02a3134cc40e880afb803a00767780e7876bbe038302445b0e6008e7483920abbcd0e0819c028f0336460e340cd91838b06c9c70e242e18783800d938e0f08337e203c10424470f0033802c5)) (_V 25 0xced130e1c10f730cc2b9a35c0ade8d702b628d70ac0a35c2af51ae0ab460d2203a6d8b40a8c4d33103a202bee00e801d9de039e1daef80e0c09116c3980239d20e4819c028e0336460e340cd91838b06c9c70e242aef343c30d938e0f083364603c10424470f005907ac3c4)))))) (_J 58 (_E (_v 16) 0 (_V 24 0x2d47c0387043d1b13540eeb30cc2b9a35c0ade8d702b628d70ac0a35c2af51ae0ab762d02a3134cc40e8860d2203a10790490e801d9de039e17426c0e0c1c57103980769000e5019c028e0ed1760e24315bc03c31da2ec0f0830afd83c03b48000ef8268b483c4) (_V 25 0x2986190e1c05362c3860c3d3a89210ee80992643b901ea140edc07a8503b67a850ac1ea142aff50a0ab40a28703a339e64c0e892276603a11636680e799021a0383016f8f0e645c9ad839213500a383c824838d0f20920e2c1a8bd43891d74870f0c3517a83c23c82480f0441e5003c4)) (_E (_v 0) 0 (_E (_v 16) (-1) (_V 3 0x120010a0245) (_E (_v 10) 1 (_V 13 0x1070506040303190612020d020b030a050801010a3f08460344) (_J 28 (_J 38 (_Z 64 38) (_J 38 (_V 26 0x10f730cc2baa35c0ade8d702b628d70ac0a35c2af51ae0ab4a618643a6d8b40a8c4d33103a21834880e841d9de039e1605540e70a42e5039816a3e00e592d528039417a8e00e0819c028e16a3e00e311dac983892560440e023b59303c244c5a60f00096a94004be5a8f800f1815f7003c5) (_J 38 (_Z 68 38) (_J 38 (_Z 28 38) (_V 25 0x290b940e1c30f40992643ba01ea140edc07a8503b67a850ac1ea142aff50a0ab52276603a6028a1c0e8ce799303a2016f8f0e8058d9a039e621e540e0c511e603921def0c0e084d4028e0e2b880e3438ae2038b09078e0e24782690380120f1c0f08e2b8803c101170e0f003668883c5))))) (_J 38 (_Z 64 38) (_J 38 (_Z 71 38) (_J 38 (_Z 68 38) (_J 38 (_V 13 0x10705060426034703190612020d020b0508010108410a3f0344) (_V 25 0x290b940e1c30f40992643ba01ea140edc07a8503b67a850ac1ea142aff50a0ab52276603a6028a1c0e8ce799303a2016f8f0e8058d9a039e621e540e0c511e603921def0c0e084d4028e0e2b880e3438ae2038b09078e0e24782690380120f1c0f08e2b8803c101170e0f003668883c5)))))))) (_E (_v 16) 0 (_V 24 0x2d47c0387043dcc330aea8d702b7a35c0ad8a35c2b028d70abd46b82add8b40a8c4d33103a21834880e841e41243a00767780e785d09b03830715c40e601da40039406700a383b45d83890c56f00f0c768bb03c20c2bf60f00ed20003be09a2d20f146c4d503c4) (_V 25 0x2986190e1c05362c3860c3d0264990ee807a8503b701ea140ed9ea142b07a850abfd4282ad028a1c0e8ce799303a2489d980e8458d9a039e6408680e0c05be3c3991726b60e484d4028e0f20920e343c824838b06a2f50e2475d21c3c30d45ea0f08f209203c11079400f14ea24843c4)))))))))))))) (_E (_v 16) (-1) (_V 3 0x120010a0244) (_E (_v 10) 1 (_V 13 0x10705060304070303190612020d020b030a050801430a3f0845) (_J 57 (_V 4 0x139010902420140) (_J 57 (_Z 64 57) (_J 57 (_V 13 0x107050603390304070303190612020d020b0508014308410a3f) (_J 57 (_V 25 0x23d14d7780f1874e11c3b951ae0add46b82b628d70ab4a35c2aa51ae0aa42c0aa83846c5a0a8c2699883a20c1a440e840ecef039e1485ca0e602d47c039625aa500e502f51c038203380a382d47c038c23b5930e240afb803c4476b260f08898b4c3c0012d528012f8b51f003c5) (_E (_v 16) 0 (_V 26 0x10f730cc2b9a35c0ade8d702b628d70ac0a35c2af51ae0ab4581550384d8b40a8c4d33103a21834880e84a618643a00767780e78a42e5039816a3e00e592d5280394530e780e0819c028e16a3e00e311dac983893b65980f0e3b59303c244c5a60f00096a94004be4d8e720f196a3e003c5) (_V 14 0x10705060304031f070303190612020d020b0508014308410a3f0646)))))))))) (_E (_v 7) 2 (_V 13 0x10705060304070303190612020d020b030a050801010a420841) (_E (_v 1) 0 (_E (_v 0) 0 (_E (_v 16) (-1) (_V 3 0x120010a0245) (_E (_v 10) 1 (_V 13 0x1070506040303190612020d020b030a050801010a3f08460344) (_J 38 (_Z 64 38) (_J 38 (_V 21 0x581550e1c10f68d702b719ce4d0e9b62d02a3134cc40e8860d2203a10767780e7864abc43980ba1360e58abbff839412278b0e0819c028e0ba1360e30b5f38c3891a5d9a0e016be7183c22a34070f00055dffc04be2e84d80f1815f7003c5) (_J 38 (_Z 68 38) (_J 38 (_V 19 0x1240e30e1c106c4c386053dcc330adcb5f38c3a6010ee10e8c607fd43a21e41aa0e8425055839e02a7fd0e643a3d5c3920b52350e08203028e0834ee0e3420d3b838b01dbca0e2828da3c38020d3b80f041b74c03c5) (_V 20 0x29aef0387033d7a850adc489d983a6a2870a8c39e64c3a27a850a8016366839e192af10e0c1631ac3920752ec0e08135028e03dc900e340f724038b02a7fd0e241cc2ec380054ffa0f083dc9003c131580b000ca5183c5))))))) (_V 20 0xd3124387013d28d70adcd8b42a304d3310e881834883a1afb80a8007677839e07afcf0e0e1b84298cbb70a48067028eef9a0a37be6828b01c3760e240a77bc3c30386ec0f080ef9a03c1f13f0b001575b83c4)) (_E (_v 10) 1 (_V 13 0x10705060304070303190612020d020b030a050801430a3f0844) (_E (_v 16) 0 (_V 21 0x13d28d70adc160554384362d0a8c134cc43a2060d220e842a524c3a001d9de0e7829aef039805a8f80e584bf7fc39414c39e0e08067028e05a8f80e3049038c3890ed9660f0c9207183c2116eac0f025fbfe03be13c9b60f145a8f803c4) (_V 14 0x10705060304031f070303190612020d020b0508014308410a3f0645)))))) (_J 55 (_E (_v 1) 0 (_J 38 (_Z 64 38) (_J 38 (_J 57 (_V 8 0x939030402240303011b05190612050a) (_J 57 (_Z 64 57) (_J 57 (_Z 38 57) (_J 57 (_V 24 0x54b00386023d1222dc0ee546b82b751ae0ad8a35c2ad28d70aa946b82a90790d70e99b1682a309a6620e883069103a1015f700e800ecef039e249a1a0e0c2f9cc439a089e990e602d47c03960ddbee0e500ce028e0b51f00e302f51c03c22d47c00f05bb7dc03be) (_J 58 (_V 8 0x93a030402240303011b05190612050a) (_J 58 (_Z 64 58) (_J 58 (_Z 38 58) (_J 58 (_V 25 0x2a5800e1810f494eb083bacc330ae68d702b7a35c0ad8a35c2b028d70abd46b82ad0ef8d70e9b62d02a3134cc40e8860d2203a102bee00e801d9de039e4934340e0c5f398839a113d320e605a8f803961bb7dc0e5019c028e16a3e00e305ea3803c25a8f800f0776fb803be) (_E (_v 0) 0 (_E (_v 7) 2 (_V 8 0x706011b05190612050a090812440543) (_V 26 0x10f730cc2baa35c0ade8d702b628d70ac0a35c2af51ae0ab48517903a6d8b40a8c4d33103a21834880e840afb803a00767780e7816055439a238a3f0e605a8f803964051f60e505ea38038206700a385a8f8038c36e7270e247f7bbc3805a8f800f04d1069c3c002028fb012f9b739383c4)) (_V 25 0x2a5800e1810f730cc2baa35c0ade8d702b628d70ac0a35c2af51ae0ab43be35c3a6d8b40a8c4d33103a21834880e840afb803a00767780e7924d0d038317ce620e6844f4c839816a3e00e586edf7039406700a385a8f8038c17a8e00f096a3e003c1ddbee00ef894eb083c3)))))))))) (_J 38 (_V 25 0x83d0146b80edc051ae03b651ae0ac146b82afa35c0ab40661983a92141ac0e1130b4703a601b1680e8c9a66203a23069100e8415f7003a00ecef00e783be35c39b02b23f0e681222d83982d47c00e58ddbee03940ce00a38b51f0038c2f51c00f0ad47c003c118a6ae0f0006edf7004be) (_J 38 (_V 25 0x2f90050e1810f68d702b7a35c0ad8a35c2b028d70abd46b82adcc330aa6145e403a6d8b40a8c4d33103a21834880e840afb803a00767780e789b1ce439a02445b0e605a8f803960239d20e4855d6e038206700a385a8f8038c2cea850e2008cca03c25a8f800f056754283bf) (_V 25 0x18f1410e1c80f4146b803b7051ae00ed8051ae03b00146b80ebc0a35c03ad0661980ea70691003a606c5a00e8e6998803a215f7000e80ecef0039e2b42860e6c4c659c39a1222d80e620cf1f83969b3b880e529156fc38233800a3a0cf1f838c0758010e000833c7e04c141590c0f00136771004be))))) (_E (_v 16) (-1) (_V 3 0x120010a0243) (_J 57 (_V 7 0x30609390524011b05190612050a) (_J 57 (_Z 64 57) (_J 57 (_E (_v 7) 2 (_V 9 0x706053905040503011b0519061209081244) (_J 39 (_Z 66 39) (_J 39 (_V 4 0x104012701030102) (_J 39 (_V 11 0x10702040327012406030116010c0109014204410244) (_J 39 (_V 24 0x10f68d702b7a35c0ad8a35c2b028d70abd46b82adcc330aa458155038416a3e00e9f62d02a3134cc40e8860d2203a102bee00e801d9de039e033a450e6c09116c3980aaf420e51087bb038206700a380ba41c3882a760c0f0b980c2c005d20e0efd55e8403be) (_J 39 (_V 4 0x127010901400244) (_J 39 (_V 4 0x10601270108023f) (_J 39 (_V 25 0x43da35c0ade8d702b628d70ac0a35c2af51ae0ab730cc2a91605540e109b1ce43a7d8b40a8c4d33103a21834880e840afb803a00767780e7809116c39816a3e00e5808e7483925242450e0819c028e16a3e00e30828fb43893a99650f096a3e003c11dfe6d0f01051f683c4) (_J 39 (_V 9 0x206050405270503011b04140408083f203e) (_J 39 (_Z 18 39) (_J 39 (_V 3 0x1270114083e) (_J 39 (_V 26 0x10f68d702b7a35c0ad8a35c2b028d70abd46b82adcc330aa458155038426c7390e9f62d02a3134cc40e8860d2203a102bee00e801d9de039e290b940e605a8f803964b54a00e5149091438206700a385a8f8038c476b260e24ea65943c25a8f800f051316983c0025aa50012fa3b59303c4) (_J 39 (_V 9 0x706050405270503011b051906120908123f) (_V 26 0x50f40cc3303b70330cc0edb30cc2b0cc330abc0661983ad03fcff0ea5b86a90384607fd40e9c10ee103a37906a80e8436e9803a02505580e789b1ce439b0b55c70e61c4cd803968ffbca0e53659cf038220300a39c4cd8038c0816bd0e258c6b703c201c4cd80130521a6bc3c0047fde5012f840b5e83c4)))))))))))))) (_J 57 (_V 24 0x54b00386023d08f0470f101939b03b951ae0add46b82b628d70ab4a35c2aa51ae0aa5b1682a309a6620e883069103a103b3bc0e789268683830be7310e68227a643980b51f00e58376fb83940bd4700e080ce028e0b51f00e300afb803c32d47c00f05bb7dc03be) (_E (_v 7) 2 (_V 25 0x37cca50e1810f730cc2b9a35c0ade8d702b628d70ac0a35c2af51ae0ab4109754384d8b40a8c4d33103a21834880e841d9de039e9438e50e0ca6186439a7a850a645a8f8039607b7920e485ea38038206700a385a8f8038c3527250e2015f7003c35a8f800f05a939283c4) (_J 39 (_Z 66 39) (_J 39 (_V 4 0x104012701030102) (_J 39 (_V 11 0x10702040327012406030116010c0109014204410244) (_J 39 (_V 24 0x10f730cc2b9a35c0ade8d702b628d70ac0a35c2af51ae0ab458155038416a3e00e9f62d02a3134cc40e8860d2203a102bee00e801d9de039e033a450e6c09116c3980aaf420e510bac7c38206700a380ba41c3882b423f0f0b980c2c005d20e0efd55e8403be) (_J 39 (_V 4 0x127010901400244) (_J 39 (_V 4 0x10601270108023f) (_J 39 (_V 25 0x43dcc330ae68d702b7a35c0ad8a35c2b028d70abd46b82ad1605540e109b1ce43a7d8b40a8c4d33103a21834880e840afb803a00767780e7809116c39816a3e00e5808e748392530e780e0819c028e16a3e00e30828fb43893b65980f096a3e003c11dfe6d0f01051f683c4) (_J 39 (_V 9 0x206050405270503011b04140408083f203e) (_J 39 (_Z 18 39) (_J 39 (_V 3 0x1270114083e) (_J 39 (_V 26 0x10f730cc2b9a35c0ade8d702b628d70ac0a35c2af51ae0ab458155038426c7390e9f62d02a3134cc40e8860d2203a102bee00e801d9de039e290b940e605a8f803964b54a00e514c39e038206700a385a8f8038c476b260e24ed96603c25a8f800f051316983c0025aa50012fa3b59303c4) (_J 39 (_V 9 0x706050405270503011b051906120908123f) (_V 26 0x50f40ff3fc3b90330cc0edc0cc3303b6cc330ac330cc2af0198660eb5b86a90384607fd40e9c10ee103a37906a80e8436e9803a02505580e789b1ce439b0b55c70e61c4cd803968ffbca0e537590ec38220300a39c4cd8038c0816bd0e259c5f6c3c201c4cd80130521a6bc3c0047fde5012f840b5e83c4)))))))))))))))))))) (_E (_v 7) 2 (_V 20 0x30ff94386013d28d70ade3328284362d0a8c134cc43a2060d220e86bee02a001d9de0e788a7b8438309e4db0e6a1b8429805a8f80e5b2edc29205ea380e08067028e05a8f80e302db6b838816db5c0f085a8f803c1) (_J 39 (_J 28 (_J 38 (_Z 64 38) (_J 38 (_V 21 0x13d28d70adc27936c3a6362d0a8c134cc43a2060d220e86bee02a001d9de0e7816055439c0a6bbc0e6016a3e039612fdff0e5017a8e0382019c0a3816a3e038c1240e30e242560443802481c60f085a8f803c1116eac0f025fbfe03be) (_J 38 (_V 21 0x53dcc330adc764c603a71ad3260e98043b843a3181ff50e887906a83a1036e980e8025055839e1b86a90e7027936c39b02a2650e607133603962398d90e50203028e1c4cd80e3008e2f03890471780f09c4cd803c111e75f0f0004731b204be) (_J 38 (_Z 28 38) (_V 21 0x53dcc330adc0affc83a71e41aa0e98043b843a3181ff50e880dba603a00941560e786e1aa439c09e4db0e6c0a89943981c4cd80e588e63643941ad3260e08203028e1c4cd80e3008e2f03890471780f09c4cd803c111e75f0f0004731b204be))))) (_V 21 0x43da35c0adf62d02a3134cc40e8860d2203a102bee00e801d9de039e2212170e7016055439a242d9b0e605a8f8039640f5520e505ea38038206700a385a8f8038c387f8d0e247f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be)) (_J 39 (_V 4 0x106012701240102) (_J 39 (_V 11 0x20605270524011b05160414050c010902421441203e) (_J 39 (_J 38 (_Z 64 38) (_J 38 (_V 21 0x43da35c0adc88485c3a6d8b40a8c4d33103a21834880e840afb803a00767780e7816055439a242d9b0e605a8f8039640f5520e505ea38038206700a385a8f8038c387f8d0e247f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be) (_J 38 (_V 19 0x13d28d70adc16055438405a8f80e9c2a760c3a6362d0a8c134cc43a2060d220e86bee02a001d9de0e7b631c29b86e10a600a5d9439405ea380e08067028eb00c0a20bd2c2c00160180efc52eca03be) (_J 38 (_V 20 0x30ff94386013d28d70ade3328284229ee10e98d8b42a304d3310e881834883a1afb80a8007677839e09e4db0e6a1b8429805a8f80e5b2edc29205ea380e08067028e05a8f80e302db6b838816a3e00f045b6d703bf) (_V 18 0x5d91dc387143d0330cc0edd09a9c83a77906a80e9810ee103a3607fd40e8836e9803a02505580e782db8dc39b0422320e682a26503981dce900e517b9fa438220300a393b3c843800670220f03b9d2003be))))) (_J 39 (_V 4 0x127010902420140) (_J 39 (_V 4 0x10601270108023f) (_J 39 (_J 38 (_Z 64 38) (_J 38 (_V 21 0x43da35c0adc88485c3a6d8b40a8c4d33103a21834880e840afb803a00767780e7816055439a242d9b0e605a8f8039640f5520e505ea38038206700a385a8f8038c387f8d0e247f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be) (_J 38 (_V 20 0x4f4a35c2b70581550e1027936c3a70ed9660e98d8b42a304d3310e881834883a1afb80a8007677839e86e10a6016a3e0396cbb70a4817a8e0382019c0a3816a3e038c085c080e2442e0403c216a3e00f041e27443c0) (_J 38 (_V 20 0x30ff94386013d28d70ade3328284229ee10e98d8b42a304d3310e881834883a1afb80a8007677839e09e4db0e6a1b8429805a8f80e5b2edc29205ea380e08067028e05a8f80e302db6b838816a3e00f045b6d703bf) (_V 20 0x160554387043da35c0adc4c53683a71834880e9b62d02a3134cc40e880afb803a00767780e7b2edc29b021b840e602e84d839612278b0e0819c028e0ba1360e304cfa683891663070e0099f4d03c22e84d80f044634b03c0))))) (_J 39 (_V 9 0x206050405270503011b04140408083f203e) (_J 39 (_Z 18 39) (_J 39 (_V 3 0x1270114083e) (_J 39 (_J 38 (_Z 64 38) (_J 38 (_V 21 0x43da35c0adc88485c3a6d8b40a8c4d33103a21834880e840afb803a00767780e7816055439a242d9b0e605a8f8039640f5520e505ea38038206700a385a8f8038c387f8d0e247f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be) (_J 38 (_V 21 0x13d28d70adc16055438409e4db0e9c3b65983a6362d0a8c134cc43a2060d220e86bee02a001d9de0e7829aef039805a8f80e584bf7fc39405ea380e08067028e05a8f80e3049038c3892481c60f085a8f803c1116eac0f025fbfe03be) (_J 38 (_V 20 0x30ff94386013d28d70ade3328284229ee10e98d8b42a304d3310e881834883a1afb80a8007677839e09e4db0e6a1b8429805a8f80e5b2edc29205ea380e08067028e05a8f80e302db6b838816a3e00f045b6d703bf) (_V 21 0x1b86a90e1c50f40cc3303b77906a80e9810ee103a3607fd40e8836e9803a02505580e785c3db439b0a89940e60e898383964c53680e516b16dc38220300a38e8983838c13e59a0e24421b8438027cb340f0ba260e03c13198280f00098a6d004be))))) (_J 39 (_V 8 0xc0605270524011b051906120908123f) (_J 28 (_V 21 0x53dcc330adc0affc8384181ff50e9c043b843a31e41aa0e840dba603a00941560e78631adc39c09e4db0e6c0a89943981c4cd80e588e63643941d93180e08203028e1c4cd80e3008e2f03890471780f09c4cd803c111e75f0f0004731b204be) (_V 21 0x43da35c0adc4d33103a7d8b40a8c60d2203a102bee00e801d9de039e2212170e7016055439a242d9b0e605a8f8039640f5520e505ea38038206700a385a8f8038c387f8d0e247f7bbc38070ff1a0f096a3e003c13536b10f00081eaa404be)))))))))))))))))) (_E (_v 3) 0 (_E (_v 10) 2 (_J 55 (_E (_v 16) (-1) (_V 3 0x120010a0242) (_E (_v 24) (-5) (_J 59 (_V 23 0x6d3350e1c04f42b99c83bb28d70ad015cce43b30573390ec415cce43ae0537560e90d8b42a304d3310e881834883a1afb80a8007677839e15cb7f0e0c130e043990b607b0e48067028e07fd720e341ff5c838be8fd0a042a53103c31ff5c80f041782d83c0) (_J 59 (_Z 64 59) (_J 59 (_V 24 0x33b44c387043d06c9c70eee8d702b7a35c0ad8a35c2b028d70abd46b82adcc330aa762d02a3134cc40e8860d2203a102bee00e801d9de039e1daef80e0c09116c3980fcd600e482aef3438206700a380cd91838d0336460e2c2ae7ac3800cd9180f040a96003c0) (_E (_v 22) 3 (_J 56 (_Z 64 56) (_J 56 (_V 3 0x13801240140) (_J 56 (_V 13 0x238030501330131012e022d0118021403090243063f103e0444) (_J 56 (_E (_v 7) 4 (_V 13 0x10703380324040303190612020d020b05080101084108400a45) (_E (_v 16) 2 (_V 14 0x30501330131012e022d02200118021403090243103e044606450444) (_V 25 0xa94930e1c0cf5ea142b77a850ad9ea142b17a850ab805be3c3ada2870a8c39e64c3a21227660e8416366839e19ce4d0e0fd42829906fbfa0e481ca85438204d40a3810b8f838d042e3e0e2c076f2838906df0d0e0042e3e03c120560b001079403c603b7940f140992643c4))) (_E (_v 7) 4 (_V 13 0x1070338033303240403020d020b020801010643084105400445) (_E (_v 16) 2 (_V 14 0x30501330131012e022d02200118021403090243103e044606450444) (_V 25 0x2986190e1c30f5ea142bb0264990ee007a8503b701ea140ed9ea142b0f50a0ab40a28703a339e64c0e892276603a11636680e799021a0383016f8f0e645c9ad83921d74870e084d4028e0f20920e343c824838b06a2f50e247452683803c82480f0405362c3c01079400f183517a83c5))))))) (_V 24 0xb51f0387013d028a390eeca35c2b728d70ad8052ea43b3028a390ec013ae6c3ac03feb90ea53e802a4362d0a8c134cc43a2060d220e86bee02a001d9de0e7817426c38303111a0e6011c6483940315bc0e08067028e0297520f0fe4002c0238c900ef82800343c4))))) (_E (_v 26) 1 (_E (_v 10) 1 (_V 25 0xa94930e1c0cf5ea142b702df1e0ed9ea142b17a850ab805be3c3ada2870a8c39e64c3a21227660e8416366839e19ce4d0e0fd42829906fbfa0e481ca85438204d40a3810b8f838d042e3e0e2c076f2838906df0d0e001324c83c4041e500f0881582c003b7940efc42e3e03c5) (_J 59 (_E (_v 12) 0 (_V 3 0x11102460145) (_E (_v 24) 0 (_V 24 0x1b4cd4387013d0ae6720eeca35c2b40573390ecc15cce43b10573390eb814dd583a4362d0a8c134cc43a2060d220e86bee02a001d9de0e78572dfc38304c3810e642d81ec392019c0a3c1ff5c838d07fd720e2fa3f42811ff7640f041782d83c00a94c40f1c0ce02c6) (_E (_v 26) (-1) (_V 4 0x236012d012b0448) (_E (_v 4) 5 (_V 11 0x107032404030116010c010901010240023f03490445) (_V 24 0x57ff0387013d28d70aeca35c2b728d70ac8d8b42a304d3310e881834883a1afb80a8007677839e86e10a600594297a2e00a481228f0382019c0a3c0a28e438d028a390e2c1a60643800a2a800f06ab142c00573390f2546b82c851ae0b1c0ce02c6))))) (_J 59 (_Z 64 59) (_J 59 (_V 25 0xca9020e1c10f41d47a43bba35c0ade8d702b6cc330ac8a35c2b028d70abd46b82add8b40a8c4d33103a21834880e840afb803a00767780e78727ad038302445b0e604376903920affde0e0819c028e02ae240e340ab89038b0c0e400e000661983c30ab8900f040a96003c0) (_E (_v 16) 0 (_V 26 0x4f4a35c2b7f50a0ad83058b838528d70ac4a35c2ae7a850ab4d8b42a304d3310e881834883a10a94930e8007677839e0a42e50e6016055439705a8f80e584b54a039405ea380e08067028e05a8f80e3049038c3890958110e000661983c42481c60efe5aa5003be13c9b60f185a8f803c5) (_E (_v 22) 2 (_E (_v 12) 0 (_V 3 0x11102480145) (_E (_v 24) (-4) (_V 26 0x1b4cd4387013d28d70adca35c2b6054a620ecc15cce43b10573390eb82c3d243ad0537560e90d8b42a304d3310e881834883a1afb80a8007677839e15cb7f0e0c13b1603990b89520e48067028f07fd720e341ff5c838be8fd0a047fdd903c105e0b60f002a53103c903380b2057d6ec3c7) (_E (_v 26) 0 (_E (_v 24) (-2) (_V 26 0x1b4cd4387013d28d70adc587a483b6054a620ecc15cce43b10573390eb82c3d243ad0537560e90d8b42a304d3310e881834883a1afb80a8007677839e15cb7f0e0c13b1603990b89520e48067028f07fd720e341ff5c838be8fd0a047fdd903c105e0b60f002a53103cb2beb760f280ce02c8) (_E (_v 4) 5 (_V 11 0x107032404030116010c010901010240023f034c0445) (_V 26 0x155c64387043d28d70aee8d702b7a35c0adb30cc2b228d70ac146b82add8b40a8c4d33103a21834880e840afb803a00767780e7809116c398a8f00a5c08e7483921251c70e0819c028f0a000d0e3428003438b1ab2120e00a01a903c1034e700f0057d6ec3cc0198660f2c33802c8))) (_E (_v 4) 5 (_V 11 0x107032404030116010c010901010240023f034b0445) (_V 25 0x297210e1c08f4a35c2bb51ae0addea142b228d70ac1b1682a309a6620e883069103a1015f700e800ecef039e0136990e629898297f4120a4824f53c38203380a3c13ae6c38d04eb9b0e2c36078038013b1a40f0407e3983c00b0f490f2e8d702caf50a0b2419c02c8))))) (_V 25 0x13d05ecca0eeca35c2b405ecca0ec817b3283b00bd9940eb0d8b42a304d3310e881834883a10196af0e7c07677839e04561b0e6016055439705a8f80e581b4af439405ea380e08067028e05a8f80e302560443800c2b420f0c18aad43c03695e80ef85ecca03c7048cce0f185a8f803c5))))))) (_J 59 (_V 4 0x13b0235012c0444) (_J 59 (_Z 64 59) (_J 59 (_V 23 0x5a8f80e1c08f40ffae43bb51ae0adc0ece203b50167670ec80456e43b00115b90ebc0767103ac6c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e782e84d838302237b0e601c5f00392062b780e080ce028e075e320e002029b03c402cece0f0c054b003c0) (_V 24 0x16a3e0387023d01c5710eed46b82b70672680ed6734428502171f0ec80715c43b00339340eb1b1682a309a6620e883069103a103b3bc0e782e84d83830173c30e61e6f8292062b780e080ce028e01ef910e241d78c83800d882c0f1010b8f83c302bee00f080f7c883bf))))))) (_E (_v 16) (-1) (_V 3 0x120010a0242) (_E (_v 10) 1 (_V 20 0x2a524c387033d7a850ade8a1c2a30e79930e88489d983a1058d9a0e786739343837a850a641a05d4392072a150e08135028e042e3e0e3410b8f838b01dbca0e241b7c34380041e500f0a6b6c2c003b7940efc42e3e03c3) (_E (_v 12) 0 (_V 3 0x11102440143) (_E (_v 4) 5 (_V 11 0x107032404030116010c010901010240023f03450443) (_V 20 0x6234c387013d28d70adcd8b42a304d3310e881834883a1afb80a8007677839ea1f70a0e1b84298cbb70a48118594382019c0a3c0acc4038d02b3100e2c1919ac3800acddc0f0748dc2c0054a620f140ce02c4)))))) (_J 55 (_J 59 (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114083e) (_J 37 (_V 4 0x10501250109023f) (_V 24 0xc4698387023dcc330aed46b82b751ae0ad946b82b151ae0ab8a35c2ad0a94c40e95b1682a309a6620e883069103a1015f700e800ecef039e0143ee0e0ef050298052ea40e5807a47039208c2ca0e080ce028e052ea40e3007e04838014ba900f04054b003c0)))) (_J 59 (_Z 64 59) (_J 59 (_V 22 0xe266c0387143d1eba9d0eec0cc3303b70330cc0edb30cc2b0cc330abc0661983ad03fcff0ea410ee103a3607fd40e89e41aa03a10dba600e8094156039e744c1c0e0c1345a439b0b55c70e60d542c03923db2b00e0880c028e2d99e80e000e62b83c0) (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114083e) (_J 37 (_V 4 0x10501250109023f) (_E (_v 7) 5 (_V 25 0x43d28d70aee8d702b7a35c0ad8a35c2b051ae0ab730cc2a926c7390e9408cca03a4d8b40a8c4d33103a21834880e840afb803a00767780e7809116c3981605540e5c5a8f803960239d20e485ea38038206700a385a8f8038c06234c0e20311a603c25a8f800f048405203c0) (_E (_v 16) 5 (_V 26 0x10f4a35c2bba35c0ade8d702b62ec0520e14a35c2b051ae0ab730cc2a9d8b40a8c4d33103a21834880e84a618643a00767780e78a42e503981605540e5c5a8f803964b54a00e505ea38038206700a385a8f8038c476b260e249250443808ed64c0f096a3e003c1025aa50012f93639c83c3) (_V 22 0x2d47c0387043d28d70aee8d702b7a35c0ad8a35c2b051ae0ab730cc2a90768bb0e9762d02a3134cc40e8860d2203a1278e0a801d9de039e17426c0e0d4bdc2990768760e48315bc038206700a381a1dd838002a5800f0014ba903c3))))))))) (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114083e) (_J 37 (_V 4 0x10501250109023f) (_V 19 0x188d30e1c04f4a35c2b7054a620e94d8b42a304d3310e881834883a1afb80a8007677839ea1f70a0e1b842980297520e5b2edc2920461650e08067028e0297520e33f0242800a5d480f0748dc2c0)))))) (_E (_v 10) 2 (_J 55 (_J 38 (_Z 64 38) (_J 38 (_V 23 0x5a8f80e1c08f546b82b751ae0ad8a35c2ad28d70aa946b82a9027d200e99b1682a309a6620e883069103a1015f700e800ecef039e0ba1360e0c0e2b8839803b4800e5018ade038203380a381da2ec38906e3ad0e001857ec3c00ed1760efc7690003be) (_J 38 (_E (_v 16) 1 (_V 24 0x2d47c0387043da35c0ade8d702b628d70ac0a35c2af51ae0ab730cc2a90df0310e9b62d02a3134cc40e8860d2203a10790490e801d9de039e17426c0e0c1c57103980769000e50315bc038206700a383b45d838909a2d20f0830afd83c01da2ec0efced20003be) (_E (_v 22) 3 (_V 25 0xa42e50e1c0cf5ea142b77a850ad9ea142b17a850ab805be3c3ad0782690e9a8a1c2a30e79930e88489d983a1f50a0a8016366839e1887950e0c144798392077bc30e08135028e038ae20e340e2b8838b0374300e240992643c302343c0f0838ae203c10178100f001ba1803bf) (_V 23 0x5a8f80e1c054b00386023d51ae0add46b82b603c8c90ec00f23243af073fe40eb01069dc3a90343bb0e99b1682a309a6620e883069103a113c70a800ecef039e0ba1360e0c0e2b8839803b4800e5018ade038203380a383b45d83c30297520f087690003be))) (_J 38 (_V 25 0xced130e1c10f68d702b7a35c0ad8a35c2b028d70abd46b82adcc330aa476bbe03a6d8b40a8c4d33103a21834880e840afb803a00767780e7809116c3980239d20e482aef3438206700a380cd91838d0336460e2c1b271c3890ab9eb0e003364603c10424470f00364e383bf) (_V 25 0xced130e1c10f68d702b7a35c0ad8a35c2b028d70abd46b82adcc330aa460d2203a6d8b40a8c4d33103a202bee00e801d9de039e1daef80e0c09116c3980239d20e482aef3438206700a380cd91838d0336460e2c1b271c3890ab9eb0e003364603c10424470f00364e383bf))))) (_J 38 (_Z 64 38) (_J 38 (_V 19 0x2d47c0e1c04f4a35c2b70167670e98d8b42a304d3310e881834883a1afb80a8007677839e05d09b0e0c07b9203980203170e500c56f0382019c0a381069dc38903af190e000d21003c00834ee0efc4062e03be) (_J 38 (_V 20 0xd3124387013d28d70adc0afdfc3a6362d0a8c134cc43a2060d220e86bee02a001d9de0e781ebf3c38386e10a632edc292029def0e08067028eef9a0a37be6828b01c3760e240ef9a03c1f13f0b000e1bb03bf) (_J 38 (_V 20 0xd3124387013d28d70adc1ebf3c3a6362d0a8c134cc43a2060d220e86bee02a001d9de0e7a1b84298cbb70a480a77bc382019c0a3bbe6828def9a0a2c070dd838902bf7f0e000ef9a03c1f13f0b000e1bb03bf) (_V 20 0xd3124387013d28d70adc1834883a6362d0a8c134cc43a2afb80a8007677839e07afcf0e0e1b84298cbb70a480a77bc382019c0a3bbe6828def9a0a2c070dd838902bf7f0e000ef9a03c1f13f0b000e1bb03bf)))))) (_J 55 (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114083e) (_J 37 (_V 4 0x12501090140023f) (_J 28 (_E (_v 7) 4 (_V 25 0x8c8cc0e1810f68d702b7a35c0ad8a35c2b028d70abd46b82adcc330aa408cca038426c7390e9762d02a3134cc40e8860d2203a102bee00e801d9de039e13d22c0e7009116c39816a3e00e5808e74839217a8e00e0819c028e16a3e00e30188d303880c46980f096a3e003c1) (_E (_v 16) 4 (_V 26 0x10f68d702b7a35c0ad8a35c2b028d70abd46b82adcc330aa762d02a3134cc40e8860d2203a12986190e801d9de039e1605540e70a42e5039816a3e00e592d528039417a8e00e0819c028e16a3e00e311dac983892494110e023b59303c25a8f800f051316983c0025aa50012f93639c83c3) (_E (_v 22) 3 (_J 60 (_V 24 0xc46983870152c00e1808f730cc2bc51ae0add46b82b651ae0ac546b82ae28d70ab42a53103a56c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e78050fb8383bc140a6014ba9039601e91c0e48230b2838203380a3814ba9038c01f8120e0052ea403c1) (_J 60 (_Z 64 60) (_J 60 (_V 22 0x3899b038780120a1814f41f86d03bccc330adf30cc2b6cc330ac730cc2ae0264990eb4043b843a3181ff50e887906a83a1036e980e8025055839e1d13070e0c059d9c39b01d6320e603bb2483920f6cac0e08203028e13482e0e000ff3fc3c4) (_J 38 (_Z 64 38) (_J 38 (_V 3 0x126011f0243) (_J 38 (_V 22 0x16a3e03870152c00e1808f546b82bc51ae0add46b82b651ae0ac7d4282ad0343bb0e981069dc3a56c5a0a8c2699883a20c1a440e844f1c2a003b3bc0e782e84d83838f950a641201b8392062b780e080ce028e0198660f100a5d483c3) (_J 38 (_Z 28 38) (_V 24 0x9139c387a9600a1804f4a35c2bc28d70adca35c2b628d70ac5ea142ad060d220e980dd0c03a5362d0a8c134cc43a251ae0a8007677839e0392470e0c047ca839601b0a20e480e9544382019c0a38047ca838c015a130e0011f2a03c1cc330b12f0502c3)))))))) (_V 25 0x188d30e1ea580286013d28d70adca35c2b605218b0ec014862c3af0a1a3f0eb01529883a9362d0a8c134cc43a2060d220e86bee02a001d9de0e7a87dc28305a86c0e600a5d4839609a0360e50118594382019c0a380a5d4838cfc090a002975203c14d01b00ef85175543c4)))) (_V 25 0x23d51ae0add46b82b628d70ab4a35c2aa51ae0aa5b1682a309a6620e883069103a1015f700e800ecef039e1378080e705217283980b02aa0e5c2d47c039625aa500e502f51c038203380a382d47c038c23b5930e2448d6743802d47c00f045d80a43c0476b260efc04b54a004be))))) (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114083e) (_J 37 (_V 4 0x12501090140023f) (_J 38 (_Z 64 38) (_J 38 (_V 21 0x13d28d70adc27936c3a6362d0a8c134cc43a2060d220e86bee02a001d9de0e7829aef03980581550e5c16a3e039612fdff0e5017a8e0382019c0a3816a3e038c1240e30e2425604438016a3e00f042fb55c3c02481c60efe5fbfe03be) (_J 38 (_V 19 0x188d30e1f48dc286013d28d70adff0242a6054a620e94d8b42a304d3310e881834883a1afb80a8007677839ea1f70a0e1b842980297520e5b2edc2920461650e08067028e0297520e302975203c1) (_J 38 (_V 18 0xb51f0387013d28d70adc17426c3a60167670e94d8b42a304d3310e881834883a1afb80a8007677839e86e10a632edc2920315bc0e08067028e014ba90e24091ec838079720b000a5d483bf) (_V 19 0x188d30e1f48dc286013d28d70adc1834883a6054a620e94d8b42a304d3310e8abee02a001d9de0e7a87dc28386e10a600a5d48396cbb70a48118594382019c0a380a5d4838cfc090a002975203c1)))))))))))) (_E (_v 7) 3 (_V 10 0x40601240403011a01190213010a0308063f103e) (_E (_v 3) 0 (_J 55 (_E (_v 15) 0 (_V 4 0x11e01131041083e) (_E (_v 14) 2 (_V 22 0x87d7403870c3d01ea140edc07a8503b6f50a0ab7d4282aa01ea140ea40a28703a339e64c0e892276603a1083ca00e820175803830ea50a6c3a961c39a06528c0e603b39f03942504d00e084d4028e1a674e0e01d9cf803c20163668013041f4cd83c0) (_E (_v 7) 8 (_E (_v 16) (-1) (_V 3 0x120010a0244) (_E (_v 12) 3 (_V 26 0x2f51c0387023d51ae0add46b82b628d70ab4a35c2aa51ae0aa415cd0c3a46c5a0a8c2699883a20c1a440e84913c583830ef7860e64767250393315bc00e440ce028e0c56f00e34315bc038b0ea5d80e285dc2743882ee13a0f0fb392803c23b3bc00f0478da803c062b7800f140afb803c4) (_E (_v 24) (-17) (_V 9 0x133012902240403011a0208044304400246) (_E (_v 26) 3 (_V 27 0x5a8910e1c08f546b82b701ea140ed946b82b151ae0abbd4282ad6c5a0a8c2699883a20c1a440e84717598383042f730e6a8d70299ce16f4400a4c18af7c38203380a3f3830115da0388032f8d0e0022bb403c307a2000f08ecef003c105aa280f000cc3303c706700b140afb803c4) (_V 26 0x16a244387023d51ae0add46b82b251ae0aa9b1682a309a6620e883069103a119cff60e0c0e305c39a51ae0a6738594390293062bdf0e080ce028fce0c03b40c0e200e04ec3800768180f0c0a1c803c23b3bc00f04141b303c0a35c0b1e8d702c606700b140afb803c4))))) (_V 22 0x16a3e0387023d51ae0add46b82b6012a1b0e14a35c2ad28d70aa946b82a96c5a0a8c2699883a20c1a440e84057dc03a003b3bc0e783ce3d838351700a6f97c029a010dc20e6018ade038203380a380767ec38904668d0e000ecfd83c3)))) (_E (_v 15) 0 (_V 4 0x11e01131041083e) (_V 17 0x87d740e1c0cf5ea142b7a2870a8c39e64c3a21227660e84083ca03a00361f10e7884d4e43830ddf0a6c0fc36839a0194a30e602504d038204d40a381b5c5838022ba900f04096b9c3c0))) (_J 55 (_E (_v 15) 0 (_V 4 0x11e01131041083e) (_J 57 (_V 4 0x13901090140023f) (_J 57 (_Z 64 57) (_J 57 (_V 22 0x19785c0387243d1eba9d0ee416f8f03b705be3c0ed805be3c3b0016f8f0ebc0b7c783ad072dcb0ea41e79503a3adb2e40e8b6763203a118b5e00e80b1add039ed155cc0e0c3b45d839b0a536a0e65bc39c038239f00a38cd69ac38001637c4013041745b03c0) (_J 57 (_V 21 0x10fae80e1c0fe100386063d0ea50b083509303b9f50a0adfd4282b67a850ab5ea142aaf50a0aa40514383a31cf3260e88913b303a1041e500e801d9cf839e40868e0e0c1da2ec39a0337eb0e604a09a038209a80a38ecfd803c1) (_J 58 (_V 4 0x13a01090140023f) (_J 58 (_Z 64 58) (_J 58 (_J 38 (_Z 64 38) (_J 38 (_Z 38 58) (_J 38 (_V 22 0x19785c0387243d1eba9d0ee81cb72c3b905be3c0edc16f8f03b6016f8f0ec005be3c3af02df1e0eb4ea20d83a6079e540e8eb6cb903a2d9d8c80e8462d7803a02c6b740e7b4557303830ed1760e6c294da83996f0e700e08e7c028e01637c4013041745b03c0) (_J 38 (_V 22 0x87d74038707f0800e1830f574ec2ba0264990ee407a8503b701ea140ed9ea142b07a850abfd4282ad810d1c0e980a28703a339e64c0e892276603a1083ca00e803b39f039e0ed1760e6819bf583982504d00e084d4028e1d63b60e01d9fb003c1) (_V 22 0x19785c0387243d1eba9d0ee81cb72c3b905be3c0edc16f8f03b6016f8f0ec005be3c3af02df1e0eb76763203a6079e540e8eb6cb903a218b5e00e80b1add039ed155cc0e0c3b45d839b0a536a0e65bc39c038239f00a38ea20d838001637c4013041745b03c0))))) (_J 58 (_V 22 0x87d74038707f0800e1830f4758ed83ba0264990ee407a8503b701ea140ed9ea142b07a850abfd4282ad028a1c0e8ce799303a2489d980e8420f2803a00ece7c0e7a0434703830ed1760e6819bf583982504d00e084d4028e5d3b0a29d9fb003c1) (_E (_v 14) 2 (_V 23 0x65e1700e1c90f41cb72c3ba05be3c0edc16f8f03b6016f8f0ec005be3c3af02df1e0eb41e79503a3adb2e40e8b6763203a118b5e00e834557303830ed1760e6c294da83992c6b740e51bc39c038239f00a387aea7438a3a88360e0010a8ce004c105d16c0f00058d6e804c2) (_E (_v 0) 0 (_E (_v 7) 7 (_V 9 0x706011b05190613050a0908124405433042) (_J 38 (_Z 64 38) (_J 38 (_E (_v 14) 3 (_V 24 0x2d47c0387043dcc330aea8d702b7a35c0ad8a35c2b028d70abd46b82ad04d1690e9b62d02a3134cc40e8860d2203a102bee00e801d9de039e17426c0e0c1c57103980769000e50315bc038206700a383b45d83890ebc640e0030afd83c03b48000f14768bb03c4) (_V 23 0x65e1700e1c90f41cb72c3ba05be3c0edc16f8f03b6016f8f0ec005be3c3af02df1e0eb41e79503a3adb2e40e8b6763203a118b5e00e810a8ce039ed155cc0e0c3b45d839b0a536a0e6458df103936f0e700e08e7c028e1eba9d0e28ea20d838005d16c0f02c6f8803c5)) (_J 38 (_Z 67 38) (_J 38 (_V 22 0x87d74038707f0800e1830f40992643ba01ea140edc07a8503b67a850ac1ea142aff50a0ab60434703a6028a1c0e8ce799303a2489d980e8420f2803a00ece7c0e783b45d839a066fd60e6094134038213500a3974ec28a1d63b60e01d9fb003c1) (_V 23 0x21f5d00e1c30f40992643ba01ea140edc07a8503b67a850ac1ea142aff50a0ab52276603a6028a1c0e8ce799303a2083ca00e8058d9a039e45c7440e0c0ed20039b02bacc0e6094134038213500a3810491438a0b1be20e2466bab03800a94620f0058df103c4)))))) (_V 22 0x87d74038707f0800e1830f40992643ba01ea140edc07a8503b67a850ac1ea142aff50a0ab40a28703a339e64c0e892276603a1083ca00e803b39f039e810d1c0e0c3b45d839a066fd60e6094134038213500a3974ec28a767ec00f04758ed83c3)))))))))))) (_E (_v 15) 0 (_V 4 0x11e0113083e1041) (_V 17 0x19785c0e1c24f405be3c3b701e7950e8cadb2e43a23676320e8418b5e03a00a25d30e78d155cc383041a770e6c0c8f2c3991bc39c0e0839f028e07e1b40e28328e38380d0ff0b01a0bec03c1)))))) 62 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,⟨rr9,rr10.1⟩⟩⟩⟩,⟨⟨⟨rr10.2,rr11⟩,⟨rr12,⟨rr14.1,rr14.2⟩⟩⟩,⟨⟨rr15,rr16⟩,⟨rr17.1,⟨rr17.2,rr20⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr21.1,rr21.2⟩,⟨rr22.1,rr22.2⟩⟩,⟨⟨rr23,rr24.1⟩,⟨rr24.2,⟨rr25,rr26⟩⟩⟩⟩,⟨⟨⟨rr27,rr30.1⟩,⟨rr30.2,⟨rr31.1,rr31.2⟩⟩⟩,⟨⟨rr32,rr33⟩,⟨rr35,⟨rr36,rr37⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr38,rr39⟩,⟨rr41,rr42⟩⟩,⟨⟨rr43,rr44⟩,⟨rr45.1,⟨rr45.2,rr46⟩⟩⟩⟩,⟨⟨⟨rr47,rr48.1⟩,⟨rr48.2,⟨rr49.1,rr49.2.1⟩⟩⟩,⟨⟨rr49.2.2,rr50.1⟩,⟨rr50.2,⟨rr51,rr52⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr53,rr54⟩,⟨rr55,⟨rr56,rr57⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (b)) (_L (i))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (r)) (_L (k))) (_B 7 (_L (w)) (_L ((r-e)/2))))) (_B 12 (_B 10 (_B 9 (_L (a)) (_L (u))) (_B 11 (_L (z/4)) (_L ((u-z/4)/2)))) (_B 14 (_B 13 (_L (g)) (_L (D))) (_B 15 (_L (g/16)) (_B 16 (_L (a/2)) (_L (mark))))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_v 0) (_v 1))) (_L (_le (_n 0) (_v 2)))) (_B 3 (_L (_le (_a (_v 1) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3))))) (_B 6 (_B 5 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_a (_v 5) (_v 1))))) (_B 7 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 1))) (_v 0)) (_s (_m 2 (_v 5)) (_v 6)))) (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7))))))) (_B 12 (_B 10 (_B 9 (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))) (_L (_le (_n 0) (_v 8)))) (_B 11 (_L (_le (_m 4 (_s (_v 9) (_v 10))) (_a (_s (_v 5) (_v 4)) (_v 6)))) (_L (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 4 (_s (_v 9) (_v 10))))))) (_B 14 (_B 13 (_L (_le (_m 2 (_v 11)) (_s (_v 9) (_v 10)))) (_L (_le (_s (_v 9) (_v 10)) (_a (_m 2 (_v 11)) (_n 1))))) (_B 15 (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 12))) (_m 2 (_v 6))) (_v 5)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 5))))) (_L (_le (_n 0) (_v 12))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_v 12) (_n 0))) (_L (_le (_v 6) (_a (_v 4) (_v 1))))) (_B 19 (_L (_al (_le (_s (_s (_v 4) (_v 5)) (_v 6)) (_m 4 (_v 13))) (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 4 (_v 13))))) (_L (_al (_le (_v 4) (_n 0)) (_al (_le (_n 2) (_v 4)) (_al (_le (_v 6) (_n 0)) (_le (_n 2) (_v 6)))))))) (_B 22 (_B 21 (_L (_le (_m 16 (_v 14)) (_v 12))) (_L (_le (_v 12) (_a (_m 16 (_v 14)) (_n 8))))) (_B 23 (_L (_le (_m 2 (_v 15)) (_v 8))) (_L (_le (_v 8) (_a (_m 2 (_v 15)) (_n 1))))))) (_B 28 (_B 26 (_B 25 (_L (_le (_n 0) (_v 16))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 1))) (_m (-6585) (_v 0))) (_m (-9998) (_v 2))) (_m 5827 (_v 5))) (_m 2478 (_v 4))) (_m 4881 (_v 3))) (_m (-4177) (_v 6))) (_m (-801) (_v 12))) (_m 67 (_m 2 (_v 15)))) (_m 803 (_m 4 (_v 13)))) (_m 1265 (_m 16 (_v 14)))) (_m 3146 (_v 16))) (_n 0)))) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 14 (_J 18 (_E (_v 14) (-1) (_V 3 0x115010f101a) (_E (_v 15) (-1) (_V 3 0x1170109021b) (_E (_v 0) 0 (_V 13 0x13870a18c814190428426220a0c0864625029806460a484d8429106420a4028007f8429c010c0a6e788029a) (_E (_s (_v 9) (_v 10)) (-1) (_V 15 0x47850a197d542834c2a0a081464f5c8298a6f80a043ebc29216b10a3ce460280132b0a39005428b132b0a2404015039d029e0a6c062d4039a) (_E (_v 5) (-1) (_V 8 0x106010403020701010a031e041d011c) (_E (_s (_v 9) (_v 10)) 0 (_V 14 0x6a30a184c442830c820a080464312829803230a480c842901fb20a00334428b132b0a78327029c861b4f100a68cd1029f) (_V 14 0x6a30a184c4428313110a0804643128298068f0a040c8c292132b0a440c8429013160a00196828a861b4f100a6865a029f))))))) (_E (_v 14) (-1) (_V 3 0x115010f101a) (_E (_v 0) 0 (_E (_v 15) (-1) (_V 3 0x1170109021c) (_V 13 0x4e1c2860cbe0a14190428426220a0c0864625029806460a481b5429106420a402800043029c1fe10a6e788029a)) (_E (_v 15) (-1) (_V 3 0x1170109021c) (_E (_s (_v 9) (_v 10)) (-1) (_V 15 0x47850a197d542834c2a0a081464f5c8298a6f80a043ebc29216b10a3ce460280132b0a3882dc28b132b0a260b7029d029e0a70062d4039a) (_E (_v 5) (-1) (_V 8 0x106010403020701010a031e041d011b) (_J 19 (_V 13 0x4c44283270e0a080464312829806a30a4c0c8c2920d2e0a440c8429040f90a00679829e861c27400a6d3c4029a) (_J 19 (_E (_s (_v 9) (_v 10)) 0 (_V 14 0x8bd0a184c44283041a0a0804643128298021a0a4c0c8c29203210a4043f028004710a2c337429e861c4f100a68471029f) (_V 14 0x6a30a184c4428313110a0804643128298068f0a040c8c292132b0a440c8429013160a00328028a861c4f100a68ca0029f)) (_J 19 (_V 13 0x1a2c28413110a0c9c3828201190c4a0a6034b829303230a480c842904e270a00679829e861c346e0a6d3c4029a) (_E (_v 7) 0 (_V 14 0x35a42863f860a080c64937829832b30a4c25a42924cd40a44258c2903fc20a00e4cc28732e00a78064829ced300a69c99829f) (_E (_s (_v 9) (_v 10)) 0 (_V 15 0x22f4286152b0a0c106828201190c4a0a600c8c29203210a4043f028004710a2c08682880cdd0a7a18713c4029a11c40a8010d029f) (_V 14 0x6a30a184c4428313110a0804643128298068f0a040c8c292132b0a440c8429013160a00328028a861c4f100a68ca002a0)))))))))))) (_J 18 (_E (_v 14) (-1) (_V 3 0x115010f101a) (_E (_v 15) (-1) (_V 3 0x1170109021b) (_E (_v 0) 0 (_V 13 0x13870a18c814190428426220a0c0864625029806460a484d8429106420a4028007f8429c010c0a6e788029a) (_E (_v 5) (-1) (_V 7 0x206010406020e01010e061d021c) (_E (_s (_v 9) (_v 10)) 0 (_V 14 0x6a30a184c442830c820a080464312829803230a480c842901fb20a00334428b33440a784cac29d0c9c0a72186d3c4029a) (_V 14 0x6a30a184c4428313110a0804643128298068f0a040c8c292132b0a440c8429013160a00196828a19680a7a186d3c4029a)))))) (_E (_v 14) (-1) (_V 3 0x115010f101a) (_E (_v 15) (-1) (_V 3 0x1170109021b) (_E (_v 0) 0 (_V 13 0x4e1c2860cbe0a14190428426220a0c0864625029806460a481b5429106420a4028007f8429c010c0a6e788029a) (_E (_v 5) (-1) (_V 7 0x206010406020e01010e061d021c) (_J 19 (_V 13 0x4c44283270e0a080464312829806a30a4c0c8c2920d2e0a440c8429040f90a00679829d27400a72186d3c4029a) (_J 19 (_E (_s (_v 9) (_v 10)) 0 (_V 14 0x8bd0a184c44283041a0a0804643128298021a0a4c0c8c29203210a4043f028004710a2c337429d861b4f100a68471029e) (_V 14 0x6a30a184c4428313110a0804643128298068f0a040c8c292132b0a440c8429013160a00328028a861b4f100a68ca0029e)) (_J 19 (_V 13 0x1a2c28413110a0c9c3828201190c4a0a6034b829303230a480c842904e270a00679829d346e0a72186d3c4029a) (_E (_v 7) 0 (_V 14 0x35a42863f860a080c64937829832b30a4c25a42924cd40a44258c2903fc20a00e4cc28732e00a74064829bed300a69c99829e) (_E (_s (_v 9) (_v 10)) 0 (_V 15 0x22f4286152b0a0c106828201190c4a0a600c8c29203210a4043f028004710a2c08682880cdd0a76186d3c4029a11c40a7c10d029e) (_V 14 0x6a30a184c4428313110a0804643128298068f0a040c8c292132b0a440c8429013160a00328028a861b4f100a68ca0029f)))))))))))) 26 ⟨⟨⟨⟨⟨rr2,rr3⟩,⟨rr4,rr5⟩⟩,⟨⟨rr7,rr8⟩,⟨rr9,rr10.1⟩⟩⟩,⟨⟨⟨rr10.2,rr11⟩,⟨rr14.1,rr14.2⟩⟩,⟨⟨rr17.1,rr17.2⟩,⟨rr18,rr20.1⟩⟩⟩⟩,⟨⟨⟨⟨rr20.2,rr21⟩,⟨rr25,rr27⟩⟩,⟨⟨rr30.1,rr30.2⟩,⟨rr31.1,rr31.2⟩⟩⟩,⟨⟨⟨rr33,rr38⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (k)) (_L (w))) (_B 7 (_L (a)) (_B 8 (_L (z)) (_L (u)))))) (_B 13 (_B 11 (_B 10 (_L (r)) (_L (D))) (_B 12 (_L (u/2)) (_L (g)))) (_B 15 (_B 14 (_L (g/8)) (_L (M))) (_B 16 (_L (g/16)) (_B 17 (_L (a/2)) (_L (mark))))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_v 1) (_v 0)))) (_B 3 (_L (_le (_n 0) (_v 2))) (_B 4 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))))) (_B 7 (_B 6 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_n 0) (_v 6)))) (_B 8 (_L (_le (_n 0) (_v 7))) (_B 9 (_L (_le (_m 4 (_v 8)) (_a (_s (_a (_v 7) (_v 4)) (_v 9)) (_v 5)))) (_L (_le (_a (_s (_a (_v 7) (_v 4)) (_v 9)) (_v 5)) (_m 4 (_v 8)))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_g (_n 1)) (_v 10))) (_L (_le (_s (_m 2 (_v 11)) (_v 8)) (_v 10)))) (_B 13 (_L (_le (_m 2 (_v 11)) (_v 8))) (_B 14 (_L (_le (_v 8) (_a (_m 2 (_v 11)) (_n 1)))) (_L (_al (_le (_v 5) (_a (_v 9) (_v 0))) (_al (_le (_a (_m 2 (_v 5)) (_v 3)) (_a (_a (_v 9) (_m 2 (_v 12))) (_m 2 (_v 0)))) (_le (_a (_m 10 (_v 5)) (_m 4 (_v 3))) (_a (_a (_a (_m 8 (_v 9)) (_m 8 (_v 12))) (_m 10 (_v 0))) (_n 4))))))))) (_B 17 (_B 16 (_L (_le (_n 8) (_v 12))) (_L (_le (_m 8 (_v 13)) (_v 12)))) (_B 18 (_L (_le (_v 12) (_m 8 (_v 13)))) (_B 19 (_L (_le (_n 0) (_v 7))) (_L (_le (_v 7) (_n 0)))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_le (_v 2) (_v 3))) (_L (_le (_v 12) (_v 9)))) (_B 23 (_L (_al (_le (_v 5) (_a (_v 9) (_v 0))) (_bo (_le (_v 5) (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9))) (_le (_s (_a (_m 2 (_v 12)) (_v 6)) (_v 9)) (_v 5))))) (_B 24 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 6) (_n 1)) (_bo (_le (_n 1) (_v 6)) (_le (_n 2) (_v 14)))))) (_L (_le (_m 16 (_v 15)) (_v 12)))))) (_B 27 (_B 26 (_L (_le (_v 12) (_a (_m 16 (_v 15)) (_n 8)))) (_L (_le (_m 2 (_v 16)) (_v 6)))) (_B 28 (_L (_le (_v 6) (_a (_m 2 (_v 16)) (_n 1)))) (_B 29 (_L (_le (_n 0) (_v 17))) (_L (_le (_v 0) (_v 3))))))) (_B 35 (_B 32 (_B 31 (_L (_al (_le (_v 12) (_n 7)) (_al (_le (_n 9) (_v 12)) (_al (_le (_v 9) (_n 7)) (_le (_v 5) (_a (_a (_v 9) (_n 4)) (_v 0))))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-6585) (_v 1))) (_m (-9998) (_v 2))) (_m 5827 (_v 4))) (_m 2478 (_v 9))) (_m 4881 (_v 3))) (_m (-4177) (_v 5))) (_m (-801) (_v 12))) (_m 67 (_m 2 (_v 16)))) (_m 803 (_m 4 (_v 10)))) (_m 1265 (_m 16 (_v 15)))) (_m 3146 (_v 17))) (_n 0)))) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_E (_v 13) 1 (_J 22 (_V 14 0x5b0c285097d0a10087c729429d18940a72186c27882990cf00a08277c296097d0a54347428f1caf0a04646028a8606) (_E (_v 16) (-1) (_V 3 0x11b01060222) (_E (_v 8) 1 (_V 15 0x27140a144cac284031f26080a74937829c0ed30a649c98282132b0a54626c28f26170a04969028a09df0a24277c287277c0a8c06482a2) (_E (_v 16) 0 (_V 16 0x13fd0a14107cc4a029c60590a6c4f1029960590a5ae88c2954c440a50cc48293b10f52e70a04c8c028a33120a203618280be9a0a9331202a3) (_E (_v 11) 0 (_V 3 0x10d02250123) (_E (_v 8) 2 (_V 16 0x9c50285132b0a100c7c982029d24de0a703b4c29927260a084cac295189b0a3c985c28125a40a2c277c28909df0a1d34802a64b480a9406482a4) (_J 30 (_Z 15 30) (_J 30 (_V 3 0x11e01110820) (_J 30 (_V 3 0x11e0115010f) (_J 23 (_V 16 0x61d0a14047d0c0c51e829e13110a74312829c431b04f10a64395c29743160a890a4c052828f139c0a04323028a0a890a20a8902a6) (_V 3 0x11a01170224))))))))))) (_J 22 (_V 15 0x16c30a1425f4284021f1ca50a74625029c861b09e20a6433c028209df0a5825f42950d1d0a4072bc28119180a2a1819a3a02a0) (_J 14 (_V 15 0x16c30a1425f4284021f1ca50a74625029c861b09e20a6433c0282097d0a5434742901caf0a04277c28e19180a2a1819a3a02a0) (_J 14 (_V 15 0x2d860a14757c284041f383e0a74c4a029c010c0a6c4f1029919e00a0804302961e6b0a544384290395e0a04256428e32300a2a1c202a0) (_V 15 0xe39e0a162608284141f0119360e77d72029c053c0a6d8b5029981600a0814f02967c0c0a552c30290011ed60e04256428efaf00a280961803a0))))) 32 ⟨⟨⟨⟨⟨rr0,rr2⟩,⟨rr3,⟨rr4,rr5⟩⟩⟩,⟨⟨rr9,rr11⟩,⟨rr12,⟨rr14.1,rr14.2⟩⟩⟩⟩,⟨⟨⟨rr15,rr16⟩,⟨rr17.1,⟨rr17.2,rr19⟩⟩⟩,⟨⟨rr20,rr21.1⟩,⟨rr21.2,⟨rr22.1,rr22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr23,rr24⟩,⟨rr27,⟨rr30,rr31.1⟩⟩⟩,⟨⟨rr31.2,rr32.1⟩,⟨rr32.2,⟨rr34,rr37⟩⟩⟩⟩,⟨⟨⟨rr38,rr43⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (b)) (_L (i))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (r)) (_L (k))) (_B 7 (_L (w)) (_L ((r-e)/2))))) (_B 12 (_B 10 (_B 9 (_L (a)) (_L (g))) (_B 11 (_L (g/8)) (_L (n)))) (_B 14 (_B 13 (_L (g/16)) (_L (a/2))) (_B 15 (_L (mark)) (_B 16 (_L (n/2)) (_L (D))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_v 0) (_v 1))) (_B 2 (_L (_le (_n 0) (_v 2))) (_L (_le (_n 0) (_v 3))))) (_B 5 (_B 4 (_L (_le (_v 3) (_n 1))) (_L (_le (_n 0) (_v 4)))) (_B 6 (_L (_le (_n 0) (_a (_v 5) (_v 1)))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 1))) (_v 0)) (_s (_m 2 (_v 5)) (_v 6))))))) (_B 11 (_B 9 (_B 8 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3))))) (_B 10 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 8) (_v 9))))) (_B 13 (_B 12 (_L (_le (_m 8 (_v 10)) (_v 9))) (_L (_le (_v 9) (_m 8 (_v 10))))) (_B 14 (_L (_le (_v 5) (_s (_v 4) (_v 6)))) (_L (_le (_s (_v 4) (_v 6)) (_v 5))))))) (_B 22 (_B 18 (_B 16 (_L (_al (_le (_s (_s (_a (_v 8) (_m 2 (_v 9))) (_v 6)) (_v 4)) (_m 4 (_v 11))) (_le (_s (_s (_m 2 (_v 9)) (_v 4)) (_v 1)) (_m 8 (_v 11))))) (_B 17 (_L (_le (_m 16 (_v 12)) (_v 9))) (_L (_le (_v 9) (_a (_m 16 (_v 12)) (_n 8)))))) (_B 20 (_B 19 (_L (_le (_m 2 (_v 13)) (_v 8))) (_L (_le (_v 8) (_a (_m 2 (_v 13)) (_n 1))))) (_B 21 (_L (_le (_n 0) (_v 14))) (_L (_le (_m 2 (_v 15)) (_v 11)))))) (_B 26 (_B 24 (_B 23 (_L (_le (_v 11) (_a (_m 2 (_v 15)) (_n 1)))) (_L (_le (_m 2 (_v 15)) (_v 16)))) (_B 25 (_L (_le (_v 1) (_v 3))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 1))) (_m (-6585) (_v 0))) (_m (-9998) (_v 2))) (_m 5827 (_v 5))) (_m 2478 (_v 4))) (_m 4881 (_v 3))) (_m (-4177) (_v 6))) (_m (-801) (_v 9))) (_m 67 (_m 2 (_v 13)))) (_m 803 (_m 4 (_v 16)))) (_m 1265 (_m 16 (_v 12)))) (_m 3146 (_v 14))) (_n 0))))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 15 (_V 16 0xce90a180df028503230a0804643fb82980c8c0a5c32302960c4a0a510c4c13c42910c960a040c8c28f068b0a34205828a0cd00a000d98289) (_E (_v 0) 0 (_E (_v 13) (-1) (_V 3 0x1130109021b) (_E (_v 15) 0 (_V 15 0x27140a18985c2820319131c0a60969029799580a5893782940ed30a449c98281132b0a3c277c28d2bc60a2b9da029c01920a6c985c29a) (_V 14 0x4e1c28613930a14190428406410a0808647f8429819180a5c625029409e20a44346c28d03a00a287fac28032300a70043029b))) (_E (_v 7) (-1) (_V 4 0x10401030107021b) (_E (_v 13) (-1) (_V 3 0x1130109021c) (_E (_v 15) 0 (_V 14 0x9c50286031939330a60969029799580a5893782940ed30a449c98281132b0a3c277c28d2bc60a28985c280e7680a74064829c) (_V 15 0x27140a180c65317829825a40a5c93782940ed30a449c9828109df0a3415c028a4c6d0a004cac2884b480a74064829c26560a6c995829a)))))) 26 ⟨⟨⟨⟨rr2,⟨rr3,rr5⟩⟩,⟨⟨rr6,rr7⟩,⟨rr8,rr9⟩⟩⟩,⟨⟨⟨rr10.1,rr10.2⟩,⟨rr11,rr20⟩⟩,⟨⟨rr21.1,rr21.2⟩,⟨rr24.1,rr24.2⟩⟩⟩⟩,⟨⟨⟨rr27,⟨rr30.1,rr30.2⟩⟩,⟨⟨rr31.1,rr31.2⟩,⟨rr33,rr36.1⟩⟩⟩,⟨⟨⟨rr36.2.1,rr36.2.2⟩,⟨rr37,rr43⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 10 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_B 4 (_L (e)) (_L (k))))) (_B 7 (_B 6 (_L (w)) (_L (r))) (_B 8 (_L ((r-e)/2)) (_B 9 (_L (a)) (_L (z)))))) (_B 15 (_B 12 (_B 11 (_L (u)) (_L (D))) (_B 13 (_L (u/2)) (_B 14 (_L (g)) (_L (g/8))))) (_B 17 (_B 16 (_L (g/16)) (_L (a/2))) (_B 18 (_L (mark)) (_B 19 (_L (cr)) (_L (out))))))) (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_v 1) (_v 0))))) (_B 4 (_L (_le (_n 0) (_v 2))) (_B 5 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))))) (_B 9 (_B 7 (_L (_le (_v 3) (_n 1))) (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))))) (_B 10 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_v 9))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_m 4 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))) (_B 14 (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 4 (_v 10)))) (_L (_le (_g (_n 1)) (_v 11))))) (_B 16 (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))) (_B 17 (_L (_le (_m 2 (_v 12)) (_v 10))) (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1))))))) (_B 21 (_B 19 (_L (_le (_n 8) (_v 13))) (_B 20 (_L (_le (_m 8 (_v 14)) (_v 13))) (_L (_le (_v 13) (_m 8 (_v 14)))))) (_B 22 (_L (_le (_n 0) (_v 9))) (_B 23 (_L (_le (_v 9) (_n 0))) (_L (_le (_v 2) (_v 3)))))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)))) (_B 26 (_L (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5))) (_L (_le (_v 5) (_s (_a (_m 2 (_v 6)) (_v 0)) (_m 4 (_v 2))))))) (_B 28 (_L (_le (_m 5 (_v 5)) (_a (_a (_s (_a (_m 4 (_v 13)) (_m 4 (_v 6))) (_m 2 (_v 3))) (_m 5 (_v 0))) (_n 2)))) (_B 29 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_le (_n 1) (_v 8))))) (_L (_le (_m 16 (_v 15)) (_v 13)))))) (_B 33 (_B 31 (_L (_le (_v 13) (_a (_m 16 (_v 15)) (_n 8)))) (_B 32 (_L (_le (_m 2 (_v 16)) (_v 8))) (_L (_le (_v 8) (_a (_m 2 (_v 16)) (_n 1)))))) (_B 34 (_L (_le (_n 0) (_v 17))) (_B 35 (_L (_le (_v 0) (_v 3))) (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 6) (_n 7)) (_le (_v 5) (_a (_a (_v 6) (_n 4)) (_v 0))))))))))) (_B 42 (_B 39 (_B 37 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 2)) (_le (_n 1) (_v 18))))))) (_B 38 (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 2) (_v 1)) (_al (_le (_v 4) (_n 5)) (_al (_le (_n 7) (_v 4)) (_al (_le (_v 6) (_n 6)) (_al (_le (_n 8) (_v 6)) (_al (_le (_v 5) (_n 12)) (_al (_le (_n 14) (_v 5)) (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 8) (_n 3)) (_al (_le (_n 5) (_v 8)) (_le (_n 1) (_v 17))))))))))))))) (_L (_al (_le (_v 4) (_n 6)) (_al (_le (_n 8) (_v 4)) (_al (_le (_v 6) (_n 5)) (_al (_le (_n 7) (_v 6)) (_al (_le (_v 3) (_g (_n 1))) (_al (_le (_n 1) (_v 3)) (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 2) (_v 8)) (_le (_n 1) (_v 19))))))))))))))) (_B 40 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-6585) (_v 1))) (_m (-9998) (_v 2))) (_m 5827 (_v 4))) (_m 2478 (_v 6))) (_m 4881 (_v 3))) (_m (-4177) (_v 5))) (_m (-801) (_v 13))) (_m 67 (_m 2 (_v 16)))) (_m 803 (_m 4 (_v 11)))) (_m 1265 (_m 16 (_v 15)))) (_m 3146 (_v 17))) (_n 0))) (_B 41 (_L _0) (_L _0)))) (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))))))) (_E (_v 14) 1 (_E (_v 16) (-1) (_V 3 0x120010a0229) (_E (_v 10) 2 (_E (_v 7) 2 (_V 13 0x10705060304070303190612020d020b030a050801010a2b082a) (_E (_v 0) 0 (_E (_v 7) 3 (_E (_v 3) 0 (_V 13 0x107040303190612020d020b030a05080101052e0a2d032c082a) (_E (_v 10) 1 (_V 13 0x1070506040303190612020d020b030a050801010a2d032c082f) (_E (_v 12) 0 (_V 3 0x1110230012f) (_V 18 0x9b44287032724de0a8724803b4c29e261a0a0f24600f78292265a0a08969028f09590a34256428b147a0a2536b42ae25820ab0a3d02ab4b080aa92d202b0)))) (_E (_v 10) 1 (_V 16 0x9c5028726560a140c9c98202a224de0a843b4c29e27260a0c15c029226170a08969028e09df0a34277c28b132b0a249df02ae26560ab406482a9) (_E (_v 16) 0 (_V 18 0xce2028501270c4a0a849c502a004f10a789c50298270e0a5c5b0c2964c580a5066e42820c8c0a385b0c28c47850a2435802804da20abd6c302ae8f0a0ab4098b003a8) (_E (_v 12) 0 (_V 3 0x111012e0230) (_V 17 0x27140a1c9958285032726080a8893782a10ed30a789c9828305700a48985c28225a40a3c277c28d09df0a2c4cac28901920abc99582ad4d200aa92d202b0))))) (_E (_v 1) 0 (_V 17 0x26d10a1c0c9d36b42a224de0a8724803b4c29e261a0a0f24600f7829225a40a38256428d09590a2c51e8289265a0ab53a142ac28f40aac95902aa) (_E (_v 10) 1 (_V 16 0x11e1428705275f550a88f5c82a118b50a796b38283132b0a64bd9829239180a08faf028e1d3b0a3474ec28b132b0a29d3b02ae132b0ab00a782a9) (_E (_v 16) 0 (_V 18 0x49c9c382845a960a8831282a127140a8013c429e27140a605b0c2964c580a5066e42820c8c0a385b0c28c47850a2536882af5b0c0aba3c102ac8f0a0aac098b003a8) (_E (_v 7) 3 (_V 14 0x10708060322031f040303190612020d020b0508062f012d082a0a30) (_V 17 0x26d10a1c0c9d36b42a224de0a8724803b4c29e261a0a0f24600f78292265a0a08969028e09590a34256428b147a0a24a0ac2ac25640aa8a3d02b0))))))) (_E (_v 7) 2 (_V 16 0x1aa60a18049c66d02840c4a0a8413c429e8ef60a0c9c5029a16c30a58074029219b90a08323028e16c30a30b6dc2885b6e0aad6c302aa8629) (_E (_v 16) 0 (_V 18 0xce2028501270c4a0a849c502a004f10a789c50298270e0a5c5b0c2964c580a5066e42820c8c0a385b0c28c47850a2435802804da20ab23c282ab5b0c0aa8098b003a8) (_E (_v 0) 0 (_E (_v 7) 3 (_E (_v 3) 0 (_V 9 0x51f011b051906120908052d0a2c072f122e) (_J 28 (_V 17 0x5273d720a8462d429ec3460a709c5029b71cf0a5a4d00294809d0a08faf028e71cf0a30179428980840ab40a782ac0bca0aac071cf03aa049a000ea2cd882af) (_V 3 0x11f011c022c))) (_J 35 (_Z 18 35) (_J 35 (_V 3 0x12301140828) (_J 35 (_V 4 0x10501230109022e) (_V 16 0x18742870127147a0a8c11dc2a20c4a0a850c8013c429e43180e9a0a5c2a24296014a0a484e702820c8c0a382a2428c0edd0ab4a8902aa))))) (_J 37 (_V 18 0x149f0d18284809d0a96d4dc2a23d720a84053c2a018b50a789b4429b014f0a61c73c29694d20a50faf028e71cf0a3021002890179e50eb442002ab01c73c0ea8129a403a8) (_J 37 (_V 4 0x104012501030102) (_J 37 (_V 12 0x204052503220203011b05160414050c0109022b142a2028) (_J 37 (_J 35 (_Z 18 35) (_J 35 (_V 3 0x12301140828) (_J 35 (_V 15 0x127270e0a105b0c2a502e70a8c65f42a20c4a0a850c8013c429e03360a6d0c602e3829419b90a08323028e3ddd0ab571c02a8) (_V 14 0x187428701270e9a0a102a242a509f10a8c4c442a20c4a0a850c8013c429e4318014a0a484e702820c8c0a3863802ad)))) (_J 37 (_V 5 0x12501220109012d022b) (_J 37 (_J 35 (_Z 18 35) (_J 35 (_V 3 0x12301140828) (_J 35 (_Z 35 37) (_V 16 0x187428701270e9a0a1051e82a313110a8831282a1432004f10a790c602a24296014a0a484e702820c8c0a382a2428c0e570ab4a8902aa)))) (_J 37 (_V 16 0x127270e0a109c502a533820a8831282a104f10a785b0c29601d00a4866e42820c8c0a385b0c28c20710a259fc02ad862c40e20aad6c302aa) (_J 37 (_J 35 (_Z 18 35) (_J 35 (_V 3 0x12301140828) (_J 35 (_V 7 0x306052504230522011b04142028) (_V 16 0x187428701270e9a0a1051e82a313110a8831282a1432004f10a790c602a24296014a0a484e702820c8c0a382a2428c0e570ab4a8902aa)))) (_J 37 (_Z 18 37) (_J 37 (_V 3 0x12501140828) (_J 37 (_V 18 0x127270e0a109b442a55a960a8831282a1432004f10a789c5029816c30a59316029419b90a08323028e16c30a311e142898f040ab63c282ab5b0c0aa8098b003a8) (_J 37 (_J 35 (_Z 18 35) (_J 35 (_V 3 0x12301140828) (_J 35 (_V 7 0x306052509230522011b05190612) (_V 16 0x187428701270e9a0a1051e82a313110a8831282a1432004f10a790c602a24296014a0a484e702820c8c0a382a2428c0e570ab4a8902aa)))) (_V 18 0x149f0d182843d720a96d4dc2a2014f0a8062d429e26d10a6c053c29871cf0a5a5348294809d0a08faf028e71cf0a302100289f9480ab442002ab01c73c0ea8129a403a8)))))))))))))))))) (_E (_v 15) 0 (_V 4 0x11e011310290828) (_E (_v 14) 2 (_V 15 0x111242871cd90a14189d56342a249bc0a8406482a09bbc0a0c74ec29a6218138a0a5158342824b480a3804c028a9c500aa80769803a9) (_E (_v 1) 0 (_E (_v 16) (-1) (_V 3 0x120010a022c) (_E (_v 12) 3 (_V 18 0x11e142874c430a14149c4c482a23d720a856b38283132b0a645ac429374ec0a44faf028e1d3b0a3474ec28b132b0a2ba7602ad029e0ab0e4602abb5880aa8062d403a9) (_E (_v 7) 8 (_V 17 0x274028701270c9a0a8831282a103210a789b0828309a40a680c8c2960c9f0a08323028f03230a3019dc2880cee0ab864602ad862c034a0aac74002a9) (_E (_v 14) 3 (_V 19 0xc4402878df70a14149cf5c82a1014f0a8062d429efa0309610a6c053c2980faf0a587c4829401680a08faf028f0faf0a306f8028937c00ab9f5e02ad4e250aafe2402af) (_V 14 0x44490a1c7364285062755ef0a8926f02a11da60a7a65c0283311b1ca80a682870293560d0a092d2028e03240ab143802af))))) (_E (_v 7) 7 (_V 10 0x30601040503011a01190213010a0308062c102a) (_E (_v 14) 3 (_E (_v 16) 0 (_V 16 0x5b0c2870227435d0a8862502a109df0a80278829e0cf00a0c277c298101e0a51351828219180a3874ec28912b20aba03c02ad3a760ab0c25c2ab) (_E (_v 10) 8 (_V 16 0x9c5028703274c5e0a8893782a109630a789c982834c6d0a08969028e09df0a34277c28b132b0a249df02af01920ab899582ac26560aad5c002a9) (_V 16 0x89d1900284449c0a8862502a109e20a783cf429b01f70a68b61829639540a522b9828219180a38b61828cb6180abc04302ae01caa00eb55dd02ab))) (_V 15 0x11124287062772660a8926f02a101920a80769829e9bbc0a0c74ec29a62180a1c0a4dcb982824b480a3804c028a50e00ab473642ab))))))) 40 ⟨⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr3,⟨rr4,rr5⟩⟩⟩,⟨⟨rr6,⟨rr9,rr10.1⟩⟩,⟨rr10.2,⟨rr11,rr12⟩⟩⟩⟩,⟨⟨⟨rr14.1,⟨rr14.2,rr15⟩⟩,⟨rr16,⟨rr17.1,rr17.2⟩⟩⟩,⟨⟨rr20,⟨rr21.1,rr21.2⟩⟩,⟨rr22.1,⟨rr22.2,rr23⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr24.1,⟨rr24.2,rr25⟩⟩,⟨rr26,⟨rr27,rr30.1⟩⟩⟩,⟨⟨rr30.2,⟨rr31.1,rr31.2⟩⟩,⟨rr33,⟨rr36,rr37⟩⟩⟩⟩,⟨⟨⟨rr38,⟨rr39,rr41⟩⟩,⟨rr42,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (r)) (_L (k))) (_B 7 (_L (w)) (_B 8 (_L ((r-e)/2)) (_L (a)))))) (_B 13 (_B 11 (_B 10 (_L (u)) (_L (z/4))) (_B 12 (_L (g)) (_L (D)))) (_B 15 (_B 14 (_L (g/16)) (_L (a/2))) (_B 16 (_L (cr)) (_B 17 (_L (pure)) (_L (out))))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_n 0) (_v 2))) (_L (_le (_v 3) (_n 1))))) (_B 6 (_B 5 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_a (_v 5) (_v 0))))) (_B 7 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))) (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7))))))) (_B 12 (_B 10 (_B 9 (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))) (_L (_le (_n 0) (_v 8)))) (_B 11 (_L (_le (_m 4 (_s (_v 9) (_v 10))) (_a (_s (_v 5) (_v 4)) (_v 6)))) (_L (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 4 (_s (_v 9) (_v 10))))))) (_B 14 (_B 13 (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 11))) (_m 2 (_v 6))) (_v 5)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 5))))) (_L (_le (_n 0) (_v 11)))) (_B 15 (_L (_le (_v 11) (_n 0))) (_L (_le (_v 6) (_a (_v 4) (_v 0)))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_al (_le (_s (_s (_v 4) (_v 5)) (_v 6)) (_m 4 (_v 12))) (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 4 (_v 12))))) (_L (_al (_le (_v 4) (_n 0)) (_al (_le (_n 2) (_v 4)) (_al (_le (_v 6) (_n 0)) (_le (_n 2) (_v 6))))))) (_B 19 (_L (_al (_le (_m 2 (_v 6)) (_a (_v 4) (_m 2 (_v 0)))) (_le (_a (_v 6) (_v 3)) (_a (_a (_v 4) (_v 11)) (_v 0))))) (_L (_le (_m 16 (_v 13)) (_v 11))))) (_B 22 (_B 21 (_L (_le (_v 11) (_a (_m 16 (_v 13)) (_n 8)))) (_L (_le (_m 2 (_v 14)) (_v 8)))) (_B 23 (_L (_le (_v 8) (_a (_m 2 (_v 14)) (_n 1)))) (_L (_le (_n 0) (_v 15)))))) (_B 28 (_B 26 (_B 25 (_L (_le (_n 0) (_v 16))) (_L (_le (_n 0) (_v 17)))) (_B 27 (_L (_al (_le (_v 6) (_n 0)) (_al (_le (_n 1) (_v 0)) (_le (_n 2) (_v 8))))) (_L (_al (_le (_v 3) (_n 0)) (_le (_a (_v 0) (_v 2)) (_n 0)))))) (_B 30 (_B 29 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m 2 (_v 1))) (_m 9640 (_v 2))) (_m 1879 (_v 5))) (_m 1883 (_v 4))) (_m (-2499) (_v 3))) (_m (-1875) (_v 6))) (_m (-623) (_v 11))) (_m 625 (_m 4 (_v 12)))) (_m 938 (_m 16 (_v 13)))) (_m 3750 (_v 15))) (_m 10000 (_v 16))) (_m 3750 (_v 17))) (_n 0))) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 12 (_J 16 (_J 27 (_E (_v 13) (-1) (_V 3 0x114010d101d) (_V 15 0x1388285011c09c30a6c3a9829927100a603a9829725a80a0809c429009cc0a3c099c28e040c04090201186b0a00ea8029d)) (_E (_v 13) (-1) (_V 3 0x114010d101d) (_E (_v 7) (-1) (_V 4 0x10401030107021e) (_J 18 (_J 26 (_V 15 0x4e60a14047026c829a0ea60a649c402980ea60a5c96a0282091202710a4009bc28e09c30a200804888428013860a78ea8029d) (_J 26 (_V 3 0x11b011a0102) (_V 16 0x9bf0a0c0470139829a0ea60a649c402980ea60a5c96a028209c80a4809c4290075d0a34139828c0408020113890a002078ea8029d))) (_V 15 0x4e20a1404703a9829927100a603a9829725a80a08270c29202710a40243c30a828e040c04090201186b0a00ea8029d))))) (_J 27 (_E (_v 13) (-1) (_V 3 0x114010d101d) (_V 15 0x2710285011c09c30a6c3a9829927100a603a9829725a80a0809c429004ea0a3c099c28e040c04090201186b0a00ea8029d)) (_E (_v 13) (-1) (_V 3 0x114010d101d) (_E (_v 7) (-1) (_V 4 0x10401030107021e) (_E (_v 3) 0 (_V 15 0x2710285011c0ea60a649c402980ea60a5c96a028202710a4013a828f02670a3810301024080461ac28009c30a7cea8029d) (_E (_s (_v 9) (_v 10)) (-1) (_V 16 0xeae0a14270c283011c0ea60a649c402980ea60a5c96a028202710a40099c28e040c04ea0a2c1024080461ac28013a80a80ea8029d) (_J 26 (_V 16 0x11c0eaa0a683a9829927100a603a9829725a80a0809c4290026f0a38272028a0eb20a2008049c6428027200a8013bc29f1d640a78ea8029d) (_J 26 (_V 3 0x11b011a0102) (_J 18 (_V 16 0x1d490a0c0c703ae829a2bf20a65d4c02982bf20a5dc3e02821d5c0a481d4c29016270a343ae828c0e9e0a281804ea4c2803a780a82bf8029d) (_V 16 0x11c041a0ea60a649c402980ea60a5c96a02820eae0a4809c429011150a381030271028a0201186b0a009c402a004eb0a7cea8029d)))))))))) (_J 16 (_E (_v 13) (-1) (_V 3 0x114010d101d) (_E (_v 7) (-1) (_V 4 0x10401030107021e) (_J 18 (_J 17 (_V 15 0x1398285011c0ea60a649c402980ea60a5c96a028204e20a48136429102710a4009bc28e09c30a20080461bc28013860a78ea8029d) (_J 17 (_V 14 0x139828613860a0c087075302994e200a6075302975ee80a081d442920c470a44138829004de0a3813a828130de0a01d50029d) (_J 17 (_V 15 0x4e60a1404703a9829927100a603a9829725a80a08244826c829102710a4009bc28e09c30a200804888428013860a78ea8029d) (_V 14 0x9cc28609c30a0c04703a9829927100a603a982972f740a0827302920c470a4409c4290026f0a3809d42810c280a00ea8029d)))) (_V 14 0x4e60a14201004703a9829927100a603a9829725a80a08270c29202710a40043c30c828e0201186f0a00ea8029d)))) (_E (_v 13) (-1) (_V 3 0x114010d101d) (_E (_v 7) (-1) (_V 4 0x10401030107021e) (_J 17 (_V 15 0x2720285011c0ea60a649c402980ea60a5c96a028209bb0a4409c429004e20a3c09bc28e09c30a20080461bc28013860a78ea8029d) (_J 17 (_V 14 0xeaa0a187524283031c2bf20a65d4c02982bf20a5eae802820ec00a441d4c290074d0a3808303ac0281494d0a02bf8029d) (_J 17 (_V 15 0x1605011c0ea60a649c402980ea60a5c96a02820e940a4409c4290026f0a38136428c09c30a2008049c0c28013860a78ea8029d) (_V 14 0x139028609c30a0c04703a9829927100a603a9829739380a0813b029102710a4013a828f026f0a38139828113830a00ea8029d)))))))) 29 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr3,rr6⟩⟩,⟨⟨rr7,rr8⟩,⟨rr9,rr10.1⟩⟩⟩,⟨⟨⟨rr10.2,rr11⟩,⟨rr14.1,rr14.2⟩⟩,⟨⟨rr18,rr20.1⟩,⟨rr20.2,rr21⟩⟩⟩⟩,⟨⟨⟨⟨rr25,rr27⟩,⟨rr28,rr30.1⟩⟩,⟨⟨rr30.2,rr31.1⟩,⟨rr31.2,rr32⟩⟩⟩,⟨⟨⟨rr34,rr35⟩,⟨rr36,rr37⟩⟩,⟨⟨rr38,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 10 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_B 4 (_L (e)) (_L (k))))) (_B 7 (_B 6 (_L (w)) (_L (r))) (_B 8 (_L ((r-e)/2)) (_B 9 (_L (z)) (_L (u)))))) (_B 15 (_B 12 (_B 11 (_L (D)) (_L (u/2))) (_B 13 (_L (g)) (_B 14 (_L (g/8)) (_L (a))))) (_B 17 (_B 16 (_L (g/16)) (_L (a/2))) (_B 18 (_L (cr)) (_B 19 (_L (pure)) (_L (out))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_n 0) (_v 2))) (_B 4 (_L (_le (_v 3) (_n 1))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 7 (_B 6 (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3))))) (_B 8 (_L (_le (_n 0) (_v 8))) (_B 9 (_L (_le (_m 4 (_v 9)) (_a (_s (_a (_v 8) (_v 4)) (_v 6)) (_v 5)))) (_L (_le (_a (_s (_a (_v 8) (_v 4)) (_v 6)) (_v 5)) (_m 4 (_v 9)))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_g (_n 1)) (_v 10))) (_L (_le (_s (_m 2 (_v 11)) (_v 9)) (_v 10)))) (_B 13 (_L (_le (_m 2 (_v 11)) (_v 9))) (_B 14 (_L (_le (_v 9) (_a (_m 2 (_v 11)) (_n 1)))) (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_al (_le (_a (_m 2 (_v 5)) (_v 3)) (_a (_a (_v 6) (_m 2 (_v 12))) (_m 2 (_v 0)))) (_le (_a (_m 10 (_v 5)) (_m 4 (_v 3))) (_a (_a (_a (_m 8 (_v 6)) (_m 8 (_v 12))) (_m 10 (_v 0))) (_n 4))))))))) (_B 18 (_B 16 (_L (_le (_n 8) (_v 12))) (_B 17 (_L (_le (_m 8 (_v 13)) (_v 12))) (_L (_le (_v 12) (_m 8 (_v 13)))))) (_B 19 (_L (_le (_n 0) (_v 8))) (_B 20 (_L (_le (_v 8) (_n 0))) (_L (_le (_v 12) (_v 6)))))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L (_al (_le (_m 2 (_v 12)) (_a (_v 5) (_v 6))) (_le (_s (_m 2 (_v 12)) (_v 0)) (_v 6)))) (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_bo (_le (_v 5) (_s (_a (_m 2 (_v 12)) (_v 14)) (_v 6))) (_le (_s (_a (_m 2 (_v 12)) (_v 14)) (_v 6)) (_v 5)))))) (_B 24 (_L (_le (_v 5) (_a (_m 2 (_v 6)) (_v 0)))) (_B 25 (_L (_le (_m 16 (_v 15)) (_v 12))) (_L (_le (_v 12) (_a (_m 16 (_v 15)) (_n 8))))))) (_B 29 (_B 27 (_L (_le (_m 2 (_v 16)) (_v 14))) (_B 28 (_L (_le (_v 14) (_a (_m 2 (_v 16)) (_n 1)))) (_L (_le (_n 0) (_v 17))))) (_B 30 (_L (_le (_n 0) (_v 18))) (_B 31 (_L (_le (_n 0) (_v 19))) (_L (_al (_le (_v 12) (_n 7)) (_al (_le (_n 9) (_v 12)) (_al (_le (_v 6) (_n 7)) (_le (_v 5) (_a (_a (_v 6) (_n 4)) (_v 0))))))))))) (_B 37 (_B 34 (_B 33 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_v 14) (_n 0)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 2)) (_le (_n 1) (_v 17))))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m 2 (_v 1))) (_m 9640 (_v 2))) (_m 1879 (_v 4))) (_m 1883 (_v 6))) (_m (-2499) (_v 3))) (_m (-1875) (_v 5))) (_m (-623) (_v 12))) (_m 625 (_m 4 (_v 10)))) (_m 938 (_m 16 (_v 15)))) (_m 3750 (_v 17))) (_m 10000 (_v 18))) (_m 3750 (_v 19))) (_n 0)))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_E (_v 13) 1 (_J 21 (_E (_v 0) 0 (_E (_v 7) 3 (_V 5 0x1030114010f01050224) (_J 22 (_E (_v 3) 0 (_V 14 0x1d5c28402211d4c0a79388029d1d4c0a701d5029968ac0a081d3c29607670a50277428f13880a281d6c28130de0a004e182a5) (_E (_v 9) 0 (_V 16 0x757028430cf0a0c148524f829ec3500a7524f829c12520a6404c6e03820ec20a548eac28f30d40a28581428916050a1c75982816b690a0160502a6) (_E (_v 4) 4 (_V 11 0x1040402011301080106010103270426012502240323) (_E (_v 9) 1 (_V 17 0x26ec28301210ea60a789c4029d0ea60a700ea829925a80a0804ec28f09c40a281d4c28907530a1c201808049c642800eaa0a9c409075302a8) (_V 17 0x26ec28301210ea60a789c4029d0ea60a700ea829925a80a083aa829607570a4c04ec28f09c40a281d5c28808060201186f0a00409075702a8))))) (_E (_v 16) 0 (_E (_v 9) 1 (_J 32 (_V 16 0x3aa828403211d490a80afc829e75300a74afc829c0afe0a66ae802820ec20a5049cc28f1d4c0a281d3c289074f0a1c3ac0281494d0a0074f02a7) (_J 32 (_V 19 0x13990a1014843a1c2a0493e0a7b0d4029d493e0a704948299010aac0e083a1c29616e70a44c35028a027f0a2409fc28730cf0a184e8c28188b20a0027f02a7619e0a92dce02a2) (_J 32 (_Z 35 32) (_J 32 (_V 17 0xeaa0a103a1c2830321aba00a80afc829e75300a74afc829c0afe0a640ec428f1d4c0a281d3c289074f0a1c3b082860eb00a0525342801d3c0a9c76102a4) (_V 19 0x1c190a105b9c283062157e40a815f9029eea600a740ec429b15fc0a6405495038203b10a58ea6028a0c280a2430a028723ab0a187094281964b0a00c2802a707620a991d582a4))))) (_V 20 0x1210ea60a789c4029d0ea60a703aa829b03aa0a6496a02820eaa0a584e6429407570a4c220029109c40a281d5c28809c30a1808049c642801d5c0a9c75502a613860a9110002a2)) (_E (_v 9) 1 (_J 32 (_V 18 0x7570284052130cf0a8124f829ec3500a7524f829c0ec20a6849482990131b80e083b082a523ab0a3cc35028a16050a2458142871d660a05ada428058140a9c76102a6) (_J 32 (_V 3 0x120011a0226) (_J 32 (_Z 35 32) (_J 32 (_V 18 0x757028430cf0a0c148404c6e03a0493e0a7b0d4029d493e0a703b0829a12520a643b082a523ab0a3cc35028a16050a2458142871d660a05ada428058140a9c76102a6) (_V 18 0x757028430cf0a0c148524f82a0493e0a7b0d4029d0ec20a6849482990131b80e083b082a523ab0a3cc35028a16050a2458142871d660a05ada428058140a9c76102a6))))) (_E (_v 16) 1 (_E (_v 11) 0 (_V 3 0x10d01270229) (_E (_v 9) 2 (_J 32 (_V 17 0xeaa0a100c8475242a02bf20a79d4c029d2bf20a702bf8299aba00a083b0829412730a3c753028b074f0a241d3c2870eb00a0525342803a880aa8ea602a9) (_J 32 (_V 3 0x120011a0226) (_J 32 (_Z 35 32) (_J 32 (_V 18 0x3aa82840e870a0c0c86ae802a02bf20a79d4c029d2bf20a702bf829903b10a3c753028b074f0a241d3c2870ec20a183ac0281494d0a0076102a43a880aa8ea602a9) (_V 21 0x13990a10148524f82a0493e0a7b0d4029d0e870a6c4948299010aac0e083a1c29616e70a44c35028b027f0a2409fc28730cf0a184e8c28188b20a0074382a8619e0a92dce02a23ad00aa986a02a9))))) (_V 20 0x1210ea60a789c4029d0ea60a703aa829b03aa0a6496a02820eaa0a584e6429407570a4c220029109c40a281d5c28809c30a1808049c642801d540aa04e182a444000a8875702aa))) (_E (_v 9) 2 (_E (_v 7) 4 (_J 32 (_V 14 0x1040520031a04020325060f0209020705050101062803230a2a0829) (_J 32 (_V 3 0x120011a0228) (_J 32 (_Z 35 32) (_J 32 (_V 17 0xeaa0a103a1c2830321aba00a80afc829e75300a74afc829c0afe0a640ec428f1d4c0a281d3c289074f0a1c3b082860eb00a0525342801d840a9074f02a9) (_V 17 0xeaa0a103a1c28303212bf20a80afc829e75300a742bf8299aba00a080ec428f1d4c0a281d3c289074f0a1c3b082860eb00a0525342801d840a9074f02a9))))) (_J 32 (_V 17 0xeaa0a100c843a1c2a02bf20a79d4c029d2bf20a702bf8299aba00a080ec428f1d4c0a281d3c289074f0a1c3b082860eb00a0525342801d840aa874f02a9) (_J 32 (_V 3 0x120011a0228) (_J 32 (_Z 35 32) (_J 32 (_V 17 0xeaa0a103a1c2830321aba00a80afc829e75300a74afc829c0afe0a640ec428f1d4c0a281d3c289074f0a1c3b082860eb00a0525342801d840aa874f02a9) (_V 17 0xeaa0a103a1c28303212bf20a80afc829e75300a742bf8299aba00a080ec428f1d4c0a281d3c289074f0a1c3b082860eb00a0525342801d840aa874f02a9)))))) (_J 31 (_Z 15 31) (_J 31 (_V 3 0x11f01110822) (_J 31 (_V 3 0x11f0114010f) (_J 32 (_V 16 0x484270c2a00eaa0a7c3a9829e27100a743a9829c03aa0a6496a0282081407570a4c050c28f09c40a281d5c2880201186f0a0075702a9) (_J 32 (_V 3 0x120011a0228) (_J 32 (_Z 35 32) (_J 32 (_V 15 0x7570a10307c283022168ac0a801d3c29f1d4c0a79388029d1d4c0a701d5029902760a3c4e2028a07670a181d6c28130de0a003b382a4) (_V 17 0x26ec28301210ea60a803aa829f0ea60a789c4029d03aa0a6496a028207570a4c04ec28f09c40a281d5c28808060201186f0a00409075702a9)))))))))))))) (_J 31 (_Z 15 31) (_J 31 (_V 3 0x11f01110822) (_J 31 (_V 3 0x11f0114010f) (_V 14 0x1d5c28413860a0c08841d3c29f1d4c0a79388029d1d4c0a701d5029968ac0a081d9c29409dd0a3c4e2028a075b0a04c3782a3))))) (_J 14 (_V 14 0x1d5c28413860a0c0884753029e4e200a74753029c07540a65a2b028207670a54451028f074f0a384e2028a075b0a04a5dc280) (_J 14 (_V 14 0x3ab82841fbd0a0c1084ea6029e9c400a74ea6029c0ea80a674560282161d0a548a2028f074f0a389c4028a0eb60a052e7c280) (_V 14 0x12598284a6000a0c50840493e039e030d400e740493e039c49480a64105ae038258a40a563db028f074f0a3b0d4028a498e0a04064020380)))) (_J 22 (_V 15 0x7570a104e1828302211d4c0a79388029d1d4c0a701d5029968ac0a081d3c29607670a50277429013880a281d6c28130de0a013ba02a2) (_J 32 (_J 14 (_V 15 0x7570a1008844e182a01d4c0a79388029d1d4c0a701d5029968ac0a081d9c29409dd0a401d3c28e13880a281d6c28130de0a013ba02a2) (_J 14 (_V 15 0xeae0a1010847ef42a03a980a7a710029d3a980a703aa0299d1580a0858742940c6b0a401d3c28e27100a283ad828161bc0a018d602a2) (_V 15 0x49660a10508698002a00124f80e780c350039d0124f80e7125202990416b80e09629029436c80a401d3c28ec3500a29263828101e8ac0e0006d9003a2))) (_J 32 (_V 16 0x1d5c28413860a0c08841d3c2a01d4c0a79388029d1d4c0a701d5029968ac0a081d3c29616050a50277429013880a281d6c281382d0a013ba02a2) (_J 32 (_J 14 (_V 15 0x7570a104e18283022130de0a80753029e4e200a74753029c07540a65a2b028207670a502774290074f0a384e2028a075b0a053ba02a2) (_J 14 (_V 15 0xeae0a107ef4283042161bc0a80ea6029e9c400a74ea6029c0ea80a674560282161d0a5031ac290074f0a389c4028a0eb60a058d602a2) (_V 15 0x49660a129800283142101e8ac0e800493e039e030d400e740493e039c49480a64105ae038258a40a50db20290074f0a3b0d4028a498e0a0406d9003a2))) (_J 32 (_V 15 0x1d5c28413860a0c0885a2b02a01d4c0a79388029d1d4c0a701d50299074f0a5c60500a3829013880a281d6c28130de0a0051c02a2) (_J 14 (_V 15 0x7570a104e1828302211d4c0a80753029e4e200a741d5029968ac0a081d9c29409dd0a401d3c28e13880a281d6c28130de0a013ba02a2) (_J 14 (_V 15 0xeae0a107ef428304213a980a80ea6029e9c400a743aa0299d1580a0858742940c6b0a401d3c28e27100a283ad828161bc0a018d602a2) (_V 15 0x49660a12980028314210124f80e800493e039e030d400e7525202990416b80e09629029436c80a401d3c28ec3500a29263828101e8ac0e0006d9003a2))))))))) 34 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr3,⟨rr6,rr9⟩⟩⟩,⟨⟨rr10.1,rr10.2⟩,⟨rr12,⟨rr14.1,rr14.2⟩⟩⟩⟩,⟨⟨⟨rr15,rr16⟩,⟨rr17.1,⟨rr17.2,rr19⟩⟩⟩,⟨⟨rr20,⟨rr21.1,rr21.2⟩⟩,⟨rr22.1,⟨rr22.2,rr24⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr25,rr27⟩,⟨rr28,⟨rr31.1,rr31.2⟩⟩⟩,⟨⟨rr32.1,⟨rr32.2,rr33⟩⟩,⟨rr35,⟨rr36,rr38⟩⟩⟩⟩,⟨⟨⟨rr39,rr43⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 10 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_B 4 (_L (e)) (_L (r))))) (_B 7 (_B 6 (_L (k)) (_L (w))) (_B 8 (_L ((r-e)/2)) (_B 9 (_L (a)) (_L (u/2)))))) (_B 15 (_B 12 (_B 11 (_L (u)) (_L (g))) (_B 13 (_L (g/8)) (_B 14 (_L (n)) (_L (g/16))))) (_B 18 (_B 16 (_L (a/2)) (_B 17 (_L (cr)) (_L (pure)))) (_B 19 (_L (out)) (_B 20 (_L (n/2)) (_L (D))))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_n 0) (_v 2))) (_L (_le (_v 3) (_n 1))))) (_B 6 (_B 5 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_a (_v 5) (_v 0))))) (_B 7 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))) (_B 8 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))))))) (_B 13 (_B 11 (_B 10 (_L (_le (_n 0) (_v 8))) (_L (_le (_m 2 (_v 9)) (_v 10)))) (_B 12 (_L (_le (_v 10) (_a (_m 2 (_v 9)) (_n 1)))) (_L (_le (_n 8) (_v 11))))) (_B 15 (_B 14 (_L (_le (_m 8 (_v 12)) (_v 11))) (_L (_le (_v 11) (_m 8 (_v 12))))) (_B 16 (_L (_le (_v 5) (_s (_v 4) (_v 6)))) (_B 17 (_L (_le (_s (_v 4) (_v 6)) (_v 5))) (_L (_le (_v 10) (_n 0)))))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L (_le (_n 0) (_v 10))) (_L (_le (_n 1) (_v 13)))) (_B 21 (_L (_al (_le (_s (_s (_a (_v 8) (_m 2 (_v 11))) (_v 6)) (_v 4)) (_m 4 (_v 13))) (_le (_s (_s (_m 2 (_v 11)) (_v 4)) (_v 0)) (_m 8 (_v 13))))) (_L (_le (_m 16 (_v 14)) (_v 11))))) (_B 24 (_B 23 (_L (_le (_v 11) (_a (_m 16 (_v 14)) (_n 8)))) (_L (_le (_m 2 (_v 15)) (_v 8)))) (_B 25 (_L (_le (_v 8) (_a (_m 2 (_v 15)) (_n 1)))) (_B 26 (_L (_le (_n 0) (_v 16))) (_L (_le (_n 0) (_v 17))))))) (_B 32 (_B 29 (_B 28 (_L (_le (_n 0) (_v 18))) (_L (_le (_m 2 (_v 19)) (_v 13)))) (_B 30 (_L (_le (_v 13) (_a (_m 2 (_v 19)) (_n 1)))) (_B 31 (_L (_le (_m 2 (_v 19)) (_v 20))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m 2 (_v 1))) (_m 9640 (_v 2))) (_m 1879 (_v 5))) (_m 1883 (_v 4))) (_m (-2499) (_v 3))) (_m (-1875) (_v 6))) (_m (-623) (_v 11))) (_m 625 (_m 4 (_v 20)))) (_m 938 (_m 16 (_v 14)))) (_m 3750 (_v 16))) (_m 10000 (_v 17))) (_m 3750 (_v 18))) (_n 0)))))) (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))))) (_J 20 (_V 17 0x4da0a180a3428509c30a0c047c271029e09c40a743a9829b27100a683a9829903aa0a58e44028202710a5013a828f061d0a3009c428904dc0a0457f8280) (_E (_v 0) 0 (_E (_v 7) (-1) (_V 4 0x104010301070221) (_E (_v 19) 0 (_V 16 0x3aa82861d490a0c0c7c753029e76100a74afc829b75300a68afc82990afe0a5aae802820ec20a501d3c28f21350a303ac02813a8b0a02c6202a2) (_E (_v 3) 0 (_V 15 0xeaa0a142010047c271029e0ea60a6c9c4029a0ea60a640ea829625a80a081d4c28f013b0a30080461bc28009c30a8c4e202a2) (_E (_v 5) 0 (_V 9 0x10604020110010801010123022103200324) (_V 16 0x9bb0a0c047c271029e0ea60a6c9c4029a0ea60a640ea829625a80a081d4c28f013b0a30202008049c6428013880a8840843aa82a4))))) (_V 16 0x98428616310a144e18283021f13880a784e2029d1d4c0a6d388029a1d4c0a641d5029654d40a0809c42940c450a3c1d6028c02650a04b9b42a0))) 32 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr3,rr6⟩⟩,⟨⟨rr7,rr8⟩,⟨rr9,⟨rr10.1,rr10.2⟩⟩⟩⟩,⟨⟨⟨rr11,rr17.1⟩,⟨rr17.2,rr20⟩⟩,⟨⟨rr21.1,rr21.2⟩,⟨rr24.1,⟨rr24.2,rr26.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr26.2.1,rr26.2.2⟩,⟨rr27,rr30.1⟩⟩,⟨⟨rr30.2,rr31.1⟩,⟨rr31.2,⟨rr32,rr34⟩⟩⟩⟩,⟨⟨⟨rr35,rr36.1⟩,⟨rr36.2.1,⟨rr36.2.2,rr43⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 10 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_B 4 (_L (e)) (_L (k))))) (_B 7 (_B 6 (_L (w)) (_L (r))) (_B 8 (_L ((r-e)/2)) (_B 9 (_L (a)) (_L (z)))))) (_B 15 (_B 12 (_B 11 (_L (u)) (_L (D))) (_B 13 (_L (u/2)) (_B 14 (_L (g)) (_L (g/8))))) (_B 17 (_B 16 (_L (g/16)) (_L (a/2))) (_B 18 (_L (cr)) (_B 19 (_L (pure)) (_L (out))))))) (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 2))))) (_B 4 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_B 5 (_L (_le (_n 0) (_v 3))) (_L (_le (_v 3) (_n 1)))))) (_B 9 (_B 7 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_B 8 (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))))) (_B 10 (_L (_le (_n 0) (_v 8))) (_B 11 (_L (_le (_n 0) (_v 9))) (_L (_le (_m 4 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 4 (_v 10)))) (_B 14 (_L (_le (_g (_n 1)) (_v 11))) (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))))) (_B 16 (_L (_le (_m 2 (_v 12)) (_v 10))) (_B 17 (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1)))) (_L (_le (_n 8) (_v 13)))))) (_B 21 (_B 19 (_L (_le (_m 8 (_v 14)) (_v 13))) (_B 20 (_L (_le (_v 13) (_m 8 (_v 14)))) (_L (_le (_n 0) (_v 9))))) (_B 22 (_L (_le (_v 9) (_n 0))) (_B 23 (_L (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)))) (_L (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5)))))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_le (_v 5) (_s (_a (_m 2 (_v 6)) (_v 0)) (_m 4 (_v 2))))) (_B 26 (_L (_le (_m 5 (_v 5)) (_a (_a (_s (_a (_m 4 (_v 13)) (_m 4 (_v 6))) (_m 2 (_v 3))) (_m 5 (_v 0))) (_n 2)))) (_L (_le (_m 16 (_v 15)) (_v 13))))) (_B 28 (_L (_le (_v 13) (_a (_m 16 (_v 15)) (_n 8)))) (_B 29 (_L (_le (_m 2 (_v 16)) (_v 8))) (_L (_le (_v 8) (_a (_m 2 (_v 16)) (_n 1))))))) (_B 33 (_B 31 (_L (_le (_n 0) (_v 17))) (_B 32 (_L (_le (_n 0) (_v 18))) (_L (_le (_n 0) (_v 19))))) (_B 34 (_L (_le (_v 0) (_v 3))) (_B 35 (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 6) (_n 7)) (_le (_v 5) (_a (_a (_v 6) (_n 4)) (_v 0))))))) (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 2)) (_le (_n 1) (_v 17))))))))))) (_B 42 (_B 39 (_B 37 (_L (_al (_le (_v 0) (_g (_n 1))) (_al (_le (_n 1) (_v 0)) (_al (_le (_v 2) (_g (_n 1))) (_al (_le (_n 1) (_v 2)) (_al (_le (_v 4) (_n 6)) (_al (_le (_n 8) (_v 4)) (_al (_le (_v 6) (_n 6)) (_al (_le (_n 8) (_v 6)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 3)) (_al (_le (_v 5) (_n 11)) (_al (_le (_n 13) (_v 5)) (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 8) (_n 2)) (_al (_le (_n 4) (_v 8)) (_le (_n 1) (_v 18))))))))))))))))))) (_B 38 (_L (_al (_le (_v 4) (_n 6)) (_al (_le (_n 8) (_v 4)) (_al (_le (_v 6) (_n 5)) (_al (_le (_n 7) (_v 6)) (_al (_le (_v 3) (_g (_n 1))) (_al (_le (_n 1) (_v 3)) (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 2) (_v 8)) (_le (_n 1) (_v 19))))))))))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m 2 (_v 1))) (_m 9640 (_v 2))) (_m 1879 (_v 4))) (_m 1883 (_v 6))) (_m (-2499) (_v 3))) (_m (-1875) (_v 5))) (_m (-623) (_v 13))) (_m 625 (_m 4 (_v 11)))) (_m 938 (_m 16 (_v 15)))) (_m 3750 (_v 17))) (_m 10000 (_v 18))) (_m 3750 (_v 19))) (_n 0))))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0)))) (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))))))) (_E (_v 14) 1 (_E (_v 10) 2 (_E (_v 7) 2 (_V 13 0x10605050303070203170611020c020a0309050701010a290828) (_E (_v 0) 0 (_E (_v 7) 3 (_E (_v 3) 0 (_V 13 0x106040203170611020c020a030905070101052c0a2b032a0828) (_E (_v 10) 1 (_V 13 0x1060505040203170611020c020a030905070101082d0a2b032a) (_E (_v 12) 0 (_V 3 0x110022e012d) (_J 35 (_Z 44 35) (_J 35 (_V 20 0x1260eaa0a8c3a982a027100a7c3a9829e03aa0a6c96a02820eaa0a581d5c2951c190a4c271028e07570a2c7570288020127190a004e202ae13980ab44e642ac3ab80aa783202a7) (_J 35 (_Z 42 35) (_J 35 (_V 18 0x3aa82860e870a140c9aae802a32bf20a81d4c029f2bf20a782bf829b03b10a44753028e074f0a301d3c28a0ec20a203ac0281494d0a00ea602ae1d840aa4ea202a8) (_V 18 0x3aa82860e870a140c98afc82a32bf20a81d4c029f0afe0a6eae8028203b10a44753028e074f0a301d3c28a0ec20a203ac0281494d0a00ea602ae1d840aa4ea202a8)))))))) (_E (_v 16) 0 (_E (_v 10) 1 (_J 35 (_V 17 0xeaa0a180c983a1c2a32bf20a81d4c029f2bf20a782bf829baba00a080ec42911d4c0a341d3c28c074f0a283b082880eb00a0525342801d3c0ab476102ab) (_J 35 (_V 19 0x13990a1814983a1c2a3493e0a830d4029f493e0a78494829b010aac0e083a1c29616e70a4cc35028d027f0a3009fc28a30cf0a204e8c28188b20a0027f02ad619e0aaedce02a7) (_J 35 (_Z 42 35) (_J 35 (_V 17 0xeaa0a183a1c2850326aba00a8cafc82a075300a7cafc829e0afe0a6c0ec42911d4c0a341d3c28c074f0a283b082880eb00a0525342801d3c0ab476102ab) (_V 19 0x1c190a185b9c285062657e40a8d5f902a0ea600a7c0ec429d15fc0a6c05495038203b10a58ea6028d0c280a3030a028a23ab0a207094281964b0a00c2802ad07620ab11d582ab))))) (_V 20 0x13990a1004983a982a027100a7c3a9829e0eaa0a740ea829b25a80a083aa829607570a54706429309c40a341d5c28b1d5c0a2008049c642801d5c0ab475502ac3ab80aaf83202a7)) (_E (_v 10) 1 (_J 35 (_V 18 0x7570286052630cf0a8d24f82a0c3500a7d24f829e0ec20a70494829b0131b80e083b0829723ab0a44c35028d16050a30581428a1d660a05ada428058140ab476102ac) (_J 35 (_V 3 0x123011c022c) (_J 35 (_Z 42 35) (_J 35 (_V 18 0x757028630cf0a14149804c6e03a3493e0a830d4029f493e0a783b0829c12520a6c3b0829723ab0a44c35028d16050a30581428a1d660a05ada428058140ab476102ac) (_V 18 0x757028630cf0a14149924f82a3493e0a830d4029f0ec20a70494829b0131b80e083b0829723ab0a44c35028d16050a30581428a1d660a05ada428058140ab476102ac))))) (_E (_v 16) 1 (_E (_v 12) 0 (_V 3 0x110012d022f) (_J 35 (_V 18 0x3aa828603260e870a8cafc82a075300a7cafc829e0afe0a6eae8028203b10a44753028e074f0a301d3c28a0ec20a203ac0281494d0a0076102ab3a880aa0ea602af) (_J 35 (_V 3 0x123011c022c) (_J 35 (_Z 42 35) (_J 35 (_V 18 0x3aa82860e870a140c9aae802a32bf20a81d4c029f2bf20a782bf829b03b10a44753028e074f0a301d3c28a0ec20a203ac0281494d0a0076102ab3a880aa0ea602af) (_V 21 0x13990a18149924f82a3493e0a830d4029f0e870a74494829b010aac0e083a1c29616e70a4cc35028e027f0a3009fc28a30cf0a204e8c28188b20a0074382ae619e0aaceb402a8b7380a9d86a02af)))))) (_E (_v 7) 4 (_J 35 (_V 14 0x1060523031c040203170611020c020a05070101062e032a08280a2f) (_J 35 (_V 3 0x123011c022e) (_J 35 (_Z 42 35) (_J 35 (_V 17 0xeaa0a183a1c2850326aba00a8cafc82a075300a7cafc829e0afe0a6c0ec42911d4c0a341d3c28c074f0a283b082880eb00a0525342801d840aac74f02a8) (_V 17 0xeaa0a183a1c28503262bf20a8cafc82a075300a7c2bf829baba00a080ec42911d4c0a341d3c28c074f0a283b082880eb00a0525342801d840aac74f02a8))))) (_J 35 (_V 17 0xeaa0a180c983a1c2a32bf20a81d4c029f2bf20a782bf829baba00a080ec42911d4c0a341d3c28c074f0a283b082880eb00a0525342801d3c0aa076102af) (_J 35 (_V 3 0x123011c022e) (_J 35 (_Z 42 35) (_J 35 (_V 17 0xeaa0a183a1c2850326aba00a8cafc82a075300a7cafc829e0afe0a6c0ec42911d4c0a341d3c28c074f0a283b082880eb00a0525342801d3c0aa076102af) (_V 17 0xeaa0a183a1c28503262bf20a8cafc82a075300a7c2bf829baba00a080ec42911d4c0a341d3c28c074f0a283b082880eb00a0525342801d3c0aa076102af)))))))))) (_V 17 0xeaa0a183a1c28503262bf20a81d4c029f2bf20a782bf829baba00a080ec42911d4c0a341d3c28c074f0a283b082880eb00a0525342aa1d840aa474f02a8))) (_E (_v 0) 0 (_E (_v 7) 2 (_V 8 0x70501190517061105090907122a0529) (_J 37 (_V 11 0x5250321011905150413050b0108022a022914282027) (_J 37 (_E (_v 16) 0 (_E (_v 10) 3 (_J 35 (_V 17 0x4983aa82a509bb0a8c3a982a027100a7c3a9829e03aa0a6c96a0282013b0a44271028d07530a301d4c28a0808020127190a0075302ac102a) (_J 35 (_V 19 0x8984e642a509bb0a8c75302a04e200a7c753029e07540a6d2d4028209bb0a58440029313880a3413ac28c04eb0a284e1828804014e320a004eb02ac270c0aaa20002a7) (_J 35 (_Z 41 35) (_J 35 (_V 16 0x2b94286270c0a1410981e482a50101f80e8cea602a09c400a7cea6029e02760a743aa029b0ff10a6009d829627100a342bb42816bc40a0013b02ab) (_V 20 0x22613990a9475302a31d4c0a81388029f09bb0a741d5029b4b500a0826ec29611000a4c4e2028d04eb0a3013ac28a13860a20100538c828013ac0ab04dd82ab270c0aaa20002a7))))) (_V 20 0x13990a1004983a982a027100a7c3a9829e0eaa0a740ea829b25a80a083aa829607570a54706429309c40a341d5c28b1d5c0a2008049c642801d5c0ab075502ab3ab80aab83202a7)) (_E (_v 7) 3 (_J 35 (_V 9 0x723051c0119051706110907122c0a2b0529) (_J 35 (_V 3 0x123011c022b) (_J 35 (_Z 41 35) (_J 35 (_V 15 0x4438285012607570a950bd02a30ea60a809c4029f0ea60a780ea829b07530a6004ec29109c40a341d2c28702011fc60a003a582ac) (_E (_v 10) 3 (_V 17 0x26ec28501260eaa0a943a982a30ea60a809c4029f03aa0a6c96a0282013b0a44271028d07530a301d4c28a0808020127190a0040a875302ad) (_V 18 0x4a90a14149924f82a3493e0a830d4029f12520a6ef1202820eaa0a6492cc29534810a4cc35028d24b30a2c3b482880a017a2b0a0076902aa01a4080e9e4b302ad)))))) (_J 34 (_Z 17 34) (_J 34 (_V 3 0x12201130827) (_J 34 (_V 4 0x10401220108022c) (_J 35 (_V 15 0x4981d5c2a509bb0a8c1d4c2a20ea60a809c4029f0ea60a780ea829b25a80a0804ec29109c40a34202008047f18280102c) (_J 35 (_V 3 0x123011c022b) (_J 35 (_Z 41 35) (_J 35 (_V 15 0x7570a18307c285022668ac0a8c1d3c2a21d4c0a81388029f1d4c0a781d5029b02760a444e2028d07670a201d6c28130de0a003b382ac) (_V 15 0x26ec285012607570a943a982a307530a883a982a027100a7c0ea829b25a80a0804ec29109c40a34202008047f18280102c)))))))))) (_J 37 (_V 4 0x10401250108022a) (_J 37 (_E (_v 7) 3 (_J 35 (_V 4 0x12501230107022b) (_J 35 (_V 18 0x9c30a14049875702a50eaa0a8c3a982a027100a7c3a9829e03aa0a6c96a02820eaa0a581d5c2951c190a4c271028d07570a2c08049c642801d5c0aa383202a7) (_J 35 (_Z 41 35) (_J 35 (_V 16 0x7510a184e18285022686180a8c75302a04e200a7c753029e07540a6c1d842980c1502760a444e2028d0c0b07550a04c3782803028) (_J 36 (_Z 0 36) (_J 36 (_Z 41 36) (_J 36 (_Z 2 36) (_J 36 (_V 16 0x7510a184e18285022686180a9075302a31d4c0a81388029f07540a6c1d842980c1502760a444e2028d0c0b07550a04c3782803028) (_J 36 (_V 9 0x1060125032404020115010b010103290428) (_J 36 (_E (_v 10) 3 (_V 16 0x270c285012608250eaa0a903a982a30ea60a809c4029f03aa0a6c96a0282013b0a44271028d07530a301d4c28a020127190a0075302ac) (_V 17 0x4dec28505260ed20a9524f82a3493e0a830d4029f12520a6ef1202820eaa0a6492cc29534810a4cc35028d24b30a2c2805e8ac28001a4080e9e4b302ac)) (_J 36 (_Z 36 37) (_J 36 (_V 4 0x10501240107022b) (_J 36 (_V 4 0x12501240107022b) (_J 36 (_Z 36 5) (_J 36 (_V 16 0x9c30a1404983ac82a50eaa0a903a982a30ea60a809c4029f03aa0a6c96a028207570a5404ec29109c40a341d5c28b020127190a0075702a8) (_J 36 (_V 8 0x2050524011904130407082b05292027) (_J 36 (_Z 17 36) (_J 36 (_V 3 0x12401130827) (_J 36 (_V 18 0x9c30a14049875702a50eaa0a903a982a30ea60a809c4029f03aa0a6c96a02820eaa0a581d5c2951c190a4c271028d07570a2c08049c642801d5c0aa383202a7) (_J 36 (_V 8 0x70505240119051706110907122b0529) (_V 15 0x24b30a194c002850a262c520a94061a803a4927c0a8e49f02a024a40a6c082d70382074f0a6443b829361a80a34931c281f4560a021dc02a7))))))))))))))))))))) (_J 34 (_Z 17 34) (_J 34 (_V 3 0x12201130827) (_J 34 (_V 4 0x10401220108022b) (_J 35 (_V 17 0x49826ec2a30eaa0a883a982a027100a7c3a9829e03aa0a6c96a028207570a5404ec29109c40a341d5c28b08080201186f0a0040ac75702a8) (_J 35 (_V 19 0x4e6428401260eaa0a8c3a982a027100a7c3a9829e03aa0a6c96a02820eaa0a581d5c2951c190a4c271028d07570a2c7570288020127190a00eae02ab1d5c0aa383202a7) (_J 35 (_Z 41 35) (_J 35 (_V 15 0x7570a18307c285022668ac0a8c1d3c2a21d4c0a81388029f1d4c0a781d5029b02760a444e2028d07670a201d6c28130de0a003b382ab) (_V 17 0x26ec28501260ea60a8c3aa82a20ea60a809c4029f03aa0a6c96a028207570a5404ec29109c40a341d5c28b08080201186f0a0040ac75702a8))))))))) (_J 37 (_Z 37 4) (_J 37 (_J 35 (_Z 35 37) (_J 35 (_V 19 0x4984e642a50eaa0a8c3a982a027100a7c3a9829e03aa0a6c96a02820eaa0a581d5c2951c190a4c271028d07570a2c7570288020127190a00eae02aa1d5c0aa383202a7) (_J 35 (_Z 41 35) (_J 35 (_V 16 0x7510a184e18285022686180a8c75302a04e200a7c753029e07540a6c1d842980c1502760a444e2028d0c0b07550a04c3782803028) (_J 36 (_Z 0 36) (_J 36 (_Z 41 36) (_J 36 (_Z 2 36) (_J 36 (_V 16 0x7510a184e18285022686180a9075302a31d4c0a81388029f07540a6c1d842980c1502760a444e2028d0c0b07550a04c3782803028) (_J 36 (_V 11 0x3250524011905150413050b0108022a052914282027) (_J 36 (_E (_v 10) 3 (_V 17 0x26ec28501260eaa0a903a982a30ea60a809c4029f03aa0a6c96a0282013b0a44271028d07530a301d4c28a0808020127190a0040a875302ab) (_V 18 0x4a90a14149924f82a3493e0a830d4029f12520a6ef1202820eaa0a6492cc29534810a4cc35028d24b30a2c3b482880a017a2b0a0076902aa01a4080e9e4b302ab)) (_J 36 (_V 4 0x12501240108022a) (_J 36 (_J 34 (_Z 17 34) (_J 34 (_V 3 0x12201130827) (_J 34 (_Z 34 36) (_V 16 0x270c285012608240ea60a8c3aa82a20ea60a809c4029f03aa0a6c96a028207570a5404ec29109c40a341d5c28b0201186f0a0075702a8)))) (_J 36 (_Z 36 37) (_J 36 (_Z 36 5) (_J 36 (_V 17 0x49813bc2a50eaa0a903a982a30ea60a809c4029f03aa0a6c96a028207570a5404ec29109c40a341d5c28b0eb20a2008049c642801d640aa875702a8) (_J 36 (_J 34 (_Z 17 34) (_J 34 (_V 3 0x12201130827) (_J 34 (_V 7 0x225052404220119041305292027) (_V 16 0x270c285012608240ea60a8c3ac82a20ea60a809c4029f03aa0a6c96a028207570a5404ec29109c40a341d5c28b020118670a0075702a8)))) (_J 36 (_Z 17 36) (_J 36 (_V 3 0x12401130827) (_J 36 (_V 19 0x4984e642a50eaa0a903a982a30ea60a809c4029f03aa0a6c96a02820eaa0a581d5c2951c190a4c271028d07570a2c7570288020127190a00eae02aa1d5c0aa383202a7) (_J 36 (_J 34 (_Z 17 34) (_J 34 (_V 3 0x12201130827) (_J 34 (_V 7 0x225052409220119051706110529) (_V 17 0x270c285012604240ea60a8c3ab82a20ea60a809c4029f03aa0a6c96a0282041707570a54050c29109c40a341d5c28b0201186b0a0075702a8)))) (_V 16 0x92cc28626ae0a142898061a803a4927c0a8e49f02a024a40a6c082d70382074f0a6443b829361a80a34b14828824c70a07d15828058a40aaa1dc02a7))))))))))))))))))))) (_J 37 (_Z 17 37) (_J 37 (_V 3 0x12501130827) (_J 37 (_V 19 0x4e6428401260eaa0a943a982a027100a7c3a9829e03aa0a6c96a02820eaa0a581d5c2951c190a4c271028d07570a2c7570288020127190a00eae02aa1d5c0aa383202a7) (_J 37 (_E (_v 7) 3 (_J 35 (_V 8 0x52507230119051706110907122b0529) (_J 35 (_Z 35 37) (_J 35 (_Z 41 35) (_J 35 (_V 16 0x7510a184e18285022686180a8c75302a04e200a7c753029e07540a6c1d842980c1502760a444e2028d0c0b07550a04c3782803028) (_E (_v 3) 0 (_V 8 0x5250119051706110907072c122b0529) (_J 36 (_Z 0 36) (_J 36 (_Z 41 36) (_J 36 (_Z 2 36) (_J 36 (_V 16 0x7510a184e18285022686180a9075302a31d4c0a81388029f07540a6c1d842980c1502760a444e2028d0c0b07550a04c3782803028) (_J 36 (_V 11 0x524011905150413050b0108032c022a052914282027) (_J 36 (_E (_v 10) 3 (_V 17 0x26ec28501260eaa0a903a982a30ea60a809c4029f03aa0a6c96a0282013b0a44271028d07530a301d4c28a0808020127190a0040a875302ad) (_V 18 0x4a90a14149924f82a3493e0a830d4029f12520a6ef1202820eaa0a6492cc29534810a4cc35028d24b30a2c3b482880a017a2b0a0076902aa01a4080e9e4b302ad)) (_J 36 (_V 4 0x1240108012c022a) (_J 36 (_V 4 0x10501240107022b) (_J 36 (_Z 44 36) (_J 36 (_Z 36 5) (_J 36 (_V 17 0x4983aa82a40ea60a8c3a982a027100a7c0ea829b25a80a081d5c295013b0a44271028d07570a2c3ac8288020127190a0013bc2ac1d640aa875702a8) (_J 36 (_V 8 0x2050524011904130407082b05292027) (_J 36 (_Z 17 36) (_J 36 (_V 3 0x12401130827) (_J 36 (_V 19 0x4983aa82a40ea60a8c3a982a027100a7c0ea829b25a80a083aa829607570a54706429309c40a341d5c28b1d5c0a2008049c6428013990ab0eae02aa1d5c0aa383202a7) (_J 36 (_V 8 0x70505240119051706110907122b0529) (_V 16 0x5814286230f0a14189821dc2a5ea600a915f902a357e40a8057f029b013a040e08185029908770a5cea6028d0b5b0a2058442818a230a005ad82aa)))))))))))))))))))))) (_J 34 (_Z 17 34) (_J 34 (_V 3 0x12201130827) (_J 34 (_V 4 0x10401220108022b) (_J 35 (_V 17 0x49826ec2a30eaa0a883a982a027100a7c3a9829e03aa0a6c96a028207570a5404ec29109c40a341d5c28b08080201186f0a0040ac75702a8) (_J 35 (_Z 35 37) (_J 35 (_Z 41 35) (_J 35 (_V 15 0x7570a18307c285022668ac0a8c1d3c2a21d4c0a81388029f1d4c0a781d5029b02760a444e2028d07670a201d6c28130de0a003b382ab) (_V 17 0x26ec28501260ea60a8c3aa82a20ea60a809c4029f03aa0a6c96a028207570a5404ec29109c40a341d5c28b08080201186f0a0040ac75702a8))))))))) (_E (_v 16) 0 (_V 20 0x13990a1004983a982a527100a7c3a9829e0eaa0a740ea829b25a80a083aa829607570a54706429309c40a341d5c28b1d5c0a2008049c642801d540aaceae02aa1d5c0aa383202a7) (_E (_v 7) 3 (_J 35 (_V 9 0x723051c0119051706110907122c0a2b0529) (_J 35 (_V 3 0x123011c022b) (_J 35 (_Z 41 35) (_J 35 (_V 16 0x7510a184e1828502261d4c0a9618602a34e200a7c753029e07540a6c1d842980c1502760a444e2028d0c0b07550a04c3782803028) (_V 18 0x4a90a14149924f82a5493e0a8f0d4029f12520a6ef1202820eaa0a6492cc29534810a4cc35028d24b30a2c3b482880a017a2b0a0076902aa92cc0aa00690203a7))))) (_J 34 (_Z 17 34) (_J 34 (_V 3 0x12201130827) (_J 34 (_V 4 0x10401220108022c) (_V 17 0x26ec28501260ea60a943aa82a227100a7c3a9829e03aa0a6c96a028207570a5404ec29109c40a341d5c28b08080201186f0a0040b075702a8))))))))))))))))) (_E (_v 7) 2 (_V 17 0x619428501260ea60a809c4029f0ea60a780ea829b60500a083aa829807570a5404ec29109c40a341d5c28b0ea20a1c080475102aa186f0aa475702a8) (_V 18 0x4a90a14149924f82a0c3500a7d24f829e12520a6ef1202820eaa0a6492cc29534810a4cc35028d24b30a2c3b482880a011da40aa9e8ac2a992cc0aa00690203a7)))) (_E (_v 15) 0 (_V 4 0x11b011210280827) (_E (_v 14) 2 (_V 16 0x58142862be40a1418995f902a0ea600a7d5f9029e013a040e081d5c2990ec60a5c39a82933a980a343b1828916110a060f5028073500aa4057f003a8) (_E (_v 0) 0 (_E (_v 12) 3 (_E (_v 7) 8 (_V 15 0x10605050402031706120810020c020a0309050701010a2c102b032a3029) (_V 18 0x3aa82860e870a140c98afc82a075300a7cafc829e074d0a6eae802821d3c0a40753028d074f0a301d3c28a0ec20a203ac0281494d0a0076102ac3a780aacec402a8)) (_E (_v 3) 0 (_E (_v 7) 8 (_V 18 0x9cc28601260ea60a809c4029f0ea60a7809bc29b4cb80a081d4429802710a54271028e02710a2c135828702750a0461bc28009ac0ab43a642ac13880aac4ec02a8) (_E (_v 14) 3 (_V 19 0xc3f0a18149924f82a0c3500a7d24f829e12520a6fb51028207510a6430d4295171d0a4cc35028e0c350a2c4ee02880c490a05e8ac280b8e80ab89dc02ad0e750ab186a02ab) (_V 16 0x1d5c28602261d4c0a81388029f1d4c0a781d5029b86080a081d5c298081702860a484e2028d0809075b0a04c35828014300ab84e182ac))) (_E (_v 7) 7 (_V 9 0x70501190517061205090907122d052a3029) (_E (_v 14) 3 (_J 35 (_Z 44 35) (_J 35 (_V 20 0x1260eaa0a8c3a982a027100a7c3a9829e03aa0a6c96a02820eaa0a581d5c2951c190a4c4e6028f09c40a381d5c28b1d5c0a2008049c64280e0c80ab8eae02ad13990ab0eae02ab) (_J 35 (_Z 42 35) (_J 35 (_V 17 0x7510a184e18285022686180a8c75302a04e200a7c753029e04de0a6c1d842980c15300e13580a34302c1d5428130de0a0180ac9d802a8) (_V 19 0xc3f0a1839d42850526493e0a8d24f82a0c3500a7c494829bed440a081d442990c350a545c7429330d40a3830d428b13b80a2031242817a2b0a02e3a02ae27700ab586a02ab))))) (_E (_v 15) 1 (_V 4 0x11b0112082e102f) (_V 15 0x16050a18af90285062657e40a83a98029f57e40a7839a829b013a040e081d5c2990ec60a5cea6028d0ec60a24584428183d40a01e4802af)))))) (_V 15 0x7570a184e1828502261d4c0a81388029f1d4c0a78133829b86080a081d5c298081713880a3420241d6c28130d60aa8a1802a8))))) 39 ⟨⟨⟨⟨⟨rr0,⟨rr1,rr3⟩⟩,⟨rr4,⟨rr5,rr6⟩⟩⟩,⟨⟨rr9,⟨rr10.1,rr10.2⟩⟩,⟨rr11,⟨rr12,rr14.1⟩⟩⟩⟩,⟨⟨⟨rr14.2,⟨rr15,rr16⟩⟩,⟨rr17.1,⟨rr17.2,rr20⟩⟩⟩,⟨⟨rr21.1,⟨rr21.2,rr22.1⟩⟩,⟨rr22.2,⟨rr24.1,rr24.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr25,⟨rr26,rr30.1⟩⟩,⟨rr30.2,⟨rr31.1,rr31.2⟩⟩⟩,⟨⟨rr32,⟨rr34,rr35⟩⟩,⟨rr36,⟨rr37,rr38⟩⟩⟩⟩,⟨⟨⟨rr40,⟨rr41,rr42⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  exact _go 120 (_B 13 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (b)) (_L (v)))) (_B 4 (_L (e)) (_B 5 (_L (r)) (_L (k))))) (_B 9 (_B 7 (_L (w)) (_B 8 (_L ((r-e)/2)) (_L (a)))) (_B 11 (_B 10 (_L (u)) (_L (z/4))) (_B 12 (_L ((u-z/4)/2)) (_L (g)))))) (_B 19 (_B 16 (_B 14 (_L (D)) (_B 15 (_L (g/16)) (_L (a/2)))) (_B 17 (_L (cr)) (_B 18 (_L (pure)) (_L (out))))) (_B 22 (_B 20 (_L (M)) (_B 21 (_L (fer)) (_L ((r-fer)/2)))) (_B 24 (_B 23 (_L (sy)) (_L ((M-w)/2))) (_B 25 (_L (ch)) (_L ((r-fer)/2/2))))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_v 1) (_v 0))))) (_B 4 (_L (_le (_n 0) (_v 2))) (_B 5 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_v 3) (_n 1)))))) (_B 9 (_B 7 (_L (_le (_n 0) (_v 4))) (_B 8 (_L (_le (_n 0) (_a (_v 5) (_v 0)))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))))) (_B 10 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_B 11 (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))) (_L (_le (_n 0) (_v 8))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_m 4 (_s (_v 9) (_v 10))) (_a (_s (_v 5) (_v 4)) (_v 6)))) (_B 14 (_L (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 4 (_s (_v 9) (_v 10))))) (_L (_le (_m 2 (_v 11)) (_s (_v 9) (_v 10)))))) (_B 16 (_L (_le (_s (_v 9) (_v 10)) (_a (_m 2 (_v 11)) (_n 1)))) (_B 17 (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 12))) (_m 2 (_v 6))) (_v 5)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 5))))) (_L (_le (_n 0) (_v 12)))))) (_B 21 (_B 19 (_L (_le (_v 12) (_n 0))) (_B 20 (_L (_le (_v 6) (_a (_v 4) (_v 0)))) (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_n 2) (_v 4)) (_le (_v 6) (_n 0))))))) (_B 23 (_B 22 (_L (_al (_le (_s (_s (_v 4) (_v 5)) (_v 6)) (_m 4 (_v 13))) (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 4 (_v 13))))) (_L (_al (_le (_m 2 (_v 6)) (_a (_v 4) (_m 2 (_v 0)))) (_le (_a (_v 6) (_v 3)) (_a (_a (_v 4) (_v 12)) (_v 0)))))) (_B 24 (_L (_le (_m 16 (_v 14)) (_v 12))) (_L (_le (_v 12) (_a (_m 16 (_v 14)) (_n 8))))))))) (_B 38 (_B 31 (_B 28 (_B 26 (_L (_le (_m 2 (_v 15)) (_v 8))) (_B 27 (_L (_le (_v 8) (_a (_m 2 (_v 15)) (_n 1)))) (_L (_le (_n 0) (_v 16))))) (_B 29 (_L (_le (_n 0) (_v 17))) (_B 30 (_L (_le (_n 0) (_v 18))) (_L (_al (_le (_v 6) (_n 0)) (_al (_le (_n 1) (_v 0)) (_le (_n 2) (_v 8)))))))) (_B 34 (_B 32 (_L (_al (_le (_v 3) (_n 0)) (_le (_a (_v 0) (_v 2)) (_n 0)))) (_B 33 (_L (_le (_n 0) (_a (_v 19) (_v 0)))) (_L (_le (_n 0) (_a (_v 20) (_v 0)))))) (_B 36 (_B 35 (_L (_le (_v 20) (_v 4))) (_L (_le (_a (_v 20) (_m 2 (_v 21))) (_v 4)))) (_B 37 (_L (_le (_v 4) (_a (_v 20) (_m 2 (_v 21))))) (_L (_le (_v 22) (_n 1))))))) (_B 44 (_B 41 (_B 39 (_L (_le (_a (_v 8) (_v 19)) (_a (_m 2 (_v 20)) (_v 22)))) (_B 40 (_L (_le (_a (_m 2 (_v 20)) (_v 22)) (_a (_v 8) (_v 19)))) (_L (_le (_m 2 (_v 23)) (_s (_v 19) (_v 6)))))) (_B 42 (_L (_le (_s (_v 19) (_v 6)) (_a (_m 2 (_v 23)) (_n 1)))) (_B 43 (_L (_le (_a (_v 6) (_m 2 (_v 23))) (_v 24))) (_L (_le (_m 2 (_v 25)) (_v 21)))))) (_B 47 (_B 45 (_L (_le (_v 21) (_a (_m 2 (_v 25)) (_n 1)))) (_B 46 (_L (_al (_le (_a (_s (_s (_a (_a (_v 19) (_v 6)) (_v 20)) (_v 8)) (_v 12)) (_m 2 (_v 25))) (_v 24)) (_le (_s (_s (_m 2 (_v 4)) (_v 3)) (_v 8)) (_v 24)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 100009 (_v 0))) (_m (-367) (_v 1))) (_m (-93929) (_v 2))) (_m 49647 (_v 5))) (_m 24851 (_v 4))) (_m (-7194) (_v 3))) (_m (-38486) (_v 6))) (_m (-8028) (_v 12))) (_m 6822 (_m 2 (_v 15)))) (_m 8030 (_m 4 (_v 13)))) (_m 12798 (_m 16 (_v 14)))) (_m 23780 (_v 16))) (_m 175 (_v 17))) (_m 7546 (_v 18))) (_m 1734 (_v 24))) (_n 0))))) (_B 49 (_B 48 (_L _0) (_L _0)) (_B 50 (_L _0) (_L _0))))))) (_J 16 (_J 21 (_J 31 (_J 45 (_E (_v 14) (-1) (_V 3 0x1180111102f) (_J 30 (_J 20 (_E (_v 0) 0 (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_V 5 0x1290120011e01300232) (_V 18 0x4a530a2004b81b182aa1c1a0a7c75e829daf1c5ce40a6c7d78295459d0a5201c429303860a4837ac2900deb0a2d2390281273f0a000c7f803af0d8c0ac8d5302b1))) (_V 19 0x201c4286012e06c60aa81b182a906c60a80706829f01fad60e7875e829daf1c5ce40a6c6a9829a1f5e0a5405bba43940125c60e4405bc282a2910a42f4dc28b017e740ec00c7f803af)) (_V 21 0xa2910a2008b836302ad0d8c0ab01b182a4538e0a101b182a10d8c0a80e0d029fbb4b0a78ebd029d015e0a72e72029b354c0a68faf02950107a80e51311029227c00a2e7ecc2810164db0e0018ff003af)) (_J 30 (_V 21 0xa2910a213174286022e0d8c0ab436302ac06c60a914e3828406c60a8436302a038340a7ea64029e3af40a74057829cb9c80a6cd53029a3ebc0a56ed2c2934c440a489f0028b9fb30a0418ff003af) (_J 20 (_V 19 0x17a650e2014b887782aa21de0aa487782a08c820a7ef52429e93620a740dac29c01d0740e6e14f829a9cd60a540503e43940282350e4cb2d8292380b0a4005cce83818e0b0a003e7d803af) (_V 19 0xa2910a2008b836302aa0d8c0aa54e382840d8c0a80e0d029f354c0a78ebd029d015e0a72e72029b354c0a68faf0295c8d70ac00403883943eb80a4a7ecc281016ba10e0018ff003af))))) (_E (_v 14) (-1) (_V 3 0x1180111102f) (_J 30 (_E (_v 15) (-1) (_V 3 0x11a010b0230) (_J 20 (_V 18 0x24b8c288022e0d8c0ab412f42a204bd0a85170029f3af40a74057829cb9c80a6cfaf029592460a50045cf43931f5c0a40474028b90050a04e2bc2806a980ac018ff003af) (_V 17 0xa2910a2008b836302ad538e0a11170029f3af40a74057829cb9c80a6c363029a3ebc0a57235c2b1011bfa0e50fae02929fb30a0405e4b43804f800ac018ff003af))) (_J 30 (_V 17 0xa2910a214c8c286022e0d8c0ab54e3828445c00a7ec15829e3af40a74057829cb9c80a6cd53029a3ebc0a57235c2933eb80a489f0028b9fb30a0418ff003af) (_J 20 (_V 17 0x16cd90e2014b887782adae600a7eda0c29e93620a740dac29c01d0740e6e14f829a9cd60a5405dca439402c5f10e4c25e829153230a400596b838194d10a003e7d803af) (_V 17 0xa2910a2008b836302ad538e0a11170029f27c00a78ebd029d015e0a72e72029b354c0a68faf0295c8d70ac0046fe83943eb80a4a7ecc28101792d0e0018ff003af)))))) (_E (_v 14) (-1) (_V 3 0x1180111102f) (_E (_v 7) (-1) (_V 4 0x106010501090230) (_J 45 (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_J 22 (_V 22 0x28a4428838340a1408b836302ad0d8c0ab00550143a906c60a901b182a10161910e8009482039f3af40a74057829cb9c80a6c363029a01fe7a0e0c041ea03963ebc0a5531102929fb30a053e002b1063fc00ebc0aa0283b2) (_V 18 0x28a44288022e0d8c0aa9165c2a945970a814e3829f3af40a74057829cb9c80a6ce0d02963ebc0a5722b829376ec0a4a7ecc28132b40a01aa602b1063fc00ebdc0582b2)) (_V 18 0x28a442880d630a1808b836302aa538e0a7cebd029d015e0a72e72029b3ebc0a56ed2c2933eb80a48e0d028a9fb30a06f7882806a980ac5c1a02b0063fc00ebc6c602b2))) (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_J 22 (_V 18 0x26f2c288022e0d8c0ab5ba9829f3af40a74057829cb9c80a6c51ec2963ebc0a5706fc29323a00a48363029045c00a2a63b4281bde20a01aa602b18b800ac018ff003af) (_V 18 0x26f2c288022e0d8c0ab4c5142a231450a85ba9829f3af40a74057829cb9c80a6d17002963ebc0a5693d429369600a48363029098ed0a0632742806a980ac418ff003af))))))) (_J 31 (_J 45 (_E (_v 14) (-1) (_V 3 0x1180111102f) (_J 30 (_J 20 (_E (_v 0) 0 (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_V 5 0x1290120011e01300232) (_V 19 0x16ee90e21a2a8287042e1b180aa8de142a237850a85c1a029f75e80a740af029c0173900e6df5e0295cf4f0a4cfae02903eb80a2c05a4b43815e6b0a0031fe003af36300acb54c02b1))) (_V 19 0x106d4286012e06c60aa81b182a906c60a80706829f0239920e7875e829daf1c5ce40a6c6a9829a1f5e0a5405bba439401a33e0e4405bc282e14d0a43efcc28b017e740ec00c7f803af)) (_V 21 0x16ee90e229d88287042e1b180ab46c602ac0d8c0a9036302a11b180a81c1a029f51df0a79d7a029d02bc0a7005ce4039b6a980a69f5e02950114600e5262202924f800a2c05a4b4381fde30a0031fe003af)) (_J 30 (_V 21 0x16ee90e229d88287c2810a1810b86c602ad1b180ab036302a40d8c0a846c602a070680a7eb01029e75e80a740af029c0173900e6daa6029a7d780a55477c29398880a493e0028b01692d0e0431fe003af) (_V 19 0x1f7dd0e2014b887782aa21de0aa487782a08c820a7ff01429e93620a740dac29c01d0740e6e14f829ab4e70a0e73582950148890e4d430829176c70a4007c2c83814f4f0a003e7d803af)))) (_E (_v 14) (-1) (_V 3 0x1180111102f) (_E (_v 15) (-1) (_V 3 0x11a010b0230) (_V 18 0x5bba438868aa0a1c10b86c602ad529d0a894a742a18b800a7dd7a029d02bc0a7005ce4039b7d780a57a99c2933eb80a408e8028b01692d0e04a0ec280d5300ac031fe003af)))) (_E (_v 14) (-1) (_V 3 0x1180111102f) (_E (_v 7) (-1) (_V 4 0x106010501090230) (_J 45 (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_V 19 0xe14d0a2008b836302aa4c1f0aa5307c2a02dea0a7cebd029d015e0a72e72029bd54c0a0cfaf02954b360a4cfae029238340a2b79bc2816a980ac5c1a02b0063fc00ebdf4982b2) (_V 19 0x2ddd20e200428dc387082e36300aabaf4029d05780a700b9c8039bfaf00a5404b36039371c60a491234290448d0a2f834028a02d25a0e0405930c38001aa600ec40706803b018ff000ebdb1802b2))) (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_V 18 0xb7748388010a370e1c20b8d8c02adebd00a7415e029c02e7200e6febc02950163080e4dc718292448d0a40397428b0117000e280b4968381012e930e0006a9803b1022e000ec063fc003af))))))) (_J 21 (_J 31 (_J 45 (_E (_v 14) (-1) (_V 3 0x1180111102f) (_J 30 (_J 20 (_E (_v 0) 0 (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_V 5 0x1290120011e01300232) (_V 18 0x28a44288022e0d8c0aa9165c2a245970a84e0d029f3af40a74057829cb9c80a6cfaf0295538e0a52ed2c2933eb80a4a7ecc28124bd0a0018ff003af1b180ac9aa602b1))) (_V 19 0x1a3730e1808b836302aa0d8c0aa436302a038340a7c0ac22839e3af40a74057829cb9c80a6cd53029a3ebc0a540b77483943eb80a480b78282a2910a40d53028b02fce80ec018ff003af)) (_V 21 0xa2910a2008b836302ad0d8c0ab01b182a4538e0a101b182a10d8c0a80e0d029fbb4b0a78ebd029d015e0a72e72029b354c0a68faf02950107a80e51311029227c00a2e7ecc2810164db0e0018ff003af)) (_J 30 (_V 21 0xa2910a213174286022e0d8c0ab436302ac06c60a914e3828406c60a8436302a038340a7ea64029e3af40a74057829cb9c80a6cd53029a3ebc0a56ed2c2934c440a489f0028b9fb30a0418ff003af) (_J 20 (_V 21 0x145220e2010b86c602aa1b180aa4e02c2a6380b0a95c0582a253230a81c1a029fa2a30a79d7a029d02bc0a7005ce4039b6a980a69f5e0295a71c0a500646b83937d700a4804fd98381666d0a0031fe003af) (_V 19 0xa2910a2008b836302aa0d8c0aa54e382840d8c0a80e0d029f354c0a78ebd029d015e0a72e72029b354c0a68faf0295c8d70ac00403883943eb80a4a7ecc281016ba10e0018ff003af))))) (_E (_v 14) (-1) (_V 3 0x1180111102f) (_J 30 (_E (_v 15) (-1) (_V 3 0x11a010b0230) (_E (_v 23) (-1) (_V 18 0xb7828801a0950e1808b836302aa05d7120ea40b496838405d7120e80e0d029f0871760e78ebd029d015e0a72e72029b3ebc0a54fae02929fb30a41aa602b0063fc00ebc2e4c303b1) (_J 20 (_V 18 0x28a44288022e0d8c0aa9165c2a245970a84e0d029f3af40a74057829cb9c80a6cfaf0295538e0a52ed2c2933eb80a4a7ecc28124bd0a01aa602b0063fc00ebc6c602b1) (_V 17 0xa2910a2008b836302ad538e0a11170029f3af40a74057829cb9c80a6c363029a3ebc0a57235c2b2011bfa0e50fae02929fb30a0405e4b43804f800ac018ff003af)))) (_J 30 (_V 17 0xa2910a214c8c286022e0d8c0ab54e3828445c00a7ec15829e3af40a74057829cb9c80a6cd53029a3ebc0a57235c2933eb80a489f0028b9fb30a0418ff003af) (_J 20 (_V 21 0x145220e2010b86c602aa1b180aa4e02c2a6380b0a95c0582a253230a81c1a029fa2a30a79d7a029d02bc0a7005ce4039b6a980a69f5e0295a71c0a500646b83937d700a4804fd98381666d0a0031fe003af) (_V 17 0xa2910a2008b836302ad538e0a11170029f27c00a78ebd029d015e0a72e72029b354c0a68faf0295c8d70ac0046fe83943eb80a4a7ecc28101792d0e0018ff003af)))))) (_E (_v 14) (-1) (_V 3 0x1180111102f) (_E (_v 7) (-1) (_V 4 0x106010501090230) (_J 45 (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_J 22 (_V 22 0x28a4428838340a1408b836302ad0d8c0ab00550143a906c60a901b182a10161910e8009482039f3af40a74057829cb9c80a6c363029a01fe7a0e0c041ea03963ebc0a5531102929fb30a053e002b1063fc00ebc0aa0283b2) (_V 18 0x28a44288022e0d8c0aa9165c2a945970a814e3829f3af40a74057829cb9c80a6ce0d02963ebc0a5722b829376ec0a4a7ecc28132b40a01aa602b1063fc00ebdc0582b2)) (_V 18 0x28a442880d630a1808b836302aa538e0a7cebd029d015e0a72e72029b3ebc0a56ed2c2933eb80a48e0d028a9fb30a06f7882806a980ac5c1a02b0063fc00ebc6c602b2))) (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_J 22 (_V 19 0xa2910a211700285022e0d8c0ab405bc743a9016f1d0e800a05c839f3af40a74057829cb9c80a6c363029a022de40e0c046fe83963ebc0a54fae02929fb30a053e002b1063fc00ebc0b78e83b2) (_V 19 0xa2910a2008b836302ad53230aa54c8c2a0538e0a7cebd029d015e0a72e72029b0d8c0a6917002963ebc0a5758e829384780a4a7ecc2810a100a013e002b1063fc00ebe99182b2)) (_V 18 0x28a442880d630a1808b836302aa538e0a7cebd029d015e0a72e72029b3ebc0a56ed2c2933eb80a48e0d028a9fb30a06f7882806a980ac5c1a02b0063fc00ebc6c602b2))))))) (_J 31 (_J 45 (_E (_v 14) (-1) (_V 3 0x1180111102f) (_J 30 (_J 20 (_E (_v 0) 0 (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_V 5 0x1290120011e01300232) (_V 18 0x5bba4388a7620a1c10b86c602aab4f50a8ad3d42a170680a7dd7a029d02bc0a7005ce4039b7d780a55477c2937d700a4805a4b43811fb30a0031fe003af36300acb54c02b1))) (_V 19 0x164b70e1808b836302aa0d8c0aa436302a038340a7c0ac22839e3af40a74057829cb9c80a6cd53029a3ebc0a540b77483943eb80a480b78282e14d0a40d53028b02fce80ec018ff003af)) (_V 21 0x16ee90e2010b86c602ad1b180ab036302a40d8c0a846c602a070680a7fe50429e75e80a740af029c0173900e6daa6029a7d780a5405a04439498880a494ec42904f800a2c05a4b438101a5450e0031fe003af)) (_J 30 (_V 21 0x16ee90e229d88287c2810a1810b86c602ad1b180ab036302a40d8c0a846c602a070680a7eb01029e75e80a740af029c0173900e6daa6029a7d780a55477c29398880a493e0028b01692d0e0431fe003af) (_V 21 0x1c29a0e2010b86c602aa1b180aa5db1c2a676c70a97b6382a291df0a81c1a029fe15f0a79d7a029d02bc0a7005ce4039b6a980a68053b103837d780a5465182937d700a4806f37838127b10a0031fe003af)))) (_E (_v 14) (-1) (_V 3 0x1180111102f) (_J 30 (_E (_v 15) (-1) (_V 3 0x11a010b0230) (_E (_v 23) (-1) (_V 18 0xb782880161d90e1808b836302aa05d7120ea40b496838405d7120e80e0d029f0871760e78ebd029d015e0a72e72029b3ebc0a54fae0292de6f0a41aa602b0063fc00ebc2e4c303b1) (_V 17 0x16ee90e229d88287b4f50a1810b86c602aa70680a7dd7a029d02bc0a7005ce4039b7d780a55477c2937d700a4805a4b4381d4a80a0354c02b00c7f800ebcd8c02b1))) (_J 30 (_V 17 0x16ee90e229d88287d00d0a1810b86c602ad8b800a7ee64029e75e80a740af029c0173900e6daa6029a7d780a55b3dc2937d700a493e0028b01692d0e0431fe003af) (_V 21 0x1c29a0e2010b86c602aa1b180aa5db1c2a676c70a97b6382a291df0a81c1a029fe15f0a79d7a029d02bc0a7005ce4039b6a980a68053b103837d780a5465182937d700a4806f37838127b10a0031fe003af))))) (_E (_v 14) (-1) (_V 3 0x1180111102f) (_E (_v 7) (-1) (_V 4 0x106010501090230) (_J 45 (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_V 19 0xe14d0a2008b836302aa4c1f0aa5307c2a02dea0a7cebd029d015e0a72e72029bd54c0a0cfaf02954b360a4cfae029238340a2b79bc2816a980ac5c1a02b0063fc00ebdf4982b2) (_V 18 0x5bba4388a7620a1d1234286042e1b180aa9d7a029d02bc0a7005ce4039b7d780a55477c2937d700a49c1a028a01692d0e0752a0280d5300ac783402b00c7f800ebcd8c02b2))) (_E (_v 15) (-1) (_V 3 0x11a010b0231) (_E (_v 23) (-1) (_V 20 0x38534288022e0d8c0ab5307c2a94c1f0a80edd829f3af40a74057829cb9c80a6c363029ae2d80a0cfaf029558c20a4cfae029245c00a2b79bc2814f800ac62e002b0063fc00ebe60f82b2) (_V 18 0x5bba4388a7620a1d1234286042e1b180aa9d7a029d02bc0a7005ce4039b7d780a55477c2937d700a49c1a028a01692d0e0752a0280d5300ac783402b00c7f800ebcd8c02b2))))))))) 47 ⟨⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr3,⟨rr4,rr6⟩⟩⟩,⟨⟨rr7,⟨rr8,rr9⟩⟩,⟨rr10.1,⟨rr10.2,rr11⟩⟩⟩⟩,⟨⟨⟨rr14.1,⟨rr14.2,rr17.1⟩⟩,⟨rr17.2,⟨rr18,rr20.1⟩⟩⟩,⟨⟨rr20.2,⟨rr21,rr23⟩⟩,⟨⟨rr25,rr28⟩,⟨rr30.1,rr30.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr31.1,⟨rr31.2,rr32⟩⟩,⟨rr34,⟨rr35,rr36⟩⟩⟩,⟨⟨rr37,⟨rr38,rr39⟩⟩,⟨⟨rr40,rr41.1⟩,⟨rr41.2,rr43⟩⟩⟩⟩,⟨⟨⟨rr44.1,⟨rr44.2,rr45.1⟩⟩,⟨rr45.2.1,⟨rr45.2.2,rr46.1⟩⟩⟩,⟨⟨rr46.2,⟨rr47,rr49⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 13 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (b)) (_L (v)))) (_B 4 (_L (e)) (_B 5 (_L (k)) (_L (w))))) (_B 9 (_B 7 (_L (r)) (_B 8 (_L ((r-e)/2)) (_L (a)))) (_B 11 (_B 10 (_L (z)) (_L (u))) (_B 12 (_L (D)) (_L (u/2)))))) (_B 20 (_B 16 (_B 14 (_L (g)) (_B 15 (_L (g/8)) (_L (M)))) (_B 18 (_B 17 (_L (g/16)) (_L (a/2))) (_B 19 (_L (cr)) (_L (pure))))) (_B 23 (_B 21 (_L (out)) (_B 22 (_L (fer)) (_L ((r-fer)/2)))) (_B 25 (_B 24 (_L (sy)) (_L ((M-w)/2))) (_B 26 (_L (ch)) (_L ((r-fer)/2/2))))))) (_B 35 (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_v 1) (_v 0))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 7 (_L (_le (_v 3) (_n 1))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 12 (_B 10 (_B 9 (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3))))) (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_v 9))))) (_B 14 (_B 13 (_L (_le (_m 4 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))) (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 4 (_v 10))))) (_B 15 (_L (_le (_g (_n 1)) (_v 11))) (_B 16 (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))) (_L (_le (_m 2 (_v 12)) (_v 10)))))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1)))) (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_al (_le (_a (_m 2 (_v 5)) (_v 3)) (_a (_a (_v 6) (_m 2 (_v 13))) (_m 2 (_v 0)))) (_le (_a (_m 10 (_v 5)) (_m 4 (_v 3))) (_a (_a (_a (_m 8 (_v 6)) (_m 8 (_v 13))) (_m 10 (_v 0))) (_n 4))))))) (_B 20 (_L (_le (_n 8) (_v 13))) (_L (_le (_m 8 (_v 14)) (_v 13))))) (_B 23 (_B 22 (_L (_le (_v 13) (_m 8 (_v 14)))) (_L (_le (_n 0) (_v 9)))) (_B 24 (_L (_le (_v 9) (_n 0))) (_B 25 (_L (_le (_v 2) (_v 3))) (_L (_le (_v 13) (_v 6))))))) (_B 30 (_B 28 (_B 27 (_L (_al (_le (_m 2 (_v 13)) (_a (_v 5) (_v 6))) (_le (_s (_m 2 (_v 13)) (_v 0)) (_v 6)))) (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_bo (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6))) (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5)))))) (_B 29 (_L (_le (_v 5) (_a (_m 2 (_v 6)) (_v 0)))) (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_bo (_le (_n 1) (_v 8)) (_le (_n 2) (_v 15)))))))) (_B 32 (_B 31 (_L (_le (_m 16 (_v 16)) (_v 13))) (_L (_le (_v 13) (_a (_m 16 (_v 16)) (_n 8))))) (_B 33 (_L (_le (_m 2 (_v 17)) (_v 8))) (_B 34 (_L (_le (_v 8) (_a (_m 2 (_v 17)) (_n 1)))) (_L (_le (_n 0) (_v 18))))))))) (_B 53 (_B 44 (_B 39 (_B 37 (_B 36 (_L (_le (_n 0) (_v 19))) (_L (_le (_n 0) (_v 20)))) (_B 38 (_L (_le (_v 0) (_v 3))) (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 6) (_n 7)) (_le (_v 5) (_a (_a (_v 6) (_n 4)) (_v 0))))))))) (_B 41 (_B 40 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 2)) (_le (_n 1) (_v 18))))))) (_L (_le (_n 0) (_a (_v 15) (_v 0))))) (_B 42 (_L (_le (_n 0) (_a (_v 21) (_v 0)))) (_B 43 (_L (_le (_a (_v 21) (_m 2 (_v 22))) (_v 6))) (_L (_le (_v 6) (_a (_v 21) (_m 2 (_v 22))))))))) (_B 48 (_B 46 (_B 45 (_L (_le (_n 0) (_v 23))) (_L (_le (_v 23) (_n 1)))) (_B 47 (_L (_le (_a (_v 8) (_v 15)) (_a (_m 2 (_v 21)) (_v 23)))) (_L (_le (_a (_m 2 (_v 21)) (_v 23)) (_a (_v 8) (_v 15)))))) (_B 50 (_B 49 (_L (_le (_m 2 (_v 24)) (_s (_v 15) (_v 5)))) (_L (_le (_s (_v 15) (_v 5)) (_a (_m 2 (_v 24)) (_n 1))))) (_B 51 (_L (_le (_a (_v 5) (_m 2 (_v 24))) (_v 25))) (_B 52 (_L (_le (_m 2 (_v 26)) (_v 22))) (_L (_le (_v 22) (_a (_m 2 (_v 26)) (_n 1))))))))) (_B 62 (_B 57 (_B 55 (_B 54 (_L (_al (_le (_a (_s (_s (_a (_a (_v 15) (_v 5)) (_v 21)) (_v 8)) (_v 13)) (_m 2 (_v 26))) (_v 25)) (_le (_s (_s (_m 2 (_v 6)) (_v 3)) (_v 8)) (_v 25)))) (_L (_al (_le (_n 1) (_v 3)) (_al (_le (_n 1) (_v 0)) (_al (_le (_v 8) (_n 1)) (_al (_le (_n 3) (_v 8)) (_le (_n 2) (_v 15)))))))) (_B 56 (_L (_al (_le (_v 6) (_n 2)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 8)) (_al (_bo (_le (_n 1) (_v 0)) (_le (_v 8) (_n 0))) (_le (_n 2) (_v 15))))))) (_L (_al (_le (_v 6) (_v 21)) (_al (_le (_n 1) (_v 3)) (_al (_le (_m 2 (_v 13)) (_v 6)) (_le (_v 23) (_n 0)))))))) (_B 59 (_B 58 (_L (_al (_le (_v 6) (_v 21)) (_al (_le (_v 3) (_n 0)) (_al (_le (_s (_a (_m 2 (_v 13)) (_v 0)) (_n 1)) (_v 6)) (_le (_n 1) (_v 23)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 100009 (_v 0))) (_m (-367) (_v 1))) (_m (-93929) (_v 2))) (_m 49647 (_v 4))) (_m 24851 (_v 6))) (_m (-7194) (_v 3))) (_m (-38486) (_v 5))) (_m (-8028) (_v 13))) (_m 6822 (_m 2 (_v 17)))) (_m 8030 (_m 4 (_v 11)))) (_m 12798 (_m 16 (_v 16)))) (_m 23780 (_v 18))) (_m 175 (_v 19))) (_m 7546 (_v 20))) (_m 1734 (_v 25))) (_n 0)))) (_B 60 (_L _0) (_B 61 (_L _0) (_L _0))))) (_B 66 (_B 64 (_B 63 (_L _0) (_L _0)) (_B 65 (_L _0) (_L _0))) (_B 68 (_B 67 (_L _0) (_L _0)) (_B 69 (_L _0) (_B 70 (_L _0) (_L _0)))))))) (_E (_v 14) 1 (_E (_v 7) 3 (_V 5 0x106011901130108023c) (_E (_v 3) 0 (_E (_v 10) 2 (_J 53 (_J 26 (_E (_v 17) (-1) (_V 3 0x121010a023f) (_E (_v 24) (-5) (_J 27 (_V 22 0x307bc287023a0d8c0ad436302b46bbb0ac41b182ab06c60aa5e51c2a881740a94ebd02a4015e0a8ee7202a20d8c0a858ff029f29ea0a0f23b029b17b80a4febc028ebf110a075dd82c04f800afee6a02bd) (_J 56 (_V 23 0x511dc387013a02968c0ee01b182b2014b460ec4052d183af014b460eb0091af03a51d7a0a92bc8d73902a21aa60a84c7f829f03a2f30e0c04c2803c10273e20e4df5e028e01c6ff0e34071bfc38b0143080e040a24003c0071bfc0ef8098b583bd) (_J 56 (_Z 61 56) (_J 56 (_V 24 0x9df6c387063a0278110ee0a2902b528a40ad028a42ae0a290ab451482ab32cd0aa2c3702a4041a0a8c08b5603a29fe40a8404afd039f0145f60e0e05a429b0434780e4c0bc34038e641c0a35907028b026f410e040636603800190700efaa2702bd) (_E (_v 22) 3 (_J 54 (_Z 61 54) (_J 54 (_V 3 0x1360125013d) (_J 54 (_V 10 0x2360131012f012c022b011b0319011302400442) (_J 54 (_E (_v 7) 4 (_V 13 0x10703360325040303410613020d020b05080101083e083d0a43) (_V 26 0x51194387033a14520ad451482b4f0320a1451482af14520ab0f3d82ab586e0a9008342a30116ac0e893fc82a195fa0a7f1364283274e0a6cac202950178680e390bf428d42fd0a2c0512003890140180e071b30280010bf40ef80561003bb0289000f0d96682c2)) (_E (_v 7) 4 (_V 13 0x1070336033103250403020d020b020801010640083e053d0443) (_V 26 0x51194387033a14520ad451482b4f0320a1451482af14520ab0f3d82ab586e0a9008342a30116ac0e893fc82a195fa0a7f1364283274e0a6cac202950178680e390bf428d42fd0a2c0512003890140180e071b30280010bf40ef80561003bb0289000f0d96682c2)))))) (_V 24 0x307bc287023af7720ae036302b50d8c0ad308042b1f7720ab80785603aa01c6ff0ea3fde82a53af40a9005782a3b9c80a88d5302a163fc0a7ca7a8283011f320e6c089ab0395faf00a3afc442810184020f0004deb83bd1135600eec0f40f03c2)))))) (_E (_v 26) 1 (_J 27 (_V 22 0x60f78387043a1b180ad68a402b41b180abc6c602ac51480aadd7a02a402bc0a8c05ce403a236300a871fe029f53d40a0c051fec39b8d990a68052a8839301f5e00e3805f888381470f0a01a3402bf70680af4043bc03c1) (_E (_v 10) 1 (_V 24 0x57c2c387033a14520ad5e7b02b414520abc51482ac3cf60aad61b82a4020d0a8c045ab03a295fa0a7c04bdc438328a40b0afd0829901341e0e4c05e1a038e78490a35e12428b015abe0e05db682809fe40afd51382bd01e1240f0f2cd02c1) (_J 56 (_V 24 0x51194387033a32cd0ae051482b514520ad051482af14520ab028a42ab586e0a9008342a30116ac0e893fc82a195fa0a7f1364283274e0a6c0512003990119780e4c05e1a038e42fd0a350bf428b0140180e071b30280010bf40ef951382bd) (_J 56 (_Z 61 56) (_J 56 (_V 20 0x4db64387033a014b460ee051482b2586e0a9008342a30116ac0e893fc82a195fa0a7e3aa42834ff20a6c08ba383930178680e389f9428d27e50a2c04ca30381ef700a00a2902c09f940af951382bd) (_E (_v 17) 0 (_V 25 0x4e81b182b528a40ad01b182af06c60ab051482ab1d7a0a92bc8d73902a2015f0b0e84c7f829f01517f0e6c0a234c399016ee90e6307bc2970e4f0a5405bc2827d780a3b07bc28c01853a0e00062c0c3bd72780aec0a23283c40307bc0f0d0ef02c1) (_E (_v 22) 2 (_E (_v 12) 0 (_V 3 0x11102460143) (_V 25 0x15f0b0e1c0ce851482b514520ad051482af14520ab0f3d82ab586e0a9008342a30116ac0e8a57e829f012f710e0ca2902c2bf420a6404d0783930178680e3de12428d78490a2c056af838176da0a000d66303be544e0af40bc3403c6659a0b167f902c4)) (_V 26 0x8e80545fc3b80d8c0ad436302b4015f0b0ec00545fc3ae0295720ea8ebd02a4015e0a8ee7202a263fc0a7c050fcc39bf4850a640b77483980183de0e5c05eea439502de0a0bebc028e0183de0e300c29d038002be160f000c58183bd0bdd480eec14e1c03c56a980b10183de03c3)))))))) (_J 56 (_V 4 0x1380233012a0441) (_J 56 (_Z 61 56) (_J 56 (_V 19 0x1517f0e1c0ceb18202b814520ac961b82a4020d0a8c045ab03a295fa0a7fe50428301c3f60e4c05e1a038e5d310a3574c428b014d320e067df828028a40b027f902bf0174c40ef951382bd) (_V 23 0xc1ef0a1c08e93e942b80d8c0ad4048df03b35d310ac13e942ae91be0aa8ebd02a4015e0a8ee7202a263fc0a7ca7a828330680a652080293faf00a39086428abf110a071e14280ba620b01aa602bf38340af40988403c1))))))) (_V 23 0x1517f0e1c0ce851482b514520ad028a42ab0a290aa451482a84f2e0a9561b82a4020d0a8c045ab03a24ff20a8657e829ff9410a0f40c429a01c3f60e4c05e1a038e5d310a3574c428b3ba00a280534c83810174c40efa8df02bd)) (_J 27 (_V 17 0xc1ef0a1c08e836302b53af40a9005782a3b9c80a88d5302a163fc0a7ca7a82836abd0a6dca0429997c50a4febc028e27c00a2afc442815cc80a0117002bd) (_E (_v 17) 0 (_V 17 0xc1ef0a1c08e836302b53af40a9005782a3b9c80a89e1242a163fc0a7ca7a82836abd0a6c051fec39997c50a4febc028ebf110a071e1428085fa0b0117002bd) (_E (_v 10) 1 (_V 19 0x288d30e1c14e887782b593620a900dac2a301d0740e8afd082a0f9f60a7c0be2fc383e1200afc087da83930273580e38051fec38d0147fb0e2c0a06a038106d40a000a24003c0ae600af4147fb03c1) (_E (_v 12) 0 (_V 3 0x11102420141) (_V 20 0x57c2c387033a14520ad561b82a4020d0a8c045ab03a295fa0a7c04bdc438314520afefd08299011fcc0e4c05e1a038f78490a35e12428b015abe0e05db682809fe40b000d66303be68a00af40bc3403c2)))))) (_J 53 (_J 27 (_V 23 0xac68287013a06c60ad41b182b403630aac0d8c2a906c60aa075e82a4af235ce40a886a982a131fe0a7f40c429bc2810a61aeec2970bdc0a4df5e028e6bbb0a304f8028a29ab0a04ac0428001aeec0efb7a6c2bd) (_J 56 (_J 38 (_Z 19 38) (_J 38 (_V 3 0x1260115083b) (_J 38 (_V 3 0x12601190113) (_V 25 0x13a10ef0ae01b182b506c60ad01b182af06c60ab00d8c2ab0144650e9875e82a4af235ce40a886a982a131fe0a7c346829b0919016ee90e6307bc2970e4f0a5405bc2827d780a3b07bc28c40d50a000c1ef03be018b030ef5c9e02bb)))) (_J 56 (_Z 61 56) (_J 56 (_V 22 0x307bc287023a8ff30ae036302b50d8c0ad00d8c2ae03630ab41b182ab10ef0aa0ebd02a4015e0a8ee7202a2354c0a858ff029f29ea0a0cc83829c2b230a6f8560293faf00a3afc4428184880a00e0d02bd) (_J 38 (_Z 19 38) (_J 38 (_V 3 0x1260115083b) (_J 38 (_V 3 0x12601190113) (_V 25 0x8e80d8c2b80d8c0ad436302b403630ab81b182ab10ef0aa009df6c3a63af40a9005782a3b9c80a88d5302a163fc0a7cac8c29b121902ddd20e60060f783973e7c0a540b78282faf00a38060f7838c81aa0a00183de03be0316060ef407cf803bb)))))))) (_J 27 (_V 19 0x9edc287013a06c60ad475e82a4af235ce40a886a982a131fe0a7f848029bd00d0a61ca0429712a20a4df5e028e72810a304f8028a26480a04b99028001ca040efbcbb42bd) (_J 38 (_Z 19 38) (_J 38 (_V 3 0x1260115083b) (_J 38 (_V 3 0x12601190113) (_V 20 0x4e81b182b50144650e9875e82a4af235ce40a886a982a131fe0a7c4f8029b0919016ee90e6307bc29715150a5405bc2827d780a3b07bc28c40d50a000c1ef03be0191c90ef6a2a02bb))))))) (_E (_v 10) 2 (_J 53 (_J 27 (_J 55 (_V 3 0x13701190113) (_J 55 (_Z 61 55) (_J 55 (_V 23 0xc1ef0a1c08e8ac8c2b70d8c0ad436302b403630ab80d8c2ad06c60aac43bc2a83af40a9005782a3b9c80a88d5302a163fc0a7ca7a82835d310a6c5ee0293faf00a39aeec289bf110a05659428033870af75dd82bc) (_J 55 (_V 22 0x307bc287023a56020adc36302b50d8c0ad01b182ab06c60aa436302a83af40a9005782a3b9c80a88d5302a163fc0a7ca7a82835d310a6c5ee0293faf00a389f0028a6bbb0a26fc4428133870af75dd82bc) (_V 23 0xc1ef0a1c08e843bc2b70d8c0ad436302b403630ab80d8c2ad06c60aacebd02a4015e0a8ee7202a2354c0a858ff029f29ea0a0d74c429b17b80a4febc028e2b230a29aeec289bf110a05a95028033870af75dd82bc))))) (_J 39 (_Z 61 39) (_J 39 (_V 23 0xc1ef0a1c08e836302b50d8c0ad01b182ab06c60aa436302a835710a9cebd02a4015e0a8ee7202a2354c0a858ff029f29ea0a0d74c429ba2aa0a57ebc028e01261d0e26fc44281b3330a03b7a42bd024c3a0ef01455403bb) (_J 39 (_V 26 0x9df6c387063a28a40ad4a2902b40a290ab828a42ad14520aaccb342a8018d980e9ec3702a4041a0a8c08b5603a29fe40a8404afd039f0145f60e0e05a429bbbaa0a540bc34038e641c0a35907028b0278110e2409bd043810190700ef8073dd43bd04f0220ef01775403bb) (_J 39 (_V 26 0x9df6c387063a28a40ad4a2902b40a290ab828a42ad14520aaccb342a80145f60e9ec3702a4041a0a8c08b5603a29fe40a8404afd039f81690a6eeea829502f0d00e39907028d641c0a2c09e044389026f410e040636603800190700ef8073dd43bd04f0220ef01775403bb) (_V 26 0x9df6c387063a28a40ad4a2902b40a290ab828a42ad14520aaccb342a8022d580e9ec3702a4041a0a8e7f902a1012bf40e7c0517d838381690a6eeea829502f0d00e39907028d641c0a2c09e044389026f410e040636603800190700ef8073dd43bd04f0220ef01775403bb)))))) (_J 27 (_V 18 0x307bc287023a0d8c0ad4ebd02a4015e0a8ee7202a2354c0a858ff029f29ea0a0daaf429b25440a4febc028e27c00a29ca04289bf110a0573202802cc10af794082bc) (_V 21 0x144650e1c0ce851482b5586e0a9008342a30116ac0e893fc82a195fa0a7f13642833ba00a6cfd682950178680e390bf428d42fd0a2c0512003890140180e071b30280010bf40efb6f802bd0289000ef007eb403bb))) (_J 53 (_J 27 (_V 23 0xac682871c1a0a1804e81b182b506c60ad00d8c2ab03630aa41b182a8c2810a1075e82a4af235ce40a886a982a131fe0a7f40c429b6bbb0a5c2f702937d780a39aeec28c13e00a28a6ac281ed820a0006bbb03be) (_J 38 (_Z 19 38) (_J 38 (_V 3 0x1260115083b) (_J 38 (_V 4 0x1260109013d023c) (_J 29 (_V 26 0xe088286023a0d8c0ad436302b403630ab80d8c2ad06c60aac43bc2a80277db0e98ebd02a4015e0a8ee7202a2354c0a858ff029f02ddd20e74ac8c29b0183de0e5cfa3829502de0a0bebc028e0183de0e30482606a8280060f780ef890f007d1c03bb) (_V 25 0x38340a1808e836302b50d8c0ad00d8c2ae03630ab41b182ab02ddd20e10ebd02a4015e0a8ee7202a2354c0a858ff029f10ef0b0409df6c39d02a2fe0e6c13bf203990183de0e5cf9f029502de0a0bebc028e0183de0e3017a118380060f780ef807cf803bb)))))) (_J 27 (_V 19 0x9edc28722e00a1804e81b182b5d00d0a1075e82a4af235ce40a886a982a131fe0a7f848029b72810a5c4a882937d780a39ca0428c13e00a289920281fe710a000728103be) (_J 18 (_V 20 0x45c00a1808e836302b502ddd20e10ebd02a4015e0a8ee7202a2354c0a858ff029f27b70a6c060f783972a2a0a540b782820288d30e4bebc028e0183de0e3024280d7dcc380060f780ef80545403bb) (_J 18 (_V 21 0x23a0d8c0ad66ad82843af40a9005782a3b9c80a88d5302a163fc0a7c9f0029b02431c0e60060f7839702b3060e540b782820144650e4bebc028e0183de0e300511dc389011c600e00183de03be0288ee0ef05660c03bb) (_J 29 (_V 21 0x23a0d8c0ad4ebd02a4015e0a8ee7202a2354c0a858ff029f02ddd20e749f0029b0183de0e5c08c51039502de0a090384292faf00a38060f7838c81d40a2606a8280060f780ef804fe603bd0103a80ef04628803bb) (_V 20 0x22e00a1804e81b182b5016ee90e1075e82a4af235ce40a886a982a131fe0a7c05119439d0158450e6c0a234c399c1ef0a5c5454295016f0a09f5e028ec1ef0a300bd08c3800307bc0efaa2a02bb))))))))) (_E (_v 10) 2 (_V 22 0x56114387544e0a180ce851482b214520ac451482a8586e0a9008342a30116ac0e893fc82a195fa0a7c045164383b87c0a67c1882940178680e39aaf428d6abd0a2d3fc828a0153f80e05db6828001aaf40ef01e0c403bb) (_J 53 (_J 27 (_V 24 0x2b1a0a1c7068286013a06c60ad41b182b403630aac0d8c2a906c60aa30a042841d7a0a92bc8d73902a21aa60a84c7f829fd0310a6daeec2970bdc0a51f5e028e6bbb0a304f8028a29ab0a07b60828001aeec0ef17b802bb) (_V 23 0xc1ef0a1ce0d0286023a0d8c0ad436302b403630ab80d8c2ad06c60aac43bc2a83af40a9005782a3b9c80a88d5302a163fc0a7ca7a8283320e0a70ac8c29b8ff30a654594294faf00a3afc4428184880a000a2ca03bb)) (_J 27 (_V 20 0x27b70a1c8b80286013a06c60ad740342841d7a0a92bc8d73902a21aa60a84c7f829fe1200a6dca0429712a20a51f5e028e72810a304f8028a26480a07f9c428001ca040ef254402bb) (_V 18 0x307bc28745c00a1808e836302b53af40a9005782a3b9c80a88d5302a163fc0a7ca7a828342fd0a709f0029b7f040a655320294faf00a3afc4428184880a000a99003bb))))) 59 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,rr9⟩⟩⟩,⟨⟨⟨rr10.1,rr10.2⟩,⟨rr11,rr12⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨rr15,⟨rr16,rr17.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr17.2,rr19⟩,⟨rr20,rr21.1⟩⟩,⟨⟨rr21.2,rr22.1⟩,⟨rr22.2,⟨rr23,rr24⟩⟩⟩⟩,⟨⟨⟨rr25,rr27⟩,⟨rr28,rr30⟩⟩,⟨⟨rr31.1,rr31.2⟩,⟨rr32.1,⟨rr32.2,rr33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr35,rr36⟩,⟨rr37,rr38⟩⟩,⟨⟨rr39,rr43⟩,⟨rr44,⟨rr46.1,rr46.2⟩⟩⟩⟩,⟨⟨⟨rr47,rr48⟩,⟨rr49.1,rr49.2⟩⟩,⟨⟨rr50.1,rr50.2.1⟩,⟨rr50.2.2,⟨rr51.1,rr51.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr52,rr53⟩,⟨rr54,rr56⟩⟩,⟨⟨rr57,rr58⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 13 (_B 6 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (b)) (_L (v)))) (_B 4 (_L (e)) (_B 5 (_L (r)) (_L (k))))) (_B 9 (_B 7 (_L (w)) (_B 8 (_L ((r-e)/2)) (_L (a)))) (_B 11 (_B 10 (_L (u/2)) (_L (u))) (_B 12 (_L (g)) (_L (g/8)))))) (_B 19 (_B 16 (_B 14 (_L (n)) (_B 15 (_L (g/16)) (_L (a/2)))) (_B 17 (_L (cr)) (_B 18 (_L (pure)) (_L (out))))) (_B 22 (_B 20 (_L (n/2)) (_B 21 (_L (D)) (_L (M)))) (_B 24 (_B 23 (_L (fer)) (_L (sy))) (_B 25 (_L ((M-w)/2)) (_L (ch))))))) (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 2))))) (_B 4 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_B 5 (_L (_le (_n 0) (_v 3))) (_L (_le (_v 3) (_n 1)))))) (_B 9 (_B 7 (_L (_le (_n 0) (_v 4))) (_B 8 (_L (_le (_n 0) (_a (_v 5) (_v 0)))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))))) (_B 10 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_B 11 (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))) (_L (_le (_n 0) (_v 8))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_m 2 (_v 9)) (_v 10))) (_B 14 (_L (_le (_v 10) (_a (_m 2 (_v 9)) (_n 1)))) (_L (_le (_n 8) (_v 11))))) (_B 16 (_L (_le (_m 8 (_v 12)) (_v 11))) (_B 17 (_L (_le (_v 11) (_m 8 (_v 12)))) (_L (_le (_v 5) (_s (_v 4) (_v 6))))))) (_B 21 (_B 19 (_L (_le (_s (_v 4) (_v 6)) (_v 5))) (_B 20 (_L (_le (_v 10) (_n 0))) (_L (_le (_n 0) (_v 10))))) (_B 22 (_L (_le (_n 1) (_v 13))) (_B 23 (_L (_al (_le (_s (_s (_a (_v 8) (_m 2 (_v 11))) (_v 6)) (_v 4)) (_m 4 (_v 13))) (_le (_s (_s (_m 2 (_v 11)) (_v 4)) (_v 0)) (_m 8 (_v 13))))) (_L (_le (_m 16 (_v 14)) (_v 11)))))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_le (_v 11) (_a (_m 16 (_v 14)) (_n 8)))) (_B 26 (_L (_le (_m 2 (_v 15)) (_v 8))) (_L (_le (_v 8) (_a (_m 2 (_v 15)) (_n 1)))))) (_B 28 (_L (_le (_n 0) (_v 16))) (_B 29 (_L (_le (_n 0) (_v 17))) (_L (_le (_n 0) (_v 18)))))) (_B 33 (_B 31 (_L (_le (_m 2 (_v 19)) (_v 13))) (_B 32 (_L (_le (_v 13) (_a (_m 2 (_v 19)) (_n 1)))) (_L (_le (_m 2 (_v 19)) (_v 20))))) (_B 34 (_L (_le (_v 0) (_v 3))) (_B 35 (_L (_le (_n 0) (_a (_v 21) (_v 0)))) (_L (_le (_n 0) (_a (_v 22) (_v 0)))))))) (_B 42 (_B 39 (_B 37 (_L (_le (_v 22) (_v 4))) (_B 38 (_L (_le (_n 0) (_v 23))) (_L (_le (_a (_v 8) (_v 21)) (_a (_m 2 (_v 22)) (_v 23)))))) (_B 40 (_L (_le (_a (_m 2 (_v 22)) (_v 23)) (_a (_v 8) (_v 21)))) (_B 41 (_L (_le (_m 2 (_v 24)) (_s (_v 21) (_v 6)))) (_L (_le (_s (_v 21) (_v 6)) (_a (_m 2 (_v 24)) (_n 1))))))) (_B 45 (_B 43 (_L (_le (_a (_v 6) (_m 2 (_v 24))) (_v 25))) (_B 44 (_L (_al (_le (_v 4) (_v 22)) (_al (_le (_v 3) (_n 0)) (_al (_le (_s (_a (_m 2 (_v 11)) (_v 0)) (_n 1)) (_v 4)) (_le (_n 1) (_v 23)))))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 100009 (_v 0))) (_m (-367) (_v 1))) (_m (-93929) (_v 2))) (_m 49647 (_v 5))) (_m 24851 (_v 4))) (_m (-7194) (_v 3))) (_m (-38486) (_v 6))) (_m (-8028) (_v 11))) (_m 6822 (_m 2 (_v 15)))) (_m 8030 (_m 4 (_v 20)))) (_m 12798 (_m 16 (_v 14)))) (_m 23780 (_v 16))) (_m 175 (_v 17))) (_m 7546 (_v 18))) (_m 1734 (_v 25))) (_n 0))))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))))))) (_E (_v 3) 0 (_J 22 (_V 21 0x1cffc2881ba60a1c04b01b182aa06c60aa41b182a27d780a81f5e029f1d7a0a76bc71739029b1aa60a68c7f829861130a087d7829641b50a45457828e3a040a2dca4028108400a0070682ad) (_E (_v 15) (-1) (_V 3 0x11a010b022e) (_E (_v 19) 0 (_V 20 0x56114388032c14520aa851482a914520a8906882a10178680e80170f8039f586e0a74083429c0116ac0e6e57e82980114590e0ae1f02966abd0a4406a37838e0153f80e04225bc03af9fe40aba57c02ad) (_E (_v 24) (-1) (_V 19 0x24604288012c06c60aa98c102a963040a8a43782a17d780a8075e829daf1c5ce40a6cc7f8298d71b0a09844c29112a20a3a4048281faf00abcd5302aeacf80ab6e1f02b0) (_V 18 0x5bba4388f9410a1ed3d4286042c1b180aa807d7803a075e80a740af029c0173900e6f1fe0298cf570a452a2028e01692d0e0752a028003ebc00ebf54c02ae70680ab4d8c02b0))))) (_J 22 (_V 21 0x1cffc2881ba60a1c7068285012c06c60aa81b182a906c60a89f5e02a07d780a7c75e829daf1c5ce40a6c6a9829a31fe0a61844c2821f5e0a5906d4291515e0a38e81028b72900a042100280) (_E (_v 7) (-1) (_V 4 0x10601050109022e) (_E (_v 15) (-1) (_V 3 0x11a010b022f) (_E (_v 19) 0 (_V 20 0x56114388544e0a140cb051482aa14520aa451482a241a20a0c05e1a03a005c3e00e7d61b829d020d0a70045ab039b95fa0a600557ec382b87c0a59aaf429101a8de0e38054fe03819fe40abc225bc03b0) (_V 20 0x56114388032c14520aa851482a914520a8805e1a03a0586e0a74083429c0116ac0e6e57e82980114590e09aaf429137e60a3ae1f028a0153f80e05db682809fe40abc05c3e03ae642e0ab40bc3403b0)))))) 45 ⟨⟨⟨⟨⟨rr0,⟨rr1,rr3⟩⟩,⟨rr4,⟨rr5,rr6⟩⟩⟩,⟨⟨rr7,⟨rr8,rr9⟩⟩,⟨rr10.1,⟨rr10.2,rr11⟩⟩⟩⟩,⟨⟨⟨rr17.1,⟨rr17.2,rr20⟩⟩,⟨rr21.1,⟨rr21.2,rr24.1⟩⟩⟩,⟨⟨rr24.2,⟨rr26.1,rr26.2.1⟩⟩,⟨rr26.2.2,⟨rr27,rr30.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr30.2,⟨rr31.1,rr31.2⟩⟩,⟨rr32,⟨rr34,rr35⟩⟩⟩,⟨⟨rr36.1,⟨rr36.2.1,rr36.2.2⟩⟩,⟨rr37,⟨rr43,rr44⟩⟩⟩⟩,⟨⟨⟨rr45,⟨rr47,rr49.1⟩⟩,⟨rr49.2,⟨rr50.1,rr50.2.1⟩⟩⟩,⟨⟨rr50.2.2,⟨rr57,rr58⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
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
  exact _go 120 (_B 14 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (b)) (_L (v)))) (_B 5 (_B 4 (_L (e)) (_L (k))) (_B 6 (_L (w)) (_L (r))))) (_B 10 (_B 8 (_L ((r-e)/2)) (_B 9 (_L (a)) (_L (z)))) (_B 12 (_B 11 (_L (u)) (_L (D))) (_B 13 (_L (u/2)) (_L (g)))))) (_B 21 (_B 17 (_B 15 (_L (g/8)) (_B 16 (_L (g/16)) (_L (a/2)))) (_B 19 (_B 18 (_L (cr)) (_L (pure))) (_B 20 (_L (out)) (_L (mark))))) (_B 24 (_B 22 (_L (M)) (_B 23 (_L (fer)) (_L ((r-fer)/2)))) (_B 26 (_B 25 (_L (sy)) (_L ((M-w)/2))) (_B 27 (_L (ch)) (_L ((r-fer)/2/2))))))) (_B 36 (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_v 1) (_v 0))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 7 (_L (_le (_v 3) (_n 1))) (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))))))) (_B 13 (_B 11 (_B 10 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_v 9))) (_L (_le (_m 4 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))))) (_B 15 (_B 14 (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 4 (_v 10)))) (_L (_le (_g (_n 1)) (_v 11)))) (_B 16 (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))) (_B 17 (_L (_le (_m 2 (_v 12)) (_v 10))) (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1))))))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L (_le (_n 8) (_v 13))) (_L (_le (_m 8 (_v 14)) (_v 13)))) (_B 21 (_L (_le (_v 13) (_m 8 (_v 14)))) (_L (_le (_n 0) (_v 9))))) (_B 24 (_B 23 (_L (_le (_v 9) (_n 0))) (_L (_le (_v 2) (_v 3)))) (_B 25 (_L (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)))) (_B 26 (_L (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5))) (_L (_le (_v 5) (_s (_a (_m 2 (_v 6)) (_v 0)) (_m 4 (_v 2))))))))) (_B 31 (_B 29 (_B 28 (_L (_le (_m 5 (_v 5)) (_a (_a (_s (_a (_m 4 (_v 13)) (_m 4 (_v 6))) (_m 2 (_v 3))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_le (_n 1) (_v 8)))))) (_B 30 (_L (_le (_m 16 (_v 15)) (_v 13))) (_L (_le (_v 13) (_a (_m 16 (_v 15)) (_n 8)))))) (_B 33 (_B 32 (_L (_le (_m 2 (_v 16)) (_v 8))) (_L (_le (_v 8) (_a (_m 2 (_v 16)) (_n 1))))) (_B 34 (_L (_le (_n 0) (_v 17))) (_B 35 (_L (_le (_n 0) (_v 18))) (_L (_le (_n 0) (_v 19))))))))) (_B 54 (_B 45 (_B 40 (_B 38 (_B 37 (_L (_le (_v 0) (_v 3))) (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 6) (_n 7)) (_le (_v 5) (_a (_a (_v 6) (_n 4)) (_v 0)))))))) (_B 39 (_L (_al (_le (_v 3) (_n 0)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 1) (_v 0)) (_al (_le (_n 1) (_v 2)) (_le (_n 1) (_v 17))))))) (_L (_al (_le (_v 1) (_n 0)) (_al (_le (_n 2) (_v 1)) (_al (_le (_v 4) (_n 5)) (_al (_le (_n 7) (_v 4)) (_al (_le (_v 6) (_n 6)) (_al (_le (_n 8) (_v 6)) (_al (_le (_v 5) (_n 12)) (_al (_le (_n 14) (_v 5)) (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 8) (_n 3)) (_al (_le (_n 5) (_v 8)) (_le (_n 1) (_v 20))))))))))))))))) (_B 42 (_B 41 (_L (_al (_le (_v 4) (_n 6)) (_al (_le (_n 8) (_v 4)) (_al (_le (_v 6) (_n 5)) (_al (_le (_n 7) (_v 6)) (_al (_le (_v 3) (_g (_n 1))) (_al (_le (_n 1) (_v 3)) (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 8) (_n 0)) (_al (_le (_n 2) (_v 8)) (_le (_n 1) (_v 19))))))))))))) (_L (_le (_n 0) (_a (_v 21) (_v 0))))) (_B 43 (_L (_le (_n 0) (_a (_v 22) (_v 0)))) (_B 44 (_L (_le (_a (_v 22) (_m 2 (_v 23))) (_v 6))) (_L (_le (_v 6) (_a (_v 22) (_m 2 (_v 23))))))))) (_B 49 (_B 47 (_B 46 (_L (_le (_n 0) (_v 24))) (_L (_le (_v 24) (_n 1)))) (_B 48 (_L (_le (_a (_v 8) (_v 21)) (_a (_m 2 (_v 22)) (_v 24)))) (_L (_le (_a (_m 2 (_v 22)) (_v 24)) (_a (_v 8) (_v 21)))))) (_B 51 (_B 50 (_L (_le (_m 2 (_v 25)) (_s (_v 21) (_v 5)))) (_L (_le (_s (_v 21) (_v 5)) (_a (_m 2 (_v 25)) (_n 1))))) (_B 52 (_L (_le (_a (_v 5) (_m 2 (_v 25))) (_v 26))) (_B 53 (_L (_le (_m 2 (_v 27)) (_v 23))) (_L (_le (_v 23) (_a (_m 2 (_v 27)) (_n 1))))))))) (_B 63 (_B 58 (_B 56 (_B 55 (_L (_al (_le (_a (_s (_s (_a (_a (_v 21) (_v 5)) (_v 22)) (_v 8)) (_v 13)) (_m 2 (_v 27))) (_v 26)) (_le (_s (_s (_m 2 (_v 6)) (_v 3)) (_v 8)) (_v 26)))) (_L (_al (_le (_n 1) (_v 3)) (_al (_le (_n 1) (_v 0)) (_al (_le (_v 8) (_n 1)) (_al (_le (_n 3) (_v 8)) (_le (_n 2) (_v 21)))))))) (_B 57 (_L (_al (_le (_v 6) (_n 2)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 8)) (_al (_bo (_le (_n 1) (_v 0)) (_le (_v 8) (_n 0))) (_le (_n 2) (_v 21))))))) (_L (_al (_le (_v 6) (_n 2)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 1) (_v 8)) (_al (_le (_n 1) (_v 0)) (_le (_n 3) (_v 21))))))))) (_B 60 (_B 59 (_L (_al (_le (_v 6) (_v 22)) (_al (_le (_n 1) (_v 3)) (_al (_le (_m 2 (_v 13)) (_v 6)) (_le (_v 24) (_n 0)))))) (_L (_al (_le (_v 6) (_v 22)) (_al (_le (_v 3) (_n 0)) (_al (_le (_s (_a (_m 2 (_v 13)) (_v 0)) (_n 1)) (_v 6)) (_le (_n 1) (_v 24))))))) (_B 61 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 100009 (_v 0))) (_m (-367) (_v 1))) (_m (-93929) (_v 2))) (_m 49647 (_v 4))) (_m 24851 (_v 6))) (_m (-7194) (_v 3))) (_m (-38486) (_v 5))) (_m (-8028) (_v 13))) (_m 6822 (_m 2 (_v 16)))) (_m 8030 (_m 4 (_v 11)))) (_m 12798 (_m 16 (_v 15)))) (_m 23780 (_v 17))) (_m 175 (_v 18))) (_m 7546 (_v 19))) (_m 1734 (_v 26))) (_n 0))) (_B 62 (_L _0) (_L _0))))) (_B 67 (_B 65 (_B 64 (_L _0) (_L _0)) (_B 66 (_L _0) (_L _0))) (_B 69 (_B 68 (_L _0) (_L _0)) (_B 70 (_L _0) (_B 71 (_L _0) (_L _0)))))))) (_E (_v 14) 1 (_E (_v 7) 3 (_E (_v 3) 0 (_E (_v 10) 2 (_V 13 0x1070324040303190612020d020b030a050801010840083f0a3e) (_J 54 (_E (_v 7) 2 (_V 9 0x1240403011a01190212010a03080641043f) (_J 58 (_J 40 (_V 11 0x5280524011b05160414050c010902411440023f203d) (_J 40 (_V 23 0x63c659a0ae8a2902b628a40ad4a2902b028a40ab451482ac048b9a0ea2c3702a3041a0a8808b5603a19fe40a8004afd039e826d0a6e0a8c29a4e9c0a601a3ba8397025fc40e50226828202f0d00e381842603800632ac0efc4bf8803bd) (_J 40 (_V 4 0x105012801090241) (_J 40 (_V 4 0x1280108013f023e) (_J 40 (_Z 40 5) (_J 40 (_Z 63 40) (_J 40 (_Z 18 40) (_J 40 (_V 3 0x1280114083d) (_J 40 (_V 26 0x13c10ef0ae81b182b606c60ad7f74028506c60ac01b182ad03630ab00511943a81d7a0a8ebc8973902a11aa60a80c7f829e01517f0e6005bba4397c1ef0a580a5c88394016f0a09f5e028ec1ef0a300a234c38901853a0e001446983c10307bc0f0052e4403bd) (_J 40 (_V 8 0x5280524011b0519061209080c3f123e) (_E (_v 16) 0 (_V 26 0x13c10ef0ae81b182b606c60ad7f74028506c60ac01b182ad03630ab075e82a8af225ce40a84057c2c3a031fe0a780545fc398016ee90e5f07bc2960297220e5005bc2827d780a3b07bc28c0288d30e240614e83800511a60f040c1ef03c014b9100ef40a23283c2) (_V 9 0x524051f011b0519061209080c3f123e0a42)))))))))))) (_J 58 (_Z 63 58) (_J 58 (_V 5 0x13a02120108013f023e) (_J 40 (_V 11 0x5280524011b05160414050c010902411440023f203d) (_J 40 (_V 24 0x28f043bc2ba43bc0ad90ef02b510ef0abc87782ac54ab0aa41e4d583a80126c40e8c1b582a203a0e80e840429f03a001f3ec0e7bcff429bd7af0a603954683970508ba0e50395828204e6b00e3bd15c2890a1ba80e0007a2b83c10c91cd0efca117403bd) (_J 40 (_V 4 0x105012801090241) (_J 40 (_V 4 0x1280108013f023e) (_J 40 (_Z 40 5) (_J 40 (_Z 63 40) (_J 40 (_Z 18 40) (_J 40 (_V 3 0x1280114083d) (_J 40 (_V 25 0x4f01b182b606c60ad7b38428503630ab00d8c2aa06c60aa404f67c3a81d7a0a8ebc8973902a11aa60a80c7f829e01517f0e6005bba4397c1ef0a580a5c88394016f0a09f5e028ec1ef0a3009df90389017b110e0013bf203c10307bc0f0052e4403bd) (_J 40 (_V 8 0x5280524011b0519061209080c3f123e) (_E (_v 16) (-1) (_V 3 0x120010a0242) (_E (_v 23) 2 (_E (_v 16) 0 (_E (_v 25) (-5) (_V 14 0x30501320130012d022c02200118021403090641103d024504440443) (_E (_v 27) 0 (_V 26 0x13c06c60ad8a2902b5fdd00a141b182b006c60ab451482ac1d7a0aa2bc8973902a1015f0b0e80c7f829e01517f0e6005bba4397c1ef0a580a5c88394016f0a09f5e028ec1ef0a300a234c38901853a0e001446983c10307bc0f0052e4403bd43bc0b180a23283c4) (_V 27 0x23c01517f0ee836302b6052ae40ed0057c2c3b101517f0ebc0a55c83ab3af40aa005782a2b9c80a858ff029e0143f30e600b77483970183de0e5809c0b839402de0a0bebc028e0183de0e33d214289030a740e0007a4283c1060f780f000886043bf1381700ef429c3803c602be160f15aa602c2))) (_V 9 0x524051f011b0519061209080c3f123e0a44)) (_V 26 0x13c0158450ee81b182b606c60ad40561143af02a9c40eac057c2c3a91d7a0aa2bc8973902a131fe0a780545fc398016ee90e5f07bc2960297220e5005bc2827d780a3b07bc28c35430a2098bc2800307bc0f000701183bf6a860af852e4403bd055a4e0f0cd5302c2))))))))))))))))) (_E (_v 7) 2 (_V 9 0x1240403011a01190212010a03080641043f) (_J 40 (_V 11 0x5280524011b05160414050c010902411440023f203d) (_J 40 (_V 19 0x53c21de0ad80f26ac3a893620a8c0dac2a201d0740e8614f82a0f9f60a7a09d829b63600a601caa3439702736e0e501cac2820273580e3a0a8c289050dd40e000415183c106515e0efc4e6dc03bd) (_J 40 (_V 4 0x105012801090241) (_J 40 (_V 4 0x1280108013f023e) (_J 40 (_Z 40 5) (_J 40 (_Z 63 40) (_J 40 (_Z 18 40) (_J 40 (_V 3 0x1280114083d) (_J 40 (_V 21 0x4f01b182b6f70a0a140511943a81d7a0a8ebc8973902a11aa60a80c7f829e0158450e6005bba4397c1ef0a580a77a0394016f0a09f5e028ec1ef0a300a234c38901853a0e001446983c10307bc0f0053bd003bd) (_J 40 (_V 8 0x5280524011b0519061209080c3f123e) (_E (_v 16) 0 (_V 21 0x4f01b182b6f70a0a1475e82a8af225ce40a84057c2c3a031fe0a78056114398016ee90e5f07bc296029de80e5005bc2827d780a3b07bc28c0288d30e240614e83800511a60f040c1ef03c014ef400ef40a23283c2) (_V 9 0x524051f011b0519061209080c3f123e0a42))))))))))))))) (_E (_v 10) 2 (_J 54 (_E (_v 7) 2 (_V 13 0x10705060304070303190612020d020b030a050801010a410840) (_E (_v 16) (-1) (_V 3 0x120010a0242) (_E (_v 10) 1 (_V 13 0x10705060304070303190612020d020b030a0508010108430a3e) (_J 56 (_V 4 0x13801090241013f) (_J 56 (_Z 63 56) (_J 56 (_E (_v 16) 0 (_V 3 0x13801200244) (_E (_v 23) 3 (_J 59 (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x61aa43875b220a180cf0cb342bb76da0ae051482b614520ad451482b014520ab428a42ac586e0a8c08342a20116ac0e8657e829e01cde90e0e7df82990162900e4805e1a038fc7850a371e1428b06d40a2006097038104967c0f0036a02be02f0d00f1a7f902c4)) (_J 59 (_Z 63 59) (_J 59 (_V 6 0x106013b021201080100023e) (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x61aa43875b220a180cf051482bb76da0ae051482b614520ad451482b03cf60ab161b82a3020d0a88045ab03a195fa0a780737a43839f7e0a64058a403920178680e3f1e1428dc7850a2c1b5028801825c0e041259f03c00da80af80bc3403c6659a0b167f902c4))))) (_V 11 0x2060138012f012e022b0129010401030208043e0445))) (_J 56 (_V 25 0x4f00561143c402e9fa0ee01b182b606c60ad40d8c2ac03630aa81b182a9016ee90e1075e82a3af225ce40a84c7f829e01517f0e6307bc2960297220e5005bc2827d780a3b07bc28c0277e40e240c1ef03c3354c0b0813bf203c1025bca0efc52e4403bd) (_J 57 (_V 4 0x13901090241013f) (_J 57 (_Z 63 57) (_J 57 (_J 38 (_Z 63 38) (_J 38 (_Z 38 57) (_J 38 (_E (_v 16) 0 (_V 26 0x8f043bc2b80d8c0ad836302b503630abc0d8c2ae06c60ab00b774838405e8460e98ebd02a3015e0a8ae7202a102ad270e818ff029e02a2fe0e60060f78396052e440e500b78282faf00a38060f7838c04efc80e24183de03c309df900f0412de503bf2972200ef413bed83c4) (_E (_v 23) 2 (_J 59 (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x57c2c387033c32cd0aec51482b614520ad451482b014520ab428a42ac76da0a9961b82a3020d0a88045ab03a195fa0a7804bdc438328a40a65d3702920178680e3de12428d78490a2efd08289015abe0e0405fa103c103598c0f01abd02bf02f0d00f1a7f902c4)) (_J 59 (_Z 63 59) (_J 59 (_V 6 0x106013b012602120108023e) (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x57c2c387033c14520aec51482b614520ad451482b03cf60ab1db682a6586e0a8c08342a20116ac0e8657e829e012f710e0ca29029974dc0a4805e1a038f78490a35e12428bbf420a24056af8381017e840f040d66303c06af40afc0bc3403c6659a0b167f902c4))))) (_V 10 0x2060138012f012e022b011f0208043e04450244))) (_J 38 (_V 13 0x107050603390304072603190612020d020b0508010108400a3e) (_E (_v 12) 0 (_V 3 0x11101430244) (_V 26 0xa8bf8387063c32cd0ae0a2902b628a40ad428a42af0a290ab851482ac022d580e9ac3702a3041a0a8879ec2a0012bf40e7807ca0838347280a480bc34038fba620a36e98828b01a0620e240a6990381013efc0e00040b483c20340c40f041769603c0f7c60afc1786803c4)))))) (_J 57 (_E (_v 16) 0 (_V 26 0x8f017a1183b910ef0ae036302b60d8c0ad40d8c2af03630ab81b182ac02ddd20e10ebd02a3015e0a8ae7202a102ad270e818ff029e02a2fe0e60060f78396052e440e500b78282faf00a38060f7838c04efc80e24183de03c309df900f0412de503bf2972200ef413bed83c4) (_E (_v 23) 2 (_J 59 (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x57c2c387033c32cd0aeddb682b914520ad851482b514520ac051482ad0a290ab161b82a3020d0a88045ab03a195fa0a7804bdc438328a40a65d3702920178680e3de12428d78490a2efd08289015abe0e0405fa103c103598c0f01abd02bf02f0d00f1a7f902c4)) (_J 59 (_Z 63 59) (_J 59 (_V 6 0x106013b013902120108023e) (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x57c2c387033c14520aeddb682b914520ad851482b514520ac0f3d82ac586e0a8c08342a20116ac0e8657e829e012f710e0ca29029974dc0a4805e1a038f78490a35e12428bbf420a24056af8381017e840f040d66303c06af40afc0bc3403c6659a0b167f902c4))))) (_V 10 0x2060138012f012e022b011f0208043e04450244))) (_J 28 (_J 38 (_Z 63 38) (_J 38 (_V 26 0x8f043bc2b90d8c0ad836302b503630abc0d8c2ae06c60ab00ab49c3a63af40a8c05782a2b9c80a858ff029e02ddd20e700a8bf83980183de0e5814b91039402de0a0bebc028e0183de0e3013bf20389030a740e00183de03c36a980b08277e403c104b7940efca5c8803bd) (_J 38 (_E (_v 16) 0 (_V 26 0x8f043bc2b90d8c0ad836302b503630abc0d8c2ae06c60ab00c29d03a63af40a8c05782a2b9c80a840ab49c3a063fc0a780b774839c02a2fe0e60060f78396052e440e500b78282faf00a38060f7838c04efc80e24183de03c309df900f0412de503bf2972200ef413bed83c4) (_E (_v 23) 2 (_J 59 (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x57c2c387033c32cd0aec51482b614520ad451482b014520ab428a42ac76da0a9961b82a3020d0a88045ab03a195fa0a7804bdc438328a40a65d3702920178680e3de12428d78490a2efd08289015abe0e0405fa103c103598c0f01abd02bf02f0d00f1a7f902c4)) (_J 59 (_Z 63 59) (_J 59 (_V 6 0x106013b012602120108023e) (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x57c2c387033c14520aec51482b614520ad451482b03cf60ab1db682a6586e0a8c08342a20116ac0e8657e829e012f710e0ca29029974dc0a4805e1a038f78490a35e12428bbf420a24056af8381017e840f040d66303c06af40afc0bc3403c6659a0b167f902c4))))) (_V 10 0x2060139012f012e022b011f0208043e04450244))) (_J 38 (_Z 28 38) (_E (_v 23) 2 (_J 59 (_E (_v 12) 0 (_V 3 0x11101430245) (_V 26 0x545fc387033c32cd0aec51482b614520ad451482b014520ab428a42ac0116ac0e9961b82a3020d0a88a2902a095fa0a7be50428323940a4805e1a038f5d310a3574c428b0102fe0e240534c83819f7e0a013a702c20205fc0f040bb4b03c0aeb00afc0bc3403c5)) (_J 59 (_Z 63 59) (_J 59 (_V 6 0x106013b021201080100023e) (_E (_v 12) 0 (_V 3 0x11101430245) (_V 26 0x545fc387033c14520aec51482b614520ad451482b03cf60ab0045ab03a6586e0a8c08342a228a40a8257e829ef9410a0c8e502920178680e3d74c428d5d310a2c040bf8389014d320e067df82804e9c0b080817f03c102ed2c0f02bac02bf02f0d00f1596682c4))))) (_V 26 0x515d0a1804f0057c2c3b906c60ad81b182b50158450ebc0561143ae02a9c40ead73902a61d7a0a8ebc88c7f829e016ee90e700545fc398c1ef0a580a5c88394016f0a09f5e028ec1ef0a30d50c28801853a0e000c1ef03c3354c0b09aa182be14b9100ef41569383c4)))))) (_J 38 (_Z 63 38) (_J 38 (_Z 68 38) (_J 38 (_V 26 0x8f043bc2b90d8c0ad836302b503630abc0d8c2ae06c60ab00b774838405e8460e98ebd02a3015e0a8ae7202a1354c0a818ff029e0277db0e700a8bf83980183de0e5814b91039402de0a0bebc028e0183de0e3013bf20389060f780f0c277e403c104b7940efca5c8803bd) (_J 38 (_V 13 0x107050603040726034403190612020d020b0508010108400a3e) (_E (_v 23) 2 (_J 59 (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x545fc387033c32cd0aec51482b614520ad451482b014520ab428a42ac0116ac0e9961b82a3020d0a88a2902a095fa0a7be50428323940a4805e1a038f5d310a3574c428b0102fe0e240534c83819f7e0a013a702c20205fc0f040bb4b03c0aeb00afc0bc3403c6)) (_J 59 (_Z 63 59) (_J 59 (_V 6 0x106013b021201080100023e) (_E (_v 12) 0 (_V 3 0x11101430246) (_V 26 0x545fc387033c14520aec51482b614520ad451482b03cf60ab0045ab03a6586e0a8c08342a228a40a8257e829ef9410a0c8e502920178680e3d74c428d5d310a2c040bf8389014d320e067df82804e9c0b080817f03c102ed2c0f02bac02bf02f0d00f1996682c5))))) (_V 9 0x2060139012f012e022b01440208043e0445)))))))))))))))))) (_E (_v 7) 2 (_V 13 0x10705060304070303190612020d020b030a050801010a410840) (_E (_v 16) (-1) (_V 3 0x120010a0242) (_E (_v 10) 1 (_V 13 0x10708060324040303190612020d020b030a050801010a3e0843) (_E (_v 16) 0 (_J 38 (_Z 63 38) (_J 38 (_J 28 (_V 21 0x4f01b182b6015f0b0e9875e82a3af225ce40a84c7f829e016ee90e70056114398c1ef0a580a77a0394016f0a09f5e028ec1ef0a300a234c38901853a0e00d5302c20511a60f040997cc3bf14ef400ef40c1ef03c3) (_Z 69 38)) (_J 38 (_V 21 0x4f01b182b6016ee90e100bd08c3a61d7a0a8ebc8973902a1015f0b0e80c7f829e0158450e6307bc296029de80e5005bc2827d780a3b07bc28c0288d30e241446983c10265f30efc53bd003bd0288ca0f100c1ef03c3) (_J 38 (_V 13 0x10705060304072603190612020d020b030a0508010108400a3e) (_E (_v 12) 0 (_V 3 0x11102450143) (_V 21 0x158450e1c0cf051482b60116ac0e9961b82a3020d0a8851482a095fa0a7804516438337e60a4805e1a038f6abd0a35aaf428be1200a24054fe03818b2c0a01dd002c201c2400f040c8d703c078800afc0bc3403c5)))))) (_E (_v 12) 0 (_V 3 0x11102450143) (_V 21 0x186a90e1dbdd0286033c14520ad961b82a3020d0a88045ab03a176da0a7e57e829e01cde90e0e2cb0299014e3e0e4805e1a038fc7850a371e1428b06d40a2006097038104967c0f0036a02be02f0d00f140636603c4))))))) (_J 54 (_E (_v 16) (-1) (_V 3 0x120010a0241) (_J 56 (_V 8 0x938030402240303011b05190612050a) (_J 56 (_Z 63 56) (_J 56 (_E (_v 7) 2 (_V 8 0xc0605380524011b0519061209081242) (_E (_v 16) 1 (_J 28 (_J 38 (_Z 63 38) (_J 38 (_Z 38 56) (_J 38 (_V 26 0x8f036302b60d8c0ad40d8c2af03630ab81b182ac10ef0aa40be6143a63af40a8c05782a2b9c80a840ab49c3a063fc0a780b774839c02a2fe0e60060f78396052e440e500b78282faf00a38060f7838c04efc80e24277e403c2060f780f0012de503bf2972200ef413bed83c3) (_J 38 (_Z 28 38) (_V 26 0x8f036302b60d8c0ad40d8c2af03630ab81b182ac10ef0aa6e7202a63af40a8c05782a2354c0a818ff029e02ddd20e71f97c29b2b230a60060f7839602380a0e500b78282faf00a38060f7838c7e710a2606a8280fce20b08183de03c00142fb0efc4701403bd))))) (_Z 28 56)) (_V 25 0x114d7d0e1828f10ef02b643bc0ad443bc2af10ef0ab887782ac54ab0aa43954683840126c40e8c1b582a203a0e80e843f4bc039f01f3ec0e78175d5c39b1005bd0e641e4d583960924b60e48395828204e6b00e381e4d5838c1be3270e207935603c037c64e0ef886eb603c3))) (_J 56 (_V 24 0x15138286033c0190eb0f0807e53c3b814520ad851482b50a290ab028a42aa14520aa561b82a3020d0a88045ab03a195fa0a78164b543830277e40e6805f2643980245cd0e580b5678394044d0a0805e1a038e0245cd0e327f902c10917340f005ab3c03bd) (_J 57 (_V 7 0x30609390524011b05190612050a) (_J 57 (_Z 63 57) (_J 57 (_E (_v 7) 2 (_V 9 0x706053905040503011b0519061209081242) (_J 28 (_J 38 (_Z 63 38) (_J 38 (_Z 38 57) (_J 38 (_E (_v 16) 1 (_V 26 0x8f043bc2b80d8c0ad836302b503630abc0d8c2ae06c60ab00c29d03a63af40a8c05782a2b9c80a840ab49c3a063fc0a780b774839c02a2fe0e60060f78396052e440e500b78282faf00a38060f7838c04efc80e24183de03c004b7940efca5c8803bd04efb60f0c277e403c2) (_V 25 0x3fb320e1818f0cb342b828a40ad8a2902b50a290abc28a42ae14520ab00f5138384b0dc0a8c10682a2022d580e8413b0d439f012bf40e781314a039c0297220e6c142ac0399048b9a0e58226828202f0d00e38122e6838c0880da0e2048b9a03c01101b40ef82c60c83c3)) (_J 38 (_Z 28 38) (_V 26 0x8f043bc2b80d8c0ad836302b503630abc0d8c2ae06c60ab2e7202a63af40a8c05782a2354c0a818ff029e02ddd20e71f97c29b2b230a60060f7839602380a0e500b78282faf00a38060f7838c7e710a264a64280060f780f00050bec3bf11c0500ef7f3882c2))))) (_V 26 0x10f087782b81b180ad86c602b506c60abc1b182ae0d8c0ab1d7a02a302bc0a8805ce403a16a980a831fe029e0380cd0e7005bba439a03d7130e600c1ef0396077eb60e5016f028201f5e00e380c1ef038c0592d50e241297fc3800c1ef00f001489b43bf3bf5b00ef42c96a83c2))) (_J 57 (_E (_v 7) 2 (_V 25 0x34fe10e1808f175342b910ef0ae036302b60d8c0ad40d8c2af03630ab81b182ac3af40a8c05782a2b9c80a858ff029e07d6ca0e0c0ab49c39a0a290a64060f783962c0a0a480b78282faf00a38060f7838c0317ad0e21aa602c1060f780f0018bd683c2) (_E (_v 16) 1 (_V 26 0x8f017a1183b910ef0ae036302b60d8c0ad40d8c2af03630ab81b182ac02ddd20e10ebd02a3015e0a8ae7202a102ad270e818ff029e02a2fe0e60060f78396052e440e500b78282faf00a38060f7838c04efc80e24183de03c004b7940efca5c8803bd04efb60f0c277e403c2) (_V 25 0x3fb320e1818f01314a03b932cd0ae0a2902b628a40ad428a42af0a290ab851482ac0899760e12c3702a3041a0a8808b5603a104ec350e7c04afd039e0297220e6c142ac0399048b9a0e58226828202f0d00e38122e6838c0880da0e2048b9a03c01101b40ef82c60c83c3))) (_E (_v 0) 0 (_E (_v 7) 2 (_V 8 0x706011b05190612050a090812430542) (_J 28 (_J 38 (_Z 63 38) (_J 38 (_V 26 0x8f043bc2b90d8c0ad836302b503630abc0d8c2ae06c60ab00ab49c3a63af40a8c05782a2b9c80a858ff029e02ddd20e700a8bf83980183de0e5814b91039402de0a0bebc028e0183de0e3013bf20389030a740e01aa602c1060f780f0012de503bf2972200ef4277e403c3) (_J 38 (_Z 66 38) (_J 38 (_Z 28 38) (_V 26 0x8f043bc2b90d8c0ad836302b503630abc0d8c2ae06c60ab2e7202a63af40a8c05782a2354c0a818ff029e02ddd20e71f97c29b2b230a60060f7839602380a0e500b78282faf00a38060f7838c7e710a264a64280060f780f00050bec3bf11c0500ef7f3882c3))))) (_V 26 0x10f087782b91b180ad86c602b506c60abc1b182ae0d8c0ab1d7a02a302bc0a8805ce403a16a980a831fe029e0380cd0e7005bba439a03d7130e600c1ef0396077eb60e5016f028201f5e00e380c1ef038c0592d50e241297fc3800c1ef00f001489b43bf3bf5b00ef42c96a83c3))) (_E (_v 7) 2 (_V 25 0x34fe10e1808f043bc2b90d8c0ad836302b503630abc0d8c2ae06c60ab0ebd02a3015e0a8ae7202a163fc0a781f5b2838302ad270e6828a42990183de0e58b02829202de0a0bebc028e0183de0e300c5eb43886a980b04183de03c0062f5a0f0d75342c2) (_V 26 0x8f043bc2b90d8c0ad836302b503630abc0d8c2ae06c60ab00b77483843af40a8c05782a2b9c80a84d5302a063fc0a79f97c29b2b230a60060f7839602380a0e500b78282faf00a38060f7838c7e710a24183de03c00142fb0efc4701403bdfce20b0c0dc1ac3c2)))))))))))) (_E (_v 7) 2 (_V 20 0x229bb0e1804f01b182b61d7a0a8ebc8973902a11aa60a80c7f829e04a5ff0e0c0614e839a2cf50a6707bc2966c8c0a4805bc2827d780a3b07bc28c40d50a28081b6c388040db60f040c1ef03c0) (_J 28 (_J 38 (_Z 63 38) (_J 38 (_V 21 0x4f01b182b60144650e9875e82a3af225ce40a846a982a031fe0a7805bba439c0158450e6307bc296029de80e5005bc2827d780a3b07bc28c0288d30e240614e83800511a60f040c1ef03c00265f30efc53bd003bd) (_J 38 (_V 21 0x4f01b182b640d50a9875e82a3af225ce40a846a982a031fe0a7805bba439c40e10a6c4f80298c1ef0a58046288394016f0a09f5e028ec1ef0a3103a828981d40b040c1ef03c09fcc0afc2314403bd) (_J 38 (_Z 28 38) (_V 21 0x4f01b182b65ce40a9875e82a3af221aa60a80c7f829e016ee90e71038429b13e00a6307bc2960118a20e5005bc2827d780a3b07bc28c40ea0a25035428081d40b040c1ef03c09fcc0afc2314403bd))))) (_V 21 0x43c1b180ad9d7a02a302bc0a8805ce403a16a980a831fe029e03a2ab0e7005bba439a03f22b0e600c1ef03960799ce0e5016f028201f5e00e380c1ef038c05d6910e241297fc3800bad220f04307bc03c0054b110efcf339c03bd)))))) (_E (_v 3) 0 (_E (_v 10) 2 (_J 54 (_E (_v 16) (-1) (_V 3 0x120010a0241) (_E (_v 25) (-5) (_J 58 (_V 23 0x511dc387013c02968c0ee81b182b3014b460ec8052d183b0014b460eb4091af03a41d7a0a8ebc8973902a11aa60a80c7f829e03a2f30e0c04c2803990273e20e49f5e028e01c6ff0e34071bfc38b0143080e040a24003c2071bfc0f00098b583bf) (_J 58 (_Z 63 58) (_J 58 (_V 24 0x9df6c387063c0278110ee8a2902b628a40ad428a42af0a290ab851482ac32cd0aa6c3702a3041a0a8808b5603a19fe40a8004afd039e0145f60e0e05a42980434780e480bc34038e641c0a35907028b026f410e040636603800190700f02a2702bf) (_E (_v 23) 3 (_J 55 (_Z 63 55) (_J 55 (_V 3 0x1370124013f) (_J 55 (_V 13 0x237030501320130012d022c0118021403090242063e103d0443) (_J 55 (_E (_v 7) 4 (_V 13 0x10703370324040303190612020d020b050801010840083f0a44) (_V 26 0x51194387033c14520ad851482b5f0320a1451482b014520ab4f3d82ac586e0a8c08342a20116ac0e853fc82a095fa0a7b1364283274e0a60ac202940178680e390bf428d42fd0a2c0512003890140180e071b30280010bf40f000561003bd0289000f1196682c3)) (_E (_v 7) 4 (_V 13 0x1070337033203240403020d020b0208010106420840053f0444) (_V 26 0x51194387033c14520ad851482b5f0320a1451482b014520ab4f3d82ac586e0a8c08342a20116ac0e853fc82a095fa0a7b1364283274e0a60ac202940178680e390bf428d42fd0a2c0512003890140180e071b30280010bf40f000561003bd0289000f1196682c3)))))) (_V 24 0x307bc287023cf7720ae836302b60d8c0ad708042b2f7720abc0785603ab01c6ff0ea7fde82a43af40a8c05782a2b9c80a84d5302a063fc0a78a7a8283011f320e60089ab0394faf00a3afc442810184020f0804deb83bf1135600ef40f40f03c3))))) (_E (_v 27) 1 (_E (_v 10) 1 (_V 25 0x15f0b0e1c0cf051482b679ec0ad5abd028514520ac051482ad3cf60ab161b82a3020d0a88045ab03a195fa0a7804bdc438328a40a65d3702920178680e39e12428d78490a2efd08289015abe0e05db68280cb340b0e7f902c1017e840ef80784903c4) (_J 58 (_V 26 0x51194387033c32cd0ae851482b614520ad7c0c828514520ac051482ad0a290ab161b82a3020d0a88045ab03a14ff20a8257e829ec4d90a0c9d382982b080a5005e1a038e42fd0a350bf428b0144800e24050060381c6cc0a00042fd03c00289000ef80561003bd) (_J 58 (_Z 63 58) (_J 58 (_V 25 0x266ec0e1c18f00a67bc3ba28a40ad8a2902b532cd0ac428a42af0a290ab851482acb0dc0a8c10682a2022d580e867f902a0012bf40e780408e838381690a6011e0d039202f0d00e3908f828d423e0a2c09794838101f3320e0196682c20108f80f02a2702bf) (_E (_v 16) 0 (_V 26 0x13c06c60ad8a2902b5fdd00a141b182b006c60ab451482ac1d7a0a8ebc8973902a1015f0b0e80c7f829e01517f0e6005bba4397c1ef0a580a5c88394016f0a09f5e028ec1ef0a300a234c38901853a0e010ef02c30511a60ef852e4403bd0288ca0f140c1ef03c4) (_E (_v 23) 2 (_E (_v 12) 0 (_V 3 0x11102470144) (_V 26 0x57c2c387033c14520ad851482b56af40a1451482b014520ab4f3d82ac586e0a8c08342a20116ac0e8657e829e012f710e0ca29029974dc0a4805e1a038f78490a35e12428bbf420a24056af838176da0a000d66303c0017e840ef80bc3403c7659a0b1a7f902c5)) (_V 26 0xcf009d2043ba14520ad851482b50288d30ec409d2043af04d4b00ead61b82a3020d0a88045ab03a1f4850a7e57e829e016baa0e601132ec3970245cd0e580acf00394044d0a0805e1a038e0245cd0e30123eb83800511a60f081284243bf159e000ef426f6c83c60288ee0f14245cd03c4))))))) (_J 58 (_V 4 0x13a0234012b0443) (_J 58 (_Z 63 58) (_J 58 (_V 23 0x183de0e1c10f0071bfc3ba1b180ad9a5902b442fd0ac49f942af27e50ab8d2c82ab75e80a8c0af02a20173900e85aa602a0c7f80a794f5028377650a600b3a9039201f5e00e3805f888381018f0a0e000423e03c385fa0b09c1a02bf) (_V 24 0x307bc287023c43c90ae836302b6f40c0ad06f2028551550ac50f242af7a060aacebd02a3015e0a8ae7202a163fc0a78a7a82830bdc0a63ebc028e2a610a294ff0289bf110a071e142800203300f0e8aa82c26a980b069fe02be))))))) (_E (_v 16) 0 (_V 19 0xc1ef0a1c08f036302b601023b0e14ebd02a3015e0a8ae7202a178490a818ff029e29ea0a0daaf4298b0360a53ebc028e0147fb0e26fc44281c7850a0217e82c1028ff60ef81606c03bd) (_E (_v 10) 1 (_V 19 0x288d30e1c14f087782b693620a8c0dac2a201d0740e86fd0829ff9f60a780be2fc383e1200a64087da83920273580e38051fec38d0147fb0e2c0a06a038106d40a00147fb03c20289000f06b9802bf) (_E (_v 12) 0 (_V 3 0x11101420243) (_V 21 0x15f0b0e1c0cf051482b656a20a1561b82a3020d0a88045ab03a195fa0a7804bdc438314520a6582282920178680e3de12428d78490a2efd08289015abe0e05db682809fe40b040d66303c0017e840ef80bc3403c3))))) (_J 54 (_J 58 (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114083d) (_J 37 (_V 4 0x10501250109023e) (_V 26 0x13c10ef0ae81b182b606c60ad41b182b006c60ab40d8c2ac0144650e9475e82a3af225ce40a846a982a031fe0a783468298016ee90e5f07bc2960e580a5005bc2827d780a3b07bc28c090940d50a000c1ef03c0018afa0efc48f9cb002bd)))) (_J 58 (_Z 63 58) (_J 58 (_V 22 0xf26ac3870a3c03fc130ee90ef02b643bc0ad443bc2af10ef0ab887782ac54ab0aa4049b103a306d60a880e83a03a1010a7c0e8007cfb039ed1920a0cc83829bd7af0a6017dca039204e6b00e380eed543810296a80e02d3a02bf) (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114083d) (_J 37 (_V 4 0x10501250109023e) (_V 26 0x8f00d8c2ba0d8c0ad836302b503630abc1b182ac10ef0aa409df6c3a53af40a8c05782a2b9c80a84d5302a063fc0a78ac8c29802ddd20e5c060f783963e8e0a500b78282faf00a38060f7838c120981aa0a00183de03c00315f40efc90f807d1c03bd))))))) (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114083d) (_J 37 (_V 4 0x10501250109023e) (_V 21 0x4f01b182b60144650e9475e82a3af225ce40a846a982a031fe0a784f80298016ee90e5f07bc296151e0a5005bc2827d780a3b07bc28c090940d50a000c1ef03c00191c00efc48faa3c02bd)))))) (_E (_v 10) 2 (_J 54 (_J 38 (_Z 63 38) (_J 38 (_V 23 0xc1ef0a1c08f036302b60d8c0ad41b182ac06c60aa836302a935710a98ebd02a3015e0a8ae7202a1354c0a818ff029e29ea0a0d74c4298a2aa0a53ebc028e01261d0e26fc44281b3330a03b7a42bf024c3a0ef81455403bd) (_J 38 (_V 26 0x9df6c387063c28a40ad8a2902b50a290abc28a42ae14520ab0cb342a9018d980e9ac3702a3041a0a8808b5603a19fe40a8004afd039e0145f60e0e05a4298bbaa0a500bc34038e641c0a35907028b0278110e2409bd043810190700f00073dd43bf04f0220ef81775403bd) (_J 38 (_V 26 0x9df6c387063c28a40ad8a2902b50a290abc28a42ae14520ab0cb342a90145f60e9ac3702a3041a0a8808b5603a19fe40a8004afd039e81690a62eea829402f0d00e39907028d641c0a2c09e044389026f410e040636603800190700f00073dd43bf04f0220ef81775403bd) (_V 26 0x9df6c387063c28a40ad8a2902b50a290abc28a42ae14520ab0cb342a9022d580e9ac3702a3041a0a8a7f902a0012bf40e780517d838381690a62eea829402f0d00e39907028d641c0a2c09e044389026f410e040636603800190700f00073dd43bf04f0220ef81775403bd))))) (_V 21 0x144650e1c0cf051482b6586e0a8c08342a20116ac0e853fc82a095fa0a7b13642833ba00a60fd682940178680e390bf428d42fd0a2c0512003890140180e071b30280010bf40f036f802bf0289000ef807eb403bd)) (_J 54 (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114083d) (_J 37 (_V 4 0x1250109013f023e) (_J 28 (_V 26 0xe088286023c0d8c0ad836302b503630abc0d8c2ae06c60ab043bc2a90277db0e94ebd02a3015e0a8ae7202a1354c0a818ff029e02ddd20e70ac8c2980183de0e58fa3829402de0a0bebc028e0183de0e30482606a8280060f780f0090f807d1c03bd) (_V 25 0x4f01b182b606c60ad40d8c2ac03630aa81b182a91d7a0a8ebc8973902a11aa60a80c7f829e013d9f0e700545fc398016ee90e5f07bc2960297220e5005bc2827d780a3b07bc28c0277e40e2405ec443800307bc0f03b3842bf04efc80ef852e4403bd))))) (_J 28 (_V 21 0x4f01b182b61d7a0a8ebc8973902a11aa60a80c7f829e016ee90e71038429b13e00a6307bc2960118a20e5005bc2827d780a3b07bc28c40ea0a2503542800307bc0f027f302bf81d40af82314403bd) (_V 21 0x4f01b182b61d7a0a8ebc8973902a11aa60a80c7f829e0144650e70056114398016ee90e5f07bc296029de80e5005bc2827d780a3b07bc28c0288d30e240614e83800307bc0f03dc282bf0511a60ef853bd003bd)))))) (_E (_v 3) 0 (_J 54 (_E (_v 15) 0 (_V 4 0x11e0113103f083d) (_E (_v 14) 2 (_V 22 0x91734387063c28a40ad8a2902b514520ab051482aa28a40aa6c3702a3041a0a8808b5603a19fe40a801458c838301261d0e683a28299c7b80a500bc34038e85ca0a2808f4cc381f37c0a0018f7003c012bf400efea2702be) (_E (_v 7) 8 (_E (_v 16) (-1) (_V 3 0x120010a0242) (_E (_v 12) 3 (_V 15 0x10703240403031906130811020d020b030a050801010a413040083e1043) (_E (_v 25) (-17) (_V 9 0x132012902240403011a02080441043e0244) (_E (_v 27) 3 (_V 26 0x28a44287023c0d8c0ad945202b50d8c0ac036302ad28a40ab0ebd02a3015e0a8ae7202a116140a780c17f8383d6630a686c602993ebc0a5bebc028f3ebc0a3279602889fb30a053cf0280013cb00f04137a003bfd68c0afa1de02c501f5e00f0daa602c2) (_V 25 0xa2910a1c08f036302b60d8c0ac436302aa3af40a8c05782a2b9c80a84c4b029e02999e0e0eed2c29a0d8c0a64faf0296faf00a3cfaf028c83400a227ecc2815cc80a00041a003c1032d000efeedd02be1b180b146c602c401f5e00f0daa602c2))))) (_E (_v 14) 3 (_V 24 0xf26ac3870a3c43bc0ad90ef02b503472b0e1443bc2af10ef0ab887782ac54ab0aa4049b103a306d60a880e83a03a1010a7c0e8007cfb039ed1920a0cc83829bd7af0a600803f839404e6b00e380ff04c38903bb550e040a5aa038007f8260f04401fc03c2) (_E (_v 15) 1 (_V 4 0x11e011310430842) (_V 21 0x245cd0e1c18f0a2902b628a40ad451482ac14520aa8a2902a9b0dc0a8c10682a2022d580e867f902a0c7b80a781458c838301261d0e683a2829902f0d00e3a172828a023d330e07cdf0280a89c0af8190f003c3)))))) (_E (_v 15) 0 (_V 4 0x11e0113103f083d) (_E (_v 14) 2 (_V 18 0x91734387063c28a40adac3702a3041a0a8808b5603a19fe40a801676a83830147fb0e681f10299aca00a500bc34038e7f040a2808f4cc381010e940e001594003c012bf400eff45002be) (_E (_v 16) (-1) (_V 3 0x120010a0241) (_E (_v 12) 3 (_V 21 0x288d30e1c14f087782b693620a8c0dac2a201d0740e840be2fc383e1200a640495d0393051fec0e4409cd6038e0147fb0e34051fec38bbf420a280a06a038106d40a000429f03c1092ba00f003e7d803bfae600af828ff603c2) (_V 20 0x59024387043c1b180ad9d7a02a302bc0a8805ce403a1c7f80a780a44b0383202e0a6ebcac29a1b180a64fea8296fea80a3fdce028e3faa0a300579343819e780a0354c02c14b240af807f5403c2)))))) (_J 54 (_E (_v 15) 0 (_V 4 0x11e0113103f083d) (_J 59 (_V 22 0x1b459c387123c0130ce0eede7b02b679ec0ad5e7b02b079ec0ab4f3d82ac0212940e8c31382a20688080e84077eb03a0018bf40e7805e4e83830147fb0e6c0c84b839908d2700e3810340838a06b7990e066f182801f7e800efe58882be) (_J 59 (_Z 62 59) (_J 59 (_V 23 0x3c9ab0e1ed3a02860a3c03fc130eed0ef02b643bc0ad443bc2af10ef0ab887782ac54ab0aa4049b103a306d60a880e83a03a1010a7c0e834648283320e0a6f5ebc29804033c0e4c139ac038e03bb550e041a4aec3801f3ec00efc8067803bd) (_E (_v 14) 2 (_V 23 0x6d1670e1c48f1e7b02bb79ec0ad9e7b02b579ec0ac0f3d82ac0130ce0ea8084a503a30c4e0a881a20203a101dfac0e8005e4e838301261d0e6c09df603990257280e502349c038e0363ac0e281ade64381144e0a004ae5003c0383dc00efd49982be) (_E (_v 7) 7 (_V 10 0x30601040503011a01190213010a030810400641) (_E (_v 14) 3 (_J 38 (_Z 62 38) (_J 38 (_J 56 (_V 4 0x1380109013e0241) (_J 56 (_Z 62 56) (_J 56 (_Z 38 56) (_J 56 (_V 23 0xc1ef0a1c08f0d5c42c3b3330ae036302b60d8c0ad41b182ac06c60aa836302a93af40a8c05782a2b9c80a84d5302a063fc0a78a7a82835d310a628aa8294faf00a38049874389bf110a07b7a42be0515500f080930e83c1) (_J 57 (_V 4 0x1390109013e0241) (_J 57 (_Z 62 57) (_J 57 (_Z 38 57) (_J 57 (_V 24 0x307bc287023cc7850ae443bc2b80d8c0ad836302b503630abc0d8c2ae06c60ab0c8382a63af40a8c05782a2b9c80a84d5302a063fc0a78a7a82835d310a628aa8294faf00a38049874389bf110a07b7a42be0515500f080930e83c1) (_E (_v 16) (-1) (_V 3 0x120010a0243) (_V 24 0x307bc287023c10ef0ae436302b60d8c0ad40d8c2af03630ab81b182ac675a0a98ebd02a3015e0a8ae7202a163fc0a78a7a82835d310a628aa8294faf00a38049874389bf110a071e14280ede90af9aa602c30515500f080930e83c1)))))))))) (_J 38 (_E (_v 16) 0 (_V 24 0x307bc287023c0d8c0ad836302b503630abc0d8c2ae06c60ab043bc2a9b6960a98ebd02a3015e0a8ae7202a1675a0a818ff029e29ea0a0d74c4298a2aa0a53ebc028e01261d0e26fc44281ede90af990702c30515500f080930e83c1) (_E (_v 23) 8 (_E (_v 10) 8 (_V 25 0x15f0b0e1c0cf051482bb14520ad851482b514520ac0f3d82ac76da0a9961b82a3020d0a88045ab03a1211e0a7804bdc438328a40a6405e1a038e78490a35e12428bbf420a24056af8381074dc00efdabd02be01e1240f1596682c49fe40b0c05fa103c1) (_V 25 0x33c14520aec51482b614520ad451482b03cf60ab00e8d0c3840415d00e9961b82a3020d0a88045ab03a195fa0a7b289c29b2a5e0a68a2902990245cd0e580acf00394044d0a0805e1a038e0245cd0e300500003be0917340f1596682c49fe40b0c5678003c2)) (_V 23 0x183de0e1dc1a0286043c1b180ad86c602b5012ce30ebc04b38c3ae023eae0eac051fec3a9470f0a99d7a02a302bc0a8805ce403a157690a7f1fe029e53d40a0ee9882980145540e5007d78038e017e220e041261d03c40184020f0c28aa803c2))) (_J 38 (_V 22 0x91734387a89c0a1818f0a2902bb28a40ad8a2902b528a40ac051482ac659a0aa81458c83a6b0dc0a8c10682a2022d580e867f902a0c7b80a7804987439a0e8a0a640bc34038e5d260a2808f4cc381cad80a00190f003bf) (_V 24 0xf26ac3870a3c43bc0ad90ef02b510ef0abc43bc2ae21de0ab152ac2a903a0e80e98049b103a306d60a880429f03a001f3ec0e7b4648283320e0a6f5ebc2980200fe0e50139ac038e03fc130e240eed543810296a80e000d1cac3be1007f00f081fe0983c1))))) (_E (_v 15) 1 (_V 4 0x11e011310430842) (_V 22 0x1b459c387123c79ec0aede7b02b679ec0ad5e7b02b03cf60ab004c3383aa0212940e8c31382a20688080e84077eb03a00257280e7805e4e838301261d0e6c09df6039908d2700e380d8eb038a06b7990e04513828052660af84b2d003c3))))))))) (_E (_v 15) 0 (_V 4 0x11e0113103f083d) (_E (_v 14) 2 (_V 18 0x1b459c387123c79ec0ad8084a503a30c4e0a881a20203a101dfac0e8005e4e83830147fb0e6c0a9d083990205e00e502349c038e040d020e281ade643819bc60a0040bc003c0383dc00efc70d82be) (_E (_v 7) 7 (_V 10 0x30601040503011a01190213010a030810400641) (_J 38 (_Z 62 38) (_J 38 (_E (_v 14) 3 (_V 19 0xc1ef0a1c08f036302b642fd0a98ebd02a3015e0a8ae7202a1354c0a818ff029e29ea0a0daaf4298b0360a53ebc028e0147fb0e26fc44281c7850a000408ec3be0581b00f080a3fd83c1) (_V 18 0x1b459c387123c79ec0ad8084a503a30c4e0a881a20203a101dfac0e800e0f7039e01793a0e0c051fec39b02a7420e6405f7f039308d2700e3810340838a06b7990e066f182801c360af82fbf803c2)) (_J 38 (_V 18 0x307bc28706160a1808f036302b66f6a0a98ebd02a3015e0a8ae7202a1354c0a818ff029e018a560e0d606c29a12a20a63ebc028e151e0a28fea8289bf110a05fd502c1) (_J 38 (_V 17 0x245cd0e1f4500286063c28a40ad81676a83a6b0dc0a8c10682a2022d580e867f902a0aca00a78051fec39a07c40a640bc34038e7f040a2808f4cc381010e940e001fd5003bf) (_V 18 0x91734387063c28a40ad808b5603a6b0dc0a8c10682a29fe40a8004afd039e7dbe0a0d606c29b78500a640bc34038eef900a2afbf8289023d330e0678202809df40af805f7f03c1))))))))))) 61 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,⟨rr9,rr10.1⟩⟩⟩⟩,⟨⟨⟨rr10.2,rr11⟩,⟨rr12,rr14.1⟩⟩,⟨⟨rr14.2,rr15⟩,⟨rr16,⟨rr17.1,rr17.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr20,rr21.1⟩,⟨rr21.2,rr22.1⟩⟩,⟨⟨rr22.2,rr23⟩,⟨rr24.1,⟨rr24.2,rr25⟩⟩⟩⟩,⟨⟨⟨rr26,rr27⟩,⟨rr30.1,rr30.2⟩⟩,⟨⟨rr31.1,rr31.2⟩,⟨rr32,⟨rr34,rr35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr36,rr37⟩,⟨rr38,rr39⟩⟩,⟨⟨rr41,rr42⟩,⟨rr43,⟨rr45.1,rr45.2⟩⟩⟩⟩,⟨⟨⟨rr46,rr47⟩,⟨rr48.1,rr48.2⟩⟩,⟨⟨rr49.1,rr49.2.1⟩,⟨rr49.2.2,⟨rr50.1,rr50.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr51,rr52⟩,⟨rr53,rr54⟩⟩,⟨⟨rr55,rr56⟩,⟨rr57,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
