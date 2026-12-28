import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Small74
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
private abbrev nPG:=pZV 15
private abbrev nPA8:=pZL (pZQ nPG)
private abbrev nPB:=pZK 1
private abbrev nPU:=pZV 16
private abbrev nPO:=pZV 7
private abbrev nPBp:=pZL (pZQ (pZA nPB nPO))
private abbrev nPg:=pZV 11
private abbrev nPAH:=pZL (pZQ nPg)
private abbrev nPBq:=pZB 2 (pZB 1 nPA8 (pZL (pZQ (pZA nPB nPU)))) (pZB 3 nPBp nPAH)
private abbrev nPP:=pZV 23
private abbrev nPAe:=pZL (pZQ nPP)
private abbrev nPh:=pZV 9
private abbrev nP8:=pZL (pZQ nPh)
private abbrev nPV:=pZV 22
private abbrev nPAI:=pZL (pZQ nPV)
private abbrev nPb:=pZV 1
private abbrev nPv:=pZL (pZQ nPb)
private abbrev nPp:=pZV 2
private abbrev nP9:=pZL (pZQ nPp)
private abbrev nPI:=pZV 5
private abbrev nPAf:=pZL (pZQ nPI)
private abbrev nPL:=pZD 5
private abbrev nPA9:=pZL (pZQ (pZA nPL (pZC (2) 26)))
private abbrev nPJ:=pZD 14
private abbrev nPAP:=pZQ nPJ
private abbrev nPAg:=pZQ (pZA nPB nPJ)
private abbrev nPAA:=pZQ (pZD 6)
private abbrev nPAh:=pZQ (pZA nPB (pZD 6))
private abbrev nPBA:=pZO nPAA nPAh
private abbrev nPAQ:=pZL (pZQ (pZA (pZA (pZA (pZC (-2) 7) nPJ) nPG) nPU))
private abbrev nPN:=pZV 14
private abbrev nPQ:=pZD 15
private abbrev nPi:=pZD 16
private abbrev nPAR:=pZL (pZQ (pZA (pZA (pZA (pZC (2) 7) nPN) nPQ) nPi))
private abbrev nPBB:=pZA (pZD 6) nPO
private abbrev nPBr:=pZQ (pZA nPBB (pZC (-2) 21))
private abbrev nPR:=pZV 6
private abbrev nPc:=pZD 7
private abbrev nPAi:=pZA nPR nPc
private abbrev nPBs:=pZQ (pZA nPAi (pZC (2) 21))
private abbrev nPAj:=pZA nPc (pZC (-2) 11)
private abbrev nPW:=pZV 26
private abbrev nPBt:=pZL (pZQ (pZA nPAj nPW))
private abbrev nPAk:=pZA nPO (pZC (2) 11)
private abbrev nPd:=pZD 26
private abbrev nPBu:=pZL (pZQ (pZA nPAk nPd))
private abbrev nPM:=pZK 2
private abbrev nPS:=pZV 3
private abbrev nPBC:=pZL (pZQ (pZA (pZA nPM nPS) (pZC (-2) 13)))
private abbrev nPj:=pZV 10
private abbrev nPw:=pZD 11
private abbrev nPk:=pZV 17
private abbrev nPBv:=pZL (pZQ (pZA (pZA (pZA (pZA nPB nPb) nPj) nPw) nPk))
private abbrev nPH:=pZD 21
private abbrev nPAS:=pZA (pZD 1) (pZC (2) 2)
private abbrev nPq:=pZV 21
private abbrev nPBw:=pZL (pZQ (pZA nPAS nPq))
private abbrev nPBD:=pZA nPp nPw
private abbrev nPK:=pZD 22
private abbrev nP1:=pZD 9
private abbrev nPBE:=pZA nPp nP1
private abbrev nPD:=pZD 23
private abbrev nPBx:=pZO (pZQ (pZA nPBD nPK)) (pZQ (pZA nPBE nPD))
private abbrev nPX:=pZD 2
private abbrev nPY:=pZV 8
private abbrev nPAl:=pZA (pZA nPO nPY) nPg
private abbrev nPx:=pZD 24
private abbrev nPr:=pZD 8
private abbrev nPBF:=pZA (pZA nPc nPr) nPw
private abbrev nPl:=pZV 24
private abbrev nPs:=pZD 10
private abbrev nPBG:=pZA (pZA nPX nPY) nPs
private abbrev nPBy:=pZL (pZQ (pZA nPBG nPP))
private abbrev nPBH:=pZA nPp nPr
private abbrev nPBI:=pZA nPBH nPj
private abbrev nPBz:=pZL (pZQ (pZA nPBI nPD))
private abbrev nPy:=pZD 3
private abbrev nP4:=pZC (2) 4
private abbrev nPz:=pZL (pZQ (pZA nPy nP4))
private abbrev nPAJ:=pZC (-2) 10
private abbrev nPZ:=pZV 18
private abbrev nPAm:=pZL (pZQ (pZA (pZA nPAJ nPQ) nPZ))
private abbrev nP5:=pZC (2) 10
private abbrev nPBJ:=pZA nP5 nPG
private abbrev nPm:=pZD 18
private abbrev nPAn:=pZL (pZQ (pZA nPBJ nPm))
private abbrev nPe:=pZD 4
private abbrev nPBK:=pZQ (pZA nPe nPZ)
private abbrev nPB0:=pZO nPBK (pZQ (pZA nPZ nPx))
private abbrev nP0:=pZV 25
private abbrev nPE:=pZD 20
private abbrev nPn:=pZD 13
private abbrev nPB1:=pZA (pZA nPB nP5) nPn
private abbrev nPAK:=pZA nPB nPI
private abbrev nPB2:=pZA (pZA nPAK nP5) nPG
private abbrev nPA:=pZN nPB
private abbrev nPF:=pZK 3
private abbrev nPB3:=pZL (pZQ (pZA nPR (pZC (2) 25)))
private abbrev nPAo:=pZC (-88) 0
private abbrev nPBL:=pZC (-700) 10
private abbrev nPBM:=pZC (-1576) 12
private abbrev nPBN:=pZC (-300) 16
private abbrev nPAp:=pZL (pZQ (pZA nPAK (pZC (-2) 13)))
private abbrev nPAB:=pZL (pZQ (pZA nPL (pZC (2) 13)))
private abbrev nPt:=pZD 19
private abbrev nPAL:=pZQ nPt
private abbrev nPBO:=pZA nPA nPn
private abbrev nPB4:=pZA (pZA nPBO nPi) nPt
private abbrev nP2:=pZV 19
private abbrev nPAT:=pZL (pZQ (pZA (pZA nPB (pZC (-2) 17)) nP2))
private abbrev nPAU:=pZA nPB (pZC (2) 0)
private abbrev nPAC:=pZL (pZQ (pZA nPAU nPQ))
private abbrev nPB5:=pZL (pZQ (pZA (pZC (-2) 12) nPP))
private abbrev nPBP:=pZA nPB (pZC (2) 12)
private abbrev nP6:=pZD 12
private abbrev nPAD:=pZL (pZO (pZQ (pZA nPA nP6)) (pZQ (pZV 12)))
private abbrev nPBQ:=pZQ (pZA nPA nPN)
private abbrev nPAM:=pZL (pZO (pZQ nPw) (pZQ (pZA nPA nPg)))
private abbrev nPAq:=pZO (pZQ (pZA nPA nPm)) (pZQ nPZ)
private abbrev nPBR:=pZO (pZQ (pZA nPA nPs)) (pZQ nPj)
private abbrev nPC:=pZN nPM
private abbrev nPBS:=pZO (pZQ (pZA nPB (pZD 0))) (pZQ (pZA nPC (pZV 0)))
private abbrev nPB6:=pZO (pZQ (pZA nPA nPe)) (pZQ (pZV 4))
private abbrev nPAr:=pZO (pZQ (pZA nPB nP6)) (pZQ (pZA nPC (pZV 12)))
private abbrev nPBT:=pZO (pZQ (pZA nPB (pZD 1))) (pZQ (pZA nPC nPb))
private abbrev nPB7:=pZQ (pZA nPA (pZV 12))
private abbrev nP7:=pZL (pZO (pZQ nP6) nPB7)
private abbrev nPf:=pZN nPF
private abbrev nP3:=pZD 17
private abbrev nPAs:=pZO (pZQ nP3) (pZQ (pZA nPA nPk))
private abbrev nPAV:=pZL (pZO (pZQ (pZD 1)) (pZQ (pZA nPA nPb)))
private abbrev nPAt:=pZA nPB nPL
private abbrev nPo:=pZV 13
private abbrev nPBU:=pZQ (pZA nPA nPo)
private abbrev nPAN:=pZL (pZO (pZQ nPn) nPBU)
private abbrev nPAW:=pZQ (pZA nPA nPR)
private abbrev nPAX:=pZL (pZQ nPq)
private abbrev nPB8:=pZL (pZQ (pZA nPL (pZC (2) 25)))
private abbrev nPBV:=pZO (pZP (pZQ nPN) nPAP) (pZP nPBQ nPAg)
private abbrev nPAu:=pZO (pZP (pZQ nPR) nPAA) (pZP nPAW nPAh)
private abbrev nPAv:=pZL (pZQ (pZA nPBB (pZC (-2) 20)))
private abbrev nPAw:=pZL (pZQ (pZA nPAi (pZC (2) 20)))
private abbrev nPB9:=pZL (pZQ (pZA nPAj nP0))
private abbrev nPu:=pZD 25
private abbrev nPCA:=pZL (pZQ (pZA nPAk nPu))
private abbrev nPT:=pZV 20
private abbrev nPAx:=pZL (pZQ (pZA nPAS nPT))
private abbrev nPBW:=pZO (pZQ (pZA nPBD nPH)) (pZQ (pZA nPBE nPK))
private abbrev nPBX:=pZO (pZQ (pZA (pZA nPX nPg) nPq)) (pZQ (pZA (pZA (pZA nP1 nPg) nPq) nPK))
private abbrev nPCB:=pZL (pZQ (pZA nPAl nPD))
private abbrev nPBY:=pZL (pZQ (pZA nPBF nPP))
private abbrev nPBZ:=pZL (pZQ (pZA nPBG nPV))
private abbrev nPBa:=pZL (pZQ (pZA nPBI nPK))
private abbrev nPBb:=pZA nPX nPE
private abbrev nPBc:=pZO (pZP (pZQ nPV) (pZQ nPK)) (pZP (pZQ nPq) (pZQ nPH))
private abbrev nPAE:=pZL (pZQ nP2)
private abbrev nPBd:=pZL (pZQ (pZA nPBP nPK))
private abbrev nPAF:=pZL (pZO (pZQ (pZA nPA (pZD 0))) (pZQ (pZV 0)))
private abbrev nPAY:=pZQ nPL
private abbrev nPBe:=pZA nPA nPI
private abbrev nPCC:=pZL (pZO nPAY (pZQ nPBe))
private abbrev nPAy:=pZO (pZQ nPe) (pZQ (pZA nPA (pZV 4)))
private abbrev nPAz:=pZO (pZQ nPE) (pZQ (pZA nPA nPT))
private abbrev nPCD:=pZO (pZQ (pZA nPA nPi)) (pZQ nPU)
private abbrev nPAZ:=pZL (pZO (pZQ nPX) (pZQ (pZA nPA nPp)))
private abbrev nPBf:=pZO (pZQ (pZA nPf nPr)) (pZQ (pZA nPM nPY))
private abbrev nPA0:=pZO (pZQ (pZD 0)) (pZQ (pZA nPA (pZV 0)))
private abbrev nPCE:=pZL (pZO nPAL (pZQ (pZA nPA nP2)))
private abbrev nPCF:=pZB 2 (pZB 1 nPAE (pZL (pZQ nPY))) (pZB 3 (pZL (pZQ nPZ)) nPv)
private abbrev nPCG:=pZB 5 (pZL (pZQ (pZV 4))) (pZL (pZO (pZP (pZQ (pZV 12)) (pZQ nP6)) (pZP nPB7 (pZQ (pZA nPB nP6)))))
private abbrev nPCH:=pZL (pZQ (pZA (pZA (pZA (pZC (2) 6) (pZV 12)) nPn) nPJ))
private abbrev nPCI:=pZB 10 (pZB 9 (pZL (pZQ (pZA (pZA nPI (pZD 6)) (pZC (2) 17)))) (pZL (pZQ (pZA (pZA nPR nP5) nPK)))) (pZB 11 (pZL (pZO (pZQ (pZA (pZA nPb nPs) nPm)) (pZQ (pZA (pZA nPb nPr) nPt)))) (pZL (pZQ (pZA (pZA (pZA (pZD 6) nPc) nPs) nPT))))
private abbrev nPAa:=pZC (2) 9
private abbrev nPCJ:=pZB 14 (pZB 13 (pZL (pZQ (pZA (pZA (pZA (pZD 1) nPO) nP1) nP2))) (pZL (pZQ (pZA nPX (pZC (2) 3))))) (pZB 15 (pZL (pZQ (pZA (pZA nPAa nPo) nPQ))) (pZL (pZO (pZQ (pZA nPy nPG)) (pZQ (pZA nPG nPE)))))
private abbrev nPCK:=pZB 17 (pZL (pZQ (pZA (pZA (pZD 1) nP3) nPq))) (pZL (pZQ (pZA (pZA (pZA nPp nPh) nPi) nPt)))
private abbrev nPCL:=pZO (pZQ (pZA (pZA (pZA nPI (pZC (4) 9)) nPo) (pZC (-4) 19))) (pZO (pZQ (pZA (pZA (pZA (pZA nPA (pZC (4) 4)) nPI) (pZC (4) 9)) (pZC (-4) 19))) (pZQ (pZA (pZA (pZA (pZA (pZA nP4 nPI) (pZC (4) 9)) nPo) nPJ) (pZC (-4) 19))))
private abbrev nPBg:=pZA nPB nPn
private abbrev nPBh:=pZA nPC nPN
private abbrev nPCM:=pZA (pZA (pZA (pZN (pZK 18)) nPI) nPo) (pZC (4) 16)
private abbrev nPa:=pZN (pZK 4)
private abbrev nPCN:=pZA (pZA nPa nPe) (pZC (2) 22)
private abbrev nPCO:=pZL (pZQ (pZA nPAU nPn))
private abbrev nPCP:=pZO (pZQ (pZA nPA nPw)) (pZQ nPg)
private abbrev nPCQ:=pZB 1 nPA8 (pZL (pZQ nPU))
private abbrev nPAb:=pZL (pZQ nPO)
private abbrev nPCR:=pZB 2 nPCQ (pZB 3 nPAb nPAH)
private abbrev nPAc:=pZQ nPT
private abbrev nPCS:=pZQ (pZA nPBB (pZC (-2) 18))
private abbrev nPCT:=pZQ (pZA nPAi (pZC (2) 18))
private abbrev nPA1:=pZL (pZQ (pZA nPS (pZC (-2) 13)))
private abbrev nPCU:=pZL (pZQ (pZA nPq nPK))
private abbrev nPCV:=pZL (pZQ (pZA nPAS nPZ))
private abbrev nPCW:=pZO (pZQ (pZA nPBD nPt)) (pZQ (pZA nPBE nPE))
private abbrev nPCX:=pZL (pZQ (pZA nPBG nPT))
private abbrev nPCY:=pZL (pZQ (pZA nPBI nPE))
private abbrev nPA2:=pZA nPO (pZC (2) 8)
private abbrev nPCZ:=pZL (pZQ (pZA nPA2 nPV))
private abbrev nPCa:=pZA (pZA nPX nPm) nPl
private abbrev nPCb:=pZO (pZQ nPE) (pZP nPAh nPAW)
private abbrev nPCc:=pZA (pZA (pZA (pZA (pZA nPA nPAo) (pZC (-101) 6)) nPBL) nPBM) nPBN
private abbrev nPAO:=pZC (2) 5
private abbrev nPCd:=pZB 7 nPv (pZB 8 nP9 nPAf)
private abbrev nPCe:=pZB 10 (pZL (pZQ (pZA nPL (pZC (2) 27)))) (pZL nPBV)
private abbrev nPAG:=pZV 27
private abbrev nPCf:=pZL (pZQ (pZA nPAj nPAG))
private abbrev nPCg:=pZL (pZQ (pZA nPAk (pZD 27)))
private abbrev nPCh:=pZL (pZQ (pZA nPP nPx))
private abbrev nPCi:=pZO (pZQ (pZA (pZA nPL nPn) nPAG)) (pZP (pZQ (pZA (pZA (pZA nPL nPAJ) nPQ) nPAG)) (pZQ (pZA (pZA (pZA nPI nP5) nPG) (pZD 27))))
private abbrev nPCj:=pZA (pZA nPb nPj) nPw
private abbrev nPCk:=pZL (pZQ (pZA nPCj nPk))
private abbrev nPBi:=pZL (pZQ (pZA (pZA nPb (pZC (-2) 2)) nPE))
private abbrev nPCl:=pZL (pZQ (pZA nPBF nP0))
private abbrev nPCm:=pZO nPBK (pZQ (pZA nPZ nPu))
private abbrev nPCn:=pZL (pZQ (pZA nPA2 nPl))
private abbrev nPCo:=pZL (pZQ (pZA nPBb nPW))
private abbrev nPBj:=pZA nPA nPG
private abbrev nPCp:=pZA (pZA nPCc (pZC (700) 22)) (pZC (-1226) 26)
private abbrev nPCq:=pZA (pZA nPo nPU) nP2
private abbrev nPCr:=pZL (pZQ (pZA nPCq (pZD 27)))
private abbrev nPCs:=pZA (pZA nPn nPi) nPt
private abbrev nPCt:=pZO nPAL (pZQ (pZA nPCs nPAG))
private abbrev nPCu:=pZO (pZQ nPD) (pZQ (pZA (pZA nPAO nPD) (pZD 27)))
private abbrev nPCv:=pZQ (pZA (pZC (-2) 0) nPG)
private abbrev nPCw:=pZO (pZQ nPc) (pZQ (pZA nPA nPO))
private abbrev nPBk:=pZO (pZQ (pZA nPA nPE)) nPAc
private abbrev nPCx:=pZO (pZQ (pZA nPB nPm)) (pZQ (pZA nPC nPZ))
private abbrev nPCy:=pZO (pZQ (pZA nPA nPr)) (pZQ nPY)
private abbrev nPBl:=pZO (pZQ (pZA nPB nPc)) (pZQ (pZA nPC nPO))
private abbrev nPCz:=pZO (pZQ (pZA nPa nPr)) (pZQ (pZA nPF nPY))
private abbrev nPBm:=pZO (pZQ (pZA nPB nPe)) (pZQ (pZA nPC (pZV 4)))
private abbrev nPC0:=pZO (pZQ (pZA nPM (pZD 0))) (pZQ (pZA nPf (pZV 0)))
private abbrev nPC1:=pZO (pZQ (pZA nPM nPD)) (pZQ (pZA nPf nPP))
private abbrev nPBn:=pZA nP4 nPj
private abbrev nPC2:=pZO (pZQ nPd) (pZQ (pZA nPA nPW))
private abbrev nPC3:=pZO (pZQ (pZA nPB nPu)) (pZQ (pZA nPC nP0))
private abbrev nPA3:=pZO (pZQ (pZA nPB nPw)) (pZQ (pZA nPC nPg))
private abbrev nPC4:=pZL (pZQ (pZA (pZC (-2) 11) nPq))
private abbrev nPC5:=pZL (pZQ (pZA (pZC (2) 11) nPH))
private abbrev nPAd:=pZC (-108) 0
private abbrev nPA4:=pZC (-154) 4
private abbrev nPA5:=pZC (-254) 6
private abbrev nPC6:=pZA (pZA nPF (pZC (4) 12)) nPH
private abbrev nPC7:=pZQ (pZA nPS (pZC (-2) 4))
private abbrev nPA6:=pZC (2) 15
private abbrev nPC8:=pZA (pZA nPAK nPY) nPJ
private abbrev nPC9:=pZO (pZQ nP1) (pZQ (pZA nPA nPh))
private abbrev nPBo:=pZO (pZQ nPBO) (pZQ nPo)
private abbrev nPDA:=pZO (pZQ nPs) (pZQ (pZA nPA nPj))
private abbrev nPDB:=pZO (pZQ (pZA (pZK 6) nPy)) (pZQ (pZA (pZN (pZK 7)) nPS))
private abbrev nPDC:=pZQ (pZA nPS (pZC (-2) 14))
private abbrev nPDD:=pZA (pZA nPA nPAd) nPA4
private abbrev nPDE:=pZQ (pZA nPL (pZC (2) 14))
private abbrev nPDF:=pZO (pZQ nPH) (pZQ (pZA nPA nPq))
private abbrev nPDG:=pZO (pZQ nPm) (pZQ (pZA nPA nPZ))
private abbrev nPA7:=pZN (pZK 5)
private abbrev nPDH:=pZO (pZQ (pZA nPF nP6)) (pZQ (pZA nPa (pZV 12)))
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Small74
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Small74
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.ubQ
namespace Sm740zero
open ugQ
private def tbl:=pZB 34 (pZB 17 (pZB 8 (pZB 4 nPBq (pZB 6 (pZB 5 nPAe nP8) (pZB 7 nPAI nPv))) (pZB 12 (pZB 10 (pZB 9 nP9 nPAf) (pZB 11 nPA9 (pZL (pZO nPAP nPAg)))) (pZB 14 (pZB 13 (pZL nPBA) nPAQ) (pZB 15 nPAR (pZB 16 (pZL nPBr) (pZL nPBs)))))) (pZB 25 (pZB 21 (pZB 19 (pZB 18 nPBt nPBu) (pZB 20 nPBC nPBv)) (pZB 23 (pZB 22 (pZL (pZQ (pZA (pZA nPb (pZC (-2) 2)) nPH))) nPBw) (pZB 24 (pZL nPBx) (pZL (pZO (pZQ (pZA (pZA nPX nPg) nPV)) (pZQ (pZA (pZA (pZA nP1 nPg) nPV) nPD))))))) (pZB 29 (pZB 27 (pZB 26 (pZL (pZQ (pZA nPAl nPx))) (pZL (pZQ (pZA nPBF nPl)))) (pZB 28 nPBy nPBz)) (pZB 31 (pZB 30 nPz nPAm) (pZB 32 nPAn (pZB 33 (pZL nPB0) (pZL (pZO (pZQ (pZA nPe nPl)) (pZQ (pZA nPm nPl)))))))))) (pZB 51 (pZB 42 (pZB 38 (pZB 36 (pZB 35 (pZL (pZQ (pZA (pZA nPX nPH) nP0))) (pZL (pZQ (pZA (pZA (pZA nPS nPj) nPE) nPD)))) (pZB 37 (pZL (pZO (pZQ nPD) (pZQ nPK))) (pZL (pZO (pZQ (pZA nPB1 nPG)) (pZQ (pZA nPB2 nPd)))))) (pZB 40 (pZB 39 (pZL (pZO (pZQ (pZA nPA nPg)) (pZQ nPN))) (pZL (pZO (pZQ (pZA nPA nPP)) nPAA))) (pZB 41 (pZL (pZQ (pZA (pZA (pZA (pZK 11) nPR) nPG) (pZC (4) 20)))) (pZL (pZQ (pZA (pZA (pZA nPF nP4) nPj) nPD)))))) (pZB 46 (pZB 44 (pZB 43 nPB3 (pZL (pZQ (pZA nPB (pZV 4))))) (pZB 45 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZN (pZK 1001)) nPAo) (pZC (-101) 6)) nPBL) nPBM) nPBN) (pZC (700) 23)) (pZC (-1226) 25)))) nPAp)) (pZB 48 (pZB 47 nPAB (pZL (pZO nPAL (pZQ (pZA nPB4 nPW))))) (pZB 49 nPAT (pZB 50 nPAC nPB5))))) (pZB 59 (pZB 55 (pZB 53 (pZB 52 (pZL (pZQ (pZA nPBP nPD))) nPAD) (pZB 54 (pZL (pZO nPAP nPBQ)) nPAM)) (pZB 57 (pZB 56 (pZL nPAq) (pZL nPBR)) (pZB 58 (pZL nPBS) (pZL nPB6)))) (pZB 63 (pZB 61 (pZB 60 (pZL nPAr) (pZL nPBT)) (pZB 62 nP7 (pZL (pZO (pZQ (pZA nPf nPx)) (pZQ (pZA nPM nPl)))))) (pZB 65 (pZB 64 (pZL nPAs) nPAV) (pZB 66 (pZL (pZO (pZQ nPAt) (pZQ (pZA nPC nPI)))) (pZB 67 nPAN (pZL (pZO nPAA nPAW))))))))
private def bKA:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (WD 33 (WD 12 (bKA 0x17342035360b577389e815e0400fe63cabb85776aee15dd577e4c72a3e4ffc28fa41755dedddc80b09c9090f81686a01aeaee020c24ef420d0010abe0576c8df8aee95dcabb80478de420c2ff9b6765fe2035672023bc758627a15a00051808b675f11708b845c01fa2feeb8bac7fe77f245f685e405a4e444478b3715d9627902ba023cc7915dbabbb263893189ff8131920b92bb9a5d880b0a4787cf577ac4f55a002992105c5682beabbd0af810e8ae02b92b9016638c0d9e313d0ad00028c045b3af98b845c01fa2feeb8bac7fe0eb2bf922fb42f202d272020bd06843320200a3b424ef420d00109b60156020d10782bbe2bb9a0f0aee55dc6bbb5773d06b5dd1c1880d59c8890f41a10cc808028e13) (WD 37 (bKA 0xb3435363a2027170aeee27a057843fd93260aec15d82bb00fd5dc5531c931a263482622aeed2ec80b09c908cf520c0579c056c82be50fff264e1482015a015a93269326532793268c9937025690181393121e5caef713e815f28837932705770577057700fe64f932649924ffe0993664ed2f2000302722243c520daf380ad9ae804027cc9c2904560ac499349932993c99367ffa99384af0000061ce44487a71715ddc4f40af087fb264c95d82bb00fd5dc5531c931a263482622aeed2ec80b09c8884f520c0579c056c82be50fff264e1326015a015a93269326532793268c9937025690181393121e5c2bbb89e815e1106e4c992bb057601fcc9e4c924c64ffc131d993404bb202c272020bca4180af380ad9057c804f99384c980568056a4c9a4c994c9e4c9a01ffea64dc095a40604e4c4b797270aefb89eab400532420b8ac115d8afd15f037c95c80b31c5860faef958627aad0025773327264c057993c992ab03ffd32695e40ff9016638f0f5f5dee64c56189eab40095df4c980af32793255607ff664dabc81ff202cc71e1ebd395dc041849de841a002157c0aec6ffa237e2bba5772aee011e37908346cecbfc406ace40477ba2bbb57700ae313d02bc004f9930aef15dd2bbaaa63a05707fad04c547fc80b09c8884f3048e12e450000585035f09109c035d215df72bf0ae189f4ae8024aef8cd73327013d9ae5ffec5e672495caf02f05fff47fe40620e484b7c2442700d72e70577c9e10313f215e40069993e95df08365f0a17841be248361577cd0e508e4001ab48f119e9c263189e815d0ae9088ffc95da98f015d5df263926382ba105d2bbb4bb202c272020bc644c98c4fd02be85793a20de4af3532780af327e4c9c93264fff42bcb993da5e640688e40497b609938264815f85779057a15d9b15dd4c9c057993e4c9926493ffa15da993c4bc8000c09c8892f74264ed32735e780adcd792b081b5694c9e13278993a4c9c0474c9d9ffe9581327c4af801001a839213de98909c6cf3af0e2791590002832082e27fe0563af05792bc55e857115affc202d09201fbcc384b91400016140d7abbee57e713e95d00495de95c59ae664e027b35cbffd8bcce492b95e05e0bffe8ffc80c41c9096f4e3679d78713c8ac8001419041713ff02b1d782bc95e2af42b88ad7fe101684900fdf09d090035e1321b006ba0d086640401474e686c2e627a05742ba4223ff2576a63c057577c98e498d131915d082e95dda5d90161390105e264e457e15de415e8576687ff25775327015e64f9326499289924576a64f12f200030272224bebb864ef21064004136c015601060d06341e0577c2bb8d0782bb8abba2bb9ebb99c18406ad2444c7a0d086640401472ec4f20af42bb34a4392bba99380af327c99324c927ff04c922bb73276979000181390111ed8264e989e415e85766815f25775327015e64f932649924ffe09924576a64f12f200030272224bcc0472e92779107400525771910f1cbb8aef4aef2aef0472e11cbc36d1e5d3bff11b601b63472edc1c041c00730e505b7a6243815de657e989e55d0052bc15c59ae664e027b35cbffd8bcce492b95e05e0bffe8ffc80c41c9094f727415de0092bbd313cd64028c4f158e64e15df15de95de023a64d5603ffb41be20090187391121f047014e0040d08073cffc22f865e4989c495d000492f07b98095ce64c25e525e4a5e61324895c0ffcc066006012444b7c2442700d784c86c01ae53) (WD 52 (WS 13 3 0x41a10cc808) (WD 32 (bKA 0x162e6e4e2bb589e815e0447ff263d15d807eaef931c931a263482e95dda5d9016138f0f5e576b13d02bc220dc993457601fcc9e4c924c64ffc131d993404bb202c271e1ebd3abbd627aad0014c9082e2b045762beabbd0af81be4ae40598e3033792d8319c27400030ac3026f7414836bce02b66ba01009f32709931582b1264d264ca64f264d9ffea64e12bc0000187391121ed8577b993389eab40095df4c980af32793259ffd9936992095c56002cc71c1dbd2131395dc64ef420d001090a0576312c0419b11e2bba5772aee4d9d637908356ceabfc406ace444879870972280002c281af577dcafce27d2ba0092bbd2b8b35ccc9c04f66b97ffb1799c92572bc0bc17ffd1ff9018839212df0990d8035d3849b193bd083400421101478bb1220e2dd38936020c041949b2936526d64d8047936ae0c406ace484f7c2742400d74e6c2e5763277a20c95d100856022ffcaba4b9b9aec2bb157550676ae8aba05cd9e54b952d9c90676719901aa395159e2233983e0833c907257620150bff95764e5dcd770aee2aed5cbbb5762aec0e5d92232888cc72ef0f9482c00039672a2f3ebb864ef21064004136c015601060d06341e0577c2bb8d0782bb8abba2bb9ebb99c18406ad2444c7970c4fa15d001245c54cf264e62f08bc01fcc9f264ccc83ff84c8b3276979046000c51c808cf30313e85740049171533c99398bc22f69938993e4c999907ff0991664ed2f208c0018a39111de90d82233983e0833c9072576201595d9397735dc2bb8abb572eed5d8abb03976488c92ffe088cc72ef0f9482c00039672a2f3dd0a3ed31cd7780af20af0013e64c263805700ae931d263aaa63b3fd69862a4ae40584e484678999715e713d568011d28ace0f40af89931c18af8e0b8083d315f78008f15f495c80b31c9892f84884e01ae29) (bKA 0xd4dcd85c2c9c576b13d02bc088ffe4c7a2bb00fd5df263926344c6905d2bbb4bb202c271e1ebd5dd627d02be5106f264e8aee01fcc9f264c93249ffc1326cc9da5e4000604e3c407c0b43500d7162bb0993115f0577105742664c8aede64d9324498c4ffc098d264cc04bb10161490109f02d0d4035cc1d15ddabb8057189e815e0027cc985778aee95dd5531d02b83fd68262a3fe40584e44427a7577ed8a70578627e8af400c95df39aa4c9e02fa64ecc5324c9a2bcb140c505327bff880d51c8898f48e12e450000585035f09109c035d2138f1a020c24ef420d00112bb168048545cbb15dd2bb9577042a35f563790835afaabfc406ace484c7b82bbc657e057057c0aef12b9002766b8cc9e59ae2fff3bc859222b897805e05ffebff080c4a49098f745792157900ae313d02bc21264c2bcc5794af2023a64a05707fed0670ff90161391109f047014e0040d08073d395dc041849de841a00212140aec625a311e2bba5772aee4d9d637908356ceabfc406ace44487c2742400d76c205c80d0440241382004048b061e506708afc2570513e5ff8057400247f1f13270fe3c4c6727fcb35866b3ffe65f2c8c924ae57c82f90fff007e039672a2fbdb9c0b841208e417840c4fc8579001a664f28e47577c20d97c285e106f8920d855df34394406ad2404a7a7156733e15622b4000c1045608aed5e0afe2be6af0af957c6bed5f009f5f495880b49c908cf6c131c579c15e4b13caba00804f9939af0313baf0af2a43e4c992bc93ffda43c51480000188392131e6098f15c264e713eaba01441bc993aaed32713278993299367ff24c904c9732764af2030e724253d3122bbccafcd7c15de4ae80152b8b35ccc9c04f66b97ffbbc8b248ae4bc05e0bffeffc40624e484a7c2442700d784c86c01ae5c9c2057924c9189f40af943ffc993a2bc807eaefc99324c9a8374aef69792030271e20bc40af24992313e815f288379327457900fe64f932649924fffa64ed2f240604e3c417a72be815f08db049df420e800a4aee37fe8e5dc577895f157795778d77b72e88db2b6d8d77a45f080e61c98a8f6c81324579c15e4b13caba00804f9939af0314baf0af2a43e4c992bc93ffda43c51490188392129e98e8af242af2713d02bc20015dcc985798af295e40474c940ae0ffda0ce1ff202c2722213e08e029c0081a100e7c2643600d7567394570c4f205740012be304af4257f13260f51e2b39d12bf93257064aec8afde4a91f2822b9b2503250915fd6af101ec396199e3f))))) (WD 32 (bKA 0x162e6818704e5773c4f21590001830bfe4577a5776aea95dcaba09580560016948d0dde577789eab401106e4c980af32793259ffe9934992095c56002cc71a1bbd39b8aed627a0578111ffc98f457601fabbe4c724c6898d20ba577697640584e3c3d7d70a97589e95a0014c90aee4fff57785603bc95c80b39c585ef6e102bcac4fa057ca20de4c9d15e403f993e4c9926493ff8264d993b4bc9018138f105f34086c00040d0a073dbabb2c4f205742664c8aedd5dc254c7126313fd026324130855dcd2ec405852403f7abbd627aad0014c9082e2b415f55de857c087457015c95c80b31c606cf41a10cc808028ed830d0e0a40ebc80ac415c000027cc909912642991264299326467fea6484ac290002c0720213db852155e602b482bc004f9930992415d264a4c9299393259ffd4c984ae40584e404078af220c84c99c4f40af00052bbe99335de0af003f993c99249909ff8264932712f080c01c8894f41a10cc808028f3264c4e20ae8015dc4c9895d815dbcc9b264893189ff8131a4c98857880976202c2922233da13abb864ef21064004136c015601060d06341e0577c2bb82bb890782bb8abba2bb9ebb99c18406ad248507a6241870972280002c281af18563664ef441a0045dd897fe383158acb97614ef07779bfc54ef4a77858ac9df776f2e0c24043bec03f01aa394165eac6cc9de8834008bbb12ffc7062b15972ec29de0eef37f8a9de94ef0b1593beeede5c18480877d807e03547282cbe12213806bc2643600d741a10cc808028e9cd05c313d0ad00028c0458ffd1d7cc5c22e00fd17f75c5d64eb2bf922fb42f202d272020bc49de841a002136c02ac0418683341e0aef8aee15dc90785772aee35ddabb804faee8e0c406ace484f7a0d086640401476e182e5776c4f20af94a43c993a2bb807f327c99324c927ff04c9b327697900018138f101e2905b13c82be515e7264e1326415a9326932653279326cfff5327095e000302720213cb95ddb13c82be5290f264e8aee01fcc9f264c93249ffc1326cc9da5e4000604e3c4078a416c4f20af94579c99384c99056a4c9a4c994c9e4c9b3ffd4c9c2578000c09c8084f25b063384e80006158604de39) (WD 52 (WS 13 3 0x41a10cc808) (WD 23 (WD 38 (bKA 0x16186ea4155e7015b20af9009f327099320ad499349932993c99367ffa99384af000181390111ee1030e800040b0806bde929f052115e70040ad35a00013e64cd6159264a4c9299393259ffd4c984ae40598e40407a4182ff40e26202392d880101c602ef7e5e7276846d8ae441f5896906e106e08366620dae5d820da20d920da20d9c189658964836506ecbb37479f9018239615de5471766eb92b802efff3518d466a080001bd40f89993350b50a862867e25ffd7ff7504c801dc7da02d252c2b3ebce18a4aed713162415e615e62bc1001abc24c984c8932215c0572521caf066437fd54871a9640628e5454790bd07e430014776313cd8aeec4b120c8011a0c172ec20d141a18345068989e2c4f183028353bac306238301080018a493149effc1b8128778ae20ad0003200033233240ea11d42336066c4cc8bff17fe28004322a008256202c0928293c84883d21900a395e7940ad9057a2909b290d4c9c264d264ca64d264ca64f264d9ffd1485264e12bc80c09c9094f350dcd500d0498084501004048d06def094f4fcbc529962b809ec4b2418291c291c52220135225cbb106941a306941a309828eca8ecd22293f7b82c26914f2031472c2e3c85e83f21800a3d1d962b809ec4b241a004d48972ec41a5068c1a5068c260a3b2a3b3488a4fdee03489c269c1880c51ca0a6f131e2011d5de40af0b47b699325770577657705774f0315263928f91fe828fc781c3bb90181393139f008ec4e559098900b5d6098d4c99ae15ceb8572a3b005531c95d93fd057644c551dc513202ce72a27bdaeec290185c60801016201578c393d253c3e0a4115e760542b66b201009f3273582b1264d264ca64f264d9ffea64e12bc80c39c8088f48307d9c294c58015d072bb8a64c4aee057732bb815dc68f60f0309498e251f11fe8147d68f6677710181494151ebcfced08db15c883eb12d20dc20dc106ccc41b5cbb041b441b241b441b38312cb12c906ca0dd9766e8f3f2030472c2bbea30f955bb215edf14d4435106a0800af8c1a853240af42bd3350cd5bff2ffc9a821908f843e004faec40580e5c5a7c9cd18aeabeac4fe01b0a8148733279af857cebe15f1521cbd96527322a1f00e2849818a015004731d480d49cb0b4f7e41f90bc860028f273462baafab13f806c2a0521ccc9e6be15f3af857c54872f65949cc8a87c038a1260628054011cc752035272c2d3c84883d21900a39c0aff01dfcbc88604f80000309c583afaf3dea15b9056d148276520d4c9e1327499394c9d264e5327c993b3ffd1482932784af901a2392139e263eeaaef902b656907699392bbc15decaef0577a785f13264a4123ff829063c2f0ef120342724273dd929f978a536c5700fd896483052385238a444026a44b97620d283460d2834613051d951d9a44527ef70584d229e40628e585c790bd07e4300147a3b6c5700fd8964834009a912e5d8834a0d1834a0d184c14765476691149fbdc0691384d3831018a39414deaf3c03f0adc82be8a413b2906a64f0993a4c9ca64e93272993e4c9d9ffe8a414993c257c20034472428bde1e9f28f42bae1a02c620af4533271058802c49316498b14c58654c78813fd8044c5a12c44060924c4b7bf2f25782938cb080e0e14461050452572388030a4904afbc88e2d090020586041e42f41f90c0051dfe82780a00c2ddef7c7115c800969a673271fc81f90d9ae0cd737ff8ffa33243cd0b9a4af944062924c537a63e1e168f036bbe48e1000755dee64e55de15ded5de15dede17441a4cfc40f20cfc027acb880d01c90a4f3815fe03bf97910c09f000006138b075e94ecbc62bc03f625c9070a3a147414708056a465cbb8836506c60d941b184e0a3b951dcd23149fdee11528709d184b2035672c303f15c03f625920c28e0a388026a44b97620d283460d2834613051d951d9a44527ef701a44e134e0c40628e54567930e01fabac815e168ee0499325730573657305734f0781264928e91ff828e81bc1e1dd480c09ca09ef62795721319015af38263a9939af0af3af0af2a43e4c992bc93ff82bc9131aa43c51480000188394141e59) (WD 63 (bKA 0x1b05861ba905579c056c82be4027cc9c264c82b5264d264ca64f264d9ffea64e12bc000604e40447bd3e148215e790ad8d72014cc9c6b02b09326499314c9b264ccffea9934257800000c3a4808af484a301ff82ce4313c05f0ad000680017c653264560158d7ce17ce62be2bd0ffc7ff180046418aca2b080122bef571018a39717df0cec6279b15dd896241900234182e5d841a28343068a0d1313c589e3060506a775860c4706021000314926293cd08b77404820904514510842801012442078a11abb86294c4e22b2000d5e0154332613214c8457015c2550abb8abb8d783062d7912b080b4a4a0a0fbc88e2d090020586041e42441e90c8051dd069025d03429011c446040100e341d7bd2551d962b809ec4b241a004d48972ec41a5068c1a5068c260a3b2a3b3488a4fdee03489c269c1880c51ca0a6f4c91ba393691083220c100264192e5d04c924c914c924c924c914c934c9339a220c738301330018049314de4c7ea41a57790ad000009e99335d857675d85764f0bd320d1e2ff851e8f0b600077620314724263c61d928c4f362bbb12c483200468305cbb0834506860d141a26278b13c60c0a0d4eeb0c188e0c04200062924c527a649dd1b9b4884191060801320c972e826492648a64926492648a649a6499cd110639c18099800c02498a6f787a7c98a0daa067dc267a11cb11b640089bf8c50781078a628a628932b198a3e5a12661a6802669e1e101ab493155eff413c0500616ef4a6995f1c457200299938fe40fc86cd7066b9bffc7fd19921e685cd257ca2031492629bfc0851c70f1656d5ca7ab11b640089bf8c71483148f1483148de1b1f0238e21a9a14f00a9a9594c406ad24c567bdf03dfcbc88604f80000309c5834f4a130804762ba627915d00164c8a64e4af02bccaf02bc95fe26119845321e6058a1b3818a04c8d5ff3e21018a396169f5e74c4f2ae4263202c4c7532735e15e75e15e5487c993257927ff0579226354878a2900000310728283c61392a0120c12c0e6c0474e3389e8ad0013c8704112ccc9895295195295044b28664e6ce08957dc1444b64ae405a0e5854792205ba808ee92c6cc6e88ae00980200bcae1bc1451664e778bbc3de2ef051457ffab755bc264a95d37801580c514b0bcf4b01cdc258713c8ac8004f20e08112c664c25452a19514a890cc4e6c704255eb82825710168494139e5d41ff44338e2790ac80026e812b06ec53260aee4aee2aee4aee4890ffc3bb0a1f94ac5bb0be5002d292a2abc4168313c64ef220c5cb04020a10227cc18901cb64c4b820ce48338a0ce48339416182c651f93123e58efc8406a92545e7a5182470972280002c281af84884e01ae9105de2eef011cafe627a57004c02009957c257aeb7664e7fd7fcffd7fc3add777aeef4ef6c3512bc219ef0056031252c2ebdc0b2ecb8a692772083c123cc607076e5d8714d38a65c534e29aca9c86870705f2ccb2ca600694e484e7c31bc3779e3bd94afa313915a0012ae12b1b2994c987f93fc5fe4ff0b2997799779cab8cac03780c49ca0a4f7ff13bad4bdc989e20af49289e04af077794c9c25de52ef197794bbda14c9912bc8ef2203780181493149f09109c035c4a387e5277108392ca4444f3181c1c2ca65cbb0e299714c78a65c532c852372191c1c17ca4b29179c0615254587a518243c1008eaf7389f42ba002a4203c41b38cc9c41e5078c1e50786ce3e08f822f10dd0442043c2f126ce6e9080c51cb8b8f98fc61c4fc815f4cc0af82bbe3327da64e298f8932624c998cd622bc8083239495f101a249112de910048816ea023ba4b1b31ba22b802600802f2b86f051459939de2ef0f78bbc14515ffeadd56f0992a574de0056031452c2f3cba83fe88671c4f215900059583762993057725771577257724487fe1dd850fca560dd077617ca005a5254557bc15627c857200212108ae811c6311304144828505120a2f043e0855d0cc638782aea257080c52498a0f106c02357bdc4fe15ea38100600babd08e1d3278aefcaefaaefcaefd06cc1b2844f854af45f12420579007cf8901ab296185e4d) (bKA 0x5e184a806e2851f9577c02be20af4a664e098f10579263c931e298f09532267fd54c79804af10181492125ed8f02cf4f8c1474577809e15e415c20802305326415402aa4c7498e532e02992cffea65c25b202c472a24bcc07815f00e11860459840081230197a443393b4236c57220fac4b48370837041b33106d72ec106d106c906d106ce0c4b2c4b241b283765d9ba3cfc80c11cb0aefd08b74904080120824114514423510040494091f5e70c52576b898b120af30af315e0800d5e1264c26449910ae02b9290e5783321bfeaa438d4b2031472a2a3d9b34cf020d015f9577105704cb04cb0265118994a64c08348835a04c714c712651265991c8c40585254537909107a4320147741a409740d0a404711181004038d075ef4f947a15d70d01631057a29993882c40162498b24c58a62c32a63c409fec02262d09622030492625bdc9da11b62b9107d625a41b841b820d998836b9760836883648368836706259625920d941bb2ecdd1e7e40608e58577aa31f2d6ed0af3e3af8cd446a21a8400006cd4532415f0af99a8cd401effd7fe9a843223e21f0027aec80b014b8b4faf386292bb5c4c589057985798af04006af0932613224c8857015c94872bc1990dff5521c6a59018a395151ee834812e81a14808e22302008071a0ebda601a84002398d950465e240100e401e7a41827269807c84c57b713e057133c4cf099d00263329338af6cc9b241f44abda996a65a4ce93180ad5ec01ee4e80b094c0b8fe12e450000585035e5122368047785b277c20c6f11bc43782008017a7c1bc08ead72ec419e419d419e419c8ead5ffd4bad6f04972a7c017d362035653034bd3934dc84cb13c815c133c133c099c441991267057b199318483ca08d32c532c499c498f9c9c40585254517c2742400d7a3b8a3dc0577d9ccc500560a3d851ec51e1000aa3828f14c90f025e047c0978118dfca8eea8f0f82251c1c75637f88da901ab3981a1ed82cf4af3c04f0adc82be8a413b2906a64f0993a4c9ca64e93272993e4c9d9ffe8a414993c257c20034472428bc6298fea3fd2bbe40af08200a013d327257782bbd95de0aef4f0bc44993251f91ffc147e42785e1de640688e5c597d79d313cab9098c80b131d4c9cd78579d78579521f264c95e49ffc15e4898d521e28a400000c41ca0a0f4e1804757b9c4fa05784102bc950ffe015e15dea64e15de95de55de95df914c9a057b2bc841be20190182396159e2011cbfb89f02b8c3077a8004d00c25f1dce99325ee97b65ee97ba9a594c3897c3f98ef404e02c652e293e012a09e12059b1e8a532c57013d896483052385238a444026a44b97620d283460d2834613051d951d9a44527ef70584d229e40628e585c7898f15a3da577902bc004f4c992bb82bbb2bb82bba7818a931c947c8ff4147e3c0e1ddc80c09c989cf30139a4b54e3389e8ac0c1c1838c11006c1044b3326254a54654a54112ca19939b382255efc9912daaf90168398165e8da944802f785b277c20c6f11bc43782008017a7c1bc08ead72ec419e419d419e419c8ead5ffd4bad6f04972a7c017d362035653034bcc09aa00ff13fa15f04c504c50262100762620c531993e5e341e34de341e345d6d844663984662c49886fd86240633822415d6db5ada40730e64717b6269008ec574c4f22b84ca1328264200b2645327257815e657815e4aff1308cc22990f302c50d9c0c522bfe324480c51cc0c2f46d4a24017bc2d93be1063788de21bc100400bd3e0de04756b97620cf20cea0cf20ce4756affea5d6b7824b953e00be9b101ab2981a5e41a2167ac4f902bc0af6057b015e8a605782bbc664f58131e298f12658932cc66eb9145620304926283dd6d4c4b00ff13e815e223222321118400746241118a64e15de95de55de95de6e864f0a098a51185aac862417856e87256c40680e606a7a8e9a4380af5df015f20af0a430a4305213651fa99384c7a4c794c7a4c794cbc8a64d9ffea65e3bcc80c09ca8b0f6c1618047aefa6279057841013295898ea64e42be02bec2be02bea90f114c992bb93ff82bb9132aa43c51590182397169f009f5d6989cab2131201898d4c99ae15ceb8572a3b005531c95d93fd057644c551dc513202ce72a27bc4027abb9c4f40ae8aec9415c2bba9930aee95dcabba577554c740ae0ff515d8413c3fe40584e504e7e301dd0800b7ce92b5033c480201c703cf217a0fc860028e51))) (WD 11 (WD 12 (jI 1446802 0x189e815e0400fe63cabb85776aee15dd577e4c72a3e4ffc28fa41755de55dcbbb9) (WD 39 (jI 1577876 0xc4fa057ca20de4c9cabbc2bbdabbc2bbd785e45326547e4ffe147e003f0b957397779) (jI 1577876 0xc4fa057ca1ffe4c9cabbc2bbdabbc2bbd577e45326547e947e00041baaef957397779))) (WD 63 (bKA 0x4e806c840104011d5dce27a05780030be24c9947208e4d1c823929ea041a44119e1141a483567a9b3910180394151e94d4f0e460908e1aaf646dca648fb1e01f80445a052759bf8ccc9099273242648c9d65cbb28e1b9923324a64ac9d6d54b2035672a2ebd1c32af6236e4f63dc0211680a4eb1bf8c66482648e6482648dcbb1470ce6486648a649db571552c406ad24c577a463ea7008af2caf895c313e01f802cc805f1ccc9c7d05f40fd05f405f1c31c0fff2c7d2c8099252b93208c7280c51cb8bcf470cabd88db93d8f700845a0293ac6fe31992099239920992372ec51c339921992299276d5c554b101ab49315dec52487cd4e870e0e1277d4c22002a4750ef51397716da56da36da56da29f20c527bd436904e0e5bd489f2a039872a2ebd0f951815db712bc313f42bd001a5f11ce453278539529ca54e54a7290f8106c50f939c87c294af2ce481f1406ace585e788400824a0d0627902ba000a17c24c98a3902391a39023914f50106888219e10a0d44f50abb8b39080c024a0aef4220824023d7b1c4fd0af2834200d2f88a0d6a64f1e14bc28f852f0a2da420d8a093f0ad068db49caf101ab395169eb9e147c057c4f55a00257a915e20b9ac2b3ac2b25cf215e147c95d9263a2ba0575ae7b257202cc72a28bc61b0577389e815e1106e4c995770aeed5dc2bbaf0bc992547c9ff851fbe1680eee40584e48467982470972280002c281af84884e01ae90384b044a0000b0c07be12213806ba5421824313d015e113164056f29932573057365730573256f0f0781264928e91ff828e8251dd9dd480c09ca8a0f84884e01ae90201bd89f4057b05131f457394c9c95de0aef657782bbc95ce28ff91264c947e47ff051f8251feceef2034272c2cbe12213806bd6e037e27a05742b6488364ae54c9984e12997814c924ca4ffc132815d932ed2f480b09ca892f189f40af42bb3441b92bba99380af327c99324c927ff04c922bb73276979000181390115e29) (bKA 0x826e184e2bb589e815e0447ff263d15d807eaef931c931a263482e95dda5d9016138f0f5eaeeb13e815f288379327457700fe64f932649924ffe0993664ed2f200030271e203ebb2c4f205742664c8aedd5dc254c7126313fd026324130855dcd2ec405852403f7b6102be0e2a02392d880101c582ef185e6a4a4e30481e48046af7084189f8571e28f143c4401004e1e2f10d9ccc9c83d41e60f5078d9cf827c12f11ba110800fece007acc5018a299199e792011c26084189f8571e28f143c4401004e1e2f10d9ccc9c83d41e60f507af04f825e2374221002f598a031452e2e3d22be808f12c312313e05715e45790af10010098a22578367b3262bbcaeeabbcaee367aaeaabaa578907462402f4be40600a606379e48047098210627e15c78a3c50f11004013878bc4367332720f507983d41ebc13e09788dd088400bd66280c514b8b8f3048e12e450000585035f09109c035d207096089400016180f7c2442700d79a089be0020585039e9c420403804fc46189fa15e08441088108100697c5264f3b4c3699ed30da651c38836306c5088f851c46011e3873b2c59cb2035673034bf804f51f8c4fa057841005441bc99395778577b5778577af0bc45326547e4fffbc2e55ce5de640608e5c53790bd07e4300147305e784a48139a4b54e3389e8ac0c1c1838c11006c1044b3326254a54654a54112ca19939b382255efc9912daaf90168398165e9cd25aa58e27a2b0307060e304401b04112ccc9895295195295243327367044abdf9005755f202d072c29be68226f800816140e7906a4c574623d2bdce27eabc106b0835820d481804f993cd78579d785792e7e08372a3f941ac9e16cbe3cb9fb672c80d41cb8c8f217a0fc860028e90bd48906011d73e713eab8148c148c0a4481007ec47332735c2b9d70ae2c470b9f0a3f2a3f2523247362dfcb9f69d32030e73031bc85e83f21800a3af353c253c9803fdd9e8c587810f020f0040433c006ac66b19942a0854d0a821535a5e4f03978025204c4a1d66112801f932f2b2c480e59cb8d2f1dde1acbbc12e4627d02bc20201ddc8b3b954c9c4bbd4bbccbbd4bbd68c8a0a61512e41fc403f3ffc0184397161ef0cbc3e785805f14627aca43a41b00ae3c34786878640020274c989939326a64e4c9804de16bc35264c9eb07fe02b3bca034052e343d41105268313cab0141814180a088075eb19931e41c8f9072350315031283124713422fb1b853dc4059925c56790bd07e43001476e184e2bb589e815e0447ff263d15d807eaef931c931a263482e95dda5d9016138f0f5e576b13d02bc220dc993457601fcc9e4c924c64ffc131d993404bb202c271e1ebcaecb13c815d011e63c8aedd5dd931c498c4ffc098c905c95dcd2ec4058523c3e7b6102be0e2a02392d880101c582ef5e4e80724ae58106c1e17a57ca0d8e27efc287850784200d2f88abbea64f0aefa577cabbe95df506d1b4878500eec35901ab395175e324c9ce27e815b45209d0fff2a41a993c264e93272993a4c9c856f9327c520841bd056ec95f2034472629bc41b093af547fa67ee589faaef049d61275893a100345f144c9e6bbc2bbcebbc2bbc95df841b349d65e15a4e8d5dfb5c9640730e5c697f0e023bd840d011eea3607e880309c683ef184a1ce990201099e210040589059e3008e997389f40af08205212a20dca8fd4c9c263d263ca63d263ca65e2299367ff4521699764b32030472c2b3d29471a43011d32ce27a0570a42148414810018836547d4c984c7498e531d26394cb800253259ffe4cb6ef240600e585c78c023a65ce27d02bc2081484a88372a3f5327098f498f298f498f299788a64d9ffd1485a65d92cc80c11cb0acf217a0fc860028e51)))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .zero n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*1+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*1+184*0-1000*0+300*n.middle := by
 by_contra! bad
 have f0 : 0 <= n.leading := by
  have aux:=pr.leading_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= 1+n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= 1+n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.firstNumerator := by
  have aux:=pr.first_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : 0 <= n.effectivePole := by
  have aux:=pr.effective_pole_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : 0 <= (-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.effective_pole_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : (0 <= (-n.initialSource) \/ 0 <= 1+(-n.initialSource)) := by
  have aux:=pr.first_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : (0 <= (-n.finalSource) \/ 0 <= 1+(-n.finalSource)) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= (-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= (2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle) := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : 0 <= (-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= (-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : 0 <= 2+n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : 0 <= 1+n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2) := by
  have aux:=pr.middle_plane;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= n.crossOrder+(-2)*n.crossPolynomial+(-n.secondCoefficient) := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : (0 <= (-n.crossPolynomial)+n.firstNumerator+n.secondDenominator \/ 0 <= (-n.firstDenominator)+n.firstNumerator+n.secondDenominator+(-n.secondNumerator)) := by
  have aux:=pr.cross_upper_first;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f25 : 0 <= n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot) := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f26 : 0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f27 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f28 : 0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator) := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f29 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f30 : 0 <= (-2)*n.firstDirection+(-n.leading)+n.polarOrder := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f31 : 0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder) := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f32 : (0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)) := by
  have aux:=pr.polar_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f33 : (0 <= (-n.determinantRoot)+n.shiftedRoot \/ 0 <= (-n.polarOrder)+n.shiftedRoot) := by
  have aux:=pr.shift_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f34 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f35 : 0 <= n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator) := by
  have aux:=pr.S_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f36 : (0 <= (-n.secondNumerator) \/ 0 <= (-n.secondDenominator)) := by
  have aux:=pr.coprime_second;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f37 : (0 <= 1+(2)*n.firstDirection+(-((n.effectivePole+1)/2))+n.leading \/ 0 <= 1+n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder)) := by
  have aux:=pr.polar_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f38 : (0 <= (-1)+n.firstNumerator \/ 0 <= n.initialSource) := by
  have aux:=pr.originY rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f39 : (0 <= (-1)+n.secondNumerator \/ 0 <= (-n.finalSource)) := by
  have aux:=pr.originY1 rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f40 : 0 <= 11+n.finalSource+n.leading+(4)*n.resultantDirection := by
  have aux:=pr.zero_resultant rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f41 : 0 <= 3+(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator) := by
  clear * - sr;omega
 have f42 : 0 <= n.finalSource+(2)*n.terminalDenominator := by
  clear * - rn;omega
 have f43 : 0 <= 1+n.determinantRoot := by
  clear * - kn;omega
 have f44 : 0 <= (-1001)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator := by
  clear * - bad;omega
 have f45 : 0 <= 1+n.effectivePole+(-2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f46 : 0 <= (-n.effectivePole)+(2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f47 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) \/ 0 <= (-1)+(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))+n.wronskianOrder) := by
  clear * -;omega
 have f48 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)) := by
  clear * -;omega
 have f49 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f50 : 0 <= (-2)*(n.secondNumerator/2)+n.secondNumerator := by
  clear * -;omega
 have f51 : 0 <= 1+(2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * -;omega
 have f52 : (0 <= (-1)+(-(n.secondNumerator/2)) \/ 0 <= (n.secondNumerator/2)) := by
  clear * -;omega
 have f53 : (0 <= (-n.initialSource) \/ 0 <= (-1)+n.initialSource) := by
  clear * -;omega
 have f54 : (0 <= (-n.firstNumerator) \/ 0 <= (-1)+n.firstNumerator) := by
  clear * -;omega
 have f55 : (0 <= (-1)+(-n.polarOrder) \/ 0 <= n.polarOrder) := by
  clear * -;omega
 have f56 : (0 <= (-1)+(-n.firstDirection) \/ 0 <= n.firstDirection) := by
  clear * -;omega
 have f57 : (0 <= 1+(-(n.leading/2)) \/ 0 <= (-2)+(n.leading/2)) := by
  clear * -;omega
 have f58 : (0 <= (-1)+(-n.determinantRoot) \/ 0 <= n.determinantRoot) := by
  clear * -;omega
 have f59 : (0 <= 1+(-(n.secondNumerator/2)) \/ 0 <= (-2)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f60 : (0 <= 1+(-n.crossOrder) \/ 0 <= (-2)+n.crossOrder) := by
  clear * -;omega
 have f61 : (0 <= (-(n.secondNumerator/2)) \/ 0 <= (-1)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f62 : (0 <= (-3)+(-n.shiftedRoot) \/ 0 <= 2+n.shiftedRoot) := by
  clear * -;omega
 have f63 : (0 <= (-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) \/ 0 <= (-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) := by
  clear * -;omega
 have f64 : (0 <= (-n.crossOrder) \/ 0 <= (-1)+n.crossOrder) := by
  clear * -;omega
 have f65 : (0 <= 1+(-n.effectivePole) \/ 0 <= (-2)+n.effectivePole) := by
  clear * -;omega
 have f66 : (0 <= (-((n.effectivePole+1)/2)) \/ 0 <= (-1)+((n.effectivePole+1)/2)) := by
  clear * -;omega
 have f67 : (0 <= (-n.finalSource) \/ 0 <= (-1)+n.finalSource) := by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 20 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 18 (.branch 17 (.leaf n.middle) (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2))) (.branch 19 (.leaf n.polarOrder) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))))) (.branch 23 (.branch 21 (.leaf n.resultantDirection) (.branch 22 (.leaf n.secondCoefficient) (.leaf n.secondDenominator))) (.branch 25 (.branch 24 (.leaf n.secondNumerator) (.leaf n.shiftedRoot)) (.branch 26 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨f27,f28⟩⟩,⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f34,f35⟩,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩,⟨⟨⟨f42,f43⟩,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,⟨f49,f50⟩⟩⟩⟩⟩,⟨⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩,⟨⟨⟨f59,f60⟩,⟨f61,f62⟩⟩,⟨⟨f63,f64⟩,⟨f65,⟨f66,f67⟩⟩⟩⟩⟩⟩⟩
end Sm740zero
namespace Sm740one
open ugQ
private def tbl:=pZB 33 (pZB 16 (pZB 8 (pZB 4 nPBq (pZB 6 (pZB 5 nPAI nP8) (pZB 7 nPAX nPv))) (pZB 12 (pZB 10 (pZB 9 nP9 nPAf) (pZB 11 nPB8 (pZL nPBV))) (pZB 14 (pZB 13 (pZL nPAu) nPAQ) (pZB 15 nPAR nPAv)))) (pZB 24 (pZB 20 (pZB 18 (pZB 17 nPAw nPB9) (pZB 19 nPCA nPBC)) (pZB 22 (pZB 21 nPBv nPAx) (pZB 23 (pZL nPBW) (pZL nPBX)))) (pZB 28 (pZB 26 (pZB 25 nPCB nPBY) (pZB 27 nPBZ nPBa)) (pZB 30 (pZB 29 nPz nPAm) (pZB 31 nPAn (pZB 32 (pZL (pZO nPBK (pZQ (pZA nPZ nPD)))) (pZL (pZO (pZQ (pZA nPe nPP)) (pZQ (pZA nPm nPP)))))))))) (pZB 50 (pZB 41 (pZB 37 (pZB 35 (pZB 34 (pZL (pZQ (pZA nPBb nPl))) (pZL nPBc)) (pZB 36 (pZL (pZO (pZQ (pZA nPB1 nPG)) (pZQ (pZA nPB2 nPu)))) (pZL (pZO (pZQ (pZA nPA nPV)) (pZP nPAA (pZQ nPR)))))) (pZB 39 (pZB 38 (pZL (pZQ (pZA (pZA (pZA nPM nP4) nPj) nPK))) (pZL (pZQ (pZA nPR (pZC (2) 24))))) (pZB 40 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZN (pZK 1185)) nPAo) (pZC (-101) 6)) nPBL) nPBM) nPBN) (pZC (700) 22)) (pZC (-1226) 24)))) nPAp))) (pZB 45 (pZB 43 (pZB 42 nPAB nPAE) (pZB 44 (pZL (pZQ (pZA (pZA (pZA (pZA nPB nPo) nPU) nP2) nPu))) (pZL (pZO nPAL (pZQ (pZA nPB4 nP0)))))) (pZB 47 (pZB 46 nPAT nPAC) (pZB 48 nPBd (pZB 49 nPAD nP7))))) (pZB 58 (pZB 54 (pZB 52 (pZB 51 (pZL nPB6) nPAF) (pZB 53 nPCC nPAN)) (pZB 56 (pZB 55 (pZL (pZO (pZQ nPx) (pZQ (pZA nPA nPl)))) (pZL nPAy)) (pZB 57 (pZL nPAz) (pZL nPCD)))) (pZB 62 (pZB 60 (pZB 59 (pZL (pZO (pZQ nPK) (pZQ (pZA nPA nPV)))) nPAZ) (pZB 61 (pZL nPBf) (pZL (pZO (pZQ (pZA nPf nPs)) (pZQ (pZA nPM nPj)))))) (pZB 64 (pZB 63 (pZL nPAr) (pZL nPA0)) (pZB 65 nPAM (pZB 66 nPCE (pZL (pZO (pZQ (pZA nPf nPm)) (pZQ (pZA nPM nPZ))))))))))
private def bKB:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (WD 32 (bKB 0xb18190612212206006b9f0b0aecf13cc15f4541b599312bb12bb12bb01ff327699264c647fe24c79326a0a5d900b0a08892f15d9e27982be8a836b32625762576257603fe64ed324c98c8ffc498f264d414bb20161411125e2c2bb3c4f3057d1506d664ccaec4aec07fcc9da64993191ff8931e4c9a82976402c282022bc576789e60afa2a0dacc9995d895d80ff993b4c9326323ff1263c9935052ec805850404579f0b0aecf13cc15f412663c4aec4aec4aec07fabbda63993191ff8931b20baabbba5d900b0a08892f15d9e27982be824cc7895d895d895d80ff577b4c7326323ff12636417557774bb20161411125e2c2bb3c4f3057d04998f32bb12bb01feaef698e64c647fe24c6c82eaaeee976402c282022bd5d9e27982be973266576257603fd5dc694c7326323fd1263641318d5ddd2ec805850444678c0aef9e27cebb408d5def32702fe9939264b0cd6932724c912578d7000c3a0687cf15df3c4f9d76811abbde64e05fd32724c9619ad264e499224af1ae0018740d0f9e8302179010051c61805990db4f13cd5b400eb1e64c532653255324d326d3255580ffc95a5325eb847fc8059d044457abbc3c4f0eb1a0014c9055df03ff5895c1ac000b3304858f6436d3c4f356d003ac799314c994c954c934c9b4c963ffc4c992571560016740f0fde2bbf3c4fccaf68063577de64f02fe993c93267320b350cc884c9ece291c500035481c22bd06042f20200a3b049de620da00826d82aeceaef8d774d772d771d775d7735ff65774b830883000d5a07888f41810bc808028e25) (WD 48 (WS 13 3 0x41810bc808) (WD 11 (bKB 0xc33322442440c00d72c3ec4f982bf6541bacc9cd5de2aef75778abbd7c2ef1a64cd47e47ff151f9023f85cd5ce6eef20181414145f5e0a101e27e2008656829932cc9c73203321f3275a64c73205ff8332193273a5e440314a20253cf9d919b18910ba63e69c4f5057d215dca63cd5dc55ddd5dc55dcebbc55ded31cd47c8ff4547f2bbddddc8058504c4e7ac3d2bb9a64c55c115f0abb9c03590a257080b3ac404cf70294e037a5076938c98b129064a41da40602001fd20082e558cce295c5278a57148c173520e5483ba40788154a02932528027d238a01cb3181c1ef8ede52e037d12e4ae24332433b0c300803fc19cc9ccad65672b595aa19ca19de0ccabfbca876011e8e34031262a2d3d6319f811f868528b0096831e0c349e1c60d67896380a7ac80209058377d23915e773c6b0a8f151f2022bb946f3ac359eb0d63aee747c68fcd65242057d2b900a3209894f84584801ae3c1d32663c75de105768b98f1abb855dceaee15778a638d47c47fa151f82bb8dddc402c2a2225bf27a7850c0904500400010182419794877808ec4f0ab122631808e4c71cc9c75e0d78f5e0d7a2993195e447ff095e482635d786a29100c42898aaf589d3c05789c82b0ef03bd20001de200120153244bd52f4cbd52f4cbf1de47792ef515733a41bc13a49de52fc01b01ab298185e8cf03bb8fe580aec4f22b60017fc93261fe4ff14bba7f8bfc1de76ae32b0de04acdde61fec031272626bdb1daf1deeaaf8dd80ac3ba1dd4002c2c1fe4ff17f93fc9ddc3bbcab8cac37812b007eaeec05a4e504e7b11c1e03f883bf8b62ead5acab5809e00401f9063e5d2d7b5af5b5ed6bdb5ae6b5d90631c2a706024d1c1920c027c4b000c018b0cafd6652000577310810eb004038b069e258c0afe27982bc9dd98a7fe2eee732632eeb2ee72eeb2ee72ee34a63a92b81fe912b99dd9c32ef802c282a2bbd0a904ebce215b1056ed732714c98a904415aa99354c99a64ed326c7ffc4c9c92bc806050444a7abe0d77e3c4fe20186aef9e64fba64e9264c732059a833210993ace290cc8000d528708af41990b8800028e588c7d89e60afa3873266ae62ae6eae62ae6b5d6e1a649a8e91ff8a8e906836b5d66ade6eea402c282826bc62798ada000a3028b3baf9c5c31700ff45fbeb8dd62ff85d66bf9517dd0bc805a5040457b13cc15e4574c114aece63c0afabbda63993191ff8931a0ae8a0baabbba5d900b0a0808af4666686a6c446e3e705872e31309807f62b9625920c7131419b41460c300801fc187cbb306ac1a706ac1aac4f2c4f7061e20a4203c244200b7018a31718de5c9aa01ff277cc838664866495320c029d32036989cbb9a090a093a090a091a4e312e7624c9c49939a641f281b6614ca0b66624e373ce2403968323a3dd1d8c57734047b1392b1cb1cb565300007eca048ea64dab8ab803f571573247665e4cbdb29931b912cc191014ea26805a0c60617c628202015c8120a0a951a54583062090c04111b00519ca85ef49c6ca5380ffbb3d98b129064a41da40602001fd20082e558cce295c5278a57148c173520e5483ba40788154a02932528027d238a01cb3181c1e5d41c07fdb38f21ac2502250320215dca64cf90f27e43c8d5dcd40c540e5d09a31050358aeee4e6402cc82c2abc523bd8ac2c4a10830a900548120048833172e84834a41a320d2906860cc74821a41498a8ca44288812919878880601454617d779b15eb138ab680393199b39d70d73d70d72a0bb9319b95995d9330895d9131ba0bca89900b3a0a0a2f51f1aebbc42bc415f4b98f14c7151f105754c754c734c7b4c763fdc4c7925720161411119f3ce1326b5de15c0ac854200298e2acc55054d9025504ae202ce91c1b3d60792017f13f6578f823e0abc0601803f78015334f5d9155455315545553c1c9e0ede03fb0cda29604da010fb59a532806a8c5c657a0fde27ccae1f007c09009db4057793c1c0bf9e0c4f066da1f8068214582821369a41732da900c4a098a4f30b91bd73a34c903ec004050a065e83521a10a4051d06042b9713c4000483155d8d5d855d955d8d5d955db4ae84ae98ff90574495880581440477a0cc85c40001472bcf10adc415f92904f3a90673278a64ea9939a64ea9939a64f6993b1ffec520aa64f24af8a001a241214de53) (WD 35 (bKB 0x58ecfcdc31007c5778cf48702fec4f1056ed732735778abbdd5de2aef54c7da64cd48247ff1520e263ddde24030282428be3cc9ce57768afc2aef082b5b2e64e32bb84aefb4c98c99223ff8499344bc88060543c457d778408e837ae27c75892bb8c08eaef1cc9c2aef2abbc6aef2abbde9932d600ffe2ac195dde401100c3a898acf47993d457e15778415a915d8e395dc7327043f4c98c99223ff84992415dbd2f22018150f121e31007c990215cf5e0e2b5ec4de0006158f32469902990e9902990a6d56990699047fc299186d4ee40402c0a2629bc571e64ebc70517de000d163cc98e2e0c5db4c91c5c2ff831748680a438805a543c427899210af3a649c56db89ed26418008c2b4699239930a6495324699254c97a6498ffcc4c8f257100c02890a8f2be7993dd5bb6bb85327b4c8300632b639923993c10fa64e73245ffc3324899003fd2f3201ab41013ded8ff6f934fffdd7c35de295b35d1804eaee793021f648cc843212ba01feaf2402d281e223c6200f8aef348605fd89c415f4b993357715777577157754c7b4c9351f23ff151fc4c7505ddc805850484d7a64ebc70517c22b34001a2c79931c5c18bb699237585ff05d69230142f100b4a87884fc9c9e9dd43464401120040609065e49d384314080040c0c093dc96121b6d4bb011e27b582bb0aee15d4042834c980ad5dc57b15dd2bb482eacd6457504abb805c0598a504f7d9b0280002c2018f5f1caf4023e27c95c3fc1fe2ae8804caee664e0ff68ff64ff68ff66f20fff07fb6c92cc8e646ba280337950189397175e90fcc8d87d00577027f5e27982be8a7fab31e6aee2aeeeaee2aeeb5df698e6a3e8a3ec82eb5deeeee402c282426bdcca03f955aceb015d292700100e341d788caf13cc56d000d161b915d7ce2e18b807fa2fdf5c6eb23acd7f2a2fba17900b4a0808af803e57610af115abc4f100054ac5aee35761576757615765aeeb5763576457665765aee77ce2016051213df5e22b4e574789e2000a958b5dc65742575eaed6aec65748574caecaaecea24402c0a20233dcca03f955aceb015d292700100e341d78afcaef1c4f80132415dc0ffc11792b880b0a4404ef8fe32a4af3ae1830eee006150a069f66c0a0000b08063d98b861912212206006ba21f12b13e6159a004a99395771264e75dc35dcf5dc35dc74838bc2f732474804ffc34819483bf78100d5a098a8f425773c4f982b76541bacc9ccaee2577d9938cc9ed32664c923ff89327264ee97920181411129f08b090035caf06bbc3c4f44053241577c0ffd625708058582028792e27ceb24992604e99339938a0dd506e6837541b88adc55df69933ac23ff8d621325506e22b772ae900c3a0a8b2f761864443e6218ebcf30adc415b92904f3a90629938cc9e2993aa64e6993aa64e6993da64ec7ffb148203fc95f201a2412159e520ef0021a63e3577c2158d0024577093271d7706bb8f5dc1aee1d7736648748027fe0d2053bc040356a242b3e64ef8257718afc2aef082b5b2e64e32bb84aefb4c98c99223ff8499344bc88060543c457a64ef8b89f182b522bb1c72bb815de2993821fa64c64c911ffc24c920aede979100c0a87890f993785786bbc789f10011abb9e64c10fd32464c823ff0932512f024c80018050d105e993be28afc2aef082b522bb1c72bb8e64e087e9931932447ff0932482bb7a5e440302a1e243d632b602b627a2b1fe1fe5dd200003f78532625de4bba97792eea5dc3ff87fb7fc4c88caa9955ee90084bbbff004c0624a606178d5f015e27a563fc7fadd2000011bbb31e2bbcaeeabbcaeedd87ff0ffc01ec6895d2577749ff97600d80b414b8b2f41990b8800028e4f) (WD 51 (WS 13 3 0x41990b8800) (WD 12 (bKB 0xc87c58eca4302fec4e20afa3873266ae62ae6eae62ae6a986e1a649a8e91ff8a8e9129866ade6eea402c2828283d61326057e27b158d746baaae3000abd55c6da66bab5d3aead74eba2aee55ddab8cacada050936802fd7401feb8805a4c6060796f302bf89f315c386070c480216c0aae8d8c63ae975d1eba5d7470c858662c333574605965701e4295c2aea619500c520b8c6f6a6c78f07bd59df2dc54862af680ceda1ae6cf6a1da957367b56b6865cd3f00aa41f009b4023ed2120189413149ef4759c083f6fe3cf6386db010d5e45722b96dc4ae3b7357a20c3f00830579edd0aaf20352726253dc1d9896109806f62bb625920c7131c4d589300801fc187cbb306ac1a706ac1aac4f2c4f7061e20a4203c24420904023d84a80628c5c637a136b15cd89624187130e269008f060f976306960d1c1a5834ac4f16279c183c40a4201e111081830047efe100c520b0bef1e1659b31e3aef082bb45cc98d5dc2aee75770abbc531c6a3e23fd0a8fc15dc6eee2016151112deb024e3457d807f277920c0aef0577aaec4023aec5cbb0833a419ca0ce906735d82bbe15df35d920e25fb88d80bf795da5fe2035473034bc77b1b29d157c37601580ef20779400153260ff13fc2ff13fc4ef30779a55c32b06f012b3b3ccc0625250547b15cdd1c08f989c55b401caf269933ae1ae7ae1ae5521b95e4e0da65d127d1897448af2ea439414900c3a0a0aef30b91bd73a34c903ec004050a065e41930aeb89f5061800120caaecd5d8abb55766aed55de95d12bac7fd057011f256402c0822253cb0576789e60afa09331e6576257603fd5ded31cc98c8ffc498d905d55ddd2ec80585040457a15209d79c42b620addae64e29931520882b55326a99334c9da64d8fff89939257900c0a08894f2bc1aef0f13d1014c9055df03ff5895c201616080a1e1f) (bKB 0x1740323416352c3b1f15df348701ff3b13c415bb5cc9cd5de2aef75778abbd531f6993352091ffc5483898f7778900c0a090a2f264ebaec3004557c1577845634012e64e3aec1aec3575157454c98e640bff0664512f22018a511139e314c057c4f22b0ae857495c2003570cc98ae95746ba55d1ae841b85772ae12b136801a0da3af8d74f5c202d27302dbcf92212206006b95de067e5c4f982b76541bacc9cd5de2aef75778abbd7c2f6993352091ffc54839e177778900c0a090a2f63019f2b86563c4f7ae86ba700060c957714af15131188d5c14af54af331955c3ae86ba3188bfe118b0c6a0169417175e83521a10a4051cfbeee067e7627882b76b9939abbc55deeaef15779a63c7c2f6993352091ffc5483548714c7bbbc48060504c557a15209d79c42b620addae64e29931520882b55326a99334c9da64d8fff89939257900c0a08894f15deeaee10af2e27c4004eaee39930abb955dc6aee557729069d5dc278462f85106a4f0824ae20180512151e57835de1e27a2029920abbe07feb12b8402c2c10143d112212206006b9b84b465000030281ef4884881801af09108a035d90b16111d8fbeee03fe7627882b76857794c9cd5de2aef75778abbcd5de298fb4c99a9048ffe2a41c4c7bbbc48060504c557cc9df04aee315f855de1056b65cc9c6577095df69931932447ff093268979100c0a8788af18a602be2791585742ba4ae1001ab8664c574aba35d2ae8d7420dc2bb95709589b400d06d1d7c6ba7ae1016939816de91091030035e12211406ba23b1f7ddc07fcec4f1056ed0aef29939abbc55deeaef15779abbc531f6993352091ffc5483898f7778900c0a098aaf20de03fcaf0d7634178a0dd4ad095a70057327156c3b4860d18ac156caada456195a14c99c1a2ffc30680a7f6e2018a416189ea29815f62798ac3dd0f75200415dc93262ff2bfc6ff2bfc25771dd85de627779ab8e561de065673bd9eed4031282c2ebd2212206006bc2442280d7763e44626c7a57734c98ab822be15773806b2144ae10167588099eb10508521900bfd799856882be97326299260aea992a99269936992c7ff899324ae402c282022bd8a1af811f62722b1ae8abddaf180001fd780aa5326cae73252b895ccaa6aee55ddd78e0cca1016efa6805a4c585a7a909d48ee15e35cf0d60a90ac022a6c53263ac1ac7ac1ac3a9b1d218690d358a2435257100b328989ef523b8578d73c3582a421521480454d8a64c758358f5835875363a430d21a6b14486a4ae2016651313de312ca2b86c4f98003d760c19c35df0d762d761d762d761c19cf5d86aef3289495da295840314a2227bca41de00434c7c6aef842b1a0048aee1264e3aee0d771ebb835dc3aee6cc90e9004ffc1a40a7780806ad4485679e1702bf89f3057ed15df29939abbc55deeaef1577ec6993351f91ffc547e4096ae73777900c0a098a0f993be095dc62bf0abbc20ad6cb9938caee12bbed326326488ffe1264d12f22018150f115efcb041cf31580ae93bd3e783e791f3880119f38f2e879d979d8f9d979d8bb582acb1f3e27ce470636a6096416a66b8a0ed62e0e8039873035bcae754b015cc1e31e3f30f9a001532625652b19594ac9c860f9f25632b0c804accce6caeec0624e5050792ee76dba5780aee05136000eba14c9d15dc1af655d13e432b057812b05744d7b02bbb00c4a4909af2bc1aef0f13d1014c9055df03ff5895c201616080a1e4b)))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .one n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*1+1<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*1+184*1-1000*0+300*n.middle := by
 by_contra! bad
 have f0 : 0 <= n.leading := by
  have aux:=pr.leading_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= 1+n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= 1+n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.firstNumerator := by
  have aux:=pr.first_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : 0 <= n.effectivePole := by
  have aux:=pr.effective_pole_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : 0 <= (-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.effective_pole_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : ((0 <= n.initialSource /\ 0 <= (-n.initialSource)) \/ (0 <= (-1)+n.initialSource /\ 0 <= 1+(-n.initialSource))) := by
  have aux:=pr.first_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : ((0 <= n.finalSource /\ 0 <= (-n.finalSource)) \/ (0 <= (-1)+n.finalSource /\ 0 <= 1+(-n.finalSource))) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= (-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= (2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle) := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : 0 <= (-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= (-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : 0 <= 2+n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : 0 <= 1+n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2) := by
  have aux:=pr.middle_plane;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : (0 <= (-n.crossPolynomial)+n.firstNumerator+n.secondDenominator \/ 0 <= (-n.firstDenominator)+n.firstNumerator+n.secondDenominator+(-n.secondNumerator)) := by
  have aux:=pr.cross_upper_first;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : 0 <= n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot) := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f25 : 0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f26 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f27 : 0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator) := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f28 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f29 : 0 <= (-2)*n.firstDirection+(-n.leading)+n.polarOrder := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f30 : 0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder) := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f31 : (0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)) := by
  have aux:=pr.polar_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f32 : (0 <= (-n.determinantRoot)+n.shiftedRoot \/ 0 <= (-n.polarOrder)+n.shiftedRoot) := by
  have aux:=pr.shift_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f33 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f34 : ((0 <= n.secondNumerator /\ 0 <= (-n.secondNumerator)) \/ (0 <= n.secondDenominator /\ 0 <= (-n.secondDenominator))) := by
  have aux:=pr.coprime_second;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f35 : (0 <= 1+(2)*n.firstDirection+(-((n.effectivePole+1)/2))+n.leading \/ 0 <= 1+n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder)) := by
  have aux:=pr.polar_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f36 : (0 <= (-1)+n.secondNumerator \/ (0 <= (-n.finalSource) /\ 0 <= n.finalSource)) := by
  have aux:=pr.originY1 rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f37 : 0 <= 2+(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator) := by
  clear * - sr;omega
 have f38 : 0 <= n.finalSource+(2)*n.terminalDenominator := by
  clear * - rn;omega
 have f39 : 0 <= (-1185)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator := by
  clear * - bad;omega
 have f40 : 0 <= 1+n.effectivePole+(-2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f41 : 0 <= (-n.effectivePole)+(2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f42 : 0 <= (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)) := by
  clear * -;omega
 have f43 : 0 <= 1+((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+(-n.wronskianOrder) := by
  clear * -;omega
 have f44 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) \/ 0 <= (-1)+(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))+n.wronskianOrder) := by
  clear * -;omega
 have f45 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)) := by
  clear * -;omega
 have f46 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f47 : 0 <= 1+(2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * -;omega
 have f48 : (0 <= (-1)+(-(n.secondNumerator/2)) \/ 0 <= (n.secondNumerator/2)) := by
  clear * -;omega
 have f49 : (0 <= (-(n.secondNumerator/2)) \/ 0 <= (-1)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f50 : (0 <= (-1)+(-n.determinantRoot) \/ 0 <= n.determinantRoot) := by
  clear * -;omega
 have f51 : (0 <= (-1)+(-(n.leading/2)) \/ 0 <= (n.leading/2)) := by
  clear * -;omega
 have f52 : (0 <= (-n.effectivePole) \/ 0 <= (-1)+n.effectivePole) := by
  clear * -;omega
 have f53 : (0 <= (-((n.effectivePole+1)/2)) \/ 0 <= (-1)+((n.effectivePole+1)/2)) := by
  clear * -;omega
 have f54 : (0 <= (-n.terminalDenominator) \/ 0 <= (-1)+n.terminalDenominator) := by
  clear * -;omega
 have f55 : (0 <= (-n.determinantRoot) \/ 0 <= (-1)+n.determinantRoot) := by
  clear * -;omega
 have f56 : (0 <= (-n.secondCoefficient) \/ 0 <= (-1)+n.secondCoefficient) := by
  clear * -;omega
 have f57 : (0 <= (-1)+(-n.middle) \/ 0 <= n.middle) := by
  clear * -;omega
 have f58 : (0 <= (-n.secondNumerator) \/ 0 <= (-1)+n.secondNumerator) := by
  clear * -;omega
 have f59 : (0 <= (-n.crossPolynomial) \/ 0 <= (-1)+n.crossPolynomial) := by
  clear * -;omega
 have f60 : (0 <= (-3)+(-n.firstCompanion) \/ 0 <= 2+n.firstCompanion) := by
  clear * -;omega
 have f61 : (0 <= (-3)+(-n.firstDirection) \/ 0 <= 2+n.firstDirection) := by
  clear * -;omega
 have f62 : (0 <= 1+(-(n.secondNumerator/2)) \/ 0 <= (-2)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f63 : (0 <= (-(n.leading/2)) \/ 0 <= (-1)+(n.leading/2)) := by
  clear * -;omega
 have f64 : (0 <= (-n.firstNumerator) \/ 0 <= (-1)+n.firstNumerator) := by
  clear * -;omega
 have f65 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) \/ 0 <= (-1)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) := by
  clear * -;omega
 have f66 : (0 <= (-3)+(-n.polarOrder) \/ 0 <= 2+n.polarOrder) := by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 17 (.leaf n.middle) (.branch 18 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) (.leaf n.polarOrder)))) (.branch 22 (.branch 20 (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) (.branch 21 (.leaf n.secondCoefficient) (.leaf n.secondDenominator))) (.branch 24 (.branch 23 (.leaf n.secondNumerator) (.leaf n.shiftedRoot)) (.branch 25 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f33,f34⟩,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩,⟨⟨⟨f41,f42⟩,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,⟨f48,f49⟩⟩⟩⟩⟩,⟨⟨⟨⟨f50,f51⟩,⟨f52,f53⟩⟩,⟨⟨f54,f55⟩,⟨f56,f57⟩⟩⟩,⟨⟨⟨f58,f59⟩,⟨f60,f61⟩⟩,⟨⟨f62,f63⟩,⟨f64,⟨f65,f66⟩⟩⟩⟩⟩⟩⟩
end Sm740one
namespace Sm740three
open ugQ
private def tbl:=pZB 16 (pZB 8 (pZB 4 nPCF (pZB 6 nPCG (pZB 7 (pZL (pZQ (pZA (pZA (pZA (pZC (-2) 6) nP6) nPo) nPN))) nPCH))) (pZB 12 nPCI nPCJ)) (pZB 24 (pZB 20 (pZB 18 nPCK (pZB 19 (pZL nPCL) (pZL (pZO nPAL (pZP (pZQ nPAt) (pZQ nPBe)))))) (pZB 22 (pZB 21 (pZL (pZO (pZQ (pZA nPA nP2)) (pZP nPAY (pZQ nPI)))) (pZL nPBU)) (pZB 23 (pZL (pZQ nPBg)) (pZL (pZQ nPBh))))) (pZB 28 (pZB 26 (pZB 25 (pZL (pZQ nPCM)) (pZL (pZQ nPCN))) (pZB 27 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZK 999) nPAo) (pZC (-101) 5)) (pZC (-700) 9)) (pZC (-1576) 11)) (pZC (-300) 14)) (pZC (700) 19)) (pZC (-1226) 21)))) nPCO)) (pZB 30 (pZB 29 (pZL (pZQ (pZA (pZA nPB (pZC (2) 11)) nPt))) (pZL (pZO nPAh (pZQ (pZA nPC nPR))))) (pZB 31 nPAV (pZL nPCP)))))
private def bKC:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 12 2)) (WS 12 2) 5 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (bKC 0xaa3e92479449df00fc41c40144aecd250915a3d5d315d372ee6bbc6bbcebbc6bbc55df95771e5d19ea29ea4472ed5dfa01cc314175eaf3f056f2be00e0a41a74041472aa414520b327cad8ad9ad8ad89eae29071327805e7abc039252427be6827828018e313ef5c204714297938c14458a2fcc45e3327122f8917c445f2993126491325264ec030e82225bde5189e01f82b9001222ed7508453445608ae64ca2f945f68be517cc5f922f29924df11be4533717e80600c50557b15eb12e041e001629065c1e14767a404a405cbbc62586259625862588b871483ce5d802f170f00f69490a8f9a09e0a00638c4fbd70811c50a5e4e30511628bf31178cc9c48be245f1117ca64c499244c94993b00c3a08896f313c03f057200352f18af155d62bae64c07f4c924c889924c9e018030c0e9e81f20e1000055d49247a624ef220e200a2576692848ad1c8873aba22ba6e5dcd778d779d778d778cf572aee3cba33d453d4011e7aba01cc314175f04d050031e6313cd710271452f2e30dadca22d88bccc9c917c917c88becc9da64c93251324047993a0187312135f04d050031de98c4e415c80091176ba84229dad9445208ae64ca2f945f68be517cef9922f29924df11be008fbe680600c50557c1341400c798c4f35c409c514bcb8c36b7288b622f3327245f245f222fb327699324c944c9011e64e8061cc484d7c1341400c79989c415c400552f0c5787eec55744574e64ee64cd32449908992264c806010383f7c1341400c7f2492678c4fcaf803829069d01051caaf3c54820a41664f95b15b35b15b13d5c520e264f00bcf5780724a484f78f63e6de01305fc60ac11b44172f5c0fc689f05fc456c5fc795b8adc2b6afe3c5fc717f1c02f7f1f00f51498aef826828018ef4cc576c4f22b88023319fc42982a4c493073273898e267898e262cf7298f29932c51314ccf78031462828be09a0a0063cc9939b13c45708023114297931182e38511668b8664e317862f0a2e94c98cc8299160314822253e09a0a0063cc264db139057200352f18af16272aba4575cc980fe992499113200be030061a1f3e09a0a0063cd24876bdc4e02b800230d29767138aba0ae94c9c02f86b8c359324bb50ed435e386bc0356522243de1c1fd49df20f00583bc78775d3e2f0fbc40ef15cbbcbac5d66eb1758e9471de3c39774707c1c1fba51e01ea294169e2edfe9ec7e6df009c17b0e0ba22e92a6f6f8686b817b08bac2fe3e5d7175c2eb57b0f8bd8785fc7a2edf82edfd7b0fc045652a333c95fb89c05700044bc4d74e27157415d2993805e5e712f326494ae12b897865e7806aca44487c1341400c7a3a7a6827828018e61a18980ac0000ae9dda7fc4c74c915d8aed5762bb4ae899125612b0571e1401e02c0526243c4bc8c4e0ac000888a3aa88b22c4c991711708b004d3259589599939c6005a4a444179586d845801028281ef9947989c82b900122bad8688ae3a4327ff664cabb95776aee55dcf8592bb29924f091e1215dbe1680600c50527989e6b88138a29797186d6e5116c45e664e48be48be445f664ed32649928992023cc9d00c398909afea491e1d018c4fcaf80382907273b55e78a9041482cc9f2b62b66b62b627ab8a41c4c9e9d010e80d3d5e01c9294155e8da31ec7cdbc0260bf8c158af00ae07e344f82fe22b62fe3cadc56e15b57f1e2fe38bf8ea36888da35fc7c03d452a2ebdee0fc49df083c005829078c25dc5707482290172ef312c6259c4b189622e1c520f0e5dde0f1c1ea2e1e01ec294165e5dbf8f63f1b7c01382fe3862450eaaa4f7c5f0b97f0312c5fc7c18978312f312d5fc7c5fc78bf8f4bb7e176febf8fc041852a32be578c4e02b800213246bab138aba0aeb32601799313244c9495c257099199380600a444579586d845801028281ef826828018e5d)
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .three n)
 (dg:n.secondNumerator%1=0) (sr:4*1-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*1+300*n.middle := by
 by_contra! bad
 have f0 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.effectivePole := by
  have aux:=pr.effective_pole_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : ((0 <= n.initialSource /\ 0 <= (-n.initialSource)) \/ (0 <= (-1)+n.initialSource /\ 0 <= 1+(-n.initialSource))) := by
  have aux:=pr.first_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= (-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= (2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle) := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : 0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder) := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : (0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)) := by
  have aux:=pr.polar_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator) := by
  have aux:=pr.S_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : (0 <= n.finalSource+(4)*n.firstDirection+n.leading+(-4)*n.secondNumerator \/ (0 <= (-1)+(4)*n.effectivePole+n.finalSource+(4)*n.firstDirection+(-4)*n.secondNumerator \/ 0 <= (2)*n.effectivePole+n.finalSource+(4)*n.firstDirection+n.leading+(-n.middle)+(-4)*n.secondNumerator)) := by
  have aux:=pr.quartic_limit;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : (0 <= (-n.secondNumerator) \/ (0 <= 1+(-n.finalSource) /\ 0 <= (-1)+n.finalSource)) := by
  have aux:=pr.originY1 rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : (0 <= (-1)+n.secondNumerator \/ (0 <= (-n.finalSource) /\ 0 <= n.finalSource)) := by
  have aux:=pr.originY1 rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= (-1)+n.leading := by
  have aux:=pr.three_leading rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : 0 <= 1+(-n.leading) := by
  have aux:=pr.three_leading rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : 0 <= (-2)+n.middle := by
  have aux:=pr.three_middle rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : 0 <= (-18)+n.finalSource+n.leading+(4)*n.resultantDirection := by
  have aux:=pr.three_resultant rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f25 : 0 <= (-4)+(-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.three_effective_pole_cap rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f26 : 0 <= 999+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator := by
  clear * - bad;omega
 have f27 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f28 : 0 <= 1+(2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * -;omega
 have f29 : (0 <= 1+(-n.firstCoefficient) \/ 0 <= (-2)+n.firstCoefficient) := by
  clear * -;omega
 have f30 : (0 <= (-n.crossPolynomial) \/ 0 <= (-1)+n.crossPolynomial) := by
  clear * -;omega
 have f31 : (0 <= (-1)+(-(n.secondNumerator/2)) \/ 0 <= (n.secondNumerator/2)) := by
  clear * -;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (n.leading/2)) (.leaf n.crossPolynomial)) (.branch 3 (.leaf n.determinant) (.branch 4 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 8 (.branch 6 (.leaf n.finalSource) (.branch 7 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 9 (.leaf n.firstDenominator) (.branch 10 (.leaf n.firstDirection) (.leaf n.firstNumerator))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (n.secondNumerator/2)) (.branch 13 (.leaf n.initialSource) (.leaf n.leading))) (.branch 15 (.leaf n.middle) (.branch 16 (.leaf n.polarOrder) (.leaf n.resultantDirection)))) (.branch 20 (.branch 18 (.leaf n.secondCoefficient) (.branch 19 (.leaf n.secondDenominator) (.leaf n.secondNumerator))) (.branch 21 (.leaf n.shiftedRoot) (.branch 22 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,f31⟩⟩⟩⟩⟩
end Sm740three
namespace Sm740high
open ugQ
private def tbl:=pZB 19 (pZB 9 (pZB 4 nPCR (pZB 6 (pZB 5 (pZL nPAc) nP8) (pZB 7 nPAE (pZB 8 nPv nPB8)))) (pZB 14 (pZB 11 (pZB 10 (pZL nPBV) nPAQ) (pZB 12 (pZL nPCS) (pZB 13 (pZL nPCT) nPB9))) (pZB 16 (pZB 15 nPCA nPA1) (pZB 17 nPCU (pZB 18 nPCV (pZL nPCW)))))) (pZB 29 (pZB 24 (pZB 21 (pZB 20 nPBY nPCX) (pZB 22 nPCY (pZB 23 nPz (pZL (pZQ (pZA nPBJ nP3)))))) (pZB 26 (pZB 25 (pZL (pZO (pZQ (pZA nPe nPk)) (pZQ (pZA nPk nPD)))) nPCZ) (pZB 27 (pZL (pZQ nPCa)) (pZB 28 (pZL nPCb) (pZL (pZO (pZQ (pZA nPA nPT)) (pZP nPAA (pZQ nPR)))))))) (pZB 34 (pZB 31 (pZB 30 (pZL (pZQ nPQ)) (pZL (pZQ (pZA (pZA nPCc (pZC (700) 20)) (pZC (-1226) 24))))) (pZB 32 nPAB (pZB 33 (pZL (pZO (pZQ nPH) (pZQ (pZA (pZA nPAO nPH) nPu)))) nPAC))) (pZB 36 (pZB 35 (pZL (pZQ (pZA nPBP nPE))) (pZL nPAq)) (pZB 37 nPAD (pZB 38 nPAF nP7)))))
private def bKD:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (bKD 0x8121b46252984c48313e4af39d0e95c600899c68daf499392b848332419daec4833283398344ae38314c1b32b8cae2ae8c1a683380ae035462e31bcc57941e7c1f9625dd20300a2d2da41e5cbb9a4038947129c1b3c4a389fba406f62b09a7c1c7838a906f13f019c06acc58617898f115c765d1577b8001f9c4af124c99d761aecb5d86bb1f84b5138a5614ac7e11ebb300c520909cfae271e7ad4a2fb4518b10014874af2a64ca28917922f31631600fd0f4a28c59a29a57925724aed0f403f8b60168318179e8252109000055e5309890627c95e73a1d2b8c011338d1b5e9327257090664833b5d890665067306895c70629836657195c55d1834d067015c06a8c5c63798af283cf83f2c4bba4060145a5b483cb97734807128e2538367894713f7480dec56134f838f071520de27e03380d598b0c2f131e22b8ecba2aef70003f3895e249933aec35d96bb0d763f096a2714ac2958fc23d766018a412139f5c4e3cf5a945f68a316200290e95e54c9945122f245e62c62c01fa1e94518b34534af24ae495da1e807f16c02d06302f3d04a42120000abddc910010242018f94e18578627dd7080820cc758419c4c9c57020cc20cd15dc20ccb13c57090648dad8aec313e189c12bc80c41ca8aaf2be189fb2ba0830001841907c808338993c15d0832106410602bb341ac15d041855e0c57020d720d04af101ab396171f07106c031d04a42120000aba090844404015771225578627dd762008df0332715d9abbdc1a15d9f84906a20c12b880c51c7072f412908480002ae8242111010055db46256da2c4e22b0d746000bfc2c4e15e14c98d74eaeef060d752f90cac32b1c19c02d282222bedb4589c4561ae8c0017f8589c2bc29931ae9d5dde0c1aea5f219586563833805a5044457ddc910010242018f836838018e2d)
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .high n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*0+300*n.middle := by
 by_contra! bad
 have f0 : 0 <= n.leading := by
  have aux:=pr.leading_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.firstNumerator := by
  have aux:=pr.first_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= (-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.effective_pole_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : ((0 <= n.initialSource /\ 0 <= (-n.initialSource)) \/ (0 <= (-1)+n.initialSource /\ 0 <= 1+(-n.initialSource))) := by
  have aux:=pr.first_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : 0 <= (-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : 0 <= (-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= (-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : 0 <= n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= (max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss) := by
  have aux:=pr.shift_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : 0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator) := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : 0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder) := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : (0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)) := by
  have aux:=pr.polar_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f25 : 0 <= n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss := by
  have aux:=pr.loss;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f26 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f27 : (0 <= (-n.secondNumerator) \/ (0 <= 1+(-n.finalSource) /\ 0 <= (-1)+n.finalSource)) := by
  have aux:=pr.originY1 rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f28 : (0 <= (-1)+n.secondNumerator \/ (0 <= (-n.finalSource) /\ 0 <= n.finalSource)) := by
  have aux:=pr.originY1 rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f29 : 0 <= (-n.leading) := by
  have aux:=pr.high_leading rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f30 : 0 <= (-1)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator := by
  clear * - bad;omega
 have f31 : 0 <= (-n.effectivePole)+(2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f32 : (0 <= (-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)) := by
  clear * -;omega
 have f33 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f34 : 0 <= 1+(2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * -;omega
 have f35 : (0 <= (-1)+(-n.secondCoefficient) \/ 0 <= n.secondCoefficient) := by
  clear * -;omega
 have f36 : (0 <= (-1)+(-(n.secondNumerator/2)) \/ 0 <= (n.secondNumerator/2)) := by
  clear * -;omega
 have f37 : (0 <= (-1)+(-(n.leading/2)) \/ 0 <= (n.leading/2)) := by
  clear * -;omega
 have f38 : (0 <= (-(n.secondNumerator/2)) \/ 0 <= (-1)+(n.secondNumerator/2)) := by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 17 (.leaf n.middle) (.branch 18 (.leaf n.polarOrder) (.leaf n.secondCoefficient)))) (.branch 22 (.branch 20 (.leaf n.secondDenominator) (.branch 21 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 24 (.branch 23 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 25 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f34,f35⟩,⟨f36,⟨f37,f38⟩⟩⟩⟩⟩⟩
end Sm740high
namespace Sm740exception
open ugQ
private def tbl:=pZB 39 (pZB 19 (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (pZQ nPU)) nPAb) (pZB 3 nPAH nPAI)) (pZB 6 (pZB 5 nP8 nPAX) nPCd)) (pZB 14 (pZB 11 nPCe (pZB 12 (pZL nPAu) (pZB 13 nPAQ nPAR))) (pZB 16 (pZB 15 nPAv nPAw) (pZB 17 nPCf (pZB 18 nPCg nPA1))))) (pZB 29 (pZB 24 (pZB 21 (pZB 20 nPCh (pZL nPCi)) (pZB 22 nPCk (pZB 23 nPBi nPAx))) (pZB 26 (pZB 25 (pZL nPBW) (pZL nPBX)) (pZB 27 nPCl (pZB 28 nPBZ nPBa)))) (pZB 34 (pZB 31 (pZB 30 nPz nPAm) (pZB 32 nPAn (pZB 33 (pZL nPCm) nPCn))) (pZB 36 (pZB 35 nPCo (pZL nPBc)) (pZB 37 (pZL (pZQ nPBj)) (pZB 38 (pZL (pZQ nPCp)) nPAp)))))) (pZB 59 (pZB 49 (pZB 44 (pZB 41 (pZB 40 nPAB nPAE) (pZB 42 nPCr (pZB 43 (pZL nPCt) nPAe))) (pZB 46 (pZB 45 (pZL nPCu) nPAT) (pZB 47 (pZL (pZQ (pZA (pZC (2) 17) nPt))) (pZB 48 (pZL nPCv) nPAC)))) (pZB 54 (pZB 51 (pZB 50 nPBd nPAD) (pZB 52 (pZL (pZO (pZQ (pZD 27)) (pZQ (pZA nPA nPAG)))) (pZB 53 nPAM (pZL nPAy)))) (pZB 56 (pZB 55 (pZL nPA0) nPCE) (pZB 57 (pZL (pZO (pZQ (pZA nPB nPD)) (pZQ (pZA nPC nPP)))) (pZB 58 (pZL nPBS) nPAV))))) (pZB 69 (pZB 64 (pZB 61 (pZB 60 nP7 (pZL nPCw)) (pZB 62 (pZL nPAs) (pZB 63 (pZL nPBk) nPCC))) (pZB 66 (pZB 65 nPAN (pZL nPCx)) (pZB 67 (pZL nPCy) (pZB 68 (pZL nPBl) (pZL nPCz))))) (pZB 74 (pZB 71 (pZB 70 (pZL nPAz) (pZL nPBm)) (pZB 72 (pZL nPBT) (pZB 73 (pZL nPC0) (pZL (pZO (pZQ (pZA nPF nPc)) (pZQ (pZA nPa nPO))))))) (pZB 76 (pZB 75 (pZL (pZO (pZQ (pZA nPF nPn)) (pZQ (pZA nPa nPo)))) (pZL nPC1)) (pZB 77 nPAZ (pZB 78 (pZL (pZO (pZQ (pZA nPF (pZD 27))) (pZQ (pZA nPa nPAG)))) (pZL nPAr)))))))
private def bKE:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2),(WS 13 4)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (WD 11 (WD 44 (WD 50 (WS 13 3 0x41910c4806) (jI 1614863 0x627cc573d76d00422b8e64e35da55df3069ebb3f846be1506a5060cae0)) (WD 50 (WS 13 3 0x41910c4806) (WD 20 (bKE 0x199a1a90050c2bb8f13c60af50b32635770abb9d5dc2aee3aef0cf4c71a8f88ff42a3e64130c3aef3bbb80058544c5078db4727798833c194abb180208831b97630652833be293d770c19195d1f2e35ff662939b60b83000d5a098aaf3015de3c4f8c15f5820e64e3577855de7577855de3aefc5326352088ffe15209906e5aef9dde20018151214dec8bab13c4573a62932c60084661cc9c5310e261c4ce5787131d21dd970a62319469933c885ff87225521e55ea0031482e30bc50c05765c4f182bd42cc98caec2576d5770cf4c7193188ff424c664130c35773a5d800585444487abb0cc98c57c2aee1057a85993195d84aedb32714c9193188ffc24c6a9933814bb000b0a88894f30aee5c4f8c15f5820e64e32bb84aeed577c5326326488ffe12649906e55779d2f200181510125e5770cc9c62bf0abbc20afac107327195dc25776cc9e29931932447ff0932553274a5e400302a22273cc1700365a44e0401012241578c52136c193bcc419e0ca55d8c0104418dcbb18329419c07fd770c191b141f2e35ff46296b83000d5a090a8f2bb0c9df31073c19a55dc600a11071b97718334a0cf96292d77860ccf69068ea5314a4c502e0e001cc412155e15) (WD 53 (jI 1442835 0xc4eb89cc15ba64962660004991cc914c8ec4c66480ff20c2990589aa6463fe82bad06a92b0) (WD 51 (jI 1442832 0x6271c4e60add326800126473245324cc901fe4185323a6463fe8f0ad06a92b0) (WD 32 (bKE 0x28602bb2e278c15ea1664c657612bb6abb867a638c98c47fa12633209861abb9d2ec002c2a22243c520ad79c42b620af7264ec21cc9c49922a411520aa64dd326e993126499324d326c7ffc4c9c92bc00605050577985772e27c60afac107327195dc25776abbe29931932447ff09324c8372abbce979000c0a88092f1482b5e710ad882bdc993b08732712648a9045482a99374c9ba64c499264c934c9b1fff132724af0018141415de07) (WD 24 (WD 10 (bKE 0xd0d8dca8e43352c57562798387972e5cacb1804b327357855e757855e33e38997cccbe0cb332c66633c50899e38a51f1e55ea0031283031be611a63d58aeac4f1621698f598c6009664e65784af395e12bc7487698cd318d3266c50bff0b14aa43cc554006290585e7c2a43700d717544afe6c5756279c1c652172c94581009664e6af0abceaf0abcaa43352188b0e2c091c4f142b70714029e71100189417189e8cf03e2ae89c6c5656270ab5d4001d218664c65704ae395c12b874866988d310d324b2b03fe14ac198a402d2a282bbdbd68428000081814107abbc789f182beb040577c53271abbc2aef3abbc2aefaa64c6a4111ffc2a413785daef1000c0a8889cf46707254321e4a4b9d9d62f51603f0a136c3f0a5784300c23ed650c2c4db25b694fb599e1733c2e015046d875e4649e4c828b3c8482b0fb5ba17f001cb4191cdf5f4027c9c77277e8db1d778c199d77aabb980293ed74e5dcc19804f419f5f6bb577ed5df9aef18333dab336d5938010f2938013f17c0039863039bccacc764eea51432ceac2fc5642a5901001141349cba6819140cba0645032304d359d9acec4b20e59010c819e7480c2279dc8269b8a5006810647179def2e0f9be2e2ba8f3919de23af0cef190085643939763af24d7b5b21cdde33778c4d7b1d787af14491f0615e03c180a780d520b8d2f32212f073066e1e7e1e1e1676527444665e74000605120adea87fc62f801ff53f6c4e6256baf634387af6ad7a600059f0d26488ae804f2bb5cf86daf7b6bde75ec4574d0dadb163ea71b7b1ea7014e0398630393db1d19cdcae37e99983c71e7f9852a3f9a4002aa59264c52a99596a966e4333e78cac2951a54b2b1cac3900cac053c062505c607bcc3751e3843813fb8b8cb1cd47f0030a07846f747c5ba89cf1d6a62712b5ba61a001534c93262980e24389395c3890d34cdf16e981f28b7d1cac3e20cac331012f0189417185e6d101cfb218c47c00808100b3db057432b868361830389f9000b3261ae92aef1ae87060d324dff2106db2b0005a543c437aba1ffc3d7b0b5e8713c72b54002cc986ba4abbc6ba1b5e8d324b2b03fe14ac541b700b4a88896f6c6e5472792dac5ea2c07e1426d87e14af08601847daca18589b64b6d49e1733c2e015046d875e4649e4c828b3c84828087c171a17f001cb4171ade2ba8d5df5833cd89f362475763577d6bb8c009532715769aee023eaec68339cc92b1203ff13122c1b6a8d2003568282f3e1521b806bab08577c4f215807f80029925324d068a0d741a283545698adb41a68348d40a0d6af72aecd9c800b020a0a8f7778f0d617788589e3f9d50002577893263aec1aec7aec1aed17788e64152b01ff092b15e16e018a51214de2f) (bKE 0x1c919b951a1d862b9884cc4176c4b30662711069a0cd4832717976220d920dcb13cd89e20441a6627341ab175c0b7bcec006090545c7898f8e4d20e5577c2056d61bc2e14c9c657784aef395de12bbc6f0bc49931948221ffc2520d0ef1000d0a890aef323c8557b9e27cc572bc0141c7e295e218022d9c5327141d30797671f823f0421605071dd43ba0a42021e1108bd9ceb310018a41919dfdf2c53f789cc15abbc1c387ded5de98002598ea648e1c009e61ceacc77de4fbc890f73870c9dad2ae6453c9bc1229e03792fbc039663036be1521b806bbd20f486e42d014732520dcaf732b5389fac1ab2b4a2b04031312e53279ab6156cead855b0b12e6a419a90622b1c56091ca7890ade0e24c625dce29001aa4191b5edc5bc53cf834b15c58967e795062f0657042010bcee5cbb141930697cee7b8b3dc58f9e1418a5d044b39c402de031482c30bd51a0af4c23cf13f2ad84561ab652b460089b6e5327115830886113ac618446b0f1adc75b8c561a083db47088aa30c22a587cae2c006290686c7b77916133c4fb15d5e0141cfc55788c012d9ca64e507009f07804ff04fc110b05073ba8ee8521021e221004facc400c518b8c2fa087402713ca740e80780025eb14c98c7208e471c82391540c6a06b9186ae097c0ab905771f6800169514155ea0b713d4e83a01680900097aca64cc7211c9c7211c9540cd40ee46357097c1570087abb9f68002d282829bda1d9e950520e78ac747403ff12858915483120c3520d6900c0115cbb120c941a7627d98908830f138f971affb189f96e2c006ad05462790a907a42d0147189e362bcd896120c7418d00812103e5d8506260d2589e3627840005060f130d06a6bac48311e0c0018a51315de98f6d20caaef0856a8002a64c75d835d8f5d835d86f0b8cc81d1e13fe0d1e53c2ce0003dd800314a24293d19c1d1b151b85021d5b2625d1815eb089009e800200e30227994544d4dc14c54087fb78fbf8f8f9b9b8daaa989198167b90004020b86ef103849588573f3fde27009fe7c6b61e7356726000b8e353244ae804f576bc71b79fdbcfe7cf895d34536d3a3f3e367c7cf80a701ab3181b5e6422ae6e0a62a679ede3efe3e3e6e6e36aaa62466059ee40010082e1abd9cdcae37e99983c71e7f9852a3f9a4002aa59264c52a99596a966e4333e78cac2951a54b2b1cac3900cac053c062505c6078a433d13c7d030a9a46c4f0ab5ea008b327195e095e395e095e2a90c9318cf311c702cae02dc14ae0cc6900c528a0b8f36880e7d90c623e0040408059fdd3caf8f78389e62b39fda002cc98a5dccbbb834eff0a5d9a5e9a64acac1ff14ad20d1ffcc02d282828bdc1524b407f25396b3d1efef9f807ff3faf6f37b1a7226702021d6d400280c583b790abc0a61519b3cde1f3f87cae370d954a6121980a16320004028a86cfee9e57c7bc1c4f3159cfed001664c52ee65ddc1a77f852ecd2f4d3256560ff8a569068ffe60169414145e35)) (bKE 0x28d15dc789e3057a859931abb855dceaee15771d77867a638d47c47fa151f3209861d779dddc002c2a26283dc1d1b151b8c918f2155ee789f315caf005071f8a57886008b6714c9c5074c1e5d9c7e08fc10858141c7750ee8290808784422f673acc400629064677f916133c4fb15d5e0141cfc55788c012d9ca64e507009f07804ff04fc110b05073ba8ee8521021e221004facc400c518b8c2f46af9712ef13ec575ae86bb3579daf0c0126cfa9939aec027abbeb67dabadabacd7435d9abc5c1cb890288589009f4be8018a318199fe4584cf13ec5757805073f155e23004b672993941c027c1e013fc13f0442c141ceea3ba14840878884013eb310031462e30bde907a43721680a39923281e8579a0d88e98e27819f004bd653267c8793f21e42bd66a066a06e3a6648e7c885f47962f5b965800b320b0b2f5036ab8bd20e27e40025eb14c98ce41391ce41391540c6a067e90c91c67215f0272873865960016851414de8c264f911432be3993e34e82c4fef010e718e7185388c0189e179264f1aee92bbeaf0bcd3279a64f1264e35dc66d7e4993899309327029e03968303a3d40daae2f48389f900097ac532633904e473904e455031a819fa4324719c857c09ca1ce19658005a1450537bd20f485442d01473246140c08fabd89418e279d602be0097aca64cf90f27e43c857acd40cd40dca0cc91ccd10be89ac5eb72730016641616de50399418713c75aa004bd629931f20f23f20f22a818d40ce506324719a10be84d4370c9cc002cca2828bdc91a35b761ce6b71e27ea56cc9af626bdaebc100c5b2394c9e047f6471577c635b38d6c75e3ebc12f07068cd6041ac577e006a9058667a819ca0db89e5744c0025eb14c98ce41391ce41391540c6a06b2471d7057c0d720aee33b5000b42898a2f467cfd2b8f1fc7381c4fb4ab4002b83299314aa6565b831c785f3cdf3c65614a8d194ce05958016295af1e80169417171ecec2928a4ea1cdc3cfc3cac6c34b4a4a6c00c0a2214bc834eeef9d9762dea8b13e7f3c057c00953273aee1aee7aee1aee3577c506adbd5378454ae05f024aeb577e006ad0505e79b44073ec86311f002020402cf1dd3cbd8f78389e62b39fda002cc98a5dccbb80ff7f852ecd2f4d3256560ff8a565069ffe60169413145ee8a8e0e4648c2bdb89f956c22b0d5b295a30044a98a64e22b06110c22758c30885530ac3c6b71d6e31586820f6d1c222a8c308b1b6e6b58d7160031483637bcaf6e27e55b08ac356ca568c0112a6299388ac18443089d630c2235878d6e3adc62b0d041eda3844551861162c3cebf1ae2c006290686b7a31355b277ea0b4399309320e64ca992300b16d389cbbc499031ba18dd3a09863743b4e149c71264f3264f32641b970c993ce4e05cd61938624e3ba0dc800f620d900feb0a0ed93be6f508ac3bd4abd0c0211e164e5d88ac92b526d7997ae06608561ba23f086660a930998021f238ce8d001aa417191e425e0e6fc3cfc3c7ceca4e8899c6c68000c0a2013be0d1a08bc4f98ae02be009664e282076d0eda758c3b68db6e3069d043f843c5457c0715636dcf6d1ab6c006290545b7883407fe27982bd9048904a8820800acc99bc08bc0bbc08bc09e7c8906a882388209e11b12117c0b12667c9cc59b39000c020b8ccf1eb1b7360c0a041bcd00006160906de37)))))))) (WD 61 (WD 25 (bKE 0x46667c14646c582879fe33c4f58b9d2838a4e355d6362855d652ea1010279ce558cc58a271495e739c363386c63e7c2c506678a545cfcf84e188f9f014f01cb4181c9efd00a2b58cbd2b9d05c506d65632b16565ed8400599312b255a941b341b151312b0e0c3ae99f002fe02d28282a3d08043f21380a3cb0c015801034201cf3041b141bdae7c4fbacd00241b29931ac915b541b141b141b341b3ac7ac71ad41b725700167413131e5119789c1fd41e793beea846419d55094a804028aa189cbb890679419eb50c6465cc8cb8c65090673386325658ca126218ca3628021e039683038bdf856c9a57f4af3e27de571d76595c6830c011a0dc664e35da55dee83774658d76383469936ffc05fc062904c567c0210087e4260147958e0c14afd2b96561c4f7958eba5959c0059931aea55de60c7ae9eba67c2a0cc0169412121e4af855ddbff160c0abc15770cad50004ad0a64e2ad0d5dc6aee7830b500e560ed4195a802d2a24273d06443120180a3b2142c3430e61e33c58a6320f860ce14187ff27fe2bfc10104c13172ee2c131d19c74670bfc77f8680f1e0c15368706a00c4a8a8bef1de3023ee0f9be2e2ba84833ebcd0083de82c87272ec75e49af6b6439bbc66ef189af63af0f5e28923e0c2bc0783014f01aa41619de6c793ff815f89f657352995dea954a42012a594c9c95dc04f577da59959d959cd644aeed6660b5d88af4762706010e031263032bdb1622fba97d7c4fa9038517c6577545f182e8c006b32712bbcabbc07fa8d04aeea40114c9990388ffe240e641bca00d00681054637a873d61cdf13f5ad8150e4ebb9543956bc10065993c6bba55df01fed7835dcbaf429939d6c17ff0d6c320df2d7ba00d5a0a8c6f30561c5e07bf53e27cea4382260852b040226d394c9c08fb69c55de2aef35778958ead19a9cea4141d8d496aef80189416181eb0fdb6095f807fff9e27ccae75da4c820094c9c5768aef6837699315d8c1a20c94ae05784ae8837a031472829bcaee2db403fff9574313ccacebac00299315d45779063aea3e465615e0959c19805a4e48477adb403fff9e279959d7580053262ba8aef20c75d47c8cac2bc12b383300b49c8080f41910c4806028f07c40ba07900406fcfba635a8c2895208010142417794323c264c241b9e27c75d502080015de2993d532634c982b0d5832649866a4ac6a0dc64af000c3a88898f7c82b410b0020684039f07c40ba07900406fd06442321880a3b332202c097b027d04ce27bacc95da8a4af42ac804af6a64ca8358d600fc11ad532da6590ff2a1948b263c33205f80b318b8b6f12f604fa109c4f75992bb51495e86390095ed4c99506b1ac01f8235aa65b4cb218e54329164c786640bf016631716de979e68238713f1abc3257d24af96aa080c10080aef8a64f1ab415686562d3271a64e1aa86560499319326619aee0352a2a313d06442321880a3be0d0117844890010243024f83e205d03c802037e41) (bKE 0xa191f100c05201b119418c83469c7415dd89dcaba4ab94f684000a0649324d5745575d57455746064d44cd44c4f6944ad44ac4608c640060b2066006010646b7bc5af0c0afc4ec15813e78880055e54c96af4abd00fd5e957b5e1b7864f153c4c41315c80e915c043abb676800b018b0bef17b91066569b62792e080ae0024c99da06d0f681b414708830c19903265608e312b547092bba018939414de38f479cb0cbbeb89f18ae1f684f681b6818022cc9e6aef0c1a1c1a036842b4c75782ae07bc80ae18aef1e70c80314a2a303df9b119c50f61ba2bd7627a84184ed7276b51da88004a89e4993376b8bb5dddae2ed71a279b0d4d86a2aca51af285404a26621a0289e513e006810647178f94e93f55cf89ef269932a4840057c653266cd62cd6ecd62cd6affe6ffe28f2a6a26c83f827c0087be39990800b420b8c0f201fe807f8b89b2226c002038e069e38f039cb865dfae27e315e1f6927b48aed010062cc9f3577c306c38360369215a71d5f055c87bcc057262bbe3ce1c80356a2a32bdb1f851a09d03cf008ff67562620acd2aca55525420016649a801500ea005400a2814502a40d48092a7254655c49499bc025388a200581064687a31660fb9408f95e9b13981599dac9daa8ed0800167292649d148d14bd148d148e729bbc9bbc8bb9a9dea8ab894498de0144e672c00c020c8dcf2e83daa057f13982b320b241544108002f0a5324e648cc9799233256649cc916d6a995c9898640262043e6399570016041718de8ce287b0dd15ebb13d420c276b93b5a8ed44002544f24c99bb5c5daeeed7176b8d13cd86a6c35156528d7942a02513310d0144f289f0034083238bc7ca749faae7c4f7934c995242002be32993366b166b766b166b57ff37ff147953513641fc13e0043df1ccc84005a105c607ac1672289e1af7abd3c4fa4182571aeca5724ac00129938aed15df20d18341060aec90325502868023d13d00c51cb0b6fea05f1c35efa1c9e27e8b604af19ac52bc92b80032993c4d644d6d1410282106c60d816c09ac4d080c980572822aa1a01ab398199f5611af321edb13cc94295a25644a8000499337005c077005c00b390b390830a0c04a992a3bb17b6cb392a27403147302fbcc1d161b024e0fb8a007f93bd9067c19f2abc19ac66012b9767951325c992ef251395c03f41c71452e3cf2a3929aa2321b22801dd073a8d006a8c68707c9241c1eb14007f277920c7831e54b8323fc002272ec72a0c1830626081caed070c508ff0e540c11a0c11130719071283d00d51cd0d2f9dd0c7f25c17c4f12b092ba12b94a800018219939577020d17cf0951ca86545f465771a2720168494145ed8b15585af7b5e9f13ea8306571d76595c6590c012cc9c6bb0f7a1ef46ef055df3068e0d0a6246bb0bbc313833619a2012faac80314832353daf7150e7a41cde4efab140f07190675e0e56bc100a572ee2419c42484248c1205067ce291e290b5e090671048375019146458025e6bdd0072d06475791adc2873c416dc9df3478783a707214400149cbb9b8217045701a0cf0833c6291c5202885700e641cc84461720cf2979d00e59cc0d2f83e205d03c802037e832218900c051d91f050c161509848a602bc9df241c6ff8d1e2bfe25a44029397714790a3dbc5218a4714811a7147892500c3220e0664083ae2912afe8072ce60697e1ce122980af277c9071bfe3478aff91ff000a4e5dc51e428f6f1486291c5207fc28f13ff11e0241c1a701075c522714d00e59cc0d0f5854262453015c9df4839bfe68f2bfe4b4900a9cbb947801328f762918a462938a411a728f2494061a20e0cc820e00be29255fe01cb2991b1f8738914c057277d20e6ff9a3caffa3fe002a72ee51e004ca3dd8a462918a4e2907fc51e4ffc8f0241c34e041c017c524e29c039653235bcc101d0be01b33a8c5007fc9dcc1066b339599a8eec4004ae5d34198a0cdd0662833383388c514776e777302589ebcc2f407afc8339dc8d0068106070788ac41c67228f5e4ef120c37f92ff11fe00084e5dca0ce18a0506703fc6ff87070906021b40832a0ce2c33900d524a8bcfc39e2e33e057e4efcc83c658f7258f6a7fe100b2b9779d1e868f46a3c9419f1c531e2984ffc6a3c3247b31e10c168da74105ac419f3619f401ec4181ddeb0a84c48a602b93be90737fcd1e57fc9692015397728f002651eec523148c527148234e51e49280c3441c199041c017c524abfc0396532363f0e7122980ae4efa41cdff34795ff47fc0054e5dca3c009947bb148c523149c520ff8a3c9ff91e0483869c083802f8a49c538072ca646b7c1f102e81e40101bf41910c4806028e45)) (WD 10 (WD 60 (jI 132613 0x6f5a10a00) (WD 42 (WS 13 3 0x21520f485a) (WD 20 (bKE 0xc1920abbee278c15ea1664ca576d5770cf4c7193188ff424c664130c35773a5d800585440437c24bbc23ff4cb96789f182bea22cc9ce3ff1cbbd3a7a614a4af01fc444af3e8a7ff300c2288092f5880687440cc13fe11e18f510c9c0002050b069f0c8e53aefec1ab5779e27cc573d769577980259938d761aefaabbc55df3069ebb0abbcebb0f84515c17c0857013f7fc0031482e32bc7867b4f094b01c1c343795e9014305c4cc79f0002094482e7c62fc853a951a14e0c308ca9c00020287842f40265f6c047cbfbc4f60af4297ac013cb32652f6900b97b01fe5eca5eb4bf699349641ffa259a02e01fa01e0161317179e879844a3410d440080b100abd2f617fbb89e3158f2f2d000b32619792bfc39778cbc9d324b2b03fe14ac5068fff1805a54444b7a0c88624030147746484577ad1ca320dbf13e3aea811664eb577a4836f3c296b805f11574c7fe0018750e105ed4b10081c6a44c0dfd78f10aee20afdca44ef2cc9f1291220aec415daa647305766995dd48989489329126993d480fff914a657925760038682e363c634cac0af82bab5e38857620afb932bb9664f12654415d10575532374cadd32b12654c99534c9d401ffe42532b925740068905c677a1e61128d0435100202c402af36dbc836fc4f8eb8e8e56811664e1472a55de920d9d1ca73c296b805f11574c7fe00187510129eb0e7022a1b20226a400809140b3cdb6f20dbf13e3ae3a395a045993851ca9577a483674729cf0a5ae017c455d31ff80061d4404a7a0c886240301476c6484577afc22caf1f13f90045993ad5de9834ff086be0a834b95c0018a50c0e5eb092f2bf382078a9622b1bca07078d9131ad3800104a22163cbdd952a9438611b80101424177a0c8862403014718c6bf6aaaa8077f365315009317a0040411091e2d) (WD 50 (WS 13 3 0x41910c4806) (WD 24 (bKE 0x423c2d6d019e27c65754022cc9d6f0b3906cf06160c1a64cb5e00ffe2af070614836320d95f0000c4a890a4f586c6a804086328a908e88466857385603fff0c562770003a42199234c814c8741a14c8136a1daf14c834c823fe14c8c36a772000160513155e3c38af0007ff1c8393bc620d500412396272ec71c818e438b10639028e58fc39eda837dc123b05f7188e59fb9000356a28313de1c5780047f93bc620d500412396272ec71c818e438b106390be1cf6d41bee091d82fb908e41f720006ad448587a3341fffde9589c20af50b32635790abc9d5ec2af214cb0f87c53246a4223ff0a90aa90c29967779000b0a898a8f1e480ff9953393be641cbe1c24c87e1caf0c601448e5c9cbb893259631a39733c3e6787c0ae88990e7b0f6a8c2a8a3b842ab11cbb9dcb001cb4191d5e792047e4efb20ebe1c4991f875786601491cba72ee499005f2c600fcf0fb3c3e0ae913239ec7b54c2a947710aa021e9099dcb0039662e36bccdb634cde0a7cc4e5cc50e7421e0a0e74254e80c000526487828970537490f357e714e8715cb11e0a0d2f2cf0bc5a6682ff22a66a5243cdab6d807b50607b7b63d74ea03ff6802bec4f338fad74b5d2ab86002a64ccac12b1cac12b04c4a26251830e0c057195c54bb9944c54822513b312c00c4a0c8daf845221902e81e037f14e11d10d04cb0cc407ffaae562708ad5000b3263c483891cae0e243a438cc43ae84cc06ba5521a544c002d2a2428be42488e51906caaef047fc4f8ebaa045993ad5de920dbcf0a5ae017c455d31ff80061d438447a31b2f06a61a8828b002030402cf25608570bc2183c04bfc4f90002aee299235761576757615765784f0c835764577057637ce00160512149e33be04183362babbf08338e270ea31577015d0d7712bb080014c9015d22bb2106195d0c1917cf0ea3020d21a8d4035692c313d19a1da4248a52037d283813e938c98b5290658a19483b480c0414172ac6658a004fc52b05cd483b520e4840b14320d6cb4ad5281ef494a009f48e20072cc60747ca128226dd1839508609fe4eee7dd53eeb96020211545cbb383860e783860e12a8df766fbb12c1511e72e1ab88ae014f821800c4a0c0d2f49c6d1b579ac04fc9df02fc4b8d32460ccd3256e74c0149b4c9cbb9833009e833eb699cc99cc98a648c1998af992ea9cd19cd009f836001cc3181d1e91c7699bc09f941809f9388cf11548223143520a9480c0104417256332314009e629520b9d20ce9062108118a1a0d57ca074cd143bb34cd014e03da6303d3d4d31eda41955de10ad500054c98ebb06bb1ebb06bb0de17198c3a3c27f81a3ca785a7bb00062944850795f407fd2236c4fd857ad798c1b1d79aabc98019472f4993cc1b004faef58e5ed5e7b579e6bcc60d8f6c1457cee8c4bcc6e8c04f9ff800e618c0e6f3c9023f277d9075f0e24c8fc3abc3300a48e5d397724c802f963007e787d9e1f05748991cf63daa6154a3b8855010f484cee5801cb3171b5e88b72560838972100f0c49283820644a010492213bca47819f2906e4ef320ce8334022b9762627cb13ef069e0d0989e6830e0a2d22036c548a60d1906ea788006a90505b7c22910c81740f01bf687688576f4c81c4e90ae341bd0005992b576741b14c863fec41a92560016050d0edec542ac6deabfa41d293bbb55e2d546d57aeab18022b9762d5432743274e41c32746f65cb551a8067cb8727457fc32754f65cd5e600356832383c4df65410f823a21a057c4299000101038217c151304c20000102c4024f2b876c5c4fbaea4ac3001664c6ba14c914c932b055ddd06dd3246ba12b060c34c96ffb106e65600169415155e879844a3410d440080b100abdce0454364044d4801012281678c552d57c602cdd3d7993b0aaf35d5708830f55cad5630022f2e84419620e5f65324e884186f64372e2a1b705ff121b79f65500e620b8d8f15ec0ffe279d67579d00b3262af32aee047d5e5d3256b01ff956541bd1ff0016640f111e43) (bKE 0x1b2115debf08b2bc7c4fe4011664eb577a60d3fc21af82a0d2e57000629430397c12095e7b89f182beb1664e52bc9e2abce29931932447ff09324c8372abcce979000c0a8808ef74704058728a8e68cc13fe11e18f510c9c0002050b069e6511244728c8365577823fe27c75d5022cc9d6aef4906de7852d700be22ae98ffc0030ea1c223e4118958215c2f0860f010fd5d8f13e4000abb8a648d5d855d9d5d855d86bb8de13c320d5d915db2bb9df38005814505a792b042b85e10c1e025fe27c800157714c91abb0abb3abb0abb2bc278641abb22bb82bb1be7000b02890a4f519c283070a6bcaef8d761989e32a2cb5d8b5d8aae86000a4c9cebb0506115d195d14ce31fce09b5a1f9cbaec801aa515185e8c3c901ff32a67277cc8397c384990fc395e18c02891cb939771264b2c63472e6787ccf0f815d11321cf61ed51855147708556239773b96003968323abcf2408fc9df641d7c389323f0eaf0cc02923974e5dc93200be58c01f9e1f6787c15d226473d8f6a985528ee2154043d2133b960072cc5c6d7a31df4097e6db693bd841abbb8b8c9bbba9dd9801159635cba2e32013f8cd6cb1b59b6fbbc69dc5c64eb55501cebec54d86bec037affb00e618c0e4f8878715e0011fe4ef18835401048e589cbb1c7206390e2c418e42f873db506fb824760bee423907dc8001ab512161e792047e4efb20ebe1c4991f875786601491cba72ee499005f2c600fcf0fb3c3e0ae913239ec7b54c2a947710aa021e9099dcb0039662e36bf1cc8290052208c024914106801012401f7bbb301ffd182425000020284030f3ba8980ff253133351db1b7b1b3b75557242cb76000804130c1f0b10e0035d620b106801201480081624147c2c43800d78a12dac7ff614bbb89e415c0570532612ed0ff997798d2edd2257017a095f1ffb0163392119e804d4f2703ff2ca6c33ac635b0c1a4ca4912e2dd20010282617bcfabe4e07fe596d8630deaf6905799c9e27c7bac0020504c2f79928afca2a28be2e1ac2800c070605020d72e3c0004128985ef574386b7866f32e2ad0b38ad74b5d2ab86002cc9813f41b1ae8eba057195c3da9544c2a02513b41b80169415161e2d)))))) (WD 42 (WS 13 3 0x21520f485a) (WD 62 (WS 13 4 0x83e205d03c802) (WD 52 (bKE 0x2864588e8a8c904096928820a4e1e0ccbbf03fe406cf13f982bf56c220a4db29a31cb327ee5dfcee3dc240dd44229a617525ee07f1c897be9fff601c6416199e648c3c901ff32a67277cc8397c384990fc395e18c02891cb939771264b2c63472e6787ccf0f815d11321cf61ed51855147708556239773b96003968323abcf2408fc9df641d7c389323f0eaf0cc02923974e5dc93200be58c01f9e1f6787c15d226473d8f6a985528ee2154043d2133b960072cc5c6d7a315f407fd2236c4fd857ad798c1b1d79aabc98019472f4993cc1b004faef58e5ed5e7b579e6bcc60d8f6c1457cee8c4bcc6e8c04f9ff800e618c0e6f3c9023f277d9075f0e24c8fc3abc3300a48e5d397724c802f963007e787d9e1f05748991cf63daa6154a3b8855010f484cee5801cb3171b5e648c634053f3a62c66a2dede3efe3e3e6e6e36b0a62666079eee0010082e1c3d9a037e6599d1dfbcf807fe7ebb73762993660c08756e00200c54347a346014f8c06fc63d567c0a77d9ecf3a9373c71c0538051188860f6680df99667477ef3e01ff9faedcdd8a64d983021d5b800803150d1e3c228365751821f834789f3124e8334012cc9c5327332701ff06853266830d202cae015852bb506ec03148262c3ca8acb1047dc5db93bec107d244e33b25443155cbb938ce5658959635c67809f49a62e3149c67671c59c91a388c17d54388c06f2fff80718c6472793b5941377fb546258713c346428e1015d8638448e0100114c980aec8aee420d0906804180576172c164506ce41aa80b39500e624b8d4fc1dde3b94097c4f20aed2ee3bb90532612edbbb89779887fc25d877725764abc92b837904af8ffc2bba0163397169e20c1b3e5f5df8c19c6c4f18ac557786ba1abbca577180054c986ba495dd3061eba1a0cc6a3f28ac04ba88569b3bc00312a2c323ce9c719da9868699617495d74120e0686a8d0b804163572a00028d450387d5f9d808f437bc4fb057d68a64db54c61599394c9809f32701fc8365326c86ec8674996053e8996c852027a0df00c298b0c2f41910c4806028ee8c8b0268960daf6d8f13f315e54d01aee34d058e430065993c6bba55df98365cf81aee36da3f0a515e0be2215e027f9a00035682c323cdb0f063f13c62b1eba680059930d7495774c187ae8f0514560280215a6ff0005a5440457a0c88624030147721c193317360c0a041bcd00006160a075f08c85776f0a057c04715f389e559572ae4ac4014c9d577841b6ba2b0c80ac558906d2af002ce72825bd06443120180a3ac1279ba59c4e00b94a682a90d300030a47842f2f7654aa50e1846e004050905de31) (bKE 0x19210aee71cb789e256a0014c9aabba106c2b84ac17802b1906aff8005a12383a7942c183a4c200837ba6aee3c4f182bd42cc98d5dc2aee75770abb8ebbe298e351f11fe8547d95de7777000b0a8909ef106c0dfd7c05ff13cc56757255c3001664c55c1ae86ba35706ba7ae9d5c157055c5da0d042a78504cae9f5c0016941717df8a6047d7c01fe27915957415c35d2570800a64c2b92ba75d08372aee15c0ae1ae89589b400d06d2d74f5c002d27302ebcefbcc1071458b8b0e0b8408386140020ae58e0001854542e7a0383b441271da446b76780ae62ca0d831418364834404156330c51189bb41a041bc906f106c18a0d22262e369c35205a7441a847fc00e59cc0d4f868a94140c82027fdb792af58d652815281900b3267c8793f21e4aa066a06e502648a66885ec4d014f4f50016641615defb591cb013f13fb69315c9060aec50624709004a64e2bb4577c83460d04182bb22b44af15781790578027bfe0031472e303e11488640ba0780dfcd4e62bd7848baf020bdb12c106241984182833220c88085cbb083108368c4f162780001060989c65c24205089718800c4a4b8c2f705224191b8482476090d9a87221299240006060f0a5e54400bef700171451a49c000c2b160ebc4cfa8f48f557b8815dcd15326657f12bfb95fc4afe6f1379432649948c87fe2523a789c9dec00605054537a66b4c1f55d589c45602be002cc98a603890e24e570e2474872983f2875d159435d5521ca89800b4a0a0a6f525013fa4a3833c48384419dcaa5478c0115cbb172a1a3e1a3e351e1e567e627936172a151e120a393666d8ce629706001ab41719de2bd81ffc4f3aceaf3a01664c55e655dc08fabcba64ad603ff2aca837a3fe002cc81e223cc161d10260e5deec14ebb0e0f060ce120c7830957430085e5d860c050661419a5066baec183032b835cd8f950927a1e554719800629458647c85823f233b8b1e27995948bc514645eb163002cc98a2a62ce8be2d2668be68a3d11df94ac0b422b5a2fba17800b420c0c0f72868a708e41a32c4097f13e62b9d5d4aba3004b32715742ae855d195c1aecf5d860d2aba157425717691a0a2a7c282b2bb3eba0018a418195e6d07b6019faeaf13cc565ae86ba3ae96ba3001664c09fabb8c186aee35d2d7470528ac0a010ad6aeee976002d282c2ebcdb2b060eba5e278c56a80059930d7495774c187ae8f0514560280215a6ff0005a5440457c22910c81740f01bf679821fc4500002050604df0d0e5023f068617f28b8f13e690f722d28b8c012cc9c48b0c5e18bc68b85173a2fc60d3916145c64587c22cae0be052bad17f0031483235be6043dc4b952fff38b0ce3c28be12b1d1498b0c0059930a28245e122f1c583168a283161a282c81f589d6a2178005a145c5f7b821045ec0458020243026f980fffdadc20f2ab16f579bc5e60e1e6d1f57be000824130bde2bd81ffc4f3aceaf3a01664c55e655dc08fabcba64ad603ff2aca837a3fe002cc81e223d6057d013f6da393bcc419e0ca55d8c0115cbb18329419df149ebb860c8cae8e37944181a00841a714a57f8006ad0505c795ec0dfa0d9e279d67579d00b3262af32aeee8372af2e992b580ffcab4a0dc8ff800b3208892f41910c4806028e3d)))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exception n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*0+300*n.middle := by
 by_contra! bad
 have f0 : 0 <= n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= n.firstNumerator := by
  have aux:=pr.first_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= n.effectivePole := by
  have aux:=pr.effective_pole_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : 0 <= (-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.effective_pole_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : ((0 <= n.initialSource /\ 0 <= (-n.initialSource)) \/ (0 <= (-1)+n.initialSource /\ 0 <= 1+(-n.initialSource))) := by
  have aux:=pr.first_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : ((0 <= n.finalSource /\ 0 <= (-n.finalSource)) \/ (0 <= (-1)+n.finalSource /\ 0 <= 1+(-n.finalSource))) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= (-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= (2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle) := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= (-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= (-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : 0 <= n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : 0 <= (max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss) := by
  have aux:=pr.shift_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : (0 <= (-n.effectivePole)+(-((n.effectivePole+1)/2))+n.wronskianOrder \/ (0 <= (-n.effectivePole)+(-2)*n.firstDirection+(-n.leading)+n.wronskianOrder /\ 0 <= n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder))) := by
  have aux:=pr.polar_exact;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2) := by
  have aux:=pr.middle_plane;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : 0 <= n.crossOrder+(-2)*n.crossPolynomial+(-n.secondCoefficient) := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f25 : (0 <= (-n.crossPolynomial)+n.firstNumerator+n.secondDenominator \/ 0 <= (-n.firstDenominator)+n.firstNumerator+n.secondDenominator+(-n.secondNumerator)) := by
  have aux:=pr.cross_upper_first;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f26 : 0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f27 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f28 : 0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator) := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f29 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f30 : 0 <= (-2)*n.firstDirection+(-n.leading)+n.polarOrder := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f31 : 0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder) := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f32 : (0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)) := by
  have aux:=pr.polar_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f33 : 0 <= n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss := by
  have aux:=pr.loss;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f34 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f35 : ((0 <= n.secondNumerator /\ 0 <= (-n.secondNumerator)) \/ (0 <= n.secondDenominator /\ 0 <= (-n.secondDenominator))) := by
  have aux:=pr.coprime_second;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f36 : 0 <= (-1)+n.leading := by
  have aux:=pr.exception_leading rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f37 : 0 <= (-1)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator := by
  clear * - bad;omega
 have f38 : 0 <= 1+n.effectivePole+(-2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f39 : 0 <= (-n.effectivePole)+(2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f40 : 0 <= (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)) := by
  clear * -;omega
 have f41 : 0 <= ((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+(-n.wronskianOrder) := by
  clear * -;omega
 have f42 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) \/ 0 <= (-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))+n.wronskianOrder) := by
  clear * -;omega
 have f43 : 0 <= (max 0 (2*n.effectivePole-n.wronskianOrder)) := by
  clear * -;omega
 have f44 : (0 <= (-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)) := by
  clear * -;omega
 have f45 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)) := by
  clear * -;omega
 have f46 : 0 <= (2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) := by
  clear * -;omega
 have f47 : 0 <= (-2)*(n.leading/2)+n.leading := by
  clear * -;omega
 have f48 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f49 : 0 <= 1+(2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * -;omega
 have f50 : (0 <= (-1)+(-(n.secondNumerator/2)) \/ 0 <= (n.secondNumerator/2)) := by
  clear * -;omega
 have f51 : (0 <= (-n.wronskianOrder) \/ 0 <= (-1)+n.wronskianOrder) := by
  clear * -;omega
 have f52 : (0 <= (-n.firstNumerator) \/ 0 <= (-1)+n.firstNumerator) := by
  clear * -;omega
 have f53 : (0 <= (-n.determinantRoot) \/ 0 <= (-1)+n.determinantRoot) := by
  clear * -;omega
 have f54 : (0 <= (-(n.leading/2)) \/ 0 <= (-1)+(n.leading/2)) := by
  clear * -;omega
 have f55 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) \/ 0 <= (-1)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) := by
  clear * -;omega
 have f56 : (0 <= 1+(-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (-2)+(max 0 (2*n.effectivePole-n.wronskianOrder))) := by
  clear * -;omega
 have f57 : (0 <= 1+(-(n.leading/2)) \/ 0 <= (-2)+(n.leading/2)) := by
  clear * -;omega
 have f58 : (0 <= (-n.crossOrder) \/ 0 <= (-1)+n.crossOrder) := by
  clear * -;omega
 have f59 : (0 <= (-(n.secondNumerator/2)) \/ 0 <= (-1)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f60 : (0 <= (-n.firstCoefficient) \/ 0 <= (-1)+n.firstCoefficient) := by
  clear * -;omega
 have f61 : (0 <= (-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) \/ 0 <= (-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) := by
  clear * -;omega
 have f62 : (0 <= (-1)+(-n.secondCoefficient) \/ 0 <= n.secondCoefficient) := by
  clear * -;omega
 have f63 : (0 <= (-n.effectivePole) \/ 0 <= (-1)+n.effectivePole) := by
  clear * -;omega
 have f64 : (0 <= (-((n.effectivePole+1)/2)) \/ 0 <= (-1)+((n.effectivePole+1)/2)) := by
  clear * -;omega
 have f65 : (0 <= 1+(-n.polarOrder) \/ 0 <= (-2)+n.polarOrder) := by
  clear * -;omega
 have f66 : (0 <= (-1)+(-n.firstCompanion) \/ 0 <= n.firstCompanion) := by
  clear * -;omega
 have f67 : (0 <= 1+(-n.firstCoefficient) \/ 0 <= (-2)+n.firstCoefficient) := by
  clear * -;omega
 have f68 : (0 <= (-4)+(-n.firstCompanion) \/ 0 <= 3+n.firstCompanion) := by
  clear * -;omega
 have f69 : (0 <= (-n.secondCoefficient) \/ 0 <= (-1)+n.secondCoefficient) := by
  clear * -;omega
 have f70 : (0 <= 1+(-n.determinantRoot) \/ 0 <= (-2)+n.determinantRoot) := by
  clear * -;omega
 have f71 : (0 <= 1+(-n.crossOrder) \/ 0 <= (-2)+n.crossOrder) := by
  clear * -;omega
 have f72 : (0 <= 2+(-(n.leading/2)) \/ 0 <= (-3)+(n.leading/2)) := by
  clear * -;omega
 have f73 : (0 <= 3+(-n.firstCoefficient) \/ 0 <= (-4)+n.firstCoefficient) := by
  clear * -;omega
 have f74 : (0 <= 3+(-((n.effectivePole+1)/2)) \/ 0 <= (-4)+((n.effectivePole+1)/2)) := by
  clear * -;omega
 have f75 : (0 <= 2+(-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (-3)+(max 0 (2*n.effectivePole-n.wronskianOrder))) := by
  clear * -;omega
 have f76 : (0 <= (-n.crossPolynomial) \/ 0 <= (-1)+n.crossPolynomial) := by
  clear * -;omega
 have f77 : (0 <= 3+(-n.wronskianOrder) \/ 0 <= (-4)+n.wronskianOrder) := by
  clear * -;omega
 have f78 : (0 <= 1+(-(n.secondNumerator/2)) \/ 0 <= (-2)+(n.secondNumerator/2)) := by
  clear * -;omega
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 5 (.branch 4 (.leaf n.determinant) (.leaf n.determinantRoot)) (.branch 6 (.leaf n.effectivePole) (.leaf n.finalSource)))) (.branch 10 (.branch 8 (.leaf n.firstCoefficient) (.branch 9 (.leaf n.firstCompanion) (.leaf n.firstDenominator))) (.branch 12 (.branch 11 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 13 (.leaf (n.secondNumerator/2)) (.leaf ((n.effectivePole+1)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf n.initialSource) (.branch 16 (.leaf n.leading) (.leaf n.middle))) (.branch 19 (.branch 18 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) (.leaf n.polarOrder)) (.branch 20 (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) (.leaf n.secondCoefficient)))) (.branch 24 (.branch 22 (.leaf n.secondDenominator) (.branch 23 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 26 (.branch 25 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 27 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f34,f35⟩,⟨f36,⟨f37,f38⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f39,f40⟩,⟨f41,⟨f42,f43⟩⟩⟩,⟨⟨f44,f45⟩,⟨f46,⟨f47,f48⟩⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f51,⟨f52,f53⟩⟩⟩,⟨⟨f54,f55⟩,⟨f56,⟨f57,f58⟩⟩⟩⟩⟩,⟨⟨⟨⟨f59,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩,⟨⟨f64,f65⟩,⟨f66,⟨f67,f68⟩⟩⟩⟩,⟨⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩,⟨⟨f74,f75⟩,⟨f76,⟨f77,f78⟩⟩⟩⟩⟩⟩⟩
end Sm740exception
namespace Sm740exterior
open ugQ
private def tbl:=pZB 37 (pZB 18 (pZB 9 (pZB 4 nPCR (pZB 6 (pZB 5 nPAI nP8) (pZB 7 nPAX (pZB 8 nPv nP9)))) (pZB 13 (pZB 11 nPCe (pZB 12 (pZL nPAu) nPAQ)) (pZB 15 (pZB 14 nPAR nPAv) (pZB 16 nPAw (pZB 17 nPCf nPCg))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 nPA1 nPCh) (pZB 21 (pZL nPCi) nPCk)) (pZB 24 (pZB 23 nPBi nPAx) (pZB 25 (pZL nPBW) (pZB 26 (pZL nPBX) (pZL (pZQ (pZA nPAl nPu))))))) (pZB 32 (pZB 29 (pZB 28 nPCl nPBZ) (pZB 30 nPBa (pZB 31 nPz nPAm))) (pZB 34 (pZB 33 nPAn (pZL nPCm)) (pZB 35 nPCn (pZB 36 nPCo (pZL (pZQ (pZA (pZA nPp nPT) nPd))))))))) (pZB 55 (pZB 46 (pZB 41 (pZB 39 (pZB 38 (pZL nPBc) (pZL (pZQ (pZA nPBn nPK)))) (pZB 40 (pZL (pZQ nPCp)) nPAp)) (pZB 43 (pZB 42 nPAB nPAE) (pZB 44 nPCr (pZB 45 (pZL nPCt) nPAe)))) (pZB 50 (pZB 48 (pZB 47 (pZL nPCu) nPAT) (pZB 49 (pZL nPCv) nPAC)) (pZB 52 (pZB 51 (pZL (pZQ (pZA (pZC (-2) 12) nPV))) nPBd) (pZB 53 nPAD (pZB 54 nPAF (pZL nPBk)))))) (pZB 64 (pZB 59 (pZB 57 (pZB 56 (pZL (pZO (pZQ nPu) (pZQ (pZA nPA nP0)))) (pZL nPA0)) (pZB 58 (pZL (pZO (pZQ nPy) (pZQ (pZA nPA nPS)))) (pZL nPCx))) (pZB 61 (pZB 60 (pZL nPCy) (pZL (pZO (pZQ (pZA nPB nPy)) (pZQ (pZA nPC nPS))))) (pZB 62 (pZL nPC2) (pZB 63 (pZL nPC3) (pZL nPA3))))) (pZB 69 (pZB 66 (pZB 65 (pZL nPC0) nPAN) (pZB 67 (pZL nPAs) (pZB 68 (pZL nPBS) nP7))) (pZB 71 (pZB 70 (pZL nPBT) nPAM) (pZB 72 (pZL nPBl) (pZB 73 (pZL nPAz) nPAZ))))))
private def bKF:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 4)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (WD 46 (bKF 0x59b051a1d8aee95e6389e4569001cc9aabbf2b84ac17802b0a0db7f8405a123436795ef713d6b2abce80799315799577027eaf2e992b580ffcab1a0de8ff900b3207882f41a10cc808028ed0e0ec2bb8ab833261c4f6000e64caaef1c8120d9895c202ceb1417bcaf7b89eb5955e7403cc98abccabb813f57974c95ac07fe558d06f47fc8059903c417ffc3af6389e52b1574c001cc985748aef35d23e432b057812b0a0dc00b4a4787cf41a10cc808028f06c40ba07900806dda1a8af0e27eebb680279938d769577dc1a7aecfe11af8441a941832b8806290383d7a0d4862400014741a10cc808028e15) (WD 53 (WS 13 3 0x41a90c4800) (WD 57 (bKF 0x2cd914e007b420843c60040b140b3e0d881740f20100dbb4083372bc389fbaed28333004f3271aed2aefb834f5d85066be11af822ba38352830657100c520909cf41a10cc808028e07) (WD 33 (WD 10 (bKF 0x3734180b3b3a104831c8bc4fca2bd30063cc9e58e42a09251cb0c1b3fc286f082be20bc21a0d868e59d0e5100d5a888a4f704c984834732a7c4f3a3944004f326720d1cc9ed32464c823ff09323106ca9782018050f11ded95d89ff0c394589e495a4001a64d6bb2a0c895c29582bc02562418e031491c1ebe0d881740f20100dbbc3a2095e5789f282be71e64e52bc9e3abce29931932447ff0932488372abcce979100c0a8808ef7a3ffd5d2eb92e27d415eac4e46109f1d464e2c0bfdc42be790819d72315fcb0391b021933057a02be857ee55f20185419181e7102c17ff3224c1b76047d9926253ab72400c082014bd5e455edd5e5713d415d4af255e4c005e64c4af255dd55e74af055e4caf05325415c0ffc815cd06f47fc806010545b7a0d1abe1c4fed06096278346019e64f1150241b8906e70686b72c1a341be4540c1a341829939906e47ff8906e8837aa0dee8cb900d520c8dcf16762b78d583472e30afe1ba1e1056f7071e64f8eb41ad0d581520e5472e3472f14c9e3ad08fff86b48472e92836201c8514181e2de757a35c7bf10aef3c5ca57255d18227ac6712b835d86bb1aba1577f557a3354e792b82ae8cae0ab19a8b6047ff216cea9cf252ee403d483239befe335b8781f8856f3ad94ac9568c127bf8e2560d6c35b1ab42c4fd57f19ae8792b055a32b057f1b27ffa5d0f25dbc8072505c657a0d0866404014728385821115a01011f002048b05ded8d044887ff015e313eb8244ad2002e64c38245773123a56c38212562193906e1f192572030072425bc6ef2c11f24b0d9606f9863013db280180c382478b0c26f5892012e10002018382cf184deb124025c200040307059e23) (bKF 0x50dc2cecd8d057748e51c4f22b4800e64d55dd483615c2560bc015888357fc202d091c1d3d06843320200a3c1b102e81e40201b768307a747e5815d8ec1011f93bd48319b25364aae8c023ae6e6f085e119e0b419c5b31b6605748780c83093ce75d8bc40d76a419dce33201aa4181a5e30cf7873811f07c60cf641cc88ab8ce5a43a7fc402803f88e69219490dc9000de88cd1189ff39206b2192227864ca58619015e035662e36bc977312bbbde27a82baa5de81e63c52ecdddd65dc08fcbb8a5d9a5d9a63a92b81fe912b9d9cffe00591050557bff936cad778570ab164264080019990c986403fd80908e400c9c64064064164692b880b3a4a098f587e73b900ffe143e56bfc52d73235c5f37c4850f0f948388a577a200a34170f1eb1b9e785236d870e0c3971a3459400c2a1e11bc5bceaf46b8f7e215de78b94ae4aba3044f58ce25706bb0d7635742aefeaaf466a9cf257055d195c15633516c08ffe42d9d539e4a5dc807a9064737a0d0866404014778306815d7e279415e61e64c657612bb18aead5dc33d31c64c623fd09319104c30d5dce97620161512131e8342199010051da2d94c75aef10af3057504b1e64cc16c416cc0b4531d531cd32de50d3258ffe932e495c805850544d7a0d0866404014768aed35d9713ea2b955d4d763004f32715752aef5aecb069d5d0d7635743e1145705f0215cb06a5b60bfe2018a41616de8342199010051ce16084456804047c008122c177b73b36342bba3ff8570627e001cc9aabbee4320dae4012b880b3a4585ef41a10cc808028e2c817836207900806dd02f06c40f20100db8b3d343a183e3f402c0af0c5c6d3011fc4fcb4428b1b44b171804f17f14586ba1ae8d5c18ba517e3a31e8c68b0ab824519c6ceba22c38d7548bf7487900c4a0d8dcf99a0a64e915a5abf055df29b606648b32490063cc9e515a8a64e34c9d732434c81335053225c50201ab512159e828a8365ae9789e55726001d5dcb5d3d5de35d0d5c13e015714aee7ed0402d2a1e213c5770abb8414713cb5a600f31eb5772abbd531cb5807fa2ac341768ff88059943c417c142836a575e27a8acb884c146003abb8e206572a0b9c14aaf3a0b8e206821d7462b13e022b52bcf57100b4a0b8b4f332515aebbc4ae31596629658c00765f1988c5654c79659f2e1988cca3cb9a64a65a6562016941413de99329375aef0ae15690004c7498f056029f9124ae202ce91618bd06843320200a3982c09cd77201fec206ca573885f191f0f1f181a1d35332f3b10051a0a86cf58dcf3c291b6c387061cb8d1a2ca006150f08de430e9e8832218303180040c140cbda0c2c19ebc97d8fa9b72abc4d7918093dfc7157812bce2579cebc86b796bc8d5e7cabc0d791abc0afe3324ee49ffc493ba29175579eea79c8072d0647478b79d5e8d71efc42bbcf17295c95746089eb19c4ae0d761aec6ae855dfd55e8cd539e4ae0aba32b82ac66a2d811ffc85b3aa73c94bb900f520c8e6f41a10cc808028e2cd941ba42c9ab3042089176600c09180e3e0d881740f20100dbb40aecb89f515ca8339aec6009e64e283395779d767834aaef14199aba3f08a2b82f810ae58352db05ff100c520a8b4f41a10cc808028e4f)) (WD 10 (WD 55 (WD 24 (WD 25 (WD 61 (bKF 0xb36144134422c11fac1ed0034780d1b8b8400a94304150030a4984ef216210885e028ef9f10c79dae0ae060f18f44ab000e3ee12a92b53e793e7895825452a52b1958640256c5776031272a28bd06843320200a3f286e22c32e10292f98020246032fa0dd2164d598210448bb3006048c071e309bd624804b840008060e0b3e091fa42757350d1910173001018281b7b40833c0bf95f0e27f75dd283398033cc9e35dd2aefdc1b3d773f85190615f1090612bb1c1b5db60906000d5a098b2f41a10cc808028e13) (bKF 0x1a05a1161c232192a20a1fb34ec5702fec4f507072e1328f2e5658c027993899437b0deceaf0deca7c7132f9997ccca3988ccc678a1133c71483e3cabd4806250686c7c815f4f277cc9c606fc418ebb860c8ebb955d8c0109f6b472ec60ca506777dacd5df3577c6bb860c8f6a94838efd851b06fd808faff100d5a0c0e2fc4a9482830120424020040708065fb6c7277c55f4097c6d87066957718029dcbb8c19a5067ce299ebbc306632bb1f2e8c6d857fe11b64629a62f840398828303d8fc87769c0874295a84240801014341e7af8b2df7b0406c5234e26180683479c359f87c301a168343a0549310051a8b87cf7e18afacd4b13d41c1cb84ca3cb95963009e64e2650dec37b3abc37b29f1c4cbe665f3328e6233319e2844cf1c520f8f2af52018941a1a9f10951c51a2b138e778d77ab1281bf6a33577115d357752bb3000320d34c9115d92bb920d915d3419326456a301ff26a3029e030082c32bf121589e3aef95896d15d1577855d0d5de5aec3000383434c9855d26bb260d255d0d066399067fd46a38806294505b79097088432014731f90e823f810e852b50821482004050d085e94507e2cba7b0506c5234e261a368738f87c160a0e0b4360d05a80146a2a1c3daec52499898d368da5850c1494d801814382379adf01fec206ca4d393180d0d3ce35bf1f181a2d0d1d0575e6990051a0b876f98f962b957796273c48d31c53034c75988c007d985301c4871272b8712541794c0f9436c98e8a417971f20169417171e42c42110bc051e2a21b232bb8fb0d40eea0e55eb1d69803cc98f90791f90791d40c6a06d74134310501a913988059944c4b794400ec35031941e57aca1d310079931f20f23f20f23a818d40d648e315d10be84575caee33b5100b32898a2fe0f8fe2e3f3c3e9595d439585d78d0087e5d875e25af6bf3c3f3c14b01d7838ef8d51a5e0c04178b83056432018a51517de41b8306e0e27fe95f9b5de4b960600e3cc9f0d7792aefd706e2f2c835de1a0d87e1635f1880b07caf840398a242d3e0d881740f20100dba560dc7aa93af5340083ac2b1cc6f1e6e081e00901004128905ef10065ff559e05c4f94574c010af8e49938ff207f21d9ae166b9dffe3ff4b3243e684e68ea698d7ca2018a513161f06e4c4e9cc6b5c6c4e2ad200499ef5c15c841e0c4ec2be2ac04520accdae23fe202ce924243d2a18a212316315d59a03fec4f507072e5cb95963009e64e6af0abceaf0abca7c7132f9997c1966658ccc678a1133c71483e3cabd48062506065790b108442f014758312d42bc4db40dfe27ca64895d9a64a93218009417a4c9895dcabbbc179b129b128989095d9a9018db298900761189011f40e201804181b5e42c42110bc051c52386907b62b8589658343418d0082833939761418983478338e9063a41860d05060d060e0d18de53830806294505c7abad06eeba5c4fb4199ae8c007577141995773aeb55dc5064d5c3ae99f0029f2b100b4a08892f588a8488c570d1d8690781dfc4b1b128d4838a900d483ad208c014ee5dc54802c4a16252a0d8d894ac4fe54807ec43e5d35ffa989fcb717201cc4171bde2906198f8547a07ff5df1973a600312bbc93271abbc2aef3abbc2aef1abbc7483882b425201890405209274040340a26303f15ea939c0cfd7e3627f21534071290f4993e21507150e2a7afc38a8d4879bd97349ce6150c801f823c5444c871510aa01fe63ac807290606f7b51f2677eddf3011f1396a322ba35dc6bb82bb10002419c545f257515da10672d47d15d18325f3c751810691a8c02b80e59cb0caf8442110b085e028e50e038fcb15ce9a589d4f4e4ae24aeb2a1001513a1b39ab855ceae1571d139b8f9b8f8ca9e547da52a502de02d082c2d3e220dc68334804f57868334ab8d008f3230ab89ae968331a0cc6ae0c83232bb9be22574f257880625448517f1feee2e592f2d473d45295852b292a10004a2728fbafce1f9cff387e71a89e495392a347daa7140b780c520a0b2f76f811fb4f16a732b97cc375317533058c0274471f307521d49511cf52d7831f3179c1888ea222386a2ea8f6016941717df0cb05780efe27e55b08ac356ca568c01136dd264e22b06110c22758c3089eb71d6e31586820f6d1c222a8c3089161f35f8d71640314832353d5c0efe2790aca15a40014c949926834506ba0d141ae2b4c56da0d341a46a0506a57b95766ce480581050547bc15f858e272a0c9800157712bb2abb0abb3abb0abbc95d08ae19c200ae72bb19da100b0288896f41a10cc808028e55)) (bKF 0x1a129d92b4eb1830af0e27e400457c649931b2b05958ee6a1be31e56843242ffef0c91b2b11958cffe3cad3c570806014505c7c2432c10080bfb9ad713ee5407ff09fe3ffcaff8c0115f1d264e27f86ad0d5a77e38cf1cf56e2bb85ffe6fff33fc77f8cc91eac4d595ab779ae900c520d8eaf216210885e028f1d1d629e0070430650c60040b180cbd60a7d5bd840d94b404849d868d85a40d1c90a99e8801814502f790b108442f01473ffea00b89a2e27a82b813f0012be3499332ae12ae77e513e33d5d117917ff37ffb0c932564256ad5d74ae20180415179e2cb02301fec206ca4d7b00f0f3de39bae7c6068b43c741cccfb9ae4014682c1d3d203fc28c7c418ef17be35a861a08c9e670802090442a7c3452c301bf8c07fb081b2935ec03c3cf78e6eb9f181a2d0f1d0776e6b90051a0b078f16d2f050c7a2061de179f0d35060d023a638200825110b1e56862bbac4fc80012bbc89931d760d763d760d76495a6d761d7614ac0d762470d35d87f3840314a2428bde9feadffe389e525698008abbc832635770abb9d5dc2aef70c9199010c808e1695771abc0806014444f795a78ae0b13f20004aef22bbc75d835d8f5d835daf5d875d852b035d890674d761fce100c528889af41a10cc808028e1d)) (bKF 0x84586832868a164a6037e301fd8836a5afc078f007f79cdded77cc1a5a3ce8700af7b66ba00a3318101ec06fe301fec206ca4d7b00f0f3de39bae7c6068b43c741ddb9ae4014682c1e3d63021fc4fd55e3ad84ac3ad955a3019e64f12b04f1313c4dcdb713c4d6397120dcc56f32b0e0833c2ccdb322f8c4db3a8e5cd06f3672c806a5068757c82fff495bca0f00bfbf4a4efc256e12b092b752b44029b977095952786fd24ade92b794ac3c1052eb18a7495bc97572831c80e59cb8d2f16c4a9482830120424020040708065f8952905060240848040080e100cbc47815f760d8836a740912ec6ab9069c20a6f0801810502d7a54340202fee6b5c4fb9501ffc27f8fff2bfe300457c7499389fe1ab43569df8e33c73be38eadc5ffe6fff33fc77f8cc91eac4d595ab779ae900c520d8eaf11e057dd83620da9d0244bb1aae41a70829bc200604140b5f0c40202fecf35c4fb9501ffc27f8fff2bfe300457c7499389fe17c42f89d9ae30d777ff9bffccff1dfe332474d129a7535ce3ca4031483236bc87d5ac0d840d94999804849d86bc0d1c1011b60801814502f7a0d08664040147216210885e028e2cd8f500521c6525c4591d89f2bc488063cc9e34141414757c157c7521c6a43ac8e31dd015ba0dd072e8e33cc440354a262d3e41e6355218a82e0b06c4f12dac808e64e3040821d782bc6a431521b2afc495e0c530257b2e8cc062124c527b85cfad2148574b13b80028572abb0abb3abb0abb2a638abb1abb12560abb52631abb1be7100b028909ef521a3bbc673e58987e74800215c55d82bb1d760aec531a544e295815e209592630d763018a492135e8d0404bb802004c22856008071c0dbe0d881740f20100dbb420d80cf95f0e27f6161a00cf32788580e210e213d6f0e212c17e306c706c616064287e14788457c4388442c4f05f9a09e6ad1900d5a0c0daf41a10cc808028e29)) (bKF 0x59c23a41a230c043577047fc4f282bcc3cc98d5dc2aee75770abb96bbe298e351f11fe8547c88365aef3bbb880585448527c3af3ecc4762718ad3000f3263c483891cae095c5a438a638eba17f81ae914869513100b4a89098f10d5dfaaee5c4f2d69803cc9ad5dcaaef54c72d601fe8ab0d06da3fe2016650f101e8342199010051e12088e40ba0780dbbd5cf9d21a6b824c67627b8016b8a62613133d706bb2ac1313189080c4dd5c356b100b3a88890f687615df2a3967c4fcef0910063cc9eb577d706cff0a1bc20af882f0868365a1ca201ab50e119e60379c0afe08f3ea2153840040a160dbe70e3e7a30e88615300081828187a0d086640401476c306825dc15d04394589e544a4001a64c55d02ba7aec08322570a560af009589060d765018a491125e8342199010051da04ad82904257e35e70ad09576404732715602b09326499314c9c0c8895e15e02579a64d806212484e7a0d08664040147836205d03c804036e60d15dc70713e5056ce3cc9c6577095ddeaef8a64c64c911ffc24c9220dcaaef3a5e440302a2024bd06843320200a3b414823020d79c215b1d64c08f3271d606b0a9932a64c69938a64cc7ff5264d24af100c3a88092f41a10cc808028e25)) (WD 52 (WS 13 3 0x41a10cc808) (WD 66 (bKF 0x6c762bba2f88e27915a4007326aaeea41aec822b095888352f01fe1016848e0e9e2d195dcea0775071f60af58eb4c01e64c7c83c8fc83c8ea0635036ba09a188280d489cc402cca2625bcc9b8579a803abc9713cb5a600f326b5772abcd5324b5807fe2ac341b68ff88059943c417943d4525152057e022ff0853f1e7cd99d228c82ae64d10030209058f78b17c0b7ec7946da601029eac97f18f14838a47c520e291de1b1f812e388753424f00d4d39b571aca6201ab51316deed747779653011cabe37622b23fb000997e4fe8ff63af83bb87f81fc4fe55719586f0256c5776031272a2a3df3e218f3b5c15c0c1e31e8956001c7dc255256a7cf27cf12b04a8a54a5632b0c804ad8aeec0624e54517a7c48b4db6109a9802024502cf4a6e15e6a00eaf25c4f2d69803cc9ad5dcaaf354c92d601ff8ab0d06da3fe2016650f105e505d4ef9e05fd9cc4ae160f1c7a52ad000a18d264c52a9959e18cdf3cdf3c65614a8d2a5958e561c80656029e02d282c2f3d3e245a6db084d4c0101228167bc3e9e2ee27a95809f800abcd264cf683b4757b1da3bc39bc3dc10eb843a1ae749e99da900b420989ef8232286e2657a4cfba4f6acfb8a39660dbaab6843dfc62ad24c5aa4f6a9959a65635c2ac6ac672da84ce0534904ce047c94f201a7416191ef5149457a2d76ae282b13ca15a600051cb2264c78a038a0ec530b14c71cb1abcc75d9a2b8374065e0174151cb3a0a440314a2a303de2c5f02dfb1e51b698040a7ab25fc63c520e291f14838a47786c7e04b8e21d4d093c03534e6d5c6b298806ad44c5b7bb5d1dde594c0472af8dd88ac8fec00265f93fa3fd8ebe0eee1fe07f13f955c6561bc095b15dd80c49ca8a8f214f829f89ee8d0850618b00004050c07deaf31579dd7ed7838abccc832d78d008fcbb1af135cad5e66af315798d783af068e3520c1a10883195edbfc4031482c2f3dbabcf4afeeaf357838abcce0c04fc08fcbbb2b9aabcd55e66af3b471ac180d0a5063af697fc80621048517943d452548523ee90606fd8ae2c4b320ca8334021419d3976283260d3c19ce906748318342830d062e2a3a4428891a44047cf1100c520b0c8f88c573a41817fde958966832c19a021419d39763064906de0ce74833a418906c60c3830e5c52919948c07fa2245e22018941618dfe0caaec331db32675dc60ae60004aed0aec2aeceaec2aec6aec6aede98c6a3c47f82a3e4eec402c0a2629bde2c5f02dfb1e51b698040a7ab25fc63c520e291f14838a47786c7e04b8e21d4d093c03534e6d5c6b298806ad44c5b7bb5d1dde594c0472af8dd88ac8fec00265f93fa3fd8ebe0eee1fe07f13f955c6561bc095b15dd80c49ca8a8f214f829f89ee8d0850618b00004050c07df4d058d3400a20040b1009bf570458e08c4c01012201378b205e0d881e40201b740bc1b103c804036e39) (WD 11 (bKF 0x3b2bbd6578389fc8023cc9d6aef5c1a7f8435f0441a4f840cae100c5286072f30588c7de80af90ab713fa8af8d06c220c341b29068c01cf327c44183b5e1daf3edb876bcb1cbc60dc706e3106198a0fc2c789e2be30e27aa397bb397201cc41a1edf00645094b9ddbc9017fac5ee2c03e1426d87e14af08601847dad218589b64b6d39f6b33c2e6785c02a08db0ebc8c93c99051679090551f6b742fe403968323abde480bfd62f71601f0a136c3f0a5784300c23ed690c2c4db25b6acf0b99e1700a8236c3af2324f2641459e42415d05c685fc8072d05c6b7f3ad7c80bfe27ee33028342da46834abd4600cf3278b694ed34c1b0c1b1c1b0bdd0b691a811f8518cc15f108cc541b3f8a100d5a0c0d4f4a38bdc6405ff13ee340917c516322fac5c6011251d264e28b4c5ce947145f8a2fcd17e68b1e8c653331a0b9e11a2917ee979201894191adfe4c05feb17dc5843e1613c21f8595e14601a23ed74861713c20854842a4adb630a939e1799e1799e10ed20649e664162cf30905ba0bc685fe403d88323cbd05fbdcce730405ff13f562036d3c5b48db4f5da630067993c5b4a769a60d860d8e0d8db48d47b3f0a56200be22620983677a34806ad0606e790b108442f01478c88588e2c840c682e75203be83665632b7156195bad68c00f3262ac9ad5a0d9a0d9ab0c824caed4ac1f022b011f4b72016841717de51d9715c7483c0efe258c41c6a41c54806a41d6904600a772ee2a4016250b129506c6c4a5627f2a403f621f2e8d47457fe151d4313f982a6403988323c3c85884221780a3d224699788007abcc615a6000e9931d780d783d7a0d782bc3e332074804ff834810f0f4f78100c52890a4f3258804a173bdf93017fac5f72c211e17178431e175f0a301a23ed7486171784115211525db6315233ed733c2f33c2f378431691324f33416219e71416a3ed7742ff201eb41b211fe4c05feb17dc5843e1613c21f8595e14601a23ed74861713c20854842a4adb630a939e1799e1799e10ed20649e664162cf30905ba0bc685fe403d88323cbd05fbdcce730405ff13f562036d3c5b48db4f5da630067993c5b4a7699e0d860d860d8e0d8db48d47b3f0a56200be22620983677a34806ad06472790b108442f01474a28588a7efdf406fd923992fb10563ef61c383ef6577a30002598e93243871261cdd6639f791f79090f71c383276aa55c6453c4de048a7814f01cb4181d1e42c42110bc051d5e752bedb89f96bc541b525798c0c7993c2836a55df8abce141b462bc8d3272d7807ff8abc341bda3ff8806a144c5c7ac1d67ea80dfe27a8ac7d309d07d32ba4600174493262744ba57d11f446741d7877b28ac11610ac63b6ad3900b4a0b8b8f216210885e028e2b) (bKF 0x363b15dd2394713c8ad20039935577520d85709582f0056220d5ff080b4247074f827a80582890308a6e8c7c162d20d813fc4fa95c6ad2ab4a561804f3273af86be556955a34c98906ceb602b18ac33c29d7845f11af29326e8c920189418195f244c9834257628af82aee182ba60f326195d825770a63864c611fe824c6925d8402c2c1e233ef26066ae6041622646a35c78181060a858281a8028d24c2e7954bed5011f42ff5b7273242b10301364212626c94c190756331093195563542ff5cc79844924424c4c252ccab954552c08f2c8552c0a780f320c0eaf324a1810f6c07fc43d567f038e00fdf31b7d9ecf61ca59ccb180577de67a00a23180fde6043ed80ffc20f2a67d80e1cef8c6e799e60e29638cb0dd399e4014482c1dbd2b043f603fcc40cd45bd804445ec74fc6c5cdcc0c95444d406add4802010603c79810fb603ff083ca99f603873be31b9e679838a58e32c374e679005120b076f264aed1257017fc4f9ae855c3ae955c3001e64c55c9aea6ba1830d5dc55c1570eba357155c024895c9ae9fb420169418181edc28a904b5e70856c7593023cc9c7581ac2a64ca9931a64e299331ffd4993492bc4030ea20243d28c8821fc03fca950de0087e3cf9b360182a12680d7326c80181058337c43f0cd011f62b02fec4e6563cb2e5959460079933570ab9d5c2ae53e3132f332f0653328c98ce4459819141f1ca89900b420c0c4f1b69e4ef720e1938c0ffd770c191d772abb180213ed68e5d8c194a0ceefb59abbe6aef8d770c191ed54d77092e0d77011f706201ab4171b5fcf7819f8dd77e143e5669d92d718ce737cdf12143c55cc85712023f44014682e203e043ed01ff2ca33e011de2f7399c0614a31942e999c80205050327e3d3e41418090212010020384032f7c7e3010a8769c057f13fa82a0d06c220c341b29068c01cf327c441837321b993cc586e64afb5c60dc706e3106198a0fc2c76882be30da229f6bbb181201cc41a1edf9a1c8b817f627a81c34c52658c013cc9c5310e261c4ce5787132d21dd970a62319469933c885ff87224521e55ea4031482e31bc5770abb8414713cb5a600f31eb5772abbd531cb5807fa2ac341768ff88059943c4178ae1d74141b8e27ad06535d0c003abb850652aee3ae9aaee14191ab83ae8cf85256100b4a88896f216210885e028edc610d1520872920c44bbc2ba262795129000699315740ae9ebb020c895c29582bc02564aeca031492224bf12a520a0c0481090080101c20197bb5d09772872d55d1189e544a4001306e4ae815d3d7613b5de570a560af009592bb280d5248896f20a5a0daeba2e27955c980075771d741ae9eaef1ae86ae09f00ab8a5773f6820169510119e4b51f2d77842bc75a600f31e3ac1ac54c72a638d31e298e63fd5263a495c402cca20223d6240829fba062854e023b159e27891599ba302e81ba325d110033264f05d0020a020a62be0e627486348625d03174470d64829c1dc9820a7015c07b0e64777b818460f40afe08f0cba8854e10010285836f21c7828c2b50618a02002060a065f1050fc315eab8c74ac4ef965cb2b28c00f3266ae1573ab855ca7c6265e665e0ca66519899de889246f507c72ad6402d08302ebc6cf7c4f3fb55c4b037e0ae71c2257671c2a8e06002f32625772aef641a641a220c25766e586e54a2bc0cc042bc047e7688060105c697989f1eda995e8b6c0d761b6c2cc818023cc9c35d92aef4a0dcf89035d87068699337fe520dd281d100c52898aef8c11a3daac3bd4a043a17610902004050e081e438f051856a0c314040040c140cbf6b4315e364e689f46279390cd760570d764ae88027b3815c106841a657841a7058c162570c1849799289c290e0a27015c06a8e6468790b108442f014758301f1b70a476a7428d3830c31382004050f085f08fd8a8eb6863154840040a180cbc85884221780a3eae08b1c11898020244026f836205d03c804036e53)))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exterior n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*0+300*n.middle := by
 by_contra! bad
 have f0 : 0 <= n.leading := by
  have aux:=pr.leading_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.firstNumerator := by
  have aux:=pr.first_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : 0 <= (-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.effective_pole_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : ((0 <= n.initialSource /\ 0 <= (-n.initialSource)) \/ (0 <= (-1)+n.initialSource /\ 0 <= 1+(-n.initialSource))) := by
  have aux:=pr.first_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : ((0 <= n.finalSource /\ 0 <= (-n.finalSource)) \/ (0 <= (-1)+n.finalSource /\ 0 <= 1+(-n.finalSource))) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= (-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= (2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle) := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= (-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= (-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : 0 <= n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : 0 <= (max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss) := by
  have aux:=pr.shift_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : (0 <= (-n.effectivePole)+(-((n.effectivePole+1)/2))+n.wronskianOrder \/ (0 <= (-n.effectivePole)+(-2)*n.firstDirection+(-n.leading)+n.wronskianOrder /\ 0 <= n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder))) := by
  have aux:=pr.polar_exact;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2) := by
  have aux:=pr.middle_plane;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : 0 <= n.crossOrder+(-2)*n.crossPolynomial+(-n.secondCoefficient) := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f25 : (0 <= (-n.crossPolynomial)+n.firstNumerator+n.secondDenominator \/ 0 <= (-n.firstDenominator)+n.firstNumerator+n.secondDenominator+(-n.secondNumerator)) := by
  have aux:=pr.cross_upper_first;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f26 : 0 <= n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot) := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f27 : 0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f28 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f29 : 0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator) := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f30 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f31 : 0 <= (-2)*n.firstDirection+(-n.leading)+n.polarOrder := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f32 : 0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder) := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f33 : (0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)) := by
  have aux:=pr.polar_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f34 : 0 <= n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss := by
  have aux:=pr.loss;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f35 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f36 : 0 <= n.crossPolynomial+n.secondCoefficient+(-n.terminalDenominator) := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f37 : ((0 <= n.secondNumerator /\ 0 <= (-n.secondNumerator)) \/ (0 <= n.secondDenominator /\ 0 <= (-n.secondDenominator))) := by
  have aux:=pr.coprime_second;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f38 : 0 <= (2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator) := by
  clear * - sr;omega
 have f39 : 0 <= (-1)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator := by
  clear * - bad;omega
 have f40 : 0 <= 1+n.effectivePole+(-2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f41 : 0 <= (-n.effectivePole)+(2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f42 : 0 <= (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)) := by
  clear * -;omega
 have f43 : 0 <= ((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+(-n.wronskianOrder) := by
  clear * -;omega
 have f44 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) \/ 0 <= (-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))+n.wronskianOrder) := by
  clear * -;omega
 have f45 : 0 <= (max 0 (2*n.effectivePole-n.wronskianOrder)) := by
  clear * -;omega
 have f46 : (0 <= (-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)) := by
  clear * -;omega
 have f47 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)) := by
  clear * -;omega
 have f48 : 0 <= (-2)*(n.leading/2)+n.leading := by
  clear * -;omega
 have f49 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f50 : 0 <= (-2)*(n.secondNumerator/2)+n.secondNumerator := by
  clear * -;omega
 have f51 : 0 <= 1+(2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * -;omega
 have f52 : (0 <= (-1)+(-(n.secondNumerator/2)) \/ 0 <= (n.secondNumerator/2)) := by
  clear * -;omega
 have f53 : (0 <= (-1)+(-(n.leading/2)) \/ 0 <= (n.leading/2)) := by
  clear * -;omega
 have f54 : (0 <= (-1)+(-n.secondCoefficient) \/ 0 <= n.secondCoefficient) := by
  clear * -;omega
 have f55 : (0 <= (-n.shiftedRoot) \/ 0 <= (-1)+n.shiftedRoot) := by
  clear * -;omega
 have f56 : (0 <= (-(n.leading/2)) \/ 0 <= (-1)+(n.leading/2)) := by
  clear * -;omega
 have f57 : (0 <= (-n.determinant) \/ 0 <= (-1)+n.determinant) := by
  clear * -;omega
 have f58 : (0 <= 1+(-n.polarOrder) \/ 0 <= (-2)+n.polarOrder) := by
  clear * -;omega
 have f59 : (0 <= (-1)+(-n.firstCompanion) \/ 0 <= n.firstCompanion) := by
  clear * -;omega
 have f60 : (0 <= 1+(-n.determinant) \/ 0 <= (-2)+n.determinant) := by
  clear * -;omega
 have f61 : (0 <= (-n.terminalDenominator) \/ 0 <= (-1)+n.terminalDenominator) := by
  clear * -;omega
 have f62 : (0 <= 1+(-n.shiftedRoot) \/ 0 <= (-2)+n.shiftedRoot) := by
  clear * -;omega
 have f63 : (0 <= 1+(-n.firstNumerator) \/ 0 <= (-2)+n.firstNumerator) := by
  clear * -;omega
 have f64 : (0 <= 2+(-(n.leading/2)) \/ 0 <= (-3)+(n.leading/2)) := by
  clear * -;omega
 have f65 : (0 <= (-((n.effectivePole+1)/2)) \/ 0 <= (-1)+((n.effectivePole+1)/2)) := by
  clear * -;omega
 have f66 : (0 <= (-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) \/ 0 <= (-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) := by
  clear * -;omega
 have f67 : (0 <= 1+(-(n.leading/2)) \/ 0 <= (-2)+(n.leading/2)) := by
  clear * -;omega
 have f68 : (0 <= (-(n.secondNumerator/2)) \/ 0 <= (-1)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f69 : (0 <= 1+(-n.crossOrder) \/ 0 <= (-2)+n.crossOrder) := by
  clear * -;omega
 have f70 : (0 <= (-n.firstNumerator) \/ 0 <= (-1)+n.firstNumerator) := by
  clear * -;omega
 have f71 : (0 <= 1+(-n.firstCoefficient) \/ 0 <= (-2)+n.firstCoefficient) := by
  clear * -;omega
 have f72 : (0 <= (-n.secondCoefficient) \/ 0 <= (-1)+n.secondCoefficient) := by
  clear * -;omega
 have f73 : (0 <= (-n.crossPolynomial) \/ 0 <= (-1)+n.crossPolynomial) := by
  clear * -;omega
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 5 (.branch 4 (.leaf n.determinant) (.leaf n.determinantRoot)) (.branch 6 (.leaf n.effectivePole) (.leaf n.finalSource)))) (.branch 10 (.branch 8 (.leaf n.firstCoefficient) (.branch 9 (.leaf n.firstCompanion) (.leaf n.firstDenominator))) (.branch 12 (.branch 11 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 13 (.leaf (n.secondNumerator/2)) (.leaf ((n.effectivePole+1)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf n.initialSource) (.branch 16 (.leaf n.leading) (.leaf n.middle))) (.branch 19 (.branch 18 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) (.leaf n.polarOrder)) (.branch 20 (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) (.leaf n.secondCoefficient)))) (.branch 24 (.branch 22 (.leaf n.secondDenominator) (.branch 23 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 26 (.branch 25 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 27 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩,⟨⟨⟨f46,f47⟩,⟨f48,f49⟩⟩,⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩⟩⟩,⟨⟨⟨⟨f55,f56⟩,⟨f57,f58⟩⟩,⟨⟨f59,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩⟩,⟨⟨⟨f64,f65⟩,⟨f66,⟨f67,f68⟩⟩⟩,⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩⟩⟩⟩⟩
end Sm740exterior
namespace Sm741zero
open ugQ
private def tbl:=pZB 18 (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (pZQ nPN)) (pZL (pZQ (pZA nPB nPG)))) (pZB 3 nPBp nPAX)) (pZB 6 (pZB 5 (pZL (pZQ nPY)) (pZL nPAc)) (pZB 7 nPv (pZB 8 nPAf (pZL (pZQ (pZA nPL (pZC (2) 23)))))))) (pZB 13 (pZB 11 (pZB 10 (pZL nPBA) (pZL (pZQ (pZA nPAi (pZC (2) 19))))) (pZB 12 (pZL (pZQ (pZA (pZA nPO nP5) nPD))) nPBC)) (pZB 15 (pZB 14 (pZL (pZQ (pZA (pZA (pZA (pZA nPB nPb) nPh) nPs) nPU))) (pZL (pZQ (pZA nPAS nP2)))) (pZB 16 (pZL (pZO (pZQ (pZA (pZA nPp nPs) nPE)) (pZQ (pZA nPBH nPH)))) (pZB 17 nPz (pZL (pZQ (pZA (pZA nPX nPt) nPV)))))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 (pZL (pZQ (pZA (pZA (pZA nPS nPh) nPm) nPH))) (pZL (pZO (pZQ (pZA (pZA (pZA nPB nPAa) nPn) nPN)) (pZQ (pZA (pZA (pZA nPAK nPAa) nPN) nPD))))) (pZB 21 (pZL (pZQ (pZA (pZA (pZA (pZK 11) nPR) nPN) (pZC (4) 18)))) nPC4)) (pZB 24 (pZB 23 nPC5 (pZL (pZQ (pZA (pZA (pZA nPF nP4) nPh) nPH)))) (pZB 25 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPB nPR) nPh) nPH) (pZC (2) 22))) (pZQ (pZA (pZA (pZA (pZA nPR nP1) nPJ) nPH) (pZC (2) 22))))) (pZB 26 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZN (pZK 1001)) nPAd) nPA4) nPA5) (pZC (-418) 9)) (pZC (-764) 12)) (pZC (418) 21)) (pZC (-982) 22)))) nPAB)))) (pZB 31 (pZB 29 (pZB 28 (pZL (pZO (pZQ nP3) (pZQ (pZA (pZA (pZA nPBO nPQ) nP3) nPP)))) (pZL (pZQ (pZA (pZA nPB (pZC (-2) 16)) nPk)))) (pZB 30 (pZL (pZQ (pZA nPAU nPJ))) (pZL (pZQ nPC6)))) (pZB 33 (pZB 32 nPAD nPAF) (pZB 34 (pZL (pZO (pZQ nPi) (pZQ (pZA nPA nPU)))) (pZB 35 (pZL nPA3) nP7)))))
private def bKG:=tree85 WD (fun _=>(WS 14 3 0)) (fun i=>[(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 14 3)) (WS 14 3) 6 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (bKG 0x4cc1f368108917d21438bee17db09a4268be80028d9e0135f4658c1cd52c44b10734258096033400fc2681b400c014a0a6f2fa428717dc2fb613484d17d00051b3c026be8cb1839aa5889620e684b012c066801f84d0368018029414de4a246bef967fc50f1bee802c1407639833f839b0cffc39b167fc33fe73f867f0b0419fc01fa9c001ab392141f811882a0080b08073d7df0cff943c479f00b80b0501dbee4730cfe1cd867fe39b267fc33fee7f19fc58219fc01f5380072ca4c54792c628705f78becdcd00141b3f17d2658e1cd14b184b1873425809603340426807e6d000c51c909af410107480002ae7892fbd3584584584c8008a98027bf340e2647bc62445c26422c6f04504949c4fbccc100b494a894f2fbe4d7054015004cc0030e2d3b8183f84cc2fb0a842a104cc1500b382620a10efb15f44aa0018a395149f021208483641c01572512317dcb3f8a18df50040a021cc79f1cff4cfe19fce7c33e1260cf803f70000b49c8082fc08c4150040584039f7de0f8a0a1e11e7e80585018afb8873048e01cd833ff073614e60f8a0f8a32381238103e123854e6a03987282c3cf8a0a1e17de0bef00161406c1cc1238073633fe073614e60f8a0f8a52381238103e123894e740680e4c537a08083a4000157203e20f080602cef8917dcb53000aa44c54ae895b94050d12b7285a800a39c605af2fb96a600154898a95d12b7280a1a256e50b50014738c0b5e407c41e100c059d8127c5f7c9ae55480060aa762602a9c266095f0998cae69585a835484ae69589140031472222bc80f883c20180b3be2fbe4d72aa40030553b130154e13304af84cc65734ac2d41aa425734ac48a0018a391115e407c41e100c059c93ebef96b980c154ec9833304af899892bdcac0b52895ee5628a0018938e0e5e407c41e100c059df5f7cb5cc060aa764c1998257c4cc495ee5605a944af72b145000c49c7072f203e20f080602ce35)
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .zero n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*1+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*1-154*0-783*0+21*0 := by
 by_contra! bad
 have f0 : 0 <= n.leading := by
  have aux:=pr.leading_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= 1+n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= 1+n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= n.effectivePole := by
  have aux:=pr.effective_pole_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= (-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.effective_pole_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : (0 <= (-n.finalSource) \/ 0 <= 1+(-n.finalSource)) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= 2+n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= 1+n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2) := by
  have aux:=pr.middle_plane;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : 0 <= n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator) := by
  have aux:=pr.S_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : (0 <= 1+(2)*n.firstDirection+(-((n.effectivePole+1)/2))+n.leading \/ 0 <= 1+n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder)) := by
  have aux:=pr.polar_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : 0 <= 11+n.finalSource+n.leading+(4)*n.resultantDirection := by
  have aux:=pr.zero_resultant rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= (-2)*(n.secondNumerator/2)+n.secondNumerator := by
  clear * - dg;omega
 have f22 : 0 <= (2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * - dg;omega
 have f23 : 0 <= 3+(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator) := by
  clear * - sr;omega
 have f24 : (0 <= 1+n.finalSource+n.firstDirection+(-n.secondNumerator)+(2)*n.terminalDenominator \/ 0 <= n.finalSource+(-n.firstDirection)+(-n.leading)+(-n.secondNumerator)+(2)*n.terminalDenominator) := by
  clear * - cs;omega
 have f25 : 0 <= (-1001)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator := by
  clear * - bad;omega
 have f26 : 0 <= (-n.effectivePole)+(2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f27 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) \/ 0 <= (-1)+(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))+n.wronskianOrder) := by
  clear * -;omega
 have f28 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)) := by
  clear * -;omega
 have f29 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f30 : 0 <= 3+(4)*(n.secondNumerator/4)+(-n.secondNumerator) := by
  clear * -;omega
 have f31 : (0 <= (-1)+(-(n.secondNumerator/4)) \/ 0 <= (n.secondNumerator/4)) := by
  clear * -;omega
 have f32 : (0 <= (-1)+(-(n.leading/2)) \/ 0 <= (n.leading/2)) := by
  clear * -;omega
 have f33 : (0 <= (-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) \/ 0 <= (-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) := by
  clear * -;omega
 have f34 : (0 <= 1+(-(n.secondNumerator/2)) \/ 0 <= (-2)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f35 : (0 <= (-(n.secondNumerator/4)) \/ 0 <= (-1)+(n.secondNumerator/4)) := by
  clear * -;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstDenominator))) (.branch 10 (.leaf n.firstDirection) (.branch 11 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (n.secondNumerator/4)) (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.leaf n.leading))) (.branch 16 (.leaf n.middle) (.branch 17 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))))) (.branch 21 (.branch 19 (.leaf n.resultantDirection) (.branch 20 (.leaf n.secondCoefficient) (.leaf n.secondDenominator))) (.branch 22 (.leaf n.secondNumerator) (.branch 23 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
end Sm741zero
namespace Sm741one
open ugQ
private def tbl:=pZB 20 (pZB 10 (pZB 5 (pZB 2 (pZB 1 nPAH (pZL (pZQ (pZA nPB nPR)))) (pZB 3 (pZL (pZQ nPN)) (pZB 4 nPv nP9))) (pZB 7 (pZB 6 (pZL (pZO nPAY (pZQ nPAt))) (pZL (pZQ (pZA (pZA nPI (pZD 6)) (pZC (2) 13))))) (pZB 8 (pZL (pZQ (pZA nPAS nPo))) (pZB 9 (pZL (pZQ (pZA (pZA (pZA nPX nPO) nPr) nPN))) (pZL (pZQ (pZA (pZA (pZA nPp nPc) nPY) nPJ))))))) (pZB 15 (pZB 12 (pZB 11 (pZL nPC7) nPz) (pZB 13 (pZL (pZQ (pZA (pZA nPX nPn) nPG))) (pZB 14 (pZL (pZQ (pZA (pZA (pZA nPS nPY) nP6) nPJ))) (pZL (pZQ (pZA (pZA (pZA (pZK 10) nPI) nPg) (pZC (4) 12))))))) (pZB 17 (pZB 16 (pZL (pZQ (pZA (pZC (-2) 9) nPN))) (pZL (pZQ (pZA nPAa nPJ)))) (pZB 18 (pZL (pZQ (pZA (pZA (pZA nPM nP4) nPY) nPJ))) (pZB 19 (pZL (pZQ (pZA nPI nPA6))) (pZL (pZO (pZQ (pZA nPC8 nPA6)) (pZQ (pZA (pZA (pZA (pZA nPI nPr) nPw) nPJ) nPA6))))))))) (pZB 30 (pZB 25 (pZB 22 (pZB 21 (pZL (pZO (pZQ (pZA nPC8 nPA6)) (pZQ (pZA (pZA (pZA (pZA (pZK 7) nPAO) (pZC (5) 8)) nPJ) (pZC (8) 15))))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZN (pZK 847)) nPAd) nPA4) (pZC (-254) 5)) (pZC (-418) 8)) (pZC (-764) 10)) (pZC (418) 14)) (pZC (-982) 15))))) (pZB 23 (pZL (pZQ (pZA nPAU nPw))) (pZB 24 (pZL (pZQ (pZA (pZA nPF (pZC (4) 10)) nPJ))) (pZL nPBR)))) (pZB 27 (pZB 26 nPAF (pZL (pZO nPAP nPBQ))) (pZB 28 (pZL nPC9) (pZB 29 (pZL nPBo) nPAZ)))) (pZB 35 (pZB 32 (pZB 31 (pZL nPAy) (pZL (pZO (pZQ (pZA nPf nPc)) (pZQ (pZA nPM nPO))))) (pZB 33 (pZL (pZO (pZQ nPQ) (pZQ nPBj))) (pZB 34 (pZL (pZO (pZQ (pZA (pZA nPC nPh) nPAJ)) (pZQ (pZA (pZA nPB nP1) nP5)))) (pZL nPDA)))) (pZB 38 (pZB 36 (pZL nPDB) (pZB 37 (pZL (pZO (pZQ (pZA nPa nPc)) (pZQ (pZA nPF nPO)))) (pZL nPA3))) (pZB 39 (pZL nPBf) (pZB 40 (pZL (pZO (pZQ (pZA nPC nPL)) (pZQ nPAK))) (pZL (pZO (pZQ (pZA nPB nPQ)) (pZQ (pZA nPC nPG)))))))))
private def bKH:=tree85 WD (fun _=>(WS 14 3 0)) (fun i=>[(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 14 3)) (WS 14 3) 6 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (bKH 0x50c19346ce1f0aa27650d62fb40023f40991d94aa421200a01c5050f78985409037f6ecc9335dc7585f74004e9bb26fe9bfa37f0df83a0028e71c1a3e14ea023cc084163ce72878c0a07a80cc03cd011e6fcc000312b14183e211e6b1e7850c60101540552139972c92a9000c5244854f987e8551cae2a91eae1ad800c4c0aa010e028071213bc84192c76c0d5cfac30007e0a600d5c0049d624267d0456da3cf7287cc0b07aa0cc4011051e713981cd879b5494001aa48c0dde5c1851e00950706800104b100c3d04241720780abc8a7d98a49934f8fdc8d62fb40013f5bf6a9f54f808e7e8014038d0d1e43bd80550b0434001049100b3e0481bfb766499aee3ac2fba00274dd937f4dfd1bf86fc1d0014738e0d1f0a24798479b9e59804019f8221095a023cd0ea2221000c024505ef951377d842e2546a0002a0531980ab810e024e71413be64e3f4342f8b1a18f5493306b6004684087014038909df40ec85541cae0aa4e358c0011fa01300aa400501624297b80920f83e019ba1a20040244832f221408446ce1b46e6be60603d52ab0368890821c30eb016848c0cde82120b903c055e345d8020ea71200028d21c1678a12bad617dd001552662257d5812bc0147389091e2575ac2fba002aa4cc44afab02578028e712123f8819000812140c7a674f053e1a104c88cd8d62fb400008feaa6853d40ec6f51014038b0b9f021448c2f86fbc03fd7980c30c18f13a02fbc5f2a9531e002d271617be3c0479f1438c0503d40f54240ab47846dc9ea8006a92282e7998e2a9e2216d25ea1b30101542600154e027c96925880c51c5866f410905c81e02ae5c20c800aa1644001049100b3f50030400816100d78a33f97ab10d60bec80009ea17182f5647621ea0016048a0b5e67f2f5621ac17d900013d42e305eac8ec43d4002c091416be05030c00816100d78a3582fb900055484a81317d85014848707de6b05f72000aa90950262fb0a029090e0fbd03641a20800ab8aa704371dd74040aa09503008fb787db1f623ed9fb080c49c6066f40c905880002ae40604171008059c530bee3a80002a912560266ceca6a00146488089e40604171008059d85f71d4000154892b0133676535000a3244044f203020b880402ce55)
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .one n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*1+1<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*1-154*1-783*0+21*0 := by
 by_contra! bad
 have f0 : 0 <= n.leading := by
  have aux:=pr.leading_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= 1+n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : (0 <= (-n.finalSource) \/ 0 <= 1+(-n.finalSource)) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : 0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator) := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : 0 <= n.determinant+(-2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator) := by
  have aux:=pr.S_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= 10+n.finalSource+n.leading+(4)*n.resultantDirection := by
  have aux:=pr.one_resultant rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : 0 <= (-2)*(n.secondNumerator/2)+n.secondNumerator := by
  clear * - dg;omega
 have f16 : 0 <= (2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * - dg;omega
 have f17 : 0 <= 2+(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator) := by
  clear * - sr;omega
 have f18 : 0 <= n.finalSource+(2)*n.terminalDenominator := by
  clear * - rn;omega
 have f19 : (0 <= 1+n.finalSource+n.firstDirection+(-n.secondNumerator)+(2)*n.terminalDenominator \/ 0 <= n.finalSource+(-n.firstDirection)+(-n.leading)+(-n.secondNumerator)+(2)*n.terminalDenominator) := by
  clear * - cs;omega
 have f20 : (0 <= 1+n.finalSource+n.firstDirection+(-n.secondNumerator)+(2)*n.terminalDenominator \/ 0 <= 7+(2)*n.finalSource+(5)*n.firstDirection+(-n.secondNumerator)+(8)*n.terminalDenominator) := by
  clear * - cs;omega
 have f21 : 0 <= (-847)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator := by
  clear * - bad;omega
 have f22 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f23 : 0 <= 3+(4)*(n.secondNumerator/4)+(-n.secondNumerator) := by
  clear * -;omega
 have f24 : (0 <= (-1)+(-(n.secondNumerator/4)) \/ 0 <= (n.secondNumerator/4)) := by
  clear * -;omega
 have f25 : (0 <= (-1)+(-(n.leading/2)) \/ 0 <= (n.leading/2)) := by
  clear * -;omega
 have f26 : (0 <= (-n.secondNumerator) \/ 0 <= (-1)+n.secondNumerator) := by
  clear * -;omega
 have f27 : (0 <= (-(n.secondNumerator/2)) \/ 0 <= (-1)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f28 : (0 <= (-1)+(-n.secondCoefficient) \/ 0 <= n.secondCoefficient) := by
  clear * -;omega
 have f29 : (0 <= (-n.crossPolynomial) \/ 0 <= (-1)+n.crossPolynomial) := by
  clear * -;omega
 have f30 : (0 <= (-n.determinantRoot) \/ 0 <= (-1)+n.determinantRoot) := by
  clear * -;omega
 have f31 : (0 <= (-3)+(-n.firstCompanion) \/ 0 <= 2+n.firstCompanion) := by
  clear * -;omega
 have f32 : (0 <= (-n.terminalDenominator) \/ 0 <= (-1)+n.terminalDenominator) := by
  clear * -;omega
 have f33 : (0 <= (-2)+(n.secondNumerator/2)+(-2)*(n.secondNumerator/4) \/ 0 <= 1+(-(n.secondNumerator/2))+(2)*(n.secondNumerator/4)) := by
  clear * -;omega
 have f34 : (0 <= (-(n.secondNumerator/4)) \/ 0 <= (-1)+(n.secondNumerator/4)) := by
  clear * -;omega
 have f35 : (0 <= 6+(-n.determinant) \/ 0 <= (-7)+n.determinant) := by
  clear * -;omega
 have f36 : (0 <= (-4)+(-n.firstCompanion) \/ 0 <= 3+n.firstCompanion) := by
  clear * -;omega
 have f37 : (0 <= 1+(-n.leading) \/ 0 <= (-2)+n.leading) := by
  clear * -;omega
 have f38 : (0 <= (-3)+(-n.firstDirection) \/ 0 <= 2+n.firstDirection) := by
  clear * -;omega
 have f39 : (0 <= (-2)+(-n.finalSource) \/ 0 <= 1+n.finalSource) := by
  clear * -;omega
 have f40 : (0 <= 1+(-n.terminalDenominator) \/ 0 <= (-2)+n.terminalDenominator) := by
  clear * -;omega
 exact cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (n.leading/2)) (.leaf n.crossOrder)) (.branch 3 (.leaf n.crossPolynomial) (.leaf n.determinant))) (.branch 6 (.branch 5 (.leaf n.determinantRoot) (.leaf n.finalSource)) (.branch 7 (.leaf n.firstCoefficient) (.leaf n.firstCompanion)))) (.branch 12 (.branch 10 (.branch 9 (.leaf n.firstDirection) (.leaf (n.secondNumerator/2))) (.branch 11 (.leaf (n.secondNumerator/4)) (.leaf n.leading))) (.branch 14 (.branch 13 (.leaf n.resultantDirection) (.leaf n.secondCoefficient)) (.branch 15 (.leaf n.secondNumerator) (.leaf n.terminalDenominator))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨f38,⟨f39,f40⟩⟩⟩⟩⟩⟩
end Sm741one
namespace Sm741three
open ugQ
private def tbl:=pZB 16 (pZB 8 (pZB 4 nPCF (pZB 6 nPCG (pZB 7 (pZL (pZO (pZP (pZQ nPI) nPAY) (pZP (pZQ nPBe) (pZQ nPAt)))) nPCH))) (pZB 12 nPCI nPCJ)) (pZB 24 (pZB 20 (pZB 18 nPCK (pZB 19 (pZL nPCL) (pZL nPBU))) (pZB 22 (pZB 21 (pZL (pZQ nPBg)) (pZL (pZQ nPBh))) (pZB 23 (pZL (pZQ nPCM)) (pZL (pZQ nPCN))))) (pZB 28 (pZB 26 (pZB 25 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZK 782) nPAd) (pZC (-154) 3)) (pZC (-254) 5)) (pZC (-418) 9)) (pZC (-764) 11)) (pZC (418) 19)) (pZC (-982) 21)))) nPCO) (pZB 27 (pZL (pZQ (pZA (pZA nPF (pZC (4) 11)) nPt))) (pZL nPCP))) (pZB 30 (pZB 29 (pZL nPDA) (pZL (pZO (pZQ (pZA nPF nPX)) (pZQ (pZA nPa nPp))))) (pZB 31 (pZL nPC9) (pZB 32 (pZL (pZO (pZQ (pZA nPF nPy)) (pZQ (pZA nPa nPS)))) nPAM)))))
private def bKI:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun _=>((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (WD 15 (bKI 0x1829b1474f1a19132efbb0d6400d3d4d2b5f5744cd686dea93d40ec93d5233b68680580c403f7c0851040d0040486041d54ddf7b358804da03ea3c29b439f57a99009ef567d40aaa7d49eaf805a4c3c3e748905f7db5c40627ab24c1aa0b24ea83331f57d99afabcbd5cbd5d2aae4acfd5f00624c4445723cfcdf78c3788138932dc9e018a41ccb0f818ccb7cafb8afb8f81accb7ca65bca65bd192fc047996fc020c312169d7df6d710189eac930d927541998fabeccd7d5e5eae5eae95570f56fd5f00624c40427c01980040183031db14775ec86c4024c5a86658d3ccd6ac665b9553155315ab5aa734cb666582ab066591bb3baa7201cc312145d22417df6d71018954c9304a02cc23541998fabeccd6a9e554e5eae6560aab32b44af9aa7c0189313135c8f3f37de30de204e24cb727806290732c3e06332df2bee2bee3e06b32df2996f2996f464bf011e65bf00830c485a75f7db5c40627ab24c3649d506663eafb335f5797ab97aba555c3d5bf57c0189310109f00660010060c0c714d8a3baf6436201262d4332c69e66b56332dcaa98aa98ad5ad539a65b332c1558332c8dd9dd53900e61890a2e9120befb6b880c4c2e498243db541998fabeccd70be585e5eae5920aab2c92308993ce17e00c498989ae479f9bef186f10271265b93c0314839961f031996f95f715f71f035996f94cb794cb7a325f808f32df804186242d3afbedae20313d59261b24ea83331f57d99afabcbd5cbd5d2aae1eadfabe00c4988084f803300080306063b64851dd7b21b1009316a199634f335ab1996e554c554c56ad6a9cd32d99960aac199646eceea9c80730c48517482fbedae20312a9926094059846a83331f57d99ad53caa9cbd5ccac1556656895f354f8031262626b91e7e6fbc61bc409c4996e4f00c520e6587c0c665be57dc57dc7c0d665be532de532de8c97e023ccb7e01061890b4ebefb35c40331307d53c2c55414cc7d5f533009ef573ea82aacfaa9eafc031461e20be00cc00200c1818e2b) (bKI 0xa6c31c142a99bef61ae400d826167f636cc4ccfab95532aa644ccaa99553354edeacb3f84002cff280dd53a0180315159d22495f37df6d71018954c9304a02cc23541998fabeccd7d5e554e5eae6560aab32b6f57c0189313131df402fbf62fbc6870816133fe2730d5a1e7e1e6c3703c6fb0df61e6c37d86fb0e207167fe2b81c8f42c6207401ca41416dd3786674f2e135c2018497753cc6970deaf172c2e58dcb0b961891c52ef13d5c89c58891d006a90485072fbdefbf3d7840e13d5c6b052b07d412b1c7d5f52b1d7d5f17abc5eaf2555e3d5f401a9410129fd5e6fbecd7100cc4c1f54f0b15505331f57d4cd7d5edeae7d505559f55bd5f00628c444674893d5e6fbedae20313d59260d505927541998fabeccc01fbd5cbd5d2aae4ac7d5f80624c444777d005f7c03fc40ec5f79a1c40b133fe4e63568f3f1e6c6e079bec6fb1e6c6fb1becd9ff95c0e8f42ec40f80728c505971378cceb123be5c4d7100c4977a799a5c6f57972c5cb372c5cb34bbc9eae89c5d123e01aa312131c5f7df57cdf7ef5e20713d5cd614ac3ea12b1cfabf4ac700fdeaf2f57a555f7abf806a4c404973d5e6fbedae20313d59261b24ea83331f57d99803f7ab97aba555c3d59f57e0189310115ca5f7db5c4063541260a955984e663eaf2aa72aa7333155395539aa792a997ab952a8400952aaaa0d01dd53d00c498b8bae9120befb6b880c4aa649825016611aa0ccc7d5f666b54f2aa72f5732b0555995a257cd53e00c498989ae2fbe45f79a1c40b133fe4e63568f3f1e6c6e079bec6fb1e6c6fb1bec7103967fe5703a3d0a023e207803946282cbafbedae20313d59261b24ea83331f57d99afabcbd5cbd5d2aae1eadfabe00c4988084f8033000803060638c6c52fbedae2031aa093054aacc27331f57955395539998aa9caa9cd53c954cbd5ca9542004a955550680eea9e80624c5c5d748905f7db5c406261724c121edaa0ccc7d5f666b85f2c2f2f572c9055596491844c9e70bf00624c4c4d77d00befd8bef1a1c20584cff89cc356879f879b0dc0f1bec37d879b0df61bec3881c59ff8ae0723d0b1881d007290505b74de199d3cb84d70806125dd4f31a5c37abc5cb0b96372c2e58624714bbc4f57227162247401aa412141cbef7befcf5e10384f571ac14ac1f504ac71f57d4ac75f57c5eaf17abc95578f57d006a50404a75f7db5c40627ab24c3649d506663eafb335f5797ab97aba555c3d5bf57c0189310109f00660010060c0c728ea6697d21ac8012341abb206c03ff565a1968644c96865a19a124d097aa55d83b255da1a06f2ba1280580c585672a9dbe89ac4026d01f51e14da1cfabd4c804f7ab3ea05553ea4f57b7d00169310105db24482fbedae20312a9926094059846a83331f57d99ad53caa9cbd5ccac1556656895f354f8031262626b8bef917de687102c4cff9398d5a3cfc79b1b81e6fb1bec79b1bec6fb1c40e59ff95c0e8f42808f881e00e518a0b2ebefb35c40331307d53c2c55414cc7d5f533009ef573ea82aacfaa9eafc031461e20bfabe554f235c4018e7f109873214998bd5e6a98d531266354c6a98d2ae59ff3eaca00267f3a55e00d598a0aae39))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .three n)
 (dg:n.secondNumerator%2=0) (sr:4*1-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*1+21*0 := by
 by_contra! bad
 have f0 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.effectivePole := by
  have aux:=pr.effective_pole_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : ((0 <= n.initialSource /\ 0 <= (-n.initialSource)) \/ (0 <= (-1)+n.initialSource /\ 0 <= 1+(-n.initialSource))) := by
  have aux:=pr.first_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : ((0 <= n.finalSource /\ 0 <= (-n.finalSource)) \/ (0 <= (-1)+n.finalSource /\ 0 <= 1+(-n.finalSource))) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= (2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle) := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : 0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder) := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : (0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)) := by
  have aux:=pr.polar_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator) := by
  have aux:=pr.S_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : (0 <= n.finalSource+(4)*n.firstDirection+n.leading+(-4)*n.secondNumerator \/ (0 <= (-1)+(4)*n.effectivePole+n.finalSource+(4)*n.firstDirection+(-4)*n.secondNumerator \/ 0 <= (2)*n.effectivePole+n.finalSource+(4)*n.firstDirection+n.leading+(-n.middle)+(-4)*n.secondNumerator)) := by
  have aux:=pr.quartic_limit;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : 0 <= (-1)+n.leading := by
  have aux:=pr.three_leading rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : 0 <= 1+(-n.leading) := by
  have aux:=pr.three_leading rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= (-2)+n.middle := by
  have aux:=pr.three_middle rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : 0 <= (-18)+n.finalSource+n.leading+(4)*n.resultantDirection := by
  have aux:=pr.three_resultant rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : 0 <= (-4)+(-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.three_effective_pole_cap rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : 0 <= 782+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator := by
  clear * - bad;omega
 have f25 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f26 : 0 <= 3+(4)*(n.secondNumerator/4)+(-n.secondNumerator) := by
  clear * -;omega
 have f27 : (0 <= (-1)+(-(n.secondNumerator/4)) \/ 0 <= (n.secondNumerator/4)) := by
  clear * -;omega
 have f28 : (0 <= (-n.firstNumerator) \/ 0 <= (-1)+n.firstNumerator) := by
  clear * -;omega
 have f29 : (0 <= 3+(-n.determinant) \/ 0 <= (-4)+n.determinant) := by
  clear * -;omega
 have f30 : (0 <= (-n.firstDirection) \/ 0 <= (-1)+n.firstDirection) := by
  clear * -;omega
 have f31 : (0 <= 3+(-n.determinantRoot) \/ 0 <= (-4)+n.determinantRoot) := by
  clear * -;omega
 have f32 : (0 <= (-(n.secondNumerator/4)) \/ 0 <= (-1)+(n.secondNumerator/4)) := by
  clear * -;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (n.leading/2)) (.leaf n.crossPolynomial)) (.branch 3 (.leaf n.determinant) (.branch 4 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 8 (.branch 6 (.leaf n.finalSource) (.branch 7 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 9 (.leaf n.firstDenominator) (.branch 10 (.leaf n.firstDirection) (.leaf n.firstNumerator))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (n.secondNumerator/4)) (.branch 13 (.leaf n.initialSource) (.leaf n.leading))) (.branch 15 (.leaf n.middle) (.branch 16 (.leaf n.polarOrder) (.leaf n.resultantDirection)))) (.branch 20 (.branch 18 (.leaf n.secondCoefficient) (.branch 19 (.leaf n.secondDenominator) (.leaf n.secondNumerator))) (.branch 21 (.leaf n.shiftedRoot) (.branch 22 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩
end Sm741three
namespace Sm741high
open ugQ
private def tbl:=pZB 39 (pZB 19 (pZB 9 (pZB 4 (pZB 2 (pZB 1 nPA8 nPAb) (pZB 3 nPAH (pZL nPAc))) (pZB 6 (pZB 5 nP8 nPAE) nPCd)) (pZB 14 (pZB 11 (pZB 10 nPA9 (pZL nPCS)) (pZB 12 (pZL nPCT) (pZB 13 nPBt nPBu))) (pZB 16 (pZB 15 (pZL nPDC) nPCU) (pZB 17 nPCV (pZB 18 (pZL nPCW) nPCB))))) (pZB 29 (pZB 24 (pZB 21 (pZB 20 nPBY nPCX) (pZB 22 nPCY (pZB 23 (pZL nPC7) nPz))) (pZB 26 (pZB 25 (pZL (pZQ (pZA (pZA nPAJ nPQ) nPU))) (pZL (pZQ (pZA nPBJ nPi)))) (pZB 27 (pZL (pZO (pZQ (pZA nPe nPU)) (pZQ (pZA nPU nPD)))) (pZB 28 (pZL (pZO (pZQ (pZA nPe nPP)) (pZQ (pZA nPi nPP)))) nPCZ)))) (pZB 34 (pZB 31 (pZB 30 (pZL (pZQ (pZA (pZA nPc (pZC (-2) 8)) nPK))) (pZL (pZQ nPCa))) (pZB 32 (pZL (pZQ (pZA (pZA nPp nPZ) nPx))) (pZB 33 (pZL (pZQ (pZA (pZA nPe (pZC (2) 24)) nP0))) (pZL (pZQ (pZA (pZA (pZV 4) (pZC (-2) 24)) nPu)))))) (pZB 36 (pZB 35 (pZL (pZQ (pZA (pZA (pZA nPy nPs) nPk) nPT))) (pZL (pZQ (pZA (pZA (pZA nPS nPj) nP3) nPE)))) (pZB 37 (pZL nPCb) (pZB 38 (pZL (pZQ nPQ)) (pZL (pZQ (pZA (pZC (-2) 12) nPT))))))))) (pZB 58 (pZB 48 (pZB 43 (pZB 41 (pZB 40 (pZL (pZQ (pZA (pZC (2) 12) nPE))) (pZL (pZQ (pZA nPBn nPE)))) (pZB 42 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPDD nPA5) (pZC (-418) 10)) (pZC (-764) 13)) (pZC (418) 20)) (pZC (-982) 24)))) (pZL nPDE))) (pZB 45 (pZB 44 (pZL (pZO (pZQ nPH) (pZQ (pZA (pZA nPAO nPH) nPd)))) nPAC) (pZB 46 (pZL (pZQ (pZA (pZA nPF (pZC (4) 13)) nPE))) (pZB 47 nPAF (pZL nPBo))))) (pZB 53 (pZB 50 (pZB 49 (pZL nPAq) (pZL nPDF)) (pZB 51 (pZL nPAy) (pZB 52 nP7 nPAZ))) (pZB 55 (pZB 54 (pZL nPCD) (pZL nPBl)) (pZB 56 (pZL nPBR) (pZB 57 (pZL nPDG) nPAN))))) (pZB 68 (pZB 63 (pZB 60 (pZB 59 (pZL (pZO (pZQ (pZA nPB nP3)) (pZQ (pZA nPC nPk)))) (pZL nPC3)) (pZB 61 (pZL (pZO (pZQ (pZA (pZK 12) nPK)) (pZQ (pZA (pZN (pZK 13)) nPV)))) (pZB 62 (pZL (pZO (pZQ (pZA (pZK 4) nPJ)) (pZQ (pZA nPA7 nPN)))) (pZL (pZO (pZQ (pZA (pZK 4) nPE)) (pZQ (pZA nPA7 nPT))))))) (pZB 65 (pZB 64 (pZL nPDB) (pZL (pZO (pZQ (pZA nPF nPd)) (pZQ (pZA nPa nPW))))) (pZB 66 (pZL (pZO (pZQ (pZA nPB nPx)) (pZQ (pZA nPC nPl)))) (pZB 67 (pZL (pZO (pZQ (pZA nPa nPD)) (pZQ (pZA nPF nPP)))) (pZL (pZO (pZQ (pZA (pZK 10) nPy)) (pZQ (pZA (pZN (pZK 11)) nPS)))))))) (pZB 73 (pZB 70 (pZB 69 (pZL (pZO (pZQ (pZA (pZK 7) nPE)) (pZQ (pZA (pZN (pZK 8)) nPT)))) (pZL (pZO (pZQ (pZA (pZK 4) nPe)) (pZQ (pZA nPA7 (pZV 4)))))) (pZB 71 (pZL nPDH) (pZB 72 (pZL (pZO (pZQ (pZA (pZK 10) nPL)) (pZQ (pZA (pZN (pZK 11)) nPI)))) (pZL (pZO (pZQ (pZA (pZK 5) nPJ)) (pZQ (pZA (pZN (pZK 6)) nPN))))))) (pZB 75 (pZB 74 (pZL (pZO (pZQ (pZA nPM nPx)) (pZQ (pZA nPf nPl)))) (pZL (pZO (pZQ (pZA (pZN (pZK 14)) nPr)) (pZQ (pZA (pZK 13) nPY))))) (pZB 76 (pZL (pZO (pZQ (pZA (pZK 10) nPE)) (pZQ (pZA (pZN (pZK 11)) nPT)))) (pZB 77 (pZL (pZO (pZQ (pZA (pZK 7) nPd)) (pZQ (pZA (pZN (pZK 8)) nPW)))) (pZL (pZO (pZQ (pZA (pZA nPF nPw) nPm)) (pZQ (pZA (pZA nPa nPg) nPZ))))))))))
private def bKJ:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (WD 43 (bKJ 0xb8bc68c09905f786b9550402099009feae6a8caa71404550ff68a0314c202d271c1d5d22b6090400816100dbaed17de06be00181334aa62a9efabb5530aa7154c2a9aa5545524fdc8aa015434ab1a8480c01c989d748605011bef16b96a8300853265333d5cea8d55395011aa1ea89501c016940e0eef5b04820040b0806dceeb886c85410102b329940997b32d91506650994ca944a0c0a864f5c4a0e1282406a8e4448b902f10b4403016f41710b0800028e0f) (WD 46 (WS 13 3 0x41710b0800) (WD 36 (bKJ 0x68bcbefc35f22a8201c13397fd07fdefabe4aa0ffd0ffa954c3fe93b3e0aa0bfe1fde2aa473183b3f15332035672a2cdc817885a20180b7af3bae21b40102d52aa40aa7b32dbaa42a9008e941c27ad9520941c27ac80d51c70817205e216880602de07) (WD 48 (jI 132484 0xad8241) (WD 47 (WS 14 3 0x205e2168806) (WD 26 (bKJ 0x6c449ab8df7c5af2ad41b542019c6d0242cf579ad41b543a1846d1daa35abadaa136c6b506d51ad41b54f19f536d0031482e305f16c63ce2a1951d0c761009027b2e0668e86a90d5258ec69cb5aa42368d1d0c7634743549d8b6636a8062905458b9126ae37df1d796d412d5880ce6d04859eaf3b504b5626d09b465ab35aba96ac5b63b504b5676a096ade33eadb400c4a0b8c1718b631e7150ca8e863b0804813d970334743549e3b1a72d6a908da347431d8d1d0d52762d98daa018a414156e07) (WD 49 (jI 1479693 0xaa0680c6fbc5ae900853265333d5cea8d553baa1ea87a03e) (WD 50 (jI 263435 0x1840a902a8d31460c7a4) (WD 51 (jI 1479698 0xd0f14c8e2ec57dc4d69000da1cf42053fc7ab7d087429d087425577bd09d5ddf424) (WD 17 (bKJ 0xd0dc6deaad537aa66d61be3800530ccecf56b2a5952ca965432ab955caa65400290822205efab86df0d9eb097d7001fc62679ead71af1971871af1af1a8051d03c38bb91b3e3f420e32a642452fbc057d740143b3beae9209202645ead3d587abaf575eae24000b41c88897828a8c9296989a17d80f76bc2fb1a10133000cd7d08d57d5e68415f417d14cc78b15f46f2e68404cc149a58b67d53bcbd018a39616ae809cb01160040d0a085c480619ff039cd782fb1a54200c0999bb357abcd2a0a0254049eaf5404a9512800f562a55808f404006ace4c57b8a039c80706bed7c37dc6550601c299cbff4054ceaa994aa0ffe87fea6a987fe9caa0dff15548554809780e5a098b775d3c0d721caedc82523a83c84a5666f9000813920a2e9cbc3338f29bbd7dfab5e29a018061a72e3272c0599ab4314d00c9cb093969d0c1272ce6807390ad082d0a40354a282f5caa67f56fbef51ae902d0cc7ec24fc050541c24b91815e66e4011d390c52be80201c683b767f0f5697de86b91ea07aa00041a199d95f5627a81ea93d515521eac9ea91ea07aa27a81ead3d50016049515aeffbcafbf9900ef201cdaf94aa0c03853397fe80a99e3d5f32a83ffa1ffa9aa61ffa72a837fc55521552025e03968282f5c91ca02024c08164018562016bfc6f2e3e2e185ac0a006b0ad382b381c2a0a900412888597366a1c61246099abee06bc00284893b37d5a7aa82427aa9ea87ab5ead7ab0240016039110eed8dd0b8b800040b0806ddc1c9d1da0a323a4afb80ef3300bfaf02fb9f5080cefa046b1334c5b9f50df42fa33312579be8d01cfa8570258b64f56e80f40624e585bb8c4045eaf99a2887a80202448317109b2e47015933006da1802e35c17d30988014b91ac351334a13b0985095425355f50950994261424023686684801ab29618af426984dad326e84b3582be1c00194247a100a7e64c866874e841d093a107428e84fd0880312a24275c5f6c4c82fbc05735c954100535702652a9e55442646a937fd95507fe15539aa4dff740628e484cbe7f861342bee9be2ca1c25f67021ef807711426973fc25f69be06f8384d2df037c8df1f7c200b42898a377630407719921ae4520ba414592ed006039008aef109cfb554c06fd702fb29813200277c07677d5c25cabe0be199138b59fe2f2ca604c8a603d5dbcba02d072c2a5e1a223a424a53d40c94c14fcaa6b6b837d1c020a6455f0057555f495f02be1e561af915f1ebe10062544048bcb4c4d17dc11ffd5f3af057dc6be06fa080c17172df40aeb47ab9d7c1df41be877d1efa3af81be86be0efaa00b4a8a0b17404e5808b0020685042eb0702def0701144e5104a5338c000c291c115d08308ff00aa4126144f1000814301cb98163a5020700202c30257424111c854028e7199494c0997686535c0be878c08024764af571e301ea8bd501321aef97aa2e305c603d546861f540031492a2c5d867a156f502446874a146150b15e90010144425bc4494c33fc0a735c17d17a83d5000434337655eae5ea0f54bd51aa41eaebd527a83d517a83d500afea800c51ca8b178a8c423111084c028f8528d5ae5180508748112858af480080a2011de4404951820050c454c5001018281bbbd3670e8028cc77dead6480105842331b431e813b21b436ec8ba0b00a428707777c7e80827ab9ea9cf7de95535b5c5aa02aa610082991bf68550d5535d505aa26aa64016950f10ef0362d91822ca0040b1009de10eb7f2843bcaa35f90010142c1abe7e3d597d80ae35c000718cecbeaa7a93d473f0f527a83d55eaaf547a800a01c888375534afb873fe66b240009305aa0094ac7ab3d501aa135406a88d505a554d504016951011aec28498f00500890244289080080a1a0f5e14582c00816100dbac6e0f710f204511ca07882538de900040a4804b723b2488bec0d7000851df553435a14d08686b42c912d0d014038e0d6e5f) (jI 1881110 0xa03eb201c57df8b5f295418070a671a80f1ffa02a678f57ccaa0ffe87fea6a987fe8e40399541bfe2aa90aa94c8078)))))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .high n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*0+21*0 := by
 by_contra! bad
 have f0 : 0 <= n.leading := by
  have aux:=pr.leading_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= n.firstNumerator := by
  have aux:=pr.first_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= n.effectivePole := by
  have aux:=pr.effective_pole_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : 0 <= (-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.effective_pole_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : 0 <= (-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= (-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : 0 <= (max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss) := by
  have aux:=pr.shift_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : 0 <= n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot) := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : 0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator) := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : 0 <= n.determinant+(-2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : 0 <= (-2)*n.firstDirection+(-n.leading)+n.polarOrder := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f25 : 0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder) := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f26 : (0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)) := by
  have aux:=pr.polar_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f27 : (0 <= (-n.determinantRoot)+n.shiftedRoot \/ 0 <= (-n.polarOrder)+n.shiftedRoot) := by
  have aux:=pr.shift_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f28 : 0 <= n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss := by
  have aux:=pr.loss;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f29 : 0 <= (-n.firstCoefficient)+(-2)*n.firstCompanion+(-n.shiftedLoss) := by
  have aux:=pr.loss;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f30 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f31 : 0 <= n.crossPolynomial+n.secondCoefficient+(-n.terminalDenominator) := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f32 : 0 <= (-n.determinantRoot)+(2)*n.terminalDenominator+n.terminalVOrder := by
  have aux:=pr.V_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f33 : 0 <= n.determinantRoot+(-2)*n.terminalDenominator+(-n.terminalVOrder) := by
  have aux:=pr.V_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f34 : 0 <= (-n.determinant)+(-n.firstDirection)+n.resultantDirection+n.secondNumerator := by
  have aux:=pr.S_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f35 : 0 <= n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator) := by
  have aux:=pr.S_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f36 : (0 <= (-n.secondNumerator) \/ (0 <= 1+(-n.finalSource) /\ 0 <= (-1)+n.finalSource)) := by
  have aux:=pr.originY1 rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f37 : 0 <= (-n.leading) := by
  have aux:=pr.high_leading rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f38 : 0 <= (-2)*(n.secondNumerator/2)+n.secondNumerator := by
  clear * - dg;omega
 have f39 : 0 <= (2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * - dg;omega
 have f40 : 0 <= (2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator) := by
  clear * - sr;omega
 have f41 : 0 <= (-1)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator := by
  clear * - bad;omega
 have f42 : 0 <= (-n.effectivePole)+(2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f43 : (0 <= (-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)) := by
  clear * -;omega
 have f44 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f45 : 0 <= 3+(4)*(n.secondNumerator/4)+(-n.secondNumerator) := by
  clear * -;omega
 have f46 : (0 <= (-1)+(-(n.leading/2)) \/ 0 <= (n.leading/2)) := by
  clear * -;omega
 have f47 : (0 <= (-1)+(-(n.secondNumerator/4)) \/ 0 <= (n.secondNumerator/4)) := by
  clear * -;omega
 have f48 : (0 <= (-1)+(-n.secondCoefficient) \/ 0 <= n.secondCoefficient) := by
  clear * -;omega
 have f49 : (0 <= (-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (-1)+(max 0 (2*n.effectivePole-n.wronskianOrder))) := by
  clear * -;omega
 have f50 : (0 <= (-n.determinantRoot) \/ 0 <= (-1)+n.determinantRoot) := by
  clear * -;omega
 have f51 : (0 <= (-(n.secondNumerator/2)) \/ 0 <= (-1)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f52 : (0 <= (-n.crossPolynomial) \/ 0 <= (-1)+n.crossPolynomial) := by
  clear * -;omega
 have f53 : (0 <= (-1)+(-n.polarOrder) \/ 0 <= n.polarOrder) := by
  clear * -;omega
 have f54 : (0 <= 1+(-n.firstCoefficient) \/ 0 <= (-2)+n.firstCoefficient) := by
  clear * -;omega
 have f55 : (0 <= (-1)+(-n.firstDirection) \/ 0 <= n.firstDirection) := by
  clear * -;omega
 have f56 : (0 <= (-n.secondCoefficient) \/ 0 <= (-1)+n.secondCoefficient) := by
  clear * -;omega
 have f57 : (0 <= (-(n.secondNumerator/4)) \/ 0 <= (-1)+(n.secondNumerator/4)) := by
  clear * -;omega
 have f58 : (0 <= 1+(-n.resultantDirection) \/ 0 <= (-2)+n.resultantDirection) := by
  clear * -;omega
 have f59 : (0 <= 1+(-n.terminalVOrder) \/ 0 <= (-2)+n.terminalVOrder) := by
  clear * -;omega
 have f60 : (0 <= 12+(-n.shiftedLoss) \/ 0 <= (-13)+n.shiftedLoss) := by
  clear * -;omega
 have f61 : (0 <= 4+(-((n.effectivePole+1)/2)) \/ 0 <= (-5)+((n.effectivePole+1)/2)) := by
  clear * -;omega
 have f62 : (0 <= 4+(-n.secondNumerator) \/ 0 <= (-5)+n.secondNumerator) := by
  clear * -;omega
 have f63 : (0 <= 6+(-n.determinant) \/ 0 <= (-7)+n.determinant) := by
  clear * -;omega
 have f64 : (0 <= 3+(-n.wronskianOrder) \/ 0 <= (-4)+n.wronskianOrder) := by
  clear * -;omega
 have f65 : (0 <= 1+(-n.terminalDenominator) \/ 0 <= (-2)+n.terminalDenominator) := by
  clear * -;omega
 have f66 : (0 <= (-4)+(-n.shiftedRoot) \/ 0 <= 3+n.shiftedRoot) := by
  clear * -;omega
 have f67 : (0 <= 10+(-n.determinant) \/ 0 <= (-11)+n.determinant) := by
  clear * -;omega
 have f68 : (0 <= 7+(-n.secondNumerator) \/ 0 <= (-8)+n.secondNumerator) := by
  clear * -;omega
 have f69 : (0 <= 4+(-n.determinantRoot) \/ 0 <= (-5)+n.determinantRoot) := by
  clear * -;omega
 have f70 : (0 <= 3+(-(n.secondNumerator/2)) \/ 0 <= (-4)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f71 : (0 <= 10+(-n.effectivePole) \/ 0 <= (-11)+n.effectivePole) := by
  clear * -;omega
 have f72 : (0 <= 5+(-((n.effectivePole+1)/2)) \/ 0 <= (-6)+((n.effectivePole+1)/2)) := by
  clear * -;omega
 have f73 : (0 <= 2+(-n.terminalDenominator) \/ 0 <= (-3)+n.terminalDenominator) := by
  clear * -;omega
 have f74 : (0 <= (-14)+(-n.firstCompanion) \/ 0 <= 13+n.firstCompanion) := by
  clear * -;omega
 have f75 : (0 <= 10+(-n.secondNumerator) \/ 0 <= (-11)+n.secondNumerator) := by
  clear * -;omega
 have f76 : (0 <= 7+(-n.wronskianOrder) \/ 0 <= (-8)+n.wronskianOrder) := by
  clear * -;omega
 have f77 : (0 <= 3+(-n.firstNumerator)+(-n.secondCoefficient) \/ 0 <= (-4)+n.firstNumerator+n.secondCoefficient) := by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (n.secondNumerator/4)) (.branch 15 (.leaf ((n.effectivePole+1)/2)) (.leaf n.leading))) (.branch 18 (.branch 17 (.leaf n.polarOrder) (.leaf n.resultantDirection)) (.branch 19 (.leaf n.secondCoefficient) (.leaf n.secondDenominator)))) (.branch 23 (.branch 21 (.leaf n.secondNumerator) (.branch 22 (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))) (.leaf n.shiftedLoss))) (.branch 25 (.branch 24 (.leaf n.shiftedRoot) (.leaf n.terminalDenominator)) (.branch 26 (.leaf n.terminalVOrder) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f34,f35⟩,⟨f36,⟨f37,f38⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f39,f40⟩,⟨f41,f42⟩⟩,⟨⟨f43,f44⟩,⟨f45,⟨f46,f47⟩⟩⟩⟩,⟨⟨⟨f48,f49⟩,⟨f50,⟨f51,f52⟩⟩⟩,⟨⟨f53,f54⟩,⟨f55,⟨f56,f57⟩⟩⟩⟩⟩,⟨⟨⟨⟨f58,f59⟩,⟨f60,⟨f61,f62⟩⟩⟩,⟨⟨f63,f64⟩,⟨f65,⟨f66,f67⟩⟩⟩⟩,⟨⟨⟨f68,f69⟩,⟨f70,⟨f71,f72⟩⟩⟩,⟨⟨f73,f74⟩,⟨f75,⟨f76,f77⟩⟩⟩⟩⟩⟩⟩
end Sm741high
namespace Sm741exception
open ugQ
private def tbl:=pZB 30 (pZB 15 (pZB 7 (pZB 3 (pZB 1 (pZL (pZQ nPk)) (pZB 2 nPAb nPAH)) (pZB 5 (pZB 4 nPAe nP8) (pZB 6 nPAI nPv))) (pZB 11 (pZB 9 (pZB 8 nP9 (pZL (pZQ (pZA nPL (pZC (2) 28))))) (pZB 10 (pZL (pZO (pZP (pZQ nPG) (pZQ nPQ)) (pZP (pZQ nPBj) (pZQ (pZA nPB nPQ))))) (pZL nPAu))) (pZB 13 (pZB 12 (pZL (pZQ (pZA (pZA (pZA (pZC (-2) 7) nPQ) nPU) nPk))) (pZL (pZQ (pZA (pZA (pZA (pZC (2) 7) nPG) nPi) nP3)))) (pZB 14 (pZL nPBr) (pZL nPBs))))) (pZB 22 (pZB 18 (pZB 16 (pZL (pZQ (pZA nPAj (pZV 28)))) (pZB 17 (pZL (pZQ (pZA nPAk (pZD 28)))) (pZL nPDC))) (pZB 20 (pZB 19 (pZL (pZQ (pZA nPl nPu))) (pZL (pZQ (pZA nPCj nPZ)))) (pZB 21 nPBw (pZL nPBx)))) (pZB 26 (pZB 24 (pZB 23 (pZL (pZQ (pZA nPAl nPd))) nPBy) (pZB 25 nPBz nPz)) (pZB 28 (pZB 27 (pZL (pZQ (pZA (pZA nPAJ nPi) nP2))) (pZL (pZO (pZQ (pZA nPe nPW)) (pZQ (pZA nPt nPW))))) (pZB 29 (pZL (pZQ (pZA nPA2 nP0))) (pZL (pZQ (pZA (pZA nPX nPH) nPAG)))))))) (pZB 45 (pZB 37 (pZB 33 (pZB 31 (pZL (pZQ (pZA nPA nPU))) (pZB 32 nPB5 (pZL (pZQ (pZA (pZC (2) 12) nPD))))) (pZB 35 (pZB 34 (pZL (pZQ (pZA nPBn nPD))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZN (pZK 22)) nPAd) nPA4) nPA5) (pZC (-418) 10)) (pZC (-764) 13)) (pZC (418) 23)) (pZC (-982) 27))))) (pZB 36 (pZL (pZQ (pZA nPAK (pZC (-2) 14)))) (pZL nPDE)))) (pZB 41 (pZB 39 (pZB 38 (pZL nPAc) (pZL (pZQ (pZA (pZA (pZA nPN nPk) nPT) (pZD 28))))) (pZB 40 (pZL (pZO (pZQ nPE) (pZQ (pZA (pZA (pZA nPJ nP3) nPE) (pZV 28))))) (pZL (pZO (pZQ nPx) (pZQ (pZA (pZA nPAO nPx) (pZD 28))))))) (pZB 43 (pZB 42 (pZL (pZQ (pZA (pZA nPB (pZC (-2) 18)) nPT))) (pZL (pZQ (pZA nPAU nPi)))) (pZB 44 (pZL (pZQ (pZA (pZA nPF (pZC (4) 13)) nPD))) (pZL nPBo))))) (pZB 52 (pZB 48 (pZB 46 (pZL nPCw) (pZB 47 nPAV (pZL nPDG))) (pZB 50 (pZB 49 (pZL nPDF) (pZL nPBm)) (pZB 51 (pZL nPCz) (pZL nPC1)))) (pZB 56 (pZB 54 (pZB 53 (pZL nPAr) nPAN) (pZB 55 (pZL (pZO (pZQ (pZA nPM nPL)) (pZQ (pZA nPf nPI)))) (pZL (pZO nPAg (pZQ nPBh))))) (pZB 58 (pZB 57 (pZL (pZO (pZQ (pZA nPB (pZD 28))) (pZQ (pZA nPC (pZV 28))))) (pZL nPA0)) (pZB 59 (pZL nPDH) (pZL (pZO (pZQ (pZA nPA nPH)) (pZQ nPq))))))))
private def bKK:=tree85 WD (fun _=>(WS 14 3 0)) (fun i=>[(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 13 4)].getD i (WS 14 3)) (WS 14 3) 6 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (WD 9 (bKK 0xa58a16b46a6caa717dfc502fea59356be1ffa15521ffa57fc301e199e3205e7eafc5549ea99581389ff713fee2aa47ff46b58d5af836889af84aa1d813bc9d000e5a0d0eef5f7e2817e9812ad787fe0aa81ff920386671902e2d787d5f1550f549581313fec4ffb15507ff0d6b16da09549d813801aa417195f3af5f7dc42e7438efb0a861501c6800a80ea501980a1734f7038d007280d58131bec37d868019e0a6a03aa860207c9433b02728bf800d520c8dcf23cfb34e73322f38f309e58cc8839163c8b0b228c0442ad278a1713220c5f862fc7e0a38bf088e84d39c4d39c4c8872d032a975c8b01b78b22ce23aa01ec41b1fdf7905e42721480abf4bef015e900e01f91e7950f33fe00be02e2e6e6bee244666e07c9ff0e048e0499407bc09348072900e4ff8eff0ce02f21aa3fe808701ec3161c1e5f7f31e7f6900f2a1e33fe580b85cdc37de322331b81f13fe0e04870246501e7812348071480713fe1dfe0ce02d90d48ffa021e03d882c373e7087f80fe9ab7b63ae2da22d52daa5ab60600fda47d5e45aa4b56ca7a56aecb56f6c76c45aa4a7aff05cf75b40d169b4dfce03b80c418d0daf2fbe03ff8b29ae35a8236846d1daa300cea287d5e2b507b11e1816879f6275a83860dd80bd5cc6d176611b4919fe018a41718df8090163e0080d0807bd54e5e7a5dd7dc371154f2aa44553ed533026380c01fccb7955200fea9a954f932132553e5549ffd333adb0dc2ff143757726553eea99e6f001eb3191d1e24346fbe7ae128089404a032061133aeb87d5e2507512a80c54062a031281bd0d4aac2654513a80cd02e8031082c2e3db5e9d8b772359a32ba1a932648adf6a8c9a332001b42bea80ff2445a11685519346581ba24651900140413131e71cd195d0d4993244e331becd191464d199000da15f5407f9222d08b42a8c9a32a8c803648cb9234028082c2bbc562c993f54c6b1becc3517a84d017a95a130027d51341da158cd4d03464dea50d40ec20d5e3396d00050105c58797d3f56635c6fb986b17aa26845eaab4330033eac4d0a9581686b19d4d0895814666f5543581d920d6f19e5b4800b020c0c2f213a0bc85202af7316ce09ca01fc53e8e6dabbec79dd0807f023453b1339b81b9119139139135779577d272b304e0a015e03106262a3d07043620400abab09998d19d6fbccd638a2c027c287d5c62818c8632368738c8d19c519c6283460d5dd97e468008780b4a0a8aefaa727ab03d50bef1d670206872d60f5787ab53d5320a016748c0cdeaa457d3becc3501fe000898ac50faa6aa0aa86aa1aa86958d532aa30acc144aa88028082424bd8b063cf3286347678ee300a72861b81c51d86a98e3b853973aa611b61c5a347618ee34761435593b2316846da806ad058617aea3084800010302820fbefccd78ea9ac038533961807d5f1aa67553dd4073aa6752acd400932854019407b500001ab411139e40b042b100c059db5ab1427603147803c8f3c8f3079633fc2210cff510a40441b1801f142e2210885110a0814110bb10a4cffc33ff110810288bc463a714414f998a2011856801ec29b1e9f15e862a0040c08073ee5e417909c85202af831646840990aec5191bec4357000c350f551a134664fda014048c0c5f9b46a2fbfb48077bef0a878cff9602e1737291198dc0f89ff0702438123280f3c091a4038a40389ff0eff067016c86a47fd010f01ec4151a5f8090163e0080d0807bd06843321000ab94078604d501eafbf2d78aa8a0384ce4d787abe15444afd501e280f0aa0ffc2553ba6c6a95604d00d51ca0aaf154c1ea8bd51bee3a9c003432d41eae1eac9fba014648b0b9f15e862a0040c08073caa44951becc351550d54900044c56287d535505543550d545aa65ea63b1a8095510050104c4a7a808df799ac754580429929ac3eae3543aa9dd50ef56dd93501f00b4a07076f2058215880602ceba8c212000040c0a083e8589ca8befb35c46d15a846d5b54c03007f6a0fabcad436a9d3c2b5776a89b626d89b62b50d3c67e0b9edbf85a28bf88e2fa6d803f9a800628c6c6e791e799431a3b3c7718053c5a0dc0e28ec354c71dc29cb9d5308db2a3b0c771a3b0ae066c5856342c588c5b98db4b16000d5a0b8ccf5f7ccd71ad411b42368ed518067c2c3eaf15a83d88f0c0b43cfb13ad41c306ec05eae7198bb30c6648cfeb8a0018a417181e40b042b100c059ec17df335c754ac030a665d603eaf1aa4eaa7baa4ef573a005d986802501f680000c520808cf2058215880602ce5b) (bKK 0x2c14bd427765421f602fb555f7d35c68616a1a1ab54806009fabc5a92662d55d88ec476216a0998760b268d7131835cad6bb1003e6b00314534333f2080b023f7d2d01d63ce6a10a80c7661501a9b3cc049b818eccae60a72d5a6ebb30b98269b33bdaa840c31284ed37945f800c4a0c0d0fd0db50c51e91e7013e3c81e50cfe067c33f933f10100ad0e285833e11082210f82188404080cff833fe0cf8cdf231c38a00a7c8c50640902b000e59cd8e8fc0480b1f004068403dfaffabefce2dee5f78b5e162dc7160b16ea62d980e1f9465f79fabe38b06fb2a4a677d86b0b5c5869449afdead78080f26bcf585caaae003548343a3c4adf265eeafbf26bc095b84ac04add4ad100e099c12b7a7abe12b2101f495bc256f09587820dfb235e07cc0d7894f495a3eac0072ce646d7c1d902a81c40101bf213a0bc85202af685001bef99ae3aa5601853329ae1f578d527553ba80cea93a9559324280f0062903c437f69a7c10a0020684039f07640aa07100406ffb36a17316ecda3574bef015e900e01f91e7950f33fe00be02e2e6e6bee244666e07c9ff0e048e0499407bc09348072900e4ff8eff0ce02f21aa3fe808701ec3161c1e5f7f31e7f6900f2a1e33fe580b85cdc37de322331b81f13fe0e04870246501e7812348071480713fe1dfe0ce02d90d48ffa021e03d882c373f01202c7c0101a100f7a0d08664200157e04e54a29c639b1abbcb1e71d09e043899c37031c883221c887221abbc2aef2939466093052a0310a2428be0cda2000816100d7958ee6634675bef3358e287ac0c027c287d5c62818c8632368738c8d19c519c6283460d5dd97e468008780b4a0b0b6ff566a993d51bee3a9c003432d41eae1eac9fba014648b0b5eaa457d3becc3501fe000898ac50faa6aa0aa86aa1aa86958d532aa30acc144aa88028082424be80ad4072befc4d78569140381338b5883d5f05a40a020a021553c680854070501c1690fea0c0d1e808806ad2505a7d0550c3017cda57df2d71b5196ac80cdae1eaf16a034392d58619934383681b40da16a02d59b501a1dacc9fce8da80312730303cc5b01de3ce4a11474e3b1008ca10b8184742a918ec13966a901b491d08ec51d0aa4c4f262d91b540628e545679407d7de26b0d50a01026446b07ab85506aa6b541d506a61501b80b4a47076ff91f43024112000040607055f41b705538b5405fbbaf686c6a98ad51aa6b6acc04803f9b8332dcad5560236ad4aa792c0e4aa795aa2c046a999b576b009df8ac060b66553c03f20520072cc68777881702ff7df9b5e1280c451094072038667290c23eaf88a2728caa038a80e2a0388a23280cd4ab3a00532868011467501de80000d520c0dafc59340e7d9b3ff63c094201fe0104e61b9f47220dc0ce800d0039009d001a01ab816b195401f3f100c52090a2fbd38bef9885d63cf350c2a038d001501d4a0330142e686fb2dc0e3401ca035604c6fb0df61a0067829a80eaa18081f250cec09bd0e145fc006a9068737909d05e42901572327d0ca4c8da12df630d5e000da1186a1f55e4885a10b42546468c981b5122a014051111df7a76817da6217723cc5430a80e340054075280cc050b9a35f477038d007280d58131bec37d868019e0a6a03aa860207c9433b026f438517f001aa41a1cde202e743957f6b1e732842a03150c2a035a1c60104df0a02d6e062a194063eea14058a02c543080c1ef47de94a101862284fbaa517e00314836393c84e82f21480abe8d45f7f6900ef7de150f19ff2c05c2e6e522331b81f13fe0e04870246501e7812348071480713fe1dfe0ce02d90d48ffa021e03d882a34bf01202c7c0101a100f79541d01c495e4a0325f789ace0102640a0313581eaea4af25018280caa81aa0d4c7257900c4a4909cf3d4daa537d8c3578001684a1a87d57faa97a86f518ec57aaa014050d0e1f7a740c811f9bba97dcc6a14dd8d7429bb52bb9800f4f09eac6ba18c863212604f567193d7424c1a303ea33b1c46754dd800c4a0c0caf213a0bc85202af88ac7b331a33adf799ac7145804f850fab8c503190c646d0e7191a338a338c5068c1abbb2fc88a6043c05a505458797de6b81edf7f66be63d4017c03c6b1d7b847d5f91ea1b811b813f573b8135c0e570391ea35c034cb78d350f5404380e618a8c8f55c272d402fddd76868d522b50d52b6a980800fd0d1996cad4ac00daaa55392c0c954e56a16006a9336af3be011c2d32a9ed80354800d518c8d8fa27817f8f3e6a1c3a6c26d824f4c5a68db68c059eea86e0789b60af11d140e5f1af109a6f134de269bc4db068a06910d0679b4d147f0b4d51a6f801cb41b1f1e6c02ff1e7328468e9e3b18047284370314743548e3b0a72cea91e9a347431d8d540a0cd91f469a96984031482a2d3e3cf3286347678ee300a72861b81c51d86a98e3b853973aa611b61c5a347618ee34761435593b2316846d9d8b0806ad058617df799ac754580429929ac3eae3543aa9dd50ef56dd93501da80900b4a07076f2058215880602ce5f))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exception n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*0+21*1 := by
 by_contra! bad
 have f0 : 0 <= n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= n.firstNumerator := by
  have aux:=pr.first_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.firstDenominator := by
  have aux:=pr.first_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : 0 <= n.secondDenominator := by
  have aux:=pr.second_denominator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : 0 <= (-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.effective_pole_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : ((0 <= n.initialSource /\ 0 <= (-n.initialSource)) \/ (0 <= (-1)+n.initialSource /\ 0 <= 1+(-n.initialSource))) := by
  have aux:=pr.first_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : ((0 <= n.finalSource /\ 0 <= (-n.finalSource)) \/ (0 <= (-1)+n.finalSource /\ 0 <= 1+(-n.finalSource))) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : 0 <= (-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= (2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle) := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= (-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : 0 <= (-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : 0 <= (max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss) := by
  have aux:=pr.shift_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : 0 <= n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2) := by
  have aux:=pr.middle_plane;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : (0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)) := by
  have aux:=pr.cross_low;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : 0 <= n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot) := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : 0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator) := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f25 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f26 : 0 <= (-2)*n.firstDirection+(-n.leading)+n.polarOrder := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f27 : (0 <= (-n.determinantRoot)+n.shiftedRoot \/ 0 <= (-n.polarOrder)+n.shiftedRoot) := by
  have aux:=pr.shift_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f28 : 0 <= n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss := by
  have aux:=pr.loss;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f29 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f30 : 0 <= (-1)+n.leading := by
  have aux:=pr.exception_leading rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f31 : 0 <= (-2)*(n.secondNumerator/2)+n.secondNumerator := by
  clear * - dg;omega
 have f32 : 0 <= (2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * - dg;omega
 have f33 : 0 <= (2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator) := by
  clear * - sr;omega
 have f34 : 0 <= (-22)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator := by
  clear * - bad;omega
 have f35 : 0 <= 1+n.effectivePole+(-2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f36 : 0 <= (-n.effectivePole)+(2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f37 : 0 <= (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)) := by
  clear * -;omega
 have f38 : 0 <= ((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+(-n.wronskianOrder) := by
  clear * -;omega
 have f39 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) \/ 0 <= (-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))+n.wronskianOrder) := by
  clear * -;omega
 have f40 : (0 <= (-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)) := by
  clear * -;omega
 have f41 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)) := by
  clear * -;omega
 have f42 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f43 : 0 <= 3+(4)*(n.secondNumerator/4)+(-n.secondNumerator) := by
  clear * -;omega
 have f44 : (0 <= (-1)+(-(n.secondNumerator/4)) \/ 0 <= (n.secondNumerator/4)) := by
  clear * -;omega
 have f45 : (0 <= (-n.firstCoefficient) \/ 0 <= (-1)+n.firstCoefficient) := by
  clear * -;omega
 have f46 : (0 <= (-n.crossOrder) \/ 0 <= (-1)+n.crossOrder) := by
  clear * -;omega
 have f47 : (0 <= (-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) \/ 0 <= (-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) := by
  clear * -;omega
 have f48 : (0 <= (-n.secondCoefficient) \/ 0 <= (-1)+n.secondCoefficient) := by
  clear * -;omega
 have f49 : (0 <= 1+(-n.determinantRoot) \/ 0 <= (-2)+n.determinantRoot) := by
  clear * -;omega
 have f50 : (0 <= (-4)+(-n.firstCompanion) \/ 0 <= 3+n.firstCompanion) := by
  clear * -;omega
 have f51 : (0 <= 2+(-n.secondNumerator) \/ 0 <= (-3)+n.secondNumerator) := by
  clear * -;omega
 have f52 : (0 <= 1+(-(n.secondNumerator/2)) \/ 0 <= (-2)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f53 : (0 <= (-(n.secondNumerator/4)) \/ 0 <= (-1)+(n.secondNumerator/4)) := by
  clear * -;omega
 have f54 : (0 <= 2+(-n.effectivePole) \/ 0 <= (-3)+n.effectivePole) := by
  clear * -;omega
 have f55 : (0 <= 1+(-((n.effectivePole+1)/2)) \/ 0 <= (-2)+((n.effectivePole+1)/2)) := by
  clear * -;omega
 have f56 : (0 <= 1+(-n.wronskianOrder) \/ 0 <= (-2)+n.wronskianOrder) := by
  clear * -;omega
 have f57 : (0 <= (-(n.leading/2)) \/ 0 <= (-1)+(n.leading/2)) := by
  clear * -;omega
 have f58 : (0 <= 3+(-(n.secondNumerator/2)) \/ 0 <= (-4)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f59 : (0 <= (-1)+(-n.secondCoefficient) \/ 0 <= n.secondCoefficient) := by
  clear * -;omega
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 5 (.branch 4 (.leaf n.determinant) (.leaf n.determinantRoot)) (.branch 6 (.leaf n.effectivePole) (.leaf n.finalSource)))) (.branch 10 (.branch 8 (.leaf n.firstCoefficient) (.branch 9 (.leaf n.firstCompanion) (.leaf n.firstDenominator))) (.branch 12 (.branch 11 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 13 (.leaf (n.secondNumerator/2)) (.leaf (n.secondNumerator/4)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf ((n.effectivePole+1)/2)) (.branch 16 (.leaf n.initialSource) (.leaf n.leading))) (.branch 19 (.branch 18 (.leaf n.middle) (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))) (.branch 20 (.leaf n.polarOrder) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))))) (.branch 25 (.branch 23 (.branch 22 (.leaf n.secondCoefficient) (.leaf n.secondDenominator)) (.branch 24 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 27 (.branch 26 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 28 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f16,f17⟩⟩,⟨⟨f18,f19⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f22,f23⟩,⟨f24,f25⟩⟩,⟨⟨f26,f27⟩,⟨f28,f29⟩⟩⟩⟩⟩,⟨⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨⟨f33,f34⟩,⟨f35,f36⟩⟩⟩,⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,f44⟩⟩⟩⟩,⟨⟨⟨f45,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f51⟩⟩⟩,⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,f59⟩⟩⟩⟩⟩⟩
end Sm741exception
namespace Sm741exterior
open ugQ
private def tbl:=pZB 36 (pZB 18 (pZB 9 (pZB 4 (pZB 2 nPCQ (pZB 3 nPAb (pZL (pZQ nPj)))) (pZB 6 (pZB 5 nPAX nPv) (pZB 7 nP9 (pZB 8 nPA9 (pZL (pZO nPAP nPAg)))))) (pZB 13 (pZB 11 (pZB 10 (pZL (pZO (pZQ nPR) nPAW)) (pZL nPBA)) (pZB 12 nPAR nPAv)) (pZB 15 (pZB 14 nPAw (pZL (pZQ (pZA (pZA nPc nPAJ) nPW)))) (pZB 16 (pZL (pZQ (pZA (pZA nPO nP5) nPd))) (pZB 17 nPA1 (pZL (pZQ (pZA nPV nPD)))))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 (pZL (pZO (pZQ (pZA (pZA nPL nPn) nPW)) (pZQ (pZA (pZA (pZA nPL (pZC (-2) 9)) nPQ) nPW)))) (pZL (pZQ (pZA (pZA (pZA nPb nPh) nPs) nPk)))) (pZB 21 nPBi nPAx)) (pZB 24 (pZB 23 (pZL (pZQ (pZA (pZA (pZA nPc nPr) nPs) nPl))) (pZL (pZQ (pZA (pZA (pZA nPX nPY) nP1) nPq)))) (pZB 25 (pZL (pZQ (pZA (pZA nPBH nPh) nPH))) (pZB 26 nPz (pZL (pZQ (pZA (pZA nPAa nPG) nPm))))))) (pZB 31 (pZB 29 (pZB 28 (pZL nPB0) (pZL (pZQ (pZA nPA2 nPP)))) (pZB 30 (pZL (pZQ (pZA nPBb nP0))) (pZL (pZO nPAY (pZO (pZQ (pZA (pZC (-4) 5) nPG)) (pZO (pZQ (pZA (pZA (pZC (-2) 5) nPG) nPi)) (pZQ (pZA (pZA (pZA (pZC (-4) 5) (pZD 6)) (pZC (-4) 9)) (pZC (4) 21))))))))) (pZB 33 (pZB 32 nPC4 nPC5) (pZB 34 (pZL (pZQ (pZA (pZA nP4 nPh) nPH))) (pZB 35 nPB3 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPDD nPA5) (pZC (-418) 9)) (pZC (-764) 12)) (pZC (418) 21)) (pZC (-982) 25)))))))))) (pZB 54 (pZB 45 (pZB 40 (pZB 38 (pZB 37 nPAB nPAE) (pZB 39 (pZL (pZQ (pZA nPCq nPd))) (pZL (pZO nPAL (pZQ (pZA nPCs nPW)))))) (pZB 42 (pZB 41 nPAI (pZL (pZO (pZQ nPK) (pZQ (pZA (pZA nPAO nPK) nPd))))) (pZB 43 nPAT (pZB 44 nPAC (pZL (pZQ nPC6)))))) (pZB 49 (pZB 47 (pZB 46 nPAF nPAD) (pZB 48 (pZL (pZO nPAA nPAW)) (pZL nPBk))) (pZB 51 (pZB 50 (pZL nPA3) (pZL nPC2)) (pZB 52 nPAV (pZB 53 (pZL nPAq) (pZL (pZO (pZQ (pZA nPC nPr)) (pZQ (pZA nPB nPY))))))))) (pZB 63 (pZB 58 (pZB 56 (pZB 55 nPAM (pZL (pZO (pZQ (pZA nPF nPL)) (pZQ (pZA nPa nPI))))) (pZB 57 (pZL (pZO (pZQ (pZA nPM nPy)) (pZQ (pZA nPf nPS)))) (pZL nPBm))) (pZB 60 (pZB 59 (pZL (pZO (pZQ nPBg) (pZQ (pZA nPC nPo)))) (pZL (pZO (pZQ (pZA nPB nPd)) (pZQ (pZA nPC nPW))))) (pZB 61 (pZL (pZO (pZQ (pZA (pZK 5) nPK)) (pZQ (pZA (pZN (pZK 6)) nPV)))) (pZB 62 (pZL nPBf) (pZL nPAz))))) (pZB 68 (pZB 65 (pZB 64 nP7 (pZL (pZO (pZQ (pZA nPM (pZD 1))) (pZQ (pZA nPf nPb))))) (pZB 66 (pZL (pZO (pZQ (pZA nPf nP1)) (pZQ (pZA nPM nPh)))) (pZB 67 (pZL (pZO (pZQ (pZA nPM nPu)) (pZQ (pZA nPf nP0)))) (pZL nPAs)))) (pZB 70 (pZB 69 (pZL (pZO (pZQ (pZA (pZK 7) nPy)) (pZQ (pZA (pZN (pZK 8)) nPS)))) (pZL (pZO (pZQ (pZA nPB nPE)) (pZQ (pZA nPC nPT))))) (pZB 71 (pZL (pZO (pZQ (pZA (pZK 4) nPd)) (pZQ (pZA nPA7 nPW)))) (pZB 72 (pZL (pZO (pZQ (pZA (pZK 11) nPK)) (pZQ (pZA (pZN (pZK 12)) nPV)))) (pZL (pZO (pZQ (pZA nPF (pZD 1))) (pZQ (pZA nPa nPb))))))))))
private def bKL:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (WD 41 (bKL 0x2d2e2f305010a60bef0d73aa28045327eae2a86aa69405d50ea800fd40680b49c7075714c408382002068403af88107040040d08075c9905f7c35e754a8062999fabc5526aa74a037549a95403f501aa0080628e383eb902e10b0404016f41690ac800028e0b) (WD 45 (WS 13 3 0x41690ac800) (WD 30 (bKL 0x5e60805009bc1223002058804ee2988107040040d08075f1020e080081a100ebae3b30bef86bcea9500c14061332ff8154e2a93553eaa4ea9555001f80c51c707b7205c216080802de09) (WD 30 (bKL 0x2f302e0810c317e85f7d1ae354a80629992a81eaf1549aa9d280dd5255481f223e10f84a032aa723e080c51ca0a3721862fd0befa35c6a9500c53325503d5e2a93553a501baa4aa903e447c21f09406554e47c1018a394146e40b842c101005bc531020e080081a100ebe2041c1001034201d7245c3b30bef86bcffe500c3ac04cc95407fd8ff8dff75540ff8ffe5550aa94018a390106e40b842c101005bd7190bc158c11e74508ce48b180041a6994209cb13911cc09cba7c84e407314e401bc0628e4447b8d8ac608f3850ce7248ec0020d351396272239813976a909c80e629c803780c51c80877205c216080802de13) (WD 46 (WS 14 3 0x205c2160808) (WD 49 (WD 30 (bKL 0x20c8bcc0489c828a30d2480a71f2f30e8c12a55d1a3a2006986ab4b8d6ce12a5007a54b9186bd1c3a304a9401e4a9403e51f5e8e4a3ba039652e345f0a3a68218479e28426a2723818735004009bae2e064e48e609cbb4d33584d44e40e6539003e7099ac81240628a605cbda13c143e811e7a50c7fe474400517349430b81c7fc67fda3c157461ff1ffc00fcf056a1880d51c98a1714c408382002068403af88107040040d08075c684aee17de8d63a144c80052a81eae34249906874c33d082649b9cba09d02b7e18668f6405a4e544fbaf300c0083c2898010243023714c408382002068403af88107040040d08075dff50990bef035ecaa680191337eae0aa5aa9a5016552d4aaaa99501450080600e4043b8a2f3012270fedcd3629c7cbcc3a304a957468e8801a61aad2e35b384a9401e952ee8e7a387460952c828747006d47dc5aed28ee80e594b8cb7fbb8210c479e94307443fe1744c051734b150b81c7fc67fdae8c7a307443fe28b01d163ded1ff6715101aa396166f0711278479e9431ff91d100145cd250c2e071ff19ff68f055d187fc42d074600fcf0525a8a86203547282a5f1020e080081a100ebf6717df1af3343c99800c16a7d80deb8343a998343f1a1c4cc9bd67b05d80d083b1e1d8c80c49ca09f7befc35f3aa6a01c102826727fc1aa38aa66aa7eaa66d5197fc1d9c5ff02a907fde7fd101ab392136e1f) (bKL 0x245e603666727476681cd446e8e40f6c39031e705513b09fbe8089da2fd0b8183f7946e97efae411fbc1fbd9fbc06f018939414eef44234702724c1180040b120addb93a20c40700bd19dac0bef9ac1106220803c04cc8519aca1eaeeb8d75ae35c220d4418d68a328da405e44140620a5c5bbaa8ce6eeb191120bee81ac17622ec60024264358a7ab280e101d20384070bb257641cda4f021d003780c01ca8b177cd92515300514081633004048c066e282111f58a1894004091209de05217806fa7224cd46523202c17d81ad9a1400bea8341b429196683342b4201f80a01c807d79cb133546748ce0b217de1ae7a144e50015f571a1368748cef427a1568003f0169391116e55257a84f500fd05f601ad20005a11faa77aaa0280b1416dc49015a053cd249acc010122c18b98b628508f3850cd70340218eca350b8185c08aa42a91b81daa41702b160aa4027b16d80c51c909b714c408382002068403af88107040040d08075d90d999a2a9825762642fbc0d7b553a00644cd0aa0f570aa6554cd53a2574aa6154db3f80ae25680600e484dbb51042b49318100102c382574e726c746e7812cb8dd8435aeb1d2fbd0d6176032e376180224c8358d3d5ca03c203d203c203c2eccaecc73649e12741a2400feec1018a39818ef971bb086b5d63a5f7a1ac2ec065c6ec300449906b1a7ab94078407a407840785d995d98e6c93c24e8344801fdd82031473031dc441226636ad4d78c405f726a7002d6129e1eac22086b06b0fab1d636a08822d42f574051d2504cb8f501322d0b8be17d80d66f50bd42f5080084607aa0f51faacf51bd56f5080a02488877253613328cfe76417de0d73f55129a001346797ab8f54deaf6330f54fd55341a330018a39212ae3012ae3c7ba23c833e6eeba43408c708c0918ea31001095c7532d846010d0434ab90434128328c7946049d524f5ed8d08c72035473435dd57efb23d945f706b37ea5f000037f37ab0fd2be0084bb26fd0be13f54fc00fc05a4e4846bb60940942f00df6e2232eb1d2fbd035c17651765800c84cc358d3d5ca03c203d203c203c2eccaecc1cdd278487458894855003f01a039517aee0e4ecf509322d0b8be17d80d66f5280084607aa0f51faacf51bd5a028091c1c5d29a532519f9d80bee0d67ea5001a3397ab1ea37abb190f51fa955df464005a4e4442ba0e487041901479009a03f3b305f7c1af3f568900800624cc54072f578f566f57da021eac12015ead4aa3501001ab39314ae6db8c58c752fbd1ac2940e61a512640024db6bd5c3980d606b04c88a40d60ece54acb981321801fdaccc0dac02d27342fdcc28a80ae15ef4b7780100e2c18b8c5891f08f3850cd70323b00091a60b8185c08aa42a908ec2e076a905c088ec970203780c51c909b75f684c85f781af6f57400c899a2801eae1eadfabe7ab6f57554c03f018038e0faebcc062de230823cf850f35c0f154c002c4e6c9e082e0785c0eee07daa705c0eb16c2a9c027b16f60398722295c531020e080081a100ebe2041c1001034201d71cc0479f0a1e754e8aa60016273642a81703c5539aa9f58b6554e154e686ac03fc5b262d201cc391142e49)) (bKL 0x121e0a3f1b43270c51e00f2fbe04b17de50e19178bafd645f191700b3cda22325c0f175f9438a1cd86f687073939caebf5b72b47e868023645e80e514c0d97213a10c854028f11010823582fb029f5c0bed7024a8008819e2d8e0295038348d651ac2d87004a811a93f7b9ecb6002d072a285e3047e1500c08f3234428010162819bc730482642ac2a9a77de03bcc89ae7545008a64fd5c550d54d2809a682982a82a61fdaa02e53000b49ca09d77c2b0aa694c82fbc4c8043b5cea8a0114c9fab8aa1aa9a50134d053055054c3fb5405ca60016939413ae505d940a72057d092292432000c07180fdf1020e080081a100ebf224c0466efb811ed66baa00beac68126034348cca331181a03182aed2f917346000a41ca09378a991aa6a170bee0478d76ac280122650ad1eac2b07585124354c2a90ac10060aa404fac29548016039414af588132272a5622fb811e35d9a1a006fab06850990d0d23333942720684a7230512184343272002c072a29dc5f52fbe047ebcdeaf2fa003199914047abc3d5dfabf3d5c5f49eaea6447ab00fc0624e4048b8eebf58b79886f34cb6a004c4981898b70132c132dc132d819ff033fe332dd532d8265b34cb6423b2462d800f02490bb7cd440c1f004068403ee25025028037dfa00da08bee6fbc08f1af6f57400c899a2801eae1eadfabd2fb0f56dead0992257c5f600600e4046bc227435b9c2fb815cbee35c32fc54dacbf8cbe00cccd76862dc54d8d70d733875ae2966965536c44ac3c01e4a007d97e80c494c0c37a0305f7029f5e05f752b5018cccf16e25664af4a032a03102095894049d659286a8d020018939313af0c84321390a8051e80c17dc0a7d7817dd4ad4063333c5b895992bd280ca80c4082562501275964a1aa340800624e4c4ebbd3c6bc57df027dae2bebd018ccc88d516ff85f5c35c1ae36ff96ba2fae4d62b7fa18e518ae01f80d49c98ab7c5a11e7811ea1cea9a80518ee45502e07154c2a985531553d62d2aa6154cd0d5448401fb16201ab39214ae2fb82fbe0479af3553e80312664ff81eaf0aa7baa7ddf72553daa9e95815530beec0356720255f3510307c0101a100fb8a67ff66be0bee5eaea00e24ce2cffc48003d5f1eae6f57ed0187ab9fab93b39154ac800081000e61c90a37cffecd7c17dcbd5d401c499c59ff890007abe3d5cdeafda030f573f57276722a959000102001cc392146e28788f3da8784799553a2a9800589cd8c7980aa05c0f154e6aa7d62d955385539a1ab473098b64c5a403987262adcbefb16a17dc0aa0d534552001c5338df702a81eaf8aa66aa7a501d5530aa66a55a4ca8a03aa020550406ace5459b9e08f3650e11e52a9c477000a18b523c8036154e154d0e68aa7aaa6154c0e6a5534aac02b80c01c909d75f765042fb00d8b438b54003119d2fb00d86870d0d1331a1eb430d0c1334d0d3b3011c1b10160394142e3b)))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exterior n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*0+21*0 := by
 by_contra! bad
 have f0 : 0 <= n.leading := by
  have aux:=pr.leading_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f1 : 0 <= n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2 : 0 <= n.firstCoefficient := by
  have aux:=pr.uiX;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f3 : 0 <= n.firstNumerator := by
  have aux:=pr.first_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f4 : 0 <= n.secondNumerator := by
  have aux:=pr.second_numerator_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f5 : 0 <= n.crossOrder := by
  have aux:=pr.cross_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f6 : 0 <= n.crossPolynomial := by
  have aux:=pr.cross_polynomial_nonneg;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f7 : 0 <= (-n.effectivePole)+(2)*n.wronskianOrder := by
  have aux:=pr.effective_pole_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f8 : (0 <= (-n.initialSource) \/ 0 <= 1+(-n.initialSource)) := by
  have aux:=pr.first_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f9 : (0 <= n.finalSource \/ 0 <= (-1)+n.finalSource) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10 : (0 <= (-n.finalSource) \/ 0 <= 1+(-n.finalSource)) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f11 : 0 <= (2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle) := by
  have aux:=pr.first_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f12 : 0 <= (-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f13 : 0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient := by
  have aux:=pr.second_factor;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f14 : 0 <= (-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f15 : 0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder) := by
  have aux:=pr.wronskian;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f16 : 0 <= n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f17 : 0 <= (max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss) := by
  have aux:=pr.shift_cap;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f18 : (0 <= (-n.effectivePole)+(-((n.effectivePole+1)/2))+n.wronskianOrder \/ 0 <= (-n.effectivePole)+(-2)*n.firstDirection+(-n.leading)+n.wronskianOrder) := by
  have aux:=pr.polar_exact;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19 : 0 <= n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2) := by
  have aux:=pr.middle_plane;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : 0 <= n.crossOrder+(-2)*n.crossPolynomial+(-n.secondCoefficient) := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21 : 0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient := by
  have aux:=pr.umD;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f22 : 0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot := by
  have aux:=pr.w_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f23 : 0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f24 : 0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator) := by
  have aux:=pr.phi_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f25 : 0 <= (-n.determinant)+(2)*n.determinantRoot := by
  have aux:=pr.det_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f26 : 0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder) := by
  have aux:=pr.polar_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f27 : (0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)) := by
  have aux:=pr.polar_triangle;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f28 : 0 <= n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss := by
  have aux:=pr.loss;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f29 : 0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator := by
  have aux:=pr.D_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f30 : (0 <= (-n.effectivePole) \/ (0 <= (-4)*n.effectivePole+n.leading \/ (0 <= (-2)*n.effectivePole+n.leading+(-n.middle) \/ 0 <= (-4)*n.effectivePole+(-n.finalSource)+(-4)*n.firstDirection+(4)*n.secondNumerator))) := by
  have aux:=pr.quartic_first;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f31 : 0 <= (-2)*(n.secondNumerator/2)+n.secondNumerator := by
  clear * - dg;omega
 have f32 : 0 <= (2)*(n.secondNumerator/2)+(-n.secondNumerator) := by
  clear * - dg;omega
 have f33 : 0 <= (2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator) := by
  clear * - sr;omega
 have f34 : 0 <= n.finalSource+(2)*n.terminalDenominator := by
  clear * - rn;omega
 have f35 : 0 <= (-1)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator := by
  clear * - bad;omega
 have f36 : 0 <= (-n.effectivePole)+(2)*((n.effectivePole+1)/2) := by
  clear * -;omega
 have f37 : 0 <= (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)) := by
  clear * -;omega
 have f38 : 0 <= ((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+(-n.wronskianOrder) := by
  clear * -;omega
 have f39 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) \/ 0 <= (-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))+n.wronskianOrder) := by
  clear * -;omega
 have f40 : 0 <= (max 0 (2*n.effectivePole-n.wronskianOrder)) := by
  clear * -;omega
 have f41 : (0 <= (-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)) := by
  clear * -;omega
 have f42 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)) := by
  clear * -;omega
 have f43 : 0 <= 1+(2)*(n.leading/2)+(-n.leading) := by
  clear * -;omega
 have f44 : 0 <= 3+(4)*(n.secondNumerator/4)+(-n.secondNumerator) := by
  clear * -;omega
 have f45 : (0 <= (-1)+(-(n.leading/2)) \/ 0 <= (n.leading/2)) := by
  clear * -;omega
 have f46 : (0 <= (-1)+(-(n.secondNumerator/4)) \/ 0 <= (n.secondNumerator/4)) := by
  clear * -;omega
 have f47 : (0 <= (-n.finalSource) \/ 0 <= (-1)+n.finalSource) := by
  clear * -;omega
 have f48 : (0 <= (-1)+(-n.secondCoefficient) \/ 0 <= n.secondCoefficient) := by
  clear * -;omega
 have f49 : (0 <= 1+(-(n.secondNumerator/2)) \/ 0 <= (-2)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f50 : (0 <= (-n.wronskianOrder) \/ 0 <= (-1)+n.wronskianOrder) := by
  clear * -;omega
 have f51 : (0 <= (-n.crossOrder) \/ 0 <= (-1)+n.crossOrder) := by
  clear * -;omega
 have f52 : (0 <= (-1)+(-n.polarOrder) \/ 0 <= n.polarOrder) := by
  clear * -;omega
 have f53 : (0 <= (-2)+(-n.firstCompanion) \/ 0 <= 1+n.firstCompanion) := by
  clear * -;omega
 have f54 : (0 <= (-(n.secondNumerator/2)) \/ 0 <= (-1)+(n.secondNumerator/2)) := by
  clear * -;omega
 have f55 : (0 <= 3+(-n.effectivePole) \/ 0 <= (-4)+n.effectivePole) := by
  clear * -;omega
 have f56 : (0 <= 2+(-n.determinant) \/ 0 <= (-3)+n.determinant) := by
  clear * -;omega
 have f57 : (0 <= 1+(-n.determinantRoot) \/ 0 <= (-2)+n.determinantRoot) := by
  clear * -;omega
 have f58 : (0 <= 1+(-((n.effectivePole+1)/2)) \/ 0 <= (-2)+((n.effectivePole+1)/2)) := by
  clear * -;omega
 have f59 : (0 <= 1+(-n.wronskianOrder) \/ 0 <= (-2)+n.wronskianOrder) := by
  clear * -;omega
 have f60 : (0 <= 5+(-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (-6)+(max 0 (2*n.effectivePole-n.wronskianOrder))) := by
  clear * -;omega
 have f61 : (0 <= (-3)+(-n.firstCompanion) \/ 0 <= 2+n.firstCompanion) := by
  clear * -;omega
 have f62 : (0 <= (-n.secondCoefficient) \/ 0 <= (-1)+n.secondCoefficient) := by
  clear * -;omega
 have f63 : (0 <= (-(n.secondNumerator/4)) \/ 0 <= (-1)+(n.secondNumerator/4)) := by
  clear * -;omega
 have f64 : (0 <= 2+(-n.crossOrder) \/ 0 <= (-3)+n.crossOrder) := by
  clear * -;omega
 have f65 : (0 <= (-3)+(-n.firstDirection) \/ 0 <= 2+n.firstDirection) := by
  clear * -;omega
 have f66 : (0 <= 2+(-n.terminalDenominator) \/ 0 <= (-3)+n.terminalDenominator) := by
  clear * -;omega
 have f67 : (0 <= (-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) \/ 0 <= (-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) := by
  clear * -;omega
 have f68 : (0 <= 7+(-n.determinant) \/ 0 <= (-8)+n.determinant) := by
  clear * -;omega
 have f69 : (0 <= 1+(-n.secondCoefficient) \/ 0 <= (-2)+n.secondCoefficient) := by
  clear * -;omega
 have f70 : (0 <= 4+(-n.wronskianOrder) \/ 0 <= (-5)+n.wronskianOrder) := by
  clear * -;omega
 have f71 : (0 <= 11+(-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (-12)+(max 0 (2*n.effectivePole-n.wronskianOrder))) := by
  clear * -;omega
 have f72 : (0 <= 3+(-n.crossOrder) \/ 0 <= (-4)+n.crossOrder) := by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 12 (.leaf (n.secondNumerator/2)) (.leaf (n.secondNumerator/4)))))) (.branch 20 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 18 (.branch 17 (.leaf n.middle) (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))) (.branch 19 (.leaf n.polarOrder) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))))) (.branch 23 (.branch 21 (.leaf n.secondCoefficient) (.branch 22 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 25 (.branch 24 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 26 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f36,f37⟩,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f42,⟨f43,f44⟩⟩⟩⟩,⟨⟨⟨f45,f46⟩,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,⟨f52,f53⟩⟩⟩⟩⟩,⟨⟨⟨⟨f54,f55⟩,⟨f56,f57⟩⟩,⟨⟨f58,f59⟩,⟨f60,⟨f61,f62⟩⟩⟩⟩,⟨⟨⟨f63,f64⟩,⟨f65,⟨f66,f67⟩⟩⟩,⟨⟨f68,f69⟩,⟨f70,⟨f71,f72⟩⟩⟩⟩⟩⟩⟩
end Sm741exterior
end ProximityPrize.SubmissionBinaryLower.ubQ
