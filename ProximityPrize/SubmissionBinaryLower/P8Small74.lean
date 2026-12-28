import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Small74
open Lean (RArray)
open Int.Internal.Linear
private abbrev a8 {α:Type}:= @RArray.branch α
private abbrev ab {α:Type}:= @RArray.leaf α
private abbrev al:=Expr.var
private abbrev am:=Expr.num
private abbrev i6:=Expr.mulL
private abbrev a7:=Expr.add
private abbrev i7:=Expr.sub
private abbrev ao:=Expr.neg
private abbrev i8:=Formula.le
private abbrev i9:=Formula.lt
private abbrev ai:=Formula.alt
private abbrev ap:=Formula.both
private abbrev a9:=Formula.le (.num 0)
private abbrev ij (e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private abbrev aj (t:ℤ) (i:ℕ):=Expr.mulL t (.var i)
private abbrev ak (i:ℕ):=Expr.neg (.var i)
private abbrev nPG:=al 15
private abbrev ch:=ab (a9 nPG)
private abbrev nPB:=am 1
private abbrev nPU:=al 16
private abbrev nPO:=al 7
private abbrev e7:=ab (a9 (a7 nPB nPO))
private abbrev nPg:=al 11
private abbrev aI:=ab (a9 nPg)
private abbrev e8:=a8 2 (a8 1 ch (ab (a9 (a7 nPB nPU)))) (a8 3 e7 aI)
private abbrev nPP:=al 23
private abbrev bf:=ab (a9 nPP)
private abbrev nPh:=al 9
private abbrev nP8:=ab (a9 nPh)
private abbrev nPV:=al 22
private abbrev aJ:=ab (a9 nPV)
private abbrev nPb:=al 1
private abbrev nPv:=ab (a9 nPb)
private abbrev nPp:=al 2
private abbrev nP9:=ab (a9 nPp)
private abbrev nPI:=al 5
private abbrev bj:=ab (a9 nPI)
private abbrev nPL:=ak 5
private abbrev ci:=ab (a9 (a7 nPL (aj (2) 26)))
private abbrev nPJ:=ak 14
private abbrev aQ:=a9 nPJ
private abbrev bl:=a9 (a7 nPB nPJ)
private abbrev aw:=a9 (ak 6)
private abbrev bm:=a9 (a7 nPB (ak 6))
private abbrev cj:=ai aw bm
private abbrev aR:=ab (a9 (a7 (a7 (a7 (aj (-2) 7) nPJ) nPG) nPU))
private abbrev nPN:=al 14
private abbrev nPQ:=ak 15
private abbrev nPi:=ak 16
private abbrev aS:=ab (a9 (a7 (a7 (a7 (aj (2) 7) nPN) nPQ) nPi))
private abbrev cm:=a7 (ak 6) nPO
private abbrev e9:=a9 (a7 cm (aj (-2) 21))
private abbrev nPR:=al 6
private abbrev nPc:=ak 7
private abbrev bo:=a7 nPR nPc
private abbrev ee:=a9 (a7 bo (aj (2) 21))
private abbrev bq:=a7 nPc (aj (-2) 11)
private abbrev nPW:=al 26
private abbrev ef:=ab (a9 (a7 bq nPW))
private abbrev bt:=a7 nPO (aj (2) 11)
private abbrev nPd:=ak 26
private abbrev eg:=ab (a9 (a7 bt nPd))
private abbrev nPM:=am 2
private abbrev nPS:=al 3
private abbrev cq:=ab (a9 (a7 (a7 nPM nPS) (aj (-2) 13)))
private abbrev nPj:=al 10
private abbrev nPw:=ak 11
private abbrev nPk:=al 17
private abbrev eh:=ab (a9 (a7 (a7 (a7 (a7 nPB nPb) nPj) nPw) nPk))
private abbrev nPH:=ak 21
private abbrev aT:=a7 (ak 1) (aj (2) 2)
private abbrev nPq:=al 21
private abbrev ei:=ab (a9 (a7 aT nPq))
private abbrev cv:=a7 nPp nPw
private abbrev nPK:=ak 22
private abbrev nP1:=ak 9
private abbrev cw:=a7 nPp nP1
private abbrev nPD:=ak 23
private abbrev el:=ai (a9 (a7 cv nPK)) (a9 (a7 cw nPD))
private abbrev nPX:=ak 2
private abbrev nPY:=al 8
private abbrev bu:=a7 (a7 nPO nPY) nPg
private abbrev nPx:=ak 24
private abbrev nPr:=ak 8
private abbrev cx:=a7 (a7 nPc nPr) nPw
private abbrev nPl:=al 24
private abbrev nPs:=ak 10
private abbrev cy:=a7 (a7 nPX nPY) nPs
private abbrev eo:=ab (a9 (a7 cy nPP))
private abbrev cB:=a7 nPp nPr
private abbrev cF:=a7 cB nPj
private abbrev ep:=ab (a9 (a7 cF nPD))
private abbrev nPy:=ak 3
private abbrev nP4:=aj (2) 4
private abbrev nPz:=ab (a9 (a7 nPy nP4))
private abbrev aK:=aj (-2) 10
private abbrev nPZ:=al 18
private abbrev bx:=ab (a9 (a7 (a7 aK nPQ) nPZ))
private abbrev nP5:=aj (2) 10
private abbrev cH:=a7 nP5 nPG
private abbrev nPm:=ak 18
private abbrev bA:=ab (a9 (a7 cH nPm))
private abbrev nPe:=ak 4
private abbrev cN:=a9 (a7 nPe nPZ)
private abbrev es:=ai cN (a9 (a7 nPZ nPx))
private abbrev nP0:=al 25
private abbrev nPE:=ak 20
private abbrev nPn:=ak 13
private abbrev ew:=a7 (a7 nPB nP5) nPn
private abbrev aL:=a7 nPB nPI
private abbrev eA:=a7 (a7 aL nP5) nPG
private abbrev nPA:=ao nPB
private abbrev nPF:=am 3
private abbrev eB:=ab (a9 (a7 nPR (aj (2) 25)))
private abbrev bB:=aj (-88) 0
private abbrev cO:=aj (-700) 10
private abbrev cP:=aj (-1576) 12
private abbrev cQ:=aj (-300) 16
private abbrev bC:=ab (a9 (a7 aL (aj (-2) 13)))
private abbrev aA:=ab (a9 (a7 nPL (aj (2) 13)))
private abbrev nPt:=ak 19
private abbrev aM:=a9 nPt
private abbrev cT:=a7 nPA nPn
private abbrev eC:=a7 (a7 cT nPi) nPt
private abbrev nP2:=al 19
private abbrev aU:=ab (a9 (a7 (a7 nPB (aj (-2) 17)) nP2))
private abbrev aV:=a7 nPB (aj (2) 0)
private abbrev aB:=ab (a9 (a7 aV nPQ))
private abbrev eD:=ab (a9 (a7 (aj (-2) 12) nPP))
private abbrev cU:=a7 nPB (aj (2) 12)
private abbrev nP6:=ak 12
private abbrev aC:=ab (ai (a9 (a7 nPA nP6)) (a9 (al 12)))
private abbrev cW:=a9 (a7 nPA nPN)
private abbrev aN:=ab (ai (a9 nPw) (a9 (a7 nPA nPg)))
private abbrev bD:=ai (a9 (a7 nPA nPm)) (a9 nPZ)
private abbrev cZ:=ai (a9 (a7 nPA nPs)) (a9 nPj)
private abbrev nPC:=ao nPM
private abbrev di:=ai (a9 (a7 nPB (ak 0))) (a9 (a7 nPC (al 0)))
private abbrev eF:=ai (a9 (a7 nPA nPe)) (a9 (al 4))
private abbrev bE:=ai (a9 (a7 nPB nP6)) (a9 (a7 nPC (al 12)))
private abbrev dj:=ai (a9 (a7 nPB (ak 1))) (a9 (a7 nPC nPb))
private abbrev eH:=a9 (a7 nPA (al 12))
private abbrev nP7:=ab (ai (a9 nP6) eH)
private abbrev nPf:=ao nPF
private abbrev nP3:=ak 17
private abbrev bF:=ai (a9 nP3) (a9 (a7 nPA nPk))
private abbrev aW:=ab (ai (a9 (ak 1)) (a9 (a7 nPA nPb)))
private abbrev bG:=a7 nPB nPL
private abbrev nPo:=al 13
private abbrev dk:=a9 (a7 nPA nPo)
private abbrev aO:=ab (ai (a9 nPn) dk)
private abbrev aX:=a9 (a7 nPA nPR)
private abbrev aY:=ab (a9 nPq)
private abbrev eJ:=ab (a9 (a7 nPL (aj (2) 25)))
private abbrev dp:=ai (ap (a9 nPN) aQ) (ap cW bl)
private abbrev bH:=ai (ap (a9 nPR) aw) (ap aX bm)
private abbrev bI:=ab (a9 (a7 cm (aj (-2) 20)))
private abbrev bJ:=ab (a9 (a7 bo (aj (2) 20)))
private abbrev eK:=ab (a9 (a7 bq nP0))
private abbrev nPu:=ak 25
private abbrev eL:=ab (a9 (a7 bt nPu))
private abbrev nPT:=al 20
private abbrev bK:=ab (a9 (a7 aT nPT))
private abbrev dA:=ai (a9 (a7 cv nPH)) (a9 (a7 cw nPK))
private abbrev dB:=ai (a9 (a7 (a7 nPX nPg) nPq)) (a9 (a7 (a7 (a7 nP1 nPg) nPq) nPK))
private abbrev eM:=ab (a9 (a7 bu nPD))
private abbrev dC:=ab (a9 (a7 cx nPP))
private abbrev dD:=ab (a9 (a7 cy nPV))
private abbrev dF:=ab (a9 (a7 cF nPK))
private abbrev dH:=a7 nPX nPE
private abbrev dI:=ai (ap (a9 nPV) (a9 nPK)) (ap (a9 nPq) (a9 nPH))
private abbrev aD:=ab (a9 nP2)
private abbrev dJ:=ab (a9 (a7 cU nPK))
private abbrev aF:=ab (ai (a9 (a7 nPA (ak 0))) (a9 (al 0)))
private abbrev aZ:=a9 nPL
private abbrev dK:=a7 nPA nPI
private abbrev eN:=ab (ai aZ (a9 dK))
private abbrev bL:=ai (a9 nPe) (a9 (a7 nPA (al 4)))
private abbrev bM:=ai (a9 nPE) (a9 (a7 nPA nPT))
private abbrev eQ:=ai (a9 (a7 nPA nPi)) (a9 nPU)
private abbrev a_:=ab (ai (a9 nPX) (a9 (a7 nPA nPp)))
private abbrev dL:=ai (a9 (a7 nPf nPr)) (a9 (a7 nPM nPY))
private abbrev bN:=ai (a9 (ak 0)) (a9 (a7 nPA (al 0)))
private abbrev eR:=ab (ai aM (a9 (a7 nPA nP2)))
private abbrev eT:=a8 2 (a8 1 aD (ab (a9 nPY))) (a8 3 (ab (a9 nPZ)) nPv)
private abbrev eU:=a8 5 (ab (a9 (al 4))) (ab (ai (ap (a9 (al 12)) (a9 nP6)) (ap eH (a9 (a7 nPB nP6)))))
private abbrev eV:=ab (a9 (a7 (a7 (a7 (aj (2) 6) (al 12)) nPn) nPJ))
private abbrev eW:=a8 10 (a8 9 (ab (a9 (a7 (a7 nPI (ak 6)) (aj (2) 17)))) (ab (a9 (a7 (a7 nPR nP5) nPK)))) (a8 11 (ab (ai (a9 (a7 (a7 nPb nPs) nPm)) (a9 (a7 (a7 nPb nPr) nPt)))) (ab (a9 (a7 (a7 (a7 (ak 6) nPc) nPs) nPT))))
private abbrev b7:=aj (2) 9
private abbrev fb:=a8 14 (a8 13 (ab (a9 (a7 (a7 (a7 (ak 1) nPO) nP1) nP2))) (ab (a9 (a7 nPX (aj (2) 3))))) (a8 15 (ab (a9 (a7 (a7 b7 nPo) nPQ))) (ab (ai (a9 (a7 nPy nPG)) (a9 (a7 nPG nPE)))))
private abbrev fh:=a8 17 (ab (a9 (a7 (a7 (ak 1) nP3) nPq))) (ab (a9 (a7 (a7 (a7 nPp nPh) nPi) nPt)))
private abbrev fi:=ai (a9 (a7 (a7 (a7 nPI (aj (4) 9)) nPo) (aj (-4) 19))) (ai (a9 (a7 (a7 (a7 (a7 nPA (aj (4) 4)) nPI) (aj (4) 9)) (aj (-4) 19))) (a9 (a7 (a7 (a7 (a7 (a7 nP4 nPI) (aj (4) 9)) nPo) nPJ) (aj (-4) 19))))
private abbrev dM:=a7 nPB nPn
private abbrev dN:=a7 nPC nPN
private abbrev fk:=a7 (a7 (a7 (ao (am 18)) nPI) nPo) (aj (4) 16)
private abbrev nPa:=ao (am 4)
private abbrev fo:=a7 (a7 nPa nPe) (aj (2) 22)
private abbrev fs:=ab (a9 (a7 aV nPn))
private abbrev ft:=ai (a9 (a7 nPA nPw)) (a9 nPg)
private abbrev fu:=a8 1 ch (ab (a9 nPU))
private abbrev b9:=ab (a9 nPO)
private abbrev fv:=a8 2 fu (a8 3 b9 aI)
private abbrev ba:=a9 nPT
private abbrev fz:=a9 (a7 cm (aj (-2) 18))
private abbrev fA:=a9 (a7 bo (aj (2) 18))
private abbrev bO:=ab (a9 (a7 nPS (aj (-2) 13)))
private abbrev fB:=ab (a9 (a7 nPq nPK))
private abbrev fD:=ab (a9 (a7 aT nPZ))
private abbrev fH:=ai (a9 (a7 cv nPt)) (a9 (a7 cw nPE))
private abbrev fM:=ab (a9 (a7 cy nPT))
private abbrev fN:=ab (a9 (a7 cF nPE))
private abbrev bP:=a7 nPO (aj (2) 8)
private abbrev fQ:=ab (a9 (a7 bP nPV))
private abbrev fW:=a7 (a7 nPX nPm) nPl
private abbrev g6:=ai (a9 nPE) (ap bm aX)
private abbrev g7:=a7 (a7 (a7 (a7 (a7 nPA bB) (aj (-101) 6)) cO) cP) cQ
private abbrev aP:=aj (2) 5
private abbrev g8:=a8 7 nPv (a8 8 nP9 bj)
private abbrev g9:=a8 10 (ab (a9 (a7 nPL (aj (2) 27)))) (ab dp)
private abbrev aG:=al 27
private abbrev gb:=ab (a9 (a7 bq aG))
private abbrev gh:=ab (a9 (a7 bt (ak 27)))
private abbrev gi:=ab (a9 (a7 nPP nPx))
private abbrev gl:=ai (a9 (a7 (a7 nPL nPn) aG)) (ap (a9 (a7 (a7 (a7 nPL aK) nPQ) aG)) (a9 (a7 (a7 (a7 nPI nP5) nPG) (ak 27))))
private abbrev gm:=a7 (a7 nPb nPj) nPw
private abbrev go:=ab (a9 (a7 gm nPk))
private abbrev dP:=ab (a9 (a7 (a7 nPb (aj (-2) 2)) nPE))
private abbrev gp:=ab (a9 (a7 cx nP0))
private abbrev gq:=ai cN (a9 (a7 nPZ nPu))
private abbrev gr:=ab (a9 (a7 bP nPl))
private abbrev gx:=ab (a9 (a7 dH nPW))
private abbrev dQ:=a7 nPA nPG
private abbrev gy:=a7 (a7 g7 (aj (700) 22)) (aj (-1226) 26)
private abbrev gz:=a7 (a7 nPo nPU) nP2
private abbrev gB:=ab (a9 (a7 gz (ak 27)))
private abbrev gD:=a7 (a7 nPn nPi) nPt
private abbrev gK:=ai aM (a9 (a7 gD aG))
private abbrev gN:=ai (a9 nPD) (a9 (a7 (a7 aP nPD) (ak 27)))
private abbrev gS:=a9 (a7 (aj (-2) 0) nPG)
private abbrev gT:=ai (a9 nPc) (a9 (a7 nPA nPO))
private abbrev dU:=ai (a9 (a7 nPA nPE)) ba
private abbrev gV:=ai (a9 (a7 nPB nPm)) (a9 (a7 nPC nPZ))
private abbrev gW:=ai (a9 (a7 nPA nPr)) (a9 nPY)
private abbrev dV:=ai (a9 (a7 nPB nPc)) (a9 (a7 nPC nPO))
private abbrev hx:=ai (a9 (a7 nPa nPr)) (a9 (a7 nPF nPY))
private abbrev dW:=ai (a9 (a7 nPB nPe)) (a9 (a7 nPC (al 4)))
private abbrev hB:=ai (a9 (a7 nPM (ak 0))) (a9 (a7 nPf (al 0)))
private abbrev hC:=ai (a9 (a7 nPM nPD)) (a9 (a7 nPf nPP))
private abbrev dY:=a7 nP4 nPj
private abbrev hE:=ai (a9 nPd) (a9 (a7 nPA nPW))
private abbrev hI:=ai (a9 (a7 nPB nPu)) (a9 (a7 nPC nP0))
private abbrev bQ:=ai (a9 (a7 nPB nPw)) (a9 (a7 nPC nPg))
private abbrev hJ:=ab (a9 (a7 (aj (-2) 11) nPq))
private abbrev hK:=ab (a9 (a7 (aj (2) 11) nPH))
private abbrev be:=aj (-108) 0
private abbrev bV:=aj (-154) 4
private abbrev bW:=aj (-254) 6
private abbrev hN:=a7 (a7 nPF (aj (4) 12)) nPH
private abbrev hO:=a9 (a7 nPS (aj (-2) 4))
private abbrev bZ:=aj (2) 15
private abbrev hP:=a7 (a7 aL nPY) nPJ
private abbrev hQ:=ai (a9 nP1) (a9 (a7 nPA nPh))
private abbrev dZ:=ai (a9 cT) (a9 nPo)
private abbrev hR:=ai (a9 nPs) (a9 (a7 nPA nPj))
private abbrev hS:=ai (a9 (a7 (am 6) nPy)) (a9 (a7 (ao (am 7)) nPS))
private abbrev hT:=a9 (a7 nPS (aj (-2) 14))
private abbrev hU:=a7 (a7 nPA be) bV
private abbrev hV:=a9 (a7 nPL (aj (2) 14))
private abbrev hW:=ai (a9 nPH) (a9 (a7 nPA nPq))
private abbrev hY:=ai (a9 nPm) (a9 (a7 nPA nPZ))
private abbrev c9:=ao (am 5)
private abbrev hZ:=ai (a9 (a7 nPF nP6)) (a9 (a7 nPa (al 12)))
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Small74
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Small74
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.ubQ
namespace Sm740zero
open ugQ
private def tbl:=a8 34 (a8 17 (a8 8 (a8 4 e8 (a8 6 (a8 5 bf nP8) (a8 7 aJ nPv))) (a8 12 (a8 10 (a8 9 nP9 bj) (a8 11 ci (ab (ai aQ bl)))) (a8 14 (a8 13 (ab cj) aR) (a8 15 aS (a8 16 (ab e9) (ab ee)))))) (a8 25 (a8 21 (a8 19 (a8 18 ef eg) (a8 20 cq eh)) (a8 23 (a8 22 (ab (a9 (a7 (a7 nPb (aj (-2) 2)) nPH))) ei) (a8 24 (ab el) (ab (ai (a9 (a7 (a7 nPX nPg) nPV)) (a9 (a7 (a7 (a7 nP1 nPg) nPV) nPD))))))) (a8 29 (a8 27 (a8 26 (ab (a9 (a7 bu nPx))) (ab (a9 (a7 cx nPl)))) (a8 28 eo ep)) (a8 31 (a8 30 nPz bx) (a8 32 bA (a8 33 (ab es) (ab (ai (a9 (a7 nPe nPl)) (a9 (a7 nPm nPl)))))))))) (a8 51 (a8 42 (a8 38 (a8 36 (a8 35 (ab (a9 (a7 (a7 nPX nPH) nP0))) (ab (a9 (a7 (a7 (a7 nPS nPj) nPE) nPD)))) (a8 37 (ab (ai (a9 nPD) (a9 nPK))) (ab (ai (a9 (a7 ew nPG)) (a9 (a7 eA nPd)))))) (a8 40 (a8 39 (ab (ai (a9 (a7 nPA nPg)) (a9 nPN))) (ab (ai (a9 (a7 nPA nPP)) aw))) (a8 41 (ab (a9 (a7 (a7 (a7 (am 11) nPR) nPG) (aj (4) 20)))) (ab (a9 (a7 (a7 (a7 nPF nP4) nPj) nPD)))))) (a8 46 (a8 44 (a8 43 eB (ab (a9 (a7 nPB (al 4))))) (a8 45 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (ao (am 1001)) bB) (aj (-101) 6)) cO) cP) cQ) (aj (700) 23)) (aj (-1226) 25)))) bC)) (a8 48 (a8 47 aA (ab (ai aM (a9 (a7 eC nPW))))) (a8 49 aU (a8 50 aB eD))))) (a8 59 (a8 55 (a8 53 (a8 52 (ab (a9 (a7 cU nPD))) aC) (a8 54 (ab (ai aQ cW)) aN)) (a8 57 (a8 56 (ab bD) (ab cZ)) (a8 58 (ab di) (ab eF)))) (a8 63 (a8 61 (a8 60 (ab bE) (ab dj)) (a8 62 nP7 (ab (ai (a9 (a7 nPf nPx)) (a9 (a7 nPM nPl)))))) (a8 65 (a8 64 (ab bF) aW) (a8 66 (ab (ai (a9 bG) (a9 (a7 nPC nPI)))) (a8 67 aO (ab (ai aw aX))))))))
private def aH:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (WD 33 (WD 12 (aH (n75 ["&je2He1PSFO][[AjU%U~","mS';1EBv$~(a0AfXpK9`","mdPp%ah)yKlhW7vNyK%r","7?c92*L7D4>R}QkFCL~H","KfCCneQHUxmd$%isFJQQ","M$h(z`n/SXTJTL_^r3Sh","%K2=x>TZvUo8Iljj;|;;","}n#^AUuYtC0cI4F`|^+1","pL^r\\d./z7IU%T19Cubm","9ZUB(e)5I7Jwkd2,=*W:","YbtjpFzHGSsVEFc0S6{.",":;]7[^J3U+^%[=:+}q9d","7oIS844A<j3oOMbCnS0~","@u;;O@Bm9FeT7UE3'bW.","rzh|/?~2?2Q]x$Rb=_s9",",+/mI[er2Lgs*ka?vjv_","6ePmOD%lw_b%[OA=k"])) (WD 37 (aH (n75 ["&thSmMb(}^J6`(+y>ULA","HmDuUKQI$MvxC:xGGo)K","mcO%%)Om;J3RI\\ffSUT;","#qsTN;9/h{&]W86'.(.q","JFdtfPl20s/0H?vF.mFk","6,muhL}fgDB(I%ii}cbu","#l`lk5.`11V*Pf98]d`{","kTqqs*~J2GGW<tqFsC[`","{hcq;aO@`t]>@})kt:Z,","4z}h9)jbqC)3+/rM{dlP","w`Hr4@:mqVkao/sWa>GJ","f':.~`Xg*^E5{]m8%c>h","I8V2oq?#&UWo}^AY=%<o","8fe<NJ}q:f1ju`x5vXkj","iar>z<8nl8+U{RC31$tr","nhuf}<uy7WZL*g.h#)'A","eA&4_<hbaZ)n)Y(nvE7m","rnqO&*1(jsME4Z_SH1+k","tAzZG'[TjIQ<sMU&vhOP","B|.AS}66*v#g0I(dw}/e","?)KJYcNT;,8D:%8<9kG]","Uw'MTv|XnaCF\\larmtBD","tQMvB.(fP;%MQ~:{2`v_","7'JUa0xri}EzxeV2AEw>","2uXP\\HQ1}mJ%Rx\\q@b(U","S3*oH77}TN<;}OyxahdI","ObuQ6i[)}17w0/$;WBu&","|5_,U8u<]>1;;Im,eeON","u:IzdF&d7N</b<ZQ6GGL",":k_Xeo8KJ]<?`<'m=Vry","@S24pW?Ia)<;jI*kF+{P","9E}%@qDRWAlT2E++qDY0","w6Xx'U5qH]JtSlwZp^n&","H/F5;tq[E}0f@0;*<+I;","r~`}AKgyYh`Xbp%)G6`\\","I@lsuV9^wlIJ(CfE+'W+","g>}ehLF\\ET<SH`LvuxLl","[ERFK3{&>{sX`6iv|bX;",";Jl4*5mH(0<I##cDzN9U","BHATM[U?/9:u&pSM/&sN","h[xqE5[;`REo|/Kf4`rM","WG+g$n0%BFYL)T.8+#n?","y2<)Jm?3sT$s:N~M)Npw","z@FgNyY*E'0U}?g.SIG6","jl:h%Jt/+86(l(i[}h>'","EP0>,&V&|goXlDYt6Yc&","T=7As=s5ND|\\:6AyNhSU","p&9JWXEj(^^[]x_M$3YC","ad<61)f62t4N:B4?$vpv","I%3~^*'kta.TC;Hvf*L\\","dTO6=5mFehbIL/y^22Hv","w:{;0tn{;?Rwx+09[Y=]","\\3S?7vJC3s.#3AU~0u*F","c89j^(uYc+~iA%3vC_I$","`wQNIf{1AEsBQ}FxZFlJ","5vU`Nc'mB[6=[onFFzYw","(}^Wo7n1DsCe<+`zF.>I","]WuUCSW8zi1DOR>bsv@i","W<g)?~'~dOlPxFP%jj3T","n*)g_M>LtEQdE1<\\fMIB","@H:&jg6by(>CNF\\22EC0","K>8Q$+_hMN'$m+{0yM_j","F+z$R$y*eW6TT5WpH8}o","BI$Mgn90E*qOQDY<*j#J","a,ZiK=u/j/Rm+rd/q}D,","wO;.CHt|0./Rxg/fy4h0","*N\\gZ}VWJqR*tyZ9aj,>","vX4AV~NzgBS6M:w|b=W#","juw`~SQ*j]k%cGQ^s)_8","j)'~7v\\8(H5o<YFQTrfT","^D(>.w~[5:Ldl=6)Zi6<","H%xNuwR]}3a1aTj:Hd0m","uKI^nh7a]rk5Ol?%8]1W","YPc<n}wQ1JA^K82DE=*o","*\\Ro983='?Kqf;Eg}lDA","Sa{g#x6j3Vw>wS7j*cln","d:xaTG/TZUV<'%cz<BMP","g(T;"])) (WD 52 (WS 13 3 0x41a10cc808) (WD 32 (aH (n75 ["$(33sJ>'rq5lN?*3Y9@Z","3%yl6+`PCb/90eb,X`7Z","J&/dFq'b;gZ%#V<EIh?J","5>RXK]'},THNiI(>uajE","L}Y$1d9AwaL0k&zE]DAZ","dvka5[H,V>`j(7^O<l`j","Cuipg13\\Ib_t%#3>pN'p","orI,/D;mNKvqtA;pT1mR","$*;(1aJB$#5|*OY9:TH5","Sfb&qzQO.B/%h.EB&`lL","5)#[p4LG$_j~1|yv2/?_","a><x~gMH3qPbbNyBs2{?","'\\qh:G&Bh{z>fWuxj+[m","''%)8u_5C1hwSGO)#yKQ","g99o`AB@pUbw~N?Qc;&I","Ms/XEdPQGXWf*0Gn9tMD","V.aHw'F9dYDdHY52.R:=","_hnxlhscu=H>x$pI_0kc","|2kc/4e7PZ4Z6T[v^=3O","av7oJKxD2SGO6?6~/A/`","aEs@Fgv$f9=ihQ'3hGoF","mYB$mgjB~Sg'IhJ~R8(r","m>omgzVn/*5|/xy_IIkz","a2{v(n#;FmI9OiR],K~i","opa?t`.31Oem}Fsm7*[=","0:9[#>%p8Gnx:/sfg\\kU","IXdxK[@k3[~%ZwY;5l2X","&PQ]=592^jbjcNGh}:t]","v}Y5c|I(^@C}#77b:_+V","nz_`z=KfCv>O+Z@5'@bp","kb.hn7.4H7}bA`6xyR\\@","[9E%}W20L\\HN7/[LgRYn","cxo.;ZguJfMcIm`4KCQN","=Ol.*mC<#;PJGD}4d:gB","e@Uvw7?<XUVB%&9+g0(a","EW%y/~ZZK2Al2'eJEdNN","~?%%m|&/_S<QrKN5r=Ff","Py&&Bq\\LWzub9]1@8L{6","/k]KXWCT=f,/Y&,+t]1=","`H|]g,@G[u]*bc[M]pi7","1xTOVf~v,a,kqta*kyV'","B"])) (aH (n75 ["3T;N*oZ'cj4&v|)[*TiD",")5GP<4<W'\\1qk7>4$z3+","bo*cn&rNY7&5C~ZW0/T/","R*_F`tuSIF|0@Wc`*1dD","'))m|Pik|@am>.vTV`9F","=NV.]=YOMI`<7n.K=2N3","Y(7\\.Uj7WXA/6\\~0mm]9","%),%VZz+$#ERW%TBB)Wx","C\\)?g>Ov@F6#+6<=:`ud","(*{d9#x>I@PtmjNH*CK=","6^|5H.w]$_Qz%EI4M>A(","Q=cFWUja?feNng{P(\\6e","7S[Wn_I8*Jf[S:s}*HB'","p=e#*?F(ciQ+]?~]~2h)","jMu$H\\3y1Qm\\&R~5CR[y","87*QB(\\u7NqU:tF~j]W\\","76`dH#q(zhTjG:3K+#nB","E'1sKcD+t~=c%4Ih7FAT","ug8Oj+dm(U<+c3UC6<e<","=k}_GQhH00_LzRg$b}T<","4Z65y*PDYIoOyK3#$<=d","?v/d5~ha2}|_I.m;E{4%","iIal8/`K5O5@4g5PhSl@","BzfRx7w?oR@xR8G8.<OX","/URlJyS$t|x2x=a0Vf?0","L3{8CXE?onJ5fvUyWe6k","S<_J\\%Nn5&8T<g,3z_ZC","~^^}+T87?PIOU?e[`fyO","V+Ok=;c7{yH&r[\\%y)<`","m1xL]d.1v2GLK6so/#My","*U9Fkfn;59)Kk,?Mmgz&","iUq2OIaAXD_fXT.c5L&s","/fwOood/ZSoQr~+aDp#'","N\\&8GY\\a<rk%3O/*VmD5","eupjgTsIR,X}U@}V'pAd","&Q3j<^Tc0r\\`rOa@^C2u","H<5=hIQv;0&*Vwq>(/F=","afXynm<Lb45VIfx]qN3F","XP8;i{@35:[/2*8n#%Y)","w/es(>w+_]qbjrYLW\\UC","'`8iuVE0vaof3'?xn[*v","5mK<B]+;f3p?wmFf1]+>","c)Q|SMf|8Mq\\XbbpDEb4","o,jz%'f=|dlA'e&>#oFG","GLvL\\a]7\\?R>x,W3cn(R","T;,Ll[w~+6|=]Ns#3E/G","wTkJIf0&0?v+B\\Q39#KP","FDZ/^`;k7<J*OC34&#QK","JB2^vq(WhoIa/.1EKX$v","nmVeY7s`rZ}WZbCS~bj$","YUr/FQbDG%i>{N2&BUzJ","1?;a3[x'8|TX?z+vi46b","T=i=,st(8~g8uNJhph*F","Fc'g;t4I;(bo6}v_&q/*","~\\/7mWKvg~xDF>Sc0Zn`","~Yj#Kp0rW(e%3R7(,U3b","<cge(Cj"])))))) (WD 32 (aH (n75 [",v|2v$Nc\\kN,6wex.6n%","n,zHPZ:LzSODQb+^y)=^","<HbbS~3HAa4>?dmh];a1","U$LRH=K)SIJ[N<^XfM|D","X1\\l\\fm#QN(a55xxjW5F","b>I[?z)pE2SwMb(edE^0",")>wwna7/x3~X$H:uYrd5","=6D.Q;5k(,IKZ~`=\\Rtn","i9*KQhsb:u^h'R`&_;[W","t3QSuCZq3Q?,Yh%Lj{S[","*hgkMSMpU3~0`i_0BdKy","_thtY9b3wcM+kF]5tgr`","aD7P~De_Zx{H%fV#Gn0[","l@/[aLS$/2lj0oPPk14:","{qYj@n}xCd&;2D+&Ro;h","4?B{k[\\~cHSI|Mp:z3BI","bc509tu^_#eH`&N^smMU","WKAG`s~(%(0m=:q_M$4M",",mN\\1(nU05QXVDl%/hIf","[TSRST6)l;h&GHpESQ\\'","c/IDV<d@nK~w;s,Wb>}x","ZUma5&6.Ip\\BP.DjYPu?","S\\7r,SR7Wb.mav/6m5~e","1HI'ChV*G|uoctD?wr9a","NWy?o.GT#,lVn%r`w@sT","();G5xzaqthiDSI3C&:5","#}15B_+~;FjX`gbm66}[","Cgr[6LoXG)`t/e0piZMa","]`E0yTbWLfdDNaP8^N/9","#h'e}L7s\\zrZ]BNm[rJA","tg7rT)d=)d/`J|QK)a{O","'(U9GZ1P}fe6\\Y:vD&|0","*=C^Z>Cbn_Yw)#:UDi$n","),PA/IbLTDSIM[D~:h/O","_AjU<,,H(DV`^b'vUD3(","AGARSPX#b%~G>14__n\\\\","\\;[z:gi:\\nrh=ZPMvOFx","K|@xd1hB~/O}a2wn(?_X","Kfe#@vW,.e&s%Bm'fkh)","3[z\\^DJYfX%Bx@5^sX9B","&Q(=|X%4r*:,*,nh_Se$","O<+j6=F1jg^CAdy=&}`a","/&IU}#([pS@g7g>zi6H_","MRb9A5Ug[n;9m:R|%In}","AOh8%GTT>tb[rrY)8lo|","\\x&x*GuK*U9{wEww)O@*","$uxilFAn{`yH*z`P[Xyo","v>Ke0,$42.x9PC[U[HF+","p#0w[gjtT^Z9BnYo4X9$","9:aN"])) (WD 52 (WS 13 3 0x41a10cc808) (WD 23 (WD 38 (aH (n75 ["%:m45$^sIjeoU%wbX&j`","ce#1cisjPOrTt:=X]of/",";3nLzpy1blqJT#U:dr0;","pdc:(q*FH{bM{O&DQVWL","NiZ|[z?Wt1l\\#Mm1{TD9","Ui=u:+xc_YC`z9~:]F|T","v9bS$?1s;NHa3:;a/l_G","coI@GeA*C,YK5=Ci4dH^","C,;0&WK&OnXZHp>eE8vH",")E.?Sw;r&bU?r4b&8K.A","g*\\U#SOx9gfpt=:>9TyZ","[?7p>&r=.QS;'gWu\\n.K","|ZuH>KCX0.+bkG=PeoM(","HNm)8Y%{X%?nfsjsG%b>","~F?68D9kJ}|Mi}Q<gNr%",";$`u=U}yo_\\@yrt29^Qz","xl,8p,5\\L*{\\7o*^(d33","VJ<*XKPS+_k}qiow5k|p","IP)\\Le=:(i|NRX@7a,3)","`[jYPn(T9r+bmUKb%0>n","l\\B{^H3(WZtq;yj,dtD0","}``odB3hN4x+sk_nU|eR","pT*ynJPde=`W5Dad'v+r","K=#|5rRS[vX[47rI2:Nc","A*9uQ8Yq\\MamzFa=yDF?","/f#iaHN)@i_V7/Yc17e}","+s4lhv|jb~5MdXFEc]uP","SE,&f[:/SPe}c:(ofKUi","q>6>1vSm)SVG.8OLT4|Y","a>7KPM:(3c]u=smiNL/b","nm\\#JpJ$AV{RmEu.;#?k","Y`zI*:mMXNF?~58b;H($","r?DHpC@+%n+^J6+qg@z7","V_3QOBIA'V34c4^^cm.X","+I$pl%8|NxaQ?,jJbnN5","=xx%h13So|Tx+}5'{Y~Z","w+[a;Cz+*lVM8C)',yP+","{c?SFLM8Za2B9{KNvH]>","82.nRUQ}0@F'a+b\\O{%R","(5e2J0Xnuv%*T96E:nkr","\\E)VYnF'^^|zmBtkTS#a","sm?Q/=(),.P;EBgqL#s&","aOF'y`Mxr,33zIn5v}w`","7Z]C|.rW_5XdJjsGse_c","AGENkiC(~t>/O1x`U9pt",")HlG1H6Cg5:(UTkny&[s","wk|(LUS:6*sTB=YeG'%~","M$ZjpeAVXLi@Kr7taqRS","h=@cnH?%,PWl1Y>e5%Gu","iYrYXSoqXr:b2]XqwifD","]4q+&&m+ci(S\\:XvrY.G",":Y%'ZT*Vu4?ij6.U>lm/","zqnMjPCvWf4d#}1WlSPE","][R2\\6McL2XszpK\\qFpe","fkp.?uN<5MdP_/]cWgkM","gYqnGc9)jFD1\\[~FcD'H","V>y&|4H1c(03`hv(Ul%%","mh9Usti]dN4b@AQ{zeVp","HkO~3ZQ4yiC)_I0`<)Z+","d'b+Z,kzc:$H+/rWth4b","^#;TT7[8`8|,U\\yW*Q$,","DaQ6uZ/ca@_hl.s6;s3?","fIzyXb%+2]aWhw/4,qI)","5$Nr<[Tb<|&/$.=SUuue","a,{`'Hrqegev7gCF)ijV","o>IrQ+zm}Xk~a^X'()#Z","12_Zp5yIrnlgnhS%?+^h","NYeMbYNsh}RWqIL$2,i9","gYZt4+K?nN>FcLd\\iGXU","z$B)A5=:,Y0<aXZz)F[Z","^5%P3.tbk.mrl(\\v@6C#","IY(]RU'M7XHVxb5@WaZ1","<GsuOfdbi*NS>S*,rQy#","IG>/on'q2eH{[?$SKgXJ","&5+E0R)8+7m]eu3p8Sz4","~5q/9|cCf8fBVw${X<q&",":PhJN+v)J&:2ACYCO4m4","$SMK0>0j[0}flU;+CueW","]qyrWo%P9>8S{V1L'?I=","`5:W_rzLji]v.G8c09Pg","SBz@'J*9?|}lmh1/]BF,","2t2`u'5qT2f~y,iE*@=&","%Uga8+ZDtY>_:[Mbp((W","f+Y|8i@Rb),?Jl\\c6<zt","Yr(h:Eaaqk?g*cW@^G'[","a[C0Efhk\\M~Bywp]w{H<","60Vpa2`ji++qrA?d)6o8","c_.^w,0f|HL}Rx*{'_[&","Q?)1`xiA:cU5J@|m{LkN","N{=|Z$p<\\)(t=^Ip_[dk","io}peSgGQ2^Xo?(+?WRQ","1ZpBy>Lz7^Cz933"])) (WD 63 (aH (n75 ["(mg7X0uKu?umnUt/q_A{","bMBw~<F2ZZQtT'BhP.c)","_)$O9vu3h[W[i1)CX5x'","3hk;LiW^+ucmtBW@qdk'","CTYZPLRa*4z+myPnmoU1","0Bg;f>2'CPlNaV`x/4D(","_~._R:MfOF][xOK5FIDj","9>MNi2D$:gXmel3agX>]","gTRYnQj&GWX5bY9lJar8","Z{4)N.>RdKH`YP`=n9V5","Kfl(8pXJG0\\%(Kx}lnK'","m{P^dk$R*u`V'h%OVvon","h_mlKm*aF>=E~2Cf'1*\\","IFQtuQ)@$YB];%V6.+.f",":OKD`%.y7M%FsRR<V[__","6C;NI/t`)\\72Vm8H*I6S","<+)zSV3#yNYu,#9%?8Dk","+vN$<Oh[Vu|Pixe)OcZv","JqA#ghuK#&uTcEHTuP{D","YL\\8D<3h8~827D^t%MOk","_;6Z#}gKA.,n2f`yONME",")52;:8/C^>z0CN`:8^p#","IRdi;}+N<Ev$n%kpDB.}","GN<{=Pu`^,RQ|i\\~'(\\)","8%4l&@e>R+|~6(T@)p5L","0TB9z<S#*lWaoi64:F*R","oK(qRqNp/+Y\\KO)}C{:s","\\|D+<S&E;)AM*3*7YRKV","7G57B<@2CN_/[qR3SZ+{","ue*Ubok=X>xhKx1O4E$?","VzBz{^GoVFxO+wDB81>~","_*7>Pd,]<jP8?e\\[A0[[","HX3BvR:/Du86qqxq1npN","K_zUZC{og=+tr#h=>hdL",".Z2ETu6[#|(uK,`wu1n3","]o^aT{SfB(f;iG,`%fdJ","@_X}rdiV~bp;@Qmjh^4P","4:ZoHvw|<'0_C.4my%@U","t{};U`83{.O@)'3lIMwp","}j,SBHn]oCZsT]'*R(WB","_;8`rjJuPx5sY;1z?oKr","@Zi4Nr/<sCkn]k>QFOub","R^C:}<rY}<v#zwF.1zLf",",eb&qdv#E9y&%%,O=$<?","pdR|_fI<4hKEXgXy1/xy","p9Ezo/f\\:Ic5uQDo%vcV","e6B5:Hp9dvTXP[LRJTU0","uQGy[i:pbM?z{O2ozmX'","w?,k9?}c.>E@s&Qf|6;C","9#4G9RYF7eh+;_v9W4OS","+XI[jyLg\\`>j~j4\\*w5A",",N/{p=k3J<i]de<%\\=u?","aL%nfVd^E*hI@ssMfLx.","zZ<Oa(t$lR&/L]|M1}hw","CvGfCXfjF%9h'FP>_sr^","hE\\kk`IxUr$GH1F.xPRk","1R='#o[=1(}')H'mh8zl","*.~^5CI/^?@D,hCcB#1R","%#,E>DN0h3|9,O?Nw1}&","#S7Po<vs:;='LO$$>tuC","s5Z:*oSp]V5K$rC_`ba=","=d.U\\5y}5Vs|iYTzeL)^","~6rjCbx/sKA{y,'OXyA_","0\\[UUH3]:m=JO(aI;t85","rx0}`KCk|*U\\:co$@7Z'","H\\+>~5rn260XkL+Y.ty*","Tk4{I,%]l^cvkx&|c&QH","dDn(l1.E<H6o1.L\\IFj/","IaKWPm@4%0=`W/~;<ttC","Pw@\\N,S:xh;]$NI~EAj9","Q7Ra1<PfO'7LEZu[|K.4","}nU#@`[gFs:9(BUK@)#{","Z{d(x+f@oTn6Ve3r+[n}",">_J*j`GeJ.J<c0.IH+)a","3M``u*Ct%z{\\mzq=ZiX$","8Xp6l\\ZgB$B?3wER+ia1","xNFt'1Tni^eY''NT\\TQ*","Gf'(8fW>.?|po%.N|nKd","TAI0)p+AMh&A(&TQSj'P","zE.^z0]M&64MRH};alcB","f1s'lP}pKhc@P|mmZEuP","PdBo/EJn~7h+w]u76=JH","wsF{}b4wL9@U>b+tbU%H","z<z?SXY3/@ZkZ7?Coz*4","I>4(Jr|5?w4DCbc0lKYp","G]@RX8E}\\NE~m=uuSxg;","S{62.,69>HJG&RcQG[A1","q(@\\NCx8+<d,`EC*Q1+T","~W*|+J+m/rZioP,GfU#,","egf7oj#$CCauF9`ZAs\\#","v?,Q,DV\\oI|AY,Ig5bU=","%f+z*"])) (aH (n75 [",d'2C7La@UOAg&>=Ry[H","rP.4q`Sz3~:4ik|#qdoB","Hu8?I>$*c[>e6kKlzrJ=","C5uetrG*g}_A[w:ZZ(kh","4?C1F;1y]N,x&4NfaPK?","/Nh`@B>2.DW.K9rr^ucF","yjd@{v9pD4ht9@UJMUUM","*m:*P/gL{O[pl2ZO=f@.","uYx|GnmE0tLRX$oS+5?0","|}ZCp/[gT*|_zIi/Y\\k5",">=(JNOt[v60/ZZorA5Xf",">Igt#_&AD'Y}?GD~ajA;","M3I|#&$b:1CAry,_7@3z","m_p?JaYWn?Itr[O@ckmZ","^HTr\\^6U36%/&'W+8p&5","Ds|7]pLyw'u~Qc;o37v&","G/8}N,[hlj<x{*]MFhg=","o{iZIq=?1Fir%x@5iggz","9}X>'/#4SN]D<8Y%(X$k","GnF|3$y\\y(^0F2YYD%'$","HC:nR20^rKF8+J'kFYW>","pi/W6Lgo<:^\\pf+3ME~n","T~KJ)1B.'7SCPztQB>lH","4?o{IarDuD.OP#?QdO8V","CY~He\\XC*U`5$yzj+g~'","_pCG#XCWR(YN#TIMh~5Z","}D>fLX<q/:@fF)|+*i9[","4]8gKJlS3(CC1nhQ{+uU","x['=O1SVx4\\bY8W)RUOQ","I|VT$*hAHtmGnZcGtGGu","qdT$?/kk@>ld[R,^|~mB",":pW_yQ6]lnHLiRH$jI\\_","f_Oy^Js#EhN0q;9wat?6","aBf6w^{5ZC(hSRO\\$'iS","(N?y?'D$'kCZc</3E[&S","mW5isWN:b3xX5ESCP,4c","P*;seN'c:od'7;1/tLM(","+L={T@=dEC<8V[;(X/A[","Uf\\Q>iP3<Fd&#x0u'~8_","&wEcm/`Jdpk_gZrE%0fq","5,MnS@:#I7Q]|+{D;HB5","zA6[0'|U[0@TrhKy$N>F","a]rg0n):$c1`u9*NKjSL","O?zx;V8T953C4yK)YE%5",";^w:w1YiYM`clI*ERzSV","Q[t6ZiQY*zmX^%g~NpHf","eJLXrutUBrXg.8lsTj?r","'_|Yj;S(<0>^,$%RhDLC","'?\\mBW\\w6Gq`V32NaTtm",".VRE0j%gxw(^kagU+w%y","HEKr^g{1qE]w;*~VCch;","Tmbl(Sz9De4\\k$PL&&Vq","y40s}Ib'LEURLri>gl4(","S[diCnZq:YabKRvWTK_8","a3t6<edTmb@p/)A$S9Lz","8=|>hMawnhREFgP1,YG$","P'u[9}MQNg@BN`vQ]%ER","Vw{G&S=e$7=2ARc^FoPd","uFX/m1',GR4Uk6JXw;=/","HZH|2FAntb[\\8G{WW>$Q","VCDtDc0h1COVtKZ@|'mC","a;sOyN*W&zfI8768*BUW","RR/f|#{m1B~_W*I_G~D`","USS3LJGepLIia#%]wBw}","#=NBu;l|`v6~I^#;Ssw%","EmTgEA>nkyx)0@.?.eMQ","Lg6jG=}O=LjLy^EEPRG}","LkTF['tC{Wc.`4$Y+8ub","CBB_a_n^ky,@8&KnEQ3J","w:n4fRPJ~T,v](c}Udq0","Hajuxb[o(x%5RjU;9,O=",":jm?//}6X`VqT\\kj/6#(","LwpP}~L5{jsh}#mY0\\7y","PSb.@ux={5rCRC/V5*+N","m[@Ai5e(ij6U6WIw|uL_","sY~d9)@V2DuNEJfKJa9p","$AhO~N<}tv@M[Ac6FeSj",">U$Ir(_=+7hXK.bzrk**","9#}qK$Y1T^N7i#%kOpl*","obmdL/63[2$oCFcq0:+i","gQT.&sQ,Q<e|3NJWu&sh","a*Fv.LZ_>Jt0$M^1+p=C","K8VL^[$YDp5lc<PTf+2w","\\w[JND^\\`nmw./1(ao+Z","K`hQWH4{?^~JV}Uw\\T)]","#9AA<NI`tU4R2D3;ic|Y","8k22'(::XH%/moO_9?6%","MVFx/74mv$H^)e2c_tm?","=WkXSy?4E28?m8%*q.UR","7QNh&^|sl]8c.MF=v|q9","MGl^IXD8AD~k@X5%<6Xt","f3TE*iT6?%Jc1Ur7hQs]","FzXdgiSo65X76zL'WM;j","#=jxxDL/`4s;>oX@[.yN","pXm6BxA%^SY>8E|'x0hT","BnL$ZUquW>&fV.|E?n&W","`$LWXLt`KcBAVAL?Mf~R","omQD_33/VVp+/s|SmihI","<"])))) (WD 11 (WD 12 (jI 1446802 0x189e815e0400fe63cabb85776aee15dd577e4c72a3e4ffc28fa41755de55dcbbb9) (WD 39 (jI 1577876 (n75 ["'vKJGP.O^].>u@x","AL\\X^tBJM>p.cy`","WH_uH0vL~,`Mm"])) (jI 1577876 (n75 ["'vKJGP.?;CN}2UW","rk@&$QUjfyPgJ_~","PklQ5rGw[#Iik"])))) (WD 63 (aH (n75 ["&b0@_'T:ZK\\ty:\\eV%x.","aV@NPo*3N`\\&YN.Qo^%d","|SD9\\lD;7Cr`CRWe`moe",":}XKmxKy}6Hms<}h*J9.",",K`IjmEJcH{.((95%T<[","*:lHXMalwDaWnw1O/uEh","h&zu3|EK2$r.@z4gT3y5","V7ItMk^Vh'u5RLS|ELTj",":t4*{J5l$6MuXL7:'(4t","aU3~t$BbYpx:p4{2F{u>","p&)^yi18i&OyI5Ih4t6_","bI<I[\\EgZAlu~5y^1h*~","?$9GIMz_7;15b()'BAbF","'Un3U}#BQiOeDVsP<0#l","LXT\\JSI6r._@z@q|j{?3","?3B,6Uv(AD9<6=H~Xbyf","@DA\\`Z+OH2xhJ#76VpPi","/b{q`^8.]:5L0CZ,KI=[","THs$Kpn1VHcLW7HJ%wPc","Y%}wmnc<{4PKh.V1MQbb","fe'Xnl])$a1.w&(5'rY'","N7U&:CcEs+t}Ih[JX31&","y72)AP}:tt[F#2lCV<Hv","WVkHPVJQ}2UE?&lHf^x4","K2.XQw'xu~N~vZczO6k5",".|O]H=]xbd2%Axt#Vv|$","^:hL^K?_z>4c'V*v0W@~","YDm(}Ld(_.FaBeLkqG((","4r0><c[;c:nRM+`VpY)j","#vxgCfoYJqQ_8hHYBzDd","nm<0Q.B.Vk{R%W#^D#J)","&cEv]SV`@$o@]Ei,(}c5",">Mp}sz2vEP.oICf^H}Wl","7C$@,Z6RX]$o0evrRe3]","u'l@f%P2n7gCSwRE0b$~","$iE+VHbb.^z]NHMJC#3X","Nh=v1N~zTbBIkegla@hd","b3{ArjAw@Ra@{2*Q{(K)","6?HZ#&#\\)a_V+l~[`;dg","86q9yjoiRQMeBW6o23)H","x~\\lHp>wPl+rof:9]j#;","D(O*Zk}z:[w|DS=L#Pg[","n}UPAW2VT4P}Fzm=,T/&","tqG\\yl9`w)aLH]9,[X}l","NEl5Fb`^"])) (aH (n75 ["086hQX[eBjwF_5=`Af{4","u[]n:7b.)9<xb_vL/,rC",">?=THV,;5}Xbl3>l::kM","Za3$p9E){>8_l~4Rk'{,","XrX8O+B`dN;[iF29D3%,","'Bsa?T/o&~IHL@J,ecf^","'r'\\mDL+9SvhmV@'j^JI","@#.KD?O?L~pLo).K;Z?M","UB/O2Jj;,A^YVkVi8](K","x<XY{]r{tm_0^zV&)#~W","Y*w/Jy(Nc\\M9hR6'6J02","d@_q`#j+k6dPN==XVPU9","Z`jfH[eX3&%:x`xPwt|u","LNP)8yz<wAu[KQ0~yYs+","{TeSR^p)m>dUkKy+{U%4","@$WNXY1*g|}IvcE#_F[d","2xnqy>`h~{WSjh/jh[Z4","ZR$$yFhSK3uRU$oNQH8|","z$9J'L8;q*ciyM[u24{^","LogUrJNY%>V@NDK]?T:T","9Vy`9A9u9[P3x2';*_TV","HZ*$NTh\\O;Xn&hk?<pNA",",@^{VKy<pYtd$~VCC`~m","h+%6JV#2emTB,bX4;pC,","WoxH@rJr9Win=|IN0[D0","TmVK)wKrifVwCG.=bVyt","PQM(#&mvM5)B7m0PNd(|","oa2xfcYX;poi;%>]*&|,","Ut:mW4TJ:0]y8@4<C+j9","P={4S$n3c<)yl6dW{$/P","%sFj)'MZ].5.AQ\\+pcL<","sl=7zb%@D<^iNaI.k3&\\","6rtvQgN$;(C@__._bo0'","6<U<o(cRc\\4;w]RS)9Cc","#8~h.F{+4;pm&tFXRQPl","a`)J#MJbmy_cLzN3_YN5","q65$G8|HQ|7*<}Sn^~}A","jtW&A0=t)KV,CPcu^2nv","e[)~tz9c=pnvlWxAB{Eg","Nv5TfCAfc8j&ZJc`NP5i","[<$cQ\\`H$e71MKhz^(e)","GA3M>XoRbK{DZt{%tzM+","8QN^~JL'j2#u41F=udU@","yj}8()&Fj15ycva344vL","^Ie[_wAF;+;.Fb)9@fFN","YROA|NJ_v[+Ci;tuN_`Y","@x@:0~Z0f]~A;}V'*ib|",".8jw|&jS>hi6O=M>[`J5","]SBfy/@X%\\F+$,GmGzZv","JC1c_rU>:gD^B`5U/c?q","i|IK5blMhoRuU=;pQd+6","y5E:SU@qAG^Z.F9=cM]\\","$^2yAvnu(f|XAgt+EmGm","R7QF%EaMFt$+9My0`mDH","sv/g&g4(QEN5w&&R|NgV","'^&g\\3KvxGa&.&T,y|Fl","@Coa_^nZ.+W%4zBe.d:q","8~GM6u:xI+BJ&hDF9TiJ","CxG*NtCt^+q(=Pz&^Jw<","_ZW{HMpgx)0B%_%(}T`%","&[Rc&G0_Cu}?.]Q38v?Q","M\\I>6[>X)5$}W6^1@Y2A","l3K@p:}c$h$x/YF5{]Sw","IP>XsrVzzS6$'y)DjFWM","vu.9$:%C1Y',zG;$O$za","4,0?_u`0:xiw:x68N.4,","m'ODgS^'rRP\\N(NMbtn?","ElvxV/s<9.b`@s`;?lk)","L{kZL;3ovt5_UFko]aSS","xTviD>wL7I|[$/.0eF0F","$njuD}Y68hL9_>qh|hYx","RQ%PGi09_U[gU<*v8O\\F","`gPG'LSdQ&'XfLr7&weu","S}hE#FIXR]K/=f7Y*4Ct","vLCtnAX?]l84zessvX9i","sb)AUe6km|I>%):goDD>",")lq/[4|s#j3\\CI,O{>FA","*c<1YKZ|P?Sru[KV\\f5V",".D/pdY\\Y7vg`]a*:Ui~@","/YF,=+lFr[Ia/W)rSJK?","5348Qm4]<9dy)ZLW_pnI","(ssy.qfL?Bv+U\\[eW|#w","B}/g.*9LR$:hN$cVgm"]))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .zero n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*1+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*1+184*0-1000*0+300*n.middle:=by
 by_contra! bad
 have f0:0<=n.leading:=by
  have aux:=pr.leading_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=1+n.middle:=by
  have aux:=pr.middle_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=1+n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.firstNumerator:=by
  have aux:=pr.first_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:0<=n.effectivePole:=by
  have aux:=pr.effective_pole_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:0<=(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.effective_pole_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:(0<=(-n.initialSource)\/0<=1+(-n.initialSource)):=by
  have aux:=pr.first_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:(0<=(-n.finalSource)\/0<=1+(-n.finalSource)):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=(-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle:=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=(2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle):=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:0<=(-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=(-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder:=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:0<=2+n.determinant+(-2)*((n.effectivePole+1)/2):=by
  have aux:=pr.determinant_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:0<=1+n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2):=by
  have aux:=pr.middle_plane;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=n.crossOrder+(-2)*n.crossPolynomial+(-n.secondCoefficient):=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:(0<=(-n.crossPolynomial)+n.firstNumerator+n.secondDenominator\/0<=(-n.firstDenominator)+n.firstNumerator+n.secondDenominator+(-n.secondNumerator)):=by
  have aux:=pr.cross_upper_first;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f25:0<=n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot):=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f26:0<=(-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have il:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have jc:0<=n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iN:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iR:0<=(-2)*n.firstDirection+(-n.leading)+n.polarOrder:=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iu:0<=(2)*n.firstDirection+n.leading+(-n.polarOrder):=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iW:(0<=(-n.determinantRoot)+n.polarOrder\/0<=n.polarOrder+(-n.shiftedRoot)):=by
  have aux:=pr.polar_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have ip:(0<=(-n.determinantRoot)+n.shiftedRoot\/0<=(-n.polarOrder)+n.shiftedRoot):=by
  have aux:=pr.shift_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iY:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have j3:0<=n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator):=by
  have aux:=pr.S_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iO:(0<=(-n.secondNumerator)\/0<=(-n.secondDenominator)):=by
  have aux:=pr.coprime_second;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have io:(0<=1+(2)*n.firstDirection+(-((n.effectivePole+1)/2))+n.leading\/0<=1+n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder)):=by
  have aux:=pr.polar_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iU:(0<=(-1)+n.firstNumerator\/0<=n.initialSource):=by
  have aux:=pr.originY rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iM:(0<=(-1)+n.secondNumerator\/0<=(-n.finalSource)):=by
  have aux:=pr.originY1 rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have jo:0<=11+n.finalSource+n.leading+(4)*n.resultantDirection:=by
  have aux:=pr.zero_resultant rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iQ:0<=3+(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator):=by
  clear*-sr;omega
 have iS:0<=n.finalSource+(2)*n.terminalDenominator:=by
  clear*-rn;omega
 have jg:0<=1+n.determinantRoot:=by
  clear*-kn;omega
 have jl:0<=(-1001)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator:=by
  clear*-bad;omega
 have iX:0<=1+n.effectivePole+(-2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have iz:0<=(-n.effectivePole)+(2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have j5:(0<=(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))\/0<=(-1)+(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))+n.wronskianOrder):=by
  clear * -;omega
 have j9:0<=1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)):=by
  clear * -;omega
 have iI:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have iP:0<=(-2)*(n.secondNumerator/2)+n.secondNumerator:=by
  clear * -;omega
 have j7:0<=1+(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear * -;omega
 have ji:(0<=(-1)+(-(n.secondNumerator/2))\/0<=(n.secondNumerator/2)):=by
  clear * -;omega
 have im:(0<=(-n.initialSource)\/0<=(-1)+n.initialSource):=by
  clear * -;omega
 have ja:(0<=(-n.firstNumerator)\/0<=(-1)+n.firstNumerator):=by
  clear * -;omega
 have iZ:(0<=(-1)+(-n.polarOrder)\/0<=n.polarOrder):=by
  clear * -;omega
 have iT:(0<=(-1)+(-n.firstDirection)\/0<=n.firstDirection):=by
  clear * -;omega
 have iL:(0<=1+(-(n.leading/2))\/0<=(-2)+(n.leading/2)):=by
  clear * -;omega
 have iV:(0<=(-1)+(-n.determinantRoot)\/0<=n.determinantRoot):=by
  clear * -;omega
 have jm:(0<=1+(-(n.secondNumerator/2))\/0<=(-2)+(n.secondNumerator/2)):=by
  clear * -;omega
 have jk:(0<=1+(-n.crossOrder)\/0<=(-2)+n.crossOrder):=by
  clear * -;omega
 have j8:(0<=(-(n.secondNumerator/2))\/0<=(-1)+(n.secondNumerator/2)):=by
  clear * -;omega
 have iy:(0<=(-3)+(-n.shiftedRoot)\/0<=2+n.shiftedRoot):=by
  clear * -;omega
 have iK:(0<=(-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2))\/0<=(-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)):=by
  clear * -;omega
 have je:(0<=(-n.crossOrder)\/0<=(-1)+n.crossOrder):=by
  clear * -;omega
 have iJ:(0<=1+(-n.effectivePole)\/0<=(-2)+n.effectivePole):=by
  clear * -;omega
 have i_:(0<=(-((n.effectivePole+1)/2))\/0<=(-1)+((n.effectivePole+1)/2)):=by
  clear * -;omega
 have j6:(0<=(-n.finalSource)\/0<=(-1)+n.finalSource):=by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 20 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 18 (.branch 17 (.leaf n.middle) (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2))) (.branch 19 (.leaf n.polarOrder) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))))) (.branch 23 (.branch 21 (.leaf n.resultantDirection) (.branch 22 (.leaf n.secondCoefficient) (.leaf n.secondDenominator))) (.branch 25 (.branch 24 (.leaf n.secondNumerator) (.leaf n.shiftedRoot)) (.branch 26 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨il,jc⟩⟩,⟨⟨iN,iR⟩,⟨iu,⟨iW,ip⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨iY,j3⟩,⟨iO,io⟩⟩,⟨⟨iU,iM⟩,⟨jo,iQ⟩⟩⟩,⟨⟨⟨iS,jg⟩,⟨jl,iX⟩⟩,⟨⟨iz,j5⟩,⟨j9,⟨iI,iP⟩⟩⟩⟩⟩,⟨⟨⟨⟨j7,ji⟩,⟨im,ja⟩⟩,⟨⟨iZ,iT⟩,⟨iL,iV⟩⟩⟩,⟨⟨⟨jm,jk⟩,⟨j8,iy⟩⟩,⟨⟨iK,je⟩,⟨iJ,⟨i_,j6⟩⟩⟩⟩⟩⟩⟩
end Sm740zero
namespace Sm740one
open ugQ
private def tbl:=a8 33 (a8 16 (a8 8 (a8 4 e8 (a8 6 (a8 5 aJ nP8) (a8 7 aY nPv))) (a8 12 (a8 10 (a8 9 nP9 bj) (a8 11 eJ (ab dp))) (a8 14 (a8 13 (ab bH) aR) (a8 15 aS bI)))) (a8 24 (a8 20 (a8 18 (a8 17 bJ eK) (a8 19 eL cq)) (a8 22 (a8 21 eh bK) (a8 23 (ab dA) (ab dB)))) (a8 28 (a8 26 (a8 25 eM dC) (a8 27 dD dF)) (a8 30 (a8 29 nPz bx) (a8 31 bA (a8 32 (ab (ai cN (a9 (a7 nPZ nPD)))) (ab (ai (a9 (a7 nPe nPP)) (a9 (a7 nPm nPP)))))))))) (a8 50 (a8 41 (a8 37 (a8 35 (a8 34 (ab (a9 (a7 dH nPl))) (ab dI)) (a8 36 (ab (ai (a9 (a7 ew nPG)) (a9 (a7 eA nPu)))) (ab (ai (a9 (a7 nPA nPV)) (ap aw (a9 nPR)))))) (a8 39 (a8 38 (ab (a9 (a7 (a7 (a7 nPM nP4) nPj) nPK))) (ab (a9 (a7 nPR (aj (2) 24))))) (a8 40 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (ao (am 1185)) bB) (aj (-101) 6)) cO) cP) cQ) (aj (700) 22)) (aj (-1226) 24)))) bC))) (a8 45 (a8 43 (a8 42 aA aD) (a8 44 (ab (a9 (a7 (a7 (a7 (a7 nPB nPo) nPU) nP2) nPu))) (ab (ai aM (a9 (a7 eC nP0)))))) (a8 47 (a8 46 aU aB) (a8 48 dJ (a8 49 aC nP7))))) (a8 58 (a8 54 (a8 52 (a8 51 (ab eF) aF) (a8 53 eN aO)) (a8 56 (a8 55 (ab (ai (a9 nPx) (a9 (a7 nPA nPl)))) (ab bL)) (a8 57 (ab bM) (ab eQ)))) (a8 62 (a8 60 (a8 59 (ab (ai (a9 nPK) (a9 (a7 nPA nPV)))) a_) (a8 61 (ab dL) (ab (ai (a9 (a7 nPf nPs)) (a9 (a7 nPM nPj)))))) (a8 64 (a8 63 (ab bE) (ab bN)) (a8 65 aN (a8 66 eR (ab (ai (a9 (a7 nPf nPm)) (a9 (a7 nPM nPZ))))))))))
private def e5:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (WD 32 (e5 (n75 ["(R$B(3nF@JGAYo&`Q0RQ","?u1mt`jS9k``F>\\gYdsN","48aG+{S3sUq]%8a/L7W7","r/;jFMeinS7u3%{809dr","H@CI{+`3M#mKuQ#$2Z$x","lV0FJNCA8prQW&2w37%k","2Dh`cMlC#fTVQXU|)]P5","HsA*a/LY(4;o:EJ|eWg~","y^$=N4)@QlVR6mVqy3fn","1K\\9Jj%T\\*v_lAhR.Ko5","D:v0]73U@P.ca&I`wTRQ","0s/[m7crb7%(W]|pqD+&","cBF,3vpY@#?T+KJa9c<2","FFaF|,0^Bfkz|IaHnMrX","TGUT<)#FuYoc8T(cANG2","Y6iK<i(DYD=YKHl]k<S1","G[Czr\\Ewun>)Gjbq%7e.",".?x1{%jka/5M_Wkt7x[t","1#W#OE*;8|a3\\FIhIo1v","`LG4D;noZ\\f;ubo9cTt9","qJtPsM+gza`BGeUM@GbX","'=T{:Np_iD9q.`6_r{Qv","oJpk'E24UwqVPB5Sqr[2","OAQ(omH{RZS^T3yhAt?\\","d^|TromZCt{lCeL:7X>]",">$Fo|)}M2jjOH,#tq#r:","2/l#U#'o9{s\\;I{)#I|D","+N1tE)T[KMzS[#fz?$0[","e[V=T~l5B`#kQ|CfGkln","El%zAT;q=6L$pk0^8xZ0",")8tH7sEO,Q$YucyE$e2(","1dwN*BB+8qU,{W#Plwip","rYK&@'3?)&4;HEEiChuC","aL%Id}<|Z*MGT90}TSnk","f*'xF6*MbmNt2Cx~Bf|H","j~:Wg3z`"])) (WD 48 (WS 13 3 0x41810bc808) (WD 11 (e5 (n75 ["mH4FCAuKUQ*SP^FEzKsg","v.deL5\\*em.PHJ>+kft(","&OqBlz71F}b|kJ{d{64^","&RT+2nB*LtI{KC.l8D::","i%mkX?qP6p8~)*AMY&R&","i%B5Fi[;Q^2}D:V5q<e9","[x9U|U:61/}<EFa[S7S{","Dh:srm{mjIOKC&O2B(hf","iAFGRe?YAbz9{vErYH[&","=zH3|6,4D51'dP6CesI(","aU[z7;D8h:k7l_@=U0Ta","QP:$QR|X@^bj4nIq?XL7","=|77W\\e`XnKblSc~Mtp1","DNa0<>+S8=7l}cP,^<Pf","lS0?5c/@Fl=d([&C)\\fw","NQkJc&Phj0?2tFX26~t8","@ge(|_N{a6a$9,%iJDXo","@fR3|pie@7&27/.$iYC1","+GY7{K@(6*K*T1Ls#DAV","5RPi+mehCf2<Smu*h7]@","}:9K^^WdMh9;_F^HA6*C",":gs}Gsfcu&S[*4&8:3]j","rIVRSQ@&l37k]xv`.RbJ","A\\IyO\\_*@lK]''5hY}cq","TH'I\\vQL*`z_8a3h^;$J","GrG@Z?e`{?x7l[aR(V=G","?yewN#*(tR&}1qD6|L,w","2JHg}[>1hXuB&r%ZBe)U","GeATnOu?G5+~8+t=WDGY","Ht\\H.rQpWJBP,>)V{@IL","[#qy{$MSPZcE)3@2/G;R","#?6EP2.&)Swtxv7]_o,e","arcG1KES3+kS$3=abifC","Iqb8bZXo9'krR'sH+w[f","RyHTEmwZ,jGvr_d'qU>N","gen8`u8[w7Mj7HPw_@}r","OH~6Bzze52cumR)%a)a,",":)\\<7QEq{a?ur_|vsp98","}{eFPMW5=c]QX`}_cX[w","EXh:yXs_W9%?(&}YzMW[",",~xF`C2Wlo]2W~.6U[h;","?$9g&4]kmA)/FN>iu,}3","jRt6DEcv6HdLI<[bvcCG","c#/.uYGiZs,mg*N3e|.Z","+P|*WU=l9%io/D#`JhPC","R`|y,w74V1}n*5r(4ymE","0B7Ot_I*8l,$'ChMHZFz","nZsQJYR)Gr}IT>)nX=f6","t@det,#0fnI+^urVo~44","P{t{i_r:kwr0v,vJnV9N","uZ(&.oE>EW8).noGO5_e","&yV7F[e@_F<BT)co34eA","NrrNVkOFy{^[J3OYQwRs","3n%%_KEdeDYAi9njVRy(","qsj:8%%0Db&QvWDC3udN","IKFA<vS*Cnyo01r',_l@","e>ey6/6HeR.=I9$~R_=a","F/2\\V4]U3[0S:X%:/]N:","JS~CvZjpX<jB]7Hm;%.|","_2/z_NBh%W30u8bOQvI0","rBj&_V3m]hmIr*MF&z1(","+|`m0^De'9Q.x3le(+@v","vMemR^kQ:WuOJh>tMzr5","*HD{|>7p<ANWdC]y2Q*{","#fu|[M{U)%2<.ui_l#~T",")xBQ6Q|tWo18FP7EJz<}","e8s2*roRzz'L_TD/o1_v","UFUE:l?yjf~r:7[(+p~h","w;uC{I1(SwfIG;X/B?c;",":QH<'<m.+W(mt1ZC(.HS","KV)?@|EuB@Wl]}zD9]c#","k9;NyM()YQ1?=:~aWF]/",">[tImp+[wq/QFE(:Q)D>","wEw4vk6W7cpah[k_,A9Z","iuWZlL|%u0N'Xkh4*qfV","G6N35jT6rb]MpR`aAuWF","]0'{g#\\)%(u62eg/'uCW","NS2GDpLGF'k*RX2qA>J&","V3#dN*g*]A{>S]qOxNxo","g9<q`~G+rIv36=7$[Ml_","ga%>fl/jh+N55b#2JS<?","i$@;BxY7+zYp^G.;A&:<","7yInNvOD:I,wqk;@AfnO","(h&<}rx2RXn,TqY5|%<*","yYum1=Vnhu)WIT(wrm.;","t?N$^3<toN{e6JcXGL$>","e12GFXv{d'+R:@*\\gI_b","{5s/h_L[rE#'G)1,)q49","f5`J(?zf`(&A|DfG^|W6","fP@[hdFa~<gughk{J05i","=_{c1&3wDuKa+r*q=94;","6H02{l5zIc?h04:d{:iM",";@gxZZS+d&Y6a/_|4|V}",";IexUU=88aQ(r366|#O_","=pGSlu1$}LVo7tcpQxD]","a.:zn_@6psYZyt"])) (WD 35 (e5 (n75 ["168ZXJ3Z&2>EW_Zl{]@)","F+xDJWBXj'Mjp_3&QNVK","v&htKB*k#_f5mt$>RhzX","tov&pf_27m2w9n:&@`\\J","tmof#7y%G.~]wMuv{lT&","V,m#'u1=~65VJ}$vY6;y","3P:bon~n=>|B%\\)X7<re","tmu+=R4PcDlzF~vKFQQZ","ik)NdsirfrSN^eN'+gLq","p</Hk3UC=^N%5jZ^hx>d","_}H=\\=YAN|]msF,*,vI3","2,)5Bdpi^{\\.qAYH6K<a","Noe|]7`(|^bH*o0HD>(?","CD(|&YG6}w/RO8ygoU}w","R]{2x]koGg6MncF.J*Ow","$>V%<6Ne$;=nImm>?nqW","VzcMqFB5mpUbm}pH~*:F","0dXH2@wBJj\\;cjB(sX:A","xG^AQ^'d}/JucgEIz73F","F:f=MQA|fz>8x#=6MkNL","6'h2u)Y86_nC+?)EJe8?","(8GykfN|c7=U)g[|sF0V","CM=18\\&Mw#dMoLuP+gQ7","_zjp=G}*|:*^=W=/:N?B","SUF<I#C~W<TLdc4.K?B`","RcL?9TG\\}4HK]wppr^$6","Q^_^S>my<Gh3;/4xT*BB","0})E{,L@9=V5K}J;{ghs","6fvI3T;&KX,RG(:$;)^K",".k>*)Kr9Iy,/&BmBoCwm","e{BuU8.rF/e,#lW9r[*X","{GKa+Bok^:^92eQ~.Lm1","M47ykS9y\\|bQ+fxDhdOH","]U;2Gnfb>s:{4B9FE\\4K","r(@<EcEP$D;`.DHN)8wr","Tml#/H@~<*c'U`kkrHk5","BN,Yzr*N$LvJd_aKi`J/","|9:ihQbu=W(:,2vQYg,7","'M,.`U;$}@FywP&CKxy)","\\Md4YU*anE7*`_9.;Wb7","mvhWoaT9O`nHuW{D[ygS","}<%GlD=Yt@)@UB9D^:Qd","[kn#~nwlwSlnNQdhQ'i;","6S|39VHx'#c;rK9z(Ohn","UVCT$Cfm.'m{K1(0MJ5b","N#_D~/MWp?U[jsOmQ*dw","rO/v~\\J:;9MJyjrR[C=q","A&(4%'#8}])3m2sOhw,,","~2a]pEo[tY=o(bQ_dopR","fu72Y\\Rjt'[4{w'>c6g9","|7wV8\\r:3WN*3qhq|K,X","1[}K1;%Yqk%;rIYH([.a","geiE4hs&#:pvXA~s0&0+","SHS2@tl${%]s]JaX+LQz","{dW85LiWW:yEsP]R@c/F",".0)&)oybl:;{+%+6;HV}","f\\vum%9@7SFAJLLB='a:","Iw|teRQh(g63Zzva$_kq","D#)'dRY=Ku~OXiI<ENha","7cz1u/g3>yfN{:{Neh7p","\\=9<G>VXP4,.vjmWYOCw","|TYJ2;D4hO<po`]aQRqr","_I]SnyE{7kv16>zr|[{z","bQ{1Q7tD4003#CW'@&>N","eKl@E&4m>mO8/j#%%R[|","vaJ'm&q9SrlF([W#F,@L","H_.,%ISKOR<8k4PObsm}","P8u1r}N|i#RP4H\\i3#vO",";3ROa>A%sdSJ3U=[>a6p","TTRa^4{ufvyckInL+;kh","mJk@FU$9AU;?`SJ=+*@5","*e1'|kA@v}^`d?]Jn9y;","N+CR|siu.X>e#~~e]>y$","L|n@0[c|<0d9wp&Cl$Jv","wgO?'\\4fHkc<Og^m7_Gs","Rv5qmG=F%Tk<3m]2PJ;D","/FJ}P_w41\\*}N^06,bfD","awp6X;),}<oF2<y[zUhx","A1;A^hI+]E}N,'^}f=a,","fIWnBCsi+RC~T0$Nsx(g","v<Kxb(QVV6h2Wgq>+N_F","'&$*zBx{h]J:5OMEM"])) (WD 51 (WS 13 3 0x41990b8800) (WD 12 (e5 (n75 ["=fkUlgLXFd7a#Eu>7KP@","(2eAGV10*?y)=Z}RUFi8","kZ<0|KpWhhoRkWj>tJpo","E{FE2O8]6wqZOVUx=Vgm","FKAdq+w/3EAPRKo?>rLv","YMJ52{n*AGmVp$_CFvZ:","n#Y*%Q7Ljvr.:BitFD1|","Z(4fC]**TP;t:V%'`OY[","']#gOh%5}|V5DWk{abAU","BU0N@=5:~33FG_jEB+i`","]&P.bpL?umJpJ+.:aO\\r","A>0cT}d.UqO2]e?m$.gJ","W@*rIA84dVLgK&io#V'h","#I/gQk}A<CVG<'Br9#C4","'[OfEt(}u+zha9@+t5_^","P:VcQ3B6qk?{/sM{'b\\#","3hwLNJHjB1Gn5Xbj:@1C","0}.1q+MpQ\\4?Z1}SFEH|","$@3SI][,o,r%l^8I%Oy@","mDx}y'x&<RveYi[027M#","NGNB5@dae@VgkzL5Mn%$","/1).o2g2:|ALR,y9&w$$","MkSkCQICvwzw.O(eDCns","Bd?Q0iH%cN{tO~o1r@y?","8l_(z9wLI0?<AtD_.N}v","C4Hu)8XVdf47<CO@7dzM","brNCzZN7y=UX#_a:Rsi#","nca8=m713h<%~o)ES8c`","o:ygv{g/}.=<VL;4/:/:","Zc8F~UD0l`+V3@PU+lnH","*$dEaFt|RM*j;_NX3<P2","T6*7~U%0I3B,)yrc}4_T","{lxy?sNWx:\\FsR$On2{H","?[g1B\\QOC)U~\\},q$C^$","=9q_6i]&WYM{6VY>uHz6","P1]`DSl$9UIvm=R_Q^O4","<&?|z'`W^CcEAf/3y^KX","m\\zjL[55HASp7AF{_fM=","]m=r#;;y.L0&@?|f~Z'p",">v[m9rdChz94^B[^a|>\\","7X`q8q3r<FKv#:@=J#bR","#%PX?2_RyV"])) (e5 (n75 ["FK3EtVry(luqh:RK,Dk8","7v2mBuC~c2IQ8>mwmRFu","lGi_0`o5msk#S{Yrb'Ih","p.DiUFuRxVlq.I6on?Dd","6?%zcMEEw3.Lu)6@(*r'","MKq|E8q'9CGHX~o[4qHZ","mv8,c)bMwxz%ev?Mt/NS","w*:h8?rC1Ogy9/?\\5>p6","cL\\e+tMUl6no`n`iliU@","2hQ4QCwx>=JFM|J=c=zK",">jEIx6RS7y,79}~W>3LX","NgO<k]#C=NWKuyo7yznz","01iX`_jG,8BUm6G$eHEz","=_mQ',z[7g+`z^HezP`s",">WQe/Hu1[ouE1vFnVj}a","{[20d*u>MZR>[Q52?=@&",".':]D`kv$D9a]h`A8AfV","z~ZecQWc8y_v%_Y<76`,","`;%5vh;ZOO\\1#UFd'Qpr","vcx'Ky%%\\rQ1l{2vDSBJ",")ecXtZ4JFrC'O#OcfN$`","x0uPeMtD:26;h~(*$e:~",":YX<>K%9HNE'Sk]bIA&8","@axsvwEA9E$fnbA|K+wq","`=Ov63lP?eU1Z<=GL}_4","*QPRwZ0I2klJYNH^O+qG","'s._VBexBCV]$:'v(&06","v7ZV3?KvfEzDpF5B\\~7%","R;N1F\\Y3@<e1LfwVW)M.","(%$nc,2{1\\s$@h{6y5pq","bS`gI|f+G2uNy:)cH1&&","I;0C/^:J^*e%7}9`VNNl","oE>skV$RJ=i8DXNX`@D[","ErgvNBXl9$6THkArQD^Q","q]l{_*p'4QmN4&:=ntVD","cJmYT9;:x#rAdG4k)8l@","ve1R*(U{(?K|z*nw>M1l","o/0c1R`;UgvhgZyVWo%}","\\V}Jhs0Y%NoF[];+m(]w","2MnsB{Qg@lkA<v?iW_X\\","i(?1jh)%8;u?%Ue==we|","h\\`q=mACxlMrAkGZ5I]y","gWLqn^zA%yXgyx#dyv:0","}B=Lq=6p@T(*f5BYh)/.","H)ogf7?D=MBi/Ct+|u5~","d[*tFd$~(@tDApBhGy=6","=@ug|b>9d0K~hq_v2|BV",".M:.z>OP=6qeef<ab1pw","#YK=J8Al<=`L,?F(,y'd","Rw'em04xy9NfU3H^e%QO","oJ{yR7't\\7iM8v;$kA%A","C~;n0Md]}l1K_\\'54$#o","['a+owJqD3?(*S]XM$/Y","Wti]%{d3%@z2}djZ2S>g","9Y$2xKJ;NB^P7p#+6R5}","w)]lr\\u\\B6i9P2_0nGmo","{B#=KfFu$$_1QJn,V=Rl","@Z~r,wv]LjAfi4K%LZ0z","|j}V%B7CLMS}mzs\\P~iM","A%M*e(h.uLiV3vROQkQQ","3zMNQMcP>2[x>8cfKVbJ","([R>*zk9%G+fCGOYcycL","ItPRw+SKp3c=,Bb+t)k4","l:^^:Pt{C1q6Yn*+_;hy","~WvX:_Wx);908_|D2@(v","}&:?zVg[HM+/*T]~(Cr8","E5*Xhze6bW:_'jHG`6DX","WF}:Vm59H\\[5,h|{O%bc","'\\`@\\SU_Tj/<Y9A5+9cd","~84ot[z@Na*i^lSrdFC{","7I.Z#0XqB3S}n>p%=f|8","}KqZy5|P_/YCk`zOj21/","<'_{F|Rnuw~WI*Ea&ljJ","whympE<hfw\\o+&L=z{M}","uulSfq^>mXi1F6pU<;l*","F@]e/'\\5y=a,78@q$zJ]","yz8e04\\:{gNB"]))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .one n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*1+1<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*1+184*1-1000*0+300*n.middle:=by
 by_contra! bad
 have f0:0<=n.leading:=by
  have aux:=pr.leading_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=1+n.middle:=by
  have aux:=pr.middle_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=1+n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.firstNumerator:=by
  have aux:=pr.first_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:0<=n.effectivePole:=by
  have aux:=pr.effective_pole_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:0<=(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.effective_pole_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:((0<=n.initialSource/\0<=(-n.initialSource))\/(0<=(-1)+n.initialSource/\0<=1+(-n.initialSource))):=by
  have aux:=pr.first_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:((0<=n.finalSource/\0<=(-n.finalSource))\/(0<=(-1)+n.finalSource/\0<=1+(-n.finalSource))):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=(-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle:=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=(2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle):=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:0<=(-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=(-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder:=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:0<=2+n.determinant+(-2)*((n.effectivePole+1)/2):=by
  have aux:=pr.determinant_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:0<=1+n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2):=by
  have aux:=pr.middle_plane;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:(0<=(-n.crossPolynomial)+n.firstNumerator+n.secondDenominator\/0<=(-n.firstDenominator)+n.firstNumerator+n.secondDenominator+(-n.secondNumerator)):=by
  have aux:=pr.cross_upper_first;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:0<=n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot):=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f25:0<=(-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f26:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have il:0<=n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have ja:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iN:0<=(-2)*n.firstDirection+(-n.leading)+n.polarOrder:=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iR:0<=(2)*n.firstDirection+n.leading+(-n.polarOrder):=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iu:(0<=(-n.determinantRoot)+n.polarOrder\/0<=n.polarOrder+(-n.shiftedRoot)):=by
  have aux:=pr.polar_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iW:(0<=(-n.determinantRoot)+n.shiftedRoot\/0<=(-n.polarOrder)+n.shiftedRoot):=by
  have aux:=pr.shift_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have ip:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iY:((0<=n.secondNumerator/\0<=(-n.secondNumerator))\/(0<=n.secondDenominator/\0<=(-n.secondDenominator))):=by
  have aux:=pr.coprime_second;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have j3:(0<=1+(2)*n.firstDirection+(-((n.effectivePole+1)/2))+n.leading\/0<=1+n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder)):=by
  have aux:=pr.polar_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iO:(0<=(-1)+n.secondNumerator\/(0<=(-n.finalSource)/\0<=n.finalSource)):=by
  have aux:=pr.originY1 rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have io:0<=2+(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator):=by
  clear*-sr;omega
 have iU:0<=n.finalSource+(2)*n.terminalDenominator:=by
  clear*-rn;omega
 have iM:0<=(-1185)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator:=by
  clear*-bad;omega
 have jm:0<=1+n.effectivePole+(-2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have iQ:0<=(-n.effectivePole)+(2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have iS:0<=(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)):=by
  clear * -;omega
 have je:0<=1+((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+(-n.wronskianOrder):=by
  clear * -;omega
 have jk:(0<=(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))\/0<=(-1)+(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))+n.wronskianOrder):=by
  clear * -;omega
 have iX:0<=1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)):=by
  clear * -;omega
 have iz:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have j5:0<=1+(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear * -;omega
 have j8:(0<=(-1)+(-(n.secondNumerator/2))\/0<=(n.secondNumerator/2)):=by
  clear * -;omega
 have iI:(0<=(-(n.secondNumerator/2))\/0<=(-1)+(n.secondNumerator/2)):=by
  clear * -;omega
 have iP:(0<=(-1)+(-n.determinantRoot)\/0<=n.determinantRoot):=by
  clear * -;omega
 have j6:(0<=(-1)+(-(n.leading/2))\/0<=(n.leading/2)):=by
  clear * -;omega
 have jg:(0<=(-n.effectivePole)\/0<=(-1)+n.effectivePole):=by
  clear * -;omega
 have im:(0<=(-((n.effectivePole+1)/2))\/0<=(-1)+((n.effectivePole+1)/2)):=by
  clear * -;omega
 have j9:(0<=(-n.terminalDenominator)\/0<=(-1)+n.terminalDenominator):=by
  clear * -;omega
 have iZ:(0<=(-n.determinantRoot)\/0<=(-1)+n.determinantRoot):=by
  clear * -;omega
 have iT:(0<=(-n.secondCoefficient)\/0<=(-1)+n.secondCoefficient):=by
  clear * -;omega
 have iL:(0<=(-1)+(-n.middle)\/0<=n.middle):=by
  clear * -;omega
 have iV:(0<=(-n.secondNumerator)\/0<=(-1)+n.secondNumerator):=by
  clear * -;omega
 have jl:(0<=(-n.crossPolynomial)\/0<=(-1)+n.crossPolynomial):=by
  clear * -;omega
 have ji:(0<=(-3)+(-n.firstCompanion)\/0<=2+n.firstCompanion):=by
  clear * -;omega
 have j7:(0<=(-3)+(-n.firstDirection)\/0<=2+n.firstDirection):=by
  clear * -;omega
 have iy:(0<=1+(-(n.secondNumerator/2))\/0<=(-2)+(n.secondNumerator/2)):=by
  clear * -;omega
 have iK:(0<=(-(n.leading/2))\/0<=(-1)+(n.leading/2)):=by
  clear * -;omega
 have jc:(0<=(-n.firstNumerator)\/0<=(-1)+n.firstNumerator):=by
  clear * -;omega
 have iJ:(0<=(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))\/0<=(-1)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))):=by
  clear * -;omega
 have i_:(0<=(-3)+(-n.polarOrder)\/0<=2+n.polarOrder):=by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 17 (.leaf n.middle) (.branch 18 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) (.leaf n.polarOrder)))) (.branch 22 (.branch 20 (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) (.branch 21 (.leaf n.secondCoefficient) (.leaf n.secondDenominator))) (.branch 24 (.branch 23 (.leaf n.secondNumerator) (.leaf n.shiftedRoot)) (.branch 25 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,il⟩⟩,⟨⟨ja,iN⟩,⟨iR,⟨iu,iW⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨ip,iY⟩,⟨j3,iO⟩⟩,⟨⟨io,iU⟩,⟨iM,jm⟩⟩⟩,⟨⟨⟨iQ,iS⟩,⟨je,jk⟩⟩,⟨⟨iX,iz⟩,⟨j5,⟨j8,iI⟩⟩⟩⟩⟩,⟨⟨⟨⟨iP,j6⟩,⟨jg,im⟩⟩,⟨⟨j9,iZ⟩,⟨iT,iL⟩⟩⟩,⟨⟨⟨iV,jl⟩,⟨ji,j7⟩⟩,⟨⟨iy,iK⟩,⟨jc,⟨iJ,i_⟩⟩⟩⟩⟩⟩⟩
end Sm740one
namespace Sm740three
open ugQ
private def tbl:=a8 16 (a8 8 (a8 4 eT (a8 6 eU (a8 7 (ab (a9 (a7 (a7 (a7 (aj (-2) 6) nP6) nPo) nPN))) eV))) (a8 12 eW fb)) (a8 24 (a8 20 (a8 18 fh (a8 19 (ab fi) (ab (ai aM (ap (a9 bG) (a9 dK)))))) (a8 22 (a8 21 (ab (ai (a9 (a7 nPA nP2)) (ap aZ (a9 nPI)))) (ab dk)) (a8 23 (ab (a9 dM)) (ab (a9 dN))))) (a8 28 (a8 26 (a8 25 (ab (a9 fk)) (ab (a9 fo))) (a8 27 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (am 999) bB) (aj (-101) 5)) (aj (-700) 9)) (aj (-1576) 11)) (aj (-300) 14)) (aj (700) 19)) (aj (-1226) 21)))) fs)) (a8 30 (a8 29 (ab (a9 (a7 (a7 nPB (aj (2) 11)) nPt))) (ab (ai bm (a9 (a7 nPC nPR))))) (a8 31 aW (ab ft)))))
private def i2:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 12 2)) (WS 12 2) 5 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (i2 (n75 ["5tJ/Sj}d1l67eThhAG3y","c;.H\\3W$0na$/R{eS&n;","(vb`C[90KdeQlF>`V{RR","5T2I%@/UY3eQpK53'YZ]","u_/<'L;zi;R8+.5/GT&x","J2TDc1fNK*>NV5eAR}+w","7S:2L#o<%ymxYufRT#2j","U>p@W.G)8rhT@/G?<R%~","4vH.v1[]n%K:fW(3f|kB","S^(`2mdBXFj^<6fKL}\\1","+w{qb;J'bs#O12*y97xN","g^2'4@iEJTd6SPa1WU1O","*6#'Dz)o?kt7GJ,fngN7","s`>'jhTj_guHdF\\<nT[[","y7Ht_g^Vu4vlv`vz'ctY","%6r4\\{uQXy,i}wU9g+kF","P6mPLMUl}3~;::lK[IzU","J64sBOEm#hXv'dDsMobY","YwO?>V4&w]UP]kzS>B{;","^r]:iePy,JmBF9qm#FuG","?s0J)pg<}=\\~bAT@R.<D","P4Q.JD):Q$OQ+5rpO:]Z","E*TM0?{XEP{{U/YNH:@.","GI]ypWs:/F%&p*&).zW?","@)M9}?w6)c_[;)_<3'h/","^Q>05W.@'kDN,H6&SGk]","PAu&~?HC$v,Cw8b2wVvF","R?^}W4hIACOCYF{Lg9Yo","i9($u#J>1t[I.p`ASQWP","<|{y_R/W7EEso&Mwp{Wv","wR9>{fS*OWVY1p]yHL^'","Rf@S9{_jbbK_n%%RRWM`","':UU\\70zKU%<WV)U@D7K","ql8n11h+~lj$3H?Xm7p]","q/K4FN>ZqUh;&b(GI)&M","Yf.QV3e,sXNr.gGeNZ_w","Gh@x<xt=\\\\4:WUm|>Plx","w*}q1Jm;W@DfJ}$17|'>","U*W=.6}*K9)e3s?KSl43","dxaR,fG6`lUHF?,uq8@K","9_m_&ddFm6roSkoQ1E/=","LzYCAySkw]tjlyUi;\\/a","<;H)]AYtX[a#|t/OI85=","#ZyrN)g+fQi$|ycO4}t+","yk9cK.=T<h(#~P`oU)bG",".d_cp$Qc(UA.QyV.N){?","44O[L;678>qqsq}aeW}_","0`FD=uPCr9apB/axGYb}","LpBz*B&;e,lpPdyQV]Si","0>,wwpM@wu}dL_{ks7TN","(i`dr'j}OYT7){s<tIg[","}n_?hxlqqV+A]n9fx%0&","=DMp`B*KzI;HYSi$~>,7","+W^zZxklu7F&JCR$6H6P",",mN7I?lYwnbi*#p4VSWb","N9zec&JE)+N{h:n}NdRG","'susHy6=WC>d?vTE=#K>","=o$JgRJcW*vNDMcstATC","3_McVzhiY<\\n8sd*OR[(","N1~>)~9d_@+)/={C.p}8","SVMRc3y~{NK@u;__TzZb","Jj%Le*HCe<C0#$0&&i;^",">W8xsdf:ww:fkPY}%Y_D","dJA:`yzISiroEgN0qC(P",">wOiGk63?7+c2~endgcu","2S{TRN4Jr[JzC#(K6Q}f","/|E$$zNdi`ye_@^NU5(a","[cGZ@_Ah|pta\\^:fvv%j","/l=4*f_DDOPr,7K[oS;=","%cKp*c(JlV$X<sO6xcsC","f(k[Oyw52c:K@?Qw$P{g","&}{LkWPoB.m<HY;jQi{6","w2OV&\\E`b)^@TtW0Av)s",">hqVb:{(w*2'{wVW'1M>",")}l9raX6&371e4I[me+[","wljTSgvwk+?OHTlW'6kh","H_(gIN@]Phocf$E'i\\S0","Clq7}#?~74S[X83#Y{Tp",",+W2]<`+%_H#i0o&PIp'","o(BgQXecgCahamwdcJ^^","*(VZy@oKwK/]$:G&]3tp","GXKUZf/Z8)ZY&Da29$Tt","dRGjeMssyEY9Z7WK)ue6","0lU4%An444gsD{v9/e`S","w_PlWP;yWpJsyw}y,_5Y","a"]))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .three n)
 (dg:n.secondNumerator%1=0) (sr:4*1-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*1+300*n.middle:=by
 by_contra! bad
 have f0:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.effectivePole:=by
  have aux:=pr.effective_pole_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:((0<=n.initialSource/\0<=(-n.initialSource))\/(0<=(-1)+n.initialSource/\0<=1+(-n.initialSource))):=by
  have aux:=pr.first_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=(-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle:=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=(2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle):=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:0<=(-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=(2)*n.firstDirection+n.leading+(-n.polarOrder):=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:(0<=(-n.determinantRoot)+n.polarOrder\/0<=n.polarOrder+(-n.shiftedRoot)):=by
  have aux:=pr.polar_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator):=by
  have aux:=pr.S_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:(0<=n.finalSource+(4)*n.firstDirection+n.leading+(-4)*n.secondNumerator\/(0<=(-1)+(4)*n.effectivePole+n.finalSource+(4)*n.firstDirection+(-4)*n.secondNumerator\/0<=(2)*n.effectivePole+n.finalSource+(4)*n.firstDirection+n.leading+(-n.middle)+(-4)*n.secondNumerator)):=by
  have aux:=pr.quartic_limit;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:(0<=(-n.secondNumerator)\/(0<=1+(-n.finalSource)/\0<=(-1)+n.finalSource)):=by
  have aux:=pr.originY1 rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:(0<=(-1)+n.secondNumerator\/(0<=(-n.finalSource)/\0<=n.finalSource)):=by
  have aux:=pr.originY1 rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=(-1)+n.leading:=by
  have aux:=pr.three_leading rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:0<=1+(-n.leading):=by
  have aux:=pr.three_leading rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:0<=(-2)+n.middle:=by
  have aux:=pr.three_middle rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:0<=(-18)+n.finalSource+n.leading+(4)*n.resultantDirection:=by
  have aux:=pr.three_resultant rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f25:0<=(-4)+(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.three_effective_pole_cap rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f26:0<=999+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator:=by
  clear*-bad;omega
 have il:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have iu:0<=1+(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear * -;omega
 have im:(0<=1+(-n.firstCoefficient)\/0<=(-2)+n.firstCoefficient):=by
  clear * -;omega
 have ip:(0<=(-n.crossPolynomial)\/0<=(-1)+n.crossPolynomial):=by
  clear * -;omega
 have io:(0<=(-1)+(-(n.secondNumerator/2))\/0<=(n.secondNumerator/2)):=by
  clear * -;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (n.leading/2)) (.leaf n.crossPolynomial)) (.branch 3 (.leaf n.determinant) (.branch 4 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 8 (.branch 6 (.leaf n.finalSource) (.branch 7 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 9 (.leaf n.firstDenominator) (.branch 10 (.leaf n.firstDirection) (.leaf n.firstNumerator))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (n.secondNumerator/2)) (.branch 13 (.leaf n.initialSource) (.leaf n.leading))) (.branch 15 (.leaf n.middle) (.branch 16 (.leaf n.polarOrder) (.leaf n.resultantDirection)))) (.branch 20 (.branch 18 (.leaf n.secondCoefficient) (.branch 19 (.leaf n.secondDenominator) (.leaf n.secondNumerator))) (.branch 21 (.leaf n.shiftedRoot) (.branch 22 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,il⟩⟩,⟨⟨iu,im⟩,⟨ip,io⟩⟩⟩⟩⟩
end Sm740three
namespace Sm740high
open ugQ
private def tbl:=a8 19 (a8 9 (a8 4 fv (a8 6 (a8 5 (ab ba) nP8) (a8 7 aD (a8 8 nPv eJ)))) (a8 14 (a8 11 (a8 10 (ab dp) aR) (a8 12 (ab fz) (a8 13 (ab fA) eK))) (a8 16 (a8 15 eL bO) (a8 17 fB (a8 18 fD (ab fH)))))) (a8 29 (a8 24 (a8 21 (a8 20 dC fM) (a8 22 fN (a8 23 nPz (ab (a9 (a7 cH nP3)))))) (a8 26 (a8 25 (ab (ai (a9 (a7 nPe nPk)) (a9 (a7 nPk nPD)))) fQ) (a8 27 (ab (a9 fW)) (a8 28 (ab g6) (ab (ai (a9 (a7 nPA nPT)) (ap aw (a9 nPR)))))))) (a8 34 (a8 31 (a8 30 (ab (a9 nPQ)) (ab (a9 (a7 (a7 g7 (aj (700) 20)) (aj (-1226) 24))))) (a8 32 aA (a8 33 (ab (ai (a9 nPH) (a9 (a7 (a7 aP nPH) nPu)))) aB))) (a8 36 (a8 35 (ab (a9 (a7 cU nPE))) (ab bD)) (a8 37 aC (a8 38 aF nP7)))))
private def i3:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (i3 (n75 ["jgLRfADCo9u#tEbR5\\Fx","Wz5>STrFaK(8?kh])aXK","H:<<d?}rKv3r~{Ch`2Xq","+|'XW$8qZZyvjm+IHJdG","b_QQ@'p9s?^:uPt?O(Yt","1]gelyPNQQXz@Tj{I_=@","AWS}.FKY`gq%w89o0yal","iV0||7Y/#B&R;OV.?r|}","=j9,S7pak_[DGiubxp^[","pn<Pib@?pJImrb;,pOfX",">=]/m_y1=nQ_oSl]*Au.","<;$a||'8OcU;\\Z?b*YUu","wk=0cpTG0swVVxlSREOC","L,9(F2Sf*mBjk=3e)V[N","T~S%)}|<|q>IE+i2|'6E",";bWc/gSMjO68J&f@,4vv","F%eT'>>in2$)^BH[]I((","2y{','+4fbWKaf<9n%Kx","zt*)~J^(RRX*0@d[BAo?","MGHCC@JHl=`P$o@|b,7v","gn'xe?r?GhE)nmY9Zt7Q","oNJHquS$Qh<K3_p#Q'u;","Oy7[O3bD%FdN<W6`.^uI","0\\L]EU>x#OC2yva;68$Q","|`6I4ndfbUglgZqm2:Bk","~dT2(4I+jIxtomAW>xg#","wn2BQ)HE>.[p=7HJWlW4","9w=xiIPw7V+i{LF`^yt7","n@c{O3KPkEgnd5%].?v|","3f+_2NokYE_,,4IPpI]&","N+)5QTsmt{{Y1*nE0:K>","{AI=*S5rB8h>qH;*4=cY","_UWVx8Wn@zmi[2PWi,iJ","W;7p{GfbT)qF@5d#?(^6","WrIN>EXF;q%P9C?@M=Ef","<.K&+av]kF0dF+{SHRXt","dNe/s6GlqJ|0v^oQ8XQ+","&24J#>+Db)ta<$(fv9yh","$)vzg*oUSC$h36cnedXz","`L[FdjGNCV@?1t=w8V%Z","F&~)Ob:sl_/:4R]^Rk"]))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .high n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*0+300*n.middle:=by
 by_contra! bad
 have f0:0<=n.leading:=by
  have aux:=pr.leading_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=n.middle:=by
  have aux:=pr.middle_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.firstNumerator:=by
  have aux:=pr.first_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.effective_pole_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:((0<=n.initialSource/\0<=(-n.initialSource))\/(0<=(-1)+n.initialSource/\0<=1+(-n.initialSource))):=by
  have aux:=pr.first_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:0<=(-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle:=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:0<=(-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=(-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder:=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:0<=n.determinant+(-2)*((n.effectivePole+1)/2):=by
  have aux:=pr.determinant_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=(max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss):=by
  have aux:=pr.shift_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:0<=(-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:0<=(2)*n.firstDirection+n.leading+(-n.polarOrder):=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:(0<=(-n.determinantRoot)+n.polarOrder\/0<=n.polarOrder+(-n.shiftedRoot)):=by
  have aux:=pr.polar_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f25:0<=n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss:=by
  have aux:=pr.loss;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f26:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have il:(0<=(-n.secondNumerator)\/(0<=1+(-n.finalSource)/\0<=(-1)+n.finalSource)):=by
  have aux:=pr.originY1 rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iL:(0<=(-1)+n.secondNumerator\/(0<=(-n.finalSource)/\0<=n.finalSource)):=by
  have aux:=pr.originY1 rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iy:0<=(-n.leading):=by
  have aux:=pr.high_leading rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iK:0<=(-1)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator:=by
  clear*-bad;omega
 have iJ:0<=(-n.effectivePole)+(2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have im:(0<=(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)):=by
  clear * -;omega
 have iu:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have io:0<=1+(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear * -;omega
 have iz:(0<=(-1)+(-n.secondCoefficient)\/0<=n.secondCoefficient):=by
  clear * -;omega
 have iI:(0<=(-1)+(-(n.secondNumerator/2))\/0<=(n.secondNumerator/2)):=by
  clear * -;omega
 have ip:(0<=(-1)+(-(n.leading/2))\/0<=(n.leading/2)):=by
  clear * -;omega
 have iM:(0<=(-(n.secondNumerator/2))\/0<=(-1)+(n.secondNumerator/2)):=by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 17 (.leaf n.middle) (.branch 18 (.leaf n.polarOrder) (.leaf n.secondCoefficient)))) (.branch 22 (.branch 20 (.leaf n.secondDenominator) (.branch 21 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 24 (.branch 23 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 25 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨il,iL⟩⟩⟩⟩,⟨⟨⟨iy,iK⟩,⟨iJ,⟨im,iu⟩⟩⟩,⟨⟨io,iz⟩,⟨iI,⟨ip,iM⟩⟩⟩⟩⟩⟩
end Sm740high
namespace Sm740exception
open ugQ
private def tbl:=a8 39 (a8 19 (a8 9 (a8 4 (a8 2 (a8 1 (ab (a9 nPU)) b9) (a8 3 aI aJ)) (a8 6 (a8 5 nP8 aY) g8)) (a8 14 (a8 11 g9 (a8 12 (ab bH) (a8 13 aR aS))) (a8 16 (a8 15 bI bJ) (a8 17 gb (a8 18 gh bO))))) (a8 29 (a8 24 (a8 21 (a8 20 gi (ab gl)) (a8 22 go (a8 23 dP bK))) (a8 26 (a8 25 (ab dA) (ab dB)) (a8 27 gp (a8 28 dD dF)))) (a8 34 (a8 31 (a8 30 nPz bx) (a8 32 bA (a8 33 (ab gq) gr))) (a8 36 (a8 35 gx (ab dI)) (a8 37 (ab (a9 dQ)) (a8 38 (ab (a9 gy)) bC)))))) (a8 59 (a8 49 (a8 44 (a8 41 (a8 40 aA aD) (a8 42 gB (a8 43 (ab gK) bf))) (a8 46 (a8 45 (ab gN) aU) (a8 47 (ab (a9 (a7 (aj (2) 17) nPt))) (a8 48 (ab gS) aB)))) (a8 54 (a8 51 (a8 50 dJ aC) (a8 52 (ab (ai (a9 (ak 27)) (a9 (a7 nPA aG)))) (a8 53 aN (ab bL)))) (a8 56 (a8 55 (ab bN) eR) (a8 57 (ab (ai (a9 (a7 nPB nPD)) (a9 (a7 nPC nPP)))) (a8 58 (ab di) aW))))) (a8 69 (a8 64 (a8 61 (a8 60 nP7 (ab gT)) (a8 62 (ab bF) (a8 63 (ab dU) eN))) (a8 66 (a8 65 aO (ab gV)) (a8 67 (ab gW) (a8 68 (ab dV) (ab hx))))) (a8 74 (a8 71 (a8 70 (ab bM) (ab dW)) (a8 72 (ab dj) (a8 73 (ab hB) (ab (ai (a9 (a7 nPF nPc)) (a9 (a7 nPa nPO))))))) (a8 76 (a8 75 (ab (ai (a9 (a7 nPF nPn)) (a9 (a7 nPa nPo)))) (ab hC)) (a8 77 a_ (a8 78 (ab (ai (a9 (a7 nPF (ak 27))) (a9 (a7 nPa aG)))) (ab bE)))))))
private def aq:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2),(WS 13 4)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (WD 11 (WD 44 (WD 50 (WS 13 3 0x41910c4806) (jI 1614863 0x627cc573d76d00422b8e64e35da55df3069ebb3f846be1506a5060cae0)) (WD 50 (WS 13 3 0x41910c4806) (WD 20 (aq (n75 ["%\\ahF3QIecbd5z$FVQU<","uohmT\\/eo3B}cyv){;g|","UFB$k@@m(>Q3Cz:qdB5=","cnjbwUs)V9g3S,(+s<*b","H|_L[Lpk=_l4G0J.bm`C","J@6#HiIn7zOYSrgm't[C","/y>0`]A)lR}7/rA8>Zr4","]<d5JX+47H0w,k(,g[$I","x=XE^[fm2[Y)Z8^qw7qn","IU`@zdwV{x#P=WKtBwDr",">KX8*LiicuTM<D^kXv%d","FRl~PpD[Ii3\\::UT&xbJ","0#zL]s8YX]xs;i6UsL7Z","#fBWm*5Fx1.`SKcN{&4Q",")DT?w$~hHhk'olQaWIUe","G4Z1M52nyhF9|}uBSNSs","FsO_hcLtSwDa&rd)/g?*","2LHW?No6S.eOBv(wpZ6u","ocl1$f76UBe6adOWPPAi","hR&9kt>h:WzGLF#[K??k","O,GG7+sAjErza.Ju_G<F","<2]KJZ*XI<)O4CrsXHnV","C9@{%#$QCf=0K+:0d:wz","U/g6s488]IaeFb9TY634","emZ$zz[XBO'Sut>8x3Ok","{nZ?)*YK'bjG&l95ol`2","[D)4y%sq>Cf6c)eT(Eh0","Mz6}*&(U2VW"])) (WD 53 (jI 1442835 (n75 [")o%({OxHXA5'hrDJ","As$]YF#Z0piBr]9u","Lti7Gj_RbGd62r"])) (WD 51 (jI 1442832 0x6271c4e60add326800126473245324cc901fe4185323a6463fe8f0ad06a92b0) (WD 32 (aq (n75 ["Hwf@<qN0p3&xplO|P:&s","e?ueLaAyDeMc'dg3[ZR{","p}v7df~GkDQTz0~Cr3;<","Nv~bS8I:'~,4zU.iFObY","Zq?oZ7`</rf?Imy}}XL5",")nl2*9S)vlt129kt75Js","*9uk@2v3#t^Z^iY~Pdn0","<Sglp_zYSvVP12hr]IBP","H$*)8?~)zKu,F7G#n9x;","eQ/IArm7[bpnRhRveW^\\","6vw22n_X`9"])) (WD 24 (WD 10 (aq (n75 ["&8JW|~v1~@Qbz5$kYqjo",">p_7q$ppRjilcf'I#c,I","Exhw;#ds=t'e^K:G}~$+","h|(G/zY6.Uxqt}ZB5Q?Z",">N?\\6OIJ?'HWW(Z7~t,f","u_5*c>Y1%L'#Gay?bT>}","dRr[9D<Adka(p.;58&az","pZ'Yygl\\U`fJ:kn\\^<l=","/|agdd+:+J:ge@D5pEbd","#cQNC@(O3VPQz9gfWAq5",">eG|^CPj0rt$P{DK$jMs","]v?qz;(bd9w\\}<l4pWmt","4%*acKUwru4`9UFL/X=[","3a*MT~p4YdbjsL66XmAk","wN*jm|U(L>u]k1rFxbAX","A*U[7xRM0j/;um;(jsiW",")Qt#BF,(7%2SCyj@Cw)Z","xik4Ke|nEd}R:tF%^8j_","E@}4Bx@L<R::+p2q0oTd","vViuV?AcQX:TjSdH,}~=","y:yy>}NTYo=}Upl?%yPy","rJ{Y5chG%y`QM)XGO~RK","%~SaL6b@fi/4rpO~)cCR",".=P3kEd&YxO<wY0'[OMB","9g642`tH`M_0jX*.Ox1M","|a|+/bgyGr/C;Kg,Z=`H","6aOs%b5AkHEl`0y|Y^Ca","Ju@]#p9#iD}Cjk^m/+Kg","QwVPV&8wo5LzkmrYl7U@","1#aL:6ZUIOl}m~]Jhg9x","~\\by?)0`XGJ&DU?Hz@S&","R{B&VkI^u|DI:=w_5rr{","KI<}EnxZF`d'P5deG2'f","ks;xklYF&#h%EkXF(9}1","%L^Qc#_)c;Ap(@_A+odW","8LwGc:(N]|Q'}d=x{.8U","jQ>D+,&O2GgXjTsTT><y","Xg,_h+x_P^Y9)vc$@~BA","mV/yq0X,UNy~qT6mB\\.x","TLzcu),g<1q951kD*@&6","Xl&1xNOqr##OG9Lu(%56","B@&*jP|Spl)'>G+=>z&W","Ag]_4l%=]SK~pzpn+^Z]","oO9%9^ydYrzXWy=W`E@]","ZQlR5=025wQC}I]8<D=t","IzJB9w8L16WQ1;dHOvD+","GDRKz>fG<G5+)V4sf:^4","}++Gs)A)XrI+:Q*ATE`1","Z}t,}@.&r\\rp`pJVhOc^","z8C$oU8gD7MH{y=6N4dQ","kXaHXa}<NNiToXuHv{`5","Nd3}]|+++v`[JkAN6=DS","*D3;0:0mTYq8V_iH4Jk>","i:z\\]kWe<hzH)f(|sj)'","i1fUy:6m:n,XeH?;QRK\\","5~TK02\\I}jnOX2~7dw{8","nlq){[~ro659(y;|v'F_",";g^yFJi[W*=K~l;HMs$V","t%nhj>/AP<yznAqw#MB4","D=8$.%>Ro#sg)K|~4bk=","S6zXSGZ0ftJU{v%5}O)s","G."])) (aq (n75 ["$K1sDdObj^fFyi6>bOKc","$n>;4PIT%<d[Db2G%FJF","bg4*^$ij^DL`]`pskb<l","hn}Ay6m|>0Xe:3<c(73'","?02/gxWg%bnDiOz*sc*7","DD>ChDS`FP.ZGlCTdf;=","X{[ea,XckO(m'e}w'h3|","m?1}@)vqoDv%U:idLyLU","(_Z~1@G<*Msm&*d_<fNC","F1HZkQWhL5<~aLvN&UZv",":LP.(Zn,I$)L2)Ewndw#","Bc~.8SZbqzbYL&:m+t>d","PEZg3%oT[+Ba=N5.Qr2Q","A/7r%(8Z$YC9>^{)6GT}","*2%$.].\\(+g5u2Yn?ka0","t#NY1\\8o5_mrtsaqLU$;","a\\tL%cjGiNXPSbNW2V'F","'pi[A)_^vl:%eMh<YhUq","}@0QoC3pSOnOF1oR[>1s","09Nb9jFO3L{+X.$dm?D~","mmf98nRf_[XRE=$`o5y{","+&{;nPGIRC_Hn~jj]HAN","_H*%k=fDW}{4bD$Cf2|o","\\jp=e{,/SygT*lCs;byy","./Vi$3J,IN0u8NgXRh}g","d;G_h.h'rh86r(qT#JV@","gd1rnmE0VggM(\\B*Ag<:","DTY1>O2WC?ssG&5QJLDC","laC;3Lbq'$,xmq,%y|rB","\\=c66Jzcr4aAN%E<qh=\\","1S2vRK)K]_32&97M6v3(","VN}#o8S2[aY`*XS}+0Ag","Et|o#N.FHZ1GlM<$^YSQ","GJJ%0e43f/S{HI]@#Y}v","sGU|IdkPd1Tp,R2Rh$k)","(rt'v'pVI{r^Y;6wI1}s","(olRH3PYm]AvFzdc.}_U","Ew)w=iP3?(R7~5]<5%?o","@gXiA`<q&cz\\ViI+`t>z","(8e;Y}{,ikz1fV3+0[b+",")`>6QEob(J)lxI&]DX3l","jx5~L0[(3AbZ84p:OZkF","HD^k3,8%:2XUj/bmvK`{",";nc(6Ji01I(vqW'KP/B<","40gL`2Ow+1OstUJ9267m",")3[c`[j)}KT|+N1Q`4YT","h2][G=FyyG`}i3&VA0o}","G)=w@mw)_BU\\LVe:X&)0","5lMktu$I5=stKN;4S9fC","+|AqB]LGvBKz[PRT>u}1","miP`;DdvLHA<,qWs=Waf","[Z@eX,(W(*%.H4PDJ*<|","5~NAcW`$W:uz7F9i?[qx","#w*eW?,r.>(s3rDMN;5c",")8@]eKKdH/VTjQAYT#}{","$dNgH|wMkL[BnaCBTZuF","<p42)0.2PEN<M,1tv`XL","E|[#ze__Mw,w[*D|?z@{","vxX@u`GGr(}@wL/4{nwU","v8[T&li{(jT41`l(*AYU","9[{qHY(^zW/5#eJ3YIqa","{_7<Uwm4vfmGvzgfHWjM","U~6|x=PC8:<8?_/YmD&Z","TC(tn%2G2td'|,*V(+Cu","]sM+A|H'lUtgjNN2;Nt~",":9MKqf;\\;N<2Kw%GWkXF","ma6r|"]))) (aq (n75 ["73/uy&SgQO,.vPQDF.HU",":KxIpQ/pg_2~s,Eh,#Kk","O%3ExxN0B%~b,Ub4H#4M","Pnpp}0K3@0=@RP}jWqNs","cYA#[njj{%53gFQv5X~T","_Bc05.pZ}94/%PT\\swp|","17J9)MILoAVkpR\\Yc1'?","y=^CaBWd,bwApUf09u*c","9USL8WT@74O1h&^f#mrn","(/'e63oLWCf|o(,>&L<7","s$(bE~:Psc?=feC5Uc/d","I+[=Y@3.?hHHTK3#.ElH","VcW_B~g%&:YvH}~l@rdU","*y[PoJ7b*ti5Imsn)ykg","{@NdE*yfdS#pgxi9Q<%+","pKO:'EB`*'@m>()QBnFu","/;b,O1Mw$]'VPvd`sMi{","F}b_:Q0dofey|F?L:$O'","n&\\#A{@R9e:5c#}8Xs*e","Vvh\\\\_y#oq:J>XJ6YB:u","z@+.ZEmv.`v*2c\\`_q;l","[sy,|W[X\\Cm%6`3M.04&","X'];\\e,)4XggR_u)RunS","sZw*Y0.x~+ztUo8KuNJd","\\#OZo0^)4$E8l$lvOM=r","b=L0Bv'^E,t40eK?5JA|","6$b`Y9+I;z@&Qd~5H9lS","['2p)X}A~~w3IJZry:6~","$B{m:?^PD[ii#{'ojcEd","|z0QSB_:>?O@.>H@Y;.=","7d;gLn<P?e@oV6+9s:Ch","{Pxz*VCWQ[OM.n)l8s|7","}aAL1qZZ__b{r|&C}29*","GD;rvb*?g3t$g<[x(0T_","PNyap{&a2WGGxtp$^j{~","z2u4eXz$bST@{m;\\<V0.","xURt:/uXpwK;sxn_IwXY","4Wr6nF:l$~p8o/8b@$b:","n:<Ra<5JN{6sJE[_A~z]","\\.1_kE626G2.Y{[~V8{d","5;OEs<R2>2#)DDtf$=K&","Tt^Hi53VR.I)6Z|3Wzwc","Gkqy\\?4})O~T1:>}_@}(","4R?kE30i$C]\\LhQbAQcj","EZUBU?o]YL*xRpMu/6+m","a~(xdi]$lj_,FVW(KxuA","PSJqwU[qCSA{A|1~pI$k","J|QS3kac~*Y55fQ9fc/=",",9WCUCu1Hw%8E/,m(y+?","d.twoNS95/YKq/EjZ`lb","TV3QJ7:S84~pBCM,/gP`","J9C>Hd(>s09k4C(W<GnZ","'?WiRH%<7=$G%Up2q|QQ","v1@vW.3@$+$,'st`KDLS","a3~za4=ull&P7r,8)8ry","0d4;L$_;C|*6=AS]ChV&","KuVzS*6UO~pCqQ$2}mZm","e+XzuVX)EmZh%V{v^AY$","IMN`MwdW|J4Gvq'U7^ct","KTF^pphV\\<&D=;9,mzB=","cU7>='C)A.]nlk<q+L/#","T{uP]ZRk6@es|KHrgdgP","*D[&|=~r6[qj;,'fI?xp","$K_jHOF|K^6/=3Z|sG2&","4pxr~5f[($6GSJ1ZdeuE","N:1Z?y|A/(9M9=b^&(DR","nzc3ZYCb&yXRY#5:Ua6Z",".n@YOI#Yzlt958,kGI%W","6Zg+6da,aKhRJw.HhtJ%","4j:DlhNhYO.d;ou}.30m","Y7{_q$A3p/s)KD%nUIbE","<$3L4>F/djj#;)*u4#fl",",KfI<(;2{G8WF.+.*/,@","+:qp@bjB:/xtrBo5VEXf","08Wlk])%"]))))))))) (WD 61 (WD 25 (aq (n75 ["uxyTUI{M0$rP)HHii[=s","9|7h7$8i:6KlLt#6['YV","b|}C\\dY.z%02],cGk6=q","M>U^4wltud|j)uzr`WET","J[N+NVmtW*\\64I;T8c/'","$HRBmBs%|T,xWxdrv(M(","5N%>L:xLQ`v2}a^BFiOJ","w):a0M<SmLE,^~Yu4o&V","Z;yGG|i].|Jc2<ay6kK~","J6`}rxfn2dKyWC5`m_XP","+?v\\'#f=C9?5xO.EBR?`","|rif/o=..S9jia|,rRVv","G1+lV;5Hz2iX|pC}Kk%'","@Bm;s=j~;e*{b3Z%|Kk8","f5Rr~*t+y1.lz&#YVPHc","u@BHMvCkC)%^Xe~a|Zk=","'>s$zU+?DM(I+31jn&\\6","{eaM$#n~J@_%#4}(+$>@","Y3dRJl.?r&yfikFsvS+h","~hyE[:(*<at$Ah$cD6C0","~\\fo\\O88;,\\RL{bLn~IB","dkJV2)dA'0rcNwN&K&8n","W^IvGG,@+5t(%J~W2YVX","xEC/lSxOtT^{]r#Qp^$U","[T}g4h7Hr@T\\2+cP8Tqo","l1;VQr~0\\aA$tion+R#t","cO|v~a'p_A#_Bh^6x;,6","&1?_;#%YM5NZYlI9obE`","62P&NSmh?+#}mv|.9.)^","hJT(YZ]L'$@[azpCFDj3","TPtKQaI$zq*06jHMZN06","*WAb,;_uA<VO$@OVMjZU","Udpy(f_6*pYkYt~'0Ui.","r)7#@,5(<oMFJnud;MLa","sF_FTZQr)c>3|x{Z'W,k","}FD6V{%BzV?H'%=z3Q#1","UGtFRNN4e3g4XWShxqTz",".7leSk8V_#|Cy0\\Z2z=r","~rdE$UB\\Lyl`Zx(CGg;b","yy67~f%K/LFLZIFN20We","1+K`]x_~beN#..#y4E;g","<}B\\kvK5Oej+Iv1zIb.K","n+s\\Dx}=R9.I^tu69Jdj","$0hXkU^1u*9:Py#oWCvI","Cz'yNHt5b>hd.h[>f^0\\","]_;;#Jrh.,]?q+gg[8]]","Kw(OZ]ujZd][|A13U`1]","~`:^Xkxx@sHALZdaLA?u","s#K95)#$01hJYm_8B<=S","jk/UX=_L7eyqM%p&=@bX","Fu]6Tr;#zZtp<{sDF<gM","B55J@*e\\N<++V:yPW*Hd","B.app\\aE](U9M.k3?8>O","bOF)Khv`4z^X(3mKK6jo",")(3,oWK@u?v6_c^9,%G*","kh2dkY7%*$t4w,K8=^>3","pq37:7/BCfFW#<\\vjgw?","Nl,G|bZ$&os`gx8.Mcme","@uuIJ'^qF:mIsZv1T&\\5","^Q.Xl`kz*bXw.bc:DkCR","N)M3~K{Fx?`&<mXXt9`I","p.M}m8V3Ysi[mz|mem.O","*n0E\\&#/d]F|MCn_J\\&4","amo.<Ql:n+n4yZ.>:z?o","(2\\/7mW:,n)LTw6,#]?C","NN%8D1~0DcGrZ\\]B[e>K"])) (aq (n75 ["17u&K1<]cbAEowk<4JP5","?)`I%|#^NZjn1a5Uq;hF","C=eW]TWSEP)lARcrd<Q`","byZqw.>vJ3/.|{wvSXNN","_,m{[u=5?J5seaY5V>Yq","c:SS<WmO7?X>z/'zSy3#","bB`8w_F;ice+Xt:g>xfH","iWKs1%|?7_1YG^Erxr6T","&UL$fLHNIW:46ibR46u:","rS4'UAx}$tvk>3tLE{.z","XZdOhDWqTeWy<,tD_9^f","6b\\@q?=8f8`^IN`w`}>H","[X;o[V$UDnDJ/zmFA?2o","(bso,Z0{$x~{(2uXS%^u","^['3I,pWVmMTH)x=5,x?","(D9ipA|2)x^O0lz/UX_c","|.kp`w5{efMHwG^h}N:9","k:.*v0Wf\\q:yhS=1sFrd","vWT@cu[4nmEsloIPn^vJ","cm(d7aiWo?$gwmEAQ[~B","tEphg0/.h#yY8QyG<H\\`",",P%YY),Jf#2oh_l1tj:h","3?7JkZG`b~ft)+SsdGO:","NImb3qI&s50s%xq0ikKg","9aW@gV=rS>[h=%<xCi4>","aG|j(Y]0LOd%#/gfw(*5","<.v.M/nQKRg;asA&vp7C","2?T.^^t@uy%YXDoQxl~}","V9*e]s`Dl}^?,4=@3QG=","*a*Kx[SQ,>0)eg58N`#^","Y2&t'6)=pJY\\o1R6].ZR","rbk(~Br7>,iYioSEotq6","?Lw;=P`@*<\\58x;DD)2f","v3DRQypeo}j09QG|G9X1","|P8w..u=&iHpC/lS_ELF","j^Q`EVM\\IRpn<,|@U|xu","%IgX;c7Ml^0'I9HrdI+`","n{#rtmE{Oj6.(PE)|pTW","`iUv]iiD4]{=V<L['tf>","Dz[O{YaC/~Il:.dh&sn;","9uoU2asQ3lG>k<o6g&kQ","+2r)qU<drEG~Yz,J;v>c","Jjp<an9CTEcYX$4*9mgF","?u8a.J^'mP6R&7|Pux\\A","%+@$Q2#w`4RUYs`n.~5f","0+U~5h@$=c|=54uD[Pap","SkU.8g,S4fc>Sw@LJUi+",",.%Q3:2BI<a3`3qQ|X>x","9bNy%t(Lh/j)Un~|;WIE","XjTdIbn1?I*/rh5ugu^3","qK0XW'Eq`}pFXT&fQZ.Z","=>]r3*o*_M.5Fd0%9(&j",",zsNV4%6(:j?YB2sS<WV","y/8F$H1cb>_,pxoX.b:'","zQT;+PxI'lv)OI#',RIQ",">4K1?8RsY99_SFlp+7[W","lg1*@TPYCF#HSi~J/klB","vp8/yMBKPG)F++xh0cfj","y'U]Z9I_UPWVra%PMiti","mYXY6{r:IPg^EAJ(i/l{","9A/8,V'1XX_Be{qlW(tr","?'|TK(+taBE^$9|#OHWh","qe2N}b/Rq}FiZ)Vg9?{]","9o)X1P~qyR'[b)FH$elZ","T>|Y#npVxuP30RnyRMK;","I;w8|92nQqR7Q+xn+v`Z","_LNVPOE%VSUW'*f#0e:q",";sk6R\\_x4{ed}9;Mx}Tb",";cUcZr%nlNMlKF&2D@lz","8PFio*+dLSW8CGd$sn*:","*W4\\t/R|x,X`Jvql{[=8","8EKT>DF$E'a[CL'\\{t]x","&u2K/Nwm<.Dz3TmcxbpM","@Z2_pIEKZjg.:ri7p;LT","lExIlsN`%b_:)/HEs30q","~:iXz.R%L+IN8M;34T]D","ydkN}H8EaDb,Ad}\\RLK>","bK0F+'JD@kGVC6[Fdaxl","oI't|[yM8*40+Quj^')e","G1aehwfFkl*}}Bt1#I9O","?'}5Q)GbLfz[>G1z,jxR","w[}>I<O|h=E_lwAVUC(+","b4Qo?WODbP;>&_<SdTJH","q3ti(0N74`Ic+(<_Z~h&","N;a0e~\\kGb695yQqjv{H","pwjJEm0dCCOQat+Q0f/.","S6ae{@IE}8'E)YB8*]1Y","`]p(`e`]`6k/0~;>ML:&","I\\YHj|G~P7o$C@mU%{PM","KWMxbB+%hN?CnEj[SD>C","9^WJ9txajm()#76.k84|","\\ywV,?EVfpa3XhpW+_W_","DmGn>E~(4*$&/PLQ7vC^","p}8<zs&r4Vh`P;>`L:P`",",Z4(VP&Tmmc[%XY+I?6+","hn@{GXw`*H2Zw;%?xez7","aAv?:l$Sb5W|],\\r9v~G",")[=x@Bb[f+,R*?1O=Szg","P#},cL[Lx_ZL7VK7pJ+P","[YzxHu.W3}dtp$(}d#g=","LkLs^Q%&4wEH%\\.vN?;S","vRTpD;9YO6R<%#9HY'^r","M>U.g.UF<.peZA#)\\;,m","|Oer1Ph]"]))) (WD 10 (WD 60 (jI 132613 0x6f5a10a00) (WD 42 (WS 13 3 0x21520f485a) (WD 20 (aq (n75 ["'iK[6*/EX*)$],7.fY\\H","1|gb^ibP}z7iudU{\\zNG",":0\\%f1Vwv0@.7r8hpo*l","S^>7$t1.|vO8'gn5i~Q@","pU2Iv3`4aY:v`XQ5|@rM","|$Pq&%7i$HdF9+aP{o{X","_XWR^BL^,M/IPS9#exx'","Om`KB7tv^By?u?0$>pX6","}z{09S9UR*pJ*dCgbLJe","[+lFqjb,r5v}7#YvJ7<+","#H*g@b#o.pQdbz4g=%H;","Wr$&jQYt[sy%e1Q/ZR)#","mRSr_@Lj2OCyAa\\0#jO0","Q=n$:0z)`*'S>@IvrY4A","i7O;Qj8<)3'c%2dq}Z8x","LZ^(|L'++UcgWet4qK&[","V^0)4_G\\NfjCHkY6[>pW","<K`)ajdVCPik<ar(l:O{","{]WOE8?Z>iZ}zvV;T,/Z","pPg~dQa`d>,8#a;4@S=C","en^k'C6qQwHJmg|<z//9","gd?wKXLls6[H3W,9&Qr<","q8O;[Ft5AV3Y=PV/Mmg+","z3t`\\m8NEuLetO*@[O4C","{PitzC~'aLbeOwLh,lva","49xtKTq'_F{cjIj]7Fij","Nu_i%h}WS_3H]oRxkWAF","a[\\?\\dA=%>?<b2~(XQM_","y`:GoN}bjf@hU]JmGRMe","0q5A\\1Ojk6%Q/2.F6vsD","J.I#its;Rn_W3}App(o7","72djoZd)@erCqHS#V7Fo","HKjJZMW0TcZtkPnh(_tP","nuU,gsf+tzcT?$/R^%c%","kV|ha#s]dAVx$w7&nIQ{","c~DL%L^I(%&FDbp)[Yf`","J+I8oIV,S/4UO#A\\DR+(","y2}sowfooR%Aqckp5iJF","G{jlm[a6/2Zk%fw5U'`#","Bq$N,JfO>:#N'a3d^$u;","1%O`.%).U>^8jt3"])) (WD 50 (WS 13 3 0x41910c4806) (WD 24 (aq (n75 ["%B:n~2|iT0@;r<xv2(H3","[Phz0pVaIPBK*#'4n@'#","aGNBJ0`#4+,C~ySb?XAt",")\\o|}ZVl\\5#+KlpT<OC2","r0K<R.My)OD)R~(2Qj%U","u~F,Q=mBwIq?tqf).q]`","PksRXb.hm=x9`AF@Q.Ig","03/Zo&*'7y,El3YcZc7X","'Sx(^qAvBRB$F20i@8j'","F@xNFhm};Ke|ru^_rj#m","\\=I=]q0X%$b@,H]/r*)N","c|W3]H9y[ii+`zmGm&D3","UP=@61A/$x;|m`Mn}J`,","gb19:%WZbtoE`bD^+H65","NWy%?5szIRt}K.$QdFP?","e7XP1CfjW~K81XuSENvS","JL~v;Sj.|htG0IvK*LAY","L])P;AmW02Vt?R~a.BYU",":60'uHq=<o'phil&(k_}","R7u4S`nAq_\\4<>UH3ReS","+.t%b~zB^ez%l9P}'CDs",">]cPcJ*V]hkt~B>O}0j]","P_JCuOEeqEPD|N9K1c=Q","nm'eQvniZ4\\sofo}<vp}","6{iJC/L&z>OEy>n\\&muF","0@a:Eyv%cAERqoD`+j;x","f%:>ddBZRaRWX)EfP0]S","@U>P%(U#h=y]?BX$4eb/","<|E9p}*_$=_nyzTp3OY`","9M+x6rZ^RwD9V>6VpcLG","~6<2z2n8048X\\[$paMv1","Q8O=/+{r4\\Y&y/6Ew\\/?","4}3>Lf|ae%I(_=CZ07>0","Wk?G,wGRWN1'@p#jHm}F",":[TYyFYn7qiqq;Cyx1U,","h38<R:1au:^@v.iT610V","%OPt=KLeBT6]?7jAM(Bc","3~HD(avIt^B}d:rt1sH;","XBR=svwOD%7d6FB:R(\\o","m9:@U+oK[?'=T9l)qR/.","{(Sp&<}`b|qh<SfIIpjv","L%ECOBG*Kv>3#FEUJyhk","Bf/l}/}[BhA2Rv;>GwC;",";(|M&Qew$sCFU#m23of;","DZci\\'s^&.yXf|`u0P?b","Y{Apg1X4#LY|C4RA#tN$","P4M}*'67Korv<%\\NY2+F","G7XDm_vSp:)>$?:_d9@g","6G8C:n6lYh}]Q9us(DxK","wL'd*]GjaPMJv'B$B]q#","G9mUx<;W#d$yC^vQdc(l","9fY1Rb:jWPmtp7Jkc~[Z","JYd;}PeyZj#/h2:|t_F2","0..{PNzZQ^g/Rt::VHzO","6Z|.*aha~lwHNj~CO=|x","{lz'Q)jJp$'[FP'4^TC2",">bcvXn(7:fV[AMwRj|2@","5O;jrXl4kyNTpwPoFIP^","2Hf}N8nf3NM{'IRP&~xz","~O@c;iMKs#K`a*i@5R|)","FDfmW%nPMuaHB_qxM[gX","fYO4o)VOH6bDjGZ=NWc}","vTB#sEw.9o6EcP$h0TtT","Vpx7.uslzF.(>>X;4>@5","nr6A~LW4Oh:^:Jdx+0~s","F(_1C9T3(4\\x34]zX;]y","+'P#PI/PdTL,V4bxiOdD","d];;sw|lugP(x#Oo4;Q2","2}(z~xG`]8=x:z(h0^$f","82m%&ob#B%Zu|j96hovL","?|l8`~\\@:\\eOA;hUTyjJ","oOC^uQlJD{60S<u3vBcb","axh^7(/z6M0&Aa7Xv}[4","{^Ee];@Q5oP=\\]YM;o4M","U_4r`_E;~pOJBBh>^2Cz","[s>%?J`q`$l:TJUKvg`m","M]/+Ag^49l{:Y)ylK}pX","9G70\\<gx0qnqvD^hiyt0","@Z]*A,Q,]w/qKrfT\\M.i","]m/B[=PX<i>SZr)gkhKD",",FK3uWD\\CCmoE.X$D$4#","IqWxX:E7?ZAxOl;>\\FW`","%<%Ry,GHig;X<_>.Ja.7","*tAkZ*m2Mt3F:xxK>rI'","K@kqnd;v|}aJ&)1W+Bj6","/.??^HQ(iYWtYe\\M9;e^","}:vUuB*;Sw`2eG\\l$k4*","f56zWi3ebzxSb}q]BS=4","yw(:{nt>j\\7hrU?"])) (aq (n75 ["UV*]'a@39,mk9V]Luz6l","(+NToFg}T+}:^1bM7%pa","FU+~|zPxqNG?:sWn5$37","q>inwVW_*``VaJlv]t3T","E)t,p%NccLBifQ9?ae{?","sz=L5}DbSu6~bVXIK9Yj","/>oF2hydjSHi2q_5l?=x","ewJbq{?YG0Y?:1$)=YcG","F<PgVGjAgkx\\ZC^@bKvG","xjk,c4n@.yeaY<r(xTkD","9cFMKJMd+)@7^.jwVi$5","}|b_kj6\\G<y9;J6WT/rw",";ZKWR\\]^A(bC]vn6J~^b","R87xh*TPGDu+fD&H&13Z","L#>~8Pwt5HeVp_={l;J2","C^NX?3>)\\hC\\``E8vS_P","8\\~RYnFYWv\\Ef4QRl/Sd","<{hTH/A&<\\KXzIu7:Uio","OkM\\hc4bdOz$O?PGq60,","F5gJi%(jJY_9Phl)<}iI","ch2nACkhao?<O*i}]'2f","T~/6%Ifg&Q~q)Qod,QL(","9LYUQy>QF`(dPZm9dOC@","GX=x,a9J^A?}iP~5jWo=","C;X]ZNveakD@eAVu5*2T","hVBtj|QvRZSZj2H8]vOn","kJVDGx3.2lL<*v}[U&^8","nTxAV[z\\f)o|WUa)MDU*","`>62nAf`6BnO08%'MrSX","xmfM8G~*ODq]3Dr>S&(q","jj=Nn<]:XV.e)Uhe1b9m","'vlip`f9?z4%Hh&P0^<c","NeU%?;>)(Ys{1|\\o0\\aa","e%IRJBx'XmjAL0xL{Vt9","8m}ygWi`NSm>P*3DL[`M","ZA8}ZZ`(:k?\\;XbF`s^?","P9E=N4Q{)2cq&I4C}\\/@","pzI?F_y0?kIIpDAXm8T7","ikY72$L/*l&#=$N?Nwii","1,$w]8]VrQ1KbD7J?>Gn","mso7H|M3gM1v#Ak2M,[|","Y{H#_0WuSdo~tR(2,rWZ","oi^O5R`}4zjwQzffSuiU","xyL94[R0Zo<?7&P1Mv<r","fI<Lp*L&Xo,Dw<CzUbFV","A#&V1jx+e|Qk~A)B~@0|","u9o_yDJCLJQgRngM,Z)O","[mfYe=5$zO{+F/N~RdXK","a{@MeGRFnTB/Tn+.$dTV"]))))))) (WD 42 (WS 13 3 0x21520f485a) (WD 62 (WS 13 4 0x83e205d03c802) (WD 52 (aq (n75 ["$/CF^VHqGuHhrdimG&$8","kzE=M/#zg_rCu=Oiud[>","x?(.+;sC4^B.LT;l/7RM","13\\\\rlTC)m:4SZ_Ve7.B","1MC83Vt<Q0sen@]>+Uca","O@%r\\b:Z_w<$()y`9fw[","3+X:w$.}fZB?,G6X#z%X","4#=58.F5`G.+\\D&G#Ew^","+Z+N#g>)5cW^9yIZ)nV8","Dr>mLk`F75?/GpTZ#^;)","lRx1kb0b6DB&o39/w$'_","med4g`*_9b.VrwFom:6{","#Z._~Q>v%',*S./;Jn8$","}GIAvP|P1WE,6Q%+,5S.","`P@}A#..V9aSLp7muT^|","/dEn$aiuCic[wMM|U#J\\","_}b/]+*t?nuHO%lePS&U","{`k)'bDUhQD@73JH(qE:","ih5CwG>(RZ1}q}s?B57/","h[m1t*w*8sEJcOY3+&>k","rAW$Vr?}G}`eP~Q=fNQX","sFh*`_h2UgZ3qS/yh@(.","9lo:F<MfzWbZ[}9%Kw'$","Jx*`JYu{rrd.~>k&,N?q","USj,ey*(LNV2/_jr3Xn$","xbe/{5U0y@R9?_@]g?F*","Q:USK<h%q6~Xp>=Ab2zI","_8#:NOZ`ant*5^2;WR/h","vmc75#Wip()='):w.F<Q","%wQ`g:0KkrYV:WmJDpj<","K@G(,B'YW=)(hCPkNX3%",":l]%:@;k|,LP='5hP\\Au","wp}^(=bGC8kE#%m=#k[s","|Al.QwX9/<(I'L}L_Ik[","fl\\@L#Ah^:6HL71rvY@~","KKMdNf:rz`>x5DVHdI<h",",q&S:7:JMu`#;%VQU[*A","JZ#,[L2`'^NhEA|131s+","G[PR*:&Y}_v%JmjNLQ09","hzg9d:DE`K)0S@81x5S/","}Rzq$3+1KNa6NL}w`hDQ","&)x/kaV)u7v\\L{w*QmAC","XNYZA,T]Vs8y]Zhk&13S","hRCMJIX6H%O]u_~&&%d@","Wd?DO^(s5&'vQX):Xy9C","V>*:n0,4R[+a)fS{(`gl","Y%5uq(uCkpo;%KG30etn","mU351CfZKIZuo{~S;r3:",",rT9EvhRW/5c(tm)(ISo","eExF{5AT8Dv\\lJ@PCuh9","vN}*YA&.lS26jPPAH.eK","En5g<jez/sYn534ar[<F","R1Nz8}<Vy&P|JITOv?1,","AGG?zY]`Y|Bj,H}}hvWw","turbYGc2\\D|LDITBteR6","hF~*h|AUDW6,#ZvQ{l6c","w]EP_wR6>%f^aimhYCdp","7FxcS5nH\\s20zfJAXrG<","`\\OG9;Vd(4|WI_B=J"])) (aq (n75 ["M6Gf+kV}:Iz)F:{y]VS0","JN?aFtX4#QkbmYmV2=zM","SG#oQ)]jFg*~;P@'T'r.","_?cLqv?N??6tZIypBjB]","]28I^,HW[zei.k2+'`Z?","79~#LP&0rA0aRRWCEW,(","Vz5l`l3A_g|P9qL6lZ{T","'[~a0}K(U>b9^AcqJ4<f","'N[9$f>9m=CE0>fqc,l#","|FafbpYwyt?8E,M3j^EZ","q,f/<OVadb^KZSRVP\\(&","X]pw9'Cue`nS'*@fnUn;","8`_[bd*>if8hwqFRbSpo","(6xB5AI:$2rH@oLIknxj",",S\\2nHcIRceZHFw_J\\M*","9nz)]Zc9~Y?h03e94<gd","k(@)/Xyk7X_u0qHQXpW$","^;M<?vtigs?I,'kVY5zS","j{0rowdvX'Hf(u%`4a*d","L7&,Vuyc'no(4a7|*u]F","H<3?Pj$7C5`(H]~2,zI?","m_>}'m[;Myms1#K_f};p","n_WQS5z(60<SE7j))Cg'","B:lK#><?24l+T@@iwH=j","t*ZNs;<d:O:lWl1o@#q:","7Et#,^TsE&r'8xmCN(]n",",3nz9_FKKCnkp,<>(1J5","J`Dkm*#Dg;+xNLXmH.i>","5?Wt^udI{hRBHy9<dtXU","6EcJBhn:3).M?/{u3F|Y","dLPEI^=BJq$fi6z&&~Tc","=kRw]?&mNCm*f~bWUFZ[","ZU_`N7CVkaS=5m2FK&)c","dN4%jaVXtIl'reB0k4Z9","alqvLG+*<KTXHI^eYYKq","zo]AMU[\\HIQFp.K\\B=s7","*xj2y%Zz.x]tA_of#hCV","*4<[E?$V/UcZu`9/2B7w","a%~W58[L{+opFBvY_CLf","$VP#`:f@<tbC'r`3_07y","Cv,rld#L6J7Gt%xlf>wa","g~3g[LI8{dcvS_{(:D6'",";SF_}A+kZP`9j5jvk#.N","ud5Xh'&9ZSnWRgnd_D:x","v{~o/>6l'}?$fch|qNLb","284>/sKX4&,pl@T.lNQ/","7LRgP2Vc/pEGVO{dkE10","+r>7W+7pf'`2rT^u^x/m","30c#]?dt1t5+|^<#W5,`","{e.g96V'.w/_;zMw7\\uT","X1'[0DwL4dzm<{@ObPtM","X(~m0gFpgi%UJeyBh6>=","mGh.6J_E@`C_AQqjvGSy","bG:L>%nd?65wMaUyv>|2","kwaGhcq^k`9>;Y,o+tN=","HEpR#>yVXbmz{<E?y\\%V","Gn:zjsnZY;R/~E)p=\\r#","^q+5.2zm7t4Jm$Xc>2|p","lq~<_k~v6o*o~PJ&coT@","^7~uJ[n,Sn(W6AG#O:e>","';L2WF#HT*7X^7$C6ncF","aYqb=EsC2luTj/0aC/.`","Rp^K%DQ=Tw%WC9eS'ZF;","bziB^Mo;zoIR/9vX:z8i","M'M3i0MBR\\|$gROr]3#d","[Y_(t41PXrXH:9CK=yB$","mJ(6~vQxg(*^7%Lhl>6,","#m2>NK_\\W'O0~?g&bPFy","4*H^rR8V9{}os4@Et5GU","}$_=/I;r++'(Hc%37n[:","QE}*%IUL|G>LX5gJa(WJ","CJ>aM{.Ba8i_iye,@T[7","D`j8SYnM\\"]))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exception n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*0+300*n.middle:=by
 by_contra! bad
 have f0:0<=n.middle:=by
  have aux:=pr.middle_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=n.firstNumerator:=by
  have aux:=pr.first_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=n.effectivePole:=by
  have aux:=pr.effective_pole_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:0<=(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.effective_pole_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:((0<=n.initialSource/\0<=(-n.initialSource))\/(0<=(-1)+n.initialSource/\0<=1+(-n.initialSource))):=by
  have aux:=pr.first_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:((0<=n.finalSource/\0<=(-n.finalSource))\/(0<=(-1)+n.finalSource/\0<=1+(-n.finalSource))):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=(-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle:=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=(2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle):=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=(-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=(-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder:=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:0<=n.determinant+(-2)*((n.effectivePole+1)/2):=by
  have aux:=pr.determinant_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:0<=(max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss):=by
  have aux:=pr.shift_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:(0<=(-n.effectivePole)+(-((n.effectivePole+1)/2))+n.wronskianOrder\/(0<=(-n.effectivePole)+(-2)*n.firstDirection+(-n.leading)+n.wronskianOrder/\0<=n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder))):=by
  have aux:=pr.polar_exact;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2):=by
  have aux:=pr.middle_plane;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:0<=n.crossOrder+(-2)*n.crossPolynomial+(-n.secondCoefficient):=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f25:(0<=(-n.crossPolynomial)+n.firstNumerator+n.secondDenominator\/0<=(-n.firstDenominator)+n.firstNumerator+n.secondDenominator+(-n.secondNumerator)):=by
  have aux:=pr.cross_upper_first;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f26:0<=(-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have il:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have jo:0<=n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iQ:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iU:0<=(-2)*n.firstDirection+(-n.leading)+n.polarOrder:=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iz:0<=(2)*n.firstDirection+n.leading+(-n.polarOrder):=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have j3:(0<=(-n.determinantRoot)+n.polarOrder\/0<=n.polarOrder+(-n.shiftedRoot)):=by
  have aux:=pr.polar_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have ip:0<=n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss:=by
  have aux:=pr.loss;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have j8:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have jc:((0<=n.secondNumerator/\0<=(-n.secondNumerator))\/(0<=n.secondDenominator/\0<=(-n.secondDenominator))):=by
  have aux:=pr.coprime_second;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iR:0<=(-1)+n.leading:=by
  have aux:=pr.exception_leading rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have io:0<=(-1)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator:=by
  clear*-bad;omega
 have iY:0<=1+n.effectivePole+(-2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have iP:0<=(-n.effectivePole)+(2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have jC:0<=(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)):=by
  clear * -;omega
 have iT:0<=((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+(-n.wronskianOrder):=by
  clear * -;omega
 have iW:(0<=(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))\/0<=(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))+n.wronskianOrder):=by
  clear * -;omega
 have jw:0<=(max 0 (2*n.effectivePole-n.wronskianOrder)):=by
  clear * -;omega
 have jA:(0<=(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)):=by
  clear * -;omega
 have j6:0<=1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)):=by
  clear * -;omega
 have iJ:0<=(2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))):=by
  clear * -;omega
 have je:0<=(-2)*(n.leading/2)+n.leading:=by
  clear * -;omega
 have jl:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have iK:0<=1+(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear * -;omega
 have iS:(0<=(-1)+(-(n.secondNumerator/2))\/0<=(n.secondNumerator/2)):=by
  clear * -;omega
 have ji:(0<=(-n.wronskianOrder)\/0<=(-1)+n.wronskianOrder):=by
  clear * -;omega
 have jx:(0<=(-n.firstNumerator)\/0<=(-1)+n.firstNumerator):=by
  clear * -;omega
 have im:(0<=(-n.determinantRoot)\/0<=(-1)+n.determinantRoot):=by
  clear * -;omega
 have jm:(0<=(-(n.leading/2))\/0<=(-1)+(n.leading/2)):=by
  clear * -;omega
 have j9:(0<=(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))\/0<=(-1)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))):=by
  clear * -;omega
 have iX:(0<=1+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(-2)+(max 0 (2*n.effectivePole-n.wronskianOrder))):=by
  clear * -;omega
 have iO:(0<=1+(-(n.leading/2))\/0<=(-2)+(n.leading/2)):=by
  clear * -;omega
 have iZ:(0<=(-n.crossOrder)\/0<=(-1)+n.crossOrder):=by
  clear * -;omega
 have jB:(0<=(-(n.secondNumerator/2))\/0<=(-1)+(n.secondNumerator/2)):=by
  clear * -;omega
 have jz:(0<=(-n.firstCoefficient)\/0<=(-1)+n.firstCoefficient):=by
  clear * -;omega
 have jk:(0<=(-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))\/0<=(-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)):=by
  clear * -;omega
 have iI:(0<=(-1)+(-n.secondCoefficient)\/0<=n.secondCoefficient):=by
  clear * -;omega
 have iM:(0<=(-n.effectivePole)\/0<=(-1)+n.effectivePole):=by
  clear * -;omega
 have jt:(0<=(-((n.effectivePole+1)/2))\/0<=(-1)+((n.effectivePole+1)/2)):=by
  clear * -;omega
 have iL:(0<=1+(-n.polarOrder)\/0<=(-2)+n.polarOrder):=by
  clear * -;omega
 have ja:(0<=(-1)+(-n.firstCompanion)\/0<=n.firstCompanion):=by
  clear * -;omega
 have jg:(0<=1+(-n.firstCoefficient)\/0<=(-2)+n.firstCoefficient):=by
  clear * -;omega
 have iN:(0<=(-4)+(-n.firstCompanion)\/0<=3+n.firstCompanion):=by
  clear * -;omega
 have iV:(0<=(-n.secondCoefficient)\/0<=(-1)+n.secondCoefficient):=by
  clear * -;omega
 have i_:(0<=1+(-n.determinantRoot)\/0<=(-2)+n.determinantRoot):=by
  clear * -;omega
 have jp:(0<=1+(-n.crossOrder)\/0<=(-2)+n.crossOrder):=by
  clear * -;omega
 have j5:(0<=2+(-(n.leading/2))\/0<=(-3)+(n.leading/2)):=by
  clear * -;omega
 have iu:(0<=3+(-n.firstCoefficient)\/0<=(-4)+n.firstCoefficient):=by
  clear * -;omega
 have iy:(0<=3+(-((n.effectivePole+1)/2))\/0<=(-4)+((n.effectivePole+1)/2)):=by
  clear * -;omega
 have jE:(0<=2+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(-3)+(max 0 (2*n.effectivePole-n.wronskianOrder))):=by
  clear * -;omega
 have ju:(0<=(-n.crossPolynomial)\/0<=(-1)+n.crossPolynomial):=by
  clear * -;omega
 have j7:(0<=3+(-n.wronskianOrder)\/0<=(-4)+n.wronskianOrder):=by
  clear * -;omega
 have jr:(0<=1+(-(n.secondNumerator/2))\/0<=(-2)+(n.secondNumerator/2)):=by
  clear * -;omega
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 5 (.branch 4 (.leaf n.determinant) (.leaf n.determinantRoot)) (.branch 6 (.leaf n.effectivePole) (.leaf n.finalSource)))) (.branch 10 (.branch 8 (.leaf n.firstCoefficient) (.branch 9 (.leaf n.firstCompanion) (.leaf n.firstDenominator))) (.branch 12 (.branch 11 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 13 (.leaf (n.secondNumerator/2)) (.leaf ((n.effectivePole+1)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf n.initialSource) (.branch 16 (.leaf n.leading) (.leaf n.middle))) (.branch 19 (.branch 18 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) (.leaf n.polarOrder)) (.branch 20 (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) (.leaf n.secondCoefficient)))) (.branch 24 (.branch 22 (.leaf n.secondDenominator) (.branch 23 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 26 (.branch 25 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 27 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨il,jo⟩⟩⟩⟩,⟨⟨⟨iQ,iU⟩,⟨iz,⟨j3,ip⟩⟩⟩,⟨⟨j8,jc⟩,⟨iR,⟨io,iY⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨iP,jC⟩,⟨iT,⟨iW,jw⟩⟩⟩,⟨⟨jA,j6⟩,⟨iJ,⟨je,jl⟩⟩⟩⟩,⟨⟨⟨iK,iS⟩,⟨ji,⟨jx,im⟩⟩⟩,⟨⟨jm,j9⟩,⟨iX,⟨iO,iZ⟩⟩⟩⟩⟩,⟨⟨⟨⟨jB,jz⟩,⟨jk,⟨iI,iM⟩⟩⟩,⟨⟨jt,iL⟩,⟨ja,⟨jg,iN⟩⟩⟩⟩,⟨⟨⟨iV,i_⟩,⟨jp,⟨j5,iu⟩⟩⟩,⟨⟨iy,jE⟩,⟨ju,⟨j7,jr⟩⟩⟩⟩⟩⟩⟩
end Sm740exception
namespace Sm740exterior
open ugQ
private def tbl:=a8 37 (a8 18 (a8 9 (a8 4 fv (a8 6 (a8 5 aJ nP8) (a8 7 aY (a8 8 nPv nP9)))) (a8 13 (a8 11 g9 (a8 12 (ab bH) aR)) (a8 15 (a8 14 aS bI) (a8 16 bJ (a8 17 gb gh))))) (a8 27 (a8 22 (a8 20 (a8 19 bO gi) (a8 21 (ab gl) go)) (a8 24 (a8 23 dP bK) (a8 25 (ab dA) (a8 26 (ab dB) (ab (a9 (a7 bu nPu))))))) (a8 32 (a8 29 (a8 28 gp dD) (a8 30 dF (a8 31 nPz bx))) (a8 34 (a8 33 bA (ab gq)) (a8 35 gr (a8 36 gx (ab (a9 (a7 (a7 nPp nPT) nPd))))))))) (a8 55 (a8 46 (a8 41 (a8 39 (a8 38 (ab dI) (ab (a9 (a7 dY nPK)))) (a8 40 (ab (a9 gy)) bC)) (a8 43 (a8 42 aA aD) (a8 44 gB (a8 45 (ab gK) bf)))) (a8 50 (a8 48 (a8 47 (ab gN) aU) (a8 49 (ab gS) aB)) (a8 52 (a8 51 (ab (a9 (a7 (aj (-2) 12) nPV))) dJ) (a8 53 aC (a8 54 aF (ab dU)))))) (a8 64 (a8 59 (a8 57 (a8 56 (ab (ai (a9 nPu) (a9 (a7 nPA nP0)))) (ab bN)) (a8 58 (ab (ai (a9 nPy) (a9 (a7 nPA nPS)))) (ab gV))) (a8 61 (a8 60 (ab gW) (ab (ai (a9 (a7 nPB nPy)) (a9 (a7 nPC nPS))))) (a8 62 (ab hE) (a8 63 (ab hI) (ab bQ))))) (a8 69 (a8 66 (a8 65 (ab hB) aO) (a8 67 (ab bF) (a8 68 (ab di) nP7))) (a8 71 (a8 70 (ab dj) aN) (a8 72 (ab dV) (a8 73 (ab bM) a_))))))
private def av:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 4)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (WD 46 (av (n75 ["6wvfj#]m$X:AJoCq}AuI","=fuU^otUt:#;k\\xxwkzb","{*Hbp(78WShKTs6Ly>}D","]B&v:Sc_*R6R~#Q|MMf[","C]xH`I6ko_b}:%46aX`q","Q_7F1@R;Bp4/}2LP^987","rH*|V6eIX&ah$\\F\\1`nf","#>q9`/hvO$I?Z|t,QxAT","6?S7zS8rjSl(gw#$AoR[","0CCd0)t^p^jJWvnmPAj.","Wy.9CGOq\\gdtO87`C>V'","5&'Ri3z{SDj7gV}8QM49","AIRquLXPEEV;|ow3vb+1","(tIP?x2}g}:ko]x%t|>T","wAHd8tb}b"])) (WD 53 (WS 13 3 0x41a90c4800) (WD 57 (av (n75 ["'v'$A;iE]TG{D'4%Qs","m\\q}k<u,5fytlZqITd","u(Z}Nw@&YG'XVD2}A$","SH9*`nBaI/T`ts/7]`","*=xdrDCPH1QG?#~Z1{"])) (WD 33 (WD 10 (av (n75 ["LxA(V}Oxm/zsGRS6t5)6","g.3<.ulfL}\\nKTq\\84nM","&HL=j.@+]J]\\2\\/2.V>T","Y0K,1%N/)=fo$E_4%$d_","sMC9mWgUvE`ne5:1(h]C","a|sOnh7>oh<<[HZO9m24","jGfgzJOPO.5Jh'e&)dvo","VH9m9T+`Tnbiw|%^G?hs",",Ag4%gNyC%L+zig;m%d$","bY*]^sUuD6&ZpQ5POUL(","h&Z~f?v5K]l_pU]e9]QU",",%jbYdEk[325qOA(#0Gq","FitLTLds%N+9~QRso^y+","%zwvE4eo'[#WY44wb'hb","&ZUqd^5[:r\\Ef9ozCK6|","iNl/U`vnl+#Xz}_3+.dM","[2;iNFd4,[sJj19W]6GG",";mHd(2L.HB)B3^>(*q^4","#:?U<@l]%4+b#0DYl]D0","j.<Qgh+=#4>>C1{9uk5c","E{YD'7Bu*[04}P*imR9E",";^y<f31dxY:|3_~k1<e,","8+wFXF'V2[aQbvBy;R&X","Ja?*Fuu\\cw07`Y]IJNd}","AQ_;F]w(vklzE9>X<f&W","PB`bpN+(MDK\\;@9k4sLb","/AXRMcb|^tibui{@|H*f","5C+QX8?h7eP'y?PdTZ4:","z\\g;FKD$a(.DT9i64f(y","N`xyW~]XD1:0r5qd5O}2","TL~8fiVO.g&:BLQ|1D&_","1q0XoI:{|a>eD`h]h}vp",",)?Ci,%8)&p_^z}@bU9?","$}A2p:xpEI5TQ=?\\m)JZ","*n^v*^ud>Tq4%K,6x4P.","3Yoo'2HbY|(}J+,T2`*=","z#U}F$^IPz'J?67w2C3_","OLU3GLG@v1i82+Ufk;bn","$T"])) (av (n75 ["%70\\DeZ%,TSd87XgIV=X","XO#Kqipe#eL4m*C>aycu","Cb~K&7mlK#U0aY&pti1L",">|Vel>4^bol(MC%mF=64",")nC~~67QW'ndMs94]:RZ","iR'n*Y\\'Ku0JW@G@9Os>","Ms&0Z^F}J(pghduUUU#5","8]Pv0i?$*>(k@[BQDBzt","6;0Z6l1f]'(E}#LgNpzN","KK/%(MYwfZY&)=ET{'&4","vL$8|v9AgfWC=/^HaXU`","q21Gr'&E<5nFBON`K{^e","($Rl(BmTa14mPk`&meV~","P5bdubF/i)7gKdr\\aA&w","#_s?nI^~?J7GWm>aQEqY","rT$Z15*MwYs$WQ\\l{K1X","fHYk/W06[p4?ND~=2Mn4","mc7p]oaog*p*jFs?M5jX","Y9zB~hnG2tA;m6l|Q[k^","}BmKXID3#~pBplM=l(S\\",">6~/],l3qZrLqqu&oOsI","uss%\\N%LmvV|#K)gEv]B","c{r8&[<nxeIIX\\Zn$GIR","vw,,AgG}6A20U77tXp6<","T$1(o\\4#+G:ZM<:/(H:L","?c9I?&s$F$B$.UwnJ/_t","}fnxb$XOwj|yr\\Opyy,x","T/Vch?RhGHg?C*;OeIqs","mx`|MDG{Yuv%epfvm^f_","9aA8A_42|Tp6;++N@[kf","c3[u84Z0z:dm[w)opA'+","p4k8\\6]VR?H/'m>tNQ&7","BlfamUtmOw<2tno1x@T+","WH`5LT9#qY?|.h@0PNoi","6Z^n|]r#{oOYP1.8;mkT",">0t7q$F$V2/Pr):P[+3I","1{^K;[DLONGc'3J+sg4u",">{<i=qAp:$hM97\\hV.8H","w,FX}iG7[xAbWKYfb/T^","/FnRUU(aQ;uX*fl\\g6TG","ekGQkW(j&'.XO1tPJX[>","|&3k0[`P2vKR0xLD~4^{","{Ge&G]KBU>'k:q),7'/u","=062T,fm6Pvqk:RS6}nW","frZYCR`O/NJAtH*VtnbK","~}16z&R,:cn4,p9eI#sm","xM,HQ@1mYP@gCRkUBUd{","VYkkcTYM:u{NCues}f1k","XNaW0bJY/D7Len`9<`dr","{IJkW,~gDO_i+gi.iX{p","n~9?}pYi(@1:$m3l?)5T","+Et:<jC&'1NMBSi}L#Lt","@Djs6B%53p7~{<Z[o:zb","2L\\.Gq|`lyZ\\q2dZM92q","YzF$#1VS'qzlVB>w9vRr","*W)T&rKP$xp0W;BJm%lQ","p,^Pd5}\\*NC78+M.rd{^","?c6oJ0&*tL\\@SXMjT1f|","1`3ESp`vUY<l1ezE04]Y","z:7dgF=5kxB6ml:[:h%0","[r%Xs\\34_k4N@[70X@O,","]q~uA7@49RJP{UMD8/m0","Y9Tvx[dB%FZXyW?v90W:","g3qAw5$Uhw^[YBbf]xh^","7,Nr>WJ\\>Kofpt#CPlW?","zKu4kkcP'=~h64ki).b%",".s^HHQaA*~c4waG<AA*9","{>34Y9eJP1<9}Or~(7F%","H@Q3;n4Q%E,n]KGjr%QH","m$``f7_{6pJH}kM=6/WX","A,[$f@j?<hsS0be/7MI=","/M_5I9\\S?,)F;ie?)"]))) (WD 10 (WD 55 (WD 24 (WD 25 (WD 61 (av (n75 ["0#$Fth`7?k._Py[W)*F","\\it)d2<wa'2lgac99Z2","%W#,oLDz:8xGb|[[d}T","P?(W$}l:gU/K@6S3qZ'","[Me?wa6f(S+`.S8)W(F","vlL3Wq)Wm=pYi&Zb0^0","Vi4jUv\\2py3szIo:p$_","VwW9nYi7y,#L@p0`]QX","lqWA,}lIAn,,dvuxXiA","@+{.(=w:9X2Pw3OxYqf","<Eu:&]M.<nZ\\NU1|dA&","|)kkC7V').S]C5i2PKo","Cn#[Y(Qz)\\35)bn[x"])) (av (n75 ["9p1kQ3DN[G~e>w`#UPCc","?DqH0[IEi]<nhB?8b&]}","@y`q%~N41Q8THFTb)Lvt","3Dd7Y(_uh\\MxXenx]Kc[","ic(g#BUYzj`}9wC+|QEt","ktrY|MV&w:RpsC&>O^Kb","sqjB}H(vRE&5'B.tc`&Y","lOGH&,7QR>R95MO%,3x3",">ZKZNoNwwB|m4,4fdzMI","QNvY0wor1g.[cYkPd]+e","%bRxh9n'%NdiXQXRX2wT","Z8)R8q[v1tT?Ov%grC'f","R'3MrsaOF_ovb.T{dc7x","hwwaKa]y$ItHy0r3CtV2","x;Q*M\\e9K5[y8v_3>SKr","5?4TgI^nIKBmkTVM~6z;","Mh7Y2;^WCJQL93M6sq}N","$7C_0)>0^P?'<vH&uoi`","'TA|p2~Ptp%#bj`$lh>]","k%i='Gs3IG\\Jjwo9e%s[","^B&=pDsCipBL8/{;05du","8$QG}mtDeN(r;7kE~zG6",">:Ec/PHwVJ,Y7'0NPo;Q","Hx|6Y:V8l3F6Cl63W']b","E2@+)tHX0L4}gX[5a1]$","VE9G[FO*W;F~;\\EUAy[B","zwAQw(AWK4Gvn`;A7{Gn","v1:Bfb0ZTZ&RTTs~w[We","(%`z'T6:dW=^@<u9(qf0","3*_Y?ZL3[xZ2[Y3,R]lt",":]U\\[<G'YLB#sO\\@(B%>","=B.h=VTcXVd63s>\\1qe,","C1?m3HY{lO+Y/UY:UTBS",".1M:76sX6q0R~o*}6,1n","f(_z&+*r^]\\@Mx?.@.;k","{6#2dD~Gq}X$:1db=^_t","(ZFi^Q.g0L+`8]iz;_Yr","<iTI6xz)~TSU7B:LO>84","@NUonc&yei.sGvNvOaLI","&tDJ$z#^S>j8X%qLC(+m","j{(w=C;%U,#GLg'X\\=n,","'%'Q}gCx9X4omaXSh8)\\","BAURws'y[CDqzNbyyLV*","dJS[x8gFT_?rqnfLH)4J","R\\'XFK)g|^=U#e./TM'.","(s%WhihC&8#z0fpYn[~:","qL=)[Mdv./Gy<cbLDVm(","PoXKqt5IE]jie0xTb}|t","LZ2T(B#WUlSie|7r?G)y","1_/'A*0QUL2n#\\,.&ch.","~ORR&WTKw85XNqLo29rO","`4FWE'u`<;$(Sy8F]onN","x+,j@oD\\W0%V{FVpJ$Xo","^e1PuesCf)jS<YDj3|2G","&FQr?qO;U,N^f6%OFBK:","O0/~ov<7,|W~#fkk?Ain","MWEnU>&|Qf7.9H48e+)0","dTlV>'SL''~?:hi<D2p5","VdJX}VK7&o|@]4'e.A*3","O>XtTf~mHr'fF^(.Dnjd","}B^{>{$JcKT#P8DcNK\\q","/n4XV,TqHjNN$6Tc))Sk","mg+&iCQ5{$].55}lVYZk","uTQwCt#yrZ?b=x>u&0\\0","70E@Su`oSWp@SYKkkay9","e1MtU\\dO{@r*JmbDm~>*","ji'l?GU|$Uoe}tB5jPEH","W,Ix$9rcG1Q#u6ZRIa3j","&j2X}JB9PhZM)P|J3GW#",",#b3%i9Y8gaN4>g$ov[^","`0Y'r1>8,Um<V?S0%A,t","N6u\\u3Iyly';]'4s(nkO","|Pb'Zv#P(2xvBD=:=f>^","\\yz^r>pq#E2Oh`{1hT|?","i4^n:h.Uu2|G%TC@XZ=0","Cdn[[DuB.MaXb43Boix\\","cXla;]ob9'nh7{e7Pg'5","F5kK*w.A/[lF.g63thh.","AU|50A|rhKmr_D_Be:)^",")j_;~h/l~TYT`7{6Sv4Q","=Ux~JN>$G(pddjyC#l~y","(>,8+GJ5Th2K#B=F)o+1","KiRj[[??6hWAhX|hqp@y","P<e\\)w%~,4[eTVXUbMjv","`N%tkF'=B)oI~]cUn<I)","AeVMZlu(0==_+m|3MK#{","dT`bd,yBD>m&Uz.sI+hQ","xyNcxBg63eLX4PpCTaq|","qPVJ.n?WcOa<y,$a8n`j","N\\'UxJ],QS_No><Jv>Xf","Ki)bYN[[y'sXj=x=q*Vo","N\\2T)X8yL[f(BM}&e]JR","X_r$}bxZBv.Y.Am/js/T","2jUsdQMz<XMh37v?':7y","X@+X9<[%,8$wIQ#ba{|I","WzQ,b_j;,/Q~b$k@lZzK","5/c(@PZy%O0r*mqsJ%ku","B@el|0P3Y&<xKkU.0xWV",">eH~}b%{_<J3'a$)0M|]","hBiHVGZLgCp(okpeIYJh","Eb#:'XdgV<Eahu$vh<gs","H8"]))) (av (n75 ["ouM@tnDifZK6(}yD$trJ","#k7:}5OG.OG10~E|MbhW","f{uC;H}J%E+7_vJHii|?","wr+)VA=qNq^`U]v*v{1y","8C+[Pk*UPRsLdlx]W8Um","&)L2<}k1_ck{4lt`/:'5","^:&`46?PK$=dw2J'[10e","OD*tkb3Ml/HJ`QLnpct>","YaCWsf++yBV+B6`(W%>`","B+c,e9Z56RF&fqz?(DJ@",")?]],~u=Nq`Y_8=*L#[J","~N\\oXUgY1lx9QGkn%KBx","N/y(qmVhTFUt91CCi7.7","_4Fov'G#o}H?*=|vCeB,","SU29~R0'2n#7nx.iiGqy","q}eq?yxm[2DH4&MC~/FP","fwXQY92:[J`zQ{PH@O'^","NamvY2{FpFGiw)YtsYWn","XhmRN.NqPxUh/8[LpIO0","OV`I0#0Kig>/N{v<{(cF","I\\(F8}jIv2]vY]}}htz[","GHEEjiMg&T{(9PmTm(:{","\\(uE|D375A7~0:}T5U>y","oyH%bjx/L6(k=til$f^*","fPtzJhKv[NX=~E{\\gK:w","0/wc6,*zMq|(JYIoeXNv","k~i4}BBAn&rls.?y|[aF",";+=gt<Ht7xtMRt#5hna@","pC>gM9E)J5tQX"]))) (av (n75 ["(?axB|[g<>B._RZgj|Q}","R]4N(tRe3x*WiT`d5o*/","H?roNnN+GzPSH&Vd>b\\x","Ij@1j%X`z~U<c1n~y|O1","6`G&7yZGf3sq~:ywV&vx","MzB\\u{fMp:dMZ6?(~x<`","%{6F\\6jQV]>[Hyf<{6H+","x*^GrbSZ=j:;rp\\I+C`d","Z<2c/#>0Cn:W0iF$Cu`H","ip@G0>YNv^VgSJo^xXb(","tL8KrA_{nBZIHs<K@t&3",".P7N((#i&[OVM:ih)Lsx","|AVi>?KH7ahW)=c6|Lqz","V*?<yCV~WDuVuo#R{o=Y",".pp9CQ4H.r6fz\\p0bS,e","DwyzQ8w|p|yA*X3YNCuv","]_TNzFC5hTV5'Xw):#'x","G>e]*:pQntq~Z}(J&qvN","hU@_gZ'NPXDpQ)+At7^2","hh{)sOT]pI;<ujFHfl3&","A(,O4~jS6ik*clFC80*(","CE`Jx#I^4%4J1y1P|&xJ","A9@M1q%L2;sP`7(aO)P)","haxJDTvyjtdAyik/YDl*","`:%o<P>hnmt=%n.HS+$r","jIdf_OV\\K0.Xmi[2k[o[","H*~Ggm/C0PU~{b]JmfgD","L%31ynp62<,DRAiE{V0h","(I+F,;kv_`R35<i?P.,M","g}JPw>ye>:q`WO<:fg7z","*JLOAcH*dlYP0eX+(77i","4/.(..K*'fmh5xP;VV1$","V/+\\*p3Xs#g>?_ucyr1M","p3hpotqKo;cwM?sS7`b#","w8kl^[QXZ9fSMtI$8E12","A$1P`(3[)o>.nClX7,f.",";D9:f'L:sV2x\\c?:{`,_","iNJV'^*6JoCPJR.EPU7x",">oixEi5(fq`hbo)SU`0)","e5r20+8t>Gb<fNI?gQp&","r819]#C>{?Xb7*M=\\(ky","b(IohMxJ[e&3G?Kh~5v(","%1b,z$'1L0E%*"]))) (av (n75 ["&/s3Wov.@)@wtONQT4j/","gZ_R+95W/UZD'E8`(+F{","*eWI;<P}B%6/G+Fbga&8","f5Va|4@;qbu|B7#?@_6Y","r=9.wcGM_Gk?Uqo~8ayV","6l$Uk}F2=$<u]x>ZjlDq","L.9b8x#crb$ySWnh\\TkN","bvuR1V&spbFi[U3C9~$e","S~;*Cs=aXY`qTf{(1/tJ","=Ry1`$H/}~]5Bxmk^XFq","=&xS'&jA|,1Vlj]^$%Bo","&(s{M~WqR]YkH~xvF6.j","jMC]+**Qm938pt}/*ww<","/`2^4H~`m)c+g280/y;F","5c6<.Og,K`TG;_F*CP$a","}'3|[Bl'J~qqAVwpj&^D","~ReP`uv{RnzrE<3tw>lR","vuCE|,V9R:0w={E~FG(r","gFJi@88}B4tG5GtyLx2U","@[i`;;\\a^1m?twS+D2t=","$pSf#2{w4Uvi8|r$S_gL","(Pu~:Gu=RQ1k2D9m8)Ys","AX=c/qS8SgATeA@+.=(z","&c\\Dh|7?q,JT7e*g*0nI","NIM5G<Sr$nTDk/3>[^Uf","SmnN@*F/Nfpr`r_xC7Vu","W}:s2(fS&;o#a+'?ITnw","BzreqgXVmIeyB{9aam"]))) (WD 52 (WS 13 3 0x41a10cc808) (WD 66 (av (n75 ["L%GB1;\\+5#RUpL4aAjyf","xU``?gl76a`Laahh48b9","d4j6eX/|3y17P>O>3a9y","g@a%T@lTLLc<ZX)1%G}t","QZcgHXk+b;N)9W=NF_0U","G2G^[m1ER1^r.%.:s\\%E","Ibtv<6w`3_,*|H6_}y;D","#kS/r#Cfb2P6>t$G[P^b","DiI2zQ>]WSuYou2lJAJ|","6SgkPUA+Djz1>qsT}@D#","k/_S)a#Y}8+&|h|{+9Uj","udN0gzvD.[%M[q$}C~Oc","D;U+tec\\|<D8Q1EsvEPe","yw),O4B4OQ:u5\\${10Z%","9r6)GJg9nyb4JAwmO.fj","djQ+1S4ezX{o;qsLD7?p","(FCD@%_${>X$<T,>gww/","[{ox1vL~5TYr4BQO[M}h","q2oLIyOrdm&v(c%Bwgf8","XBp?S}S~$'h3p05;)>W0","hLA4L)|&M10D<([2Sj~9","kBxV.[?r*Q?@ve72zWl6",";o)N4N}Qi)&0E:OgA4AI","?UI>)b<`+ySzfp0Vl{?(","=7dW1VJC47CN]xJ]z/\\G",":CKb5;4(QXrRW6W*egRw","~B76JBG)ENHbn0kJ't1r","<@C6?erZI32G1\\V>C*Y<","F:RpA(1K)S[MF%=>oLuw","0,5W742WUh%3__jKkJs5","5=DXXS1.,qd)EKPe:RDg","H)F)8s3]68eZc;X#WrPB","],<}K)anG2>B?9_;k?;T","{R?J]deRGOd1#lG{pNy}","+&)wAw[pn#]]Y5k&syh)","x6(3L+A:o0H>`GVa\\>ex","S<+jUA2X{r\\0_.IN;_O6","|fJ1WFLX4i=3'cSKmc`O","/`n%.e25?uE/'WK]zACL","Ng.0:dg8qFMr@+c]r5}O",",x<>]E@W.U8PQ|lx$Pul","7kPwKpu&j6#~0UZhgt&Y","oQ)3hMyhw:%4>_I9FyFh","We7\\^c4)yy#4E'%)P(@8","ty&3T*m0Y[$7%L3v,TlJ","7dVpV|c*pliQXbPO1FN6","in~sXSdZ(_og+3sMsup/","/?DF9EO%$hvuP8@$r*nc","{:B?=JnSJU$MBjf6DxLA","$m~Y6<GbSNJ[Rfk}Rf{3","(wkQ^?SE2*9&:IPrGYNn","z=e7B6GwG;j:/~b]K{yJ","rObL[Q2kgsQV_?B'Xf`7","?t~mgW&aQ73p&u^?38J9","X@g1N\\fm25NL,<mRPPbA","pGj[a[=3u2y\\5{pCD})1","IHxYdSQ_ij#R3SoE[6Fj","`i2&'6K,,Vsa?M]WG>J[",".DRqw<X>_\\A*dcRMa*x?","iQaNFSHDa*?q@KF<?usJ","wFdb<m(8#xnN>wz8\\/8Q","Wh'Q4#BNc_[LqKp<,4A7","E.k=']#|*]H#}(~wY}F$","3:IHB>fM4eslzn)I"])) (WD 11 (av (n75 ["%Ws.K&w8x%(I'6K>9Nbs","I%nsOt#HdcJ6}e:yk$Ka","(TFf6=St71<(BB2eXgS)","O:o)BZ8A{;6aTD`B.QLj","]{5Mw2c`$9X#YE,2t%o`","g}Y.F`Qgz80ko~yA=(ci","k6iw7:>,l/fMN(g.NeN)","@@+~^U>SqA(v?l6~+s0V","(;p^#6zCzW_ITg|1''gZ","V#3?~BVK`]CPQLA9w%7k","nSJJ37c_NnW9o5VZx?p#","u8B2[|ry4$yGE(As^eSB","MiS{PJ>O$QQE<Ps$nE'=","EVa2Xo62$OCXk[6$ZX9_","'XYR$iYxEtLS1c5[sv|1","O{E0%2'},;PiLd|Px=Ni","Q[rz(Pl$#%b2{9}|QxbA","kf?8L+h0he;\\Fs\\2jJYX","zHG\\uOXI)FO<[OsRUEmO","g)rAU]H7&>eZ5X7hM'l>","c}xo9<myO=2x:NBe*&(9","1~{_j:Fh9Rxz~TDjoY,o","&`W9GG#_P8k_`M[y0\\1l","v34]:`[1d;ZEI^Y[z'8i","?{ZG_uxAs>N_'fh<o,u+","@Ml?|Ys~su`~|C7d;(Ns","WyK7+3t`(mh~2*(9q^~F","K^rS6=q7950}7&>~w7Ny","g3+V{4x[^\\)[;AKuTND\\","EGiO)4|4`'&J:x(`?dhy","6p4;|r#0dy%wfSg`T>Pa","5e_wy,=1xU^&\\pM&oh@G","m9N*@)#}F>\\F6Us%Gm#H","mI2CXw?~gujsg%RVi_U<","Rc[wN;pc+fozo1+b10+x",".r~jGr{.ryWd#^6%|mBa","W[Bs~{GUd32\\J]8#LOl,","#3Z6@HLK_Ad59vA9+27;","LK$0^g_gDiJXEA_w}>3u","'.XRk+:a1=HzbWe>5I*`","6H+fHM9imCi8XQ%(~fcd","F/>wrb=?hW4;TfMo7jOp","\\e<.46&)c*b<>ay85xp0","1@kf/9QI%;d~t4)i'PJA",".jq:*vKo&(\\'p1q3;3Mt","$[\\xQucD>2Kwl1E>fk?y",";%\\BUe.X\\R+w'Y@X4FrR","YofqZG$J<V60>ue+1mJr","Hs]fAo5VJLQg4be6'VRH","%9SpYf`8oQm3u>+609TQ","b;$1H:k&~<LGt1$,T'q>","&2vIFzwDKTp{?,hWWw{j","2::TP>0*@Txs0)0#yh?L",">m=@3a?JBX[ps1w)h'fi","W:t0Ky<dzLm*JJ~S}l{+","JBEG`6+L$FpUxliOs>Je","%<7]YmjlJM]GZx)\\jR4u","}3<6,L52^7:kmIyI1l7=","B(2o{.0c9F$THefkxIxb","0`y{wv|S`8%N{9l.`P_N","byU&(%D(_N\\8=LiEfgs+","~{'"])) (av (n75 [").Wv/^a&TiS{Mdc,H$`p","fbeSKEzIpEwYOy#0*hv'","f.|n~vl8,45)n=G?1OTV","mN[\\7QQ'g.hLn<KvAzDa","I/<+lKN+aqcnR'U,=z]9",">vqhOWn:wl3?\\IVL}o)U","9_LovRZg)hgk6d,4jPoZ","#CBsKWL^jC)W/*/R[M^?","6O.J{<Sz?Y#Dxg;j4mdp","ml9,v`l,z}s/1g92+VWE",")BSm[P7+Wjt3s,L+~o$=","<L~4JbbB%3;R5jY\\7Vr)","CnZ*X#[,dBiTO%\\,hyvC","]%7n'1v{*L3gBfQv84V$","l[yMmIl,>X?)6DH=sxlN",")EMY^ANBQCD2=xC)k8j>","fXW/&1<&7<ta<<@*<mCY","u)LaF@@oCTr#TqZl^ymy","_4FM,(&L5AkO2AtpZ`dU",".rN{e'$g90HeYx+36$/$","&@}66dy8e/dc64*hJgh2","w}rjmD|7%wI?XKRQ|dJr","O<x2E>lf0b,K@F_o4*\\u","jZT,Vij<z{F*|8E;j3s\\","3PGI+gA_}y@wXP#M)*G>","0duP3@QwBfI&L~<1LGLZ","^]RNwKt&<X|6w2dobC%E","?cwRqF8k&o[Msky+6yQ8","$@MXmTg>;P;V4:%_QO<j",":[CV:5%<)22pKaA6k49{","M2YpC#dcNj)QzViJU>*R","po'w,eR$b0eqjWFck::V","U[ZKJ]/D`1cY{_#W;$Vc","EPuFEh:e[[]Ay?Q7taUC","<v[t.gg~zQ;`)f[$Nykz",">fpum<Y0R?p:0EfJ(<`d","'@wiT,TEfmOL;@k%+S^[","jCo?1D\\Aj>9^X9st0+EV","[/P+ts#y)Jzn&Q=kJPVz","O=9%@)FUJ35xTibal^it","xg57|y[v~ii<n=/vUGS^","p1G.#k=$'U1587{P_oi>","JEAj^avD)Vz=VO<pcXR|","ns7N2~=JNL<Ucn1wqv~N","a<a|<KGN{A7t_`V4WO$'","VAa|8geo38N'7)q^^yI6","\\Zi}h]xge>f6|g]r_;vT","`RcAT?GXekw<4J6#am/k","T2tPpsVs`Z,1m%XI\\l%3","3^,c6DA5A;L.}DY=9##^","sjNz*VYYarH=b.l.JYhp","0nP,=rx%^*Q,`.ypAe8|","qlCblEl#N|qKT=X;A$)C","T6uv##rJAp'gwp(:T#G4","PXl?yD$Y.l6222/q'F_h","mS{zw,Hiecu_#cn|]>0&","e]:8<Q6)Vsvz$3V8~A*a","{<H;_6dMo?mW'`9muDSo",":FE<1lUaKAxk'Y<3(P2z","V?`9V9x2YDZ|~n{jbV`}",":/G%S8wNM+oYYq0G9;>e","SmT'u,%Etn`*vt+|6{{6","07R,3Je`n)ZU'N>VzSmC","B/FuO.@fQZ9;(kfP9U5(","$7oZVa1ixttG<3x6P%Nm","&4~lwzVJ/QTm;jZQZrR/","t#hv[HMBbruC5j88<r$5","sz5a@}I2Aotlp3UA|e#e","I.zZRwxfX~%(X9GpKytU","p5oTbIGY[XC7~v}FAOD6","QV+3?Q#Yu#jhNBE)*w6.","?Xs|Xk%by(uX0L;@^=2k","obS9ZsFhq/lMxoYGiB[{","87j^crtUIv4|]0L9}w~O","\\QdMI03eI4b&TJ'6Xw[]",">=Vo7n2~ySXv9qe_5N$W","IK&~@f>/{^@pT{(|=xh`","qjd/dLvn[SLw]>z=7sJl","w:Fu41j.k:QdVX%qTmZG","i>dVzd3v9Q,M7;w:A1M?","SN03NAr,X[}2K\\{sKXJS","pE|Ysq*Oizuo7Q}|*&X$","tdMF+4}q)C?%k)=yqaEQ","?xYukK8^fj@1xtJ`l$_|",".&p`\\OGMwT$@(Gm;D*JY","y*_W]=*kP52\\3]vSvZ'N","Ry[GrHd|g@[4z+%/R%XZ","9f`ohp+@U'ag"]))))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exterior n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*0+300*n.middle:=by
 by_contra! bad
 have f0:0<=n.leading:=by
  have aux:=pr.leading_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=n.middle:=by
  have aux:=pr.middle_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.firstNumerator:=by
  have aux:=pr.first_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:0<=(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.effective_pole_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:((0<=n.initialSource/\0<=(-n.initialSource))\/(0<=(-1)+n.initialSource/\0<=1+(-n.initialSource))):=by
  have aux:=pr.first_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:((0<=n.finalSource/\0<=(-n.finalSource))\/(0<=(-1)+n.finalSource/\0<=1+(-n.finalSource))):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=(-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle:=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=(2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle):=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=(-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=(-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder:=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:0<=n.determinant+(-2)*((n.effectivePole+1)/2):=by
  have aux:=pr.determinant_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:0<=(max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss):=by
  have aux:=pr.shift_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:(0<=(-n.effectivePole)+(-((n.effectivePole+1)/2))+n.wronskianOrder\/(0<=(-n.effectivePole)+(-2)*n.firstDirection+(-n.leading)+n.wronskianOrder/\0<=n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder))):=by
  have aux:=pr.polar_exact;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2):=by
  have aux:=pr.middle_plane;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:0<=n.crossOrder+(-2)*n.crossPolynomial+(-n.secondCoefficient):=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f25:(0<=(-n.crossPolynomial)+n.firstNumerator+n.secondDenominator\/0<=(-n.firstDenominator)+n.firstNumerator+n.secondDenominator+(-n.secondNumerator)):=by
  have aux:=pr.cross_upper_first;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f26:0<=n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot):=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have il:0<=(-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have jl:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iP:0<=n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iT:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iy:0<=(-2)*n.firstDirection+(-n.leading)+n.polarOrder:=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have i_:0<=(2)*n.firstDirection+n.leading+(-n.polarOrder):=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have ip:(0<=(-n.determinantRoot)+n.polarOrder\/0<=n.polarOrder+(-n.shiftedRoot)):=by
  have aux:=pr.polar_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have j6:0<=n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss:=by
  have aux:=pr.loss;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have j9:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iQ:0<=n.crossPolynomial+n.secondCoefficient+(-n.terminalDenominator):=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have io:((0<=n.secondNumerator/\0<=(-n.secondNumerator))\/(0<=n.secondDenominator/\0<=(-n.secondDenominator))):=by
  have aux:=pr.coprime_second;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iX:0<=(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator):=by
  clear*-sr;omega
 have iO:0<=(-1)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator:=by
  clear*-bad;omega
 have jx:0<=1+n.effectivePole+(-2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have iS:0<=(-n.effectivePole)+(2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have iV:0<=(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)):=by
  clear * -;omega
 have jp:0<=((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+(-n.wronskianOrder):=by
  clear * -;omega
 have ju:(0<=(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))\/0<=(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))+n.wronskianOrder):=by
  clear * -;omega
 have j5:0<=(max 0 (2*n.effectivePole-n.wronskianOrder)):=by
  clear * -;omega
 have iI:(0<=(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)):=by
  clear * -;omega
 have ja:0<=1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)):=by
  clear * -;omega
 have ji:0<=(-2)*(n.leading/2)+n.leading:=by
  clear * -;omega
 have iJ:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have iR:0<=(-2)*(n.secondNumerator/2)+n.secondNumerator:=by
  clear * -;omega
 have je:0<=1+(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear * -;omega
 have jr:(0<=(-1)+(-(n.secondNumerator/2))\/0<=(n.secondNumerator/2)):=by
  clear * -;omega
 have im:(0<=(-1)+(-(n.leading/2))\/0<=(n.leading/2)):=by
  clear * -;omega
 have jk:(0<=(-1)+(-n.secondCoefficient)\/0<=n.secondCoefficient):=by
  clear * -;omega
 have j7:(0<=(-n.shiftedRoot)\/0<=(-1)+n.shiftedRoot):=by
  clear * -;omega
 have iW:(0<=(-(n.leading/2))\/0<=(-1)+(n.leading/2)):=by
  clear * -;omega
 have iN:(0<=(-n.determinant)\/0<=(-1)+n.determinant):=by
  clear * -;omega
 have iY:(0<=1+(-n.polarOrder)\/0<=(-2)+n.polarOrder):=by
  clear * -;omega
 have jw:(0<=(-1)+(-n.firstCompanion)\/0<=n.firstCompanion):=by
  clear * -;omega
 have jt:(0<=1+(-n.determinant)\/0<=(-2)+n.determinant):=by
  clear * -;omega
 have jg:(0<=(-n.terminalDenominator)\/0<=(-1)+n.terminalDenominator):=by
  clear * -;omega
 have iz:(0<=1+(-n.shiftedRoot)\/0<=(-2)+n.shiftedRoot):=by
  clear * -;omega
 have iL:(0<=1+(-n.firstNumerator)\/0<=(-2)+n.firstNumerator):=by
  clear * -;omega
 have jo:(0<=2+(-(n.leading/2))\/0<=(-3)+(n.leading/2)):=by
  clear * -;omega
 have iK:(0<=(-((n.effectivePole+1)/2))\/0<=(-1)+((n.effectivePole+1)/2)):=by
  clear * -;omega
 have j8:(0<=(-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))\/0<=(-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)):=by
  clear * -;omega
 have jc:(0<=1+(-(n.leading/2))\/0<=(-2)+(n.leading/2)):=by
  clear * -;omega
 have iM:(0<=(-(n.secondNumerator/2))\/0<=(-1)+(n.secondNumerator/2)):=by
  clear * -;omega
 have iU:(0<=1+(-n.crossOrder)\/0<=(-2)+n.crossOrder):=by
  clear * -;omega
 have iZ:(0<=(-n.firstNumerator)\/0<=(-1)+n.firstNumerator):=by
  clear * -;omega
 have jm:(0<=1+(-n.firstCoefficient)\/0<=(-2)+n.firstCoefficient):=by
  clear * -;omega
 have j3:(0<=(-n.secondCoefficient)\/0<=(-1)+n.secondCoefficient):=by
  clear * -;omega
 have iu:(0<=(-n.crossPolynomial)\/0<=(-1)+n.crossPolynomial):=by
  clear * -;omega
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 5 (.branch 4 (.leaf n.determinant) (.leaf n.determinantRoot)) (.branch 6 (.leaf n.effectivePole) (.leaf n.finalSource)))) (.branch 10 (.branch 8 (.leaf n.firstCoefficient) (.branch 9 (.leaf n.firstCompanion) (.leaf n.firstDenominator))) (.branch 12 (.branch 11 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 13 (.leaf (n.secondNumerator/2)) (.leaf ((n.effectivePole+1)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf n.initialSource) (.branch 16 (.leaf n.leading) (.leaf n.middle))) (.branch 19 (.branch 18 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) (.leaf n.polarOrder)) (.branch 20 (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) (.leaf n.secondCoefficient)))) (.branch 24 (.branch 22 (.leaf n.secondDenominator) (.branch 23 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 26 (.branch 25 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 27 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨il,jl⟩,⟨iP,⟨iT,iy⟩⟩⟩,⟨⟨i_,ip⟩,⟨j6,⟨j9,iQ⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨io,iX⟩,⟨iO,jx⟩⟩,⟨⟨iS,iV⟩,⟨jp,⟨ju,j5⟩⟩⟩⟩,⟨⟨⟨iI,ja⟩,⟨ji,iJ⟩⟩,⟨⟨iR,je⟩,⟨jr,⟨im,jk⟩⟩⟩⟩⟩,⟨⟨⟨⟨j7,iW⟩,⟨iN,iY⟩⟩,⟨⟨jw,jt⟩,⟨jg,⟨iz,iL⟩⟩⟩⟩,⟨⟨⟨jo,iK⟩,⟨j8,⟨jc,iM⟩⟩⟩,⟨⟨iU,iZ⟩,⟨jm,⟨j3,iu⟩⟩⟩⟩⟩⟩⟩
end Sm740exterior
namespace Sm741zero
open ugQ
private def tbl:=a8 18 (a8 9 (a8 4 (a8 2 (a8 1 (ab (a9 nPN)) (ab (a9 (a7 nPB nPG)))) (a8 3 e7 aY)) (a8 6 (a8 5 (ab (a9 nPY)) (ab ba)) (a8 7 nPv (a8 8 bj (ab (a9 (a7 nPL (aj (2) 23)))))))) (a8 13 (a8 11 (a8 10 (ab cj) (ab (a9 (a7 bo (aj (2) 19))))) (a8 12 (ab (a9 (a7 (a7 nPO nP5) nPD))) cq)) (a8 15 (a8 14 (ab (a9 (a7 (a7 (a7 (a7 nPB nPb) nPh) nPs) nPU))) (ab (a9 (a7 aT nP2)))) (a8 16 (ab (ai (a9 (a7 (a7 nPp nPs) nPE)) (a9 (a7 cB nPH)))) (a8 17 nPz (ab (a9 (a7 (a7 nPX nPt) nPV)))))))) (a8 27 (a8 22 (a8 20 (a8 19 (ab (a9 (a7 (a7 (a7 nPS nPh) nPm) nPH))) (ab (ai (a9 (a7 (a7 (a7 nPB b7) nPn) nPN)) (a9 (a7 (a7 (a7 aL b7) nPN) nPD))))) (a8 21 (ab (a9 (a7 (a7 (a7 (am 11) nPR) nPN) (aj (4) 18)))) hJ)) (a8 24 (a8 23 hK (ab (a9 (a7 (a7 (a7 nPF nP4) nPh) nPH)))) (a8 25 (ab (ai (a9 (a7 (a7 (a7 (a7 nPB nPR) nPh) nPH) (aj (2) 22))) (a9 (a7 (a7 (a7 (a7 nPR nP1) nPJ) nPH) (aj (2) 22))))) (a8 26 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (ao (am 1001)) be) bV) bW) (aj (-418) 9)) (aj (-764) 12)) (aj (418) 21)) (aj (-982) 22)))) aA)))) (a8 31 (a8 29 (a8 28 (ab (ai (a9 nP3) (a9 (a7 (a7 (a7 cT nPQ) nP3) nPP)))) (ab (a9 (a7 (a7 nPB (aj (-2) 16)) nPk)))) (a8 30 (ab (a9 (a7 aV nPJ))) (ab (a9 hN)))) (a8 33 (a8 32 aC aF) (a8 34 (ab (ai (a9 nPi) (a9 (a7 nPA nPU)))) (a8 35 (ab bQ) nP7)))))
private def i4:=tree85 WD (fun _=>(WS 14 3 0)) (fun i=>[(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 14 3)) (WS 14 3) 6 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (i4 (n75 ["Q14fF^2y>eYE(yJ=)*Q8","h4;Z<QF_:/KFsTElNal]","11e+7Z5AK{:fn4/yYjDe","3)zN0KN|\\gWO,|STH$X@","7#wUWu0`&AY8S{t#OU$&","c*zYZ~O*cPkDZnKBQeO7","y%0MWit>.?rxN(Y]RHt#","wG`:(cNJHvqa+0,~$98g","]84KqqmKPo\\w6nWo1rfi","yU:C1MhQ<k,,HC0e(^0=","Krfy`)//J;(uySro4D/W","P]R]|YOXxT<Z<3yw[<[M","X>:ejl.?Vr=nsIs'u'h*","`S/2]9PbvM#Uih#sq&)<","~bQS\\aJhv@joxApWVKl1","C`+>o{+n^)aaJ&c#ZGwZ","(f7%Zd$%AM>G+}uZFR<z","?`>0$;0V1\\cye>%Sv;v4","mlFbIB%*.Rx}v,_Y.0CD","B}En&@RM*SE?Ns,q2W55",")`Ld37lBkVZ\\}8YJA$:+","YXDWL+_ZOc*quXzsL/@+","?*hr6n~Ob9tLx8>cGYrK","]y4sast3B}>a&hayM95<","FIEl9{pzncmDXl+xA@.?","#8hugr1p*;\\PAgQ73O$<","HXteE$c6,3THz@WbrO2*","4RHTV'*@E=OMf?>uQ5P,","B3_|0:J@RC`bQN@_g+7U","evp:AJtgN{xyesIDa`F1","RdFaDxQ]F9$F^A';3MP4","l_)~[wsZmj2jA7*ZsQ&]","4qC3Qn1taq3vY<l55.YK","B*y1`'1:GhY+XF`vN|%m",";M^wiU47fsiP@BiMr>z,","=~G];=DoTn;RHHZOB(<g","(@hs@l*<w*q@,?)*G,Y8","X&l4C3\\KEf>im6%?/Jq/","1efcd:uZp?%,zP4](J9(","_~lHNvThwIyL:u5509Al",">&OOP+&;%qs9Y0|0&6y:","*$Jfwr&_[\\,$=&W^Ukq6","$Y1gkl0?5AJUqQ?`%T~J","$aH)gxPHV"]))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .zero n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*1+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*1-154*0-783*0+21*0:=by
 by_contra! bad
 have f0:0<=n.leading:=by
  have aux:=pr.leading_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=1+n.middle:=by
  have aux:=pr.middle_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=1+n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=n.effectivePole:=by
  have aux:=pr.effective_pole_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.effective_pole_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:(0<=(-n.finalSource)\/0<=1+(-n.finalSource)):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=2+n.determinant+(-2)*((n.effectivePole+1)/2):=by
  have aux:=pr.determinant_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=1+n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2):=by
  have aux:=pr.middle_plane;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:0<=n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator):=by
  have aux:=pr.S_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:(0<=1+(2)*n.firstDirection+(-((n.effectivePole+1)/2))+n.leading\/0<=1+n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder)):=by
  have aux:=pr.polar_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:0<=11+n.finalSource+n.leading+(4)*n.resultantDirection:=by
  have aux:=pr.zero_resultant rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=(-2)*(n.secondNumerator/2)+n.secondNumerator:=by
  clear*-dg;omega
 have f22:0<=(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear*-dg;omega
 have f23:0<=3+(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator):=by
  clear*-sr;omega
 have f24:(0<=1+n.finalSource+n.firstDirection+(-n.secondNumerator)+(2)*n.terminalDenominator\/0<=n.finalSource+(-n.firstDirection)+(-n.leading)+(-n.secondNumerator)+(2)*n.terminalDenominator):=by
  clear*-cs;omega
 have f25:0<=(-1001)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator:=by
  clear*-bad;omega
 have f26:0<=(-n.effectivePole)+(2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have il:(0<=(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))\/0<=(-1)+(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))+n.wronskianOrder):=by
  clear * -;omega
 have iJ:0<=1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)):=by
  clear * -;omega
 have iu:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have iI:0<=3+(4)*(n.secondNumerator/4)+(-n.secondNumerator):=by
  clear * -;omega
 have iz:(0<=(-1)+(-(n.secondNumerator/4))\/0<=(n.secondNumerator/4)):=by
  clear * -;omega
 have im:(0<=(-1)+(-(n.leading/2))\/0<=(n.leading/2)):=by
  clear * -;omega
 have ip:(0<=(-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2))\/0<=(-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)):=by
  clear * -;omega
 have io:(0<=1+(-(n.secondNumerator/2))\/0<=(-2)+(n.secondNumerator/2)):=by
  clear * -;omega
 have iy:(0<=(-(n.secondNumerator/4))\/0<=(-1)+(n.secondNumerator/4)):=by
  clear * -;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstDenominator))) (.branch 10 (.leaf n.firstDirection) (.branch 11 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (n.secondNumerator/4)) (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.leaf n.leading))) (.branch 16 (.leaf n.middle) (.branch 17 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))))) (.branch 21 (.branch 19 (.leaf n.resultantDirection) (.branch 20 (.leaf n.secondCoefficient) (.leaf n.secondDenominator))) (.branch 22 (.leaf n.secondNumerator) (.branch 23 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨il,iJ⟩,⟨iu,iI⟩⟩,⟨⟨iz,im⟩,⟨ip,⟨io,iy⟩⟩⟩⟩⟩⟩
end Sm741zero
namespace Sm741one
open ugQ
private def tbl:=a8 20 (a8 10 (a8 5 (a8 2 (a8 1 aI (ab (a9 (a7 nPB nPR)))) (a8 3 (ab (a9 nPN)) (a8 4 nPv nP9))) (a8 7 (a8 6 (ab (ai aZ (a9 bG))) (ab (a9 (a7 (a7 nPI (ak 6)) (aj (2) 13))))) (a8 8 (ab (a9 (a7 aT nPo))) (a8 9 (ab (a9 (a7 (a7 (a7 nPX nPO) nPr) nPN))) (ab (a9 (a7 (a7 (a7 nPp nPc) nPY) nPJ))))))) (a8 15 (a8 12 (a8 11 (ab hO) nPz) (a8 13 (ab (a9 (a7 (a7 nPX nPn) nPG))) (a8 14 (ab (a9 (a7 (a7 (a7 nPS nPY) nP6) nPJ))) (ab (a9 (a7 (a7 (a7 (am 10) nPI) nPg) (aj (4) 12))))))) (a8 17 (a8 16 (ab (a9 (a7 (aj (-2) 9) nPN))) (ab (a9 (a7 b7 nPJ)))) (a8 18 (ab (a9 (a7 (a7 (a7 nPM nP4) nPY) nPJ))) (a8 19 (ab (a9 (a7 nPI bZ))) (ab (ai (a9 (a7 hP bZ)) (a9 (a7 (a7 (a7 (a7 nPI nPr) nPw) nPJ) bZ))))))))) (a8 30 (a8 25 (a8 22 (a8 21 (ab (ai (a9 (a7 hP bZ)) (a9 (a7 (a7 (a7 (a7 (am 7) aP) (aj (5) 8)) nPJ) (aj (8) 15))))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (ao (am 847)) be) bV) (aj (-254) 5)) (aj (-418) 8)) (aj (-764) 10)) (aj (418) 14)) (aj (-982) 15))))) (a8 23 (ab (a9 (a7 aV nPw))) (a8 24 (ab (a9 (a7 (a7 nPF (aj (4) 10)) nPJ))) (ab cZ)))) (a8 27 (a8 26 aF (ab (ai aQ cW))) (a8 28 (ab hQ) (a8 29 (ab dZ) a_)))) (a8 35 (a8 32 (a8 31 (ab bL) (ab (ai (a9 (a7 nPf nPc)) (a9 (a7 nPM nPO))))) (a8 33 (ab (ai (a9 nPQ) (a9 dQ))) (a8 34 (ab (ai (a9 (a7 (a7 nPC nPh) aK)) (a9 (a7 (a7 nPB nP1) nP5)))) (ab hR)))) (a8 38 (a8 36 (ab hS) (a8 37 (ab (ai (a9 (a7 nPa nPc)) (a9 (a7 nPF nPO)))) (ab bQ))) (a8 39 (ab dL) (a8 40 (ab (ai (a9 (a7 nPC nPL)) (a9 aL))) (ab (ai (a9 (a7 nPB nPQ)) (a9 (a7 nPC nPG)))))))))
private def i5:=tree85 WD (fun _=>(WS 14 3 0)) (fun i=>[(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 14 3)) (WS 14 3) 6 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (i5 (n75 ["(X2X>C9(w:760WyS8Rt~","u&ezlwI2NVv]`$dA)N<a","]GS15)Mi<6y5x|wyF(*L","1fkw$GzVufmJ,Pb]Rc}.","Z[Lo=a;s`~r|6yn(@Pb]","WA}yg;^iF8m3eGZqeUEA","SRBC9N1%yAqR/ynNS{<Z","@iZ=oR^BwT:vCxMk,B+9","N6%VgFPu{*u*SZ=_U)J&","*v;ThnF7&=i?a:id+_.}","Z{nMNH.}k[t%tQ3tebXJ","H+75BDYbRoy}OWvn>gK8","&Di1$pI)'><@#S8>|b>[","9%Jpk4k(^2dX~ZvS)7>W","qlp3l{)a*gCl@RtHMGFB","|@ATY]S%vpf3j*wgfs(w","873`mVto4iUqa@$SOjo&","('82:5<XXJ#78980ziui","4C2yw#%z{enETPWJh=*p","pokmMz/~S*C)a|0Qe^2m","@lwY5`xR3)S(on#(h:en","KPvNdU{M8h`gh|BO10cX","J?dnpi6$JLEyPDP^&j4P","?uZB?srwa};1]q{SdW:y","qeFv;HyMDB\\0'~<yxU^o","{7VB\\\\arREClF{x`GF#7","ti4IL(UbHecT=%MVD_XX","1wPySWK;Qq9JP])Xh{_t","+dsE7V{Vm|BM6D8{t2s#","M2x^3D(:b:O2*_4\\utq5","44.U(eExoAo_F0zt_tec","wK^Iz=oeWq7\\N27c(Do+","a$`\\RE*_K{@C?IGbzx+}","0cjE={=,zYK9s#sl{W|$","_}O`x+cHq=|gTRJGMn~9","^[WI3Xyz^%%E$/|2ef]m","d7L0*aL]0tz^%6*u,?J<",")$Sr(O1w^Udz?y+ackVs","C&f{hI~a?Uhs[Pvml?3p","Y1N^GQM;LUT[yK@uAQAN","95k}/tjsJmI2J%Etr`t>","}K$Jx@MK?jzfbZ}>V=x(","$@E|WO~c^<?:%1vY#T)L","3(@ykt*r206)'#/@t~QX","Sl5,o~]cQsjHw*W{(Ewl","Ae+Pi&zYiQOI.*s|]L{[","^@IY%Ee5A0m0#):3@@56","_x^=`d<M1^%=%>xIH|@0","NR][S)>j?QeeEr7dF2zv","[i^n$,OAvvy6/Z[7uqAw","PZ;dKYUCG"]))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .one n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*1+1<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*1-154*1-783*0+21*0:=by
 by_contra! bad
 have f0:0<=n.leading:=by
  have aux:=pr.leading_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=1+n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:(0<=(-n.finalSource)\/0<=1+(-n.finalSource)):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:0<=n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:0<=n.determinant+(-2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator):=by
  have aux:=pr.S_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=10+n.finalSource+n.leading+(4)*n.resultantDirection:=by
  have aux:=pr.one_resultant rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:0<=(-2)*(n.secondNumerator/2)+n.secondNumerator:=by
  clear*-dg;omega
 have f16:0<=(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear*-dg;omega
 have f17:0<=2+(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator):=by
  clear*-sr;omega
 have f18:0<=n.finalSource+(2)*n.terminalDenominator:=by
  clear*-rn;omega
 have f19:(0<=1+n.finalSource+n.firstDirection+(-n.secondNumerator)+(2)*n.terminalDenominator\/0<=n.finalSource+(-n.firstDirection)+(-n.leading)+(-n.secondNumerator)+(2)*n.terminalDenominator):=by
  clear*-cs;omega
 have f20:(0<=1+n.finalSource+n.firstDirection+(-n.secondNumerator)+(2)*n.terminalDenominator\/0<=7+(2)*n.finalSource+(5)*n.firstDirection+(-n.secondNumerator)+(8)*n.terminalDenominator):=by
  clear*-cs;omega
 have f21:0<=(-847)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator:=by
  clear*-bad;omega
 have f22:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have f23:0<=3+(4)*(n.secondNumerator/4)+(-n.secondNumerator):=by
  clear * -;omega
 have f24:(0<=(-1)+(-(n.secondNumerator/4))\/0<=(n.secondNumerator/4)):=by
  clear * -;omega
 have f25:(0<=(-1)+(-(n.leading/2))\/0<=(n.leading/2)):=by
  clear * -;omega
 have f26:(0<=(-n.secondNumerator)\/0<=(-1)+n.secondNumerator):=by
  clear * -;omega
 have il:(0<=(-(n.secondNumerator/2))\/0<=(-1)+(n.secondNumerator/2)):=by
  clear * -;omega
 have iN:(0<=(-1)+(-n.secondCoefficient)\/0<=n.secondCoefficient):=by
  clear * -;omega
 have iI:(0<=(-n.crossPolynomial)\/0<=(-1)+n.crossPolynomial):=by
  clear * -;omega
 have iM:(0<=(-n.determinantRoot)\/0<=(-1)+n.determinantRoot):=by
  clear * -;omega
 have iL:(0<=(-3)+(-n.firstCompanion)\/0<=2+n.firstCompanion):=by
  clear * -;omega
 have im:(0<=(-n.terminalDenominator)\/0<=(-1)+n.terminalDenominator):=by
  clear * -;omega
 have iz:(0<=(-2)+(n.secondNumerator/2)+(-2)*(n.secondNumerator/4)\/0<=1+(-(n.secondNumerator/2))+(2)*(n.secondNumerator/4)):=by
  clear * -;omega
 have iu:(0<=(-(n.secondNumerator/4))\/0<=(-1)+(n.secondNumerator/4)):=by
  clear * -;omega
 have iJ:(0<=6+(-n.determinant)\/0<=(-7)+n.determinant):=by
  clear * -;omega
 have iK:(0<=(-4)+(-n.firstCompanion)\/0<=3+n.firstCompanion):=by
  clear * -;omega
 have iy:(0<=1+(-n.leading)\/0<=(-2)+n.leading):=by
  clear * -;omega
 have iO:(0<=(-3)+(-n.firstDirection)\/0<=2+n.firstDirection):=by
  clear * -;omega
 have io:(0<=(-2)+(-n.finalSource)\/0<=1+n.finalSource):=by
  clear * -;omega
 have ip:(0<=1+(-n.terminalDenominator)\/0<=(-2)+n.terminalDenominator):=by
  clear * -;omega
 exact cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (n.leading/2)) (.leaf n.crossOrder)) (.branch 3 (.leaf n.crossPolynomial) (.leaf n.determinant))) (.branch 6 (.branch 5 (.leaf n.determinantRoot) (.leaf n.finalSource)) (.branch 7 (.leaf n.firstCoefficient) (.leaf n.firstCompanion)))) (.branch 12 (.branch 10 (.branch 9 (.leaf n.firstDirection) (.leaf (n.secondNumerator/2))) (.branch 11 (.leaf (n.secondNumerator/4)) (.leaf n.leading))) (.branch 14 (.branch 13 (.leaf n.resultantDirection) (.leaf n.secondCoefficient)) (.branch 15 (.leaf n.secondNumerator) (.leaf n.terminalDenominator))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨il,⟨iN,iI⟩⟩⟩⟩,⟨⟨⟨iM,iL⟩,⟨im,⟨iz,iu⟩⟩⟩,⟨⟨iJ,⟨iK,iy⟩⟩,⟨iO,⟨io,ip⟩⟩⟩⟩⟩⟩
end Sm741one
namespace Sm741three
open ugQ
private def tbl:=a8 16 (a8 8 (a8 4 eT (a8 6 eU (a8 7 (ab (ai (ap (a9 nPI) aZ) (ap (a9 dK) (a9 bG)))) eV))) (a8 12 eW fb)) (a8 24 (a8 20 (a8 18 fh (a8 19 (ab fi) (ab dk))) (a8 22 (a8 21 (ab (a9 dM)) (ab (a9 dN))) (a8 23 (ab (a9 fk)) (ab (a9 fo))))) (a8 28 (a8 26 (a8 25 (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (am 782) be) (aj (-154) 3)) (aj (-254) 5)) (aj (-418) 9)) (aj (-764) 11)) (aj (418) 19)) (aj (-982) 21)))) fs) (a8 27 (ab (a9 (a7 (a7 nPF (aj (4) 11)) nPt))) (ab ft))) (a8 30 (a8 29 (ab hR) (ab (ai (a9 (a7 nPF nPX)) (a9 (a7 nPa nPp))))) (a8 31 (ab hQ) (a8 32 (ab (ai (a9 (a7 nPF nPy)) (a9 (a7 nPa nPS)))) aN)))))
private def i0:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun _=>((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (WD 15 (i0 (n75 ["4]lAg&<Jv~0,NR=N>31>","]jANI5SPV)Ls3y.0{u{z","aoUmLXKJ`^{tOqZh|)>a","z08lS,E~A]_U\\t)|%g%[","<wpqphWjQ1S>&\\Y\\k:6~","p|5?U<(pzBhciFW8RYt@","K`V)VDi&suXBlD[B$v=F","Wk5vGlvy35,w4(FM7<;s","PVpHm'Pp~MM8m=3RYrRy","a>kN`hfPs<Xguf\\pv0'f","}^f}(Hv]IW(.EJ;i\\:s4","M=tv~y8+_.~Isv}cHd.3","gq**BU1]`4H=j)2e*ro'","P%nMs$CiO^hhfKz*wOL{","?J8[.TA:ACIyvvgwQfX,","mc.T;4e_&vL2o#(A=v6R","TT,ynb]Ce`xGS%^vzVvz","&k9</#^|52&m2^/}%:/+","83B0zx}(B&7Pn(b&OXUo","ln^4i5CTe)wVK8|&3]1O","jX`(ssPS#M?Il{~?)zbP","b4\\b^`nm{qL]cMIQevS#","/Skhw\\H2HJN^*TG,O*:x","aIR~ek'6J}.E]\\zi];A$","aRd.JG}iU(&;Lr8zJ\\{A",">DTiA9Xl6&4Mipb.J5(3","=F3_[lvB#_h@??aDbQf&","R30VT[(HCAsqduJId:F)","*rw5J%h#j(c<'0[9hLvD","Eg1al1p3]:w7zfQk7r,E","/Scevr4ytx>YO_igHT[y",">{gf'w#g'y|vxhgl+lz(","m):u^&V1#qp/no.\\GQr9",".`D:7N8s4O8ncryZU&a[","zVdN*pRQusg%*jNd1qBZ","{souMXsE:6O^JMToRh6t","9XSvX3$'gY1(X+d7RO52","A/g*0#)7TYB#>wx%wi&{",":4>A7WK<~e|d6QE@OSw(","LC*aPz4<FoZv%M:GrqpL","B0_nc2q+0xrj#3WcZMv0","G$O;e8X\\kqm#+R{r3Hwr","/iIBY}QR\\EgKyLg7N:Lh","Xub)s;J\\s>Tm$\\)Va/,7","`HsA]g3oK&.Hz@V\\m^X7","AlO~"])) (i0 (n75 ["$<U$px%<`8&3I#7H^|LY","oQwh|\\aR>PE|H90f,iHu","S/:6S\\OfCo*NUva@2CKZ","+WU,4RC^%aDk&j,*,h|.","lNby2UAizJ:W_v@PTIn,","\\/Csgi:('W3&I*28@atR","qu{%:pTV(ruy]z84+Sh$","e/*=bPE>]uJ4$RJ[GwBk",">`S+Nw~I{roFLELjh+UQ","/^SZ+<VGE?%|fXffHGyw","UX+x.?hCPZ_m4$V84*Dd","t+iTJ)Z{7,WJmF@v}CY#","iaa.a]aL2y?H[`Su0KK5","@*u04\\ROVkPDqnow^v89","]@w<f0sp34^Frw`vRdGj","M7`K/S2E|Y+,ur}gB,3]","7%Ky`Smp?M1U\\eTW%F+h","Pl:eBg6g6)I`A$u.B=?D","Bc;p4Bv+R1;<HbXkslP$","Ky\\:]bX,M8$4+nn<~2O`","6yVKfwA\\zO.>ya]GW[=u",":~C&2?lvw97wH[tWCgNG","`Wbu2DA)EGSwo%/bj]8F","~iOm*5M/A[`l\\tl=5A9Z","~XFQoYL}Xc^[@R{c[fs+","I#Qf]C&f)[g>RXgew:bq","DA5AICb34%eNW~;VpfzD",";,Apg|FCH`pF2n@;K2(,","F:}K[\\V1ld%yYy'J(s%m","(5WV6cv;LO$Kxc5f{.IG","9R?dj5Ch(QhH'~X'_f52","=$X\\pg~ql>ow^KbE5zdi","oR5CY^uO:p6*,4\\23Pto","ZxM61ITg<m)rmv1oD78E",",[ey4?b3ys\\RMvW{%R=t","f&;i?Vhau0u?6(a,$ci2","tNSJ1Py9ut#$$YLvM@y+","#zrmpm}}kS{w%q3Huy4#","Ybo)bQ6Cmg6If`K'x;R4","?daJDvk(`/><Tl\\{muX2","d'H_s94*E(_oS+<T,Xu<","KwoPL^IXX,k_n{J}R>6o","%<fXO9CbH:29{KqbsK/4","V4A'n#y/)&Bigw,lheBM","U|d(DYnv;TmjU>Uq(>lG",")P7Ti/Ks9E}uH$tz,OYF","zl),vSI>.PR$c2=Z$,[=","ME$W>z=@'~bk}L&pCfwt","x^Z,h^px91T%i>hetA&i","_*r]I^A5qAT%Dc'{=5TN","(;]nDi[=093G@jdKdK)N","Su]XKJqms\\5>v18ALVa{","gT6\\DZlEl5jT6Ys]UAZ4","V\\e.S>;0U^`l;v+frc$f","je'duVU?X>yx1o~K&,D;","P6{?tVTOK78%/DwIw^aT",",I7Z:J{`w@|5+9eSnPQ8","A}2'8v2;35^dN2&l#T8N","Cj.cg)nv>^krgrf@]O4v","P*}3kT8.g~;IZKvMc2ZL","]Vku<y<oZs3c&0PF`hU{","Wh*&#cf=$<pTk(Z5?SVT","/zX{g#.uR].I?7~bA8#9","e|N//jw[Cmn3)ny.V7u`","UL[7G2gNJaopx=5]^_0(","/e96aOIbr5#TIl:qWfH^","A}q,?hyeB7WF.k*=h(p{","&h%4wr?nh=.UR)3NR})<",")[5;qC@+}HBjgZv@$.d;","26YyJGZC?Mtjt/<+ct39","LF^bGvV<<y^uul9IV"])))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .three n)
 (dg:n.secondNumerator%2=0) (sr:4*1-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*1+21*0:=by
 by_contra! bad
 have f0:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.effectivePole:=by
  have aux:=pr.effective_pole_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:((0<=n.initialSource/\0<=(-n.initialSource))\/(0<=(-1)+n.initialSource/\0<=1+(-n.initialSource))):=by
  have aux:=pr.first_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:((0<=n.finalSource/\0<=(-n.finalSource))\/(0<=(-1)+n.finalSource/\0<=1+(-n.finalSource))):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=(2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle):=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:0<=(-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=(2)*n.firstDirection+n.leading+(-n.polarOrder):=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:(0<=(-n.determinantRoot)+n.polarOrder\/0<=n.polarOrder+(-n.shiftedRoot)):=by
  have aux:=pr.polar_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator):=by
  have aux:=pr.S_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:(0<=n.finalSource+(4)*n.firstDirection+n.leading+(-4)*n.secondNumerator\/(0<=(-1)+(4)*n.effectivePole+n.finalSource+(4)*n.firstDirection+(-4)*n.secondNumerator\/0<=(2)*n.effectivePole+n.finalSource+(4)*n.firstDirection+n.leading+(-n.middle)+(-4)*n.secondNumerator)):=by
  have aux:=pr.quartic_limit;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:0<=(-1)+n.leading:=by
  have aux:=pr.three_leading rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:0<=1+(-n.leading):=by
  have aux:=pr.three_leading rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=(-2)+n.middle:=by
  have aux:=pr.three_middle rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:0<=(-18)+n.finalSource+n.leading+(4)*n.resultantDirection:=by
  have aux:=pr.three_resultant rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:0<=(-4)+(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.three_effective_pole_cap rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:0<=782+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator:=by
  clear*-bad;omega
 have f25:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have f26:0<=3+(4)*(n.secondNumerator/4)+(-n.secondNumerator):=by
  clear * -;omega
 have il:(0<=(-1)+(-(n.secondNumerator/4))\/0<=(n.secondNumerator/4)):=by
  clear * -;omega
 have iy:(0<=(-n.firstNumerator)\/0<=(-1)+n.firstNumerator):=by
  clear * -;omega
 have io:(0<=3+(-n.determinant)\/0<=(-4)+n.determinant):=by
  clear * -;omega
 have iu:(0<=(-n.firstDirection)\/0<=(-1)+n.firstDirection):=by
  clear * -;omega
 have ip:(0<=3+(-n.determinantRoot)\/0<=(-4)+n.determinantRoot):=by
  clear * -;omega
 have im:(0<=(-(n.secondNumerator/4))\/0<=(-1)+(n.secondNumerator/4)):=by
  clear * -;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (n.leading/2)) (.leaf n.crossPolynomial)) (.branch 3 (.leaf n.determinant) (.branch 4 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 8 (.branch 6 (.leaf n.finalSource) (.branch 7 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 9 (.leaf n.firstDenominator) (.branch 10 (.leaf n.firstDirection) (.leaf n.firstNumerator))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (n.secondNumerator/4)) (.branch 13 (.leaf n.initialSource) (.leaf n.leading))) (.branch 15 (.leaf n.middle) (.branch 16 (.leaf n.polarOrder) (.leaf n.resultantDirection)))) (.branch 20 (.branch 18 (.leaf n.secondCoefficient) (.branch 19 (.leaf n.secondDenominator) (.leaf n.secondNumerator))) (.branch 21 (.leaf n.shiftedRoot) (.branch 22 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,il⟩⟩,⟨⟨iy,io⟩,⟨iu,⟨ip,im⟩⟩⟩⟩⟩⟩
end Sm741three
namespace Sm741high
open ugQ
private def tbl:=a8 39 (a8 19 (a8 9 (a8 4 (a8 2 (a8 1 ch b9) (a8 3 aI (ab ba))) (a8 6 (a8 5 nP8 aD) g8)) (a8 14 (a8 11 (a8 10 ci (ab fz)) (a8 12 (ab fA) (a8 13 ef eg))) (a8 16 (a8 15 (ab hT) fB) (a8 17 fD (a8 18 (ab fH) eM))))) (a8 29 (a8 24 (a8 21 (a8 20 dC fM) (a8 22 fN (a8 23 (ab hO) nPz))) (a8 26 (a8 25 (ab (a9 (a7 (a7 aK nPQ) nPU))) (ab (a9 (a7 cH nPi)))) (a8 27 (ab (ai (a9 (a7 nPe nPU)) (a9 (a7 nPU nPD)))) (a8 28 (ab (ai (a9 (a7 nPe nPP)) (a9 (a7 nPi nPP)))) fQ)))) (a8 34 (a8 31 (a8 30 (ab (a9 (a7 (a7 nPc (aj (-2) 8)) nPK))) (ab (a9 fW))) (a8 32 (ab (a9 (a7 (a7 nPp nPZ) nPx))) (a8 33 (ab (a9 (a7 (a7 nPe (aj (2) 24)) nP0))) (ab (a9 (a7 (a7 (al 4) (aj (-2) 24)) nPu)))))) (a8 36 (a8 35 (ab (a9 (a7 (a7 (a7 nPy nPs) nPk) nPT))) (ab (a9 (a7 (a7 (a7 nPS nPj) nP3) nPE)))) (a8 37 (ab g6) (a8 38 (ab (a9 nPQ)) (ab (a9 (a7 (aj (-2) 12) nPT))))))))) (a8 58 (a8 48 (a8 43 (a8 41 (a8 40 (ab (a9 (a7 (aj (2) 12) nPE))) (ab (a9 (a7 dY nPE)))) (a8 42 (ab (a9 (a7 (a7 (a7 (a7 (a7 hU bW) (aj (-418) 10)) (aj (-764) 13)) (aj (418) 20)) (aj (-982) 24)))) (ab hV))) (a8 45 (a8 44 (ab (ai (a9 nPH) (a9 (a7 (a7 aP nPH) nPd)))) aB) (a8 46 (ab (a9 (a7 (a7 nPF (aj (4) 13)) nPE))) (a8 47 aF (ab dZ))))) (a8 53 (a8 50 (a8 49 (ab bD) (ab hW)) (a8 51 (ab bL) (a8 52 nP7 a_))) (a8 55 (a8 54 (ab eQ) (ab dV)) (a8 56 (ab cZ) (a8 57 (ab hY) aO))))) (a8 68 (a8 63 (a8 60 (a8 59 (ab (ai (a9 (a7 nPB nP3)) (a9 (a7 nPC nPk)))) (ab hI)) (a8 61 (ab (ai (a9 (a7 (am 12) nPK)) (a9 (a7 (ao (am 13)) nPV)))) (a8 62 (ab (ai (a9 (a7 (am 4) nPJ)) (a9 (a7 c9 nPN)))) (ab (ai (a9 (a7 (am 4) nPE)) (a9 (a7 c9 nPT))))))) (a8 65 (a8 64 (ab hS) (ab (ai (a9 (a7 nPF nPd)) (a9 (a7 nPa nPW))))) (a8 66 (ab (ai (a9 (a7 nPB nPx)) (a9 (a7 nPC nPl)))) (a8 67 (ab (ai (a9 (a7 nPa nPD)) (a9 (a7 nPF nPP)))) (ab (ai (a9 (a7 (am 10) nPy)) (a9 (a7 (ao (am 11)) nPS)))))))) (a8 73 (a8 70 (a8 69 (ab (ai (a9 (a7 (am 7) nPE)) (a9 (a7 (ao (am 8)) nPT)))) (ab (ai (a9 (a7 (am 4) nPe)) (a9 (a7 c9 (al 4)))))) (a8 71 (ab hZ) (a8 72 (ab (ai (a9 (a7 (am 10) nPL)) (a9 (a7 (ao (am 11)) nPI)))) (ab (ai (a9 (a7 (am 5) nPJ)) (a9 (a7 (ao (am 6)) nPN))))))) (a8 75 (a8 74 (ab (ai (a9 (a7 nPM nPx)) (a9 (a7 nPf nPl)))) (ab (ai (a9 (a7 (ao (am 14)) nPr)) (a9 (a7 (am 13) nPY))))) (a8 76 (ab (ai (a9 (a7 (am 10) nPE)) (a9 (a7 (ao (am 11)) nPT)))) (a8 77 (ab (ai (a9 (a7 (am 7) nPd)) (a9 (a7 (ao (am 8)) nPW)))) (ab (ai (a9 (a7 (a7 nPF nPw) nPm)) (a9 (a7 (a7 nPa nPg) nPZ))))))))))
private def e6:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (WD 43 (e6 (n75 ["%O.6krL/3t=YJ.a7EX(","fJc3]QhpaK?wmc>aNCp","[mWf{x7GPD|{aPuhGn.","mcZMFFwCC|fY=CRl>}E","Izs=[12%?&ad))MuK0m","=sYmI0>gN1Tmn)h9~Sl",",</dB=s#woxb.9G,c\\m","2I.{Y6oW1`o<3mfo5[`","c%RQOiXy9s|msSh^c'=",".9'^&JsPY4QGpPW8Kei","MAEsnfL)0#*3RZ\\76|I","8zBqn`(w0`&8m"])) (WD 46 (WS 13 3 0x41710b0800) (WD 36 (e6 (n75 [",]>yU\\6[|sY>2PYAX@","BX\\XONz=h@nvC|%314","ct@XUo;_PIgEMqH%@C","7Rb'mbf5@*3inH~bIl","bqhi1kEFl5i;JqRldF","khQdc_=3\\q]kx6K>q&","#af8F^A.)0vCWr"])) (WD 48 (jI 132484 0xad8241) (WD 47 (WS 14 3 0x205e2168806) (WD 26 (e6 (n75 ["&gIG3{?VG:`psOK5$U\\a","HL)PYfoe{gO}b&'=0S\\~","a#m(>T*W{YC?dsyR<04f","06Z*CcBu1KgWsIsEe>sV","2]_N*}e`ovNf?V$eV|1W","L%hgUFExAiltRAMgy>05","[}9qx_'P*wI(bbMGS<c1","=IY]^qA?5>on\\S\\#h#M+","g+D)zg#k>qjUJ;=z]o.b","5oiclk|l.wa]#~~0JP9F","F*z$c[e{IVu$UV6P@^{:","[sCSSzUJ%O**_&V6iwE"])) (WD 49 (jI 1479693 0xaa0680c6fbc5ae900853265333d5cea8d553baa1ea87a03e) (WD 50 (jI 263435 0x1840a902a8d31460c7a4) (WD 51 (jI 1479698 0xd0f14c8e2ec57dc4d69000da1cf42053fc7ab7d087429d087425577bd09d5ddf424) (WD 17 (e6 (n75 ["Gf~[fDS8x%rpYkW<Ho1#","+d]tH|'UVCndgRL^+t0y","~2fy@v1Xxa<R6f4LKen'","==*Xk\\o*<ifSDXsmfn$u","jKfbTl&?mjOiA)MH+Q)r",">|f3T9MGy.9h919?6vE'","b>8tMoGcNrmh2{m|kio+","t.ul8l_NLqgs/~iIgmtt","E`vEae}Qi#j|]|GP=b&u","^`\\.',T)~S'YZNlf=SXb","1AnOO.Wryn;}0HSWU(b[","Uy3pBtuuYGmS>q8PiG'\\","1NI6v$z;f\\/_,C~McC7=","a:j@t{Uw)7`3d<\\2QCTs","`ytM.<77\\NkeOA&zRTLt","3`=:Bznyw&3vi~Q}Fuqh","+niRF/ry.jwLcF}Vip#W","bj?;kg8Q4zMMpdm7Q|'X","A~KJ9?RKq>4Yd.:*nNB]","v$<'MsY3W|\\OAoz:`l\\I","B3IP\\@?>lPT+u@vO/<1j","'u_J^GpK3b$K(Y<.yUrR","0o,V;Cbg@GqMa>:R'O7,","S(B>S3R?L0(=WF6(>pxl",")m`TLx[@knU~>0k}Ek#'","Jl7/@`z|Z2{Cn]uX#1b|",")'w'GBSUK&KR{;fJYDpU","TuaPSUl$.O+R9+q5[w]J","w<Ivdmf.;Z*\\b9GX@I8E","w^DXk:1S;r|L+yu]\\Y^/","cp2Er%3LdSnpU6gMSM]$","a@xItl^^0P=RS@CM}[Rj","5dPyGY^Rh^tntUEUq+uI","9Z$g0m^.YV\\m|fV?l#VN","7NgC$g+llwQd=i{BXLn4","JRA1`OX$wh]r\\ez+~0z,",";6Oh[;.B0us#HQ=L+hXy",">OdN|Eft$5X_Ybz+'0vM","Jf]l^.0hCB{T^5h{Gujk","E+1hg.j|/mnR8)7BkG18","1^Y*mSOJ]\\)aOV>fQh':","CM`gd)7Z[}$pANHs[E&3","w9~.`c(A)7M^Zf25+R9f","A|+P@we/Ms<iE=y=g|\\Y",")HyFX'&.Az?ISFI*1n[L","0KWp@+D4}kfx(yD6DQ1?","O@n1f1UI7juN>[ze3Pv`","QaS5VgQ^O*Ia41Xz{meE","0x$YrhRF.J0KYL?$($Hs",";g5znTf#c^d%E\\?n8<fL","eBG#C$iv\\md&K%R,{>8/","5{*r5_58U.rI/v*;/0<?","g}|rNcC*nd_\\YVYF2k_n","9P^Q|Yz|V]muJObwL\\t&","wOGGl9pr<DB_6j^)76;N","Ptw;?9[Pwlyw49CeBM')","Ww[2W,'Rj9J9shzS{{vc","TRn\\Vlh&Xj%8bsj]mK6J","MM\\9)RA$`e/)B3Y4=chT","ldH8y~x0vwbmz%z7{``+","3`O>v]\\lZGOq~{?.F});","l(m'?/Fd'>ZNJ`#BCcc>","IH%rAe<'..Hw{=fj[khZ","KAkb[Ym0=bNQ+i;]J$sG",";NIKTA9p:EXSZ\\@$3M((","5n)/oy=5g*iS[%i>Jwxc","o_=/&~(sH=d'a1NoK`|I","]H4gz2Q*{,@9K1bK,*da","O7VF1o~1^kOLCpA>Nl&*","^3_9\\%E,s$BRy&386ziC","1emO81VC[N*CrYq{X?,(","s^$MpHhF3+(MEI9Ce=m#","`5Z9\\_x}^,iG~,/NG>{s","C/?<@f&T*aDOH.qny#=?","^}OIA3>m(;&d4`L#8taF","pEZ|/X2Kez8}>*u')E'@","u>;8;f\\3PieJ9|9Z@;'D",";8hH4KmIo*u&ena04tF2","':y[7eFud`5;~woI1d|z","Nlu>OB<W2\\_Err5oZq?.","c3PZ&/^%8s%$NZi&c@>3","e$863xK;+j$rX;dIka50","oUJzY#w.^E+zjWy\\O.T<","|AWyuzjX:^)a0>p4ZPcn","Z<p=b/}#H^cUZ=rWd3rn",")%\\43nIw]Y,Wy;{qDyZE","EFOx1Hp'xs%C9BE+.o7"])) (jI 1881110 (n75 ["8nUPYYm.`O9pBDGL5S`?","MFzz*fZSQ}iUb\\m0XyFa","mEz)n.^7+r@Ej9*.og"]))))))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .high n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*0+21*0:=by
 by_contra! bad
 have f0:0<=n.leading:=by
  have aux:=pr.leading_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=n.firstNumerator:=by
  have aux:=pr.first_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=n.effectivePole:=by
  have aux:=pr.effective_pole_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:0<=(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.effective_pole_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:0<=(-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=(-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder:=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=n.determinant+(-2)*((n.effectivePole+1)/2):=by
  have aux:=pr.determinant_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:0<=(max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss):=by
  have aux:=pr.shift_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:0<=n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot):=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:0<=(-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:0<=n.determinant+(-2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:0<=(-2)*n.firstDirection+(-n.leading)+n.polarOrder:=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f25:0<=(2)*n.firstDirection+n.leading+(-n.polarOrder):=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f26:(0<=(-n.determinantRoot)+n.polarOrder\/0<=n.polarOrder+(-n.shiftedRoot)):=by
  have aux:=pr.polar_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have il:(0<=(-n.determinantRoot)+n.shiftedRoot\/0<=(-n.polarOrder)+n.shiftedRoot):=by
  have aux:=pr.shift_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have jo:0<=n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss:=by
  have aux:=pr.loss;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iQ:0<=(-n.firstCoefficient)+(-2)*n.firstCompanion+(-n.shiftedLoss):=by
  have aux:=pr.loss;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iU:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iz:0<=n.crossPolynomial+n.secondCoefficient+(-n.terminalDenominator):=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have j3:0<=(-n.determinantRoot)+(2)*n.terminalDenominator+n.terminalVOrder:=by
  have aux:=pr.V_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have ip:0<=n.determinantRoot+(-2)*n.terminalDenominator+(-n.terminalVOrder):=by
  have aux:=pr.V_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have j8:0<=(-n.determinant)+(-n.firstDirection)+n.resultantDirection+n.secondNumerator:=by
  have aux:=pr.S_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have jc:0<=n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator):=by
  have aux:=pr.S_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iR:(0<=(-n.secondNumerator)\/(0<=1+(-n.finalSource)/\0<=(-1)+n.finalSource)):=by
  have aux:=pr.originY1 rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have io:0<=(-n.leading):=by
  have aux:=pr.high_leading rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iY:0<=(-2)*(n.secondNumerator/2)+n.secondNumerator:=by
  clear*-dg;omega
 have iP:0<=(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear*-dg;omega
 have jB:0<=(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator):=by
  clear*-sr;omega
 have iT:0<=(-1)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator:=by
  clear*-bad;omega
 have iW:0<=(-n.effectivePole)+(2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have ju:(0<=(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)):=by
  clear * -;omega
 have jz:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have j6:0<=3+(4)*(n.secondNumerator/4)+(-n.secondNumerator):=by
  clear * -;omega
 have iJ:(0<=(-1)+(-(n.leading/2))\/0<=(n.leading/2)):=by
  clear * -;omega
 have je:(0<=(-1)+(-(n.secondNumerator/4))\/0<=(n.secondNumerator/4)):=by
  clear * -;omega
 have jl:(0<=(-1)+(-n.secondCoefficient)\/0<=n.secondCoefficient):=by
  clear * -;omega
 have iK:(0<=(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(-1)+(max 0 (2*n.effectivePole-n.wronskianOrder))):=by
  clear * -;omega
 have iS:(0<=(-n.determinantRoot)\/0<=(-1)+n.determinantRoot):=by
  clear * -;omega
 have ji:(0<=(-(n.secondNumerator/2))\/0<=(-1)+(n.secondNumerator/2)):=by
  clear * -;omega
 have jw:(0<=(-n.crossPolynomial)\/0<=(-1)+n.crossPolynomial):=by
  clear * -;omega
 have im:(0<=(-1)+(-n.polarOrder)\/0<=n.polarOrder):=by
  clear * -;omega
 have jm:(0<=1+(-n.firstCoefficient)\/0<=(-2)+n.firstCoefficient):=by
  clear * -;omega
 have j9:(0<=(-1)+(-n.firstDirection)\/0<=n.firstDirection):=by
  clear * -;omega
 have iX:(0<=(-n.secondCoefficient)\/0<=(-1)+n.secondCoefficient):=by
  clear * -;omega
 have iO:(0<=(-(n.secondNumerator/4))\/0<=(-1)+(n.secondNumerator/4)):=by
  clear * -;omega
 have iZ:(0<=1+(-n.resultantDirection)\/0<=(-2)+n.resultantDirection):=by
  clear * -;omega
 have jA:(0<=1+(-n.terminalVOrder)\/0<=(-2)+n.terminalVOrder):=by
  clear * -;omega
 have jx:(0<=12+(-n.shiftedLoss)\/0<=(-13)+n.shiftedLoss):=by
  clear * -;omega
 have jk:(0<=4+(-((n.effectivePole+1)/2))\/0<=(-5)+((n.effectivePole+1)/2)):=by
  clear * -;omega
 have iI:(0<=4+(-n.secondNumerator)\/0<=(-5)+n.secondNumerator):=by
  clear * -;omega
 have iM:(0<=6+(-n.determinant)\/0<=(-7)+n.determinant):=by
  clear * -;omega
 have jr:(0<=3+(-n.wronskianOrder)\/0<=(-4)+n.wronskianOrder):=by
  clear * -;omega
 have iL:(0<=1+(-n.terminalDenominator)\/0<=(-2)+n.terminalDenominator):=by
  clear * -;omega
 have ja:(0<=(-4)+(-n.shiftedRoot)\/0<=3+n.shiftedRoot):=by
  clear * -;omega
 have jg:(0<=10+(-n.determinant)\/0<=(-11)+n.determinant):=by
  clear * -;omega
 have iN:(0<=7+(-n.secondNumerator)\/0<=(-8)+n.secondNumerator):=by
  clear * -;omega
 have iV:(0<=4+(-n.determinantRoot)\/0<=(-5)+n.determinantRoot):=by
  clear * -;omega
 have i_:(0<=3+(-(n.secondNumerator/2))\/0<=(-4)+(n.secondNumerator/2)):=by
  clear * -;omega
 have jp:(0<=10+(-n.effectivePole)\/0<=(-11)+n.effectivePole):=by
  clear * -;omega
 have j5:(0<=5+(-((n.effectivePole+1)/2))\/0<=(-6)+((n.effectivePole+1)/2)):=by
  clear * -;omega
 have iu:(0<=2+(-n.terminalDenominator)\/0<=(-3)+n.terminalDenominator):=by
  clear * -;omega
 have iy:(0<=(-14)+(-n.firstCompanion)\/0<=13+n.firstCompanion):=by
  clear * -;omega
 have jC:(0<=10+(-n.secondNumerator)\/0<=(-11)+n.secondNumerator):=by
  clear * -;omega
 have jt:(0<=7+(-n.wronskianOrder)\/0<=(-8)+n.wronskianOrder):=by
  clear * -;omega
 have j7:(0<=3+(-n.firstNumerator)+(-n.secondCoefficient)\/0<=(-4)+n.firstNumerator+n.secondCoefficient):=by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (n.secondNumerator/4)) (.branch 15 (.leaf ((n.effectivePole+1)/2)) (.leaf n.leading))) (.branch 18 (.branch 17 (.leaf n.polarOrder) (.leaf n.resultantDirection)) (.branch 19 (.leaf n.secondCoefficient) (.leaf n.secondDenominator)))) (.branch 23 (.branch 21 (.leaf n.secondNumerator) (.branch 22 (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))) (.leaf n.shiftedLoss))) (.branch 25 (.branch 24 (.leaf n.shiftedRoot) (.leaf n.terminalDenominator)) (.branch 26 (.leaf n.terminalVOrder) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨il,jo⟩⟩⟩⟩,⟨⟨⟨iQ,iU⟩,⟨iz,⟨j3,ip⟩⟩⟩,⟨⟨j8,jc⟩,⟨iR,⟨io,iY⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨iP,jB⟩,⟨iT,iW⟩⟩,⟨⟨ju,jz⟩,⟨j6,⟨iJ,je⟩⟩⟩⟩,⟨⟨⟨jl,iK⟩,⟨iS,⟨ji,jw⟩⟩⟩,⟨⟨im,jm⟩,⟨j9,⟨iX,iO⟩⟩⟩⟩⟩,⟨⟨⟨⟨iZ,jA⟩,⟨jx,⟨jk,iI⟩⟩⟩,⟨⟨iM,jr⟩,⟨iL,⟨ja,jg⟩⟩⟩⟩,⟨⟨⟨iN,iV⟩,⟨i_,⟨jp,j5⟩⟩⟩,⟨⟨iu,iy⟩,⟨jC,⟨jt,j7⟩⟩⟩⟩⟩⟩⟩
end Sm741high
namespace Sm741exception
open ugQ
private def tbl:=a8 30 (a8 15 (a8 7 (a8 3 (a8 1 (ab (a9 nPk)) (a8 2 b9 aI)) (a8 5 (a8 4 bf nP8) (a8 6 aJ nPv))) (a8 11 (a8 9 (a8 8 nP9 (ab (a9 (a7 nPL (aj (2) 28))))) (a8 10 (ab (ai (ap (a9 nPG) (a9 nPQ)) (ap (a9 dQ) (a9 (a7 nPB nPQ))))) (ab bH))) (a8 13 (a8 12 (ab (a9 (a7 (a7 (a7 (aj (-2) 7) nPQ) nPU) nPk))) (ab (a9 (a7 (a7 (a7 (aj (2) 7) nPG) nPi) nP3)))) (a8 14 (ab e9) (ab ee))))) (a8 22 (a8 18 (a8 16 (ab (a9 (a7 bq (al 28)))) (a8 17 (ab (a9 (a7 bt (ak 28)))) (ab hT))) (a8 20 (a8 19 (ab (a9 (a7 nPl nPu))) (ab (a9 (a7 gm nPZ)))) (a8 21 ei (ab el)))) (a8 26 (a8 24 (a8 23 (ab (a9 (a7 bu nPd))) eo) (a8 25 ep nPz)) (a8 28 (a8 27 (ab (a9 (a7 (a7 aK nPi) nP2))) (ab (ai (a9 (a7 nPe nPW)) (a9 (a7 nPt nPW))))) (a8 29 (ab (a9 (a7 bP nP0))) (ab (a9 (a7 (a7 nPX nPH) aG)))))))) (a8 45 (a8 37 (a8 33 (a8 31 (ab (a9 (a7 nPA nPU))) (a8 32 eD (ab (a9 (a7 (aj (2) 12) nPD))))) (a8 35 (a8 34 (ab (a9 (a7 dY nPD))) (ab (a9 (a7 (a7 (a7 (a7 (a7 (a7 (a7 (ao (am 22)) be) bV) bW) (aj (-418) 10)) (aj (-764) 13)) (aj (418) 23)) (aj (-982) 27))))) (a8 36 (ab (a9 (a7 aL (aj (-2) 14)))) (ab hV)))) (a8 41 (a8 39 (a8 38 (ab ba) (ab (a9 (a7 (a7 (a7 nPN nPk) nPT) (ak 28))))) (a8 40 (ab (ai (a9 nPE) (a9 (a7 (a7 (a7 nPJ nP3) nPE) (al 28))))) (ab (ai (a9 nPx) (a9 (a7 (a7 aP nPx) (ak 28))))))) (a8 43 (a8 42 (ab (a9 (a7 (a7 nPB (aj (-2) 18)) nPT))) (ab (a9 (a7 aV nPi)))) (a8 44 (ab (a9 (a7 (a7 nPF (aj (4) 13)) nPD))) (ab dZ))))) (a8 52 (a8 48 (a8 46 (ab gT) (a8 47 aW (ab hY))) (a8 50 (a8 49 (ab hW) (ab dW)) (a8 51 (ab hx) (ab hC)))) (a8 56 (a8 54 (a8 53 (ab bE) aO) (a8 55 (ab (ai (a9 (a7 nPM nPL)) (a9 (a7 nPf nPI)))) (ab (ai bl (a9 dN))))) (a8 58 (a8 57 (ab (ai (a9 (a7 nPB (ak 28))) (a9 (a7 nPC (al 28))))) (ab bN)) (a8 59 (ab hZ) (ab (ai (a9 (a7 nPA nPH)) (a9 nPq))))))))
private def i1:=tree85 WD (fun _=>(WS 14 3 0)) (fun i=>[(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 13 4)].getD i (WS 14 3)) (WS 14 3) 6 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (WD 9 (i1 (n75 ["13^^H7bSwzG9,+<4Txe}","BdQ1eq)7nP/\\^K,Hcmma",":>a+`s|CB&k{nHDX(YC{",":?1GFP[}xj:^|F3.pxmr","5u437qcH\\mA)5poHRt~&","S6pC%4%6SC.s?.)rn5f:","UNa)X}f09L7rN%hVP.r>","YbQq1?6m+5E(0|^VT~X:","rx=9;;1'vsF4|sq8,l|D","oUoc|~?MJO%voO]%bKtl","sspZ&y\\cFx,M5,qPda6L","*P&2l0u,}q_\\%_$X;%kW","XTLz@v@$]Cf9[UI5NhpH","beCxkO{2,;^fSN{I4a^`",".;UR^=awTjt@|Q*Oh&UX",":zH*9_u:1Ti&xLl(a1:.","0]Zq6By1Q\\5a\\u@+cg|_","}NKvOo7hid?CGEMqlfB:","kK9OnlW1Pk(HFN+_q_cj","HT3{kvP|HbNFZ++~u}=a","Skg_QjphbV~wNeY3>r)i",".)3MD:lrB5d<:0iCo}6c","1YNC$)mVEK.,~{KYc'EG","1\\4%MOc[U~Zc&K~ry4;h","L0*~SOjV>uu02r+/8G_q","z<|UeY?5Gbd>B#i.du<+","De+l0D=1+%jYR@Ho>|Ww","Y7u^3q27OT+?qIAI)h9c","4yrFoDhw+@kir:0bByfr","[fx8$.7m7'IBKuJ>9p8=","Xo~lwk@#+/aCVpaq|Gqu","LsSOk,|%@GcGq3Q~+Kk#","K(okAwh(Zz\\.8&J6|3Fv","L]{7[TX0sY[u@S0@}bY?","bu:AU)%sU]yb\\l#'j/h=","^)10iS1<VkdA)nl'OyEM","`y@lDM%nt}c.WU{f9K?j","I(B*0uazK/'_'wzi_V@#","S5*'@Enm@2:/MC%VY8Bg","np%T$PJT1Nm8o~a3;%)Z","sifz^1sUh`MH7q}LlZR&","J}M>?9NWC.';qHk)K4ax","/*G'wBU:7r'hsIviB04(","Q`V_H^~`\\\\~P_Jq|_OD.","xao<'tlJpPYO9|1?.*6D","=$SKD25(&Kna%42P`@LB","wd'5X.x)UsfVJOc8$#mS","W_yx>(L|)*B`<;hU%fDL","LK:F:|xh9$4%S'KK9^Y{","v%&_+Koy_?AQcI*8wxQw","XOAP[,\\XR8Q7Mz$:UM,>",">V%r?CQW.qH{ii%;k&uV","RZ9,tqp}fLU;UBW0L/w^","T>(XQ<qJW\\gk^0oV%;U>","fF'qYbEN.po{7)M;uJF,","[=ld&HX+=zA%1i9LN'UB","?:[B>S>CZCfy&<+E:3ff","x|3{Z\\3RV2c<(f&HUikM","Eo5Um?mvoF0H)'q\\qwYa","*0n(,;RU:trfA>'|1y`+","Gnlwf)WI%<)9?#P[CbE=","K,i/]=pyb{u15qME>s$>",":JpJw{_B/eG~i7riYC\\<",",~r(\\Y+,NC{=_1w',*iA","W~SD>*ZKE6gZQ$W&o9)J","S:*yaG$(Z~Gg4/C]&dK`","uwT[v/|~HI2:?vspgY_`","'U|(*UrL\\/QwxC(6pq#3","(YgM.|_n2Arx&sIp0d^L","e=K;?Jnu`Y19]Cn)[T9s","k^<A7zLNoHL%?SUFiVTv","^po$7cNsr\\'mX[7N5kP;","G)S`)5SVcT|{tXWJ%]>F","'GI>f|r|zz0|TR`y*V\\F","Wx4(^9:rry:fHv|0^'B_","R~IVYTY/+jB[{2^5caq=",":j,nPi$RxO[z]E1ca%ut","(YuDc|1\\\\pltbL3@i9Dw","PN,{h}=)KwY^oL7VN8'N","F%cvCu_ivs{0<IMfzk)A","?*vY:h)K:2CNsC8\\e7w/","yB^T@bwS3]$ska8a>+qe","j',q#82`&s6u[7G}8,#+","KEzeu^k9c}\\;vO(i68(N","yl)\\QJUBk>,|Qg}(?qhs","hR28VWOrK{]S_Q/[rZ(3","LuC$%kBGP6(PX\\BN.2{G","l}e1\\z}'@.<AGzx*S~wQ","9vobr%;RQbv1t^vGaPj.","=\\.|.>iEh8|A|pkcwRYb","2*d}])Bg\\5(IKv;{Lq:a","&w[ZbBH0&][FpgD`}Ky<","_/k>$^nQh[cN+mhb~;%=","mY;[JV^`}~rGL'*&`,K0","'ZMQkmG~hymrTY\\$0M}1","w$bf6X[m4#78Vg^MllY}","|&~=Gj~HVIVXvJ/=zf,T","I[Z?#C]@|t^=XaO;~zqk","lt5Lvqqq4D=7awDepmxd","{6\\>f(4^DU@P?Jd?y9XO","Bn_[B,+^,"])) (i1 (n75 ["$'2A$2q:z4%}5l90GKF2","sBOhpuueg)=CHnb/NLOq","/ccLjx##Z5?pi<5]:7A&","c~@W~xkd`I}E0{,e}6Vx","kb&su:/Jk?i&0TS#pdAk","z.^$Ydjm8J4dFirp'SIr","gpAj?7hgiLb~f{xtKHtq","K@+Ao2nN3yHInFq#][En","O{Oz$3Zl^Ajs3XB1FLRn",")~96c=EQ.pU4:i<&b*17","/Qt9)`T}Y{[k}.bW^NL(",":v{%mFD\\_{$1*dhl>t@)","19yaLywQnb*{B@LVf|X.","@YHb>DZ.RELWNwOr};4n",";ctKIYxZ<KB|Oq78\\|=a","IW=By9`gdClrE{]`Nv=/","X2nl\\{G;\\Kuwy*(8mo_,","G?9lF`C1SyI*wVD6|S]h","s{96]cAZ+%q:AJN=`(Kr","DTAS[O`jTr])5p4shY~D","M2>TDqPkjl?grV^*3?r3","\\NsKzdSyyGF/&bet+GWI","*bP=Ze>fjAzO@2/C^N%L","ctv:6PF.uYPo.2d34Tse","TW^UpR'kG,ZV0#6oAn&U","<f|[uNx46&@>,OnF4Lq_","2Ja4P?LweRz@<z,AK&{r","cp^~I3u<euf9\\O#WS53G","6Kd;k'rM|DK8KLP^U+Uq","$$gw=PmP3U)`pvLJLED8","7Ch$XVxy>#PDx?Hy=cGh","v~I.\\thRPrVo5XV_BV1B","=t:Rj{5{VyD262@6~N=h","&B7(+UC*Pj1dV`N2L2Xx","zBvS8hmuS7[eR^:9+](x","1zY^$ZMd02m=0G.AYRm0","RYO=}yr$Xlq$2#*>BVXh","7ZNz=@V<8|Q[6zbTG\\/g","9jEpT_z~P)6GDE^(b3mo","<V=+U.7obsqM4HN/uay)","mTUs7]Q|1uQY+h`)'`~b","\\4Pxn'}Aha@\\yZms:{GZ","Nt>.%X/sdc?Kl~?%28V1","Dz]RPlxlbQEd85@OILm=","qBnLDW70XYIq2T|WJ/:'","]}xkf*C#<0H/\\S$))C}G","o/9}.G@s$8hsOhkY~eOK","mcoJ'Vv<j7vrcG/VE3Qf","llQup9qo01$MvUGH5/n2","cccGz@qoGf.V+\\*Y3VJ`","Y<?YFgS[genqH3FZ#=iO","IJiw.uTqCkW2+x>^Z?iV","nvNcX4Y){FT/bKRC<Cn^","Tc)FDMIZ_TyXmV4Q%61h","WcF2,0&h7dM4M9]BQ]YD","|o_^SdI(fWWs#sf=~Vu<","$v_zJ45h&>jJ>aNuNj='","9^>_RPp?I4hz9Ue/(d[S","bBKq*['fTis'Jk9(Ak_Q","=oqen[qw]o;.~6>*xxv#","ZO0x=tDrQ>xw?D&tH<+K","de88QD?HGEC3`b>OC@Ts","Xs1}4x<OV)S.j8BY`wv'","]ESH8C;,KY3cRQ{qm^p'","4ohv&]^<f=KPEbtNrLj*","ta7@hfP1\\d0n,ertUJJY","A_^H8V=~zOBW:`nggi:c","?S0Z[fvu|?p_{f/@+upI","@O*XRYkR/RRSj`+#%C?]","2Xo$+f6]bE%FQWM')OkT","b^85RzUuU4[4tNS8c4p9","CGNqev*JM^G9][wsXUo1","sh?xMd*Xor{iWhe:z_&>","vEb?(0/AFMHa>y2n%0~l","R+Pdu]y}u*`DH,,q@Yg[","~j(w^eL2+kAS2KD[7Uh%","EoX~<i.SCnLs@1\\bQ.O|","=Pf(wZ_XCsy4[2f%%f)M","]TC2FS,MOWL~OHXFy@RO","3+8ZKD#L]^,+9ddwZ'+0","u;7ihCVhy{*$9E5dFw2D","Dvjb,1)#NkR\\|51_DunL","oxyaY=nAMo7ddN}{4T@;","i+vq+18D%eKyUnpD0gnk","CT,P}GA&cYjn&c[e9:[c","8gliaf(:lAJq0')LT5^N","\\_*D^A=\\8Z.rg>zSy)*H","E9Nv7}^Lo36gh&[#E$*9","Ky^WN+h7+*@:|XF}(JD8","pxbHUdVkd3{s;96]tqle","#$@ig`0oL|,ED#eyLL|U","G3k,Ws7swY?K4|4Zao4:","Ve7|r`4pzg~/WLFpVBfJ","cURd}_XP<qU6_JP`){X8",".JQk;sDo0Dwi>>'S*>1h","^[C;,4XLW1Z(09Y,lYrZ","+$t+JsaDf'Tv%$]>Ewnb","@JBLi|mmvAP@G*pNvM86","FDO[mD5+7zJoI*=v,sVD","'t2+4)[\\&h~9+}WMY7F@","?7bdZp|Uox]&(<:2ZKAB","}9\\sshp$MMpC$4?x4`*x","kAaH9~U1AadIj52)%*W{","*Nby)ajH<~JxM=G&`F%O","$9B+hbO&K}Qe#Xg;V;|(",")'6;M\\Kc{ts?~B,&0]8o","CYo6D06TR0,_0VrQ#_aX","KTcz_',$Soy>^umEsb*O","]NWxXq)fzTB&z5{Zg4E=","16'\\v@|r$'c1m0x55\\;p","ug'AMHW^+$t4[+;QiHa&","p'Z}r(G0noK?@"])))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exception n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*0+21*1:=by
 by_contra! bad
 have f0:0<=n.middle:=by
  have aux:=pr.middle_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=n.firstNumerator:=by
  have aux:=pr.first_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.firstDenominator:=by
  have aux:=pr.first_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:0<=n.secondDenominator:=by
  have aux:=pr.second_denominator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:0<=(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.effective_pole_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:((0<=n.initialSource/\0<=(-n.initialSource))\/(0<=(-1)+n.initialSource/\0<=1+(-n.initialSource))):=by
  have aux:=pr.first_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:((0<=n.finalSource/\0<=(-n.finalSource))\/(0<=(-1)+n.finalSource/\0<=1+(-n.finalSource))):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:0<=(-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle:=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=(2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle):=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=(-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:0<=(-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder:=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=n.determinant+(-2)*((n.effectivePole+1)/2):=by
  have aux:=pr.determinant_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:0<=(max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss):=by
  have aux:=pr.shift_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:0<=n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2):=by
  have aux:=pr.middle_plane;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:(0<=n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator)\/0<=n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by
  have aux:=pr.cross_low;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:0<=n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot):=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:0<=n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f25:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f26:0<=(-2)*n.firstDirection+(-n.leading)+n.polarOrder:=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have il:(0<=(-n.determinantRoot)+n.shiftedRoot\/0<=(-n.polarOrder)+n.shiftedRoot):=by
  have aux:=pr.shift_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have j5:0<=n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss:=by
  have aux:=pr.loss;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iK:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iO:0<=(-1)+n.leading:=by
  have aux:=pr.exception_leading rfl;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iu:0<=(-2)*(n.secondNumerator/2)+n.secondNumerator:=by
  clear*-dg;omega
 have iT:0<=(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear*-dg;omega
 have ip:0<=(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator):=by
  clear*-sr;omega
 have iV:0<=(-22)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator:=by
  clear*-bad;omega
 have iX:0<=1+n.effectivePole+(-2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have iL:0<=(-n.effectivePole)+(2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have io:0<=(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)):=by
  clear * -;omega
 have iR:0<=((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+(-n.wronskianOrder):=by
  clear * -;omega
 have iJ:(0<=(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))\/0<=(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))+n.wronskianOrder):=by
  clear * -;omega
 have ja:(0<=(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)):=by
  clear * -;omega
 have iN:0<=1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)):=by
  clear * -;omega
 have iP:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have j6:0<=3+(4)*(n.secondNumerator/4)+(-n.secondNumerator):=by
  clear * -;omega
 have j8:(0<=(-1)+(-(n.secondNumerator/4))\/0<=(n.secondNumerator/4)):=by
  clear * -;omega
 have iU:(0<=(-n.firstCoefficient)\/0<=(-1)+n.firstCoefficient):=by
  clear * -;omega
 have iy:(0<=(-n.crossOrder)\/0<=(-1)+n.crossOrder):=by
  clear * -;omega
 have iY:(0<=(-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))\/0<=(-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)):=by
  clear * -;omega
 have i_:(0<=(-n.secondCoefficient)\/0<=(-1)+n.secondCoefficient):=by
  clear * -;omega
 have iz:(0<=1+(-n.determinantRoot)\/0<=(-2)+n.determinantRoot):=by
  clear * -;omega
 have iM:(0<=(-4)+(-n.firstCompanion)\/0<=3+n.firstCompanion):=by
  clear * -;omega
 have iZ:(0<=2+(-n.secondNumerator)\/0<=(-3)+n.secondNumerator):=by
  clear * -;omega
 have j7:(0<=1+(-(n.secondNumerator/2))\/0<=(-2)+(n.secondNumerator/2)):=by
  clear * -;omega
 have im:(0<=(-(n.secondNumerator/4))\/0<=(-1)+(n.secondNumerator/4)):=by
  clear * -;omega
 have j3:(0<=2+(-n.effectivePole)\/0<=(-3)+n.effectivePole):=by
  clear * -;omega
 have iW:(0<=1+(-((n.effectivePole+1)/2))\/0<=(-2)+((n.effectivePole+1)/2)):=by
  clear * -;omega
 have iQ:(0<=1+(-n.wronskianOrder)\/0<=(-2)+n.wronskianOrder):=by
  clear * -;omega
 have iI:(0<=(-(n.leading/2))\/0<=(-1)+(n.leading/2)):=by
  clear * -;omega
 have iS:(0<=3+(-(n.secondNumerator/2))\/0<=(-4)+(n.secondNumerator/2)):=by
  clear * -;omega
 have j9:(0<=(-1)+(-n.secondCoefficient)\/0<=n.secondCoefficient):=by
  clear * -;omega
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 5 (.branch 4 (.leaf n.determinant) (.leaf n.determinantRoot)) (.branch 6 (.leaf n.effectivePole) (.leaf n.finalSource)))) (.branch 10 (.branch 8 (.leaf n.firstCoefficient) (.branch 9 (.leaf n.firstCompanion) (.leaf n.firstDenominator))) (.branch 12 (.branch 11 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 13 (.leaf (n.secondNumerator/2)) (.leaf (n.secondNumerator/4)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf ((n.effectivePole+1)/2)) (.branch 16 (.leaf n.initialSource) (.leaf n.leading))) (.branch 19 (.branch 18 (.leaf n.middle) (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))) (.branch 20 (.leaf n.polarOrder) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))))) (.branch 25 (.branch 23 (.branch 22 (.leaf n.secondCoefficient) (.leaf n.secondDenominator)) (.branch 24 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 27 (.branch 26 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 28 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f16,f17⟩⟩,⟨⟨f18,f19⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f22,f23⟩,⟨f24,f25⟩⟩,⟨⟨f26,il⟩,⟨j5,iK⟩⟩⟩⟩⟩,⟨⟨⟨⟨iO,⟨iu,iT⟩⟩,⟨⟨ip,iV⟩,⟨iX,iL⟩⟩⟩,⟨⟨⟨io,iR⟩,⟨iJ,ja⟩⟩,⟨⟨iN,iP⟩,⟨j6,j8⟩⟩⟩⟩,⟨⟨⟨iU,⟨iy,iY⟩⟩,⟨⟨i_,iz⟩,⟨iM,iZ⟩⟩⟩,⟨⟨⟨j7,im⟩,⟨j3,iW⟩⟩,⟨⟨iQ,iI⟩,⟨iS,j9⟩⟩⟩⟩⟩⟩
end Sm741exception
namespace Sm741exterior
open ugQ
private def tbl:=a8 36 (a8 18 (a8 9 (a8 4 (a8 2 fu (a8 3 b9 (ab (a9 nPj)))) (a8 6 (a8 5 aY nPv) (a8 7 nP9 (a8 8 ci (ab (ai aQ bl)))))) (a8 13 (a8 11 (a8 10 (ab (ai (a9 nPR) aX)) (ab cj)) (a8 12 aS bI)) (a8 15 (a8 14 bJ (ab (a9 (a7 (a7 nPc aK) nPW)))) (a8 16 (ab (a9 (a7 (a7 nPO nP5) nPd))) (a8 17 bO (ab (a9 (a7 nPV nPD)))))))) (a8 27 (a8 22 (a8 20 (a8 19 (ab (ai (a9 (a7 (a7 nPL nPn) nPW)) (a9 (a7 (a7 (a7 nPL (aj (-2) 9)) nPQ) nPW)))) (ab (a9 (a7 (a7 (a7 nPb nPh) nPs) nPk)))) (a8 21 dP bK)) (a8 24 (a8 23 (ab (a9 (a7 (a7 (a7 nPc nPr) nPs) nPl))) (ab (a9 (a7 (a7 (a7 nPX nPY) nP1) nPq)))) (a8 25 (ab (a9 (a7 (a7 cB nPh) nPH))) (a8 26 nPz (ab (a9 (a7 (a7 b7 nPG) nPm))))))) (a8 31 (a8 29 (a8 28 (ab es) (ab (a9 (a7 bP nPP)))) (a8 30 (ab (a9 (a7 dH nP0))) (ab (ai aZ (ai (a9 (a7 (aj (-4) 5) nPG)) (ai (a9 (a7 (a7 (aj (-2) 5) nPG) nPi)) (a9 (a7 (a7 (a7 (aj (-4) 5) (ak 6)) (aj (-4) 9)) (aj (4) 21))))))))) (a8 33 (a8 32 hJ hK) (a8 34 (ab (a9 (a7 (a7 nP4 nPh) nPH))) (a8 35 eB (ab (a9 (a7 (a7 (a7 (a7 (a7 hU bW) (aj (-418) 9)) (aj (-764) 12)) (aj (418) 21)) (aj (-982) 25)))))))))) (a8 54 (a8 45 (a8 40 (a8 38 (a8 37 aA aD) (a8 39 (ab (a9 (a7 gz nPd))) (ab (ai aM (a9 (a7 gD nPW)))))) (a8 42 (a8 41 aJ (ab (ai (a9 nPK) (a9 (a7 (a7 aP nPK) nPd))))) (a8 43 aU (a8 44 aB (ab (a9 hN)))))) (a8 49 (a8 47 (a8 46 aF aC) (a8 48 (ab (ai aw aX)) (ab dU))) (a8 51 (a8 50 (ab bQ) (ab hE)) (a8 52 aW (a8 53 (ab bD) (ab (ai (a9 (a7 nPC nPr)) (a9 (a7 nPB nPY))))))))) (a8 63 (a8 58 (a8 56 (a8 55 aN (ab (ai (a9 (a7 nPF nPL)) (a9 (a7 nPa nPI))))) (a8 57 (ab (ai (a9 (a7 nPM nPy)) (a9 (a7 nPf nPS)))) (ab dW))) (a8 60 (a8 59 (ab (ai (a9 dM) (a9 (a7 nPC nPo)))) (ab (ai (a9 (a7 nPB nPd)) (a9 (a7 nPC nPW))))) (a8 61 (ab (ai (a9 (a7 (am 5) nPK)) (a9 (a7 (ao (am 6)) nPV)))) (a8 62 (ab dL) (ab bM))))) (a8 68 (a8 65 (a8 64 nP7 (ab (ai (a9 (a7 nPM (ak 1))) (a9 (a7 nPf nPb))))) (a8 66 (ab (ai (a9 (a7 nPf nP1)) (a9 (a7 nPM nPh)))) (a8 67 (ab (ai (a9 (a7 nPM nPu)) (a9 (a7 nPf nP0)))) (ab bF)))) (a8 70 (a8 69 (ab (ai (a9 (a7 (am 7) nPy)) (a9 (a7 (ao (am 8)) nPS)))) (ab (ai (a9 (a7 nPB nPE)) (a9 (a7 nPC nPT))))) (a8 71 (ab (ai (a9 (a7 (am 4) nPd)) (a9 (a7 c9 nPW)))) (a8 72 (ab (ai (a9 (a7 (am 11) nPK)) (a9 (a7 (ao (am 12)) nPV)))) (ab (ai (a9 (a7 nPF (ak 1))) (a9 (a7 nPa nPb))))))))))
private def cg:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 7 1 2
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (WD 41 (cg (n75 ["$$OliLK_7ocO[n?LgS","XiqJLV5nNHC@J0A*.)","7Emv}T<X'A$/J9YC''","4bL'^Hbc&yS6M5_DQQ","ZQP8o,3B'S.`B9j_pB","w.V<5PmW7t|]x\\Kf>d","U2`0b?X?wpPA_j[yz#"])) (WD 45 (WS 13 3 0x41690ac800) (WD 30 (cg (n75 ["A$Xtq6)@?je.>f<yJL_","(~u&MVkt|W~):['%zE#","J]/'PQga?&%wQC9dCk]","52>,n9.O/_K71Jl`o8g","{8`NZI.@:%7;^x$"])) (WD 30 (cg (n75 ["$aV)bOOXgE:S9VwW/QNZ","4v_Ofk#03X@qg&%e~M%)","F<n&%6cbTNp6Iki25?:M","Vy^3sWAm@twmxe~#=KI8","T|}2FX[G@Rhk)<Bfa<`O","LBAif#*Plg'oS\\;tPLt;","p]ioIRWy[B{%]Dg4b0Ci","i/.|l||k%e$ek5b)S6^S","MWR@wvbH@WU<d7_=\\3J(","G+=R&#e&'?)kl{(wG&K0","TW=UjyA%~+#v>g|~Rfug","y;~~=s#)w:>BJNiAlFJo","eiE:8dxzCgl=;:AXYiYQ","XoAms'ByJiOFD3|L,2Xk",">\\#MosOeb$gYS8pr>)"])) (WD 46 (WS 14 3 0x205c2160808) (WD 49 (WD 30 (cg (n75 ["&&&=t.;1`[.pnJ&+I%>Y",".3T`.xkAq<n+&w8KYggv","6jcFtcae='L$mSvE5+``","xg.6.')dE=2FFzc(7h0/","=Zd\\oJFg`8kV^kUiu%s+","#D4YCQEy&sVs$S(QMREe","(or'ffBRB~HbvtHe4b.)","fX^3*0E|B^qoW07<$/rQ","rf9TG5%d(#'?YAI#K=6^","CNKF;%6GeMUTK8w`QB;'","=m{:>/e:K`jB.)Tg%c?U",",u_Up{TSnud.@'|_0oGT","/_`B\\z(TyxJ:[YhbZ;U'","s4pnw\\~MjF|SF<kpg&Z4","1vjgTw_c.wEymL7@}l*N","]ZDv]<`EeanB2dTW%bv.","_.{0mWHf}KE(QfPY;xL`","N)&w^_$Fc{=z4W$~y.(a","f??lmfB{]U7u]bjfIha5","2<YN;cdbu%6244K+#):d","ZJGR2c\\{NJTVIzh`/2je","t>h13vd=DS'.I?Z<O7di","hc$<F:0qGh7C|75bt}W3","4Od>Sk5kgF5mQ8jd,|N(","12&FNKGSrx8V'v/m#A>9",".M\\ttAmQqp9Z'WHsNNXI","p&v:{?6xXz8Jk&f[YIEI","0.hQ*u&<0}K>D;VAUr\\w","#m.lBt\\BJkL6Ez\\8VILD","`ROw2hqH|BYk'_>;}.:V","x[a5(Up4}kO~kkUw8,A%",":j1bc@tn|*'*.8"])) (cg (n75 ["&4fw0vut$\\?,[8v;og3D","yS9Ifm:6jh6jh`uIE#Ft",",~'/K{R7XKVhI1'rjeo*","5lkwh7JzJdZx:4>#0yEl","c@$#8$B:>nhMB`ANRyZ%","ne]L.;^{^F&rY9rBTI=z","CMmaMQp4QO@KY8nmXq@a","+NsjdKmpU5cOG.SZBB\\m","j@3;EuJFX2\\^BPEu>Y*<","b?,$O(NMG=T_PW2Jlr{\\","cW1XWJb)J>y~Z`b~X3H&","zJMWLQ$>eZD3cG}1S]2i","pa];5f[zKl}`Q%<9tC']","%%r5#pu@ZottJ{ojj=cF","Fkf>5z.bD\\~i5#:tzR??","pwuo5$.=.%gcuV>?u&g>","/CW,;E_W/R=jKVGBp(iM","(p[Y@<kvb)~YPjdq%;Iu","izj#6.>)&55jPCi)g>*`","r$A2;,^#8AS3|Y^:xY_m","vK$cU~`C#E3v5T\\k4t>H","|NZvTfOX=>Ra:S5d*Mum","Aq}#H|[@3_gdTl.s?>4W","dMcQB*Mr*y75y@;SNI;^","M~b{S:IXXmYt}mDS&NsB","H'W*f^>5{_zjob>B(6D.","Z*\\d4~6(,LeIv_(q7mb?","1fX>B}F[I#avh$Y3C3}N","auEaV7(|UF.A|SsdzKTL","q{X~el~wmB/y7[HVaGmA","Q$?J\\X1kkl%SNfb@ap*\\","[pK<{h89ni8uC,oe.\\ve","WK47r(jWjv?)KDkB<kS`","YbXM8UBogJ:mrqW..b,K","pC@i^]ETz^dLVTy2Q);]","G&F{h,[uZV]@:8,=2p=N","~1Yd{4MK,9\\71VIW1`#r","]sryS*_<7:zGEB4wkxu2","5E?tz.2/KT[JE=(g}Jb@","veiE:Ya=X{9bC<~P+0f}","ImK/^+7gNq6?sIl)WI/o","lTSEAZ,\\PK.:]FenG2BC","[gjAOX]qN{,rY,p=wiRa","xw/}`}9Nu}uNvB&&p~\\0","`k><HSGdKhCx55u[F4h.",";+Won<86=98=^nY`J;qh","k[x|f=`BMlO[UcVun2x]","O=([NgR)QK.7iqTUx,6X","6tK<Qs;%'`2q%gQkEr=7","I_GZ4Dlw*((NI{pnDg.5","*5Z`s]l{MfW]mmvrFx0w","$}`QXO?#>m$/D+:+k],S","x|An{^u`FAXOK[9W^f%'","T\\NB_(6dKQ_Aw#A'[ww)","t65HWy?',Abbo.k8Z?3u","uyyVeNC<[194,lQ%cN9G","*Fzu,,cMXWZ)dIhpwUCo","PRpCv(]D2s&`E#8[42eC","H:\\_wU(wS\\Uz8:m&X'c%","cUs>MVR`&_d*2oR;8DHi","ToQ]3#j2h$d~&rMR^.:P","*RdzV6hA7jYJ[M/M;t~m","G{,zvb,y,=VIwz6lirK)","B(7$71#Cx]J/=sQf=K@{","_'oam48Dtg1G**G:^BV,","8X#[d.N8^}r%&Kp~c\\:N","){#Iafz]X~`bGJG5Ly{#","DfI3+@\\r<[`3qA^reoIl","Nq:>w?%B0y}d$3O~F9]W","u~Kz5UZh)(^+|cV?xoBw","2N()1g09f&\\B=P"]))) (cg (n75 ["5:r1N)Nzp1`Swus;8:|E","'3$pDWZ>RB(fgXeR0Y2,","mX>3,A(EfnUyi/'U\\;u,","D[&#S(3~M,I\\%9P2#\\9C","8zYsdkH*1Q(l']D#Vr0*","\\Pf%wfbkjrixuVGP3TI@",").kY9xh/)cTzoDOe<8C4","mBa<&?o,u3PdfOp9CgNO","~RE;Z+byyo{wjrz;JRme","V*7JS%%nl+[.,~Fa1&J>","+RFs4'LebT1\\Y$F+(Z,U","rwo0N_iAA+SA/1poQ~9x","69'{El[aSQ^.S4Ur#rcU",":)7iLX&j(P*zz}#YqtwP","92cG33@Yfv8,R~WP.@>n","sqh5jPw9u{w:NWw4Z|ZP","$_iw/a}DLoST2*9Mw[zp","iSH1i;kd\\a.oB<R%rwJ}","\\@EKA]n^ZxJ^f*>MR]v)","9)TlxrZu7x)Sh~F5=W2h","bv?TZuKWPh9#PA\\cR#.s","1'04Fyx>OwlKg9^b:h7Q",":9_HuB,3QJk#ysgm8A#e","*@#PH#@9%_SAMl]5~3a{","icyf4/(.`e'ss#x\\9&/<","fqiCwIv}c,Tav6/jiXKV",">EtBId(?\\2M@\\#o(N/'B","5b4}H3.)>Pw>>rbZK4+@","Y~qay]*aG;Vo(^.eSk~[","QZ4XDBL(2X>K~?}0$5/j","=7Clr3nI#2:FnW?$?Jxm","+PmP8Lo%@E42#?l7j6NP","Fyv}p[)FHV8~JHL,F6.j",":rBU#7`K^:M)Rm@EC+2h","Lf?A1:%4rLh(x0t3+0|9","#oz0)zh&<`eM5Dopn8&G","q*(5qp^Q^uLD?XkI1OBx","2uVa=mb:,I.KF50w%S'C","%8?pyNj5J5]\\f#D=[WrU",".Qr~VZ7)?U'}gquvQWse","@\\'eUo:]\\|jU5?uj](PS",";k[Z[BpSJC;Gxj=CTxAw","cLIH].yW]Ouw%\\?,*a6@","FVMcaK;LQ\\f@4H7\\bj_O","OfKZYmQ,N/U/<f%AG7Vv","j:h@1P:rdh}~zN\\9ZO?E",",3Q&=Y@v:GXG>L]~]y&#","NGWzSj:wtL?<O9Zjy=2;","4}se4|c0TI}],o?AAh5u","LXtw%A*,DdzPp*H=(R^5","}[8\\b3$A/PB&8h0\\)P[p","'kCshhK,uMVJ+yc_2@:8","Y6{+PTrTB(:=I)1i*I7@","tcPtB~2@7kuxPcnuo0+y","I,4:1C,5o)*ni$ZGYRP;","0#Rp[sK*J)7G&e)SNI[\\","|_3|*>~IwdqG)?ht=imx",".iP>LR?m>tb37AJPjLZO","l3zB7e=dwkrMvSUWjQ&p","i=0TAum;m=kkWU:1=Qn=","l1M?6Wg5+X&b}n>3B=F&","0XDyg\\k@7dL7_ew<i]_t","@#(Hc\\#HZW6AT'.eh5&_","8tFc8WgsXu.GF,lW0?jT","Y}^dvX:x`xu$8"]))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exterior n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0\/((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)/\(n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0/\5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*0+21*0:=by
 by_contra! bad
 have f0:0<=n.leading:=by
  have aux:=pr.leading_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f1:0<=n.middle:=by
  have aux:=pr.middle_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f2:0<=n.firstCoefficient:=by
  have aux:=pr.uiX;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f3:0<=n.firstNumerator:=by
  have aux:=pr.first_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f4:0<=n.secondNumerator:=by
  have aux:=pr.second_numerator_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f5:0<=n.crossOrder:=by
  have aux:=pr.cross_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f6:0<=n.crossPolynomial:=by
  have aux:=pr.cross_polynomial_nonneg;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f7:0<=(-n.effectivePole)+(2)*n.wronskianOrder:=by
  have aux:=pr.effective_pole_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f8:(0<=(-n.initialSource)\/0<=1+(-n.initialSource)):=by
  have aux:=pr.first_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f9:(0<=n.finalSource\/0<=(-1)+n.finalSource):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f10:(0<=(-n.finalSource)\/0<=1+(-n.finalSource)):=by
  have aux:=pr.second_source_simple;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f11:0<=(2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle):=by
  have aux:=pr.first_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f12:0<=(-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f13:0<=n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by
  have aux:=pr.second_factor;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f14:0<=(-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder:=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f15:0<=n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by
  have aux:=pr.wronskian;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f16:0<=n.determinant+(-2)*((n.effectivePole+1)/2):=by
  have aux:=pr.determinant_lower;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f17:0<=(max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss):=by
  have aux:=pr.shift_cap;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f18:(0<=(-n.effectivePole)+(-((n.effectivePole+1)/2))+n.wronskianOrder\/0<=(-n.effectivePole)+(-2)*n.firstDirection+(-n.leading)+n.wronskianOrder):=by
  have aux:=pr.polar_exact;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f19:0<=n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2):=by
  have aux:=pr.middle_plane;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f20:0<=n.crossOrder+(-2)*n.crossPolynomial+(-n.secondCoefficient):=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f21:0<=(-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by
  have aux:=pr.umD;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f22:0<=(-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by
  have aux:=pr.w_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f23:0<=(-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f24:0<=n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by
  have aux:=pr.phi_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f25:0<=(-n.determinant)+(2)*n.determinantRoot:=by
  have aux:=pr.det_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have f26:0<=(2)*n.firstDirection+n.leading+(-n.polarOrder):=by
  have aux:=pr.polar_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have il:(0<=(-n.determinantRoot)+n.polarOrder\/0<=n.polarOrder+(-n.shiftedRoot)):=by
  have aux:=pr.polar_triangle;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have jk:0<=n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss:=by
  have aux:=pr.loss;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iO:0<=(-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by
  have aux:=pr.D_eq;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iS:(0<=(-n.effectivePole)\/(0<=(-4)*n.effectivePole+n.leading\/(0<=(-2)*n.effectivePole+n.leading+(-n.middle)\/0<=(-4)*n.effectivePole+(-n.finalSource)+(-4)*n.firstDirection+(4)*n.secondNumerator))):=by
  have aux:=pr.quartic_first;clear*-aux;try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole] at aux
  omega
 have iu:0<=(-2)*(n.secondNumerator/2)+n.secondNumerator:=by
  clear*-dg;omega
 have iZ:0<=(2)*(n.secondNumerator/2)+(-n.secondNumerator):=by
  clear*-dg;omega
 have ip:0<=(2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator):=by
  clear*-sr;omega
 have j5:0<=n.finalSource+(2)*n.terminalDenominator:=by
  clear*-rn;omega
 have j8:0<=(-1)+(-108)*(n.leading/2)+(-154)*n.determinantRoot+(-254)*n.finalSource+(-418)*n.firstDirection+(-764)*(n.secondNumerator/4)+(418)*n.secondNumerator+(-982)*n.terminalDenominator:=by
  clear*-bad;omega
 have iP:0<=(-n.effectivePole)+(2)*((n.effectivePole+1)/2):=by
  clear * -;omega
 have io:0<=(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)):=by
  clear * -;omega
 have iW:0<=((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+(-n.wronskianOrder):=by
  clear * -;omega
 have iN:(0<=(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))\/0<=(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))+n.wronskianOrder):=by
  clear * -;omega
 have jw:0<=(max 0 (2*n.effectivePole-n.wronskianOrder)):=by
  clear * -;omega
 have iR:(0<=(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)):=by
  clear * -;omega
 have iU:0<=1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)):=by
  clear * -;omega
 have jo:0<=1+(2)*(n.leading/2)+(-n.leading):=by
  clear * -;omega
 have jt:0<=3+(4)*(n.secondNumerator/4)+(-n.secondNumerator):=by
  clear * -;omega
 have j3:(0<=(-1)+(-(n.leading/2))\/0<=(n.leading/2)):=by
  clear * -;omega
 have iz:(0<=(-1)+(-(n.secondNumerator/4))\/0<=(n.secondNumerator/4)):=by
  clear * -;omega
 have j9:(0<=(-n.finalSource)\/0<=(-1)+n.finalSource):=by
  clear * -;omega
 have jg:(0<=(-1)+(-n.secondCoefficient)\/0<=n.secondCoefficient):=by
  clear * -;omega
 have iI:(0<=1+(-(n.secondNumerator/2))\/0<=(-2)+(n.secondNumerator/2)):=by
  clear * -;omega
 have iQ:(0<=(-n.wronskianOrder)\/0<=(-1)+n.wronskianOrder):=by
  clear * -;omega
 have jc:(0<=(-n.crossOrder)\/0<=(-1)+n.crossOrder):=by
  clear * -;omega
 have jp:(0<=(-1)+(-n.polarOrder)\/0<=n.polarOrder):=by
  clear * -;omega
 have im:(0<=(-2)+(-n.firstCompanion)\/0<=1+n.firstCompanion):=by
  clear * -;omega
 have ji:(0<=(-(n.secondNumerator/2))\/0<=(-1)+(n.secondNumerator/2)):=by
  clear * -;omega
 have j6:(0<=3+(-n.effectivePole)\/0<=(-4)+n.effectivePole):=by
  clear * -;omega
 have iV:(0<=2+(-n.determinant)\/0<=(-3)+n.determinant):=by
  clear * -;omega
 have iM:(0<=1+(-n.determinantRoot)\/0<=(-2)+n.determinantRoot):=by
  clear * -;omega
 have iX:(0<=1+(-((n.effectivePole+1)/2))\/0<=(-2)+((n.effectivePole+1)/2)):=by
  clear * -;omega
 have ju:(0<=1+(-n.wronskianOrder)\/0<=(-2)+n.wronskianOrder):=by
  clear * -;omega
 have jr:(0<=5+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(-6)+(max 0 (2*n.effectivePole-n.wronskianOrder))):=by
  clear * -;omega
 have je:(0<=(-3)+(-n.firstCompanion)\/0<=2+n.firstCompanion):=by
  clear * -;omega
 have iy:(0<=(-n.secondCoefficient)\/0<=(-1)+n.secondCoefficient):=by
  clear * -;omega
 have iK:(0<=(-(n.secondNumerator/4))\/0<=(-1)+(n.secondNumerator/4)):=by
  clear * -;omega
 have jm:(0<=2+(-n.crossOrder)\/0<=(-3)+n.crossOrder):=by
  clear * -;omega
 have iJ:(0<=(-3)+(-n.firstDirection)\/0<=2+n.firstDirection):=by
  clear * -;omega
 have j7:(0<=2+(-n.terminalDenominator)\/0<=(-3)+n.terminalDenominator):=by
  clear * -;omega
 have ja:(0<=(-(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))\/0<=(-1)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)):=by
  clear * -;omega
 have iL:(0<=7+(-n.determinant)\/0<=(-8)+n.determinant):=by
  clear * -;omega
 have iT:(0<=1+(-n.secondCoefficient)\/0<=(-2)+n.secondCoefficient):=by
  clear * -;omega
 have iY:(0<=4+(-n.wronskianOrder)\/0<=(-5)+n.wronskianOrder):=by
  clear * -;omega
 have jl:(0<=11+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))\/0<=(-12)+(max 0 (2*n.effectivePole-n.wronskianOrder))):=by
  clear * -;omega
 have i_:(0<=3+(-n.crossOrder)\/0<=(-4)+n.crossOrder):=by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 12 (.leaf (n.secondNumerator/2)) (.leaf (n.secondNumerator/4)))))) (.branch 20 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 18 (.branch 17 (.leaf n.middle) (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))) (.branch 19 (.leaf n.polarOrder) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))))) (.branch 23 (.branch 21 (.leaf n.secondCoefficient) (.branch 22 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 25 (.branch 24 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 26 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨il,jk⟩,⟨iO,iS⟩⟩,⟨⟨iu,iZ⟩,⟨ip,⟨j5,j8⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨iP,io⟩,⟨iW,iN⟩⟩,⟨⟨jw,iR⟩,⟨iU,⟨jo,jt⟩⟩⟩⟩,⟨⟨⟨j3,iz⟩,⟨j9,jg⟩⟩,⟨⟨iI,iQ⟩,⟨jc,⟨jp,im⟩⟩⟩⟩⟩,⟨⟨⟨⟨ji,j6⟩,⟨iV,iM⟩⟩,⟨⟨iX,ju⟩,⟨jr,⟨je,iy⟩⟩⟩⟩,⟨⟨⟨iK,jm⟩,⟨iJ,⟨j7,ja⟩⟩⟩,⟨⟨iL,iT⟩,⟨iY,⟨jl,i_⟩⟩⟩⟩⟩⟩⟩
end Sm741exterior
end ProximityPrize.SubmissionBinaryLower.ubQ
