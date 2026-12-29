import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option Elab.async false
set_option linter.all false
private abbrev _zz4 {a b c d:Prop} (x:a) (y:b) (z:c) (w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.ugQ (pS pC)
private theorem _a (x : ℤ) : 0 <= (-1)+(-x) \/ 0 <= x := by omega
private theorem _b (x : ℤ) : 0 <= (-x) \/ 0 <= (-1)+x := by omega
private theorem _c (a b x : ℤ) (h : a + b = -1) : 0 <= a+(-x) \/ 0 <= b+x := by omega
private theorem _d (x : ℤ) : 0 <= 1+(2)*(x/2)+(-x) := by omega
private theorem _e (x : ℤ) : 0 <= (-2)*(x/2)+x := by omega
private theorem _f (x : ℤ) : 0 <= 3+(4)*(x/4)+(-x) := by omega
private theorem _g (x : ℤ) : 0 <= 1+x+(-2)*((x+1)/2) := by omega
private theorem _h (x : ℤ) : 0 <= (-x)+(2)*((x+1)/2) := by omega
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Small74
open Lean (RArray)
open Int.Internal.Linear
private abbrev f {α : Type} := @RArray.branch α
private abbrev j {α : Type} := @RArray.leaf α
private abbrev o := Expr.var
private abbrev p := Expr.num
private abbrev u := Expr.mulL
private abbrev d := Expr.add
private abbrev y := Expr.sub
private abbrev q := Expr.neg
private abbrev v := Formula.le
private abbrev s := Formula.lt
private abbrev k := Formula.alt
private abbrev r := Formula.both
private abbrev g := Formula.le (.num 0)
private abbrev w (e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private abbrev l (t:ℤ) (i:ℕ) := Expr.mulL t (.var i)
private abbrev m (i:ℕ) := Expr.neg (.var i)
private abbrev G:=o 15
private abbrev cx:=j (g G)
private abbrev A:=p 1
private abbrev ah:=o 16
private abbrev ab:=o 7
private abbrev dk:=j (g (d A ab))
private abbrev ay:=o 11
private abbrev a3:=j (g ay)
private abbrev dM:=f 2 (f 1 cx (j (g (d A ah)))) (f 3 dk a3)
private abbrev T:=o 23
private abbrev bI:=j (g T)
private abbrev ax:=o 9
private abbrev a0:=j (g ax)
private abbrev ae:=o 22
private abbrev a1:=j (g ae)
private abbrev am:=o 1
private abbrev aJ:=j (g am)
private abbrev az:=o 2
private abbrev aZ:=j (g az)
private abbrev J:=o 5
private abbrev bB:=j (g J)
private abbrev P:=m 5
private abbrev ck:=j (g (d P (l (2) 26)))
private abbrev K:=m 14
private abbrev bc:=g K
private abbrev br:=g (d A K)
private abbrev aS:=g (m 6)
private abbrev bx:=g (d A (m 6))
private abbrev b2:=k aS bx
private abbrev bl:=j (g (d (d (d (l (-2) 7) K) G) ah))
private abbrev S:=o 14
private abbrev U:=m 15
private abbrev av:=m 16
private abbrev bi:=j (g (d (d (d (l (2) 7) S) U) av))
private abbrev cg:=d (m 6) ab
private abbrev dB:=g (d cg (l (-2) 21))
private abbrev aa:=o 6
private abbrev ak:=m 7
private abbrev bM:=d aa ak
private abbrev cR:=g (d bM (l (2) 21))
private abbrev bu:=d ak (l (-2) 11)
private abbrev ai:=o 26
private abbrev dA:=j (g (d bu ai))
private abbrev bK:=d ab (l (2) 11)
private abbrev an:=m 26
private abbrev dZ:=j (g (d bK an))
private abbrev M:=p 2
private abbrev V:=o 3
private abbrev b4:=j (g (d (d M V) (l (-2) 13)))
private abbrev aq:=o 10
private abbrev aH:=m 11
private abbrev au:=o 17
private abbrev cH:=j (g (d (d (d (d A am) aq) aH) au))
private abbrev H:=m 21
private abbrev bd:=d (m 1) (l (2) 2)
private abbrev aD:=o 21
private abbrev cI:=j (g (d bd aD))
private abbrev cr:=d az aH
private abbrev L:=m 22
private abbrev aL:=m 9
private abbrev b1:=d az aL
private abbrev D:=m 23
private abbrev cQ:=k (g (d cr L)) (g (d b1 D))
private abbrev ac:=m 2
private abbrev ad:=o 8
private abbrev bD:=d (d ab ad) ay
private abbrev aK:=m 24
private abbrev aE:=m 8
private abbrev bU:=d (d ak aE) aH
private abbrev ar:=o 24
private abbrev aA:=m 10
private abbrev bY:=d (d ac ad) aA
private abbrev dt:=j (g (d bY T))
private abbrev bT:=d az aE
private abbrev b6:=d bT aq
private abbrev dl:=j (g (d b6 D))
private abbrev aF:=m 3
private abbrev aR:=l (2) 4
private abbrev aG:=j (g (d aF aR))
private abbrev a2:=l (-2) 10
private abbrev ag:=o 18
private abbrev bp:=j (g (d (d a2 U) ag))
private abbrev aO:=l (2) 10
private abbrev b5:=d aO G
private abbrev ao:=m 18
private abbrev bH:=j (g (d b5 ao))
private abbrev aj:=m 4
private abbrev bX:=g (d aj ag)
private abbrev dR:=k bX (g (d ag aK))
private abbrev aI:=o 25
private abbrev F:=m 20
private abbrev aw:=m 13
private abbrev dF:=d (d A aO) aw
private abbrev a5:=d A J
private abbrev dj:=d (d a5 aO) G
private abbrev z:=q A
private abbrev E:=p 3
private abbrev dO:=j (g (d aa (l (2) 25)))
private abbrev bG:=l (-88) 0
private abbrev cv:=l (-700) 10
private abbrev b7:=l (-1576) 12
private abbrev bV:=l (-300) 16
private abbrev bv:=j (g (d a5 (l (-2) 13)))
private abbrev aV:=j (g (d P (l (2) 13)))
private abbrev aC:=m 19
private abbrev a4:=g aC
private abbrev bW:=d z aw
private abbrev db:=d (d bW av) aC
private abbrev aN:=o 19
private abbrev bj:=j (g (d (d A (l (-2) 17)) aN))
private abbrev ba:=d A (l (2) 0)
private abbrev aX:=j (g (d ba U))
private abbrev c3:=j (g (d (l (-2) 12) T))
private abbrev ch:=d A (l (2) 12)
private abbrev aP:=m 12
private abbrev aT:=j (k (g (d z aP)) (g (o 12)))
private abbrev cl:=g (d z S)
private abbrev a7:=j (k (g aH) (g (d z ay)))
private abbrev bz:=k (g (d z ao)) (g ag)
private abbrev cw:=k (g (d z aA)) (g aq)
private abbrev B:=q M
private abbrev cA:=k (g (d A (m 0))) (g (d B (o 0)))
private abbrev dU:=k (g (d z aj)) (g (o 4))
private abbrev bJ:=k (g (d A aP)) (g (d B (o 12)))
private abbrev ca:=k (g (d A (m 1))) (g (d B am))
private abbrev dd:=g (d z (o 12))
private abbrev aQ:=j (k (g aP) dd)
private abbrev al:=q E
private abbrev aM:=m 17
private abbrev bF:=k (g aM) (g (d z au))
private abbrev bn:=j (k (g (m 1)) (g (d z am)))
private abbrev bq:=d A P
private abbrev ap:=o 13
private abbrev bZ:=g (d z ap)
private abbrev a6:=j (k (g aw) bZ)
private abbrev be:=g (d z aa)
private abbrev bk:=j (g aD)
private abbrev d4:=j (g (d P (l (2) 25)))
private abbrev ce:=k (r (g S) bc) (r cl br)
private abbrev bs:=k (r (g aa) aS) (r be bx)
private abbrev bO:=j (g (d cg (l (-2) 20)))
private abbrev bo:=j (g (d bM (l (2) 20)))
private abbrev d5:=j (g (d bu aI))
private abbrev aB:=m 25
private abbrev cO:=j (g (d bK aB))
private abbrev W:=o 20
private abbrev bN:=j (g (d bd W))
private abbrev cc:=k (g (d cr H)) (g (d b1 L))
private abbrev b8:=k (g (d (d ac ay) aD)) (g (d (d (d aL ay) aD) L))
private abbrev df:=j (g (d bD D))
private abbrev ct:=j (g (d bU T))
private abbrev cq:=j (g (d bY ae))
private abbrev ci:=j (g (d b6 L))
private abbrev co:=d ac F
private abbrev cm:=k (r (g ae) (g L)) (r (g aD) (g H))
private abbrev aU:=j (g aN)
private abbrev b9:=j (g (d ch L))
private abbrev aW:=j (k (g (d z (m 0))) (g (o 0)))
private abbrev bf:=g P
private abbrev cj:=d z J
private abbrev du:=j (k bf (g cj))
private abbrev bQ:=k (g aj) (g (d z (o 4)))
private abbrev bt:=k (g F) (g (d z W))
private abbrev c6:=k (g (d z av)) (g ah)
private abbrev bg:=j (k (g ac) (g (d z az)))
private abbrev cp:=k (g (d al aE)) (g (d M ad))
private abbrev bP:=k (g (m 0)) (g (d z (o 0)))
private abbrev dv:=j (k a4 (g (d z aN)))
private abbrev dY:=f 2 (f 1 aU (j (g ad))) (f 3 (j (g ag)) aJ)
private abbrev dc:=f 5 (j (g (o 4))) (j (k (r (g (o 12)) (g aP)) (r dd (g (d A aP)))))
private abbrev dh:=j (g (d (d (d (l (2) 6) (o 12)) aw) K))
private abbrev cB:=f 10 (f 9 (j (g (d (d J (m 6)) (l (2) 17)))) (j (g (d (d aa aO) L)))) (f 11 (j (k (g (d (d am aA) ao)) (g (d (d am aE) aC)))) (j (g (d (d (d (m 6) ak) aA) W))))
private abbrev bh:=l (2) 9
private abbrev d3:=f 14 (f 13 (j (g (d (d (d (m 1) ab) aL) aN))) (j (g (d ac (l (2) 3))))) (f 15 (j (g (d (d bh ap) U))) (j (k (g (d aF G)) (g (d G F)))))
private abbrev dE:=f 17 (j (g (d (d (m 1) aM) aD))) (j (g (d (d (d az ax) av) aC)))
private abbrev c5:=k (g (d (d (d J (l (4) 9)) ap) (l (-4) 19))) (k (g (d (d (d (d z (l (4) 4)) J) (l (4) 9)) (l (-4) 19))) (g (d (d (d (d (d aR J) (l (4) 9)) ap) K) (l (-4) 19))))
private abbrev b3:=d A aw
private abbrev cf:=d B S
private abbrev dw:=d (d (d (q (p 18)) J) ap) (l (4) 16)
private abbrev af:=q (p 4)
private abbrev dT:=d (d af aj) (l (2) 22)
private abbrev dy:=j (g (d ba aw))
private abbrev cW:=k (g (d z aH)) (g ay)
private abbrev cF:=f 1 cx (j (g ah))
private abbrev bm:=j (g ab)
private abbrev cS:=f 2 cF (f 3 bm a3)
private abbrev bb:=g W
private abbrev cM:=g (d cg (l (-2) 18))
private abbrev dC:=g (d bM (l (2) 18))
private abbrev bE:=j (g (d V (l (-2) 13)))
private abbrev dV:=j (g (d aD L))
private abbrev cZ:=j (g (d bd ag))
private abbrev c7:=k (g (d cr aC)) (g (d b1 F))
private abbrev cP:=j (g (d bY W))
private abbrev cJ:=j (g (d b6 F))
private abbrev bC:=d ab (l (2) 8)
private abbrev dL:=j (g (d bC ae))
private abbrev c2:=d (d ac ao) ar
private abbrev cX:=k (g F) (r bx be)
private abbrev dI:=d (d (d (d (d z bG) (l (-101) 6)) cv) b7) bV
private abbrev a8:=l (2) 5
private abbrev cV:=f 7 aJ (f 8 aZ bB)
private abbrev dS:=f 10 (j (g (d P (l (2) 27)))) (j ce)
private abbrev aY:=o 27
private abbrev de:=j (g (d bu aY))
private abbrev c9:=j (g (d bK (m 27)))
private abbrev d1:=j (g (d T aK))
private abbrev c4:=k (g (d (d P aw) aY)) (r (g (d (d (d P a2) U) aY)) (g (d (d (d J aO) G) (m 27))))
private abbrev cU:=d (d am aq) aH
private abbrev dK:=j (g (d cU au))
private abbrev cb:=j (g (d (d am (l (-2) 2)) F))
private abbrev dJ:=j (g (d bU aI))
private abbrev dD:=k bX (g (d ag aB))
private abbrev dP:=j (g (d bC ar))
private abbrev cG:=j (g (d co ai))
private abbrev cu:=d z G
private abbrev dp:=d (d dI (l (700) 22)) (l (-1226) 26)
private abbrev d2:=d (d ap ah) aN
private abbrev cT:=j (g (d d2 (m 27)))
private abbrev c0:=d (d aw av) aC
private abbrev dm:=k a4 (g (d c0 aY))
private abbrev dX:=k (g D) (g (d (d a8 D) (m 27)))
private abbrev dq:=g (d (l (-2) 0) G)
private abbrev dn:=k (g ak) (g (d z ab))
private abbrev cd:=k (g (d z F)) bb
private abbrev cN:=k (g (d A ao)) (g (d B ag))
private abbrev ds:=k (g (d z aE)) (g ad)
private abbrev b0:=k (g (d A ak)) (g (d B ab))
private abbrev di:=k (g (d af aE)) (g (d E ad))
private abbrev cy:=k (g (d A aj)) (g (d B (o 4)))
private abbrev cK:=k (g (d M (m 0))) (g (d al (o 0)))
private abbrev dN:=k (g (d M D)) (g (d al T))
private abbrev cz:=d aR aq
private abbrev cE:=k (g an) (g (d z ai))
private abbrev cC:=k (g (d A aB)) (g (d B aI))
private abbrev bS:=k (g (d A aH)) (g (d B ay))
private abbrev cL:=j (g (d (l (-2) 11) aD))
private abbrev cY:=j (g (d (l (2) 11) H))
private abbrev a9:=l (-108) 0
private abbrev bw:=l (-154) 4
private abbrev bR:=l (-254) 6
private abbrev d0:=d (d E (l (4) 12)) H
private abbrev da:=g (d V (l (-2) 4))
private abbrev bL:=l (2) 15
private abbrev dr:=d (d a5 ad) K
private abbrev c8:=k (g aL) (g (d z ax))
private abbrev cn:=k (g bW) (g ap)
private abbrev cD:=k (g aA) (g (d z aq))
private abbrev dG:=k (g (d (p 6) aF)) (g (d (q (p 7)) V))
private abbrev dx:=g (d V (l (-2) 14))
private abbrev dz:=d (d z a9) bw
private abbrev c1:=g (d P (l (2) 14))
private abbrev dH:=k (g H) (g (d z aD))
private abbrev dW:=k (g ao) (g (d z ag))
private abbrev bA:=q (p 5)
private abbrev dQ:=k (g (d E aP)) (g (d af (o 12)))
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Small74
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Small74
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.ubQ
private theorem _q0 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.secondNumerator:=by have aux:=pr.second_numerator_nonneg;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q1 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.finalSource+(-n.firstCoefficient)+(2)*n.secondCoefficient:=by have aux:=pr.second_factor;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q2 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-n.determinant)+(2)*n.determinantRoot:=by have aux:=pr.det_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q3 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-n.crossPolynomial)+(-n.secondCoefficient)+n.terminalDenominator:=by have aux:=pr.D_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q4 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.firstCoefficient+(2)*n.firstNumerator+(-n.wronskianOrder):=by have aux:=pr.wronskian;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q5 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-n.crossPolynomial)+n.firstCompanion+(-n.firstDirection)+n.secondNumerator:=by have aux:=pr.phi_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q6 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.firstDenominator:=by have aux:=pr.first_denominator_nonneg;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q7 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.secondDenominator:=by have aux:=pr.second_denominator_nonneg;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q8 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.crossOrder:=by have aux:=pr.cross_nonneg;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q9 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.crossPolynomial:=by have aux:=pr.cross_polynomial_nonneg;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q10 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-n.crossOrder)+(2)*n.crossPolynomial+n.secondCoefficient:=by have aux:=pr.umD;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q11 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):(0 <= n.crossPolynomial+(-n.firstNumerator)+(-n.secondDenominator) \/ 0 <= n.crossPolynomial+(-n.firstDenominator)+(-n.secondNumerator)):=by have aux:=pr.cross_low;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q12 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-n.effectivePole)+(2)*n.wronskianOrder:=by have aux:=pr.effective_pole_cap;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q13 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-n.firstCoefficient)+(-n.firstCompanion)+(-n.firstNumerator)+n.shiftedRoot:=by have aux:=pr.w_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q14 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.crossPolynomial+(-n.firstCompanion)+n.firstDirection+(-n.secondNumerator):=by have aux:=pr.phi_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q15 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (2)*n.firstDirection+n.leading+(-n.polarOrder):=by have aux:=pr.polar_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q16 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):(0 <= (-n.determinantRoot)+n.polarOrder \/ 0 <= n.polarOrder+(-n.shiftedRoot)):=by have aux:=pr.polar_triangle;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q17 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.leading:=by have aux:=pr.leading_nonneg;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q18 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.firstNumerator:=by have aux:=pr.first_numerator_nonneg;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q19 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (2)*n.firstCoefficient+n.initialSource+(-n.leading)+(-n.middle):=by have aux:=pr.first_factor;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q20 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-n.finalSource)+n.firstCoefficient+(-2)*n.secondCoefficient:=by have aux:=pr.second_factor;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q21 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-n.firstCoefficient)+(-2)*n.firstNumerator+n.wronskianOrder:=by have aux:=pr.wronskian;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q22 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.effectivePole:=by have aux:=pr.effective_pole_nonneg;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q23 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-2)*n.firstCoefficient+(-n.initialSource)+n.leading+n.middle:=by have aux:=pr.first_factor;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q24 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):((0 <= n.initialSource /\ 0 <= (-n.initialSource)) \/ (0 <= (-1)+n.initialSource /\ 0 <= 1+(-n.initialSource))):=by have aux:=pr.first_source_simple;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q25 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= (-2)*n.firstDirection+(-n.leading)+n.polarOrder:=by have aux:=pr.polar_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q26 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.determinant+n.firstDirection+(-n.resultantDirection)+(-n.secondNumerator):=by have aux:=pr.S_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q27 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.firstCoefficient+(2)*n.firstCompanion+n.shiftedLoss:=by have aux:=pr.loss;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q28 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.firstCoefficient+n.firstCompanion+n.firstNumerator+(-n.shiftedRoot):=by have aux:=pr.w_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q29 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):((0 <= n.finalSource /\ 0 <= (-n.finalSource)) \/ (0 <= (-1)+n.finalSource /\ 0 <= 1+(-n.finalSource))):=by have aux:=pr.second_source_simple;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q30 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):(0 <= (-n.finalSource) \/ 0 <= 1+(-n.finalSource)):=by have aux:=pr.second_source_simple;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q31 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.crossOrder+(-2)*n.crossPolynomial+(-n.secondCoefficient):=by have aux:=pr.umD;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q32 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):(0 <= (-n.crossPolynomial)+n.firstNumerator+n.secondDenominator \/ 0 <= (-n.firstDenominator)+n.firstNumerator+n.secondDenominator+(-n.secondNumerator)):=by have aux:=pr.cross_upper_first;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q33 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):(0 <= (-n.determinantRoot)+n.shiftedRoot \/ 0 <= (-n.polarOrder)+n.shiftedRoot):=by have aux:=pr.shift_triangle;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q34 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):((0 <= n.secondNumerator /\ 0 <= (-n.secondNumerator)) \/ (0 <= n.secondDenominator /\ 0 <= (-n.secondDenominator))):=by have aux:=pr.coprime_second;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q35 {n:TerminalPointNumbers} (pr:TerminalPointRows .zero n):0 <= 1+n.middle:=by have aux:=pr.middle_lower;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q36 {n:TerminalPointNumbers} (pr:TerminalPointRows .zero n):0 <= 1+n.firstCoefficient:=by have aux:=pr.uiX;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q37 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):(0 <= (-n.initialSource) \/ 0 <= 1+(-n.initialSource)):=by have aux:=pr.first_source_simple;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q38 {n:TerminalPointNumbers} (pr:TerminalPointRows .zero n):0 <= 2+n.determinant+(-2)*((n.effectivePole+1)/2):=by have aux:=pr.determinant_lower;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q39 {n:TerminalPointNumbers} (pr:TerminalPointRows .zero n):0 <= 1+n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2):=by have aux:=pr.middle_plane;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q40 {n:TerminalPointNumbers} (pr:TerminalPointRows .zero n):(0 <= 1+(2)*n.firstDirection+(-((n.effectivePole+1)/2))+n.leading \/ 0 <= 1+n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder)):=by have aux:=pr.polar_lower;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q41 {n:TerminalPointNumbers} (pr:TerminalPointRows .one n):0 <= 1+n.firstCoefficient:=by have aux:=pr.uiX;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q42 {n:TerminalPointNumbers} (pr:TerminalPointRows .three n):(0 <= n.finalSource+(4)*n.firstDirection+n.leading+(-4)*n.secondNumerator \/ (0 <= (-1)+(4)*n.effectivePole+n.finalSource+(4)*n.firstDirection+(-4)*n.secondNumerator \/ 0 <= (2)*n.effectivePole+n.finalSource+(4)*n.firstDirection+n.leading+(-n.middle)+(-4)*n.secondNumerator)):=by have aux:=pr.quartic_limit;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q43 {n:TerminalPointNumbers} (pr:TerminalPointRows .high n):0 <= n.firstCoefficient:=by have aux:=pr.uiX;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q44 {n:TerminalPointNumbers} (pr:TerminalPointRows .high n):0 <= n.determinant+(-2)*((n.effectivePole+1)/2):=by have aux:=pr.determinant_lower;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q45 {n:TerminalPointNumbers} (pr:TerminalPointRows .high n):0 <= (max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss):=by have aux:=pr.shift_cap;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q46 {n:TerminalPointNumbers} (pr:TerminalPointRows .exception n):0 <= n.middle:=by have aux:=pr.middle_lower;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q47 {n:TerminalPointNumbers} (pr:TerminalPointRows .exception n):0 <= n.firstCoefficient:=by have aux:=pr.uiX;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q48 {n:TerminalPointNumbers} (pr:TerminalPointRows .exception n):0 <= n.determinant+(-2)*((n.effectivePole+1)/2):=by have aux:=pr.determinant_lower;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q49 {n:TerminalPointNumbers} (pr:TerminalPointRows .exception n):0 <= (max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss):=by have aux:=pr.shift_cap;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q50 {n:TerminalPointNumbers} (pr:TerminalPointRows .exception n):0 <= n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2):=by have aux:=pr.middle_plane;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q51 {n:TerminalPointNumbers} (pr:TerminalPointRows .exterior n):0 <= n.middle:=by have aux:=pr.middle_lower;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q52 {n:TerminalPointNumbers} (pr:TerminalPointRows .exterior n):0 <= n.firstCoefficient:=by have aux:=pr.uiX;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q53 {n:TerminalPointNumbers} (pr:TerminalPointRows .exterior n):0 <= n.determinant+(-2)*((n.effectivePole+1)/2):=by have aux:=pr.determinant_lower;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q54 {n:TerminalPointNumbers} (pr:TerminalPointRows .exterior n):0 <= (max 0 (2*n.effectivePole-n.wronskianOrder))+(-n.shiftedLoss):=by have aux:=pr.shift_cap;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q55 {n:TerminalPointNumbers} (pr:TerminalPointRows .exterior n):0 <= n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2):=by have aux:=pr.middle_plane;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q56 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.crossPolynomial+n.secondCoefficient+(-n.terminalDenominator):=by have aux:=pr.D_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
private theorem _q57 {k:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows k n):0 <= n.determinant+(-2)*n.determinantRoot:=by have aux:=pr.det_eq;clear * - aux;(try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux);omega
namespace Sm740zero
open ugQ
private def tbl:=(f 34 (f 17 (f 8 (f 4 dM (f 6 (f 5 bI a0) (f 7 a1 aJ))) (f 12 (f 10 (f 9 aZ bB) (f 11 ck (j (k bc br)))) (f 14 (f 13 (j b2) bl) (f 15 bi (f 16 (j dB) (j cR)))))) (f 25 (f 21 (f 19 (f 18 dA dZ) (f 20 b4 cH)) (f 23 (f 22 (j (g (d (d am (l (-2) 2)) H))) cI) (f 24 (j cQ) (j (k (g (d (d ac ay) ae)) (g (d (d (d aL ay) ae) D))))))) (f 29 (f 27 (f 26 (j (g (d bD aK))) (j (g (d bU ar)))) (f 28 dt dl)) (f 31 (f 30 aG bp) (f 32 bH (f 33 (j dR) (j (k (g (d aj ar)) (g (d ao ar)))))))))) (f 51 (f 42 (f 38 (f 36 (f 35 (j (g (d (d ac H) aI))) (j (g (d (d (d V aq) F) D)))) (f 37 (j (k (g D) (g L))) (j (k (g (d dF G)) (g (d dj an)))))) (f 40 (f 39 (j (k (g (d z ay)) (g S))) (j (k (g (d z T)) aS))) (f 41 (j (g (d (d (d (p 11) aa) G) (l (4) 20)))) (j (g (d (d (d E aR) aq) D)))))) (f 46 (f 44 (f 43 dO (j (g (d A (o 4))))) (f 45 (j (g (d (d (d (d (d (d (d (q (p 1001)) bG) (l (-101) 6)) cv) b7) bV) (l (700) 23)) (l (-1226) 25)))) bv)) (f 48 (f 47 aV (j (k a4 (g (d db ai))))) (f 49 bj (f 50 aX c3))))) (f 59 (f 55 (f 53 (f 52 (j (g (d ch D))) aT) (f 54 (j (k bc cl)) a7)) (f 57 (f 56 (j bz) (j cw)) (f 58 (j cA) (j dU)))) (f 63 (f 61 (f 60 (j bJ) (j ca)) (f 62 aQ (j (k (g (d al aK)) (g (d M ar)))))) (f 65 (f 64 (j bF) bn) (f 66 (j (k (g bq) (g (d B J)))) (f 67 a6 (j (k aS be)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pS 33 (pS 12 (pC 20838 7 0x44245baf8817b21b7be769c5c0131954331334062f2aba40ae7635da845e14b18c1119aab11d05ec86490a9c76b005e6b34062e2d5e15e9c4ec110916eb98ccd5886502a9ac4f7dda9d0802cd018bd67d8473b13a8c6088cd5588e838b802f3922b340632dd4fdd772cc2cb7240376f4d23318fa19a031cd50056b30bb844245bae633354a0553589ef9d07170059a03172cfb08e7624b406697104cf0ba0c6586cd425eb11d04324854e0dda46fa19a031802f2d5847a712cd2e2099e1742e) (pS 37 (pC 20838 11 0x8808f558d39d0717005e72456680c73113ac432814fdd78acc2d863844eb10ad912e69d9a4a0be6a72a83df06398a00bb5886cc6e25718c48b79c4b9d0717005e73340639889d621940a7de1b3026c313ac4225cec98c669282f9a9caa0f7c18e62802f0d9812ba708808f558d39d0717005e72456680c73113a940a7eebc16616c31c22758856c89734ecd2505f3539541ef831cc5005dac43663712b8c638b48a70a00de712f541e73340639889d4a053ef5985b0c7089d6215b225cc63349417cd4e5507be0c73140176b10d98dc4ae9d009d0dd34f7a691be86680c73540152cc2bb5318914e140127579c4bd5079acd018aa9cc4e59859ced4c65863850049d2f612f541e6b34062aa73139661577434e223355623a0bd90c921538ed600bcd6680c5c5abc2bd38931822023d5676a7420093ac42bd90cbcd6680c73129c82cc2de7b48bd92290c616f38526164149d14bd9da9d208f0049d5a4131559e6b34062aa731190886cc2de70a4c2c861d276c802f01da9ce3195402389648acd15c031cc575dc9b30a69c4466aac4ed4e840179c52522b34062db952dd77acc2949802db95c3e576a738c6245bce25ea8334063989e9b30b3b818cb0ccd17b09776a740a4c0179d7cc18b6e54b989e1b3024a4888780cd1b713abe6a9710af6438764c655006398a00c536614d3e6a274aa710af6439588ecba6802f359a03172cec0fd0c4de7b48bd92290c614a4e8a5ece98e90478024ead2098aacf359a031553988c8443661584e34f9a89d2a9c42bd90e5623b2e9a00bcd6680c5cb3b03f431379c2930b3a42f60a6c2cce9b176a6697104cf0ba0d3888cd5588e838b802f38a4a456680c5b72a5baef5985b0ccd17b09734e741c5949802f3af98316dca97313c36604ae34e223355623a0bd90c92153837691be86680c600bcb5611e9c4ec6697104cf0ba0c6245bce25ce838b293005e7333062db952e62706cc0931961af3af612e741c5949802f39998316dca97313c36604af648b79ecc0975538850e1d9d24524c6550780ccc18e6280328d9edc9e5624a4e8a5ece98e904780379ed2098aacf3599ab8063988c84436616008397e2e98e698c27579f10af643354044333cc4a7201b30aae09d5e71a9c2f4bceae044129c42bd90e1d93180e6a83f174cccf3140d806cc2f2e179c2930b217b053616630d8ba716) (pS 52 (pC 20833 1 0x334b8826785) (pS 32 (pC 20838 9 0x34e223355623a0e2e00bce48acd018cb753f75dcb30a631c5a45385006f3897aa0f399a031cc52dd4fb9661674b7240374d3de9a46fa19a031cd50056b30b2def3920552f00a7b0b3b75862758844b9d9318cd2505f3539541ef831cc5005e1b3024c65863844e97b097aa0f019a03155398a00b56614d3aa9c42bd90c89caa011f313a6802f359a0317158593eaf682bad8dbcf6917b245218c2949d14bd9d31d208f0049d5a4131559e6b34062aa731190886cc2b09cbd829b0b30d39d008ebd90c896242a73314a07becd018c01714f6c5205790827c9e8de70a4c2ce91b3a2e34e223355623a0e2e0091d6a6bd9e716e940a7f48a456680c6ebccbabc4f97c923ad4d7b38b802f38b74a053fa44d3d8666825ea85f306398a51d5e15e5f612789ab8d3888cd5588e82f64324854e0dda46fa19a031802f2d5847a713b2f3ca0552f7dc5c0139c63122897aa0cd018e62706ce348e09bcf28154bdf717004e718c48ab604bd506680c7313c3671a470491d6a6bd9c5c0179c5ba5029fd22632c333412f542f9831cc528eaf0af2fb093c4d31822023d563a04eb10af6432cd2f9a9c940f7c18e628031598527437554da45ec26023d23c42872ab1d9320fa19a031cc50064b30bd365e70a4c2c860ba716) (pC 20838 10 0x34e223355623a0e2e00bce48acd018cb753f75dcb30a63122de712e741c5c0179ccd018e6296ea7da1b302673b508bc296318e2ec31c2802cd17b097aa0f3af9831cc52dd4fbd6615da845e14b2e31822023d5676a7420093ac42bd90cbcd6680c73129c82cc2949d14bd8d39d2aa0ed423c01274259e6b34062aa7314136616f3da45ec9148630b79c2930b2277408f6917b098aac69ce8219242a71dac0179acd018e62816af0af4e24a4e8a5eced4e9047802cd2d2098aacf36f9ab8063988c844366144413abceae310af6438ed4ec98c803541e6b3406398a0b30aae09d5e71a9c2f4e138d3aa9c42bd90c89caa011f313b5802f359a0317158593eaf682bad8dbce149859d2186c96f880908dd6a6bd8e116e53da454970a527454b7c40bd8e9047668486f92a943426eab3de76a0c73119081b40d985d9ba00cb7570f7dda9ce3195402389648acd018e62baef4d98534f6199a66abe6ae10e2d7ac47430c9211bb48df4031803159855eced6c340179d2dd4fe2043425cc65dbaa0ccc18e62806cc09293a295c2f63a463122cb77bf79ecc097aa0cd018e6280310d985293a297b3a63a411e00b34b48262ab3cdbe6ae018e6232110d985bce1498590bd829b0b3186c9cba00cb757069defbb539d540442456680c7315d7706cc2c0196eae1efbb539c63122de712f5419a031cc4e0d9859cae04458696f7a710a1c5aef7dda9d980269ea833406398a31b3db93cec4c0196eae17b3df76a73ac362043425cc65dbaa0ccc18e62886cc288827579d5c6215ec871d31d9319006a83cd6680c7314166155c13abce35385e8bd829b0b3364e5dc0a4cb7c40ed74540124237554ad279c11e91a1a137558d433406398a81b3f98ae7e2776a))))) (pS 32 (pC 20838 10 0x69ce1550cd428922bc0668ae018dd7802c5985318914e15e712f541e03345700c73140162cc2ce34e223355623a0e2e00bce48acd018cb753f75dcb30b2dd5c1a7240f7d9a031cd57a600a96617738b8032dd5c3df39c63122de712f5419a031cc4e0d98557179e5b920229c2ee9dc0c608808f558e838b802f3922b3406398a5ba9fbaef598596e4806ede9a46631f43340639aa00ad66177186697104cf0ba15c586780cd24f5f3c428716b9d931954018e62802f5985b0ccd25bdf35718850e2d73b2631efd5006398a00bd6615c5c0196eae1ef9ce319618902f612f5419a031bd398a01b30bbb8334b8826785d0631c5d863850057b097aa0f3ae233306398895ca053f059853069c4466aac47417b2199424814e0dda46fa19a03180302d5847a71379ed22f648a43185b48bd84c04794179d54e21439558ec98c7bce999a031cc503645b3dc0ae8626d22f613011e505e75538850e5563b2631ef3a66680c73140d916cf702ba18930c2f385261642f60a6c2cc9ccd2e2099e1746c5c22122dd734f9aa502a9ac4f7ce838b802cd018b967d8473b1269ec366a12f588e82199424814e0dda46fa19a03180302d5847a712b99a5c4133c2e8318916f38973a0e2e00bce6660c7314b753ed0d981361a5be2112e764c65e7539541efb3306398a00b836604ae318916f38973a0e2e00bce6660c7314b753ed0d981361a5be2112e764c65e7539541efb3306398a00b836604ae312def3920552f00a7b0bba716) (pS 52 (pC 20833 1 0x334b8826785) (pS 23 (pS 38 (pC 20838 14 0x58696f8844b9d9318cd2f9a9caa0f7c18e62802e0d98132dd5c3c019ec2d8667b7cd5c63e438b5cec98c940f7ea8031cc5005eb30ab9922e3eb3025e5021b7be769c5c0158ec2c7f3a463200cf06de5b952854aa0cee4f5f3c428644b58607398a65b3c1c57895fcdc7d1fe00cf02dd2854f6af3a4ceef9a1ab482602a556073988c84db524f97d109edf9bdb1f4018ff3c1b78392dd285f8aa53a56190d09731976ea8333cc5359ccc9ef627947f9de26185bc6323fad43a1a48a53e567727af9e2143225818e6280302d9c1c577385238371f14a942a94e933bbe686ad20988fe152ab031cc464200c567d527d9c27b78dedf9833dbc82658591f15c1496dcf96c333d93d7cf10a1c5ae764c655006398a00c43661655865cc25d9ecb7be78810dbdf3b4e2e00b07617d70dc632c32d7aac7423fa94d250067836f2dcf959ec9ebe78850e031cc542d9c1c5767131fe77898616f18cb0c25e3f854aac7434914a7cacf64f5f3c4287018e6280322d9c1c576713fac32e612ecf6f9e20436f7ced38b8026303e55006398a0b30add20573b1be8c65865cc25c3e5563a0e2e00bce292db952c9fc4086aedb3306398a8b30b2ac32e612e1f2aa98c38472185f0631f58667a0e6503f1be6a7d0e2d73b2632a8662802f0d98548acf6f95a45b025f1021b7be769c5c013181f2a8031cc5159856e902b9d8d8fe748c64019e0dbcb72a50a95419dc9ebe78850c896b0c0e7314cb67838af12bf9b8fa3fc019e05ba50eaf7cab98e938b6777cd0d09b0a95581ce62321459d811defe48e7637b18cb481f16c5563a0e2e00c7f528f3b4914a93f8810d5db6660e731513a172f93fa3fcef130c298cb481f16c5563a0e2e00c7f528f3b4914a93f8810d5db6660e731513a172f93faf3067b7904cb0b23e18cb0cb984b87caaa741c5c01780a1d85f05241cb6e7e2a96c333d93d7cf10a1c5ae764c6550cc500629b30b2ac32e612ecf6f9e20436f7ced38b8020c4c6550cc4f0f386ce9097cec6fa3196196bd563a11fd4a6928033c1b796e7cacee4f5f3c4287018e62a16ce0e2bb3898ff3bc4c30b78c658612f1fc2a5563a1a48a53e567727af9e214380c731401916ce0e2bb389fc525e036e54b6199dc9ebe78850e2d73b2632a8031cc500629b30b28c658612e1f2ab1d0c7c8659eca0be6a71ef831cc5005c5c43663b1361b1f2d73b4ceef9a9bd250041cc7f9e0dbcb73e59430639ec4e3e942a79b29492aec2ca8ff3bc4c30b7b1f07c7170065047f5cca51ef9ce6777cd0d09baac0c731190906cc2fef8e2e008397e27399edf353f8817321a1361f2ab190cc504d9fa1f9989f4632c32e612e1f2aa9d0717005e0287617c76e56199dbdebe78844e2d73b3a48b298caa015a2a4019e0dbc18e629d1e5763674a95cac698cb0d3bc4bc700a9558e8692294f959dc9ebe78850e031cc500665b3838aece26f2e6b0c25d9ddf3c4086def9da7170074914a31954018e628b25f4795cef37b38b293005b72a55cc73ac349fc408684b98cbb754199831cc520d981328c16) (pS 63 (pC 20855 12 0x58349be1088b9cc98631a5d9a8e5483cf818e51400b82b3026c1b0f845ce64c318f6482ecd472a41e7c0c728a005c159813649a2451490b87c83573022ea36f4ae1700324117e12952cc7a06394462142ceb8fcff1615c7634c322fd650e43448a29e958ee47aecf0850644580c728a0060559c1c5739c291c1ac7776787d64823117ea3612952c734687242f3da24514f25c3f12ed87d242a3c51472468717e12952164822c835736c6606394500316af93d2fac3f31e6c31861f490a8f35294494bb0a94c7b748232c2a43e5832db08bb1ec9bdd9e1020dbcf9cd385c00b03b0af4dc61960c22f17e12952c721a24514f4ac7b23d76784283806394500322ace0e2b99c498631edd9c5fa8e04a54b1c860cc90bcf352944818e51400c20d2ba559cd09e0d4ab065b611763dbb3c2041b79f70b39a80130ca90031ca279674815c7686bd0c18645faca1c86891453d2b1dc8f5d9e10a0c88b018e51400c0ab3838ae738523834c318eeece2fd470252a58e43066485e79a94a240c728a00610695d2ace684f06a505e18631edd9e1f08e45faca54b1c84903cfb85c00818e5141ab398c5f33cd09e3b1b87c178e1700324117eb6ca28f3e71cc7776683423752c06394462120acc2be05e385c00c5fadb28a1c731ec8fdd9e1020d08dd4b188018e5145ab39e4ae3312f461960cb6c22e17952a720e17002f00a0ec2bc3b2db18658308bd4b1c868914545fa8a3d2b85c00c8fe1020d5cdb19818e51502b3c593c7625c2ca26005ab94956d8e3ac1a47f08106845cc32e6ea418cc0c728a415981294302cb6c64fa2451564917ea4a12952090b23d84283373022cc680639450033983f819672c47398d0c05b6b241188bf514634bb3c2141c79e399d1228aa96726031ca231080da076f49e97c930327d1228a8bf525094a9091eba4c21419116634031ca280184c1fc0e60fdb659cb11ce645204203016daa58c9ce43448a2a2fd451e9647b085065c998d00c728ae720368598580327caa1220962896ae8bf5b65147a572639080191ec21419634031b9c995678a278dc4a55d3d922db24290630b74e124c2a4160e852db1c918654859208c04b45fa8a5d3a0e60cc90bcf393319818e51406d42b30aa70618f0123d74f842b6c83223952010ee4cc6606394501b02acd065b12b6d648230a7174e83917e12952c68671f833242f3ce4cc6606394501b32cc2960e853d288448f5d3e10a0e2db1cc9a1d48393319818e51406c42b3092c4c338415d384930a906051210ed5d17eb6ca28f4a61923d74f842832239520e4cc6606394501b32acd065b12949d648b6c61890b73117ea3812952c721833242f3da24514e4d002c6806394540ef193d2f85238df34a274296d8e48c3021e2fd452a41e944598d00c6e9328a006095985480c05b6b241188bf514634bb3c2141c79e399d1228aa96726031ca231080da076f49e97c930c1080c05b6a96390d1228a8bf5147a591ec21419726634031ca2b9c80da1661600c33448a2a2fd494252a4247ae9308506445b2898d00c6006016148eab8313ce63520c0a274296d9c98e4a005e34c31aba2fd494252a4247b0850644598d00c728ae72a959854a186c) (pC 20855 16 0xb061170c0a9630c390937c21419634bb351c79f031ca28018056684d8361f2cb9ccb1edd9a8e689400c5fcd83579574903cf986548018e514d897c95b6485c3eb1811792041b79f39a70b8015876162fce48c320066c1abcab9494252a418ee47aecf08506445ac180e728a6559e0e2bc497f358eeecf0fac904622fd46c252a58e68d0f44a0066c1abcaba485e7a44b87e25db0fa0062fe6c1abc0e4aba485ec5494e4ac1906845cc32e6ea418cf28a659ccc9e7b12e517f00336055d87d242a3da5e72468612952022d60cc7b766063945269993d2f097f36198f6e904658548307cb065b611763d937bb3c2041b79f39a70b801607615e8c32c1845c2f2a58e430f90658f6482ecd471e7c0c728a005c2e2159876262fce48c320066c1abcab9494252a418ee47aecf08506445ac180e728a6559e0e2bc497f370fa2fe0066c0aba4874bde956d8e49c2d8eeecd06846c252a580e7288c42859d811cf7f2471d8d76c3e8018bf9b06af0392ae9217b1525392b0641a11730cb9ba90633ca2996733279ec4b93e5832db08bb1ec9bdd9e1020dbcf9cd385c00b03b0af42cb6c61960c22e17952a721a2500317f360d5e55d26ea3cf25c2bc45fc00cd815749ba8f697adb1c9193d9204a548242e1020d5cc08b31a018e5155a684f4bc26fcdba7b245b648520c6153a2fc3016d9c98e4a0066c1abcab9451e3647b085066c90462a598d00c728ae70c42c5dbc95d2f926117f00336055d26ea3da5e72464e12952174984083422cc68063945269a13d2f09bf36e9c249854e486c6e30cb060c0597a95390d128018bf9b06af2ae7a563491ebb2c2141c726031ca2a967e08be67a3cae371b00512f00d5ca4b60cc7b23d767842838b2e73261952006394500314acc2adb58308bb1edd9e1020dbcf9cd385c00986548018e5168945fcd8357944d08567480be3b1af4e16513002d5ca4ab6c71d60d23f84083422e619737520c6606394520acc09162898018bf9b06aed2f5b672639278d52532791ec21419a90108634031ca2b9ca856614a25ab96d9e94c3247ae9f0850644722fc252a41c9a6c344a0358d00c728a898b3896c6a736251865832cbd4b1c845fa8a689400cd83579573d2b1ec8f5d9e10a0e018e5150ab3838ae671360cb6c22ec7b767840836f3e734e1700261817952006394502cc25ba40ae3b1af517eb6c724619003360d5e55d648a4a12952090b23d84283373022cc680639455983f799672c47398d8bf0bc5b67263928019b06af2ae51478d91ec21419b24118a96634031ca2b9c310b176f2574be4983618605e1c8385c00d9208b2cbbc7242e1020d5cc28fc4a6894d8357952b1a018e515a632bb959f8e2f9bc69862db1c858308bc5f84b689385c00cd835795728a3c748fe1020d5cdb19818e51583a664f4be4c5f85e2db3931c9400cd835795728a3c6c8f610a0cd9208c54b31a018e515ce18858bb792ba5f25b0c058b062fcc320066c1abb4bd64aa42c1845c259451e958d00c6e9328a4159854830cb060bc597a953908bfd128019b06af2ae5147a572691ec21419634031ca2b9cb25678995c6e25e0b060062fe6c1abb4bd496c198d247aecf08447165ce64c32a400c728a615984962608a260062fe6c1abb4bd6d8e49c2de39496c1a47f08106845cc32e6ea418cc0c728ac1598530cb065b61170c0a9639070b80178e2896ae52591fc2041ab9b633031ca2a1661458c30420302a59c98e42005e34a25ab949647b0856d90658d00c728ae72659856c4a30c108b060c0597a95390d128018bf9b06af28969761600622fe6bc461855e))) (pS 11 (pC 20838 3 0x44245baeb0f1021b7be769c5c0134f5419a031cc5a48a4c4367a405f62bcd48b79c4bac3c4086def9da717004c65506680c73169229310d9e9017d8af36708848b75d61e20436f7ced38b802632a86626680c5e5574815cec698) (pS 63 (pC 20855 10 0x242e1008badb28dbcf9cd385c00993d4804b45fb1a018e5142124f81c2b3c149f60d97c77a2178e1700364917eb6ca2871c90b23f84083573023752c620c6807394536cb44ae9fc90bc70b5838018bf51438e91fba4c2041a11ba96310634039ca28b65a2574fe4a42db59208c05e242dcbc5fa8a610a0e3cf1cce8914554b39ab1a01ce51188406d43b224f4be485e385ac1c00c5fa8a1c748fdd261020d08dd4b18831a01ce5145b2d12ba7f2520c00e5ec4a294956d8e4a47b085064471214c9c2f2a41cd58d328a0365159cfa2f98a8be5b1ae4178b6c64e721a2451422d17ea28f4b23d84283373890ae6ac6806394501b44acfe8fcbe25e121560f08045d46de7dcd4e6a004c9ea4025a2fd8d00c728a10927c0e159e0a4fb06cbe3bd16a0c08bf5b65143272896ae7a5a9639091ec21419b9c485634031ca28019a567b515cbe2529b0c9f2a8302a88a24e43429649216e5e2fd45106f06a481e7d8d00c6006659d81f95c4c0242dd388be102db20dbcfb859cd40098654831a018e513cb3a40ae3b436e9ec916d921483185ba709261522c916dae9c461214a2f85ba709261520c1b1216e9c45f08106ec91661e7ce69c2e007448a28c32a418d00c728a4c4be8f2b8ef36e9c2498548485ba7117c2041bb2459879f39a70b80130ca90634031ca26c2d122ad98567a405f615e6dd384930a9060d8455ce17a1490b00374e22ef4a71d23f840836b34619520c6806394532cc4b130861890b74e22e720e16513002f1cc68062d5ca4b944e0acc094a184e) (pC 20855 11 0x64e211955544720e17002f1c90ac6806326ea3f72ee2cc2986242dd388b9c8385c00bc731a018e5149ba8fb42b302538c3042021ea58e41c2e005e392158d00c728a4dd47ee5de598518485117937c205b641b79f39a70b801507616c916d9216e622fd470252a58c9ce4306744a0066c1abcaba485e79cd58d00c728ac1de327a5f0a471be6adb5d245fa8e04a54b1939c860ce89400cd8357957490bcf39ab1a018e51503bc64f4be148e37cd485b67358018bfd1278d9b06af2aeb24118525094a9631091ec21419634031ca2b9cb065149e9fc95b6ba48bf51c094a96327390c19d128019b06af2ae92179e735634031ca2a0778c9e97c291c6f9a906174f648b6c90a418c2dd384930a91648b6d74e23090a517c2dd384930a90609d26ea3c582d4a42ec2a5242ac1e1008ba8dbcfb9a9cd400993d4804b44a6894d8357960b1a018e51532ff8493d4acf1217c7645216e9c45d60f08106de7dcd4e6a004c32a418d00c728b44a2fe6c1abcb06842b3a405f1d8d4e6a8bf9af1186157a2fd6d8e48c320066c1abcabac91494252a4121647b085066e604598d00c728ab307ef32ce588e731b17e724619003360d5e55ca4a12952123d74984283222cc680639452983fb307edb96796239cf45224dd478b05a9485d854a2c18bf8019b06aed2f5b639230c0bca90116485b9751441bc1a92079f634031ca2b256615e22fe6bc461855e2c18bf8019b06aed2f5b639230ca90b24118096485b9751441bc1a92079f634031ca2b8566162fe6bc461855e5830bc39270b8016af2ae8b051478e30ca9091fba4c2041a116634031ca2a77782574be162b9bf34c30b05ab96d9e94e42e1247b08506447025a251cd66c344a0358d00c728a8979b60acc6a5160c5fc00cd835705e697adb39a9c928a3c6c8f610a0c98631a5d908e548018e51582b30af0582b06d5ce6a72461900335f160129520f1d23f74984083422cc6806394540bfcb3c19bc6b545fcd788c30abc906030d8dc64e211955544720e17002f1c90ac6806326ea3f72ee2cc2986385a429c1400dd388bd483c731a018e5149ba8fb8b30a9c618211955544720e17002f1c90ac6806326ea3f72ee2cc28c24288bc9be102db20dbcf9cd385c00a83b0a58300317f360d5da5eb6c72264ea4a18152123d84283222cc6807394573944acc294488424281cb573d8a92dcbc8f610adb20e1cc993d4831a651400c92b30a9451300317f360d5da5eb6c72490a072f62a3f84083422e18152c64ec6994544acebc0ce6ff0c5f218d723271080c05b6a95390d128018bf9b06af28961761600b064dd47b4960062fe6c1abd05d852894856ae525ba711791ec2141c5b63998bf9b0d1280130ca90634031ca2a060acc4a5160c00c5fcd8357697a42a92dd388bc8f610a0e2db1cc98654831a018e51502b3092c4944a42b57292dd388bc8f610a0e2db1ccc5fcd868940098654831a018e5150305662528613a2fe6bc461855e6c6e82)))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .zero n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*1+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*1+184*0-1000*0+300*n.middle := by
 by_contra! bad
 have f0:=_q17 pr
 have f1:=_q35 pr
 have f2:=_q36 pr
 have f3:=_q18 pr
 have f4:=_q0 pr
 have f5:=_q6 pr
 have f6:=_q7 pr
 have f7:=_q8 pr
 have f8:=_q9 pr
 have f9:=_q22 pr
 have f10:=_q12 pr
 have f11:=_q37 pr
 have f12:=_q30 pr
 have f13:=_q23 pr
 have f14:=_q19 pr
 have f15:=_q20 pr
 have f16:=_q1 pr
 have f17:=_q21 pr
 have f18:=_q4 pr
 have f19:=_q38 pr
 have f20:=_q39 pr
 have f21:=_q31 pr
 have f22:=_q10 pr
 have f23:=_q11 pr
 have f24:=_q32 pr
 have f25:=_q28 pr
 have f26:=_q13 pr
 have f27:=_q5 pr
 have f28:=_q14 pr
 have f29:=_q2 pr
 have f30:=_q25 pr
 have f31:=_q15 pr
 have f32:=_q16 pr
 have f33:=_q33 pr
 have f34:=_q3 pr
 have f35:=_q26 pr
 have f36 : (0 <= (-n.secondNumerator) \/ 0 <= (-n.secondDenominator)) := by
  have aux:=pr.coprime_second;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f37:=_q40 pr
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
 have f45:=_g n.effectivePole
 have f46:=_h n.effectivePole
 have f47 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) \/ 0 <= (-1)+(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))+n.wronskianOrder) := by
  clear * -;omega
 have f48 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)) := by
  clear * -;omega
 have f49:=_d n.leading
 have f50:=_e n.secondNumerator
 have f51:=_d n.secondNumerator
 have f52:=_a (n.secondNumerator/2)
 have f53:=_b n.initialSource
 have f54:=_b n.firstNumerator
 have f55:=_a n.polarOrder
 have f56:=_a n.firstDirection
 have f57:=_c 1 (-2) (n.leading/2) rfl
 have f58:=_a n.determinantRoot
 have f59:=_c 1 (-2) (n.secondNumerator/2) rfl
 have f60:=_c 1 (-2) n.crossOrder rfl
 have f61:=_b (n.secondNumerator/2)
 have f62:=_c (-3) 2 n.shiftedRoot rfl
 have f63:=_b (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)
 have f64:=_b n.crossOrder
 have f65:=_c 1 (-2) n.effectivePole rfl
 have f66:=_b ((n.effectivePole+1)/2)
 have f67:=_b n.finalSource
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 20 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 18 (.branch 17 (.leaf n.middle) (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2))) (.branch 19 (.leaf n.polarOrder) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))))) (.branch 23 (.branch 21 (.leaf n.resultantDirection) (.branch 22 (.leaf n.secondCoefficient) (.leaf n.secondDenominator))) (.branch 25 (.branch 24 (.leaf n.secondNumerator) (.leaf n.shiftedRoot)) (.branch 26 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) (_zz8 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 ⟨f15,f16⟩) (_zz8 f17 f18 f19 f20 f21 f22 f23 f24) (_zz8 f25 f26 f27 f28 f29 f30 f31 ⟨f32,f33⟩) (_zz8 f34 f35 f36 f37 f38 f39 f40 f41) (_zz8 f42 f43 f44 f45 f46 f47 f48 ⟨f49,f50⟩) (_zz8 f51 f52 f53 f54 f55 f56 f57 f58) (_zz8 f59 f60 f61 f62 f63 f64 f65 ⟨f66,f67⟩))
end Sm740zero
namespace Sm740one
open ugQ
private def tbl:=(f 33 (f 16 (f 8 (f 4 dM (f 6 (f 5 a1 a0) (f 7 bk aJ))) (f 12 (f 10 (f 9 aZ bB) (f 11 d4 (j ce))) (f 14 (f 13 (j bs) bl) (f 15 bi bO)))) (f 24 (f 20 (f 18 (f 17 bo d5) (f 19 cO b4)) (f 22 (f 21 cH bN) (f 23 (j cc) (j b8)))) (f 28 (f 26 (f 25 df ct) (f 27 cq ci)) (f 30 (f 29 aG bp) (f 31 bH (f 32 (j (k bX (g (d ag D)))) (j (k (g (d aj T)) (g (d ao T)))))))))) (f 50 (f 41 (f 37 (f 35 (f 34 (j (g (d co ar))) (j cm)) (f 36 (j (k (g (d dF G)) (g (d dj aB)))) (j (k (g (d z ae)) (r aS (g aa)))))) (f 39 (f 38 (j (g (d (d (d M aR) aq) L))) (j (g (d aa (l (2) 24))))) (f 40 (j (g (d (d (d (d (d (d (d (q (p 1185)) bG) (l (-101) 6)) cv) b7) bV) (l (700) 22)) (l (-1226) 24)))) bv))) (f 45 (f 43 (f 42 aV aU) (f 44 (j (g (d (d (d (d A ap) ah) aN) aB))) (j (k a4 (g (d db aI)))))) (f 47 (f 46 bj aX) (f 48 b9 (f 49 aT aQ))))) (f 58 (f 54 (f 52 (f 51 (j dU) aW) (f 53 du a6)) (f 56 (f 55 (j (k (g aK) (g (d z ar)))) (j bQ)) (f 57 (j bt) (j c6)))) (f 62 (f 60 (f 59 (j (k (g L) (g (d z ae)))) bg) (f 61 (j cp) (j (k (g (d al aA)) (g (d M aq)))))) (f 64 (f 63 (j bJ) (j bP)) (f 65 a7 (f 66 dv (j (k (g (d al ao)) (g (d M ag)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pS 32 (pC 22374 8 0x6902330a632e2e914709005690259440f38cc00b98844c978127ca7904ec398cb8ba451c24015a40965103ce33002e6211325e049f29e413b0e58c65c5d228e1200ad204b2881e719801731089924f94f1e9d8731971748a384802b4812ca2079c66005cc4226493e53c7a761cb3e90632221899484740e2f004f38914cc00b84c978127ca7965904ec398c8886265211d038bc013ce24533002e1325e049f29e596413b0e58c64443132908e81c5e009e712299801709924f94f2cb1e9d8731911008ea2a3a071780279c48a66005cc4226493e53cb2c82761cb3e3063270944011c4c8254f00cc00b8a95885004c0cec398c9c25100471320953c033002e2a56214013033b0e632330b0825f85c15187084c9780b60258a6c632e2d005440f34cc00b9884f3ae3f95e593218cbc033002e6262a5401213b0f92a3099152af010d96b0ec0c66881e0198017310a009c9d8771780278039c319a2008e26412a66005c54ac426a6761f2166616104bf0b82a3152af010d96b0ec0c66883109e01980172009a576e4f998b6616104bf0b80c2c) (pS 48 (pC 20833 1 0x330b0825f85) (pS 11 (pC 22374 17 0x3481198548ab4812c586bbe4347bc3b2717802319a2066005cc42ca429288677480be7314c7da438bc0113249f2a53de1ce18ca450965103300336213c33b0ef85dab156b122acbaef90d1ef0ec9c5e008c6688310998817201d9a774815ce63d98e36b5eaf41998c80274f85a70ac50aa5ae8022d28da528cd87c666293ab5ebc04363a432071605cc42a76778a8bec3a54ae528573393319ca42d28029d88da5460a8a2067c93ab5ebc043012a05cc428cc11fd619dcb09edbee3f299357a31967cb5eac51345aea703a0bb293e7bc7178020aa8a8ca49da6d82c6a2969398bf9c3d6360a10554ec562c6d2d729418c3315af21a1cf5d949f3de02e401493b0f6175a405170f1161998ad785daef90d1ef0ec9c5e008c66883108171c1d9a774815ce63f118ce360bb5211d038bc013c020730fb0199f71c5ca4a009b49518e7161a4f05daef90c8c66cd288197b10a419d878d51ad25e0176a6d6b3dd3b0e2ca4b69ca50367646d0a9454c633005d886a93f58279f8d17663023d46478b5a8a9cfbb1282d229b7bae2d9802ec4303649f0b8d85dd210aab0e7646d528631985af43673eec4a07bae2c1740d9a7c294a3c02a31d249d5e02180bb33159b4ec46d05451519038b03362140d4eec4fbd96772847338f6638dad7a3c142a682aac39d91514b70b8b6782926d21767c6a8c93ab48bc04365ac3b0319a2008e71666005cc4281a9a761558b8d63b54633003313249f3ee5af29e5e021b2d61d818cd106214014033b0ef964871780278039c319a2008e26412a66006654ac426a6761f203378025d85cc220915658b0d77c868f78764e2f005948528633440cc00b988514ed1ba3cae731e22091565863389927ca95484f78740e2f004cc00b8e4efb08e7316f8c64443132908e81c5e009e70a49229980171b4951acb1e9d878c5a54e10e4f8d3b0cc12756bd78026d1b4154b50748640e2c0b988528313e9677838aec3c291c7889e67d7319a703a0ac512c0aaca47178026d82d28da52879c48ab2e93cbbe43466005cc42b46773295e370515d963cc66b145d96ba9c0e802ab291c5e009b60b4a3694a1e724f2ef90cacd197817310ac9de61fc6c598ca8c2ed6b53839f6eaf02185370e5eeb8b0ab153294ed6d858e6a769b89ed4e158a154b5d0045a51b4a519b0f8d2756e978086c748640e2ccc00b98854ecef1517d874a95ca50ae6727d1772a7048a9d8660b5eac512a8da5ae52831843439ebb293e7bc71780205cc42a27623398ba709d8ac512a8da5ae528318660b5e43639ebb09407ba71681a05cc4299677e44785aeb06334e0740e2f5190058d8284b58f39948528a8d27977c865668cbc0b934ec3f0319a8cc6c12ca423a026e93ebc0430660b5e5367bc05c80282761df1371b8d4cb4b30b5ea97253e3c6c0b8c64016a7c2ee3193a0586c6c1420aaca48026d82d28da5287c671793ab45bc043666005ca2677587ec3db239cc798cac36360a10551d065214a4ec46d2943e338bc0133002e5a2c433b83239cc5d888633518dd58d8b594847419485a0914c3ec6ea5d04a70ba8ba0c6725151968a8831324e850af010c198019acda009e9d87d00cde009761731493c03692a354633049d5af5e021b2d61d818cd1002e6214014533b0f19618) (pS 35 (pC 22647 10 0x27648558b2e7cb8041a3cf0e64e178010170c3342062f6109e17ec29dd212f8e63dc2f00203f3d70e3861963009da84165ec2111ba47ca3c7053b0e7c07e7ae3858a250026a92918e3461991d09dae80b8041850818c1842b1b4829d878070bc0080fcf5c38e18658c0276a10144acbcd525236109c14ec38c385e00427638e28f2e7cb8041958d121446e30cd0818bc07ec2140eb8fd2bed89e59e7c0098c165e91f2929e78e1738e18644ed42003f6109a4ef5b92cf8a24d5252311ba47564a13b5d017008363981866840c6003f610a00510a761e01c2e5128013182cbc46e6a92929e8c71c30c89da84007ec213d29d87186e70bc0098c007e7ae1c70a2565e6a9291b0d8276a211881c14ec389d921562cb9f2e01068f3c70b9cca004619a1031780b9842793bd20571ce93d8c165e91f2929e78e173824008c32276a100173084d277d8471cc59f18670d82765c05108e4192428920298780c3609da884619382144187186c7e08713ba1532439070b2896a959283978d4859ac63002ec21b168ad514993e16c904ed21462d854813b2894856a9b167a30879ac91dba041b8ad59439870b80da1563002ec21310adf11dce14f8958108242ac5973e5c020d1e7873270bc008c91420c2131800b8f0b664ee902b8e63ec104eee8170106e0e5e74e61c2da8ca25653846e260042090ab1661b247ca4aa211921e7872070bc0098c005c713bec238e62cf842090ab165cf970083479e1cc9c2f0023245083084c6003f3eb88ed993baf0ae398f10861b2884648390385e004f1c48531800fc46491f28f2c58f2761cfac104eee8170106e0e5e74e61c2da8ca25653846e2601b08c8c918c00ff099496004e4f856408701f84ed42a324c1c9eb871e70b2435877eb2413b48518b61521c9d8c90219854855922a8ab2e1165cf9068f3c399385e00405c30cd0818c18428059b0a77484be398f70bc0080ccf5c38e186521564859708b2840c60c21119247ca3c8053b0e7d64809170e889046430cb1800cd84c5254008e4ec3b2144aa1890a6a92cb8458f4691d5d0106c73070bc0080b8619a10318308520b3614eeb8fc731e305120333549eb8a4663148eacbd74041b551165873030cd0830850028a53b0e276631597ae7c834aa2acb9e7873270bc0080b8619a106109e166c29dd212f8e63d89c2f0020333d70e3861963009da84165ec21119247ca3c7053b0e7ce178010199eb871c30c89da840512630354948d645c213829d874470bc009e0071c30c91904ed42063001994958426053b0ec8e178010199eb871c30cb1804ed4202895979aa4a46c213829d87182896a913b7a3a86b0491dba041b59639870bc9280d9ac8ad094a1563002ec21310b13e10f8908713ba15289a869ac6a9c218ad5965143267a339091dba041870b63002eb1b80db13e1561d8b80cde0045d85662c) (pS 51 (pC 16737 1 0x19f8025d85) (pS 12 (pC 22374 12 0x17648ab2c586bbe4347bc3b2717802ca4294319a2065e05cc428a768dd1e57398f17671648a802b2c39a93abc04365b0ca42c66d29d88da0a8a2ac4231966005ca9b023cceb8fd063c5d922af02cb14d9ee8ec3290a527623682a28ab108d31c5998017206a619debc4f8dc27bcc8e67d3b1d8c671b11e2908e81c5e009982d794d9e724f2ef96cb290a50172299ded91e362dc594a802af5f19cd93b7811e2d2a8c25acd63665e0b8c645b3f607ec6269c0c6598ad794d82a8e82ec22a329200a769b62501ee8b19c5817310a78a27b2cef0a47b064729e994a5383e34ec33149d5af5e009b46d0552d41d219038b40102e62148b3b838aec385239e22799c9d8586662b5e176bbe4347bc3b2717802319a2005cc42707869dd2057398fc54e2a30bb0aab58e938b802db0b4c6d528f34c649dbc08619802ec4366ea575e15e3f08279fe68bb57a63161cec6616bd0dc6d0a9454e7dd8940f75c582ec4303669f0b63b18c94a2bd5383e31d038bc012d254649e5df21909659a32f02e621493bba4ae7317c3d78319a8c6eac6c5aca423a0ca42d048a61f637516918ce4a2a32d151062649d0a15e021833003359b401413b0fa9618c8886265211d038bc013ce24533002e13249f29e5963d3b0f518cc00cc4c927cfb96bca7978086cb5876063344188500500cec3ac7c4c8632cc00cd898a9500474ec3e4) (pC 22631 13 0x4ec90ab165cf970083479e1cc9c2f00202e1866840c5ec213c2cd853ba425f1cc7b85e0040666b50c99eb871c30cb1804ec438a10597b08523e51e4029d873e176e2d22c01b2c7364ede0436b6023c54ca53b5b6163a2a6419802ec435af23a9f11998d7634811985485592045973e5c020d1e7873270bc0080b8619a103183084f0b3614ee9097c731e90619c261191701442390242a47d74041858b067135851b349b24505679e385d8c0066a93ba18e62cf961ba974129c2b52e02a1890ab1708b2e7c83479e1cc9c2f00202e1866840c5ec21402cd853ba425f1cc7d4318c006623248f9eb965e51e5d0106cb2c39818668418428014029d873e2c5c01c132446192b4291a84010e91d5d0106022a630019b0856368014429d876823218658c0066c26292a00472761d90d2046616c915455c0242882ec3a41a408cc2d920245c3a4224009d921562cb9f20d2a8ab2e79e1cc9c2f00202e1866840c5ec21402cd853ba425f1cc7b85e0040667ae1c70c32c6013b5082cbd84223248f9478e0a761cf85db8b48b006cb1cd93b7810dad808f153294ed6d858e8a9906600bb10d6bc8ea7c466635d8d2046616c90122e1d21104ec90ab165cf90695455973cf0e64e178010170c3342062f610a0166c29dd212f8e63dc2f0022321c718c123eb2f28f04ed74041b2cc32453586ab0ce0c33420033610a814eeb8fc9b167c276087242a6b1545b16456965ca2830c20da85471eb984901e74e16630017308501aa93b0eec6902330b64809170e9088b0cc71b5af57a0ccc64013a7c2d4318c5284b2f29eae808365961cc0c32f3ca100173085002793b0f0029c1154a508a3acac1c90c3315a0945082a8a22ab9f20cac68c5e02e610a64eebe4f46eb0fcbb1f08a7a30c4e098c565eaa288d22b4b2e09450a8e3d73291f3cf00b9842801489d878253d18626b0c62b2f551446915a59704a285471eb9948f9e7805cc21400a44ec3ac3d18670d95445965108e4192428a291a47574041831880cd636801409d876c13b318acbd73e41a551565cf3c399385e00405c30cd083084f0b3614ee9097c731ec4b06b2289dae7c83479e1cc9c2f00230cd0818c005cc216490a2500a77480be398531e88e178010199eb871c30cb1804ed420b2f61088c923e51e3829d873ea8d612f00bb536b59ee9d871611e2a65281b3b5b6163a2a6319803fc435fa0ae967f842b9f8d08eb0e760bb8daa50c6330b5e86e8a9cfbb1281eeb8b07f88606cd3e1560c6047a8ccc01f8bb5ad455f71cf717948a55af54788606c53e15f9d8b08c8619630019b098a4a8011c9d87642e)))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .one n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*1+1<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*1+184*1-1000*0+300*n.middle := by
 by_contra! bad
 have f0:=_q17 pr
 have f1 : 0 <= 1+n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2:=_q41 pr
 have f3:=_q18 pr
 have f4:=_q0 pr
 have f5:=_q6 pr
 have f6:=_q7 pr
 have f7:=_q8 pr
 have f8:=_q9 pr
 have f9:=_q22 pr
 have f10:=_q12 pr
 have f11:=_q24 pr
 have f12:=_q29 pr
 have f13:=_q23 pr
 have f14:=_q19 pr
 have f15:=_q20 pr
 have f16:=_q1 pr
 have f17:=_q21 pr
 have f18:=_q4 pr
 have f19 : 0 <= 2+n.determinant+(-2)*((n.effectivePole+1)/2) := by
  have aux:=pr.determinant_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f20 : 0 <= 1+n.crossOrder+n.firstDirection+(-n.firstNumerator)+(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2) := by
  have aux:=pr.middle_plane;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21:=_q10 pr
 have f22:=_q11 pr
 have f23:=_q32 pr
 have f24:=_q28 pr
 have f25:=_q13 pr
 have f26:=_q5 pr
 have f27:=_q14 pr
 have f28:=_q2 pr
 have f29:=_q25 pr
 have f30:=_q15 pr
 have f31:=_q16 pr
 have f32:=_q33 pr
 have f33:=_q3 pr
 have f34:=_q34 pr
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
 have f40:=_g n.effectivePole
 have f41:=_h n.effectivePole
 have f42 : 0 <= (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)) := by
  clear * -;omega
 have f43 : 0 <= 1+((n.effectivePole+1)/2)+n.middle+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+(-n.wronskianOrder) := by
  clear * -;omega
 have f44 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) \/ 0 <= (-1)+(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))+n.wronskianOrder) := by
  clear * -;omega
 have f45 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)) := by
  clear * -;omega
 have f46:=_d n.leading
 have f47:=_d n.secondNumerator
 have f48:=_a (n.secondNumerator/2)
 have f49:=_b (n.secondNumerator/2)
 have f50:=_a n.determinantRoot
 have f51:=_a (n.leading/2)
 have f52:=_b n.effectivePole
 have f53:=_b ((n.effectivePole+1)/2)
 have f54:=_b n.terminalDenominator
 have f55:=_b n.determinantRoot
 have f56:=_b n.secondCoefficient
 have f57:=_a n.middle
 have f58:=_b n.secondNumerator
 have f59:=_b n.crossPolynomial
 have f60:=_c (-3) 2 n.firstCompanion rfl
 have f61:=_c (-3) 2 n.firstDirection rfl
 have f62:=_c 1 (-2) (n.secondNumerator/2) rfl
 have f63:=_b (n.leading/2)
 have f64:=_b n.firstNumerator
 have f65:=_b (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))
 have f66:=_c (-3) 2 n.polarOrder rfl
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 17 (.leaf n.middle) (.branch 18 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) (.leaf n.polarOrder)))) (.branch 22 (.branch 20 (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) (.branch 21 (.leaf n.secondCoefficient) (.leaf n.secondDenominator))) (.branch 24 (.branch 23 (.leaf n.secondNumerator) (.leaf n.shiftedRoot)) (.branch 25 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) (_zz8 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 f15) (_zz8 f16 f17 f18 f19 f20 f21 f22 f23) (_zz8 f24 f25 f26 f27 f28 f29 f30 ⟨f31,f32⟩) (_zz8 f33 f34 f35 f36 f37 f38 f39 f40) (_zz8 f41 f42 f43 f44 f45 f46 f47 ⟨f48,f49⟩) (_zz8 f50 f51 f52 f53 f54 f55 f56 f57) (_zz8 f58 f59 f60 f61 f62 f63 f64 ⟨f65,f66⟩))
end Sm740one
namespace Sm740three
open ugQ
private def tbl:=(f 16 (f 8 (f 4 dY (f 6 dc (f 7 (j (g (d (d (d (l (-2) 6) aP) ap) S))) dh))) (f 12 cB d3)) (f 24 (f 20 (f 18 dE (f 19 (j c5) (j (k a4 (r (g bq) (g cj)))))) (f 22 (f 21 (j (k (g (d z aN)) (r bf (g J)))) (j bZ)) (f 23 (j (g b3)) (j (g cf))))) (f 28 (f 26 (f 25 (j (g dw)) (j (g dT))) (f 27 (j (g (d (d (d (d (d (d (d (p 999) bG) (l (-101) 5)) (l (-700) 9)) (l (-1576) 11)) (l (-300) 14)) (l (700) 19)) (l (-1226) 21)))) dy)) (f 30 (f 29 (j (g (d (d A (l (2) 11)) aC))) (j (k bx (g (d B aa))))) (f 31 bn (j cW))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 22101 9 0x616119014d475cdb0c725ca3c7614b5922645a2282fe06d58251d3af13e4c5afedb4f85a484eb924f751e165b2a51931403758433aeb84f5e2542d014f876d49706f09a9cd088b430b75c63a280465fc0dab03c2fc7879733cc2c232029a8eb9b618e4b9478ec296b244c8b44505fc0dab0483a7e39317212fedb4f89751e1629465d924c96914036ebd61009eba425f962542d014f876d49706f09a9cd088b430b75c63a280465fc0dab03c2fc7879733d230b2d0eb9b518e8a01197f0364c958161d30f22ff3009cc2fcc2d014e80a8eb9b618e4b9478ec296b244c8b34505f00dab04a3a75e27c98b9d029e1666d49706f09a9d1088b330b75c639010548a0be01b560805f8f0f2e740a78599e61680a7405475cdb0c725ca3c7614b59226459a282f806d58241d3f1c98b9d029e1666d49706f09a9d1088b330b75c639010548a0be01b560805f8f0f2e740a78599e918596675cda8c72029d0152282f806c992b0343a61e740a7859a46da742ce4275c927ba8f0b2d9528c98a17c06eb08675d709ebc4b6c970de26ce908966eb9256c99321055142f80dd61129b5c7f8c4bd3a053c2ccc2e4207c528eb9b618e4b9478eb592265360b34505f00dab0483a7324793173a053c2ccda92e0de1353a211166616eb8c707c8a0be01b560785f8f0f2e740a78599e918596675cda8c74e80f91417c0364c958181d30f3a053c2cd21092107d6ca9459b6c64b0b3a450e32f80da6558403ac2ce81f166db484493dd479d96ca9464c50c2af80dd60e34827aeec2baf12db25c3789b3a42259c844907d6ca9464c50c2af80dd60e34de6dd91f1897a4212420fad9528b3326748a1b66157c06d32ac1c680758592740a7859bc5282d014f876d8dd08e734ba8f3b14bb24842d2286157c06eb071a22bc8f9c4ccdb25c3789b304225a1bb1430a11af80dd60e33cb2f18979d736a374c2c83b0fd30b4053a02a3ae6d86392e51e3b0a5ac91082cd1417c036ac120b5e27e58b6d49706f09a9d1088b330b75c639010548a0be01b560805f8f0f2de6d8dd615492cdc6908999d1320a9eea3cec8a17c06eb09675d709ebc4b6c970de26ce9089666eb0ae31256ca9321055142f80dd61329b5c7f8c4bcdb4853a25d47858a51bb6493259c50c2af80dd60e34427af484bfb130cebf35b64b86f13674844b337492b65499082a8a1855f01bac1c69bcdc4caf8c4bd21ba425b2a4967214e815450db30abe03699560e3403ac2c8eb9b51ba61641d87e949d029e166a0a)
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .three n)
 (dg:n.secondNumerator%1=0) (sr:4*1-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*1+300*n.middle := by
 by_contra! bad
 have f0:=_q0 pr
 have f1:=_q6 pr
 have f2:=_q7 pr
 have f3:=_q9 pr
 have f4:=_q22 pr
 have f5:=_q24 pr
 have f6:=_q23 pr
 have f7:=_q19 pr
 have f8:=_q1 pr
 have f9:=_q4 pr
 have f10:=_q11 pr
 have f11:=_q13 pr
 have f12:=_q5 pr
 have f13:=_q2 pr
 have f14:=_q15 pr
 have f15:=_q16 pr
 have f16:=_q3 pr
 have f17:=_q26 pr
 have f18:=_q42 pr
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
 have f27:=_d n.leading
 have f28:=_d n.secondNumerator
 have f29:=_c 1 (-2) n.firstCoefficient rfl
 have f30:=_b n.crossPolynomial
 have f31:=_a (n.secondNumerator/2)
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (n.leading/2)) (.leaf n.crossPolynomial)) (.branch 3 (.leaf n.determinant) (.branch 4 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 8 (.branch 6 (.leaf n.finalSource) (.branch 7 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 9 (.leaf n.firstDenominator) (.branch 10 (.leaf n.firstDirection) (.leaf n.firstNumerator))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (n.secondNumerator/2)) (.branch 13 (.leaf n.initialSource) (.leaf n.leading))) (.branch 15 (.leaf n.middle) (.branch 16 (.leaf n.polarOrder) (.leaf n.resultantDirection)))) (.branch 20 (.branch 18 (.leaf n.secondCoefficient) (.branch 19 (.leaf n.secondDenominator) (.leaf n.secondNumerator))) (.branch 21 (.leaf n.shiftedRoot) (.branch 22 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) (_zz4 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 f15) (_zz8 f16 f17 f18 f19 f20 f21 f22 f23) (_zz8 f24 f25 f26 f27 f28 f29 f30 f31))
end Sm740three
namespace Sm740high
open ugQ
private def tbl:=(f 19 (f 9 (f 4 cS (f 6 (f 5 (j bb) a0) (f 7 aU (f 8 aJ d4)))) (f 14 (f 11 (f 10 (j ce) bl) (f 12 (j cM) (f 13 (j dC) d5))) (f 16 (f 15 cO bE) (f 17 dV (f 18 cZ (j c7)))))) (f 29 (f 24 (f 21 (f 20 ct cP) (f 22 cJ (f 23 aG (j (g (d b5 aM)))))) (f 26 (f 25 (j (k (g (d aj au)) (g (d au D)))) dL) (f 27 (j (g c2)) (f 28 (j cX) (j (k (g (d z W)) (r aS (g aa)))))))) (f 34 (f 31 (f 30 (j (g U)) (j (g (d (d dI (l (700) 20)) (l (-1226) 24))))) (f 32 aV (f 33 (j (k (g H) (g (d (d a8 H) aB)))) aX))) (f 36 (f 35 (j (g (d ch F))) (j bz)) (f 37 aT (f 38 aW aQ))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 22374 10 0x4a304709124551219bbdd1cb2975d82145995502d364e14838932602561a40a56bc8ec2f3cb290ac0b2043259cba67ba98c64c8b0a4452e12494633771204ac348149c5e7070beab9c3f318f4928c11c244f74c99488a5d76085066e72cb0ce2409586902903cebc2ba6c5cc94608e22c12269e3377ba3965862be6488b0a4452e42ab32aa0c9a71204ac34814b78d9e796c012bc0121c2ca94608e12248aa243377ba39652ebb0428b32aa05a6c9c29071264c04ac34814ad791d85e796521581640864b3974cf75318c99161488a5c24928c66ee2409586902938bce0e17d57387e631e92518238489ee99329114baec10a0cdce59619c4812b0d2052079d78574d8b9928c11c458244d3c66ef7472cb0c57cc91161488a5c855665541934e240958690296f1b3cf2d802578024385944a5199b384319858c670e148c08e245eed1b52f7610a599aa0b4f271486480970d4019d791d0bd8933870a4604722c245a795f8b0f768da9742b666a86606480970d401a25eebc8e4625851c09bc2b804af004870b29b324a082458591580ce1c2b2123023a19122c9012e1a52b005a17b0a095e0090e165324a08245859158164128c66e72c11d470864244f74e24c88085868a5502903cc3d605904a319b9cb04751c2190913dd38932202161a29540a40f30e4a5199b384319858d47026f0ad9c40)
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .high n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*0+300*n.middle := by
 by_contra! bad
 have f0:=_q17 pr
 have f1 : 0 <= n.middle := by
  have aux:=pr.middle_lower;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f2:=_q43 pr
 have f3:=_q18 pr
 have f4:=_q0 pr
 have f5:=_q6 pr
 have f6:=_q7 pr
 have f7:=_q8 pr
 have f8:=_q12 pr
 have f9:=_q24 pr
 have f10:=_q23 pr
 have f11:=_q20 pr
 have f12:=_q1 pr
 have f13:=_q21 pr
 have f14:=_q4 pr
 have f15:=_q44 pr
 have f16:=_q45 pr
 have f17:=_q10 pr
 have f18:=_q11 pr
 have f19:=_q13 pr
 have f20:=_q5 pr
 have f21:=_q14 pr
 have f22:=_q2 pr
 have f23:=_q15 pr
 have f24:=_q16 pr
 have f25:=_q27 pr
 have f26:=_q3 pr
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
 have f31:=_h n.effectivePole
 have f32 : (0 <= (-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)) := by
  clear * -;omega
 have f33:=_d n.leading
 have f34:=_d n.secondNumerator
 have f35:=_a n.secondCoefficient
 have f36:=_a (n.secondNumerator/2)
 have f37:=_a (n.leading/2)
 have f38:=_b (n.secondNumerator/2)
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 17 (.leaf n.middle) (.branch 18 (.leaf n.polarOrder) (.leaf n.secondCoefficient)))) (.branch 22 (.branch 20 (.leaf n.secondDenominator) (.branch 21 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 24 (.branch 23 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 25 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) (_zz7 (_zz8 f0 f1 f2 f3 f4 f5 f6 ⟨f7,f8⟩) (_zz5 f9 f10 f11 f12 f13) (_zz5 f14 f15 f16 f17 f18) (_zz5 f19 f20 f21 f22 f23) (_zz5 f24 f25 f26 f27 f28) (_zz5 f29 f30 f31 f32 f33) (_zz5 f34 f35 f36 f37 f38))
end Sm740high
namespace Sm740exception
open ugQ
private def tbl:=(f 39 (f 19 (f 9 (f 4 (f 2 (f 1 (j (g ah)) bm) (f 3 a3 a1)) (f 6 (f 5 a0 bk) cV)) (f 14 (f 11 dS (f 12 (j bs) (f 13 bl bi))) (f 16 (f 15 bO bo) (f 17 de (f 18 c9 bE))))) (f 29 (f 24 (f 21 (f 20 d1 (j c4)) (f 22 dK (f 23 cb bN))) (f 26 (f 25 (j cc) (j b8)) (f 27 dJ (f 28 cq ci)))) (f 34 (f 31 (f 30 aG bp) (f 32 bH (f 33 (j dD) dP))) (f 36 (f 35 cG (j cm)) (f 37 (j (g cu)) (f 38 (j (g dp)) bv)))))) (f 59 (f 49 (f 44 (f 41 (f 40 aV aU) (f 42 cT (f 43 (j dm) bI))) (f 46 (f 45 (j dX) bj) (f 47 (j (g (d (l (2) 17) aC))) (f 48 (j dq) aX)))) (f 54 (f 51 (f 50 b9 aT) (f 52 (j (k (g (m 27)) (g (d z aY)))) (f 53 a7 (j bQ)))) (f 56 (f 55 (j bP) dv) (f 57 (j (k (g (d A D)) (g (d B T)))) (f 58 (j cA) bn))))) (f 69 (f 64 (f 61 (f 60 aQ (j dn)) (f 62 (j bF) (f 63 (j cd) du))) (f 66 (f 65 a6 (j cN)) (f 67 (j ds) (f 68 (j b0) (j di))))) (f 74 (f 71 (f 70 (j bt) (j cy)) (f 72 (j ca) (f 73 (j cK) (j (k (g (d E ak)) (g (d af ab))))))) (f 76 (f 75 (j (k (g (d E aw)) (g (d af ap)))) (j dN)) (f 77 bg (f 78 (j (k (g (d E (m 27))) (g (d af aY)))) (j bJ))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pS 11 (pS 44 (pC 22374 2 0xbd8317382c26a1e08c7c844212e664060d44538800706561d99583131c2e4) (pS 50 (pC 20833 1 0x332b0626385) (pS 20 (pC 22374 7 0x439222cc33017a10d9ef8ed1c56000c5e87823199018351209585774815cd63cb3b6a17a0e0af63098c5ea29f211084c28799901835114e20022595d789e8b16c0439222cc33017a10d9ef8ed1c56000c5e879990183511e1523a425f358f7158002ceda85e87c839abd8c26442cb4a8a94053e130317b36a1e662060d44a8657987e8b16c0a18b8870465171cf38ac003cd2443320306a21354a029f598412b0e62ee2b514705000cc8bd026143cf356c40c1a884d5280a7d04ac3b0317715800a1e79a10e488664060d4426a94053eb3070548c598bb8ad454003322f409850f3cd5b10306a21354a029f3c2a462d814804d46eb52bd659f762f438282185d459db517b184cbd074462ef9088543c21ccc80c1a88a710010db93f365958bd059db517b062e70584d43c118f9088425ccc80c1a88a710010af0af9b8cac5e6) (pS 53 (pC 22289 1 0x9a86e9a90b3b64af61f214a3098c5ec191084e287999018351200249587) (pS 51 (pC 22289 1 0x3798a4af61f214a3098c5ec191084e2879990183512001e9587) (pS 32 (pC 22293 3 0x18b8870465171cf38ac003cd2443320306a21354a029f598412b0e4d5280a7c5517b184c745514884260cc967062f43c0c1a890011ae23e2c2a463f0317715800a1e79a10e488664060d4426a94053eb3070548c59354a029f1545ec6131d154522109833259c18bd0f0306a240046b88f8b0a918fc14) (pS 24 (pS 10 (pC 22374 9 0xbd062fb4543ce2b515000da82611b415ca5459cf340e527d98086966ccc5a89515dec32bcc23a9c7b8ac000392f43f01cd6d14f736a167294d4549f66021a09818bd9b50f3316a25432b0fca7b855616a38ac000362f43ef1cd6d04f736916629418bc6d05550f49f66021a09759b3316a25832b0fb81b17a1f80fe3688a494a64fb3010d2b184c0c5ecda879c5198b512062695877c83f871580020d61fc0875a3e602f421b3df1da38ac0018bd0f3320306a2382a47484be6b1f1b62f418bd63ed150f24440036a59946d0572951675ec21c61338a8393cd3326a256c48f7bacaf6e4f85d51fa9c9af438a4006d13cc3672944ea56389946d05551718f0395ec6132213326a259c576e4fbdc657102797c7b20727de715584da081a9d46d22ccac752848893ecc0434b321368da0aaa2e31e664d44b9657887e5f160e574dbb0bd0fbc74488558e264a50cc96713a91b415545c62ce29a890314bb13f16595ca1f9cc7b2a821d58eb609117e1665bb0f5127d98086c744e2b0000e4f60f2d329ac7af418b5f86d150e56389905716c3d438a45540c4ed36a0396132213326a259c56584fc1f5f17da579ebd062d3a958e2651b41e8a5545c738cc96c487188574db445b0f50e280d9a8903164ac398b88707a5161cf6f32d10365f84ea46d3ef29515439630fd17a0c5ab1c4c83d28b8e73688a4af630991081b32d1f825014facd9c5198b512062c958710e0f4de65e8a2c3a231738f61fa6ca8cb95f86136f32f41d118ba2150f0873320366a229c400392b0f7e184dbccbd074462e0d888543cfc0e2821ccc9a88a7103104ac3ece062eb09b4543d000da91b415ca5459d7b168e87184ce2a0e4f34cc9a893b123deeb2bdb93e17547ea726e290000e4bd0fc0731b453dcda859d7b184c62e88543c21ccc9a88a7130cac3f29ee15585a821cb0968f980a6cf7c768e2b00062f43c15d3dd154cc80d9a891ae3fb5a570715cd63f70366f32f43f01d15a3a9f66021a08718bd0f38a3326a240c412baf0aedb17b2368) (pC 22374 10 0x3175a2a1e8009ee6d48da0ae52a2cebd8676b62438c26072d447de916570727c2ca31f58cbd0260ced6c598086cf7c768e2b0000c062f43da88f0f2c32ba425f358fecbd062f58fb4543c9110013dcda96651b415ca5459d7b087184ce28f30cc80c1a8960cae104f85c6d463ee997a0e8ac1910ab1c4c94e0b61ea1c520627b9b523682aa8b8c59990183512bdf15da57ac13ce79ecb44f70aac2d49ef1f44b70ae2b0000e4fbc73462f58f1f4b5543c91127d98086966425db413dcda4550cc9a896ae3f532bae13db63c1c9f78aa2f61992d8ab1c4e30996c8f0a3e82aa8b8c5a7b9b3214b5126595dd91d983f3d8f65eb738ac002f41cd5455a3e6021a09829f18bd0f0574556d14ed36a1676215d33320396a25eb8fec6195d909edb1ebd062fb4543d0013dcda91b415ca5459d7b168e87184ce28f30cc80c1a8940cae104f85c6d463dc560001c9f78e68c5d6127ba3682aa87a4fad1f3010d04b9993512495e0db62f7687158000727de39a3175849d48da0aaa1e93eb47cc043412e664d449257836d8ba91a0023ea768b3b7501c9f814a6f62a299dad884e30996c0e88c5e87b5126595c1c9f0b171f675096e16a18b9cf6d114947d0572955ec33b5b121c6133e40306a240040b2b8393e16518ff5514bd0260ced6c598086cf7ce2a76900062f43c0c1a88f4ae902b9ad0fed7e27b967dd90001caf47e0745c52b35653312bd0744e2b0017e05b0f3558ea5062c9113dd27d98086966426d1b41554380e5560f2bb16bd062d7e1b4543958e26415c5b0f50e291550313b4da984c884cc80d9a8967159613f77ce8aed2bcf65b97a0e89c56002fc0b61e6ab1d4a0c592227524fb3010d2cc84da3682aa8701caac1e5762d7a0c5a752b1c4ca3683d14aa8b8e71992d890e310ae9b688b61ea1c501b3512062c958765537981b17a1f80e88c5ca483d14a687a4fb3010d04bacd9c5198b512062619587d821c1e9bccbd145874462e71ec3f4bf0c26de65e83a2317a8ab064421305382d8a1e7a8714664060d448189a561f838ac000393f01cd2c26d15f816c18b29450e49f5a3e6021a09b0574554ed367573530eb08744e2b0017e05b0f34a5062d3a927d68f98086826d1b41554380e5360f2bb1752fc309b7997a0e88c5ea2ac191084c14e0b62879ea1c5199018351206269587e11b472)) (pC 22374 11 0x872445986602f421b3df1da38ac0018bd0f0463320306a2412b0aee902b9ac7af418bd63ed150f2444004f736a59946d0572951675ec21c61338a3cc3320306a25832b8413e171b518f5e8317da2a1e8009ee6d48da0ae52a2cebd8b47438c26714798664060d44a06570827c2e36a31f197a0e89c520027b9b50b39e614a2b1c4ca3682aa8b8c7af63099109990183512ce2c195d149e5f16bd062fb4543d0013dcda91b415ca5459d7b168e87184ce28f30cc80c1a8940cae104f85c6d463e3329ef1f44b70bbccbd074462f58f43c91166425d1f4a5486d969280f7ce2b000cc80d9a8944af066b16b09bcc74462f43c25d1f4a5568e86d969280f7ce2b000cc80d9a8924af066b171afc3798b617a0e89c52741b3a151e614a2b1c4ca3e82ab09910a8b99901b3512ce0c5ae99587584de63a2317a1e12e8fa52ab47436cb49407be71580066406cd44925783358b8ccbd6e8fb3a84b70bbccbd074462f58f43c91166425d1f4a5486d969280f7ce2b000cc80c1a8944ac466b16b09bcc74462f43c25d1f4a5568e86d969280f7ce2b000cc80c1a8924ac466b17181c97a1f79c5768206a751b48b314a2b1c4ca3e82aa8b8c59221993512cc28995de91cf62dc560001c9f78e68c5d6123e82aa87a4fad1f3010d04b9993512295e0db62e36f32f41d118bd6389950f24459847d05729521c6215d316c3d438a3320366a240c592b0fbcd7e05b00e4fc0a5074462d1f415543927d68f98086825d0cb6c3c6e4cbd5406cde65e87e03a248853ecc04341300f4a2e317714664d44818886575e0bedbf0cae7b1fb04383d37997a28b0e88c5ce3d87e97e184dbccbd074462e21d60c884a705b143cf50e28cc80c1a8903124ac3f0d0e2b000734910b0998086958f664260a7c62f43c15d155b453b4da859d88574ccc80e5a898ae3fb186576427b6c7b8ac001cd2442c266021a5a389829f18bd0f0574556d14ed36a1676215d33320396a25eb8fec6195d909edb1f19c56002b1d6c8e692233010d2cc14f8c5e8782ba2ab68a769b50b3b10ae981c9993512f6c7f6652bd8e1395e0a17db7a6b090011b41e8a5459dba8f52744e2a62f43c25d7b168e87184ccc80e5a8942caeb8fe179a47358f8cc9610e89c56002fc0b61e694a12224fb3010d04c01c9cc1e5b62f95f861318ba2107a50f38aac240065a0973cd2444a029f5983320306a24c32bb213db62f82442c266009829b3df1da38ac0007a51718bed04ea3691543320306a24e0a4f2195fc32bbc4a5f35e9d431710e0f4a2c7c839e71580040d61fa14)))))))) (pS 61 (pS 25 (pC 22647 12 0x147c30b551c46517a09728a8e38c64b3120e3085726d911561e50e1480c4d71aa406cd225aec4f7a958b30bb600a99b28591507845d17a5155d618c966241c609a6b9052036691244aeb8fd0b16d8057e227c2c06d995fdd58cb30afc5147c0972422a8f6308bd2cc945575841c6098e8461e63201b3489000892b118b62e2f547c70a14426b8d4caa388c825ca2a8293ca0e30616bac6099084c640366912c7158a57e213dcb09e3de795faeb0d4ec136ca0e44617421551846141e8bd4d720a4c64036691147120a561db00afc44d85bac185f04d47c38f043108422e8bd6d9a6b8d8082931900d9a4451c449587807e28305830b51f0e39b6659131900d954711904b9ec0e14b3169122f4a2a80c4495876c632b03118e1590c2d17a5b451f0e3935caa388c825ca2a2a66c820a4f2870a3192cc4060d224ca95e109e318bb936d616d0f48391210aa8e2325143192c7117a09550b8c2ce1403069120313bb13d8b2a57287e398f68a3e1442a8e2328bd04b9454f28391385203135c6a9185aeb182642131900c1a44b1c5698fd0a56131ec7ac01b1ebce155826c8203517a9ae3548a51758c13185d08541e1073193488a389dd91da52bcb0363d79c2ab04d90406a2f535c6a91532eb182630ba10a83c20e632691147134a57af95ca316b061603651f1ec071c70a45ea03135c2a66d4964154711904b9210c64d2258c145540a575c7e518b2bf6a7d9430bbaca3e38fc13591a850364211187b070a632d2251c80c9852e176ccafeeb0c2f04e8f8e382180d908445dec1c298cb48947203224b857ebac30bc13a3e38e0860364211177b070a632d2251c80c792e1560c1b0a18cac0c463856414a3e185ce0430f61df0e05b665900432a8e232a17185901cc3b31de0c2eb048bd28aa83db2228908b9e52c64030591f4890007852462e8f8ef0c2c61d85a3e185ce0430f61df1e18cac8c4638564db314a2eb0617c132c8a83d64742108ba2f4a2ac9a4901e7d35c82931900c1a44a561fa4ac26d8f2a66d9aeb0617c132c8a83d64742108ba2f4a2ac9a4901e7d35c82931900c1a44a12b09b7907e518f586a66d9864843a391185e480f488bd28f825541e1174d720a4c64030591f48934a5756279462d018cac8c4638564582db3a3e39030b2876168f86173810c3d877c662846) (pC 22631 11 0xaa3d1f12116328bd04b9454d8091f650106c54cd941cd0c2d35c82938558c806cd225495e584fb2c279c193c6bd370aac12000d802a66c89e34a2891f591f28083411b45e825542e30f31900c1a44a12b518be2d1a9f057488b081b5988faa55f818b93f9810d9ce714ccb5140c925f6a4f6b12d86168bd51f0e38e155824d71b0054ed904149e34a2909508b9210c640306912c6140a561e022f457e70acd71a9806c8293d78e355475142c8921123eca020d2c6423609550b8c2cc64d225c295d449e398b8bd15f96090009ae35336a472270abc6945123eb23e50106823609550b98c806cd22187ac4ac3a318b4880d84c3f0a7c73a4fe60436b68bfed1694c2b6185a2f457ea3e1c71c2ab049ae353364105278d28a425422e48431900c1a44b1851295877e145b451f121153211845e825ca2a30b20d8e399349206c81e7c5289ae35320a4e15631018348972572a278d62e2f457e5b438566b8d4cd914149e35547514242247d94041a58c846c12aa1718598c8060d225c95d609e398b8bd15f96090009ae35336a472270abc6945123eb23e50106823609550b98c8060d22185ac4ac3a33445e8afce159ae35300d90527af1c6aa8ea28591242247d94041a58c846c12aa1718598c9a44b852ba893c731717a2bf2c1200135c6a66d48e44e1578d28a247d647ca020d046c12aa1731900d9a4430f58958746143174f8e72c22ffb401b3ef5297b23e855c268844bcee6cd0a5996a2b3950cb85a7c911615591311f42ba95bd8873099e1da00d9f79549dcd9a14b32d4463edd647ff4cb89587e3174f8e72445840db3021aab2261f829f8fa15f681549dcd9a14b32d4554bee12bd8393d5f35b0c0874d2430bc90147c54ed9451f0e3cb040ba5d6045d82642158e121117a9ae41498c8060d225ca95c209e61d489e418f0f57b29f097c2691161221b30a73681207be551b30dd31f1f6774296640c3515cb2fc223e4d97e6ac18ba7c7396107ada025e3ebe452a551224ee6cd0a599030d456626970ae843a692185c0d92407af28f8a9db28a3e1c796097588bd04ab04c8421174d720a4c64d2258e2e14ae78fc8316617a3e1c79609b200361101ebca3e29435306757588bd04ab04c8421174d720a4c64d2258e2f14adb6498b58316475a953e39cb081b4a07e0a7cb36d08fa1544bd584893ba14b32d45666d197a323a9896c3040a3e185ce0430f61df199583131c2b253e0ae911615988faa550e621ba7b40b6354316e2a77429798cc8186a2ada89ec65f108e7e369f057488b0acc47d52b7b10e6133c259b6818b7153ba14bcc6640c3515632f800af7c48e779ab14f9610980ae912ccc7d52a87310dd3da05b1aa18b7153ba14bcc6640c3515ad44f632f88473f1b4f9610980ae912ccc7d52b7b10e6133c259b6818b7153ba14bcc6640c3515a32f800af7c48e779ab0609081182c1328083679f1cd1c2bb2080d45ea6b8d522a605d28f8616632018348942a57c54af7bc2b947983f1cf4cc5d3e39cb08b36d08fa1e9c54ee12f0a5e62446640c35159852b32cbc009ea625d1608d4cd9451f0e406168bd0c91c2b35c21d4149e3524051f04a845c9086320183489630b04d2bf113c7316814f9610980ae912ccc7d52a87310dd3da05b1aa18b7153ba14bcc6640c3515ad44f632f88473f1b4f9610980ae912ccc7d52b7b10e6133c259b6818b7153ba14bcc6640c3515a32f800af7c48e779ab0602947c30b9c0861ec3be332b06263856428)) (pS 10 (pS 60 (pC 22289 1 0x1f20fe1c5600083587) (pS 42 (pC 20833 1 0x47d9d425b85) (pS 20 (pC 22647 11 0xc2e20e08650b8e3ce158003c69210c640306912504a3eb183c95873bc185e83c10c44208bac0d28251c3cf1c28c640306912030f0a561d21023094165016d083679f1cd1c2b000506b0f2822200ce96d07866926c80a9d75830b85d304d41e70a400108422e78c31900c1a4451c5829587484221046078670ac00146cf1a91f1100674d245b4153b085726d9044b187864030b8839210884b1828d82e8b2aa161c7a6b4d80d914001c54c3ba3600a51758c132da0e44842107581a504a3879e38522f535a80c185e83cc640306912a54c958b686c02a7442b93dac3a158238861602eb0884c131d08c2e20eb034a0947141e79e38518c8060d22406204ac3ac424131958188c70ac877830b85d283ce14800221045cf186320183488a386852b0ed802945d611098263a12c8aa15934118319248166251c3cf9c2900030bd0780c1a44ae52b08c62db00528bac221304c742591542846061763211aa48166251c5079e7c060d224001c2954a5618c5a0360153a215c9ed61d0ac11c430b017584426098e846170ba5079c290001173c618c8060d2228e1e14ac3ac11a8ceb49153a215c9ed61d0ac124430b7584426098e846170ba5079c290001173c618c8060d2228e1e14ac3ac354231958188c70ac877830bd07821888411731900d9a4451c4001614ac3985c41d50a0ba2cc285871ed9140022f535a6aa153aeb0884c13408587bac0839108174c1350b0e84617407b0eb108c65606231c2b201b1ec077870a4060a2117a9ad353b6a8b22a8508c02e942c30bc03d876c7430) (pS 50 (pC 20833 1 0x332b0626385) (pS 24 (pC 22647 19 0xef0510a85581910823051c6c89e50e1480c185e83cc640306912014afe48e0b70ac002a8cb681181c6947d94041a58d9210617a0f3188121a448571fc464af6c4f32c7a2216d061770ac0032695470c75079e3490892028fac6422e632018348922a57644736c5b42220c2ee15582400326818ea0f3c6a48164751f08b98c8060d2240a95d911cdb168cb68a852422c64230ca020d9e7c73470ac000c2f41e631018348904464ae912b8d63d6d0888c215c9b64455830bb53aa8f41e48440026a96328ad04b9454f2970ab1900c1a44b452bb213cdbac3f1ac7b42c11111842b936c88ab06176a7507a001354b23c56825ca2a794b8558c8060d2252295d909e6dd61f8d63d1a20120f5e2945d62a1560611c60996607220c750b0c2ee1489540626b4d54632691293a26764afc1537a17c2f9bc7bd38e30b0242914f6038e38522f50189ad153b6a8a2959104a845d53048458ca47d94041b319348972575c7e698b90a451e18c2e30f61e28c2e8885b45228e3ce1580064d1e3550a92028f8461636631018348912561cf246170c75079c2900044408b9e30c640306911470d0a561ea8eb68119063a85c79230b1c39873c93856000f1a582591d47d94041a08d831d42e632024348861e866e2b2562d1a48c2c1216d2915ec0e39c2b6460322f66b5aa8a9eeb031f04d08445d8cb489472a4b8590683c9185d64541e8003552a8e2328ad04b945454ebac31dacc4838c133851e30060d2257a95e2a5742e124f28c79e49b28b22a453856001354aa388ca2b412e5151531e3523eca020d2c6cc620486910c3d62a57647e518ba454001b28090aa388ca2b412e515153b6a8f2870a1c62eb182642131db48963830f565e4f5ee295d809e458f949230b0242914f6038e38516450186aa551c46515a09728a8a9d75863b5989071826d2257a95e2a5742e124f28c7c854296d023063b598b28083679f1cd1c2b00030bd0780c1a447862b2574815c6b1eecb68444610ae4db2270a4000ab0f186a728a26a9547119456825542e30b31900c1a44b1c59295d809e398b685822223085726d911560c2ed4ea0f40026a96478ad04b9454f2970ab1900c1a44a452bb213cdbac3f1ac7a344185d229c73855dc153ed63c64d5456863a8a2c8d4288c3c64ae2638c2f770a451c7b04cb22a85581908423051c1561e50e1480c31900c1a449152bf22382dc291478630b8c3d878a323bc185ea148885b408c283cc760366911471000612b0f0008bd4d69aa854ebac222304c7865913857268f1aa85490147c23030bd8da83cc620366912e54af562ba162e21108b683c3542b26823063b4902cc4a3679f3856000d0d61dd96d0f0e2f66b5b03646000e558568862350ce9a4924051f153b651758c131c88c2f50a42108c283cc640366912c71000a12b0e80d8054e885727b58742b04710c2c011a8ceb49153a215c9ed61d0ac124430ad406c7b01de1c290188bd4d6910854ec215c9b6a8b22a8508c1452617b1b50798c5a44ac1c9eb1952b16d97584426098e8461770a400283cf1810731900c1a4451c3895875884) (pC 22647 17 0xef0617a0f043110822e63201b3488a388002c29587107242110963070ac002504a3679f1c68c2f41e6320183488f0a561d21023094165016d083679f1cd1c2b000506b0e79230b863a83ce14800222045cf186320183488a386852b0e79270ac002a8eb6878d242147d94041a58c846c18ea173190121a4430f4b371592b1679270ac001e34b04b23a8fb28083411b063a85cc640486910c3d0cdc564ac5a31858120b68a453d80e38e140c76c8a03117a9ad355045c54e4843193489630514d0958790925b42223085726d911560c2ed4eaa3d0792110009aa58ca2b412e5153ca5c2ac640306912d14aec84f36eb0fc6b1eb04444610ae4db222ac185da9d41e8004d52c8f15a09728a9e52e15632018348948a5764279b7587e358f46885b4185aa8e2320c750b8e39726d915819084a382ac3ca1c2912a80c4d69aa8c640306912dde15d952bcb444185dc2ab0480064d031d41e78d4902c8ea3e11731900c1a448152bb2239b62d608888c215c9b64455830bb53a83d0009aa591e2b412e5153ca5c2ac640306912914aec84f36eb0fc6b1f108c64d061748a71d771b58b22e14d4f15a18ea2b054f19282e1ec53131c6170395229ebc71e70ac000e1ac3c501caee1b587b02420460a2891f650106c73470ac0022f535a6a7412a9c48b28d63dcaee0259855894122019d6922a7bb8dac51f40a616ee0259855840bb830b0bac13a4538f421117b0394151c79e70a632030d2280c892e14c2f48a38f385521100044208c146cf1a91f6501669b228bd4d69aa8529913b0e617a451c79c2a90880045ea6b48841186d5146c54e78d48f888032488eb094e2d0229c0c2e20e4842212c6117a0ba28d965542c38f6c8a00135a6aa1539e52e15906b0ee9050806c7b01de0c2ee148bd2c8a83d0184844d69aa8c64b3108c025ca2a2a7691264aebc8e538b6c)))))) (pS 42 (pC 20833 1 0x47d9d425b85) (pS 62 (pC 22289 1 0x29f0c5ce0863d87) (pS 52 (pC 22647 14 0x3c9185d6d141eb03222025ca38d915e5a25455879438526b4d4e80c31900c1a44a24d53ca562d6d0888c215c9b64455830bb53aa8f41e48440026a96328ad04b9454f2970ab1900c1a44b452bb213cdbac3f1ac7ac11111842b936c88ab06176a7507a001354b23c56825ca2a794b8558c8060d2252295d909e6dd61f8d63d196d0888c215c9b644e148001561e30d4e5144d52a8e2328ad04aa85c6166320183489638b252bb013c7316b04444610ae4db222ac185da9d41e8004d52c8f15a09728a9e52e15632018348948a5764279b7587e358f4632885b41e4b644e158005e58ab0f1a6a7551d4506164844d5247d94041a58c846d15a0955072d92ec39e49609b2270ac002f2c55878d35394506169aa48fac8f94041a08da2b412aa0e5325d87465b41c88c2d7962ac5071a9d547119456825ca2a82a3ca1c28f496918c59e49609b2270ac002f2c55878d35394506169aa48fac8f94041a08da2b412aa0e5325d8746329230bada291471ebcb6c881205587b028a304d60642108e1c28c64d224062414ac3cb1232480a3e2945d6304cb68391185ec0c84211c063a83ce1489540626b4d54632018348966b8a57819779e80616090b6948af6071ce1517bb2301935ad5454ea2975812b82684222ec65a4563960a5c2c81859230ced229c72c13496c8153dd6063e09d81a1088ba8e3ca38531901869140658970b186175b45228e3db2280045ea6b4d542a75d6031d82670a210845cf186320183488a38a92b0f1517a8004d69aa854ebac2da031ca2ac131c8ac0c84211c50b0c2ef2870a48b6a31e5c7185d6d147c38f3850a2117a9ad353aeb1b2282a3c61451826b032108470c640306912a14ac3ac31958188c70ac917a9ad153b651000bac2da0e446170ba609a83ce1442108b9e30c64030691147149a4aea9a52b1775830b85d304d47c38f38520008421173c618c8060d2228e1e4ac3ac31958188c70ac861710701c82e942c7af1c79c2b000486b0e51100117b35ad4fb54b68722e1410c88547c22ef18c64061a44a38617325c2b1958188c70ac8e15000072b68f60719b2317b35ad5454f758885826e21c2dd6041c8840ba609a85874230ba03d875884727428) (pC 22647 13 0x185d1f1c738504340022108bbc631901869128e34970a29848458c3280b6841b3cf8e68e15800185e83cc640306911e17cc95d20571ac790e9a4924014c1539e7c908b186ca2eb061741c609a8f871e70ac0018c8060d225095d791d0b83238d63d00530a9f6b12120026aac622b42e947304d654e45e51c2a85cc3d8c80c348a875e4743f6c8e0462fd1982a76d6041c9088004d511096308ad05d146d8265951c8a8586177943852442ea18f3dd0c2e8f8e39c2a001113086e4f6b1e31a9d4516466aa2b425445ea158ec0c348ac72dd4bc1c5731896ca2da0e4461770ac0026a915a0955079e34c7691f598b280834117018348930c564af066d8f30b5b4a4538e70a8006ca2a7d9078c514bac9aa8ad095c1342111763b030d22b1cb052e165291478630b8c3d878a3c38bd591a3e8009ad6aa0975152a7bac64eb3141cc1370a78c030d2230fa15c1c9e878a79a7864446e6964550ac9a08c1939240b3128d9e7ce1580038235879c8008bddcd9ad6aa2a7bac4443c3c13510e166a1a216d150a63b598b28023051b3cf8e68e158006c8aee052830bd0780c1a4491632574915c6b1eed77030be09a8f871e4212da1c2b000c9a3c6aa1524051f08c2c6cc62030691264ac3b810e9a4861792028f8a9db285b451f0e3d758c13542908423063258e00c1a4480052104f62ca95c189e458f4030bac221304c74230bb85200141e78c08398c8060d2228e1c4ac3ac185ca9db285b451f0e3d758c132109c2b0006320a63268f1ab31018348924051f50a95d791c8b1661714c05d16d142e38f6c892110006aa153ac6115a5155d6107182670a3c618c8060d225895f8d0b1730d4e0c76ca2eb148a30b88bb04c71e484210ac60e1580028e1e3523e2200c918c8060d2258295d791ceb177702a76d60c2e18ea451c79c290001172c89e309089aa31900c1a44b18456945542575e279462e3aee06170ba609a91471e70a400108422e78c31900c1a4451c3c958770a451e18c2e30f61e280e4f5e3c3385600050d61e18f0c6170ba507845c90803910eac60d245b43d80a9d24051f20e3085726d9038518c9a4480c5e308eb1852b1678670ac0008742986922da1e3454e6324902cc4a3e41c610ae4db20a3e018348861eaf8d632562c5302ea85cf0cc2ca1d859886724030b8839210884b1828d82e8b68a161c7a255b228004d69aa854ec215c9a458c3ba5d611098263a1185dc29000a0f3c6041cc640306911470e2561d60c2e54ed942da28f871ebac6099c2950a8002108460f186320183488a389152baf13c8b177584426098e8461770a542a000b681185079e30c64030691147102561d60c0a2118cac0c4638564)))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exception n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*0+300*n.middle := by
 by_contra! bad
 have f0:=_q46 pr
 have f1:=_q47 pr
 have f2:=_q18 pr
 have f3:=_q0 pr
 have f4:=_q6 pr
 have f5:=_q7 pr
 have f6:=_q8 pr
 have f7:=_q9 pr
 have f8:=_q22 pr
 have f9:=_q12 pr
 have f10:=_q24 pr
 have f11:=_q29 pr
 have f12:=_q23 pr
 have f13:=_q19 pr
 have f14:=_q20 pr
 have f15:=_q1 pr
 have f16:=_q21 pr
 have f17:=_q4 pr
 have f18:=_q48 pr
 have f19:=_q49 pr
 have f20 : (0 <= (-n.effectivePole)+(-((n.effectivePole+1)/2))+n.wronskianOrder \/ (0 <= (-n.effectivePole)+(-2)*n.firstDirection+(-n.leading)+n.wronskianOrder /\ 0 <= n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder))) := by
  have aux:=pr.polar_exact;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21:=_q50 pr
 have f22:=_q31 pr
 have f23:=_q10 pr
 have f24:=_q11 pr
 have f25:=_q32 pr
 have f26:=_q13 pr
 have f27:=_q5 pr
 have f28:=_q14 pr
 have f29:=_q2 pr
 have f30:=_q25 pr
 have f31:=_q15 pr
 have f32:=_q16 pr
 have f33:=_q27 pr
 have f34:=_q3 pr
 have f35:=_q34 pr
 have f36 : 0 <= (-1)+n.leading := by
  have aux:=pr.exception_leading rfl;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f37 : 0 <= (-1)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator := by
  clear * - bad;omega
 have f38:=_g n.effectivePole
 have f39:=_h n.effectivePole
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
 have f47:=_e n.leading
 have f48:=_d n.leading
 have f49:=_d n.secondNumerator
 have f50:=_a (n.secondNumerator/2)
 have f51:=_b n.wronskianOrder
 have f52:=_b n.firstNumerator
 have f53:=_b n.determinantRoot
 have f54:=_b (n.leading/2)
 have f55:=_b (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))
 have f56:=_c 1 (-2) (max 0 (2*n.effectivePole-n.wronskianOrder)) rfl
 have f57:=_c 1 (-2) (n.leading/2) rfl
 have f58:=_b n.crossOrder
 have f59:=_b (n.secondNumerator/2)
 have f60:=_b n.firstCoefficient
 have f61:=_b (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)
 have f62:=_a n.secondCoefficient
 have f63:=_b n.effectivePole
 have f64:=_b ((n.effectivePole+1)/2)
 have f65:=_c 1 (-2) n.polarOrder rfl
 have f66:=_a n.firstCompanion
 have f67:=_c 1 (-2) n.firstCoefficient rfl
 have f68:=_c (-4) 3 n.firstCompanion rfl
 have f69:=_b n.secondCoefficient
 have f70:=_c 1 (-2) n.determinantRoot rfl
 have f71:=_c 1 (-2) n.crossOrder rfl
 have f72:=_c 2 (-3) (n.leading/2) rfl
 have f73:=_c 3 (-4) n.firstCoefficient rfl
 have f74:=_c 3 (-4) ((n.effectivePole+1)/2) rfl
 have f75:=_c 2 (-3) (max 0 (2*n.effectivePole-n.wronskianOrder)) rfl
 have f76:=_b n.crossPolynomial
 have f77:=_c 3 (-4) n.wronskianOrder rfl
 have f78:=_c 1 (-2) (n.secondNumerator/2) rfl
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 5 (.branch 4 (.leaf n.determinant) (.leaf n.determinantRoot)) (.branch 6 (.leaf n.effectivePole) (.leaf n.finalSource)))) (.branch 10 (.branch 8 (.leaf n.firstCoefficient) (.branch 9 (.leaf n.firstCompanion) (.leaf n.firstDenominator))) (.branch 12 (.branch 11 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 13 (.leaf (n.secondNumerator/2)) (.leaf ((n.effectivePole+1)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf n.initialSource) (.branch 16 (.leaf n.leading) (.leaf n.middle))) (.branch 19 (.branch 18 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) (.leaf n.polarOrder)) (.branch 20 (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) (.leaf n.secondCoefficient)))) (.branch 24 (.branch 22 (.leaf n.secondDenominator) (.branch 23 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 26 (.branch 25 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 27 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) ⟨(_zz7 (_zz8 f0 f1 f2 f3 f4 f5 f6 ⟨f7,f8⟩) (_zz5 f9 f10 f11 f12 f13) (_zz5 f14 f15 f16 f17 f18) (_zz5 f19 f20 f21 f22 f23) (_zz5 f24 f25 f26 f27 f28) (_zz5 f29 f30 f31 f32 f33) (_zz5 f34 f35 f36 f37 f38)),(_zz8 (_zz5 f39 f40 f41 f42 f43) (_zz5 f44 f45 f46 f47 f48) (_zz5 f49 f50 f51 f52 f53) (_zz5 f54 f55 f56 f57 f58) (_zz5 f59 f60 f61 f62 f63) (_zz5 f64 f65 f66 f67 f68) (_zz5 f69 f70 f71 f72 f73) (_zz5 f74 f75 f76 f77 f78))⟩
end Sm740exception
namespace Sm740exterior
open ugQ
private def tbl:=(f 37 (f 18 (f 9 (f 4 cS (f 6 (f 5 a1 a0) (f 7 bk (f 8 aJ aZ)))) (f 13 (f 11 dS (f 12 (j bs) bl)) (f 15 (f 14 bi bO) (f 16 bo (f 17 de c9))))) (f 27 (f 22 (f 20 (f 19 bE d1) (f 21 (j c4) dK)) (f 24 (f 23 cb bN) (f 25 (j cc) (f 26 (j b8) (j (g (d bD aB))))))) (f 32 (f 29 (f 28 dJ cq) (f 30 ci (f 31 aG bp))) (f 34 (f 33 bH (j dD)) (f 35 dP (f 36 cG (j (g (d (d az W) an))))))))) (f 55 (f 46 (f 41 (f 39 (f 38 (j cm) (j (g (d cz L)))) (f 40 (j (g dp)) bv)) (f 43 (f 42 aV aU) (f 44 cT (f 45 (j dm) bI)))) (f 50 (f 48 (f 47 (j dX) bj) (f 49 (j dq) aX)) (f 52 (f 51 (j (g (d (l (-2) 12) ae))) b9) (f 53 aT (f 54 aW (j cd)))))) (f 64 (f 59 (f 57 (f 56 (j (k (g aB) (g (d z aI)))) (j bP)) (f 58 (j (k (g aF) (g (d z V)))) (j cN))) (f 61 (f 60 (j ds) (j (k (g (d A aF)) (g (d B V))))) (f 62 (j cE) (f 63 (j cC) (j bS))))) (f 69 (f 66 (f 65 (j cK) a6) (f 67 (j bF) (f 68 (j cA) aQ))) (f 71 (f 70 (j ca) a7) (f 72 (j b0) (f 73 (j bt) bg)))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pS 46 (pC 22374 7 0xc5d3639ce2a00a3b7982219a031d46a7589f0b7b88ed84c78862ee2900543cf30220cd00c5a8ca74e4ec3f66696104cf0ba29b23b110cd01c6a353a62e00a53e16f711db098f10c5dc5200a879e604419a018b5194e9c9d87ed7b8c5e13a6c7381c2227e2e2844334d46a7606393e178334b0826785d0529b0c5ce1063d87d97b862e70984d43c11c88825ccd00d5a8ca75004d0cec383578026385d4cd2c2099e17416) (pS 53 (pC 16737 1 0x1af8026385) (pS 57 (pC 22374 3 0x1f2d4961ded2d3bba9b1d031691d85a6c31738418f61f60f93521696c95ee18b9c261350f0472220973340356a329d4014433b0ecd2c2099e17416) (pS 33 (pS 10 (pC 22374 9 0x12291d84c0c5c23a5d14ea8b9f00e79c560099a018b519e99df8657358b7158020707e039a317b0897453e47613aa1e668d46706761e9b18b08e0e11d8977e2739c5334d46a7606353e169b0c5ce1063d87d9c3a08824523b59838ac014ba29c3e01cd18bd0f3340316a33c33b0ee2a9150052e8485698260378f807359dc874d48b685a588974db40cd00c5af548c63d70ddcc33b1662e220915af48ed66148c73ce2b004a70f352804843f0f3cc3fae83f19dc8ecd487685a588974db4062ee2900543cf30220cd00c5a8ca753af4af730cec5f8ece2a220915005660734484a819dc874378b68d49b405a57b984c62f43ccd00d5a8d6b223dad33baa3f898f2d5199dc8ec260768e2b004cd16cca74f352804843e462f43c0d5a8d2cceeb8fde62f3b91d8ed3112e9b680b71b48692a308f04c19a250ad994e9f01c52008c5e87818b51ae439ddc1f98c5f61bca8c66806a9427e2b66540cee13a6a45b03b42d2c44ba6da0317a1ed46802ad71fdcc073b16598334b0826785d03e48f4a1540552f71d1cee86f09a91614b4ed4bdd9df099e25b74d84433406ba8d4e98f802f0cfe572ba3fe42bb9ab0d9dc76ce2a221004cd16cca70f352804843e4d3cc3e8317a6c39e71580278030d61cc5e9b0e79c56009e00c35872db146e) (pC 22631 13 0x62e9b1ce71411e00a3b12ef319a031d46a75a9f0acd2c2099e15a28d86173820c3d876c5bf185dc2b002d905079e35a7a123457825ca2a294b54a48044219224298d0062b1857688eb1953bf1239e63d6fce159ac10f1a49b2082b3c6a484a402a869e848c12e89518598d16660314e244f5ee29dc005728e244f1ec9ac49d1480528bae60996fc722b042110474617a0f6919c28c680314062217ac9d84c431efd2e8908de6696cd533527c05a76a5ee063af44ee13a46788c7c019a7c2ba185ce3da7acb721d848cb3448558c025ca38c225c9b64512a2ae4d79aa50027943852b958c2318b30b88434f544638f242b2dc876b182cd147012e9ac44a9c5ec3ac3d65b90ec734c225c9b64055c6a90c92a1843c11831a248566651d3d01c2900230bd0780c5a46b90d3bb83f18c598334b0826785687630b884021c378a171c79c2b00221e3c69214c68031691a484a40b18449d876696104cf0ad0378a8631a0879666cb720d0460a3ad915d6a484f40294185e83c062d23400a65cc9d8b6696104cf0ad0603786921c10aa596e41a6112e4db2030bd079c2810e80108b9e30c6803169194754af13d730a762d9a584133c2b43c0b0f923d28550154bdc7473ba1bc26a45856e4774d8441c26680d751a9d31f00549f0acd2c2099e15a28d86173820c3d87a36185ce0830f61c59b0c2ee158015079e35a7a221091948012e19e2df921563089534926bc55241d6112e4db586340203118475cc29df8c8b1ee158010201ec071a30bcd624e915e5bf290025541e63408baccda468a53b0eb0e158010201ec471a30bd07b4f424648531a24e8a40b18389d878030b88434f544638f385200597c5bf20d1e30c6803128e9c4ec3bf154b65175cc1365f1088b3630bd07b4f424648558c24e8a3a7a03856004c68031509dc191c8b898d63df0c2f50cd3d154b650b30a231c7aeb982642231a2ccca3a93a3d000c5002913bcc3f22c5984ba6696cc90aa67c1af41898b802a4f85746696104cf0ad061710869ea88c71e48565b90ed63051c04b966912ad91400a6bcd582a96112e4d42e61cc2e210d3d5118e3c90acb721dac60b3451c04ba6b112a717b0eb061710854334f596e43b2cc288c71e48d30e60f421048521dac60e15801110947433c7a01c6b2dcd2459a154b089726d90185e83cc68031691af5e95d7301a762f2dc87639a6112e4db202ae354864950c21e08c18d1242b3328e9e80e14801185e83c062d235c869ddc1f8c62cc19a584133c2b40b3b169da97b8c5e13a6c73b3ba22586a8b791c4d1b0c2e704187b0ed8552d945d7304c704cb7211166c617a0f385021d0021173c618d0062d2328ea614eebc4f22c5b34b082678568166e28)) (pS 10 (pS 55 (pS 24 (pS 25 (pS 61 (pC 22647 8 0xc2e8d8e39c29b05645e326b34f448e2bc25d454a52ebb2dd06f04e445858c29ac117e15628d8c2d60f4f448e30825d454e398d2ccd07708ae4f644ab9e51c280d603284f8584634b04119e15a0c2e8d8e3960db04aa72dd06f08ae4f64165d85822a9d94bae30bc13a3638ecb7422583544de23892830bd1b0e3ce158013c00c1ac3b6185ea18d82d3d2cc288c71ed911541212c3b608aa4e15d894009e0175c38d185f04d41e087211045cc68035691947524a761d8d2c1046785688216) (pC 22647 13 0x185d6fc71ea8608c025db2270ac009ab05528af28aaeb8f1a920650906d82604358e18cda46b8ad830a77987e898f5bf3852005b22a483c61ab154b119457825ca2a294185aeb982642232200c5a46b1d56bc2bb2a778413c73cf30b821a920f6038f385600470d61e41f810c552d942e31ec072270ac00aeb982630bd431088230a0f322348ca3a9453bdb93c6b165196eaa52e30460c889215999070f4039b3856004c0d61e20c2d96e5c61c734f5242b25a0d8490a387a0385600412e8956c8a6bcd582a96112e4d52e711ac5a5185d6fc71ea8608c025db2270ac009ab05528af28aaeb8f1a920650906d82603858e18cda46b8ad830a77987e898f0432df9ec478e70a6c8a0311849af3560aa575cc13185d08954a1185079911a4651d549d875bf1e3b6450028c24d79ab0552bae6098c2e844aa508c283cc88038691947532761e3991164b11930e9550ccb72e30460c889215999070f4039b3856004c0d61e21fa19718616d3d552c46544838e65b906d844b936c88ab8d528af04b945505879438528918c3954b65175c30b6098e39a7acb72112a962485993226d88b1650616cb71c7160da7a921592d06c24851c3d01c2b00209744ab64535e6ac154b089726a97388d62d2a30c2f50cd3d2cc288c71ed91400a30935e6ac154aeb982642264d80e12427b12902c70c66b13b0ee118535822fc2ac51b045d1845c628a8c2cc88b3320e0e399369213d01c2b002031691a24ec46358b70ac008100f6038d185d60d1840955079911240b33650906c22ed23449de0ce3160807b1144945175c5c61c88c2f184095609a83c8441173222c74e14d23406277627b3654ec5c0354b65175c5c61c88c2e18ac13507908822e64401ab48ca3a8014329dd91f8962ca2328d86173820c3d876c0c5552e308b325151859911666cb720e285c71c9213d01c2b002844db0d62f2dc18a70aac1a0052428c228a9e8071ab25a0d847142e634018b48c61e9053b0e9511a7a18b44861671cb0796e837184a2ae15003638f18c66063027e104f2d898a845c6185f64541e70ad432004d58118457825ca2a2a93c6810d240ca120dac70c66d235456c1853bcc2394e3e30a6b045f85588c22e30e44e148014d79ab055278c28a2a9623209550b8c3d75cc1321118d0086d2358eac14efb48e2f8b8c29ac117e15623010cf602945d718d1666aa588eb04cb32391461025542e30f691a00512a770727a27be4717c7c2154b65175cc1365b9088b3630bd07b4f42466340219475002793baf239162ca20051849af3560aa575cc132111645936a86322010d2427b1599948023030bd07b48d58a77070be758b0433d89911666520650907154b5991cd9c2b0020c550b8c2da468253bae23b484be358f8830bd52c314b32a171c79c2bb22289400a308a2abae3c6a48194241b609ac70c66035691ad94ee16898b84d3d0c5a2430b043aa55987b138e70ad9180c9aa6ac2a9baec1342263451da13fa903796c4c54614d608bf0ba7aaa5acca88c616038461025cf605151c7248194241b6c82c705289ac35420acc66a93b0e61738f6c88a2422e8c228aaeb8c88b3320eb04da460354009e17ac29dd791d131e0707b11859911a7a920599b28554b11c2cca89071cd9014a26b0d5082b489dfd05736c5c438154b65175c5836098e4084470acd6326d05678d31a34f5242b33290047544630f018aa14efe62f8b2884588670ac008e34b06b25e50906ca40108185e83c12e8956c8a6bcd582a96112e4cc68043691ad5c7eb9853bb213ce31e210583592f284a387a01cd9c2b00230bd07825d35889531a010da468d71faf64ee0e2b8d63d6010cf6258369eac96a40ca120e289073630b3856004c68713baf13daf238d63e1928598d2c104678568)) (pC 22647 8 0x70ac00b2dc876aa5acd9e3490a9212902c6423808750b98d006ad23187a414ef288e618bcb73856005242aa5bd00e3490a41b58c8470086c225c9b64455c6a94d622bc12aa1731a348c61ec5491d830a7778279863e30a6b045f85583c7485583cb741ba991180439217b151c590614f1ce1580165b9e3490a921290106d5321186c8a30935e6ac154b089726917349c62e30a6b045f85588e8670ac00b2dc71a92121daa96b36520242ac642388c204aa85cc680316918c3d30a777a279862e11d8c2d96e38e043960d242b25a0d845ca387a0385600512ad914d79ab0552c225c9a85cf2358b30b385600596ea0e3c6821cb06921592d06c22e5204d62254f2f7938c5ac185b2dc18a38e2c1a48564b41b08b9470f4070ac00a255b229af3560aa5844b9350b9e46b1661670ac00b2dc18aa0e3c6960d242b25a0d845ca409ac44a9e5ef2718b581082c1ac9794241c3d00e6ce15801185c31541e634021b48cf2775c472cebc2b8d63e2810cf621082c1ac96a40ca120e0e6ce1580131a34f544630f3c29de42571ac5884160d64bca120e1e8073670ac008c2f41ed2331a00d4eae23bd64eebc2b8d63dea1859298d2c104678568)) (pC 22647 9 0xc2d96eaa58628e3890a583490906d63211728e1e80e1580144ab64535e6ac154b089726b173c8d62cc2d96e0c51c7160d242b25a0d845ca387a0385600512ad914d79ab0552c225c9a85cf2358b4a4852c1b28423051c3d00e6ce15801185e83c12e8956c8a6bcd582a96112e4cc68031691ad6427c575c7eb9a53bdb45f1ac98b2c1e5ba0de115c9ec8957354862884242c00cd658c457a8ad2431a021e91987d629f940ae73126170435241ec071e70ac008e1ac3985c10d4907b01c79c2b002386b0e2d2114e15485400810d96e1183d88e3524252020e166db228c24d79ab0552c225c9a65cc3c365b9215242aa588c1470b327a01cd9c2b0020436112e4db222ae354a6b115e09550b98d1a4630f62a48ec1853bd5cae358f70aa42a004086cb708c1ec471a9212901070b36d9146126bcd582a96112e4d32e61e19c2b0020433d80e34b06cb720db089726d911571aa52425204d62c962388af04aa85cc68d23187b014ec3b856004086cb73d88e34210921592d48083859b6c8a30935e6ac154b08972699730f0c9464c69608233c2b44614d608bf0ab0e1580102032dcf6038d185d60d2428c2290025541e41b08bac70c66d234929d87040cb77b130b5839218c2520095a4838e41b117b1c70a633d2380c9053e14c2f49038f3856004f1a4852c1948194241b08c34f4c660383d6c0fd23d785738f3d2140e0461ec4c2d4832850728d8e3960f4f5c298ce031eac0fd275e15cde35c242028d8c2f4f448ce3921560f2dd06ec6230947025da2b857aa36185ce0830f61db0c2e90a58308c2308a3809550b8e3d9369213d01c2b002c225c9b64451263401ab48d5b23f5cd29de222f8d63d8d2c1046785681684)) (pC 22631 8 0x108242ac619425c620e1e8073670ac008c2f41e634018b48cf0c864ee902b8d63cc2f49038f385600596e5c63c6aa1924252020d8461638633018b48d12761cc0c2f49038f385200596e5c620d1e30210634018b48ca3a713b0f18cd2c2099e15a292078e30b8c3d87903c71859c2b002cb75071e34b06d3d490948024841b58e18cc070813b0ee1580101c1ec071a30bd07821c87611731a348ca3a6a53b0e90a43b08c32dd24251c3d00f1ce158012835873c754334f596e43b2cd046144630ba43d8730766696104cf0ad0f51d4d8c584707025df89ce7149159a6a3cef2855059881904f856696104cf0ad00e33bbf1a8ccd250db35408756c5363b462dc56a381900cfa0cfc4b34b08267856830a36185ce0830f61db1c1c2b0020353d88e34617a0f0841214c68d2365ba484a40b183c29d876696104cf0ad196ea8631a00d52427b1599948083a5981cd0c2f41ed234009e14ec3b34b0826785683016)) (pS 52 (pC 20833 1 0x334b0826785) (pS 66 (pC 22647 13 0x28d9c2821ce0a0050ec45de318d00c748d474c3da4f85a3608ba308b8c51518598d166641c1c7326d2427a03856004062d23449d88c6b1796e5c621d8e6861770a400a83cf1810831a00c5a4651d389d8730b552c31471c4852c1b2dc836b1908ba308a2a9213d01c2b002864e328d62c314e15583400a308a2a38d4902c9794241b08e285c61e634018b48d16a773c95c5f1695a7a18b448616b07184a2a71cc6966683b845727b2255cf28e14063019327fb02b96c4c551b185ac1e9e891c6104ba8a9c731a599a0ee115c9ec89573ca38501ac06509f0af4553b2975d96e877826744b06849bc471250dd96e5c621d8e6861770a400a83cf1810831a00c5a4651d389d875c651b0c2d54b119461025ca2a38e31a2ccc83ac225c9b64455c79438500d5a4680c549d872a9d94baecb743bc133a2583424de2389286e43b385560d002c9b3c6a484a40b2588e230812aa1718798d0062d23449da8c5f16946518617cb721d966941e634599a30812e5153852005b2278c14a3089726031691a7135cda9dcc62f9d63f2dc18a70ac00a48554b8c228a9e8071a48520dac64238a1718598d0062d234c9dd81f8e62c314e15583400a308a2a38d4902c9794241b08e285c61e634018b48d16a773c95c5f1695a7a18b448616b07184a2a71cc6966683b845727b2255cf28e14063019327fb02b96c4c5185ce3cd82d3d091a30812e5151543644f0058a30ef4dcd822945d710ed8263a22c88c2ec68b33461025541e1173852004f18031691a654eeba2b9d7604710c794185d8d1666cb721da308b34095507845ce148013c600c5a467953bae8ae75d811c431f49030b552c46518409728a8e38c68b3320eb089726d911571e50e1480c018b48d42a77e44785d1b2a962328c204b94547046445999075844b936c88ab8f2870a40600c5a4630f50a9df911e1618aa4808b9911666ca120e2a96b327a01cd9c2b00230f69e80c502774815eff93c5f1f112018a70aac1a0051845151c6a48164bca120d847142e30f31a00c5a468b53b9e4ae2f8b4ad3d0c5a2430b5838c251538e634b3341dc22b93d912ae79470a03180c993fd815cb62628c2e71e6c169e848d18409728a8aa1b227802c51877a6c1294bae391cb741bc13391614a1b8c9b04aa50eee4f6b8e8960ce2185821676a36185ce0830f61e8d86173820c3d87166c) (pS 11 (pC 22647 9 0x30b9c1283c10e43b08b98d006ad2328ea004b0a761d21594211828e1718f4039b3856004617a0f04ba255b229af3560aa5844b9331a00c5a46b42c5776e0e4f5cf29de2819c6b26b8c30bd52f64541e4854009ab16328af04b9454552bae20eb04ce150403c698d1a46ad891d83aa77b727a27547e539330bac1b64541e80135622bc12e515154aeb964b41d6099c2a08078d31a348d3b123b0754ef6e4f44ea8fca72694552d945d70c2f82638f242908823051d04b964512a9af4008100f6070ab1a348d4e823c670715d634a779a471ac994185d71871eaa588c825db224854009ab0552b18457945575c41d6098100f6070ab1a348d60a77184744eb6358f30bac1b64541e8013560aa422e8af28aaeb964b41d6099c2a08078d490326cc68d2356c44f60c469df86576a88e85934a3230bae30e3d1840976c892150029af3560aa56305155d710758260403d89c28c68d235529ded45744f112b8c63e023230a6b045f85583c7185e308b22a0f400a6bcd582a908b945575c644599907582670a3c600c5a46a26332775c7e898f80146126bcd582a95d7304c78e4222c89c2b93678d5431911242b332900460617a0f018b48d78a77070be758b8e8c29ac117e1562a18b8c1183222ccd94241c3d00e6ce15801185e83c062d233ced93ba44ae358f885c6185ea97b22a0f242a004d582a958c845d15e5155d7107582670a8201e35240c9b31a348d7b113d8311a77e195daa23a164cc2eb06d91507a004d582a908ba2bca2abae592d07582670a8201e35240c9b31a348d5b113d8311a77e195daa23a164d28c2eb8c38f08c230812ed91242a00535e6ac154ac64a2abae20eb04c0807b138518d1a46b253bda8ae89e225718c7c04614d608bf0ab17265c61c898d1664422552c464a3a2ae3ca1c2918480c4d79ab012aa1718580c5a46af7c5764ef58278e79f18535822fc2ac154b65175c43b609971874430bb85200541e78c08418d0062d2328ea294eebd2b9162ca2308b8c391185e00535e6ac154825575ca0f08bac9683ac133851e30c68031691a84efa8fd13c98863e30a6b045f85584a328c3076) (pC 22647 15 0x30ba3638e70a08780143b11778c634031d2351d693e14c2e18a38f385600597c1173c69215242b182901074b348956c8a6bcd58294b1a00c5a46b571fb0a7796617a481c79c2b0026340a49e35666031691b2dd242520389d8730b1490c55c6a1738ecbe41bc22b93d912ae6a98af51582c79470a924661649f171996e41a6112e4db220401571ec461751450798d166411d04ba254e149af354a031a46b20d63ea762e30c2d49038e385600596e78d490aa96a404852c1906d63211c04ba255b229af3560aa5844b935cb98730b5240e38e1580165b9e352425202c1ac9683611c04ba255b229af3560aa5844b9354b9874a30b65baa96b32a481c7121524241b58c1470f4070ac00825d12ad914d79ab0552c225c9ac5cc2358b30b5240e38e1580165b9e352425202c1ac9683611c04ba255b229af3560aa5844b9354b9874a326e0c5524045c552dae242a005358b1845794758265951c89e50e1430f31a0101a46a13baf23a275e47250fc5f271596ea8631a01012427b1599948083a5981cd0c2f41ed234009e14ec3985a92071c70ac00b2dcf1a921552d48090a58320dac6423809744ab64535e6ac14a6a52c3985d6fd49038f6c89c2b50c801356046115e09728a8aa4f1a920650906d638633018b48d6277987e538b5bf3852005b2278c3562a97490119457825ca2a2945d7304c844644020348d63a30b56bc2bb2a7796fc616a481c71911666cb720daa9623209728e3089726d9144a8ab935e6a94009e50e14ae56308c62e20c8c2d49038e385600596e78d4909480b06b25a0d847012e8956c8a6bcd58294cca5874a6e3030b8202920f6038f385600470d61e4121594211828e16fcf4039b3856004617a0f04ba255b229af3560aa5844b9302018d1a46b551fd8393d73e53bda299c6bd32a96ca16fc72270ac008100f1abae6099089936a86490948023030bd8e283cc66d235456c1853b166061710869ea88c71e70a400b2f8b7e41a3c618d006251d389d877e2a96ca2eb9826cbe211166c617a0f69e848cc6804028ea004f2775e4722c5be144614d608bf0ab018b49061608022ef6271ce1490ac69a4796f242a41631019027c2985c10d4907b01c79c2b002386b0f21a7a18b448616080f6271ce1490ac6996f242a41631018f27fb617cb62629c2b0020433d88e34617a0f69e848c90a63465ba484a40b183c9d878630bd4334f4230a231c7b2dc83463459994752427a0018a004f2761cc0c2c102921ec4e39c2a30a0326bdab0aa6eb96472dd06f04e48548025445ec718cf48ee997495d179290acb708c2484b8c41c3d00e6ce1580128358730bae3292071e8c24d79b05b2280124b1878c5bf185f64541e70ad432004d58118457825ca2a2a93c6a48194241b58e18cc070d235546d993bcc3f29c7985d6fd49038f4613644e148014d79ab055278c28a2eb812ac13211045cc88031691ac7560a761dfa30935e2a96ca200575cc131c88c2f50c42208c283cc8803869194751db93d630a762ca32dcc88d3d52424856661242e31070f4039b3856004d0d61cc2eb8ca481c7a30935e6c16c8a00492c61e3220c0c2c0e28d9ec4e39c2b4f448e30825d6460326bdab0aa5456eba48328506f04ec718cee195e4745e4b8484614d608bf0ab0dd01a7aa23185d214876b1828e025cb2a38f4d79b05b2280138b18730bd4334f4b30a231c7a30935e6c16c8a004b2c61cc230a6b045f85587a6c12a943bb93dae3a258338861609da8d86173820c3d876c)))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exterior n)
 (dg:n.secondNumerator%1=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=613*(2*n.terminalDenominator+n.finalSource)-512*n.finalSource-700*(n.secondNumerator-n.firstDirection)+44*(n.leading-n.leading%2)+788*(n.secondNumerator-n.secondNumerator%2)+1000*0+184*0-1000*0+300*n.middle := by
 by_contra! bad
 have f0:=_q17 pr
 have f1:=_q51 pr
 have f2:=_q52 pr
 have f3:=_q18 pr
 have f4:=_q0 pr
 have f5:=_q6 pr
 have f6:=_q7 pr
 have f7:=_q8 pr
 have f8:=_q9 pr
 have f9:=_q12 pr
 have f10:=_q24 pr
 have f11:=_q29 pr
 have f12:=_q23 pr
 have f13:=_q19 pr
 have f14:=_q20 pr
 have f15:=_q1 pr
 have f16:=_q21 pr
 have f17:=_q4 pr
 have f18:=_q53 pr
 have f19:=_q54 pr
 have f20 : (0 <= (-n.effectivePole)+(-((n.effectivePole+1)/2))+n.wronskianOrder \/ (0 <= (-n.effectivePole)+(-2)*n.firstDirection+(-n.leading)+n.wronskianOrder /\ 0 <= n.effectivePole+(2)*n.firstDirection+n.leading+(-n.wronskianOrder))) := by
  have aux:=pr.polar_exact;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f21:=_q55 pr
 have f22:=_q31 pr
 have f23:=_q10 pr
 have f24:=_q11 pr
 have f25:=_q32 pr
 have f26:=_q28 pr
 have f27:=_q13 pr
 have f28:=_q5 pr
 have f29:=_q14 pr
 have f30:=_q2 pr
 have f31:=_q25 pr
 have f32:=_q15 pr
 have f33:=_q16 pr
 have f34:=_q27 pr
 have f35:=_q3 pr
 have f36:=_q56 pr
 have f37:=_q34 pr
 have f38 : 0 <= (2)*n.determinantRoot+n.firstDirection+(-n.secondNumerator) := by
  clear * - sr;omega
 have f39 : 0 <= (-1)+(-88)*(n.leading/2)+(-101)*n.finalSource+(-700)*n.firstDirection+(-1576)*(n.secondNumerator/2)+(-300)*n.middle+(700)*n.secondNumerator+(-1226)*n.terminalDenominator := by
  clear * - bad;omega
 have f40:=_g n.effectivePole
 have f41:=_h n.effectivePole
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
 have f48:=_e n.leading
 have f49:=_d n.leading
 have f50:=_e n.secondNumerator
 have f51:=_d n.secondNumerator
 have f52:=_a (n.secondNumerator/2)
 have f53:=_a (n.leading/2)
 have f54:=_a n.secondCoefficient
 have f55:=_b n.shiftedRoot
 have f56:=_b (n.leading/2)
 have f57:=_b n.determinant
 have f58:=_c 1 (-2) n.polarOrder rfl
 have f59:=_a n.firstCompanion
 have f60:=_c 1 (-2) n.determinant rfl
 have f61:=_b n.terminalDenominator
 have f62:=_c 1 (-2) n.shiftedRoot rfl
 have f63:=_c 1 (-2) n.firstNumerator rfl
 have f64:=_c 2 (-3) (n.leading/2) rfl
 have f65:=_b ((n.effectivePole+1)/2)
 have f66:=_b (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)
 have f67:=_c 1 (-2) (n.leading/2) rfl
 have f68:=_b (n.secondNumerator/2)
 have f69:=_c 1 (-2) n.crossOrder rfl
 have f70:=_b n.firstNumerator
 have f71:=_c 1 (-2) n.firstCoefficient rfl
 have f72:=_b n.secondCoefficient
 have f73:=_b n.crossPolynomial
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 5 (.branch 4 (.leaf n.determinant) (.leaf n.determinantRoot)) (.branch 6 (.leaf n.effectivePole) (.leaf n.finalSource)))) (.branch 10 (.branch 8 (.leaf n.firstCoefficient) (.branch 9 (.leaf n.firstCompanion) (.leaf n.firstDenominator))) (.branch 12 (.branch 11 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 13 (.leaf (n.secondNumerator/2)) (.leaf ((n.effectivePole+1)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf n.initialSource) (.branch 16 (.leaf n.leading) (.leaf n.middle))) (.branch 19 (.branch 18 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)) (.leaf n.polarOrder)) (.branch 20 (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))) (.leaf n.secondCoefficient)))) (.branch 24 (.branch 22 (.leaf n.secondDenominator) (.branch 23 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 26 (.branch 25 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 27 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) (_zz8 (_zz8 f0 f1 f2 f3 f4 f5 f6 ⟨f7,f8⟩) (_zz8 f9 f10 f11 f12 f13 f14 f15 ⟨f16,f17⟩) (_zz8 f18 f19 f20 f21 f22 f23 f24 ⟨f25,f26⟩) (_zz8 f27 f28 f29 ⟨f30,f31⟩ f32 f33 f34 ⟨f35,f36⟩) (_zz8 f37 f38 f39 f40 f41 f42 f43 ⟨f44,f45⟩) (_zz8 f46 f47 f48 f49 f50 f51 f52 ⟨f53,f54⟩) (_zz8 f55 f56 f57 f58 f59 f60 f61 ⟨f62,f63⟩) (_zz8 f64 f65 f66 ⟨f67,f68⟩ f69 f70 f71 ⟨f72,f73⟩))
end Sm740exterior
namespace Sm741zero
open ugQ
private def tbl:=(f 18 (f 9 (f 4 (f 2 (f 1 (j (g S)) (j (g (d A G)))) (f 3 dk bk)) (f 6 (f 5 (j (g ad)) (j bb)) (f 7 aJ (f 8 bB (j (g (d P (l (2) 23)))))))) (f 13 (f 11 (f 10 (j b2) (j (g (d bM (l (2) 19))))) (f 12 (j (g (d (d ab aO) D))) b4)) (f 15 (f 14 (j (g (d (d (d (d A am) ax) aA) ah))) (j (g (d bd aN)))) (f 16 (j (k (g (d (d az aA) F)) (g (d bT H)))) (f 17 aG (j (g (d (d ac aC) ae)))))))) (f 27 (f 22 (f 20 (f 19 (j (g (d (d (d V ax) ao) H))) (j (k (g (d (d (d A bh) aw) S)) (g (d (d (d a5 bh) S) D))))) (f 21 (j (g (d (d (d (p 11) aa) S) (l (4) 18)))) cL)) (f 24 (f 23 cY (j (g (d (d (d E aR) ax) H)))) (f 25 (j (k (g (d (d (d (d A aa) ax) H) (l (2) 22))) (g (d (d (d (d aa aL) K) H) (l (2) 22))))) (f 26 (j (g (d (d (d (d (d (d (d (q (p 1001)) a9) bw) bR) (l (-418) 9)) (l (-764) 12)) (l (418) 21)) (l (-982) 22)))) aV)))) (f 31 (f 29 (f 28 (j (k (g aM) (g (d (d (d bW U) aM) T)))) (j (g (d (d A (l (-2) 16)) au)))) (f 30 (j (g (d ba K))) (j (g d0)))) (f 33 (f 32 aT aW) (f 34 (j (k (g av) (g (d z ah)))) (f 35 (j bS) aQ))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 20838 11 0x842f062e35abb6625c9b1fabd6604884e51a7286602022118b3cb2572fdb2383610bc18b8d6aed989726c7eaf598122139469ca19808088462cf2c95cbf6c8e0d2462591d5e1230842728d39572ca439892834810110784ee802fa7e9d2b89ac8eaf2e2195c2c6312b8aab091842139469cab96521cc4941a4c7c10110804ee802fa7e9d2b89b10c4948726c7eaf5981230842728d394d6866020220f8b3cb2572fdb23834942040e004770b00c49c299452102591a9e94d4584e8b7035ad0cc63e0748846308e822a84f63f21fea2624a420472756047cd139413945c5b81ad686631f03a44235127c967bf13dab2384494218b623985312c8eaf091842139469cab96521cc02022ed2dd013d3fc24713591d5e5c432b858c62682a8f9a272ae59485c4e4eac42109d2506931f040442213afc17d6fe317cdc6c431341547cd139572ca431f7275621084e9283481011085f82fc09b3fe317cdf34942040e004770b00f3663f50c47b0af8c49c299411847591700c7c0ea5822eb338531270a6504611d645c031f03a9608bacce14931fa8623d857cc0c49c299411847147700d6929d91ab12506931f03a44209670ac7ea188f615f1893853282308e28ee01ad253b235624a0d263e07488412ce158fd4311ec2be24624e14ca08c23ac8b809289606931f03a441a9670ac7ea188f615f1893853282308eb22e024a2581a4c7c0e9106a59c2b1fa8623d857c49826)
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .zero n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*1+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*1-154*0-783*0+21*0 := by
 by_contra! bad
 have f0:=_q17 pr
 have f1:=_q35 pr
 have f2:=_q36 pr
 have f3:=_q0 pr
 have f4:=_q6 pr
 have f5:=_q7 pr
 have f6:=_q8 pr
 have f7:=_q22 pr
 have f8:=_q12 pr
 have f9:=_q30 pr
 have f10:=_q1 pr
 have f11:=_q4 pr
 have f12:=_q38 pr
 have f13:=_q39 pr
 have f14:=_q10 pr
 have f15:=_q11 pr
 have f16:=_q2 pr
 have f17:=_q3 pr
 have f18:=_q26 pr
 have f19:=_q40 pr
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
 have f26:=_h n.effectivePole
 have f27 : (0 <= (-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))) \/ 0 <= (-1)+(-((n.effectivePole+1)/2))+(-n.middle)+(-(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))+n.wronskianOrder) := by
  clear * -;omega
 have f28 : 0 <= 1+(-2)*(((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)+(max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)) := by
  clear * -;omega
 have f29:=_d n.leading
 have f30:=_f n.secondNumerator
 have f31:=_a (n.secondNumerator/4)
 have f32:=_a (n.leading/2)
 have f33:=_b (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)
 have f34:=_c 1 (-2) (n.secondNumerator/2) rfl
 have f35:=_b (n.secondNumerator/4)
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstDenominator))) (.branch 10 (.leaf n.firstDirection) (.branch 11 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (n.secondNumerator/4)) (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.leaf n.leading))) (.branch 16 (.leaf n.middle) (.branch 17 (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1))+1)/2)) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-1)))))) (.branch 21 (.branch 19 (.leaf n.resultantDirection) (.branch 20 (.leaf n.secondCoefficient) (.leaf n.secondDenominator))) (.branch 22 (.leaf n.secondNumerator) (.branch 23 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) (_zz4 (_zz8 f0 f1 f2 f3 f4 f5 f6 ⟨f7,f8⟩) (_zz8 f9 f10 f11 f12 f13 f14 f15 ⟨f16,f17⟩) (_zz8 f18 f19 f20 f21 f22 f23 f24 ⟨f25,f26⟩) (_zz8 f27 f28 f29 f30 f31 f32 f33 ⟨f34,f35⟩))
end Sm741zero
namespace Sm741one
open ugQ
private def tbl:=(f 20 (f 10 (f 5 (f 2 (f 1 a3 (j (g (d A aa)))) (f 3 (j (g S)) (f 4 aJ aZ))) (f 7 (f 6 (j (k bf (g bq))) (j (g (d (d J (m 6)) (l (2) 13))))) (f 8 (j (g (d bd ap))) (f 9 (j (g (d (d (d ac ab) aE) S))) (j (g (d (d (d az ak) ad) K))))))) (f 15 (f 12 (f 11 (j da) aG) (f 13 (j (g (d (d ac aw) G))) (f 14 (j (g (d (d (d V ad) aP) K))) (j (g (d (d (d (p 10) J) ay) (l (4) 12))))))) (f 17 (f 16 (j (g (d (l (-2) 9) S))) (j (g (d bh K)))) (f 18 (j (g (d (d (d M aR) ad) K))) (f 19 (j (g (d J bL))) (j (k (g (d dr bL)) (g (d (d (d (d J aE) aH) K) bL))))))))) (f 30 (f 25 (f 22 (f 21 (j (k (g (d dr bL)) (g (d (d (d (d (p 7) a8) (l (5) 8)) K) (l (8) 15))))) (j (g (d (d (d (d (d (d (d (q (p 847)) a9) bw) (l (-254) 5)) (l (-418) 8)) (l (-764) 10)) (l (418) 14)) (l (-982) 15))))) (f 23 (j (g (d ba aH))) (f 24 (j (g (d (d E (l (4) 10)) K))) (j cw)))) (f 27 (f 26 aW (j (k bc cl))) (f 28 (j c8) (f 29 (j cn) bg)))) (f 35 (f 32 (f 31 (j bQ) (j (k (g (d al ak)) (g (d M ab))))) (f 33 (j (k (g U) (g cu))) (f 34 (j (k (g (d (d B ax) a2)) (g (d (d A aL) aO)))) (j cD)))) (f 38 (f 36 (j dG) (f 37 (j (k (g (d af ak)) (g (d E ab)))) (j bS))) (f 39 (j cp) (f 40 (j (k (g (d B P)) (g a5))) (j (k (g (d A U)) (g (d B G))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pC 16742 19 0x6b8ef909e64134c032a922292b856065bf838f79089d3146b0298478196151a789fa394b0250a8419444f0a479f8b9927a78d516c0fa213a8819444e52aa4f5313514c3c87c0b38331322282b85a8a6189b90067e855111415c2cc8943e8852c09430e336a10650b484dcc8ae32d2c6bc8427d0b3c116018053c4d09dcbcc221f858523e0d71e42325be3e09b02984781954d8570af2109f0410a2d806014f132203032dfc1c7bc844e98a35814c23c0cb0a8d3c4d4530d81c82a60ca227e8d00aea7ea93ecdf82e5e5250a8416444ee3a3507e9f9b514c3f044cb3a3c0cf2082b85a8a61e4019fa15289911415c2bc842545f42cf30f210420a61684ea8a61e4226444cbc36e553819f5169570b32544e5e6110fc2c2912df1ea2d81f042662985802b5c213cc51698066134450570bae109e628b4c03309a2282b8514991e845df2108230af1f28ac0bbe4ee8d4c23c0cf9904a8ae1554b00e342e50a84193a4e409e7a8fd1f4c47b44e342a11516c0f4ea2065113d64f53131aa298581e435c51819f82144454d570b139798443f0b09df277e082145b00c029e2603ed71456046d1454b68f71f08a8b605300cfa692b8596d1ee3e11516c0a6019f4d2570a29e6b84e88630f8574a2d300cfa509a2262b8551698067d284d11315c28a4ce39a96c4430ad843d1d81f3146a6019e6a144454daa8fd2c4b4066c0116c2b2a6382117c2b0516c0a6016f4a14444e570b4c70422f8560a2d814c02de9428889cae1698e0845f0ac0528)
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .one n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*1+1<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(1:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+1 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+1 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*1+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*1-154*1-783*0+21*0 := by
 by_contra! bad
 have f0:=_q17 pr
 have f1:=_q41 pr
 have f2:=_q0 pr
 have f3:=_q8 pr
 have f4:=_q9 pr
 have f5:=_q30 pr
 have f6:=_q1 pr
 have f7:=_q10 pr
 have f8:=_q5 pr
 have f9:=_q14 pr
 have f10:=_q57 pr
 have f11:=_q2 pr
 have f12:=_q3 pr
 have f13:=_q26 pr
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
 have f22:=_d n.leading
 have f23:=_f n.secondNumerator
 have f24:=_a (n.secondNumerator/4)
 have f25:=_a (n.leading/2)
 have f26:=_b n.secondNumerator
 have f27:=_b (n.secondNumerator/2)
 have f28:=_a n.secondCoefficient
 have f29:=_b n.crossPolynomial
 have f30:=_b n.determinantRoot
 have f31:=_c (-3) 2 n.firstCompanion rfl
 have f32:=_b n.terminalDenominator
 have f33 : (0 <= (-2)+(n.secondNumerator/2)+(-2)*(n.secondNumerator/4) \/ 0 <= 1+(-(n.secondNumerator/2))+(2)*(n.secondNumerator/4)) := by
  clear * -;omega
 have f34:=_b (n.secondNumerator/4)
 have f35:=_c 6 (-7) n.determinant rfl
 have f36:=_c (-4) 3 n.firstCompanion rfl
 have f37:=_c 1 (-2) n.leading rfl
 have f38:=_c (-3) 2 n.firstDirection rfl
 have f39:=_c (-2) 1 n.finalSource rfl
 have f40:=_c 1 (-2) n.terminalDenominator rfl
 exact cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (n.leading/2)) (.leaf n.crossOrder)) (.branch 3 (.leaf n.crossPolynomial) (.leaf n.determinant))) (.branch 6 (.branch 5 (.leaf n.determinantRoot) (.leaf n.finalSource)) (.branch 7 (.leaf n.firstCoefficient) (.leaf n.firstCompanion)))) (.branch 12 (.branch 10 (.branch 9 (.leaf n.firstDirection) (.leaf (n.secondNumerator/2))) (.branch 11 (.leaf (n.secondNumerator/4)) (.leaf n.leading))) (.branch 14 (.branch 13 (.leaf n.resultantDirection) (.leaf n.secondCoefficient)) (.branch 15 (.leaf n.secondNumerator) (.leaf n.terminalDenominator))))) (_zz8 (_zz5 f0 f1 f2 f3 f4) (_zz5 f5 f6 f7 f8 f9) (_zz5 f10 f11 f12 f13 f14) (_zz5 f15 f16 f17 f18 f19) (_zz5 f20 f21 f22 f23 f24) (_zz5 f25 f26 f27 f28 f29) (_zz5 f30 f31 f32 f33 f34) (_zz6 f35 f36 f37 f38 f39 f40))
end Sm741one
namespace Sm741three
open ugQ
private def tbl:=(f 16 (f 8 (f 4 dY (f 6 dc (f 7 (j (k (r (g J) bf) (r (g cj) (g bq)))) dh))) (f 12 cB d3)) (f 24 (f 20 (f 18 dE (f 19 (j c5) (j bZ))) (f 22 (f 21 (j (g b3)) (j (g cf))) (f 23 (j (g dw)) (j (g dT))))) (f 28 (f 26 (f 25 (j (g (d (d (d (d (d (d (d (p 782) a9) (l (-154) 3)) (l (-254) 5)) (l (-418) 9)) (l (-764) 11)) (l (418) 19)) (l (-982) 21)))) dy) (f 27 (j (g (d (d E (l (4) 11)) aC))) (j cW))) (f 30 (f 29 (j cD) (j (k (g (d E ac)) (g (d af az))))) (f 31 (j c8) (f 32 (j (k (g (d E aF)) (g (d af V)))) a7))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pS 15 (pC 22101 7 0xc2dd536631c5345d45008c8097b27c0655806d4d47870c3b689f3dc378ba5370be30b754d98c714d175140232f60650b1315601b4e0e187e8845ae324536423aa6d10b1320a20a91417b032ac036a09c30e2697b4f4844f79ae14d2496b8c94840a9140195607bcdf825774927d1e7c8422d719229b211b442c4c82882a4505ec0cab00da7a70c3c8a2f73009ac2ecd98232024b83784d4d484453585baa31d1417b032ac1001bb593ecf2d85846908a51d536631d648a692e858990514505ec0cab00da9270c389a5ed3d2113de6b8534925ae3252102a450065581ef37e095dd249f479f2108b5c648a6c846d10b1320a20a91417b032ac0369e9c30f228bdcc026b0bb14d98232024b83784d4d484453585baa31d1417b032ac1001bb593ecf2c840469096b94a192616ea9a714d858990514505ec0cab00da9270c389a5ed3d2113de6b8534925ae3252102a450065581ef37e095dd249f479f2108b5c648a6c846d10b1320a20a91417b032ac0369e9c30f228bdcc026b0bb36608c8092e0de1353521114d616ea8c74505ec0cab04006ed64fb3cb61611a42294754d98c759229a4ba162641451417b032ac036a49c30e2697b4f4844f79ae14d2496b8c94840a9140195607bcdf825774927d1e7c8a30b754d98c714d8589905145008cbd8195601b4e4e187917b9804d617628c) (pC 22358 10 0x432014ca50f29c1cc39534e18b305946c160914482db0195500cd492c3db93d37a00be3b1ec16a70e54d4c61d62451b20845d058948244129120b6c06554033524b0c3946c822e04da25204c59728a18950b3cf34e4160914480195500cd4826c3ad93d462ca364117026d1290262cb9450c4a859e79a722406f80caa820961fa11d462e00df08d146b5341625111259718948204a4482db0195503f2c30ef92305b95353187146c8241625209129c04a4482db0195500cd412c30e90a10459729c189146b953544162520914480432db0195500cd412c30e51a10cb8136894873165ca7062542cf3cd39058245120065540335209b0eb64f518b28d0865c09b44a4398b2e538312a1679e69c8901be032aa082587e847518b8037c23451ad4d05894444965ca7062512010cb6c065540fcb0c3be4841165ca7062451ad5105894824512010cb6c065540334f4b0c3a470c1610c805328e5461c93943c730a2d62441051b058245120b6c06554033544b5527aef10fd363d82c21a411451ca9a98c3ac48a348ba0b129048a2416d80caa8066a49618728d9045b69b44a4098b2e514312a1679e69c82c122890032aa019a904d875b27a8c5a4208b2e31228d9046a882c4a41220948905b6032aa019a7a5861d21418bdcc026b0ad982c21900a651ca8c39272878e6145ac48820a360b048a2416d80caa8066a896aa4f5de21fa6c790404348259728a189305b95347146c162520914482db0195500cd492c30e51b208b8136894813165ca2862542cf3cd39058245120065540335209b0eb64f518b28d9045c09b44a4098b2e514312a1679e69c8901be032aa082587e847518b8037c23451ad4d05894444965c625208129120b6c065540fcb0c3be4841165c62451b208d51058948244129120b6c065540334f4b0c3a428bdcc026b0ad982c21900a651ca8c39272878e6145ac48820a344ea2416d00caa8066a613a247a9351e7b05b9535318714689d4480434c02da0194162515500cd3c2c30ee982c21a411451ca9a98c3ac48a348ba0b129048a2416d80caa8066a49618728d9045b69b44a4098b2e514312a1679e69c82c122890032aa019a904d875b27a8c5a460b72a6a630e28d82c4a41228900865b6032aa019a725861d21045971894822db3544da24e50f1cb04a146c160914480195500cd492c3aa85f318b6c5060a))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .three n)
 (dg:n.secondNumerator%2=0) (sr:4*1-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*1+21*0 := by
 by_contra! bad
 have f0:=_q0 pr
 have f1:=_q6 pr
 have f2:=_q7 pr
 have f3:=_q9 pr
 have f4:=_q22 pr
 have f5:=_q24 pr
 have f6:=_q29 pr
 have f7:=_q19 pr
 have f8:=_q1 pr
 have f9:=_q4 pr
 have f10:=_q11 pr
 have f11:=_q13 pr
 have f12:=_q5 pr
 have f13:=_q2 pr
 have f14:=_q15 pr
 have f15:=_q16 pr
 have f16:=_q3 pr
 have f17:=_q26 pr
 have f18:=_q42 pr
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
 have f25:=_d n.leading
 have f26:=_f n.secondNumerator
 have f27:=_a (n.secondNumerator/4)
 have f28:=_b n.firstNumerator
 have f29:=_c 3 (-4) n.determinant rfl
 have f30:=_b n.firstDirection
 have f31:=_c 3 (-4) n.determinantRoot rfl
 have f32:=_b (n.secondNumerator/4)
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (n.leading/2)) (.leaf n.crossPolynomial)) (.branch 3 (.leaf n.determinant) (.branch 4 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 8 (.branch 6 (.leaf n.finalSource) (.branch 7 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 9 (.leaf n.firstDenominator) (.branch 10 (.leaf n.firstDirection) (.leaf n.firstNumerator))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (n.secondNumerator/4)) (.branch 13 (.leaf n.initialSource) (.leaf n.leading))) (.branch 15 (.leaf n.middle) (.branch 16 (.leaf n.polarOrder) (.leaf n.resultantDirection)))) (.branch 20 (.branch 18 (.leaf n.secondCoefficient) (.branch 19 (.leaf n.secondDenominator) (.leaf n.secondNumerator))) (.branch 21 (.leaf n.shiftedRoot) (.branch 22 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) (_zz4 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 f15) (_zz8 f16 f17 f18 f19 f20 f21 f22 f23) (_zz8 f24 f25 f26 f27 f28 f29 f30 ⟨f31,f32⟩))
end Sm741three
namespace Sm741high
open ugQ
private def tbl:=(f 39 (f 19 (f 9 (f 4 (f 2 (f 1 cx bm) (f 3 a3 (j bb))) (f 6 (f 5 a0 aU) cV)) (f 14 (f 11 (f 10 ck (j cM)) (f 12 (j dC) (f 13 dA dZ))) (f 16 (f 15 (j dx) dV) (f 17 cZ (f 18 (j c7) df))))) (f 29 (f 24 (f 21 (f 20 ct cP) (f 22 cJ (f 23 (j da) aG))) (f 26 (f 25 (j (g (d (d a2 U) ah))) (j (g (d b5 av)))) (f 27 (j (k (g (d aj ah)) (g (d ah D)))) (f 28 (j (k (g (d aj T)) (g (d av T)))) dL)))) (f 34 (f 31 (f 30 (j (g (d (d ak (l (-2) 8)) L))) (j (g c2))) (f 32 (j (g (d (d az ag) aK))) (f 33 (j (g (d (d aj (l (2) 24)) aI))) (j (g (d (d (o 4) (l (-2) 24)) aB)))))) (f 36 (f 35 (j (g (d (d (d aF aA) au) W))) (j (g (d (d (d V aq) aM) F)))) (f 37 (j cX) (f 38 (j (g U)) (j (g (d (l (-2) 12) W))))))))) (f 58 (f 48 (f 43 (f 41 (f 40 (j (g (d (l (2) 12) F))) (j (g (d cz F)))) (f 42 (j (g (d (d (d (d (d dz bR) (l (-418) 10)) (l (-764) 13)) (l (418) 20)) (l (-982) 24)))) (j c1))) (f 45 (f 44 (j (k (g H) (g (d (d a8 H) an)))) aX) (f 46 (j (g (d (d E (l (4) 13)) F))) (f 47 aW (j cn))))) (f 53 (f 50 (f 49 (j bz) (j dH)) (f 51 (j bQ) (f 52 aQ bg))) (f 55 (f 54 (j c6) (j b0)) (f 56 (j cw) (f 57 (j dW) a6))))) (f 68 (f 63 (f 60 (f 59 (j (k (g (d A aM)) (g (d B au)))) (j cC)) (f 61 (j (k (g (d (p 12) L)) (g (d (q (p 13)) ae)))) (f 62 (j (k (g (d (p 4) K)) (g (d bA S)))) (j (k (g (d (p 4) F)) (g (d bA W))))))) (f 65 (f 64 (j dG) (j (k (g (d E an)) (g (d af ai))))) (f 66 (j (k (g (d A aK)) (g (d B ar)))) (f 67 (j (k (g (d af D)) (g (d E T)))) (j (k (g (d (p 10) aF)) (g (d (q (p 11)) V)))))))) (f 73 (f 70 (f 69 (j (k (g (d (p 7) F)) (g (d (q (p 8)) W)))) (j (k (g (d (p 4) aj)) (g (d bA (o 4)))))) (f 71 (j dQ) (f 72 (j (k (g (d (p 10) P)) (g (d (q (p 11)) J)))) (j (k (g (d (p 5) K)) (g (d (q (p 6)) S))))))) (f 75 (f 74 (j (k (g (d M aK)) (g (d al ar)))) (j (k (g (d (q (p 14)) aE)) (g (d (p 13) ad))))) (f 76 (j (k (g (d (p 10) F)) (g (d (q (p 11)) W)))) (f 77 (j (k (g (d (p 7) an)) (g (d (q (p 8)) ai)))) (j (k (g (d (d E aH) ao)) (g (d (d af ay) ag)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pS 43 (pC 22374 6 0xad763e58046382870482956de0b89461e316d0d385960690e08c5e1658046120705f2d245337690a2d3d1a521b782e251878c5c534f552793899182b58d26c7a580e582310e04814a9b781709430f1a1a587960690e08c5e17041a7cb4915456bb1e118e0a1c12b241b782ec3c62deda7998aece264346df40c4b70b78173c012cc2dc) (pS 46 (pC 16737 1 0x1778025985) (pS 36 (pC 20838 3 0x21ce0be5a48a66ed214b3953d69e8d29211a4836f05c4a30f18b9d549ee69c4b6fa0625b85bd4920d3e555021c23490382dbc1761e316c6d3d54576712dbe81896e16f34) (pS 48 (pC 20833 1 0x2581a438231785) (pS 47 (pC 20833 1 0x36fa0625b85) (pS 26 (pC 22293 3 0xd248b9c72580e58b520d2ed9092ce2a7b460439222889f294a9b781730f296b27b4d2fb87ecbcf22e71c2d4834bb6424b38a9ed1896031610e98a6de05cc3c52a8c789ecb4bd01fc9fb87e8bd388d24672580e58b508baed9092ce2a7b46043922288a0d1f294a9b781730f296b27b4d2fb87ecbcf19c2d422ebb6424b38a9ed1896031610e98a6de05cc3c52a84789ecb4bd01fc9fb87e8bd38b6) (pS 49 (pC 22289 1 0x2b88d26c7a580e590e04394a9b781709430f181a587) (pS 50 (pC 22289 1 0x9906b9c71612b88b5355a580e60d2542987) (pS 51 (pC 22289 1 0x12c0118240692cccf9549ca65768850728b08dbc4c80b9879052f444f4d8b) (pS 17 (pC 22647 21 0x268324cc294dcb229301c59e01030b9b2092854d5a02e114307902961d4dc268324cc2a8a17364152c8a4c07166ad0173078d297907e498b36bc298578081ba3e5184155913923241bf90b6b902ec1e2178054e14c92534e2f434a26aaec3d072e4e616069e95464446855ca8639ab40bb07885ea95385d4c94d38d324205e166b530a26aaec3d071632e48c91e0206e92d46045642dab40b88a307a495385983249c53124f4aa4b28c847d73441458e2a3cb26d0d1449ab405c22846aa4f7952f2e58c92615e0191b126899462e6c455646478e2ec72a3f434a2605784962648c927146466209e9544e51908fae68828b1c547964da1a28935c891405c96891da54bcb8c2456209ae405c5281924c52c3c51924c2e20ac8c8f1c5e86944d55de1209d87b0730b050837e42d47ca50e1cf0055503173682563951fa1864822b216d7205d83d3f593d0a9c4bf19264c07147a551f1464268b9a20a2c7151e5936868a24d7202e11430792aa93de54bcb7c7a5537819633b9aa2621b394614d8c92f4a5374980e28d7281951684d173441458e2a3cb26d0d144a056c3b9374c2bc0319c1ad1328c5cda0aac89c9192485b5791901760f402a70b06aa6ef00318c29924c2e24ac8c8f1c5e86944d55d87a0e5c9c0d3d2a8cd0ac5d0d1b5681710bd52a70a64930b892b2323c717a1a58e809c2c92c1163d47e959c620e5c93c032340dd1328c08a992485e0f35681765d910d3442bb4c2a7131c6496466209e9544e51909a2e6882891f1c51608d5a02e65d88850297a2279362e30c92617105646478e2f434a26aaec3d0714562e868dae40b885e215385826b945d1e9432ea2d2918c93976c2040c84d173441448f8e28b0402e44aa5df91c9b16ec649a1a51330a22355721717597783c44232ca4482b61ef1cc2d9e5e120eac94c2c0d3d2a8c888d47e86192155d0ab950c7485b5681760f10bd42a70a649c4909a112923e38a2c12e4d0347a528ca854d5a02e1141e152c39926534714b1c547b430556b9339506390347a528c885d4506ad01732ed8409a54b0fa9929a71a64840bc2cd6a62c11c63c0525a8c09a5cda0958e547944b0af495c4cc2250c938927a55259464228b9a48f8e28b04589b0f2d29977892440e9032e50ec2c93a416388ab0b20b0458f51fa56718838269725037488a2af00648387216d5a05d83c42f30a9fd62b98c4c745d1e94386a4429116090321345cd1050726324c8532ed83e220405d87881c3216a4452870e7802aa818b9b412b1ca8fd0c32411590b6ad02ec1e9fac9e854e2691191844d85324e5d891584013448f8e28b04bc220999190347a55139450f1961e332ec48ac2059e14a022891f1ce8c9290a61e2a221a11cf431c32490b8e2d976c2059e107023c6b90171454d2961d608e7a2aa547b4ac71841c09a14558826b901708a06497054b0f30b883a80b2323c71a64870bc2c12c1350071832489a2429976c1f11006fca1761e006fc85a8f94a2615e02062e6d055644e48c9242dae40bb07a053857e3248839e9547c5195cd105127038a2c11ae405c22860f1c52eaa4f26c5be3d3c3b3a3d294dc64910735ca06545ab9a20a24e0714582304d87729383b6324185e15c1b84d2615e018ce899462e6d055644edac72a3f434a25c57849625b1a8c9041e6156464c0e2c8cae6d049abc0bb079455a53853668) (pC 22289 1 0x349488666a4c1229603947ca532bb4428b38a9e5a6d1a2926de05c250c3ca5549ef34bcb)))))))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .high n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*0+21*0 := by
 by_contra! bad
 have f0:=_q17 pr
 have f1:=_q43 pr
 have f2:=_q18 pr
 have f3:=_q0 pr
 have f4:=_q6 pr
 have f5:=_q7 pr
 have f6:=_q8 pr
 have f7:=_q9 pr
 have f8:=_q22 pr
 have f9:=_q12 pr
 have f10:=_q20 pr
 have f11:=_q1 pr
 have f12:=_q21 pr
 have f13:=_q4 pr
 have f14:=_q44 pr
 have f15:=_q45 pr
 have f16:=_q10 pr
 have f17:=_q11 pr
 have f18:=_q28 pr
 have f19:=_q13 pr
 have f20:=_q5 pr
 have f21:=_q14 pr
 have f22:=_q57 pr
 have f23:=_q2 pr
 have f24:=_q25 pr
 have f25:=_q15 pr
 have f26:=_q16 pr
 have f27:=_q33 pr
 have f28:=_q27 pr
 have f29 : 0 <= (-n.firstCoefficient)+(-2)*n.firstCompanion+(-n.shiftedLoss) := by
  have aux:=pr.loss;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f30:=_q3 pr
 have f31:=_q56 pr
 have f32 : 0 <= (-n.determinantRoot)+(2)*n.terminalDenominator+n.terminalVOrder := by
  have aux:=pr.V_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f33 : 0 <= n.determinantRoot+(-2)*n.terminalDenominator+(-n.terminalVOrder) := by
  have aux:=pr.V_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f34 : 0 <= (-n.determinant)+(-n.firstDirection)+n.resultantDirection+n.secondNumerator := by
  have aux:=pr.S_eq;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f35:=_q26 pr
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
 have f42:=_h n.effectivePole
 have f43 : (0 <= (-(max 0 (2*n.effectivePole-n.wronskianOrder))) \/ 0 <= (2)*n.effectivePole+(-(max 0 (2*n.effectivePole-n.wronskianOrder)))+(-n.wronskianOrder)) := by
  clear * -;omega
 have f44:=_d n.leading
 have f45:=_f n.secondNumerator
 have f46:=_a (n.leading/2)
 have f47:=_a (n.secondNumerator/4)
 have f48:=_a n.secondCoefficient
 have f49:=_b (max 0 (2*n.effectivePole-n.wronskianOrder))
 have f50:=_b n.determinantRoot
 have f51:=_b (n.secondNumerator/2)
 have f52:=_b n.crossPolynomial
 have f53:=_a n.polarOrder
 have f54:=_c 1 (-2) n.firstCoefficient rfl
 have f55:=_a n.firstDirection
 have f56:=_b n.secondCoefficient
 have f57:=_b (n.secondNumerator/4)
 have f58:=_c 1 (-2) n.resultantDirection rfl
 have f59:=_c 1 (-2) n.terminalVOrder rfl
 have f60:=_c 12 (-13) n.shiftedLoss rfl
 have f61:=_c 4 (-5) ((n.effectivePole+1)/2) rfl
 have f62:=_c 4 (-5) n.secondNumerator rfl
 have f63:=_c 6 (-7) n.determinant rfl
 have f64:=_c 3 (-4) n.wronskianOrder rfl
 have f65:=_c 1 (-2) n.terminalDenominator rfl
 have f66:=_c (-4) 3 n.shiftedRoot rfl
 have f67:=_c 10 (-11) n.determinant rfl
 have f68:=_c 7 (-8) n.secondNumerator rfl
 have f69:=_c 4 (-5) n.determinantRoot rfl
 have f70:=_c 3 (-4) (n.secondNumerator/2) rfl
 have f71:=_c 10 (-11) n.effectivePole rfl
 have f72:=_c 5 (-6) ((n.effectivePole+1)/2) rfl
 have f73:=_c 2 (-3) n.terminalDenominator rfl
 have f74:=_c (-14) 13 n.firstCompanion rfl
 have f75:=_c 10 (-11) n.secondNumerator rfl
 have f76:=_c 7 (-8) n.wronskianOrder rfl
 have f77 : (0 <= 3+(-n.firstNumerator)+(-n.secondCoefficient) \/ 0 <= (-4)+n.firstNumerator+n.secondCoefficient) := by
  clear * -;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDenominator) (.leaf n.firstDirection)) (.branch 12 (.leaf n.firstNumerator) (.leaf (n.secondNumerator/2)))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (n.secondNumerator/4)) (.branch 15 (.leaf ((n.effectivePole+1)/2)) (.leaf n.leading))) (.branch 18 (.branch 17 (.leaf n.polarOrder) (.leaf n.resultantDirection)) (.branch 19 (.leaf n.secondCoefficient) (.leaf n.secondDenominator)))) (.branch 23 (.branch 21 (.leaf n.secondNumerator) (.branch 22 (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))) (.leaf n.shiftedLoss))) (.branch 25 (.branch 24 (.leaf n.shiftedRoot) (.leaf n.terminalDenominator)) (.branch 26 (.leaf n.terminalVOrder) (.leaf n.wronskianOrder)))))) ⟨(_zz7 (_zz8 f0 f1 f2 f3 f4 f5 f6 ⟨f7,f8⟩) (_zz5 f9 f10 f11 f12 f13) (_zz5 f14 f15 f16 f17 f18) (_zz5 f19 f20 f21 f22 f23) (_zz5 f24 f25 f26 f27 f28) (_zz5 f29 f30 f31 f32 f33) (_zz5 f34 f35 f36 f37 f38)),(_zz7 (_zz8 f39 f40 f41 f42 f43 f44 f45 ⟨f46,f47⟩) (_zz5 f48 f49 f50 f51 f52) (_zz5 f53 f54 f55 f56 f57) (_zz5 f58 f59 f60 f61 f62) (_zz5 f63 f64 f65 f66 f67) (_zz5 f68 f69 f70 f71 f72) (_zz5 f73 f74 f75 f76 f77))⟩
end Sm741high
namespace Sm741exception
open ugQ
private def tbl:=(f 30 (f 15 (f 7 (f 3 (f 1 (j (g au)) (f 2 bm a3)) (f 5 (f 4 bI a0) (f 6 a1 aJ))) (f 11 (f 9 (f 8 aZ (j (g (d P (l (2) 28))))) (f 10 (j (k (r (g G) (g U)) (r (g cu) (g (d A U))))) (j bs))) (f 13 (f 12 (j (g (d (d (d (l (-2) 7) U) ah) au))) (j (g (d (d (d (l (2) 7) G) av) aM)))) (f 14 (j dB) (j cR))))) (f 22 (f 18 (f 16 (j (g (d bu (o 28)))) (f 17 (j (g (d bK (m 28)))) (j dx))) (f 20 (f 19 (j (g (d ar aB))) (j (g (d cU ag)))) (f 21 cI (j cQ)))) (f 26 (f 24 (f 23 (j (g (d bD an))) dt) (f 25 dl aG)) (f 28 (f 27 (j (g (d (d a2 av) aN))) (j (k (g (d aj ai)) (g (d aC ai))))) (f 29 (j (g (d bC aI))) (j (g (d (d ac H) aY)))))))) (f 45 (f 37 (f 33 (f 31 (j (g (d z ah))) (f 32 c3 (j (g (d (l (2) 12) D))))) (f 35 (f 34 (j (g (d cz D))) (j (g (d (d (d (d (d (d (d (q (p 22)) a9) bw) bR) (l (-418) 10)) (l (-764) 13)) (l (418) 23)) (l (-982) 27))))) (f 36 (j (g (d a5 (l (-2) 14)))) (j c1)))) (f 41 (f 39 (f 38 (j bb) (j (g (d (d (d S au) W) (m 28))))) (f 40 (j (k (g F) (g (d (d (d K aM) F) (o 28))))) (j (k (g aK) (g (d (d a8 aK) (m 28))))))) (f 43 (f 42 (j (g (d (d A (l (-2) 18)) W))) (j (g (d ba av)))) (f 44 (j (g (d (d E (l (4) 13)) D))) (j cn))))) (f 52 (f 48 (f 46 (j dn) (f 47 bn (j dW))) (f 50 (f 49 (j dH) (j cy)) (f 51 (j di) (j dN)))) (f 56 (f 54 (f 53 (j bJ) a6) (f 55 (j (k (g (d M P)) (g (d al J)))) (j (k br (g cf))))) (f 58 (f 57 (j (k (g (d A (m 28))) (g (d B (o 28))))) (j bP)) (f 59 (j dQ) (j (k (g (d z H)) (g aD)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pS 9 (pC 22374 15 0x1ed18ad4e2443345df0950547101644405274a92936282186523c940b37502a1216dd5c6713aa8aee3aa93c863cf68c56a712219a2ef84a82a3880a4293a54949b1410c32920f1ba815090b6eab989d549ee3173a57a202949d38b23140f68c57291682a72c29baaf590e04a94c02a1e4a05815090b6eaf189df8574d8b3da315a9c6eabd695e5300a85a6d2c9b6834792e20896a4a74e2c8cb8c24b0a054242dbac64657a190e271e27aac7de95f49c4a70a62b0792bcb4c739369a6c858250ce9761971849c40520dac0a8485b753ffcaf439cedf82fbef3e0f19d26d2f034d84c257969aaa0eb0c732e3093880a41ba815090b6ea7ff95e867389c362f95c7f4bd3950d11ed16411969b65c6127282d618ad4e0873755eb29805449352946741e3c902a6dd5d313fd239ef70fcb63c688f68b208cb4d90b32e309387a93a3320f1e4cc56a70439ba81536e94c296b27d0d313dc3f318f9cd9badeb66833f85d47b462b538118b08251c40911100e9c5917552a4a4d8a0861948f2502cdb00a8485b75729c4eaa2bb8c59ed18ad4e2c20547101482445275d54a929362821865241e36c02a1216dd513137db8c5ce95e315880a5276ee4e5a0a9cb0a66812a0a86d8262072bc0dba52692261c1ca150f69e4a57a258c56949dbb939682a72c299a04a82a1b6098af036e949aa8987e51012bd4a4eddc9c5918a07b5948b4062af2561487025553902cdb04c40a9b74a61644c3ee2621b288095ea52722e4e2c8c503daca45a0315792b0a43812aa9c8166d8054dba530b86261f14afa4e253859d079ce0740cd1369781a6c8582612bc14d550638db04c40a9b7512c4c165717ce0bb084617817670862865221c2d069618acdb41e4af29a05354e09436c13102a6dd5d8503130fb0f698a0dd53898c1e128db0152a1dbab0c585c41b862a21cb090792bca4d550739369a6c859760db00a8485b75144c3dcbc3447b4590465a6c859971849c3c62b538118251615078db00a9b74a6138f0af438c4f708eab1ed956883c3da79388020c61ed3c9c4062841e1cc18ae5254e04621c09429836c02a1216dd433130f41b65c312bc2d8ae0db2f5a980a875a6dc93e21069e4c4ba52e9cb265cc24628908d1055b76d10cbf48717818aecfc78ae6fae238ab5c07b462a31cc3e095f49c4a70a1ba0f232ae0251b6131055b754c18a5a2c2c1e3754da5eb69b0984af2d35541d618e65c61271014802a1216dd4bff2bd0ce71386c5f2b8f6eb7ad9a0cfe1755f366824185d0629615f34652bd4b853aa873b2e612e205220f36c0544876ecaaa4fb98bc9cd903713183d5c04a36c054a876e98a522c2e2ae03da31518e61f05e0dc584a4e83c9525263da9b4d3642c31510ebb0a9c6d8054242dba92261ee4ec50ca43da43831510e83c530a9c6d8054242dba686261e836cb8625785b10787b4f27100418c3da7938801a283c3982c8232d36cb8c24e505ac315a9c10e488baa5300a8a4e9266d8054dbac6e1fd2d313fd239ec78d116411969b21665c61270f41e3c9c4008758518ad4e36c02a6dd2984e3c2bd0e313dc23aaf172b98c9aa7938801a283c3982c8232d3642ccb8c24e1ea4e315a9c10e6d8054dba530a5ac9ef70fe674c4f3e736cb8625785b18a0f2710194907873087062a21ca61538db00a8485b74f4c4c3b6cb8625785b141b14) (pC 22374 14 0x18a95f5ece70878814a42a7275a0910b25d55278a10c65279234605b6c055b748ce136d64f73c988095ea52e4e2c8c50464ca4af63b831c5a0792b0a12a1a28166d8054dba232530b162788472b8b3155ece6d856eb7ad0b0955301526dc93e21069e4c4ba52e9cb265cc240a890eddc6809f7b17ae3f135badeb66833f85d51012bd4a4e9c5918a062b9495ec738870b41615a58254cd046d77ca60f2502cdac0a9b758cbf315e162db2c2465973097102d0e9043c40a4ecd2f04a952e14eaa18e79302db602a243b76f98bfa13cac4e8c8aabd8c54e0863987ed2be93894e1676281ed18ae5254e04621c09441e29836c02a1216dd393130f5ecf698a18dc2d7b18a9c10c730fdad5031583c95e5a639c9b4d3642c128674bb0cb8c24e202906d6054242dba9ffe57a1ce76fc17df79f078ce9369781a6c2612bcb4d550758639971849c40520dd40a8485b753ffcaf4339c4e1b17cae3fa375bd6cd067f0baaf9b34120c2e883ce703a09b4be6d3642c13095e0a6aa831c6d8262054dba816260b2b8b76fce0b18c461786676e2c8e10c50ca44385a0d2c3159b683c95e5340a6a9c1286d8262054dbabb0a86261f706e26307abd8946d80a950edd314a4585c41b862a21cb090792bca4d550739369a6c859760db00a8485b75144c3dcc5062b2957b39c871616969b707a57a9a0a6252ec36c0544876ecf3161680d12c84674da16cb984b87d7b31c21d225d595ea602a41e6d80ab6ed2d64fa98bee1fa7ed08e57a2344b2119d3685b2e612e1f5ecc7087b0b079b602adbaa6231e27d2c5f70fd5f407e57a2ab1418aca55ece721c10f0794c36c0544876eb431616836315af683c39c79388030c61fb5e315e705a0a9c0a8488880a4e2c8baa952526c50430ca483c7931a26d8054dba232b00e276b15dc76095cc7707e3326f2710107873062b539ce0150b4052091149d7552a4a4d8a0861948db00a8485b756cc4e90fdc62e733441e5df2320985854da69b2d51c118ad4e36b02a1216dd40b13a04aeb3172bd1014a4e9c5918a062a705948b41539614cd1780870254a60150f2502cdb00a8485b7588c4efc2ba6c5cafa4e253859c62bce0b41539614cd1078254150db04c40a9781b752bca4d044c3ded12bc62a7051014a4e9c5918a0b41539614254151948870a4ccd1760f2502cdac0a8485b7588dbf13df7972bd1014a5c9c5918a08c994877062ab41539614254150cd0a4d780484344f2502cdb00a9b7592c4eacb17a257d27129c2ce83c6ea9b4bd6d3613095e5a6aa83ac31ccb8c24e20290054242dba97fe57a19ce270d8be571edd6f5b3419fc2ea584cd2f023295ea5c29f38aa8740c741e6d80a890edd8062e9c8e562745ec9ce074062b6144c5078255538db00a8a85b74c44c3e255ce11012bd4a4e9c5918a1948870b3da5862b70d36d078a68260345538db00a9b74465744c3cafa4e253859dce05218a1948870b41a5862b36d0792bca6814d538250db04c40a9b7576140c4c3c1e1314da5e169b0984af2d35541d618e65c61271014836c02a6dd4bd64fa18ce27a715cae3f15ee062a705ce0b4153815091110149c5917552a4a4d8a0861949078344db00a9b7446566c4ed64f71c8c663cc54e702a39c168122293aeaa5494990c34b08d86c9c8a3320f1e4cb232e3091b601536eb1b727d0c2713d38ae631f38688e08b208cb4d90b32e3093878c56a702320f04a1b601536e94c256be1c789f432c4c7f01a23822c8232d3642ccb8c24e1e315a9c08c128b0a83c6d8054dba5309c7857a1c627b847558f54db143290e090e0c5443a0f14c2a71b6015090b6e9a18987a051b65c312bc2d8))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exception n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*0+21*1 := by
 by_contra! bad
 have f0:=_q46 pr
 have f1:=_q47 pr
 have f2:=_q18 pr
 have f3:=_q0 pr
 have f4:=_q6 pr
 have f5:=_q7 pr
 have f6:=_q8 pr
 have f7:=_q9 pr
 have f8:=_q12 pr
 have f9:=_q24 pr
 have f10:=_q29 pr
 have f11:=_q23 pr
 have f12:=_q19 pr
 have f13:=_q20 pr
 have f14:=_q1 pr
 have f15:=_q21 pr
 have f16:=_q4 pr
 have f17:=_q48 pr
 have f18:=_q49 pr
 have f19:=_q50 pr
 have f20:=_q10 pr
 have f21:=_q11 pr
 have f22:=_q28 pr
 have f23:=_q5 pr
 have f24:=_q14 pr
 have f25:=_q2 pr
 have f26:=_q25 pr
 have f27:=_q33 pr
 have f28:=_q27 pr
 have f29:=_q3 pr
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
 have f35:=_g n.effectivePole
 have f36:=_h n.effectivePole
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
 have f42:=_d n.leading
 have f43:=_f n.secondNumerator
 have f44:=_a (n.secondNumerator/4)
 have f45:=_b n.firstCoefficient
 have f46:=_b n.crossOrder
 have f47:=_b (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)
 have f48:=_b n.secondCoefficient
 have f49:=_c 1 (-2) n.determinantRoot rfl
 have f50:=_c (-4) 3 n.firstCompanion rfl
 have f51:=_c 2 (-3) n.secondNumerator rfl
 have f52:=_c 1 (-2) (n.secondNumerator/2) rfl
 have f53:=_b (n.secondNumerator/4)
 have f54:=_c 2 (-3) n.effectivePole rfl
 have f55:=_c 1 (-2) ((n.effectivePole+1)/2) rfl
 have f56:=_c 1 (-2) n.wronskianOrder rfl
 have f57:=_b (n.leading/2)
 have f58:=_c 3 (-4) (n.secondNumerator/2) rfl
 have f59:=_a n.secondCoefficient
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 5 (.branch 4 (.leaf n.determinant) (.leaf n.determinantRoot)) (.branch 6 (.leaf n.effectivePole) (.leaf n.finalSource)))) (.branch 10 (.branch 8 (.leaf n.firstCoefficient) (.branch 9 (.leaf n.firstCompanion) (.leaf n.firstDenominator))) (.branch 12 (.branch 11 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 13 (.leaf (n.secondNumerator/2)) (.leaf (n.secondNumerator/4)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf ((n.effectivePole+1)/2)) (.branch 16 (.leaf n.initialSource) (.leaf n.leading))) (.branch 19 (.branch 18 (.leaf n.middle) (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))) (.branch 20 (.leaf n.polarOrder) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))))) (.branch 25 (.branch 23 (.branch 22 (.leaf n.secondCoefficient) (.leaf n.secondDenominator)) (.branch 24 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 27 (.branch 26 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 28 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) (_zz8 (_zz7 f0 f1 f2 f3 f4 f5 f6) (_zz8 f7 f8 f9 f10 f11 f12 f13 f14) (_zz7 f15 f16 f17 f18 f19 f20 f21) (_zz8 f22 f23 f24 f25 f26 f27 f28 f29) (_zz7 f30 f31 f32 f33 f34 f35 f36) (_zz8 f37 f38 f39 f40 f41 f42 f43 f44) (_zz7 f45 f46 f47 f48 f49 f50 f51) (_zz8 f52 f53 f54 f55 f56 f57 f58 f59))
end Sm741exception
namespace Sm741exterior
open ugQ
private def tbl:=(f 36 (f 18 (f 9 (f 4 (f 2 cF (f 3 bm (j (g aq)))) (f 6 (f 5 bk aJ) (f 7 aZ (f 8 ck (j (k bc br)))))) (f 13 (f 11 (f 10 (j (k (g aa) be)) (j b2)) (f 12 bi bO)) (f 15 (f 14 bo (j (g (d (d ak a2) ai)))) (f 16 (j (g (d (d ab aO) an))) (f 17 bE (j (g (d ae D)))))))) (f 27 (f 22 (f 20 (f 19 (j (k (g (d (d P aw) ai)) (g (d (d (d P (l (-2) 9)) U) ai)))) (j (g (d (d (d am ax) aA) au)))) (f 21 cb bN)) (f 24 (f 23 (j (g (d (d (d ak aE) aA) ar))) (j (g (d (d (d ac ad) aL) aD)))) (f 25 (j (g (d (d bT ax) H))) (f 26 aG (j (g (d (d bh G) ao))))))) (f 31 (f 29 (f 28 (j dR) (j (g (d bC T)))) (f 30 (j (g (d co aI))) (j (k bf (k (g (d (l (-4) 5) G)) (k (g (d (d (l (-2) 5) G) av)) (g (d (d (d (l (-4) 5) (m 6)) (l (-4) 9)) (l (4) 21))))))))) (f 33 (f 32 cL cY) (f 34 (j (g (d (d aR ax) H))) (f 35 dO (j (g (d (d (d (d (d dz bR) (l (-418) 9)) (l (-764) 12)) (l (418) 21)) (l (-982) 25)))))))))) (f 54 (f 45 (f 40 (f 38 (f 37 aV aU) (f 39 (j (g (d d2 an))) (j (k a4 (g (d c0 ai)))))) (f 42 (f 41 a1 (j (k (g L) (g (d (d a8 L) an))))) (f 43 bj (f 44 aX (j (g d0)))))) (f 49 (f 47 (f 46 aW aT) (f 48 (j (k aS be)) (j cd))) (f 51 (f 50 (j bS) (j cE)) (f 52 bn (f 53 (j bz) (j (k (g (d B aE)) (g (d A ad))))))))) (f 63 (f 58 (f 56 (f 55 a7 (j (k (g (d E P)) (g (d af J))))) (f 57 (j (k (g (d M aF)) (g (d al V)))) (j cy))) (f 60 (f 59 (j (k (g b3) (g (d B ap)))) (j (k (g (d A an)) (g (d B ai))))) (f 61 (j (k (g (d (p 5) L)) (g (d (q (p 6)) ae)))) (f 62 (j cp) (j bt))))) (f 68 (f 65 (f 64 aQ (j (k (g (d M (m 1))) (g (d al am))))) (f 66 (j (k (g (d al aL)) (g (d M ax)))) (f 67 (j (k (g (d M aB)) (g (d al aI)))) (j bF)))) (f 70 (f 69 (j (k (g (d (p 7) aF)) (g (d (q (p 8)) V)))) (j (k (g (d A F)) (g (d B W))))) (f 71 (j (k (g (d (p 4) an)) (g (d bA ai)))) (f 72 (j (k (g (d (p 11) L)) (g (d (q (p 12)) ae)))) (j (k (g (d E (m 1))) (g (d af am)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pS 41 (pC 20838 6 0x16a4d7dd1a6073422a1c12a9619702d243975a18f0b4c0c51c218dc2d303147086370a5305a935e70ae8d0d08a8704aa5865c0b490e5d6a63c2de65d5104b30b7016bc012bc2da) (pS 45 (pC 16737 1 0x16f8025785) (pS 30 (pC 20838 4 0xa0ed415ed534c0e71af38cc2d303147086370b4c0c51c218dc294c057b43da935f744e6e624382752c32e05a485a98f0acbaa2096616e5e) (pS 30 (pC 20838 5 0xa606bce6b88507007473cb2bd6a6e88454382552c32e0564872ecd31e16981af39ae2141c01d1cf2caf5a9ba21150e0954b0cb815921cbb34c78520cbaa2096616e5303147086370b4c0c51c218dc294c051ed49afba2736a2662438275ef25865c0b490b931f5527a58965d5104b30b7359364b526bee89cd7bd9890e09d1a0cb8159194b0f2c7fd11d2c4b64d256a4d7dd139b9890e09d1a0cb8169194b0eb5e5963c4e465d5104b30b7125e) (pS 46 (pC 20833 1 0x32ea8825985) (pS 49 (pS 30 (pC 20838 7 0x803ac9ef25208aa0e29cea6cf6a4d7dd1a607350e095ab0cb815921cbb5e913c11c78908aa0e73c6ad6494ca941eb526bee8d3039a8704ab661a0cb815e5d233562c58f01a267164d256a4d7dd1a6073422a1c12b005ef25865c0ac90e5d8db1fe5c63c4a4a60628e10c6e169818a38431b85298043045a2a6bce6b88802f2f5915eb537450e3641a0cb815e5d232962818f0b7941eb2a60738d79466169818a38431b85a60628e10c6e14a60d6451ed49af385746868454382552c32e05a4872ebd31e16f6435f4c0e6a83d1c21a008557bc94a29cea6cf6a6e8a1cab0cb815921cbb5e913c11c78935f4c0e688650700673c6a0aa94caf68eb537450e55865c0ac90e5da463fa44f4b1338d7964d254c0e6a83b5374422a1c12b005ef25865c0ac90e5d9463ed8fcec4a4a60628e10c6e1701af10d98a8e9cd711005e595ed0f6a6e8a1c6c83419702d232962698f0b78c5086cc5474e6b88802f2caf687b537450e25865c0b490c731e14a10) (pC 20838 15 0x1ce984b412a968a95a95e35810c5d13b863416b2e2739763dc7f5f2cfe23bde6cb4c368f75d9d6a606bce86624bb9af6f4bc6b025e39f00673c6a0a74344aa17c2d26ded32e0564872ed431fb07e9624bbebb4a473e73af19355830da1612f1a829d1535ecb815921cbb30c7f491cdc4ce35f4f8e62832ef2d30da16bb9647472d4e175d977b528f6e8d3e3b86290370a6bc22b0a53e6ef5a35d947b526bc39dd1a607350e09565c4e416e5d4b0f4785ecde8b2687b526bc39dd1a607350e09565c4e416e5d4b100c785e81cc9cd3012acb8d782d4c397528f0bc839a83a60252ee591d1c6bcb4a5851ec2e635f4c0e6a83937585ed15ed1d6a6e8a1c130cb816e5d8163eaa2ba5896d4c0c51c218dc2d303147086370a5304b44b454ad49af3841cee8d0d438256ac32e05a4872ec132aa4f7bc93852d30da35d64a58c3f0b6f354b7a4a473e00ce75e326ab061b42c25e35053a2a6259702b243976bb07fbe18fe9239b8db79aa5bd25239f00673af19355830da1612f1a829d15312cb815921cbb5d83fdf0c7f491cdc692b785dee89af5e35810e25e52d26ded68f1314359713905797648fb1a589f0dea72c01d4e5ded4dd135e9790e098a1acb89c82dcbb04785dcde8b2687b52f01295d135ebdaafa1c1314359713905b976218f0bd35916946b744ee36451e21a00ce75ed582352570a785a4dbdaa2acb89c82bcba6371e87f9ed8f13b09c8d96a059343a6146a26039da9a2acb816e5dba2770c6c51e1791af089c2977d0e948e7ce75e326ab061b42c25e35053a2a6259702b243976698fe913cdc4ebb2ef6a6e89af4bc8704c50d65c4e416e5d6a3c2ebb28f6a5e0252ba26bd7b55f43826286b2e2720b72ec11e17b1391f023385e43e1a8164d0f6a5e0252ba26bd7b55f43826286b2e05a4872ec931e1786e2451ed4a35ba277039a8f9cebdab046a4a621b0b49b7b4d906851565c0af2e91931b80c7c0d7c4ec9dab41af10c1ce8a1cdbb9647591694b0a3d85cc465a849bd64968b25a9ba26beaf21c1314359702dcbb02c7d54574b12db59147b53744d7a5e43826286b2e05a4872eb531e1725e35f4c0e6a83d1c54ad4dd14bc8704c32e05a4872ebeaa17c09c789a60628e10c6e169818a38431b852980b2692b526bce15d1a1a1150e0954b0cb816921cbaf09caa93def26f24)) (pC 20855 15 0x1187003354d4e549652614c7f55893d72271e83823012741b82d236f3405644393b609a3fa08e571318734e22ac2a7143d94bc066108ec6184aa495c8a899c7a0e3520c810cd4c316016986cc2a50e24c28e37308476e72c47518aa526123d85d46287b297808c30c8492b91513a3038f41c115a9863f02d221c9d30d9851e17518a1eca5e0230c30124ae4544e8f8e3d070456a618fc0b4887274c3661478530ab47a3e38d2a97808c30c849250f5449e0f897c90a3030a382186e1582d1caa5e01248e3cc2a30c24ee468347110704558fc0b7274866a62447cac3e263a321030291540de0045630d24ca4aca5062e44e70c358fc0b48872762195c473dea3bcd30a7808c30c0513a4538dd0f292b29b911c441c11563f02dc9d219a989851fa2470f898a801c46902a4d07b29b9130a49e41c118a0d63f02d221c9d7a51e1622196c646ea7d285e68c28a7b44aca6e450704628358fc0b727605347e2e19c126cc7f558b6231fc2bf18504270a98250ef0165372261553c83823141ac7e05a44393ae4a3efc2b92c4c61c00cd5353952594e6124c5c8d0e9ce18684aa87e0b48dbcd316015910d133b64f3de984f27e58fc4fa250ef0198423b18612a924a2671e61b653722839530c5805a44314a3e58fc4e261a30e69c45585287780cc211d8c309549251338f30db29b9141ca9862c02d2218a51f2c7e27130c9c50f65398483172343a73861aa1f82d236f34c7e056442fd813e0f4c8d65f3df1d2b8af461208a4aca646ae44e0886ea85070460302854c358fc0b7275f1955279ef22278af34d8a1eca4c28418302e46850e350712618fc0b4887275c99ff95cf79300c7f558b6231fc2bf090a400bc014f683d94a495c89852d8d4fa0e08c506b16016910e4ec728f0b002f0053da0f652925722614b6353e83823141ac5805a44393b1ca3c28a1e1526895949851c15c8d06842a0e08aad8d4fa4c316016910e4ec4272aa4f3de4c00816bd594f3526895949851c15c8d06842a0e08aad8d4fa4c316110e4ed328f0a78d49a2565261572271b94483823ab6353e930320c5805a43308cb59ef260040b5eaca79a9344aca4c2ae44e356c728aa7d0704746418b08652626947853c1424)))))))
  h (by decide +kernel)
theorem row (n:TerminalPointNumbers) (pr:TerminalPointRows .exterior n)
 (dg:n.secondNumerator%2=0) (sr:4*0-3*0+0<=2*n.determinantRoot-(n.secondNumerator-n.firstDirection)) (rn:0<=(2*n.terminalDenominator+n.finalSource)) (kn:-(0:ℤ)<=n.determinantRoot)
 (cs:(n.secondNumerator-n.firstDirection)<=(2*n.terminalDenominator+n.finalSource)+0 \/ ((n.secondNumerator-n.firstDirection)=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource) /\ (n.secondNumerator-n.firstDirection)<=2*(2*n.terminalDenominator+n.finalSource)+0 /\ 5*(n.secondNumerator-n.firstDirection)<=4*n.secondNumerator+4*(2*n.terminalDenominator+n.finalSource)-2*n.finalSource+5*0+2)) :
 0<=154*n.determinantRoot+491*(2*n.terminalDenominator+n.finalSource)-237*n.finalSource-418*(n.secondNumerator-n.firstDirection)+54*(n.leading-n.leading%2)+191*(n.secondNumerator-n.secondNumerator%4)+1000*0-154*0-783*0+21*0 := by
 by_contra! bad
 have f0:=_q17 pr
 have f1:=_q51 pr
 have f2:=_q52 pr
 have f3:=_q18 pr
 have f4:=_q0 pr
 have f5:=_q8 pr
 have f6:=_q9 pr
 have f7:=_q12 pr
 have f8:=_q37 pr
 have f9 : (0 <= n.finalSource \/ 0 <= (-1)+n.finalSource) := by
  have aux:=pr.second_source_simple;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f10:=_q30 pr
 have f11:=_q19 pr
 have f12:=_q20 pr
 have f13:=_q1 pr
 have f14:=_q21 pr
 have f15:=_q4 pr
 have f16:=_q53 pr
 have f17:=_q54 pr
 have f18 : (0 <= (-n.effectivePole)+(-((n.effectivePole+1)/2))+n.wronskianOrder \/ 0 <= (-n.effectivePole)+(-2)*n.firstDirection+(-n.leading)+n.wronskianOrder) := by
  have aux:=pr.polar_exact;clear * - aux;try simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, TerminalPointNumbers.middlePayment, TerminalPointNumbers.halfPole] at aux
  omega
 have f19:=_q55 pr
 have f20:=_q31 pr
 have f21:=_q10 pr
 have f22:=_q13 pr
 have f23:=_q5 pr
 have f24:=_q14 pr
 have f25:=_q2 pr
 have f26:=_q15 pr
 have f27:=_q16 pr
 have f28:=_q27 pr
 have f29:=_q3 pr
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
 have f36:=_h n.effectivePole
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
 have f43:=_d n.leading
 have f44:=_f n.secondNumerator
 have f45:=_a (n.leading/2)
 have f46:=_a (n.secondNumerator/4)
 have f47:=_b n.finalSource
 have f48:=_a n.secondCoefficient
 have f49:=_c 1 (-2) (n.secondNumerator/2) rfl
 have f50:=_b n.wronskianOrder
 have f51:=_b n.crossOrder
 have f52:=_a n.polarOrder
 have f53:=_c (-2) 1 n.firstCompanion rfl
 have f54:=_b (n.secondNumerator/2)
 have f55:=_c 3 (-4) n.effectivePole rfl
 have f56:=_c 2 (-3) n.determinant rfl
 have f57:=_c 1 (-2) n.determinantRoot rfl
 have f58:=_c 1 (-2) ((n.effectivePole+1)/2) rfl
 have f59:=_c 1 (-2) n.wronskianOrder rfl
 have f60:=_c 5 (-6) (max 0 (2*n.effectivePole-n.wronskianOrder)) rfl
 have f61:=_c (-3) 2 n.firstCompanion rfl
 have f62:=_b n.secondCoefficient
 have f63:=_b (n.secondNumerator/4)
 have f64:=_c 2 (-3) n.crossOrder rfl
 have f65:=_c (-3) 2 n.firstDirection rfl
 have f66:=_c 2 (-3) n.terminalDenominator rfl
 have f67:=_b (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2)
 have f68:=_c 7 (-8) n.determinant rfl
 have f69:=_c 1 (-2) n.secondCoefficient rfl
 have f70:=_c 4 (-5) n.wronskianOrder rfl
 have f71:=_c 11 (-12) (max 0 (2*n.effectivePole-n.wronskianOrder)) rfl
 have f72:=_c 3 (-4) n.crossOrder rfl
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (n.leading/2)) (.branch 2 (.leaf n.crossOrder) (.leaf n.crossPolynomial))) (.branch 4 (.leaf n.determinant) (.branch 5 (.leaf n.determinantRoot) (.leaf n.effectivePole)))) (.branch 9 (.branch 7 (.leaf n.finalSource) (.branch 8 (.leaf n.firstCoefficient) (.leaf n.firstCompanion))) (.branch 11 (.branch 10 (.leaf n.firstDirection) (.leaf n.firstNumerator)) (.branch 12 (.leaf (n.secondNumerator/2)) (.leaf (n.secondNumerator/4)))))) (.branch 20 (.branch 16 (.branch 14 (.leaf ((n.effectivePole+1)/2)) (.branch 15 (.leaf n.initialSource) (.leaf n.leading))) (.branch 18 (.branch 17 (.leaf n.middle) (.leaf (((max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0))+1)/2))) (.branch 19 (.leaf n.polarOrder) (.leaf (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-0)))))) (.branch 23 (.branch 21 (.leaf n.secondCoefficient) (.branch 22 (.leaf n.secondNumerator) (.leaf (max 0 (2*n.effectivePole-n.wronskianOrder))))) (.branch 25 (.branch 24 (.leaf n.shiftedLoss) (.leaf n.shiftedRoot)) (.branch 26 (.leaf n.terminalDenominator) (.leaf n.wronskianOrder)))))) (_zz8 (_zz8 f0 f1 f2 f3 f4 f5 f6 ⟨f7,f8⟩) (_zz8 f9 f10 f11 f12 f13 f14 f15 ⟨f16,f17⟩) (_zz8 f18 f19 f20 f21 f22 f23 f24 ⟨f25,f26⟩) (_zz8 f27 f28 f29 f30 f31 f32 f33 ⟨f34,f35⟩) (_zz8 f36 f37 f38 f39 f40 f41 f42 ⟨f43,f44⟩) (_zz8 f45 f46 f47 f48 f49 f50 f51 ⟨f52,f53⟩) (_zz8 f54 f55 f56 f57 f58 f59 f60 ⟨f61,f62⟩) (_zz8 f63 f64 f65 ⟨f66,f67⟩ f68 f69 f70 ⟨f71,f72⟩))
end Sm741exterior
end ProximityPrize.SubmissionBinaryLower.ubQ
