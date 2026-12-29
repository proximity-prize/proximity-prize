import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.Mid72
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
private theorem _g (x : ℤ) : 0 <= (-4)*(x/4)+x := by omega
private theorem _h (x : ℤ) : 0 <= 7+(8)*(x/8)+(-x) := by omega
private theorem _i (a b : ℤ) : 0 <= 3+(4)*((a-b)/4)+(-a)+b := by omega
private theorem _j (a b : ℤ) : 0 <= (-4)*((a-b)/4)+a+(-b) := by omega
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open Lean (RArray)
open Int.Internal.Linear
private abbrev f {α : Type} := @RArray.branch α
private abbrev j {α : Type} := @RArray.leaf α
private abbrev s := Expr.var
private abbrev p := Expr.num
private abbrev F := Expr.mulL
private abbrev d := Expr.add
private abbrev J := Expr.sub
private abbrev A := Expr.neg
private abbrev G := Formula.le
private abbrev B := Formula.lt
private abbrev o := Formula.alt
private abbrev E := Formula.both
private abbrev l := Formula.le (.num 0)
private abbrev H (e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private abbrev m (t:ℤ) (i:ℕ) := Expr.mulL t (.var i)
private abbrev q (i:ℕ) := Expr.neg (.var i)
private abbrev al:=s 10
private abbrev bb:=j (l al)
private abbrev ao:=q 7
private abbrev bP:=j (l (d ao al))
private abbrev U:=p 1
private abbrev aa:=q 8
private abbrev bd:=j (l (d U aa))
private abbrev a4:=m (-2) 3
private abbrev L:=s 12
private abbrev ep:=j (l (d (d a4 aa) L))
private abbrev aS:=m (2) 3
private abbrev W:=s 8
private abbrev V:=q 12
private abbrev d9:=j (l (d (d aS W) V))
private abbrev bQ:=j (l L)
private abbrev T:=s 11
private abbrev d7:=j (l (d al T))
private abbrev aR:=m (2) 11
private abbrev dq:=d (d ao (m (3) 10)) aR
private abbrev cB:=m (-4) 14
private abbrev af:=q 15
private abbrev cP:=j (l (d (d dq cB) af))
private abbrev az:=s 6
private abbrev aY:=j (l az)
private abbrev bM:=m (-4) 5
private abbrev ak:=s 16
private abbrev ac:=q 16
private abbrev ad:=q 11
private abbrev P:=s 13
private abbrev cH:=j (l (d (d (d (d ad L) P) af) ac))
private abbrev ah:=q 13
private abbrev ag:=s 15
private abbrev cY:=j (l (d (d (d (d T V) ah) ag) ak))
private abbrev av:=s 1
private abbrev br:=m (-2) 4
private abbrev bj:=m (2) 4
private abbrev bS:=d U (m (2) 0)
private abbrev aD:=q 6
private abbrev a8:=j (l (d bS aD))
private abbrev ai:=q 9
private abbrev S:=s 9
private abbrev a3:=j (l S)
private abbrev bK:=l ai
private abbrev dt:=d al L
private abbrev K:=A U
private abbrev a9:=d K (m (-2) 0)
private abbrev c6:=m (-16) 2
private abbrev bG:=m (3) 9
private abbrev cj:=d K (q 0)
private abbrev aG:=s 0
private abbrev aA:=j (o (l cj) (l aG))
private abbrev cQ:=o (l (d K (q 2))) (l (s 2))
private abbrev aJ:=q 3
private abbrev dy:=d K aJ
private abbrev aB:=s 3
private abbrev b6:=j (o (l dy) (l aB))
private abbrev aM:=q 1
private abbrev dN:=d K aM
private abbrev cp:=j (o (l dN) (l av))
private abbrev c3:=l (d K T)
private abbrev be:=j (o (l ad) c3)
private abbrev au:=s 4
private abbrev bh:=m (-2) 5
private abbrev ap:=q 4
private abbrev bO:=d K ap
private abbrev bo:=m (2) 5
private abbrev aw:=s 7
private abbrev aP:=j (l aw)
private abbrev cy:=f 1 bb aP
private abbrev ae:=s 14
private abbrev bw:=j (l ae)
private abbrev c4:=j (l (d (d br aa) L))
private abbrev cM:=j (l (d (d bj W) V))
private abbrev bm:=j (l ak)
private abbrev ct:=m (4) 2
private abbrev fz:=j (l (d ct ai))
private abbrev fF:=d (d av bh) P
private abbrev dh:=j (l (d (d U bo) ah))
private abbrev da:=d U (q 2)
private abbrev bY:=j (l (d da aS))
private abbrev aK:=p 4
private abbrev aH:=A aK
private abbrev bu:=j (l (d aH S))
private abbrev dZ:=d K (s 2)
private abbrev b0:=j (l dZ)
private abbrev cu:=j (l ac)
private abbrev fX:=j (l (d ai L))
private abbrev bg:=m (-2) 9
private abbrev a2:=m (2) 9
private abbrev cZ:=d (d az a2) V
private abbrev fJ:=d (d a9 (m (-2) 1)) (m (-16) 3)
private abbrev eK:=d (d (d (d (d (d (d (d fJ (m (7) 7)) W) bG) (m (-25) 10)) (m (-12) 11)) (m (-3) 12)) (m (18) 14)) (m (6) 15)
private abbrev am:=p 2
private abbrev aj:=A am
private abbrev bB:=j (o (l (d U ap)) (l (d aj au)))
private abbrev ar:=p 3
private abbrev d1:=o (l (d ar af)) (l (d aH ag))
private abbrev cD:=d aj P
private abbrev ax:=q 5
private abbrev aC:=s 5
private abbrev bc:=j (o (l ax) (l (d K aC)))
private abbrev ay:=A ar
private abbrev c2:=o (l (d am ad)) (l (d ay T))
private abbrev cT:=l (d aj (s 2))
private abbrev bp:=j (o (l da) cT)
private abbrev cG:=o (l (q 0)) (l (d K aG))
private abbrev dW:=f 1 a3 aY
private abbrev c7:=j (l (d aD S))
private abbrev eh:=f 2 dW (f 3 c7 bw)
private abbrev cJ:=d U ao
private abbrev e7:=d (d br ao) L
private abbrev fP:=f 7 (j (l (d (d bj aw) V))) bQ
private abbrev aX:=m (2) 10
private abbrev fq:=d (d aD bG) aX
private abbrev fO:=d (d fq cB) af
private abbrev cf:=j (l aC)
private abbrev dz:=j (l (d ct aa))
private abbrev aq:=q 10
private abbrev dr:=j (l (d (d (d (d aq L) P) af) ac))
private abbrev d4:=j (l (d (d (d (d al V) ah) ag) ak))
private abbrev dP:=j (l (d bS ax))
private abbrev dV:=j (l (d aH W))
private abbrev aT:=j (l P)
private abbrev b2:=l ah
private abbrev aW:=m (-2) 8
private abbrev ee:=d (d ax aW) T
private abbrev fs:=o (l (d (d ee L) ag)) (l (d (d (d aW S) aR) L))
private abbrev et:=j (l (d (d (d av aa) S) L))
private abbrev aN:=A (p 5)
private abbrev dM:=l (d aN W)
private abbrev cI:=l (d K ak)
private abbrev dR:=l (d K ac)
private abbrev dB:=l (d ar ad)
private abbrev bv:=A (p 6)
private abbrev eX:=j (o (l (d ar aa)) (o dM (o cI (o dR (o dB (l (d bv av)))))))
private abbrev cF:=d aj av
private abbrev e6:=o (l (d ar aa)) (o dM (o cI (o dR (l cF))))
private abbrev bN:=m (3) 8
private abbrev bt:=j (o bK (l (d K S)))
private abbrev b7:=l au
private abbrev c9:=o (l bO) b7
private abbrev ck:=l (d K al)
private abbrev cS:=o (l aq) ck
private abbrev fG:=o (l (d U af)) (l (d aj ag))
private abbrev ab:=q 14
private abbrev dv:=l (d K ae)
private abbrev cv:=j (o (l ab) dv)
private abbrev cV:=d U aq
private abbrev eg:=j (l (d cV ab))
private abbrev bx:=j (l W)
private abbrev db:=f 6 bx bd
private abbrev dF:=d aD bg
private abbrev cW:=d dF L
private abbrev a1:=m (2) 12
private abbrev b8:=m (4) 9
private abbrev e3:=d (d am aW) b8
private abbrev eI:=d (d e3 (m (5) 10)) (m (4) 12)
private abbrev fC:=o (l (d aK V)) (l (d aN L))
private abbrev ds:=l (d am V)
private abbrev bZ:=j (o ds (l (d ay L)))
private abbrev fk:=o (l (d aK ai)) (l (d aN S))
private abbrev bD:=m (-2) 10
private abbrev bF:=j (o (l aJ) (l (d K aB)))
private abbrev bf:=j (l T)
private abbrev dj:=j (l (d ao T))
private abbrev aV:=j (l ag)
private abbrev ci:=d U ad
private abbrev cE:=j (l (d ci af))
private abbrev bL:=m (-2) 2
private abbrev bA:=m (2) 2
private abbrev fK:=j (l (d T L))
private abbrev ba:=m (-4) 15
private abbrev dm:=j (l (d (d (d (d ao (m (3) 11)) a1) ba) ac))
private abbrev aE:=s 17
private abbrev aF:=q 17
private abbrev c8:=j (l (d (d (d (d V P) ae) ac) aF))
private abbrev cO:=j (l (d (d (d (d L ah) ab) ak) aE))
private abbrev cC:=m (-2) 16
private abbrev bq:=l af
private abbrev cb:=m (-4) 3
private abbrev cx:=m (4) 3
private abbrev df:=j (l (d am al))
private abbrev cK:=m (-5) 13
private abbrev bU:=m (4) 16
private abbrev eT:=o (l (d am ah)) (l (d ay P))
private abbrev c1:=d K av
private abbrev b5:=m (-2) 11
private abbrev cN:=m (-2) 12
private abbrev bl:=m (2) 15
private abbrev b9:=m (-2) 15
private abbrev cg:=d aj aB
private abbrev dI:=d U aJ
private abbrev du:=d U V
private abbrev dc:=o (l du) (l (d aj L))
private abbrev a5:=j (o (l aa) (l (d K W)))
private abbrev cm:=j (o bq (l (d K ag)))
private abbrev bW:=d U aM
private abbrev fo:=j (l (d (d a4 aa) P))
private abbrev e0:=j (l (d (d aS W) ah))
private abbrev cc:=j (l aE)
private abbrev dC:=j (l (d (m (-4) 1) S))
private abbrev cd:=m (4) 1
private abbrev ce:=j (l (d cd ai))
private abbrev e9:=f 12 (f 11 aY cc) (f 13 dC ce)
private abbrev dg:=j (l (d bM ae))
private abbrev dG:=d ar (m (4) 5)
private abbrev dk:=j (l (d dG ab))
private abbrev bE:=j (l (d bW bA))
private abbrev fl:=d (d aK (m (-4) 8)) (m (8) 9)
private abbrev bz:=j (l c1)
private abbrev bX:=j (l aF)
private abbrev cR:=j (l (d W af))
private abbrev ed:=j (l (d (d (m (-4) 4) W) ab))
private abbrev ei:=d (d U (m (4) 4)) aa
private abbrev eP:=j (l (d ei ae))
private abbrev eR:=o (l (d (d K bM) ae)) (l (d U al))
private abbrev fI:=o (l (d ar ai)) (o (l (d aN S)) (o (l ab) (o (l (d (m (4) 5) ab)) (o (l (d (d aj bM) ae)) (l al)))))
private abbrev eB:=j (l (d (d (d (d (d (d (d (d (d (d a9 c6) (m (7) 7)) bN) b8) (m (-6) 10)) (m (-24) 11)) (m (-8) 12)) cK) (m (16) 15)) bU))
private abbrev cw:=j (o (l bW) (l cF))
private abbrev em:=o (l (d am aJ)) (l (d ay aB))
private abbrev dU:=d K au
private abbrev bJ:=j (o (l ap) (l dU))
private abbrev fM:=o (l (d ar ac)) (l (d aH ak))
private abbrev ca:=j (o (l (d K ax)) (l aC))
private abbrev eL:=o (l (d (d au aC) aa)) (l (d (d bO ax) W))
private abbrev bk:=A (p 7)
private abbrev b1:=j (o (l dI) (l cg))
private abbrev fA:=o (l (d (p 6) ab)) (l (d bk ae))
private abbrev c0:=o (l (d U ax)) (l (d aj aC))
private abbrev bT:=l (d U aD)
private abbrev eA:=j (l (d bS ap))
private abbrev b4:=m (-2) 7
private abbrev cA:=m (4) 7
private abbrev bV:=m (4) 15
private abbrev dD:=d aH L
private abbrev e5:=o (l (d ar V)) (l dD)
private abbrev eE:=o (l cV) (l (d aj al))
private abbrev dJ:=l (d K az)
private abbrev bH:=j (o (l aD) dJ)
private abbrev bs:=m (2) 13
private abbrev eG:=j (l (d (d (d T bs) ba) ac))
private abbrev eF:=j (o (l (q 2)) (l dZ))
private abbrev dx:=o (l (d ar ax)) (l (d aH aC))
private abbrev bR:=m (-2) 13
private abbrev cl:=A (p 13)
private abbrev es:=j (o bT (l (d aj az)))
private abbrev d3:=j (l (d aa T))
private abbrev dw:=d U ai
private abbrev cz:=l dw
private abbrev fQ:=d (d br ai) P
private abbrev ey:=d (d bj S) ah
private abbrev eD:=d (d aa (m (3) 11)) a1
private abbrev cX:=m (-4) 16
private abbrev aI:=s 18
private abbrev aL:=q 18
private abbrev de:=j (l (d bS ao))
private abbrev dQ:=j (l (d bW aS))
private abbrev e1:=j (l (d am ae))
private abbrev cL:=l (d K aq)
private abbrev fB:=d (d a9 (q 2)) (m (-16) 3)
private abbrev dl:=d K ab
private abbrev e4:=o (l V) (l (d K L))
private abbrev b3:=m (-4) 11
private abbrev cq:=m (4) 11
private abbrev bC:=m (2) 8
private abbrev dO:=o (l ac) cI
private abbrev d0:=d aj aE
private abbrev ek:=o (l (d U aF)) (l d0)
private abbrev eH:=j (l (d cV af))
private abbrev eZ:=d (d dq ba) ac
private abbrev ez:=j (l (d (d (d (d ad L) ae) ac) aF))
private abbrev ff:=j (l (d (d (d (d T V) ab) ak) aE))
private abbrev dp:=d dt ac
private abbrev eS:=d (d dG aa) ae
private abbrev c5:=j (l (d am P))
private abbrev fa:=j (l (d (d (d bM W) P) ab))
private abbrev dY:=j (l (d (s 2) al))
private abbrev ga:=o ds (o (l aa) (o (l (d aj W)) (o (l (d aj az)) (o (o ck cL) cT))))
private abbrev fW:=o (l (d K aa)) (o (l (d K W)) (o cL (o ck (o bT (o (l (d ay az)) cT)))))
private abbrev ev:=l (d (d (d (d (d (d (d (d (d fB (m (6) 7)) bN) a2) (m (-21) 10)) (m (-6) 11)) (m (-5) 12)) bR) (m (16) 15)) (m (5) 16))
private abbrev d5:=o dB (l (d aH T))
private abbrev eV:=o (l (d aj ax)) (l (d U aC))
private abbrev dn:=d U aG
private abbrev fr:=o (l ci) (l (d aj T))
private abbrev bI:=j (o (l ao) (l (d K aw)))
private abbrev cU:=d K aD
private abbrev ef:=o (l (d am aM)) (l (d ay av))
private abbrev dT:=j (l (d U av))
private abbrev dH:=d (d K (m (-4) 0)) (m (-4) 1)
private abbrev fg:=j (l (d dw ah))
private abbrev eb:=d (d fq (m (-4) 13)) ab
private abbrev eY:=d (d (d (d aq T) L) ab) af
private abbrev fc:=d (d (d (d al ad) V) ae) ag
private abbrev fZ:=j (l (d (d U bj) V))
private abbrev eC:=j (l (d aw ah))
private abbrev eO:=d (d (d (d (d dH (m (-24) 3)) (m (6) 6)) (m (-6) 7)) (m (6) 8)) (m (-19) 9)
private abbrev ec:=j (l (d ct aq))
private abbrev co:=m (-2) 6
private abbrev dK:=d aH al
private abbrev fv:=d (d (d K cx) S) aq
private abbrev d8:=d (d cb ai) al
private abbrev dS:=j (l dn)
private abbrev fm:=d (d aa S) al
private abbrev di:=d (d K (m (-41) 0)) c6
private abbrev fd:=j (l (d cJ ad))
private abbrev fh:=d (d (d (d ap (m (3) 7)) bC) b3) V
private abbrev fL:=j (l (d cd aD))
private abbrev ex:=d (d fm V) ah
private abbrev fx:=d (d (d (d W ai) aq) L) P
private abbrev dA:=d aH az
private abbrev fE:=j (l (d aC ad))
private abbrev fj:=l (d (d (d (d (d (d (d (d (d di (m (-3) 4)) (m (-15) 5)) (m (41) 6)) (m (-100) 7)) (m (-41) 8)) (m (-41) 9)) (m (100) 11)) (m (11) 12)) (m (-85) 13))
private abbrev eM:=j (o b2 (l (d K P)))
private abbrev ej:=o (l (d U (q 0))) (l (d aj aG))
private abbrev dE:=o (l (d am aa)) (l (d ay W))
private abbrev eo:=o (l (d am (q 2))) (l (d ay (s 2)))
private abbrev a6:=s 20
private abbrev aO:=q 20
private abbrev aQ:=q 21
private abbrev a7:=s 19
private abbrev aU:=q 19
private abbrev aZ:=s 21
private abbrev cn:=m (-4) 7
private abbrev dL:=j (l (d da bj))
private abbrev dX:=d (d (d K (m (-8) 0)) aM) aJ
private abbrev ew:=j (l (d aq ae))
private abbrev fu:=j (l (d (d U ab) aU))
private abbrev fT:=d (d bh ad) ak
private abbrev fR:=d (d bo T) ac
private abbrev fY:=d (d (d (d aq (m (3) 14)) bl) (m (-4) 19)) aO
private abbrev fS:=l (d (m (-4) 2) L)
private abbrev eW:=j (l (d ct V))
private abbrev fy:=d (d (d (d af ak) aI) aO) aQ
private abbrev fp:=d (d (d (d ag ac) aL) a6) aZ
private abbrev e8:=j (l (d (d av aW) aI))
private abbrev fw:=j (l (d (d U bC) aL))
private abbrev fi:=j (l (d bS ai))
private abbrev ea:=j (l (d cn aI))
private abbrev eJ:=j (l (d (d ar cA) aL))
private abbrev dd:=d (d ae ak) aO
private abbrev fb:=j (l (d T aU))
private abbrev el:=d (d ai cN) ak
private abbrev eU:=d (d S a1) ac
private abbrev eN:=d (d (d ar (m (4) 6)) ad) aI
private abbrev fD:=j (l (d am aE))
private abbrev fH:=j (l (d (d (d (m (-4) 6) T) aE) aL))
private abbrev fU:=j (o (l (d ar V)) (o (l (d aN L)) (o (l aL) (o (l (d cA aL)) (o (l (d (d aj cn) aI)) (l P))))))
private abbrev eQ:=j (o (l aU) cz)
private abbrev fe:=j (l (d aB ae))
private abbrev e2:=o (l (d K ad)) (o c3 (o (l dl) (o dv (o cz (o (l (d ay S)) (l cg))))))
private abbrev fN:=d (d (d (d (d (d (d (d (d (d (d dX (m (-64) 4)) (m (14) 10)) T) (m (9) 12)) (m (-3) 13)) (m (-66) 14)) (m (-19) 15)) (m (-21) 16)) (m (-6) 17)) (m (52) 19)) (m (17) 20)
private abbrev fV:=o (l (d aj aD)) (l (d U az))
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 28000000
set_option maxRecDepth 18000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugQ
private theorem _ph_bi1 {x y:ℤ} (h:x<=y):0<=(-x)+y:=by omega
private theorem _ph_d4a {x:ℤ} (h:4∣x):0<=(4)*(x/4)+(-x):=by omega
private theorem _ph_d4b {x:ℤ} (h:4∣x):0<=(-4)*(x/4)+x:=by omega
private theorem _ph_d4c {x:ℤ} (h:4∣x):0<=1+(-(x/4))+(2)*(x/8):=by omega
private theorem _ph_er1 {x y:ℤ} (h:(x-y)%2=0):0<=(-2)*((x-y)/2)+(-y)+x:=by omega
private theorem _ph_er2 {x y:ℤ} (h:(x-y)%2=0):0<=(2)*((x-y)/2)+y+(-x):=by omega
private theorem _ph_eu1 {x:ℤ} (h:x<=1):0<=1+(-x):=by omega
private theorem _ph_g4a {x:ℤ} (h1:4<=x) (h2:4∣x):0<=(-4)+x:=by omega
private theorem _ph_g4c {x:ℤ} (h1:4<=x) (h2:4∣x):0<=(-1)+(x/4):=by omega
private theorem _ph_iv1 {x y:ℤ} (h:x+y<=1):0<=1+(-x)+(-y):=by omega
private theorem _ph_ki {x y:ℤ} (h:-x<=y):0<=x+y:=by omega
private theorem _ph_lo1 {u D:ℤ} (h:-(u%2)<=D):0<=D+(-2)*(u/2)+u:=by omega
private theorem _ph_lo2 {u D:ℤ} (h:-(u%2)<=D):0<=1+D:=by omega
private theorem _ph_o1a {k r u w z:ℤ} (h:u=z+k-r+w):0<=(-k)+r+u+(-w)+(-z):=by omega
private theorem _ph_o1b {k r u w z:ℤ} (h:u=z+k-r+w):0<=k+(-r)+(-u)+w+z:=by omega
private theorem _ph_so1 {i b v k w:ℤ} (h:4*v-3*i+b<=2*k-w):0<=(-b)+(3)*i+(2)*k+(-4)*v+(-w):=by omega
private theorem _ph_z0 {x:ℤ} (h:x=0):0<=x:=by omega
private theorem _ph_zz {x:ℤ} (h:x=0):0<=(-x):=by omega
variable {i b v k r e w g a z u n D c h y ht tw M cr height mark pure out ch fer sy:ℤ}
private def tblf2waA:=(f 13 (f 6 (f 3 (f 1 bb (f 2 bP bd)) (f 4 ep (f 5 d9 bQ))) (f 9 (f 7 d7 (f 8 cP aY)) (f 11 (f 10 (j (l (d bM ak))) (j (l (d (m (4) 5) ac)))) (f 12 cH cY)))) (f 20 (f 16 (f 14 (j (l (d (d av br) P))) (f 15 (j (l (d (d U bj) ah))) a8)) (f 18 (f 17 (j (l (d (d (p 7) (m (8) 2)) ai))) a3) (f 19 (j bK) (j (l (d dt af)))))) (f 23 (f 21 (j (l (d (d (d (d (d (d (d (d (d (d a9 (m (-2) 1)) c6) (m (7) 7)) W) bG) (m (-25) 10)) (m (-12) 11)) (m (-3) 12)) (m (18) 14)) (m (6) 15)))) (f 22 aA (j cQ))) (f 25 (f 24 b6 cp) (f 26 be (j (o (l (d au bh)) (l (d bO bo)))))))))
private theorem certf2waA (c:Int.Internal.Linear.Context) (h:present c tblf2waA) : False :=
 peelFalse c tblf2waA
  (pC 20821 7 0x501661dce1158380553271d9340d61a7592a02f23b9c22b02a9911c16b8ec9a06c0d3ac9501ae2e9661dce1158154c82d825c762d037069d649341c35b052f2c60eea99c22b02a9938e81b834eb274cb0614774086916e4c45612185b01532047e16a)
  h (by decide +kernel)
private def tblf2waB:=(f 16 (f 8 (f 4 (f 2 cy (f 3 bP bw)) (f 6 (f 5 bd c4) (f 7 cM cP))) (f 12 (f 10 (f 9 aY bm) (f 11 fz cH)) (f 14 (f 13 cY (j (l fF))) (f 15 dh a8)))) (f 24 (f 20 (f 18 (f 17 bY bu) (f 19 b0 cu)) (f 22 (f 21 fX (j (o (l (d (m (-5) 9) (m (4) 12))) (l (d (d bg L) ag))))) (f 23 (j (o (l (d dt af)) (l (d cZ af)))) (j (l eK))))) (f 28 (f 26 (f 25 aA bB) (f 27 (j d1) (j (o (l (d U ah)) (l cD))))) (f 30 (f 29 bc (j c2)) (f 31 bp (j cG))))))
private theorem certf2waB (c:Int.Internal.Linear.Context) (h:present c tblf2waB) : False :=
 peelFalse c tblf2waB
  (pC 20821 11 0x140179c3388184d0702b82d59d045af8550052265c33881f1c0ae0b52a59d94415abe145e5001f4a97d650993887033cae0b5f671d05786f85f9401797d264e2060702b82d4a9c7659056865313678beb8670a8098bceca426d60944c8303817816a0b05f0bd3765e08ec2f0dd894fd32a4ca800c0e05705b04ad682b8673bd37d09d9404c44a265c3388181c0ae0b5fa59d95415cbe174060c811f85c131650994108d17250131149c338818654702b82d59d04626f85060c811f85c2a)
  h (by decide +kernel)
private def tblf2waT:=(f 17 (f 8 (f 4 eh (f 6 (f 5 (j (l cJ)) (j (l e7))) fP)) (f 12 (f 10 (f 9 (j (l fO)) cf) (f 11 bm dz)) (f 14 (f 13 dr d4) (f 15 dP (f 16 bY dV))))) (f 25 (f 21 (f 19 (f 18 b0 cu) (f 20 aT (j b2))) (f 23 (f 22 (j fs) et) (f 24 eX (j e6)))) (f 29 (f 27 (f 26 (j (l (d (d (d (d (d (d (d (d fJ (m (7) 6)) aw) bN) (m (-25) 9)) (m (-12) 10)) (m (-3) 12)) (m (18) 14)) (m (6) 15)))) aA) (f 28 bt (j c9))) (f 31 (f 30 bp bB) (f 32 (j cS) (f 33 (j fG) cv))))))
private theorem certf2waT (c:Int.Internal.Linear.Context) (h:present c tblf2waT) : False :=
 peelFalse c tblf2waT
  (pC 20838 18 0x4802748e38330406867a0b510c58e2acce158391c388368ae00d14910ec2b44802748e3833040682b8cf416a21839c5619c2b072387106d15c01a29221d8568e92009123ce0cc101a19e82d4431638ab338503452443b0ad16ba104b6c5448b833040682b0cf5107118670a9004ea9f3040682c2d719ed518ac0a798e20e2382ce152009d814f814f98203416067b5461882dc41c47059c2ad74209018a88b3040682b0cf742a20e230ce154fc0a480161f035461885845ba103433ce2182719c2c280ea0c0456158418092c2b023c7116ba5b430c18c570ac10c048615829f4b6e0cc0ad7421049a9b15790a1b857cd80d14910ec2b478ba0b8456157417092c2ae4802748e38330406867a0b510c58e2acce158391c388368ae00d14910ec2b442e27442f0ae97217090c2ae4802748e38330406867a0b510c58e2acce152009d238e0cc101a0ae33d05a8860e7158670ae80d14910ec2b4480e0cc12d76a8842051497aaa204581a0b033ce23dacf13312068a4887615a41808ac2b08301258560901c19825aed510c40a292f554408b0ac33c071c47b59c2662582e60e470e20da2b882e115855d05c24b0ab92009d238e0cc101a19e82d4431638ab338542e27442f0ae98391c388368ae00d14910ec2b45c8602430ac10b84861572a)
  h (by decide +kernel)
private def tblf2waL:=(f 20 (f 10 (f 5 (f 2 cy (f 3 bP (f 4 bw eg))) (f 7 db (f 8 c4 (f 9 cM cP)))) (f 15 (f 12 (f 11 aY bm) (f 13 fz (f 14 cH cY))) (f 17 (f 16 (j (l fF)) dh) (f 18 a8 (f 19 bY bu))))) (f 30 (f 25 (f 22 (f 21 cu (j (l (d cW ag)))) (f 23 (j (l (d cZ af))) (f 24 (j (l (d (d (d al a1) cB) af))) (j (l (d eI (m (-5) 15))))))) (f 27 (f 26 (j (l eK)) aA) (f 28 (j c2) (f 29 (j fC) (j (o (l (d (p 5) ah)) (l (d bv P)))))))) (f 35 (f 32 (f 31 bZ (j cS)) (f 33 bc (f 34 bB cv))) (f 37 (f 36 (j (o (l (d am ax)) (l (d ay aC)))) (j fk)) (f 38 (j (o (l (d (d (d (d (d (d (d cj au) aw) ai) bD) ad) (m (2) 14)) ag)) (l (d (d (d (d (d (d (d aG ap) ao) S) aX) T) (m (-2) 14)) af)))) (f 39 bp bF))))))
private theorem certf2waL (c:Int.Internal.Linear.Context) (h:present c tblf2waL) : False :=
 peelFalse c tblf2waL
  (pC 20838 10 0x73892706a012618a7ae7080d15009eb250334caf9239c53089616726414c2198598a016db83384990463c9242814128d22a013d83b8ce14e12c940a994c8b07316c2ca9048503308706a7d6d81a7ae348a804f498708c5382caf924850335d610069d10d22a013e0a2ce498a5ce118a7a8595f3490a064c86298429f7aa731856ba9904631e242e880d0d22c613e0a2ce410a60e13dace16435d2c6221858d1090a0661094c4618a7aae894b9c2034348a804f592f3385242819aeadb816c21403a2034348a804f79a930e118a80595f2623a63ce0d4fbd74a6628c570af1f425000698e0d22a013d262db40ce0ce498a60595e534c52db828d7587255118e0c0d0d22a013d4ba06392f4b3912e0d4f9c26bac7a05ac93149544601a1a454027a067c59c26e2490a055b6c1dc19c1034348b041469e931e7289314f50b2be692140cc212998a7aab6d4fb83382a13858494cb035063902cc53d559aa7dc19c1589c2c07ce0d8f2847ae94cc518ae15e3a70d80d18a111c2b4)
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
 .have sm:=msm g0
  have thr:=mth g0
  have f0:=ii
  have f1:=_ph_bi1 bi
  have f2:=_ph_eu1 eu
  have f3:=_ph_er1 er
  have f4:=_ph_er2 er
  have f5:=rn
  have f6:=_ph_ki ki
  have f7:=_ph_so1 so
  have f8:=an
  have f9:=_ph_d4b zd
  have f10:=_ph_d4a zd
  have f11:=_ph_o1a ord
  have f12:=_ph_o1b ord
  have f13:=_ph_lo1 lo
  have f14:=_d u
  have f15:=_d a
  have f16:=_h g
  have f17:=_ph_z0 g0
  have f18:=_ph_zz g0
  have f19 : 0 <= i+r+(-w) := by clear * - wi;omega
  have f20 : 0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w := by clear * - bad g0;omega
  have f21:=_a (a/2)
  have f22:=_a (g/8)
  have f23:=_a ((r-e)/2)
  have f24:=_a D
  have f25:=_b k
  have f26 : (0 <= (u/2)+(-2)*(z/4) \/ 0 <= (-1)+(-(u/2))+(2)*(z/4)) := by clear * - ;omega
  exact certf2waA (f 8 (f 4 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/8)) (j ((r-e)/2)))) (f 6 (f 5 (j (u/2)) (j (z/4))) (f 7 (j a) (j b)))) (f 12 (f 10 (f 9 (j e) (j g)) (f 11 (j i) (j k))) (f 14 (f 13 (j r) (j u)) (f 15 (j v) (f 16 (j w) (j z)))))) (_zz4 (_zz6 f0 f1 f2 f3 f4 f5) (_zz7 f6 f7 f8 f9 f10 f11 f12) (_zz7 f13 f14 f15 f16 f17 f18 f19) (_zz7 f20 f21 f22 f23 f24 f25 f26))
 .have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_eu1 eu
  have f5:=_ph_er1 er
  have f6:=_ph_er2 er
  have f7:=_ph_so1 so
  have f8:=an
  have f9:=zn
  have f10:=_ph_d4a gd
  have f11:=_ph_o1a ord
  have f12:=_ph_o1b ord
  have f13:=_ph_lo1 lo
  have f14:=_d u
  have f15:=_d a
  have f16:=_ph_d4c gd
  have f17:=_ph_g4a ge gd
  have f18:=_ph_g4c ge gd
  have f19:=_ph_zz zz
  have f20 : 0 <= (-g)+r := by clear * - far;omega
  have f21 : (0 <= (-5)*g+(4)*r \/ 0 <= (-2)*g+r+w) := by clear * - far;omega
  have f22 : (0 <= i+r+(-w) \/ 0 <= a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f23 : 0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w := by clear * - bad ge;omega
  have f24:=_a (a/2)
  have f25:=_c 1 (-2) ((r-e)/2) rfl
  have f26:=_c 3 (-4) w rfl
  have f27:=_c 1 (-2) u rfl
  have f28:=_b (u/2)
  have f29:=_c 2 (-3) k rfl
  have f30:=_c 1 (-2) (g/4) rfl
  have f31:=_b (a/2)
  exact certf2waB (f 8 (f 4 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (j (g/8)))) (f 6 (f 5 (j ((r-e)/2)) (j (u/2))) (f 7 (j a) (j b)))) (f 12 (f 10 (f 9 (j e) (j g)) (f 11 (j i) (j k))) (f 14 (f 13 (j r) (j u)) (f 15 (j v) (f 16 (j w) (j z)))))) (_zz4 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 f15) (_zz8 f16 f17 f18 f19 f20 f21 f22 f23) (_zz8 f24 f25 f26 f27 f28 f29 f30 f31))
 .have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_eu1 eu
  have f5:=_ph_er1 er
  have f6:=_ph_er2 er
  have f7:=rn
  have f8:=_ph_so1 so
  have f9:=an
  have f10:=zn
  have f11:=_ph_d4a gd
  have f12:=_ph_o1a ord
  have f13:=_ph_o1b ord
  have f14:=_d a
  have f15:=_ph_d4c gd
  have f16:=_ph_g4a ge gd
  have f17:=_ph_g4c ge gd
  have f18:=_ph_zz zz
  have f19 : 0 <= u := by clear * - near;omega
  have f20 : 0 <= (-u) := by clear * - near;omega
  have f21 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f22 : 0 <= D+(-g)+i+r := by clear * - near;omega
  have f23 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-1)+z \/ (0 <= (-1)+(-z) \/ (0 <= 3+(-n) \/ 0 <= (-6)+D))))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f24 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-1)+z \/ (0 <= (-1)+(-z) \/ 0 <= (-2)+D)))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f25 : 0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w := by clear * - bad ge;omega
  have f26:=_a (a/2)
  have f27:=_b i
  have f28:=_a ((r-e)/2)
  have f29:=_c 1 (-2) (g/4) rfl
  have f30:=_c 1 (-2) ((r-e)/2) rfl
  have f31:=_b k
  have f32:=_c 1 (-2) w rfl
  have f33:=_b v
  exact certf2waT (f 8 (f 4 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (j (g/8)))) (f 6 (f 5 (j ((r-e)/2)) (j a)) (f 7 (j b) (j e)))) (f 12 (f 10 (f 9 (j g) (j i)) (f 11 (j k) (j n))) (f 14 (f 13 (j r) (j u)) (f 15 (j v) (f 16 (j w) (j z)))))) (_zz4 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 ⟨f15,f16⟩) (_zz8 f17 f18 f19 f20 f21 f22 f23 f24) (_zz8 f25 f26 f27 f28 f29 f30 f31 ⟨f32,f33⟩))
 .have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=en
  have f6:=_ph_eu1 eu
  have f7:=_ph_er1 er
  have f8:=_ph_er2 er
  have f9:=_ph_so1 so
  have f10:=an
  have f11:=zn
  have f12:=_ph_d4a gd
  have f13:=_ph_o1a ord
  have f14:=_ph_o1b ord
  have f15:=_ph_lo1 lo
  have f16:=_d u
  have f17:=_d a
  have f18:=_ph_d4c gd
  have f19:=_ph_g4a ge gd
  have f20:=_ph_zz zz
  have f21 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f22 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f23 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f24 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f25 : 0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w := by clear * - bad ge;omega
  have f26:=_a (a/2)
  have f27:=_c 2 (-3) k rfl
  have f28:=_c 4 (-5) r rfl
  have f29:=_c 5 (-6) u rfl
  have f30:=_c 2 (-3) r rfl
  have f31:=_b i
  have f32:=_b (u/2)
  have f33:=_c 1 (-2) ((r-e)/2) rfl
  have f34:=_b v
  have f35:=_c 2 (-3) (u/2) rfl
  have f36:=_c 4 (-5) g rfl
  have f37 : (0 <= (-1)+(-(a/2))+((r-e)/2)+b+(-g)+(-2)*i+(-k)+(2)*v+w \/ 0 <= (a/2)+(-((r-e)/2))+(-b)+g+(2)*i+k+(-2)*v+(-w)) := by clear * - ;omega
  have f38:=_c 1 (-2) (g/4) rfl
  have f39:=_b (g/8)
  exact certf2waL (f 8 (f 4 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (j (g/8)))) (f 6 (f 5 (j ((r-e)/2)) (j (u/2))) (f 7 (j a) (j b)))) (f 12 (f 10 (f 9 (j e) (j g)) (f 11 (j i) (j k))) (f 14 (f 13 (j r) (j u)) (f 15 (j v) (f 16 (j w) (j z)))))) (_zz8 (_zz5 f0 f1 f2 f3 f4) (_zz5 f5 f6 f7 f8 f9) (_zz5 f10 f11 f12 f13 f14) (_zz5 f15 f16 f17 f18 f19) (_zz5 f20 f21 f22 f23 f24) (_zz5 f25 f26 f27 f28 f29) (_zz5 f30 f31 f32 f33 f34) (_zz5 f35 f36 f37 f38 f39))
private def tblf2wbA:=(f 23 (f 11 (f 5 (f 2 (f 1 bf aP) (f 3 dj (f 4 aV cE))) (f 8 (f 6 bx (f 7 bd (j (l (d (d bL aa) P))))) (f 9 (j (l (d (d bA W) ah))) (f 10 aT fK)))) (f 17 (f 14 (f 12 dm (f 13 aY (j (l (d bM aE))))) (f 15 (j (l (d (m (4) 5) aF))) (f 16 c8 cO))) (f 20 (f 18 a8 (f 19 (j (l (d (d ar (m (4) 4)) ab))) (j (l (d (d (p 7) (m (8) 1)) ai))))) (f 21 (j (o (l (d (d aR P) cC)) (l (d (d (d (d aa S) T) P) ac)))) (f 22 a3 (j bK)))))) (f 34 (f 28 (f 25 (f 24 (j (o (l ak) (l (d L ak)))) (j (o bq (l cD)))) (f 26 (j (l (d (d cb W) ab))) (f 27 (j (l (d (d (d U cx) aa) ae))) df))) (f 31 (f 29 (j (o (l (d (d K (m (-4) 4)) ae)) (l al))) (f 30 (j (o (l (d (d am (m (4) 4)) ab)) (l (d U al)))) (j (l (d (d (d (d (d (d (d (d (d (d a9 (m (-16) 1)) (m (7) 7)) bN) b8) (m (-6) 10)) (m (-24) 11)) (m (-8) 12)) cK) (m (16) 15)) bU))))) (f 32 cp (f 33 (j cQ) aA)))) (f 40 (f 37 (f 35 (j eT) (f 36 (j (o (l (d c1 (s 2))) (l (d aM (q 2))))) (j (o (l (d (d (d (d (d (d dZ a4) bh) W) b5) cN) bl)) (l (d (d (d (d (d (d (q 2) aS) bo) aa) aR) a1) b9)))))) (f 38 (j (o (l (d (d cg (m (-3) 4)) ae)) (l (d (d dI (m (3) 4)) ab)))) (f 39 (j dc) (j (o (l (d (d (d c1 T) L) b9)) (l (d (d (d aM ad) V) bl))))))) (f 43 (f 41 (j (o (l (d (d (d (d (d aM aJ) ax) ad) V) ag)) (l (d (d (d (d (d c1 aB) aC) T) L) af)))) (f 42 (j (o (l (d (d (d (d (d (d K aB) (m (-3) 5)) b5) ah) ae) ak)) (l (d (d (d (d (d aJ (m (3) 5)) aR) P) ab) ac)))) a5)) (f 44 (j (o (l (d au ax)) (l (d bO aC)))) (f 45 cm (j (o (l (d (d (d (d (d (d bW au) ax) ai) ad) V) ag)) (l (d (d (d (d (d (d cF ap) aC) S) T) L) af))))))))))
private theorem certf2wbA (c:Int.Internal.Linear.Context) (h:present c tblf2wbA) : False :=
 peelFalse c tblf2wbA
  (pS 28 (pS 31 (pC 16721 1 0x26a3f12785) (pS 32 (pC 16737 1 0x6925040c31185) (pS 33 (pC 12641 1 0x871822385) (pS 23 (pC 20838 14 0x1601c26c417c10a9b4acc2d0324f615601c20be0854eb584acc2d0324f6142fb581468188230ad88a6c1761eb28e112b1caf2c340a3042a6d2b2077b619f25603c40ce4ac7439c43228ce0c4e816d1d88b0a18958017d2b14d6b0f10968e581e85051821536709dd796bd47f35f605f4aac9d0292d738d5227248616d3584ac815603ec64c17c10a9b82870967b0b6272c078817d9392b1d0e710c8a338313a05b47690c285f146b0193821536959aa207384a3d859ca19336210eb0031b9929b03df41c2042a6d2b34af752f1332b2c073a395b121910e7083182153695985b0f616505f40a3a1ac0a4288c2d05947047239a89d02da39c8616446742810334758017dec256828e659444d042a74e138af793f122810334758017dec414732ca22682153a958e138af793f12a1651c20bf05de58e8256e4a26b4f1100854ea5675421ef342f8a329cd250412b7b095a0a39c6203a186b0a539a492b7b1051ce3100be3a10d0a3588c2a8ad416005f146814e102153a95985b4751ec2c65947047239a89d02da39c8616436282e53587a065944ac72bd814817c10a9b4ac709e97be91890be4adec39c89cd4174a5642828010a9b384d6d19ec3e352b34940ab019305f042a6dec414384b3d85140f0c31a56732c98b435489a0854d9c26369cf63f0f9199482f8a3738365ec25668eb00b5b28042a6e0a1c271ec2c629c81495bd84ace71aa3100be3a146b0b42b0a0580c982f821536f612b35440e70967b0a8182fb9a146494b5b48042a6dec25682f13587aca38503d8545428095b9c64d139a385f042a6dec256820b50e13c2f616b05f45428e0bb99690ba5ec32889a0854da56384eebdc2cfc485f45428ca6b487864ae0bba561eb116930a4adce44e69217dec2e782082985ac17c51bc364ed25040e873513a0828a616750a8281a4a07581051ccb268a053939a70b49ec2ca0ce28db12071d105dccc4d042a6d2b1c271efa7e242f8e81468148930b402f8a3580c9c10a9b4acd51039c251ec2ce8d31439d1ca8186670b29651c11c8e6a2740b68e7218590e9844) (pC 20838 12 0x580709b105f042a6d2b30b40c93d850bed6051a06208c285f7b028d032e71d105dccc4d690a1f85140b002fbd864e81c74256828e662682153a709c7b1f894acd2502ac064c17c10a9b7b1050e12cf615e1ac00bec9ca6821256a6d2b41773ad3d031c271ec285f256f61ce44e6a0ba52b2141400854d9c26b68cf61f1a281e18634ace65931686a913410a9b384c6d39ec7e1f234ab4c74281603260be0854dbd84acd51039c259ec28a040cf0d6005f256e4993c4d68e0854da5681e709e7b0a8a85012b738c9a273470be0854dbd84ad0416a1c2785ec2d6454281ccb2629ad1d60068042a6d2b40f384d3d85a93144e0be28c7412b82ee4a26b4f410949850bef61739c1256e722740b69292185ac17c51bc364ed25040e84ad051cd44e590c2ce0be28c7412b82ee4a26b4f41094985256e72273490bef6173c10414c2d60be28de1b276928207439a89d0414530b39450786704a72cb6a0868439e3265f132182c00be28d029c2042a752b30b68ea3d850be28d6036240ef112b41473acb626821536709c57bc9f89580d89e21c2828c2d2b39d89e534368a3042a6d03bf2f61542555804b5ce0e86c4864519c2042a6e05b0f791f13682f8e81468148930b41651c11c8e6a2740b68e7218590ea344))))) (pC 16742 5 0x160454503842f8434e4ad85e8ea3d85d24a08186230b02c070a2a17c21a7256c2f4949ec2d49545f113c2be0858c111c2c2))
  h (by decide +kernel)
private def tblf2wbB:=(f 28 (f 14 (f 7 (f 3 (f 1 bf (f 2 aP dj)) (f 5 (f 4 aV cE) db)) (f 10 (f 8 fo (f 9 e0 dm)) e9)) (f 21 (f 17 (f 15 c8 (f 16 cO a8)) (f 19 (f 18 dg dk) (f 20 bE (j (o (l (d (d T P) ac)) (o (l (d (d (d (d aa a2) aR) P) cC)) (l (d (d (d fl (m (10) 11)) (m (8) 13)) (m (-10) 16))))))))) (f 24 (f 22 bu (f 23 bz bX)) (f 26 (f 25 cR (j (l (d ai P)))) (f 27 (j (o (l (d (d bg P) ak)) (l (d (d bg T) P)))) ed))))) (f 42 (f 35 (f 31 (f 29 eP (f 30 df (j eR))) (f 33 (f 32 (j fI) eB) (f 34 aA cw))) (f 38 (f 36 (j em) (f 37 bJ a5)) (f 40 (f 39 be (j fM)) (f 41 ca (j eL))))) (f 49 (f 45 (f 43 bZ (f 44 bc (j (o (l (d (p 6) ac)) (l (d bk ak)))))) (f 47 (f 46 (j fC) cm) (f 48 (j (o (l (d (d (d ap (m (3) 5)) W) ab)) (l (d (d (d dU (m (-3) 5)) aa) ae)))) b1))) (f 52 (f 50 (j (o (l (d aK ac)) (l (d aN ak)))) (f 51 (j (o (l (d (d (d aj (m (3) 4)) ax) ae)) (l (d (d (d U (m (-3) 4)) aC) ab)))) (j (o b7 (l bO))))) (f 54 (f 53 (j fA) (j (o (l (d (d (d (p 6) aJ) bj) ax)) (l (d (d (d bk aB) br) aC))))) (f 55 (j (o (l (d (p 5) V)) (l (d bv L)))) (j c0)))))))
private theorem certf2wbB (c:Int.Internal.Linear.Context) (h:present c tblf2wbB) : False :=
 peelFalse c tblf2wbB
  (pS 26 (pS 30 (pS 31 (pC 16721 1 0x13f0ab85) (pS 31 (pC 16742 3 0x315812638410d3bac92784c0ca418597c6210dc2c40858a110c2c2) (pS 33 (pC 12641 1 0x871422185) (pS 35 (pS 36 (pS 31 (pC 20838 3 0x73e5a047b0a5a11292472443985a089471a5509ad21e19c1042a7449b9f897069872c97a0c2ca) (pC 20838 21 0x2c04aa134e102153ed6449b0940ca41851e0b98e102153a24d26b096b281d4830a955ac8f040c41185c0189263591c6818a230a5ddd922f0c43c126b475800854ebd812715e0a30f38508c6c1e4a252eeebc310f049ad1d6002153af6049c57828c3ce1413968312a1603c44305ddd78f00c4d1c10a9d12715e0a30f49a70a09cb41895038d03177858e499b44b69081d85dcfb90c0f026ae719b3478af03d731c15a6ffa4e27620673e4bc6730b78312251e0935a3ac07dccb410a9d82824ce135b0614312251e0935a3ac07dccb410a9d82824ce135061542c0858d5196c5771e38caf9350c4fb810a9d43824d269c28860c2a8b8818bac2c764cb625b483abd1e13b1ba90339b2e432585c88947806268eb0010a9d12715e163b461e935e21c27a0c296b7688949790de17420673e4bc6730b7ac2556b23c103104617032d0c512d6002153a24cb5c27724d3926a06788709e830b59128f065ad1c99c5773903df72e6382b13854aad6478206208c2e0266e7c71a0669112e13bee61cb98e0af39652713990339b2e432585c8894b5b9b1e0cb4313475cd15e07a4d5bcefcaa6251296b7361887824d68eb9a2bc1465abcdfc4fc4a844a5adcd8f065a189a3bee042a7449c5781e9356a1c2854efcb0625416b44a4cdc910e61471a062665ae18bb265512da424761732067365c864b0b92b2252d0ebc7806268eb01f702153a24e2bc3161e934e140b32df93892ab591e08188230b81952e67867052ab5981315dc796844a4bd86f0b510339f25e33985bd72d2550acb019682153b09dad09340cf10e13106152ac276b4cb5f72188aee3cb412f51bc2a0673e4bc6730b792a84d580fb81096853a24e2bc2773ed6987a06384f4185b96a74444a38da442c5cc964c530a89471b48858b992c98a615442c5ccd51128e3288c2a844a95426ac02d60854e9297b024e2bc2c738d65879c2820c2d844a38da416b724ca92c84d896b0010a9d7b024e071c2820c2d66545a1129294ab15dce35981eb99e19c1609c2d494815cf92919bc2d298490b439243838c2b34878670410a9d4aa24e25c1a61cb262830b41f15f09ec2be)) (pC 20833 1 0x38d0325509ad21e19c1042a749209373712e0d30e59304185)) (pC 16742 2 0x315812638410d3bac92784c0ca4185f0ec018a1838dc20869d24e4dc2747620c2c4))))) (pC 20838 14 0x2c01c670810a9e12693584b5940ea41850c4931ac8e340c51185580189128f03840854f09349ac25a3ad0614312251e0935a3ac02d60854f1297b024e2bc14738c3ce145b0614312251e0935a3ac02d60854f1297b024e2bc14738c3ce1450615406244a3c126b475800854f3d81265de2bc14722c3ce141b0614312251e0935a3ac0042a79ec0932ef15e0a39161e70a0830aa1128f02ee4a5cdb2a0c512da3ac0042a79ec09381c934e145061775244a3c0313475800854f3d81265ae2bc14722c3d269c2820c2a80c49351296b724d659544b5800854f3d8127038e13d0616b4a0acca9e19c1042a7899a184aa24e2bb9c6b303d64bd0616a2c01e0f0ce113373712e13b0968e18810a9e126935e18309d89cd112ab591e08188230b8232c04aa15a139c2042a79ad0936128196830b381098a110c2c2)) (pC 16737 1 0x5812a89ac53854eeb44982184c0cb4185))
  h (by decide +kernel)
private def tblf2wbT:=(f 17 (f 8 (f 4 (f 2 (f 1 a3 cf) (f 3 (j (l (d ax S))) bw)) (f 6 (f 5 (j bT) (j (l (d (d a4 aD) L)))) (f 7 (j (l (d (d aS az) V))) bQ))) (f 12 (f 10 (f 9 (j (l (d (d (d (d ax bG) aX) cB) af))) (j b7)) (f 11 bm (j (l (d cd ao))))) (f 14 (f 13 dr d4) (f 15 eA (f 16 bE (j (l (d aH aw)))))))) (f 26 (f 21 (f 19 (f 18 bz cu) (f 20 aT (j b2))) (f 23 (f 22 (j c3) (j (o (l (d (d (d (d ap b4) T) L) ag)) (l (d (d (d b4 S) aR) L))))) (f 24 (j (l (d (d am W) ad))) (f 25 (j (o dB (l (d ay W)))) (j (l (d (d (d (d (d (d (d (d (d (d a9 c6) (m (7) 5)) (m (3) 6)) cA) (m (-6) 8)) (m (-24) 9)) (m (-8) 10)) (m (-5) 12)) (m (16) 14)) bV))))))) (f 30 (f 28 (f 27 (j e5) b1) (f 29 aA (j eE))) (f 32 (f 31 (j (o (l (d aK ao)) (l (d aN aw)))) bH) (f 33 bF (f 34 a5 b6))))))
private theorem certf2wbT (c:Int.Internal.Linear.Context) (h:present c tblf2wbT) : False :=
 peelFalse c tblf2wbT
  (pC 20838 8 0xc1d202185ae758258e228407047a8830ac338560e388c20da2c403842443b0ae1200511c05080e2215ae23d4431630ab33854808856b9d00a25080e31611ea20c22cce16101c21221d8570380c22d83a014484b064ac5090b88f01ca21a670b0182d56a877a051097aca752004b2840710b88f710611e16769989480b54ef04b33e36ca101c42e23d44305619c2ad56a8742051097aca752004b28467c0e21711ee21e167699897cf16ac126a674084a9d62c12c6db832820710b88f4906160671b897407084887615c31a1b66106d15b2406a8c6a0528c706520e81095ac1450b88f01c611e67425a2c)
  h (by decide +kernel)
private def tblf2wbL:=(f 33 (f 16 (f 8 (f 4 (f 2 (f 1 bf aP) (f 3 dj aV)) (f 6 (f 5 cE bd) (f 7 fo e0))) (f 12 (f 10 (f 9 dm aY) (f 11 cc dC)) (f 14 (f 13 ce c8) (f 15 cO a8)))) (f 24 (f 20 (f 18 (f 17 dg dk) (f 19 bE bu)) (f 22 (f 21 bX cR) (f 23 (j (l (d (d dF P) ak))) (j (l (d (d (d az a2) ah) ac)))))) (f 28 (f 26 (f 25 eG (j (l (d (d (d e3 (m (5) 11)) (m (4) 13)) (m (-5) 16))))) (f 27 (j (o bq dJ)) ed)) (f 30 (f 29 eP df) (f 31 (j eR) (f 32 (j fI) eB)))))) (f 50 (f 41 (f 37 (f 35 (f 34 (j dc) aA) (f 36 cw eF)) (f 39 (f 38 (j (o (l (d (p 14) ab)) (l (d (A (p 15)) ae)))) (j em)) (f 40 (j (o (l (d aH ap)) (l (d ar au)))) (j (o (l (d (p 11) ac)) (l (d (A (p 12)) ak))))))) (f 45 (f 43 (f 42 (j (o (l (d bW (s 2))) (l (d cF (q 2))))) (j (o (l (d (p 9) ah)) (l (d (A (p 10)) P))))) (f 44 (j (o (l (d ar aJ)) (l (d aH aB)))) (j (o (l (d (d (d (d (d (p 11) aw) S) b5) ah) ab)) (l (d (d (d (d (d (A (p 12)) ao) ai) aR) P) ae)))))) (f 47 (f 46 (j dx) (j eL)) (f 48 (j (o (l (d (p 8) ah)) (l (d (A (p 9)) P)))) (f 49 (j (o (l (d (d (d (d (d (d (d dN bA) W) bg) ad) L) bR) (m (2) 16))) (l (d (d (d (d (d (d (d av bL) aa) a2) T) V) bs) cC)))) (j (o (l (d (p 12) ai)) (l (d cl S))))))))) (f 58 (f 54 (f 52 (f 51 bH a5) (f 53 (j (o (l (d aN ap)) (l (d aK au)))) (j (o (l (d (p 17) ac)) (l (d (A (p 18)) ak)))))) (f 56 (f 55 (j (o (l (d aK aJ)) (l (d aN aB)))) (j (o (l (d bv ap)) (l (d (p 5) au))))) (f 57 be cv))) (f 62 (f 60 (f 59 b1 (j c9)) (f 61 ca (j eT))) (f 64 (f 63 (j fA) es) (f 65 (j (o (l (d (d (d aj ap) ax) W)) (l (d (d (d U au) aC) aa)))) (f 66 bZ (j (o (l (d aj ap)) (l (d U au)))))))))))
private theorem certf2wbL (c:Int.Internal.Linear.Context) (h:present c tblf2wbL) : False :=
 peelFalse c tblf2wbL
  (pS 30 (pS 31 (pC 16721 1 0x13f0a785) (pS 31 (pC 20838 20 0x3a524e81466f0ab007b3c33844ddcdc4a610d18c4a560980894e8927960e137acd580815e19c226f151ce4186106252b04c044a74493c30613b13b9b50f640a30f85d89c42602253a6c84936a82cf0d781c82da4ba2a39c780e0e277d8698986ada92b04c40af0ce082253a4d04939b894c3564410614d904d614c4b6f86a958260eb580088b6a9d7b424a2a39e61c818e1450615a6a6d4130c4a3326824a2a416738c39e1ad8044a74e13d3868313a1b5189786b020c2560985b41129d4664b849454738c38e1450617364a89c42616d125151cf30e5808c09729d32e03dec1c278585ce23cdc48156036f4b21305829d7b065c079c25a0c2e0312dbc75bc35810612b04c40c5b41129d25c24a2a39c61c70a4830b79e1a1573c4b886f0b705216d0d249dc8a4b382b01b602253a87184350616d0a40d2b01259c274adb22518982cc35e1b04616c0a40d23ad02a4b312d1c1129d24f1520b39c61cf0d6c1c28a0c2d6580f0ce1189830c222a38e4ac1305482253a49d0e3d38cf934a72c040af0ce1127736daa253083129582602253a249e58309b891481a502bc33820894e927736da925c4a31305986ac8820c2d4580399e19c21520894ea4c850c21ac206620c2d2580398e10a4044a74c4c28610d59032d061683c374a49d0a90e61670e640a18da3a4b313059e1ad83842901129d610e4185992852063112c2c84be18c4330b181118910fc2c4) (pS 38 (pC 20855 18 0x40523b71b49388a30981662158008c38202251f11278878506d1b892bc71f23b40520de14f8a7c23d853e71f2bc10f614f82a4699015e0da1d61206122cc2527925e4bc1ac020a8dd1c109481128fa463043432c830a34c80a146d0e91661302cf06b30704252044a3ac10e20c2b8fa199200c6f0ab70f08146c4282a374704919010d0ca3a22462e01ee20c2a198d334392119924995740b388b20c452c370a146866374918d0cb01032a3a484f2a22462e01f128e38c1c70516a0c2c22198d3343999249c0b320adc3c19c0a8230b04e057847614685c374918d0cb00044a3a664f2a22512902ee38c1c705220c2b2332029203888c730b008c7ca437480af06146d0eb09030916612916c2b8f2200dd24984634381128f99908940b3c1ad81c438272d66ff54d33208d61428c6e9231af501d6008ec08947cb01e68cc844a25205dc79838e0a4418534641ba6bd40771f24028de14f9014901c4463985800a31ba48c6bd4075b881951d11231700f89473e60e7843828350615e0d6e0e09cf9af6229820cc849147525803d015a541a46e26229cf9af583524c2310144916c1293385487c1ba4053324936875b881638ce15c028daf4cc923205d0156004c0089475e60e09841856460467836bd58481849330930b615e9d1e0d055c788b8837855c29f08f614f9e0dc7c8ed054839853e761a64053096874932bc81671162188a506e15e1e0d8850546e96e0e08c26021a19258230089474449c41851ba40568778323b49371b88a30981660d584381684615e0d885610e0524cc26021a586e88ee251c3901da398576741a64056874933098166215b8783381504615c108088c2441f8544) (pC 20855 15 0x34c80ad0cf06b0061303092c118704044a3e224c10e20c2913a2038dac0092054bc19c1245c45184c0b30401128ebca34ff11b8d71f43324018de15e0d601aa8c26061258230e090cc089474449821a41856aa30978358081849608c2ad02251d43322e11289471c60e38289061550490ab42a5c4522ce05601ab10cc089475821841855a1240a958048b78338222741571c6ac88a30981660d704615619939014901c4463985805801a678338212902251d48c82860869840661061549600698e08490089474c260a1821a59019641855078341571f22e20de1571e0d600490249054698e08089475231821a1984185483e29f08f614f9601e0ce09c7e228c25821a35258230698089474449019e5418ae24f8088c2441f8544)))) (pS 61 (pC 20833 1 0x3c36fab120c25331262d85) (pS 64 (pC 16753 1 0x405481c4463985) (pC 20855 16 0x40523b71b49388a30981664158008c38202251e11278878506d1b8973e24240518de146ad015a19e0d600c26061258230e08089478449821c41851ab40568778358030981838212402251e4966086906155849028c42585480a31ba48c40658081951e24279511231700f89471c60e382804d075318946845800a378338273e48b88a30981660802251e112405710611b891ba0a340624233f71b48c88a81664158038251e11200f7888150611b890a34331ba48c68658051e23b79511233f00f89481771c60e38289061428d0cc6e8cfd231a1960190547a05de5444803ce09c4185667e78373e24241520e6161119f06e9014c25a1de0d6e2061258231904089478448e09c41851ba4053324936875b881638ce14cc8235851ba40524271b64188a30968780d49608c58002251f79a112382890614d06e9af501dc7c900a37853e1ba4053096872422ae49381671f64188a586e14f86e9af501c8b9c40a37855c1ba40530968778358081849608c02251e24211289471c60e3828906161191c1d1e0dc7c8ed054839853e1ab40568678358030981849608c38202251e1126087106146ad015a1de0d600c26060e08490089479259821a4185561240a31096152127c28c41985463e49f089e14f9d8088c2441f85447830a364158438148b30980802251e69611240569061524c231e0ce0408947daf4448c26059905621015a418571f43324018de150cc6e828d905a19e0ce04af00894788b844a251c71232039622241856bd4331ba183e15d1e0d055c7c8b8837855c663e40523b7392ae20fe15014908ab9c7daf588428e2296e008947844a035231e10e0a0418524242e71c64178389468e5840a348c5669414c79b08c82b70f06702613010926d2c477128e1c83855cd1fc2b83b11db9ca0d95710430a45ce20926118f06702044a3cd7a66422502cc82b10e41bf25e0c28d0546e9231a188eccc8aba25205dc41905a1d851ba6bd40722e71028de15d191d971ce524e228c26059885600230e08089478449e21015c141b46e25c8f924c231e0ce04089479af4448c26059885621015a41854271f49388a30981662158008c38202251e11278840570506d1b8949308c78338102251e11230981662158840571f88a705061b89423e4649f08c78338102251e6bd112309816641588405690614f927c227853e022309107e151209601e0ce0924e228c26059820af1c3490023147844803de837c47cd78))))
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
 .have sm:=msm g0
  have thr:=mth g0
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=en
  have f6:=_ph_eu1 eu
  have f7:=_ph_er1 er
  have f8:=_ph_er2 er
  have f9:=rn
  have f10:=_ph_ki ki
  have f11:=_ph_so1 so
  have f12:=an
  have f13:=_ph_d4b zd
  have f14:=_ph_d4a zd
  have f15:=_ph_o1a ord
  have f16:=_ph_o1b ord
  have f17:=_d a
  have f18:=_f u
  have f19:=_h g
  have f20 : (0 <= (2)*i+r+(-2)*w \/ 0 <= (-e)+g+i+r+(-w)) := by clear * - sp;omega
  have f21:=_ph_z0 g0
  have f22:=_ph_zz g0
  have f23 : (0 <= w \/ 0 <= k+w) := by clear * - zero;first | omega | (by_contra! tmp;have a0:=zero (by omega);omega)
  have f24 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f25:=_j e u
  have f26 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f27 : 0 <= 2+ht := by clear * - hl;omega
  have f28 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= ht) := by clear * - h0 g0;first | omega | (by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f29 : (0 <= 2+(4)*(u/4)+(-u) \/ 0 <= 1+ht) := by clear * - hh3 g0;first | omega | (by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f30 : 0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w := by clear * - bad g0;omega
  have f31:=_a (g/8)
  have f32:=_a ((r-e)/2)
  have f33:=_a (a/2)
  have f34:=_c 2 (-3) r rfl
  have f35 : (0 <= (-1)+(g/8)+((r-e)/2) \/ 0 <= (-(g/8))+(-((r-e)/2))) := by clear * - ;omega
  have f36 : (0 <= (-1)+((r-e)/2)+(-2)*((e-u)/4)+(-2)*(z/4)+e+(-2)*i+(-2)*k+(2)*v \/ 0 <= (-((r-e)/2))+(2)*((e-u)/4)+(2)*(z/4)+(-e)+(2)*i+(2)*k+(-2)*v) := by clear * - ;omega
  have f37 : (0 <= (-2)+((e-u)/4)+(-3)*(u/4)+u \/ 0 <= 1+(-((e-u)/4))+(3)*(u/4)+(-u)) := by clear * - ;omega
  have f38:=_c 1 (-2) k rfl
  have f39 : (0 <= (-1)+(g/8)+i+k+(-2)*v \/ 0 <= (-(g/8))+(-i)+(-k)+(2)*v) := by clear * - ;omega
  have f40 : (0 <= (-(g/8))+(-((e-u)/4))+(-(z/4))+(-i)+(-k)+v \/ 0 <= (-1)+(g/8)+((e-u)/4)+(z/4)+i+k+(-v)) := by clear * - ;omega
  have f41 : (0 <= (-1)+((e-u)/4)+(-3)*(z/4)+(-2)*i+(-r)+u+w \/ 0 <= (-((e-u)/4))+(3)*(z/4)+(2)*i+r+(-u)+(-w)) := by clear * - ;omega
  have f42:=_b e
  have f43 : (0 <= (u/4)+(-(z/4)) \/ 0 <= (-1)+(-(u/4))+(z/4)) := by clear * - ;omega
  have f44:=_b v
  have f45 : (0 <= 1+(-(g/8))+(u/4)+(-(z/4))+(-g)+(-i)+(-k)+v \/ 0 <= (-2)+(g/8)+(-(u/4))+(z/4)+g+i+k+(-v)) := by clear * - ;omega
  exact certf2wbA (f 9 (f 4 (f 2 (f 1 (j (a/2)) (j (g/8))) (f 3 (j ((r-e)/2)) (j ((e-u)/4)))) (f 6 (f 5 (j (u/4)) (j (z/4))) (f 7 (j a) (f 8 (j b) (j e))))) (f 13 (f 11 (f 10 (j g) (j ht)) (f 12 (j i) (j k))) (f 15 (f 14 (j r) (j u)) (f 16 (j v) (f 17 (j w) (j z)))))) (_zz8 (_zz5 f0 f1 f2 f3 f4) (_zz6 f5 f6 f7 f8 f9 f10) (_zz6 f11 f12 f13 f14 f15 f16) (_zz6 f17 f18 f19 f20 f21 f22) (_zz5 f23 f24 f25 f26 f27) (_zz6 f28 f29 f30 f31 f32 f33) (_zz6 f34 f35 f36 f37 f38 f39) (_zz6 f40 f41 f42 f43 f44 f45))
 .have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=en
  have f6:=_ph_eu1 eu
  have f7:=_ph_er1 er
  have f8:=_ph_er2 er
  have f9:=_ph_so1 so
  have f10:=an
  have f11:=zn
  have f12:=_ph_d4b gd
  have f13:=_ph_d4a gd
  have f14:=_ph_o1a ord
  have f15:=_ph_o1b ord
  have f16:=_d a
  have f17:=_g u
  have f18:=_f u
  have f19:=_ph_d4c gd
  have f20 : (0 <= i+r+(-w) \/ (0 <= (-e)+(2)*g+(2)*i+r+(-2)*w \/ 0 <= 4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)) := by clear * - ml;omega
  have f21:=_ph_g4a ge gd
  have f22:=_ph_g4c ge gd
  have f23:=_ph_zz zz
  have f24 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f25 : 0 <= (-g)+r := by clear * - far;omega
  have f26 : (0 <= (-2)*g+r+w \/ 0 <= (-2)*g+i+r) := by clear * - far;omega
  have f27:=_j e u
  have f28 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f29 : 0 <= 2+ht := by clear * - hl;omega
  have f30 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= 1+ht) := by clear * - h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f31 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-u) \/ (0 <= (4)*(u/4)+(-u) \/ (0 <= (-2)+(-4)*(u/4)+u \/ 0 <= ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f32 : 0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w := by clear * - bad ge;omega
  have f33:=_a (a/2)
  have f34:=_c 1 (-2) (g/4) rfl
  have f35:=_c 2 (-3) ((r-e)/2) rfl
  have f36:=_b ((e-u)/4)
  have f37:=_b e
  have f38:=_b i
  have f39:=_c 3 (-4) w rfl
  have f40:=_a (u/4)
  have f41 : (0 <= ((e-u)/4)+(u/4)+(-e) \/ 0 <= (-1)+(-((e-u)/4))+(-(u/4))+e) := by clear * - ;omega
  have f42:=_c 2 (-3) k rfl
  have f43:=_b (u/4)
  have f44:=_c 6 (-7) w rfl
  have f45:=_c 4 (-5) k rfl
  have f46:=_b v
  have f47 : (0 <= (-((e-u)/4))+(3)*(u/4)+e+(-u) \/ 0 <= (-1)+((e-u)/4)+(-3)*(u/4)+(-e)+u) := by clear * - ;omega
  have f48:=_c 1 (-2) ((r-e)/2) rfl
  have f49:=_c 4 (-5) w rfl
  have f50 : (0 <= (-2)+(3)*((e-u)/4)+(-(u/4))+u \/ 0 <= 1+(-3)*((e-u)/4)+(u/4)+(-u)) := by clear * - ;omega
  have f51 : (0 <= ((e-u)/4) \/ 0 <= (-1)+(-((e-u)/4))) := by clear * - ;omega
  have f52:=_c 6 (-7) u rfl
  have f53 : (0 <= 6+(-((r-e)/2))+(2)*((e-u)/4)+(-(u/4)) \/ 0 <= (-7)+((r-e)/2)+(-2)*((e-u)/4)+(u/4)) := by clear * - ;omega
  have f54:=_c 5 (-6) k rfl
  have f55:=_c 1 (-2) (u/4) rfl
  exact certf2wbB (f 9 (f 4 (f 2 (f 1 (j (a/2)) (j (g/4))) (f 3 (j (g/8)) (j ((r-e)/2)))) (f 6 (f 5 (j ((e-u)/4)) (j (u/4))) (f 7 (j a) (f 8 (j b) (j e))))) (f 13 (f 11 (f 10 (j g) (j ht)) (f 12 (j i) (j k))) (f 15 (f 14 (j r) (j u)) (f 16 (j v) (f 17 (j w) (j z)))))) (_zz8 (_zz7 f0 f1 f2 f3 f4 f5 f6) (_zz7 f7 f8 f9 f10 f11 f12 f13) (_zz7 f14 f15 f16 f17 f18 f19 f20) (_zz7 f21 f22 f23 f24 f25 f26 f27) (_zz7 f28 f29 f30 f31 f32 f33 f34) (_zz7 f35 f36 f37 f38 f39 f40 f41) (_zz7 f42 f43 f44 f45 f46 f47 f48) (_zz7 f49 f50 f51 f52 f53 f54 f55))
 .have hn:=hn (by omega) (by omega)
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_eu1 eu
  have f5:=_ph_er1 er
  have f6:=_ph_er2 er
  have f7:=rn
  have f8:=_ph_so1 so
  have f9:=an
  have f10:=zn
  have f11:=_ph_d4a gd
  have f12:=_ph_o1a ord
  have f13:=_ph_o1b ord
  have f14:=_d a
  have f15:=_ph_d4c gd
  have f16:=_ph_g4a ge gd
  have f17:=_ph_g4c ge gd
  have f18:=_ph_zz zz
  have f19 : 0 <= u := by clear * - near;omega
  have f20 : 0 <= (-u) := by clear * - near;omega
  have f21 : 0 <= (-1)+n := by clear * - near;omega
  have f22 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f23 : 0 <= 2+ht+(-n) := by clear * - hn;omega
  have f24 : (0 <= 3+(-n) \/ 0 <= (-3)+ht) := by clear * - hn;omega
  have f25 : 0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w := by clear * - bad ge;omega
  have f26:=_c 3 (-4) r rfl
  have f27:=_c 1 (-2) ((r-e)/2) rfl
  have f28:=_a (a/2)
  have f29:=_c 1 (-2) k rfl
  have f30:=_c 4 (-5) g rfl
  have f31:=_b e
  have f32:=_b ((r-e)/2)
  have f33:=_b ht
  have f34:=_a ((r-e)/2)
  exact certf2wbT (f 8 (f 4 (f 2 (f 1 (j (a/2)) (j (g/4))) (f 3 (j (g/8)) (j ((r-e)/2)))) (f 6 (f 5 (j a) (j b)) (f 7 (j e) (j g)))) (f 12 (f 10 (f 9 (j ht) (j i)) (f 11 (j k) (j n))) (f 14 (f 13 (j r) (j u)) (f 15 (j v) (f 16 (j w) (j z)))))) (_zz4 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 ⟨f15,f16⟩) (_zz8 f17 f18 f19 f20 f21 f22 f23 ⟨f24,f25⟩) (_zz8 f26 f27 f28 f29 f30 f31 f32 ⟨f33,f34⟩))
 .have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=_ph_eu1 eu
  have f6:=_ph_er1 er
  have f7:=_ph_er2 er
  have f8:=_ph_so1 so
  have f9:=an
  have f10:=zn
  have f11:=_ph_d4b gd
  have f12:=_ph_d4a gd
  have f13:=_ph_o1a ord
  have f14:=_ph_o1b ord
  have f15:=_d a
  have f16:=_g u
  have f17:=_f u
  have f18:=_ph_d4c gd
  have f19:=_ph_g4a ge gd
  have f20:=_ph_zz zz
  have f21 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f23 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f24 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f25 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f26 : (0 <= (-v) \/ 0 <= (-1)+a) := by clear * - high ii iv vn;omega
  have f27:=_j e u
  have f28 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f29 : 0 <= 2+ht := by clear * - hl;omega
  have f30 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= 1+ht) := by clear * - h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f31 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-u) \/ (0 <= (4)*(u/4)+(-u) \/ (0 <= (-2)+(-4)*(u/4)+u \/ 0 <= ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f32 : 0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w := by clear * - bad ge;omega
  have f33:=_c 1 (-2) k rfl
  have f34:=_a (a/2)
  have f35:=_c 1 (-2) (g/4) rfl
  have f36:=_b (g/8)
  have f37:=_c 14 (-15) u rfl
  have f38:=_c 2 (-3) ((r-e)/2) rfl
  have f39:=_c (-4) 3 ((e-u)/4) rfl
  have f40:=_c 11 (-12) w rfl
  have f41 : (0 <= 1+(-(g/4))+(g/8) \/ 0 <= (-2)+(g/4)+(-(g/8))) := by clear * - ;omega
  have f42:=_c 9 (-10) r rfl
  have f43:=_c 3 (-4) ((r-e)/2) rfl
  have f44 : (0 <= 11+b+g+(-2)*i+(-r)+(-u) \/ 0 <= (-12)+(-b)+(-g)+(2)*i+r+u) := by clear * - ;omega
  have f45:=_c 3 (-4) (u/4) rfl
  have f46 : (0 <= ((e-u)/4)+(u/4)+(-e) \/ 0 <= (-1)+(-((e-u)/4))+(-(u/4))+e) := by clear * - ;omega
  have f47:=_c 8 (-9) r rfl
  have f48 : (0 <= (-1)+(-(g/4))+(2)*(g/8)+e+(-2)*g+(-i)+k+(-2)*r+(2)*w \/ 0 <= (g/4)+(-2)*(g/8)+(-e)+(2)*g+i+(-k)+(2)*r+(-2)*w) := by clear * - ;omega
  have f49:=_c 12 (-13) g rfl
  have f50:=_b a
  have f51:=_b e
  have f52:=_c (-5) 4 ((e-u)/4) rfl
  have f53:=_c 17 (-18) w rfl
  have f54:=_c 4 (-5) ((r-e)/2) rfl
  have f55:=_c (-6) 5 ((e-u)/4) rfl
  have f56:=_b i
  have f57:=_b u
  have f58:=_c 1 (-2) ((r-e)/2) rfl
  have f59:=_a ((e-u)/4)
  have f60:=_a (u/4)
  have f61:=_c 2 (-3) r rfl
  have f62:=_c 6 (-7) u rfl
  have f63:=_c 1 (-2) a rfl
  have f64 : (0 <= (-2)+(-((e-u)/4))+(-(u/4))+e \/ 0 <= 1+((e-u)/4)+(u/4)+(-e)) := by clear * - ;omega
  have f65:=_c 2 (-3) k rfl
  have f66:=_c (-2) 1 ((e-u)/4) rfl
  exact certf2wbL (f 9 (f 4 (f 2 (f 1 (j (a/2)) (j (g/4))) (f 3 (j (g/8)) (j ((r-e)/2)))) (f 6 (f 5 (j ((e-u)/4)) (j (u/4))) (f 7 (j a) (f 8 (j b) (j e))))) (f 13 (f 11 (f 10 (j g) (j ht)) (f 12 (j i) (j k))) (f 15 (f 14 (j r) (j u)) (f 16 (j v) (f 17 (j w) (j z)))))) (_zz8 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 f15) (_zz8 f16 f17 f18 f19 f20 f21 f22 f23) (_zz8 f24 f25 f26 f27 f28 f29 f30 ⟨f31,f32⟩) (_zz8 f33 f34 f35 f36 f37 f38 f39 f40) (_zz8 f41 f42 f43 f44 f45 f46 f47 ⟨f48,f49⟩) (_zz8 f50 f51 f52 f53 f54 f55 f56 f57) (_zz8 f58 f59 f60 f61 f62 f63 f64 ⟨f65,f66⟩))
private def tblf2wc0A:=(f 22 (f 11 (f 5 (f 2 (f 1 bf bx) (f 3 d3 (f 4 bm (j (l (d ci ac)))))) (f 8 (f 6 a3 (f 7 (j cz) (j (l fQ)))) (f 9 (j (l ey)) (f 10 aT fK)))) (f 16 (f 13 (f 12 (j (l (d (d eD cX) aF))) aP) (f 14 (j (l (d cd aq))) (f 15 (j (l (d (m (-4) 6) aI))) (j (l (d (m (4) 6) aL)))))) (f 19 (f 17 (j (l (d (d (d (d V P) ag) aF) aL))) (f 18 (j (l (d (d (d (d L ah) af) aE) aI))) de)) (f 20 dQ (f 21 bb (j (l aq))))))) (f 33 (f 27 (f 24 (f 23 (j (l (d (d T P) aF))) (j (o (l ac) (l cD)))) (f 25 (j (l (d (d dG ai) ag))) (f 26 e1 (j (l (d (d (d bM S) ae) af)))))) (f 30 (f 28 (j (l (d (s 2) T))) (f 29 (j (o (l (d K V)) (o (l (d K L)) (o b2 (o (l cD) (o ck (o cL (o (l (d K aF)) (o (l (d K aE)) (o (l (d K ad)) (o c3 cT))))))))))) (j (l (d (d (d (d (d (d (d (d (d fB (m (6) 8)) bG) aX) (m (-21) 11)) (m (-6) 12)) cK) (m (-2) 14)) (m (16) 16)) (m (5) 17)))))) (f 31 b6 (f 32 (j c9) aA)))) (f 39 (f 36 (f 34 (j (o (l dl) (l ae))) (f 35 (j e4) a5)) (f 37 be (f 38 (j (o (l (d (d (d (d (d (d (d (d (d (d dU ax) (m (3) 6)) W) S) b3) V) bR) af) bU) (m (2) 17))) (l (d (d (d (d (d (d (d (d (d (d ap aC) (m (-3) 6)) aa) ai) cq) L) bs) ag) cX) (m (-2) 17))))) (j (o (l (d (d (d (d (d (d (d (d K (m (3) 3)) aW) ai) cq) a1) P) cX) aF)) (l (d (d (d (d (d (d (d (m (-3) 3) bC) S) b3) cN) ah) bU) aE))))))) (f 42 (f 40 (j (o (l (d (d (d (d (d (d K aS) aC) az) T) L) cC)) (l (d (d (d (d (d a4 ax) aD) ad) V) (m (2) 16))))) (f 41 (j e5) (j dO))) (f 43 bJ (f 44 bt (j ek)))))))
private theorem certf2wc0A (c:Int.Internal.Linear.Context) (h:present c tblf2wc0A) : False :=
 peelFalse c tblf2wc0A
  (pC 20838 21 0x5804aa022027423781009b52ac2dab24761dc2b572549186230b516011f404e846f020136a560bb0b6ac91d8770ab96032831f0106f1678acf441009b7329614aa0271dc2a6b254ca1a3ac01bc63e28c274160804db9952ae0cb9dd0d8d8ca0c7b514d642214ac44023781009b2cae694abcaccf928056146c6af244c7c042549acb2b991bc0804da957d68b589b159ab92a48c31185a8b02148de64463daba022cef4532820136e654ab82ef6969b4a82c06ad240c72461ce0804db9a52a8096770b39aba46580f60c745662041e0220b5665d099505d9118f580378b3c567a20804db994b0a550138ee1560356920639230e704026dcd295404b3b859cb911ac223f0106f020136e654ab0b6ac91d8770ab911191f8083781009b732a5585b5648ec3b85404379abb0b48c54d85580e65ed32292263d0111f84a3781009c52ad3b855c81398570b70202b88b8c8972403402517857047c6f45c82e91d652023a6c2b85381298570a702570ae1010de6b8c2d23153615c11f5c8c29ae24740437a0bc6692263dd096569ac2b85cc882730ae18e2e410ac2b848b00d00b221bc0817309b732a554770b31a4ac08acc888fc9031c82d23965518c2ca911a24204073044b0b01a491f48c311857c3794a05318dc2bc)
  h (by decide +kernel)
private def tblf2wc0B:=(f 22 (f 11 (f 5 (f 2 cy (f 3 bP (f 4 aV eH))) (f 8 (f 6 bx (f 7 bd c4)) (f 9 cM (f 10 (j (l eZ)) aY)))) (f 16 (f 13 (f 12 cc dC) (f 14 ce (f 15 ez ff))) (f 19 (f 17 (j (l (d (m (-2) 0) az))) (f 18 a8 dQ)) (f 20 (j (o (l dp) (o (l (d (d (d (d aa a2) aX) L) cC)) (l (d (d (d fl (m (10) 10)) (m (8) 12)) (m (-10) 16)))))) (f 21 bu bz))))) (f 33 (f 27 (f 24 (f 23 bX cR) (f 25 fX (f 26 (j (o (l dp) (l (d cW ak)))) (j (o (l dp) (l (d cZ ac))))))) (f 30 (f 28 (j (l eS)) (f 29 c5 fa)) (f 31 (j (o bq bT)) (f 32 dY (j (o bK ga)))))) (f 39 (f 36 (f 34 (j fW) (f 35 (j ev) aA)) (f 37 bH (f 38 (j c2) (j d5)))) (f 42 (f 40 (j (o (l (d am ap)) (l (d ay au)))) (f 41 (j eV) (j (o (l (d (d (d (d (d (d (d (d (d aj (q 0)) aM) aS) aa) ai) aX) T) L) b9)) (l (d (d (d (d (d (d (d (d dn av) a4) W) S) bD) ad) V) bl)))))) (f 43 (j cG) (f 44 bB cw))))))
private theorem certf2wc0B (c:Int.Internal.Linear.Context) (h:present c tblf2wc0B) : False :=
 peelFalse c tblf2wc0B
  (pS 32 (pC 16737 1 0x4c012985) (pS 32 (pC 16737 1 0x1904a823185) (pS 32 (pC 20838 16 0x500881ebae6384136048a16b8c606919a022d4c593c4a8044096209bd75cc708268a16b8348cd0116962d24e2532204b0135402e6142d71ebc131a4668089c26a2c2a64a813540220630349731c2052285ae409622c285549af0c50b5c63085c69011834b99549c26862c4e2694c44049d83a804b0134e109f6b834808c1a7aeb25c038b278944049d83a804b0134e109f6b834808c1a7aeb25c18b27894c88093a54342c220c855526b984fb5c7ae348089c27b62c2a2024e685842595001557309f6b8f5c69011384e45c53c4a69c951e19c1630154d0c195cca251009f6b834808b8b161662803429520984d38427dae2201a4045ebac96862cace253424406852c04d500b944fb5c834f5c69011384d458584a852a04d7887084fb5c63088069011834b25a038b278954295026bc438427dae31844034808c1a592d0c593c4a64b013550ae544027dae4131a466808bc4384d45854d09508405848842830b0910bc3117c2c24a8f0ce09a46301560cae551208d1009f6b8349c58b0b29402540aa7081189f6b8c61100d2832f5d64b5161592804a8154e102313ed70d231844034a0d3d7592e458590a012a05538408c4fb5c6308806941a7aeb25a8b0ad01198a111c2c6) (pS 32 (pC 16737 1 0x2200b45) (pS 35 (pC 12641 1 0x8f1422385) (pC 20838 19 0x14012b40cf10e11686b8e7625ac960e08c500d249af2c5a4ec486c500931e21c233cc606941a592818148a06b8e45850d84ad26b1840e5a0cf3d71a515a0d39b59ea00148a06b870a48b0b614004d788c610b8d233c045748a06b9068e135161692800d80a8e10a06b896069191834f7964a066c62c9e243612b50034926a07384b98150a07bcd7211349e16c20650096209bde5cc708268a06b8348cd0116962d24e2532e65005a22b41371e960268a07bcd710d8d2334044e141161533c3500b990b92b3840a85035c1a493604b076a2c2cc05496026a80140d70b43de42e348c8c56834e6d679c2822c2d479415004055401358c3c438427dae0d20230696492b40ed01c5c9f0e9aa8026b18256f10e109f6b834808c1a59281da18b27894ca812c04d8264ade21c213ed706919a022b2503b9161534080a0095a06788708b435c73b12d64b070462806924d7962d27625500405540b9495a0678870a25c0960e5a1c702313ed746924d822c2c080a01e202313ed70b42171a5159cdb1a59e934e13916168345001557292b7867081189f6b834a04b1840ed4585949518c12b40c41185ac68027b0aa01ef2e5256818e144b812c1cb438e05427dae8d249b045850d893103280630348084195d27054270a1b095a807bc34926a07384b981489f6b9089a4f0af783621725634926b07500b981489f6b904ce1383161532800aab9895bc33840a850b5c1a50258c2076a2c28555cc4ade19c105427dae1a14a834a04b1940ee60c5e4c29960d0850616128009ac60e109f6b834808c1a7bcb2493a07680e2e4f874d7bc85c93b08054960268d2322ba44fb5c834709cd8b27899ca0026bde3840a98c2171a504d6489f6b8cce2c5e4a6a41358c2a138427dae0d2023069ef2c925681da038b93e1d3426b18256a84e109f6b834808c1a7bcb2503b43164f129a12a1080b083624c40ca018c0d2021065749c1509c286c4424ad26b07500f78b40d28ad04dcdacf05227dae1c2880e2c286c4424ad26b07500f78b40d28ad04dcdacf05227dae1c28862c2a6b01354009f6b8c61108d2023069ef2e9384c01c593e24e3426a8013ed718c2211a40460d3de5d2709818b2789c6a6a50940254384c620d3de5925a22b38f09a0a84fb5c43634a018b0ad282805ca0a84fbde6b8c4c6924d40c70968b0a992a3182568188230b58d002a111c2d44a8f0ce0b183401360cae551227dae0d2022819c58b0b294012b3840a84fb5c1a4935ef2c963281d88b0a9518c12b40c41185ac68015088e16a32442158b09e40))))))
  h (by decide +kernel)
private def tblf2wc0T:=(f 18 (f 9 (f 4 (f 2 cy (f 3 bP bm)) (f 6 (f 5 (j (l (d cV ac))) bd) (f 7 (j (l (d (d bh aa) P))) (f 8 (j (l (d (d bo W) ah))) aT)))) (f 13 (f 11 (f 10 (j (l (d (d dq cX) aF))) aY) (f 12 (j (l aI)) ce)) (f 15 (f 14 (j (l (d (d (d (d ad P) ag) aF) aL))) (j (l (d (d (d (d T ah) af) aE) aI)))) (f 16 a8 (f 17 (j (l (d bW bj))) bu))))) (f 27 (f 22 (f 20 (f 19 bz (j (l aL))) (f 21 (j (l (d W ac))) aV)) (f 24 (f 23 (j bq) (j (o (l (d (d cW P) aE)) (l (d (d (d bg al) a1) P))))) (f 25 (j (l (d (d cb W) ae))) (f 26 (j (l (d (d (d ar cx) aa) V))) dY)))) (f 32 (f 29 (f 28 (j (l (d (d (d (d (d (d (d (d (d (d (d a9 (q 2)) (m (-16) 4)) (m (6) 7)) bN) a2) (m (-21) 10)) (m (-6) 11)) cK) (m (-2) 14)) (m (16) 16)) (m (5) 17)))) a5) (f 30 aA (f 31 b1 ca))) (f 34 (f 33 bF (j fr)) (f 35 bI (f 36 (j dO) (j (o (l aF) (l (d K aE))))))))))
private theorem certf2wc0T (c:Int.Internal.Linear.Context) (h:present c tblf2wc0T) : False :=
 peelFalse c tblf2wc0T
  (pC 20838 10 0x38170c8b40aa000e89a730441eb34d499010e138de14f12822be816023d6916b25a30e003a269cc110498f2b7a4dc4ae143857e11a8438324deac4968ca1d851c081601a8003a269cc1107ac93245c6459a725cc16fc943857c7034650108cf101d134e60884938c8f556724c81bc2c88d12128043857ce13d691705164b461c00744d398220931e56f49b8970074c5087e15d403500850e10e0632945eb357916b242901d134e608840ade93712074c5087e15d4069057d028c3e15f280808709eb48b592d206f20503a269cc110498e2b7a4dc4a055003798ca517ad22cc545759b00ce485203a269cc1108b5bf30978074c5087e15d2e)
  h (by decide +kernel)
private def tblf2wc0L:=(f 28 (f 14 (f 7 (f 3 (f 1 bb (f 2 aP bP)) (f 5 (f 4 aV eH) db)) (f 10 (f 8 c4 (f 9 cM (j (l eZ)))) e9)) (f 21 (f 17 (f 15 ez (f 16 ff a8)) (f 19 (f 18 dQ bu) (f 20 bz bX))) (f 24 (f 22 cR (f 23 (j (l (d cW ak))) (j (l (d cZ ac))))) (f 26 (f 25 (j (l (d (d (d al a1) ba) ac))) (j (l (d eI (m (-5) 16))))) (f 27 (j (o bq bT)) (j (l eS))))))) (f 42 (f 35 (f 31 (f 29 c5 (f 30 fa dY)) (f 33 (f 32 (j (o bK ga)) (j (o bK (o ds (o (l aa) (o (l (d aj W)) (o dJ (o (l cU) (o cL (o ck (l (d ay (s 2))))))))))))) (f 34 (j fW) (j ev)))) (f 38 (f 36 aA (f 37 bZ bB)) (f 40 (f 39 (j fr) (j (o (l (d aK ab)) (l (d aN ae))))) (f 41 (j cS) (j eV))))) (f 49 (f 45 (f 43 es (f 44 (j fk) cw)) (f 47 (f 46 cm bH) (f 48 bF (j (o (l (d (p 5) ab)) (l (d bv ae))))))) (f 53 (f 51 (f 50 (j d5) (j cG)) (f 52 (j ef) (j (o (l (d aN ax)) (l (d aK aC)))))) (f 55 (f 54 b1 (j (o (l (d (p 16) ac)) (l (d (A (p 17)) ak))))) (f 56 (j (o (l (d (p 8) ad)) (l (d (A (p 9)) T)))) (j (o (l (d av ap)) (l (d dN au))))))))))
private theorem certf2wc0L (c:Int.Internal.Linear.Context) (h:present c tblf2wc0L) : False :=
 peelFalse c tblf2wc0L
  (pS 31 (pC 16721 1 0x13f0a585) (pS 31 (pC 20817 1 0x78d9f512184c8ca32d85) (pS 32 (pC 16737 1 0x4c012585) (pS 35 (pC 12641 1 0x8f1422185) (pS 36 (pC 20833 1 0x3c3648a120c25231462d85) (pS 37 (pC 20838 20 0x2a8788709d3b24896b24b4a06046279ae8d149ae2c5a4ec492540c948c53082d2fb60b3a709aa601189e6ba3462a2cf3852458524a818d7252610aa20b1cce1492a06610f0d544184d662905b0a5a5d3b244d6135032807da08c5035d35c3462a41759e70a28b0aaa02830b015004058068022b0b02b5c24a818d0252610aa20b1cce1602200b4581699222024a31185814092a067861b184284830930c524b61492a064a4c20d541609aa644fb5c2d234408454736b3de21c29362c286c24a9359220855008c5035c2d26a868c5482ee6d67bc43852458524a81984280046281ae1697da3462a418736b3d269c2822c292540c6b929308551058e670a1b092a4d648821403ed046281ae16935c3462a417736b3ce1491616e5aa01b092a4d6488215002313ed70b49aa1a31520bb9b59ef10e149161602a0080b00d0045616054b0495031aa4a4c21e1c165088338524a819e1b08509061359a0416c29250a6c91042a813ed70b4a6b1a26a80845482ee6d67bc438524585ad5092a06340949842a882c73385a1014f840524a818d5252610f0e0b284419c292540cf0c363085090612618a496c2a6b0d821b85b04953584d6488214f89e6b85a4689aa0211520bb9b59ef10e1491616b547cf91005a2c0648880928c46160525cd12d54023140d7068ba761c935033c4384d458524a8198425274f12cc541659caa1e19c1609c2d05cd12d5002313cd7068ba761c935033c4384d458580a80202c034011585804950330834094a0b3a75cd12d23b0b011005a2c0648880928c461604e64814185804950319f4a4c21e1c16508833857c87c2d15f32443e4946230af9e19c16489482698a82cb994482313cd7068a067162c2cc) (pS 31 (pC 20838 14 0x28043e494e11696b8e7625bd5592c1c1189e1a2935e58b49d890e6f0d4024c315060e144b59287cba38e1de08c4f35d8162dab625400f50a2f0ce102343e279ae24d830b24c534b165b1287c7a851500f558c24d064279ae1748a8e6d679c27c62c16ce247a851064934c843662ef0d4c09e6b85d10ac54736b3ce145161439a4c35d0d98b2801de08c4f35c2e8f610ac54736b3ce1453161760f50a2f0d401ae6309341189e6b85d10ac54736b3ce140b160b5f137326ad0a0039bc33843bc11a1f13cd7126c18592629a58b2d89cc3bc36088e16f06c43e49526b07500bc450b5c832f5468997020709ed8b0af0d402f142a494e1032142d7068a4d812c1da8b0a6a8190886172620d887d26a806326857889e6b8f5468810384dec5b56c4a5209abc5e19c113cd70689a10210258b12540ee2c5d64e284f0c3621524a93583a8013cd70b48d13540422a417736b3ce1491616a3c30d885492a4d60ea004f35c2d2344d08108a905dcdacf38524585856077851786a84e102343e279ae24d830b24c534b165b123bc36088e16f21f24a1b183aa1384279ae0d10209360bbd5592e6c599c4d884a84202c244213f8584885e188ae16152) (pC 20838 18 0xe6f0d541c2046281ae0d149b06164a06314d2c596c4a805ee709e4b188965d1ae38e40c08c500d149ae43be4a800f0bdd039c21de08c501746b8e7526c4b81cf25e8b0a1cc9c206610f0d5441849862925b0bc372801ea145e19c2046281ae24d830b250318a6962cb6247a8515008558c24d32e08c5035c2e9151cdacf384f51c5ced9c268637568a01cde1aa038408c4fb5c1a29360c2c940c629a58b2d8980a80202c03401158580a0039bed38427dae0d134004126c18592819a58b2d8986ca00ba1a04ac13625ace40c7084fb5d1a2041e4bc31667123d4289a049b0590328038427dae0107dab25bd8bab3891ea1452689f6b85d1f6a150211521b39b62eb3d4c9c2822c2ead01cd401a04990d8e102313ed718b0d17dab250339161765a808802d160073786a012618a83070a25ac94405d1c70ef04627daec0b16d5b12a007a85178670811a2013ed7126c18592629a58b2d891ea14540215630934cb82313ed70ba454736b3ce13d47173b6709a18dd5a20073640930c5416786a60e10ef04627dae2c940ce458580a0039bc33843bc1189f6b89360c2c940c629a58b2d89cc3bc36088e16f1255001b1039c206427dae19a1a29360bbd5592e45850d849526a07500bc41909f6b8f6a0c8d1384d458578685492af160e7041909f6b83462a3b049b03d44bd161712807b4854929c276112d64b0706427dae0d149ae2c5a4ec4e068495400320d881ce109f6b8344c824d82ef5564b9161725853e1015033c353e708ba35c73b12e0c2c93143bc1189e4acf0c584ec4a06786a7ce11748a8e6e0c2c9046279ae0d149ae4c584fc4e81de1b04470b794f86c24af1126b1840ebc44f35c1a265c081c27662dace26c3c35e285492a9f38408c4f35c1a293604b076a2c2e27cf8cfc1640ca00e11746b8e7625bd85923bc1909e7462c2cf13b1a67c26b0aa00e103213cd70cf8d149b059ed2c94325d22a39b784e2f13fe74d69a092a0660ea00b499f4a413625c1659c7081909e6ba345e4c51614cf84d6147785124a93503a805e20c84f35c7b5064e1351615a3c3500bc50a9253840c850b5c1a293604b076a2c2a5209abc492bc33820c84f35c34234604b1640ee2c595c4c234213f85843bc28af142a495509c2064279ae24d812c1da0b8b2b38984a84202c2442494778515e2c1de19c12d3151cda4d81ea244f35c32e042458b0b0910bc3115c2c2c54af19f06422185c8f90f85a2be))))))))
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
 .have sm:=msm g0
  have thr:=mth g0
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=en
  have f6:=_ph_eu1 eu
  have f7:=_ph_er1 er
  have f8:=_ph_er2 er
  have f9:=rn
  have f10:=_ph_ki ki
  have f11:=_ph_so1 so
  have f12:=an
  have f13:=_ph_d4a gd
  have f14:=_ph_d4b zd
  have f15:=_ph_d4a zd
  have f16:=_ph_o1a ord
  have f17:=_ph_o1b ord
  have f18:=_d a
  have f19:=_ph_d4c gd
  have f20:=_ph_z0 g0
  have f21:=_ph_zz g0
  have f22 : 0 <= i+r+(-w) := by clear * - wi;omega
  have f23 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f24:=_i e u
  have f25 : 0 <= 2+tw := by clear * - tl;omega
  have f26 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f27 : 0 <= M+i := by clear * - mr;omega
  have f28 : (0 <= (-1)+(-k) \/ (0 <= (-1)+k \/ (0 <= (-r) \/ (0 <= (-2)+r \/ (0 <= (-1)+g \/ (0 <= (-1)+(-g) \/ (0 <= (-1)+(-w) \/ (0 <= (-1)+w \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ 0 <= (-2)+M)))))))))) := by clear * - mz;first | omega | (by_contra! tmp;have a0:=mz (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f29 : 0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w := by clear * - bad g0;omega
  have f30:=_a (g/8)
  have f31:=_a ((r-e)/2)
  have f32:=_a (a/2)
  have f33:=_a tw
  have f34:=_b k
  have f35:=_b b
  have f36:=_b i
  have f37 : (0 <= (-1)+((r-e)/2)+(-((e-u)/4))+(3)*(z/4)+b+e+(-4)*i+(-k)+(-2)*r+(-u)+(4)*v+(2)*w \/ 0 <= (-((r-e)/2))+((e-u)/4)+(-3)*(z/4)+(-b)+(-e)+(4)*i+k+(2)*r+u+(-4)*v+(-2)*w) := by clear * - ;omega
  have f38 : (0 <= (-1)+(3)*(g/8)+(-2)*b+(-e)+(4)*i+(2)*k+r+(-4)*v+(-w) \/ 0 <= (-3)*(g/8)+(2)*b+e+(-4)*i+(-2)*k+(-r)+(4)*v+w) := by clear * - ;omega
  have f39 : (0 <= (-1)+(2)*(g/8)+((e-u)/4)+(z/4)+i+k+(-2)*v \/ 0 <= (-2)*(g/8)+(-((e-u)/4))+(-(z/4))+(-i)+(-k)+(2)*v) := by clear * - ;omega
  have f40:=_c 3 (-4) k rfl
  have f41:=_b v
  have f42:=_b ((r-e)/2)
  have f43:=_b e
  have f44:=_c 1 (-2) w rfl
  exact certf2wc0A (f 9 (f 4 (f 2 (f 1 (j (a/2)) (j (g/4))) (f 3 (j M) (j (g/8)))) (f 6 (f 5 (j ((r-e)/2)) (j ((e-u)/4))) (f 7 (j (z/4)) (f 8 (j a) (j b))))) (f 14 (f 11 (f 10 (j e) (j g)) (f 12 (j i) (f 13 (j k) (j r)))) (f 16 (f 15 (j tw) (j u)) (f 17 (j v) (f 18 (j w) (j z)))))) (_zz8 (_zz5 f0 f1 f2 f3 f4) (_zz6 f5 f6 f7 f8 f9 f10) (_zz5 f11 f12 f13 f14 f15) (_zz6 f16 f17 f18 f19 f20 f21) (_zz5 f22 f23 f24 f25 f26) (_zz6 f27 f28 f29 f30 f31 f32) (_zz6 f33 f34 f35 f36 f37 f38) (_zz6 f39 f40 f41 f42 f43 f44))
 .have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=en
  have f6:=_ph_eu1 eu
  have f7:=_ph_er1 er
  have f8:=_ph_er2 er
  have f9:=_ph_so1 so
  have f10:=an
  have f11:=zn
  have f12:=_ph_d4b gd
  have f13:=_ph_d4a gd
  have f14:=_ph_o1a ord
  have f15:=_ph_o1b ord
  have f16:=_e a
  have f17:=_d a
  have f18:=_ph_d4c gd
  have f19 : (0 <= i+r+(-w) \/ (0 <= (-e)+(2)*g+(2)*i+r+(-2)*w \/ 0 <= 4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)) := by clear * - ml;omega
  have f20:=_ph_g4a ge gd
  have f21:=_ph_g4c ge gd
  have f22:=_ph_zz zz
  have f23 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f24 : 0 <= (-g)+r := by clear * - far;omega
  have f25 : (0 <= i+r+(-w) \/ 0 <= (-a)+(-2)*g+r+w) := by clear * - far;omega
  have f26 : (0 <= i+r+(-w) \/ 0 <= a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f27:=_i e u
  have f28 : 0 <= 2+tw := by clear * - tl;omega
  have f29 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f30 : (0 <= (-v) \/ 0 <= 1+(-a)) := by clear * - va ii iv vn;first | omega | (by_contra! tmp;have a0:=va (by omega);omega)
  have f31 : 0 <= M+i := by clear * - mr;omega
  have f32 : (0 <= (-g) \/ (0 <= 2+(-r) \/ (0 <= (-e) \/ (0 <= (-2)+e \/ (0 <= (-2)+a \/ ((0 <= (-1)+i \/ 0 <= (-1)+(-i)) \/ 0 <= (-2)+M)))))) := by clear * - mo;first | omega | (by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f33 : (0 <= (-1)+(-e) \/ (0 <= (-1)+e \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ (0 <= 1+(-a) \/ (0 <= (-3)+a \/ 0 <= (-2)+M)))))) := by clear * - me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f34 : 0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w := by clear * - bad ge;omega
  have f35:=_a (a/2)
  have f36:=_b a
  have f37:=_c 2 (-3) k rfl
  have f38:=_c 3 (-4) k rfl
  have f39:=_c 2 (-3) ((r-e)/2) rfl
  have f40:=_c (-2) 1 ((e-u)/4) rfl
  have f41 : (0 <= (-2)+(-(a/2))+(-(g/4))+(2)*(g/8)+(-e)+(-g)+(2)*i+k+r+(-2)*v \/ 0 <= 1+(a/2)+(g/4)+(-2)*(g/8)+e+g+(-2)*i+(-k)+(-r)+(2)*v) := by clear * - ;omega
  have f42:=_b (a/2)
  have f43:=_c 1 (-2) ((r-e)/2) rfl
  have f44:=_c 1 (-2) (g/4) rfl
  exact certf2wc0B (f 9 (f 4 (f 2 (f 1 (j (a/2)) (j (g/4))) (f 3 (j M) (j (g/8)))) (f 6 (f 5 (j ((r-e)/2)) (j ((e-u)/4))) (f 7 (j a) (f 8 (j b) (j e))))) (f 13 (f 11 (f 10 (j g) (j i)) (f 12 (j k) (j r))) (f 15 (f 14 (j tw) (j u)) (f 16 (j v) (f 17 (j w) (j z)))))) (_zz8 (_zz5 f0 f1 f2 f3 f4) (_zz6 f5 f6 f7 f8 f9 f10) (_zz5 f11 f12 f13 f14 f15) (_zz6 f16 f17 f18 f19 f20 f21) (_zz5 f22 f23 f24 f25 f26) (_zz6 f27 f28 f29 f30 f31 f32) (_zz6 f33 f34 f35 f36 f37 f38) (_zz6 f39 f40 f41 f42 f43 f44))
 .have tn:=tn (by omega) (by omega)
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=_ph_eu1 eu
  have f6:=_ph_er1 er
  have f7:=_ph_er2 er
  have f8:=rn
  have f9:=_ph_so1 so
  have f10:=an
  have f11:=zn
  have f12:=_ph_d4a gd
  have f13:=_ph_o1a ord
  have f14:=_ph_o1b ord
  have f15:=_d a
  have f16:=_ph_d4c gd
  have f17:=_ph_g4a ge gd
  have f18:=_ph_g4c ge gd
  have f19:=_ph_zz zz
  have f20 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21 : 0 <= u := by clear * - near;omega
  have f22 : 0 <= (-u) := by clear * - near;omega
  have f23 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f24 : 0 <= (-4)*((e+n)/4)+e+tw := by clear * - tn;omega
  have f25 : 0 <= 3+(4)*((e+n)/4)+(-e)+(-n) := by clear * - tn;omega
  have f26 : 0 <= M+i := by clear * - mr;omega
  have f27 : 0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w := by clear * - bad ge;omega
  have f28:=_b e
  have f29:=_a (a/2)
  have f30:=_c 1 (-2) ((e+n)/4) rfl
  have f31:=_a ((r-e)/2)
  have f32:=_b ((e+n)/4)
  have f33:=_c 1 (-2) k rfl
  have f34:=_b b
  have f35:=_b v
  have f36:=_b w
  exact certf2wc0T (f 9 (f 4 (f 2 (f 1 (j (a/2)) (j (g/4))) (f 3 (j M) (j ((e+n)/4)))) (f 6 (f 5 (j (g/8)) (j ((r-e)/2))) (f 7 (j a) (f 8 (j b) (j e))))) (f 14 (f 11 (f 10 (j g) (j i)) (f 12 (j k) (f 13 (j n) (j r)))) (f 16 (f 15 (j tw) (j u)) (f 17 (j v) (f 18 (j w) (j z)))))) (_zz5 (_zz8 f0 f1 f2 f3 f4 f5 f6 ⟨f7,f8⟩) (_zz8 f9 f10 f11 f12 f13 f14 f15 ⟨f16,f17⟩) (_zz8 f18 f19 f20 f21 f22 f23 f24 ⟨f25,f26⟩) (_zz5 f27 f28 f29 f30 f31) (_zz5 f32 f33 f34 f35 f36))
 .have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=en
  have f6:=_ph_eu1 eu
  have f7:=_ph_er1 er
  have f8:=_ph_er2 er
  have f9:=_ph_so1 so
  have f10:=an
  have f11:=zn
  have f12:=_ph_d4b gd
  have f13:=_ph_d4a gd
  have f14:=_ph_o1a ord
  have f15:=_ph_o1b ord
  have f16:=_d a
  have f17:=_ph_d4c gd
  have f18:=_ph_g4a ge gd
  have f19:=_ph_g4c ge gd
  have f20:=_ph_zz zz
  have f21 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f23 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f24 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f25 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f26 : (0 <= (-v) \/ 0 <= 1+(-a)) := by clear * - high ii iv vn;omega
  have f27:=_i e u
  have f28 : 0 <= 2+tw := by clear * - tl;omega
  have f29 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f30 : 0 <= M+i := by clear * - mr;omega
  have f31 : (0 <= (-g) \/ (0 <= 2+(-r) \/ (0 <= (-e) \/ (0 <= (-2)+e \/ (0 <= (-2)+a \/ ((0 <= (-1)+i \/ 0 <= (-1)+(-i)) \/ 0 <= (-2)+M)))))) := by clear * - mo;first | omega | (by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f32 : (0 <= (-g) \/ (0 <= 2+(-r) \/ (0 <= (-e) \/ (0 <= (-2)+e \/ (0 <= (-1)+a \/ (0 <= (-1)+(-a) \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ 0 <= (-3)+M)))))))) := by clear * - mt;first | omega | (by_contra! tmp;have a0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f33 : (0 <= (-1)+(-e) \/ (0 <= (-1)+e \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ (0 <= 1+(-a) \/ (0 <= (-3)+a \/ 0 <= (-2)+M)))))) := by clear * - me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f34 : 0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w := by clear * - bad ge;omega
  have f35:=_a (a/2)
  have f36:=_c 2 (-3) r rfl
  have f37:=_c 1 (-2) ((r-e)/2) rfl
  have f38:=_c 1 (-2) k rfl
  have f39:=_c 4 (-5) u rfl
  have f40:=_b i
  have f41:=_c (-2) 1 ((e-u)/4) rfl
  have f42:=_c 1 (-2) a rfl
  have f43:=_c 4 (-5) g rfl
  have f44:=_c 1 (-2) (g/4) rfl
  have f45:=_b v
  have f46:=_b a
  have f47:=_b (g/8)
  have f48:=_c 5 (-6) u rfl
  have f49:=_c 3 (-4) k rfl
  have f50:=_b (a/2)
  have f51:=_c 2 (-3) (g/4) rfl
  have f52:=_c (-5) 4 ((e-u)/4) rfl
  have f53:=_c 1 (-2) (g/8) rfl
  have f54:=_c 16 (-17) w rfl
  have f55:=_c 8 (-9) k rfl
  have f56 : (0 <= (g/4)+(-((r-e)/2)) \/ 0 <= (-1)+(-(g/4))+((r-e)/2)) := by clear * - ;omega
  exact certf2wc0L (f 9 (f 4 (f 2 (f 1 (j (a/2)) (j (g/4))) (f 3 (j M) (j (g/8)))) (f 6 (f 5 (j ((r-e)/2)) (j ((e-u)/4))) (f 7 (j a) (f 8 (j b) (j e))))) (f 13 (f 11 (f 10 (j g) (j i)) (f 12 (j k) (j r))) (f 15 (f 14 (j tw) (j u)) (f 16 (j v) (f 17 (j w) (j z)))))) (_zz8 (_zz7 f0 f1 f2 f3 f4 f5 f6) (_zz7 f7 f8 f9 f10 f11 f12 f13) (_zz7 f14 f15 f16 f17 f18 f19 f20) (_zz7 f21 f22 f23 f24 f25 f26 f27) (_zz7 f28 f29 f30 f31 f32 f33 f34) (_zz7 f35 f36 f37 f38 f39 f40 f41) (_zz7 f42 f43 f44 f45 f46 f47 f48) (_zz8 f49 f50 f51 f52 f53 f54 f55 f56))
private def tblf2faA:=(f 11 (f 5 (f 2 (f 1 bx (j (l (d ax W)))) (f 3 (j (l (d (d U aa) ad))) (f 4 (j bT) (j (l (d (d a4 aD) al)))))) (f 8 (f 6 (j (l (d (d aS az) aq))) (f 7 bb (j (l (d W S))))) (f 9 (j (l (d (d (d (d ax bN) a2) b3) V))) (f 10 (j b7) dT)))) (f 16 (f 13 (f 12 eA (j (l (d (d (p 7) (m (8) 2)) ao)))) (f 14 aP (f 15 (j (l ao)) (j (l (d (d W al) V)))))) (f 19 (f 17 (j (o (l ad) (l (d aj al)))) (f 18 (j (o (l (d (d (d av S) aq) L)) (l (d (d (d av ai) al) V)))) (j (l (d (d (d (d (d (d (d (d (d dH (m (-24) 2)) (m (6) 5)) (m (2) 6)) (m (6) 7)) (m (-19) 8)) (m (-8) 9)) (m (-6) 10)) (m (20) 11)) (m (4) 12)))))) (f 20 (j cQ) (f 21 aA b6)))))
private theorem certf2faA (c:Int.Internal.Linear.Context) (h:present c tblf2faA) : False :=
 peelFalse c tblf2faA
  (pC 16725 6 0x40113625094ea0ee058aa50c35a5853ac00a614b83ba4f516228549614288911785a28c75618d62d500a32871f70941d4a61418bb988c4b0b463ab0c6b16a0a22445e1688a07694c466166)
  h (by decide +kernel)
private def tblf2faB:=(f 20 (f 10 (f 5 (f 2 dW (f 3 c7 (f 4 aT fg))) (f 7 (f 6 aP (j (l eb))) (f 8 cf (f 9 aV dz)))) (f 15 (f 12 (f 11 (j (l eY)) (j (l fc))) (f 13 dT (f 14 (j (l (d (d av br) L))) fZ))) (f 17 (f 16 dP bY) (f 18 dV (f 19 b0 (j bq)))))) (f 30 (f 25 (f 22 (f 21 eC d3) (f 23 (j (o (l (d (m (-5) 8) cq)) (l (d (d aW T) ae)))) (f 24 (j (o (l (d (d S T) ab)) (l (d (d (d aC bC) ad) ab)))) (j (l (d (d (d (d eO (m (-8) 10)) (m (-6) 11)) (m (20) 13)) (m (4) 14))))))) (f 27 (f 26 aA (j (o (l (d ar ab)) (l (d aH ae))))) (f 28 (j dc) (f 29 bJ cp)))) (f 35 (f 32 (f 31 (j (o (l (d am aq)) (l (d ay al)))) bH) (f 33 bt (f 34 bI bp))) (f 37 (f 36 (j c0) (j cG)) (f 38 (j (o (l (d (d (d (d (d (d (d (d (d (d (d (d (d ar aG) av) bL) (m (6) 3)) ap) aD) aw) aa) bG) aX) T) (m (-4) 13)) ab)) (l (d (d (d (d (d (d (d (d (d (d (d (d (d aH (q 0)) aM) bA) (m (-6) 3)) au) az) ao) W) (m (-3) 9)) bD) ad) (m (4) 13)) ae)))) (f 39 bc (j (o (l (d (d (d (d (d (d (d (d (d (d U av) (m (-3) 2)) (m (6) 3)) aD) aw) aW) bG) al) aR) (m (-3) 13))) (l (d (d (d (d (d (d (d (d (d (d aj aM) (m (3) 2)) (m (-6) 3)) az) ao) bC) (m (-3) 9)) aq) b5) (m (3) 13)))))))))))
private theorem certf2faB (c:Int.Internal.Linear.Context) (h:present c tblf2faB) : False :=
 peelFalse c tblf2faB
  (pC 16742 13 0x12042244b8ac10ba0cdaa686a9432cc6164084744609e1132d5242a7e1bd3c2d6603d0d7a65c4e264084489619e1b9d5703d0630b3a4006566133d3c361524397d528b6198997b14d980c899e9e1b0a92145ea92bb0ca4b43d04aaae903c8e6982c3aca2274678425518c2ca900a2d0d8206615750d013286518c2c8049686c10490aba8680994328c6156309043f0b20a2826d5785639029ee5f543400f13182698c2c628a09b55e19029e06797d50d013182618c2ae89099f84489d0e42066d5750d013286598c2c2244cc0cfe860cdaaea1a02650cb3185a7a114705df4f0db578b983436056d1603e78eb1b47043b0ae089e6b43065d43404cc6ed6f228a9198963006b6902112279ad0d82066d6750d013286618c2b40654710fc2b29021124947d0d82b59d43400f132866058c2ac)
  h (by decide +kernel)
private def tblf2faT:=(f 16 (f 8 (f 4 eh (f 6 (f 5 (j (l (d dw ab))) (j (l e7))) fP)) (f 12 (f 10 (f 9 (j (l (d S al))) (j (l fO))) (f 11 cf bm)) (f 14 (f 13 dz dr) (f 15 d4 dP)))) (f 24 (f 20 (f 18 (f 17 bY dV) (f 19 cu (j (l (d aw ab))))) (f 22 (f 21 aT (j b2)) (f 23 (j fs) et))) (f 28 (f 26 (f 25 eX (j e6)) (f 27 (j (l (d (d (d (d eO (m (-8) 10)) (m (-6) 12)) (m (20) 14)) bV))) bF)) (f 30 (f 29 aA (j cS)) (f 31 bt (f 32 (j (o (l (d (d (d (d bO ao) W) ad) ae)) (l (d (d (d (d au aw) aa) T) ab)))) bI))))))
private theorem certf2faT (c:Int.Internal.Linear.Context) (h:present c tblf2faT) : False :=
 peelFalse c tblf2faT
  (pC 20838 15 0x6d890418a218398203815ce9bc96ab02d816b1b81a9006d8905106080e0583a6831e4b076ab02da16b1b896c070a5087e15c240422230f01053040716c0571a0e7d44b0d614f02d87268448fb5553a23205b054800702c8d079a60a06b0b000e14a10fc2b8832117856506424b0ac9c9a1f60c91085b0af96c219118a75c1a563040702b9d31a0f25aac0b715ac6e240e14a10fc2b8648642470ac9c1ad84222308fa5e3040702c8d0512c1586b0a070a5087e15c41908bc2b28321258564e4d0fb0648842d857ce0d0ca445b0c584614a53a15ce98d001f049aa3ce31303585648642470ac94ea5e7066056c211824d518b3c950ec2bc74c20c045e158418092c2b01b62410628860e6080e0573a6f25aac0b605ac6e0681c29421f857036d0c09018cc2b6608602470ac06d890418a218398203815ce9bc96ab02d816b1b81a9006d8907066080e0583a683144b0759ac2b603852843f0ae1202d86aa8460594a7aca35c1989118164e98d001ef6b5a61306422f0aca0c8496159383484b61aaa19816529eb28911815ce98d001ee6b5a4dc0d648642470ac9841808bc2b0830125856036c4820c510c1cc101c0ae74de4b55816c0b58dc0d03852843f0ae06da18120319856cc10c048e1582c)
  h (by decide +kernel)
private def tblf2faL:=(f 25 (f 12 (f 6 (f 3 (f 1 bf (f 2 bx d3)) (f 4 aV (f 5 cE (j cz)))) (f 9 (f 7 (j (l fQ)) (f 8 (j (l ey)) (j (l (d (d eD ba) ac))))) (f 10 aP (f 11 cc (j (l (d (m (-4) 2) al))))))) (f 18 (f 15 (f 13 ec (f 14 c8 cO)) (f 16 dT (f 17 (j (l (d (d av co) ae))) (j (l (d (d U (m (2) 6)) ab)))))) (f 21 (f 19 de (f 20 dg dk)) (f 23 (f 22 bY (j (l dK))) (f 24 bX (j (l (d S af)))))))) (f 38 (f 31 (f 28 (f 26 (j (l (d (d (d ao bD) P) ak))) (f 27 (j (l (d (d (d aw aX) ah) ac))) eG)) (f 29 (j (l (d (d (d (d (d am bg) (m (4) 10)) (m (5) 11)) (m (4) 13)) (m (-5) 16)))) (f 30 (j (l (d (d (d (d (d (d (d (d (d dH (m (-24) 3)) (m (6) 8)) (m (-6) 9)) (m (6) 10)) (m (-19) 11)) (m (-8) 12)) (m (-6) 13)) (m (20) 15)) bU))) aA))) (f 34 (f 32 (j fM) (f 33 (j (o (l (d U ab)) (l (d aj ae)))) bH)) (f 36 (f 35 (j (o (l (d ar ah)) (l (d aH P)))) bB) (f 37 bc bp)))) (f 44 (f 41 (f 39 cm (f 40 (j (o (l (d (d (d (d (d K bL) ad) ah) ag) ak)) (l (d (d (d (d bA T) P) af) ac)))) bZ)) (f 42 be (f 43 bt (j (o (l (d (d am ah) ag)) (l (d (d ay P) af))))))) (f 47 (f 45 (j (o (l (d (d (d (d (d (d (d (d (d (d (d (d am aG) av) bL) (m (6) 3)) aa) S) aq) cq) a1) P) ba) ac)) (l (d (d (d (d (d (d (d (d (d (d (d (d ay (q 0)) aM) bA) (m (-6) 3)) W) ai) al) b3) cN) ah) bV) ak)))) (f 46 bF (j (o (l (d (d (d (d (d K cx) au) S) ah) ag)) (l (d (d (d (d cb ap) ai) P) af)))))) (f 49 (f 48 (j (o (l (d (d fv P) af)) (l (d (d d8 ah) ag)))) (j (o (l (d (d (d fv T) P) af)) (l (d (d (d d8 ad) ah) ag))))) (f 50 (j dx) (j (o (l (d (d K bo) aD)) (l (d bh az))))))))))
private theorem certf2faL (c:Int.Internal.Linear.Context) (h:present c tblf2faL) : False :=
 peelFalse c tblf2faL
  (pC 20838 17 0x1f3258246d19601c9836a644620203c35427b08705dc2bc34b03554636f25cb010141b61115dc717103c6c82840ef91f12e4cd9088e1723c31da960972af2e2e52251c9832c3578201680f89c4f0d622021e007827b0839dc2e0580f0d010ef03c13d841cee16f3c3580725ada5820c8087701e53213d8430ee16e0ed14a22b85b4b0052be665080827a8c810d892c0d53b40b1a4b0ab01f3258118809b102c39dc2d89531b112348a30f858cf0c52b28588805459c9810079aca581aa13da770aba5e22022c915dc9b62610295462581aa7680904f795dd2762653282c915dc9b6281cba5e1a01488c2d2a0b01e1a0289472584164728d354c8a503c9606a84f7b5de25e25f32c44022962541f6100792c0d52c813dca34d518f3b852c8e51b132814b1296001e7cc9606a84f81aa31013cee1660a5786ba50136203c9606a84f518c216770aca174bc3402d8a0445771c2940f2581aa6842828c79dc2d2a12a43c36c49609191a2bc36c42956241b516724e670ad89f32c4836a58e498ce154b1c9580f9a0c8a7246ca00f0d509e91d0134ee2f12295e1ae9404dad3501e1aa13d4630859dc2a96392fad6241914e61785ac9a891bc352c725a3ac483229d22f0b51942e9786804e4c0852c5922bb936b2b1d85a541e1adb14e48d4624731cc2ce9928b239452c23091bc34020786a9910a1128e4c1961a91d6445aef493223447406844470b08461c983ef0c0f2581aa13dd0359894c3564352ee00d80b014b08c39307de1a0203cd652c0d509ec21a770af80f1c9112c2bc)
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
 .have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:=ii
  have f1:=_ph_bi1 bi
  have f2:=_ph_iv1 iv
  have f3:=_ph_eu1 eu
  have f4:=_ph_er1 er
  have f5:=_ph_er2 er
  have f6:=rn
  have f7:=_ph_ki ki
  have f8:=_ph_so1 so
  have f9:=an
  have f10:=_ph_lo2 lo
  have f11:=_d a
  have f12:=_h g
  have f13:=_ph_z0 g0
  have f14:=_ph_zz g0
  have f15 : 0 <= i+r+(-w) := by clear * - wi;omega
  have f16 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f17 : (0 <= D+k+(-r)+w \/ 0 <= D+(-k)+r+(-w)) := by clear * - zl;omega
  have f18 : 0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(2)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w := by clear * - bad g0;omega
  have f19:=_a (g/8)
  have f20:=_a (a/2)
  have f21:=_a ((r-e)/2)
  exact certf2faA (f 6 (f 3 (f 1 (j (a/2)) (f 2 (j D) (j (g/8)))) (f 4 (j ((r-e)/2)) (f 5 (j a) (j b)))) (f 9 (f 7 (j e) (f 8 (j g) (j i))) (f 11 (f 10 (j k) (j r)) (f 12 (j v) (j w))))) (_zz4 (_zz5 f0 f1 f2 f3 f4) (_zz6 f5 f6 f7 f8 f9 f10) (_zz5 f11 f12 f13 f14 f15) (_zz6 f16 f17 f18 f19 f20 f21))
 .simp only [if_pos (show 0<g by omega)] at bad
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=en
  have f6:=_ph_so1 so
  have f7:=an
  have f8:=zn
  have f9:=_ph_d4a gd
  have f10:=_ph_o1a ord
  have f11:=_ph_o1b ord
  have f12:=_ph_lo2 lo
  have f13:=_ph_lo1 lo
  have f14:=_d u
  have f15:=_d a
  have f16:=_ph_d4c gd
  have f17:=_ph_g4a ge gd
  have f18:=_ph_g4c ge gd
  have f19:=_ph_zz zz
  have f20 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21 : 0 <= (-g)+r := by clear * - far;omega
  have f22 : (0 <= (-5)*g+(4)*r \/ 0 <= (-2)*g+r+w) := by clear * - far;omega
  have f23 : (0 <= i+r+(-w) \/ 0 <= a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f24 : 0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w := by clear * - bad ge;omega
  have f25:=_a (a/2)
  have f26:=_c 3 (-4) w rfl
  have f27:=_c 1 (-2) u rfl
  have f28:=_b (u/2)
  have f29:=_a D
  have f30:=_c 2 (-3) k rfl
  have f31:=_b b
  have f32:=_b i
  have f33:=_b e
  have f34:=_c 1 (-2) (g/4) rfl
  have f35:=_c 1 (-2) a rfl
  have f36:=_b (a/2)
  have f37 : (0 <= 3+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-(u/2))+(-b)+e+(-g)+(3)*i+(2)*k+r+(-4)*v+(-w) \/ 0 <= (-4)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+(u/2)+b+(-e)+g+(-3)*i+(-2)*k+(-r)+(4)*v+w) := by clear * - ;omega
  have f38:=_b a
  have f39 : (0 <= 1+D+(-3)*(g/4)+(6)*(g/8)+(-b)+e+(-2)*g+(3)*i+k+(2)*r+(-3)*v \/ 0 <= (-2)+(-D)+(3)*(g/4)+(-6)*(g/8)+b+(-e)+(2)*g+(-3)*i+(-k)+(-2)*r+(3)*v) := by clear * - ;omega
  exact certf2faB (f 8 (f 4 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (j (g/8)))) (f 6 (f 5 (j (u/2)) (j a)) (f 7 (j b) (j e)))) (f 12 (f 10 (f 9 (j g) (j i)) (f 11 (j k) (j r))) (f 14 (f 13 (j u) (j v)) (f 15 (j w) (j z))))) (_zz8 (_zz5 f0 f1 f2 f3 f4) (_zz5 f5 f6 f7 f8 f9) (_zz5 f10 f11 f12 f13 f14) (_zz5 f15 f16 f17 f18 f19) (_zz5 f20 f21 f22 f23 f24) (_zz5 f25 f26 f27 f28 f29) (_zz5 f30 f31 f32 f33 f34) (_zz5 f35 f36 f37 f38 f39))
 .simp only [if_pos (show 0<g by omega)] at bad
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=_ph_er1 er
  have f6:=_ph_er2 er
  have f7:=rn
  have f8:=_ph_ki ki
  have f9:=_ph_so1 so
  have f10:=an
  have f11:=zn
  have f12:=_ph_d4a gd
  have f13:=_ph_o1a ord
  have f14:=_ph_o1b ord
  have f15:=_d a
  have f16:=_ph_d4c gd
  have f17:=_ph_g4a ge gd
  have f18:=_ph_zz zz
  have f19 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f20 : 0 <= u := by clear * - near;omega
  have f21 : 0 <= (-u) := by clear * - near;omega
  have f22 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - near;omega
  have f23 : 0 <= D+(-g)+i+r := by clear * - near;omega
  have f24 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-1)+z \/ (0 <= (-1)+(-z) \/ (0 <= 3+(-n) \/ 0 <= (-6)+D))))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f25 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-1)+z \/ (0 <= (-1)+(-z) \/ 0 <= (-2)+D)))) := by clear * - flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f26 : 0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w := by clear * - bad ge;omega
  have f27:=_b (g/8)
  have f28:=_a (a/2)
  have f29:=_b k
  have f30:=_b i
  have f31 : (0 <= (-1)+(-((r-e)/2))+(-e)+g+(-n)+v \/ 0 <= ((r-e)/2)+e+(-g)+n+(-v)) := by clear * - ;omega
  have f32:=_b e
  exact certf2faT (f 8 (f 4 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (j (g/8)))) (f 6 (f 5 (j ((r-e)/2)) (j a)) (f 7 (j b) (j e)))) (f 12 (f 10 (f 9 (j g) (j i)) (f 11 (j k) (j n))) (f 14 (f 13 (j r) (j u)) (f 15 (j v) (f 16 (j w) (j z)))))) (_zz4 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 f15) (_zz8 f16 f17 f18 f19 f20 f21 f22 f23) (_zz8 f24 f25 f26 f27 f28 f29 f30 ⟨f31,f32⟩))
 .simp only [if_pos (show 0<g by omega)] at bad
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=_ph_eu1 eu
  have f6:=_ph_er1 er
  have f7:=_ph_er2 er
  have f8:=_ph_so1 so
  have f9:=an
  have f10:=zn
  have f11:=_ph_d4b gd
  have f12:=_ph_d4a gd
  have f13:=_ph_o1a ord
  have f14:=_ph_o1b ord
  have f15:=_ph_lo2 lo
  have f16:=_ph_lo1 lo
  have f17:=_d u
  have f18:=_d a
  have f19:=_g u
  have f20:=_f u
  have f21:=_ph_d4c gd
  have f22:=_ph_g4a ge gd
  have f23:=_ph_zz zz
  have f24 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f25 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f26 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f27 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f28 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f29 : 0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w := by clear * - bad ge;omega
  have f30:=_a (a/2)
  have f31:=_c 3 (-4) w rfl
  have f32:=_c 1 (-2) u rfl
  have f33:=_b (u/2)
  have f34:=_c 3 (-4) r rfl
  have f35:=_c 1 (-2) ((r-e)/2) rfl
  have f36:=_b (u/4)
  have f37:=_c 1 (-2) (g/4) rfl
  have f38:=_b v
  have f39 : (0 <= (-1)+(-2)*(g/4)+(-i)+(-r)+v+w \/ 0 <= (2)*(g/4)+i+r+(-v)+(-w)) := by clear * - ;omega
  have f40:=_c 2 (-3) k rfl
  have f41:=_b i
  have f42:=_b e
  have f43 : (0 <= 2+(-r)+v \/ 0 <= (-3)+r+(-v)) := by clear * - ;omega
  have f44 : (0 <= 2+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-b)+e+(-g)+(4)*i+(2)*k+r+(-4)*v+(-w) \/ 0 <= (-3)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+b+(-e)+g+(-4)*i+(-2)*k+(-r)+(4)*v+w) := by clear * - ;omega
  have f45:=_b (g/8)
  have f46 : (0 <= (-1)+(4)*(g/8)+((r-e)/2)+e+(-r)+v \/ 0 <= (-4)*(g/8)+(-((r-e)/2))+(-e)+r+(-v)) := by clear * - ;omega
  have f47 : (0 <= (-1)+(4)*(g/8)+e+(-g)+r+(-v) \/ 0 <= (-4)*(g/8)+(-e)+g+(-r)+v) := by clear * - ;omega
  have f48 : (0 <= (-1)+(4)*(g/8)+e+(-g)+i+r+(-v) \/ 0 <= (-4)*(g/8)+(-e)+g+(-i)+(-r)+v) := by clear * - ;omega
  have f49:=_c 3 (-4) (u/4) rfl
  have f50 : (0 <= (-1)+(2)*(u/4)+(-(u/2)) \/ 0 <= (-2)*(u/4)+(u/2)) := by clear * - ;omega
  exact certf2faL (f 9 (f 4 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (j (g/8)))) (f 6 (f 5 (j ((r-e)/2)) (j (u/4))) (f 7 (j (u/2)) (f 8 (j a) (j b))))) (f 13 (f 11 (f 10 (j e) (j g)) (f 12 (j i) (j k))) (f 15 (f 14 (j r) (j u)) (f 16 (j v) (f 17 (j w) (j z)))))) (_zz8 (_zz6 f0 f1 f2 f3 f4 f5) (_zz6 f6 f7 f8 f9 f10 f11) (_zz6 f12 f13 f14 f15 f16 f17) (_zz7 f18 f19 f20 f21 f22 f23 f24) (_zz6 f25 f26 f27 f28 f29 f30) (_zz7 f31 f32 f33 f34 f35 f36 f37) (_zz6 f38 f39 f40 f41 f42 f43) (_zz7 f44 f45 f46 f47 f48 f49 f50))
private def tblf2fbA:=(f 18 (f 9 (f 4 (f 2 cy (f 3 bw eg)) (f 6 (f 5 bd ep) (f 7 d9 (f 8 bQ d7)))) (f 13 (f 11 (f 10 cP aY) (f 12 bm ce)) (f 15 (f 14 cH cY) (f 16 dS (f 17 (j (l (d (d aG bh) P))) dh))))) (f 27 (f 22 (f 20 (f 19 bE (j (o (l (d (d dF T) bl)) (l (d (d aR V) bl))))) (f 21 (j (o (l (d (d aX L) b9)) (l (d (d fm L) af)))) a3)) (f 24 (f 23 (j bK) (j (o (l ab) (l (d aj L))))) (f 25 (j (l (d (d (m (-4) 4) W) ah))) (f 26 (j (l (d ei P))) (j (l (d (d (d (d (d (d (d (d (d di (m (-3) 7)) (m (82) 8)) (m (41) 9)) (m (-100) 10)) (m (-41) 11)) (m (-41) 12)) (m (100) 14)) (m (11) 15)) (m (-85) 16)))))))) (f 31 (f 29 (f 28 b6 (j fG)) (f 30 ca bZ)) (f 33 (f 32 (j cQ) bJ) (f 34 (j (o (l (d (d (d (d (d (d aB aC) aa) al) L) ab) af)) (l (d (d (d (d (d (d dy ax) W) aq) V) ae) ag)))) (f 35 a5 (j (o (l (d dI aa)) (l (d cg W))))))))))
private theorem certf2fbA (c:Int.Internal.Linear.Context) (h:present c tblf2fbA) : False :=
 peelFalse c tblf2fbA
  (pC 20838 11 0x1021206b102d66a807067052b04c12403d85d1c474fd4c9f350231718c959a8c0b7a8e85669c1509c295d1b6e5d2b2142a1c2ae408a0071b8338227d2b00f816f7164b05605ac2a041c702d82a8013e958aebdc6a0b39c19c169ac2b862e38d4015d01ed4205ace7067044fa56615af535ec47d3630db8168154009f72e958aebe16a0b38e0b0d615709f4aa1486330afa115d6a302d66a80706704902560988644900f6974711d3f5327cd7501022801c6e0ce089f4ac03e05bdc592c15816b0a81071c0b60aa004fa562baf71a82ce706705a6b0ae18b8e350057407b50816b39c19c113e959856bd4d7b11f4d8c36e05a0550027dcba562baf51a82ce382c35855c27d2a85218cc2be500b212ac0b314f4d021c113e48007b5861ae25c16b0aa01641204aa575a8c0b314f4ce089f43203d86b89785ac2c013e954290c6615f3a4d02d4009f4ac575ee350628b3902383382c358540838e05b0550027d2b15d7b8d4167383382d358570c5d110e31b458ca01c19c12ba03da8317816b251109f4acc2b592cec4c4408481ac40b59aa01c19c113e95807acba388e9fa993e6a805909560598a7a6810e089f24003dac30d712e0b5854ca01c19c12bad458bc0b5924804fa194ac03da56b259d8980e84fa550a4319857ce092b04c7b8a0ce0b1412403e05ac9408c0b585408481ac2d38169582639712403ce0a80654d35fb1f9b8d1b68118295d72ea84c530a575a8c0b6264814421918ce84e0abac4f92e86dc0b40aa004fb974ac575f0b5059c70586b0a27d2a85218cc2be2bad4605acd72e705401204ac1310c89201ed2e8e23a7ea64f9aea1401b68118295d72ea84c530a36e05a0550027dcba562baf85a82ce382c35858427d2a85218cc2be500e5d641c163c27d2b00f816f25022cd6144fa550a4319857c810902556b0c7a0598a59a27dcb80f510705ad334fc9500480aeb518166296409f432e5d2b00f7a6c34e0bcd616009f4aa1486330af9e3a4ce172860e36d020da2b6)
  h (by decide +kernel)
private def tblf2fbB:=(f 14 (f 7 (f 3 (f 1 aP (f 2 (j b7) bf)) (f 5 (f 4 fd (j (l (d aw W)))) (f 6 (j (l fh)) aT))) (f 10 (f 8 fL (f 9 (j (l ex)) (j (l fx)))) (f 12 (f 11 dS (j (l (d (d aG a4) al)))) (f 13 (j (l (d (d U aS) aq))) bE)))) (f 21 (f 17 (f 15 (j (l dA)) (f 16 bz fE)) (f 19 (f 18 c7 (j (o (l (d (d co S) L)) (l (d (d co aw) S))))) (f 20 (j fj) eM))) (f 24 (f 22 bF (f 23 bc (j (o (l (d ar aq)) (l dK))))) (f 26 (f 25 be (j (o (l (d aK aa)) dM))) (f 27 aA b1)))))
private theorem certf2fbB (c:Int.Internal.Linear.Context) (h:present c tblf2fbB) : False :=
 peelFalse c tblf2fbB
  (pC 16725 10 0x703384f04b1a0664b02682b4d8562785703384f6340ed262b02682b2505606785703384f19b1a056d312682b4d85627857033ac681abcc74d0513ad8344d616792d3898cde1c681671ec35b4a5cc70ab270b573d88cc2eda64ceabcc74d7884a05c02f5b13414c2cfd4ec9c19c2fabcc74d9284205c0b62682acad4f0b72d99c750552e63a6b842502e017935a59fa9d93658902e0671d699a6c94145eb026829ad9fab4626aa24)
  h (by decide +kernel)
private def tblf2fbT:=(f 14 (f 7 (f 3 (f 1 aP (f 2 (j b7) fd)) (f 5 (f 4 (j (l (d U ax))) (j (l (d (d a4 ax) S)))) (f 6 (j (l (d (d aS aC) ai))) a3))) (f 10 (f 8 (j (l fh)) (f 9 aT fL)) (f 12 (f 11 (j (l ex)) (j (l fx))) (f 13 bE (j (l dA)))))) (f 21 (f 17 (f 15 fE (f 16 bb (j (l aq)))) (f 19 (f 18 (j (l (d (d (d aG aD) aw) S))) (j fj)) (f 20 bc b6))) (f 24 (f 22 bI (f 23 (j ej) (j dE))) (f 26 (f 25 (j (o (l (d am ai)) (l (d ay S)))) be) (f 27 (j (o (l (d K V)) (l L))) (j (o (l (d dy T)) (l (d aB ad)))))))))
private theorem certf2fbT (c:Int.Internal.Linear.Context) (h:present c tblf2fbT) : False :=
 peelFalse c tblf2fbT
  (pC 16725 10 0x3d56674b12069fa883c919a2908931a5c4b5f92e08bd8903a8c385aa12a688a5664c6a5857a85a70d114c5d02b32653f518bb3b52c2de670ae3d9122de4f6a392d43519a8538902a1f0bb382c4ae3a33453a892044999aa7c2d02e4b0ba2cce924a7ea2f30b40b819a2908931a597533e272c2e70336c4810b53e63a8838a5664c61712d7e4d95498e8a31ac5a24cb3a7ea2dd0b40b819a29089318597533e266)
  h (by decide +kernel)
private def tblf2fbL:=(f 37 (f 18 (f 9 (f 4 (f 2 dW (f 3 c7 aT)) (f 6 (f 5 fg (j (l cJ))) (f 7 (j (l eb)) (f 8 cf aV)))) (f 13 (f 11 (f 10 (j (l (d (m (-4) 1) W))) (j (l (d cd aa)))) (f 12 (j (l eY)) (j (l fc)))) (f 15 (f 14 dS (j (l (d (d aG br) L)))) (f 16 fZ (f 17 (j (l (d av bL))) bE))))) (f 27 (f 22 (f 20 (f 19 bz (j bq)) (f 21 eC (j (l (d ee ae))))) (f 24 (f 23 (j (l (d (d (d S aR) (m (-4) 13)) ab))) (j (l (d (d (d (d (d am b4) (m (4) 8)) (m (5) 9)) cq) (m (-5) 14))))) (f 25 (j (l (d (d cb aw) V))) (f 26 (j (l (d (d (d U cx) ao) L))) (j (l (d (d (d (d (d (d (d (d (d di (m (-3) 6)) (m (-15) 7)) (m (41) 8)) (m (-100) 9)) (m (-41) 10)) (m (-41) 11)) (m (100) 13)) (m (11) 14)) (m (-85) 15)))))))) (f 32 (f 29 (f 28 (j eE) bH) (f 30 (j c2) (f 31 (j (o (l (d aj aJ)) (l (d U aB)))) cw))) (f 34 (f 33 eF (j (o (l (d ay aJ)) (l (d am aB))))) (f 35 (j (o (l (d (d (d (d U (m (2) 1)) ai) ad) P)) (l (d (d (d (d aj (m (-2) 1)) S) T) ah)))) (f 36 (j (o (l (d (p 8) aa)) (l (d (A (p 9)) W)))) (j ef))))))) (f 55 (f 46 (f 41 (f 39 (f 38 (j (o (l (d (p 17) V)) (l (d (A (p 18)) L)))) (j (o (l (d (p 6) aq)) (l (d bk al))))) (f 40 (j (o (l (d (d (d cl aB) ao) L)) (l (d (d (d (p 12) aJ) aw) V)))) (j (o (l (d aN aJ)) (l (d aK aB)))))) (f 43 (f 42 (j (o (l (d (p 7) ap)) (l (d (A (p 8)) au)))) bt) (f 44 eM (f 45 aA (j (o (l (d (d (d dA W) ai) ad)) (l (d (d (d (d ar aD) aa) S) T)))))))) (f 50 (f 48 (f 47 (j (o (l (d (d (d (d (d (d (m (2) 0) aW) b8) al) aR) (m (-3) 13)) bV)) (l (d (d (d (d (d (d a9 bC) (m (-4) 9)) aq) b5) (m (3) 13)) ba)))) (j (o (l (d (p 12) aa)) (l (d cl W))))) (f 49 bp (j (o (l (d (p 12) ap)) (l (d cl au)))))) (f 52 (f 51 (j (o (l (d (d (d aG az) S) bl)) (l (d (d (d cj aD) ai) b9)))) (j (o (l (d (d (d (d (d (m (2) 1) (s 2)) ai) aq) P) ag)) (l (d (d (d (d (d (d K (m (-2) 1)) (q 2)) S) al) ah) af))))) (f 53 (j (o (l (d (d (d (d (d (d (d (d (m (2) 0) (m (3) 1)) bA) (m (-3) 8)) b8) aX) T) bR) bV)) (l (d (d (d (d (d (d (d (d a9 (m (-3) 1)) bL) bN) (m (-4) 9)) bD) ad) bs) ba)))) (f 54 (j (o (l (d (p 10) ap)) (l (d (A (p 11)) au)))) (j (o (l (d (d (p 11) ad) bs)) (l (d (d (A (p 12)) T) bR))))))))) (f 64 (f 59 (f 57 (f 56 (j (o (l (d (d (d (d (p 7) (m (-3) 1)) W) ad) P)) (l (d (d (d (d (A (p 8)) (m (3) 1)) aa) T) ah)))) (j (o (l (d (d (d (d (p 5) (q 0)) (m (3) 3)) au) ao)) (l (d (d (d (d bv aG) (m (-3) 3)) ap) aw))))) (f 58 (j (o (l (d (p 23) ab)) (l (d (A (p 24)) ae)))) (j (o (l (d (d (d (d bk (q 0)) aB) au) ao)) (l (d (d (d (d (p 6) aG) aJ) ap) aw)))))) (f 61 (f 60 bI (j (o (l (d (d (d (d (d (d (d (d (d aG av) az) (m (2) 7)) (m (-5) 8)) bg) ad) ah) (m (4) 14)) bV)) (l (d (d (d (d (d (d (d (d (d cj aM) aD) b4) (m (5) 8)) a2) T) P) cB) ba))))) (f 62 (j (o (l (d (d aK aM) ag)) (l (d (d aN av) af)))) (f 63 (j (o (l (d (p 26) ab)) (l (d (A (p 27)) ae)))) (j (o (l (d (d (d (d (p 20) W) ad) P) ab)) (l (d (d (d (d (A (p 21)) aa) T) ah) ae)))))))) (f 69 (f 66 (f 65 (j (o (l (d (p 5) aM)) (l (d bv av)))) (j eo)) (f 67 (j (o (l (d (p 15) ap)) (l (d (A (p 16)) au)))) (f 68 (j (o (l (d (d (d (d (p 7) (q 0)) aJ) au) V)) (l (d (d (d (d (A (p 8)) aG) aB) ap) L)))) (j (o (l (d (p 6) aM)) (l (d bk av))))))) (f 71 (f 70 (j (o (l (d (p 18) aq)) (l (d (A (p 19)) al)))) (j (o (l (d (p 37) V)) (l (d (A (p 38)) L))))) (f 72 (j (o (l (d (p 18) ap)) (l (d (A (p 19)) au)))) (f 73 (j (o (l (d (d (d (d (d cj au) ai) aq) bs) af)) (l (d (d (d (d (d aG ap) S) al) bR) ag)))) bJ)))))))
private theorem certf2fbL (c:Int.Internal.Linear.Context) (h:present c tblf2fbL) : False :=
 peelFalse c tblf2fbL
  (pS 27 (pC 16721 1 0x1a31956e48c184a9f8d757a1441be86b585) (pS 28 (pS 29 (pC 16721 1 0x32bec254fd5d1d6e6cf428837d0c16b585) (pS 30 (pS 31 (pC 16721 1 0x1fe8e40f4bb42bd07e28837334c60b4b02ef89) (pS 32 (pC 8545 1 0x140be22385) (pS 33 (pS 34 (pC 16737 1 0xbfa1c817172d04a8e72b85) (pC 16759 29 0x68360320312f88e2d41943c151140b1ca1116e4d711989c4a6a1c28c630aa1f55c80b2c4c20a891602e5006f88a0cc09ac22b13a0e4002c48fe22a430150fc1b07d8b82a229ca111784d61406e0ef114326430130b76932191923883f0b1daaea2b01901e2143f06c8d62e0a88a72844406b826b0b18c04068c4f1151659683812a1f83595597616292160f189a0e4002c386e62cb40af10506863017160597c4c424201b83b419c3728619c2c30c0815e2143941d5690b07d95a17201ca00d602ee5b3c6b13085046008470b0430341c8001b02bc473fa5cc05ca28af3b7498050fcfa0aebf92c037c4301419615fbc40bd812a1c986ab7288c79f60eb2b43180c8070d615f3c98bdd07201ca00db2d0298093046383a8634c6f3a9ac4bd48001be4c44f1767941898231c18aa313d77e335f0c7764473c8fe2af1e224013017b4cd80f0646383ec5c0950eeec06b910657c9f102f6401308154cd80db7776037832c2f369ac4bd089d07202dbbbb01bc5d80fbc261419653358578058eed1d60ff11200986b3e7362e0528761515f6b15f45db41a31728034dd14e30ae822755f39b6ea1fc41307288d70750c603201b59487e57c972c308d407683225c760df35c18b41db6114a1f8ac9601be2180a730cbc96ed076dbc42879004c11af16c1d4320a88a665a615b098090815e2143c80d568d707d95a66e5006b0170d68317896a5626024006c09f1120299db4e2ce5180ac6b0ad1a0e40130121e2299b01812a1f8359501ac2ec2b3287639a0c1959682b4b8ed159143e83602036cb415f1141918e0c114e5088b6f6bb49aca3b1ba0d43c9660305406f88a0c8c705930728cb5aed26b28fc6b12e130123a0e40394b2d02bc41a801b866863016960597c4b0282c287d072001659682be22973014b4526024341b019008a406e0e813e2143f15a0c6a1d3bda6bd58bc493085e24461585604520b3076839006a1d3d9685e22bc4111a18c05c58165f12bcb1a0cd4394c4ea1d80a2901d65a0af88a0c22888baf6bb49aca331ab92aa93684603e2143f0645383ec5c15114e508880d784d61543eab90165a0a8a4602e508880df11419813584562452409603202d680df10a1f8aeaba5cb68b2ab41b0185a29006f88a5ce5088f0658d6157052409954c0914e0fb5be2143f15a17a0d8d1569595148d43a710ce154341b94c4a69c831854ed062929348460302543f06b2ae508880df10d1ac2a62542314820ac2a4423115a0d809a1729866d1788a0c48006b0a6b258cc20d46)) (pC 16737 1 0x5fd0d81900e175318827c851f95a18a0035cd6bd59789)))) (pC 16759 6 0x124c064040af10a1f8aeaba0d82d07848728445c962de480dc1de22864c8602616ed264355d1b954c07c4287e0ce14cf618b170544511101af09ac2892f1120355911b3b4ce0528733dc5705b9801ac05e358524024341b01900679ca618813e2143f15a0c035cd35eac5e2655683241e4c48d3360302543f06b2b831ca24901cf1ac2a0332a6aba36c064078850fc1924e0fb1705445394222035e135859256))) (pC 16721 1 0xdcade8e44a7e35da2a2a7a1441be86a7585)))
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
 .have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:=ii
  have f1:=bn
  have f2:=vn
  have f3:=_ph_iv1 iv
  have f4:=_ph_eu1 eu
  have f5:=_ph_er1 er
  have f6:=_ph_er2 er
  have f7:=rn
  have f8:=_ph_ki ki
  have f9:=_ph_so1 so
  have f10:=an
  have f11:=zn
  have f12:=_ph_d4a gd
  have f13:=_ph_o1a ord
  have f14:=_ph_o1b ord
  have f15:=_ph_lo2 lo
  have f16:=_ph_lo1 lo
  have f17:=_d u
  have f18:=_ph_d4c gd
  have f19 : (0 <= (-a)+(-2)*g+k+(2)*w \/ 0 <= (2)*k+(-r)+(2)*w) := by clear * - sh;omega
  have f20 : (0 <= (2)*i+r+(-2)*w \/ 0 <= (-e)+g+i+r+(-w)) := by clear * - sp;omega
  have f21:=_ph_z0 g0
  have f22:=_ph_zz g0
  have f23 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f24:=_j e u
  have f25 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f26 : 0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(82)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z := by clear * - bad g0;omega
  have f27:=_a ((r-e)/2)
  have f28:=_c 1 (-2) w rfl
  have f29:=_a (u/2)
  have f30:=_c 2 (-3) r rfl
  have f31:=_a (g/8)
  have f32:=_b ((e-u)/4)
  have f33 : (0 <= ((r-e)/2)+(u/2)+(-e)+i+r+(-v)+(-w) \/ 0 <= (-1)+(-((r-e)/2))+(-(u/2))+e+(-i)+(-r)+v+w) := by clear * - ;omega
  have f34:=_b e
  have f35 : (0 <= 1+(-((r-e)/2))+(-e) \/ 0 <= (-2)+((r-e)/2)+e) := by clear * - ;omega
  exact certf2fbA (f 8 (f 4 (f 2 (f 1 (j D) (j (g/4))) (f 3 (j (g/8)) (j ((r-e)/2)))) (f 6 (f 5 (j ((e-u)/4)) (j (u/2))) (f 7 (j a) (j b)))) (f 12 (f 10 (f 9 (j e) (j g)) (f 11 (j i) (j k))) (f 14 (f 13 (j r) (j u)) (f 15 (j v) (f 16 (j w) (j z)))))) (_zz4 (_zz8 f0 f1 f2 f3 f4 f5 f6 ⟨f7,f8⟩) (_zz8 f9 f10 f11 f12 f13 f14 f15 ⟨f16,f17⟩) (_zz8 f18 f19 f20 f21 f22 f23 f24 ⟨f25,f26⟩) (_zz8 f27 f28 f29 f30 f31 f32 f33 ⟨f34,f35⟩))
 .simp only [if_pos (show 0<g by omega)] at bad
  have f0:=ii
  have f1:=bn
  have f2:=vn
  have f3:=_ph_iv1 iv
  have f4:=_ph_ki ki
  have f5:=_ph_so1 so
  have f6:=zn
  have f7:=_ph_d4a gd
  have f8:=_ph_o1a ord
  have f9:=_ph_o1b ord
  have f10:=_ph_lo2 lo
  have f11:=_ph_lo1 lo
  have f12:=_d u
  have f13:=_ph_d4c gd
  have f14:=_ph_g4a ge gd
  have f15:=_ph_g4c ge gd
  have f16 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f17 : 0 <= (-g)+r := by clear * - far;omega
  have f18 : (0 <= (-2)*g+r+w \/ 0 <= (-2)*g+i+r) := by clear * - far;omega
  have f19 : 0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z := by clear * - bad ge;omega
  have f20:=_b z
  have f21:=_b (u/2)
  have f22:=_b e
  have f23:=_c 3 (-4) u rfl
  have f24:=_b v
  have f25:=_c 4 (-5) k rfl
  have f26:=_a D
  have f27:=_c 1 (-2) (u/2) rfl
  exact certf2fbB (f 7 (f 3 (f 1 (j D) (f 2 (j (g/4)) (j (g/8)))) (f 5 (f 4 (j (u/2)) (j b)) (f 6 (j e) (j g)))) (f 10 (f 8 (j i) (f 9 (j k) (j r))) (f 12 (f 11 (j u) (j v)) (f 13 (j w) (j z))))) (_zz4 (_zz7 f0 f1 f2 f3 f4 f5 f6) (_zz7 f7 f8 f9 f10 f11 f12 f13) (_zz7 f14 f15 f16 f17 f18 f19 f20) (_zz7 f21 f22 f23 f24 f25 f26 f27))
 .simp only [if_pos (show 0<g by omega)] at bad
  have f0:=ii
  have f1:=bn
  have f2:=_ph_iv1 iv
  have f3:=_ph_eu1 eu
  have f4:=_ph_er1 er
  have f5:=_ph_er2 er
  have f6:=rn
  have f7:=_ph_so1 so
  have f8:=zn
  have f9:=_ph_d4a gd
  have f10:=_ph_o1a ord
  have f11:=_ph_o1b ord
  have f12:=_ph_d4c gd
  have f13:=_ph_g4a ge gd
  have f14 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f15 : 0 <= u := by clear * - near;omega
  have f16 : 0 <= (-u) := by clear * - near;omega
  have f17 : 0 <= D+(-g)+i+r := by clear * - near;omega
  have f18 : 0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z := by clear * - bad ge;omega
  have f19:=_b e
  have f20:=_a ((r-e)/2)
  have f21:=_b i
  have f22:=_c 1 (-2) D rfl
  have f23:=_c 2 (-3) k rfl
  have f24:=_c 2 (-3) r rfl
  have f25:=_b v
  have f26:=_a w
  have f27 : (0 <= (-1)+(-((r-e)/2))+v \/ 0 <= ((r-e)/2)+(-v)) := by clear * - ;omega
  exact certf2fbT (f 7 (f 3 (f 1 (j D) (f 2 (j (g/4)) (j (g/8)))) (f 5 (f 4 (j ((r-e)/2)) (j b)) (f 6 (j e) (j g)))) (f 10 (f 8 (j i) (f 9 (j k) (j r))) (f 12 (f 11 (j u) (j v)) (f 13 (j w) (j z))))) (_zz4 (_zz7 f0 f1 f2 f3 f4 f5 f6) (_zz7 f7 f8 f9 f10 f11 f12 f13) (_zz7 f14 f15 f16 f17 f18 f19 f20) (_zz7 f21 f22 f23 f24 f25 f26 f27))
 .simp only [if_pos (show 0<g by omega)] at bad
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=_ph_eu1 eu
  have f6:=_ph_so1 so
  have f7:=an
  have f8:=zn
  have f9:=_ph_d4b gd
  have f10:=_ph_d4a gd
  have f11:=_ph_o1a ord
  have f12:=_ph_o1b ord
  have f13:=_ph_lo2 lo
  have f14:=_ph_lo1 lo
  have f15:=_d u
  have f16 : 0 <= (g/4)+(-2)*(g/8) := by clear * - gd;omega
  have f17:=_ph_d4c gd
  have f18:=_ph_g4c ge gd
  have f19:=_ph_zz zz
  have f20 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f22 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f23 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f24:=_j e u
  have f25 : 0 <= 1+(4)*((e-u)/4)+(-e)+u := by clear * - tw4;omega
  have f26 : 0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z := by clear * - bad ge;omega
  have f27:=_c 1 (-2) k rfl
  have f28:=_b b
  have f29:=_c 2 (-3) r rfl
  have f30:=_c (-2) 1 ((e-u)/4) rfl
  have f31:=_c 1 (-2) (g/4) rfl
  have f32:=_b (g/8)
  have f33:=_c (-3) 2 ((e-u)/4) rfl
  have f34 : (0 <= 1+(2)*(g/4)+(-i)+(-r)+v \/ 0 <= (-2)+(-2)*(g/4)+i+r+(-v)) := by clear * - ;omega
  have f35:=_c 8 (-9) g rfl
  have f36:=_c 2 (-3) (g/4) rfl
  have f37:=_c 17 (-18) u rfl
  have f38:=_c 6 (-7) k rfl
  have f39 : (0 <= (-13)+((e-u)/4)+(-e)+u \/ 0 <= 12+(-((e-u)/4))+e+(-u)) := by clear * - ;omega
  have f40:=_c (-5) 4 ((e-u)/4) rfl
  have f41:=_c 7 (-8) (u/2) rfl
  have f42:=_b i
  have f43:=_b v
  have f44:=_a D
  have f45 : (0 <= (-4)+b+g+(-i)+(-r) \/ 0 <= 3+(-b)+(-g)+i+r) := by clear * - ;omega
  have f46 : (0 <= (2)*D+(-2)*g+(4)*i+k+(2)*r+(-3)*v+(4)*z \/ 0 <= (-1)+(-2)*D+(2)*g+(-4)*i+(-k)+(-2)*r+(3)*v+(-4)*z) := by clear * - ;omega
  have f47:=_c 12 (-13) g rfl
  have f48:=_c 1 (-2) (g/8) rfl
  have f49:=_c 12 (-13) (u/2) rfl
  have f50 : (0 <= D+b+i+(2)*z \/ 0 <= (-1)+(-D)+(-b)+(-i)+(-2)*z) := by clear * - ;omega
  have f51 : (0 <= (2)*(g/4)+(g/8)+(-i)+(-k)+v+z \/ 0 <= (-1)+(-2)*(g/4)+(-(g/8))+i+k+(-v)+(-z)) := by clear * - ;omega
  have f52 : (0 <= (2)*D+(3)*(g/4)+(2)*(g/8)+(-3)*g+(4)*i+(2)*k+r+(-2)*v+(4)*z \/ 0 <= (-1)+(-2)*D+(-3)*(g/4)+(-2)*(g/8)+(3)*g+(-4)*i+(-2)*k+(-r)+(2)*v+(-4)*z) := by clear * - ;omega
  have f53:=_c 10 (-11) (u/2) rfl
  have f54 : (0 <= 11+(-r)+(2)*v \/ 0 <= (-12)+r+(-2)*v) := by clear * - ;omega
  have f55 : (0 <= 7+(-3)*(g/4)+g+(-r)+v \/ 0 <= (-8)+(3)*(g/4)+(-g)+r+(-v)) := by clear * - ;omega
  have f56 : (0 <= 5+(-D)+(3)*((e-u)/4)+(u/2)+(-e) \/ 0 <= (-6)+D+(-3)*((e-u)/4)+(-(u/2))+e) := by clear * - ;omega
  have f57:=_c 23 (-24) w rfl
  have f58 : (0 <= (-7)+(-D)+((e-u)/4)+(u/2)+(-e) \/ 0 <= 6+D+(-((e-u)/4))+(-(u/2))+e) := by clear * - ;omega
  have f59:=_b e
  have f60 : (0 <= D+(g/4)+b+(2)*e+(-5)*g+(-2)*i+(-r)+(-v)+(4)*w+(4)*z \/ 0 <= (-1)+(-D)+(-(g/4))+(-b)+(-2)*e+(5)*g+(2)*i+r+v+(-4)*w+(-4)*z) := by clear * - ;omega
  have f61 : (0 <= 4+(-(g/4))+z \/ 0 <= (-5)+(g/4)+(-z)) := by clear * - ;omega
  have f62:=_c 26 (-27) w rfl
  have f63 : (0 <= 20+g+(-r)+v+(-w) \/ 0 <= (-21)+(-g)+r+(-v)+w) := by clear * - ;omega
  have f64:=_c 5 (-6) (g/4) rfl
  have f65:=_c 2 (-3) (g/8) rfl
  have f66:=_c 15 (-16) (u/2) rfl
  have f67 : (0 <= 7+(-D)+(-((e-u)/4))+(u/2)+(-u) \/ 0 <= (-8)+D+((e-u)/4)+(-(u/2))+u) := by clear * - ;omega
  have f68:=_c 6 (-7) (g/4) rfl
  have f69:=_c 18 (-19) k rfl
  have f70:=_c 37 (-38) u rfl
  have f71:=_c 18 (-19) (u/2) rfl
  have f72 : (0 <= (-1)+(-D)+(u/2)+(-i)+(-k)+(2)*v+(-z) \/ 0 <= D+(-(u/2))+i+k+(-2)*v+z) := by clear * - ;omega
  have f73:=_b (u/2)
  exact certf2fbL (f 8 (f 4 (f 2 (f 1 (j D) (j (g/4))) (f 3 (j (g/8)) (j ((e-u)/4)))) (f 6 (f 5 (j (u/2)) (j a)) (f 7 (j b) (j e)))) (f 12 (f 10 (f 9 (j g) (j i)) (f 11 (j k) (j r))) (f 14 (f 13 (j u) (j v)) (f 15 (j w) (j z))))) (_zz8 (_zz8 f0 f1 f2 f3 f4 f5 f6 ⟨f7,f8⟩) (_zz8 f9 f10 f11 f12 f13 f14 f15 ⟨f16,f17⟩) (_zz8 f18 f19 f20 f21 f22 f23 f24 ⟨f25,f26⟩) (_zz8 f27 f28 f29 ⟨f30,f31⟩ f32 f33 f34 ⟨f35,f36⟩) (_zz8 f37 f38 f39 f40 f41 f42 f43 ⟨f44,f45⟩) (_zz8 f46 f47 f48 f49 f50 f51 f52 ⟨f53,f54⟩) (_zz8 f55 f56 f57 f58 f59 f60 f61 ⟨f62,f63⟩) (_zz8 f64 f65 f66 ⟨f67,f68⟩ f69 f70 f71 ⟨f72,f73⟩))
private def tblf2fc0A:=(f 29 (f 14 (f 7 (f 3 (f 1 aV (f 2 bf (j (l (d ad ag))))) (f 5 (f 4 (j (l a6)) (j (l (d (d U af) aO)))) (f 6 bQ (j (l du))))) (f 10 (f 8 (j (l (d (d bh V) aE))) (f 9 (j (l (d (d bo L) aF))) cc)) (f 12 (f 11 (j (l (d ag ak))) (j (l (d (d (d (d ad (m (3) 15)) (m (2) 16)) (m (-4) 20)) aQ)))) (f 13 bb (j (l (d ct ah))))))) (f 21 (f 17 (f 15 (j (l (d (m (-4) 9) (s 22)))) (f 16 (j (l (d b8 (q 22)))) (j (l (d (d (d (d ac aE) a7) aQ) (q 22)))))) (f 19 (f 18 (j (l (d (d (d (d ak aF) aU) aZ) (s 22)))) (j (l (d (d av aW) a7)))) (f 20 (j (l (d (d U bC) aU))) (j (l (d bS aq)))))) (f 25 (f 23 (f 22 (j (l (d cn a7))) (j (l (d (d ar cA) aU)))) (f 24 dL aT)) (f 27 (f 26 (j b2) (j (l (d (d ag aE) aQ)))) (f 28 (j (o (l aO) (l d0))) (j (l (d (d (d ar (m (4) 6)) V) a7)))))))) (f 44 (f 36 (f 32 (f 30 (j (l (d am aI))) (f 31 (j (l (d (d (d (m (-4) 6) L) aI) aU))) e1)) (f 34 (f 33 (j (o (l (d (d K cn) a7)) (l ae))) (j (o (l (d (d am cA) aU)) (l (d U ae))))) (f 35 (j (l (d aB ag))) (j (o dR (o cI (o (l aF) (o (l d0) (o (l (d K P)) (o (l (d K ah)) (o (l (d K aQ)) (o (l (d K aZ)) (o (l (d K af)) (o (l (d K ag)) (l cg))))))))))))))) (f 40 (f 38 (f 37 (j (l (d (d (d (d (d (d (d (d (d (d (d dX (m (-64) 4)) (m (14) 11)) (m (7) 12)) (m (9) 13)) (m (-3) 14)) (m (-66) 15)) (m (-19) 16)) (m (-21) 17)) (m (-6) 18)) (m (52) 20)) (m (17) 21)))) aA) (f 39 (j c9) (j (o (l aL) (l (d K aI)))))) (f 42 (f 41 ca (j (o (l (d U ac)) (l (d aj ak))))) (f 43 (j (o (l aO) (l (d K a6)))) (j (o (l (d U aQ)) (l (d aj aZ)))))))) (f 51 (f 47 (f 45 be (f 46 cm (j (o (l (d aj aL)) (l (d U aI)))))) (f 49 (f 48 (j (o (l aQ) (l (d K aZ)))) (j ek)) (f 50 (j e4) (j (o (l (d az S)) (l (d cU ai))))))) (f 55 (f 53 (f 52 (j (o (l (d am aF)) (l (d ay aE)))) (j (o (l (d (d (d (d (d ao S) T) b9) aF) aZ)) (l (d (d (d (d (d (d K aw) ai) ad) bl) aE) aQ))))) (f 54 (j (o (l (d K aQ)) (l aZ))) (j (o (l (d (d (d (d aw ai) af) ac) aQ)) (l (d (d (d (d (d K ao) S) ag) ak) aZ)))))) (f 57 (f 56 (j dO) bc) (f 58 (j (o (l (d (d aj aD) ao)) (l (d (d U az) aw)))) (j (o (l (d (d K (m (2) 7)) aa)) (l (d b4 W))))))))))
private theorem certf2fc0A (c:Int.Internal.Linear.Context) (h:present c tblf2fc0A) : False :=
 peelFalse c tblf2fc0A
  (pS 37 (pC 16737 1 0x12d1822985) (pS 38 (pC 16737 1 0x24dac12e31b85) (pS 32 (pS 39 (pS 33 (pS 40 (pC 20833 1 0x22496860c31185) (pS 35 (pC 20833 1 0x108de54492d140c930251c4e7e4eb5942614aad2cb60f04985) (pS 44 (pC 20838 17 0x3ed5d9124b450424c0947139f93ad6509852ab502d83c032615e056ba08b0670474b1f02c930251c4e7e4eb5942614983452754712cc4d94dcb1ef00930251c4e7e4eb5942614ab5c5b82341161492616b3c0a08b067045b49f5d205b3124c0947139f93ad65098528a4ca8e2713c0a08b0a05c5bb20939831b293c498128e273ed65098528b1df2723c08b7569611f49c363a9541048bc2e88b6f029542924c0947139f93b569aca130a4c19613d2616a3c0852b08930251c4e7e4ec5b6b284c2955aa16c19e930b49e04e049f02a28ac12d0c1c930251c4e7e4ed1b6b284c2947a7a72c9fba6b05365372c7c49780498128e273f2768db5942614aad411585249852d0c1a1ba4e88ef00d955a9a0498128e373f27a8db59426149614d261598968a070ddf6acb88e9d270d8e536c862773c058546e059f69c316ac7331364498128e373f279aca130a5249f50c4e27815d6051f69c163e249c8e15e0575892b08fa4e1b1d0290430bab63ed0a3c2c67c6101633c05851c12751b8167d2681b260c498128e273f279aca130a526c587130dd274702d0f00d955a9a0c1c930251c4e7e4f51b6b284c292c29a4c2d6386efb681ac128bc2eec119e0563892b08fa4e1b1d0290430b19b184c6163363099c2c6c8f016112604a389cfc9d8c6d6509852ab546e05b067864c2c6d0dad3ed5d9124b450424c0947139f93ad6509852ab502d83c0326163184de15829b29b963e24bc024c0947139f93b46daca130a556a08ac2924c2b68c6137852d127631b073c067960bc04e55d0930251c4e7e8db5942614a054d32615b16849d18d83ca736537a083ed3eca43857815d6051683ed29cd94e0b1f14583acf61763c0aeb125611f49c363a05208617568c96a33c0a08b08930251c4e7e4ec736b284c2955a816c19e1930b5ae39d2a788b04fa4e0b1e498128e273f275aca130a504583492616b5bda5847d270d8ea5504102f0ba333c0a550a57612604a389cfc9dad7169aca130a4c19e930b52b5c295d8f00930251c4e7e4ec5a6b284c2950b60cf4985a4cc4d94dcb1ef017612604a389cfc9d6b284c2956b8b704682492615e02eca0902e2dd9049cc18d949e24c0947139f6b284c29458ef9391e02eca08cc4930251c4e7e4ec5b6b284c2956b816f0c985c4fb4b42ec24c096118e273f2768dd6b6b284c2945a60f049852d0c1a23bc0852bb0930251c4e7e4ed1bab4d6509852824c296860d11de04ae5d849812c231c4e7e8dd5a6b284c29412615e056b8e0bb093025846389cfc9da36d650985260cf49856626c9f6cdc8b50a6c79c8e15834ae3655be6f4708476390430b91e03315d849812c231c4e7e4ed1badf169aca130a4f4985c580b43c05d849812c231c4e7e4ed1baded65098528b4c1e0930b7ae52b4dab46) (pC 20833 1 0xbb1e14492d1410930251c4e7e4eb5942614aad40b60f00c985)))) (pC 20838 19 0x1763c2893410930251c4e864eb5942614aad40b60cf0c9852f0c15e0447a08b067024fae902c930251c4e864eb5942614a4932a3892f0c15e0447a08b092755a8167d0dccd024c094713a193cd6509852a064c29b99acc146730bcb43ed5d9124b450424c094713a193ad6509852ab502d83c0326162d97860c311852d0c1a23bc086e498128e27432768dd5a6b284c292c2824c2b05364fb66e45a86f63ce470b0de81ac178152cb41b23ed35ac745060e498128e3743279aca130a5449857da147858cf8c202c6ac70ddf6d03582517858d58e1b97860cfb4fb4d6b1d1212430b19b184c6163363099c2c686f40d60bc024c096318e2743275aca130a552d833d261634637db56a1b9f69ad638e430b1a1b851e1634237da215858cf02055769c163a24968364c1c930251c4e864f51b6b284c292c29964ea8627664dcdad708925a1830c4616858)) (pC 20838 4 0xf02822c294e498128e273f16daca130a556a05b067864c2bc058546e059f69ad63a2d16894e498128e273ed650985260f205c986d0c4bc08155da7058f8925a25392604a389cfd1b6b284c2930758522c98ed1c4ec8925a1830c4616836)) (pC 20838 10 0x2ec7851268212604a389d049d6b284c2955a816c19e1930a5e182bc05d911e8212604a389d049d6b284c2955a81700c9857dabb224968a08498128e2741275aca130a556a05b078064c2c5b2f0c186230a5a1834477810dc930251c4e824ed1bab4d6509852585049852f1125841b27db56a6e437b1e9238586f40d60bc0a965a0d91f69ad63a2830724c094713a093cd6509852a24c2bc049d02a2d1f69a05a0d930724c094713a093d46daca3a0a4b0a69936ab899aa8e844f0bd3664dcdad708925a1830c4616858))))
  h (by decide +kernel)
private def tblf2fc0B:=(f 25 (f 12 (f 6 (f 3 (f 1 bw (f 2 bb ew)) (f 4 (j (l a7)) (f 5 fu (j (l ci))))) (f 9 (f 7 (j (l fT)) (f 8 (j (l fR)) (j (l fY)))) (f 10 a3 (f 11 (j (l aZ)) (j fS))))) (f 18 (f 15 (f 13 eW (f 14 (j (l fy)) (j (l fp)))) (f 16 e8 (f 17 (j (l (d aW aI))) fw))) (f 21 (f 19 fi (f 20 ea eJ)) (f 23 (f 22 dL (j (o (l dd) (o (l (d (d (d (d ad a1) (m (2) 14)) ak) (m (-2) 20))) (l (d (d (d (d (d aK b3) (m (8) 12)) (m (10) 14)) (m (8) 16)) (m (-10) 20))))))) (f 24 (j (l dD)) b0))))) (f 38 (f 31 (f 28 (f 26 (j (l aQ)) (f 27 fb (j (l (d V ak))))) (f 29 (j (o (l dd) (l (d el a6)))) (f 30 (j (o (l dd) (l (d eU aO)))) (j (l eN))))) (f 34 (f 32 fD (f 33 fH c5)) (f 36 (f 35 fU eQ) (f 37 fe (j e2))))) (f 44 (f 41 (f 39 (j (l fN)) (f 40 aA (j c0))) (f 42 (j fV) (f 43 (j dE) (j d1)))) (f 47 (f 45 bp (f 46 cv (j (o (l cJ) (l (d aj aw)))))) (f 49 (f 48 cp bI) (f 50 (j (o (l (d (d (d (d aH (q 0)) co) V) ak)) (l (d (d (d (d ar aG) (m (2) 6)) L) ac)))) a5))))))
private theorem certf2fc0B (c:Int.Internal.Linear.Context) (h:present c tblf2fc0B) : False :=
 peelFalse c tblf2fc0B
  (pS 39 (pC 16737 1 0x13c9222585) (pC 20838 20 0x982d0e018641b58ca0aa54da7906a6468271c8d863011546413e69b0a5a1c0317836b194123292352a6d3c813009c723618be45427c936d371390563806173114141b22a0490884fa3af2072b618beb9a19755bc91585a11549061906d6338004e395b0c5f4c73688a84fab3475e7282a26c28ac61938e0dada700fac378e56c317e8b1154ba04941400736145630c836e0271adaa2c395b0c5f22a9740922a0df56647bce50536cd85bd30d6d1687d70184c22aab3242872811cad862fb1b22a9740904f71144d85ad1ac0ac700c2e6241b5b5459410e56c317c8aa5d02484427bc88a66c2968158b19c022aab3241865169b4f39410e56c317c8aa5d02413e699b219189b0b1c04c45b45a20322a920c6c460271cad862f91509f5668b3ce50534d85586a5154915bc5a1f5d4a80d4358d88c700395b0c5f9b44552e81209ea0aa9b0a7ba49a2a191c2b171308aa48beb8365a261b803520c472b628be45427d4aa1aa216351361661b315b494aacd1d93cfad03b0b88f84a245432385887c2619a95b5250a7b0b82619ee9446a56d14f61624c39446a56d10f61623227d730cd4adaab327a0d88ca1ca0472b618be4552e81242213dc45136162322097c2c4b95aa2650a3c2b8015938d410e46c317d8dada22a9940921109f459e441336145626561938e0e2da700fac378e46c317c8a812504fecd92d6c48ac61938d6d265838e00723618be4540922a0df56647bce5052ecdb8d6c4deb0e0271beb5054216d2656395664708c1c8d862f9150248a827c93370b5b12b23380988a0915559921459e41a9130994723618beb798e11502413e619b219d8958c5c4c3eb8365a1d6a821c8d862f91502484427d1d990b1a29b0afadd6cc350342132b174555664841c58ec2daace018ba65455246a551c79b30d441a9130391b0c5f5bc4540904f9b66e289a8e02622da2d1018d4c9e636230723618be4553281242213eacd1c79ca0aa9b0ae250ac700c2e622821c8d862fc1b22a9940921109f475e42c58866c28ac2d08aa4830c836b19c00e46c317e6d1154ca04827d59a3af3941513616c1a94552456f16880cc6c463801c8d862fcda22a9940904fab3475e7282aa6c2d494e958b88c988a0a0d91502484427d1d790391b0c5f5cd0cbaade4ba562f3120dada119459410e46c317c8aa5d02484427bc88a66c2ac74ac5e62282837459e41a9ab3238460e46c317d6f1154ba0490884fa26c2ac94e94202ca158e0185cc450506c8a81242213e8ebc81c8d862fae6865d56f24563806173120dadaa2ca08723618be4552e81242213de4453361560ac616e020dd16988a08723618be4552e81242213de42c58866c2ac158b94b422a920c32033801c8d862fcda22a98c0904fab3475e7282a26c2ae52d0e0056406504391b0c5f22a0490884f61947671bc8894e6eab62572968159019c030ca2ca08723618be4552e81242213e71bc89266c2ac5ca5a056406700c328b2821c8d862f9154ba0490884f9c6f22419b0ab2358454b94d4c9121ec2d494b966188d6165380988b68b44063532798d88c04e391b0c5f22a84427d59a3af3941513615d5262f06cb42c5207c2d0))
  h (by decide +kernel)
private def tblf2fc0T:=(f 15 (f 7 (f 3 (f 1 bQ (f 2 bx (j (l (d aa L))))) (f 5 (f 4 (j (l aI)) (j (l (d du aL)))) (f 6 (j cz) (j (l (d (d co ai) ag)))))) (f 11 (f 9 (f 8 (j (l (d (d (m (2) 6) S) af))) aV) (f 10 (j (l (d (d (d (d aa (m (3) 12)) bs) (m (-4) 18)) aU))) aP)) (f 13 (f 12 (j (l a6)) ec) (f 14 (j (l (d (d (d (d ah ag) aE) aU) aO))) de)))) (f 23 (f 19 (f 17 (f 16 (j (l (d da bo))) (j (l dK))) (f 18 b0 (j (l (d S aL))))) (f 21 (f 20 bX (j (o (l (d (d (d (d ao bD) ae) ag) a7)) (l (d (d (d bD L) (m (2) 14)) ag))))) (f 22 (j (l (d (d (d av aq) L) ag))) (j (l (d (d (m (-4) 4) S) ak)))))) (f 27 (f 25 (f 24 (j (l (d (d (d ar (m (4) 4)) ai) ab))) (j (l (d (d am T) ab)))) (f 26 (j (o (l (d ar ab)) (l (d ay T)))) (j (l (d aB L))))) (f 29 (f 28 (j (l (d (d (d (d (d (d (d (d (d (d (d dX (m (-64) 5)) (m (14) 8)) S) (m (9) 10)) (m (-3) 11)) (m (-66) 12)) (m (-19) 13)) (m (-21) 15)) (m (-6) 16)) (m (52) 18)) (m (17) 19)))) aA) (f 30 (j (o (l cU) (l az))) bJ)))))
private theorem certf2fc0T (c:Int.Internal.Linear.Context) (h:present c tblf2fc0T) : False :=
 peelFalse c tblf2fc0T
  (pC 20821 6 0xdd601e8499028ce8b949a92784c0707a5e6160d4af8b7b5b8960244409d954233a2da97d0dd278514981c1e978858352be6ded6e27290d804c902279d7542337d28b6a4510707a5e2160d4af937b5b89f1e83752518f85e81c3a847617890d016028b6a5508cded3a9d4494971447a5e2160d4af03a6de168)
  h (by decide +kernel)
private def tblf2fc0L:=(f 35 (f 17 (f 8 (f 4 (f 2 (f 1 bw bb) (f 3 ew (j (l a7)))) (f 6 (f 5 fu bf) (f 7 (j (l ci)) (j (l fT))))) (f 12 (f 10 (f 9 (j (l fR)) (j (l fY))) (f 11 a3 (j (l aZ)))) (f 14 (f 13 (j fS) eW) (f 15 (j (l fy)) (f 16 (j (l fp)) e8))))) (f 26 (f 21 (f 19 (f 18 fw (j (l (d (m (-2) 0) S)))) (f 20 fi ea)) (f 23 (f 22 eJ dL) (f 24 (j (l dD)) (f 25 b0 (j (l aQ)))))) (f 30 (f 28 (f 27 fb (j (l (d el a6)))) (f 29 (j (l (d eU aO))) (j (l (d (d (d ae (m (2) 16)) (m (-4) 19)) aO))))) (f 32 (f 31 (j (l (d (d (d (d (d am b5) (m (4) 12)) (m (5) 14)) bU) (m (-5) 20)))) eQ) (f 33 (j (l eN)) (f 34 fD fH)))))) (f 52 (f 43 (f 39 (f 37 (f 36 c5 (j (o (l (d (d K cn) aI)) (l (d U P))))) (f 38 fU fe)) (f 41 (f 40 (j (o (l V) (o (l (d am ac)) (o (l ad) (o (l (d aj T)) (o (l (d K S)) (o (l (d K ai)) (o (l dl) (o dv (l (d ay aB))))))))))) (j e2)) (f 42 (j (l fN)) (j (o (l (d am ac)) (l (d ay ak))))))) (f 47 (f 45 (f 44 (j c0) bp) (f 46 bJ (j ej))) (f 49 (f 48 a5 (j (o (l (d am af)) (l (d ay ag))))) (f 50 aA (f 51 (j (o (l (d (p 6) aO)) (l (d bk a6)))) cv))))) (f 61 (f 56 (f 54 (f 53 (j d1) bI) (f 55 (j fV) (j (o (l (d (d (d (d aj (q 0)) (m (2) 7)) V) ak)) (l (d (d (d dn b4) L) ac)))))) (f 58 (f 57 (j (o (l (d cU ao)) (l (d az aw)))) (j eo)) (f 59 (j (o (l (d ar ao)) (l (d aH aw)))) (f 60 (j (o (l (d (p 15) aO)) (l (d (A (p 16)) a6)))) (j (o (l (d (p 16) aO)) (l (d (A (p 17)) a6)))))))) (f 65 (f 63 (f 62 (j (o (l (d (p 12) V)) (l (d cl L)))) bB) (f 64 (j (o (l (d aK af)) (l (d aN ag)))) (j dE))) (f 67 (f 66 cp (j (o (l (d (p 6) aL)) (l (d bk aI))))) (f 68 (j (o (l aU) (l (d K a7)))) (f 69 bt (j dx))))))))
private theorem certf2fc0L (c:Int.Internal.Linear.Context) (h:present c tblf2fc0L) : False :=
 peelFalse c tblf2fc0L
  (pS 39 (pC 16737 1 0x64e12f85) (pS 39 (pC 20833 1 0x4c384ee128eb1749463785) (pS 39 (pS 42 (pC 20833 1 0x4c3854e128eb1749463785) (pS 43 (pC 20833 1 0x2152e72d631185) (pS 40 (pC 20833 1 0x2e898623585) (pC 20838 23 0xb9986e0186a4aa3ab9cfc4945040c4733648c44590885079320d3a5bc483149422785c4e0261a823f55665251d792929739b8636234733638c445809a110a14cd390cfc4c827c25a61b8061a92a8ea82062b9c733638c2844283c98069d2de249f33d12c31b85f8b9e6d53c67ae78fd1b8940234733638c24592e013422142acbcf50542d3e5dc4fa06292844f0b89254c37007e8dc2daa792820eb1b11a399b1c6122c04d08850ab2f3d415534e17c70986a05c054b4954ede49fa92b0398d88d062b9c733638c245908850a269c28b9700c312553b5040c4733638c306d739164221426d3c98869c2f606292844f0b8ba0b9986e0186a4aa3aa0896ae71ccd8e30813422141e4c034e96f13c8968ac116c2da05cb9d29317a36e0046a821ccd8e309164221426d3c98469c96f624563f05b45add9a8261b426038e86c71848b25c0268442844174e137b120b85625361b30dd9d32838b6927b0a2b17396b61b01dc03f41d0d8e30d329b44592e01342214141494e15c03f05b45ad4154ba1301cdb48e1580c4743648c44590885061b35385700fc1410aca653256d16b61b01cfa8371d0d96309164221424a70b30d6d16b3eb566994a57e901d23f0b299ba52a37295f854b30ec2ca94a7d44530b29928ac10dc2ca986b68b59b63f1566994947e901d43f0b30cdc3375b494eacd1c940fd123f0bc376c9862b16d16b700c3603a823ea0dc743658c245908850a64f2641a70acdd29d59a39291fa187e1774c35b45acfad59a65295fa40748fc2ca3ca1498595294fa892616532515821b8595219284be1652e72d67d64abf015952e03d0e61ae00743638c33688b25c02684428282aa9c2ead19333b39882b16d16b61b01df80e66c71868f1164b804d0885050526d38505c2b129b0d986ece9941c5b493d85cce018b8984d14c9410e66c71860dae722c04d088509b4f2621a70b9284c35b45ae03b1749546df8281ab323c46b89062399b1c6122c8bc2850b4e17038045f2458bd4b49546de74c351223418ae71ccd8e309160a126d3c5137818a4a113c2e2158b9cb5a6861b01dc03f01ccd8e30d1c9b445809a110a0a0a4a70b30df82da2d6a05c050980f566478311ccd8e3091645e14186a4a9869cde2418a4a113c2e2c0e018ba2f92352d2551b79d30d448985ce399b1c6122c04c2849b4f144dea172c12d12d30dd430d495475412e71ccd8e30813422141e4c034e96f124b45608b616d4c35b45ac56407750a08733638c245809a110a0c368e3c9880e9eaf626c50750101682e80a7c2d0)))) (pS 39 (pC 16737 1 0x2e70b45) (pS 42 (pC 20833 1 0x4c3854e128eb1749463785) (pS 49 (pC 16737 1 0x18c9422785) (pS 39 (pS 43 (pC 20838 5 0x1d9898988a0933c2a61b52e8dbc936d239630311ccd8e3111642214281a70a2b0b5ac64cec32044c3a36e1127b0a2b0b5ac69874c986c0870883d85b05ae152c836d281d98e66c71848b26702684428559a64f3d86cc450540d39bc4e4d85ad6326762f021d9d1b39ec2e6) (pC 20838 18 0x9f0964cec35c041b5bd375410e66c718409a110a0f26003a769b58927c25a9e38083ab69869f8928a08743638c497009a110a0f2651a74dbd8927c259c02daa79075869fa371280743638c297009a110a1565e7a82a29faf627813e12c7ea4ab0da7930d408e86c718409a110a1072a5bce712b1a6a70bd0968964d0c35c041b5bd375410e66c718409a110a0f26003a769b589a04f84b26861b4f20e4c373aa0809a110a0f24733638c2ba627b0b429e4c375107533b1b11aa08733638c2b788b013422141e4c534e1683a8080b409f096700c369e2821ccd8e30ae883c97009a110a1375e4c434e1682e898623585a1f05cb804cec329e28225a399b246183604d088509baf25634434e145cb0c3f499e9e4a4836e00968e66c71866e813422142acbcf58ca0a8a70b205cb803f499e4ab0ca9746de74c35124b4733638c204d0885058d36d3c513d05ca6761ae020dade9baa08968e66c718409a110a0f26003a769b589e5e0968ac116c2da986b68b5b8013101d4126761b52e8dbc936d238188e66c71888b2110a150d3854be0b844b0a0ba6fada4a4c5e8db8011aa08733638c24590885079308d392dec4be05c2b0b5d324a6c360e2c773cfd0733638c33688b2110a0a0a4da70b30d6d16b15901dd9a821ccd8e309160268442830da38f26203a7abd89a64fd1d9cc350251385cda2618ac5b45adc030d80ea08fa8371d0d9630916422142993c99069c2b173ea0ba994374d063785a130c562da2d66da5030d80ee00fa8371ccd9630a6822c84428559a38f3d41594e1680ac2d60b8faca561b0dd63b801ccd8e30cda22c84428559a64f3d41514e1654c3158b68b5b0d80eea1411f506e399b1c6122c8442853279320d385a0ea0202d05d05ae039f5a64cdd291cde16816b9b54ca03b801586d8fc49461a399b1c6222c97009a110a1565e7a82a869c56ee245616b4be04e9930d838b1cfb9b8940e00733638c33688b2110a1565e7a82b29c2cdf158b68b5d3261b01d2e0133ee6e2503801ccd8e30916422142acbcf505653857dc3716b9b54ca03b801586d8fc49461a3a1b246122c97009a110a1565e7a82a869faee2661ca5370b688830bc1c026862e2369941b2d6a08733648c245809a110a1375e4ac79069c2d01585ad629b6940c3603b801ccd9230cda22c9a009a110a15668e3cf50555385a02b0b5ac5750a08188e66c91848b2110a0c36994da79301e21a70b41d40405a0ba0b5b8015901d410e66c91848b01342214186d1c9baf2621a70b40f285261644a94a7d44530b29928ac10dc2ca64a12f859592e1f59866d96d4952a0c2ea5d130c46b0b43658)) (pS 39 (pC 16737 1 0x4ce11585) (pS 39 (pC 16737 1 0x1d38405) (pS 39 (pC 20838 6 0x74f3114142aa96f24fac8e4946d98d88d58c0c4733638c445908850a469d2a62496896986e9d86a4aa3aa09088507920c4733638c2ba60a2de2661ada2d64b44b40774ea08733638c204d0885061b471e4c4074f57b124b44b16b58d30e9930d810e1127b0a5ae152c836c4b65009674e0c4733638c284428559a64f3d86cc450545385c95ad6c3eb2558b88d74f30c188e66c71848b2110a10aaa5a4aa36f3944ac6a29c2ea) (pS 36 (pC 20855 16 0x915436b0ce0077553324933af1ea0467021a06234ed4714442c8221213ca9c867be589c689cb0624550dac3380281545ccebc49dd19c4870188d3b51c5110b208848522a7c9ec4ba11f08b4c1b80306a4550ea812088483c48188d3b51c50ad4c144de248f98f445861b857c70059aa3c81d63d3ba33892010d1a76a38a121649c013411090a9978f502a14fd3d897a9837003ba338139a3c92481d48a0311a76a38a15a061b216411090a9978f502aa54e15e260d405c02a2d22a8ede24eea45603986c4340c469da8e28485904424161a89538513970060c48aa3b5020311a76a38a181b21641109099d7895868854e15d9d1c04e660dc0183522a875409044241e248b40c469da8e2856a60a26f12e530645a22cb3455676b248c1b00ee0034ed4714293e026822121533438f1ea05529c2ccf91688b2cd155ca1306c03b801da81b8d3b51c50a0884854cd0f3c7a8151aa70b33e45a22cb34557284f68c1b51700ee0076a06e34ed4714282212141ca05429c2cc191688b2cd155b06bda403a80b801da81b8d3b52c50a08848504c8a70b30645a22cb3455676b24ac1af6900ea0206e34ed4714282212153341ee13429c2a534424cf91688b2cd155b06c03b8050f24e0099dbc920d3b51c50a0884854cbc7a8155aa70adc74a124c2a54929da88930a9445ac4a22c30dc2a5312845f0a947c556b0c062f68c2f51701066c92543721c21ae0034ed4714533a42c822120a05529c2bda1dad4cc92507ce1b82280a07709c4955ac33d830bd45c0419b26250dc870869dace181b8d3b52c5110b22004838f28159aa70a45a22d054f60c1b51666c98943921cb0ce0138606234ed4b144880120a05429c2c431ba49d4cd0e4923da183f0adc66c45a881223054f6022d516b0ce0138606234ed4b14412141cc1aa05329c2c01559da99b116c92bda08b4152c44e18188d3b51c5120884854cd07b06b8f28155aa70a9476a66c45b24822cf60b0d306a0206234ed47144822121533054c1b41ee13429c2b0431d284930a9524a76a224c2a5116b1288b0c370a94c4a117c2a53411688b155ac3306c043803df8188d3b51c50d0f4cea0884828145aa70a45a22c556f60c1b054b10e6753343d21e34ed47142938026880121308a0546a9c2955c152c419b116c903d808b4c1d4cd07b06b82347b0ac088066d223054b40556608c2c0116ca13df88b415155b99d4cd07b06ac42c7b0a556b1066d386e6753343b240f7e90fc2916ca14153da08b545b804e18608188d3b51c50d07306ac328144a70b0d0845a880183220f7e22d054556e6753341ec1ab10d1ec2c1155c152c419b116c903da08b399d4cd07b06b07b0ad088066d223054b40556608c2c0333f362b2d155bd82c3b801dac8ad45d074cd2848188d3b51c5090b208848306a454c2a71bf30d98359a2ab1188075010311a76a38a161721641109048aa1b7b0709914e1580aad618460ed645602260d4040c469da8e28585c859044242a2d22a86de39c26a5385566a) (pS 68 (pC 20855 17 0x11688b4c1b99b06a4550ea810188d3b52450a088483c4ac3402a749bc4cc1b8024540e962b0dac39dc48a086a810188d3b5245110b2088483c4cd2a769ec4962ac309cc044c1b99d0eb06245246f0b1447c22d306e00c1a91543aa04822120f1206234ed49142b53051378923e1169837004c481d60d3ba33859a9200311a76a48a1411090a9978f502a154eb339897c1397003ba91560ca8b48aa1b78e98350922d0311a76a48a14110905869b54f144ba3809ccc1b80306a4550ea811168188d3b52450a088483c4ac3402a749bc4b933116896085b0ab4258c1ae00989038f7eb0ca0406234ed4914333a42c880153221533221f89587bfa8b70044091180e9840311a76a48a121609060d58650248a8854f146f1b00259306a02c18914f7ee1303a55606234ed4914242c822120b0f1ca9fc66f12556258b0ee00988c1b439334f60a0406234ed4914242c822121129da2712b0556b0d011306e66f6006234ed4914343a42c822120c1aa0491510a9c6f12258556b0cc18915010e6743681ec2955ac34044e1b99d0eb0ba45206f0a259054f68c1a98953343921ee0138606234ed4b14242c880120b0ca05329c28964153d8306d4599b26250e4872c33804e18188d3b52c5110b22004828150a70a258556c1b054b1066c989533439240f68b0fc2b6340961dac92c15306b804e18188d3b52450a6210b22004854cd0e3c7ac328150a70a94c6e92543724af6151660ec28964153068189dbc8a3804e18d3b52450a6210b22004854cd0e3c7ac328150a70adc950d24a76a214c2a531289608370a94c4a117c2a5155ac34044e1b99d0eb0ba45206f0a66c881223054f60259516b0ce0138606234ed4b14442c12141cc1aa05329c2a2019b488c152d015598230ad876b24a880311c2a531ba4950dc92bd8545983b0a556b0d010062c2e76f228880811c2b725434929da88530a94c4a25820dc2a5312845f0a9500b0556b0c063010c2e76a92543722af61516b0ec2b5332b399bd84c2281415545d0499b4872c30188d3b5245110b220048306a454c2a71bc4cc1bd8399acd155a80d04c03d4cc878188d3b5245090b220048306a454c2a71bc4cc18963d8382280b06245504c0dd4cc878188d3b5245090b2200482c34ca70a258556c1b054b1066c989533439240f60b0fc2ac2b36220488bd84c18188d3b5245090b048415306d45d07399a84ac3245482a71bc4c03d8399cc1a80b0ba45504c0dd4cc878868188d3b5245090b2178482c34ca70accc0e0085f222c2f516915436f1d306a1221a06234ed4914242c120b0d26a9e2895e7e) (pC 20855 14 0x1c0166985e87526c0b843540869da92284859044241e25e03539acf7c3258d23e1169837004c460da1d5020134110907891a76a48a15a98289bc491688b262306d0dac33801dc48a2810d3b52451009a088484cebc4c82a749ec491f08b4c1b802cd40eb069dd19c4900d3b52450a4e009a0884854cbc7a8150aa7019ec4b83e09cb801dd26248ab06545d0dbc74c1a849168d3b52450809a088482c34daa78a25d04e660dc0131183687540804d044241e248b469da922856a60a26f12e445a258216c2ad017096155a49b06c0e2c3b804a10d3b52450ccd10b20884854cbc7a814eaa7359ec4817096249ca1306d1940e155cc1a808d3b5245090b208848545bc7384ac3d0a70b306258b34556e00771228c1b46500ea0434ed4914442c938026822120f1340a9c2cc18962cd155b80306c03a811da81b8d3b52c5090b2088485193c4c82a70a258556026c1b465038b0ee0076e671533241334f1ea0434ed4b14242c82212150a9fa2712dc556b0ee0076b53324b465334f1ea04258c1a34ed4914242c93802682212140a9fa27129530724a670b34420c2a54c19dac9299c2cd14830a94c4a25820dc2a5312845f0a94e0c908b0e00988c2e76b22b517436f1d306a1223055606234ed4914242c822120b0f429c896a5c2ab5868084c494261b10d71e1a76a48a1216013440090a9978f99d502994d4f4c92258989284c19517436f1ce67306a1234ed4914242c026880120b0d26a9e28912c2ab586983a3260d80870440f61561cce61140a0aa8c9e26a6643c0c469da9228485910024183561931241538de259211cce6114091024460aaa2de2531186c4340c469da9228485824161a5153acc762600aad61931185e021cce86ce3d856656)))))))))))))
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
 .have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=en
  have f6:=_ph_eu1 eu
  have f7:=_ph_er1 er
  have f8:=_ph_er2 er
  have f9:=rn
  have f10:=_ph_ki ki
  have f11:=_ph_so1 so
  have f12:=an
  have f13:=_ph_d4a gd
  have f14:=_ph_d4b zd
  have f15:=_ph_d4a zd
  have f16:=_ph_o1a ord
  have f17:=_ph_o1b ord
  have f18:=_ph_lo1 lo
  have f19:=_d u
  have f20:=_d a
  have f21:=_g u
  have f22:=_f u
  have f23:=_ph_d4c gd
  have f24:=_ph_z0 g0
  have f25:=_ph_zz g0
  have f26 : 0 <= i+r+(-w) := by clear * - wi;omega
  have f27 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - z3 ii vn iv;omega
  have f28:=_i e u
  have f29 : 0 <= 2+tw := by clear * - tl;omega
  have f30 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f31 : 0 <= 2+ht := by clear * - hl;omega
  have f32 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= ht) := by clear * - h0 g0;first | omega | (by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f33 : (0 <= 2+(4)*(u/4)+(-u) \/ 0 <= 1+ht) := by clear * - hh3 g0;first | omega | (by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f34 : 0 <= M+i := by clear * - mr;omega
  have f35 : (0 <= (-1)+(-k) \/ (0 <= (-1)+k \/ (0 <= (-r) \/ (0 <= (-2)+r \/ (0 <= (-1)+g \/ (0 <= (-1)+(-g) \/ (0 <= (-1)+(-w) \/ (0 <= (-1)+w \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ 0 <= (-2)+M)))))))))) := by clear * - mz;first | omega | (by_contra! tmp;have a0:=mz (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f36 : 0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+(7)*e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w := by clear * - bad g0;omega
  have f37:=_a (a/2)
  have f38:=_a (g/8)
  have f39:=_b tw
  have f40:=_a ((r-e)/2)
  have f41:=_c 1 (-2) k rfl
  have f42:=_b v
  have f43:=_c 1 (-2) w rfl
  have f44:=_b b
  have f45:=_b i
  have f46:=_c (-2) 1 tw rfl
  have f47:=_b w
  have f48:=_c 1 (-2) r rfl
  have f49:=_b e
  have f50 : (0 <= ((e-u)/4)+(z/4) \/ 0 <= (-1)+(-((e-u)/4))+(-(z/4))) := by clear * - ;omega
  have f51:=_c 2 (-3) r rfl
  have f52 : (0 <= (-(u/4))+(z/4)+b+(-2)*i+(-r)+w \/ 0 <= (-1)+(u/4)+(-(z/4))+(-b)+(2)*i+r+(-w)) := by clear * - ;omega
  have f53:=_a w
  have f54 : (0 <= (u/4)+(-(z/4))+(-i)+(-k)+(-w) \/ 0 <= (-1)+(-(u/4))+(z/4)+i+k+w) := by clear * - ;omega
  have f55:=_b k
  have f56:=_b ((r-e)/2)
  have f57 : (0 <= (-2)+(-((e-u)/4))+(-(u/4)) \/ 0 <= 1+((e-u)/4)+(u/4)) := by clear * - ;omega
  have f58 : (0 <= (-1)+(2)*(u/4)+(-(u/2)) \/ 0 <= (-2)*(u/4)+(u/2)) := by clear * - ;omega
  exact certf2fc0A (f 11 (f 5 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (f 4 (j M) (j (g/8))))) (f 8 (f 6 (j ((r-e)/2)) (f 7 (j ((e-u)/4)) (j (u/4)))) (f 9 (j (u/2)) (f 10 (j (z/4)) (j a))))) (f 17 (f 14 (f 12 (j b) (f 13 (j e) (j g))) (f 15 (j ht) (f 16 (j i) (j k)))) (f 20 (f 18 (j r) (f 19 (j tw) (j u))) (f 21 (j v) (f 22 (j w) (j z)))))) (_zz8 (_zz7 f0 f1 f2 f3 f4 f5 f6) (_zz7 f7 f8 f9 f10 f11 f12 f13) (_zz7 f14 f15 f16 f17 f18 f19 f20) (_zz8 f21 f22 f23 f24 f25 f26 f27 f28) (_zz7 f29 f30 f31 f32 f33 f34 f35) (_zz8 f36 f37 f38 f39 f40 f41 f42 f43) (_zz7 f44 f45 f46 f47 f48 f49 f50) (_zz8 f51 f52 f53 f54 f55 f56 f57 f58))
 .simp only [if_pos (show 0<g by omega)] at bad
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=_ph_eu1 eu
  have f6:=_ph_er1 er
  have f7:=_ph_er2 er
  have f8:=_ph_so1 so
  have f9:=an
  have f10:=zn
  have f11:=_ph_d4b gd
  have f12:=_ph_d4a gd
  have f13:=_ph_o1a ord
  have f14:=_ph_o1b ord
  have f15:=_ph_lo1 lo
  have f16:=_e u
  have f17:=_d u
  have f18:=_d a
  have f19:=_g u
  have f20:=_f u
  have f21:=_ph_d4c gd
  have f22 : (0 <= i+r+(-w) \/ (0 <= (-e)+(2)*g+(2)*i+r+(-2)*w \/ 0 <= 4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)) := by clear * - ml;omega
  have f23:=_ph_g4a ge gd
  have f24:=_ph_g4c ge gd
  have f25:=_ph_zz zz
  have f26 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f27 : 0 <= (-g)+r := by clear * - far;omega
  have f28 : (0 <= i+r+(-w) \/ 0 <= (-a)+(-2)*g+r+w) := by clear * - far;omega
  have f29 : (0 <= i+r+(-w) \/ 0 <= a+(2)*g+(-r)+(-w)) := by clear * - far;omega
  have f30:=_i e u
  have f31 : 0 <= 2+tw := by clear * - tl;omega
  have f32 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f33 : 0 <= 2+ht := by clear * - hl;omega
  have f34 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-u) \/ (0 <= (4)*(u/4)+(-u) \/ (0 <= (-2)+(-4)*(u/4)+u \/ 0 <= ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f35 : (0 <= (-v) \/ 0 <= 1+(-a)) := by clear * - va ii iv vn;first | omega | (by_contra! tmp;have a0:=va (by omega);omega)
  have f36 : 0 <= M+i := by clear * - mr;omega
  have f37 : (0 <= (-1)+(-e) \/ (0 <= (-1)+e \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ (0 <= 1+(-a) \/ (0 <= (-3)+a \/ 0 <= (-2)+M)))))) := by clear * - me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f38 : 0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w := by clear * - bad ge;omega
  have f39:=_a (a/2)
  have f40:=_c 1 (-2) ((r-e)/2) rfl
  have f41:=_c (-2) 1 ((e-u)/4) rfl
  have f42:=_c 2 (-3) (u/2) rfl
  have f43:=_c 3 (-4) k rfl
  have f44:=_c 1 (-2) (g/4) rfl
  have f45:=_b i
  have f46:=_c 1 (-2) (u/4) rfl
  have f47:=_a D
  have f48:=_b (u/4)
  have f49 : (0 <= (-4)+(-(a/2))+(-2)*((e-u)/4)+(-g)+r \/ 0 <= 3+(a/2)+(2)*((e-u)/4)+g+(-r)) := by clear * - ;omega
  have f50:=_b (u/2)
  exact certf2fc0B (f 11 (f 5 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (f 4 (j M) (j (g/8))))) (f 8 (f 6 (j ((r-e)/2)) (f 7 (j ((e-u)/4)) (j (u/4)))) (f 9 (j (u/2)) (f 10 (j a) (j b))))) (f 16 (f 13 (f 12 (j e) (j g)) (f 14 (j ht) (f 15 (j i) (j k)))) (f 19 (f 17 (j r) (f 18 (j tw) (j u))) (f 20 (j v) (f 21 (j w) (j z)))))) (_zz8 (_zz6 f0 f1 f2 f3 f4 f5) (_zz6 f6 f7 f8 f9 f10 f11) (_zz6 f12 f13 f14 f15 f16 f17) (_zz7 f18 f19 f20 f21 f22 f23 f24) (_zz6 f25 f26 f27 f28 f29 f30) (_zz7 f31 f32 f33 f34 f35 f36 f37) (_zz6 f38 f39 f40 f41 f42 f43) (_zz7 f44 f45 f46 f47 f48 f49 f50))
 .have hn:=hn (by omega) (by omega)
  have tn:=tn (by omega) (by omega)
  simp only [if_pos (show 0<g by omega)] at bad
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=_ph_eu1 eu
  have f6:=_ph_er1 er
  have f7:=_ph_er2 er
  have f8:=rn
  have f9:=_ph_so1 so
  have f10:=an
  have f11:=zn
  have f12:=_ph_d4a gd
  have f13:=_ph_o1a ord
  have f14:=_d a
  have f15:=_ph_d4c gd
  have f16:=_ph_g4a ge gd
  have f17:=_ph_g4c ge gd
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
  have f28:=_a (a/2)
  have f29:=_a ((r-e)/2)
  have f30:=_b ((e+n)/4)
  exact certf2fc0T (f 10 (f 5 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (f 4 (j M) (j ((e+n)/4))))) (f 7 (f 6 (j (g/8)) (j ((r-e)/2))) (f 8 (j a) (f 9 (j b) (j e))))) (f 15 (f 12 (f 11 (j g) (j ht)) (f 13 (j i) (f 14 (j k) (j n)))) (f 18 (f 16 (j r) (f 17 (j tw) (j u))) (f 19 (j v) (f 20 (j w) (j z)))))) (_zz4 (_zz7 f0 f1 f2 f3 f4 f5 f6) (_zz8 f7 f8 f9 f10 f11 f12 f13 f14) (_zz8 f15 f16 f17 f18 f19 f20 f21 f22) (_zz8 f23 f24 f25 f26 f27 f28 f29 f30))
 .simp only [if_pos (show 0<g by omega)] at bad
  have f0:=ii
  have f1:=bn
  have f2:=_ph_bi1 bi
  have f3:=vn
  have f4:=_ph_iv1 iv
  have f5:=en
  have f6:=_ph_eu1 eu
  have f7:=_ph_er1 er
  have f8:=_ph_er2 er
  have f9:=_ph_so1 so
  have f10:=an
  have f11:=zn
  have f12:=_ph_d4b gd
  have f13:=_ph_d4a gd
  have f14:=_ph_o1a ord
  have f15:=_ph_o1b ord
  have f16:=_ph_lo1 lo
  have f17:=_d u
  have f18:=_e a
  have f19:=_d a
  have f20:=_g u
  have f21:=_f u
  have f22:=_ph_d4c gd
  have f23:=_ph_g4a ge gd
  have f24:=_ph_g4c ge gd
  have f25:=_ph_zz zz
  have f26 : 0 <= e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f27 : 0 <= (-a)+(-2)*g+r+w := by clear * - high;omega
  have f28 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - high;omega
  have f29 : 0 <= i+(2)*r+(-4)*v+(-w) := by clear * - high;omega
  have f30 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - high;omega
  have f31 : (0 <= (-v) \/ 0 <= 1+(-a)) := by clear * - high ii iv vn;omega
  have f32:=_i e u
  have f33 : 0 <= 2+tw := by clear * - tl;omega
  have f34 : 0 <= (-4)*((e-u)/4)+e+tw+(-u) := by clear * - tc;omega
  have f35 : 0 <= 2+ht := by clear * - hl;omega
  have f36 : (0 <= (-1)+(-4)*(u/4)+u \/ 0 <= 1+ht) := by clear * - h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f37 : (0 <= 3+(-g) \/ (0 <= (-5)+g \/ (0 <= (-u) \/ (0 <= (4)*(u/4)+(-u) \/ (0 <= (-2)+(-4)*(u/4)+u \/ 0 <= ht))))) := by clear * - hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f38 : 0 <= M+i := by clear * - mr;omega
  have f39 : (0 <= (-g) \/ (0 <= 2+(-r) \/ (0 <= (-e) \/ (0 <= (-2)+e \/ (0 <= (-1)+a \/ (0 <= (-1)+(-a) \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ 0 <= (-3)+M)))))))) := by clear * - mt;first | omega | (by_contra! tmp;have a0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f40 : (0 <= (-1)+(-e) \/ (0 <= (-1)+e \/ (0 <= (-1)+(-i) \/ (0 <= (-1)+i \/ (0 <= 1+(-a) \/ (0 <= (-3)+a \/ 0 <= (-2)+M)))))) := by clear * - me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f41 : 0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w := by clear * - bad ge;omega
  have f42:=_c 2 (-3) r rfl
  have f43:=_c 1 (-2) ((r-e)/2) rfl
  have f44:=_c 1 (-2) (g/4) rfl
  have f45:=_b (g/8)
  have f46:=_c 1 (-2) (a/2) rfl
  have f47:=_b (u/2)
  have f48:=_c 2 (-3) k rfl
  have f49:=_a (a/2)
  have f50:=_c 6 (-7) w rfl
  have f51:=_b i
  have f52:=_c 3 (-4) k rfl
  have f53:=_b (u/4)
  have f54:=_c (-2) 1 ((e-u)/4) rfl
  have f55 : (0 <= (-2)+(-(a/2))+(2)*(u/4)+(-g)+r \/ 0 <= 1+(a/2)+(-2)*(u/4)+g+(-r)) := by clear * - ;omega
  have f56 : (0 <= (-1)+(-((e-u)/4))+(-(u/4)) \/ 0 <= ((e-u)/4)+(u/4)) := by clear * - ;omega
  have f57:=_c 2 (-3) (g/4) rfl
  have f58:=_c 3 (-4) (u/4) rfl
  have f59:=_c 15 (-16) w rfl
  have f60:=_c 16 (-17) w rfl
  have f61:=_c 12 (-13) g rfl
  have f62:=_c 1 (-2) (g/8) rfl
  have f63:=_c 4 (-5) k rfl
  have f64:=_c 2 (-3) (u/2) rfl
  have f65:=_a D
  have f66:=_c 6 (-7) u rfl
  have f67:=_b v
  have f68:=_b a
  have f69:=_c 3 (-4) ((r-e)/2) rfl
  exact certf2fc0L (f 11 (f 5 (f 2 (f 1 (j (a/2)) (j D)) (f 3 (j (g/4)) (f 4 (j M) (j (g/8))))) (f 8 (f 6 (j ((r-e)/2)) (f 7 (j ((e-u)/4)) (j (u/4)))) (f 9 (j (u/2)) (f 10 (j a) (j b))))) (f 16 (f 13 (f 12 (j e) (j g)) (f 14 (j ht) (f 15 (j i) (j k)))) (f 19 (f 17 (j r) (f 18 (j tw) (j u))) (f 20 (j v) (f 21 (j w) (j z)))))) (_zz8 (_zz8 f0 f1 f2 f3 f4 f5 f6 f7) (_zz8 f8 f9 f10 f11 f12 f13 f14 ⟨f15,f16⟩) (_zz8 f17 f18 f19 f20 f21 f22 f23 ⟨f24,f25⟩) (_zz8 f26 f27 f28 f29 f30 f31 f32 ⟨f33,f34⟩) (_zz8 f35 f36 f37 f38 f39 f40 f41 f42) (_zz8 f43 f44 f45 f46 f47 f48 f49 ⟨f50,f51⟩) (_zz8 f52 f53 f54 f55 f56 f57 f58 ⟨f59,f60⟩) (_zz8 f61 f62 f63 f64 f65 f66 f67 ⟨f68,f69⟩))
end ProximityPrize.SubmissionBinaryLower.T60
