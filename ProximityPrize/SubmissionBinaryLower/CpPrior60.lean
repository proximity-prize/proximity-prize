import ProximityPrize.SubmissionBinaryLower.CpSite60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem nz₂ (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
def Prior (c:Tag) (k l s a d o i b yy P R H T v:ℤ):Prop:=
 (c.zero=false→0≤6*k-4*l-2*s+a+11*d-4*o-a%2+28*i-6*b+3*P)∧
 (c.zero=true→0≤15*k-20*s+3*a+6*d+2*o-a%2+50*i-2*b ∧
  ∃ extC:ℤ,(∀ f:Bool,0≤score f c.route k l s a d o (a%2) i b yy v extC R H ∧
    0≤bonus43 f c.route k l s a d (a%2) i b yy v H R T) ∧
    (c.route≠.quotient→0≤extra53 false c.route k l s a d o (a%2) i b yy R H v 0))
theorem prior {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
  Prior c (ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)
   (-ord x (ext (nativeShiftedQuotient s q r))) (max 0 (-ord x (ext (A.secondPhi B))))
   (ord x (ext (planeMap (D.gj 2)))) (ord x (ext B.next)) (ord x (ext A.layer.next))
   (squarePolarAllowance D x) (orderOneCredit D x) (ord x (ext (planeMap A.layer.den)))
   (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v):=by
 have base:=Companion32.site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x
 constructor
 ·intro t
  exact base.1 (fun hz=>Bool.false_ne_true (t.symm.trans (h.same.mpr hz)))
 intro t
 have hz:=h.same.mp t
 obtain ⟨u,un,hd,_⟩:=A.cross_zero_proportional B hz
 have ordB:ord x (ext (planeMap B.den))=ord x (ext (planeMap A.layer.den)):=by
  rw[hd,map_mul,map_mul,ord_mul x ((_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr un)))
   ((_root_.map_ne_zero ext).mpr (nz₂ _ A.layer.den_ne)),extended_constant_order,zero_add]
 obtain ⟨w₀,_,w₁⟩:=base.2 hz
 rw[ordB] at w₁
 obtain ⟨J,W,j,w,sit⟩:=loc_old (h.atSite x) t
 refine ⟨w₀,_,fun f=>(w₁ f _ _ J W j w sit).1,?_⟩
 intro nt
 exact (w₁ true _ _ J W j w sit).2 false 0 (fun h=>False.elim (nt h))
