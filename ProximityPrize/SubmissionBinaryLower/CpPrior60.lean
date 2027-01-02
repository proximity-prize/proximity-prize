import ProximityPrize.SubmissionBinaryLower.CpSite60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open O5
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
local notation "deg" => jO
attribute [local irreducible] jF
private lemma nz₂(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
def aaj(c:Tag)(k l s a d o i b yy P R H T v:ℤ):Prop:=
 (c.zero=false->0<=6*k-4*l-2*s+a+11*d-4*o-a%2+28*i-6*b+3*P)/\
 (c.zero=true->0<=15*k-20*s+3*a+6*d+2*o-a%2+50*i-2*b /\
  ∃ extC:ℤ,(∀ f:Bool,0<=score f c.FL k l s a d o (a%2) i b yy v extC R H /\
    0<=ufZ f c.FL k l s a d (a%2) i b yy v H R T) /\
    (c.FL≠.quotient->0<=uey false c.FL k l s a d o (a%2) i b yy R H v 0))
lemma al9{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(m:D.gj 1≠0)(y:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (o:q^2=(D.gj 2*D.gj 1).derivative)(z:r^2=(D.gj 1*D.gj 0).derivative)
  (e:R≠0)(g:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (a:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L){c:Tag}{v l:G}(h:Pass A r c v l):
  aaj c (ord x (ext (PE p q r))-4*PA D x)
   (-ord x (ext (Uy s q r))) (max 0 (-ord x (ext (A.ag5 B))))
   (ord x (ext (ji (D.gj 2)))) (ord x (ext B.next)) (ord x (ext A.lU.next))
   (Fb D x) (TN D x) (ord x (ext (ji A.lU.den)))
   (ord x (ext A.P)) (ord x (ext R)) (PA D x) (ord x (ext T)) (ord x v):=by
 have b:=O5.site A B p0 m y r p2 o z e g Φn norm width cap a x
 constructor
 ·intro t
  exact b.1 (fun hz=>Bool.false_ne_true (t.symm.trans (h.abl.mpr hz)))
 intro t
 have hz:=h.abl.mp t
 obtain⟨u,un,hd,_⟩:=A.u1t B hz
 have d:ord x (ext (ji B.den))=ord x (ext (ji A.lU.den)):=by
  rw[hd,map_mul,map_mul,sC x ((_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr un)))
   ((_root_.map_ne_zero ext).mpr (nz₂ _ A.lU.abU)),uiZ,zero_add]
 obtain⟨w₀,_,w₁⟩:=b.2 hz
 rw[d] at w₁
 obtain⟨J,W,j,w,sit⟩:=ahE (h.Sp x) t
 refine⟨w₀,_,fun f=>(w₁ f _ _ J W j w sit).1,?_⟩
 intro n
 exact(w₁ true _ _ J W j w sit).2 false 0 (fun h=>False.elim (n h))
