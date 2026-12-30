import ProximityPrize.SubmissionBinaryLower.CpSite60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => Ou
local notation "deg" => Mb
attribute [local irreducible] LY
private theorem B9Y (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
def AHb (c:Tag) (k l s a d o i b yy P R H T v:ℤ):Prop:=
 (c.zero=false->0<=6*k-4*l-2*s+a+11*d-4*o-a%2+28*i-6*b+3*P)/\
 (c.zero=true->0<=15*k-20*s+3*a+6*d+2*o-a%2+50*i-2*b/\
  ∃ extC:ℤ,(∀ f:Bool,0<=score f c.kM k l s a d o (a%2) i b yy v extC R H/\
    0<=ufZ f c.kM k l s a d (a%2) i b yy v H R T)/\
    (c.kM≠.quotient->0<=uey false c.kM k l s a d o (a%2) i b yy R H v 0))
theorem AAo {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
  AHb c (ord x (ext (udG p q r))-4*udQ D x)
   (-ord x (ext (ud5 s q r))) (max 0 (-ord x (ext (A.Akq B))))
   (ord x (ext (KT (D.gj 2)))) (ord x (ext B.next)) (ord x (ext A.Ow.next))
   (oM D x) (uem D x) (ord x (ext (KT A.Ow.den)))
   (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v):=by
 have base:=ucs.site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x
 constructor
 .intro t
  exact base.1 (fun hz=>Bool.false_ne_true (t.symm.trans (h.oY.mpr hz)))
 intro t
 have hz:=h.oY.mp t
 obtain ⟨u,un,hd,_⟩:=A.u1t B hz
 have BwZ:ord x (ext (KT B.den))=ord x (ext (KT A.Ow.den)):=by
  rw[hd,map_mul,map_mul,Tp x ((_root_.map_ne_zero ext).mpr (B9Y _ (C_ne_zero.mpr un)))
   ((_root_.map_ne_zero ext).mpr (B9Y _ A.Ow.ASI)),uiZ,zero_add]
 obtain ⟨AQi,_,AzK⟩:=base.2 hz
 rw[BwZ] at AzK
 obtain ⟨J,W,j,w,sit⟩:=Amr (h.AGx x) t
 refine ⟨AQi,_,fun f=>(AzK f _ _ J W j w sit).1,?_⟩
 intro nt
 exact (AzK true _ _ J W j w sit).2 false 0 (fun h=>False.elim (nt h))
