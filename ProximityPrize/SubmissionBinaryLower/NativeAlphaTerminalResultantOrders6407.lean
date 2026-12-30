import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSlopeOrders6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP ujA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (x:K[X]) (h:x≠0):KT x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
theorem Ym.AFC.resultant_order {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:A.AFC B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L):
  ord x (ext (KT D.APd))=11*ord x (ext (KT LY))+
   ord x (ext (KT (D.gj 2)))+ord x (ext (KT (ACN (C A.eta) B.num B.den)))+
   4*ord x (ext data.S):=by
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 let gamma:=ext (KT (C A.gamma))
 let a:=ext (KT (D.gj 2))
 let M:=ext (KT LY)
 let source:=ext (KT (ACN (C A.eta) B.num B.den))
 let S:=ext data.S
 have D1v:=en _ (nz _ (C_ne_zero.mpr A.AoP))
 have an:=en _ (nz _ D.ucc)
 have mn:=en _ (nz LY (fun z=>by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega))
 have yn:source≠0:=en _ (nz _ (uic B.coprime).ne_zero)
 have sn:=en _ data.S_ne
 have ga:ord x gamma=0:=uiZ x _
 have res:ext (KT D.APd)=gamma^4*M^11*a*source*S^4:=by
  simpa only [gamma,a,M,source,S,map_mul,map_pow] using congrArg ext (data.resultant p2 q2 r2)
 have v:=congrArg (ord x) res
 rw[Tp x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 D1v) (pow_ne_zero 11 mn)) an) yn)
   (pow_ne_zero 4 sn),
  Tp x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 D1v) (pow_ne_zero 11 mn)) an) yn,
  Tp x (mul_ne_zero (pow_ne_zero 4 D1v) (pow_ne_zero 11 mn)) an,
  Tp x (pow_ne_zero 4 D1v) (pow_ne_zero 11 mn),Vj x D1v,Vj x mn,
  Vj x sn,ga] at v
 simpa only [Nat.cast_ofNat,mul_zero,zero_add] using v
theorem HCk {D:Mt} (i:I) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  ((Mt.u05 (D.k i):ℕ):ℤ)<=ord x (ext (KT D.APd)):=by
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (le_rootMultiplicity_iff D.CLi).mpr (D.Jqo i)
theorem S2M {D:Mt} (i:I) (three:D.k i=3)
  (ADn:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  ord x (ext (KT (D.gj 2)))=1:=by
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (u2c i three ADn).2.2.2
theorem S2O {D:Mt} (i:I) (three:D.k i=3)
  (bn:D.gj 1≠0) (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  2<=ord x (ext (KT (D.gj 1)))-1:=by
 have h:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 rw[three] at h
 have e:3<=ord x (ext (KT (D.gj 1))):=by
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast h
 linarith only[e]
theorem M5g {D:Mt} (i:I) (two:D.k i=2) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  if EGB D i then 1<=ord x (ext (KT (D.gj 2)))
  else ord x (ext (KT (D.gj 2)))=0:=by
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
 unfold EGB
 rw[two]
 by_cases h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0
 .rw[if_pos ⟨rfl,h⟩]
  exact_mod_cast (rootMultiplicity_pos D.ucc).mpr h
 .rw[if_neg (fun e=>h e.2),rootMultiplicity_eq_zero h,Nat.cast_zero]
