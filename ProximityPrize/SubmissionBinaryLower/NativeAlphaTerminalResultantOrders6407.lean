import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSlopeOrders6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv ujA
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
private lemma nz(x:K[X])(h:x≠0):ji x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
lemma CQ.OR.bXl{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}{A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}{r:K[X]}
  (data:A.OR B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (m:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L):
  ord x (ext (ji D.ResY))=11*ord x (ext (ji jF))+
   ord x (ext (ji (D.gj 2)))+ord x (ext (ji (Kr (C A.eta) B.num B.den)))+
   4*ord x (ext data.S):=by
 have d (u:E)(hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 let gamma:=ext (ji (C A.gamma))
 let a:=ext (ji (D.gj 2))
 let M:=ext (ji jF)
 let c:=ext (ji (Kr (C A.eta) B.num B.den))
 let S:=ext data.S
 have b:=d _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have f:=d _ (nz _ D.GV)
 have e:=d _ (nz jF (fun z=>by
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega))
 have k:c≠0:=d _ (nz _ (uic B.coprime).ne_zero)
 have j:=d _ data.aL9
 have l:ord x gamma=0:=uiZ x _
 have g:ext (ji D.ResY)=gamma^4*M^11*a*c*S^4:=by
  simpa only[gamma,a,M,c,S,map_mul,map_pow] using congrArg ext (data.resultant p2 m n)
 have v:=congrArg (ord x) g
 rw[sC x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 11 e)) f) k)
   (pow_ne_zero 4 j),
  sC x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 11 e)) f) k,
  sC x (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 11 e)) f,
  sC x (pow_ne_zero 4 b) (pow_ne_zero 11 e),tI x b,tI x e,
  tI x j,l] at v
 simpa only[Nat.cast_ofNat,mul_zero,zero_add] using v
lemma drD{D:kA}(i:I)(x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  ((kA.u05 (D.k i):ℕ):ℤ)<=ord x (ext (ji D.ResY)):=by
 rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (le_rootMultiplicity_iff D.aQX).mpr (D.fuQ i)
lemma mLm{D:kA}(i:I)(b:D.k i=3)
  (a:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  ord x (ext (ji (D.gj 2)))=1:=by
 rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (u2c i b a).2.2.2
lemma mLo{D:kA}(i:I)(a:D.k i=3)
  (b:D.gj 1≠0)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  2<=ord x (ext (ji (D.gj 1)))-1:=by
 have h:=(le_rootMultiplicity_iff b).mpr (ul2 (D:=D) i)
 rw[a] at h
 have e:3<=ord x (ext (ji (D.gj 1))):=by
  rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast h
 linarith only[e]
lemma hSS{D:kA}(i:I)(a:D.k i=2)(x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  if bE6 D i then 1<=ord x (ext (ji (D.gj 2)))
  else ord x (ext (ji (D.gj 2)))=0:=by
 rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
 unfold bE6
 rw[a]
 by_cases h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0
 ·rw[if_pos ⟨rfl,h⟩]
  exact_mod_cast (rootMultiplicity_pos D.GV).mpr h
 ·rw[if_neg (fun e=>h e.2),rootMultiplicity_eq_zero h,Nat.cast_zero]
