import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareSize6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.Mt
open uu7 ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun e=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
private theorem K3:LY≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
private theorem Mn:KT LY≠0:=nz _ K3
theorem IEc {D:Mt} (q:K[X])
  (q2:q^2=(D.gj 2*D.gj 1).derivative):
  (KT q)^2=KT (C (LY.coeff 1))*udN D+
   KT LY*(ABB (udN D))^2:=by
 have e:KT (D.gj 2*D.gj 1)=KT LY*udN D:=by
  unfold udN
  calc
   _=(KT (D.gj 2*D.gj 1)/KT LY)*KT LY:=
    (div_mul_cancel₀ _ Mn).symm
   _=_:=mul_comm _ _
 rw[<-map_pow,q2,<-ufU,e,ugO,
  ufU,ue4.1]
 rfl
theorem G3J {D:Mt} (bn:D.gj 1≠0):
  Mb (udN D)<=2*((D.Mg:ℤ)-5242874)-2:=by
 have ACX:=D.uh3 1
 have AM1:=D.uh3 2
 have wf:=D.ARc
 change (D.gj 1).natDegree<=D.Mg+1-3145725 at ACX
 change (D.gj 2).natDegree<=D.Mg+1-5242875 at AM1
 change 5242875<=D.Mg+1 at wf
 unfold udN
 rw[ufz (nz _ (mul_ne_zero D.ucc bn)) Mn,
  AAJ,AAJ,udu,natDegree_mul D.ucc bn]
 omega
theorem utm {D:Mt} (bn:D.gj 1≠0)
  (q:K[X]) (qn:q≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (On:ABB (udN D)≠0):
  (q.natDegree:ℤ)=1048576+Mb (ABB (udN D)):=by
 let a:=D.gj 2
 let b:=D.gj 1
 let f:=udN D
 let O:=ABB f
 let lam:=KT (C (LY.coeff 1))
 have fn:f≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have ld:Mb lam=0:=by dsimp only[lam];rw[AAJ,natDegree_C,Nat.cast_zero]
 let high:=(ugY D).map BinaryIRSProfile.domain
 have hP (x:K) (hx:x∈high):(a*b).eval x=0:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  unfold b
  rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
 have hM (x:K) (hx:x∈high):LY.eval x=0:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
  exact ujw i
 have lower:=Jlk (a*b) LY K3 O On rfl high hP hM
 simp only[high,Finset.card_map,uk0,udu] at lower
 change (((D.n2+D.n3):ℕ):ℤ)<=2097152+Mb O at lower
 have part:=D.BMA
 change D.n0+D.n1+D.n2+D.n3=2097152 at part
 change D.Mg+1-5242875+2*(D.n0+D.n1)<531403 at width
 have wf:=D.ARc
 change 5242875<=D.Mg+1 at wf
 have Kj:Mb f<=2*((D.Mg:ℤ)-5242874)-2:=G3J bn
 have dom:Mb (lam*f)<Mb (KT LY*O^2):=by
  rw[uc8 ln fn,ld,zero_add,uc8 Mn (pow_ne_zero _ On),
   AAJ,udu,udA On]
  change Mb f<2097152+2*Mb O
  omega
 have e:=(usV (mul_ne_zero ln fn) (mul_ne_zero Mn (pow_ne_zero _ On)) dom).2
 change Mb (lam*f+KT LY*O^2)=_ at e
 have qe:(KT q)^2=lam*f+KT LY*O^2:=IEc q q2
 rw[<-qe,udA (nz _ qn),AAJ,
  uc8 Mn (pow_ne_zero _ On),udA On,AAJ,udu] at e
 change (2:ℤ)*(q.natDegree:ℤ)=2097152+2*Mb O at e
 change (q.natDegree:ℤ)=1048576+Mb O
 omega
theorem ujh {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (v:FractionRing F[X]) (d:Ou v≠0):
  Mb (Ou v)<=Mb v-1:=by
 obtain ⟨p,q,qn,eq⟩:=IsFractionRing.div_surjective F[X] v
 have qN:=nonZeroDivisors.ne_zero qn
 have nn (P:F[X]) (pn:P≠0):algebraMap F[X] (FractionRing F[X]) P≠0:=
  fun z=>pn ((IsFractionRing.injective F[X] (FractionRing F[X])) (by simpa using z))
 rw[<-eq,uv8 _ _ (nn _ qN)] at d
 have dn:(p*q).derivative≠0:=fun z=>d (by rw[z,map_zero,zero_div])
 have pn:p≠0:=fun z=>dn (by rw[z,zero_mul,derivative_zero])
 have K6:(p*q).natDegree≠0:=fun z=>dn (derivative_of_natDegree_zero z)
 have h:=natDegree_derivative_lt K6
 rw[natDegree_mul pn qN] at h
 rw[<-eq,uv8 _ _ (nn _ qN),ufz (nn _ dn) (pow_ne_zero _ (nn _ qN)),
  udA (nn _ qN),ufz (nn _ pn) (nn _ qN),AAJ,
  AAJ,AAJ]
 omega
theorem SRe {D:Mt} (bn:D.gj 1≠0)
  (q:K[X]) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (dn:umN D q≠0):
  Mb (umN D q)<=
   (D.Mg:ℤ)-5242874+Mb (ABB (udN D)):=by
 let f:=udN D
 let O:=ABB f
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let lam:=KT (C (LY.coeff 1))
 have fn:f≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 have On:O≠0:=fun z=>dn (by
  change Ou (KT q*O)=0
  rw[z,mul_zero,umm])
 have fd:Ou f=O^2:=rfl
 have K8:=ujh f (fd.symm ▸ pow_ne_zero _ On)
 rw[fd,udA On] at K8
 have F:Mb f<=2*t-2:=G3J bn
 obtain ⟨AF5,c₁,ν,c₀n,loc,_,_,_,cd,_,_,_⟩:=FDW
 let tail:K[X]:=C AF5*X+C c₁*X^2
 let q₀:=KT q+(KT ν)^2*O
 let U:=umN D q
 have raw:KT q*O=q₀*O+(KT ν*O)^2:=by
  unfold q₀
  linear_combination -((KT ν)^2*O^2)*CharTwo.two_eq_zero (R:=E)
 have UD:U=Ou (q₀*O):=by
  unfold U umN
  change Ou (KT q*O)=_
  rw[raw,ufR,uhJ,add_zero]
 have K7:q₀*O≠0:=fun z=>dn (by change U=0;rw[UD,z,umm])
 have K2:=left_ne_zero_of_mul K7
 have K5:q₀^2=lam*f+KT tail*O^2:=by
  unfold q₀
  rw[add_pow_char _ _ 2,mul_pow,<-pow_mul,IEc q q2]
  change lam*f+KT LY*O^2+(KT ν)^4*O^2=_
  rw[loc,<-show C AF5*X+C c₁*X^2=tail from rfl,map_add,map_pow]
  linear_combination ((KT ν)^4*O^2)*CharTwo.two_eq_zero (R:=E)
 have D8o:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have K4:Mb lam=0:=by dsimp only[lam];rw[AAJ,natDegree_C,Nat.cast_zero]
 have CLs:tail.natDegree<=2:=by
  unfold tail
  apply (natDegree_add_le _ _).trans
  have o:=natDegree_C_mul_X_pow_le AF5 1
  rw[pow_one] at o
  exact max_le (o.trans (by decide)) (natDegree_C_mul_X_pow_le c₁ 2)
 have K9:Mb q₀<=t:=by
  have l:=congrArg Mb K5
  rw[udA K2] at l
  by_cases z:tail=0
  .rw[z,map_zero,zero_mul,add_zero,uc8 D8o fn,K4,zero_add] at l
   omega
  .have h:=ukm (K5 ▸ pow_ne_zero 2 K2)
   rw[uc8 D8o fn,K4,zero_add,
    uc8 (nz _ z) (pow_ne_zero _ On),AAJ,udA On] at h
   have h':max (Mb f) ((tail.natDegree:ℤ)+2*Mb O)<=2*t:=
    max_le (by omega) (by omega)
   have h'':=h.trans h'
   omega
 have Kw:=ujh (q₀*O) (UD ▸ dn)
 rw[<-UD,uc8 K2 On] at Kw
 change Mb U<=t+Mb O
 omega
theorem SRf {D:Mt} (S:Ra D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (dn:umN D q≠0) (Rn:R≠0):
  2*Mb R+Mb (umN D q)<=
   Mb (((KT p)^2+KT q*KT r)/(KT LY)^2)-1:=by
 let k:=((KT p)^2+KT q*KT r)/(KT LY)^2
 have eq:Ou k=umN D q*R^2:=
  (u4w S p q r p2 q2 r2 R T norm).2.2
 have Kw:=ujh k (eq.symm ▸ mul_ne_zero dn (pow_ne_zero _ Rn))
 rw[eq,uc8 dn (pow_ne_zero _ Rn),udA Rn] at Kw
 change _<=Mb k-1
 omega
