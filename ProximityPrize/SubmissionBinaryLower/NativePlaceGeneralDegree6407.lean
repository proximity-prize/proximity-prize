import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareSize6407
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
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
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun e=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
private theorem M_ne:Ndom≠0:=fun z=> by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
private theorem Mn:planeMap Ndom≠0:=nz _ M_ne
theorem uAit {D:ubN} (q:K[X])
  (q2:q^2=(D.gj 2*D.gj 1).derivative):
  (planeMap q)^2=planeMap (C (Ndom.coeff 1))*udN D+
   planeMap Ndom*(rationalOdd (udN D))^2:=by
 have e:planeMap (D.gj 2*D.gj 1)=planeMap Ndom*udN D:=by
  unfold udN
  calc
   _=(planeMap (D.gj 2*D.gj 1)/planeMap Ndom)*planeMap Ndom:=
    (div_mul_cancel₀ _ Mn).symm
   _=_:=mul_comm _ _
 rw[<-map_pow,q2,<-ufU,e,ugO,
  ufU,ue4.1]
 rfl
theorem uAGe {D:ubN} (bn:D.gj 1≠0):
  spatialDegree (udN D)<=2*((D.W_F:ℤ)-5242874)-2:=by
 have h₁:=D.uh3 1
 have h₂:=D.uh3 2
 have wf:=D.hWF_lo
 change (D.gj 1).natDegree<= D.W_F+1-3145725 at h₁
 change (D.gj 2).natDegree<= D.W_F+1-5242875 at h₂
 change 5242875<= D.W_F+1 at wf
 unfold udN
 rw[ufz (nz _ (mul_ne_zero D.ucc bn)) Mn,
  spatialDegree_algebraMap,spatialDegree_algebraMap,udu,natDegree_mul D.ucc bn]
 omega
theorem utm {D:ubN} (bn:D.gj 1≠0)
  (q:K[X]) (qn:q≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
  (On:rationalOdd (udN D)≠0):
  (q.natDegree:ℤ)=1048576+spatialDegree (rationalOdd (udN D)):=by
 let a:=D.gj 2
 let b:=D.gj 1
 let f:=udN D
 let O:=rationalOdd f
 let lam:=planeMap (C (Ndom.coeff 1))
 have fn:f≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have ld:spatialDegree lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 let high:=(ugY D).map BinaryIRSProfile.domain
 have hP (x:K) (hx:x∈high):(a*b).eval x=0:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  unfold b
  rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
 have hM (x:K) (hx:x∈high):Ndom.eval x=0:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
  exact ujw i
 have lower:=uAcv (a*b) Ndom M_ne O On rfl high hP hM
 simp only[high,Finset.card_map,uk0,udu] at lower
 change (((D.n2+D.n3):ℕ):ℤ)<=2097152+spatialDegree O at lower
 have part:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at part
 change D.W_F+1-5242875+2*(D.n0+D.n1)<527182 at width
 have wf:=D.hWF_lo
 change 5242875<= D.W_F+1 at wf
 have bdd:spatialDegree f<=2*((D.W_F:ℤ)-5242874)-2:=uAGe bn
 have dom:spatialDegree (lam*f)< spatialDegree (planeMap Ndom*O^2):=by
  rw[uc8 ln fn,ld,zero_add,uc8 Mn (pow_ne_zero _ On),
   spatialDegree_algebraMap,udu,udA On]
  change spatialDegree f<2097152+2*spatialDegree O
  omega
 have e:=(usV (mul_ne_zero ln fn) (mul_ne_zero Mn (pow_ne_zero _ On)) dom).2
 change spatialDegree (lam*f+planeMap Ndom*O^2)=_ at e
 have qe:(planeMap q)^2=lam*f+planeMap Ndom*O^2:=uAit q q2
 rw[<-qe,udA (nz _ qn),spatialDegree_algebraMap,
  uc8 Mn (pow_ne_zero _ On),udA On,spatialDegree_algebraMap,udu] at e
 change (2:ℤ)*(q.natDegree:ℤ)=2097152+2*spatialDegree O at e
 change (q.natDegree:ℤ)=1048576+spatialDegree O
 omega
theorem ujh {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (v:FractionRing F[X]) (d:rationalDerivative v≠0):
  spatialDegree (rationalDerivative v)<= spatialDegree v-1:=by
 obtain ⟨p,q,qn,eq⟩:=IsFractionRing.div_surjective F[X] v
 have qN:=nonZeroDivisors.ne_zero qn
 have nn (P:F[X]) (pn:P≠0):algebraMap F[X] (FractionRing F[X]) P≠0:=
  fun z=> pn ((IsFractionRing.injective F[X] (FractionRing F[X])) (by simpa using z))
 rw[<-eq,uv8 _ _ (nn _ qN)] at d
 have dn:(p*q).derivative≠0:=fun z=> d (by rw[z,map_zero,zero_div])
 have pn:p≠0:=fun z=> dn (by rw[z,zero_mul,derivative_zero])
 have nonzeroDegree:(p*q).natDegree≠0:=fun z=> dn (derivative_of_natDegree_zero z)
 have h:=natDegree_derivative_lt nonzeroDegree
 rw[natDegree_mul pn qN] at h
 rw[<-eq,uv8 _ _ (nn _ qN),ufz (nn _ dn) (pow_ne_zero _ (nn _ qN)),
  udA (nn _ qN),ufz (nn _ pn) (nn _ qN),spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap]
 omega
theorem uCZ2 {D:ubN} (bn:D.gj 1≠0)
  (q:K[X]) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (dn:umN D q≠0):
  spatialDegree (umN D q)<=
   (D.W_F:ℤ)-5242874+spatialDegree (rationalOdd (udN D)):=by
 let f:=udN D
 let O:=rationalOdd f
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let lam:=planeMap (C (Ndom.coeff 1))
 have fn:f≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 have On:O≠0:=fun z=> dn (by
  change rationalDerivative (planeMap q*O)=0
  rw[z,mul_zero,umm])
 have fd:rationalDerivative f=O^2:=rfl
 have dΦ:=ujh f (fd.symm ▸ pow_ne_zero _ On)
 rw[fd,udA On] at dΦ
 have F:spatialDegree f<=2*t-2:=uAGe bn
 obtain ⟨c₀,c₁,ν,c₀n,loc,_,_,_,cd,_,_,_⟩:=Ndom_decomp
 let tail:K[X]:=C c₀*X+C c₁*X^2
 let q₀:=planeMap q+(planeMap ν)^2*O
 let U:=umN D q
 have raw:planeMap q*O=q₀*O+(planeMap ν*O)^2:=by
  unfold q₀
  linear_combination -((planeMap ν)^2*O^2)*CharTwo.two_eq_zero (R:=E)
 have UD:U=rationalDerivative (q₀*O):=by
  unfold U umN
  change rationalDerivative (planeMap q*O)=_
  rw[raw,ufR,uhJ,add_zero]
 have productN:q₀*O≠0:=fun z=> dn (by change U=0;rw[UD,z,umm])
 have q₀n:=left_ne_zero_of_mul productN
 have qsq:q₀^2=lam*f+planeMap tail*O^2:=by
  unfold q₀
  rw[add_pow_char _ _ 2,mul_pow,<-pow_mul,uAit q q2]
  change lam*f+planeMap Ndom*O^2+(planeMap ν)^4*O^2=_
  rw[loc,<-show C c₀*X+C c₁*X^2=tail from rfl,map_add,map_pow]
  linear_combination ((planeMap ν)^4*O^2)*CharTwo.two_eq_zero (R:=E)
 have lamN:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have dlam:spatialDegree lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have tailDegree:tail.natDegree<=2:=by
  unfold tail
  apply (natDegree_add_le _ _).trans
  have o:=natDegree_C_mul_X_pow_le c₀ 1
  rw[pow_one] at o
  exact max_le (o.trans (by decide)) (natDegree_C_mul_X_pow_le c₁ 2)
 have qlim:spatialDegree q₀<= t:=by
  have l:=congrArg spatialDegree qsq
  rw[udA q₀n] at l
  by_cases z:tail=0
  ·rw[z,map_zero,zero_mul,add_zero,uc8 lamN fn,dlam,zero_add] at l
   omega
  ·have h:=ukm (qsq ▸ pow_ne_zero 2 q₀n)
   rw[uc8 lamN fn,dlam,zero_add,
    uc8 (nz _ z) (pow_ne_zero _ On),spatialDegree_algebraMap,udA On] at h
   have h':max (spatialDegree f) ((tail.natDegree:ℤ)+2*spatialDegree O)<=2*t:=
    max_le (by omega) (by omega)
   have h'':=h.trans h'
   omega
 have cap:=ujh (q₀*O) (UD ▸ dn)
 rw[<-UD,uc8 q₀n On] at cap
 change spatialDegree U<= t+spatialDegree O
 omega
theorem uCZ3 {D:ubN} (S:ubh D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (dn:umN D q≠0) (Rn:R≠0):
  2*spatialDegree R+spatialDegree (umN D q)<=
   spatialDegree (((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2)-1:=by
 let k:=((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
 have eq:rationalDerivative k=umN D q*R^2:=
  (u4w S p q r p2 q2 r2 R T norm).2.2
 have cap:=ujh k (eq.symm ▸ mul_ne_zero dn (pow_ne_zero _ Rn))
 rw[eq,uc8 dn (pow_ne_zero _ Rn),udA Rn] at cap
 change _<= spatialDegree k-1
 omega
