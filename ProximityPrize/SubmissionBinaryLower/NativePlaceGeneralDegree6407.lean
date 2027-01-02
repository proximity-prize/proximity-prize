import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareSize6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY lY.kA
open uu7 Hv Fl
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
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun e=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
private lemma gG3:jF≠0:=fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega
private lemma Mn:ji jF≠0:=nz _ gG3
lemma eiQ{D:kA}(q:K[X])
  (a:q^2=(D.gj 2*D.gj 1).derivative):
  (ji q)^2=ji (C (jF.coeff 1))*St D+
   ji jF*(Hj (St D))^2:=by
 have e:ji (D.gj 2*D.gj 1)=ji jF*St D:=by
  unfold St
  calc
   _=(ji (D.gj 2*D.gj 1)/ji jF)*ji jF:=
    (div_mul_cancel₀ _ Mn).symm
   _=_:=mul_comm _ _
 rw[<-map_pow,a,<-ufU,e,TA,
  ufU,ue4.1]
 rfl
lemma di8{D:kA}(c:D.gj 1≠0):
  jO (St D)<=2*((D.W_F:ℤ)-5242874)-2:=by
 have a:=D.uh3 1
 have b:=D.uh3 2
 have d:=D.hWF_lo
 change (D.gj 1).natDegree<=D.W_F+1-3145725 at a
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at b
 change 5242875<=D.W_F+1 at d
 unfold St
 rw[ufz (nz _ (mul_ne_zero D.GV c)) Mn,
  spatialDegree_algebraMap,spatialDegree_algebraMap,UZ,natDegree_mul D.GV c]
 omega
lemma utm{D:kA}(l:D.gj 1≠0)
  (q:K[X])(v:q≠0)(t:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (h:Hj (St D)≠0):
  (q.natDegree:ℤ)=1048576+jO (Hj (St D)):=by
 let a:=D.gj 2
 let b:=D.gj 1
 let f:=St D
 let O:=Hj f
 let d:=ji (C (jF.coeff 1))
 have m:f≠0:=div_ne_zero (nz _ (mul_ne_zero D.GV l)) Mn
 have n:d≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have s:jO d=0:=by dsimp only[d];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 let c:=(ugY D).map BinaryIRSProfile.domain
 have r (x:K)(hx:x∈c):(a*b).eval x=0:=by
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  unfold b
  rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
 have p (x:K)(hx:x∈c):jF.eval x=0:=by
  obtain⟨i,_,rfl⟩:=Finset.mem_map.mp hx
  exact ujw i
 have g:=fpN (a*b) jF gG3 O h rfl c r p
 simp only[c,Finset.card_map,uk0,UZ] at g
 change (((D.n2+D.n3):ℕ):ℤ)<=2097152+jO O at g
 have j:=D.asJ
 change D.n0+D.n1+D.n2+D.n3=2097152 at j
 change D.W_F+1-5242875+2*(D.n0+D.n1)<537681 at width
 have w:=D.hWF_lo
 change 5242875<=D.W_F+1 at w
 have o:jO f<=2*((D.W_F:ℤ)-5242874)-2:=di8 l
 have k:jO (d*f)< jO (ji jF*O^2):=by
  rw[EU n m,s,zero_add,EU Mn (pow_ne_zero _ h),
   spatialDegree_algebraMap,UZ,El h]
  change jO f<2097152+2*jO O
  omega
 have e:=(usV (mul_ne_zero n m) (mul_ne_zero Mn (pow_ne_zero _ h)) k).2
 change jO (d*f+ji jF*O^2)=_ at e
 have u:(ji q)^2=d*f+ji jF*O^2:=eiQ q t
 rw[<-u,El (nz _ v),spatialDegree_algebraMap,
  EU Mn (pow_ne_zero _ h),El h,spatialDegree_algebraMap,UZ] at e
 change (2:ℤ)*(q.natDegree:ℤ)=2097152+2*jO O at e
 change (q.natDegree:ℤ)=1048576+jO O
 omega
lemma ujh{F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (v:FractionRing F[X])(d:rationalDerivative v≠0):
  jO (rationalDerivative v)<=jO v-1:=by
 obtain⟨p,q,qn,eq⟩:=IsFractionRing.div_surjective F[X] v
 have c:=nonZeroDivisors.ne_zero qn
 have b (P:F[X])(pn:P≠0):algebraMap F[X] (FractionRing F[X]) P≠0:=
  fun z=>pn ((IsFractionRing.injective F[X] (FractionRing F[X])) (by simpa using z))
 rw[<-eq,uv8 _ _ (b _ c)] at d
 have e:(p*q).derivative≠0:=fun z=>d (by rw[z,map_zero,zero_div])
 have pn:p≠0:=fun z=>e (by rw[z,zero_mul,derivative_zero])
 have a:(p*q).natDegree≠0:=fun z=>e (derivative_of_natDegree_zero z)
 have h:=natDegree_derivative_lt a
 rw[natDegree_mul pn c] at h
 rw[<-eq,uv8 _ _ (b _ c),ufz (b _ e) (pow_ne_zero _ (b _ c)),
  El (b _ c),ufz (b _ pn) (b _ c),spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap]
 omega
lemma l4y{D:kA}(w:D.gj 1≠0)
  (q:K[X])(H:q^2=(D.gj 2*D.gj 1).derivative)
  (s:umN D q≠0):
  jO (umN D q)<=
   (D.W_F:ℤ)-5242874+jO (Hj (St D)):=by
 let f:=St D
 let O:=Hj f
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let e:=ji (C (jF.coeff 1))
 have y:f≠0:=div_ne_zero (nz _ (mul_ne_zero D.GV w)) Mn
 have m:O≠0:=fun z=>s (by
  change rationalDerivative (ji q*O)=0
  rw[z,mul_zero,umm])
 have x:rationalDerivative f=O^2:=rfl
 have u:=ujh f (x.symm ▸ pow_ne_zero _ m)
 rw[x,El m] at u
 have F:jO f<=2*t-2:=di8 w
 obtain⟨c₀,c₁,ν,c₀n,loc,_,_,_,cd,_,_,_⟩:=cbA
 let b:K[X]:=C c₀*X+C c₁*X^2
 let a:=ji q+(ji ν)^2*O
 let U:=umN D q
 have v:ji q*O=a*O+(ji ν*O)^2:=by
  unfold a
  linear_combination -((ji ν)^2*O^2)*CharTwo.two_eq_zero (R:=E)
 have p:U=rationalDerivative (a*O):=by
  unfold U umN
  change rationalDerivative (ji q*O)=_
  rw[v,ufR,uhJ,add_zero]
 have d:a*O≠0:=fun z=>s (by change U=0;rw[p,z,umm])
 have c:=left_ne_zero_of_mul d
 have n:a^2=e*f+ji b*O^2:=by
  unfold a
  rw[add_pow_char _ _ 2,mul_pow,<-pow_mul,eiQ q H]
  change e*f+ji jF*O^2+(ji ν)^4*O^2=_
  rw[loc,<-show C c₀*X+C c₁*X^2=b from rfl,map_add,map_pow]
  linear_combination ((ji ν)^4*O^2)*CharTwo.two_eq_zero (R:=E)
 have j:e≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have g:jO e=0:=by dsimp only[e];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have k:b.natDegree<=2:=by
  unfold b
  apply(natDegree_add_le _ _).trans
  have o:=natDegree_C_mul_X_pow_le c₀ 1
  rw[pow_one] at o
  exact max_le (o.trans (by decide)) (natDegree_C_mul_X_pow_le c₁ 2)
 have A:jO a<=t:=by
  have l:=congrArg jO n
  rw[El c] at l
  by_cases z:b=0
  ·rw[z,map_zero,zero_mul,add_zero,EU j y,g,zero_add] at l
   omega
  ·have h:=ukm (n ▸ pow_ne_zero 2 c)
   rw[EU j y,g,zero_add,
    EU (nz _ z) (pow_ne_zero _ m),spatialDegree_algebraMap,El m] at h
   have B:max (jO f) ((b.natDegree:ℤ)+2*jO O)<=2*t:=
    max_le (by omega) (by omega)
   have G:=h.trans B
   omega
 have r:=ujh (a*O) (p ▸ s)
 rw[<-p,EU c m] at r
 change jO U<=t+jO O
 omega
lemma l4z{D:kA}(S:pX D)
  (p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (e:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (c:umN D q≠0)(a:R≠0):
  2*jO R+jO (umN D q)<=
   jO (((ji p)^2+ji q*ji r)/(ji jF)^2)-1:=by
 let k:=((ji p)^2+ji q*ji r)/(ji jF)^2
 have d:rationalDerivative k=umN D q*R^2:=
  (u4w S p q r p2 e f R T norm).2.2
 have b:=ujh k (d.symm ▸ mul_ne_zero c (pow_ne_zero _ a))
 rw[d,EU c (pow_ne_zero _ a),El a] at b
 change _<=jO k-1
 omega
