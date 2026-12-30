import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareSize6407
set_option Elab.async false
set_option linter.all false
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
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun e=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
private lemma M_ne:Ndom≠0:=fun z=> by
 have h:=udu;rw[z,natDegree_zero] at h;omega
private lemma Mn:planeMap Ndom≠0:=nz _ M_ne
lemma uAit {D:ubN}(q:K[X])(a:q^2=(D.gj 2*D.gj 1).derivative):
  (planeMap q)^2=planeMap (C (Ndom.coeff 1))*udN D+
   planeMap Ndom*(rationalOdd (udN D))^2:=by
 have e:planeMap (D.gj 2*D.gj 1)=planeMap Ndom*udN D:=by
  unfold udN
  calc
   _=(planeMap (D.gj 2*D.gj 1)/planeMap Ndom)*planeMap Ndom:=
    (div_mul_cancel₀ _ Mn).symm
   _=_:=mul_comm _ _
 rw[<-map_pow,a,<-ufU,e,ugO,
  ufU,ue4.1]
 rfl
lemma uAGe {D:ubN}(a:D.gj 1≠0):
  spatialDegree (udN D)<=2*((D.W_F:ℤ)-5242874)-2:=by
 have b:=D.uh3 1;have c:=D.uh3 2;have d:=D.hWF_lo;change (D.gj 1).natDegree<= D.W_F+1-3145725 at b;change (D.gj 2).natDegree<= D.W_F+1-5242875 at c;change 5242875<= D.W_F+1 at d;unfold udN
 rw[ufz (nz _ (mul_ne_zero D.ucc a)) Mn,
  spatialDegree_algebraMap,spatialDegree_algebraMap,udu,natDegree_mul D.ucc a]
 omega
lemma utm {D:ubN}(h:D.gj 1≠0)(q:K[X])(s:q≠0)(p:q^2=(D.gj 2*D.gj 1).derivative)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(c:rationalOdd (udN D)≠0):
  (q.natDegree:ℤ)=1048576+spatialDegree (rationalOdd (udN D)):=by
 let a:=D.gj 2;let b:=D.gj 1;let f:=udN D;let O:=rationalOdd f;let lam:=planeMap (C (Ndom.coeff 1));have j:f≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc h)) Mn;have k:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1);have o:spatialDegree lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 let d:=(ugY D).map BinaryIRSProfile.domain
 have n (x:K) (hx:x∈d):(a*b).eval x=0:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx;unfold b;rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
 have m (x:K) (hx:x∈d):Ndom.eval x=0:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx;exact ujw i
 have g:=uAcv (a*b) Ndom M_ne O c rfl d n m;simp only[d,Finset.card_map,uk0,udu] at g;change (((D.n2+D.n3):ℕ):ℤ)<=2097152+spatialDegree O at g;have l:=D.n_sum_eq_N;change D.n0+D.n1+D.n2+D.n3=2097152 at l;change D.W_F+1-5242875+2*(D.n0+D.n1)<531402 at width;have t:=D.hWF_lo;change 5242875<= D.W_F+1 at t;have v:spatialDegree f<=2*((D.W_F:ℤ)-5242874)-2:=uAGe h
 have dom:spatialDegree (lam*f)< spatialDegree (planeMap Ndom*O^2):=by
  rw[uc8 k j,o,zero_add,uc8 Mn (pow_ne_zero _ c),
   spatialDegree_algebraMap,udu,udA c]
  change spatialDegree f<2097152+2*spatialDegree O;omega
 have e:=(usV (mul_ne_zero k j) (mul_ne_zero Mn (pow_ne_zero _ c)) dom).2;change spatialDegree (lam*f+planeMap Ndom*O^2)=_ at e;have r:(planeMap q)^2=lam*f+planeMap Ndom*O^2:=uAit q p
 rw[<-r,udA (nz _ s),spatialDegree_algebraMap,
  uc8 Mn (pow_ne_zero _ c),udA c,spatialDegree_algebraMap,udu] at e
 change (2:ℤ)*(q.natDegree:ℤ)=2097152+2*spatialDegree O at e;change (q.natDegree:ℤ)=1048576+spatialDegree O;omega
lemma ujh {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2](v:FractionRing F[X])(d:rationalDerivative v≠0):
  spatialDegree (rationalDerivative v)<= spatialDegree v-1:=by
 obtain ⟨p,q,qn,eq⟩:=IsFractionRing.div_surjective F[X] v;have b:=nonZeroDivisors.ne_zero qn
 have a (P:F[X]) (pn:P≠0):algebraMap F[X] (FractionRing F[X]) P≠0:=
  fun z=> pn ((IsFractionRing.injective F[X] (FractionRing F[X])) (by simpa using z))
 rw[<-eq,uv8 _ _ (a _ b)] at d;have c:(p*q).derivative≠0:=fun z=> d (by rw[z,map_zero,zero_div])
 have pn:p≠0:=fun z=> c (by rw[z,zero_mul,derivative_zero])
 have e:(p*q).natDegree≠0:=fun z=> c (derivative_of_natDegree_zero z)
 have h:=natDegree_derivative_lt e;rw[natDegree_mul pn b] at h
 rw[<-eq,uv8 _ _ (a _ b),ufz (a _ c) (pow_ne_zero _ (a _ b)),
  udA (a _ b),ufz (a _ pn) (a _ b),spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap]
 omega
lemma uCZ2 {D:ubN}(m:D.gj 1≠0)(q:K[X])(w:q^2=(D.gj 2*D.gj 1).derivative)(g:umN D q≠0):
  spatialDegree (umN D q)<=
   (D.W_F:ℤ)-5242874+spatialDegree (rationalOdd (udN D)):=by
 let f:=udN D;let O:=rationalOdd f;let t:ℤ:=(D.W_F:ℤ)-5242874;let lam:=planeMap (C (Ndom.coeff 1));have p:f≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc m)) Mn
 have c:O≠0:=fun z=> g (by
  change rationalDerivative (planeMap q*O)=0;rw[z,mul_zero,umm])
 have n:rationalDerivative f=O^2:=rfl;have s:=ujh f (n.symm ▸ pow_ne_zero _ c);rw[n,udA c] at s;have F:spatialDegree f<=2*t-2:=uAGe m;obtain ⟨c₀,c₁,ν,c₀n,loc,_,_,_,cd,_,_,_⟩:=Ndom_decomp;let b:K[X]:=C c₀*X+C c₁*X^2;let a:=planeMap q+(planeMap ν)^2*O;let U:=umN D q
 have raw:planeMap q*O=a*O+(planeMap ν*O)^2:=by
  unfold a;linear_combination -((planeMap ν)^2*O^2)*CharTwo.two_eq_zero (R:=E)
 have e:U=rationalDerivative (a*O):=by
  unfold U umN;change rationalDerivative (planeMap q*O)=_;rw[raw,ufR,uhJ,add_zero]
 have r:a*O≠0:=fun z=> g (by change U=0;rw[e,z,umm])
 have d:=left_ne_zero_of_mul r
 have k:a^2=lam*f+planeMap b*O^2:=by
  unfold a;rw[add_pow_char _ _ 2,mul_pow,<-pow_mul,uAit q w];change lam*f+planeMap Ndom*O^2+(planeMap ν)^4*O^2=_;rw[loc,<-show C c₀*X+C c₁*X^2=b from rfl,map_add,map_pow];linear_combination ((planeMap ν)^4*O^2)*CharTwo.two_eq_zero (R:=E)
 have j:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1);have i:spatialDegree lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have x:b.natDegree<=2:=by
  unfold b;apply (natDegree_add_le _ _).trans;have o:=natDegree_C_mul_X_pow_le c₀ 1;rw[pow_one] at o;exact max_le (o.trans (by decide)) (natDegree_C_mul_X_pow_le c₁ 2)
 have y:spatialDegree a<= t:=by
  have l:=congrArg spatialDegree k;rw[udA d] at l
  by_cases z:b=0
  .rw[z,map_zero,zero_mul,add_zero,uc8 j p,i,zero_add] at l
   omega
  .have h:=ukm (k ▸ pow_ne_zero 2 d)
   rw[uc8 j p,i,zero_add,
    uc8 (nz _ z) (pow_ne_zero _ c),spatialDegree_algebraMap,udA c] at h
   have v:max (spatialDegree f) ((b.natDegree:ℤ)+2*spatialDegree O)<=2*t:=
    max_le (by omega) (by omega)
   have aa:=h.trans v;omega
 have cap:=ujh (a*O) (e ▸ g);rw[<-e,uc8 d c] at cap;change spatialDegree U<= t+spatialDegree O;omega
lemma uCZ3 {D:ubN}(S:ubh D)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(e:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(b:umN D q≠0)(a:R≠0):
  2*spatialDegree R+spatialDegree (umN D q)<=
   spatialDegree (((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2)-1:=by
 let k:=((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
 have c:rationalDerivative k=umN D q*R^2:=
  (u4w S p q r p2 d e R T norm).2.2
 have cap:=ujh k (c.symm ▸ mul_ne_zero b (pow_ne_zero _ a));rw[c,uc8 b (pow_ne_zero _ a),udA a] at cap;change _<= spatialDegree k-1;omega
