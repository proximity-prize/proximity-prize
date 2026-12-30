import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
import ProximityPrize.SubmissionBinaryLower.PrefixLatticeBudget6407
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.Polynomial.Lifts
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
noncomputable abbrev residue (P:Nd K):K[X]:=P.map (evalRingHom 0)
private theorem K6 (P Q:Nd K) (m j:ℕ)
  (BO4:Afb P=C (X:K[X])^m*Q):
  (X:K[X])^j*P.coeff j=(X:K[X])^m*Q.coeff j:=by
 have h:=congrArg (fun T:Nd K=>T.coeff j) BO4
 simpa only [CWU,<-C_pow,coeff_C_mul] using h
theorem uzK (P Q:Nd K) (m:ℕ)
  (BO4:Afb P=C (X:K[X])^m*Q):(residue Q).natDegree<=m:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j CBD
 have h:=K6 P Q m j BO4
 have split:(X:K[X])^m*((X:K[X])^(j-m)*P.coeff j)=(X:K[X])^m*Q.coeff j:=by
  rw[<-mul_assoc,<-pow_add,show m+(j-m)=j by omega]
  exact h
 have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) split
 rw[coeff_map]
 change (Q.coeff j).eval 0=0
 rw[<-e,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul]
theorem uxE (P Q:Nd K) (m:ℕ)
  (Kw:AE8 P m) (precise:¬AE8 P (m+1))
  (BO4:Afb P=C (X:K[X])^m*Q):residue Q≠0:=by
 unfold AE8 at precise
 push_neg at precise
 obtain ⟨i,j,hij,nz⟩:=precise
 have vK:m<=i+j:=by by_contra! h;exact nz (Kw i j h)
 have eq:m=j+i:=by omega
 have c:=K6 P Q m j BO4
 rw[eq,pow_add,mul_assoc] at c
 have cc:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) c
 have h:=congrArg (fun p:K[X]=>p.coeff i) cc
 have e:((X:K[X])^i*Q.coeff j).coeff i=(Q.coeff j).coeff 0:=by
  simpa only [zero_add] using (coeff_X_pow_mul (Q.coeff j) i 0)
 rw[e] at h
 intro z
 have e':=congrArg (fun p:K[X]=>p.coeff j) z
 simp only[residue,coeff_map,coe_evalRingHom,coeff_zero] at e'
 rw[coeff_zero_eq_eval_zero,e'] at h
 exact nz h
theorem uqU (x:K) (P:K[X]) (n:ℕ):
  X^n∣taylor x P↔(X-C x)^n∣P:=by
 let e:=taylorEquiv x
 change X^n∣e P↔(X-C x)^n∣P
 have q:e ((X-C x)^n)=X^n:=by
  rw[map_pow]
  change (taylor x (X-C x))^n=X^n
  rw[taylor_X_sub_C]
 rw[<-q,map_dvd_iff]
theorem Jjl (Q:Nd K) (y:K) (m:ℕ)
  (h:AE8 (VZ 0 y Q) m):(X-C y)^m∣residue Q:=by
 apply (uqU y _ _).mp
 have e:taylor y (residue Q)=residue (VZ 0 y Q):=by
  change taylor y (Q.map (evalRingHom 0))=(VZ 0 y Q).map (evalRingHom 0)
  unfold VZ
  have hId:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
   apply RingHom.ext
   intro p
   change p.comp (C (0:K)+X)=p
   simp
  rw[hId,Polynomial.map_id,map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
  simp[taylor_apply,add_comm]
 rw[e,X_pow_dvd_iff]
 intro j hj
 rw[coeff_map]
 change ((VZ 0 y Q).coeff j).eval 0=0
 rw[<-coeff_zero_eq_eval_zero,h 0 j (by omega)]
end
section
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem Jp8 (p:Nd K) (pn:p≠0):
  ∃ m,AE8 p m/\¬AE8 p (m+1):=by
 classical
 have H:∃ j,(p.coeff j)≠0:=by
  by_contra! h
  exact pn (Polynomial.ext fun i=>(h i).trans (coeff_zero i).symm)
 obtain ⟨j,hj⟩:=H
 have I:∃ i,(p.coeff j).coeff i≠0:=by
  by_contra! h
  exact hj (Polynomial.ext fun i=>(h i).trans (coeff_zero i).symm)
 obtain ⟨i,hi⟩:=I
 have ex:∃ n,¬AE8 p (n+1):=⟨i+j,fun h=>hi (h i j (by omega))⟩
 refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
 intro u v small
 by_contra ne
 have h:¬AE8 p (u+v+1):=fun h=>ne (h u v (by omega))
 exact (not_le_of_gt small) (Nat.find_min' ex h)
theorem G3V (p:Nd K) {m n:ℕ} (le:m<=n)
  (h:AE8 p n):AE8 p m:=
 fun i j lt=>h i j (lt.trans_le le)
theorem Rpt (p q:Nd K) (pn:p≠0) (qn:q≠0)
  (hp:AE8 p 1) (hq:AE8 q 1):
  ∃ (m:ℕ) (v w:Nd K),0<m/\
   AE8 p m/\AE8 q m/\
   (¬AE8 p (m+1)\/¬AE8 q (m+1))/\
   Afb p=C (X:K[X])^m*v/\Afb q=C (X:K[X])^m*w/\
   ((residue v≠0/\(residue v).natDegree<=m) \/
    (residue w≠0/\(residue w).natDegree<=m)):=by
 obtain ⟨a,oa,ea⟩:=Jp8 p pn
 obtain ⟨b,ob,eb⟩:=Jp8 q qn
 have pa:0<a:=by
  by_contra le
  have z:a=0:=Nat.eq_zero_of_not_pos le
  subst a
  exact ea hp
 have pb:0<b:=by
  by_contra le
  have z:b=0:=Nat.eq_zero_of_not_pos le
  subst b
  exact eb hq
 let m:=min a b
 have ma:AE8 p m:=G3V p (min_le_left _ _) oa
 have mb:AE8 q m:=G3V q (min_le_right _ _) ob
 obtain ⟨v,ev⟩:=upL p m ma
 obtain ⟨w,ew⟩:=upL q m mb
 have K3:¬AE8 p (m+1)\/¬AE8 q (m+1):=by
  rcases le_total a b with h | h
  .exact Or.inl (by simpa [m,min_eq_left h] using ea)
  .exact Or.inr (by simpa [m,min_eq_right h] using eb)
 refine ⟨m,v,w,lt_min pa pb,ma,mb,K3,ev,ew,?_⟩
 exact K3.elim (fun t=>Or.inl
   ⟨uxE p v m ma t ev,uzK p v m ev⟩)
  (fun t=>Or.inr ⟨uxE q w m mb t ew,uzK q w m ew⟩)
theorem M5v (p q:Nd K) (m:ℕ) (y:K)
  (P U:K[X]) (sec:P=C y+X*U)
  (e:Afb (VZ 0 y p)=C (X:K[X])^m*q):
  p.eval P=(X:K[X])^m*q.eval U:=by
 rw[sec]
 have K7:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
  apply RingHom.ext
  intro a
  change a.comp (C (0:K)+X)=a
  simp
 have comp:(VZ 0 y p).eval (X*U)=p.eval (C y+X*U):=by
  unfold VZ
  rw[K7,Polynomial.map_id,eval_comp]
  simp
 change (VZ 0 y p).comp (C (X:K[X])*X)=C (X:K[X])^m*q at e
 have v:=congrArg (fun p:Nd K=>p.eval U) e
 rw[eval_comp,eval_mul,eval_C,eval_X,eval_mul,eval_pow,eval_C,comp] at v
 exact v
theorem M54 (p:Nd K) (pure:residue p≠0)
  (ON:Finset K) (weight:K->ℕ)
  (order:∀ y∈ON,AE8 (VZ 0 y p) (weight y)):
  (∑ y∈ON,weight y)<=(residue p).natDegree:=by
 have dvd:(∏ x∈ON,(X-C x)^(weight x))∣residue p:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ ne
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ne))).pow
  .exact fun y hy=>Jjl p y _ (order y hy)
 have d:=natDegree_le_of_dvd dvd pure
 rw[natDegree_prod _ _ (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using d
end
section
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def ulg (p q:Nd K) (s:K[X]):ℕ:=
 if q.eval s=0 then rootMultiplicity 0 (p.eval s)
 else min (rootMultiplicity 0 (p.eval s)) (rootMultiplicity 0 (q.eval s))
theorem Mxo (p q v w:Nd K) (s u:K[X]) (m:ℕ)
  (y:K) (sec:s=C y+X*u) (nonzero:p.eval s≠0)
  (left:Afb (VZ 0 y p)=C (X:K[X])^m*v)
  (right:Afb (VZ 0 y q)=C (X:K[X])^m*w):
  v.eval u≠0/\ulg p q s=m+ulg v w u:=by
 have l:=M5v p v m y s u sec left
 have r:=M5v q w m y s u sec right
 have nz:v.eval u≠0:=by
  intro j
  exact nonzero (by rw[l,j,mul_zero])
 have K4:q.eval s=0↔w.eval u=0:=by
  rw[r,mul_eq_zero]
  simp[pow_ne_zero _ X_ne_zero]
 have orders (a:K[X]) (an:a≠0):
   rootMultiplicity 0 ((X:K[X])^m*a)=m+rootMultiplicity 0 a:=by
  conv_lhs=>rw[mul_comm,<-sub_zero (X:K[X]),<-C_0]
  rw[rootMultiplicity_mul_X_sub_C_pow an,add_comm]
 refine ⟨nz,?_⟩
 have e:rootMultiplicity 0 (p.eval s)=m+rootMultiplicity 0 (v.eval u):=
  l.symm ▸ orders _ nz
 unfold ulg
 by_cases h:w.eval u=0
 .simp only[h,K4.mpr h,if_true]
  exact e
 .rw[if_neg (by intro z;exact h (K4.mp z)),if_neg h,e,r,orders _ h]
  omega
theorem ute (p:Nd K) (s:K[X]):
  (p.eval s).eval 0=(residue p).eval (s.eval 0):=by
 rw[residue,eval_map]
 exact (eval₂_at_apply (p:=p) (evalRingHom 0) s).symm
theorem Rps (p q:Nd K) (s:K[X]) (nz:p.eval s≠0):
  0<ulg p q s↔
   (residue p).eval (s.eval 0)=0/\(residue q).eval (s.eval 0)=0:=by
 have e (p:K[X]) (pn:p≠0):
   0<rootMultiplicity 0 p↔p.eval 0=0:=by
  rw[<-Nat.succ_le_iff,le_rootMultiplicity_iff pn,pow_one,dvd_iff_isRoot]
  rfl
 rw[<-ute,<-ute]
 unfold ulg
 by_cases z:q.eval s=0
 .rw[if_pos z,e _ nz,z,eval_zero];simp
 .rw[if_neg z,lt_min_iff,e _ nz,e _ z]
theorem M4d (p:Nd K) (y:K):
  AE8 (VZ 0 y p) 1↔(residue p).eval y=0:=by
 have s:((VZ 0 y p).coeff 0).eval 0=(residue p).eval y:=by
  unfold VZ
  have f:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
   apply RingHom.ext
   intro a
   change a.comp (C (0:K)+X)=a
   simp
  rw[f,Polynomial.map_id,coeff_zero_eq_eval_zero,eval_comp]
  simpa using ute p (C y)
 constructor
 .intro h
  rw[<-s,<-coeff_zero_eq_eval_zero]
  exact h 0 0 (by decide)
 .intro h i j le
  have i0:i=0:=by omega
  have j0:j=0:=by omega
  subst i
  subst j
  rwa [coeff_zero_eq_eval_zero,s]
private theorem K5 (p:Nd K) (pn:p≠0):Afb p≠0:=by
 intro e
 apply pn
 apply Polynomial.ext
 intro j
 have v:=congrArg (fun p:Nd K=>p.coeff j) e
 rw[CWU,coeff_zero,mul_eq_zero] at v
 exact v.resolve_left (pow_ne_zero _ X_ne_zero)
private theorem K2 (p:Nd K) (pn:p≠0) (y:K):
  VZ 0 y p≠0:=by
 have zx:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
  apply RingHom.ext
  intro q
  change q.comp (C (0:K)+X)=q
  simp
 unfold VZ
 rw[zx,Polynomial.map_id]
 have e:C (C y:K[X])+X=X+C (C y):=add_comm _ _
 rw[e,<-taylor_apply]
 exact fun v=>pn ((taylorEquiv (C y)).injective (by simpa using v))
theorem STn (p q:Nd K) (pn:p≠0) (qn:q≠0)
  (y:K) (hy:(residue p).eval y=0) (ky:(residue q).eval y=0):
  ∃ (m:ℕ) (v w:Nd K),0<m/\
   AE8 (VZ 0 y p) m/\AE8 (VZ 0 y q) m/\
   (¬AE8 (VZ 0 y p) (m+1)\/¬AE8 (VZ 0 y q) (m+1))/\
   Afb (VZ 0 y p)=C (X:K[X])^m*v/\Afb (VZ 0 y q)=C (X:K[X])^m*w/\
   v≠0/\w≠0/\
   ∀ s u:K[X],s=C y+X*u ->p.eval s≠0 ->
    v.eval u≠0/\ulg p q s=m+ulg v w u:=by
 obtain ⟨m,v,w,pos,op,oq,ex,eqp,eqq,_⟩:=Rpt
  (VZ 0 y p) (VZ 0 y q) (K2 p pn y)
  (K2 q qn y) ((M4d p y).mpr hy)
  ((M4d q y).mpr ky)
 have vn:v≠0:=by
  intro e
  apply K5 _ (K2 p pn y)
  rw[eqp,e,mul_zero]
 have wn:w≠0:=by
  intro e
  apply K5 _ (K2 q qn y)
  rw[eqq,e,mul_zero]
 refine ⟨m,v,w,pos,op,oq,ex,eqp,eqq,vn,wn,?_⟩
 intro s u eq sn
 exact Mxo p q v w s u m y eq sn eqp eqq
end
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
local notation (priority := high) "X" => Polynomial.X
namespace Grove
variable (x:K)
section
def AHX (x:K):K[X]→+*K[X]:=(taylorAlgHom x).toRingHom
def move (x:K):FractionRing K[X]→+*FractionRing K[X]:=
 IsFractionRing.lift (g:=(φ).comp (AHX x)) (by
   intro a b h;exact (taylorEquiv x).injective ((IsFractionRing.injective K[X] E) h))
omit [CharP K 2] in
theorem Ccj (a:K[X]):move x (φ a)=φ (taylor x a):=by
  unfold move
  exact IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=(φ).comp (AHX x))
   (by intro a b h;exact (taylorEquiv x).injective ((IsFractionRing.injective K[X] E) h)) a
omit [CharP K 2] in
theorem Joo (A:K[X]) (k:ℕ):hasseDeriv k (taylor x A)=taylor x (hasseDeriv k A):=by
 apply Polynomial.ext
 intro i
 rw[hasseDeriv_coeff,taylor_coeff,taylor_coeff,
  <-LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,Nat.choose_symm_add,
  nsmul_eq_mul,eval_mul,eval_natCast]
include N in
theorem u4s (y:E):
  move x (d.d1 y)=d.d1 (move x y)/\
  move x (d.d2 y)=d.d2 (move x y):=by
 obtain ⟨a,b,bn,e⟩:=IsFractionRing.div_surjective K[X] y
 have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr
    (nonZeroDivisors.ne_zero bn)
 have e1:φ b*y=φ a:=by rw[<-e,mul_div_cancel₀ _ n]
 have e2:φ (taylor x b)*move x y=φ (taylor x a):=by
  rw[<-Ccj,<-Ccj,<-map_mul,e1]
 have n':φ (taylor x b)≠0:=by rw[<-Ccj];exact (_root_.map_ne_zero _).mpr n
 have h1:=congrArg (move x) (congrArg d.d1 e1)
 have h2:=congrArg d.d1 e2
 rw[d.m1,N.ApW,N.ApW,map_add,map_mul,map_mul,Ccj,Ccj,Ccj] at h1
 rw[d.m1,N.ApW,N.ApW] at h2
 simp only[Joo] at h2
 have s:=mul_left_cancel₀ n' (add_right_cancel (h1.trans h2.symm))
 refine ⟨s,?_⟩
 have h3:=congrArg (move x) (congrArg d.d2 e1)
 have h4:=congrArg d.d2 e2
 rw[d.m2,N.map2,N.ApW,N.map2] at h3
 simp only[map_add,map_mul,Ccj,s] at h3
 rw[d.m2,N.map2,N.ApW,N.map2] at h4
 simp only[Joo] at h4
 exact mul_left_cancel₀ n' (add_right_cancel (add_right_cancel (h3.trans h4.symm)))
theorem LHP {g:K[X]} {n:ℕ} (h:high n (move x (φ g))):
   (X-C x)^n∣g:=by
  rw[Ccj] at h
  obtain ⟨a,b,bn,e⟩:=h
  rw[<-map_mul] at e
  have e':b*taylor x g=X^n*a:=IsFractionRing.injective _ _ e
  have c:IsCoprime X b:=irreducible_X.coprime_iff_not_dvd.mpr (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact bn)
  exact (ucD.uqU _ _ _).mp (c.pow_left.dvd_of_dvd_mul_left ⟨a,e'⟩)
theorem Onn [IsAlgClosed K] {T g:K[X]} (tn:T≠0)
  (h:∀x:K,T.eval x=0->high (2*rootMultiplicity x T) (move x (φ g))):
  T^2∣g:=by
  by_cases gn:g=0
  .exact gn.symm ▸ (dvd_zero _)
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (pow_ne_zero _ tn)
  apply Multiset.le_iff_count.mpr
  intro a
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero tn tn)]
  by_cases z:T.eval a=0
  .rw[<-two_mul,le_rootMultiplicity_iff gn];exact LHP _ (h a z)
  .rw[rootMultiplicity_eq_zero z];simp
open ufD
theorem RWH [IsAlgClosed K] {r b T G:K[X]} {mr mb:ℕ} {v:FractionRing K[X]}
  (tn:T≠0) (WU:IsCoprime T r)
  (eq:φ G*φ r^(2*mr)=φ b^(2*mb)*v)
  (hh:∀x:K,T.eval x=0->high (2*rootMultiplicity x T) (move x v)):
  FF9 r b T mr mb v:=by
  refine ⟨G,?_,eq⟩
  apply (show IsCoprime (T^2) (r^(2*mr)) from WU.pow).dvd_of_dvd_mul_right
  apply Onn tn
  intro x hx
  rw[map_mul,map_pow,eq,map_mul,<-map_pow,Ccj]
  simpa only [zero_add] using (high.basic (taylor x (b^(2*mb)))).mul (hh x hx)
end
section
local notation "V("y")" => eval₂RingHom φ y
local notation "χ" => AHX x
omit [CharP K 2] in
theorem CRH (y:E) (A:Nd K):
  move x (V(y) A)=V(move x y) (A.map χ):=by
  induction A using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n a=>
   rw[<-C_mul_X_pow_eq_monomial,map_mul,map_pow,evC,evX,map_mul,map_pow,Ccj,
     Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,evC,evX]
   rfl
omit [CharP K 2] in
theorem HaO (A:Nd K):(ABp A).map χ=ABp (A.map χ):=by
  apply Polynomial.ext
  intro i
  rw[coeff_map,ATa,ATa,coeff_map]
  exact (taylor_derivative _ _).symm.symm
omit [CharP K 2] in
theorem OtG (A:Nd K):(BbA A).map χ=BbA (A.map χ):=by
  apply Polynomial.ext
  intro i
  rw[coeff_map,upm,upm,coeff_map]
  exact (Joo x _ _).symm
def EYY (h f:Nd K):=f+X*ABp h
def EYr (h f A:Nd K):=J51 h f A+(ABp h)^2*A
omit [CharP K 2] in
theorem LHa (h f:Nd K):
  (R51 h f).map χ=
  R51 (h.map χ) (f.map χ)+C (C x)*EYY (h.map χ) (f.map χ):=by
  have e:χ X=X+C x:=taylor_X _
  simp only[R51,EYY,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,e,map_add,HaO]
  ring
theorem Oev (h f:Nd K):
  (S51 h f).map χ=
  S51 (h.map χ) (f.map χ)+EYr (h.map χ) (f.map χ)
    (C (C x)*EYY (h.map χ) (f.map χ)):=by
 have a:(S51 h f).map χ=EYr (h.map χ) (f.map χ) ((R51 h f).map χ):=by
  simp only[S51,EYr,J51,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    HaO,OtG,<-derivative_map,<-hasseDeriv_map]
 rw[a,LHa]
 simp only[EYr,S51,JfX,mul_add];ring
theorem Pc1 (h f:Nd K) (y:E):
  move x (V(y) (R51 h f))=V(move x y) (R51 (h.map χ) (f.map χ))+
   V(move x y) (C (C x)*EYY (h.map χ) (f.map χ)):=by
  rw[CRH,LHa,map_add]
include N in
theorem OjL (h f:Nd K) (y:E):
  move x (uiC h f d y)=uiC (h.map χ) (f.map χ) d (move x y)+
   V(move x y) (EYr (h.map χ) (f.map χ)
    (C (C x)*EYY (h.map χ) (f.map χ))):=by
  simp only[uiC,«Z»,map_add,map_mul,map_pow,(u4s N x y).2,CRH,Oev,add_assoc]
theorem LIx {h f:Nd K} (p:A9x h f):A9x (h.map χ) (f.map χ):=by
  constructor
  .rw[derivative_map,p.hy,Polynomial.map_zero]
  .rw[<-HaO,p.fx,Polynomial.map_zero]
  .rw[derivative_map,p.fy,HaO]
theorem OtB {h f:Nd K} (p:A9x h f):
  ABp (C (C x)*EYY h f)=0/\(C (C x)*EYY h f).derivative=0:=by
  have q:(ABp h).derivative=0:=by rw[<-dxy,p.hy,CqD]
  simp only[EYY,BK1,Bug,dxC,dxX,p.fx,dx2,derivative_mul,derivative_add,
   derivative_C,p.fy,derivative_X,q,map_zero,mul_zero,zero_mul,add_zero,zero_add,one_mul,
   CharTwo.add_self_eq_zero,and_self]
theorem OwR {A:Nd K} (h f:Nd K) (hp:ABp A=0/\A.derivative=0):
  ABp (EYr h f A)=0/\(EYr h f A).derivative=0:=by
 simp only[EYr,J51,hp.2,CqD,mul_zero,add_zero]
 simp only[Bug,derivative_add,BK1,derivative_mul,Dgh,Cml,Lqd,Gfh,Lqg,Bhj,
   hp.1,hp.2,IjV,map_zero,zero_mul,mul_zero,add_zero,and_self]
end
end Grove
namespace ufD
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" => BU8 K L
variable [CharP L 2]
section
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {h f:Nd K} {r b m:K[X]} {y:FractionRing K[X]} {D ws R W:ℕ}
include N NL in
theorem B4x.uCB7 (u:B4x d h f r m b y D ws R W) {t:K[X]} (ec:t^4∣u.e) (gc:t^12∣u.g):
  ∃v:B4x dL (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (σ y) D ws R W,(μ t)^4∣v.e∧(μ t)^12∣v.g:=by
  refine ⟨⟨μ u.a,μ u.e,μ u.g,natDegree_map_le.trans u.bd,natDegree_map_le.trans u.ad,
    natDegree_map_le.trans u.ed,natDegree_map_le.trans u.gd,?_,?_,?_⟩,?_⟩
  .simpa only [map_mul,map_add,unS] using congrArg (σ) u.ae
  .simpa only [map_mul,map_pow,unS,urU,Jfc] using congrArg (σ) u.er
  .simpa only [map_mul,map_pow,unS,MpY N NL] using congrArg (σ) u.gw
  .exact ⟨by simpa only[map_pow] using map_dvd μ ec,by simpa only[map_pow] using map_dvd μ gc⟩
open Grove
namespace AkP
def Err (T:K[X]) (v:E):=∀x:K,T.eval x=0->high (2*rootMultiplicity x T) (move x v)
def LXY (q:AkP) (h f:Nd K) (r m tP At8:K[X]) (y z:E) (a:q.space K):=
 let F:=q.family h f r m
 Err tP (F.out y z a)/\Err At8 (F.four y a)
variable {q:AkP} {tP At8:K[X]}
open Grove
omit [CharP K 2] in
theorem SjP {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (A:M→ₗ[K] K[X]) {B:K[X]} (bn:B≠0):
  Bc2 K B.natDegree (fun u=>B∣A u):=by
 let p:=normalize B
 have mp:p.Monic:=monic_normalize bn
 let f:Fin B.natDegree->M→ₗ[K] K:=fun i=>
  (lcoeff K i.val).comp ((modByMonicHom p).comp A)
 have h:=Bc2.Acf (Fin B.natDegree) f
 rw[Fintype.card_fin] at h
 refine h.map ?_
 intro a ha
 rw[<-normalize_dvd_iff,<-modByMonic_eq_zero_iff_dvd mp]
 by_contra n
 have d:=natDegree_lt_natDegree n (degree_modByMonic_lt (A a) mp)
 rw[show p=normalize B from rfl,natDegree_normalize] at d
 exact leadingCoeff_ne_zero.mpr n (ha ⟨_,d⟩)
theorem RfU {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (A:M→ₗ[K] K[X]) (flat:∀u,(A u).derivative=0) {t:K[X]} (tn:t≠0) (l:ℕ):
  Bc2 K (l*t.natDegree) (fun u=>t^(2*l)∣A u):=by
 have nz:2≠(0:ℕ):=by decide
 let B:=contract 2 (t^2)
 have he:expand K 2 B=t^2:=by
  refine expand_contract 2 ?_ nz
  rw[pow_two,derivative_mul,mul_comm _ t,CharTwo.add_self_eq_zero]
 have bn:B≠0:=by
  intro z
  rw[z,map_zero] at he
  exact pow_ne_zero _ tn he.symm
 have hd:B.natDegree=t.natDegree:=by
  have d:=congrArg natDegree he
  rw[natDegree_expand,natDegree_pow] at d
  omega
 let C:M→ₗ[K] K[X]:={
  toFun:=fun a=>contract 2 (A a)
  map_add':=by intro u v;rw[map_add,contract_add nz]
  map_smul':=by
   intro c u
   rw[map_smul,RingHom.id_apply]
   ext i
   rw[coeff_contract nz,smul_eq_C_mul,smul_eq_C_mul,coeff_C_mul,coeff_C_mul,coeff_contract nz]}
 have h:=SjP C (pow_ne_zero l bn)
 rw[natDegree_pow,hd] at h
 refine h.map ?_
 intro u hu
 have j:=map_dvd (expand K 2) hu
 change expand K 2 (B^l)∣expand K 2 (contract 2 (A u)) at j
 rwa [map_pow,he,<-pow_mul,expand_contract 2 (flat u) nz] at j
end AkP
end
section
omit [CharP K 2] [CharP L 2] in
theorem Oi9 [IsGalois K L] (P:L[X])
  (fixed:∀s:L≃ₐ[K]L,P.map s.toRingEquiv.toRingHom=P):
  ∃A:K[X],A.map ι=P:=by
  apply (lifts_iff_set_range P).mp
  apply (lifts_iff_coeff_lifts P).mpr
  intro i
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro s
  have e:=congrArg (fun q:L[X]=>q.coeff i) (fixed s)
  rw[coeff_map] at e
  exact e
def D1M (V:Finset L) (w:L->ℕ):L[X]:=∏x∈V,(X-C x)^w x
omit [CharP L 2] in
theorem udS (V:Finset L) (w:L->ℕ):D1M V w≠0:=
 Finset.prod_ne_zero_iff.mpr (fun x _=>pow_ne_zero _ (X_sub_C_ne_zero x))
omit [CharP L 2] in
theorem AXZ (V:Finset L) (w:L->ℕ):
  (D1M V w).natDegree=∑x∈V,w x:=by
  rw[D1M,natDegree_prod V (fun x=>(X-C x)^w x) (fun x _=>pow_ne_zero _ (X_sub_C_ne_zero x))]
  simp only[natDegree_pow,natDegree_X_sub_C,mul_one]
omit [CharP L 2] in
theorem OjD (V:Finset L) (w:L->ℕ) (x:L):
  rootMultiplicity x (D1M V w)=if x∈V then w x else 0:=by
  induction V using Finset.induction_on with
  | empty=>simp[D1M]
  | @insert a V ha ih=>
   have eq:D1M (insert a V) w=(X-C a)^w a*D1M V w:=Finset.prod_insert ha
   rw[eq,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) (udS V w)),ih]
   by_cases ne:x=a
   .subst a
    simp[ha,rootMultiplicity_X_sub_C_pow]
   .have z:¬IsRoot ((X-C a)^w a) x:=by
     rw[IsRoot,eval_pow,eval_sub,eval_X,eval_C];exact pow_ne_zero _ (sub_ne_zero.mpr ne)
    rw[rootMultiplicity_eq_zero z,zero_add];simp[ne]
omit [CharP K 2] [CharP L 2] in
theorem OjB (V:Finset L) (w:L->ℕ)
  (inv:∀s:L≃ₐ[K]L,∀x∈V,s x∈V/\w (s x)=w x)
  (s:L≃ₐ[K]L):
  (D1M V w).map s.toRingEquiv.toRingHom=D1M V w:=by
  unfold D1M
  rw[Polynomial.map_prod]
  apply Finset.prod_bij (fun i _=>s i)
  .exact fun i hi=>(inv s i hi).1
  .exact fun _ _ _ _ h=>s.injective h
  .intro x hx
   exact ⟨s.symm x,(inv s.symm x hx).1,s.apply_symm_apply x⟩
  .intro x hx
   rw[(inv s x hx).2,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
   rfl
omit [CharP K 2] [CharP L 2] in
theorem A1h [IsGalois K L] (V:Finset L) (w:L->ℕ)
  (inv:∀s:L≃ₐ[K]L,∀x∈V,s x∈V/\w (s x)=w x):
  ∃A:K[X],A≠0/\A.natDegree=∑x∈V,w x/\
    ∀x:L,rootMultiplicity x (A.map ι)=if x∈V then w x else 0:=by
  obtain ⟨A,eq⟩:=Oi9 (D1M V w) (OjB V w inv)
  refine ⟨A,?_,?_,by rw[eq];exact OjD V w⟩
  .intro z;rw[z,Polynomial.map_zero] at eq
   exact udS V w eq.symm
  .rw[<-natDegree_map_eq_of_injective (ι).injective,eq,AXZ]
open Grove
theorem B3F [IsGalois K L] [IsAlgClosed L] (r:K[X]) (V:Finset L) (w:L->ℕ)
  (inv:∀s:L≃ₐ[K]L,∀x∈V,s x∈V/\w (s x)=w x)
  (unit:∀x∈V,(μ r).eval x≠0):
  ∃A:K[X],A≠0/\IsCoprime A r/\A.natDegree=∑x∈V,w x/\
    ∀z:EL,(∀x∈V,high (2*w x) (move x z))->AkP.Err (μ A) z:=by
  obtain ⟨A,an,ad,am⟩:=A1h V w inv
  have sub (x:L) (e:(μ A).eval x=0):x∈V:=by
   have h:0<rootMultiplicity x (A.map ι):=(rootMultiplicity_pos (Polynomial.map_ne_zero an)).mpr e
   rw[am] at h
   by_contra no
   rw[if_neg no] at h
   exact (lt_irrefl _ h)
  refine ⟨A,an,?_,ad,?_⟩
  .rw[Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
   simp only[aeval_def,eval₂_eq_eval_map]
   intro x
   exact or_iff_not_imp_left.mpr fun h=>unit x (sub x (not_not.mp h))
  .intro z hz x hx
   have ok:=sub x hx
   rw[coe_mapRingHom,am,if_pos ok]
   exact hz x ok
end
section
open Grove
structure AZl (K L:Type) [Field K] [Field L] [Algebra K L] where
 ON:Finset L
 mass:L->ℕ
 rate:L->ℕ
 invariant:∀s:L≃ₐ[K]L,∀x∈ON,s x∈ON/\mass (s x)=mass x/\rate (s x)=rate x
namespace AZl
variable (b:AZl K L)
def scale (i:ℕ) (x:L):=b.mass x-i*b.rate x
def LWs (r:K[X]) (S T:ℕ):=
 (∀x∈b.ON,(μ r).eval x≠0)/\S<=∑x∈b.ON,b.mass x/\
 ∑x∈b.ON,b.rate x<=T
def OnA (i:ℕ) (z:EL):=
 ∀x∈b.ON,high (2*(b.scale i x)) (move x z)
theorem realize [IsGalois K L] [IsAlgClosed L] {r:K[X]} {S T:ℕ}
  (MO:b.LWs r S T) (i:ℕ):
  ∃A:K[X],A≠0/\IsCoprime A r/\S-i*T<=A.natDegree/\
    ∀z:EL,b.OnA i z->AkP.Err (μ A) z:=by
  have inv:∀s:L≃ₐ[K]L,∀x∈b.ON,s x∈b.ON/\b.scale i (s x)=b.scale i x:=by
   intro s x hx
   obtain ⟨o,m,d⟩:=b.invariant s x hx
   exact ⟨o,by simp only[scale,m,d]⟩
  obtain ⟨A,an,ac,ad,HoY⟩:=B3F r b.ON _ inv MO.1
  refine ⟨A,an,ac,?_,HoY⟩
  rw[ad,Nat.sub_le_iff_le_add]
  apply MO.2.1.trans
  refine le_trans ?_ (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ MO.2.2))
  rw[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  unfold scale
  omega
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
end AZl
end
end ufD
section
local notation "V("y")" => eval₂RingHom φ y
namespace ufD
open Grove
section
structure CRJ (L:Type) [Field L] (I J:Type) where
 rows:Finset J
 site:J->L
 Gzw:J->Dak L I
namespace CRJ
variable {I J:Type} (P:CRJ K I J)
def cost:=∑i∈P.rows,(P.Gzw i).cost
def IfO (h f:Nd K) (d:AEP E) (y:E) (x:K) (m t:ℕ):=
  let h':=h.map (AHX x)
  let f':=f.map (AHX x)
  ∃i∈P.rows,P.site i=x/\(P.Gzw i).FpS (R51 h' f') (move x y)
   (uiC h' f' d (move x y)) m t
end CRJ
theorem EsE [IsAlgClosed K] (P:K[X]) (h:P.derivative=0):∃Q,P=Q^2:=by
  have term:∀n,∃Q:K[X],monomial n (P.coeff n)=Q^2:=by
   intro n
   by_cases hn:n%2=0
   .obtain ⟨x,e⟩:=IsAlgClosed.exists_pow_nat_eq (P.coeff n) (show 0<2 by decide)
    exact ⟨monomial (n/2) x,by rw[pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,<-pow_two,e]⟩
   .have e:=congrArg (fun z:K[X]=>z.coeff (n-1)) h
    rw[coeff_derivative,<-Nat.cast_succ,show Nat.succ (n-1)=n by omega,CharTwo.natCast_eq_mod,
      show n%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show n-1+1=n by omega] at e
    exact ⟨0,by rw[e,map_zero,zero_pow (by decide:(2:ℕ)≠0)]⟩
  have all:∀s:Finset ℕ,∃Q:K[X],(∑n∈s,monomial n (P.coeff n))=Q^2:=by
   intro s
   induction s using Finset.induction_on with
   | empty=>exact ⟨0,by simp⟩
   | @insert n s hn ih=>
    obtain ⟨a,ae⟩:=term n
    obtain ⟨b,be⟩:=ih
    exact ⟨a+b,by rw[Finset.sum_insert hn,ae,be,CharTwo.add_sq]⟩
  simpa only [<-as_sum_support] using all P.support
namespace AkP
variable (q:AkP) (r m:K[X]) (h f:Nd K) (x:K)
def IcT (q:AkP) (r m:K[X]) (x:K):Box K (q.space K):=fun j k=>{
 toFun:=fun u=>(q.OJ r m j k u).map (AHX x)
 map_add':=by intro u v;rw[map_add,Polynomial.map_add]
 map_smul':=by
  intro a u
  have e:AHX x (C a)=C a:=taylor_C _ _
  rw[map_smul,ufD.C6D,RingHom.id_apply,ufD.C6D,Polynomial.map_mul,map_C,e]
}
def Ghs (h f:Nd K) (x:K):=
  C (C x)*EYY (h.map (AHX x)) (f.map (AHX x))
def Hil (h f:Nd K) (x:K):=
  EYr (h.map (AHX x)) (f.map (AHX x)) (Ghs h f x)
def FES (q:AkP) (r m:K[X]) (h f:Nd K) (x:K):=
  center (q.IcT r m x) (Hil h f x) (Ghs h f x)
theorem OSE [IsAlgClosed K]:
  Grove.Ccy (q.IcT r m x):=by
  intro j k a
  obtain ⟨A,e⟩:=uux EsE _ (q.clean r m j k a).2 (q.clean r m j k a).1
  exact ⟨A.map (AHX x),by
   change (q.OJ r m j k a).map (AHX x)=_
   rw[e,Polynomial.map_pow]⟩
theorem OKe [IsAlgClosed K] (p:A9x h f):
  Grove.Ccy (q.FES r m h f x):=by
  have w:=OtB x (LIx x p)
  have g:=OwR (h.map (AHX x)) (f.map (AHX x)) w
  apply (q.OSE r m x).center
  .exact uux EsE _ g.2 g.1
  .exact uux EsE _ w.2 w.1
theorem Oo1 (a:q.space K) (y:E) (j:Fin 3):
  row (q.IcT r m x) a (move x y) (move x (V(y) (R51 h f))) j=
    move x (V(y) (q.DEF h f r m j a)):=by
  change V(move x y) ((q.OJ r m j 0 a).map (AHX x))+
     V(move x y) ((q.OJ r m j 1 a).map (AHX x))*move x (V(y) (R51 h f))=
     move x (V(y) (q.OJ r m j 0 a+R51 h f*q.OJ r m j 1 a))
  rw[map_add,map_mul,map_add,map_mul,<-CRH,<-CRH,mul_comm _ (move x _)]
include N in
theorem Oko (a:q.space K) (y:E):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let h':=h.map (AHX x)
  let f':=f.map (AHX x)
  let w:=move x y
  A4W (q.FES r m h f x) a w (V(w) (R51 h' f')) (uiC h' f' d w)=
   ![move x (F.out y z a),move x (F.four y a)]:=by
  intro F z h' f' w
  have r0:move x (V(y) (R51 h f))+V(w) (Ghs h f x)=V(w) (R51 h' f'):=by
   rw[Pc1]
   change _+V(w) (Ghs h f x)+V(w) (Ghs h f x)=_
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have v0:move x z+V(w) (Hil h f x)=uiC h' f' d w:=by
   unfold z
   rw[OjL N]
   change _+V(w) (Hil h f x)+V(w) (Hil h f x)=_
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[FES,<-r0,<-v0,LH5]
  unfold w
  rw[A4W]
  simp only[Oo1,uoK.out,uoK.four,family,F,map_add,map_mul,map_pow]
  funext i;fin_cases i<;>simp
  ring
end AkP
end
namespace CRJ
variable {I J:Type} (P:CRJ K I J)
variable (q:AkP) (r m:K[X]) (h f:Nd K) (x:K)
def IeI (d:AEP E) (i:J) (a:q.space K):=
  let x:=P.site i
  let h':=h.map (AHX x)
  let f':=f.map (AHX x)
  let R:=R51 h' f'
  ∀(y z:E) (CE5 t:ℕ),(P.Gzw i).FpS R y z CE5 t ->
   ∀j:Fin 2,high (2*(CE5-4*j.val*t)) (A4W (q.FES r m h f x) a y (V(y) R) z j)
theorem B1G [IsAlgClosed K] (p:A9x h f) (d:AEP E):
  Bc2 K P.cost (fun a=>∀i∈P.rows,P.IeI q r m h f d i a):=by
  apply Bc2.all P.rows
  intro i _
  exact (P.Gzw i).B1G (q.FES r m h f (P.site i))
   (q.OKe r m h f (P.site i) p)
   (R51 (h.map (AHX (P.site i))) (f.map (AHX (P.site i))))
include N in
theorem M68 (a:q.space K) (all:∀i∈P.rows,P.IeI q r m h f d i a) (y:E)
  (M t:ℕ) (g:P.IfO h f d y x M t):
  let F:=q.family h f r m
  let z:=uiC h f d y
  high (2*M) (move x (F.out y z a))/\high (2*(M-4*t)) (move x (F.four y a)):=by
  obtain ⟨i,hi,rfl,s⟩:=g
  have e:=all i hi _ _ M t s
  have w:=q.Oko N r m h f (P.site i) a y
  dsimp only at w
  rw[w] at e
  have A:=e 0
  have B:=e 1
  norm_num at A B
  exact ⟨A,B⟩
end CRJ
section
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => BU8 K L
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {I J:Type}
namespace CRJ
variable (P:CRJ L I J)
def GVL (h f:Nd K) (r:K[X]) (dL:AEP EL) (y:E) (S T:ℕ):=
  ∃b:AZl K L,b.LWs r S T/\
   ∀x∈b.ON,P.IfO (h.map μ) (f.map μ) dL (σ y) x (b.mass x) (b.rate x)
variable [IsAlgClosed L] [IsGalois K L]
