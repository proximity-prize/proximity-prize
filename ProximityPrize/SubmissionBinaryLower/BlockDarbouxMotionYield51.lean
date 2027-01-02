import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
import ProximityPrize.SubmissionBinaryLower.PrefixLatticeBudget6407
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.Polynomial.Lifts
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:= high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
noncomputable abbrev residue (P:BiPoly K):K[X]:=P.map (evalRingHom 0)
private lemma hIO (P Q:BiPoly K) (m j:ℕ)
  (a:afW P=C (X:K[X])^m*Q):
  (X:K[X])^j*P.coeff j=(X:K[X])^m*Q.coeff j:=by
 have h:=congrArg (fun T:BiPoly K=>T.coeff j) a
 simpa only[aUF,←C_pow,coeff_C_mul] using h
lemma uzK (P Q:BiPoly K) (m:ℕ)
  (a:afW P=C (X:K[X])^m*Q):(residue Q).natDegree≤ m:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j b
 have h:=hIO P Q m j a
 have split:(X:K[X])^m*((X:K[X])^(j-m)*P.coeff j)=(X:K[X])^m*Q.coeff j:=by
  rw[←mul_assoc,←pow_add,show m+(j-m)=j by omega]
  exact h
 have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) split
 rw[coeff_map]
 change (Q.coeff j).eval 0=0
 rw[←e,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul]
lemma uxE (P Q:BiPoly K) (m:ℕ)
  (cap:Oi P m) (a:¬Oi P (m+1))
  (b:afW P=C (X:K[X])^m*Q):residue Q≠0:=by
 unfold Oi at a
 push_neg at a
 obtain⟨i,j,n,f⟩:=a
 have g:m ≤ i+j:=by by_contra! h;exact f (cap i j h)
 have l:m=j+i:=by omega
 have c:=hIO P Q m j b
 rw[l,pow_add,mul_assoc] at c
 have k:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) c
 have h:=congrArg (fun p:K[X]=> p.coeff i) k
 have e:((X:K[X])^i*Q.coeff j).coeff i=(Q.coeff j).coeff 0:=by
  simpa only[zero_add] using (coeff_X_pow_mul (Q.coeff j) i 0)
 rw[e] at h
 intro z
 have d:=congrArg (fun p:K[X]=> p.coeff j) z
 simp only[residue,coeff_map,coe_evalRingHom,coeff_zero] at d
 rw[coeff_zero_eq_eval_zero,d] at h
 exact f h
lemma uqU (x:K) (P:K[X]) (n:ℕ):
  X^n∣taylor x P↔(X-C x)^n∣P:=by
 let e:=taylorEquiv x
 change X^n∣e P↔(X-C x)^n∣P
 have q:e ((X-C x)^n)=X^n:=by
  rw[map_pow]
  change (taylor x (X-C x))^n=X^n
  rw[taylor_X_sub_C]
 rw[←q,map_dvd_iff]
lemma fnM (Q:BiPoly K) (y:K) (m:ℕ)
  (h:Oi (tU 0 y Q) m):(X-C y)^m∣residue Q:=by
 apply(uqU y _ _).mp
 have e:taylor y (residue Q)=residue (tU 0 y Q):=by
  change taylor y (Q.map (evalRingHom 0))=(tU 0 y Q).map (evalRingHom 0)
  unfold tU
  have a:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
   apply RingHom.ext
   intro p
   change p.comp (C (0:K)+X)=p
   simp
  rw[a,Polynomial.map_id,map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
  simp[taylor_apply,add_comm]
 rw[e,X_pow_dvd_iff]
 intro j b
 rw[coeff_map]
 change ((tU 0 y Q).coeff j).eval 0=0
 rw[←coeff_zero_eq_eval_zero,h 0 j (by omega)]
end
section
set_option maxHeartbeats 2000000
local notation (priority:= high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
lemma fup (p:BiPoly K) (f:p≠0):
  ∃ m,Oi p m∧¬Oi p (m+1):=by
 classical
 have H:∃ j,(p.coeff j)≠0:=by
  by_contra! h
  exact f (Polynomial.ext fun i=> (h i).trans (coeff_zero i).symm)
 obtain⟨j,d⟩:=H
 have I:∃ i,(p.coeff j).coeff i≠0:=by
  by_contra! h
  exact d (Polynomial.ext fun i=> (h i).trans (coeff_zero i).symm)
 obtain⟨i,c⟩:=I
 have b:∃ n,¬Oi p (n+1):=⟨i+j,fun h=> c (h i j (by omega))⟩
 refine⟨Nat.find b,?_,Nat.find_spec b⟩
 intro u v a
 by_contra e
 have h:¬Oi p (u+v+1):=fun h=> e (h u v (by omega))
 exact(not_le_of_gt a) (Nat.find_min' b h)
lemma djn (p:BiPoly K) {m n:ℕ} (a:m≤ n)
  (h:Oi p n):Oi p m:=
 fun i j b=> h i j (b.trans_le a)
lemma lq1 (p q:BiPoly K) (A:p≠0) (B:q≠0)
  (n:Oi p 1) (o:Oi q 1):
  ∃ (m:ℕ) (v w:BiPoly K),0< m ∧
   Oi p m/\Oi q m ∧
   (¬Oi p (m+1)∨¬Oi q (m+1)) ∧
   afW p=C (X:K[X])^m*v/\afW q=C (X:K[X])^m*w ∧
   ((residue v≠0/\(residue v).natDegree≤ m) ∨
    (residue w≠0/\(residue w).natDegree≤ m)):=by
 obtain⟨a,r,k⟩:=fup p A
 obtain⟨b,s,l⟩:=fup q B
 have u:0< a:=by
  by_contra f
  have z:a=0:=Nat.eq_zero_of_not_pos f
  subst a
  exact k n
 have x:0< b:=by
  by_contra f
  have z:b=0:=Nat.eq_zero_of_not_pos f
  subst b
  exact l o
 let m:=min a b
 have g:Oi p m:=djn p (min_le_left _ _) r
 have j:Oi q m:=djn q (min_le_right _ _) s
 obtain⟨v,d⟩:=upL p m g
 obtain⟨w,e⟩:=upL q m j
 have c:¬Oi p (m+1)∨¬Oi q (m+1):=by
  rcases le_total a b with h | h
  ·exact Or.inl (by simpa [m,min_eq_left h] using k)
  ·exact Or.inr (by simpa [m,min_eq_right h] using l)
 refine⟨m,v,w,lt_min u x,g,j,c,d,e,?_⟩
 exact c.elim (fun t=> Or.inl
   ⟨uxE p v m g t d,uzK p v m d⟩)
  (fun t=> Or.inr ⟨uxE q w m j t e,uzK q w m e⟩)
lemma hS7 (p q:BiPoly K) (m:ℕ) (y:K)
  (P U:K[X]) (sec:P=C y+X*U)
  (e:afW (tU 0 y p)=C (X:K[X])^m*q):
  p.eval P=(X:K[X])^m*q.eval U:=by
 rw[sec]
 have b:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
  apply RingHom.ext
  intro a
  change a.comp (C (0:K)+X)=a
  simp
 have comp:(tU 0 y p).eval (X*U)=p.eval (C y+X*U):=by
  unfold tU
  rw[b,Polynomial.map_id,eval_comp]
  simp
 change (tU 0 y p).comp (C (X:K[X])*X)=C (X:K[X])^m*q at e
 have v:=congrArg (fun p:BiPoly K=> p.eval U) e
 rw[eval_comp,eval_mul,eval_C,eval_X,eval_mul,eval_pow,eval_C,comp] at v
 exact v
lemma hTl (p:BiPoly K) (e:residue p≠0)
  (b:Finset K) (a:K->ℕ)
  (c:∀ y∈b,Oi (tU 0 y p) (a y)):
  (∑ y∈b,a y)≤(residue p).natDegree:=by
 have f:(∏ x∈b,(X-C x)^(a x))∣residue p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ h
   exact(Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr h))).pow
  ·exact fun y g=> fnM p y _ (c y g)
 have d:=natDegree_le_of_dvd f e
 rw[natDegree_prod _ _ (fun _ _=> pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only[natDegree_pow,natDegree_X_sub_C,mul_one] using d
end
section
set_option maxHeartbeats 2000000
local notation (priority:= high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def ulg (p q:BiPoly K) (s:K[X]):ℕ:=
 if q.eval s=0 then rootMultiplicity 0 (p.eval s)
 else min (rootMultiplicity 0 (p.eval s)) (rootMultiplicity 0 (q.eval s))
lemma hJF (p q v w:BiPoly K) (s u:K[X]) (m:ℕ)
  (y:K) (sec:s=C y+X*u) (d:p.eval s≠0)
  (left:afW (tU 0 y p)=C (X:K[X])^m*v)
  (right:afW (tU 0 y q)=C (X:K[X])^m*w):
  v.eval u≠0/\ulg p q s=m+ulg v w u:=by
 have l:=hS7 p v m y s u sec left
 have r:=hS7 q w m y s u sec right
 have f:v.eval u≠0:=by
  intro j
  exact d (by rw[l,j,mul_zero])
 have b:q.eval s=0↔w.eval u=0:=by
  rw[r,mul_eq_zero]
  simp[pow_ne_zero _ X_ne_zero]
 have c (a:K[X]) (an:a≠0):
   rootMultiplicity 0 ((X:K[X])^m*a)=m+rootMultiplicity 0 a:=by
  conv_lhs=> rw[mul_comm,←sub_zero (X:K[X]),←C_0]
  rw[rootMultiplicity_mul_X_sub_C_pow an,add_comm]
 refine⟨f,?_⟩
 have e:rootMultiplicity 0 (p.eval s)=m+rootMultiplicity 0 (v.eval u):=
  l.symm ▸ c _ f
 unfold ulg
 by_cases h:w.eval u=0
 ·simp only[h,b.mpr h,if_true]
  exact e
 ·rw[if_neg (by intro z;exact h (b.mp z)),if_neg h,e,r,c _ h]
  omega
lemma ute (p:BiPoly K) (s:K[X]):
  (p.eval s).eval 0=(residue p).eval (s.eval 0):=by
 rw[residue,eval_map]
 exact(eval₂_at_apply (p:=p) (evalRingHom 0) s).symm
lemma lq0 (p q:BiPoly K) (s:K[X]) (a:p.eval s≠0):
  0< ulg p q s ↔
   (residue p).eval (s.eval 0)=0/\(residue q).eval (s.eval 0)=0:=by
 have e (p:K[X]) (pn:p≠0):
   0< rootMultiplicity 0 p↔p.eval 0=0:=by
  rw[←Nat.succ_le_iff,le_rootMultiplicity_iff pn,pow_one,dvd_iff_isRoot]
  rfl
 rw[←ute,←ute]
 unfold ulg
 by_cases z:q.eval s=0
 ·rw[if_pos z,e _ a,z,eval_zero];simp
 ·rw[if_neg z,lt_min_iff,e _ a,e _ z]
lemma hRA (p:BiPoly K) (y:K):
  Oi (tU 0 y p) 1↔(residue p).eval y=0:=by
 have s:((tU 0 y p).coeff 0).eval 0=(residue p).eval y:=by
  unfold tU
  have f:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
   apply RingHom.ext
   intro a
   change a.comp (C (0:K)+X)=a
   simp
  rw[f,Polynomial.map_id,coeff_zero_eq_eval_zero,eval_comp]
  simpa using ute p (C y)
 constructor
 ·intro h
  rw[←s,←coeff_zero_eq_eval_zero]
  exact h 0 0 (by decide)
 ·intro h i j d
  have b:i=0:=by omega
  have c:j=0:=by omega
  subst i
  subst j
  rwa [coeff_zero_eq_eval_zero,s]
private lemma hEz (p:BiPoly K) (a:p≠0):afW p≠0:=by
 intro e
 apply a
 apply Polynomial.ext
 intro j
 have v:=congrArg (fun p:BiPoly K=> p.coeff j) e
 rw[aUF,coeff_zero,mul_eq_zero] at v
 exact v.resolve_left (pow_ne_zero _ X_ne_zero)
private lemma ehe (p:BiPoly K) (a:p≠0) (y:K):
  tU 0 y p≠0:=by
 have b:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
  apply RingHom.ext
  intro q
  change q.comp (C (0:K)+X)=q
  simp
 unfold tU
 rw[b,Polynomial.map_id]
 have e:C (C y:K[X])+X=X+C (C y):=add_comm _ _
 rw[e,←taylor_apply]
 exact fun v=> a ((taylorEquiv (C y)).injective (by simpa using v))
lemma l60 (p q:BiPoly K) (d:p≠0) (f:q≠0)
  (y:K) (j:(residue p).eval y=0) (k:(residue q).eval y=0):
  ∃ (m:ℕ) (v w:BiPoly K),0< m ∧
   Oi (tU 0 y p) m/\Oi (tU 0 y q) m ∧
   (¬Oi (tU 0 y p) (m+1)∨¬Oi (tU 0 y q) (m+1)) ∧
   afW (tU 0 y p)=C (X:K[X])^m*v/\afW (tU 0 y q)=C (X:K[X])^m*w ∧
   v≠0/\w≠0 ∧
   ∀ s u:K[X],s=C y+X*u->p.eval s≠0 →
    v.eval u≠0/\ulg p q s=m+ulg v w u:=by
 obtain⟨m,v,w,c,l,n,h,a,b,_⟩:=lq1
  (tU 0 y p) (tU 0 y q) (ehe p d y)
  (ehe q f y) ((hRA p y).mpr j)
  ((hRA q y).mpr k)
 have r:v≠0:=by
  intro e
  apply hEz _ (ehe p d y)
  rw[a,e,mul_zero]
 have t:w≠0:=by
  intro e
  apply hEz _ (ehe q f y)
  rw[b,e,mul_zero]
 refine⟨m,v,w,c,l,n,h,a,b,r,t,?_⟩
 intro s u g o
 exact hJF p q v w s u m y g o a b
end
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
local notation (priority:= high) "X" => Polynomial.X
namespace SV
variable (x:K)
section
def Xd (x:K):K[X]→+*K[X]:=(taylorAlgHom x).toRingHom
def move (x:K):FractionRing K[X]→+*FractionRing K[X]:=
 IsFractionRing.lift (g:=(φ).comp (Xd x)) (by
   intro a b h;exact(taylorEquiv x).injective ((IsFractionRing.injective K[X] E) h))
omit [CharP K 2] in
lemma aWU (a:K[X]):move x (φ a)=φ (taylor x a):=by
  unfold move
  exact IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=(φ).comp (Xd x))
   (by intro a b h;exact(taylorEquiv x).injective ((IsFractionRing.injective K[X] E) h)) a
omit [CharP K 2] in
lemma fta (A:K[X]) (k:ℕ):hasseDeriv k (taylor x A)=taylor x (hasseDeriv k A):=by
 apply Polynomial.ext
 intro i
 rw[hasseDeriv_coeff,taylor_coeff,taylor_coeff,
  ←LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,Nat.choose_symm_add,
  nsmul_eq_mul,eval_mul,eval_natCast]
include N in
lemma u4s (y:E):
  move x (d.d1 y)=d.d1 (move x y) ∧
  move x (d.d2 y)=d.d2 (move x y):=by
 obtain⟨a,b,m,e⟩:=IsFractionRing.div_surjective K[X] y
 have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr
    (nonZeroDivisors.ne_zero m)
 have c:φ b*y=φ a:=by rw[←e,mul_div_cancel₀ _ n]
 have j:φ (taylor x b)*move x y=φ (taylor x a):=by
  rw[←aWU,←aWU,←map_mul,c]
 have l:φ (taylor x b)≠0:=by rw[←aWU];exact(_root_.map_ne_zero _).mpr n
 have k:=congrArg (move x) (congrArg d.d1 c)
 have f:=congrArg d.d1 j
 rw[d.m1,N.map1,N.map1,map_add,map_mul,map_mul,aWU,aWU,aWU] at k
 rw[d.m1,N.map1,N.map1] at f
 simp only[fta] at f
 have s:=mul_left_cancel₀ l (add_right_cancel (k.trans f.symm))
 refine⟨s,?_⟩
 have g:=congrArg (move x) (congrArg d.d2 c)
 have h:=congrArg d.d2 j
 rw[d.m2,N.map2,N.map1,N.map2] at g
 simp only[map_add,map_mul,aWU,s] at g
 rw[d.m2,N.map2,N.map1,N.map2] at h
 simp only[fta] at h
 exact mul_left_cancel₀ l (add_right_cancel (add_right_cancel (g.trans h.symm)))
lemma fN7 {g:K[X]} {n:ℕ} (h:high n (move x (φ g))):
   (X-C x)^n∣g:=by
  rw[aWU] at h
  obtain⟨a,b,d,e⟩:=h
  rw[←map_mul] at e
  have f:b*taylor x g=X^n*a:=IsFractionRing.injective _ _ e
  have c:IsCoprime X b:=irreducible_X.coprime_iff_not_dvd.mpr (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact d)
  exact(Ew.uqU _ _ _).mp (c.pow_left.dvd_of_dvd_mul_left ⟨a,f⟩)
lemma iM5 [IsAlgClosed K] {T g:K[X]} (b:T≠0)
  (h:∀x:K,T.eval x=0->high (2*rootMultiplicity x T) (move x (φ g))):
  T^2∣g:=by
  by_cases c:g=0
  ·exact c.symm ▸ (dvd_zero _)
  apply(IsAlgClosed.splits _).dvd_of_roots_le_roots (pow_ne_zero _ b)
  apply Multiset.le_iff_count.mpr
  intro a
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero b b)]
  by_cases z:T.eval a=0
  ·rw[←two_mul,le_rootMultiplicity_iff c];exact fN7 _ (h a z)
  ·rw[rootMultiplicity_eq_zero z];simp
open ufD
lemma hHI [IsAlgClosed K] {r b T G:K[X]} {d c:ℕ} {v:FractionRing K[X]}
  (h:T≠0) (a:IsCoprime T r)
  (e:φ G*φ r^(2*d)=φ b^(2*c)*v)
  (f:∀x:K,T.eval x=0->high (2*rootMultiplicity x T) (move x v)):
  b0w r b T d c v:=by
  refine⟨G,?_,e⟩
  apply(show IsCoprime (T^2) (r^(2*d)) from a.pow).dvd_of_dvd_mul_right
  apply iM5 h
  intro x g
  rw[map_mul,map_pow,e,map_mul,←map_pow,aWU]
  simpa only[zero_add] using (high.basic (taylor x (b^(2*c)))).mul (f x g)
end
section
local notation "V("y")" => eval₂RingHom φ y
local notation "χ" => Xd x
omit [CharP K 2] in
lemma aSW (y:E) (A:BiPoly K):
  move x (V(y) A)=V(move x y) (A.map χ):=by
  induction A using Polynomial.induction_on' with
  | add a b ha hb=> rw[map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n a=>
   rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,evC,evX,map_mul,map_pow,aWU,
     Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,evC,evX]
   rfl
omit [CharP K 2] in
lemma dHe (A:BiPoly K):(KN A).map χ=KN (A.map χ):=by
  apply Polynomial.ext
  intro i
  rw[coeff_map,coeff_dXBi,coeff_dXBi,coeff_map]
  exact(taylor_derivative _ _).symm.symm
omit [CharP K 2] in
lemma iW8 (A:BiPoly K):(ayn A).map χ=ayn (A.map χ):=by
  apply Polynomial.ext
  intro i
  rw[coeff_map,upm,upm,coeff_map]
  exact(fta x _ _).symm
def bQA (h f:BiPoly K):=f+X*KN h
def bQ0 (h f A:BiPoly K):=J51 h f A+(KN h)^2*A
omit [CharP K 2] in
lemma fOl (h f:BiPoly K):
  (R51 h f).map χ=
  R51 (h.map χ) (f.map χ)+C (C x)*bQA (h.map χ) (f.map χ):=by
  have e:χ X=X+C x:=taylor_X _
  simp only[R51,bQA,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,e,map_add,dHe]
  ring
lemma izX (h f:BiPoly K):
  (S51 h f).map χ=
  S51 (h.map χ) (f.map χ)+bQ0 (h.map χ) (f.map χ)
    (C (C x)*bQA (h.map χ) (f.map χ)):=by
 have a:(S51 h f).map χ=bQ0 (h.map χ) (f.map χ) ((R51 h f).map χ):=by
  simp only[S51,bQ0,J51,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    dHe,iW8,←derivative_map,←hasseDeriv_map]
 rw[a,fOl]
 simp only[bQ0,S51,fjk,mul_add];ring
lemma jRx (h f:BiPoly K) (y:E):
  move x (V(y) (R51 h f))=V(move x y) (R51 (h.map χ) (f.map χ))+
   V(move x y) (C (C x)*bQA (h.map χ) (f.map χ)):=by
  rw[aSW,fOl,map_add]
include N in
lemma iGQ (h f:BiPoly K) (y:E):
  move x (uiC h f d y)=uiC (h.map χ) (f.map χ) d (move x y)+
   V(move x y) (bQ0 (h.map χ) (f.map χ)
    (C (C x)*bQA (h.map χ) (f.map χ))):=by
  simp only[uiC,«Z»,map_add,map_mul,map_pow,(u4s N x y).2,aSW,izX,add_assoc]
lemma fQM {h f:BiPoly K} (p:Plane51 h f):Plane51 (h.map χ) (f.map χ):=by
  constructor
  ·rw[derivative_map,p.hy,Polynomial.map_zero]
  ·rw[←dHe,p.fx,Polynomial.map_zero]
  ·rw[derivative_map,p.fy,dHe]
lemma iWW {h f:BiPoly K} (p:Plane51 h f):
  KN (C (C x)*bQA h f)=0/\(C (C x)*bQA h f).derivative=0:=by
  have q:(KN h).derivative=0:=by rw[←dxy,p.hy,a2v]
  simp only[bQA,ar0,aEX,dxC,dxX,p.fx,dx2,derivative_mul,derivative_add,
   derivative_C,p.fy,derivative_X,q,map_zero,mul_zero,zero_mul,add_zero,zero_add,one_mul,
   CharTwo.add_self_eq_zero,and_self]
lemma i1n {A:BiPoly K} (h f:BiPoly K) (a:KN A=0/\A.derivative=0):
  KN (bQ0 h f A)=0/\(bQ0 h f A).derivative=0:=by
 simp only[bQ0,J51,a.2,a2v,mul_zero,add_zero]
 simp only[aEX,derivative_add,ar0,derivative_mul,brd,a1A,gzA,c1u,gzD,hcomm,
   a.1,a.2,ezf,map_zero,zero_mul,mul_zero,add_zero,and_self]
end
end SV
namespace ufD
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" => awl K L
variable [CharP L 2]
section
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {h f:BiPoly K} {r b m:K[X]} {y:FractionRing K[X]} {D ws R W:ℕ}
include N NL in
lemma aQ6.lMV (u:aQ6 d h f r m b y D ws R W):
  Nonempty (aQ6 dL (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (σ y) D ws R W):=by
  refine⟨⟨μ u.a,μ u.e,μ u.g,natDegree_map_le.trans u.bd,natDegree_map_le.trans u.ad,
    natDegree_map_le.trans u.ed,natDegree_map_le.trans u.gd,?_,?_,?_⟩⟩
  ·simpa only[map_mul,map_add,unS] using congrArg (σ) u.ae
  ·simpa only[map_mul,map_pow,unS,urU,fjp] using congrArg (σ) u.er
  ·simpa only[map_mul,map_pow,unS,hyT N NL] using congrArg (σ) u.gw
open SV
namespace agW
def cxz (T:K[X]) (v:E):= ∀x:K,T.eval x=0->high (2*rootMultiplicity x T) (move x v)
def eB4 (q:agW) (h f:BiPoly K) (r m T₀ b:K[X]) (y z:E) (a:q.space K):=
 let F:=q.family h f r m
 cxz T₀ (F.out y z a)/\cxz b (F.four y a)
variable {q:agW} {T₀ T₁:K[X]}
open SV
omit [CharP K 2] in
lemma mkd {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (A:M→ₗ[K] K[X]) {B:K[X]} (b:B≠0):
  azi K B.natDegree (fun u=>B∣A u):=by
 let p:=normalize B
 have mp:p.Monic:=monic_normalize b
 let f:Fin B.natDegree->M→ₗ[K] K:=fun i=>
  (lcoeff K i.val).comp ((modByMonicHom p).comp A)
 have h:=azi.aiJ (Fin B.natDegree) f
 rw[Fintype.card_fin] at h
 refine h.map ?_
 intro a c
 rw[←normalize_dvd_iff,←modByMonic_eq_zero_iff_dvd mp]
 by_contra n
 have d:=natDegree_lt_natDegree n (degree_modByMonic_lt (A a) mp)
 rw[show p=normalize B from rfl,natDegree_normalize] at d
 exact leadingCoeff_ne_zero.mpr n (c ⟨_,d⟩)
lemma ler {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (A:M→ₗ[K] K[X]) (b:∀u,(A u).derivative=0) {t:K[X]} (n:t≠0) (l:ℕ):
  azi K (l*t.natDegree) (fun u=>t^(2*l)∣A u):=by
 have e:2≠(0:ℕ):=by decide
 let B:=contract 2 (t^2)
 have f:expand K 2 B=t^2:=by
  refine expand_contract 2 ?_ e
  rw[pow_two,derivative_mul,mul_comm _ t,CharTwo.add_self_eq_zero]
 have g:B≠0:=by
  intro z
  rw[z,map_zero] at f
  exact pow_ne_zero _ n f.symm
 have k:B.natDegree=t.natDegree:=by
  have d:=congrArg natDegree f
  rw[natDegree_expand,natDegree_pow] at d
  omega
 let C:M→ₗ[K] K[X]:={
  toFun:=fun a=>contract 2 (A a)
  map_add':=by intro u v;rw[map_add,contract_add e]
  map_smul':=by
   intro c u
   rw[map_smul,RingHom.id_apply]
   ext i
   rw[coeff_contract e,smul_eq_C_mul,smul_eq_C_mul,coeff_C_mul,coeff_C_mul,coeff_contract e]}
 have h:=mkd C (pow_ne_zero l g)
 rw[natDegree_pow,k] at h
 refine h.map ?_
 intro u m
 have j:=map_dvd (expand K 2) m
 change expand K 2 (B^l)∣expand K 2 (contract 2 (A u)) at j
 rwa [map_pow,f,←pow_mul,expand_contract 2 (b u) e] at j
/-- The last pair of a2m has degree at most b4Z. The padding
    test for those two a2m therefore uses only the first aaD
    entries of the triangular budget. -/
lemma constrain [IsAlgClosed K] (p:aQ6 d h f r m b y q.D q.ws q.R q.W)
  {t:K[X]} (o:t∣b) (C:r≠0)
  (n₀:T₀≠0) (n₁:T₁≠0)
  (j:IsCoprime T₀ (r*t)) (k:IsCoprime T₁ (r*t))
  (a:q.space K) (n:q.dFt t a)
  (l:q.eB4 h f r m T₀ T₁ y (uiC h f d y) a):
  q.constraints h f r m b (T₀*t^68) (T₁*t^68) y (uiC h f d y) a:=by
  have c {T G:K[X]} {mr mb:ℕ} {v:E} (tn:T≠0) (XA:IsCoprime T (r*t))
    (eq:φ G*φ r^(2*mr)=φ b^(2*mb)*v) (g:t^(2*68)∣G) (hh:cxz T v):
    b0w r b (T*t^68) mr mb v:=by
   obtain⟨F,s,u⟩:=hHI tn XA.of_mul_right_left eq hh
   have A:φ F*φ r^(2*mr)=φ G*φ r^(2*mr):=u.trans eq.symm
   have e:F=G:=IsFractionRing.injective K[X] E (mul_right_cancel₀
    (pow_ne_zero _ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr C)) A)
   subst F
   refine⟨G,?_,eq⟩
   rw[mul_pow,←pow_mul,show 68*2=2*68 by decide]
   exact(show IsCoprime (T^2) (t^(2*68)) from XA.of_mul_right_right.pow).mul_dvd s g
  obtain⟨G,z,w⟩:=q.out p a o n
  obtain⟨J,B,x⟩:=q.four p a o n
  exact⟨c n₀ j w z l.1,c n₁ k x B l.2⟩
end agW
end
section
omit [CharP K 2] [CharP L 2] in
lemma iGt [IsGalois K L] (P:L[X])
  (a:∀s:L≃ₐ[K]L,P.map s.toRingEquiv.toRingHom=P):
  ∃A:K[X],A.map ι=P:=by
  apply(lifts_iff_set_range P).mp
  apply(lifts_iff_coeff_lifts P).mpr
  intro i
  apply(InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro s
  have e:=congrArg (fun q:L[X]=>q.coeff i) (a s)
  rw[coeff_map] at e
  exact e
def bz7 (V:Finset L) (w:L->ℕ):L[X]:= ∏x∈V,(X-C x)^w x
omit [CharP L 2] in
lemma Ox (V:Finset L) (w:L->ℕ):bz7 V w≠0:=
 Finset.prod_ne_zero_iff.mpr (fun x _=> pow_ne_zero _ (X_sub_C_ne_zero x))
omit [CharP L 2] in
lemma ada (V:Finset L) (w:L->ℕ):
  (bz7 V w).natDegree=∑x∈V,w x:=by
  rw[bz7,natDegree_prod V (fun x=>(X-C x)^w x) (fun x _=>pow_ne_zero _ (X_sub_C_ne_zero x))]
  simp only[natDegree_pow,natDegree_X_sub_C,mul_one]
omit [CharP L 2] in
lemma iGA (V:Finset L) (w:L->ℕ) (x:L):
  rootMultiplicity x (bz7 V w)=if x∈V then w x else 0:=by
  induction V using Finset.induction_on with
  | empty=>simp[bz7]
  | @insert a V ha ih=>
   have c:bz7 (insert a V) w=(X-C a)^w a*bz7 V w:=Finset.prod_insert ha
   rw[c,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) (Ox V w)),ih]
   by_cases b:x=a
   ·subst a
    simp[ha,rootMultiplicity_X_sub_C_pow]
   ·have z:¬IsRoot ((X-C a)^w a) x:=by
     rw[IsRoot,eval_pow,eval_sub,eval_X,eval_C];exact pow_ne_zero _ (sub_ne_zero.mpr b)
    rw[rootMultiplicity_eq_zero z,zero_add];simp[b]
omit [CharP K 2] [CharP L 2] in
lemma iGy (V:Finset L) (w:L->ℕ)
  (a:∀s:L≃ₐ[K]L,∀x∈V,s x∈V/\w (s x)=w x)
  (s:L≃ₐ[K]L):
  (bz7 V w).map s.toRingEquiv.toRingHom=bz7 V w:=by
  unfold bz7
  rw[Polynomial.map_prod]
  apply Finset.prod_bij (fun i _=>s i)
  ·exact fun i c=>(a s i c).1
  ·exact fun _ _ _ _ h=>s.injective h
  ·intro x b
   exact⟨s.symm x,(a s.symm x b).1,s.apply_symm_apply x⟩
  ·intro x b
   rw[(a s x b).2,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
   rfl
omit [CharP K 2] [CharP L 2] in
lemma amW [IsGalois K L] (V:Finset L) (w:L->ℕ)
  (b:∀s:L≃ₐ[K]L,∀x∈V,s x∈V/\w (s x)=w x):
  ∃A:K[X],A≠0/\A.natDegree=∑x∈V,w x ∧
    ∀x:L,rootMultiplicity x (A.map ι)=if x∈V then w x else 0:=by
  obtain⟨A,a⟩:=iGt (bz7 V w) (iGy V w b)
  refine⟨A,?_,?_,by rw[a];exact iGA V w⟩
  ·intro z;rw[z,Polynomial.map_zero] at a
   exact Ox V w a.symm
  ·rw[←natDegree_map_eq_of_injective (ι).injective,a,ada]
open SV
lemma bbW [IsGalois K L] [IsAlgClosed L] (r:K[X]) (V:Finset L) (w:L->ℕ)
  (c:∀s:L≃ₐ[K]L,∀x∈V,s x∈V/\w (s x)=w x)
  (b:∀x∈V,(μ r).eval x≠0):
  ∃A:K[X],A≠0/\IsCoprime A r/\A.natDegree=∑x∈V,w x ∧
    ∀z:EL,(∀x∈V,high (2*w x) (move x z))->agW.cxz (μ A) z:=by
  obtain⟨A,f,j,d⟩:=amW V w c
  have a (x:L) (e:(μ A).eval x=0):x∈V:=by
   have h:0< rootMultiplicity x (A.map ι):=(rootMultiplicity_pos (Polynomial.map_ne_zero f)).mpr e
   rw[d] at h
   by_contra m
   rw[if_neg m] at h
   exact(lt_irrefl _ h)
  refine⟨A,f,?_,j,?_⟩
  ·rw[Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
   simp only[aeval_def,eval₂_eq_eval_map]
   intro x
   exact or_iff_not_imp_left.mpr fun h=>b x (a x (not_not.mp h))
  ·intro z l x k
   have g:=a x k
   rw[coe_mapRingHom,d,if_pos g]
   exact l x g
end
section
open SV
structure Bill (K L:Type) [Field K] [Field L] [Algebra K L] where
 GA:Finset L
 mass:L->ℕ
 rate:L->ℕ
 invariant: ∀s:L≃ₐ[K]L,∀x∈GA,s x∈GA/\mass (s x)=mass x/\rate (s x)=rate x
namespace Bill
variable (b:Bill K L)
def scale (i:ℕ) (x:L):=b.mass x-i*b.rate x
def f9w (r:K[X]) (S T:ℕ):=
 (∀x∈b.GA,(μ r).eval x≠0)/\S≤∑x∈b.GA,b.mass x ∧
 ∑x∈b.GA,b.rate x≤ T
def iMA (i:ℕ) (z:EL):=
 ∀x∈b.GA,high (2*(b.scale i x)) (move x z)
lemma realize [IsGalois K L] [IsAlgClosed L] {r:K[X]} {S T:ℕ}
  (kO:b.f9w r S T) (i:ℕ):
  ∃A:K[X],A≠0/\IsCoprime A r/\S-i*T≤ A.natDegree ∧
    ∀z:EL,b.iMA i z->agW.cxz (μ A) z:=by
  have c: ∀s:L≃ₐ[K]L,∀x∈b.GA,s x∈b.GA/\b.scale i (s x)=b.scale i x:=by
   intro s x h
   obtain⟨o,m,d⟩:=b.invariant s x h
   exact⟨o,by simp only[scale,m,d]⟩
  obtain⟨A,g,e,f,a⟩:=bbW r b.GA _ c kO.1
  refine⟨A,g,e,?_,a⟩
  rw[f,Nat.sub_le_iff_le_add]
  apply kO.2.1.trans
  refine le_trans ?_ (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ kO.2.2))
  rw[Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  unfold scale
  omega
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
end Bill
end
end ufD
section
local notation "V("y")" => eval₂RingHom φ y
namespace ufD
open SV
section
structure aSY (L:Type) [Field L] (I J:Type) where
 rows:Finset J
 site:J->L
 plot:J->bm7 L I
namespace aSY
variable {I J:Type} (P:aSY K I J)
def cost:= ∑i∈P.rows,(P.plot i).cost
def provides (h f:BiPoly K) (d:Om E) (y:E) (x:K) (m t:ℕ):=
  let b:=h.map (Xd x)
  let a:=f.map (Xd x)
  ∃i∈P.rows,P.site i=x/\(P.plot i).cxW (R51 b a) (move x y)
   (uiC b a d (move x y)) m t
end aSY
lemma b2p [IsAlgClosed K] (P:K[X]) (h:P.derivative=0): ∃Q,P=Q^2:=by
  have c: ∀n,∃Q:K[X],monomial n (P.coeff n)=Q^2:=by
   intro n
   by_cases f:n%2=0
   ·obtain⟨x,e⟩:=IsAlgClosed.exists_pow_nat_eq (P.coeff n) (show 0<2 by decide)
    exact⟨monomial (n/2) x,by rw[pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,←pow_two,e]⟩
   ·have e:=congrArg (fun z:K[X]=>z.coeff (n-1)) h
    rw[coeff_derivative,←Nat.cast_succ,show Nat.succ (n-1)=n by omega,CharTwo.natCast_eq_mod,
      show n%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show n-1+1=n by omega] at e
    exact⟨0,by rw[e,map_zero,zero_pow (by decide:(2:ℕ)≠0)]⟩
  have d:∀s:Finset ℕ,∃Q:K[X],(∑n∈s,monomial n (P.coeff n))=Q^2:=by
   intro s
   induction s using Finset.induction_on with
   | empty=> exact⟨0,by simp⟩
   | @insert n s f ih=>
    obtain⟨a,g⟩:=c n
    obtain⟨b,j⟩:=ih
    exact⟨a+b,by rw[Finset.sum_insert f,g,j,CharTwo.add_sq]⟩
  simpa only[←as_sum_support] using d P.support
namespace agW
variable (q:agW) (r m:K[X]) (h f:BiPoly K) (x:K)
def epS (q:agW) (r m:K[X]) (x:K):Box K (q.space K):=fun j k=>{
 toFun:=fun u=>(q.Bk r m j k u).map (Xd x)
 map_add':=by intro u v;rw[map_add,Polynomial.map_add]
 map_smul':=by
  intro a u
  have e:Xd x (C a)=C a:=taylor_C _ _
  rw[map_smul,ufD.a8T,RingHom.id_apply,ufD.a8T,Polynomial.map_mul,map_C,e]
}
def c4x (h f:BiPoly K) (x:K):=
  C (C x)* bQA (h.map (Xd x)) (f.map (Xd x))
def dQj (h f:BiPoly K) (x:K):=
  bQ0 (h.map (Xd x)) (f.map (Xd x)) (c4x h f x)
def cbZ (q:agW) (r m:K[X]) (h f:BiPoly K) (x:K):=
  center (q.epS r m x) (dQj h f x) (c4x h f x)
lemma imM [IsAlgClosed K]:
  SV.aXe (q.epS r m x):=by
  intro j k a
  obtain⟨A,e⟩:=uux b2p _ (q.clean r m j k a).2 (q.clean r m j k a).1
  exact⟨A.map (Xd x),by
   change (q.Bk r m j k a).map (Xd x)=_
   rw[e,Polynomial.map_pow]⟩
lemma icQ [IsAlgClosed K] (p:Plane51 h f):
  SV.aXe (q.cbZ r m h f x):=by
  have w:=iWW x (fQM x p)
  have g:=i1n (h.map (Xd x)) (f.map (Xd x)) w
  apply(q.imM r m x).center
  ·exact uux b2p _ g.2 g.1
  ·exact uux b2p _ w.2 w.1
lemma iOR (a:q.space K) (y:E) (j:Fin 3):
  row (q.epS r m x) a (move x y) (move x (V(y) (R51 h f))) j=
    move x (V(y) (q.bcb h f r m j a)):=by
  change V(move x y) ((q.Bk r m j 0 a).map (Xd x))+
     V(move x y) ((q.Bk r m j 1 a).map (Xd x))*move x (V(y) (R51 h f))=
     move x (V(y) (q.Bk r m j 0 a+R51 h f*q.Bk r m j 1 a))
  rw[map_add,map_mul,map_add,map_mul,←aSW,←aSW,mul_comm _ (move x _)]
include N in
lemma iI4 (a:q.space K) (y:E):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let c:=h.map (Xd x)
  let b:=f.map (Xd x)
  let w:=move x y
  awT (q.cbZ r m h f x) a w (V(w) (R51 c b)) (uiC c b d w)=
   ![move x (F.out y z a),move x (F.four y a)]:=by
  intro F z c b w
  have e:move x (V(y) (R51 h f))+V(w) (c4x h f x)=V(w) (R51 c b):=by
   rw[jRx]
   change _+V(w) (c4x h f x)+V(w) (c4x h f x)=_
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have g:move x z+V(w) (dQj h f x)=uiC c b d w:=by
   unfold z
   rw[iGQ N]
   change _+V(w) (dQj h f x)+V(w) (dQj h f x)=_
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[cbZ,←e,←g,fPm]
  unfold w
  rw[awT]
  simp only[iOR,uoK.out,uoK.four,family,F,map_add,map_mul,map_pow]
  funext i;fin_cases i<;>simp
  ring
end agW
end
namespace aSY
variable {I J:Type} (P:aSY K I J)
variable (q:agW) (r m:K[X]) (h f:BiPoly K) (x:K)
def erX (d:Om E) (i:J) (a:q.space K):=
  let x:=P.site i
  let c:=h.map (Xd x)
  let b:=f.map (Xd x)
  let R:=R51 c b
  ∀(y z:E) (m₀ t:ℕ),(P.plot i).cxW R y z m₀ t →
   ∀j:Fin 2,high (2*(m₀-4*j.val*t)) (awT (q.cbZ r m h f x) a y (V(y) R) z j)
lemma a2o [IsAlgClosed K] (p:Plane51 h f) (d:Om E):
  azi K P.cost (fun a=>∀i∈P.rows,P.erX q r m h f d i a):=by
  apply azi.all P.rows
  intro i _
  exact(P.plot i).a2o (q.cbZ r m h f (P.site i))
   (q.icQ r m h f (P.site i) p)
   (R51 (h.map (Xd (P.site i))) (f.map (Xd (P.site i))))
include N in
lemma hUC (a:q.space K) (b:∀i∈P.rows,P.erX q r m h f d i a) (y:E)
  (M t:ℕ) (g:P.provides h f d y x M t):
  let F:=q.family h f r m
  let z:=uiC h f d y
  high (2*M) (move x (F.out y z a))/\high (2*(M-4*t)) (move x (F.four y a)):=by
  obtain⟨i,c,rfl,s⟩:=g
  have e:=b i c _ _ M t s
  have w:=q.iI4 N r m h f (P.site i) a y
  dsimp only at w
  rw[w] at e
  have A:=e 0
  have B:=e 1
  norm_num at A B
  exact⟨A,B⟩
end aSY
section
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => awl K L
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {I J:Type}
namespace aSY
variable (P:aSY L I J)
def cRO (h f:BiPoly K) (r:K[X]) (a:Om EL) (y:E) (S T:ℕ):=
  ∃b:Bill K L,b.f9w r S T ∧
   ∀x∈b.GA,P.provides (h.map μ) (f.map μ) a (σ y) x (b.mass x) (b.rate x)
variable [IsAlgClosed L] [IsGalois K L]
