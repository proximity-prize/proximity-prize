import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
import ProximityPrize.SubmissionBinaryLower.PrefixLatticeBudget6407
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.Polynomial.Lifts
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
set_option Elab.async false

set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
noncomputable abbrev residue (P:BiPoly K):K[X]:=P.map (evalRingHom 0)
private theorem divide_coefficient_after_blow (P Q:BiPoly K) (m j:ℕ)
  (divided:blow P=C (X:K[X])^m*Q) :
  (X:K[X])^j*P.coeff j=(X:K[X])^m*Q.coeff j:=by
 have h:=congrArg (fun T:BiPoly K=>T.coeff j) divided
 simpa only [blow_coeff,←C_pow,coeff_C_mul] using h
theorem reduced_degree_le (P Q:BiPoly K) (m:ℕ)
  (divided:blow P=C (X:K[X])^m*Q):(residue Q).natDegree≤ m:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j past
 have h:=divide_coefficient_after_blow P Q m j divided
 have split:(X:K[X])^m*((X:K[X])^(j-m)*P.coeff j)=(X:K[X])^m*Q.coeff j:=by
  rw[←mul_assoc,←pow_add,show m+(j-m)=j by omega]
  exact h
 have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) split
 rw[coeff_map]
 change (Q.coeff j).eval 0=0
 rw[←e,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul]
theorem reduced_nonzero_of_exact (P Q:BiPoly K) (m:ℕ)
  (cap:OrdinaryOrder P m) (precise:¬OrdinaryOrder P (m+1))
  (divided:blow P=C (X:K[X])^m*Q):residue Q≠0:=by
 unfold OrdinaryOrder at precise
 push_neg at precise
 obtain ⟨i,j,hij,nz⟩:=precise
 have room:m ≤ i+j:=by by_contra! h; exact nz (cap i j h)
 have eq:m=j+i:=by omega
 have c:=divide_coefficient_after_blow P Q m j divided
 rw[eq,pow_add,mul_assoc] at c
 have cc:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) c
 have h:=congrArg (fun p:K[X] => p.coeff i) cc
 have e:((X:K[X])^i*Q.coeff j).coeff i=(Q.coeff j).coeff 0:=by
  simpa only [zero_add] using (coeff_X_pow_mul (Q.coeff j) i 0)
 rw[e] at h
 intro z
 have e':=congrArg (fun p:K[X] => p.coeff j) z
 simp only[residue,coeff_map,coe_evalRingHom,coeff_zero] at e'
 rw[coeff_zero_eq_eval_zero,e'] at h
 exact nz h
theorem taylor_power_dvd (x:K) (P:K[X]) (n:ℕ) :
  X^n∣taylor x P↔(X-C x)^n∣P:=by
 let e:=taylorEquiv x
 change X^n∣e P↔(X-C x)^n∣P
 have q:e ((X-C x)^n)=X^n:=by
  rw[map_pow]
  change (taylor x (X-C x))^n=X^n
  rw[taylor_X_sub_C]
 rw[←q,map_dvd_iff]
theorem child_fibre_power (Q:BiPoly K) (y:K) (m:ℕ)
  (h:OrdinaryOrder (shiftBi 0 y Q) m):(X-C y)^m∣residue Q:=by
 apply (taylor_power_dvd y _ _).mp
 have e:taylor y (residue Q)=residue (shiftBi 0 y Q):=by
  change taylor y (Q.map (evalRingHom 0))=(shiftBi 0 y Q).map (evalRingHom 0)
  unfold shiftBi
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
 change ((shiftBi 0 y Q).coeff j).eval 0=0
 rw[←coeff_zero_eq_eval_zero,h 0 j (by omega)]
end
section
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem ordinaryOrder_exists (p:BiPoly K) (pn:p≠0) :
  ∃ m,OrdinaryOrder p m∧¬OrdinaryOrder p (m+1):=by
 classical
 have H:∃ j,(p.coeff j)≠0:=by
  by_contra! h
  exact pn (Polynomial.ext fun i => (h i).trans (coeff_zero i).symm)
 obtain ⟨j,hj⟩:=H
 have I:∃ i,(p.coeff j).coeff i≠0:=by
  by_contra! h
  exact hj (Polynomial.ext fun i => (h i).trans (coeff_zero i).symm)
 obtain ⟨i,hi⟩:=I
 have ex:∃ n,¬OrdinaryOrder p (n+1):=⟨i+j,fun h => hi (h i j (by omega))⟩
 refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
 intro u v small
 by_contra ne
 have h:¬OrdinaryOrder p (u+v+1):=fun h => ne (h u v (by omega))
 exact (not_le_of_gt small) (Nat.find_min' ex h)
theorem ordinaryOrder_mono (p:BiPoly K) {m n:ℕ} (le:m≤ n)
  (h:OrdinaryOrder p n):OrdinaryOrder p m :=
 fun i j lt => h i j (lt.trans_le le)
theorem common_order_step (p q:BiPoly K) (pn:p≠0) (qn:q≠0)
  (hp:OrdinaryOrder p 1) (hq:OrdinaryOrder q 1) :
  ∃ (m:ℕ) (v w:BiPoly K),0< m ∧
   OrdinaryOrder p m∧OrdinaryOrder q m ∧
   (¬OrdinaryOrder p (m+1)∨¬OrdinaryOrder q (m+1)) ∧
   blow p=C (X:K[X])^m*v∧blow q=C (X:K[X])^m*w ∧
   ((residue v≠0∧(residue v).natDegree≤ m) ∨
    (residue w≠0∧(residue w).natDegree≤ m)):=by
 obtain ⟨a,oa,ea⟩:=ordinaryOrder_exists p pn
 obtain ⟨b,ob,eb⟩:=ordinaryOrder_exists q qn
 have pa:0< a:=by
  by_contra le
  have z:a=0:=Nat.eq_zero_of_not_pos le
  subst a
  exact ea hp
 have pb:0< b:=by
  by_contra le
  have z:b=0:=Nat.eq_zero_of_not_pos le
  subst b
  exact eb hq
 let m:=min a b
 have ma:OrdinaryOrder p m:=ordinaryOrder_mono p (min_le_left _ _) oa
 have mb:OrdinaryOrder q m:=ordinaryOrder_mono q (min_le_right _ _) ob
 obtain ⟨v,ev⟩:=blow_divisible p m ma
 obtain ⟨w,ew⟩:=blow_divisible q m mb
 have exact₀:¬OrdinaryOrder p (m+1)∨¬OrdinaryOrder q (m+1):=by
  rcases le_total a b with h | h
  ·exact Or.inl (by simpa [m,min_eq_left h] using ea)
  ·exact Or.inr (by simpa [m,min_eq_right h] using eb)
 refine ⟨m,v,w,lt_min pa pb,ma,mb,exact₀,ev,ew,?_⟩
 exact exact₀.elim (fun t => Or.inl
   ⟨reduced_nonzero_of_exact p v m ma t ev,reduced_degree_le p v m ev⟩)
  (fun t => Or.inr ⟨reduced_nonzero_of_exact q w m mb t ew,reduced_degree_le q w m ew⟩)
theorem step_section_eval (p q:BiPoly K) (m:ℕ) (y:K)
  (P U:K[X]) (sec:P=C y+X*U)
  (e:blow (shiftBi 0 y p)=C (X:K[X])^m*q) :
  p.eval P=(X:K[X])^m*q.eval U:=by
 rw[sec]
 have map_zero_translation:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
  apply RingHom.ext
  intro a
  change a.comp (C (0:K)+X)=a
  simp
 have comp:(shiftBi 0 y p).eval (X*U)=p.eval (C y+X*U):=by
  unfold shiftBi
  rw[map_zero_translation,Polynomial.map_id,eval_comp]
  simp
 change (shiftBi 0 y p).comp (C (X:K[X])*X)=C (X:K[X])^m*q at e
 have v:=congrArg (fun p:BiPoly K => p.eval U) e
 rw[eval_comp,eval_mul,eval_C,eval_X,eval_mul,eval_pow,eval_C,comp] at v
 exact v
theorem sum_root_weights (p:BiPoly K) (pure:residue p≠0)
  (sites:Finset K) (weight:K→ℕ)
  (order:∀ y∈sites,OrdinaryOrder (shiftBi 0 y p) (weight y)) :
  (∑ y∈sites,weight y)≤(residue p).natDegree:=by
 have dvd:(∏ x∈sites,(X-C x)^(weight x))∣residue p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ ne
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ne))).pow
  ·exact fun y hy => child_fibre_power p y _ (order y hy)
 have d:=natDegree_le_of_dvd dvd pure
 rw[natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using d
end
section
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def commonEvalOrder (p q:BiPoly K) (s:K[X]):ℕ :=
 if q.eval s=0 then rootMultiplicity 0 (p.eval s)
 else min (rootMultiplicity 0 (p.eval s)) (rootMultiplicity 0 (q.eval s))
theorem evaluation_order_step (p q v w:BiPoly K) (s u:K[X]) (m:ℕ)
  (y:K) (sec:s=C y+X*u) (nonzero:p.eval s≠0)
  (left:blow (shiftBi 0 y p)=C (X:K[X])^m*v)
  (right:blow (shiftBi 0 y q)=C (X:K[X])^m*w) :
  v.eval u≠0∧commonEvalOrder p q s=m+commonEvalOrder v w u:=by
 have l:=step_section_eval p v m y s u sec left
 have r:=step_section_eval q w m y s u sec right
 have nz:v.eval u≠0:=by
  intro j
  exact nonzero (by rw[l,j,mul_zero])
 have mulzero:q.eval s=0↔w.eval u=0:=by
  rw[r,mul_eq_zero]
  simp[pow_ne_zero _ X_ne_zero]
 have orders (a:K[X]) (an:a≠0) :
   rootMultiplicity 0 ((X:K[X])^m*a)=m+rootMultiplicity 0 a:=by
  conv_lhs => rw[mul_comm,←sub_zero (X:K[X]),←C_0]
  rw[rootMultiplicity_mul_X_sub_C_pow an,add_comm]
 refine ⟨nz,?_⟩
 have e:rootMultiplicity 0 (p.eval s)=m+rootMultiplicity 0 (v.eval u) :=
  l.symm ▸ orders _ nz
 unfold commonEvalOrder
 by_cases h:w.eval u=0
 ·simp only[h,mulzero.mpr h,if_true]
  exact e
 ·rw[if_neg (by intro z; exact h (mulzero.mp z)),if_neg h,e,r,orders _ h]
  omega
theorem eval_residue (p:BiPoly K) (s:K[X]) :
  (p.eval s).eval 0=(residue p).eval (s.eval 0):=by
 rw[residue,eval_map]
 exact (eval₂_at_apply (p:=p) (evalRingHom 0) s).symm
theorem common_eval_positive (p q:BiPoly K) (s:K[X]) (nz:p.eval s≠0) :
  0< commonEvalOrder p q s ↔
   (residue p).eval (s.eval 0)=0∧(residue q).eval (s.eval 0)=0:=by
 have e (p:K[X]) (pn:p≠0) :
   0< rootMultiplicity 0 p↔p.eval 0=0:=by
  rw[←Nat.succ_le_iff,le_rootMultiplicity_iff pn,pow_one,dvd_iff_isRoot]
  rfl
 rw[←eval_residue,←eval_residue]
 unfold commonEvalOrder
 by_cases z:q.eval s=0
 ·rw[if_pos z,e _ nz,z,eval_zero]; simp
 ·rw[if_neg z,lt_min_iff,e _ nz,e _ z]
theorem shift_order_one_iff (p:BiPoly K) (y:K) :
  OrdinaryOrder (shiftBi 0 y p) 1↔(residue p).eval y=0:=by
 have s:((shiftBi 0 y p).coeff 0).eval 0=(residue p).eval y:=by
  unfold shiftBi
  have f:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
   apply RingHom.ext
   intro a
   change a.comp (C (0:K)+X)=a
   simp
  rw[f,Polynomial.map_id,coeff_zero_eq_eval_zero,eval_comp]
  simpa using eval_residue p (C y)
 constructor
 ·intro h
  rw[←s,←coeff_zero_eq_eval_zero]
  exact h 0 0 (by decide)
 ·intro h i j le
  have i0:i=0:=by omega
  have j0:j=0:=by omega
  subst i
  subst j
  rwa [coeff_zero_eq_eval_zero,s]
private theorem blow_ne_zero (p:BiPoly K) (pn:p≠0):blow p≠0:=by
 intro e
 apply pn
 apply Polynomial.ext
 intro j
 have v:=congrArg (fun p:BiPoly K => p.coeff j) e
 rw[blow_coeff,coeff_zero,mul_eq_zero] at v
 exact v.resolve_left (pow_ne_zero _ X_ne_zero)
private theorem shift_vertical_ne_zero (p:BiPoly K) (pn:p≠0) (y:K) :
  shiftBi 0 y p≠0:=by
 have zx:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
  apply RingHom.ext
  intro q
  change q.comp (C (0:K)+X)=q
  simp
 unfold shiftBi
 rw[zx,Polynomial.map_id]
 have e:C (C y:K[X])+X=X+C (C y):=add_comm _ _
 rw[e,←taylor_apply]
 exact fun v => pn ((taylorEquiv (C y)).injective (by simpa using v))
theorem normalize_common_residue (p q:BiPoly K) (pn:p≠0) (qn:q≠0)
  (y:K) (hy:(residue p).eval y=0) (ky:(residue q).eval y=0) :
  ∃ (m:ℕ) (v w:BiPoly K),0< m ∧
   OrdinaryOrder (shiftBi 0 y p) m∧OrdinaryOrder (shiftBi 0 y q) m ∧
   (¬OrdinaryOrder (shiftBi 0 y p) (m+1)∨¬OrdinaryOrder (shiftBi 0 y q) (m+1)) ∧
   blow (shiftBi 0 y p)=C (X:K[X])^m*v∧blow (shiftBi 0 y q)=C (X:K[X])^m*w ∧
   v≠0∧w≠0 ∧
   ∀ s u:K[X],s=C y+X*u → p.eval s≠0 →
    v.eval u≠0∧commonEvalOrder p q s=m+commonEvalOrder v w u:=by
 obtain ⟨m,v,w,pos,op,oq,ex,eqp,eqq,_⟩:=common_order_step
  (shiftBi 0 y p) (shiftBi 0 y q) (shift_vertical_ne_zero p pn y)
  (shift_vertical_ne_zero q qn y) ((shift_order_one_iff p y).mpr hy)
  ((shift_order_one_iff q y).mpr ky)
 have vn:v≠0:=by
  intro e
  apply blow_ne_zero _ (shift_vertical_ne_zero p pn y)
  rw[eqp,e,mul_zero]
 have wn:w≠0:=by
  intro e
  apply blow_ne_zero _ (shift_vertical_ne_zero q qn y)
  rw[eqq,e,mul_zero]
 refine ⟨m,v,w,pos,op,oq,ex,eqp,eqq,vn,wn,?_⟩
 intro s u eq sn
 exact evaluation_order_step p q v w s u m y eq sn eqp eqq
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
local notation (priority := high) "X" => Polynomial.X
namespace Grove
variable (x:K)
section
def shifted (x:K):K[X]→+*K[X]:=(taylorAlgHom x).toRingHom
def move (x:K):FractionRing K[X]→+*FractionRing K[X]:=
 IsFractionRing.lift (g:=(φ).comp (shifted x)) (by
   intro a b h;exact (taylorEquiv x).injective ((IsFractionRing.injective K[X] E) h))
omit [CharP K 2] in
theorem move_map (a:K[X]):move x (φ a)=φ (taylor x a):=by
  unfold move
  exact IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=(φ).comp (shifted x))
   (by intro a b h;exact (taylorEquiv x).injective ((IsFractionRing.injective K[X] E) h)) a
omit [CharP K 2] in
theorem hasse_taylor (A:K[X]) (k:ℕ):hasseDeriv k (taylor x A)=taylor x (hasseDeriv k A):=by
 apply Polynomial.ext
 intro i
 rw[hasseDeriv_coeff,taylor_coeff,taylor_coeff,
  ←LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,Nat.choose_symm_add,
  nsmul_eq_mul,eval_mul,eval_natCast]
include N in
theorem move_d12 (y:E):
  move x (d.d1 y)=d.d1 (move x y) ∧
  move x (d.d2 y)=d.d2 (move x y):=by
 obtain ⟨a,b,bn,e⟩:=IsFractionRing.div_surjective K[X] y
 have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr
    (nonZeroDivisors.ne_zero bn)
 have e1:φ b*y=φ a:=by rw[←e,mul_div_cancel₀ _ n]
 have e2:φ (taylor x b)*move x y=φ (taylor x a):=by
  rw[←move_map,←move_map,←map_mul,e1]
 have n':φ (taylor x b)≠0:=by rw[←move_map];exact (_root_.map_ne_zero _).mpr n
 have h1:=congrArg (move x) (congrArg d.d1 e1)
 have h2:=congrArg d.d1 e2
 rw[d.m1,N.map1,N.map1,map_add,map_mul,map_mul,move_map,move_map,move_map] at h1
 rw[d.m1,N.map1,N.map1] at h2
 simp only[hasse_taylor] at h2
 have s:=mul_left_cancel₀ n' (add_right_cancel (h1.trans h2.symm))
 refine ⟨s,?_⟩
 have h3:=congrArg (move x) (congrArg d.d2 e1)
 have h4:=congrArg d.d2 e2
 rw[d.m2,N.map2,N.map1,N.map2] at h3
 simp only[map_add,map_mul,move_map,s] at h3
 rw[d.m2,N.map2,N.map1,N.map2] at h4
 simp only[hasse_taylor] at h4
 exact mul_left_cancel₀ n' (add_right_cancel (add_right_cancel (h3.trans h4.symm)))
theorem high_power {g:K[X]} {n:ℕ} (h:high n (move x (φ g))):
   (X-C x)^n∣g:=by
  rw[move_map] at h
  obtain ⟨a,b,bn,e⟩:=h
  rw[←map_mul] at e
  have e':b*taylor x g=X^n*a:=IsFractionRing.injective _ _ e
  have c:IsCoprime X b:=irreducible_X.coprime_iff_not_dvd.mpr (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact bn)
  exact (B6407Prefix.taylor_power_dvd _ _ _).mp (c.pow_left.dvd_of_dvd_mul_left ⟨a,e'⟩)
theorem high_dvd [IsAlgClosed K] {T g:K[X]} (tn:T≠0)
  (h:∀x:K,T.eval x=0→ high (2*rootMultiplicity x T) (move x (φ g))):
  T^2∣g:=by
  by_cases gn:g=0
  ·exact gn.symm ▸ (dvd_zero _)
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (pow_ne_zero _ tn)
  apply Multiset.le_iff_count.mpr
  intro a
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero tn tn)]
  by_cases z:T.eval a=0
  ·rw[←two_mul,le_rootMultiplicity_iff gn];exact high_power _ (h a z)
  ·rw[rootMultiplicity_eq_zero z];simp
open Move51
theorem contact_of_high [IsAlgClosed K] {r b T G:K[X]} {mr mb:ℕ} {v:FractionRing K[X]}
  (tn:T≠0) (cop:IsCoprime T r)
  (eq:φ G*φ r^(2*mr)=φ b^(2*mb)*v)
  (hh:∀x:K,T.eval x=0→ high (2*rootMultiplicity x T) (move x v)):
  Contact r b T mr mb v:=by
  refine ⟨G,?_,eq⟩
  apply (show IsCoprime (T^2) (r^(2*mr)) from cop.pow).dvd_of_dvd_mul_right
  apply high_dvd tn
  intro x hx
  rw[map_mul,map_pow,eq,map_mul,←map_pow,move_map]
  simpa only [zero_add] using (high.basic (taylor x (b^(2*mb)))).mul (hh x hx)
end
section
local notation "V("y")" => eval₂RingHom φ y
local notation "χ" => shifted x
omit [CharP K 2] in
theorem move_eval (y:E) (A:BiPoly K):
  move x (V(y) A)=V(move x y) (A.map χ):=by
  induction A using Polynomial.induction_on' with
  | add a b ha hb=> rw[map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n a=>
   rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,evC,evX,map_mul,map_pow,move_map,
     Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,evC,evX]
   rfl
omit [CharP K 2] in
theorem moveDx (A:BiPoly K):(dXBi A).map χ=dXBi (A.map χ):=by
  apply Polynomial.ext
  intro i
  rw[coeff_map,coeff_dXBi,coeff_dXBi,coeff_map]
  exact (taylor_derivative _ _).symm.symm
omit [CharP K 2] in
theorem moveHxx (A:BiPoly K):(Hxx51 A).map χ=Hxx51 (A.map χ):=by
  apply Polynomial.ext
  intro i
  rw[coeff_map,coeff_Hxx51,coeff_Hxx51,coeff_map]
  exact (hasse_taylor x _ _).symm
def mShift (h f:BiPoly K):=f+X*dXBi h
def vShift (h f A:BiPoly K):=J51 h f A+(dXBi h)^2*A
omit [CharP K 2] in
theorem moveR_poly (h f:BiPoly K):
  (R51 h f).map χ =
  R51 (h.map χ) (f.map χ)+C (C x)*mShift (h.map χ) (f.map χ):=by
  have e:χ X=X+C x:=taylor_X _
  simp only[R51,mShift,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,e,map_add,moveDx]
  ring
theorem moveS_poly (h f:BiPoly K):
  (S51 h f).map χ =
  S51 (h.map χ) (f.map χ)+vShift (h.map χ) (f.map χ)
    (C (C x)*mShift (h.map χ) (f.map χ)):=by
 have a:(S51 h f).map χ=vShift (h.map χ) (f.map χ) ((R51 h f).map χ):=by
  simp only[S51,vShift,J51,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    moveDx,moveHxx,←derivative_map,←hasseDeriv_map]
 rw[a,moveR_poly]
 simp only[vShift,S51,jadd,mul_add];ring
theorem moveR (h f:BiPoly K) (y:E):
  move x (V(y) (R51 h f))=V(move x y) (R51 (h.map χ) (f.map χ))+
   V(move x y) (C (C x)*mShift (h.map χ) (f.map χ)):=by
  rw[move_eval,moveR_poly,map_add]
include N in
theorem moveValue (h f:BiPoly K) (y:E):
  move x (value51 h f d y)=value51 (h.map χ) (f.map χ) d (move x y)+
   V(move x y) (vShift (h.map χ) (f.map χ)
    (C (C x)*mShift (h.map χ) (f.map χ))):=by
  simp only[value51,«Z»,map_add,map_mul,map_pow,(move_d12 N x y).2,move_eval,moveS_poly,add_assoc]
theorem movePlane {h f:BiPoly K} (p:Plane51 h f):Plane51 (h.map χ) (f.map χ):=by
  constructor
  ·rw[derivative_map,p.hy,Polynomial.map_zero]
  ·rw[←moveDx,p.fx,Polynomial.map_zero]
  ·rw[derivative_map,p.fy,moveDx]
theorem m_clean {h f:BiPoly K} (p:Plane51 h f):
  dXBi (C (C x)*mShift h f)=0∧(C (C x)*mShift h f).derivative=0:=by
  have q:(dXBi h).derivative=0:=by rw[←dxy,p.hy,dxzero]
  simp only[mShift,dXBi_mul,dXBi_add,dxC,dxX,p.fx,dx2,derivative_mul,derivative_add,
   derivative_C,p.fy,derivative_X,q,map_zero,mul_zero,zero_mul,add_zero,zero_add,one_mul,
   CharTwo.add_self_eq_zero,and_self]
theorem v_clean {A:BiPoly K} (h f:BiPoly K) (hp:dXBi A=0∧A.derivative=0):
  dXBi (vShift h f A)=0∧(vShift h f A).derivative=0:=by
 simp only[vShift,J51,hp.2,dxzero,mul_zero,add_zero]
 simp only[dXBi_add,derivative_add,dXBi_mul,derivative_mul,sqdx,sqdy,xx_dx,xx_dy,yy_dx,hcomm,
   hp.1,hp.2,xx_zero,map_zero,zero_mul,mul_zero,add_zero,and_self]
end
end Grove
namespace Move51
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" => liftRat K L
variable [CharP L 2]
section
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {h f:BiPoly K} {r b m:K[X]} {y:FractionRing K[X]} {D ws R W:ℕ}
include N NL in
theorem Travel51.extend51 (u:Travel51 d h f r m b y D ws R W):
  Nonempty (Travel51 dL (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (σ y) D ws R W):=by
  refine ⟨⟨μ u.a,μ u.e,μ u.g,natDegree_map_le.trans u.bd,natDegree_map_le.trans u.ad,
    natDegree_map_le.trans u.ed,natDegree_map_le.trans u.gd,?_,?_,?_⟩⟩
  ·simpa only [map_mul,map_add,liftRat_map] using congrArg (σ) u.ae
  ·simpa only [map_mul,map_pow,liftRat_map,liftRat_eval,mapR] using congrArg (σ) u.er
  ·simpa only [map_mul,map_pow,liftRat_map,liftRat_value N NL] using congrArg (σ) u.gw
open Grove
namespace Layout
def highAt (T:K[X]) (v:E):= ∀x:K,T.eval x=0→ high (2*rootMultiplicity x T) (move x v)
def impact (q:Layout) (h f:BiPoly K) (r m T₀ T₁:K[X]) (y z:E) (a:q.space K):=
 let F:=q.family h f r m
 highAt T₀ (F.out y z a)∧highAt T₁ (F.four y a)
variable {q:Layout} {T₀ T₁:K[X]}
open Grove
omit [CharP K 2] in
theorem remainder54 {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (A:M→ₗ[K] K[X]) {B:K[X]} (bn:B≠0):
  Budget K B.natDegree (fun u=>B∣A u):=by
 let p:=normalize B
 have mp:p.Monic:=monic_normalize bn
 let f:Fin B.natDegree→M→ₗ[K] K:=fun i=>
  (lcoeff K i.val).comp ((modByMonicHom p).comp A)
 have h:=Budget.tests (Fin B.natDegree) f
 rw[Fintype.card_fin] at h
 refine h.map ?_
 intro a ha
 rw[←normalize_dvd_iff,←modByMonic_eq_zero_iff_dvd mp]
 by_contra n
 have d:=natDegree_lt_natDegree n (degree_modByMonic_lt (A a) mp)
 rw[show p=normalize B from rfl,natDegree_normalize] at d
 exact leadingCoeff_ne_zero.mpr n (ha ⟨_,d⟩)
theorem paidEven60 {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (A:M→ₗ[K] K[X]) (flat:∀u,(A u).derivative=0) {t:K[X]} (tn:t≠0) (l:ℕ):
  Budget K (l*t.natDegree) (fun u=>t^(2*l)∣A u):=by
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
 have h:=remainder54 C (pow_ne_zero l bn)
 rw[natDegree_pow,hd] at h
 refine h.map ?_
 intro u hu
 have j:=map_dvd (expand K 2) hu
 change expand K 2 (B^l)∣expand K 2 (contract 2 (A u)) at j
 rwa [map_pow,he,←pow_mul,expand_contract 2 (flat u) nz] at j
/-- The last pair of columns has degree at most seven. The padding
    test for those two columns therefore uses only the first eight
    entries of the triangular budget. -/
theorem pad54 (q:Layout) {t:K[X]} (tn:t≠0)
   (pc:max (2*q.n 2 0) (5+2*q.n 2 1)≤14):
  Budget K (5844*t.natDegree) (q.Padded t):=by
 let n (l:ℕ):=(50-l)*t.natDegree
 let test (j:Fin 3) (k:Fin 2) (l:ℕ) (a:q.space K):Prop:=
   t^(2*(50-l))∣(q.base j k a).coeff (2*(q.n j k-l))
 have col (j:Fin 3) (k:Fin 2) (l:ℕ):Budget K (n l) (test j k l):=by
  let A:q.space K→ₗ[K] K[X]:={
   toFun:=fun a=>(q.base j k a).coeff (2*(q.n j k-l))
   map_add':=by intros;rw[map_add,coeff_add]
   map_smul':=by intros;rw[map_smul,AddMonoidAlgebra.coeff_smul_apply];rfl}
  refine paidEven60 A ?_ tn (50-l)
  intro u
  change ((q.base j k u).coeff _).derivative=0
  rw[←coeff_dXBi,q.base_dx,coeff_zero]
 let v (j:Fin 3) (k:Fin 2) (a:q.space K):Prop:=∀l∈Finset.range 50,test j k l a
 have each (j:Fin 3) (k:Fin 2):Budget K (1275*t.natDegree) (v j k):=by
  have p:=Budget.all (n:=n) (p:=test j k) (Finset.range 50) fun l _=>col j k l
  unfold n at p
  rw[← Finset.sum_mul,triEq,show tri 50=1275 by decide] at p
  exact p
 have row (j:Fin 3):Budget K (2550*t.natDegree)
   (fun a=>∀k∈Finset.univ,v j k a):=by
  have e:=Budget.all (n:=fun _=>1275*t.natDegree) (p:=v j) Finset.univ fun k _=>each j k
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,←mul_assoc] at e
  exact e
 have last (k:Fin 2):Budget K (372*t.natDegree)
    (fun a=>∀l∈Finset.range 8,test 2 k l a):=by
  have p:=Budget.all (n:=n) (p:=test 2 k) (Finset.range 8) fun l _=>col 2 k l
  unfold n at p
  rw[← Finset.sum_mul,show (∑ l∈Finset.range 8,(50-l:ℕ))=372 by decide] at p
  exact p
 have H:=((row 0).add (row 1)).add ((last 0).add (last 1))
 simp only[← Nat.add_mul] at H
 refine H.map ?_
 intro a ha j k l hl
 by_cases sm:q.n j k-l<50
 ·have e:test j k (q.n j k-l) a:=by
   fin_cases j
   ·exact ha.1.1 k (Finset.mem_univ k) _ (Finset.mem_range.mpr sm)
   ·exact ha.1.2 k (Finset.mem_univ k) _ (Finset.mem_range.mpr sm)
   ·have top:∀k:Fin 2,q.n 2 k≤7:=by intro u;fin_cases u<;>norm_num<;>omega
    have lim:q.n 2 k-l<8:=by have:=top k;omega
    fin_cases k
    ·exact ha.2.1 _ (Finset.mem_range.mpr lim)
    ·exact ha.2.2 _ (Finset.mem_range.mpr lim)
  unfold test at e
  rwa [Nat.sub_sub_self hl] at e
 rw[Nat.sub_eq_zero_of_le (le_of_not_gt sm),mul_zero,pow_zero]
 exact one_dvd _
theorem constrain [IsAlgClosed K] (tt:Travel51 d h f r m b y q.D q.ws q.R q.W)
  {t:K[X]} (tb:t∣b) (rn:r≠0)
  (n₀:T₀≠0) (n₁:T₁≠0)
  (c₀:IsCoprime T₀ (r*t)) (c₁:IsCoprime T₁ (r*t))
  (a:q.space K) (pd:q.Padded t a)
  (hig:q.impact h f r m T₀ T₁ y (value51 h f d y) a):
  q.constraints h f r m b (T₀*t^50) (T₁*t^50) y (value51 h f d y) a:=by
  have combine {T G:K[X]} {mr mb:ℕ} {v:E} (tn:T≠0) (cop:IsCoprime T (r*t))
    (eq:φ G*φ r^(2*mr)=φ b^(2*mb)*v) (g:t^(2*50)∣G) (hh:highAt T v):
    Contact r b (T*t^50) mr mb v:=by
   obtain ⟨F,dF,eF⟩:=contact_of_high tn cop.of_mul_right_left eq hh
   have gr:φ F*φ r^(2*mr)=φ G*φ r^(2*mr):=eF.trans eq.symm
   have e:F=G:=IsFractionRing.injective K[X] E (mul_right_cancel₀
    (pow_ne_zero _ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn)) gr)
   subst F
   refine ⟨G,?_,eq⟩
   rw[mul_pow,←pow_mul,show 50*2=2*50 by decide]
   exact (show IsCoprime (T^2) (t^(2*50)) from cop.of_mul_right_right.pow).mul_dvd dF g
  obtain ⟨G,gd,eg⟩:=q.out tt a tb pd
  obtain ⟨J,jd,ej⟩:=q.four tt a tb pd
  exact ⟨combine n₀ c₀ eg gd hig.1,combine n₁ c₁ ej jd hig.2⟩
end Layout
end
section
omit [CharP K 2] [CharP L 2] in
theorem liftFixed [IsGalois K L] (P:L[X])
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
def makeLoc (V:Finset L) (w:L→ℕ):L[X]:= ∏x∈V,(X-C x)^w x
omit [CharP L 2] in
theorem loc_nonzero (V:Finset L) (w:L→ℕ):makeLoc V w≠0:=
 Finset.prod_ne_zero_iff.mpr (fun x _=> pow_ne_zero _ (X_sub_C_ne_zero x))
omit [CharP L 2] in
theorem loc_deg (V:Finset L) (w:L→ℕ):
  (makeLoc V w).natDegree=∑x∈V,w x:=by
  rw[makeLoc,natDegree_prod V (fun x=>(X-C x)^w x) (fun x _=>pow_ne_zero _ (X_sub_C_ne_zero x))]
  simp only[natDegree_pow,natDegree_X_sub_C,mul_one]
omit [CharP L 2] in
theorem loc_order (V:Finset L) (w:L→ℕ) (x:L):
  rootMultiplicity x (makeLoc V w)=if x∈V then w x else 0:=by
  induction V using Finset.induction_on with
  | empty=>simp[makeLoc]
  | @insert a V ha ih=>
   have eq:makeLoc (insert a V) w=(X-C a)^w a*makeLoc V w:=Finset.prod_insert ha
   rw[eq,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) (loc_nonzero V w)),ih]
   by_cases ne:x=a
   ·subst a
    simp[ha,rootMultiplicity_X_sub_C_pow]
   ·have z:¬IsRoot ((X-C a)^w a) x:=by
     rw[IsRoot,eval_pow,eval_sub,eval_X,eval_C];exact pow_ne_zero _ (sub_ne_zero.mpr ne)
    rw[rootMultiplicity_eq_zero z,zero_add];simp[ne]
omit [CharP K 2] [CharP L 2] in
theorem loc_fixed (V:Finset L) (w:L→ℕ)
  (inv:∀s:L≃ₐ[K]L,∀x∈V,s x∈V∧w (s x)=w x)
  (s:L≃ₐ[K]L):
  (makeLoc V w).map s.toRingEquiv.toRingHom=makeLoc V w:=by
  unfold makeLoc
  rw[Polynomial.map_prod]
  apply Finset.prod_bij (fun i _=>s i)
  ·exact fun i hi=>(inv s i hi).1
  ·exact fun _ _ _ _ h=>s.injective h
  ·intro x hx
   exact ⟨s.symm x,(inv s.symm x hx).1,s.apply_symm_apply x⟩
  ·intro x hx
   rw[(inv s x hx).2,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
   rfl
omit [CharP K 2] [CharP L 2] in
theorem locator [IsGalois K L] (V:Finset L) (w:L→ℕ)
  (inv:∀s:L≃ₐ[K]L,∀x∈V,s x∈V∧w (s x)=w x):
  ∃A:K[X],A≠0∧A.natDegree=∑x∈V,w x ∧
    ∀x:L,rootMultiplicity x (A.map ι)=if x∈V then w x else 0:=by
  obtain ⟨A,eq⟩:=liftFixed (makeLoc V w) (loc_fixed V w inv)
  refine ⟨A,?_,?_,by rw[eq];exact loc_order V w⟩
  ·intro z;rw[z,Polynomial.map_zero] at eq
   exact loc_nonzero V w eq.symm
  ·rw[←natDegree_map_eq_of_injective (ι).injective,eq,loc_deg]
open Grove
theorem toll [IsGalois K L] [IsAlgClosed L] (r:K[X]) (V:Finset L) (w:L→ℕ)
  (inv:∀s:L≃ₐ[K]L,∀x∈V,s x∈V∧w (s x)=w x)
  (unit:∀x∈V,(μ r).eval x≠0):
  ∃A:K[X],A≠0∧IsCoprime A r∧A.natDegree=∑x∈V,w x ∧
    ∀z:EL,(∀x∈V,high (2*w x) (move x z))→ Layout.highAt (μ A) z:=by
  obtain ⟨A,an,ad,am⟩:=locator V w inv
  have sub (x:L) (e:(μ A).eval x=0):x∈V:=by
   have h:0< rootMultiplicity x (A.map ι):=(rootMultiplicity_pos (Polynomial.map_ne_zero an)).mpr e
   rw[am] at h
   by_contra no
   rw[if_neg no] at h
   exact (lt_irrefl _ h)
  refine ⟨A,an,?_,ad,?_⟩
  ·rw[Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
   simp only[aeval_def,eval₂_eq_eval_map]
   intro x
   exact or_iff_not_imp_left.mpr fun h=>unit x (sub x (not_not.mp h))
  ·intro z hz x hx
   have ok:=sub x hx
   rw[coe_mapRingHom,am,if_pos ok]
   exact hz x ok
end
section
open Grove
structure Bill (K L:Type) [Field K] [Field L] [Algebra K L] where
 sites:Finset L
 mass:L→ℕ
 rate:L→ℕ
 invariant: ∀s:L≃ₐ[K]L,∀x∈sites,s x∈sites∧mass (s x)=mass x∧rate (s x)=rate x
namespace Bill
variable (b:Bill K L)
def scale (i:ℕ) (x:L):=b.mass x-i*b.rate x
def funded (r:K[X]) (S T:ℕ):=
 (∀x∈b.sites,(μ r).eval x≠0)∧S≤∑x∈b.sites,b.mass x ∧
 ∑x∈b.sites,b.rate x≤ T
def enforces (i:ℕ) (z:EL):=
 ∀x∈b.sites,high (2*(b.scale i x)) (move x z)
theorem realize [IsGalois K L] [IsAlgClosed L] {r:K[X]} {S T:ℕ}
  (fee:b.funded r S T) (i:ℕ):
  ∃A:K[X],A≠0∧IsCoprime A r∧S-i*T≤ A.natDegree ∧
    ∀z:EL,b.enforces i z→ Layout.highAt (μ A) z:=by
  have inv: ∀s:L≃ₐ[K]L,∀x∈b.sites,s x∈b.sites∧b.scale i (s x)=b.scale i x:=by
   intro s x hx
   obtain ⟨o,m,d⟩:=b.invariant s x hx
   exact ⟨o,by simp only[scale,m,d]⟩
  obtain ⟨A,an,ac,ad,atop⟩:=toll r b.sites _ inv fee.1
  refine ⟨A,an,ac,?_,atop⟩
  rw[ad,Nat.sub_le_iff_le_add]
  apply fee.2.1.trans
  refine le_trans ?_ (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ fee.2.2))
  rw[Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  unfold scale
  omega
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
end Bill
end
end Move51
section
local notation "V("y")" => eval₂RingHom φ y
namespace Move51
open Grove
section
structure Planting (L:Type) [Field L] (I J:Type) where
 rows:Finset J
 site:J→ L
 plot:J→ Garden L I
namespace Planting
variable {I J:Type} (P:Planting K I J)
def cost:= ∑i∈P.rows,(P.plot i).cost
def provides (h f:BiPoly K) (d:Hasse E) (y:E) (x:K) (m t:ℕ):=
  let h':=h.map (shifted x)
  let f':=f.map (shifted x)
  ∃i∈P.rows,P.site i=x∧(P.plot i).serves (R51 h' f') (move x y)
   (value51 h' f' d (move x y)) m t
end Planting
theorem root51 [IsAlgClosed K] (P:K[X]) (h:P.derivative=0): ∃Q,P=Q^2:=by
  have term: ∀n,∃Q:K[X],monomial n (P.coeff n)=Q^2:=by
   intro n
   by_cases hn:n%2=0
   ·obtain ⟨x,e⟩:=IsAlgClosed.exists_pow_nat_eq (P.coeff n) (show 0<2 by decide)
    exact ⟨monomial (n/2) x,by rw[pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,←pow_two,e]⟩
   ·have e:=congrArg (fun z:K[X]=>z.coeff (n-1)) h
    rw[coeff_derivative,←Nat.cast_succ,show Nat.succ (n-1)=n by omega,CharTwo.natCast_eq_mod,
      show n%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show n-1+1=n by omega] at e
    exact ⟨0,by rw[e,map_zero,zero_pow (by decide:(2:ℕ)≠0)]⟩
  have all:∀s:Finset ℕ,∃Q:K[X],(∑n∈s,monomial n (P.coeff n))=Q^2:=by
   intro s
   induction s using Finset.induction_on with
   | empty=> exact ⟨0,by simp⟩
   | @insert n s hn ih=>
    obtain ⟨a,ae⟩:=term n
    obtain ⟨b,be⟩:=ih
    exact ⟨a+b,by rw[Finset.sum_insert hn,ae,be,CharTwo.add_sq]⟩
  simpa only [←as_sum_support] using all P.support
namespace Layout
variable (q:Layout) (r m:K[X]) (h f:BiPoly K) (x:K)
def shiftedBox (q:Layout) (r m:K[X]) (x:K):Box K (q.space K):=fun j k=>{
 toFun:=fun u=>(q.pol r m j k u).map (shifted x)
 map_add':=by intro u v;rw[map_add,Polynomial.map_add]
 map_smul':=by
  intro a u
  have e:shifted x (C a)=C a:=taylor_C _ _
  rw[map_smul,Move51.mulScalar,RingHom.id_apply,Move51.mulScalar,Polynomial.map_mul,map_C,e]
}
def WBox (h f:BiPoly K) (x:K):=
  C (C x)* mShift (h.map (shifted x)) (f.map (shifted x))
def GBox (h f:BiPoly K) (x:K):=
  vShift (h.map (shifted x)) (f.map (shifted x)) (WBox h f x)
def translated (q:Layout) (r m:K[X]) (h f:BiPoly K) (x:K):=
  center (q.shiftedBox r m x) (GBox h f x) (WBox h f x)
theorem shiftedSmooth [IsAlgClosed K]:
  Grove.smooth (q.shiftedBox r m x):=by
  intro j k a
  obtain ⟨A,e⟩:=square_of_flat root51 _ (q.clean r m j k a).2 (q.clean r m j k a).1
  exact ⟨A.map (shifted x),by
   change (q.pol r m j k a).map (shifted x)=_
   rw[e,Polynomial.map_pow]⟩
theorem translatedSmooth [IsAlgClosed K] (p:Plane51 h f):
  Grove.smooth (q.translated r m h f x):=by
  have w:=m_clean x (movePlane x p)
  have g:=v_clean (h.map (shifted x)) (f.map (shifted x)) w
  apply (q.shiftedSmooth r m x).center
  ·exact square_of_flat root51 _ g.2 g.1
  ·exact square_of_flat root51 _ w.2 w.1
theorem rowShift (a:q.space K) (y:E) (j:Fin 3):
  row (q.shiftedBox r m x) a (move x y) (move x (V(y) (R51 h f))) j =
    move x (V(y) (q.combined h f r m j a)):=by
  change V(move x y) ((q.pol r m j 0 a).map (shifted x))+
     V(move x y) ((q.pol r m j 1 a).map (shifted x))*move x (V(y) (R51 h f)) =
     move x (V(y) (q.pol r m j 0 a+R51 h f*q.pol r m j 1 a))
  rw[map_add,map_mul,map_add,map_mul,←move_eval,←move_eval,mul_comm _ (move x _)]
include N in
theorem valsShift (a:q.space K) (y:E):
  let F:=q.family h f r m
  let z:=value51 h f d y
  let h':=h.map (shifted x)
  let f':=f.map (shifted x)
  let w:=move x y
  vals (q.translated r m h f x) a w (V(w) (R51 h' f')) (value51 h' f' d w) =
   ![move x (F.out y z a),move x (F.four y a)]:=by
  intro F z h' f' w
  have r0:move x (V(y) (R51 h f))+V(w) (WBox h f x)=V(w) (R51 h' f'):=by
   rw[moveR]
   change _+V(w) (WBox h f x)+V(w) (WBox h f x)=_
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have v0:move x z+V(w) (GBox h f x)=value51 h' f' d w:=by
   unfold z
   rw[moveValue N]
   change _+V(w) (GBox h f x)+V(w) (GBox h f x)=_
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[translated,←r0,←v0,valsCenter]
  unfold w
  rw[vals]
  simp only[rowShift,Five60.out,Five60.four,family,F,map_add,map_mul,map_pow]
  funext i;fin_cases i<;>simp
  ring
end Layout
end
namespace Planting
variable {I J:Type} (P:Planting K I J)
variable (q:Layout) (r m:K[X]) (h f:BiPoly K) (x:K)
def collects (d:Hasse E) (i:J) (a:q.space K):=
  let x:=P.site i
  let h':=h.map (shifted x)
  let f':=f.map (shifted x)
  let R:=R51 h' f'
  ∀(y z:E) (m₀ t:ℕ),(P.plot i).serves R y z m₀ t →
   ∀j:Fin 2,high (2*(m₀-4*j.val*t)) (vals (q.translated r m h f x) a y (V(y) R) z j)
theorem reserve [IsAlgClosed K] (p:Plane51 h f) (d:Hasse E):
  Budget K P.cost (fun a=>∀i∈P.rows,P.collects q r m h f d i a):=by
  apply Budget.all P.rows
  intro i _
  exact (P.plot i).reserve (q.translated r m h f (P.site i))
   (q.translatedSmooth r m h f (P.site i) p)
   (R51 (h.map (shifted (P.site i))) (f.map (shifted (P.site i))))
include N in
theorem yield51 (a:q.space K) (all:∀i∈P.rows,P.collects q r m h f d i a) (y:E)
  (M t:ℕ) (g:P.provides h f d y x M t):
  let F:=q.family h f r m
  let z:=value51 h f d y
  high (2*M) (move x (F.out y z a))∧high (2*(M-4*t)) (move x (F.four y a)):=by
  obtain ⟨i,hi,rfl,s⟩:=g
  have e:=all i hi _ _ M t s
  have w:=q.valsShift N r m h f (P.site i) a y
  dsimp only at w
  rw[w] at e
  have A:=e 0
  have B:=e 1
  norm_num at A B
  exact ⟨A,B⟩
end Planting
section
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => liftRat K L
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {I J:Type}
namespace Planting
variable (P:Planting L I J)
def provided (h f:BiPoly K) (r:K[X]) (dL:Hasse EL) (y:E) (S T:ℕ):=
  ∃b:Bill K L,b.funded r S T ∧
   ∀x∈b.sites,P.provides (h.map μ) (f.map μ) dL (σ y) x (b.mass x) (b.rate x)
variable [IsAlgClosed L] [IsGalois K L]
