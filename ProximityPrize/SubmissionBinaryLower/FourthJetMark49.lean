import ProximityPrize.SubmissionBinaryLower.FourthFactors49
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Measure
variable (m:Measure L)
def low (m:Measure L) (x:Ext L) (r:ℝ):Prop:=x=0∨r≤ m.val x
lemma injective:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
theorem low_poly {p:L[X]} {j:ℕ} (d:cut p j):m.low (emb L p) j:=by
 by_cases z:p=0
 ·exact Or.inl (by rw[z,map_zero])
 right
 rw[m.pol z]
 exact_mod_cast (cut_ord z).mp d
variable {m:Measure L} {x y:Ext L} {a b:ℝ}
lemma low.weaken (h:m.low x a) (le:b≤ a):m.low x b:=h.imp_right (le.trans ·)
lemma low.plus (h:m.low x a) (k:m.low y a):m.low (x+y) a:=m.add h k
lemma low.mul (h:m.low x a) (k:m.low y b):m.low (x*y) (a+b):=by
 by_cases u:x=0
 ·exact Or.inl (by simp[u])
 by_cases v:y=0
 ·exact Or.inl (by simp[v])
 right;rw[m.prod u v];exact add_le_add (h.resolve_left u) (k.resolve_left v)
lemma low.pow (h:m.low x a) (j:ℕ):m.low (x^j) (j*a):=by
 induction j with
 | zero=>
  rw[pow_zero,Nat.cast_zero,zero_mul]
  simpa using m.low_poly (p:=1) (j:=0) (by simp[cut])
 | succ j ih=>
  rw[pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact ih.mul h
lemma low.bound (h:m.low x a) (n:x≠0):a≤ m.val x:=h.resolve_left n
variable (m:Measure L)
def dist (m:Measure L) (p:L[X]) (θ:Ext L):ℝ:=max 0 (m.val (emb L p+θ))
theorem dist_nn (p:L[X]) (θ:Ext L):0≤ m.dist p θ:=le_max_left _ _
theorem dist_symm {p q:L[X]} {j:ℕ} (d:cut (p+q) j)
  (θ:Ext L) (n:emb L p+θ≠0):
  min (j:ℝ) (m.dist q θ)≤ m.dist p θ:=by
 by_cases z:m.val (emb L q+θ)≤0
 ·simp only[dist,max_eq_left z]
  exact (min_le_right _ _).trans (le_max_left _ _)
 have h:m.low (emb L q+θ) (m.dist q θ):=Or.inr (max_le (by linarith) le_rfl)
 have l:=((m.low_poly d).weaken (min_le_left _ _)).plus (h.weaken (min_le_right (j:ℝ) _))
 rw[map_add,add_assoc,←add_assoc (emb L q),CharTwo.add_self_eq_zero,zero_add] at l
 exact (l.bound n).trans (le_max_right _ _)
lemma dist_share {p q:L[X]} {j:ℕ} {θ:Ext L}
  (a:(j:ℝ)< m.dist p θ) (b:(j:ℝ)< m.dist q θ):cut (p+q) (j+1):=by
 let t:=min (m.dist p θ) (m.dist q θ)
 have t0:(j:ℝ)< t:=lt_min a b
 have P:m.low (emb L p+θ) t:=by
  have v:=(lt_max_iff.mp a).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact (min_le_left _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have Q:m.low (emb L q+θ) t:=by
  have v:=(lt_max_iff.mp b).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact (min_le_right _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have w:=P.plus Q
 rw[add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,←map_add] at w
 by_cases z:p+q=0
 ·exact z ▸ dvd_zero _
 have h:=t0.trans_le (w.bound (fun h=>z (injective (by rwa [map_zero]))))
 rw[m.pol z] at h
 exact (cut_ord z).mpr (Nat.succ_le_of_lt (by exact_mod_cast h))
theorem test {c:L} (cn:c≠0) (j:ℕ):
  m.val (emb L (C c*X^j))=j:=by
 have n:C c≠(0:L[X]):=C_ne_zero.mpr cn
 rw[m.pol (mul_ne_zero n (pow_ne_zero _ X_ne_zero))]
 conv_lhs=> rw[←sub_zero (X:L[X]),←C_0]
 simp only[rootMultiplicity_mul_X_sub_C_pow n,rootMultiplicity_C,zero_add,add_zero]
theorem avoid [Infinite L] (p:L[X]) (j:ℕ) (H:BiPoly L) (hn:H≠0) (θ:Fin 4→ Ext L):
  ∃q:L[X],cut (p+q) j∧H.eval q≠0∧∀i,m.dist q (θ i)≤ j:=by
 let u:=fun c:L=>p+C c*X^j
 have inj:Function.Injective u:=by
  intro a b h
  exact C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) (add_left_cancel h))
 let W:=fun i:Fin 4=>{a:L| (j:ℝ)< m.dist (u a) (θ i)}
 have sub (i:Fin 4):(W i).Subsingleton:=by
  intro a ha b hb
  have d:=m.dist_share (p:=u a) (q:=u b) (j:=j) (θ:=θ i) ha hb
  by_contra v
  have h:a+b≠0:=by rwa [←CharTwo.sub_eq_add,sub_ne_zero]
  have n:C (a+b)*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr h) (pow_ne_zero _ X_ne_zero)
  unfold u at d
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←add_mul,←map_add] at d
  have low:=(m.low_poly d).bound (fun z=>n (injective (by rwa [map_zero])))
  rw[m.test h j,Nat.cast_succ] at low
  linarith
 have bad:=(Set.finite_iUnion (fun i=>(sub i).finite)).union
  ((finite_setOfPred_isRoot hn).preimage inj.injOn)
 obtain ⟨a,ok⟩:=bad.exists_notMem
 refine ⟨u a,?_,fun h=>ok (Or.inr h),fun i=>le_of_not_gt (fun h=>ok (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))⟩
 unfold u;rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add];exact dvd_mul_left _ _
end Measure
namespace Factors
variable {g:Curve L} {m:Measure L} {B:ℕ} (f:Factors g m) (s:g.Sect B)
theorem away (i:Fin 4):emb L s.P+f.θ i≠0:=by
 intro z
 have e:=eq_neg_of_add_eq_zero_left z
 rw[CharTwo.neg_eq] at e
 have q:emb L (g.h.eval s.P)=0:=by
  rw[←eval_map_apply,e,f.root]
 exact s.good (Measure.injective (by rwa [map_zero]))
def H (f:Factors g m) (s:g.Sect B) (j:ℕ):ℝ:=
 (if j=0 then 0 else f.V) + ∑i,min (j:ℝ) (m.dist s.P (f.θ i))
def gap (f:Factors g m) (s:g.Sect B) (j:ℕ):ℝ:=f.H s j-s.M j
theorem head:f.H s 0=0:=by
 unfold H
 simp only[Nat.cast_zero,↓reduceIte,zero_add]
 exact Finset.sum_eq_zero (fun i _=>min_eq_left (m.dist_nn _ _))
@[simp] theorem start:f.gap s 0=0:=by rw[gap,f.head,s.zero,Nat.cast_zero,sub_zero]
theorem same {t:g.Sect B} {j:ℕ} (q:cut (s.P+t.P) j):f.gap s j=f.gap t j:=by
 rw[gap,gap,s.same t j q,H,H]
 congr 2
 apply Finset.sum_congr rfl
 intro i _
 exact le_antisymm (le_min (min_le_left _ _) (m.dist_symm (by rwa [add_comm]) _ (f.away t i)))
  (le_min (min_le_left _ _) (m.dist_symm q _ (f.away s i)))
theorem nonneg [Infinite L] (j:ℕ):0≤ f.gap s j:=by
 by_cases z:j=0
 ·rw[z,f.start]
 have hn:g.h≠0:=fun v=>s.good (by rw[v,eval_zero])
 obtain ⟨p,hp,pn,h⟩:=m.avoid s.P j g.h hn f.θ
 have A:cut g.a (Curve.Sect.a g B):=cutB _ _
 have B':cut g.b (Curve.Sect.b g B):=cutB _ _
 have d:=((s.cutR.down (s.leR j)).add ((A.mul (hp.pow 4)).down (s.ca j))).add
   ((B'.mul (hp.pow 2)).down (s.cb j))
 rw[←g.h_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at d
 have top:(s.M j:ℝ)≤((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (cut_ord pn).mp d
 rw[gap,H,if_neg z]
 apply sub_nonneg.mpr
 rw[f.val p pn] at top
 apply top.trans
 apply add_le_add le_rfl
 refine Finset.sum_le_sum (fun i _=>le_min (h i) ?_)
 have w:=m.dist_symm hp (f.θ i) (f.away s i)
 rw[min_eq_right (h i)] at w
 exact w
theorem plusV (hp:g.Prim) (S:Finset (g.Sect B))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 0) ↑S):
  (∑t∈S,(t.m 0:ℝ)*f.V)≤4*f.V+1:=by
 have h:(∑t∈S,(t.m 0:ℝ))≤(g.firstCap:ℝ):=by exact_mod_cast Curve.Sect.head_sum hp S inj
 rw[←Finset.sum_mul]
 apply (mul_le_mul_of_nonneg_right h f.zero).trans
 unfold Curve.firstCap
 split_ifs with high
 ·norm_num
 have upper:f.V≤1:=f.cap.trans (by
  split_ifs
  ·norm_num
  exact_mod_cast le_of_not_gt high)
 norm_num;linarith
end Factors
section
variable {g:Curve L} {m:Measure L} {B:ℕ}
lemma Measure.low_deriv (m:Measure L) {p:L[X]} {n:ℕ} (h:cut p n):
  m.low (emb L p.derivative) ((n:ℝ)-1):=by
 apply (m.low_poly h.deriv).weaken
 have e:(n:ℝ)≤((n-1:ℕ):ℝ)+1:=by exact_mod_cast (show n≤ n-1+1 by omega)
 linarith
lemma Measure.any (m:Measure L) (p:L[X]):m.low (emb L p) 0:=by
 simpa using m.low_poly (p:=p) (j:=0) (by simp[cut])
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
def F (f:Factors g m) (i:Fin 4):ℝ:=m.val ((g.f.map (emb L)).eval (f.θ i))-5*min 0 (m.val (f.θ i))
theorem F_nn (i:Fin 4):0≤ f.F i:=by
 let t:=min 0 (m.val (f.θ i))
 have neg:t≤0:=min_le_left _ _
 have x:m.low (f.θ i) t:=Or.inr (min_le_right _ _)
 rw[F,sub_nonneg]
 apply Measure.low.bound _ (f.fn i)
 change m.low _ (5*t)
 simp only[Curve.f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
  eval_mul,eval_add,eval_C,eval_X,eval_pow]
 apply Measure.low.plus
 ·apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·apply Measure.low.plus
     ·exact ((m.any _).mul (x.pow 5)).weaken (by norm_num)
     ·exact ((m.any _).mul (x.pow 4)).weaken (by norm_num;linarith)
    ·exact ((m.any _).mul (x.pow 3)).weaken (by norm_num;linarith)
   ·exact ((m.any _).mul (x.pow 2)).weaken (by norm_num;linarith)
  ·exact ((m.any _).mul x).weaken (by linarith)
 ·exact (m.any _).weaken (by linarith)
theorem shift_eval (i:Fin 4) (z:Ext L) (e:z=emb L s.P+f.θ i):
  (g.f.map (emb L)).eval (f.θ i)=
  emb L (g.h.eval s.P).derivative*z+emb L (g.D s.P)*z^2+emb L g.b.derivative*z^3+
   emb L (g.E s.P)*z^4+emb L g.a.derivative*z^5:=by
 have h:=congrArg (fun p:BiPoly L=>(p.map (emb L)).eval z) s.shift_f
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
  Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
 have k:emb L s.P+z=f.θ i:=by rw[e,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rwa [k,f.root,zero_mul,add_zero] at h
theorem gain (i:Fin 4) (a:0< m.dist s.P (f.θ i)):
  s.fee B (m.dist s.P (f.θ i))+m.dist s.P (f.θ i)-1≤ f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tn:0≤ t:=a.le
 rw[F]
 apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith [min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i)
 rw[f.shift_eval s i z rfl]
 change m.low _ (s.fee B t+t-1)
 apply Measure.low.plus
 ·apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·exact ((m.low_deriv s.cutR).mul zt).weaken (by linarith [s.fee_r tn])
    ·have d:cut (g.D s.P) s.d:=cutB _ _
     exact ((m.low_poly d).mul (zt.pow 2)).weaken (by norm_num;linarith [s.fee_d tn])
   ·have d:cut g.b (Curve.Sect.b g B):=cutB _ _
    exact ((m.low_deriv d).mul (zt.pow 3)).weaken (by norm_num;linarith [s.fee_b tn])
  ·have d:cut (g.E s.P) s.e:=cutB _ _
   exact ((m.low_poly d).mul (zt.pow 4)).weaken (by norm_num;linarith [s.fee_e tn])
 ·have d:cut g.a (Curve.Sect.a g B):=cutB _ _
  exact ((m.low_deriv d).mul (zt.pow 5)).weaken (by norm_num;linarith [s.fee_a tn])
theorem fee_cap (hp:g.Prim) (i:Fin 4):
  5*s.fee B (m.dist s.P (f.θ i))≤4*f.F i+5:=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 ·rw[←z,s.fee_zero];linarith [f.F_nn i]
 linarith [s.small hp pos.le,f.gain s i pos]
end Factors
end
namespace Curve
structure Forest (g:Curve L) (B:ℕ) where
 row: ∀j,Layer g B j
 hp:g.Prim
def plant (g:Curve L) (B:ℕ) (hp:g.Prim):Forest g B:=
 ⟨fun j=>(Layer.exists_layer g hp B j).choose,hp⟩
namespace Forest
variable {g:Curve L} {m:Measure L} {B:ℕ} (p:Forest g B) (f:Factors g m)
def S (p:Forest g B) (j:ℕ):Finset (g.Sect B):=(p.row j).S
def carry (p:Forest g B) (f:Factors g m) (j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*f.gap s j
theorem carry_next [Infinite L] (j:ℕ):
  p.carry f (j+1)≤∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1):=by
 let a:=p.row j
 let b:=p.row (j+1)
 unfold carry S
 rw[←a.group b.S b.pos]
 apply Finset.sum_le_sum
 intro t _
 have bound:(∑s∈Layer.children j b.S t,(s.m (j+1):ℝ))≤ t.m j:=by
  exact_mod_cast Layer.childBound b.S b.pos b.inj t
 apply le_trans _ (mul_le_mul_of_nonneg_right bound (f.nonneg t _))
 rw[Finset.sum_mul]
 apply Finset.sum_le_sum
 intro s hs
 have e:=(Finset.mem_filter.mp hs).2
 exact le_of_eq (congrArg (fun r:ℝ=>(s.m (j+1):ℝ)*r) (f.same s ((s.keyeq t j).mp e)))
def E (p:Forest g B) (j:ℕ):ℝ:=∑s∈p.S j,(s.m j:ℝ)^2
def price (p:Forest g B) (f:Factors g m) (j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*(f.H s (j+1)-f.H s j)
theorem local_eq (s:g.Sect B) (j:ℕ):
  (s.m j:ℝ)^2+(s.m j:ℝ)*f.gap s (j+1)=
  (s.m j:ℝ)*(f.H s (j+1)-f.H s j)+(s.m j:ℝ)*f.gap s j:=by
 rw[Factors.gap,Factors.gap,←s.step,Nat.cast_add];ring
theorem move [Infinite L] (j:ℕ):p.E j+p.carry f (j+1)≤ p.price f j+p.carry f j:=by
 apply le_trans (add_le_add le_rfl (p.carry_next f j))
 rw[E,price,carry,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 exact le_of_eq (Finset.sum_congr rfl (fun s _=>local_eq f s j))
theorem total_le [Infinite L]:
  (∑j∈Finset.range B,p.E j)≤∑j∈Finset.range B,p.price f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,p.E j)+p.carry f n≤∑j∈Finset.range n,p.price f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ]
   linarith [p.move f j]
 have q:0≤ p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right q) (e B)
def root (p:Forest g B) (m:Measure L) (θ:Ext L) (j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*frac j (m.dist s.P θ)
theorem sum_step (j:ℕ):
  p.price f j=(if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+
   ∑i,p.root m (f.θ i) j:=by
 have loc (s:g.Sect B):(s.m j:ℝ)*(f.H s (j+1)-f.H s j)=
  (if j=0 then (s.m j:ℝ)*f.V else 0)+∑i,(s.m j:ℝ)*frac j (m.dist s.P (f.θ i)):=by
   simp only[Factors.H,Nat.succ_ne_zero,ite_false,frac,←Finset.mul_sum,Finset.sum_sub_distrib]
   split_ifs<;>ring
 unfold price
 rw[Finset.sum_congr (s₂:=p.S j) rfl (fun s _=>loc s),Finset.sum_add_distrib,Finset.sum_comm
  (s:=p.S j) (t:=Finset.univ)]
 unfold root
 by_cases z:j=0<;>simp[z]
end Forest
end Curve
namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B:ℕ} (p:Forest g B) (f:Factors g m)
section
theorem one (m:Measure L) (θ:Ext L) (t:g.Sect B) (j:ℕ)
  (best:∀s∈p.S j,m.dist s.P θ≤ m.dist t.P θ):
  p.root m θ j≤(t.m j:ℝ)*frac j (m.dist t.P θ):=by
 by_cases z:∃s∈p.S j,(j:ℝ)< m.dist s.P θ
 ·obtain ⟨s,hs,pos⟩:=z
  have d:s.key j=t.key j:=(s.keyeq t j).mpr (m.dist_share pos (pos.trans_le (best s hs)))
  unfold root
  rw[Finset.sum_eq_single_of_mem s hs]
  ·rw[s.same_m t d]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   unfold frac
   rw[min_eq_left pos.le,min_eq_left (pos.le.trans (best s hs))]
   exact sub_le_sub_right (min_le_min le_rfl (best s hs)) _
  intro a ha ne
  have l:m.dist a.P θ≤ j:=by
   by_contra! h
   exact ne ((p.row j).inj ha hs ((a.keyeq s j).mpr (m.dist_share h pos)))
  rw[frac_eq l,mul_zero]
 push Not at z
 unfold root
 rw[Finset.sum_eq_zero (fun s hs=>by rw[frac_eq (z s hs),mul_zero])]
 exact mul_nonneg (by positivity) (frac_nn _ _)
theorem root_le (i:Fin 4):
  5*(∑j∈Finset.range B,p.root m (f.θ i) j)≤4*f.F i+5:=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (f.fee_cap t p.hp i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i]
theorem total_roots:
  5*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)≤4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4)]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le f i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 exact z
theorem total_price:
  5*(∑j∈Finset.range B,p.price f j)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)≤4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
 have u:=p.total_roots f
 unfold Factors.F at u
 linarith
include f in
theorem budget [Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)≤5 by norm_num)).trans (p.total_price f)
 unfold E at h
 exact_mod_cast h
end
section
def keys (p:Forest g B) (j:ℕ):Finset (List L):=(p.S j).image (fun s=>s.key j)
def words (p:Forest g B):Finset (List L):=(Finset.range B).biUnion p.keys
def units (p:Forest g B) (k:List L):ℕ:=
 if h:∃s∈p.S (k.length-1),s.key (k.length-1)=k then h.choose.m (k.length-1) else 0
theorem units_eval (j:ℕ) (s:g.Sect B) (hs:s∈p.S j):p.units (s.key j)=s.m j:=by
 unfold units;simp only[Sect.key_len,Nat.add_sub_cancel]
 have h:∃t∈p.S j,t.key j=s.key j:=⟨s,hs,rfl⟩
 rw[dif_pos h]
 exact h.choose.same_m s h.choose_spec.2
theorem mem {k:List L} (h:k∈p.words): ∃j,∃s∈p.S j,s.key j=k:=by
 obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp h
 exact ⟨j,Finset.mem_image.mp hj⟩
def deck (p:Forest g B):Deck L where
 keys:=p.words
 wt:=fun k=>10000*p.units k
 pos:=by
  intro k hk
  obtain ⟨j,s,_,rfl⟩:=p.mem hk
  intro h
  have e:=congrArg List.length h
  simp at e
 unit:=by
  intro k hk
  obtain ⟨j,s,hs,rfl⟩:=p.mem hk
  rw[p.units_eval _ _ hs]
  have:=(p.row j).pos s hs
  exact ⟨by omega,⟨2000*s.m j,by ring⟩⟩
theorem sum (F:List L→ℕ):
  (∑k∈p.deck.keys,F k)=∑j∈Finset.range B,∑s∈p.S j,F (s.key j):=by
 have dis:Set.PairwiseDisjoint ↑(Finset.range B) p.keys:=by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro k hk hl
  obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨t,_,e⟩:=Finset.mem_image.mp hl
  exact ne (by simpa using (congrArg List.length e).symm)
 change (∑k∈p.words,F k)=_
 rw[words,Finset.sum_biUnion dis]
 exact Finset.sum_congr rfl (fun j _=>Finset.sum_image (p.row j).inj)
theorem weight (j:ℕ) (s:g.Sect B) (hs:s∈p.S j):
  p.deck.wt (s.key j)=10000*s.m j:=congrArg (10000*·) (p.units_eval _ _ hs)
theorem cost:
  p.deck.cost=10000^2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2):=by
 rw[Deck.cost,p.sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[Finset.mul_sum]
 exact Finset.sum_congr rfl (fun s hs=>by rw[p.weight j s hs,mul_pow])
theorem reward_at (t:g.Sect B) (j:ℕ):
  (∑s∈p.S j,if keyMatches (s.key j) t.P then p.deck.wt (s.key j) else 0)=10000*t.m j:=by
 by_cases z:0< t.m j
 ·obtain ⟨s,hs,e⟩:=(p.row j).cover t z
  change s∈p.S j at hs
  rw[Finset.sum_eq_single_of_mem s hs,if_pos ((s.key_iff t _).mpr e.symm),
   p.weight _ _ hs,s.same_m t e]
  intro u hu ne
  refine if_neg (fun h=>ne ((p.row j).inj hu hs ?_))
  exact ((u.key_iff t j).mp h).symm.trans e.symm
 have h:t.m j=0:=by omega
 rw[h,mul_zero]
 apply Finset.sum_eq_zero
 intro s hs
 refine if_neg (fun a=>?_ )
 have e:=t.same_m s ((s.key_iff t j).mp a)
 exact z (e.symm ▸ (p.row j).pos s hs)
theorem reward (t:g.Sect B):p.deck.reward t.P=10000*t.r:=by
 have total (n:ℕ):(∑j∈Finset.range n,t.m j)=t.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,t.step]
 rw[Deck.reward,p.sum,←t.full,←total,Finset.mul_sum]
 exact Finset.sum_congr rfl (fun j _=>p.reward_at t j)
theorem count (t:g.Sect B):p.deck.count t.P≤ t.r:=by
 suffices q:10000*p.deck.count t.P≤ p.deck.reward t.P by rw[p.reward t] at q;omega
 rw[Deck.count,Deck.reward,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro k hk
 split_ifs
 ·obtain ⟨j,s,hs,rfl⟩:=p.mem hk
  rw[p.weight _ _ hs]
  have:=(p.row j).pos s hs
  omega
 simp
end
end Curve.Forest
section
def bcut (q:BiPoly L) (n:ℕ):Prop:=C (X:L[X])^n∣q
lemma bcut.add {p q:BiPoly L} {n:ℕ} (a:bcut p n) (b:bcut q n):bcut (p+q) n:=dvd_add a b
lemma bcut.mul {p q:BiPoly L} {n j:ℕ} (a:bcut p n) (b:bcut q j):bcut (p*q) (n+j):=by
 unfold bcut;rw[pow_add];exact mul_dvd_mul a b
lemma bcut.pow {p:BiPoly L} {n:ℕ} (a:bcut p n) (k:ℕ):bcut (p^k) (k*n):=by
 unfold bcut;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd a k
lemma bcut.down {p:BiPoly L} {n j:ℕ} (a:bcut p n) (le:j≤ n):bcut p j:=
 dvd_trans (pow_dvd_pow _ le) a
lemma cut.lift {p:L[X]} {n:ℕ} (q:cut p n):bcut (C p) n:=by
 unfold bcut;rw[←map_pow];exact map_dvd C q
lemma bcut.comp {p:BiPoly L} {n:ℕ} (a:bcut p n) (q:BiPoly L):bcut (p.comp q) n:=by
 obtain ⟨r,h⟩:=a
 rw[h,mul_comp,pow_comp,C_comp];exact dvd_mul_right _ _
lemma bcut.see {p:BiPoly L} {n:ℕ} (a:bcut p n) (j:ℕ):cut (p.coeff j) n:=by
 unfold bcut at a
 rw[←map_pow,C_dvd_iff_dvd_coeff] at a
 exact a j
lemma bcut.ord {p:BiPoly L} {n:ℕ} (a:bcut (blow p) n):OrdinaryOrder p n:=by
 intro i j ij
 have v:=a.see j
 rw[blow_coeff] at v
 have u:=X_pow_dvd_iff.mp v (i+j) (by omega)
 rwa [coeff_X_pow_mul] at u
lemma bcut.offset (p:BiPoly L) (r:L[X]) (n:ℕ):
  bcut (p.comp (C (X*r)+C (X:L[X])*X)) n↔bcut (blow p) n:=by
 constructor
 ·intro h
  have e:=h.comp (X-C r)
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,map_mul] at e
  rw[show C (X:L[X])*C r+C X*(X-C r)=C X*X by ring] at e
  exact e
 intro h
 have e:=h.comp (X+C r)
 change bcut ((p.comp (C X*X)).comp _) _ at e
 rw[comp_assoc,mul_comp,C_comp,X_comp] at e
 rw[map_mul,←show C (X:L[X])*(X+C r)=C X*C r+C X*X by ring]
 exact e
lemma xcut {P:L[X]} (f:P.eval 0=0):X∣P:=X_dvd_iff.mpr (by rw[coeff_zero_eq_eval_zero];exact f)
namespace Curve.Sect
variable {g:Curve L} {B:ℕ} (s:g.Sect B)
theorem h_j (j:ℕ) (Z':BiPoly L) (sz:bcut Z' j):
  bcut (g.h.comp (C s.P+Z')) (s.M j):=by
 have h:=congrArg (fun p:BiPoly L=>p.comp Z') s.shift_h
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
 rw[h]
 exact ((s.cutR.lift.down (s.leR j)).add
  (((cutB g.a B).lift.mul (sz.pow 4)).down (s.ca j))).add
   (((cutB g.b B).lift.mul (sz.pow 2)).down (s.cb j))
theorem f_j (j:ℕ) (Z':BiPoly L) (sz:bcut Z' j):
  bcut (g.f.comp (C s.P+Z')+g.h.comp (C s.P+Z')*C s.P.derivative) (s.M j+j-1):=by
 have h:=congrArg (fun p:BiPoly L=>p.comp Z') s.shift_f
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
 rw[h]
 have aa:=s.ca j;have bb:=s.cb j;have rr:=s.leR j;have dp:=s.cd j;have ep:=s.ce j
 have A:cut g.a (a g B):=cutB _ _
 have B':cut g.b (b g B):=cutB _ _
 have D:cut (g.D s.P) s.d:=cutB _ _
 have E:cut (g.E s.P) s.e:=cutB _ _
 exact ((((s.cutR.deriv.lift.mul sz).down (by omega) |>.add
  ((D.lift.mul (sz.pow 2)).down (by omega))).add
  ((B'.deriv.lift.mul (sz.pow 3)).down (by omega))).add
  ((E.lift.mul (sz.pow 4)).down (by omega))).add
  ((A.deriv.lift.mul (sz.pow 5)).down (by omega))
theorem head_exact {n:ℕ} (fit:s.P.eval 0=0)
  (ex:¬OrdinaryOrder g.f (n+1)∨¬OrdinaryOrder g.h (n+1)):s.m 0≤ n:=by
 by_contra! h
 have en:s.m 0=s.M 1:=by simp[m]
 let Z':BiPoly L:=C (X:L[X])*X
 have sz:bcut Z' 1:=by simp[bcut,Z']
 have hh:=(s.h_j 1 Z' sz).down (show n+1≤ s.M 1 by omega)
 have f':=(s.f_j 1 Z' sz).down (show n+1≤ s.M 1+1-1 by omega)
 have ff:bcut (g.f.comp (C s.P+Z')) (n+1):=(dvd_add_left (dvd_mul_of_dvd_left hh _)).mp f'
 unfold Z' at hh ff
 obtain ⟨r,e⟩:=xcut fit
 rw[e] at hh ff
 exact ex.elim (fun h=>h ((bcut.offset g.f r _).mp ff).ord)
  (fun h=>h ((bcut.offset g.h r _).mp hh).ord)
end Curve.Sect
end
section
lemma plain_root {p:BiPoly L} {n:ℕ} (h:OrdinaryOrder p n) (P:L[X]) (f:P.eval 0=0):
  cut (p.eval P) n:=by
 obtain ⟨r,e⟩:=xcut f
 obtain ⟨q,hq⟩:=blow_divisible p _ h
 have v:=congrArg (fun u:BiPoly L=>u.eval r) hq
 simp only[blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v
 exact ⟨q.eval r,by rw[e];exact v⟩
lemma coef_ord {p:BiPoly L} {n:ℕ} (h:OrdinaryOrder p n) (j:ℕ):cut (p.coeff j) (n-j):=
 X_pow_dvd_iff.mpr (fun k hk=>h k j (by omega))
namespace Curve
theorem h_cuts {g:Curve L} {n:ℕ} (h:OrdinaryOrder g.h n):
  cut g.a (n-4)∧cut g.b (n-2)∧cut g.c n:=by
 refine ⟨?_,?_,?_⟩
 ·simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 4
 ·simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 2
 ·simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 0
theorem f_cuts {g:Curve L} {n:ℕ} (h:OrdinaryOrder g.f n):
  cut g.u (n-4)∧cut g.v (n-2)∧cut g.w n:=by
 refine ⟨?_,?_,?_⟩
 ·simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 4
 ·simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 2
 ·simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 0
theorem head_low {g:Curve L} {n B:ℕ} (p:OrdinaryOrder g.f n) (h:OrdinaryOrder g.h n)
  (s:g.Sect B) (fit:s.P.eval 0=0):n≤ s.m 0:=by
 have r:n≤ s.r:=(cut_ord s.good).mp (plain_root h s.P fit)
 have c:=s.rc
 have P:cut s.P 1:=by rw[cut,pow_one];exact xcut fit
 obtain ⟨a,b,_⟩:=h_cuts h
 obtain ⟨u,v,_⟩:=f_cuts p
 have A:n-4≤ Sect.a g B:=a.toOrd (by omega)
 have B':n-2≤ Sect.b g B:=b.toOrd (by omega)
 have E:n-4≤ s.e:=(u.add ((a.mul P).deriv.down (by omega))).toOrd (by omega)
 have D:n-2≤ s.d:=(v.add ((b.mul P).deriv.down (by omega))).toOrd (by omega)
 rw[Sect.m,s.zero,Nat.sub_zero,Sect.M,ite_eq_right (by decide)]
 omega
theorem from_pair (p q:BiPoly L) (pc:p.natDegree≤5) (qc:q.natDegree=4)
  (he:∀j,j%2=1→ q.coeff j=0)
  (fe:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative):
  ∃g:Curve L,g.f=p∧g.h=q∧g.a≠0:=by
 let g:Curve L:=⟨q.coeff 4,q.coeff 2,q.coeff 0,p.coeff 4,p.coeff 2,p.coeff 0⟩
 refine ⟨g,?_,?_,?_⟩
 ·unfold g f
  apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
  have f1:p.coeff 1=(q.coeff 0).derivative:=fe 0
  have f3:p.coeff 3=(q.coeff 2).derivative:=fe 1
  have f5:p.coeff 5=(q.coeff 4).derivative:=fe 2
  by_cases h5:j≤5
  ·interval_cases j<;>norm_num[f1,f3,f5]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree< j)]
  simp[show 1≠j by omega,show j≠0 by omega,show j≠2 by omega,show j≠3 by omega,
   show j≠4 by omega,show j≠5 by omega]
 ·unfold g h
  apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
  by_cases h4:j≤4
  ·interval_cases j<;>norm_num[he 1 (by decide),he 3 (by decide)]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:q.natDegree< j)]
  split_ifs<;>first | omega | simp
 ·change q.coeff 4≠0
  rw[←qc];exact leadingCoeff_ne_zero.mpr (by intro z;simp[z] at qc)
end Curve
end
namespace Measure
variable (m:Measure L) (θ:Ext L)
def depth (m:Measure L) (θ:Ext L):ℝ:=if θ=0 then 1 else min 1 (m.dist 0 θ)
lemma depth_hi:m.depth θ≤1:=by unfold depth;split_ifs<;>first |exact min_le_left _ _|exact le_rfl
lemma depth_lo:0≤ m.depth θ:=by unfold depth;split_ifs<;>first |exact le_min (by norm_num) (m.dist_nn _ _)|norm_num
lemma depth_pos (v:0< m.depth θ):m.low θ (m.depth θ):=by
 by_cases z:θ=0
 ·exact Or.inl z
 rw[depth,ite_eq_right z,dist,map_zero,zero_add] at v ⊢
 right
 exact (min_le_right _ _).trans (max_le
  ((lt_max_iff.mp (lt_min_iff.mp v).2).resolve_left (lt_irrefl _)).le le_rfl)
lemma depth_null (v:0< m.depth θ) (p:L[X]) (h:p.eval 0≠0):m.dist p θ≤0:=by
 by_contra! a
 let t:=min (m.dist p θ) (m.depth θ)
 have f:m.low (emb L p+θ) t:=by
  right;exact (min_le_left _ _).trans (max_le
   ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl)
 have p0:p≠0:=by intro z;simp[z] at h
 have n:emb L p≠0:=fun v=>p0 (injective (by rwa [map_zero]))
 have q:=f.plus ((m.depth_pos θ v).weaken (min_le_right _ _))
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at q
 have w:=(show 0< t from lt_min a v).trans_le (q.bound n)
 rw[m.pol p0] at w
 have z:0< rootMultiplicity 0 p:=by exact_mod_cast w
 have d:=(cut_ord p0).mpr z
 exact h (by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d)
lemma depth_price {n:ℕ} (p:BiPoly L) (h:OrdinaryOrder p n) (v:0< m.depth θ):
  m.low ((p.map (emb L)).eval θ) (n*m.depth θ):=by
 rw[eval_eq_sum_range]
 apply Finset.sum_induction _ (fun y=>m.low y (n*m.depth θ))
 ·intro a b ha hb;exact ha.plus hb
 ·exact Or.inl rfl
 intro j hj
 rw[coeff_map]
 apply ((m.low_poly (coef_ord h j)).mul ((m.depth_pos θ v).pow j)).weaken
 have a:(n:ℝ)≤((n-j:ℕ):ℝ)+j:=by exact_mod_cast (show n≤ n-j+j by omega)
 have b:=mul_le_mul_of_nonneg_right a v.le
 have c:=mul_le_mul_of_nonneg_left (m.depth_hi θ) (show (0:ℝ)≤(n-j:ℕ) by positivity)
 linarith
end Measure
variable {g:Curve L} {m:Measure L} {B n:ℕ}
namespace Factors
variable (f:Factors g m)
theorem h_shadow [Infinite L] (hn:g.h≠0) (h:OrdinaryOrder g.h n):
  (n:ℝ)≤ f.V+∑i,m.depth (f.θ i):=by
 obtain ⟨p,hp,pn,hp'⟩:=m.avoid 0 1 g.h hn f.θ
 have d:cut p 1:=by simpa using hp
 have z:p.eval 0=0:=by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d
 have a:(n:ℝ)≤((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (cut_ord pn).mp (plain_root h p z)
 rw[f.val p pn] at a
 apply a.trans
 apply add_le_add le_rfl
 apply Finset.sum_le_sum
 intro i _
 have hi:m.dist p (f.θ i)≤1:=by simpa using hp' i
 rw[Measure.depth]
 split_ifs with b
 ·exact hi
 refine le_min hi ?_
 have t:=m.dist_symm hp (f.θ i) (by rwa [map_zero,zero_add])
 rw[Nat.cast_one,min_eq_right hi] at t
 exact t
theorem f_shadow (p:OrdinaryOrder g.f n) (t:n≤5) (i:Fin 4):
  5*(n*m.depth (f.θ i))≤4*f.F i+5:=by
 by_cases z:0< m.depth (f.θ i)
 ·have c:=(m.depth_price _ _ p z).bound (f.fn i)
  have u:(n:ℝ)≤5:=by exact_mod_cast t
  have v:=mul_le_mul_of_nonneg_left (m.depth_hi (f.θ i)) (show (0:ℝ)≤ n by positivity)
  rw[F]
  linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
 have e:m.depth (f.θ i)=0:=le_antisymm (le_of_not_gt z) (m.depth_lo _)
 rw[e,mul_zero,mul_zero]
 linarith [f.F_nn i]
end Factors
namespace Curve.Forest
variable {g:Curve L} {m:Measure L} {B n:ℕ} (p:Forest g B) (f:Factors g m)
def Empty (p:Forest g B):= ∀s:g.Sect B,s.P.eval 0≠0
theorem head_aug (e:p.Empty) (pf:OrdinaryOrder g.f n) (ph:OrdinaryOrder g.h n):
  (∑s∈p.S 0,s.m 0)+n≤ g.firstCap:=by
 obtain ⟨q,qn,hc,v,h⟩:=g.head_poly_plus p.hp
 have dvd:(∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0)∣q:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i hi j hj ne
   refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro u
   exact ne ((p.row 0).inj hi hj (by simp[Sect.key0,u]))
  exact fun s _=>h s
 have x:X^n∣q:=by
  rcases v with v|v
  ·rw[v,residue,X_pow_dvd_iff]
   intro j hj
   rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
   exact pf 0 j (by omega)
  rw[v,residue,X_pow_dvd_iff]
  intro j hj
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  exact ph 0 j (by omega)
 have hc':IsCoprime (∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0) (X^n):=by
  apply IsCoprime.prod_left
  intro i _
  have c:=Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
   (sub_ne_zero.mpr (e i)))
  rw[C_0,sub_zero] at c
  exact c.pow
 have d:=(natDegree_le_of_dvd (hc'.mul_dvd dvd x) qn).trans hc
 rw[natDegree_mul (Finset.prod_ne_zero_iff.mpr (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _)))
  (pow_ne_zero _ X_ne_zero),natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,natDegree_X,mul_one] using d
theorem aug_vert (e:p.Empty) (pf:OrdinaryOrder g.f n) (ph:OrdinaryOrder g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V≤4*f.V+1:=by
 have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)≤(g.firstCap:ℝ):=by exact_mod_cast p.head_aug e pf ph
 rw[←Finset.sum_mul,←add_mul]
 apply (mul_le_mul_of_nonneg_right h f.zero).trans
 unfold Curve.firstCap
 split_ifs with high
 ·norm_num
 have upper:f.V≤1:=f.cap.trans (by
  split_ifs
  ·norm_num
  exact_mod_cast le_of_not_gt high)
 norm_num;linarith
theorem aug_one (e:p.Empty) (pf:OrdinaryOrder g.f n) (t:n≤5) (i:Fin 4):
  5*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))≤4*f.F i+5:=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 ·rw[←z,mul_zero,add_zero];exact p.root_le f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 exact f.f_shadow pf t i
theorem aug_total (e:p.Empty) (pf:OrdinaryOrder g.f n) (t:n≤5):
  5*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))≤4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4),Finset.mul_sum (a:=(n:ℝ)),←Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one f e pf t i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 exact z
include f in
theorem budget_empty [Infinite L] (e:p.Empty) (hn:g.h≠0) (pf:OrdinaryOrder g.f n)
  (ph:OrdinaryOrder g.h n) (t:n≤5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have H:(5:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
  have d:=p.aug_vert f e pf ph
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V≤4*f.V+1:=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0≤∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have u:=p.aug_total f e pf t
  unfold Factors.F at u
  have v:=mul_le_mul_of_nonneg_left (f.h_shadow hn ph) (show (0:ℝ)≤ n by positivity)
  linarith
 unfold E at H
 exact_mod_cast H
end Curve.Forest
namespace Curve
section
variable {g:Curve L}
theorem tangent_exact (p:OrdinaryOrder g.f 4) (q:OrdinaryOrder g.h 4)
  (ex:¬OrdinaryOrder g.f 5∨¬OrdinaryOrder g.h 5): ¬OrdinaryOrder (corrected g.f g.h) 6:=by
 intro o
 have F0:(g.f.coeff 0).coeff 4=0:=by
  have r:=o 5 0 (by decide)
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have F2:(g.f.coeff 2).coeff 2=0:=by
  have r:=o 3 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have F4:(g.f.coeff 4).coeff 0=0:=by
  have r:=o 1 4 (by decide)
  have h:g.h.coeff 3=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have F1:(g.f.coeff 1).coeff 3=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,
   show (3:L)+1=0 by rw[show (3:L)+1=2+2 by norm_num,CharTwo.two_eq_zero,zero_add]]
 have F3:(g.f.coeff 3).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:OrdinaryOrder g.f 5:=by
  intro i j ij
  by_cases v:i+j<4
  ·exact p i j v
  have s:i+j=4:=by omega
  have hv:j≤4:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=3:=by omega;rw[d];exact F1) | (have d:i=2:=by omega;rw[d];exact F2) | (have d:i=1:=by omega;rw[d];exact F3)
 have H:OrdinaryOrder g.h 5:=by
  intro i j ij
  have b:=o i (j+1) (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=> simpa using b
  | succ i=> rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact ex.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ} (s:g.Sect B)
theorem corrected_high (fit:s.P.eval 0=0):
  bcut ((corrected g.f g.h).comp (C s.P+C (X:L[X])^2*X)) (s.M 2+2):=by
 let Z':BiPoly L:=C (X:L[X])^2*X
 have sz:bcut Z' 2:=dvd_mul_right _ _
 have f':=s.f_j 2 Z' sz
 have h':=s.h_j 2 Z' sz
 have cx:bcut (C (X:L[X])) 1:=by simp[bcut]
 have yy:cut (s.P+X*s.P.derivative) 2:=by
  rw[cut,X_pow_dvd_iff]
  intro i hi
  interval_cases i
  ·simp[coeff_add,coeff_zero_eq_eval_zero,fit]
  ·rw[coeff_add,coeff_X_mul,coeff_derivative];simp[CharTwo.add_self_eq_zero]
 have e:=((cx.mul f').down (show s.M 2+2≤1+(s.M 2+2-1) by omega)).add (h'.mul (yy.lift.add sz))
 rw[corrected,add_comp,mul_comp,C_comp,mul_comp,X_comp]
 convert e using 1
 unfold Z'
 rw[map_add,map_mul]
 have ww:(2:BiPoly L)=0:=CharTwo.two_eq_zero
 linear_combination (-C (X:L[X])*C s.P.derivative*g.h.comp (C s.P+C (X:L[X])^2*X)) *ww
theorem slope_order (fit:s.P.eval 0=0) (first:s.m 0=4)
  {w:BiPoly L} (d:blow (corrected g.f g.h)=C (X:L[X])^5*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain ⟨r,er⟩:=xcut fit
 have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:bcut (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=corrected_high s fit
  have n:s.M 2+2=5+(s.m 1+1):=by
   have m:=s.step 1
   change s.M 1+s.m 1=s.M 2 at m
   have a:=s.step 0
   rw[s.zero,first,zero_add] at a
   change 4=s.M 1 at a
   omega
  have h:=congrArg (fun z:BiPoly L=>z.comp (C r+C X*X)) d
  change ((corrected g.f g.h).comp (C X*X)).comp _= _ at h
  rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h
  rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[bcut,pow_add] at H
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have eu:r=C (s.P.coeff 1)+X*sectionTail r:=by rw[←c];exact sectionTail_eq r
 have t:bcut (blow (shiftBi 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (sectionTail r))
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have eq:C r+C X*(X-C (sectionTail r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*BiPoly L) eu
   rw[map_add,map_mul] at z
   rw[z];ring
  rw[eq] at a
  have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold blow shiftBi
  rw[e,Polynomial.map_id,coe_compRingHom]
  dsimp only
  rw[comp_assoc,add_comp,C_comp,X_comp]
  exact a
 exact child_fibre_power _ _ _ t.ord
end
section
structure Core (g:Curve L) (n:ℕ):Prop where
 pf:OrdinaryOrder g.f n
 ph:OrdinaryOrder g.h n
 ex:¬OrdinaryOrder g.f (n+1)∨¬OrdinaryOrder g.h (n+1)
 top:n≤5
namespace Core
variable {g:Curve L} {n B:ℕ} (a:Core g n)
include a in
theorem first (s:g.Sect B) (v:s.P.eval 0=0):s.m 0=n:=
 le_antisymm (s.head_exact v a.ex) (head_low a.pf a.ph s v)
include a in
theorem key_head (p:Forest g B) (h:[0]∈p.deck.keys):
  p.deck.wt [0]=10000*n:=by
 obtain ⟨j,s,hs,k⟩:=p.mem h
 have z:j=0:=by simpa using congrArg List.length k
 subst j
 have v:s.P.eval 0=0:=by simpa [Sect.key0] using k
 rw[←k,p.weight _ _ hs,a.first s v]
include a in
theorem head_mem (p:Forest g B) (s:g.Sect B) (v:s.P.eval 0=0) (nz:0< n):
  [0]∈p.deck.keys:=by
 obtain ⟨t,mt,k⟩:=(p.row 0).cover s (by rwa [a.first s v])
 have b:0< B:=by
  have q:=s.leR 1;have u:=s.rc;have l:=a.first s v
  rw[Sect.m,s.zero,Nat.sub_zero,zero_add] at l;omega
 exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr b,
  Finset.mem_image.mpr ⟨t,mt,k.trans (by rw[s.key0,v])⟩⟩
theorem single (P:L[X]):keyMatches [0] P↔P.eval 0=0:=by
 simp[keyMatches,coeff_zero_eq_eval_zero]
include a in
theorem head_count (p:Forest g B) (s:g.Sect B) (v:s.P.eval 0=0) (nz:0< n):
  p.deck.count s.P+n≤ s.r+1:=by
 have add:10000*p.deck.count s.P+10000*n≤ p.deck.reward s.P+10000:=by
  rw[Deck.count,Deck.reward,Finset.mul_sum]
  have h:=a.head_mem p s v nz
  rw[←Finset.add_sum_erase _ _ h,←Finset.add_sum_erase _ (fun k=>
   if keyMatches k s.P then p.deck.wt k else 0) h,ite_eq_left ((single _).mpr v),
   ite_eq_left ((single _).mpr v),a.key_head p h]
  have low:(∑k∈p.deck.keys.erase [0],10000*(if keyMatches k s.P then 1 else 0)) ≤
    ∑k∈p.deck.keys.erase [0],if keyMatches k s.P then p.deck.wt k else 0:=by
   apply Finset.sum_le_sum
   intro k hk
   split_ifs
   ·obtain ⟨j,t,ht,rfl⟩:=p.mem (Finset.mem_of_mem_erase hk)
    rw[p.weight _ _ ht]
    have:=(p.row j).pos t ht;omega
   simp
  omega
 rw[p.reward s] at add;omega
