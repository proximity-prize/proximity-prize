import ProximityPrize.SubmissionBinaryLower.FourthJetMark49
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
section
theorem roof51 (i:Fin 4) (a:0< m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)≤1):
  (s.M 1:ℝ)*m.dist s.P (f.θ i)≤ f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tn:0≤ t:=a.le
 have tt:t≤1:=b
 rw[F]
 apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith [min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i)
 rw[f.shift_eval s i z rfl]
 have scale (u:ℕ) (k:ℕ) (h:s.M 1≤ u+k):
   (s.M 1:ℝ)*t≤(u:ℝ)+k*t:=by
  have e:(s.M 1:ℝ)≤ u+(k:ℝ):=by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right e tn,mul_le_mul_of_nonneg_left tt (Nat.cast_nonneg (α:=ℝ) u)]
 change m.low _ ((s.M 1:ℝ)*t)
 apply Measure.low.plus
 ·apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·exact ((m.low_poly s.cutR.deriv).mul zt).weaken (by
      have:=scale (s.r-1) 1 (by have:=s.leR 1;omega)
      norm_num at this;exact this)
    ·have d:cut (g.D s.P) s.d:=cutB _ _
     exact ((m.low_poly d).mul (zt.pow 2)).weaken (scale _ _ (by have:=s.cd 1;omega))
   ·have d:cut g.b (Curve.Sect.b g B):=cutB _ _
    exact ((m.low_poly d.deriv).mul (zt.pow 3)).weaken (scale _ _ (by have:=s.cb 1;omega))
  ·have d:cut (g.E s.P) s.e:=cutB _ _
   exact ((m.low_poly d).mul (zt.pow 4)).weaken (scale _ _ (s.ce 1))
 ·have d:cut g.a (Curve.Sect.a g B):=cutB _ _
  exact ((m.low_poly d.deriv).mul (zt.pow 5)).weaken (scale _ _ (by have:=s.ca 1;omega))
end
section
theorem high51 {j:ℕ} (jp:0< j) (pos:0< f.gap s j) (z:L[X]) (low:cut z j):
  cut (g.h.eval (s.P+z)) (s.M j+1):=by
 let p:=s.P+z
 by_cases pn:g.h.eval p=0
 ·rw[show g.h.eval (s.P+z)=0 from pn];exact dvd_zero _
 have hn (i:Fin 4):emb L p+f.θ i≠0:=by
  intro w
  have e:=eq_neg_of_add_eq_zero_left w
  rw[CharTwo.neg_eq] at e
  have q:emb L (g.h.eval p)=0:=by rw[←eval_map_apply,e,f.root]
  exact pn (Measure.injective (by rwa [map_zero]))
 have h:cut (p+s.P) j:=by simpa [p,add_comm,add_assoc,add_left_comm,CharTwo.add_self_eq_zero] using low
 have bal:f.H s j≤((g.h.eval p).rootMultiplicity 0:ℝ):=by
  rw[H,ite_eq_right jp.ne',f.val p pn]
  exact add_le_add le_rfl (Finset.sum_le_sum (fun i _=>m.dist_symm h _ (hn i)))
 have lt:(s.M j:ℝ)<((g.h.eval p).rootMultiplicity 0:ℝ):=(sub_pos.mp pos).trans_le bal
 exact (cut_ord pn).mpr (Nat.succ_le_of_lt (by exact_mod_cast lt:s.M j<(g.h.eval p).rootMultiplicity 0))
theorem slack51 [Infinite L] {j:ℕ} (jp:0< j) (pos:0< f.gap s j):
  s.M j< s.r∧s.M j< Curve.Sect.a g B+4*j∧s.M j< Curve.Sect.b g B+2*j:=by
 have first:=f.high51 s jp pos 0 (dvd_zero _)
 rw[add_zero] at first
 have u:s.M j+1≤ s.r:=(cut_ord s.good).mp first
 have sq (z:L[X]) (low:cut z j):cut (g.a*z^4+g.b*z^2) (s.M j+1):=by
  have d:=f.high51 s jp pos z low
  rw[g.h_add,add_assoc] at d
  exact d.flip.mp first
 have ex (c:L) (w:c≠0):Exact (C c*X^j) j:=by
  refine ⟨dvd_mul_left _ _,fun h=>?_⟩
  have n:C c*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr w) (pow_ne_zero _ X_ne_zero)
  have l:=(m.low_poly h).bound (fun z=>n (Measure.injective (by rwa [map_zero])))
  rw[m.test w j,Nat.cast_succ] at l
  linarith
 obtain ⟨c,hc⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hc
 have z:=ex 1 one_ne_zero
 have v:=ex c hc.1
 have e:=ex (1+c) (by rw[←CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact hc.2)
 rw[map_add,add_mul] at e
 have lim:=s.rc
 have a:=z.branch v e (B:=B) (by omega) (sq _ z.low) (sq _ v.low)
 have eq:=(sq _ z.low).flip
 rw[z.crit (B:=B) (by omega),z.crit (B:=B) (by omega)] at eq
 exact ⟨u,a,eq.mp a⟩
end
end Factors
namespace Curve
namespace Sect
def bridge51 (s:g.Sect B) (j:ℕ):Prop:=
 (s.M (j+1)=s.d+(j+1)+1→2≤ s.m j)∧(s.M (j+1)=s.e+3*(j+1)+1→4≤ s.m j)
theorem early51 (s:g.Sect B):s.bridge51 0:=by
 have:=s.step 0;rw[zero] at this
 unfold bridge51;omega
end Sect
variable (f:Factors g m) {j:ℕ}
theorem Layer.extra51 [Infinite L] (S:Finset (g.Sect B))
  (pos:∀s∈S,0< s.m (j+1))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) (a:g.Sect B)
  (bridge:∀s∈Layer.children j S a,s.bridge51 j)
  (h:0< f.gap a (j+1)):
  6*(∑s∈Layer.children j S a,s.m (j+1))≤5*a.m j:=by
 let A:=Layer.children j S a
 change 6*(∑s∈A,s.m (j+1))≤_
 by_cases q:A.Nonempty
 ·obtain ⟨s,hs⟩:=q
  have act (t:g.Sect B) (ht:t∈A):=pos t (Finset.mem_of_mem_filter t ht)
  have key:s.key j=a.key j:=(Finset.mem_filter.mp hs).2
  rw[←s.same_m a key]
  have gt:0< f.gap s (j+1):=by rw[f.same s ((s.keyeq a j).mp key)];exact h
  obtain ⟨r,ha,hb⟩:=f.slack51 s (show 0< j+1 by omega) gt
  have d:=s.cd (j+1+1)
  have e:=s.ce (j+1+1)
  have st:=s.step (j+1)
  obtain ⟨bd,be⟩:=bridge s hs
  by_cases v:∃t∈A,s≠t
  ·obtain ⟨t,ht,stn⟩:=v
   have ex:=Layer.sibling S inj a hs ht stn
   have pair:A={s,t}:=by
    ext u
    simp only[Finset.mem_insert,Finset.mem_singleton]
    constructor
    ·intro hu
     by_contra! h
     exact s.two t (show 0< j+1 by omega) ex (act s hs) (act t ht) u
      (Layer.sibling S inj a hs hu h.1.symm) (Layer.sibling S inj a ht hu h.2.symm) (act u hu)
    rintro (rfl|rfl)<;>assumption
   rw[pair,Finset.sum_pair stn]
   have act1:=s.active t (show 0< j+1 by omega) ex (act s hs) (act t ht)
   have act2:=t.active s (show 0< j+1 by omega) (by rwa [add_comm]) (act t ht) (act s hs)
   have dk:=t.cd (j+1+1)
   have sk:=t.step (j+1)
   have eq:=s.same t _ ex.low
   omega
  push Not at v
  have one:A={s}:=by
   ext t;rw[Finset.mem_singleton]
   exact ⟨fun ht=>(v t ht).symm,fun h=>h.symm ▸ hs⟩
  rw[one,Finset.sum_singleton]
  have eq:s.M (j+1)=min s.r (min (Sect.a g B+4*(j+1)) (min (Sect.b g B+2*(j+1))
    (min (s.e+3*(j+1)+1) (s.d+(j+1)+1)))):=ite_eq_right (Nat.succ_ne_zero _)
  omega
 simp[Finset.not_nonempty_iff_eq_empty.mp q]
end Curve
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (k:ℕ)
def pay51 (k j:ℕ):ℕ:=if j< k then 5 else 6
def atSwitch51:= ∀j,j+1=k→∀s∈p.S (j+1),s.bridge51 j
theorem unmarked51:p.atSwitch51 1:=by
 intro j hj s _
 have:j=0:=by omega
 rw[this];exact s.early51
theorem start51 [Infinite L] (j:ℕ)
  (bridge:∀s∈p.S (j+1),s.bridge51 j):
  6*p.carry f (j+1)≤5*∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1):=by
 let a:=p.row j
 let b:=p.row (j+1)
 unfold carry S
 rw[←a.group b.S b.pos,Finset.mul_sum,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro t _
 have eq:(∑s∈Layer.children j b.S t,(s.m (j+1):ℝ)*f.gap s (j+1))=
   (∑s∈Layer.children j b.S t,(s.m (j+1):ℝ))*f.gap t (j+1):=by
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have e:=(Finset.mem_filter.mp hs).2
  rw[f.same s ((s.keyeq t j).mp e)]
 rw[eq]
 rcases (f.nonneg t (j+1)).eq_or_lt with z|pos
 ·rw[←z];simp
 have bound:6*(∑s∈Layer.children j b.S t,(s.m (j+1):ℝ))≤5*(t.m j:ℝ):=by
  exact_mod_cast Layer.extra51 f b.S b.pos b.inj t
   (fun s hs=>bridge s (Finset.mem_of_mem_filter s hs)) pos
 rw[←mul_assoc,←mul_assoc]
 exact mul_le_mul_of_nonneg_right bound pos.le
theorem move51 [Infinite L] (j:ℕ) (sw:p.atSwitch51 k):
  pay51 k j*p.E j+pay51 k (j+1)*p.carry f (j+1)≤
  pay51 k j*p.price f j+pay51 k j*p.carry f j:=by
 by_cases q:j+1=k
 ·have eq:p.E j+∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1)=p.price f j+p.carry f j:=by
   rw[E,price,carry,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun s _=>local_eq f s j
  rw[pay51,pay51,ite_eq_left (by omega:j< k),ite_eq_right (by omega: ¬ j+1< k)]
  norm_num
  linarith [p.start51 f j (sw j q)]
 have eq:pay51 k (j+1)=pay51 k j:=by unfold pay51;split_ifs<;> omega
 rw[eq,←mul_add,←mul_add]
 exact mul_le_mul_of_nonneg_left (p.move f j) (by positivity)
theorem flow51 [Infinite L] (sw:p.atSwitch51 k):
  (∑j∈Finset.range B,pay51 k j*p.E j)≤∑j∈Finset.range B,pay51 k j*p.price f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,pay51 k j*p.E j)+pay51 k n*p.carry f n≤
   ∑j∈Finset.range n,pay51 k j*p.price f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ]
   linarith [p.move51 f k j sw]
 have q:0≤ p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) q)) (e B)
end Curve.Forest
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
def wfee51 (k n:ℕ) (z:ℝ):ℝ:=
 ∑j∈Finset.range n,(pay51 k j:ℝ)*((s.m j:ℝ)*frac j z)
theorem low51 {k n:ℕ} (le:k≤ n) {z:ℝ} (low:z≤(k:ℝ)):
  s.fee n z=s.fee k z:=by
 induction n,le using Nat.le_induction with
 | base=>rfl
 | succ n le ih=>
  rw[s.fee_step,frac_eq (low.trans (by exact_mod_cast le:(k:ℝ)≤ n))]
  simpa
theorem upper51 (hp:g.Prim) (j:ℕ):s.m j≤5:=by
 induction j with
 | zero=>exact s.le_first hp
 | succ j ih=>simpa using (s.conc (j+1) (Nat.succ_pos j)).trans (by simpa)
theorem weighted51 (hp:g.Prim) (k n:ℕ) (z:ℝ):
  s.wfee51 k n z≤5*s.fee n z+5*max 0 (min (n:ℝ) z-k):=by
 induction n with
 | zero=>simp[wfee51,fee]
 | succ j ih=>
  have h:s.wfee51 k (j+1) z=s.wfee51 k j z+(pay51 k j:ℝ)*((s.m j:ℝ)*frac j z):=
   Finset.sum_range_succ _ _
  rw[h,s.fee_step]
  by_cases q:j< k
  ·have h:min ((j+1:ℕ):ℝ) z≤ k:=(min_le_left _ _).trans (by exact_mod_cast q:((j+1:ℕ):ℝ)≤ k)
   have i:min (j:ℝ) z≤ k:=(min_le_left _ _).trans (by exact_mod_cast q.le)
   rw[max_eq_left (sub_nonpos.mpr i)] at ih
   rw[pay51,ite_eq_left q,max_eq_left (sub_nonpos.mpr h)]
   norm_num
   linarith
  have e:(k:ℝ)≤ j:=by exact_mod_cast (not_lt.mp q)
  rw[pay51,ite_eq_right q]
  rcases le_total z (k:ℝ) with lo|hi
  ·rw[min_eq_right (lo.trans e)] at ih
   rw[frac_eq (lo.trans e),min_eq_right (lo.trans (e.trans (by norm_num:(j:ℝ)≤((j+1:ℕ):ℝ))))]
   simpa using ih
  have h₀:=le_min e hi
  have h₁:=le_min (e.trans (by norm_num:(j:ℝ)≤((j+1:ℕ):ℝ))) hi
  rw[max_eq_right (sub_nonneg.mpr h₀)] at ih
  rw[max_eq_right (sub_nonneg.mpr h₁)]
  have net:=mul_le_mul_of_nonneg_right (by exact_mod_cast s.upper51 hp j:(s.m j:ℝ)≤5) (frac_nn j z)
  norm_num
  unfold frac at *
  push_cast at *
  linarith
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem basic51 (hp:g.Prim) (i:Fin 4):
  s.wfee51 1 B (m.dist s.P (f.θ i))≤5*f.F i:=by
 let z:=m.dist s.P (f.θ i)
 apply (s.weighted51 hp 1 B z).trans
 by_cases zero:B=0
 ·subst B
  have e:0≤ z:=m.dist_nn _ _
  simp[Curve.Sect.fee,min_eq_left e]
  linarith [f.F_nn i]
 rcases le_total z 1 with lo|hi
 ·have cut:min (B:ℝ) z≤1:=(min_le_right _ _).trans lo
  have ne:1≤ B:=by omega
  rw[s.low51 ne (by simpa:z≤((1:ℕ):ℝ)),Nat.cast_one,max_eq_left (sub_nonpos.mpr cut)]
  have hz:0≤ z:=m.dist_nn _ _
  rw[s.fee_step,frac,Nat.cast_zero,min_eq_left hz,Nat.cast_one,min_eq_right lo]
  simp[Curve.Sect.fee,Curve.Sect.m]
  rcases hz.eq_or_lt with q|pos
  ·rw[←q];linarith [f.F_nn i]
  exact f.roof51 s i pos lo
 have v:max 0 (min (B:ℝ) z-1)≤ z-1:=max_le (by linarith) (sub_le_sub_right (min_le_right _ _) _)
 have pos:0< z:=by linarith
 rw[Nat.cast_one]
 have h:s.fee B z+z-1≤ f.F i:=f.gain s i pos
 linarith
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (k:ℕ)
def all51:=(Finset.range B).biUnion p.S
theorem best51 (i:Fin 4) (active:p.all51.Nonempty):
  ∃t∈p.all51,
   (∀s∈p.all51,m.dist s.P (f.θ i)≤ m.dist t.P (f.θ i)) ∧
   (∑j∈Finset.range B,pay51 k j*p.root m (f.θ i) j)≤ t.wfee51 k B (m.dist t.P (f.θ i)):=by
 obtain ⟨t,ht,best⟩:=Finset.exists_max_image p.all51 (fun s=>m.dist s.P (f.θ i)) active
 refine ⟨t,ht,best,?_⟩
 apply Finset.sum_le_sum
 intro j hj
 exact mul_le_mul_of_nonneg_left (p.one m _ t j (fun s hs=>best s
  (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩))) (by positivity)
theorem base51 (kp:0< k):
  (∑j∈Finset.range B,pay51 k j*p.price f j) =
  (if 0< B then 5*∑s∈p.S 0,(s.m 0:ℝ)*f.V else 0)+
   ∑i,∑j∈Finset.range B,pay51 k j*p.root m (f.θ i) j:=by
 simp_rw[p.sum_step f,mul_add,Finset.mul_sum,mul_ite,mul_zero]
 rw[Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_comm (s:=Finset.range B)]
 simp[pay51,kp,Finset.mul_sum]
include f in
theorem simple51 [Infinite L]:
  (∑j∈Finset.range B,pay51 1 j*∑s∈p.S j,(s.m j)^2)≤5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 by_cases active:p.all51.Nonempty
 ·have vert:(∑s∈p.S 0,(s.m 0:ℝ))≤5:=by
   have h:(∑s∈p.S 0,s.m 0)≤5:=by
    have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
    unfold firstCap at u;split_ifs at u<;>omega
   exact_mod_cast h
  have root (i:Fin 4):(∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)≤5*f.F i:=by
   obtain ⟨t,_,_,bound⟩:=p.best51 f 1 i active
   exact bound.trans (f.basic51 t p.hp i)
  have h:=(p.flow51 f 1 p.unmarked51)
  rw[p.base51 f 1 (by decide),←Finset.sum_mul] at h
  have v:=mul_le_mul_of_nonneg_right vert f.zero
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
  rw[←Finset.mul_sum] at q
  have t:(∑j∈Finset.range B,pay51 1 j*p.E j)≤5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
   rw[f.many]
   unfold Factors.F at q
   split_ifs at h<;>linarith [f.zero]
  unfold E at t
  exact_mod_cast t
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact active ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[empty j hj])]
 exact Nat.zero_le _
end Curve.Forest
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
def horiz51 (p:L[X]):=X*p.derivative+p
theorem xr51 {p:L[X]} {n:ℕ} (a:cut p n) (odd:n=1∨n=3):
  cut (horiz51 p) (n+1):=by
 obtain ⟨q,rfl⟩:=a
 have two:(2:L[X])=0:=CharTwo.two_eq_zero
 have th:(3:L[X])=1:=by linear_combination two
 unfold horiz51
 rcases odd with rfl|rfl
 ·rw[derivative_mul,derivative_X_pow]
  refine ⟨q.derivative,?_⟩
  simp only[Nat.cast_one,map_one,one_mul,pow_one,Nat.reduceSub,pow_zero]
  linear_combination (X*q)*two
 rw[derivative_mul,derivative_X_pow]
 refine ⟨q.derivative,?_⟩
 rw[map_natCast,Nat.cast_ofNat,th]
 simp only[one_mul,Nat.reduceSub]
 linear_combination (X^3*q)*two
theorem lateral51 (i:Fin 4) (z:Ext L) (e:z=emb L s.P+f.θ i):
  emb L X*(g.f.map (emb L)).eval (f.θ i)=
  emb L (horiz51 (g.h.eval s.P))*z+emb L (X*g.D s.P)*z^2+emb L (horiz51 g.b)*z^3+
   emb L (X*g.E s.P)*z^4+emb L (horiz51 g.a)*z^5:=by
 have h:=f.root i
 have v:emb L s.P+z=f.θ i:=by rw[e,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[←v] at h
 have r:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
  simp only[Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
  rw[show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at h
  rw[g.h_eval]
  simp only[map_add,map_mul,map_pow]
  linear_combination h
 rw[f.shift_eval s i z e]
 simp only[horiz51,map_mul,map_add]
 linear_combination -z*r
end Factors
namespace Curve.Sect
def marked51 (s:g.Sect B):Prop:=s.M 1=3∧2≤ s.d
theorem marked51.bds {s:g.Sect B} (h:s.marked51):
  3≤ s.r∧1≤ b g B∧s.m 1≤2:=by
 obtain ⟨eq,d⟩:=h
 have step:s.M 1+s.m 1=s.M 2:=s.step 1
 have:=s.leR 1
 have:=s.cb 1
 have:=s.ca 1
 have:=s.cb 2
 have:=s.ce 1
 have eq':s.M 1= min s.r (min (a g B+4*1) (min (b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have:=s.leR 2
 omega
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem horizCut51 {p:L[X]} {n:ℕ} (a:cut p n):cut (horiz51 p) n:=by
 have z:cut (X:L[X]) 1:=by simp[cut]
 exact ((z.mul a.deriv).down (by omega)).add a
theorem rise51 (i:Fin 4) (q:s.marked51) (a:0< m.dist s.P (f.θ i)) (w:ℝ)
  (low:w≤(max 4 (s.M 2):ℕ)+m.dist s.P (f.θ i))
  (d2:w≤3+2*m.dist s.P (f.θ i))
  (d3:w≤2+3*m.dist s.P (f.θ i))
  (d4:w≤1+4*m.dist s.P (f.θ i))
  (d5:w≤5*m.dist s.P (f.θ i)):
  w≤1+f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have xn:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) w:=by
  rw[f.lateral51 s i z rfl]
  obtain ⟨qr,qb,_⟩:=q.bds
  have H:cut (horiz51 (g.h.eval s.P)) (max 4 (s.M 2)):=by
   rcases le_total (s.M 2) 4 with le|ge
   ·rw[max_eq_left le];exact xr51 (s.cutR.down qr) (by omega)
   rw[max_eq_right ge]
   exact horizCut51 (s.cutR.down (s.leR 2))
  have X1:cut (X:L[X]) 1:=by simp[cut]
  apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·apply Measure.low.plus
     ·exact ((m.low_poly H).mul zt).weaken low
     have di:cut (g.D s.P) 2:=(cutB _ B).down q.2
     exact ((m.low_poly (X1.mul di)).mul (zt.pow 2)).weaken (by norm_num;exact d2)
    have bi:cut g.b 1:=(cutB _ B).down qb
    exact ((m.low_poly (xr51 bi (by omega))).mul (zt.pow 3)).weaken (by norm_num;exact d3)
   have ei:cut (X*g.E s.P) 1:=by simp[cut]
   exact ((m.low_poly ei).mul (zt.pow 4)).weaken (by norm_num;exact d4)
  exact ((m.any _).mul (zt.pow 5)).weaken (by norm_num;exact d5)
 have lim:=h.bound (mul_ne_zero xn (f.fn i))
 rw[m.prod xn (f.fn i),m.pol X_ne_zero] at lim
 rw[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at lim
 rw[F]
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
section
theorem tame51 (q:s.marked51) (i:Fin 4) (x:ℝ) (xq:x=m.dist s.P (f.θ i)) (lo:0≤ x)
  (hi:x≤1):5*x≤1+f.F i:=by
 rcases lo.eq_or_lt with rfl|a
 ·linarith [f.F_nn i]
 have h:(4:ℝ)≤(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 refine f.rise51 s i q (by rwa [←xq]) _ ?_ ?_ ?_ ?_ ?_<;>rw[←xq]<;>linarith
theorem middle51 (q:s.marked51) (i:Fin 4) (x:ℝ) (xq:x=m.dist s.P (f.θ i)) (lo:1≤ x)
  (hi:x≤2):4+(s.m 1:ℝ)*(x-1)≤ f.F i:=by
 have a:0< m.dist s.P (f.θ i):=by linarith
 have mid:(s.m 1:ℝ)≤2:=by exact_mod_cast q.bds.2.2
 have h:(4:ℝ)≤(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 have lim:(s.m 1:ℝ)*(x-1)≤2*(x-1):=
  mul_le_mul_of_nonneg_right mid (by linarith)
 have first:5+(s.m 1:ℝ)*(x-1)≤(max 4 (s.M 2):ℕ)+x:=by
  rcases le_or_gt (s.m 1) 1 with small|large
  ·have l:(s.m 1:ℝ)≤1:=by exact_mod_cast small
   linarith [mul_le_mul_of_nonneg_right l (show 0≤ x-1 by linarith)]
  have u:=q.1
  have e:s.M 1+s.m 1=s.M 2:=s.step 1
  have g:(5:ℝ)≤(max 4 (s.M 2):ℕ):=by exact_mod_cast (show 5≤ max 4 (s.M 2) by omega)
  linarith
 have v:5+(s.m 1:ℝ)*(x-1)≤1+f.F i:=by
  refine f.rise51 s i q a _ ?_ ?_ ?_ ?_ ?_<;>rw[←xq]<;>linarith
 linarith
end
section
theorem save51 (hp:g.Prim) (i:Fin 4) (q:s.marked51):
  s.wfee51 1 B (m.dist s.P (f.θ i))+5*(2*min 1 (m.dist s.P (f.θ i))-1)
   ≤ 5*f.F i+(s.m 1:ℝ)*frac 1 (m.dist s.P (f.θ i)):=by
 let z:=m.dist s.P (f.θ i)
 have B2:2≤ B:=by have:=s.rc;have:=q.bds.1;omega
 have nn:0≤ z:=m.dist_nn _ _
 have lt:min (B:ℝ) z≤ z:=min_le_right _ _
 have bonus:s.wfee51 1 B z=s.wfee51 2 B z+(s.m 1:ℝ)*frac 1 z:=by
  have step (n:ℕ) (u:2≤ n):s.wfee51 1 n z=s.wfee51 2 n z+(s.m 1:ℝ)*frac 1 z:=by
   induction n,u using Nat.le_induction with
   | base=>norm_num[Curve.Sect.wfee51,Finset.sum_range_succ,Curve.Forest.pay51];ring
   | succ n le ih=>
    unfold Curve.Sect.wfee51 at *
    rw[Finset.sum_range_succ,Finset.sum_range_succ,ih]
    rw[Curve.Forest.pay51,Curve.Forest.pay51,ite_eq_right (by omega: ¬ n<1),ite_eq_right (by omega: ¬ n<2)]
    ring
  exact step B B2
 rw[bonus,add_right_comm]
 apply add_le_add<;>try exact le_rfl
 apply (add_le_add (s.weighted51 hp 2 B z) le_rfl).trans
 rw[Nat.cast_ofNat]
 rcases le_total z 1 with lo|hi
 ·rw[s.low51 (show 1≤ B by omega) (by simpa:z≤((1:ℕ):ℝ)),
   max_eq_left (sub_nonpos.mpr (by linarith:min (B:ℝ) z≤2)),min_eq_right lo]
  have ce:=f.tame51 s q i z rfl nn lo
  have e:s.fee 1 z=3*z:=by
   rw[s.fee_step,frac,Nat.cast_zero,min_eq_left nn,Nat.cast_one,min_eq_right lo]
   simp[Curve.Sect.fee,Curve.Sect.m,q.1]
  rw[e];linarith
 rw[min_eq_left hi]
 rcases le_total z 2 with le|ge
 ·rw[s.low51 B2 (by simpa:z≤((2:ℕ):ℝ)),max_eq_left (sub_nonpos.mpr (lt.trans le))]
  have ce:=f.middle51 s q i z rfl hi le
  have e:s.fee 2 z=3+(s.m 1:ℝ)*(z-1):=by
   have ql:((1:ℕ):ℝ)≤ z:=by simpa
   have qr:z≤((1+1:ℕ):ℝ):=by norm_num;exact le
   rw[s.fee_step,s.fee_eq ql,frac,min_eq_right qr,min_eq_left ql,q.1]
   norm_num
  rw[e];linarith
 have v:max 0 (min (B:ℝ) z-2)≤ z-2:=max_le (by linarith) (sub_le_sub_right lt _)
 have h:s.fee B z+z-1≤ f.F i:=f.gain s i (by change 0< z;linarith)
 linarith
end
end Factors
namespace Curve.Sect
theorem marked51.stable {s t:g.Sect B} (q:s.marked51) (e:s.key 0=t.key 0):t.marked51:=by
 have l:cut (s.P+t.P) 1:=(s.keyeq t 0).mp e
 have b1:cut g.b 1:=(cutB _ B).down q.bds.2.1
 have v:cut (g.D s.P+g.D t.P) 2:=by
  obtain ⟨p,hp⟩:=b1.mul l
  unfold Curve.D
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←derivative_add,←mul_add,hp]
  rw[show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
   CharTwo.add_self_eq_zero,zero_mul,zero_add]
  rw[cut,sq];exact dvd_mul_right (X*X) p.derivative
 have K:2≤ B:=by have:=s.rc;have:=q.bds.1;omega
 exact ⟨(s.same t 1 l).symm.trans q.1,(v.flip.mp ((cutB _ B).down q.2)).toOrd K⟩
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem exact51 [Infinite L] (q:s.marked51):
  f.gap s 1=0∧f.gap s 2=0:=by
 obtain ⟨eq,d⟩:=q
 have eq':s.M 1= min s.r (min (Curve.Sect.a g B+4*1) (min (Curve.Sect.b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have eq'':s.M 2= min s.r (min (Curve.Sect.a g B+4*2) (min (Curve.Sect.b g B+2*2)
  (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
 constructor
 ·symm;apply (f.nonneg s 1).eq_of_not_lt
  intro pos
  have:=f.slack51 s (show 0<1 by decide) pos
  omega
 symm;apply (f.nonneg s 2).eq_of_not_lt
 intro pos
 have:=f.slack51 s (show 0<2 by decide) pos
 omega
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
def cohort51:=Layer.children 0 (p.S 1) s
def refund51 (i:Fin 4):= ∑t∈p.cohort51 s,(t.m 1:ℝ)*frac 1 (m.dist t.P (f.θ i))
theorem refundAll51 [Infinite L] (q:s.marked51):
  (∑i,p.refund51 f s i)=∑t∈p.cohort51 s,(t.m 1:ℝ)^2:=by
 unfold refund51
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro t ht
 have e:=q.stable (Finset.mem_filter.mp ht).2.symm
 obtain ⟨eq1,eq2⟩:=f.exact51 t e
 have c:=local_eq f t 1
 rw[eq1,eq2] at c
 rw[←Finset.mul_sum]
 simp only[Factors.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
  ←Finset.sum_sub_distrib,mul_zero,add_zero] at c
 exact c.symm
theorem refundNN51 (i:Fin 4):0≤ p.refund51 f s i:=
 Finset.sum_nonneg fun _ _=>mul_nonneg (by positivity) (frac_nn _ _)
theorem refundLimit51 (i:Fin 4) (t:g.Sect B) (e:t.key 0=s.key 0):
  (t.m 1:ℝ)*frac 1 (m.dist t.P (f.θ i))≤ p.refund51 f s i:=by
 by_cases z:t.m 1=0
 ·rw[z,Nat.cast_zero,zero_mul];exact p.refundNN51 f s i
 obtain ⟨u,hu,eq⟩:=(p.row 1).cover t (Nat.pos_of_ne_zero z)
 have cut2:cut (u.P+t.P) 2:=(u.keyeq t 1).mp eq
 have us:u.key 0=s.key 0:=((u.keyeq t 0).mpr (cut2.down (by omega))).trans e
 have sub:u∈p.cohort51 s:=Finset.mem_filter.mpr ⟨hu,us⟩
 apply le_trans _ (Finset.single_le_sum (f:=fun a:g.Sect B=>
  (a.m 1:ℝ)*frac 1 (m.dist a.P (f.θ i)))
   (fun a _=>mul_nonneg (by positivity) (frac_nn _ _)) sub)
 rw[u.same_m t eq]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have a:=m.dist_symm cut2 _ (f.away u i)
 have b:=m.dist_symm (show cut (t.P+u.P) 1 from
  (by rw[add_comm];exact cut2.down (by omega))) _ (f.away t i)
 unfold frac
 exact sub_le_sub (le_min (min_le_left _ _) a) (le_min (min_le_left _ _) b)
end Curve.Forest
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem valBound51 [Infinite L] (q:s.marked51) (be:Exact g.b 1):f.V≤1:=by
 by_contra! h
 have K:3≤ B:=le_trans q.bds.1 s.rc
 have sq (z:L[X]):cut (g.a*z^4+g.b*z^2) 2:=by
  have d:cut (g.h.eval (s.P+z)) 2:=by
   by_cases pn:g.h.eval (s.P+z)=0
   ·rw[pn];exact dvd_zero _
   have hi:(1:ℝ)<((g.h.eval (s.P+z)).rootMultiplicity 0:ℝ):=by
    rw[f.val _ pn]
    exact h.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>le_max_left _ _))
   exact (cut_ord pn).mpr (Nat.succ_le_of_lt (by exact_mod_cast hi:
    1<(g.h.eval (s.P+z)).rootMultiplicity 0))
  rw[g.h_add,add_assoc] at d
  exact d.flip.mp (s.cutR.down (by have:=q.bds.1;omega))
 have ex (c:L) (w:c≠0):Exact (C c) 0:=by
  refine ⟨by simp[cut],fun h=>?_⟩
  have e:=(cut_ord (C_ne_zero.mpr w)).mp h
  simp at e
 obtain ⟨c,hc⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hc
 have z:=ex 1 one_ne_zero
 have v:=ex c hc.1
 have e:=ex (1+c) (by rw[←CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact hc.2)
 rw[map_add] at e
 have a:=z.branch v e (B:=B) (by omega) (sq _) (sq _)
 have eq:=(sq (C 1)).flip
 rw[z.crit (B:=B) (by omega),z.crit (B:=B) (by omega)] at eq
 have l:=eq.mp a
 exact be.strict ((cutB _ B).down (by omega))
theorem far51 (q:s.marked51) (ac:cut g.a 1) (be:Exact g.b 1) (i:Fin 4)
  (a:0< m.dist s.P (f.θ i)):1≤ m.dist s.P (f.θ i):=by
 by_contra! h
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have tn:0< t:=a
 have tl:t<1:=h
 have val:m.val z=t:=(max_eq_right ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le).symm
 have zn:z≠0:=f.away s i
 have r:=f.root i
 have v:emb L s.P+z=f.θ i:=by unfold z;rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[←v] at r
 have eq:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
  simp only[Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   eval_mul,eval_add,eval_C,eval_X,eval_pow] at r
  rw[show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at r
  rw[g.h_eval]
  simp only[map_add,map_mul,map_pow]
  linear_combination r
 have s1:=eq_neg_of_add_eq_zero_left eq
 rw[CharTwo.neg_eq] at s1
 have l:m.low z t:=Or.inr val.ge
 have H:m.low (emb L (g.h.eval s.P)+emb L g.a*z^4) (min 3 (1+4*t)):=by
  refine Measure.low.plus ?_ ?_
  ·apply (m.low_poly (s.cutR.down q.bds.1)).weaken
   norm_num
  apply ((m.low_poly ac).mul (l.pow 4)).weaken
  norm_num
 rw[s1] at H
 have bn:emb L g.b≠0:=fun v=>be.ne (Measure.injective (by rwa [map_zero]))
 have h:=H.bound (mul_ne_zero bn (pow_ne_zero _ zn))
 rw[m.prod bn (pow_ne_zero _ zn),m.pol be.ne,be.order,sq,m.prod zn zn,val] at h
 norm_num at h
 rcases h with lo|hi<;>linarith
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
section
theorem part51 (q:s.marked51) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (low:x≤2*min 1 (m.dist s.P (f.θ i))-1∨(x=0∧m.dist s.P (f.θ i)=0)):
  (∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+5*x≤5*f.F i+p.refund51 f s i:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have sa:s∈p.all51:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain ⟨t,_,best,bnd⟩:=p.best51 f 1 i ⟨s,sa⟩
 apply (add_le_add bnd le_rfl).trans
 by_cases z:x≤0
 ·linarith [f.basic51 t p.hp i,p.refundNN51 f s i]
 obtain lo|⟨zx,_⟩:=low
 ·have d:0< m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
  have e:0< m.dist t.P (f.θ i):=d.trans_le (best s sa)
  have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr (m.dist_share (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
  have r:=f.save51 t p.hp i (q.stable key)
  have h:=min_le_min (le_refl (1:ℝ)) (best s sa)
  linarith [p.refundLimit51 f s i t key.symm]
 linarith
include f in
theorem offset51 [Infinite L] (q:s.marked51) (a:s∈p.S 0) (x:Fin 4→ℝ)
  (low:∀i,x i≤2*min 1 (m.dist s.P (f.θ i))-1∨(x i=0∧m.dist s.P (f.θ i)=0))
  (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V≤5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.flow51 f 1 p.unmarked51
 rw[p.base51 f 1 (by decide),ite_eq_left K,←Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.part51 f s q a i (x i) (low i))
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,p.refundAll51 f s q] at r
 have t:10+(∑j∈Finset.range B,pay51 1 j*p.E j) ≤
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.cohort51 s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold Factors.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
theorem marked51 [Infinite L] (q:s.marked51) (a:s∈p.S 0)
  (alone:(∑t∈p.S 0,t.m 0)≤3∨(cut g.a 1∧Exact g.b 1)):
  10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[Factors.gap,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases alone with le|⟨ac,bc⟩
 ·refine p.offset51 f s q a (fun i=>2*min 1 (m.dist s.P (f.θ i))-1) (fun _=>Or.inl le_rfl) ?_
  have h:(∑t∈p.S 0,(t.m 0:ℝ))≤3:=by exact_mod_cast le
  rw[Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const]
  norm_num
  linarith [mul_le_mul_of_nonneg_right h f.zero]
 refine p.offset51 f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) ?_ ?_
 ·intro i
  rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
  ·exact Or.inr ⟨by rw[←z];norm_num,z.symm⟩
  rw[min_eq_left (f.far51 s q ac bc i pos)]
  exact Or.inl (by norm_num)
 have h:(∑t∈p.S 0,(t.m 0:ℝ))≤5:=by
  have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)≤5:=by unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast v
 linarith [f.valBound51 s q bc,mul_le_mul_of_nonneg_right h f.zero]
end
end Curve.Forest
namespace Curve
variable (p:Forest g B) (s:g.Sect B)
theorem Forest.alone51 (q:s.marked51) (a:s∈p.S 0) (fit:s.P.eval 0=0)
  (fo:OrdinaryOrder g.f 3) (ho:OrdinaryOrder g.h 3)
   :
  ((∑t∈p.S 0,t.m 0)≤3∨(cut g.a 1∧Exact g.b 1))∨(Exact g.a 1∧cut g.b 2):=by
 by_cases z:cut g.a 1∧Exact g.b 1
 ·exact Or.inl (Or.inr z)
 by_cases zz:Exact g.a 1∧cut g.b 2
 ·exact Or.inr zz
 left;left
 have c:g.c.eval 0=0:=by
  simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_zero_eq_eval_zero] using ho 0 0 (by decide)
 have b:g.b.eval 0=0:=by
  simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero_eq_eval_zero] using ho 0 2 (by decide)
 have Rh:residue g.h=C (g.a.eval 0)*X^4:=by simp[residue,Curve.h,b,c]
 have force (t:g.Sect B) (ht:t∈p.S 0):t.P.eval 0=0:=by
  have low:0< t.m 0:=(p.row 0).pos t ht
  have ev (A:L[X]) (low:(X-C (t.P.eval 0))^t.m 0∣A):A.eval (t.P.eval 0)=0:=by
   obtain ⟨r,rfl⟩:=low
   simp[zero_pow (show t.m 0≠0 by omega)]
  by_contra v
  have ag:g.a.eval 0=0:=by
   have h:=ev _ t.first_h
   rw[Rh,eval_mul,eval_C,eval_pow,eval_X] at h
   exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
  have bc:cut g.b 1:=(cutB _ B).down q.bds.2.1
  have ac:cut g.a 1:=by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact ag
  have be:cut g.b 2:=by
   by_contra e
   exact z ⟨ac,bc,e⟩
  have bd:g.b.derivative.eval 0=0:=by
   obtain ⟨r,h⟩:=be.deriv
   rw[h,eval_mul,eval_pow,eval_X]
   norm_num
  have ae:cut g.a 2:=by
   by_contra e
   exact zz ⟨⟨ac,e⟩,be⟩
  have ad:g.a.derivative.eval 0=0:=by
   obtain ⟨r,h⟩:=ae.deriv
   rw[h,eval_mul,eval_pow,eval_X]
   norm_num
  have w0:g.w.eval 0=0:=by
   simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_zero_eq_eval_zero] using fo 0 0 (by decide)
  have v0:g.v.eval 0=0:=by
   simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using fo 0 2 (by decide)
  have cd:g.c.derivative.eval 0=0:=by
   simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using fo 0 1 (by decide)
  have Rf:residue g.f=C (g.u.eval 0)*X^4:=by
   simp[residue,Curve.f,bd,w0,v0,cd,ad]
  have h:=ev _ t.first_f
  rw[Rf,eval_mul,eval_C,eval_pow,eval_X] at h
  have ud:=(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
  rcases p.hp with fp|hp
  ·exact fp (by simp[Rf,ud])
  exact hp (by simp[Rh,ag])
 have single:p.S 0={s}:=by
  ext t
  rw[Finset.mem_singleton]
  exact ⟨fun ht=>(p.row 0).inj ht a (by simp[Sect.key0,force t ht,fit]),fun h=>h.symm ▸ a⟩
 rw[single,Finset.sum_singleton]
 simpa [Sect.m] using q.1.le
end Curve
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem bright51 (q:s.marked51) (ac:cut g.a 1) (i:Fin 4) (a:0< m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)≤1):
  4*m.dist s.P (f.θ i)≤f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tt:t≤1:=b
 have tn:0≤ t:=a.le
 have xn:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) (1+4*t):=by
  rw[f.lateral51 s i z rfl]
  obtain ⟨qr,qb,_⟩:=q.bds
  have H:cut (horiz51 (g.h.eval s.P)) (max 4 (s.M 2)):=by
   rcases le_total (s.M 2) 4 with le|ge
   ·rw[max_eq_left le];exact xr51 (s.cutR.down qr) (by omega)
   rw[max_eq_right ge]
   exact horizCut51 (s.cutR.down (s.leR 2))
  have X1:cut (X:L[X]) 1:=by simp[cut]
  apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·apply Measure.low.plus
     ·exact ((m.low_poly H).mul zt).weaken (by
      have u:(4:ℝ)≤(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
      linarith)
     have di:cut (g.D s.P) 2:=(cutB _ B).down q.2
     exact ((m.low_poly (X1.mul di)).mul (zt.pow 2)).weaken (by norm_num;linarith)
    have bi:cut g.b 1:=(cutB _ B).down qb
    exact ((m.low_poly (xr51 bi (by omega))).mul (zt.pow 3)).weaken (by norm_num;linarith)
   have ei:cut (X*g.E s.P) 1:=by simp[cut]
   exact ((m.low_poly ei).mul (zt.pow 4)).weaken (by norm_num)
  exact ((m.low_poly (horizCut51 ac)).mul (zt.pow 5)).weaken (by norm_num;linarith)
 have lim:=h.bound (mul_ne_zero xn (f.fn i))
 rw[m.prod xn (f.fn i),m.pol X_ne_zero] at lim
 rw[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at lim
 rw[F]
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
section
theorem brightpart51 (q:s.marked51) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (low:x=min 1 (m.dist s.P (f.θ i))) (ac:cut g.a 1):
  (∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+5*x≤5*f.F i+p.refund51 f s i:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have sa:s∈p.all51:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain ⟨t,_,best,bnd⟩:=p.best51 f 1 i ⟨s,sa⟩
 apply (add_le_add bnd le_rfl).trans
 by_cases z:x≤0
 ·linarith [f.basic51 t p.hp i,p.refundNN51 f s i]
 have d:0< m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
 have e:0< m.dist t.P (f.θ i):=d.trans_le (best s sa)
 have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr (m.dist_share (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
 have qt:=q.stable key
 have h:=min_le_min (le_refl (1:ℝ)) (best s sa)
 rcases le_total 1 (m.dist t.P (f.θ i)) with hi|lo
 ·have r:=f.save51 t p.hp i qt
  rw[min_eq_left hi] at r h
  linarith [p.refundLimit51 f s i t key.symm]
 apply le_trans _ (le_add_of_nonneg_right (p.refundNN51 f s i))
 apply (add_le_add (t.weighted51 p.hp 1 B _) le_rfl).trans
 have cut:min (B:ℝ) (m.dist t.P (f.θ i))≤1:=(min_le_right _ _).trans lo
 rw[t.low51 (show 1≤ B by omega) (by simpa using lo:m.dist t.P (f.θ i)≤((1:ℕ):ℝ)),
  Nat.cast_one,max_eq_left (sub_nonpos.mpr cut)]
 rw[t.fee_step,frac,Nat.cast_zero,min_eq_left e.le,Nat.cast_one,min_eq_right lo]
 simp[Sect.fee,Sect.m,qt.1]
 linarith [f.bright51 t qt ac i e lo,min_le_right (1:ℝ) (m.dist s.P (f.θ i)),best s sa]
include f in
theorem brightoffset51 [Infinite L] (q:s.marked51) (a:s∈p.S 0) (x:Fin 4→ℝ)
  (low:∀i,x i=min 1 (m.dist s.P (f.θ i))) (ac:cut g.a 1)
  (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V≤5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.flow51 f 1 p.unmarked51
 rw[p.base51 f 1 (by decide),ite_eq_left K,←Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.brightpart51 f s q a i (x i) (low i) ac)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,p.refundAll51 f s q] at r
 have t:10+(∑j∈Finset.range B,pay51 1 j*p.E j) ≤
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.cohort51 s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold Factors.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
theorem correct51 [Infinite L] (q:s.marked51) (a:s∈p.S 0)
  (fit:s.P.eval 0=0)
  (fo:OrdinaryOrder g.f 3) (ho:OrdinaryOrder g.h 3):
  10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[Factors.gap,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases p.alone51 s q a fit fo ho with alt|⟨ac,_⟩
 ·exact p.marked51 f s q a alt
 refine p.brightoffset51 f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) (fun _=>rfl) ac.low ?_
 have h:(∑t∈p.S 0,(t.m 0:ℝ))≤5:=by
  have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)≤5:=by unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast v
 have lim:=f.cap
 rw[ite_eq_right ac.ne,ac.order,Nat.cast_one] at lim
 linarith [mul_le_mul_of_nonneg_right h f.zero]
