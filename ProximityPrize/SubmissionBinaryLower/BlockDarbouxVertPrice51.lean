import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectClip51
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section UnitBlockDarbouxBrightAll51
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
section
theorem VbP (i:Fin 4) (a:0< m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)<=1):
  (s.M 1:ℝ)*m.dist s.P (f.θ i)<= f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tn:0<= t:=a.le
 have tt:t<=1:=b
 rw[F]
 apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith [min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i)
 rw[f.shift_eval s i z rfl]
 have scale (u:ℕ) (k:ℕ) (h:s.M 1<= u+k):
   (s.M 1:ℝ)*t<=(u:ℝ)+k*t:=by
  have e:(s.M 1:ℝ)<= u+(k:ℝ):=by exact_mod_cast h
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
theorem xPB {j:ℕ} (jp:0< j) (pos:0< f.gap s j) (z:L[X]) (low:cut z j):
  cut (g.h.eval (s.P+z)) (s.M j+1):=by
 let p:=s.P+z
 by_cases pn:g.h.eval p=0
 ·rw[show g.h.eval (s.P+z)=0 from pn];exact dvd_zero _
 have hn (i:Fin 4):emb L p+f.θ i≠0:=by
  intro w
  have e:=eq_neg_of_add_eq_zero_left w
  rw[CharTwo.neg_eq] at e
  have q:emb L (g.h.eval p)=0:=by rw[<-eval_map_apply,e,f.root]
  exact pn (Measure.injective (by rwa [map_zero]))
 have h:cut (p+s.P) j:=by simpa [p,add_comm,add_assoc,add_left_comm,CharTwo.add_self_eq_zero] using low
 have bal:f.H s j<=((g.h.eval p).rootMultiplicity 0:ℝ):=by
  rw[H,ite_eq_right jp.ne',f.val p pn]
  exact add_le_add le_rfl (Finset.sum_le_sum (fun i _=>m.dist_symm h _ (hn i)))
 have lt:(s.M j:ℝ)<((g.h.eval p).rootMultiplicity 0:ℝ):=(sub_pos.mp pos).trans_le bal
 exact (cut_ord pn).mpr (Nat.succ_le_of_lt (by exact_mod_cast lt:s.M j<(g.h.eval p).rootMultiplicity 0))
theorem uAl4 [Infinite L] {j:ℕ} (jp:0< j) (pos:0< f.gap s j):
  s.M j< s.r/\s.M j< Curve.Sect.a g B+4*j/\s.M j< Curve.Sect.b g B+2*j:=by
 have first:=f.xPB s jp pos 0 (dvd_zero _)
 rw[add_zero] at first
 have u:s.M j+1<= s.r:=(cut_ord s.good).mp first
 have sq (z:L[X]) (low:cut z j):cut (g.a*z^4+g.b*z^2) (s.M j+1):=by
  have d:=f.xPB s jp pos z low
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
 have e:=ex (1+c) (by rw[<-CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact hc.2)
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
def FnH (s:g.Sect B) (j:ℕ):Prop:=
 (s.M (j+1)=s.d+(j+1)+1->2<= s.m j)/\(s.M (j+1)=s.e+3*(j+1)+1->4<= s.m j)
theorem uAuB (s:g.Sect B):s.FnH 0:=by
 have:=s.step 0;rw[zero] at this
 unfold FnH;omega
end Sect
variable (f:Factors g m) {j:ℕ}
theorem Layer.uiW [Infinite L] (S:Finset (g.Sect B))
  (pos:∀s∈S,0< s.m (j+1))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) (a:g.Sect B)
  (bridge:∀s∈Layer.children j S a,s.FnH j)
  (h:0< f.gap a (j+1)):
  6*(∑s∈Layer.children j S a,s.m (j+1))<=5*a.m j:=by
 let A:=Layer.children j S a
 change 6*(∑s∈A,s.m (j+1))<=_
 by_cases q:A.Nonempty
 ·obtain ⟨s,hs⟩:=q
  have act (t:g.Sect B) (ht:t∈A):=pos t (Finset.mem_of_mem_filter t ht)
  have key:s.key j=a.key j:=(Finset.mem_filter.mp hs).2
  rw[<-s.same_m a key]
  have gt:0< f.gap s (j+1):=by rw[f.same s ((s.keyeq a j).mp key)];exact h
  obtain ⟨r,ha,hb⟩:=f.uAl4 s (show 0< j+1 by omega) gt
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
def wij (k j:ℕ):ℕ:=if j< k then 5 else 6
def uAZh:= ∀j,j+1=k->∀s∈p.S (j+1),s.FnH j
theorem FUq:p.uAZh 1:=by
 intro j hj s _
 have:j=0:=by omega
 rw[this];exact s.uAuB
theorem uDd9 [Infinite L] (j:ℕ)
  (bridge:∀s∈p.S (j+1),s.FnH j):
  6*p.carry f (j+1)<=5*∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1):=by
 let a:=p.row j
 let b:=p.row (j+1)
 unfold carry S
 rw[<-a.group b.S b.pos,Finset.mul_sum,Finset.mul_sum]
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
 ·rw[<-z];simp
 have bound:6*(∑s∈Layer.children j b.S t,(s.m (j+1):ℝ))<=5*(t.m j:ℝ):=by
  exact_mod_cast Layer.uiW f b.S b.pos b.inj t
   (fun s hs=>bridge s (Finset.mem_of_mem_filter s hs)) pos
 rw[<-mul_assoc,<-mul_assoc]
 exact mul_le_mul_of_nonneg_right bound pos.le
theorem VnT [Infinite L] (j:ℕ) (sw:p.uAZh k):
  wij k j*p.E j+wij k (j+1)*p.carry f (j+1)<=
  wij k j*p.price f j+wij k j*p.carry f j:=by
 by_cases q:j+1=k
 ·have eq:p.E j+∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1)=p.price f j+p.carry f j:=by
   rw[E,price,carry,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun s _=>local_eq f s j
  rw[wij,wij,ite_eq_left (by omega:j< k),ite_eq_right (by omega: ¬ j+1< k)]
  norm_num
  linarith [p.uDd9 f j (sw j q)]
 have eq:wij k (j+1)=wij k j:=by unfold wij;split_ifs<;> omega
 rw[eq,<-mul_add,<-mul_add]
 exact mul_le_mul_of_nonneg_left (p.move f j) (by positivity)
theorem qg0 [Infinite L] (sw:p.uAZh k):
  (∑j∈Finset.range B,wij k j*p.E j)<=∑j∈Finset.range B,wij k j*p.price f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,wij k j*p.E j)+wij k n*p.carry f n<=
   ∑j∈Finset.range n,wij k j*p.price f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ]
   linarith [p.VnT f k j sw]
 have q:0<= p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) q)) (e B)
end Curve.Forest
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
def wpA (k n:ℕ) (z:ℝ):ℝ:=
 ∑j∈Finset.range n,(wij k j:ℝ)*((s.m j:ℝ)*frac j z)
theorem weR {k n:ℕ} (le:k<= n) {z:ℝ} (low:z<=(k:ℝ)):
  s.fee n z=s.fee k z:=by
 induction n,le using Nat.le_induction with
 | base=>rfl
 | succ n le ih=>
  rw[s.fee_step,frac_eq (low.trans (by exact_mod_cast le:(k:ℝ)<= n))]
  simpa
theorem uBPv (hp:g.Prim) (j:ℕ):s.m j<=5:=by
 induction j with
 | zero=>exact s.le_first hp
 | succ j ih=>simpa using (s.conc (j+1) (Nat.succ_pos j)).trans (by simpa)
theorem uAnW (hp:g.Prim) (k n:ℕ) (z:ℝ):
  s.wpA k n z<=5*s.fee n z+5*max 0 (min (n:ℝ) z-k):=by
 induction n with
 | zero=>simp[wpA,fee]
 | succ j ih=>
  have h:s.wpA k (j+1) z=s.wpA k j z+(wij k j:ℝ)*((s.m j:ℝ)*frac j z):=
   Finset.sum_range_succ _ _
  rw[h,s.fee_step]
  by_cases q:j< k
  ·have h:min ((j+1:ℕ):ℝ) z<= k:=(min_le_left _ _).trans (by exact_mod_cast q:((j+1:ℕ):ℝ)<= k)
   have i:min (j:ℝ) z<= k:=(min_le_left _ _).trans (by exact_mod_cast q.le)
   rw[max_eq_left (sub_nonpos.mpr i)] at ih
   rw[wij,ite_eq_left q,max_eq_left (sub_nonpos.mpr h)]
   norm_num
   linarith
  have e:(k:ℝ)<= j:=by exact_mod_cast (not_lt.mp q)
  rw[wij,ite_eq_right q]
  rcases le_total z (k:ℝ) with lo|hi
  ·rw[min_eq_right (lo.trans e)] at ih
   rw[frac_eq (lo.trans e),min_eq_right (lo.trans (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))))]
   simpa using ih
  have h₀:=le_min e hi
  have h₁:=le_min (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))) hi
  rw[max_eq_right (sub_nonneg.mpr h₀)] at ih
  rw[max_eq_right (sub_nonneg.mpr h₁)]
  have net:=mul_le_mul_of_nonneg_right (by exact_mod_cast s.uBPv hp j:(s.m j:ℝ)<=5) (frac_nn j z)
  norm_num
  unfold frac at *
  push_cast at *
  linarith
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem VKJ (hp:g.Prim) (i:Fin 4):
  s.wpA 1 B (m.dist s.P (f.θ i))<=5*f.F i:=by
 let z:=m.dist s.P (f.θ i)
 apply (s.uAnW hp 1 B z).trans
 by_cases zero:B=0
 ·subst B
  have e:0<= z:=m.dist_nn _ _
  simp[Curve.Sect.fee,min_eq_left e]
  linarith [f.F_nn i]
 obtain lo|hi:=le_total z 1
 ·have cut:min (B:ℝ) z<=1:=(min_le_right _ _).trans lo
  have ne:1<= B:=by omega
  rw[s.weR ne (by simpa:z<=((1:ℕ):ℝ)),Nat.cast_one,max_eq_left (sub_nonpos.mpr cut)]
  have hz:0<= z:=m.dist_nn _ _
  rw[s.fee_step,frac,Nat.cast_zero,min_eq_left hz,Nat.cast_one,min_eq_right lo]
  simp[Curve.Sect.fee,Curve.Sect.m]
  rcases hz.eq_or_lt with q|pos
  ·rw[<-q];linarith [f.F_nn i]
  exact f.VbP s i pos lo
 have v:max 0 (min (B:ℝ) z-1)<= z-1:=max_le (by linarith) (sub_le_sub_right (min_le_right _ _) _)
 have pos:0< z:=by linarith
 rw[Nat.cast_one]
 have h:s.fee B z+z-1<= f.F i:=f.gain s i pos
 linarith
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (k:ℕ)
def zJq:=(Finset.range B).biUnion p.S
theorem qli (i:Fin 4) (active:p.zJq.Nonempty):
  ∃t∈p.zJq,
   (∀s∈p.zJq,m.dist s.P (f.θ i)<= m.dist t.P (f.θ i))/\
   (∑j∈Finset.range B,wij k j*p.root m (f.θ i) j)<= t.wpA k B (m.dist t.P (f.θ i)):=by
 obtain ⟨t,ht,best⟩:=Finset.exists_max_image p.zJq (fun s=>m.dist s.P (f.θ i)) active
 refine ⟨t,ht,best,?_⟩
 apply Finset.sum_le_sum
 intro j hj
 exact mul_le_mul_of_nonneg_left (p.one m _ t j (fun s hs=>best s
  (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩))) (by positivity)
theorem qkC (kp:0< k):
  (∑j∈Finset.range B,wij k j*p.price f j) =
  (if 0< B then 5*∑s∈p.S 0,(s.m 0:ℝ)*f.V else 0)+
   ∑i,∑j∈Finset.range B,wij k j*p.root m (f.θ i) j:=by
 simp_rw[p.sum_step f,mul_add,Finset.mul_sum,mul_ite,mul_zero]
 rw[Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_comm (s:=Finset.range B)]
 simp[wij,kp,Finset.mul_sum]
include f in
theorem Xh0 [Infinite L]:
  (∑j∈Finset.range B,wij 1 j*∑s∈p.S j,(s.m j)^2)<=5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 by_cases active:p.zJq.Nonempty
 ·have vert:(∑s∈p.S 0,(s.m 0:ℝ))<=5:=by
   have h:(∑s∈p.S 0,s.m 0)<=5:=by
    have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
    unfold firstCap at u;split_ifs at u<;>omega
   exact_mod_cast h
  have root (i:Fin 4):(∑j∈Finset.range B,wij 1 j*p.root m (f.θ i) j)<=5*f.F i:=by
   obtain ⟨t,_,_,bound⟩:=p.qli f 1 i active
   exact bound.trans (f.VKJ t p.hp i)
  have h:=(p.qg0 f 1 p.FUq)
  rw[p.qkC f 1 (by decide),<-Finset.sum_mul] at h
  have v:=mul_le_mul_of_nonneg_right vert f.zero
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
  rw[<-Finset.mul_sum] at q
  have t:(∑j∈Finset.range B,wij 1 j*p.E j)<=5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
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
def u2J (p:L[X]):=X*p.derivative+p
theorem VM9 {p:L[X]} {n:ℕ} (a:cut p n) (odd:n=1\/n=3):
  cut (u2J p) (n+1):=by
 obtain ⟨q,rfl⟩:=a
 have two:(2:L[X])=0:=CharTwo.two_eq_zero
 have th:(3:L[X])=1:=by linear_combination two
 unfold u2J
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
theorem uA2x (i:Fin 4) (z:Ext L) (e:z=emb L s.P+f.θ i):
  emb L X*(g.f.map (emb L)).eval (f.θ i)=
  emb L (u2J (g.h.eval s.P))*z+emb L (X*g.D s.P)*z^2+emb L (u2J g.b)*z^3+
   emb L (X*g.E s.P)*z^4+emb L (u2J g.a)*z^5:=by
 have h:=f.root i
 have v:emb L s.P+z=f.θ i:=by rw[e,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[<-v] at h
 have r:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
  simp only[Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
  rw[show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at h
  rw[g.h_eval]
  simp only[map_add,map_mul,map_pow]
  linear_combination h
 rw[f.shift_eval s i z e]
 simp only[u2J,map_mul,map_add]
 linear_combination -z*r
end Factors
namespace Curve.Sect
def umW (s:g.Sect B):Prop:=s.M 1=3/\2<= s.d
theorem umW.bds {s:g.Sect B} (h:s.umW):
  3<= s.r/\1<= b g B/\s.m 1<=2:=by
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
theorem uAhK {p:L[X]} {n:ℕ} (a:cut p n):cut (u2J p) n:=by
 have z:cut (X:L[X]) 1:=by simp[cut]
 exact ((z.mul a.deriv).down (by omega)).add a
theorem xSs (i:Fin 4) (q:s.umW) (a:0< m.dist s.P (f.θ i)) (w:ℝ)
  (low:w<=(max 4 (s.M 2):ℕ)+m.dist s.P (f.θ i))
  (d2:w<=3+2*m.dist s.P (f.θ i))
  (d3:w<=2+3*m.dist s.P (f.θ i))
  (d4:w<=1+4*m.dist s.P (f.θ i))
  (d5:w<=5*m.dist s.P (f.θ i)):
  w<=1+f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have xn:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) w:=by
  rw[f.uA2x s i z rfl]
  obtain ⟨qr,qb,_⟩:=q.bds
  have H:cut (u2J (g.h.eval s.P)) (max 4 (s.M 2)):=by
   obtain le|ge:=le_total (s.M 2) 4
   ·rw[max_eq_left le];exact VM9 (s.cutR.down qr) (by omega)
   rw[max_eq_right ge]
   exact uAhK (s.cutR.down (s.leR 2))
  have X1:cut (X:L[X]) 1:=by simp[cut]
  apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·apply Measure.low.plus
     ·exact ((m.low_poly H).mul zt).weaken low
     have di:cut (g.D s.P) 2:=(cutB _ B).down q.2
     exact ((m.low_poly (X1.mul di)).mul (zt.pow 2)).weaken (by norm_num;exact d2)
    have bi:cut g.b 1:=(cutB _ B).down qb
    exact ((m.low_poly (VM9 bi (by omega))).mul (zt.pow 3)).weaken (by norm_num;exact d3)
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
theorem Fxt (q:s.umW) (i:Fin 4) (x:ℝ) (xq:x=m.dist s.P (f.θ i)) (lo:0<= x)
  (hi:x<=1):5*x<=1+f.F i:=by
 rcases lo.eq_or_lt with rfl|a
 ·linarith [f.F_nn i]
 have h:(4:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 refine f.xSs s i q (by rwa [<-xq]) _ ?_ ?_ ?_ ?_ ?_<;>rw[<-xq]<;>linarith
theorem uCXM (q:s.umW) (i:Fin 4) (x:ℝ) (xq:x=m.dist s.P (f.θ i)) (lo:1<= x)
  (hi:x<=2):4+(s.m 1:ℝ)*(x-1)<= f.F i:=by
 have a:0< m.dist s.P (f.θ i):=by linarith
 have mid:(s.m 1:ℝ)<=2:=by exact_mod_cast q.bds.2.2
 have h:(4:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 have lim:(s.m 1:ℝ)*(x-1)<=2*(x-1):=
  mul_le_mul_of_nonneg_right mid (by linarith)
 have first:5+(s.m 1:ℝ)*(x-1)<=(max 4 (s.M 2):ℕ)+x:=by
  obtain small|large:=le_or_gt (s.m 1) 1
  ·have l:(s.m 1:ℝ)<=1:=by exact_mod_cast small
   linarith [mul_le_mul_of_nonneg_right l (show 0<= x-1 by linarith)]
  have u:=q.1
  have e:s.M 1+s.m 1=s.M 2:=s.step 1
  have g:(5:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (show 5<= max 4 (s.M 2) by omega)
  linarith
 have v:5+(s.m 1:ℝ)*(x-1)<=1+f.F i:=by
  refine f.xSs s i q a _ ?_ ?_ ?_ ?_ ?_<;>rw[<-xq]<;>linarith
 linarith
end
section
theorem xQu (hp:g.Prim) (i:Fin 4) (q:s.umW):
  s.wpA 1 B (m.dist s.P (f.θ i))+5*(2*min 1 (m.dist s.P (f.θ i))-1)
   <= 5*f.F i+(s.m 1:ℝ)*frac 1 (m.dist s.P (f.θ i)):=by
 let z:=m.dist s.P (f.θ i)
 have B2:2<= B:=by have:=s.rc;have:=q.bds.1;omega
 have nn:0<= z:=m.dist_nn _ _
 have lt:min (B:ℝ) z<= z:=min_le_right _ _
 have bonus:s.wpA 1 B z=s.wpA 2 B z+(s.m 1:ℝ)*frac 1 z:=by
  have step (n:ℕ) (u:2<= n):s.wpA 1 n z=s.wpA 2 n z+(s.m 1:ℝ)*frac 1 z:=by
   induction n,u using Nat.le_induction with
   | base=>norm_num[Curve.Sect.wpA,Finset.sum_range_succ,Curve.Forest.wij];ring
   | succ n le ih=>
    unfold Curve.Sect.wpA at *
    rw[Finset.sum_range_succ,Finset.sum_range_succ,ih]
    rw[Curve.Forest.wij,Curve.Forest.wij,ite_eq_right (by omega: ¬ n<1),ite_eq_right (by omega: ¬ n<2)]
    ring
  exact step B B2
 rw[bonus,add_right_comm]
 apply add_le_add<;>try exact le_rfl
 apply (add_le_add (s.uAnW hp 2 B z) le_rfl).trans
 rw[Nat.cast_ofNat]
 obtain lo|hi:=le_total z 1
 ·rw[s.weR (show 1<= B by omega) (by simpa:z<=((1:ℕ):ℝ)),
   max_eq_left (sub_nonpos.mpr (by linarith:min (B:ℝ) z<=2)),min_eq_right lo]
  have ce:=f.Fxt s q i z rfl nn lo
  have e:s.fee 1 z=3*z:=by
   rw[s.fee_step,frac,Nat.cast_zero,min_eq_left nn,Nat.cast_one,min_eq_right lo]
   simp[Curve.Sect.fee,Curve.Sect.m,q.1]
  rw[e];linarith
 rw[min_eq_left hi]
 obtain le|ge:=le_total z 2
 ·rw[s.weR B2 (by simpa:z<=((2:ℕ):ℝ)),max_eq_left (sub_nonpos.mpr (lt.trans le))]
  have ce:=f.uCXM s q i z rfl hi le
  have e:s.fee 2 z=3+(s.m 1:ℝ)*(z-1):=by
   have ql:((1:ℕ):ℝ)<= z:=by simpa
   have qr:z<=((1+1:ℕ):ℝ):=by norm_num;exact le
   rw[s.fee_step,s.fee_eq ql,frac,min_eq_right qr,min_eq_left ql,q.1]
   norm_num
  rw[e];linarith
 have v:max 0 (min (B:ℝ) z-2)<= z-2:=max_le (by linarith) (sub_le_sub_right lt _)
 have h:s.fee B z+z-1<= f.F i:=f.gain s i (by change 0< z;linarith)
 linarith
end
end Factors
namespace Curve.Sect
theorem umW.stable {s t:g.Sect B} (q:s.umW) (e:s.key 0=t.key 0):t.umW:=by
 have l:cut (s.P+t.P) 1:=(s.keyeq t 0).mp e
 have b1:cut g.b 1:=(cutB _ B).down q.bds.2.1
 have v:cut (g.D s.P+g.D t.P) 2:=by
  obtain ⟨p,hp⟩:=b1.mul l
  unfold Curve.D
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-derivative_add,<-mul_add,hp]
  rw[show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
   CharTwo.add_self_eq_zero,zero_mul,zero_add]
  rw[cut,sq];exact dvd_mul_right (X*X) p.derivative
 have K:2<= B:=by have:=s.rc;have:=q.bds.1;omega
 exact ⟨(s.same t 1 l).symm.trans q.1,(v.flip.mp ((cutB _ B).down q.2)).toOrd K⟩
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem uCBP [Infinite L] (q:s.umW):
  f.gap s 1=0/\f.gap s 2=0:=by
 obtain ⟨eq,d⟩:=q
 have eq':s.M 1= min s.r (min (Curve.Sect.a g B+4*1) (min (Curve.Sect.b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have eq'':s.M 2= min s.r (min (Curve.Sect.a g B+4*2) (min (Curve.Sect.b g B+2*2)
  (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
 constructor
 ·symm;apply (f.nonneg s 1).eq_of_not_lt
  intro pos
  have:=f.uAl4 s (show 0<1 by decide) pos
  omega
 symm;apply (f.nonneg s 2).eq_of_not_lt
 intro pos
 have:=f.uAl4 s (show 0<2 by decide) pos
 omega
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
def uwh:=Layer.children 0 (p.S 1) s
def jUY (i:Fin 4):= ∑t∈p.uwh s,(t.m 1:ℝ)*frac 1 (m.dist t.P (f.θ i))
theorem uBEd [Infinite L] (q:s.umW):
  (∑i,p.jUY f s i)=∑t∈p.uwh s,(t.m 1:ℝ)^2:=by
 unfold jUY
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro t ht
 have e:=q.stable (Finset.mem_filter.mp ht).2.symm
 obtain ⟨eq1,eq2⟩:=f.uCBP t e
 have c:=local_eq f t 1
 rw[eq1,eq2] at c
 rw[<-Finset.mul_sum]
 simp only[Factors.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
  <-Finset.sum_sub_distrib,mul_zero,add_zero] at c
 exact c.symm
theorem VEW (i:Fin 4):0<= p.jUY f s i:=
 Finset.sum_nonneg fun _ _=>mul_nonneg (by positivity) (frac_nn _ _)
theorem uBEe (i:Fin 4) (t:g.Sect B) (e:t.key 0=s.key 0):
  (t.m 1:ℝ)*frac 1 (m.dist t.P (f.θ i))<= p.jUY f s i:=by
 by_cases z:t.m 1=0
 ·rw[z,Nat.cast_zero,zero_mul];exact p.VEW f s i
 obtain ⟨u,hu,eq⟩:=(p.row 1).cover t (Nat.pos_of_ne_zero z)
 have cut2:cut (u.P+t.P) 2:=(u.keyeq t 1).mp eq
 have us:u.key 0=s.key 0:=((u.keyeq t 0).mpr (cut2.down (by omega))).trans e
 have sub:u∈p.uwh s:=Finset.mem_filter.mpr ⟨hu,us⟩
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
theorem uD0f [Infinite L] (q:s.umW) (be:Exact g.b 1):f.V<=1:=by
 by_contra! h
 have K:3<= B:=le_trans q.bds.1 s.rc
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
 have e:=ex (1+c) (by rw[<-CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact hc.2)
 rw[map_add] at e
 have a:=z.branch v e (B:=B) (by omega) (sq _) (sq _)
 have eq:=(sq (C 1)).flip
 rw[z.crit (B:=B) (by omega),z.crit (B:=B) (by omega)] at eq
 have l:=eq.mp a
 exact be.strict ((cutB _ B).down (by omega))
theorem far51 (q:s.umW) (ac:cut g.a 1) (be:Exact g.b 1) (i:Fin 4)
  (a:0< m.dist s.P (f.θ i)):1<= m.dist s.P (f.θ i):=by
 by_contra! h
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have tn:0< t:=a
 have tl:t<1:=h
 have val:m.val z=t:=(max_eq_right ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le).symm
 have zn:z≠0:=f.away s i
 have r:=f.root i
 have v:emb L s.P+z=f.θ i:=by unfold z;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[<-v] at r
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
theorem FYE (q:s.umW) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (low:x<=2*min 1 (m.dist s.P (f.θ i))-1\/(x=0/\m.dist s.P (f.θ i)=0)):
  (∑j∈Finset.range B,wij 1 j*p.root m (f.θ i) j)+5*x<=5*f.F i+p.jUY f s i:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have sa:s∈p.zJq:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain ⟨t,_,best,bnd⟩:=p.qli f 1 i ⟨s,sa⟩
 apply (add_le_add bnd le_rfl).trans
 by_cases z:x<=0
 ·linarith [f.VKJ t p.hp i,p.VEW f s i]
 obtain lo|⟨zx,_⟩:=low
 ·have d:0< m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
  have e:0< m.dist t.P (f.θ i):=d.trans_le (best s sa)
  have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr (m.dist_share (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
  have r:=f.xQu t p.hp i (q.stable key)
  have h:=min_le_min (le_refl (1:ℝ)) (best s sa)
  linarith [p.uBEe f s i t key.symm]
 linarith
include f in
theorem uBAM [Infinite L] (q:s.umW) (a:s∈p.S 0) (x:Fin 4->ℝ)
  (low:∀i,x i<=2*min 1 (m.dist s.P (f.θ i))-1\/(x i=0/\m.dist s.P (f.θ i)=0))
  (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V<=5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,wij 1 j*∑t∈p.S j,(t.m j)^2) <=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.qg0 f 1 p.FUq
 rw[p.qkC f 1 (by decide),ite_eq_left K,<-Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.FYE f s q a i (x i) (low i))
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,p.uBEd f s q] at r
 have t:10+(∑j∈Finset.range B,wij 1 j*p.E j) <=
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.uwh s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold Factors.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
theorem umW [Infinite L] (q:s.umW) (a:s∈p.S 0)
  (alone:(∑t∈p.S 0,t.m 0)<=3\/(cut g.a 1/\Exact g.b 1)):
  10+(∑j∈Finset.range B,wij 1 j*∑t∈p.S j,(t.m j)^2) <=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[Factors.gap,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases alone with le|⟨ac,bc⟩
 ·refine p.uBAM f s q a (fun i=>2*min 1 (m.dist s.P (f.θ i))-1) (fun _=>Or.inl le_rfl) ?_
  have h:(∑t∈p.S 0,(t.m 0:ℝ))<=3:=by exact_mod_cast le
  rw[Finset.sum_sub_distrib,<-Finset.mul_sum,Finset.sum_const]
  norm_num
  linarith [mul_le_mul_of_nonneg_right h f.zero]
 refine p.uBAM f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) ?_ ?_
 ·intro i
  rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
  ·exact Or.inr ⟨by rw[<-z];norm_num,z.symm⟩
  rw[min_eq_left (f.far51 s q ac bc i pos)]
  exact Or.inl (by norm_num)
 have h:(∑t∈p.S 0,(t.m 0:ℝ))<=5:=by
  have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)<=5:=by unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast v
 linarith [f.uD0f s q bc,mul_le_mul_of_nonneg_right h f.zero]
end
end Curve.Forest
namespace Curve
variable (p:Forest g B) (s:g.Sect B)
theorem Forest.uBTU (q:s.umW) (a:s∈p.S 0) (fit:s.P.eval 0=0)
  (fo:OrdinaryOrder g.f 3) (ho:OrdinaryOrder g.h 3)
   :
  ((∑t∈p.S 0,t.m 0)<=3\/(cut g.a 1/\Exact g.b 1))\/(Exact g.a 1/\cut g.b 2):=by
 by_cases z:cut g.a 1/\Exact g.b 1
 ·exact Or.inl (Or.inr z)
 by_cases zz:Exact g.a 1/\cut g.b 2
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
theorem uBV5 (q:s.umW) (ac:cut g.a 1) (i:Fin 4) (a:0< m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)<=1):
  4*m.dist s.P (f.θ i)<=f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tt:t<=1:=b
 have tn:0<= t:=a.le
 have xn:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) (1+4*t):=by
  rw[f.uA2x s i z rfl]
  obtain ⟨qr,qb,_⟩:=q.bds
  have H:cut (u2J (g.h.eval s.P)) (max 4 (s.M 2)):=by
   obtain le|ge:=le_total (s.M 2) 4
   ·rw[max_eq_left le];exact VM9 (s.cutR.down qr) (by omega)
   rw[max_eq_right ge]
   exact uAhK (s.cutR.down (s.leR 2))
  have X1:cut (X:L[X]) 1:=by simp[cut]
  apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·apply Measure.low.plus
     ·exact ((m.low_poly H).mul zt).weaken (by
      have u:(4:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
      linarith)
     have di:cut (g.D s.P) 2:=(cutB _ B).down q.2
     exact ((m.low_poly (X1.mul di)).mul (zt.pow 2)).weaken (by norm_num;linarith)
    have bi:cut g.b 1:=(cutB _ B).down qb
    exact ((m.low_poly (VM9 bi (by omega))).mul (zt.pow 3)).weaken (by norm_num;linarith)
   have ei:cut (X*g.E s.P) 1:=by simp[cut]
   exact ((m.low_poly ei).mul (zt.pow 4)).weaken (by norm_num)
  exact ((m.low_poly (uAhK ac)).mul (zt.pow 5)).weaken (by norm_num;linarith)
 have lim:=h.bound (mul_ne_zero xn (f.fn i))
 rw[m.prod xn (f.fn i),m.pol X_ne_zero] at lim
 rw[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at lim
 rw[F]
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
section
theorem uBV7 (q:s.umW) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (low:x=min 1 (m.dist s.P (f.θ i))) (ac:cut g.a 1):
  (∑j∈Finset.range B,wij 1 j*p.root m (f.θ i) j)+5*x<=5*f.F i+p.jUY f s i:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have sa:s∈p.zJq:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain ⟨t,_,best,bnd⟩:=p.qli f 1 i ⟨s,sa⟩
 apply (add_le_add bnd le_rfl).trans
 by_cases z:x<=0
 ·linarith [f.VKJ t p.hp i,p.VEW f s i]
 have d:0< m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
 have e:0< m.dist t.P (f.θ i):=d.trans_le (best s sa)
 have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr (m.dist_share (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
 have qt:=q.stable key
 have h:=min_le_min (le_refl (1:ℝ)) (best s sa)
 obtain hi|lo:=le_total 1 (m.dist t.P (f.θ i))
 ·have r:=f.xQu t p.hp i qt
  rw[min_eq_left hi] at r h
  linarith [p.uBEe f s i t key.symm]
 apply le_trans _ (le_add_of_nonneg_right (p.VEW f s i))
 apply (add_le_add (t.uAnW p.hp 1 B _) le_rfl).trans
 have cut:min (B:ℝ) (m.dist t.P (f.θ i))<=1:=(min_le_right _ _).trans lo
 rw[t.weR (show 1<= B by omega) (by simpa using lo:m.dist t.P (f.θ i)<=((1:ℕ):ℝ)),
  Nat.cast_one,max_eq_left (sub_nonpos.mpr cut)]
 rw[t.fee_step,frac,Nat.cast_zero,min_eq_left e.le,Nat.cast_one,min_eq_right lo]
 simp[Sect.fee,Sect.m,qt.1]
 linarith [f.uBV5 t qt ac i e lo,min_le_right (1:ℝ) (m.dist s.P (f.θ i)),best s sa]
include f in
theorem uBV6 [Infinite L] (q:s.umW) (a:s∈p.S 0) (x:Fin 4->ℝ)
  (low:∀i,x i=min 1 (m.dist s.P (f.θ i))) (ac:cut g.a 1)
  (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V<=5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,wij 1 j*∑t∈p.S j,(t.m j)^2) <=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.qg0 f 1 p.FUq
 rw[p.qkC f 1 (by decide),ite_eq_left K,<-Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.uBV7 f s q a i (x i) (low i) ac)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,p.uBEd f s q] at r
 have t:10+(∑j∈Finset.range B,wij 1 j*p.E j) <=
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.uwh s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold Factors.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
theorem uAsQ [Infinite L] (q:s.umW) (a:s∈p.S 0)
  (fit:s.P.eval 0=0)
  (fo:OrdinaryOrder g.f 3) (ho:OrdinaryOrder g.h 3):
  10+(∑j∈Finset.range B,wij 1 j*∑t∈p.S j,(t.m j)^2) <=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[Factors.gap,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases p.uBTU s q a fit fo ho with alt|⟨ac,_⟩
 ·exact p.umW f s q a alt
 refine p.uBV6 f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) (fun _=>rfl) ac.low ?_
 have h:(∑t∈p.S 0,(t.m 0:ℝ))<=5:=by
  have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)<=5:=by unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast v
 have lim:=f.cap
 rw[ite_eq_right ac.ne,ac.order,Nat.cast_one] at lim
 linarith [mul_le_mul_of_nonneg_right h f.zero]
end
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
end UnitBlockDarbouxBrightAll51
section UnitBlockDarbouxDues51
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {P Q:K[X]} {i k m r:ℕ}
open ucD.Jet49
local notation (priority:=high) "X" =>Polynomial.X
variable {v:Curve K} {cap:ℕ}
structure Scene (v:Curve K) (cap:ℕ) (h f:BiPoly K) where
 y:K
 plane:Plane51 h f
 root:∀a:K[X],a.derivative=0->∃z,a=z^2
 qf:bcut (v.f-f.comp (C (C y)+X)) (8*cap+100)
 qh:bcut (v.h-h.comp (C (C y)+X)) (8*cap+100)
namespace Scene
variable (a:Scene v cap h f) (s:v.Sect cap)
def point:=C a.y+s.P
theorem ref {y0:K} (p:K[X]) (k:ℕ) (A B:BiPoly K) (w:ℕ)
  (e:bcut (A-B.comp (C (C y0)+X)) w):
  bcut (A.comp (C p+C (X^k)*X)-chart (C y0+p) k B) w:=by
 have eq:=e.comp (C p+C (X^k)*X)
 rw[sub_comp,comp_assoc,add_comp,C_comp,X_comp,<-add_assoc,<-map_add] at eq
 exact eq
omit [CharP K 2] in
theorem keep {A:BiPoly K} (e:bcut (A-chart P k B) m) (x:bcut A m):
  order P k m B:=by
 rw[order,map_pow]
 exact (dvd_sub_right x).mp e
theorem gauge (j:ℕ) (jp:0< j) (jb:j<= cap+1):
  Gauge h f (a.point s) j (s.M j):=by
 let z:BiPoly K:=C ((X:K[X])^j)*X
 have sz:bcut z j:=by unfold bcut z;rw[map_pow];exact dvd_mul_right _ _
 have top:s.M j<= cap:=le_trans (s.leR j) s.rc
 have dh:=ref s.P j v.h h _ a.qh
 have df:=ref s.P j v.f f _ a.qf
 refine ⟨jp,keep (dh.down (by omega)) (s.h_j j z sz),?_⟩
 apply keep _ (s.f_j j z sz)
 apply bcut.down (n:=8*cap+100) _ (by omega)
 rw[drift,map_add,chartMul,chartApply _ _ (C _),C_comp,point,derivative_add,derivative_C,zero_add]
 have ok:bcut ((v.h.comp (C s.P+C (X^j)*X)-chart (C a.y+s.P) j h)*C s.P.derivative)
   (8*cap+100):=dvd_mul_of_dvd_left dh _
 convert df.add ok using 1
 unfold z
 ring
def zzD (j:ℕ) (jp:0< j) (jb:j<= cap+1):Patch h f where
 P:=a.point s
 depth:=j
 height:=s.M j
 W:=(fix a.plane (a.point s) a.root).choose
 good:=a.gauge s j jp jb
 fix:=(fix a.plane (a.point s) a.root).choose_spec
end Scene
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Sect
variable (s t:g.Sect B)
theorem VKl (q:s.umW) (a:s.m 1=1):
  s.r=4/\b g B=1/\s.M 2=4:=by
 obtain ⟨eq,d⟩:=q
 have eq':s.M 1= min s.r (min (Sect.a g B+4*1) (min (b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have eq'':s.M 2= min s.r (min (Sect.a g B+4*2) (min (b g B+2*2)
  (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
 have st:s.M 1+s.m 1=s.M 2:=s.step 1
 omega
theorem uBPp (q:s.umW) (h:s.key 0=t.key 0)
  (v:0< s.m 1) (w:0< t.m 1):s.key 1=t.key 1:=by
 by_contra z
 have e:Exact (s.P+t.P) 1:=⟨(s.keyeq t 0).mp h,fun x=>z ((s.keyeq t 1).mpr x)⟩
 have:=s.active t (show 0<1 by decide) e v w
 have:=q.1
 omega
theorem uAeS (a:s.m 1=1) (q:s.umW) (h:s.key 0=t.key 0)
  (j:ℕ) (k:0< j) (pos:0< t.m j):
  j=1/\s.key 1=t.key 1/\t.M 2=4:=by
 have mono {k j:ℕ} (le:k<= j):t.m j<= t.m k:=by
  induction j,le using Nat.le_induction with
  | base=>rfl
  | succ i _ ih=>
   have z:=t.conc (i+1) (by omega)
   rw[Nat.add_sub_cancel] at z
   exact z.trans ih
 have eq:=s.uBPp t q h (by omega) (pos.trans_le (mono k))
 have ⟨r,_,e⟩:=t.VKl (q.stable h) ((t.same_m s eq.symm).trans a)
 have v:t.M 2+t.m 2=t.M 3:=t.step 2
 have:=t.leR 3
 by_cases u:j=1
 ·exact ⟨u,eq,e⟩
 have:=mono (show 2<= j by omega)
 omega
end Curve.Sect
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
section
variable {P Q:K[X]} {i k m r:ℕ}
open ucD.Jet49
local notation (priority:=high) "X" =>Polynomial.X
variable {v:Curve K} {cap:ℕ}
namespace Scene
variable (a:Scene v cap h f) (s:v.Sect cap)
theorem cover {c:K[X]} (q:s.umW) (t:X*c=v.h.eval s.P):
  order (a.point s) 2 5 (h+C (X*c)):=by
 let z:BiPoly K:=C ((X:K[X])^2)*X
 have sz:bcut z 2:=by unfold bcut z;rw[map_pow];exact dvd_mul_right _ _
 have dh:=ref s.P 2 v.h h _ a.qh
 have b1:cut v.b 1:=(cutB _ cap).down q.bds.2.1
 apply keep (A:=v.h.comp (C s.P+z)+C (X*c))
 ·rw[map_add,chartApply _ _ (C _),C_comp,add_sub_add_right_eq_sub]
  exact dh.down (by omega)
 have e:=congrArg (fun p:BiPoly K=>p.comp z) s.shift_h
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at e
 have drop (A B C:BiPoly K):A+B+C+A=B+C:=by rw[add_assoc A B C,add_comm _ A,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[e,t,drop]
 have a0:cut v.a 0:=by simp[cut]
 have ua:bcut (C v.a*z^4) 5:=(a0.lift.mul (sz.pow 4)).down (by decide)
 have ub:bcut (C v.b*z^2) 5:=(b1.lift.mul (sz.pow 2)).down (by decide)
 exact ua.add ub
omit [CharP K 2] in
theorem axis {c:K[X]} (sz:(X:K[X])^3∣c):high (K:=K) 3 (φ c):=by
 obtain ⟨q,rfl⟩:=sz
 rw[map_mul]
 exact ((high.axis (K:=K) 3).mul (high.basic q)).down (by decide)
theorem xTE (q:s.umW) (t:s.m 1=1):
  ∃ c:K[X],X^3∣c/\X*c=v.h.eval s.P:=by
 have cc:=s.cutR
 rw[(s.VKl q t).1] at cc
 obtain ⟨z,e⟩:=cc
 exact ⟨X^3*z,dvd_mul_right _ _,by rw[e];ring⟩
theorem share (t:v.Sect cap) (j:ℕ) (e:s.key j=t.key j):
  X^(j+1)∣a.point s-a.point t:=by
 rw[point,point,add_sub_add_left_eq_sub,CharTwo.sub_eq_add]
 exact (s.keyeq t j).mp e
end Scene
end
section
def earned (plan hit:Bool) (x t:ℕ):ℕ:=
 if plan then (if hit then 21 else 0)+6*x+t else (if hit then 20 else 0)+8*x
def rising (plan hit mode:Bool) (x j y:ℕ):ℕ:=
 fee (earned plan hit x (tStep mode j x)) (tStep mode j x) (rRate j x)
   (earned plan hit (x+y) (tStep mode (j+1) (x+y))) (tStep mode (j+1) (x+y)) (rRate (j+1) (x+y))
def zY7 (plan:Bool) (x t r:ℕ):ℕ:=
 fee 0 0 0 (earned plan false x t) t r
theorem zWg (mode:Bool) (x j y:ℕ) (jy:j<= x):
  let t:=tStep mode j x
  let r:=rRate j x
  let t':=tStep mode (j+1) (x+y)
  let r':=rRate (j+1) (x+y)
  t<=2*x/\r<= x/\y<=2*(r'-r)/\2*(r'-r)<= y+2/\
   3*y<=2*(t'-t)+1/\2*(t'-t)<=3*y+3:=by
 simp only[tStep,tRate,rRate]
 cases mode<;>simp only[ite_true,ite_false,Bool.false_eq_true]<;>split_ifs<;>omega
theorem xeO (mode:Bool) (x j y:ℕ) (jy:j<= x) (yp:0< y):
  tStep mode j x<= tStep mode (j+1) (x+y)/\rRate j x<= rRate (j+1) (x+y):=by
 have:=zWg mode x j y jy;dsimp only at this
 omega
theorem xEH (a b t r t' r':ℕ):
  fee a t r (a+b) (t+t') (r+r')<=fee 0 0 0 b t' r':=by
 unfold fee
 apply Finset.sum_le_sum
 intro i _
 apply Finset.sum_le_sum
 intro k _
 unfold tri
 apply Nat.div_le_div_right
 apply Nat.mul_le_mul<;>unfold need<;>simp only[mul_add]<;>omega
theorem qgi (plan hit mode:Bool) (x j y:ℕ) (jy:j<= x) (yp:0< y):
  rising plan hit mode x j y <=
   zY7 plan y (tStep mode (j+1) (x+y)-tStep mode j x) (rRate (j+1) (x+y)-rRate j x):=by
 obtain ⟨le,lr⟩:=xeO mode x j y jy yp
 obtain ⟨b,e⟩:=Nat.exists_eq_add_of_le le
 obtain ⟨c,d⟩:=Nat.exists_eq_add_of_le lr
 have tight:=zWg mode x j y jy;dsimp only at tight
 have eh:earned plan hit (x+y) (tStep mode j x+b)=
   earned plan hit x (tStep mode j x)+earned plan false y b:=by
  simp only[earned,Bool.false_eq_true,ite_false];split_ifs<;> omega
 rw[rising,zY7,e,d,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,eh]
 apply xEH
end
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
theorem xEy (x t r:ℕ) (xp:0< x) (x5:x<=5)
  (rl:x<=2*r) (ru:2*r<= x+2) (tl:3*x<=2*t+1) (tu:2*t<=3*x+3):
  29*zY7 false x t r+21*zY7 true x t r<=3840*x^2:=by
 interval_cases x
 ·have u:1<= t:=by omega
  have v:t<=3:=by omega
  have a:1<= r:=by omega
  have b:r<=1:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 ·have u:3<= t:=by omega
  have v:t<=4:=by omega
  have a:1<= r:=by omega
  have b:r<=2:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 ·have u:4<= t:=by omega
  have v:t<=6:=by omega
  have a:2<= r:=by omega
  have b:r<=2:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 ·have u:6<= t:=by omega
  have v:t<=7:=by omega
  have a:2<= r:=by omega
  have b:r<=3:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 ·have u:7<= t:=by omega
  have v:t<=9:=by omega
  have a:3<= r:=by omega
  have b:r<=3:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
theorem qSi (hit mode:Bool) (x j y:ℕ) (jy:j<= x) (yp:0< y) (y5:y<=5):
  29*rising false hit mode x j y+21*rising true hit mode x j y <=3840*y^2:=by
 apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (qgi _ _ _ _ _ _ jy yp)) (Nat.mul_le_mul_left _ (qgi _ _ _ _ _ _ jy yp)))
 have:=zWg mode x j y jy;dsimp only at this
 exact xEy _ _ _ yp y5 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxDues51
section UnitBlockDarbouxCellGarden51
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority:=high) "X" =>Polynomial.X
variable {v:Curve K} {cap:ℕ}
section
def ze4 (hit:Bool) (n:ℕ):Bool:=(hit && decide (n=4)) || decide (n=3)
def wrw (hit:Bool) (n j M:ℕ):ℕ:=
 if hit/\n=3/\j=2/\M=4 then 7 else tStep (ze4 hit n) j M
def wjb (g:Curve K):Bool:=by classical exact decide (g.a.eval 0=0)
def zC9 (small plan:Bool):ℕ:=if small || plan then 45 else 46
def wxc (small plan hit:Bool) (n j M:ℕ):ℕ:=
 if hit/\(n=4\/n=2)/\j=1 then (if n=2 then 26 else zC9 small plan)
 else earned plan hit M (wrw hit n j M)
def zDw (m:ℕ->ℕ) (r cap:ℕ):ℕ:=
 (Finset.range cap).sup (fun i=>if m i< r then i+1 else 0)
def uuM (hit:Bool) (m:ℕ->ℕ) (r cap:ℕ):ℕ:=
 max (if hit/\(m 1=4\/m 1=2) then 2 else 1) (zDw m r cap)
def zvO (hit:Bool) (m:ℕ->ℕ) (r cap:ℕ):ℕ:=
 wrw hit (m 1) (uuM hit m r cap) r
namespace CurveBill
variable (s:v.Sect cap)
theorem moves {i j:ℕ} (a:i<= j):s.M i<= s.M j:=by
 induction j,a using Nat.le_induction with
 | base=>rfl
 | succ k _ ih=>exact ih.trans (s.mono k)
theorem falls {i j:ℕ} (a:i<= j):s.m j<= s.m i:=by
 induction j,a using Nat.le_induction with
 | base=>rfl
 | succ k _ ih=>exact le_trans (s.conc (k+1) (by omega)) (by simpa)
theorem live (j:ℕ) (u:0< s.m j):j+1<= s.M (j+1):=by
 induction j with
 | zero=>have:=s.step 0;rw[s.zero] at this;omega
 | succ j ih=>
  have h:=ih (u.trans_le (falls s (Nat.le_succ j)))
  have e:=s.step (j+1)
  omega
omit [CharP K 2] in
theorem qgS:zDw s.M s.r cap<= cap:=by
 apply Finset.sup_le
 intro i hi
 rw[Finset.mem_range] at hi
 split_ifs<;> omega
theorem qzD (i:ℕ) (l:zDw s.M s.r cap <= i):s.M i=s.r:=by
 apply le_antisymm (s.leR _)
 by_contra! less
 by_cases b:i< cap
 ·have e:=(Finset.sup_le_iff.mp l) (b:=i) (Finset.mem_range.mpr b)
  rw[ite_eq_left less] at e
  omega
 have:=moves s (le_of_not_gt b);rw[s.full] at this
 omega
theorem xhC (i:ℕ) (l:i< zDw s.M s.r cap):0< s.m i:=by
 by_contra! h
 have stop (j:ℕ) (a:i<= j):s.M j=s.M i:=by
  induction j,a using Nat.le_induction with
  | base=>rfl
  | succ k le ih=>
   have:=falls s le
   rw[<-s.step,ih,show s.m k=0 by omega,add_zero]
 have:=qgS s
 have e:=stop cap (by omega)
 rw[s.full] at e
 apply (not_le_of_gt l)
 apply Finset.sup_le
 intro j _
 by_cases u:j < i
 ·split_ifs<;> omega
 rw[stop j (by omega),<-e,ite_eq_right (lt_irrefl _)]
 omega
theorem done (hit:Bool):
  let j:=uuM hit s.M s.r cap
  0< j/\j<= cap+1/\s.M j=s.r/\
   (0< s.m (j-1)\/(hit/\((j=1/\s.M 1=0)\/(j=2/\(s.M 1=4\/s.M 1=2))))\/s.r=0):=by
 have first:=s.leR 1
 have lim:=s.rc
 have b:=qgS s
 let j:=uuM hit s.M s.r cap
 have lo:zDw s.M s.r cap<= j:=le_max_right _ _
 have top:0< j/\j<= cap+1:=by unfold j uuM;split_ifs<;> omega
 refine ⟨top.1,top.2,qzD s j lo,?_⟩
 by_cases eq:j=zDw s.M s.r cap
 ·exact Or.inl (xhC s (j-1) (by omega))
 have a:=qzD s (j-1) (by omega)
 right
 by_cases z:hit/\(s.M 1=4\/s.M 1=2)
 ·have hj:j=2:=by unfold j uuM at *;rw[ite_eq_left z] at *;omega
  exact Or.inl ⟨z.1,Or.inr ⟨hj,z.2⟩⟩
 have hj:j=1:=by unfold j uuM at *;rw[ite_eq_right z] at *;omega
 rw[hj,show 1-1=0 by decide,s.zero] at a
 exact Or.inr a.symm
end CurveBill
end
section
noncomputable def bounty (grid:Bool) (n:ℕ) (off:Bool):=
 if grid then
  if n=0 then 1252 else if n<=2 then 1316 else
  if n=5 then 2543 else if n=4/\off then 1856 else 1755
 else 0
def whM (grid:Bool) (p:K[X]):Bool:=grid && decide (p.eval 0=0)
structure Rack (K:Type) [Field K] where
 roots:Finset K
 bed:K-> Garden K (ℕ×K[X])
def Rack.cost (a:Rack K):= ∑k∈a.roots,(a.bed k).cost
def Rack.pays (a:Rack K) (h f:BiPoly K) (d:Hasse E) (y:E) (mass rate:ℕ):=
 ∃k∈a.roots,(a.bed k).serves (R51 h f) y (uiC h f d y) mass rate
def Rack.built (a:Bool-> Rack K) (grid:Bool) (b:Scene v cap h f)
  (d:Hasse E) (S:Finset (v.Sect cap)):=
 ∀s∈S,∀y:E,V(y) f=V(y) h*d.d1 y-> high (8*cap+100) (y-φ (b.point s))->
  let hit:=whM grid s.P
  let t:=zvO hit s.M s.r cap
  (hit=true\/0< s.r)->∀plan,(a plan).pays h f d y (earned plan hit s.r t) t
open ucn ucD
def Scene.inputs (v:Curve K) (grid:Bool) (n:ℕ) (off:Bool):=
 v.a≠0/\v.Prim/\resultant v.f v.h 5 4≠0/\
 (grid=true-> v.Core n/\
  (n=3-> OrdinaryOrder (ucD.corrected v.f v.h) 5)/\
  (n=4-> off=false-> v.a.eval 0≠0->∃z:K,OrdinaryOrder (v.f+C (C z)*v.h) 5))
def Rack.contract (b:Scene v cap h f) (grid:Bool) (n:ℕ) (off:Bool)
  (d:Hasse E) (S:Finset (v.Sect cap)):=
 ∃a:Bool-> Rack K,29*(a false).cost+21*(a true).cost<=
  50*(bounty grid n off+64*(resultant v.f v.h 5 4).rootMultiplicity 0)/\
  Rack.built a grid b d S
end
section
theorem uDFr (mode:Bool) (j r:ℕ) (lo:2<= j) (hi:j<= r):
  3*r<=2*tStep mode j r/\tStep mode j r<=2*r:=by
 simp only[tStep,tRate,rRate]
 cases mode<;>simp only[ite_true,ite_false,Bool.false_eq_true]<;>split_ifs<;>omega
theorem uBDa (hit:Bool) (s:v.Sect cap) (hp:v.Prim):
  3*s.r<=2*zvO hit s.M s.r cap/\zvO hit s.M s.r cap<=2*s.r:=by
 let j:=uuM hit s.M s.r cap
 have q:=CurveBill.done s hit
 change 0< j/\j<= cap+1/\s.M j=s.r/\_ at q
 change 3*s.r<=2*wrw hit (s.M 1) j s.r/\wrw hit (s.M 1) j s.r<=2*s.r
 by_cases z:j=1
 ·have e:s.M 1=s.r:=by rw[<-z];exact q.2.2.1
  have le:=s.le_first hp
  rw[Curve.Sect.m,s.zero,Nat.sub_zero,e] at le
  rw[z,e]
  generalize s.r=x at *
  interval_cases x<;>cases hit<;> decide +kernel
 have hi:j<= s.r:=by
  rcases q.2.2.2 with pos|⟨_,u⟩|zero
  ·have l:=CurveBill.live s (j-1) pos
   rw[Nat.sub_add_cancel q.1] at l
   exact l.trans (s.leR _)
  ·have h:=s.leR 1
   omega
  have le:j<=1:=by
   have l:zDw s.M s.r cap<=1:=by
    apply Finset.sup_le
    intro i _
    rw[ite_eq_right (by rw[zero];omega:¬s.M i< s.r)]
    omega
   unfold j uuM
   have h:=s.leR 1
   split_ifs<;> omega
  omega
 unfold wrw
 split_ifs
 ·omega
 exact uDFr _ _ _ (by omega) hi
end
section
open ucn ucD
variable {grid off:Bool} {n:ℕ}
theorem zgI (u:Scene.inputs v grid n off) (s:v.Sect cap)
  (ht:whM grid s.P=true) (eq:s.M 1=3):s.umW:=by
 simp only[whM,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain ⟨core,co,_⟩:=u.2.2.2 ht.1
 have en:=core.first s ht.2
 rw[Curve.Sect.m,s.zero,Nat.sub_zero,eq] at en
 have o:=co en.symm
 have h:v.h.coeff 1=0:=by simp[Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C]
 have z:cut v.v 2:=by
  rw[cut,X_pow_dvd_iff]
  intro i hi
  have e:=o (i+1) 2 (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at e
  simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
 have b1:cut v.b 1:=(cutB _ cap).down (show 1<= Curve.Sect.b v cap by have:=s.cb 1;omega)
 have x:cut s.P 1:=by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact ht.2
 have bi:cut (v.b*s.P).derivative 2:=by
  obtain ⟨p,hp⟩:=b1.mul x
  rw[hp,show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
   CharTwo.add_self_eq_zero,zero_mul,zero_add]
  rw[cut,sq];exact dvd_mul_right _ _
 have K:=s.leR 1
 have:=s.rc
 exact ⟨eq,(z.add bi).toOrd (by omega)⟩
theorem wjz (u:Scene.inputs v grid n off) (s:v.Sect cap)
  (ht:whM grid s.P=true):s.M 1=n:=by
 simp only[whM,Bool.and_eq_true,decide_eq_true_eq] at ht
 simpa [Curve.Sect.m] using (u.2.2.2 ht.1).1.first s ht.2
end
section
open ucn ucD
variable {grid off:Bool} {n:ℕ}
section
structure Stands (v:Curve K) (cap:ℕ) (grid:Bool) (n:ℕ) (off:Bool) where
 p:v.Forest cap
 u:Scene.inputs v grid n off
 added:ℕ-> Finset (v.Sect cap)
 zero:∀j s,s∈added j-> s.m j=0/\whM grid s.P=true/\((j=0/\n=0)\/(j=1/\(n=4\/n=2)))
 inj:∀j,Set.InjOn (fun s:v.Sect cap=>s.key j) ↑(added j)
namespace Stands
variable (w:Stands v cap grid n off)
def all (j:ℕ):=w.p.S j ∪ w.added j
def cover (S:Finset (v.Sect cap)):= ∀s∈S,∀j,s.m j=0-> whM grid s.P=true->
 ((j=0/\n=0)\/(j=1/\(n=4\/n=2)))-> ∃t∈w.added j,t.key j=s.key j
def keys:=(w.all 0).image (fun s=>s.P.eval 0)
def part (y:K) (j:ℕ):=(w.all j).filter (fun s=>s.P.eval 0=y)
theorem disj (j:ℕ):Disjoint (w.p.S j) (w.added j):=by
 apply Finset.disjoint_left.mpr
 intro s hs ht
 exact ((w.p.row j).pos s hs).ne' (w.zero j s ht).1
theorem unique (j:ℕ):Set.InjOn (fun s:v.Sect cap=>s.key j) ↑(w.all j):=by
 intro s hs t ht k
 change s.key j=t.key j at k
 have eq:=s.same_m t k
 rcases Finset.mem_union.mp hs with hs|hs<;>rcases Finset.mem_union.mp ht with ht|ht
 ·exact (w.p.row j).inj hs ht k
 ·have:=(w.p.row j).pos s hs;have:=(w.zero j t ht).1;omega
 ·have:=(w.p.row j).pos t ht;have:=(w.zero j s hs).1;omega
 exact w.inj j hs ht k
theorem once {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1)):0< s.m j:=by
 rcases Finset.mem_union.mp hs with pos|z
 ·exact ((w.p.row _).pos s pos).trans_le (CurveBill.falls s (Nat.le_succ j))
 obtain ⟨_,u,k⟩:=w.zero _ s z
 have e:=wjz w.u s u
 rw[show j=0 by omega,Curve.Sect.m,s.zero,e]
 omega
theorem before {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1)):
  ∃t∈w.all j,t.key j=s.key j:=by
 obtain ⟨t,ht,u⟩:=(w.p.row j).cover s (w.once s hs)
 exact ⟨t,Finset.mem_union_left _ ht,u⟩
theorem zju {s t:v.Sect cap} {j:ℕ} (u:s.key j=t.key j):
  s.P.eval 0=t.P.eval 0:=by
 have e:s.key 0=t.key 0:=(s.keyeq t 0).mpr (((s.keyeq t j).mp u).down (by omega))
 simpa only [Curve.Sect.key0,List.cons.injEq,and_true] using e
theorem included {j:ℕ} (s:v.Sect cap) (hs:s∈w.all j):s.P.eval 0∈w.keys:=by
 induction j generalizing s with
 | zero=>exact Finset.mem_image_of_mem _ hs
 | succ j ih=>
  obtain ⟨t,ht,u⟩:=w.before s hs
  rw[<-zju u];exact ih t ht
theorem selects (p:v.Forest cap) (u:Scene.inputs v grid n off) (S:Finset (v.Sect cap)):
  ∃w:Stands v cap grid n off,w.p=p/\w.cover S:=by
 let R (j:ℕ):=S.filter fun s=>s.m j=0/\whM grid s.P=true/\((j=0/\n=0)\/(j=1/\(n=4\/n=2)))
 have pick (j:ℕ):∃added⊆R j,Set.InjOn (fun s:v.Sect cap=>s.key j) ↑added/\
   ∀s∈R j,∃t∈added,t.key j=s.key j:=by
  let W:=(R j).image (fun s=>s.key j)
  have ok (x:↥W):∃t∈R j,t.key j=x.val:=Finset.mem_image.mp x.property
  choose b hb e using ok
  refine ⟨W.attach.image b,?_,?_,?_⟩
  ·intro s hs
   obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hs
   exact hb x
  ·intro s hs t ht he
   obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hs
   obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp ht
   exact congrArg b (Subtype.ext ((e x).symm.trans (he.trans (e y))))
  intro s hs
  let x:↥W:=⟨s.key j,Finset.mem_image_of_mem _ hs⟩
  exact ⟨b x,Finset.mem_image_of_mem _ (Finset.mem_attach _ x),e x⟩
 choose added sub inj cov using pick
 refine ⟨⟨p,u,added,fun j s h=>(Finset.mem_filter.mp (sub j h)).2,inj⟩,rfl,?_⟩
 exact fun s hs j eq ht hj=>cov j s (Finset.mem_filter.mpr ⟨hs,eq,ht,hj⟩)
end Stands
end
namespace Stands
variable (w:Stands v cap grid n off)
section
theorem reaches (S:Finset (v.Sect cap)) (cov:w.cover S)
  (s:v.Sect cap) (hs:s∈S) (u:whM grid s.P=true\/0< s.r):
  let hit:=whM grid s.P
  ∃j≤ cap,uuM hit s.M s.r cap=j+1/\∃t∈w.all j,t.key j=s.key j:=by
 let hit:=whM grid s.P
 let k:=uuM hit s.M s.r cap
 obtain ⟨pk,kb,_,h⟩:=CurveBill.done s hit
 change 0< k at pk
 change k<= cap+1 at kb
 refine ⟨k-1,by omega,Nat.sub_add_cancel pk |>.symm,?_⟩
 by_cases z:0< s.m (k-1)
 ·obtain ⟨t,ht,u⟩:=(w.p.row (k-1)).cover s z
  exact ⟨t,Finset.mem_union_left _ ht,u⟩
 have flag:hit=true/\((k=1/\s.M 1=0)\/(k=2/\(s.M 1=4\/s.M 1=2))):=by
  rcases h with l|l|l
  ·exact (z l).elim
  ·exact l
  have hu:hit=true:=u.resolve_right (by omega)
  have m0:s.M 1=0:=by have:=s.leR 1;omega
  have one:zDw s.M s.r cap<=1:=by
   apply Finset.sup_le
   intro i _
   rw[ite_eq_right (by rw[l];omega:¬s.M i< s.r)]
   omega
  have eq:k=1:=by unfold k uuM;rw[m0,ite_eq_right (by omega),max_eq_left one]
  exact ⟨hu,Or.inl ⟨eq,m0⟩⟩
 have:=wjz w.u s flag.1
 obtain ⟨t,ht,u⟩:=cov s hs (k-1) (by omega) flag.1 (by omega)
 exact ⟨t,Finset.mem_union_right _ ht,u⟩
theorem wz2 {j:ℕ} (s:v.Sect cap) (hs:s∈w.all j):j<= cap:=by
 cases j with
 | zero=>omega
 | succ j=>
  have h:=CurveBill.live s j (w.once s hs)
  exact (h.trans (s.leR _)).trans s.rc
theorem zjy {s t:v.Sect cap} {j:ℕ} (u:s.key j=t.key j):
  whM grid s.P=whM grid t.P:=by rw[whM,whM,zju u]
theorem zgY {s t:v.Sect cap} {j:ℕ} (u:s.key j=t.key j):
  s.M 1=t.M 1:=s.same t 1 (((s.keyeq t j).mp u).down (by omega))
theorem qrY (plan:Bool) (s:v.Sect cap):
  let hit:=whM grid s.P
  let j:=uuM hit s.M s.r cap
  wxc (wjb v) plan hit (s.M 1) j s.r=earned plan hit s.r (wrw hit (s.M 1) j s.r):=by
 dsimp only[wxc]
 split
 ·next h =>
   have hh:=h.2.2
   rw[uuM,ite_eq_left ⟨h.1,h.2.1⟩] at hh
   omega
 rfl
end
section
def mode (y:K):=decide (∃s∈w.all 0,s.P.eval 0=y/\ze4 (whM grid s.P) (s.M 1)=true)
theorem xMR {j:ℕ} (s:v.Sect cap) (hs:s∈w.all j):w.mode (s.P.eval 0)=ze4 (whM grid s.P) (s.M 1):=by
 obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp (w.included s hs)
 have key (u:v.Sect cap) (v0:u.P.eval 0=s.P.eval 0):u.key 0=s.key 0:=by
  simp[Curve.Sect.key0,v0]
 have same (u:v.Sect cap) (v0:u.P.eval 0=s.P.eval 0):
   ze4 (whM grid u.P) (u.M 1)=ze4 (whM grid s.P) (s.M 1):=by
  rw[zjy (key u v0),zgY (key u v0)]
 apply Bool.eq_iff_iff.mpr
 rw[mode,decide_eq_true_iff]
 constructor
 ·rintro ⟨u,_,e,a⟩
  rwa [same u e] at a
 exact fun h=>⟨t,ht,eq,(same t eq).trans h⟩
def narrow (grid:Bool) (x:K) (s:v.Sect cap):=
 s.P.eval 0=x/\whM grid s.P=true/\s.umW/\s.m 1=1
theorem xwh (s t:v.Sect cap) (x:K) (u:narrow grid x s) (b:narrow grid x t):
  s.key 1=t.key 1:=by
 obtain ⟨es,_,qs,ms⟩:=u
 obtain ⟨et,_,_,mt⟩:=b
 exact s.uBPp t qs (by simp[Curve.Sect.key0,es,et]) (by omega) (by omega)
def wl8 (grid:Bool) (v:Curve K) (cap:ℕ) (x:K):=
 if u:∃s:v.Sect cap,narrow grid x s then
  (Scene.xTE _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose
 else 0
theorem zvF (x:K):
  (X^3∣wl8 grid v cap x)/\(wl8 grid v cap x=0/\(¬ ∃s:v.Sect cap,narrow grid x s)\/
   ∃s:v.Sect cap,narrow grid x s/\X*wl8 grid v cap x=v.h.eval s.P):=by
 unfold wl8
 split
 ·next u=>
   have t:=(Scene.xTE _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose_spec
   exact ⟨t.1,Or.inr ⟨_,u.choose_spec,t.2⟩⟩
 exact ⟨dvd_zero _,Or.inl ⟨rfl,by assumption⟩⟩
end
section
def peer (grid:Bool) (j:ℕ) (s:v.Sect cap):=
 whM grid s.P=true/\s.M 1=3/\j+1=2/\s.M (j+1)=4
theorem zAv {j:ℕ} (s:v.Sect cap) (u:Scene.inputs v grid n off) (h:peer grid j s):
  narrow grid (s.P.eval 0) s:=by
 obtain ⟨hit,eq,k,p⟩:=h
 have e:s.M 1+s.m 1=s.M 2:=s.step 1
 rw[k] at p
 exact ⟨rfl,hit,zgI u s hit eq,by omega⟩
theorem horizon (s:v.Sect cap) {j:ℕ} (hs:s∈w.all j) (jp:0< j)
  (t:v.Sect cap) (u:narrow grid (s.P.eval 0) t):
  peer grid j s/\t.key 1=s.key 1:=by
 obtain ⟨e,ft,q,m⟩:=u
 have key:t.key 0=s.key 0:=by simp[Curve.Sect.key0,e]
 have fit:whM grid s.P=true:=(zjy key).symm.trans ft
 have eq:s.M 1=3:=(zgY key).symm.trans q.1
 have pos:0< s.m j:=by
  rcases Finset.mem_union.mp hs with a|a
  ·exact (w.p.row j).pos s a
  have:=(w.zero j s a).2.2
  have:=wjz w.u s fit
  omega
 obtain ⟨rfl,z,f⟩:=t.uAeS s m q key j jp pos
 exact ⟨⟨fit,eq,rfl,f⟩,z⟩
theorem zJa {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1)):
  ¬peer grid j s:=by
 intro h
 have m:=(zAv s w.u h).2.2.2
 obtain ⟨ht,k,z,eq⟩:=h
 have q:=s.VKl (zgI w.u s ht k) m
 have u:=w.once s hs
 have hit:=wjz w.u s ht
 have pos:0< s.m (j+1):=by
  rcases Finset.mem_union.mp hs with b|b
  ·exact (w.p.row _).pos s b
  have:=(w.zero _ s b).2.2;omega
 have:=s.step (j+1)
 have:=s.leR (j+1+1)
 omega
theorem zWG {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1))
  (nz:wl8 grid v cap (s.P.eval 0)≠0):
  tStep (ze4 (whM grid s.P) (s.M 1)) (j+1) (s.M (j+1))<=3+rRate (j+1) (s.M (j+1)):=by
 obtain ⟨_,⟨z,_⟩|⟨t,u,_⟩⟩:=zvF (grid:=grid) (cap:=cap) (v:=v) (s.P.eval 0)
 ·exact (nz z).elim
 obtain ⟨⟨ht,k,m,_⟩,_⟩:=w.horizon s hs (Nat.succ_pos _) t u
 rw[show j=0 by omega,show 0+1=1 by decide,k,ht]
 decide
end
section
variable (a:Scene v cap h f)
def cell (a:Scene v cap h f) (grid plan:Bool) (j:ℕ) (s:v.Sect cap):=
 if hj:j<= cap then
  let x:=whM grid s.P
  let H:=s.M 1
  let M:=s.M (j+1)
  (((a.zzD s (j+1) (by omega) (by omega)).stamp (ze4 x H)
   (wxc (wjb v) plan x H (j+1) M)).bend
   (wl8 grid v cap (s.P.eval 0)) (wrw x H (j+1) M))
 else empty K
theorem zep {j:ℕ} (plan:Bool) (s:v.Sect cap) (hj:j<= cap):
  let x:=whM grid s.P
  let H:=s.M 1
  let M:=s.M (j+1)
  cell a grid plan j s =
  (((a.zzD s (j+1) (by omega) (by omega)).stamp (ze4 x H)
   (wxc (wjb v) plan x H (j+1) M)).bend
   (wl8 grid v cap (s.P.eval 0)) (wrw x H (j+1) M)):=by
 rw[cell,dite_eq_left hj]
theorem ties (p q:Stamp K) (h:p.link q) (c:K[X]) (sz:X^3∣c)
  (le:c≠0-> p.t<=3+p.r) (d:ℕ):(p.bend c p.t).link (q.bend c d):=by
 by_cases z:c=0
 ·subst c
  rw[p.qEm _ rfl]
  refine ⟨h.step,h.share,?_,h.dw,?_,h.sw⟩
  ·simpa only [Stamp.bend,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.dg
  simpa only [Stamp.bend,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.sg
 exact p.qFb q sz h (le z) d
theorem xmR (plan:Bool) (s:v.Sect cap):
  (empty K).link (cell a grid plan 0 s):=by
 rw[zep _ _ _ (Nat.zero_le cap)]
 apply Stamp.xAq _ (zvF _).1
 apply Patch.root
 rfl
theorem xKl (plan:Bool) {j:ℕ} (s t:v.Sect cap) (hs:s∈w.all (j+1))
  (key:t.key j=s.key j):
  (cell a grid plan j t).link (cell a grid plan (j+1) s):=by
 have hj:=w.wz2 s hs
 have d:t.M (j+1)=s.M (j+1):=t.same s _ ((t.keyeq s j).mp key)
 have e:wrw (whM grid s.P) (s.M 1) (j+1) (s.M (j+1))=
   tStep (ze4 (whM grid s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right (w.zJa s hs)
 rw[zep _ _ _ (by omega:j<= cap),zep _ _ _ hj,zju key,zjy key,zgY key,d,e,<-d]
 refine ties _ _ ?_ _ (zvF _).1 ?_ _
 ·exact Patch.attach _ _ a.plane _ _ _ rfl (a.share s t _ key.symm)
 intro z
 have r:=w.zWG s hs z
 rw[<-d] at r
 exact r
end
section
variable (a:Scene v cap h f)
def entries (y:K):=
 (Finset.range (cap+1)).biUnion fun j=>(w.part y j).image (Prod.mk j)
theorem zoQ (y:K) (j:ℕ) (s:v.Sect cap):
  (j,s)∈w.entries y↔s∈w.all j/\s.P.eval 0=y:=by
 constructor
 ·intro h
  obtain ⟨i,_,e⟩:=Finset.mem_biUnion.mp h
  obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp e
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
  exact Finset.mem_filter.mp ht
 intro h
 exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ.mpr (w.wz2 _ h.1)),
  Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr h,rfl⟩⟩
def prev (plan:Bool) (j:ℕ) (s:v.Sect cap):=
 match j with
 | 0=>empty K
 | i+1=>if hs:s∈w.all (i+1) then cell a grid plan i (w.before s hs).choose else empty K
def bed (plan:Bool) (y:K):Garden K (ℕ×v.Sect cap) where
 rows:=w.entries y
 prev:=fun i=>w.prev a plan i.1 i.2
 node:=fun i=>cell a grid plan i.1 i.2
 link:=by
  rintro ⟨j,s⟩ h
  obtain ⟨hs,_⟩:=(w.zoQ y j s).mp h
  cases j with
  | zero=>exact xmR a plan s
  | succ i=>
   dsimp only
   rw[prev,dite_eq_left hs]
   exact w.xKl a plan s _ hs (w.before s hs).choose_spec.2
 before:=by
  rintro ⟨j,s⟩ h
  obtain ⟨hs,he⟩:=(w.zoQ y j s).mp h
  cases j with
  | zero=>exact Or.inl rfl
  | succ i=>
   let t:=(w.before s hs).choose
   obtain ⟨ht,k⟩:=(w.before s hs).choose_spec
   right
   exact ⟨(i,t),(w.zoQ _ _ _).mpr ⟨ht,(zju k).trans he⟩,by simp[prev,hs,t]⟩
 H:=altered (w.mode y) h (wl8 grid v cap y)
 sq:=by
  obtain ⟨z,e⟩:=tiltAtSq (w.mode y) h
  refine ⟨z+C (wl8 grid v cap y),?_⟩
  rw[altered,e,CharTwo.add_sq]
end
end Stands
end
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxCellGarden51
section UnitBlockDarbouxReflectPay51
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority:=high) "X" =>Polynomial.X
variable {v:Curve K} {cap:ℕ}
open ucn ucD
variable {grid off:Bool} {n:ℕ}
namespace Garden
variable {I J:Type} (p:Garden K I) (f:I-> J) (inj:Function.Injective f)
def replace (f:I-> J) (q:I-> Stamp K) (j:J):=
 if h:∃i,f i=j then q h.choose else empty K
include inj in
theorem zhP (q:I-> Stamp K) (i:I):replace f q (f i)=q i:=by
 have e:∃a,f a=f i:=⟨i,rfl⟩
 rw[replace,dite_eq_left e,inj e.choose_spec]
def relabel (inj:Function.Injective f):Garden K J where
 rows:=p.rows.image f
 prev:=replace f p.prev
 node:=replace f p.node
 link:=by
  intro x h
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  rw[zhP f inj,zhP f inj]
  exact p.link i hi
 before:=by
  intro x h
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  rw[zhP f inj]
  rcases p.before i hi with a|⟨j,hj,b⟩
  ·exact Or.inl a
  exact Or.inr ⟨f j,Finset.mem_image_of_mem _ hj,(zhP f inj _ _).trans b⟩
 H:=p.H
 sq:=p.sq
theorem qqq:(p.relabel f inj).cost=p.cost:=by
 simp only[cost,relabel]
 rw[Finset.sum_image inj.injOn]
 simp only[zhP f inj]
theorem qFU {R:BiPoly K} {y z:E} {m t:ℕ} (a:p.serves R y z m t):
  (p.relabel f inj).serves R y z m t:=by
 obtain ⟨i,hi,a⟩:=a
 refine ⟨f i,Finset.mem_image_of_mem _ hi,?_⟩
 simpa only [relabel,zhP f inj] using a
end Garden
namespace Stands
section
variable (w:Stands v cap grid n off)
variable (a:Scene v cap h f)
variable (y:FractionRing K[X])
include N in
theorem xDM {j:ℕ} (plan:Bool) (s:v.Sect cap) (hs:s∈w.all j)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high (j+1) (y-φ (a.point s))) (peak:peer grid j s):
  (cell a grid plan j s).hit h f (altered (w.mode (s.P.eval 0)) h
   (wl8 grid v cap (s.P.eval 0))) d y:=by
 obtain ⟨sz,⟨_,no⟩|⟨t,nt,ht⟩⟩:=zvF (grid:=grid) (cap:=cap) (v:=v) (s.P.eval 0)
 ·exact (no ⟨s,zAv s w.u peak⟩).elim
 have q:=(zAv s w.u peak)
 obtain ⟨hts,eq,jq,_⟩:=peak
 obtain rfl:j=1:=by omega
 have s4:s.M (1+1)=4:=(s.VKl q.2.2.1 q.2.2.2).2.2
 have key:=xwh s t _ q nt
 have good:=rebase _ _ 2 5 _ (a.share s t _ key) (a.cover t nt.2.2.1 ht)
 have late:=high.chartOrder good hy
 rw[map_add,show V(y) (C (X*wl8 grid v cap (s.P.eval 0)))=
  φ (X*wl8 grid v cap (s.P.eval 0)) from eval₂_C φ y,map_mul] at late
 rw[zep _ _ _ (w.wz2 s hs),w.xMR s hs,hts,eq,s4]
 refine Patch.jre N (a.zzD s (1+1) (by decide) (Nat.succ_le_succ (w.wz2 _ hs))) y
  a.plane (wxc (wjb v) plan true 3 (1+1) 4) dy hy (Scene.axis sz) ?_ late
 change 3=rRate (1+1) (s.M (1+1))
 rw[s4];decide
include N in
theorem jlE {j:ℕ} (plan:Bool) (s:v.Sect cap) (hs:s∈w.all j)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high (j+1) (y-φ (a.point s))):
  (cell a grid plan j s).hit h f (altered (w.mode (s.P.eval 0)) h
   (wl8 grid v cap (s.P.eval 0))) d y:=by
 by_cases peak:peer grid j s
 ·exact w.xDM N a y plan s hs dy hy peak
 have e:wrw (whM grid s.P) (s.M 1) (j+1) (s.M (j+1))=
   tStep (ze4 (whM grid s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right peak
 rw[zep _ _ _ (w.wz2 s hs),w.xMR s hs,e]
 obtain ⟨sz,⟨z,_⟩|⟨t,nt,_⟩⟩:=zvF (grid:=grid) (cap:=cap) (v:=v) (s.P.eval 0)
 ·let u:=a.zzD s (j+1) (by omega) (Nat.succ_le_succ (w.wz2 _ hs))
  let mode:=ze4 (whM grid s.P) (s.M 1)
  let pay:=wxc (wjb v) plan (whM grid s.P) (s.M 1) (j+1) (s.M (j+1))
  rw[z,altered,map_zero,zero_pow (by decide:2≠0),add_zero]
  change ((u.stamp mode pay).bend 0 (u.stamp mode pay).t).hit h f (tiltAt mode h) d y
  rw[(u.stamp mode pay).qEm _ rfl]
  exact Patch.hit N u y a.plane mode pay dy hy
 have jz:j=0:=by
  by_contra! h
  exact peak (w.horizon s hs (Nat.pos_of_ne_zero h) t nt).1
 obtain ⟨key,ft,q,_⟩:=nt
 have eq:t.key 0=s.key 0:=by simp[Curve.Sect.key0,key]
 have first:s.M 1=3:=(zgY eq).symm.trans q.1
 have hit:whM grid s.P=true:=(zjy eq).symm.trans ft
 refine Patch.qHk N (a.zzD s (j+1) (by omega) (Nat.succ_le_succ (w.wz2 _ hs))) y
  a.plane (ze4 (whM grid s.P) (s.M 1)) (wxc (wjb v) plan (whM grid s.P) (s.M 1) (j+1) (s.M (j+1)))
  dy hy (Scene.axis sz) ?_
 change tStep (ze4 (whM grid s.P) (s.M 1)) (j+1) (s.M (j+1))<=3+rRate (j+1) (s.M (j+1))
 rw[jz,show 0+1=1 by decide,first,hit];decide
end
section
variable (w:Stands v cap grid n off)
variable (a:Scene v cap h f)
def tag (u:ℕ×v.Sect cap):=(u.1,u.2.P)
theorem xP3:Function.Injective (tag (v:=v) (cap:=cap)):=by
 rintro ⟨i,s⟩ ⟨j,t⟩ h
 obtain ⟨rfl,e⟩:=Prod.mk.inj h
 dsimp only at e
 cases s;cases t;dsimp only at e;congr
def rack (plan:Bool):Rack K where
 roots:=w.keys
 bed:=fun y=>(w.bed a plan y).relabel tag xP3
theorem near {y:E} {p q:K[X]} {i:ℕ} (u:high i (y-φ p)) (e:X^i∣q-p):
  high i (y-φ q):=by
 have v:high i (φ q-φ p):=by
  obtain ⟨r,f⟩:=e
  rw[<-map_sub,f,map_mul]
  exact ((high.axis (K:=K) i).mul (high.basic r)).down (by omega)
 simpa only [sub_sub_sub_cancel_right] using u.sub v
theorem jwp (plan:Bool) (s t:v.Sect cap) (j:ℕ) (u:j<= cap)
  (key:t.key j=s.key j)
  (last:uuM (whM grid s.P) s.M s.r cap=j+1):
  let k:=cell a grid plan j t
  let x:=whM grid s.P
  let r:=zvO x s.M s.r cap
  k.mass=earned plan x s.r r/\k.t=r:=by
 let x:=whM grid s.P
 have eq:t.M (j+1)=s.r:=(t.same s _ ((t.keyeq s j).mp key)).trans
  (by rw[<-last];exact (CurveBill.done s x).2.2.1)
 have pay:=qrY (grid:=grid) plan s
 dsimp only[zvO] at *
 rw[last] at pay
 rw[zep _ _ _ u,zjy key,zgY key,eq,pay,last]
 exact ⟨rfl,rfl⟩
include N in
theorem built (S:Finset (v.Sect cap)) (cov:w.cover S):Rack.built (w.rack a) grid a d S:=by
 intro s hs y dy hy hit t u plan
 obtain ⟨j,hj,e,Q,hQ,key⟩:=w.reaches S cov s hs u
 let x:=Q.P.eval 0
 have l:=near (hy.down (show j+1<=8*cap+100 by omega)) (a.share Q s j key)
 have good:=w.jlE N a y plan Q hQ dy l
 obtain ⟨eq1,eq2⟩:=jwp (grid:=grid) a plan s Q j hj key e
 refine ⟨x,w.included Q hQ,?_⟩
 refine (w.bed a plan x).qFU tag xP3 ?_
 exact ⟨(j,Q),(w.zoQ _ _ _).mpr ⟨hQ,rfl⟩,eq1,eq2,good⟩
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
def cfee (small plan hit:Bool) (H j x z:ℕ):ℕ:=
 fee (if j=0 then 0 else wxc small plan hit H j x)
   (if j=0 then 0 else wrw hit H j x)
   (if j=0 then 0 else rRate j x)
   (wxc small plan hit H (j+1) z) (wrw hit H (j+1) z) (rRate (j+1) z)
def cost (grid plan:Bool) (j:ℕ) (s:v.Sect cap):=
 cfee (wjb v) plan (whM grid s.P) (s.M 1) j (s.M j) (s.M (j+1))
def mix (grid:Bool) (j:ℕ) (s:v.Sect cap):=
 29*cost grid false j s+21*cost grid true j s
theorem standard (plan:Bool) (j:ℕ) (s:v.Sect cap) (hs:s∈w.all j):
  (w.prev a plan j s).charge (cell a grid plan j s)=cost grid plan j s:=by
 have b:=w.wz2 _ hs
 rw[zep _ _ _ b]
 cases j with
 | zero=>rfl
 | succ j=>
  have h:=(w.before s hs).choose_spec
  let t:=(w.before s hs).choose
  have e:t.M (j+1)=s.M (j+1):=t.same s _ ((t.keyeq s j).mp h.2)
  rw[prev,dite_eq_left hs,zep _ _ _ (by omega:j<= cap),
   zjy h.2,zgY h.2,e]
  simp only[Stamp.charge,Stamp.bend,Patch.stamp,Scene.zzD,cost,cfee,Nat.succ_ne_zero,ite_false]
  rw[e]
theorem jxe (plan:Bool) (x:K):
  (w.bed a plan x).cost=∑j∈Finset.range (cap+1),∑s∈w.part x j,cost grid plan j s:=by
 have pair:Set.PairwiseDisjoint (↑(Finset.range (cap+1)):Set ℕ)
   (fun j=>(w.part x j).image (Prod.mk j)):=by
  intro i _ j _ ij
  apply Finset.disjoint_left.mpr
  intro k s t
  obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp s
  obtain ⟨_,_,e⟩:=Finset.mem_image.mp t
  exact ij (Prod.mk.inj e).1.symm
 simp only[Garden.cost,bed,entries]
 rw[Finset.sum_biUnion pair]
 apply Finset.sum_congr rfl
 intro j _
 rw[Finset.sum_image (fun _ _ _ _ e=>(Prod.mk.inj e).2)]
 exact Finset.sum_congr rfl fun s hs=>w.standard a plan j s (Finset.mem_filter.mp hs).1
theorem xx5 (plan:Bool):
  (w.rack a plan).cost=∑j∈Finset.range (cap+1),∑s∈w.all j,cost grid plan j s:=by
 simp only[Rack.cost,rack,Garden.qqq,jxe]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j _
 simp only[part,Finset.sum_filter]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro s hs
 rw[Finset.sum_ite_eq,ite_eq_left (w.included s hs)]
theorem xhF:
  29*(w.rack a false).cost+21*(w.rack a true).cost=
   ∑j∈Finset.range (cap+1),∑s∈w.all j,mix grid j s:=by
 simp only[xx5,mix,Finset.sum_add_distrib,Finset.mul_sum]
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
theorem usual (plan:Bool) (j:ℕ) (s:v.Sect cap) (hs:s∈w.all (j+1))
  (no4: ¬ (whM grid s.P=true/\(s.M 1=4\/s.M 1=2)/\j=0))
  (notop:¬peer grid (j+1) s):
  cost grid plan (j+1) s=rising plan (whM grid s.P)
   (ze4 (whM grid s.P) (s.M 1)) (s.M (j+1)) (j+1) (s.m (j+1)):=by
 have v:¬ (whM grid s.P=true/\(s.M 1=4\/s.M 1=2)/\j+1=1):=by
  rintro ⟨x,y,z⟩;exact no4 ⟨x,y,by omega⟩
 have lo:=w.zJa s hs
 unfold cost cfee rising wxc wrw
 unfold peer at lo notop
 simp only[Nat.succ_ne_zero,ite_false,v,lo,notop,show j+1+1≠1 by omega,
  and_false,ite_false]
 rw[s.step (j+1)]
theorem ordinary (j:ℕ) (s:v.Sect cap) (hs:s∈w.all (j+1))
  (no4: ¬ (whM grid s.P=true/\(s.M 1=4\/s.M 1=2)/\j=0))
  (notop:¬peer grid (j+1) s):
  mix grid (j+1) s<=3840*(s.m (j+1))^2:=by
 rw[mix,w.usual false j s hs no4 notop,w.usual true j s hs no4 notop]
 have pos:0< s.m (j+1):=by
  rcases Finset.mem_union.mp hs with x|x
  ·exact (w.p.row _).pos s x
  obtain ⟨_,u,k⟩:=w.zero _ s x
  have e:=wjz w.u s u
  exact (no4 ⟨u,by omega,by omega⟩).elim
 exact qSi _ _ _ _ _ (CurveBill.live s j (w.once s hs)) pos (s.uBPv w.p.hp _)
theorem second (s:v.Sect cap) (hs:s∈w.all 1)
  (ht:whM grid s.P=true) (eq:s.M 1=3):
  mix grid 1 s<=3200*(s.m 1)^2:=by
 have lp:0< s.m 1:=by
  rcases Finset.mem_union.mp hs with x|x
  ·exact (w.p.row _).pos s x
  have:=w.zero _ s x
  have:=wjz w.u s ht;omega
 have hi:=(zgI w.u s ht eq).bds.2.2
 have st:=s.step 1
 unfold mix cost
 rw[ht,eq,<-st,eq]
 rcases (show s.m 1=1\/s.m 1=2 by omega) with u|u<;>rw[u]<;> (generalize wjb v=b<;>cases b<;>decide +kernel)
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open ucD.Jet49.Curve.Forest
def budget (j:ℕ) (s:v.Sect cap):=640*(wij 1 j*(s.m j)^2)
def whb (j:ℕ):=(w.all j).filter (fun s=>whM grid s.P=true)
theorem xJ6 (small:Bool) (x:ℕ) (le:x<=5):
  29*cfee small false false x 0 0 x+21*cfee small true false x 0 0 x<=3200*x^2:=by
 cases small<;>interval_cases x<;>decide +kernel
theorem xDQ (small:Bool) (x:ℕ) (le:x<=5) (k:x≠3) (v:x≠4) (v2:x≠2) (off:Bool):
  29*cfee small false true x 0 0 x+21*cfee small true true x 0 0 x<=
   3200*x^2+50*bounty true x off:=by
 cases small<;>interval_cases x<;>cases off<;> first|contradiction|decide +kernel
include w in
theorem early (s:v.Sect cap) (miss:whM grid s.P=false):
  mix grid 0 s<= budget 0 s:=by
 have h:=s.le_first w.p.hp
 rw[Curve.Sect.m,s.zero,Nat.sub_zero] at h
 simp only[mix,cost,budget,miss,s.zero,Curve.Sect.m,Nat.sub_zero]
 rw[show 0+1=1 by decide]
 have z:=xJ6 (wjb v) (s.M 1) h
 rw[show wij 1 0=5 from rfl]
 omega
theorem late {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1))
  (ok:whM grid s.P=false\/j≠0\/(n≠3/\n≠4/\n≠2)):
  mix grid (j+1) s<= budget (j+1) s:=by
 have v: ¬ (whM grid s.P=true/\(s.M 1=4\/s.M 1=2)/\j=0):=by
  rintro ⟨ft,eq,rfl⟩
  have e:=wjz w.u s ft
  rcases ok with a|a|a<;>first|contradiction|omega|simp_all
 have h: ¬peer grid (j+1) s:=by
  rintro ⟨ft,eq,k,_⟩
  have e:=wjz w.u s ft
  rcases ok with a|a|a<;>first|omega|simp_all
 rw[budget,show wij 1 (j+1)=6 by unfold wij;split_ifs<;> omega]
 have:=w.ordinary j s hs v h
 omega
theorem qDw (j:ℕ):
  (∑s∈w.all j,mix grid j s)+(∑s∈w.whb j,budget j s)<=
  (∑s∈w.all j,budget j s)+(∑s∈w.whb j,mix grid j s):=by
 simp only[whb,Finset.sum_filter,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro s hs
 cases e:whM grid s.P
 ·simp only[Bool.false_eq_true,ite_false,add_zero]
  cases j with
  | zero=>exact w.early s e
  | succ i=>exact w.late s hs (Or.inl e)
 simp only[ite_true,add_comm];exact le_rfl
theorem jlq (j:ℕ):
  (∑s∈w.all (j+2),mix grid (j+2) s) <= ∑s∈w.all (j+2),budget (j+2) s:=by
 exact Finset.sum_le_sum (fun s hs=>w.late s hs (Or.inr (Or.inl (by omega))))
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open ucD.Jet49.Curve.Forest
def whe (j:ℕ):= ∑s∈w.whb j,mix grid j s
def wnO (j:ℕ):= ∑s∈w.whb j,budget j s
def gross:=640*(∑j∈Finset.range cap,wij 1 j*∑s∈w.p.S j,(s.m j)^2)
theorem qyl:w.all (cap+1)=∅:=by
 apply Finset.not_nonempty_iff_eq_empty.mp
 rintro ⟨s,hs⟩
 have:=w.wz2 _ hs;omega
theorem atEnd:w.p.S cap=∅:=by
 apply Finset.not_nonempty_iff_eq_empty.mp
 rintro ⟨s,hs⟩
 have h:=CurveBill.live s cap ((w.p.row cap).pos s hs)
 have:=s.leR (cap+1)
 have:=s.rc;omega
theorem qni (j:ℕ):
  (∑s∈w.all j,budget j s)=640*(wij 1 j*∑s∈w.p.S j,(s.m j)^2):=by
 rw[all,Finset.sum_union (w.disj j),Finset.sum_eq_zero (s:=w.added j)
  (fun s h=>by simp[budget,(w.zero _ s h).1]),add_zero]
 simp only[budget,Finset.mul_sum]
theorem xGN:
  (∑j∈Finset.range (cap+1+1),∑s∈w.all j,budget j s)=w.gross:=by
 rw[Finset.sum_range_succ,w.qyl,Finset.sum_empty,add_zero]
 rw[Finset.sum_range_succ,w.qni cap,w.atEnd,Finset.sum_empty,mul_zero,mul_zero,add_zero]
 simp only[w.qni,gross,Finset.mul_sum]
theorem jxt:
  (∑j∈Finset.range (cap+1+1),∑s∈w.all j,mix grid j s)=
   29*(w.rack a false).cost+21*(w.rack a true).cost:=by
 rw[Finset.sum_range_succ,w.qyl,Finset.sum_empty,add_zero,w.xhF a]
theorem compare:
  29*(w.rack a false).cost+21*(w.rack a true).cost+w.wnO 0+w.wnO 1 <=
    w.gross+w.whe 0+w.whe 1:=by
 rw[<-w.jxt a,<-w.xGN,Finset.sum_range_succ',Finset.sum_range_succ',
  Finset.sum_range_succ',Finset.sum_range_succ']
 have h:=Finset.sum_le_sum (s:=Finset.range cap) fun j _=>w.jlq j
 have b:=w.qDw 0
 have c:=w.qDw 1
 unfold wnO whe
 simp only[Nat.add_assoc,Nat.reduceAdd]
 omega
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open ucD.Jet49.Curve.Forest
theorem xec (s:v.Sect cap) (hs:s∈w.whb 0):w.whb 0={s}:=by
 ext t;rw[Finset.mem_singleton]
 constructor
 ·intro ht
  obtain ⟨ta,tk⟩:=Finset.mem_filter.mp ht
  obtain ⟨sa,sk⟩:=Finset.mem_filter.mp hs
  apply w.unique 0 ta sa
  simp only[whM,Bool.and_eq_true,decide_eq_true_eq] at tk sk
  simp[Curve.Sect.key0,tk.2,sk.2]
 exact fun h=>h.symm ▸ hs
theorem noHit (e:w.whb 0=∅):
  w.whe 0=0/\w.whe 1=0:=by
 have b:w.whb 1=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  obtain ⟨u,h⟩:=Finset.mem_filter.mp hs
  obtain ⟨t,ht,key⟩:=w.before s u
  have r:t∈w.whb 0:=Finset.mem_filter.mpr ⟨ht,(zjy key).trans h⟩
  simp[e] at r
 simp[whe,e,b]
theorem zcu (s:v.Sect cap) (hs:s∈w.whb 0):
  grid=true/\s.P.eval 0=0/\s.M 1=n/\n<=5:=by
 have v:=(Finset.mem_filter.mp hs).2
 have eq:=wjz w.u s v
 simp only[whM,Bool.and_eq_true,decide_eq_true_eq] at v
 exact ⟨v.1,v.2,eq,(w.u.2.2.2 v.1).1.top⟩
theorem lit (s:v.Sect cap) (hs:s∈w.whb 0):
  w.whe 0=29*cfee (wjb v) false true n 0 0 n+21*cfee (wjb v) true true n 0 0 n/\
  w.wnO 0=3200*n^2:=by
 have v:=(Finset.mem_filter.mp hs).2
 have eq:=wjz w.u s v
 simp only[whe,wnO,w.xec s hs,Finset.sum_singleton,mix,cost,budget,
  v,show 0+1=1 by decide,eq,s.zero,show wij 1 0=5 from rfl,Curve.Sect.m,Nat.sub_zero]
 constructor<;>first|trivial|ring
def wvw:=
 w.gross+w.whe 0+w.whe 1 <=
  50*(bounty grid n off+64*(resultant v.f v.h 5 4).rootMultiplicity 0)+w.wnO 0+w.wnO 1
theorem plain
  (b:w.gross<=3200*(resultant v.f v.h 5 4).rootMultiplicity 0)
  (s:v.Sect cap) (hs:s∈w.whb 0) (n3:n≠3) (n4:n≠4) (n2:n≠2):w.wvw:=by
 obtain ⟨ft,_,_,le⟩:=w.zcu s hs
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have hc:=xDQ (wjb v) n le n3 n4 n2 off
 have sec:w.whe 1<= w.wnO 1:=by
  exact Finset.sum_le_sum (fun t ht=>w.late (j:=0) t (Finset.mem_filter.mp ht).1
   (Or.inr (Or.inr ⟨n3,n4,n2⟩)))
 unfold wvw
 subst grid
 omega
end
end Stands
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 640000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace ug1
open ucD Grove
local notation (priority:=high) "X" =>Polynomial.X
local notation "ξ" =>(φ (X:K[X]))
local notation "ρ" =>rev K
open ufD
variable {q:Layout} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
def zR2 (P:Rack K) (h f:BiPoly K) (d:Hasse E) (y:E) (S T:ℕ):=
  P.pays h f d y S T\/(S=0/\high 0 y)
omit [CharP K 2] in
theorem easy {y:E} (hy:high 0 y) (p l r:BiPoly K):high 0 (V(y) p+V(y) l*V(y) r):=by
  have u:=high.ev hy p
  have v:=high.ev hy l
  have z:=high.ev hy r
  have a:=high.mul v z
  exact high.add u a
omit [FiniteDimensional K M] in
include N in
theorem qMc (F:Box K M) (u:M) (h f:BiPoly K) {y:E} (hy:high 0 y) (T:ℕ):
  FKM F h f d u y 0 T:=by
  have r (j:Fin 3):high 0 (row F u y (V(y) (R51 h f)) j):=by
   unfold row
   have e:=easy hy (F j 0 u) (F j 1 u) (R51 h f)
   exact e
  have z:high 0 (uiC h f d y):=by
   unfold uiC
   have e:=(((hy.ev h).pow 3).mul (hy.reg2 N)).add (hy.ev (S51 h f))
   exact e
  intro i
  simp only[Nat.zero_sub,mul_zero]
  have a1:=high.mul (r 1) (high.pow z 4)
  have a2:=high.mul (r 2) (high.pow z 8)
  have b1:=high.add (r 0) a1
  have b2:=high.add b1 a2
  fin_cases i
  ·exact b2
  ·exact r 1
include N a in
theorem xkc [IsAlgClosed K] (P:Rack K) (h f:BiPoly K) (r m:K[X]):
  Budget K P.cost (fun u=>∀(y:E) (S T:ℕ),zR2 P h f d y S T->
   FKM (upper q w H z δ r m h f) h f d u y S T):=by
  have b:=Budget.all P.roots (fun i _=>(P.bed i).reserve
    (upper q w H z δ r m h f) (a.pure _ _ _ _) (R51 h f))
  refine b.map ?_
  intro u hu y S T hp
  rcases hp with ⟨i,hi,c⟩|⟨rfl,hy⟩
  ·exact hu i hi y (uiC h f d y) S T c
  ·exact qMc N _ _ _ _ hy _
end ug1
end uco
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
local notation (priority:=high) "X" =>Polynomial.X
local notation "V("y")" =>eval₂RingHom φ y
namespace ug1
open ufD
open Grove
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
local notation "EL" =>FractionRing L[X]
local notation "σ" =>liftRat K L
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {I J:Type}
variable [IsAlgClosed L] [IsGalois K L]
variable {q:Layout} {w H b z δ:ℕ} {r m B:K[X]} {h f:BiPoly K} {h' f':BiPoly L} {y:FractionRing K[X]}
variable (a:Span q w H b z δ) (v:View w (H+δ) (h.map (mapRingHom (algebraMap K L))) (f.map (mapRingHom (algebraMap K L))) h' f')
def FiH (P:Planting L I J) (R:Rack L) (h f:BiPoly K) (h' f':BiPoly L)
   (r B t:K[X]) (dL:Hasse EL) (y:E) (w D z S T:ℕ):=
  ∃ c A F C G:ℕ,B.natDegree+c=D/\
   t∣B/\P.provided h f (r*t) dL y A F/\zR2 R h' f' dL (revTag w (σ y)) C G/\
   S+2*z+4<=A+C+38*c/\F+G<= T
def Vig (net:ℕ) (P:Planting L I J) (R:Rack L) (h f:BiPoly K) (h' f':BiPoly L)
   (r B t:K[X]) (dL:Hasse EL) (y:E) (w D z S T:ℕ):=
  ∃ c A F C G:ℕ,B.natDegree+c=D/\
   t∣B/\P.provided h f (r*t) dL y A F/\zR2 R h' f' dL (revTag w (σ y)) C G/\
   S+2*z+4<=A+C+38*c/\F+G<= T/\
   S+2*z+4+32*net<=A+C+70*c
def qXu (P:Planting L I J) (R:Rack L) (h f:BiPoly K) (h' f':BiPoly L)
   (r m:K[X]) (dL:Hasse EL) (q:Layout) (w H z δ:ℕ) (u:q.space L):=
  (∀i∈P.rows,P.collects q (μ r) (μ m) (h.map μ) (f.map μ) dL i u)/\
   (∀(x:EL) (S T:ℕ),zR2 R h' f' dL x S T->
    FKM (upper q w H z δ (μ r) (μ m) h' f') h' f' dL u x S T)
include NL a v in
theorem uBEl (P:Planting L I J) (R:Rack L) (r m:K[X]):
  Budget L (P.cost+R.cost) (qXu P R h f h' f' r m dL q w H z δ):=
  (P.reserve q (μ r) (μ m) (h.map μ) (f.map μ) v.pl dL).add
   (xkc NL a R h' f' (μ r) (μ m))
include N NL a v in
theorem pay44 (P:Planting L I J) (R:Rack L) {k S T cut:ℕ} (kp:0< k)
  {t:K[X]} (tn:t≠0) (tz:t.natDegree=z)
  (tt:Travel51 d h f r m B y q.D q.ws q.R q.W)
  (md:m.natDegree<= w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b)
  (dy:u7E h f y dL) (st:4*T<= S)
  (red:B.natDegree+cut<=q.D)
  (p₀:2*q.L+12*q.D<2*S+136*z+64*cut)
  (p₁:2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+136*z)
  (ok:FiH P R h f h' f' r B t dL y w q.D z S T)
  (U:Submodule L (q.space L)) (pad:∀a∈U,q.u3f (μ t) a) (all:∀u∈U,qXu P R h f h' f' r m dL q w H z δ u):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let V:=q.projSub (K:=K) U
  (∀a:V,F.out y z a.val=0)/\paid k (fun a:V=>F.four y a.val):=by
  obtain ⟨c,X₀,Y₀,X₁,Y₁,bd,tb,⟨B',fee,sc⟩,up,lower,cap⟩:=ok
  obtain ⟨A₀,n₀,c₀,d₀,v₀⟩:=B'.realize fee 0
  obtain ⟨A₁,n₁,c₁,d₁,v₁⟩:=B'.realize fee 4
  refine qyC N NL a v kp tb tn tz tt md rn bn rd bd dy n₀ n₁ c₀ c₁
    (S:=X₁) (T:=Y₁) ?_ ?_ U pad ?_ (fun u hu=>(all u hu).2 _ _ _ up)
  ·norm_num[zrt,zHZ];omega
  ·norm_num[zrt,zHZ];omega
  intro u hu
  have e (x:L) (hx:x∈B'.sites):=P.uBQR NL q (μ r) (μ m) (h.map μ) (f.map μ)
    x u (all _ hu).1 (σ y) _ _ (sc x hx)
  refine ⟨v₀ _ ?_,v₁ _ ?_⟩
  ·intro x hx;simpa only [Bill.scale,zero_mul,Nat.sub_zero] using (e x hx).1
  ·exact fun x hx=>(e x hx).2
include N NL a v in
theorem zz6 (P:Planting L I J) (R:Rack L) {k S T cut:ℕ} (kp:0< k)
  {t:K[X]} (tn:t≠0) (tz:t.natDegree=z)
  (tt:Travel51 d h f r m B y q.D q.ws q.R q.W)
  (md:m.natDegree<= w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b)
  (dy:u7E h f y dL) (st:4*T<= S)
  (p₀:2*q.L+12*q.D<2*S+136*z+64*cut)
  (p₁:2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+136*z)
  (ok:Vig cut P R h f h' f' r B t dL y w q.D z S T)
  (U:Submodule L (q.space L)) (pad:∀a∈U,q.u3f (μ t) a) (all:∀u∈U,qXu P R h f h' f' r m dL q w H z δ u):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let V:=q.projSub (K:=K) U
  (∀a:V,F.out y z a.val=0)/\paid k (fun a:V=>F.four y a.val):=by
  obtain ⟨c,X₀,Y₀,X₁,Y₁,bd,tb,⟨B',fee,sc⟩,up,lower,cap,weighted⟩:=ok
  obtain ⟨A₀,n₀,c₀,d₀,v₀⟩:=B'.realize fee 0
  obtain ⟨A₁,n₁,c₁,d₁,v₁⟩:=B'.realize fee 4
  refine qyC N NL a v kp tb tn tz tt md rn bn rd bd dy n₀ n₁ c₀ c₁
    (S:=X₁) (T:=Y₁) ?_ ?_ U pad ?_ (fun u hu=>(all u hu).2 _ _ _ up)
  ·norm_num[zrt,zHZ];omega
  ·norm_num[zrt,zHZ];omega
  intro u hu
  have e (x:L) (hx:x∈B'.sites):=P.uBQR NL q (μ r) (μ m) (h.map μ) (f.map μ)
    x u (all _ hu).1 (σ y) _ _ (sc x hx)
  refine ⟨v₀ _ ?_,v₁ _ ?_⟩
  ·intro x hx;simpa only [Bill.scale,zero_mul,Nat.sub_zero] using (e x hx).1
  ·exact fun x hx=>(e x hx).2
end ug1
end uco
end
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxReflectPay51
section UnitBlockDarbouxSceneLoad51
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve
theorem uCOR {u q:L[X]} {i:ℕ} (h:cut q i):
  (u*q).coeff i=u.eval 0*q.coeff i:=by
  obtain ⟨r,rfl⟩:=h
  rw[mul_left_comm u]
  have d (p:L[X]):(X^i*p).coeff i=p.eval 0:=by
   simpa only [zero_add,coeff_zero_eq_eval_zero] using coeff_X_pow_mul p i 0
  rw[d,d,eval_mul]
theorem uAlX {P:BiPoly L} (h:OrdinaryOrder P 4) (q:L[X])
  (i j:ℕ) (l:i+j=4):
  ((C q*P).coeff j).coeff i=q.eval 0*(P.coeff j).coeff i:=by
  rw[coeff_C_mul]
  exact uCOR ((coef_ord h j).down (by omega))
theorem uD02 {P:BiPoly L} (h:OrdinaryOrder P 4)
  (hy:∀j,j%2=1-> P.coeff j=0):
  OrdinaryOrder (dXBi P) 4:=by
  intro i j ij
  rw[coeff_dXBi,coeff_derivative]
  by_cases e:i+1+j<4
  ·rw[h _ _ e,zero_mul]
  by_cases v:j%2=1
  ·rw[hy j v,coeff_zero,zero_mul]
  have c:(i+1)%2=0:=by omega
  rw[<-Nat.cast_succ,CharTwo.natCast_eq_mod,c,Nat.cast_zero,mul_zero]
theorem uAmt (a:g.Core 4) {δ U V:L[X]} (dn:δ.eval 0 ≠0) (un:U.eval 0=0)
  (eq:C δ*g.f+C V*g.h=C U*dXBi g.h+X*(C δ*dXBi g.h)):
  ∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5:=by
  refine ⟨V.eval 0/δ.eval 0,?_⟩
  have o:=uD02 a.ph (by
   intro j h
   have w:j≠4:=by omega
   have v:j≠2:=by omega
   have s:j≠0:=by omega
   simp[Curve.h,coeff_C,s,v,w])
  intro i j ij
  rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
  by_cases r:i+j<4
  ·rw[a.pf i j r,a.ph i j r,mul_zero,zero_add]
  have l:i+j=4:=by omega
  have ep:=congrArg (fun P:BiPoly L=>(P.coeff j).coeff i) eq
  simp only[coeff_add,uAlX a.pf _ _ _ l,uAlX a.ph _ _ _ l,
    uAlX o _ _ _ l,un,zero_mul,zero_add] at ep
  have kill:((X*(C δ*dXBi g.h)).coeff j).coeff i=0:=by
   cases j with
   | zero=>simp
   | succ j=>
    rw[coeff_X_mul,coeff_C_mul]
    apply X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (coef_ord o j) δ)
    omega
  rw[kill] at ep
  apply mul_left_cancel₀ dn
  rw[mul_zero,mul_add,<-mul_assoc,mul_div_cancel₀ _ dn]
  exact ep
theorem uB7q (g:Curve L):g.f.derivative=dXBi g.h:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext
  intro k
  rw[coeff_derivative,coeff_dXBi,<-Nat.cast_succ,CharTwo.natCast_eq_mod]
  by_cases e:k<=4
  ·interval_cases k<;>norm_num[Curve.f,Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,
    coeff_C_mul,coeff_X,CharTwo.two_eq_zero]<;>ring_nf
  have x:k≠4:=by omega
  have y:k≠2:=by omega
  have z:k≠0:=by omega
  have t:k.succ≠5:=by omega
  have u:k.succ≠4:=by omega
  have v:k.succ≠3:=by omega
  have w:k.succ≠2:=by omega
  have p:k.succ≠1:=by omega
  simp[Curve.f,Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_C_mul,coeff_X,
   x,y,z,t,u,v,w,p]
theorem uCcS (a:g.Core 4) (ha:g.a.eval 0 ≠0) {δ U V:L[X]} (un:U.eval 0=0)
  (pole:δ.eval 0=0-> V.eval 0 ≠0)
  (eq:C δ*g.f+C V*g.h=C U*dXBi g.h+X*(C δ*dXBi g.h)):
  ∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5:=by
  refine uAmt a ?_ un eq
  intro q
  have ep:=congrArg (fun P:BiPoly L=>(P.coeff 4).eval 0) eq
  simp only[coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,q,un,zero_mul,zero_add] at ep
  have h:g.h.coeff 4=g.a:=by simp[Curve.h]
  rw[h] at ep
  exact mul_ne_zero (pole q) ha ep
end Curve
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem uBCX [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
  (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5) (i:Fin 4):
  5<= f.F i:=by
  obtain ⟨z,hz⟩:=t
  have a0:g.a≠0:=by intro e;simp[e] at ha
  have hn:g.h≠0:=by
   intro e
   have ne:=congrArg (fun p:BiPoly L=>p.coeff 4) e
   simp[Curve.h] at ne
   exact a0 ne
  have b:=f.cap
  rw[ite_eq_right a0,rootMultiplicity_eq_zero ha,Nat.cast_zero] at b
  have v:=f.h_shadow hn a.ph
  have e:1<= m.depth (f.θ i):=by
   have q:=Finset.add_sum_erase (Finset.univ:Finset (Fin 4))
    (fun j=>m.depth (f.θ j)) (Finset.mem_univ i)
   have u:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin 4)).erase i)
    (fun j _=>m.depth_hi (f.θ j))
   rw[Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at u
   norm_num at u v
   linarith
  have l:=m.uAS4 (f.θ i) _ hz (lt_of_lt_of_le zero_lt_one e)
  rw[Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,f.root,mul_zero,add_zero] at l
  have h:=l.bound (f.fn i)
  rw[F]
  norm_num at h
  linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
theorem uD1h (z:ℝ) (n:ℕ) (np:1<= n):
  s.wpA 1 n z=6*s.fee n z-s.m 0*frac 0 z:=by
  induction n,np using Nat.le_induction with
  | base=>simp[wpA,fee,wij];ring
  | succ n le ih=>
   have v:s.wpA 1 (n+1) z=s.wpA 1 n z+(wij 1 n:ℝ)*((s.m n:ℝ)*frac n z):=
    Finset.sum_range_succ _ _
   rw[v,s.fee_step,ih,wij,ite_eq_right (not_lt.mpr le)]
   push_cast
   ring
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m)
end Curve.Forest
namespace Measure
theorem min44 {x y z:Ext L} (u:x+y=z) (xn:x≠0) (yn:y≠0) (zn:z≠0):
  m.val x=m.val y\/m.val x=m.val z\/m.val y=m.val z:=by
  have b {a b c:Ext L} (eq:a+b=c) (nz:c≠0):min (m.val a) (m.val b)<= m.val c:=by
   have h:m.low (a+b) (min (m.val a) (m.val b)):=m.add (.inr (min_le_left _ _)) (.inr (min_le_right _ _))
   rw[eq] at h;exact h.bound nz
  have h:=b u zn
  have k:=b (show y+z=x by rw[<-u,add_left_comm,CharTwo.add_self_eq_zero,add_zero]) xn
  have e:=b (show x+z=y by rw[<-u,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]) yn
  rw[min_le_iff] at h k e
  rcases h with h|h<;> rcases k with k|k<;> rcases e with e|e<;>
  first|exact .inl (by linarith)|exact .inr (.inl (by linarith))|exact .inr (.inr (by linarith))
end Measure
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem uDA2 (ha:g.a.eval 0≠0) (i:Fin 4):
  m.dist s.P (f.θ i)<=5/4\/3/2<= m.dist s.P (f.θ i):=by
  by_contra! h
  let t:=emb L s.P+f.θ i
  have tn:t≠0:=f.away s i
  have v:=congrArg (fun p:BiPoly L=>(p.map (emb L)).eval t) s.shift_h
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at v
  rw[show emb L s.P+t=f.θ i by unfold t;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add],f.root,add_assoc] at v
  have e:emb L g.a*t^4+emb L g.b*t^2=emb L (g.h.eval s.P):=by
   exact (add_eq_zero_iff_eq_neg.mp (by rw[add_comm];exact v.symm)).trans (CharTwo.neg_eq _)
  have a0:g.a≠0:=by intro e;simp[e] at ha
  have an:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr a0
  have cn:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr s.good
  change 5/4< max 0 (m.val t)/\max 0 (m.val t)<3/2 at h
  have b1:=(lt_max_iff.mp h.1).resolve_left (by norm_num)
  have b2:=(max_lt_iff.mp h.2).2
  have c4:m.val (emb L g.a*t^4)=4*m.val t:=by
   rw[m.prod an (pow_ne_zero _ tn),m.pol a0,rootMultiplicity_eq_zero ha,
    show t^4=t^2*t^2 by ring,m.prod (pow_ne_zero _ tn) (pow_ne_zero _ tn),sq,m.prod tn tn]
   push_cast;ring
  have bad {n:ℕ} (a:4*m.val t=(n:ℝ)):False:=by
   have i:(5:ℝ)< n:=by linarith
   have j:(n:ℝ)<6:=by linarith
   have c:(5:ℕ)< n:=by exact_mod_cast i
   have d:n<6:=by exact_mod_cast j
   omega
  by_cases bn:g.b=0
  ·rw[bn,map_zero,zero_mul,add_zero] at e
   rw[e,m.pol s.good] at c4
   exact bad c4.symm
  have b0:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr bn
  have k:=(Measure.min44 (m:=m) e (mul_ne_zero an (pow_ne_zero _ tn)) (mul_ne_zero b0 (pow_ne_zero _ tn)) cn)
  rw[c4,m.prod b0 (pow_ne_zero _ tn),sq,m.prod tn tn,m.pol bn,m.pol s.good] at k
  have de (n:ℕ):(n:ℝ)<=2\/3<=(n:ℝ):=by
   exact_mod_cast (show n<=2\/3<= n by omega)
  rcases k with k|k|k
  ·rcases de (g.b.rootMultiplicity 0) with u|u<;> linarith
  ·exact bad k
  have de' (i j:ℕ):(i:ℝ)<= j+2\/(j:ℝ)+3<= i:=by
   exact_mod_cast (show i<= j+2\/j+3<= i by omega)
  rcases de' (rootMultiplicity 0 (g.h.eval s.P)) (g.b.rootMultiplicity 0) with u|u<;> linarith
end Factors
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
section
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
theorem uBXC (z:ℝ) (zp:0<= z) {d:ℕ} (a:s.m 0=4) (b:s.m 1<= d) (lo:d<=4):
  s.fee B z<=4+(d:ℝ)*(z-1):=by
  have q (j:ℕ):s.m (j+1)<= d:=by
   induction j with
   | zero=>exact b
   | succ j ih=>simpa using (s.conc (j+1+1) (Nat.succ_pos _)).trans (by simpa)
  have h (j:ℕ):s.M (j+1)<=4+d*j:=by
   induction j with
   | zero=>simp[<-s.step,a]
   | succ j ih=>
    rw[<-s.step,Nat.mul_succ]
    have:=q j
    omega
  rw[mul_sub,mul_one,<-add_sub_assoc,add_sub_right_comm]
  refine s.fee_le zp (by positivity) ?_
  intro j
  cases j with
  | zero=>have l:(d:ℝ)<=4:=by exact_mod_cast lo
          simp only[s.zero,Nat.cast_zero,mul_zero,add_zero]
          linarith
  | succ j=>
    push_cast
    have:=h j
    have c:(s.M (j+1):ℝ)<=4+d*(j:ℝ):=by exact_mod_cast this
    linarith
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem uBUx [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
  (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5)
  {d:ℕ} (dd:d<=4) (sm:∀s:g.Sect B,s.P.eval 0=0-> s.m 1<= d)
  (i:Fin 4):
  5*s.wpA 1 B (m.dist s.P (f.θ i))+(if d<=1 then 10 else if d=2 then 7 else if d=3 then 2 else 1)<=25*f.F i:=by
  let z:=m.dist s.P (f.θ i)
  have big:=f.uBCX a ha t i
  by_cases zero:B=0
  ·simp[Curve.Sect.wpA,zero];split_ifs<;>linarith
  change 5*s.wpA _ _ z+_<=_
  have l:1<= B:=by omega
  rw[s.uD1h z B l]
  have cap:s.m 0<=4:=by
   have b:=s.ca 1
   have c:g.a≠0:=by intro e;simp[e] at ha
   rw[Curve.Sect.a,ordB,ite_eq_right c,rootMultiplicity_eq_zero ha] at b
   simpa [Curve.Sect.m] using b
  have nn:0<= z:=m.dist_nn _ _
  obtain lo|hi:=le_total z 1
  ·have k:=s.weR l (by simpa:z<=((1:ℕ):ℝ))
   rw[k,s.fee_step]
   have ff:frac 0 z=z:=by simp[frac,min_eq_right lo,min_eq_left nn]
   rw[ff]
   have le:=mul_le_mul_of_nonneg_right (by exact_mod_cast cap:(s.m 0:ℝ)<=4) nn
   rw[show s.fee 0 z=0 by simp[Curve.Sect.fee]]
   split_ifs<;>linarith
  by_cases e:s.m 0=0
  ·have k (j:ℕ):s.m j=0:=by
    induction j with
    | zero=>exact e
    | succ j ih=>have r:=s.conc (j+1) (Nat.succ_pos j);simp[ih] at r;exact r
   have b:s.fee B z=0:=by simp[Curve.Sect.fee,k]
   rw[b,e,Nat.cast_zero,zero_mul,sub_zero]
   split_ifs<;>linarith
  have fit:s.P.eval 0=0:=by
   have av:=s.leR 1
   rw[Curve.Sect.m,s.zero,Nat.sub_zero,Nat.zero_add] at e
   have h:=s.cutR.down (show 1<= s.r by omega)
   obtain ⟨_,u,v⟩:=Curve.h_cuts a.ph
   have cu:=u.down (show 1<=4-2 by decide)
   have cv:=v.down (show 1<=4 by decide)
   rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at cu cv h
   rw[g.h_eval,eval_add,eval_add,eval_mul,eval_pow,eval_mul,cu,cv,zero_mul,add_zero,add_zero] at h
   exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left ha)
  have k:=a.first s fit
  have b:=s.uBXC z nn k (sm s fit) dd
  have h:s.fee B z+z-1<= f.F i:=f.gain s i (by change 0< z;linarith)
  have ff:frac 0 z=1:=by simp[frac,min_eq_left hi,min_eq_left nn]
  rw[ff,k]
  have ds:z<=5/4\/3/2<= z:=f.uDA2 s ha i
  interval_cases d<;>norm_num at b ⊢<;>first|linarith|rcases ds with u|u<;> linarith
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m)
include f in
theorem qAm [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
  (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5)
  {d:ℕ} (dd:d<=4) (sm:∀s:g.Sect B,s.P.eval 0=0-> s.m 1<= d):
  5*(∑j∈Finset.range B,wij 1 j*∑s∈p.S j,(s.m j)^2)+4*(if d<=1 then 10 else if d=2 then 7 else if d=3 then 2 else 1) <=
   25*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
  have vert:(∑s∈p.S 0,(s.m 0:ℝ))<=5:=by
   have h:(∑s∈p.S 0,s.m 0)<=5:=by
    have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
    unfold firstCap at u;split_ifs at u<;>omega
   exact_mod_cast h
  let c:ℕ:=if d<=1 then 10 else if d=2 then 7 else if d=3 then 2 else 1
  have root (i:Fin 4):5*(∑j∈Finset.range B,wij 1 j*p.root m (f.θ i) j)+c<=25*f.F i:=by
   by_cases active:p.zJq.Nonempty
   ·obtain ⟨s,_,_,bound⟩:=p.qli f 1 i active
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left bound (show (0:ℝ)<=5 by norm_num)) c)
    simpa only [c,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one] using f.uBUx s a ha t dd sm i
   have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨s,hs⟩
    exact active ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
   rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
   have cc:(c:ℝ)<=10:=by exact_mod_cast (show c<=10 by unfold c;split_ifs<;>omega)
   linarith [f.uBCX a ha t i]
  have h:=(p.qg0 f 1 p.FUq)
  rw[p.qkC f 1 (by decide),<-Finset.sum_mul] at h
  have v:=mul_le_mul_of_nonneg_right vert f.zero
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
  rw[<-Finset.mul_sum,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul] at q
  have y:5*(∑j∈Finset.range B,wij 1 j*p.E j) +4*c<=
    25*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
   rw[f.many]
   unfold Factors.F at q
   simp only[Nat.cast_ofNat] at q
   split_ifs at h<;>linarith [f.zero]
  unfold E at y
  exact_mod_cast y
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Curve
variable {g:Curve L} {B:ℕ} (a:Core g 4)
include a in
theorem uDa4:
  ∃q:L[X],q≠0/\q.natDegree<=(if g.a.eval 0=0 then 4 else 5)/\
   ∀s:g.Sect B,s.P.eval 0=0->(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:OrdinaryOrder (corrected g.f g.h) 5:=by
  intro i j ij
  rw[corrected,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=>simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=upL _ _ t
 have n:=uxE _ _ _ t (uBO4 a.pf a.ph a.ex) h
 refine ⟨_,n,?_,fun s v=>uAB7 s v (a.first s v) h⟩
 have cap:=uzK _ _ _ h
 split_ifs with ha
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j lj
  by_cases v:5< j
  ·exact coeff_eq_zero_of_natDegree_lt (cap.trans_lt v)
  have u:j=5:=by omega
  subst j
  have d:(X:L[X])^5*(corrected g.f g.h).coeff 5=(X:L[X])^5*w.coeff 5:=by
   simpa only [blow_coeff,<-C_pow,coeff_C_mul] using congrArg (fun T:BiPoly L=>T.coeff 5) h
  have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) d
  rw[coeff_map]
  change (w.coeff 5).eval 0=0
  rw[<-e,corrected,coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,eval_X,
   zero_mul,zero_add]
  simpa [Curve.h] using ha
 exact cap
include a in
theorem uDa6 (S:Finset (g.Sect B)) (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S):
  (∑s∈S,(s.m 1+1))<=(if g.a.eval 0=0 then 4 else 5):=by
  obtain ⟨q,qn,hq,dvd⟩:=uDa4 (B:=B) a
  have one (s t:g.Sect B) (hs:s∈S) (ht:t∈S) (ne:s≠t):
    s.P.coeff 1≠t.P.coeff 1:=by
   intro eq
   apply ne
   apply inj hs ht
   simp[Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s hs,z t ht,eq]
  have pd:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
   apply Finset.prod_dvd_of_coprime _ (fun s hs=>dvd s (z s hs))
   intro i hi j hj ne
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (one i j hi hj ne)))).pow
  have cap:=(natDegree_le_of_dvd pd qn).trans hq
  rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using cap
end Curve
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Forest
open ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove
def zDu (small plan:Bool) (j:ℕ):ℕ:=
 let t:=tStep true 2 (4+j)
 let r:=rRate 2 (4+j)
 fee (zC9 small plan) 6 3
  (if plan then 21+6*(4+j)+t else 20+8*(4+j)) t r
def zCH (j:ℕ):ℕ:=if 4<= j then 4405 else if 3<= j then 3765 else if 2<= j then 1845 else 0
theorem uCSX (small:Bool) (j:ℕ) (h:j<=4):
  29*zDu small false j+21*zDu small true j+zCH j <=
   (if small then 5457 else 4645)*(j+1)+3840*j^2:=by
  cases small<;>interval_cases j<;>decide +kernel
theorem uCCl (small:Bool):
  29*fee 0 0 0 (zC9 small false) 6 3+21*fee 0 0 0 (zC9 small true) 6 3=(if small then 117000 else 120770):=by cases small<;> decide +kernel
variable (p:Forest g B) (f:Factors g m)
theorem uCSY (a:g.Core 4) (S:Finset (g.Sect B))
  (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S):
  29*(∑s∈S,zDu (wjb g) false (s.m 1))+21*(∑s∈S,zDu (wjb g) true (s.m 1))+
   (∑s∈S,zCH (s.m 1))<=(if wjb g then 5457*4 else 4645*5)+
    3840*∑s∈S,(s.m 1)^2:=by
  have slope:=uDa6 a S z inj
  have loc (s:g.Sect B) (h:s∈S):=
   uCSX (wjb g) (s.m 1) ((s.conc 1 (by decide)).trans (by simpa using (a.first s (z s h)).le))
  have v:=Finset.sum_le_sum loc
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at v
  unfold wjb at v ⊢
  split_ifs at slope v ⊢<;>simp_all only [decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]<;>omega
private theorem uAeS {hd₀ hd₁ t₀ t₁ s E v r u:ℕ} {P:Bool}
  (h:29*hd₀+21*hd₁=(if P then 117000 else 120770))
  (b:29*t₀+21*t₁+s<=(if P then 5457*4 else 4645*5)+3840*v)
  (k:E<=5*r)
  (extra:P=true\/(P=false/\(u=101\/E+8<=5*r\/(E+5<=5*r/\1845<= s)\/(E+2<=5*r/\3765<= s)\/(E+1<=5*r/\4405<= s)))):
  29*(hd₀+t₀)+21*(hd₁+t₁)+640*E<=50*(1755+64*16+u)+3840*v+3200*r:=by cases P<;>norm_num at *<;>omega
include p f in
theorem uCGN [Infinite L] (a:g.Core 4) (off:Bool)
  (on:off=false-> g.a.eval 0≠0->∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5)
  (S:Finset (g.Sect B)) (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S)
  (cover:∀s:g.Sect B,s.P.eval 0=0->2<= s.m 1->∃r∈S,r.key 1=s.key 1):
  29*(fee 0 0 0 (zC9 (wjb g) false) 6 3+∑s∈S,zDu (wjb g) false (s.m 1))+
  21*(fee 0 0 0 (zC9 (wjb g) true) 6 3+∑s∈S,zDu (wjb g) true (s.m 1))+
  640*(∑j∈Finset.range B,wij 1 j*∑s∈p.S j,(s.m j)^2) <=
   50*(1755+64*16+(if off then 101 else 0))+
   3840*(∑s∈S,(s.m 1)^2)+3200*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
  have h:=uCSY a S z inj
  have head:=uCCl (wjb g)
  have base:=p.Xh0 f
  apply uAeS head h base
  by_cases ha:g.a.eval 0=0
  ·exact Or.inl (by simp[wjb,ha])
  rw[show wjb g=false by simp[wjb,ha]]
  refine Or.inr ⟨rfl,?_⟩
  by_cases active:off=false
  case neg=>exact Or.inl (by cases off<;>first | contradiction | rfl)
  have save (s:g.Sect B) (v:s.P.eval 0=0) (k:2<= s.m 1):
    zCH (s.m 1) <= ∑r∈S,zCH (r.m 1):=by
   obtain ⟨r,hr,q⟩:=cover s v k
   rw[<-r.same_m s q]
   exact Finset.single_le_sum (f:=fun r:g.Sect B=>zCH (r.m 1)) (fun _ _=>Nat.zero_le _) hr
  by_cases c₁:∀s:g.Sect B,s.P.eval 0=0-> s.m 1<=1
  ·have k:=p.qAm f a ha (on active ha) (by decide:1<=4) c₁
   exact Or.inr (Or.inl (by norm_num at k;omega))
  push_neg at c₁
  obtain ⟨s,v,l⟩:=c₁
  have gain:=save s v l
  rw[zCH] at gain
  by_cases c₂:∀s:g.Sect B,s.P.eval 0=0-> s.m 1<=2
  ·have k:=p.qAm f a ha (on active ha) (by decide:2<=4) c₂
   exact Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at gain<;>omega⟩))
  push_neg at c₂
  obtain ⟨r,rv,rk⟩:=c₂
  have extra:=save r rv (by omega)
  rw[zCH] at extra
  by_cases c₃:∀s:g.Sect B,s.P.eval 0=0-> s.m 1<=3
  ·have k:=p.qAm f a ha (on active ha) (by decide:3<=4) c₃
   exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at extra<;>omega⟩)))
  push_neg at c₃
  obtain ⟨b,bv,bk⟩:=c₃
  have last:=save b bv (by omega)
  rw[zCH,ite_eq_left (show 4<= b.m 1 from bk)] at last
  have max₄ (s:g.Sect B) (v:s.P.eval 0=0):s.m 1<=4:=by
   simpa using ((s.conc 1 (by decide)).trans (by simpa using (a.first s v).le:s.m (1-1)<=4))
  have k:=p.qAm f a ha (on active ha) (le_refl 4) max₄
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num at k;omega,last⟩)))
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority:=high) "X" =>Polynomial.X
variable {v:Curve K} {cap:ℕ}
open ucn ucD
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open ucD.Jet49.Curve.Forest
variable {m:Measure K} (F:Factors v m)
theorem zJ9:
  w.wnO 1=3840*(∑s∈w.whb 1,(s.m 1)^2):=by
 simp only[wnO,budget,Finset.mul_sum,show wij 1 1=6 by decide]
 apply Finset.sum_congr rfl
 intros;ring
theorem cohort (s:v.Sect cap) (hs:s∈w.whb 0) (hn:n=3):
  w.whb 1=w.p.uwh s:=by
 obtain ⟨ft,fit,_,_⟩:=w.zcu s hs
 have z:w.added 1=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨t,ht⟩
  have:=(w.zero 1 t ht).2.2;omega
 ext t
 simp[whb,all,z,uwh,Curve.Layer.children,Curve.Sect.key0,whM,ft,fit]
end Stands
end Grove
end uco
end
end
section
set_option maxHeartbeats 160000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority:=high) "X" =>Polynomial.X
variable {v:Curve K} {cap:ℕ}
open ucn ucD
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open ucD.Jet49.Curve.Forest
variable {m:Measure K} (F:Factors v m)
include F in
theorem triple [Infinite K] (s:v.Sect cap) (hs:s∈w.whb 0) (hn:n=3):
  w.wvw:=by
 subst n
 obtain ⟨ft,fit,eq,_⟩:=w.zcu s hs
 subst grid
 have mem:s∈w.p.S 0:=by
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hs).1 with u|u
  ·exact u
  have:=(w.zero 0 s u).2.2;omega
 have q:=zgI w.u s (Finset.mem_filter.mp hs).2 eq
 have core:=(w.u.2.2.2 rfl).1
 have b:=w.p.uAsQ F s q mem fit core.pf core.ph
 rw[<-w.cohort s hs rfl] at b
 have sc:w.whe 1<=3200*(∑s∈w.whb 1,(s.m 1)^2):=by
  rw[whe,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨ta,tk⟩:=Finset.mem_filter.mp ht
  exact w.second t ta tk (wjz w.u t tk)
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have k:w.whe 0=50*2459:=by rw[fst0];generalize wjb v=b;cases b<;>decide +kernel
 clear fst0
 rw[wvw,gross,w.zJ9,show bounty true 3 off=1755 by rfl]
 omega
end Stands
end Grove
end uco
end
end
section
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority:=high) "X" =>Polynomial.X
variable {v:Curve K} {cap:ℕ}
open ucn ucD
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open ucD.Jet49.Curve.Forest
variable {m:Measure K} (F:Factors v m)
theorem xcO (small:Bool) (j:ℕ) (h:j<=2):
  29*cfee small false true 2 1 2 (2+j)+21*cfee small true true 2 1 2 (2+j)<=
    9102*(j+1)+3840*j^2:=by
 cases small<;>interval_cases j<;>decide +kernel
theorem uB7Y (s:v.Sect cap) (hs:s∈w.whb 0) (hn:n=2)
  (b:w.gross<=3200*(resultant v.f v.h 5 4).rootMultiplicity 0):
  w.wvw:=by
 subst n
 obtain ⟨ft,fit,eq,_⟩:=w.zcu s hs
 subst grid
 have z:∀t∈w.whb 1,t.P.eval 0=0:=by
  intro t ht
  simpa [whM] using (Finset.mem_filter.mp ht).2
 have inj:Set.InjOn (fun t:v.Sect cap=>t.key 1) ↑(w.whb 1):=by
  intro t ht r hr
  exact w.unique _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hr).1
 have slope:=Curve.uBNy (w.u.2.2.2 rfl).1 (w.whb 1) z inj
 have pc:w.whe 1<= 9102*(∑t∈w.whb 1,(t.m 1+1))+
    3840*(∑t∈w.whb 1,(t.m 1)^2):=by
  simp only[whe,Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have tk:=(Finset.mem_filter.mp ht).2
  have e:=wjz w.u t tk
  unfold mix cost
  rw[tk,e,<-t.step 1,e]
  apply xcO
  exact (t.conc 1 (by decide)).trans (by simpa using ((w.u.2.2.2 rfl).1.first t (z t ht)).le)
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have k:w.whe 0=41850:=by rw[fst0];generalize wjb v=b;cases b<;>decide +kernel
 clear fst0
 rw[wvw,w.zJ9,show bounty true 2 off=1316 by rfl]
 omega
include F in
theorem xfW [Infinite K] (s:v.Sect cap) (hs:s∈w.whb 0) (hn:n=4):
  w.wvw:=by
 subst n
 obtain ⟨ft,fit,eq,_⟩:=w.zcu s hs
 subst grid
 have z:∀t∈w.whb 1,t.P.eval 0=0:=by
  intro t ht
  simpa [whM] using (Finset.mem_filter.mp ht).2
 have inj:Set.InjOn (fun t:v.Sect cap=>t.key 1) ↑(w.whb 1):=by
  intro t ht r hr
  exact w.unique _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hr).1
 have cv:∀t:v.Sect cap,t.P.eval 0=0->2<= t.m 1->∃r∈w.whb 1,r.key 1=t.key 1:=by
  intro t ht u
  obtain ⟨r,hr,k⟩:=(w.p.row 1).cover t (by omega)
  exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hr,by simp[whM,zju k,ht]⟩,k⟩
 have c:=w.u.2.2.2 rfl
 have b:=w.p.uCGN F c.1 off (c.2.2 rfl) (w.whb 1) z inj cv
 have pc:w.whe 1=29*(∑s∈w.whb 1,zDu (wjb v) false (s.m 1))+
    21*(∑s∈w.whb 1,zDu (wjb v) true (s.m 1)):=by
  simp only[whe,Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have tk:=(Finset.mem_filter.mp ht).2
  have e:=wjz w.u t tk
  unfold mix cost
  rw[tk,e,<-t.step 1,e]
  rfl
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have k:w.whe 0=29*fee 0 0 0 (zC9 (wjb v) false) 6 3+21*fee 0 0 0 (zC9 (wjb v) true) 6 3:=by rw[fst0];rfl
 rw[wvw,gross,w.zJ9,pc,k,fst1,show bounty true 4 off=1755+(if off then 101 else 0)
   by cases off<;> rfl]
 omega
end Stands
end Grove
end uco
end
end
section
set_option maxHeartbeats 181000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" =>eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority:=high) "X" =>Polynomial.X
variable {v:Curve K} {cap:ℕ}
open ucn ucD
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open ucD.Jet49.Curve.Forest
variable {m:Measure K} (F:Factors v m)
include F in
theorem xwc [Infinite K]:w.wvw:=by
 have b:w.gross<=3200*(resultant v.f v.h 5 4).rootMultiplicity 0:=by
  have:=w.p.Xh0 F
  unfold gross
  omega
 by_cases z:(w.whb 0).Nonempty
 ·obtain ⟨s,hs⟩:=z
  by_cases three:n=3
  ·exact w.triple F s hs three
  by_cases four:n=4
  ·exact w.xfW F s hs four
  by_cases two:n=2
  ·exact w.uB7Y s hs two b
  exact w.plain b s hs three four two
 obtain ⟨x,y⟩:=w.noHit (Finset.not_nonempty_iff_eq_empty.mp z)
 unfold wvw
 omega
end Stands
include N in
theorem Scene.load [Infinite K] (a:Scene v cap h f) (grid:Bool) (n:ℕ) (off:Bool)
  (S:Finset (v.Sect cap)) (u:Scene.inputs v grid n off):Rack.contract a grid n off d S:=by
 obtain ⟨m,mz⟩:=uqR K
 obtain ⟨F⟩:=uAE7 v m mz u.1 u.2.2.1
 obtain ⟨w,_,cover⟩:=Stands.selects (v.plant cap u.2.1) u S
 refine ⟨w.rack a,?_,w.built N a S cover⟩
 have x:=w.xwc F
 have y:=w.compare a
 unfold Stands.wvw at x
 omega
end Grove
end uco
end
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxSceneLoad51
end
section
section UnitBlockDarbouxPushInf51
section
section
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
theorem wlv {R:Type} [Field R] (p:R[X]) (n:ℕ) (u v:R) (vn:v≠0)
  (pn:p.natDegree<= n):form p n u v=v^n*p.eval (u/v):=by
 rw[eval_eq_sum_range' (by exact Nat.lt_succ_of_le pn),Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 have le:i<= n:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 rw[div_pow,show v^n=v^(n-i)*v^i by rw[<-pow_add,Nat.sub_add_cancel le]]
 field_simp
theorem wtf {R:Type} [CommRing R] (p:R[X]) (n:ℕ) (u:R)
  (pn:p.natDegree<= n):form p n u 1=p.eval u:=by
 rw[eval_eq_sum_range' (Nat.lt_succ_of_le pn)]
 simp[form]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
def chart (w t:ℕ) (g:L[X][X]):Option L-> L[X][X]
 | some x=>g.map (shifted x)
 | none=>infinityChart w t g
def uni (t:ℕ) (p:L[X]):Option L-> L[X]
 | some x=>taylor x p
 | none=>reflect t p
def up (w:ℕ) (P Q:I-> L[X]) (x:Option L) (i:I):=uni (w+(Q i).natDegree) (P i) x
def dn (Q:I-> L[X]) (x:Option L) (i:I):=uni (Q i).natDegree (Q i) x
def we4 (w G d:ℕ) (g:L[X][X]) (P Q:I-> L[X]) (x:Option L) (i:I):=
  (form (chart w G g x) d (up w P Q x i) (dn Q x i)).rootMultiplicity 0
structure Sheet (w G J d e:ℕ) (g B:L[X][X]) (P Q:I-> L[X]):Prop where
  gd:g.natDegree<= d
  lead:d*w<= G\/e*w<= J
  gn:g≠0
  bd:B.natDegree<= e
  gc:WeightedCap w G g
  bc:WeightedCap w J B
  reach:(∃j:ℕ,g.coeff j≠0/\(g.coeff j).natDegree+j*w=G)\/(∃j:ℕ,B.coeff j≠0/\(B.coeff j).natDegree+j*w=J)
  rn:resultant g B d e≠0
  prim:∀x:L,g.map (evalRingHom x)≠0\/B.map (evalRingHom x)≠0
  qn:∀i,Q i≠0
  pq:∀i,∀x:L,(P i).eval x≠0\/(Q i).eval x≠0
  pd:∀i,(P i).natDegree<= w+(Q i).natDegree
  fn:∀i,form g d (P i) (Q i)≠0
  sep:∀i j,i≠j-> P i*Q j-Q i*P j≠0
noncomputable def places (V:Finset L):=insert none (V.image some)
end
section
omit [CharP L 2] in
private theorem jt6 {I:Type*} (s:Finset I) (W:ℕ) (f:I-> L[X]):
  reflect W (∑ i∈s,f i)=∑ i∈s,reflect W (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp only[Finset.sum_empty,reflect_zero]
 | @insert a s h ih=>
  rw[Finset.sum_insert h,reflect_add,ih,Finset.sum_insert h]
omit [CharP L 2] in
private theorem xbu (p:L[X]) (w n:ℕ) (hp:p.natDegree<= w):
  reflect (n*w) (p^n)=(reflect w p)^n:=by
 induction n with
 | zero=>simp[reflect_C]
 | succ n ih=>
  rw[Nat.succ_mul,pow_succ,reflect_mul _ _ (natDegree_pow_le_of_le _ hp) hp,ih,pow_succ]
variable {w G d:ℕ} {g:L[X][X]} {p q:L[X]}
omit [CharP L 2] in
theorem wxh (cap:WeightedCap w G g) (pd:p.natDegree<= w+q.natDegree):
  (form g d p q).natDegree<= G+d*q.natDegree:=by
  unfold form
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have le:i<= d:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases e:g.coeff i=0
  ·simp[e]
  have b:=cap i e
  have u:=natDegree_mul_le (p:=g.coeff i) (q:=p^i)
  have v:=natDegree_mul_le (p:=g.coeff i*p^i) (q:=q^(d-i))
  rw[natDegree_pow] at u v
  rw[Nat.sub_mul] at v
  have c:=Nat.mul_le_mul_right q.natDegree le
  have a:=Nat.mul_le_mul_left i pd
  rw[mul_add] at a
  omega
omit [CharP L 2] in
theorem xxc (d:ℕ) (cap:WeightedCap w G g) (pd:p.natDegree<= w+q.natDegree):
  form (infinityChart w G g) d (reflect (w+q.natDegree) p) (reflect q.natDegree q)=
    reflect (G+d*q.natDegree) (form g d p q):=by
  rw[form,form,jt6]
  apply Finset.sum_congr rfl
  intro i hi
  rw[usI]
  by_cases e:g.coeff i=0
  ·simp[e,reflect_zero]
  have b:=cap i e
  have le:i<= d:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have c:=Nat.mul_le_mul_right q.natDegree le
  have balance:G+d*q.natDegree=(G-i*w)+i*(w+q.natDegree)+(d-i)*q.natDegree:=by
   rw[mul_add,Nat.sub_mul]
   omega
  have a:(g.coeff i).natDegree<= G-i*w:=by omega
  have z:=(natDegree_mul_le (p:=g.coeff i) (q:=p^i)).trans
    (Nat.add_le_add a (natDegree_pow_le_of_le i pd))
  rw[balance,reflect_mul _ _ z (natDegree_pow_le_of_le _ le_rfl),
    reflect_mul _ _ a (natDegree_pow_le_of_le _ pd),xbu _ _ _ pd,xbu _ _ _ le_rfl]
omit [CharP L 2] in
theorem wgJ (d:ℕ) (cap:WeightedCap w G g) (pd:p.natDegree<= w+q.natDegree) (x:Option L):
  form (chart w G g x) d (uni (w+q.natDegree) p x) (uni q.natDegree q x)=
    uni (G+d*q.natDegree) (form g d p q) x:=by
  cases x with
  | some x=>exact (form_map (shifted x) g d p q).symm
  | none=>exact xxc d cap pd
end
section
omit [CharP L 2] in
theorem wjY {p:L[X]} (pn:p≠0) (t:ℕ) (x:Option L):uni t p x≠0:=by
  cases x
  ·exact mt reflect_eq_zero_iff.mp pn
  ·exact mt (taylor_eq_zero _ _).mp pn
theorem wsW {p:L[X]} (pn:p≠0) (t:ℕ) (x:L):
  rootMultiplicity 0 (uni t p (some x))=rootMultiplicity x p:=by
  have e (m:ℕ):m<= rootMultiplicity 0 (uni t p (some x))↔m<= rootMultiplicity x p:=by
   rw[le_rootMultiplicity_iff (wjY pn _ _),le_rootMultiplicity_iff pn,C_0,sub_zero]
   exact uqU _ _ _
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
omit [CharP L 2] in
theorem qtO (V:Finset L) (f:Option L->ℕ):
  (∑x∈places V,f x)=f none+∑x∈V,f (some x):=by
  rw[places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L-> Option L) from fun _ _ h=>Option.some.inj h).injOn]
omit [CharP L 2] in
theorem zJn [IsAlgClosed L] (V:Finset L) (p:L[X]) (inc:p.roots.toFinset⊆V):
  (∑x∈V,rootMultiplicity x p)=p.natDegree:=by
  simp_rw[<-count_roots]
  rw[<-Finset.sum_subset inc]
  ·rw[Multiset.toFinset_sum_count_eq,(IsAlgClosed.splits p).natDegree_eq_card_roots]
  ·intro x _ hx
   exact Multiset.count_eq_zero.mpr (fun hm=>hx (Multiset.mem_toFinset.mpr hm))
theorem qWG [IsAlgClosed L] (V:Finset L) {p:L[X]} {t:ℕ} (pn:p≠0)
  (pd:p.natDegree<= t) (inc:p.roots.toFinset⊆V):
  (∑x∈places V,rootMultiplicity 0 (uni t p x))=t:=by
  rw[qtO,uni,uuo _ _ pn pd]
  simp_rw[wsW pn]
  rw[zJn V p inc,Nat.sub_add_cancel pd]
theorem zHh [IsAlgClosed L] (V:Finset L) {p:L[X]} {t:ℕ} (pn:p≠0)
  (pd:p.natDegree<= t):(∑x∈places V,rootMultiplicity 0 (uni t p x))<= t:=by
  apply le_trans _ (qWG (V∪p.roots.toFinset) pn pd Finset.subset_union_right).le
  apply Finset.sum_le_sum_of_subset
  exact Finset.insert_subset_insert _ (Finset.image_mono _ Finset.subset_union_left)
end
section
omit [CharP L 2] in
theorem wry (g:L[X][X]) (w G:ℕ) (x:Option L) (i:ℕ):
  (chart w G g x).coeff i=uni (G-i*w) (g.coeff i) x:=by
  cases x
  ·exact usI _ _ _ _
  ·rw[chart,coeff_map];rfl
omit [CharP L 2] in
theorem wkL {g:L[X][X]} (gn:g≠0) (w G:ℕ) (x:Option L):
  chart w G g x≠0/\(chart w G g x).natDegree=g.natDegree:=by
  have e:(chart w G g x).coeff g.natDegree≠0:=by
   rw[wry];exact wjY (leadingCoeff_ne_zero.mpr gn) _ _
  refine ⟨fun h=>e (by rw[h,coeff_zero]),le_antisymm ?_ (le_natDegree_of_ne_zero e)⟩
  cases x
  ·exact uuZ _ _ _
  ·exact natDegree_map_le
omit [CharP L 2] in
theorem zwy {p:L[X]} (pn:p≠0):(reflect p.natDegree p).eval 0≠0:=by
  rw[<-coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr pn
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:Sheet w G J d e g B P Q)
include h
omit [CharP L 2] in
theorem zAb (x:Option L):
  (chart w G g x).map (evalRingHom 0)≠0\/(chart w J B x).map (evalRingHom 0)≠0:=by
  cases x with
  | some x=>
   have t (g:L[X][X]) (G:ℕ):
     (chart w G g (some x)).map (evalRingHom 0)=g.map (evalRingHom x):=by
    apply Polynomial.ext
    intro j
    rw[coeff_map,coeff_map,wry,uni,coe_evalRingHom,coe_evalRingHom,taylor_eval,zero_add]
   rw[t,t]
   exact h.prim x
  | none=>
   have cap {p:L[X][X]} {t:ℕ} (a:∃j:ℕ,p.coeff j≠0/\(p.coeff j).natDegree+j*w=t):
     (chart w t p none).map (evalRingHom 0)≠0:=by
    obtain ⟨j,n,e⟩:=a
    intro z
    have a:=congrArg (·.coeff j) z
    rw[coeff_map,wry,uni,coe_evalRingHom,coeff_zero,show t-j*w=(p.coeff j).natDegree by omega] at a
    exact zwy n a
   exact h.reach.imp cap cap
omit [CharP L 2] in
theorem wmf (x:Option L) (i:I):
  (up w P Q x i).eval 0≠0\/(dn Q x i).eval 0≠0:=by
  cases x with
  | none=>exact Or.inr (zwy (h.qn i))
  | some x=>
   rw[up,dn,uni,uni,taylor_eval,taylor_eval,zero_add]
   exact h.pq i x
end Sheet
end
section
variable {p q r s:L[X]} {w:ℕ}
omit [CharP L 2] in
theorem xhM (pd:p.natDegree<= w+q.natDegree) (rd:r.natDegree<= w+s.natDegree):
  (p*s-q*r).natDegree<= w+q.natDegree+s.natDegree:=by
  have a:=natDegree_mul_le (p:=p) (q:=s)
  have b:=natDegree_mul_le (p:=q) (q:=r)
  exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
omit [CharP L 2] in
theorem uAsj (pd:p.natDegree<= w+q.natDegree) (rd:r.natDegree<= w+s.natDegree) (x:Option L):
  uni (w+q.natDegree) p x*uni s.natDegree s x-uni q.natDegree q x*uni (w+s.natDegree) r x=
    uni (w+q.natDegree+s.natDegree) (p*s-q*r) x:=by
  cases x with
  | some x=>simp only[uni,map_sub,taylor_mul]
  | none=>
   rw[uni,uni,uni,uni,uni,reflect_sub,reflect_mul _ _ pd le_rfl]
   rw[show w+q.natDegree+s.natDegree=q.natDegree+(w+s.natDegree) by omega,
     reflect_mul _ _ le_rfl rd]
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:Sheet w G J d e g B P Q)
open ukp
omit [CharP L 2] in
theorem zYe {p:L[X][X]} (a:WeightedCap w G p):wdegBi w p<= G:=by
  unfold wdegBi
  exact Finset.sup_le fun i hi=>a i (mem_support_iff.mp hi)
include h
omit [CharP L 2] in
theorem lower:d*e*w<=e*G+d*J:=by
  rcases h.lead with l|l
  ·have u:=Nat.mul_le_mul_right e l
   rw[show d*w*e=d*e*w by ring,mul_comm G e] at u
   omega
  have u:=Nat.mul_le_mul_left d l
  rw[<-mul_assoc] at u
  omega
omit [CharP L 2] in
theorem balance:G*e+J*d=(e*G+d*J-d*e*w)+w*(d*e):=by
  rw[show w*(d*e)=d*e*w by ring,Nat.sub_add_cancel h.lower]
  ring
omit [CharP L 2] in
theorem xjL:(resultant g B d e).natDegree<= e*G+d*J-d*e*w:=
  urX _ _ _ _ _ g B (zYe h.gc) (zYe h.bc) h.gd h.bd
omit [CharP L 2] in
theorem qgI (x:Option L):resultant (chart w G g x) (chart w J B x) d e=
   uni (e*G+d*J-d*e*w) (resultant g B d e) x:=by
  cases x with
  | some x=>rw[chart,chart,resultant_map_map];rfl
  | none=>exact uAUR _ _ _ _ _ _ _ _ h.gc h.bc h.xjL h.balance
end Sheet
end
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [IsAlgClosed L]
include h
theorem uDg9 (V:Finset L):
  (∑x∈places V,(resultant (chart w G g x) (chart w J B x) d e).rootMultiplicity 0)
   <= e*G+d*J-d*e*w:=by
  simp_rw[h.qgI]
  exact zHh V h.rn h.xjL
theorem xnH (V:Finset L) (i:I)
  (inc:(form g d (P i) (Q i)).roots.toFinset⊆V):
  (∑x∈places V,we4 w G d g P Q x i)=G+d*(Q i).natDegree:=by
  simp_rw[we4,up,dn,wgJ d h.gc (h.pd i)]
  exact qWG V (h.fn i) (wxh h.gc (h.pd i)) inc
theorem sum_pair (V:Finset L) {i j:I} (n:i≠j):
  (∑x∈places V,(up w P Q x i*dn Q x j-dn Q x i*up w P Q x j).rootMultiplicity 0)
   <= w+(Q i).natDegree+(Q j).natDegree:=by
  simp_rw[up,dn,uAsj (h.pd i) (h.pd j)]
  exact zHh V (h.sep i j n) (xhM (h.pd i) (h.pd j))
omit [CharP L 2] [IsAlgClosed L] in
theorem jpa (x:Option L) {i j:I} (n:i≠j):
  up w P Q x i*dn Q x j-dn Q x i*up w P Q x j≠0:=by
  rw[up,dn,dn,up,uAsj (h.pd i) (h.pd j)]
  exact wjY (h.sep i j n) _ _
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>Ext L
local notation "ι" =>emb L
variable {I:Type}
def ziu (g B:L[X][X]) (d e:ℕ) (P Q:I-> L[X]) (a k:I->ℕ):Prop:=
 ∀i:I,∃ B':L[X][X],B'.natDegree<= e/\g∣B'-B/\(g.natDegree< d->B'.coeff e=B.coeff e)/\
  ∀j:I,(P i*Q j-Q i*P j).eval 0=0->
   X^(2*a j+k j)∣form B' e (P j) (Q j)
def kernel (P Q:I-> L[X]) (M:I->ℕ) (i j:I):ℝ:=
 if P i*Q j-Q i*P j=0 then (min (M i) (M j):ℕ)
 else (min (min (M i) (M j)) ((P i*Q j-Q i*P j).rootMultiplicity 0):ℕ)
structure Inputs (g B:L[X][X]) (d e:ℕ) (P Q:I-> L[X]) (a k M:I->ℕ):Prop where
 gd:g.natDegree<= d
 gn:g≠0
 bd:B.natDegree<= e
 rn:resultant g B d e≠0
 prim:g.map (evalRingHom 0)≠0\/B.map (evalRingHom 0)≠0
 qn: ∀i,Q i≠0
 pq: ∀i,(P i).eval 0≠0\/(Q i).eval 0≠0
 fn: ∀i,form g d (P i) (Q i)≠0
 eq: ∀i,a i=(form g d (P i) (Q i)).rootMultiplicity 0
 cap: ∀i,2*a i+k i<=M i
 charge:ziu g B d e P Q a k
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
def capM (w G d:ℕ) (g:L[X][X]) (P Q:I-> L[X]) (k:Option L-> I->ℕ) (x:Option L) (i:I):=
  2*we4 w G d g P Q x i+k x i
def depth (w G d:ℕ) (g:L[X][X]) (P Q:I-> L[X]) (k:Option L-> I->ℕ) (x:Option L):=
  kernel (up w P Q x) (dn Q x) (capM w G d g P Q k x)
def covers (w G d:ℕ) (g:L[X][X]) (P Q:I-> L[X]) [Fintype I]
  (k:Option L-> I->ℕ) (x:Option L) (b:ℝ):Prop:=
  Cover (depth w G d g P Q k x) (fun i=>(k x i:ℝ)) b
def fixes (w G J d e:ℕ) (g B:L[X][X]) (P Q:I-> L[X])
  (k:Option L-> I->ℕ) (x:Option L):Prop:=
  ziu (chart w G g x) (chart w J B x) d e (up w P Q x) (dn Q x)
    (we4 w G d g P Q x) (k x)
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:Sheet w G J d e g B P Q)
variable {k:Option L-> I->ℕ}
include h in
omit [CharP L 2] in
theorem inputs (x:Option L) (c:fixes w G J d e g B P Q k x):
  Inputs (chart w G g x) (chart w J B x) d e (up w P Q x) (dn Q x)
   (we4 w G d g P Q x) (k x) (capM w G d g P Q k x):=by
  have n:=wkL h.gn w G x
  refine ⟨n.2.trans_le h.gd,n.1,?_,?_,h.zAb x,fun i=>wjY (h.qn i) _ _,h.wmf x,
   ?_,fun _=>rfl,fun _=>le_rfl,c⟩
  ·by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans h.bd
    ·exact natDegree_map_le.trans h.bd
   exact (wkL bn w J x).2.trans_le h.bd
  ·rw[h.qgI]
   exact wjY h.rn _ _
  intro i
  rw[up,dn,wgJ d h.gc (h.pd i)]
  exact wjY (h.fn i) _ _
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 600000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD FifthJet
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("p")" =>eval₂RingHom φ p
noncomputable def zDM (P Q:L[X]):=
 hasseDeriv 2 P*Q^2 -
 hasseDeriv 1 P*hasseDeriv 1 Q*Q +
 P*(hasseDeriv 1 Q)^2-P*hasseDeriv 2 Q*Q
variable {dL:Hasse (FractionRing L[X])}
theorem uDFs (N:Native (F:=L) dL) (P Q:L[X]) (qn:Q≠0):
  φ (zDM P Q)=(φ Q)^3*dL.d2 (φ P/φ Q):=by
 let y:=φ P/φ Q
 have n:φ Q≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
  (mem_nonZeroDivisors_of_ne_zero qn)
 have e:y*φ Q=φ P:=div_mul_cancel₀ _ n
 have a:=dL.m1 y (φ Q)
 have b:=dL.m2 y (φ Q)
 rw[e] at a b
 rw[zDM,map_sub,map_add,map_sub]
 change _=_*dL.d2 y
 simp only[map_mul,map_pow,<-N.map1,<-N.map2,a,b]
 rw[<-e]
 ring
theorem uBDb (P Q:L[X]) (nz:zDM P Q≠0):
  (zDM P Q).natDegree+2<= P.natDegree+2*Q.natDegree:=by
 let D:=P.natDegree+2*Q.natDegree
 have two:2<= D:=by
  by_contra! h
  have q:Q.natDegree=0:=by unfold D at h;omega
  have p:P.natDegree<2:=by unfold D at h;omega
  apply nz
  simp only[zDM,hasseDeriv_eq_zero_of_lt_natDegree P 2 p,
   hasseDeriv_eq_zero_of_lt_natDegree Q 1 (by omega),
   hasseDeriv_eq_zero_of_lt_natDegree Q 2 (by omega)]<;>simp
 have l (P Q R:L[X]) (a b c:ℕ)
   (de:P.natDegree+Q.natDegree+R.natDegree=D) (su:a+b+c=2):
   (hasseDeriv a P*hasseDeriv b Q*hasseDeriv c R).natDegree<= D-2:=by
  by_cases h:P.natDegree< a
  ·simp[hasseDeriv_eq_zero_of_lt_natDegree P a h]
  by_cases k:Q.natDegree< b
  ·simp[hasseDeriv_eq_zero_of_lt_natDegree Q b k]
  by_cases j:R.natDegree< c
  ·simp[hasseDeriv_eq_zero_of_lt_natDegree R c j]
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_hasseDeriv_le P a) (natDegree_hasseDeriv_le Q b))) (natDegree_hasseDeriv_le R c)).trans
  omega
 have e:P.natDegree+Q.natDegree+Q.natDegree=D:=by unfold D;omega
 have p:=l P Q Q 2 0 0 e rfl
 have q:=l P Q Q 1 1 0 e rfl
 have r:=l P Q Q 0 1 1 e rfl
 have s:=l P Q Q 0 2 0 e rfl
 simp only[hasseDeriv_zero'] at p q r s
 have h:(zDM P Q).natDegree<=D-2:=by
  unfold zDM
  rw[sq,sq,<-mul_assoc (hasseDeriv 2 P),<-mul_assoc P (hasseDeriv 1 Q)]
  exact (natDegree_sub_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le p q)) r)) s)
 unfold D at *
 omega
theorem zxZ (f:L[X][X]) (p q:L[X]) {n:ℕ} (qn:q≠0) (fd:f.natDegree<= n):
  φ (form f n p q)=(φ q)^n*V(φ p/φ q) f:=by
 have n0:φ q≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
  (mem_nonZeroDivisors_of_ne_zero qn)
 rw[form_map,wlv _ _ _ _ n0 (natDegree_map_le.trans fd),eval_map]
 rfl
namespace Sheet
variable {w G J d e H:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
  (v:Sheet w G J d e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree<=4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem cleared (i:I):
  form B e (P i) (Q i)*Q i^(2*d+15)=
  (form g d (P i) (Q i))^2*(form h 4 (P i) (Q i))^3*zDM (P i) (Q i)*Q i^e:=by
 apply IsFractionRing.injective L[X] E
 simp only[map_mul,map_pow,zxZ _ _ _ (v.qn i) v.gd,zxZ _ _ _ (v.qn i) v.bd,
  zxZ _ _ _ (v.qn i) hd,uDFs N _ _ (v.qn i),eq i]
 ring
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
end UnitBlockDarbouxPushInf51
section UnitBlockDarbouxPushVal51
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}
namespace Sheet
variable {w G J e H:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
  (v:Sheet w G J 0 e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree<=4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem xAf (i:I) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w<= J+2)
  (bn:form B e (P i) (Q i)≠0):
  (form B e (P i) (Q i)).natDegree+2*G+3*(H+4*(Q i).natDegree) <=
   J+e*(Q i).natDegree+2*(form g 0 (P i) (Q i)).natDegree+3*(form h 4 (P i) (Q i)).natDegree:=by
 have r:=v.cleared N hd eq i
 have nz:=mul_ne_zero bn (pow_ne_zero (2*0+15) (v.qn i))
 rw[r] at nz
 have nz':=left_ne_zero_of_mul nz
 have nz'':=left_ne_zero_of_mul nz'
 have d0:=congrArg natDegree r
 rw[natDegree_mul bn (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz' (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz'' (right_ne_zero_of_mul nz'),
  natDegree_mul (left_ne_zero_of_mul nz'') (right_ne_zero_of_mul nz''),
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
  Nat.add_mul,Nat.mul_assoc] at d0
 have f:=wxh (d:=4) hc (v.pd i)
 have f2:=uBDb _ _ (right_ne_zero_of_mul nz')
 have f3:=v.pd i
 omega
include v N hd eq in
theorem VwI (i:I) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w<= J+2) (hn:form h 4 (P i) (Q i)≠0):
  X^(3*we4 w H 4 h P Q none i+2*we4 w G 0 g P Q none i)∣
  form (chart w J B none) e (up w P Q none i) (dn Q none i):=by
 rw[we4,we4,up,dn,wgJ e v.bc (v.pd i),
  wgJ 0 v.gc (v.pd i),wgJ 4 hc (v.pd i)]
 simp only[uni]
 by_cases bn:form B e (P i) (Q i)=0
 ·simp[bn,reflect_eq_zero_iff.mpr (rfl:(0:L[X])=0)]
 have n:=wjY bn (J+e*(Q i).natDegree) none
 rw[uni] at n
 rw[<-sub_zero (X:L[X]),<-C_0 (R:=L)]
 apply (le_rootMultiplicity_iff (a:=0) n).mp
 have a:=wxh (d:=0) v.gc (v.pd i)
 have b:=wxh (d:=4) hc (v.pd i)
 rw[uuo _ _ (v.fn i) a,uuo _ _ hn b,
  uuo _ _ bn (wxh v.bc (v.pd i))]
 have de:=v.xAf N hd eq i hc bj bn
 rw[zero_mul,add_zero] at a
 omega
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
open ukp
variable {w t:ℕ} {g B:L[X][X]}
structure Tier (w t:ℕ) (g B:L[X][X]) where
  G:ℕ
  J:ℕ
  d:ℕ
  e:ℕ
  gd:g.natDegree<= d
  bd:B.natDegree<= e
  top:g.natDegree=d\/B.natDegree=e/\B≠0
  low:2*d+14<= e
  high:e<=2*d+15
  dm:d<=8
  bg:(e=2*d+15-> 2*(d*w)+2*w<=2*G+3*t)
  ge:2*G+3*(4*w+t)+w<= J+2
  le:J+1<=2*G+3*(4*w+t)+w
  lead:d*w<= G+29215/\(d*w<=G\/2*(d*w)+w<=2*G+3*t)
  gc:WeightedCap w G g
  bc:WeightedCap w J B
  reach:(∃j:ℕ,g.coeff j≠0/\(g.coeff j).natDegree+j*w=G)\/(∃j:ℕ,B.coeff j≠0/\(B.coeff j).natDegree+j*w=J)
omit [CharP L 2] in
theorem qlm (g:L[X][X]) (gn:g≠0) (w:ℕ):
  ∃j:ℕ,g.coeff j≠0/\(g.coeff j).natDegree+j*w=wdegBi w g:=by
  obtain ⟨j,hj,s⟩:=g.support.exists_mem_eq_sup (support_nonempty.mpr gn)
    (fun j=>(g.coeff j).natDegree+j*w)
  exact ⟨j,mem_support_iff.mp hj,s.symm⟩
omit [CharP L 2] in
theorem qcl (g:L[X][X]) (w:ℕ):WeightedCap w (wdegBi w g) g:=by
  intro i hi
  exact Finset.le_sup (f:=fun i=>(g.coeff i).natDegree+i*w) (mem_support_iff.mpr hi)
omit [CharP L 2] in
theorem zhG (g:L[X][X]) (w:ℕ):g.natDegree*w<= wdegBi w g:=by
  by_cases n:g=0
  ·rw[n,natDegree_zero,zero_mul];omega
  exact (Nat.le_add_left _ _).trans (qcl g w g.natDegree (leadingCoeff_ne_zero.mpr n))
omit [CharP L 2] in
theorem qlL (gn:g≠0) (gd:g.natDegree<=8) (bd:B.natDegree<=31)
  (wl:1048575<= w) (tu:t<=369002):∃c:Tier w t g B,B.natDegree<=14->c.d=0->c.e<=14:=by
  let d:=max g.natDegree ((B.natDegree-14)/2)
  let e:=max B.natDegree (2*d+14)
  let z:=3*(4*w+t)+w
  let G:=max (wdegBi w g) ((wdegBi w B+2-z)/2)
  let J:=max (wdegBi w B) (2*G+z-2)
  have gd':g.natDegree<= d:=le_max_left _ _
  have bd':B.natDegree<= e:=le_max_left _ _
  have lo:2*d+14<= e:=le_max_right _ _
  have dg:wdegBi w g<= G:=le_max_left _ _
  have db:wdegBi w B<= J:=le_max_left _ _
  have le:J+1<=2*G+3*(4*w+t)+w:=by unfold J G z;omega
  have ge:2*G+3*(4*w+t)+w<= J+2:=by unfold J z;omega
  have top:g.natDegree=d\/B.natDegree=e/\B≠0:=by
   by_cases n:B=0
   ·left;unfold d;rw[n,natDegree_zero];omega
   by_cases r:g.natDegree=d
   ·exact Or.inl r
   right;refine ⟨?_,n⟩
   unfold e d;unfold d at r
   omega
  have bg (ep:B.natDegree=e) (k:ℕ) (kb:2*d+14+k<= e):
    (2*d+14+k)*w<= J:=(Nat.mul_le_mul_right w (kb.trans_eq ep.symm)).trans ((zhG B w).trans db)
  refine ⟨⟨G,J,d,e,gd',bd',top,lo,by unfold e d;omega,by unfold d;omega,?_,ge,le,?_,
    fun j n=>(qcl g w j n).trans dg,fun j n=>(qcl B w j n).trans db,?_⟩,?_⟩
  ·intro eq
   have ep:B.natDegree=e:=by unfold e at *;omega
   have h:=bg ep 1 (by omega)
   rw[show (2*d+14+1)*w=2*(d*w)+15*w by ring] at h
   omega
  ·rcases top with a|⟨ep,_⟩
   ·rw[<-a];have topg:=(zhG g w).trans dg;omega
   have h:=bg ep 0 (by omega)
   rw[show (2*d+14+0)*w=2*(d*w)+14*w by ring] at h
   omega
  ·by_cases n:G=wdegBi w g
   ·left;rw[n];exact qlm g gn w
   right
   have je:J=wdegBi w B:=by unfold J G;unfold G at n;omega
   have bn:B≠0:=by
    intro z'
    rw[z'] at je
    simp[wdegBi] at je
    omega
   rw[je]
   exact qlm B bn w
  ·intro hb hd
   change d=0 at hd
   change e<=14
   unfold e
   omega
omit [CharP L 2] in
theorem xnO (gn:g≠0) (gd:g.natDegree<=8) (bd:B.natDegree<=31)
  (wl:1048575<= w) (tu:t<=369002):Nonempty (Tier w t g B):=
  ⟨(qlL gn gd bd wl tu).choose⟩
end
section
local notation "F" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] F
local notation "V("y")" =>eval₂RingHom ψ y
variable {p q r s:L[X]} {A:L[X][X]} {d:ℕ}
omit [CharP L 2] in
theorem zY9 (qd:q≠0) (ad:A.natDegree<= d)
  (an:V(ψ p/ψ q) A≠0):form A d p q≠0:=by
  have n:ψ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr qd
  intro z
  apply mul_ne_zero (pow_ne_zero d n) an
  have a:=congrArg ψ z
  rw[form_map,wlv _ _ _ _ n (natDegree_map_le.trans ad),eval_map,_root_.map_zero] at a
  exact a
omit [CharP L 2] in
theorem xa4 (qn:q≠0) (sn:s≠0) (ne:ψ p/ψ q≠ψ r/ψ s):p*s-q*r≠0:=by
  have n (q:L[X]) (qn:q≠0):ψ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr qn
  intro z
  apply ne
  apply (div_eq_div_iff (n q qn) (n s sn)).mpr
  rw[<-map_mul,<-map_mul,sub_eq_zero.mp z,mul_comm q]
omit [CharP L 2] in
theorem zbo (cp:IsCoprime p q) (x:L):p.eval x≠0\/q.eval x≠0:=by
  by_contra! h
  obtain ⟨a,b,e⟩:=cp
  have eq:=congrArg (eval x) e
  simp only[eval_add,eval_mul,h.1,h.2,mul_zero,zero_add,eval_one] at eq
  exact zero_ne_one eq
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}
section
def tord (T:L[X]) (x:Option L):ℕ:=Option.elim x 0 (fun x=>rootMultiplicity x T)
def zI4 (h g:L[X][X]) (T Q:L[X]):Prop:=
  ∃R:L[X],Q∣R*T/\R≠0/\IsCoprime R T/\IsCoprime R (h.coeff 4*g.coeff 0)
omit [CharP L 2] in
theorem qvc (p:L[X][X]) (d:ℕ) (u v:L[X]) (x:L) (e:v.eval x=0):
  (form p d u v).eval x=(p.coeff d).eval x*(u.eval x)^d:=by
  rw[<-coe_evalRingHom,form_map,form]
  rw[Finset.sum_eq_single d]
  ·rw[coeff_map,Nat.sub_self,pow_zero,mul_one]
  ·intro i hi ne
   have a:(d-i)≠0:=by have:=Finset.mem_range.mp hi;omega
   rw[coe_evalRingHom,e,zero_pow a,mul_zero]
  ·intro no
   exact (no (Finset.mem_range.mpr (by omega))).elim
omit [CharP L 2] in
theorem qYh {h g:L[X][X]} {T P Q:L[X]} (x:L) (sp:zI4 h g T Q)
  (pq:P.eval x≠0\/Q.eval x≠0) (tn:T≠0):
  rootMultiplicity x Q<= rootMultiplicity x T\/
    rootMultiplicity x (form h 4 P Q)=0/\rootMultiplicity x (form g 0 P Q)=0:=by
  obtain ⟨R,d,rn,rt,cp⟩:=sp
  by_cases r:R.eval x=0
  ·by_cases q:Q.eval x=0
   ·right
    have b:=(zbo cp x).resolve_left (not_not.mpr r)
    rw[eval_mul] at b
    have p:=pq.resolve_right (not_not.mpr q)
    refine ⟨rootMultiplicity_eq_zero ?_,rootMultiplicity_eq_zero ?_⟩
    ·change (form h 4 P Q).eval x≠0
     rw[qvc _ _ _ _ _ q]
     exact mul_ne_zero (left_ne_zero_of_mul b) (pow_ne_zero _ p)
    ·change (form g 0 P Q).eval x≠0
     rw[qvc _ _ _ _ _ q]
     exact mul_ne_zero (right_ne_zero_of_mul b) (pow_ne_zero _ p)
   left;rw[rootMultiplicity_eq_zero q];exact Nat.zero_le _
  left
  have n:=mul_ne_zero rn tn
  have l:rootMultiplicity x Q<= rootMultiplicity x (R*T):=
   (le_rootMultiplicity_iff n).mpr ((pow_rootMultiplicity_dvd Q x).trans d)
  rwa [rootMultiplicity_mul n,rootMultiplicity_eq_zero r,zero_add] at l
end
namespace Sheet
variable {w G J e H:ℕ} {g B h:L[X][X]} {P Q:I-> L[X]}
section
variable (v:Sheet w G J 0 e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree<=4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
omit [CharP L 2] in
theorem u4t (x:L) {p:L[X]} (pn:p≠0) (m:ℕ):
  rootMultiplicity x (p^m)=m*rootMultiplicity x p:=by
  induction m with
  | zero=>simp
  | succ m ih=>
   rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]
include v N hd eq in
theorem uCND (i:I) (x:L) (T:L[X]) (tn:T≠0) (sp:zI4 h g T (Q i))
  (top:13<= e)
  (bn:form B e (P i) (Q i)≠0):
  3*rootMultiplicity x (form h 4 (P i) (Q i))+2*rootMultiplicity x (form g 0 (P i) (Q i))<=
   rootMultiplicity x (form B e (P i) (Q i))+2*rootMultiplicity x T:=by
  rcases qYh x sp (v.pq i x) tn with m|⟨a,b⟩
  case inr=>rw[a,b];omega
  have r:=v.cleared N hd eq i
  have nz:=mul_ne_zero bn (pow_ne_zero (2*0+15) (v.qn i))
  rw[r] at nz
  have nz':=left_ne_zero_of_mul nz
  have nz'':=left_ne_zero_of_mul nz'
  have d0:=congrArg (rootMultiplicity x) r
  have hn:=fun a:L[X]=>show a^3≠0-> a≠0 from fun e z=>e (by rw[z];simp)
  rw[rootMultiplicity_mul (mul_ne_zero bn (pow_ne_zero _ (v.qn i))),
   rootMultiplicity_mul nz,rootMultiplicity_mul nz',rootMultiplicity_mul nz'',
   u4t x (v.qn i),u4t x (v.qn i),u4t x (v.fn i),
   u4t x (hn _ (right_ne_zero_of_mul nz''))] at d0
  have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q i)) top
  omega
end
section
variable (v:Sheet w G J 0 e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree<=4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem qrH (T:L[X]) (tn:T≠0) (sp:∀i,zI4 h g T (Q i))
  (top:13<= e) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w<= J+2) (hn:∀i,form h 4 (P i) (Q i)≠0) (x:Option L) (i:I):
  X^(3*we4 w H 4 h P Q x i+2*we4 w G 0 g P Q x i)∣
  X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i):=by
  cases x with
  | none=>
   change _∣X^(2*0)*_
   rw[mul_zero,pow_zero,one_mul]
   exact v.VwI N hd eq i hc bj (hn i)
  | some x=>
   rw[we4,we4,up,dn,wgJ e v.bc (v.pd i),
    wgJ 0 v.gc (v.pd i),wgJ 4 hc (v.pd i),
    wsW (hn i),wsW (v.fn i)]
   by_cases bn:form B e (P i) (Q i)=0
   ·simp[uni,bn]
   have n:=wjY bn (J+e*(Q i).natDegree) (some x)
   rw[mul_comm (X^_),<-sub_zero (X:L[X]),<-C_0 (R:=L)]
   apply (le_rootMultiplicity_iff (a:=0) (mul_ne_zero n
     (pow_ne_zero _ (by simp:(X:L[X])-C 0≠0)))).mp
   rw[rootMultiplicity_mul_X_sub_C_pow n,wsW bn]
   exact v.uCND N hd eq i x T tn (sp i) top bn
end
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
variable [Fintype I]
def wz8 (G d:ℕ) (Q:I-> L[X]):ℝ:=
  (Fintype.card I:ℝ)*G+d*(∑i,((Q i).natDegree:ℝ))
def wvr (V:Finset L) (k:Option L-> I->ℕ):ℝ:= ∑x∈places V,∑i,(k x i:ℝ)
noncomputable def zAi (w:ℕ) (Q:I-> L[X]):ℝ:=
  ((Fintype.card I:ℝ)-1)*((Fintype.card I:ℝ)*w+2*(∑i,((Q i).natDegree:ℝ)))
theorem jnR (D:I-> I->ℝ) (M b:I->ℝ) (W:ℝ)
  (diag:∀i,D i i=M i) (cross:∀i j,i≠j-> D i j<= W+b i+b j):
  ∑i,∑j,D i j<=(∑i,M i)+((Fintype.card I:ℝ)-1)*((Fintype.card I:ℝ)*W+2*∑i,b i):=by
  have e (i j:I):D i j<= (W+b i+b j)+(if i=j then M i-W-b i-b i else 0):=by
   split
   ·next h=>subst j;rw[diag];linarith
   ·next n=>rw[add_zero];exact cross i j n
  apply le_trans (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>e i j)
  have inner (i:I):
   ∑j,((W+b i+b j)+(if i=j then M i-W-b i-b i else 0)) =
    (Fintype.card I:ℝ)*(W+b i)+(∑j,b j)+(M i-W-b i-b i):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
     nsmul_eq_mul,Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
  simp_rw[inner]
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,Finset.sum_const,
   Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [IsAlgClosed L]
include h
theorem qzH (V:Finset L) (inc:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V):
  (∑x∈places V,∑i,(we4 w G d g P Q x i:ℝ))=wz8 G d Q:=by
  rw[Finset.sum_comm]
  have a (i:I):(∑x∈places V,(we4 w G d g P Q x i:ℝ))=(G:ℝ)+d*(Q i).natDegree:=by
   exact_mod_cast h.xnH V i (inc i)
  simp_rw[a]
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl
end Sheet
end
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [Fintype I] [IsAlgClosed L]
variable (V:Finset L) (inc:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V) (k:Option L-> I->ℕ)
section
include h inc
theorem qiq:
 (∑x∈places V,∑i,∑j,depth w G d g P Q k x i j)<=
  2*wz8 G d Q+wvr V k+zAi w Q:=by
  let D (i j:I):= ∑x∈places V,depth w G d g P Q k x i j
  let M (i:I):= ∑x∈places V,(capM w G d g P Q k x i:ℝ)
  have diag (i:I):D i i=M i:=by
   apply Finset.sum_congr rfl
   intro x _
   unfold depth kernel
   rw[mul_comm (dn Q x i),sub_self,if_pos rfl,min_self]
  have off (i j:I) (n:i≠j):D i j<=(w:ℝ)+(Q i).natDegree+(Q j).natDegree:=by
   apply le_trans (b:=∑x∈places V,((up w P Q x i*dn Q x j-dn Q x i*up w P Q x j).rootMultiplicity 0:ℝ))
   ·apply Finset.sum_le_sum
    intro x _
    unfold depth kernel
    rw[if_neg (h.jpa x n)]
    exact_mod_cast min_le_right _ _
   exact_mod_cast h.sum_pair V n
  have m:(∑i,M i)=2*wz8 G d Q+wvr V k:=by
   unfold M capM
   rw[Finset.sum_comm]
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,<-Finset.mul_sum,
    h.qzH V inc,wvr]
  have d:=jnR D M (fun i=>(Q i).natDegree) (w:ℝ) diag off
  rw[m] at d
  apply le_trans _ d
  rw[Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun _ _=>Finset.sum_comm)
omit inc in
theorem xvL:
  (∑x∈places V,((resultant (chart w G g x) (chart w J B x) d e).rootMultiplicity 0:ℝ))
   <= (e:ℝ)*G+d*J-d*e*w:=by
  have y:d*e*w<= e*G+d*J:=h.lower
  have a:=Nat.cast_le (α:=ℝ) |>.mpr (h.uDg9 V)
  rw[Nat.cast_sub y,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at a
  simpa only [Nat.cast_sum] using a
end
section
include h inc
theorem combine (b:Option L->ℝ) (s:ℝ)
  (point:∀x∈places V,
    2*s*(∑i,(4*(we4 w G d g P Q x i:ℝ)+k x i))<=
    8*((resultant (chart w G g x) (chart w J B x) d e).rootMultiplicity 0:ℝ)+b x+
     s^2*(∑i,∑j,depth w G d g P Q k x i j)):
  2*s*(4*wz8 G d Q+wvr V k)<=
    8*((e:ℝ)*G+d*J-d*e*w)+(∑x∈places V,b x)+
     s^2*(2*wz8 G d Q+wvr V k+zAi w Q):=by
  have p:=Finset.sum_le_sum point
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at p
  rw[h.qzH V inc] at p
  exact p.trans (add_le_add
   (add_le_add (mul_le_mul_of_nonneg_left (h.xvL V) (by norm_num)) le_rfl)
   (mul_le_mul_of_nonneg_left (h.qiq V inc k) (sq_nonneg _)))
end
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>Ext L
local notation "ι" =>emb L
theorem inject:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) E).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
theorem zVX {p:L[X]} (pn:p≠0):ι p≠0:=by
 intro e;exact pn (inject (e.trans (map_zero _).symm))
variable (m:Measure L)
def wfU (x:E) (t:ℝ):Prop:=x=0\/t<= m.val x
namespace wfU
variable {m} {x y:Ext L} {t u:ℝ}
theorem mono (h:wfU m x t) (e:u<= t):wfU m x u:=
 Or.imp id (le_trans e) h
theorem val (h:wfU m x t) (xn:x≠0):t<= m.val x:=h.resolve_left xn
theorem mul (h:wfU m x t) (k:wfU m y u):wfU m (x*y) (t+u):=by
 by_cases a:x=0
 ·exact Or.inl (by simp[a])
 by_cases b:y=0
 ·exact Or.inl (by simp[b])
 exact Or.inr (by rw[m.prod a b];exact add_le_add (h.val a) (k.val b))
theorem dot (h:wfU m x 0) (k:wfU m y u):wfU m (x*y) u:=
 (h.mul k).mono (by linarith)
theorem add (h:wfU m x t) (k:wfU m y t):wfU m (x+y) t:=m.add h k
theorem sub (h:wfU m x t) (k:wfU m y t):wfU m (x-y) t:=by
 rw[sub_eq_add_neg,CharTwo.neg_eq];exact h.add k
theorem pol (m:Measure L) (p:L[X]):wfU m (ι p) 0:=by
 by_cases a:p=0
 ·left;simp[a]
 right;rw[m.pol a];positivity
theorem one (m:Measure L):m.val 1=0:=by
 have h:=m.prod (u:=1) (v:=1) one_ne_zero one_ne_zero
 rw[mul_one] at h;linarith
theorem pow (h:wfU m x t) (n:ℕ):wfU m (x^n) (n*t):=by
 induction n with
 | zero=>right;simp[one m]
 | succ n ih=>
  rw[pow_succ]
  exact (ih.mul h).mono (by push_cast;linarith)
theorem sum {I:Type} {f:I-> E} (s:Finset I) (h:∀i∈s,wfU m (f i) t):
  wfU m (∑i∈s,f i) t:=by
 induction s using Finset.induction_on with
 | empty=>left;simp
 | @insert a s ha ih=>
  rw[Finset.sum_insert ha]
  exact (h a (by simp)).add (ih fun i hi=>h i (by simp[hi]))
theorem qX9 (m:Measure L) {x:E} (xn:x≠0) (n:ℕ):
  m.val (x^n)=n*m.val x:=by
 induction n with
 | zero=>simp[one m]
 | succ n ih=>
  rw[pow_succ,m.prod (pow_ne_zero _ xn) xn,ih]
  push_cast;ring
theorem zv0 {I:Type} (m:Measure L) {f:I-> E} (s:Finset I) (h:∀i∈s,f i≠0):
  m.val (∏i∈s,f i)=∑i∈s,m.val (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp[one m]
 | @insert a s ha ih=>
  have h': ∀i∈s,f i≠0:=fun i hi=>h i (by simp[hi])
  rw[Finset.prod_insert ha,Finset.sum_insert ha,m.prod (h a (by simp))
   (Finset.prod_ne_zero_iff.mpr h'),ih h']
theorem strict (m:Measure L) {x y:E} (xn:x≠0) (h:wfU m y t) (less:m.val x< t):
  x+y≠0/\m.val (x+y)=m.val x:=by
 have nz:x+y≠0:=by
  intro e
  have q:=add_eq_zero_iff_eq_neg.mp e
  rw[CharTwo.neg_eq] at q
  subst y;exact not_lt.mpr (h.resolve_left xn) less
 refine ⟨nz,le_antisymm ?_ (((show wfU m x (m.val x) from Or.inr le_rfl).add
   (h.mono less.le)).val nz)⟩
 by_contra! h'
 have e:=wfU.sub (show wfU m (x+y) (min (m.val (x+y)) t) from Or.inr (min_le_left _ _))
   (h.mono (min_le_right _ _))
 rw[add_sub_cancel_right] at e
 exact not_lt.mpr (e.val xn) (lt_min h' less)
end wfU
structure Pair (m:Measure L) where
 x:E
 y:E
 okx:wfU m x 0
 oky:wfU m y 0
 unit:(x≠0/\m.val x=0)\/(y≠0/\m.val y=0)
namespace Pair
variable {m}
def det (a b:Pair m):E:=a.x*b.y-a.y*b.x
theorem ok (a b:Pair m):wfU m (a.det b) 0:=
 (a.okx.dot b.oky).sub (a.oky.dot b.okx)
theorem sym (a b:Pair m):a.det b=b.det a:=by
 simp only[det,sub_eq_add_neg,CharTwo.neg_eq];ring
theorem self (a:Pair m):a.det a=0:=by unfold det;ring
theorem cross (a b c:Pair m) {t:ℝ} (ab:wfU m (a.det b) t)
  (bc:wfU m (b.det c) t):wfU m (a.det c) t:=by
 have aux {x:E} (xn:x≠0) (xe:m.val x=0) (h:wfU m (x*a.det c) t):
   wfU m (a.det c) t:=by
  rcases eq_or_ne (a.det c) 0 with q|q
  ·exact Or.inl q
  right
  simpa [m.prod xn q,xe] using h.resolve_left (mul_ne_zero xn q)
 rcases b.unit with ⟨xn,xe⟩|⟨yn,ye⟩
 ·apply aux xn xe
  rw[show b.x*a.det c=a.x*b.det c+c.x*a.det b by unfold det;ring]
  exact (a.okx.dot bc).add (c.okx.dot ab)
 ·apply aux yn ye
  rw[show b.y*a.det c=a.y*b.det c+c.y*a.det b by unfold det;ring]
  exact (a.oky.dot bc).add (c.oky.dot ab)
end Pair
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
end UnitBlockDarbouxPushVal51
section UnitBlockDarbouxPushBill51
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>Ext L
local notation "ι" =>emb L
section
structure Point (m:Measure L) where
 pt:Pair m
 cap:ℝ
 pos:0< cap
variable {m:Measure L}
namespace Point
def depth (a b:Point m):ℝ:=
 if a.pt.det b.pt=0 then min a.cap b.cap
  else min (min a.cap b.cap) (m.val (a.pt.det b.pt))
theorem spec (a b:Point m) (t:ℝ):t<= a.depth b↔
  t<= a.cap/\t<= b.cap/\wfU m (a.pt.det b.pt) t:=by
 by_cases e:a.pt.det b.pt=0
 ·simp[depth,e,wfU,le_min_iff]
 simp[depth,e,wfU,le_min_iff,and_assoc]
theorem self (a:Point m):a.depth a=a.cap:=by simp[depth,a.pt.self]
theorem sym (a b:Point m):a.depth b=b.depth a:=by
 unfold depth
 rw[Pair.sym,min_comm a.cap]
theorem enough (a b:Point m):wfU m (a.pt.det b.pt) (a.depth b):=
 ((a.spec b _).mp le_rfl).2.2
def paths (m:Measure L):Paths (Point m) where
 d:=depth
 self:=fun u=>by rw[u.self];exact u.pos
 nn:=fun a b=>(spec _ _ _).mpr ⟨a.pos.le,b.pos.le,a.pt.ok b.pt⟩
 sym:=sym
 tree:=by
  intro a b c
  have l:=(a.spec b _).mp le_rfl
  have r:=(b.spec c _).mp le_rfl
  apply (a.spec c _).mpr
  exact ⟨(min_le_left _ _).trans l.1,(min_le_right _ _).trans r.2.1,
   a.pt.cross b.pt c.pt (l.2.2.mono (min_le_left _ _)) (r.2.2.mono (min_le_right _ _))⟩
theorem near (a b:Point m):0< a.depth b↔
  a.pt.det b.pt=0\/0< m.val (a.pt.det b.pt):=by
 by_cases e:a.pt.det b.pt=0
 ·simp[depth,e,a.pos,b.pos]
 simp[depth,e,a.pos,b.pos]
end Point
end
section
theorem indexed {F:Type} {n:ℕ} (s:Multiset F) (e:s.card=n):
  ∃r:Fin n-> F,s=↑(List.ofFn r):=by
 have eq:n=s.toList.length:=by rw[Multiset.length_toList,e]
 rw[eq]
 exact ⟨s.toList.get,by rw[List.ofFn_get,Multiset.coe_toList]⟩
theorem uA9J {F M:Type} [CommMonoid M] {n:ℕ} {s:Multiset F}
  {r:Fin n-> F} (eq:s=↑(List.ofFn r)) (f:F-> M):
  (s.map f).prod=∏i,f (r i):=by
 rw[eq,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
 rfl
variable (m:Measure L)
theorem normal (x:E): ∃ r:Pair m,r.y≠0/\r.x=r.y*x:=by
 by_cases hx:wfU m x 0
 ·exact ⟨⟨x,1,hx,Or.inr (wfU.one m).ge,Or.inr ⟨one_ne_zero,wfU.one m⟩⟩,
   one_ne_zero,(one_mul x).symm⟩
 have xn:x≠0:=fun e=>hx (Or.inl e)
 have vn:m.val x<0:=lt_of_not_ge (fun e=>hx (Or.inr e))
 have ip:0<= m.val x⁻¹:=by
  have e:=m.prod (inv_ne_zero xn) xn
  rw[inv_mul_cancel₀ xn,wfU.one] at e
  linarith
 exact ⟨⟨1,x⁻¹,Or.inr (wfU.one m).ge,Or.inr ip,Or.inl ⟨one_ne_zero,wfU.one m⟩⟩,
  inv_ne_zero xn,(inv_mul_cancel₀ xn).symm⟩
structure Fac (m:Measure L) (p:L[X][X]) (d:ℕ) where
 α:Fin d-> Pair m
 z:E
 nz:z≠0
 val: ∀u v:E,v≠0->form (p.map ι) d u v=z*∏i,(u*(α i).y-v*(α i).x)
variable {m} {p:L[X][X]} {d:ℕ}
structure xuQ (h:Fac m p d):Prop where
 fin: ∀i,(h.α i).y≠0
 zero: ∀i,(p.map ι).eval ((h.α i).x/(h.α i).y)=0
 res: ∀(q:L[X][X]) (e:ℕ),q.natDegree<= e->
  ι (resultant p q d e)=h.z^e*∏i,form (q.map ι) e (h.α i).x (h.α i).y
theorem qfQ (m:Measure L) (ne:p≠0) (pd:p.natDegree=d):
  ∃h:Fac m p d,xuQ h:=by
 let f:=p.map ι
 have fd:f.natDegree=d:=(natDegree_map_eq_of_injective inject _).trans pd
 have fn:f.leadingCoeff≠0:=by
  unfold f
  rw[leadingCoeff_map_of_injective inject]
  exact zVX (leadingCoeff_ne_zero.mpr ne)
 have fs:=IsAlgClosed.splits f
 obtain ⟨r,re⟩:=indexed f.roots (fs.natDegree_eq_card_roots.symm.trans fd)
 have poly:f=C f.leadingCoeff * ∏i,(X-C (r i)):=
  fs.eq_prod_roots.trans (congrArg (C f.leadingCoeff * ·) (uA9J re _))
 choose a af ae using fun i=>normal m (r i)
 have ra (i):(a i).x/(a i).y=r i:=by
  rw[ae];field_simp[af]
 let D:=∏i,(a i).y
 have dn:D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>af i
 have val (u v:E) (vn:v≠0):
   form f d u v=f.leadingCoeff/D*∏i,(u*(a i).y-v*(a i).x):=by
  rw[wlv f d u v vn fd.le]
  have ev:=congrArg (eval (u/v)) poly
  simp only[eval_mul,eval_C,eval_prod,eval_sub,eval_X] at ev
  rw[ev]
  have e (i):u*(a i).y-v*(a i).x=((u/v-r i)*v)*(a i).y:=by
   rw[ae];field_simp
  simp only[e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change _=_/D*(_*D)
  field_simp
 refine ⟨⟨a,_,div_ne_zero fn dn,val⟩,af,?_,?_⟩
 ·intro i
  change f.eval ((a i).x/(a i).y)=0
  rw[ra,poly,eval_mul,eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
   (by simp))
 ·intro q e qe
  change ι (resultant p q d e)=(f.leadingCoeff/D)^e*∏i,form (q.map ι) e (a i).x (a i).y
  have qd:(q.map ι).natDegree<=e:=natDegree_map_le.trans qe
  have r0:=resultant_eq_prod_eval f (q.map ι) e qd fs
  rw[fd,uA9J re] at r0
  rw[<-resultant_map_map,r0]
  simp only[fun i=>wlv (q.map ι) e (a i).x (a i).y (af i) qd,ra,
   Finset.prod_mul_distrib,Finset.prod_pow]
  change _=(_/D)^e*(D^e*_)
  rw[div_pow];field_simp
def far (m:Measure L):Pair m:=
 ⟨1,0,Or.inr (wfU.one m).ge,Or.inl rfl,Or.inl ⟨one_ne_zero,wfU.one m⟩⟩
theorem znF (m:Measure L) (ne:p≠0) (pd:p.natDegree<= d):
  Nonempty (Fac m p d):=by
 obtain ⟨h,_⟩:=qfQ m ne (rfl:p.natDegree=_)
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le pd
 refine ⟨⟨Fin.append h.α (fun _:Fin k=>far m),h.z,h.nz,?_⟩⟩
 intro u v vn
 rw[Fin.prod_univ_add]
 simp only[Fin.append_left,Fin.append_right,far,mul_zero,mul_one,zero_sub,
  CharTwo.neg_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
 rw[<-mul_assoc,<-h.val _ _ vn]
 have fd:=natDegree_map_eq_of_injective inject p
 rw[wlv _ _ _ _ vn (fd.le.trans (Nat.le_add_right _ _)),
  wlv _ _ _ _ vn fd.le,pow_add]
 ring
end
section
def seed (m:Measure L) (x:L):Pair m:=
 ⟨ι (C x),1,wfU.pol m _,Or.inr (wfU.one m).ge,Or.inr ⟨one_ne_zero,wfU.one m⟩⟩
theorem xKi (m:Measure L) {x y:L} (hn:x≠y):
  (seed m x).det (seed m y)≠0/\m.val ((seed m x).det (seed m y))=0:=by
 have d:(seed m x).det (seed m y)=ι (C (x-y)):=by
  simp[seed,Pair.det]
 rw[d]
 have n:C (x-y)≠(0:L[X]):=C_ne_zero.mpr (sub_ne_zero.mpr hn)
 refine ⟨zVX n,?_⟩
 have ne: ¬(C (x-y):L[X]).IsRoot 0:=by
  simp only[IsRoot,eval_C];exact sub_ne_zero.mpr hn
 rw[m.pol n,rootMultiplicity_eq_zero ne,Nat.cast_zero]
variable {m:Measure L} {d:ℕ} {p:L[X][X]}
theorem outside [Infinite L] {A:Type} [Fintype A] (α:A-> Pair m):
  ∃x:L,∀i,(seed m x).det (α i)≠0/\m.val ((seed m x).det (α i))=0:=by
 let r (a:Pair m):Point m:=⟨a,1,one_pos⟩
 let bad (i:A):Set L:={x:L | 0<(r (seed m x)).depth (r (α i))}
 have fb (i:A):(bad i).Finite:=by
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra h
  obtain ⟨ne,z⟩:=xKi m h
  have e:0<(r (seed m x)).depth (r (seed m y)):=
   (Point.paths m).residue (u:=r (seed m x)) (z:=r (α i)) (v:=r (seed m y)) hx hy
  exact (not_lt.mpr z.le) (((r _).near _).mp e |>.resolve_left ne)
 obtain ⟨x,hx⟩:=(Set.finite_iUnion fb).exists_notMem
 refine ⟨x,?_⟩
 intro i
 have h: ¬ 0<(r (seed m x)).depth (r (α i)):=
  fun e=>hx (Set.mem_iUnion.mpr ⟨i,e⟩)
 rw[Point.near] at h
 have ne:(seed m x).det (α i)≠0:=fun e=>h (Or.inl e)
 exact ⟨ne,le_antisymm (le_of_not_gt (fun e=>h (Or.inr e))) (((seed m x).ok _).val ne)⟩
namespace Fac
variable (h:Fac m p d)
theorem qv2 (u:Pair m) (un:u.y≠0):
  form (p.map ι) d u.x u.y=h.z*∏i,u.det (h.α i):=h.val _ _ un
theorem zCo (u:Pair m) (un:u.y≠0)
  (fn:form (p.map ι) d u.x u.y≠0):
  (∀i,u.det (h.α i)≠0)/\m.val (form (p.map ι) d u.x u.y)=
   m.val h.z+∑i,m.val (u.det (h.α i)):=by
 rw[h.qv2 u un] at fn ⊢
 have pn:=right_ne_zero_of_mul fn
 have sn:=Finset.prod_ne_zero_iff.mp pn
 exact ⟨fun i=>sn i (Finset.mem_univ _),
  (m.prod h.nz pn).trans (congrArg (m.val h.z+·) (wfU.zv0 _ _ sn))⟩
theorem nn [Infinite L]:0<= m.val h.z:=by
 obtain ⟨x,hx⟩:=outside h.α
 have n:(seed m x).y≠0:=one_ne_zero
 have ev:=h.qv2 (seed m x) n
 have pn:(∏i,(seed m x).det (h.α i))≠0:=Finset.prod_ne_zero_iff.mpr
  (fun i _=>(hx i).1)
 have vn:form (p.map ι) d (seed m x).x (seed m x).y ≠0:=by
  rw[ev];exact mul_ne_zero h.nz pn
 have r:wfU m (form (p.map ι) d (seed m x).x (seed m x).y) 0:=by
  change wfU m (form (p.map ι) d (ι (C x)) 1) 0
  simpa only [form_map,map_one] using wfU.pol m (form p d (C x) 1)
 have e:=r.val vn
 rw[(h.zCo _ n vn).2] at e
 simpa only [fun i=>(hx i).2,Finset.sum_const_zero,add_zero] using e
theorem FIF (u:Pair m) (un:u.y≠0):
  wfU m (form (p.map ι) d u.x u.y) (m.val h.z):=by
 by_cases e:form (p.map ι) d u.x u.y=0
 ·exact Or.inl e
 rw[wfU]
 right
 obtain ⟨pn,w⟩:=h.zCo u un e
 rw[w]
 exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>(u.ok _).val (pn i))
theorem vanish [Infinite L] (pd:p.natDegree<= d) (v:0< m.val h.z):
  p.map (evalRingHom 0)=0:=by
 apply eq_of_infinite_eval_eq
 apply Set.infinite_univ.mono
 intro x _
 change (p.map (evalRingHom 0)).eval x=eval x (0:L[X])
 have e:(p.map (evalRingHom 0)).eval x=(p.eval (C x)).eval 0:=by
  simpa using eval_map_apply (p:=p) (evalRingHom 0) (C x)
 rw[e,eval_zero]
 have z:=h.FIF (seed m x) one_ne_zero
 change wfU m (form (p.map ι) d (ι (C x)) 1) _ at z
 rw[wtf _ _ _ (natDegree_map_le.trans pd),eval_map_apply] at z
 by_cases ne:p.eval (C x)=0
 ·rw[ne,eval_zero]
 have z':=v.trans_le (z.val (zVX ne))
 rw[m.pol ne,Nat.cast_pos,rootMultiplicity_pos ne] at z'
 exact z'
end Fac
end
section
theorem shallow (m:Measure L) {A:Type} [Fintype A] (r:A->ℝ) (rn:∀i,0< r i):
  ∃ t:E,t≠0/\0< m.val t/\∀i,m.val t< r i:=by
 obtain ⟨n,hn⟩:=exists_nat_gt (∑i,(r i)⁻¹)
 have np:0<(n:ℝ):=lt_of_le_of_lt (Finset.sum_nonneg fun i _=>(inv_pos.mpr (rn i)).le) hn
 obtain ⟨t,te⟩:=IsAlgClosed.exists_pow_nat_eq (ι (X:L[X]))
  (n:=n) (by exact_mod_cast np)
 have ne:t≠0:=by
  intro e
  rw[e,zero_pow (Nat.ne_of_gt (by exact_mod_cast np))] at te
  exact zVX X_ne_zero te.symm
 have v:(n:ℝ)*m.val t=1:=by
  rw[<-wfU.qX9 m ne,te,m.pol X_ne_zero]
  have x:(X:L[X]).rootMultiplicity 0=1:=by
   simpa using rootMultiplicity_X_sub_C (x:=(0:L)) (y:=0)
  rw[x,Nat.cast_one]
 refine ⟨t,ne,pos_of_mul_pos_right (v.symm ▸ zero_lt_one) np.le,?_⟩
 intro i
 have iw:(r i)⁻¹<(n:ℝ):=lt_of_le_of_lt (Finset.single_le_sum
  (f:=fun i=>(r i)⁻¹) (fun j _=>(inv_pos.mpr (rn j)).le) (Finset.mem_univ _)) hn
 apply lt_of_mul_lt_mul_left _ np.le
 rw[v]
 exact (inv_lt_iff_one_lt_mul₀ (rn i)).mp iw
variable {m:Measure L}
theorem probed (u v:Point m) (t w:E) (tn:t≠0) (tp:0< m.val t)
  (lt:m.val t< u.depth v\/u.depth v<=0)
  (wn:w≠0) (we:m.val w=0):
  u.pt.det v.pt+t*w≠0/\m.val (u.pt.det v.pt+t*w)=(Point.paths m).near u v*m.val t:=by
 have tw:m.val (t*w)=m.val t:=by rw[m.prod tn wn,we,add_zero]
 change _/\_=(if 0< u.depth v then (1:ℝ) else 0)*_
 rcases lt with lt|no
 ·rw[if_pos (tp.trans lt),one_mul,add_comm]
  have e:=wfU.strict m (mul_ne_zero tn wn) (u.enough v) (by rwa [tw])
  exact ⟨e.1,e.2.trans tw⟩
 ·have ne:u.pt.det v.pt≠0:=by
   intro c;exact (not_lt.mpr no) ((u.near v).mpr (Or.inl c))
  have ev:m.val (u.pt.det v.pt)=0:=le_antisymm
   (le_of_not_gt fun q=>(not_lt.mpr no) ((u.near v).mpr (Or.inr q))) ((u.pt.ok _).val ne)
  rw[if_neg (not_lt.mpr no),zero_mul]
  have e:=wfU.strict m ne (show wfU m (t*w) (m.val t) from Or.inr tw.ge) (by rwa [ev])
  exact ⟨e.1,e.2.trans ev⟩
theorem probe [Infinite L] (u:Point m) {A:Type} [Fintype A] (β:A-> Point m) (e:ℕ):
  ∃ (x y:E) (t:ℝ),y≠0/\wfU m x 0/\wfU m y 0/\0< t/\e*t<1/\
   ∀i,(x*(β i).pt.y-y*(β i).pt.x)≠0/\
    m.val (x*(β i).pt.y-y*(β i).pt.x)=(Point.paths m).near u (β i)*t:=by
 let γ:Option A-> Point m:=fun i=>i.elim ⟨far m,1,one_pos⟩ β
 let r:Option A->ℝ:=fun i=>if 0< u.depth (γ i) then u.depth (γ i) else 1
 let s:ℝ:=((e:ℝ)+1)⁻¹
 have sp:0< s:=by unfold s;positivity
 obtain ⟨t,tn,tp,tb⟩:=shallow m (fun i=>min s (r i)) (fun i=>by
  apply lt_min sp
  dsimp[r];split<;>first | assumption | exact one_pos)
 obtain ⟨c,hc⟩:=outside (fun i=>(γ i).pt)
 let a:=seed m c
 let x:=u.pt.x+t*a.x
 let y:=u.pt.y+t*a.y
 have d (i:Option A):(x*(γ i).pt.y-y*(γ i).pt.x)≠0/\
    m.val (x*(γ i).pt.y-y*(γ i).pt.x)=(Point.paths m).near u (γ i)*m.val t:=by
  rw[show x*(γ i).pt.y-y*(γ i).pt.x=u.pt.det (γ i).pt+t*(a.det (γ i).pt)
   by unfold x y Pair.det;ring]
  apply probed _ _ _ _ tn tp _ (hc i).1 (hc i).2
  obtain h|h:=lt_or_ge 0 (u.depth (γ i))
  ·left;simpa only [r,if_pos h] using (lt_min_iff.mp (tb i)).2
  ·exact Or.inr h
 have yn:y≠0:=by
  intro hy
  have dn:=(d none).1
  change x*0-y*1 ≠0 at dn
  simp[hy] at dn
 have tzero:wfU m t 0:=Or.inr tp.le
 refine ⟨x,y,m.val t,yn,u.pt.okx.add (tzero.dot a.okx),u.pt.oky.add (tzero.dot a.oky),
  tp,?_,fun i=>d (some i)⟩
 have h:=(lt_min_iff.mp (tb none)).1
 unfold s at h
 rw[<-one_div] at h;have h':=(lt_div_iff₀ (by positivity:0<(e:ℝ)+1)).mp h
 linarith
end
section
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
theorem xd9 (eq:p.map (evalRingHom 0)=q.map (evalRingHom 0)) {x y:E}
  (xo:wfU m x 0) (yo:wfU m y 0) (n:ℕ):
  wfU m (form (p.map ι) n x y-form (q.map ι) n x y) 1:=by
 unfold form
 rw[<-Finset.sum_sub_distrib]
 apply wfU.sum
 intro i _
 have ep:(p.coeff i-q.coeff i).eval 0=0:=by
  have e:=congrArg (fun r:L[X]=>r.coeff i) eq
  simpa [sub_eq_zero] using e
 have v:wfU m (ι (p.coeff i-q.coeff i)) 1:=by
  by_cases ne:p.coeff i-q.coeff i=0
  ·left;rw[ne,map_zero]
  right
  rw[m.pol ne]
  exact_mod_cast (rootMultiplicity_pos ne).mpr (show IsRoot _ _ from ep)
 rw[coeff_map,coeff_map,<-sub_mul,<-sub_mul,<-map_sub]
 exact ((v.mul (xo.pow i)).mul (yo.pow (n-i))).mono (by simp)
namespace Fac
variable (h:Fac m p e)
def points (h:Fac m p e) (R:ℝ) (rp:0< R) (i:Fin e):Point m:=⟨h.α i,R,rp⟩
theorem measure (u:Point m) (R:ℝ) (rp:0< R) {x y:E} (yn:y≠0) {t:ℝ}
  (w:∀i,(x*(h.α i).y-y*(h.α i).x)≠0/\
    m.val (x*(h.α i).y-y*(h.α i).x)=(Point.paths m).near u (h.points R rp i)*t):
  form (p.map ι) e x y≠0/\
  m.val (form (p.map ι) e x y)=m.val h.z+(Point.paths m).count u (h.points R rp)*t:=by
 rw[h.val _ _ yn]
 have np:(∏i,(x*(h.α i).y-y*(h.α i).x))≠0:=
  Finset.prod_ne_zero_iff.mpr (fun i _=>(w i).1)
 refine ⟨mul_ne_zero h.nz np,?_⟩
 rw[m.prod h.nz np,wfU.zv0 _ _ (Finset.prod_ne_zero_iff.mp np)]
 simp only[Paths.count,Finset.sum_mul,fun i=>(w i).2]
theorem zLR [Infinite L] (pd:p.natDegree<= e) (pn:p.map (evalRingHom 0)≠0):
  m.val h.z=0:=
 le_antisymm (le_of_not_gt (fun e=>pn (h.vanish pd e))) h.nn
theorem same [Infinite L] (h':Fac m q e)
  (pd:p.natDegree<= e) (qd:q.natDegree<= e)
  (pn:p.map (evalRingHom 0)≠0)
  (eq:q.map (evalRingHom 0)=p.map (evalRingHom 0))
  (u:Point m) (R:ℝ) (rp:0< R):
  (Point.paths m).count u (h'.points R rp)=(Point.paths m).count u (h.points R rp):=by
 let pair:Fin e ⊕ Fin e->Point m:=Sum.elim (h.points R rp) (h'.points R rp)
 obtain ⟨x,y,t,yn,xo,yo,tp,tu,hp⟩:=probe u pair e
 obtain ⟨n,v⟩:=h.measure u R rp yn (x:=x) (t:=t) (fun i=>hp (Sum.inl i))
 have v':=(h'.measure u R rp yn (x:=x) (t:=t) (fun i=>hp (Sum.inr i))).2
 rw[h.zLR pd pn,zero_add] at v
 rw[h'.zLR qd (eq.symm ▸ pn),zero_add] at v'
 have lim:m.val (form (p.map ι) e x y)<1:=by
  rw[v]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right _ tp.le) tu
  suffices (Point.paths m).count u (h.points R rp) <= ∑_i:Fin e,(1:ℝ) by simpa using this
  apply Finset.sum_le_sum
  intro i _
  unfold Paths.near
  split<;>norm_num
 have e':=(wfU.strict m n (xd9 eq xo yo e) lim).2
 rw[add_comm,sub_add_cancel,v',v] at e'
 exact mul_right_cancel₀ tp.ne' e'
end Fac
end
section
theorem zZe {R:Type} [CommRing R] (p:R[X]) (e:ℕ):
  form p e 1 0=p.coeff e:=by
 unfold form
 rw[Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega))]
 ·simp
 intro i hi ne
 have:=Finset.mem_range.mp hi
 rw[zero_pow (by omega:e-i≠0),mul_zero]
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
theorem Fac.qEZ (h:Fac m p e) (u v:E):
  form (p.map ι) e u v=h.z*∏i,(u*(h.α i).y-v*(h.α i).x):=by
 let f:E[X]:=form ((p.map ι).map C) e (C u) X
 let b:E[X]:=C h.z * ∏i,(C (u*(h.α i).y)-X*C (h.α i).x)
 have fe (x:E):f.eval x=form (p.map ι) e u x:=by
  change (evalRingHom x) f=_
  simp only[f,form,map_sum,map_mul,map_pow,coeff_map,coe_evalRingHom,eval_C,eval_X]
 have be (x:E):b.eval x=h.z*∏i,(u*(h.α i).y-x*(h.α i).x):=by
  simp only[b,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
 have eq:f=b:=by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_univ.diff (Set.finite_singleton (0:E))).mono ?_
  rintro x ⟨_,xn⟩
  exact (fe x).trans ((h.val _ _ xn).trans (be x).symm)
 exact (fe v).symm.trans ((congrArg (eval v) eq).trans (be v))
variable {d:ℕ} {g:L[X][X]}
structure Covers (h:Fac m g d):Prop where
 roots: ∀i,((h.α i).y≠0/\(g.map ι).eval ((h.α i).x/(h.α i).y)=0)\/
  (g.natDegree< d/\h.α i=far m)
 res: ∀(q:L[X][X]) (e:ℕ),q.natDegree<= e->
  ι (resultant g q d e)=h.z^e*∏i,form (q.map ι) e (h.α i).x (h.α i).y
theorem wtp (m:Measure L) (ne:g≠0) (gd:g.natDegree<= d):
  ∃ h:Fac m g d,Covers h:=by
 obtain ⟨h,t⟩:=qfQ m ne (rfl:g.natDegree=_)
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le gd
 let α:Fin (g.natDegree+k)-> Pair m:=Fin.append h.α (fun _:Fin k=>far m)
 have f (i:Fin g.natDegree):α (Fin.castAdd k i)=h.α i:=by simp[α]
 have z (i:Fin k):α (Fin.natAdd g.natDegree i)=far m:=by simp[α]
 have val (u v:E) (vn:v≠0):form (g.map ι) (g.natDegree+k) u v=
   h.z*∏i,(u*(α i).y-v*(α i).x):=by
  rw[Fin.prod_univ_add]
  simp only[f,z,far,mul_zero,mul_one,zero_sub,
   CharTwo.neg_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw[<-mul_assoc,<-h.val _ _ vn]
  have fd:=natDegree_map_eq_of_injective inject g
  rw[wlv _ _ _ _ vn (fd.le.trans (Nat.le_add_right _ _)),
   wlv _ _ _ _ vn fd.le,pow_add]
  ring
 refine ⟨⟨α,h.z,h.nz,val⟩,?_,?_⟩
 ·intro i
  change ((α i).y≠0/\(g.map ι).eval ((α i).x/(α i).y)=0)\/
   (g.natDegree< g.natDegree+k/\α i=far m)
  cases i using Fin.addCases with
  | left i=>rw[f];exact Or.inl ⟨t.fin _,t.zero _⟩
  | right i=>exact Or.inr ⟨by have:=i.isLt;omega,z i⟩
 ·intro q e qd
  change ι (resultant g q (g.natDegree+k) e)=h.z^e*
   ∏i,form (q.map ι) e (α i).x (α i).y
  rw[resultant_add_left_deg _ _ _ _ _ le_rfl,CharTwo.neg_eq,
   one_pow,one_mul,map_mul,map_pow,t.res q e qd,Fin.prod_univ_add]
  simp only[f,z,far,zZe,coeff_map,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring
end
section
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
namespace Fac
variable (h:Fac m p e)
theorem upper (u:Point m) (R:ℝ) (rp:0< R)
  (fn:form (p.map ι) e u.pt.x u.pt.y≠0):
  m.val h.z+∑i,u.depth (h.points R rp i)<=m.val (form (p.map ι) e u.pt.x u.pt.y):=by
 have eq:form (p.map ι) e u.pt.x u.pt.y=h.z*∏i,u.pt.det (h.α i):=h.qEZ _ _
 rw[eq] at fn ⊢
 have ne:=right_ne_zero_of_mul fn
 have pn (i:Fin e):=Finset.prod_ne_zero_iff.mp ne i (Finset.mem_univ _)
 rw[m.prod h.nz ne,wfU.zv0 _ _ (Finset.prod_ne_zero_iff.mp ne)]
 exact add_le_add_right (Finset.sum_le_sum (fun i _=>(u.enough (h.points R rp i)).val (pn i))) _
theorem lower [Infinite L] (u:Point m) (un:u.pt.y≠0) (R:ℝ) (rp:0< R)
  {t:ℝ} (uc:t<= u.cap) (rc:t<= R)
  (good:wfU m (form (p.map ι) e u.pt.x u.pt.y) t):
  t<= m.val h.z+∑i,u.depth (h.points R rp i):=by
 by_contra! no
 have sm (i:Fin e):u.depth (h.points R rp i)< t:=by
  apply lt_of_le_of_lt _ no
  apply le_add_of_nonneg_of_le h.nn
  exact Finset.single_le_sum (f:=fun i=>u.depth (h.points R rp i))
   (fun j _=>(Point.paths m).nn u (h.points R rp j)) (Finset.mem_univ _)
 have all (i:Fin e):u.pt.det (h.α i)≠0/\
   m.val (u.pt.det (h.α i))=u.depth (h.points R rp i):=by
  have cap:t<= min u.cap (h.points R rp i).cap:=le_min uc rc
  have ne:u.pt.det (h.points R rp i).pt≠0:=by
   intro c
   have l:=sm i
   rw[Point.depth,if_pos c] at l
   exact not_lt.mpr cap l
  have l:=sm i
  rw[Point.depth,if_neg ne] at l ⊢
  have h':=(min_lt_iff.mp l).resolve_left (not_lt.mpr cap)
  exact ⟨ne,(min_eq_right (h'.le.trans cap)).symm⟩
 have n:form (p.map ι) e u.pt.x u.pt.y≠0:=by
  rw[h.qv2 _ un]
  exact mul_ne_zero h.nz (Finset.prod_ne_zero_iff.mpr (fun i _=>(all i).1))
 have g:=good.val n
 rw[(h.zCo _ un n).2] at g
 simp only[fun i=>(all i).2] at g
 exact not_lt.mpr g no
end Fac
theorem credit {g:L[X][X]} {d:ℕ} (h:Fac m g d) (r:Covers h)
  (pq:p.natDegree<= e)
  (rn:resultant g p d e ≠0):
  (∀j,form (p.map ι) e (h.α j).x (h.α j).y ≠0)/\
  ((resultant g p d e).rootMultiplicity 0:ℝ)=
   m.val h.z*(Fintype.card (Fin e):ℝ)+∑j,m.val (form (p.map ι) e (h.α j).x (h.α j).y):=by
 have n:=zVX rn
 rw[r.res p e pq] at n
 have ne:=right_ne_zero_of_mul n
 have ns:=Finset.prod_ne_zero_iff.mp ne
 refine ⟨fun i=>ns i (Finset.mem_univ _),?_⟩
 rw[<-m.pol rn,r.res p e pq,m.prod (pow_ne_zero _ h.nz) ne,wfU.zv0 _ _ ns,
  wfU.qX9 m h.nz,Fintype.card_fin,mul_comm (e:ℝ)]
theorem amend {g:L[X][X]} {d:ℕ} (h:Fac m g d) (r:Covers h)
  (pd:p.natDegree<= e) (qd:q.natDegree<= e) (dv:g∣q-p) (top:g.natDegree< d-> q.coeff e=p.coeff e) (i:Fin d):
  form (q.map ι) e (h.α i).x (h.α i).y =
  form (p.map ι) e (h.α i).x (h.α i).y:=by
 rcases r.roots i with ⟨fin,zero⟩ | ⟨lt,atF⟩
 case inr=>
  rw[atF]
  simp only[far,zZe,coeff_map,top lt]
 rw[wlv _ _ _ _ fin (natDegree_map_le.trans qd),
  wlv _ _ _ _ fin (natDegree_map_le.trans pd)]
 obtain ⟨z,hz⟩:=dv
 rw[sub_eq_iff_eq_add.mp hz,Polynomial.map_add,Polynomial.map_mul,
  eval_add,eval_mul,zero,zero_mul,zero_add]
end
section
theorem normalized (m:Measure L) {p:L[X]} (pn:p.eval 0≠0):
  ι p≠0/\m.val (ι p)=0:=by
 have n:p≠0:=by intro e;simp[e] at pn
 exact ⟨zVX n,by rw[m.pol n,rootMultiplicity_eq_zero pn,Nat.cast_zero]⟩
theorem zbC (m:Measure L) {p:L[X]} {n:ℕ} (dv:X^n∣p):
  wfU m (ι p) (n:ℝ):=by
 obtain ⟨q,rfl⟩:=dv
 have v:wfU m (ι (X:L[X])) 1:=by
  right
  rw[m.pol X_ne_zero]
  have z:((X:L[X]).rootMultiplicity 0)=1:=by
   simpa using rootMultiplicity_X_sub_C (x:=(0:L)) (y:=0)
  rw[z,Nat.cast_one]
 rw[map_mul,map_pow]
 exact ((v.pow n).mul (wfU.pol m q)).mono (by simp)
namespace Inputs
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
 {P Q:I-> L[X]} {a k M:I->ℕ}
variable (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
def tag (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i) (i:I):Point m:=
 ⟨⟨ι (P i),ι (Q i),wfU.pol m _,wfU.pol m _,
   (v.pq i).imp (normalized m) (normalized m)⟩,(M i:ℝ),by exact_mod_cast pos i⟩
theorem det (i j:I):
  (v.tag m pos i).pt.det (v.tag m pos j).pt=ι (P i*Q j-Q i*P j):=by
 simp[tag,Pair.det]
theorem depth (i j:I):
  (v.tag m pos i).depth (v.tag m pos j)=kernel P Q M i j:=by
 unfold Point.depth kernel
 rw[v.det]
 change (if _ then min (M i:ℝ) (M j:ℝ) else min (min (M i:ℝ) (M j:ℝ)) _)=_
 by_cases n:P i*Q j-Q i*P j=0
 ·simp[n]
 rw[if_neg (zVX n),if_neg n,m.pol n];simp[min_assoc]
theorem meet (i j:I) (h:0<(v.tag m pos i).depth (v.tag m pos j)):
  (P i*Q j-Q i*P j).eval 0=0:=by
 rw[Point.near,v.det] at h
 by_contra n
 exact (not_lt.mpr (normalized m n).2.le) (h.resolve_left (normalized m n).1)
theorem fn' (i:I):
  form (g.map ι) d (v.tag m pos i).pt.x (v.tag m pos i).pt.y ≠0:=by
 simpa only [form_map,tag] using zVX (v.fn i)
theorem value (i:I):
  m.val (form (g.map ι) d (v.tag m pos i).pt.x (v.tag m pos i).pt.y)=(a i:ℝ):=by
 change m.val (form (g.map ι) d (ι (P i)) (ι (Q i)))=_
 rw[<-form_map,m.pol (v.fn i),v.eq i]
theorem exacts [Infinite L] (h:Fac m g d) {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)<= R) (i:I):
  (a i:ℝ)=m.val h.z+∑j,(v.tag m pos i).depth (h.points R rp j):=by
 have uc:(a i:ℝ)<=(M i:ℝ):=by exact_mod_cast (show a i<=M i by have e:=v.cap i;omega)
 have un:(v.tag m pos i).pt.y≠0:=zVX (v.qn i)
 apply le_antisymm (h.lower _ un _ rp uc (uc.trans (mr i)) (Or.inr (v.value m pos i).ge))
 exact (h.upper _ _ rp (v.fn' m pos i)).trans (v.value m pos i).le
theorem charged [Infinite L] {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)<= R) (u:Point m):
  ∃ B':L[X][X],B'.natDegree<= e/\g∣B'-B/\(g.natDegree< d-> B'.coeff e=B.coeff e)/\
   ∀h':Fac m B' e,(Point.paths m).asks (v.tag m pos)
    (fun i=>2*(a i:ℝ)+(k i:ℝ)) u (m.val h'.z) (h'.points R rp):=by
 by_cases ex:∃i,0< u.depth (v.tag m pos i)
 ·obtain ⟨i,hi⟩:=ex
  obtain ⟨B',bd,dv,top,all⟩:=v.charge i
  refine ⟨B',bd,dv,top,?_⟩
  intro h' j hj
  have e:0<(v.tag m pos i).depth (v.tag m pos j):=by
   have u₀:=Point.sym u (v.tag m pos i)
   have u₁:=Point.sym u (v.tag m pos j)
   exact (lt_min (hi.trans_eq u₀) hj).trans_le ((Point.paths m).tree _ u _)
  have cap:2*(a j:ℝ)+k j<=(M j:ℝ):=by exact_mod_cast v.cap j
  apply h'.lower (v.tag m pos j) (zVX (v.qn j)) _ rp cap (cap.trans (mr j))
  have w:=zbC m (all j (v.meet m pos i j e))
  rw[form_map] at w
  push_cast at w
  exact w
 ·exact ⟨B,v.bd,by simp,fun _=>rfl,fun _ i hi=>(ex ⟨i,hi⟩).elim⟩
end Inputs
end
namespace Inputs
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
 {P Q:I-> L[X]} {a k M:I->ℕ}
variable (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
theorem wk3 [Infinite L] (h:Fac m g d) {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)<= R) (up:0< m.val h.z):
  ∃β:Fin e-> Point m,(Point.paths m).basal (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) β:=by
 have vanish:=h.vanish v.gd up
 have bn:=v.prim.resolve_left (not_not.mpr vanish)
 obtain ⟨f⟩:=znF m (show B≠0 by intro eq;simp[eq] at bn) v.bd
 refine ⟨f.points R rp,?_⟩
 intro u
 obtain ⟨q,qd,dv,top,all⟩:=v.charged m pos rp mr u
 have eq:q.map (evalRingHom 0)=B.map (evalRingHom 0):=by
  obtain ⟨z,ze⟩:=dv
  rw[sub_eq_iff_eq_add.mp ze,Polynomial.map_add,Polynomial.map_mul,vanish,zero_mul,zero_add]
 have qn:=eq.trans_ne bn
 obtain ⟨f'⟩:=znF m (show q≠0 by intro en;simp[en] at qn) qd
 refine ⟨f'.points R rp,?_,(f.same f' v.bd qd bn eq u R rp).le⟩
 rw[<-f'.zLR qd qn]
 exact all f'
theorem wme [Infinite L] (h:Fac m g d) (r:Covers h) {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)<= R) (j:Fin d):
  (Point.paths m).hit (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) (h.points R rp j)
   (m.val (form (B.map ι) e (h.α j).x (h.α j).y)) (Fin e):=by
 obtain ⟨q,qd,dv,top,all⟩:=v.charged m pos rp mr (h.points R rp j)
 have change:=amend h r v.bd qd dv top j
 have n:=(credit h r v.bd v.rn).1 j
 rw[<-change] at n ⊢
 obtain ⟨f⟩:=znF m (show q≠0 by intro en;simp[en,form] at n) qd
 exact ⟨m.val f.z,f.points R rp,f.nn,all f,f.upper (h.points R rp j) R rp n⟩
theorem positive [Infinite L] [Fintype I] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  {β:ℝ} (cov:Cover (kernel P Q M) (fun i=>(k i:ℝ)) β) (s:ℝ):
  2*s*(∑i,(4*(a i:ℝ)+k i)) <=
   8*((resultant g B d e).rootMultiplicity 0:ℝ)+β+s^2*(∑i,∑j,kernel P Q M i j):=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=wtp m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<= R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 rw[eq] at cov ⊢
 exact (Point.paths m).price (a:=fun i=>(a i:ℝ)) (F:=Fin e)
  (v.tag m pos) (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn (v.exacts m pos h rp mr) (v.wme m pos h r rp mr)
  (v.wk3 m pos h rp mr) (credit h r v.bd v.rn).2.ge cov s
end Inputs
section
variable {I:Type} [Fintype I]
theorem trim (p:I-> Prop) [DecidablePred p] (f:I->ℝ) (van:∀i,¬p i-> f i=0):
  (∑i,f i)=∑i:Subtype p,f i:=by
 rw[<-Fintype.sum_subtype_add_sum_subtype p f]
 simp only[fun i:{i//¬p i}=>van i i.property,Finset.sum_const_zero,add_zero]
theorem Cover.restrict {D:I-> I->ℝ} {k:I->ℝ} {b:ℝ} (h:Cover D k b) (p:I-> Prop)
  [DecidablePred p]:
  Cover (fun i j:Subtype p=>D i j) (fun i=>k i) b:=by
 intro c
 let v:I->ℝ:=fun i=>if e:p i then c ⟨i,e⟩ else 0
 have vi(i:Subtype p):v i=c i:=by simp[v,i.property]
 have z(i:I)(no:¬p i):v i=0:=by simp[v,no]
 have inner (i:I):(∑j,D i j*v j) = ∑j:Subtype p,D i j*c j:=by
  rw[trim p _ (fun j hj=>by simp[z j hj])]
  simp only[vi]
 have hc:=h v
 rw[trim p (fun i=>v i*k i) (fun i hi=>by simp[z i hi]),
   trim p (fun i=>v i*(∑j,D i j*v j)) (fun i hi=>by simp[z i hi])] at hc
 simpa only [inner,vi] using hc
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]} {a k M:I->ℕ}
theorem restrict (v:Inputs g B d e P Q a k M) (p:I-> Prop):
  Inputs g B d e (fun i:Subtype p=>P i) (fun i=>Q i) (fun i=>a i)
   (fun i=>k i) (fun i=>M i):=by
 refine ⟨v.gd,v.gn,v.bd,v.rn,v.prim,fun i=>v.qn i,fun i=>v.pq i,fun i=>v.fn i,
  fun i=>v.eq i,fun i=>v.cap i,?_⟩
 intro i
 obtain ⟨z,zd,zg,top,ze⟩:=v.charge i
 exact ⟨z,zd,zg,top,fun j=>ze j⟩
theorem bill [Infinite L] (v:Inputs g B d e P Q a k M)
  {β:ℝ} (cov:Cover (kernel P Q M) (fun i=>(k i:ℝ)) β) (s:ℝ):
  2*s*(∑i,(4*(a i:ℝ)+k i)) <=
   8*((resultant g B d e).rootMultiplicity 0:ℝ)+β+s^2*(∑i,∑j,kernel P Q M i j):=by
 let p:=fun i=>0< M i
 letI:DecidablePred p:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬p i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬p i):4*(a i:ℝ)+k i=0:=by
  have hc:=v.cap i
  rw[zero i hi] at hc
  simp[show a i=0 by omega,show k i=0 by omega]
 have sn (i:I) (hi:¬p i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype p,kernel P Q M i j:=
  trim p _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim p _ sm,trim p _ sn]
 simp only[se]
 exact (v.restrict p).positive (fun i=>i.property) (cov.restrict p) s
end Inputs
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end UnitBlockDarbouxPushBill51
section UnitBlockDarbouxPushResidues51
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I-> L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [Fintype I] [IsAlgClosed L]
include h
theorem uCME (V:Finset L) (inc:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V)
  (k:Option L-> I->ℕ) (b:Option L->ℝ) (s:ℝ)
  (c:∀x∈places V,fixes w G J d e g B P Q k x)
  (o:∀x∈places V,covers w G d g P Q k x (b x)):
  2*s*(4*wz8 G d Q+wvr V k)<=
    8*((e:ℝ)*G+d*J-d*e*w)+(∑x∈places V,b x)+
     s^2*(2*wz8 G d Q+wvr V k+zAi w Q):=by
  apply h.combine V inc k b s
  intro x hx
  exact (h.inputs x (c x hx)).bill (o x hx) s
end Sheet
section
variable {w G J H e:ℕ} {g h B:L[X][X]} {P Q:I-> L[X]}
section
def wrp (w G:ℕ) (g:L[X][X]) (x:Option L):ℕ:=
  ((chart w G g x).coeff 0).rootMultiplicity 0
def wsH (w H J e:ℕ) (h B:L[X][X]) (x:Option L):ℕ:=
  (resultant (chart w H h x) (chart w J B x) 4 e).rootMultiplicity 0
def wuw (a p:I->ℕ) (u:ℕ):I->ℕ:=fun i=>3*a i+2*u+2*p i
def metric (w G H:ℕ) (g h:L[X][X]) (P Q:I-> L[X]) (p:Option L-> I->ℕ) (x:Option L):=
  kernel (up w P Q x) (dn Q x) (wuw (we4 w H 4 h P Q x) (p x) (wrp w G g x))
structure Frame (w G H J e:ℕ) (g h B:L[X][X]) (P Q:I-> L[X]):Prop where
 sheet:Sheet w G J 0 e g B P Q
 hd:h.natDegree=4
 hc:WeightedCap w H h
 rn:resultant h B 4 e ≠0
 fn:∀i,form h 4 (P i) (Q i)≠0
 ht:4*w<= H
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
omit [CharP L 2] in
theorem zjW:Sheet w H 0 4 0 h 1 P Q:=by
  have n:h≠0:=by intro z;have:=v.hd;rw[z,natDegree_zero] at this;omega
  refine ⟨v.hd.le,Or.inl v.ht,n,by simp,v.hc,?_,Or.inr ⟨0,by simp,by simp⟩,
   by simp,fun _=>Or.inr (by simp),v.sheet.qn,v.sheet.pq,v.sheet.pd,v.fn,v.sheet.sep⟩
  intro i hi
  by_cases r:i=0
  ·simp[r]
  exact (hi (by simp[coeff_one,r])).elim
omit [CharP L 2] in
theorem nz:g.coeff 0≠0:=by
  have k:g.natDegree=0:=Nat.eq_zero_of_le_zero v.sheet.gd
  simpa only [k] using (show g.coeff g.natDegree≠0 from leadingCoeff_ne_zero.mpr v.sheet.gn)
omit [CharP L 2] in
theorem FN5 (x:Option L) (i:I):
  we4 w G 0 g P Q x i=wrp w G g x:=by
  simp[we4,wrp,form]
theorem qjX [IsAlgClosed L] (V:Finset L) (inc:(g.coeff 0).roots.toFinset⊆V):
  (∑x∈places V,(wrp w G g x:ℝ))=(G:ℝ):=by
  have le:(g.coeff 0).natDegree<= G:=by simpa using v.sheet.gc 0 v.nz
  simp_rw[wrp,wry,zero_mul,tsub_zero]
  exact_mod_cast qWG V v.nz le inc
end Frame
end
section
open ukp
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
omit [CharP L 2] in
theorem zIZ (x:Option L):resultant (chart w H h x) (chart w J B x) 4 e =
  uni (e*H+4*J-4*e*w) (resultant h B 4 e) x:=by
  cases x with
  | some x=>rw[chart,chart,resultant_map_map];rfl
  | none=>
   have u:=Nat.mul_le_mul_right e v.ht
   rw[show 4*w*e=4*e*w by ring,mul_comm H e] at u
   have b:H*e+J*4=e*H+4*J-4*e*w+w*(4*e):=by
    rw[show w*(4*e)=4*e*w by ring,Nat.sub_add_cancel (by omega)]
    ring
   have d:=(urX _ _ _ _ _ h B (Sheet.zYe v.hc)
     (Sheet.zYe v.sheet.bc) v.hd.le v.sheet.bd)
   exact uAUR _ _ _ _ _ _ _ _ v.hc v.sheet.bc d b
omit [CharP L 2] in
theorem zeN (x:Option L):
  resultant (chart w H h x) (chart w J B x) 4 e ≠0:=by
  rw[v.zIZ];exact wjY v.rn _ _
theorem zGH [IsAlgClosed L] (V:Finset L):
  (∑x∈places V,(wsH w H J e h B x:ℝ))<=(e:ℝ)*H+4*J-4*e*w:=by
  have u:=Nat.mul_le_mul_right e v.ht
  rw[show 4*w*e=4*e*w by ring,mul_comm H e] at u
  have m:4*e*w<= e*H+4*J:=by omega
  have d:=(urX _ _ _ _ _ h B (Sheet.zYe v.hc)
     (Sheet.zYe v.sheet.bc) v.hd.le v.sheet.bd)
  have b:=Nat.cast_le (α:=ℝ) |>.mpr (zHh V v.rn d)
  rw[Nat.cast_sub m,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at b
  simpa only [Nat.cast_ofNat,Nat.cast_sum,wsH,v.zIZ] using b
end Frame
end
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
variable [Fintype I] [IsAlgClosed L]
end Frame
section
def capW (a p:I->ℕ) (u j:ℕ):I->ℕ:=fun i=>wuw a p u i+j
def wos (w G H:ℕ) (g h:L[X][X]) (P Q:I-> L[X]) (p:Option L-> I->ℕ)
  (mark:Option L->ℕ) (x:Option L):=
  kernel (up w P Q x) (dn Q x) (capW (we4 w H 4 h P Q x) (p x) (wrp w G g x) (mark x))
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
variable [Fintype I] [IsAlgClosed L]
theorem VIW (V:Finset L) (ig:(g.coeff 0).roots.toFinset⊆V)
  (ih:∀i,(form h 4 (P i) (Q i)).roots.toFinset⊆V) (p:Option L-> I->ℕ) (mark:Option L->ℕ):
  (∑x∈places V,∑i,∑j,wos w G H g h P Q p mark x i j)<=
  3*wz8 H 4 Q+2*(Fintype.card I:ℝ)*G+2*wvr V p+(Fintype.card I:ℝ)*(∑x∈places V,(mark x:ℝ))+zAi w Q:=by
  let k:=fun x i=>we4 w H 4 h P Q x i+2*wrp w G g x+2*p x i+mark x
  have e:depth w H 4 h P Q k=wos w G H g h P Q p mark:=by
   funext x
   unfold depth wos
   apply congrArg (kernel _ _)
   funext i
   unfold capW wuw capM k
   omega
  have a:=v.zjW.qiq V ih k
  rw[e] at a
  apply a.trans
  have mk:wvr V k=wz8 H 4 Q+(Fintype.card I:ℝ)*(2*G)+2*wvr V p+(Fintype.card I:ℝ)*(∑x∈places V,(mark x:ℝ)):=by
   simp only[wvr,k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
     Finset.sum_const,Finset.card_univ,nsmul_eq_mul,<-Finset.mul_sum,v.zjW.qzH V ih,v.qjX V ig]
  rw[mk]
  exact le_of_eq (by ring)
end Frame
end
end
section
omit [CharP L 2] in
theorem wfl {h:L[X][X]} (hn:h≠0):
  ∃ (c:ℕ) (H:L[X][X]),h=C (X^c)*H/\H.map (evalRingHom 0)≠0:=by
  suffices ∀n,∀p:L[X][X],p≠0-> p.leadingCoeff.natDegree=n->
    ∃ (c:ℕ) (H:L[X][X]),p=C (X^c)*H/\H.map (evalRingHom 0)≠0 from
   this _ h hn rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   intro p pn d
   by_cases z:p.map (evalRingHom 0)=0
   case neg=>exact ⟨0,p,by simp,z⟩
   have f:C (X:L[X])∣p:=by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) z
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   obtain ⟨u,rfl⟩:=f
   have un:=right_ne_zero_of_mul pn
   rw[leadingCoeff_mul,leadingCoeff_C,natDegree_mul X_ne_zero (leadingCoeff_ne_zero.mpr un),
    natDegree_X] at d
   obtain ⟨c,H,e,v⟩:=ih u.leadingCoeff.natDegree (by omega) u un rfl
   exact ⟨c+1,H,by rw[pow_succ',map_mul,mul_assoc,e],v⟩
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>Ext L
local notation "ι" =>emb L
section
variable {I:Type} [Fintype I]
def row (r:I-> I-> Prop) [DecidableRel r] (c:I->ℝ) (i:I):ℝ:=
 ∑j,if r i j then c j else 0
def fee (r:I-> I-> Prop) [DecidableRel r] (c:I->ℝ) (s:Finset I):ℝ:=
 ∑i∈s,c i*row r c i
theorem detach (r:I-> I-> Prop) [DecidableRel r] (c:I->ℝ)
  (sy:∀{i j},r i j-> r j i) (tr:∀{i j k},r i j-> r j k-> r i k)
  (s:Finset I) (cl:∀i∈s,∀j,r i j-> j∈s) (x:I) (hx:x∈s):
  fee r c s=(row r c x)^2+fee r c (s.filter (fun i=>¬r x i)):=by
 unfold fee
 rw[<-Finset.sum_filter_add_sum_filter_not s (r x)]
 congr 1
 have eq:(s.filter (r x))=Finset.univ.filter (r x):=by
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h=>h.2,fun e=>⟨cl x hx i e,e⟩⟩
 have f:(∑i∈s.filter (r x),c i)=row r c x:=by rw[eq,Finset.sum_filter];rfl
 rw[sq,<-f,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro i hi
 rw[f]
 have h:=(Finset.mem_filter.mp hi).2
 have e:r i=r x:=funext fun j=>propext ⟨tr h,tr (sy h)⟩
 congr 1
 apply Finset.sum_congr rfl
 intro j _
 simp[show r i j↔r x j by rw[e]]
theorem retained (r:I-> I-> Prop) [DecidableRel r] (tr:∀{i j k},r i j-> r j k-> r i k)
  (sy:∀{i j},r i j-> r j i) (x:I)
  (s:Finset I) (cl:∀i∈s,∀j,r i j-> j∈s):
  ∀i∈s.filter (fun i=>¬r x i),∀j,r i j-> j∈s.filter (fun i=>¬r x i):=by
 intro i hi j ij
 obtain ⟨inc,ne⟩:=Finset.mem_filter.mp hi
 exact Finset.mem_filter.mpr ⟨cl i inc _ ij,fun e=>ne (tr e (sy ij))⟩
theorem zed (r:I-> I-> Prop) [DecidableRel r] (c:I->ℝ)
  (sy:∀{i j},r i j-> r j i) (tr:∀{i j k},r i j-> r j k-> r i k)
  (s:Finset I) (cl:∀i∈s,∀j,r i j-> j∈s):0<= fee r c s:=by
 induction s using Finset.strongInductionOn with
 | _ s ih=>
 by_cases split:∃i∈s,r i i
 ·obtain ⟨i,hi,ii⟩:=split
  rw[detach r c sy tr s cl i hi]
  refine add_nonneg (sq_nonneg _) (ih _ ?_ (retained r tr sy i s cl))
  exact ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
 ·apply le_of_eq
  symm
  apply Finset.sum_eq_zero
  intro i hi
  have e (j:I):¬r i j:=fun h=>split ⟨i,hi,tr h (sy h)⟩
  simp[row,e]
variable (P Q:I-> L[X]) (M:I->ℕ)
def tie (n:ℕ) (i j:I):Prop:=
 n< M i/\n< M j/\X^(n+1)∣P i*Q j-Q i*P j
theorem swap (n:ℕ) {i j:I} (h:tie P Q M n i j):tie P Q M n j i:=by
 refine ⟨h.2.1,h.1,?_⟩
 rw[show P j*Q i-Q j*P i=-(P i*Q j-Q i*P j) by ring]
 exact dvd_neg.mpr h.2.2
theorem merge (n:ℕ) (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0) {i j k:I}
  (l:tie P Q M n i j) (r:tie P Q M n j k):tie P Q M n i k:=by
 refine ⟨l.1,r.2.1,?_⟩
 have cop (a:L[X]) (an:a.eval 0≠0):IsCoprime (X^(n+1)) a:=by
  apply IsCoprime.pow_left
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact an
 rcases pq j with h|h
 ·apply (cop _ h).dvd_of_dvd_mul_left
  convert dvd_add (dvd_mul_of_dvd_left l.2.2 (P k))
   (dvd_mul_of_dvd_left r.2.2 (P i)) using 1
  ring
 ·apply (cop _ h).dvd_of_dvd_mul_left
  convert dvd_add (dvd_mul_of_dvd_left l.2.2 (Q k))
   (dvd_mul_of_dvd_left r.2.2 (Q i)) using 1
  ring
theorem znT (i j:I) (b:ℕ) (hb:M i<= b):
  kernel P Q M i j = ∑n∈Finset.range b,if tie P Q M n i j then (1:ℝ) else 0:=by
 let p:=P i*Q j-Q i*P j
 let d:=if p=0 then min (M i) (M j) else min (min (M i) (M j)) (p.rootMultiplicity 0)
 have bd:d<= b:=by unfold d;split<;>omega
 have eq:(Finset.range b).filter (fun n=>tie P Q M n i j)=Finset.range d:=by
  ext n
  rw[Finset.mem_filter,Finset.mem_range,Finset.mem_range]
  unfold tie
  change n< b/\(n< M i/\n< M j/\X^(n+1)∣p)↔_
  by_cases pn:p=0
  ·simp[pn,d];omega
  have e:=le_rootMultiplicity_iff (n:=n+1) (a:=0) pn
  rw[C_0,sub_zero] at e
  rw[<-e]
  unfold d
  rw[if_neg pn]
  omega
 rw[<-Finset.sum_filter,eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
 change ((if p=0 then (min (M i) (M j):ℕ) else (min (min (M i) (M j))
  (p.rootMultiplicity 0):ℕ)):ℝ)=_
 unfold d;split<;>rfl
set_option maxHeartbeats 270000 in
theorem initial (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (c:I->ℝ):fee (tie P Q M 0) c Finset.univ <=
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=1+∑i,M i
 have bi (i:I):M i<=b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[<-Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[znT P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 refine Finset.single_le_sum (a:=0) (s:=Finset.range b) (f:=fun n=>fee (tie P Q M n) c Finset.univ) ?_ ?_
 ·intro n _
  exact zed (tie P Q M n) c (swap P Q M n) (merge P Q M n pq)
   _ (fun _ _ _ _=>Finset.mem_univ _)
 ·exact Finset.mem_range.mpr (by unfold b;omega)
end
section
variable {I:Type} [Fintype I] {P Q:I-> L[X]} {M k:I->ℕ}
theorem uAsZ (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (mk:∀i,k i<= M i) (x:L) (a:ℕ)
  (ke:∀i,k i=if (P i).eval 0=x*(Q i).eval 0 then a else 0):
  Cover (kernel P Q M) (fun i=>(k i:ℝ)) ((a:ℝ)^2):=by
 intro c
 apply le_trans _ (add_le_add_right (initial P Q M pq c) _)
 have sy:=@swap _ _ _ I _ P Q M 0
 have tr:=@merge _ _ _ I _ P Q M 0 pq
 let r:=tie P Q M 0
 have all:∀i∈(Finset.univ:Finset I),∀j,r i j-> j∈(Finset.univ:Finset I):=
  fun _ _ _ _=>Finset.mem_univ _
 by_cases ex:∃i,0< k i
 case neg=>
  have z(i:I):k i=0:=Nat.eq_zero_of_not_pos (fun e=>ex ⟨i,e⟩)
  simp only[z,Nat.cast_zero,mul_zero,Finset.sum_const_zero,add_zero]
  exact add_nonneg (sq_nonneg _) (zed r c sy tr _ all)
 obtain ⟨i,hi⟩:=ex
 have ii:=hi.trans_le (mk i)
 rw[ke i] at hi
 split at hi
 case isFalse=>omega
 rename_i e
 have nz:(Q i).eval 0≠0:=by
  rcases pq i with n|n
  ·exact right_ne_zero_of_mul (e ▸ n)
  exact n
 have cmp (j:I):(P j).eval 0=x*(Q j).eval 0↔r i j:=by
  have pe:X^(0+1)∣P i*Q j-Q i*P j↔(P j).eval 0=x*(Q j).eval 0:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,e,
    sub_eq_zero,mul_comm x ((Q i).eval 0),mul_assoc]
   exact ⟨fun h=>(mul_left_cancel₀ nz h).symm,fun h=>by rw[h]⟩
  exact ⟨fun h=>⟨ii,hi.trans_le (by simpa [ke j,h] using mk j),pe.mpr h⟩,
   fun h=>pe.mp h.2.2⟩
 have eq:(∑j,c j*(k j:ℝ))=row r c i*a:=by
  rw[row,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw[ke j]
  by_cases h:r i j
  ·simp[h,(cmp j).mpr h]
  simp[h,mt (cmp j).mp h]
 rw[eq,detach r c sy tr _ all i (Finset.mem_univ _)]
 have nonneg:=zed r c sy tr _ (retained r tr sy i _ all)
 nlinarith [sq_nonneg ((a:ℝ)+row r c i)]
end
section
variable {I:Type} [Fintype I] {D:I-> I->ℝ} {p a v:I->ℝ}
theorem Cover.scaled (cov:Cover D p 1) (η:ℝ) (nz:η≠0) (t:I->ℝ):
  0<=η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j):=by
 have h:=mul_nonneg (sq_nonneg η) (cov (fun i=>t i/η))
 have a₀ (i:I):(∑j,D i j*(t j/η))=(∑j,D i j*t j)/η:=by
  simp only[<- mul_div_assoc,<-Finset.sum_div]
 rw[show (η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j))=
  η^2*(1+2*(∑i,t i/η*p i)+∑i,t i/η*(∑j,D i j*(t j/η))) by
  simp only[a₀,mul_add,Finset.mul_sum,mul_one]
  congr 2
  ·apply Finset.sum_congr rfl
   intro i _
   field_simp
  ·funext i;rw[<- Finset.mul_sum];field_simp]
 exact h
theorem tangent (v:I->ℝ) (sym:∀i j,D i j=D j i)
  (ve:∀i,potential D v i=a i)
  (c r m η z:ℝ)
  (cap:∑i,v i*p i<= m)
  (bill:∑i,(3*a i+c*p i)*v i<=r)
  (le:c<=6*η)
  (cov:∀t:I->ℝ,0<=η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i-3*η^2+(c-6*η)*m<= r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have act (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[<-ve i,potential,t,mul_sub,Finset.sum_sub_distrib,<-Finset.sum_mul,mul_comm z]
 have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[<-ve]
  apply Finset.sum_congr rfl
  intro j _
  rw[sym i j,mul_comm]
 have cost:(∑i,(3*a i+c*p i)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i*p i):=by
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have residual:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have eq (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[act];unfold t;ring
  simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,av]
  ring
 have hit:(∑i,t i*p i)=(∑i,v i*p i)-z*(∑i,p i):=by
  simp only[t,sub_mul,Finset.sum_sub_distrib,<-Finset.mul_sum]
 have pay:=cov t
 rw[hit,residual] at pay
 rw[cost] at bill
 linarith only[pay,bill,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr le)]
end
section
variable {I:Type} {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]} {a p k M:I->ℕ}
def Trial (g:L[X][X]) (d:ℕ) (P Q:I-> L[X]) (p:I->ℕ) (w:ℕ):Prop:=
 (∀i,p i=0)\/∃T:L[X],form g d T 1≠0/\(form g d T 1).rootMultiplicity 0<= w/\
  ∀i,p i=if (P i).eval 0=T.eval 0*(Q i).eval 0 then 1 else 0
namespace Trial
variable {w:ℕ}
theorem restrict (t:Trial g d P Q p w) (r:I-> Prop):
  Trial g d (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) w:=by
 rcases t with h|⟨T,tn,td,eq⟩
 ·exact Or.inl fun i=>h i
 exact Or.inr ⟨T,tn,td,fun i=>eq i⟩
theorem upper [Fintype I] [Infinite L] (t:Trial g d P Q p w)
  (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
  (h:Fac m g d) {R:ℝ} (rp:0< R)
  {u:ℝ} (un:0<= u) {r:I->ℝ} (rn:∀i,0<= r i)
  (ru:∀s,(Point.paths m).run (v.tag m pos) r s <=
    m.val h.z+u+∑j,s.depth (h.points R rp j)):
  ∑i,r i*p i<= w+u:=by
 rcases t with q|⟨T,tn,td,eq⟩
 ·simp[q];positivity
 let s:Point m:=⟨⟨ι T,ι 1,wfU.pol m _,wfU.pol m _,
   Or.inr (normalized m (by simp))⟩,1,one_pos⟩
 have ns:form (g.map ι) d s.pt.x s.pt.y≠0:=by
  change form (g.map ι) d (ι T) (ι 1)≠0
  rw[<- form_map];exact zVX tn
 have q:m.val h.z+∑j,s.depth (h.points R rp j)<=(w:ℝ):=by
  apply (h.upper _ _ rp ns).trans
  change m.val (form (g.map ι) d (ι T) (ι 1))<=_
  rw[<-form_map,m.pol tn];exact_mod_cast td
 apply le_trans _ ((ru s).trans (by linarith only[q]))
 apply Finset.sum_le_sum
 intro i _
 rw[mul_comm,eq]
 apply mul_le_mul_of_nonneg_right _ (rn i)
 split
 case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
 rename_i e
 have one:(1:ℝ)<=(M i:ℝ):=by exact_mod_cast pos i
 rw[Nat.cast_one]
 apply (Point.spec _ _ _).mpr
 refine ⟨le_rfl,one,?_⟩
 change wfU m (ι T*ι (Q i)-ι 1*ι (P i)) 1
 rw[<-map_mul,<-map_mul,<-map_sub]
 have dvd:X^1∣T*Q i-1*P i:=by
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
  exact sub_eq_zero.mpr e.symm
 simpa using zbC m dvd
theorem covered [Fintype I] (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (pm:∀i,p i<= M i) (η:ℝ) (u:I->ℝ):
  0<=η^2+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have psd:0<=∑i,u i*(∑j,kernel P Q M i j*u j):=
  (zed (tie P Q M 0) u (swap P Q M 0) (merge P Q M 0 pq)
   _ (fun _ _ _ _=>Finset.mem_univ _)).trans (initial P Q M pq u)
 by_cases nz:η=0
 ·simpa [nz]
 rcases t with h|⟨T,_,_,eq⟩
 ·simpa [h] using add_nonneg (sq_nonneg η) psd
 have cv:Cover (kernel P Q M) (fun i=>(p i:ℝ)) 1:=by
  simpa using uAsZ pq pm (T.eval 0) 1 eq
 exact cv.scaled η nz u
end Trial
end
section
variable {I:Type}
def Seal (g B:L[X][X]) (d e:ℕ) (P Q:I-> L[X]) (a k:I->ℕ):Prop:=
 ∀i:I,∃ B':L[X][X],B'.natDegree<= e/\g∣B'-B/\B'.map (evalRingHom 0)=B.map (evalRingHom 0)/\(g.natDegree< d->B'.coeff e=B.coeff e)/\
  ∀j:I,(P i*Q j-Q i*P j).eval 0=0->
   X^(2*a j+k j)∣form B' e (P j) (Q j)
namespace Inputs
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
 {P Q:I-> L[X]} {a k M:I->ℕ}
variable (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
theorem qtU (sealV:Seal g B d e P Q a k) [Infinite L] {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)<= R) (u:Point m):
  ∃ B':L[X][X],B'.natDegree<= e/\g∣B'-B/\B'.map (evalRingHom 0)=B.map (evalRingHom 0)/\(g.natDegree< d-> B'.coeff e=B.coeff e)/\
   ∀h':Fac m B' e,(Point.paths m).asks (v.tag m pos)
    (fun i=>2*(a i:ℝ)+(k i:ℝ)) u (m.val h'.z) (h'.points R rp):=by
 by_cases ex:∃i,0< u.depth (v.tag m pos i)
 ·obtain ⟨i,hi⟩:=ex
  obtain ⟨B',bd,dv,se,top,all⟩:=sealV i
  refine ⟨B',bd,dv,se,top,?_⟩
  intro h' j hj
  have e:0<(v.tag m pos i).depth (v.tag m pos j):=by
   have u₀:=Point.sym u (v.tag m pos i)
   have u₁:=Point.sym u (v.tag m pos j)
   exact (lt_min (hi.trans_eq u₀) hj).trans_le ((Point.paths m).tree _ u _)
  have cap:2*(a j:ℝ)+k j<=(M j:ℝ):=by exact_mod_cast v.cap j
  apply h'.lower (v.tag m pos j) (zVX (v.qn j)) _ rp cap (cap.trans (mr j))
  have w:=zbC m (all j (v.meet m pos i j e))
  rw[form_map] at w
  push_cast at w
  exact w
 ·exact ⟨B,v.bd,by simp,rfl,fun _=>rfl,fun _ i hi=>(ex ⟨i,hi⟩).elim⟩
theorem wo6 [Infinite L] (sealV:Seal g B d e P Q a k) {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)<= R) (bn:B.map (evalRingHom 0)≠0):
  ∃β:Fin e-> Point m,(Point.paths m).basal (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) β:=by
 obtain ⟨f⟩:=znF m (show B≠0 by intro eq;simp[eq] at bn) v.bd
 refine ⟨f.points R rp,?_⟩
 intro u
 obtain ⟨q,qd,dv,eq,top,all⟩:=v.qtU m pos sealV rp mr u
 have qn:=eq.trans_ne bn
 obtain ⟨f'⟩:=znF m (show q≠0 by intro en;simp[en] at qn) qd
 refine ⟨f'.points R rp,?_,(f.same f' v.bd qd bn eq u R rp).le⟩
 rw[<-f'.zLR qd qn]
 exact all f'
end Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]} {a p k M:I->ℕ}
theorem Seal.restrict (v:Seal g B d e P Q a k) (t:I-> Prop):
  Seal g B d e (fun i:Subtype t=>P i) (fun i=>Q i) (fun i=>a i)
   (fun i=>k i):=by
 intro i
 obtain ⟨z,zd,zg,eq,top,ze⟩:=v i
 exact ⟨z,zd,zg,eq,top,fun j=>ze j⟩
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w V c:ℕ}
theorem zUC [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i<= M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V-> B.map (evalRingHom 0)≠0/\Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=wtp m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<= R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0<=(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.wme m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.wo6 m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.wk3 m pos h rp mr (by simpa [vv] using up))
 have cov:=trial.covered v.pq pm η
 rw[eq] at cov ⊢
 refine tangent (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ (trial.upper v m pos h rp vn ln lu) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem uBO3 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,p i<= M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V-> B.map (evalRingHom 0)≠0/\Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).zUC (fun i=>i.property) (fun i=>pm i) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
end Inputs
section
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w V c u:ℕ}
def demand (a p:I->ℕ) (V c:ℕ):I->ℕ:=fun i=>a i+V+c*p i
structure Repair (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a p:I->ℕ) (w V c u:ℕ):Prop where
 trial:Trial h 4 P Q p w
 hdeg:h.natDegree=4
 bdeg:B.natDegree<= e
 rn:resultant h B 4 e ≠0
 prim:h.map (evalRingHom 0)≠0\/(u=0/\B.map (evalRingHom 0)≠0)
 extra:0< V-> u=0/\B.map (evalRingHom 0)≠0
 qn: ∀i,Q i≠0
 pq: ∀i,(P i).eval 0≠0\/(Q i).eval 0≠0
 fn: ∀i,form h 4 (P i) (Q i)≠0
 eq: ∀i,a i=(form h 4 (P i) (Q i)).rootMultiplicity 0
 raw: ∀i,X^(3*a i+V)∣form B e (P i) (Q i)
 fix:0< c-> ∃ A:L[X][X],(0< V-> C X∣A)/\(C (X^u)*B+h*A).natDegree<= e/\
  ∀i,0< p i-> X^(3*a i+V+c)∣form (C (X^u)*B+h*A) e (P i) (Q i)
namespace Repair
variable (r:Repair h B e P Q a p w V c u)
include r
theorem deg:(C (X^u)*B).natDegree<= e:=
 (natDegree_C_mul_le _ _).trans r.bdeg
theorem raw' (i:I):X^(3*a i+V)∣form (C (X^u)*B) e (P i) (Q i):=by
 have eq:form (C (X^u)*B) e (P i) (Q i)=X^u*form B e (P i) (Q i):=by
  simp only[form,coeff_C_mul,Finset.mul_sum,mul_assoc]
 rw[eq];exact dvd_mul_of_dvd_right (r.raw i) _
theorem same {i j:I} (meet:(P i*Q j-Q i*P j).eval 0=0):p i=p j:=by
 rcases r.trial with h0|⟨T,_,_,hp⟩
 ·rw[h0,h0]
 rw[hp,hp]
 rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
 split<;>split
 ·rfl
 ·rename_i u v
  have q:(Q i).eval 0≠0:=by
   rcases r.pq i with h|h
   ·exact right_ne_zero_of_mul (u ▸ h)
   exact h
  rw[u,mul_comm (T.eval 0),mul_assoc] at meet
  exact (v (mul_left_cancel₀ q meet.symm)).elim
 ·rename_i u v
  have q:(Q j).eval 0≠0:=by
   rcases r.pq j with h|h
   ·exact right_ne_zero_of_mul (v ▸ h)
   exact h
  rw[v,<-mul_assoc,mul_comm ((Q i).eval 0)] at meet
  exact (u (mul_right_cancel₀ q meet)).elim
 ·rfl
theorem patched (i:I):
  ∃ B':L[X][X],B'.natDegree<= e/\h∣B'-C (X^u)*B/\
   (0< V-> B'.map (evalRingHom 0)=(C (X^u)*B).map (evalRingHom 0))/\
   ∀j:I,(P i*Q j-Q i*P j).eval 0=0->
    X^(2*a j+demand a p V c j)∣form B' e (P j) (Q j):=by
 by_cases no:c=0\/p i=0
 ·refine ⟨_,r.deg,by simp,fun _=>rfl,?_⟩
  intro j meet
  rw[demand,<-r.same meet,show c*p i=0 from mul_eq_zero.mpr no,
   show 2*a j+(a j+V+0)=3*a j+V by omega]
  exact r.raw' j
 push Not at no
 obtain ⟨A,ax,deg,pay⟩:=r.fix (Nat.pos_of_ne_zero no.1)
 refine ⟨_,deg,by simp,?_,?_⟩
 ·intro hn
  obtain ⟨z,rfl⟩:=ax hn
  simp
 intro j meet
 have pj:p j=1:=by
  rcases r.trial with h0|⟨T,_,_,hp⟩
  ·exact (no.2 (h0 i)).elim
  rw[<-r.same meet,hp]
  split
  ·rfl
  rename_i neg
  exact (no.2 (by rw[hp,if_neg neg])).elim
 rw[demand,pj,mul_one,show 2*a j+(a j+V+c)=3*a j+V+c by omega]
 exact pay j (by omega)
end Repair
end
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem inputs (cap:∀i,3*a i+V+c*p i<= M i):
  Inputs h (C (X^u)*B) 4 e P Q a (demand a p V c) M:=by
 refine ⟨r.hdeg.le,?_,r.deg,?_,?_,r.qn,r.pq,r.fn,r.eq,?_,?_⟩
 ·intro hn;have hd:=r.hdeg;simp[hn] at hd
 ·rw[resultant_C_mul_right]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) r.rn
 ·rcases r.prim with h|⟨z,h⟩
  ·exact Or.inl h
  ·exact Or.inr (by simpa [z])
 ·intro i
  unfold demand;have hi:=cap i;omega
 ·intro i
  obtain ⟨A,ad,dv,_,hits⟩:=r.patched i
  exact ⟨A,ad,dv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
theorem tariff [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i<= M i) (pm:∀i,p i<= M i)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have fr (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0/\
   Seal h (C (X^u)*B) 4 e P Q a (demand a p V c):=by
  obtain ⟨eq,bn⟩:=r.extra hv
  refine ⟨by simpa [eq] using bn,?_⟩
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have pay:=v.uBO3 pm r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,<-pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[ct] at pay
 push_cast at pay
 exact pay
end Repair
section
variable {I A:Type} [Fintype I] {P Q:I-> L[X]} {M p:I->ℕ}
variable {s:Finset A} {r:I-> A}
theorem xUF (rs:∀i,r i∈s) (v:I->ℝ):
  (∑i,v i)=∑l∈s,∑i,if r i=l then v i else 0:=by
 rw[Finset.sum_comm]
 exact Finset.sum_congr rfl fun i _=>by simp[rs i]
theorem palette (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (pos:∀i,0< M i) (rs:∀i,r i∈s)
  (same:∀i j,r i=r j↔(P i*Q j-Q i*P j).eval 0=0)
  (b:A->ℝ) (v:I->ℝ):
  0<=(∑l∈s,b l^2)+2*(∑i,v i*b (r i))+∑i,v i*(∑j,kernel P Q M i j*v j):=by
 let c:A->ℝ:=fun l=>∑i,if r i=l then v i else 0
 have act (i:I):row (tie P Q M 0) v i=c (r i):=by
  apply Finset.sum_congr rfl
  intro j _
  simp only[tie,pos,true_and,Nat.zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
   <-same,show r j=r i↔r i=r j from eq_comm]
 have fi:fee (tie P Q M 0) v Finset.univ=∑l∈s,c l^2:=by
  simp only[fee,act]
  rw[xUF rs]
  apply Finset.sum_congr rfl
  intro l _
  rw[sq]
  change _=(∑i,if r i=l then v i else 0)*c l
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hy:r i=l<;>simp[hy]
 have bi:(∑i,v i*b (r i))=∑l∈s,c l*b l:=by
  rw[xUF rs]
  apply Finset.sum_congr rfl
  intro l _
  unfold c
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hy:r i=l<;>simp[hy]
 apply le_trans _ (add_le_add_right (initial P Q M pq v) _)
 rw[fi,bi,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 exact Finset.sum_nonneg fun l _=>by nlinarith [sq_nonneg (b l+c l)]
end
section
variable {I:Type} [Fintype I] {D:I-> I->ℝ} {a p v:I->ℝ}
theorem hue (v:I->ℝ) (sym:∀i j,D i j=D j i)
  (ve:∀i,potential D v i=a i)
  (c r m η ζ z n:ℝ)
  (cap:∑i,v i*p i<= m)
  (bill:∑i,(3*a i+c)*v i<=r)
  (le:c<=6*η+6*ζ)
  (lev:(c-6*ζ)*(∑i,v i*p i)<=(c-6*ζ)*(∑i,v i))
  (cov:∀t:I->ℝ,0<=(η+ζ)^2+n*ζ^2+2*(∑i,t i*(η*p i+ζ))+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i+6*z*ζ*Fintype.card I-
   3*((η+ζ)^2+n*ζ^2)+(c-6*η-6*ζ)*m<= r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have act (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[<-ve i,potential,t,mul_sub,Finset.sum_sub_distrib,<-Finset.sum_mul,mul_comm z]
 have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[<-ve]
  apply Finset.sum_congr rfl
  intro j _
  rw[sym i j,mul_comm]
 have cost:(∑i,(3*a i+c)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i):=by
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have residual:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have eq (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[act];unfold t;ring
  simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,av]
  ring
 have hit:(∑i,t i*(η*p i+ζ))=
   η*(∑i,v i*p i)+ζ*(∑i,v i)-η*z*(∑i,p i)-ζ*z*(Fintype.card I:ℝ):=by
  simp only[<-show (∑_i:I,(1:ℝ))=Fintype.card I by simp,Finset.mul_sum,
   <-Finset.sum_add_distrib,<-Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold t;ring
 have pay:=cov t
 rw[hit,residual] at pay
 rw[cost] at bill
 linarith only[pay,bill,lev,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr le)]
end
section
variable {I A:Type} [Fintype I] {h B:L[X][X]} {e:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w c:ℕ}
structure Cluster (P Q:I-> L[X]) (p:I->ℕ) (n:ℕ) where
 y:I-> L
 cols:Finset L
 root:L
 c0:root∈cols
 nc:cols.card<= n+1
 mem: ∀i,y i∈cols
 match': ∀i,p i=if y i=root then 1 else 0
 same: ∀i j,y i=y j↔(P i*Q j-Q i*P j).eval 0=0
theorem Cluster.gram {n:ℕ} (u:Cluster P Q p n)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (pos:∀i,0< M i) (η ζ:ℝ) (v:I->ℝ):
  0<=(η+ζ)^2+(n:ℝ)*ζ^2+2*(∑i,v i*(η*p i+ζ))+∑i,v i*(∑j,kernel P Q M i j*v j):=by
 let b:=fun x=>if x=u.root then η+ζ else ζ
 have act (i:I):b (u.y i)=η*p i+ζ:=by
  simp only[u.match',b]
  split<;>simp
 have pay:=palette pq pos u.mem u.same b v
 simp only[act] at pay
 have nc:(u.cols.erase u.root).card<= n:=by
  rw[Finset.card_erase_of_mem u.c0]
  have:=u.nc
  omega
 have ncr:((u.cols.erase u.root).card:ℝ)<= n:=by exact_mod_cast nc
 apply pay.trans
 apply add_le_add_left
 apply add_le_add_left
 rw[<-Finset.add_sum_erase _ _ u.c0]
 have b0:b u.root=η+ζ:=by simp[b]
 rw[b0]
 apply add_le_add_right
 have eq:(∑x∈u.cols.erase u.root,b x^2)=∑_x∈u.cols.erase u.root,ζ^2:=by
  exact Finset.sum_congr rfl fun x hx=>by simp[b,(Finset.mem_erase.mp hx).1]
 rw[eq,Finset.sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right ncr (sq_nonneg _)
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w c n:ℕ}
theorem hue51 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (trial:Trial g d P Q p w) (u:Cluster P Q p n)
  (ks:∀i,k i=a i+c)
  (η ζ z:ℝ) (le:(c:ℝ)<=6*η+6*ζ)
  (exceed:(6*ζ<=(c:ℝ))\/∀i,p i=0-> a i=0):
  6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)+6*z*ζ*Fintype.card I-
   3*((η+ζ)^2+(n:ℝ)*ζ^2)+((c:ℝ)-6*η-6*ζ)*w<=
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=wtp m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<= R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn (v.exacts m pos h rp mr) (v.wme m pos h r rp mr)
  (v.wk3 m pos h rp mr)
 have ul:∑i,l i*p i<=(w:ℝ):=by
  have q:=trial.upper v m pos h rp (u:=0) le_rfl ln (by simp only[add_zero];exact lu)
  simpa using q
 have cov:=u.gram v.pq pos η ζ
 rw[eq] at cov ⊢
 refine hue (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ _ ul ?_ le ?_ cov
 ·apply le_trans _ (lc.trans (credit h r v.bd v.rn).2.ge)
  apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 rcases exceed with hle|hzero
 ·apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hle)
  apply Finset.sum_le_sum
  intro i _
  rw[u.match']
  split<;>simp[ln i]
 apply le_of_eq
 congr 1
 apply Finset.sum_congr rfl
 intro i _
 by_cases hit:u.y i=u.root
 ·simp[u.match',hit]
 have z:a i=0:=hzero i (by simp[u.match',hit])
 have zer:l i=0:=by
  rcases (ln i).eq_or_lt with q|q
  ·exact q.symm
  have positive:0<(Point.paths m).run (v.tag m pos) l (v.tag m pos i):=
   lt_of_lt_of_le (mul_pos ((Point.paths m).self _) q) (Finset.single_le_sum
    (f:=fun j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j)*l j)
    (fun j _=>mul_nonneg ((Point.paths m).nn _ _) (ln j)) (Finset.mem_univ _))
  simp[lv,z] at positive
 simp[zer]
end Inputs
section
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w c u b:ℕ}
structure Wall (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a:I->ℕ):Prop where
 hd:h.natDegree=4
 bd:B.natDegree<= e
 rn:resultant h B 4 e ≠0
 qn: ∀i,Q i≠0
 pq: ∀i,(P i).eval 0≠0\/(Q i).eval 0≠0
 fn: ∀i,form h 4 (P i) (Q i)≠0
 eq: ∀i,a i=(form h 4 (P i) (Q i)).rootMultiplicity 0
def shade (a:I->ℕ) (d:ℕ):I->ℕ:=fun i=>a i-d
theorem uAe3 (Q:L[X][X]) (n:ℕ) (u v t:L[X]):
  form (C t*Q) n u v=t*form Q n u v:=by
 simp only[form,coeff_C_mul,Finset.mul_sum,mul_assoc]
theorem uAjG {u:L[X]} (un:u≠0) (n:ℕ):
  (X^n*u).rootMultiplicity 0=u.rootMultiplicity 0+n:=by
 simpa [mul_comm u] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=n) un
namespace Wall
variable (v:Wall h B e P Q a)
include v
theorem hn:h≠0:=by intro he;have:=v.hd;rw[he,natDegree_zero] at this;omega
theorem reduce (fac:h=C (X^d)*H):
  Wall H B e P Q (shade a d)/\(∀i,a i=shade a d i+d)/\
  (resultant h B 4 e).rootMultiplicity 0=(resultant H B 4 e).rootMultiplicity 0+d*e:=by
 have fn(i:I):form H 4 (P i) (Q i)≠0:=by
  have:=v.fn i
  rw[fac,uAe3] at this
  exact right_ne_zero_of_mul this
 have eq(i:I):a i=(form H 4 (P i) (Q i)).rootMultiplicity 0+d:=by
  rw[v.eq,fac,uAe3,uAjG (fn i)]
 have hn:=v.hn
 rw[fac] at hn
 have hd:=v.hd
 rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) (right_ne_zero_of_mul hn),
  natDegree_C,zero_add] at hd
 have rn:=v.rn
 rw[fac,resultant_C_mul_left,<-pow_mul] at rn
 have nr:=right_ne_zero_of_mul rn
 refine ⟨⟨hd,v.bd,nr,v.qn,v.pq,fn,fun i=>by rw[shade,eq];omega⟩,
  fun i=>by rw[shade,eq];omega,?_⟩
 rw[fac,resultant_C_mul_left,<-pow_mul,uAjG nr]
end Wall
end
section
variable {I:Type} {P Q:I-> L[X]} {a p:I->ℕ}
lemma xR8 (f:L[X]) (x:L) (v:f.eval x=0) (d:f.derivative.eval x=0):
  (X-C x)^2∣f:=by
 obtain ⟨P,e⟩:=dvd_iff_isRoot.mpr (show IsRoot f x from v)
 rw[e,derivative_mul] at d
 simp at d
 rw[e,pow_two]
 exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr d)
theorem qbR (f:L[X]) (x:L) (fn:f≠0) (fd:f.natDegree<=5)
  (fr:(X-C x)^3∣f):
  (∃y,∀z,f.eval z=0-> z=x\/z=y)\/
  ((∃s:Finset L,x∈s/\s.card<=3/\∀z,f.eval z=0-> z∈s)/\
    ∀z,f.eval z=0-> z≠x-> f.derivative.eval z≠0):=by
 obtain ⟨g,e⟩:=fr
 have gn:g≠0:=right_ne_zero_of_mul (e ▸ fn)
 have gd:g.natDegree<=2:=by
  rw[e,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) gn,
   natDegree_pow,natDegree_X_sub_C] at fd
  omega
 by_cases light:∀z,f.eval z=0-> z≠x-> f.derivative.eval z≠0
 ·right
  refine ⟨⟨insert x g.roots.toFinset,Finset.mem_insert_self _ _,?_,?_⟩,light⟩
  ·have h:=g.roots.toFinset_card_le
   have u:=g.card_roots'
   have c:=Finset.card_insert_le x g.roots.toFinset
   omega
  intro z fz
  simp[e,sub_eq_zero] at fz
  exact Finset.mem_insert.mpr (fz.imp_right fun h=>Multiset.mem_toFinset.mpr ((mem_roots gn).mpr h))
 push Not at light
 obtain ⟨y,fy,yx,yd⟩:=light
 have gdv:(X-C y)^2∣g:=by
  have cp:IsCoprime (X-C y) (X-C x):=(irreducible_X_sub_C y).coprime_iff_not_dvd.mpr
   (fun h=>yx (by simpa [IsRoot,sub_eq_zero] using dvd_iff_isRoot.mp h))
  have w:=xR8 _ _ fy yd
  rw[e] at w
  exact cp.pow.dvd_of_dvd_mul_left w
 obtain ⟨t,te⟩:=gdv
 have tn:t≠0:=right_ne_zero_of_mul (te ▸ gn)
 have td:t.natDegree=0:=by
  rw[te,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) tn,
   natDegree_pow,natDegree_X_sub_C] at gd
  omega
 left
 refine ⟨y,?_⟩
 have u:=eq_C_of_natDegree_eq_zero td
 have nz:t.coeff 0≠0:=by intro he;exact tn (by rw[u,he,map_zero])
 intro z fz
 rw[e,te,u] at fz
 simpa [nz,sub_eq_zero] using fz
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end UnitBlockDarbouxPushResidues51
section UnitBlockDarbouxPushTaylor51
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>Ext L
local notation "ι" =>emb L
section
variable {I:Type} [Fintype I] (P Q:I-> L[X]) (M:I->ℕ)
set_option maxHeartbeats 630000 in
theorem uCOP (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (c:I->ℝ):fee (tie P Q M 0) c Finset.univ+fee (tie P Q M 1) c Finset.univ <=
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=2+∑i,M i
 have bi (i:I):M i<=b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[<-Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[znT P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 let f:=fun n=>fee (tie P Q M n) c Finset.univ
 have h:(∑n∈({0,1}:Finset ℕ),f n) <= ∑n∈Finset.range b,f n:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  ·intro n hn
   simp only[Finset.mem_insert,Finset.mem_singleton] at hn
   apply Finset.mem_range.mpr
   unfold b
   omega
  ·intro n _ _
   exact zed (tie P Q M n) c (swap P Q M n) (merge P Q M n pq)
    _ (fun _ _ _ _=>Finset.mem_univ _)
 rw[Finset.sum_pair (by decide:0≠(1:ℕ))] at h
 exact h
end
section
variable {I:Type} [Fintype I] {P Q:I-> L[X]} {M p:I->ℕ}
def uwB (P Q:I-> L[X]) (p:I->ℕ):Prop:=
 ∀i j,p i=1->p j=1->X^2∣P i*Q j-Q i*P j
def wuQ (P Q:I-> L[X]) (p:I->ℕ) (k:ℕ):Prop:=
 ∃S:Finset L,S.card<=k/\∃l:I->L,(∀i,p i=1->l i∈S)/\
   ∀i j,p i=1->p j=1->l i=l j->X^2∣P i*Q j-Q i*P j
theorem uwB.fan (sh:uwB P Q p):wuQ P Q p 1:=
 ⟨{0},by simp,fun _=>0,fun _ _=>by simp,fun i j u v _=>sh i j u v⟩
theorem wuQ.restrict {k:ℕ} (sh:wuQ P Q p k) (r:I->Prop):
 wuQ (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) k:=by
 obtain ⟨S,h,l,u,w⟩:=sh
 exact ⟨S,h,fun i=>l i,fun i=>u i,fun i j=>w i j⟩
private theorem uAut (r:I->I->Prop) [DecidableRel r] (u:I->ℝ)
  (sy:∀{i j},r i j-> r j i) (tr:∀{i j k},r i j-> r j k-> r i k)
  (p:I->ℕ) (pp:∀i,p i=0\/p i=1)
  (cp:∀i j,p i=1-> r i j->p j=1) (l:I->L)
  (gr:∀i j,p i=1->p j=1->l i=l j-> r i j)
  (a:ℝ) (s:Finset I) (cl:∀i∈s,∀j,r i j->j∈s)
  (S:Finset L) (hit:∀i∈s,p i=1->l i∈S):
  0<=(S.card:ℝ)*a^2+2*a*(∑i∈s,u i*p i)+fee r u s:=by
 induction s using Finset.strongInductionOn generalizing S with
 | _ s ih=>
 by_cases h:∃i∈s,p i=1
 case neg=>
  have e:(∑i∈s,u i*p i)=0:=Finset.sum_eq_zero fun i hi=>by
   rw[(pp i).resolve_right (fun z=>h ⟨i,hi,z⟩),Nat.cast_zero,mul_zero]
  rw[e,mul_zero,add_zero]
  exact add_nonneg (by positivity) (zed r u sy tr s cl)
 obtain ⟨i,hi,ip⟩:=h
 have ii:=gr i i ip ip rfl
 have sub:s.filter (fun j=>¬r i j)⊂s:=
  ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
 have aux:=ih _ sub (retained r tr sy i s cl) (S.erase (l i)) (by
  intro j hj jp
  obtain ⟨hj,n⟩:=Finset.mem_filter.mp hj
  exact Finset.mem_erase.mpr ⟨fun y=>n (gr i j ip jp y.symm),hit j hj jp⟩)
 have eq:(∑j∈s.filter (r i),u j*p j)=row r u i:=by
  have e:(s.filter (r i))=Finset.univ.filter (r i):=by
   ext j
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   exact ⟨And.right,fun v=>⟨cl i hi j v,v⟩⟩
  rw[e,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split
  ·rename_i v
   simp[cp i j ip v]
  ·rfl
 have card:(S.card:ℝ)=((S.erase (l i)).card:ℝ)+1:=by
  exact_mod_cast (Finset.card_erase_add_one (hit i hi ip)).symm
 rw[detach r u sy tr s cl i hi,<-Finset.sum_filter_add_sum_filter_not s (r i),eq,card]
 linarith only[aux,sq_nonneg (a+row r u i)]
theorem ux5 {g:L[X][X]} {d w k:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (pm:∀i,2*p i<= M i) (sh:wuQ P Q p k) (nk:k=1\/k=5\/k=3\/k=2) (η:ℝ) (u:I->ℝ):
  0<=η^2*((k:ℝ)/(k+1))+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have eq:∃x:L,∀i,p i=1->(P i).eval 0=x*(Q i).eval 0:=by
  rcases t with h|⟨T,_,_,e⟩
  ·exact ⟨0,fun i hi=>by simp[h] at hi⟩
  exact ⟨T.eval 0,fun i hi=>by by_contra ne;simp[e,ne] at hi⟩
 obtain ⟨x,hx⟩:=eq
 have pp(i:I):p i=0\/p i=1:=by
  rcases t with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw[e];split <;>simp
 have cp(n:ℕ)(i j:I)(ip:p i=1)(s:tie P Q M n i j):p j=1:=by
  rcases t with h|⟨T,_,_,e⟩
  ·simp[h] at ip
  have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
  have nz:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (hi ▸ o)
   exact o
  have b:X∣P i*Q j-Q i*P j:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) s.2.2
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,
    sub_eq_zero,mul_comm _ ((Q i).eval 0),mul_assoc] at b
  rw[e,if_pos (mul_left_cancel₀ nz b).symm]
 have one(a:ℝ):0<=1*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M 0) u Finset.univ:=by
  have ac:=uAut (tie P Q M 0) u (swap P Q M 0) (merge P Q M 0 pq) p pp (cp 0)
    (fun _=>(0:L)) (by
     intro i j ip jp _
     have:=pm i
     have:=pm j
     refine ⟨by omega,by omega,?_⟩
     rw[zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hx i ip,hx j jp]
     ring) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {0} (fun _ _ _=>by simp)
  simpa only [Finset.card_singleton,Nat.cast_one] using ac
 obtain ⟨S,sk,l,s,gr⟩:=sh
 have two(a:ℝ):0<=(k:ℝ)*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M 1) u Finset.univ:=by
  have ac:=uAut (tie P Q M 1) u (swap P Q M 1) (merge P Q M 1 pq) p pp (cp 1)
    l (by
     intro i j ip jp eq
     have:=pm i
     have:=pm j
     exact ⟨by omega,by omega,gr i j ip jp eq⟩) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) S
     (fun i _=>s i)
  linarith only[ac,mul_le_mul_of_nonneg_right (show (S.card:ℝ)<=k by exact_mod_cast sk) (sq_nonneg a)]
 have v:=uCOP P Q M pq u
 rcases nk with h|h|h|h<;>subst k<;>norm_num at two ⊢
 ·linarith only[v,one (η/2),two (η/2)]
 ·linarith only[v,one (5*η/6),two (η/6)]
 ·linarith only[v,one (3*η/4),two (η/4)]
 ·linarith only[v,one (2*η/3),two (η/3)]
end
section
variable {I:Type} {g B:L[X][X]} {d e w:ℕ} {P Q:I-> L[X]} {a p k M:I->ℕ} {W:ℝ}
def u3j (g:L[X][X]) (d:ℕ) (P Q:I-> L[X]) (p:I->ℕ) (w:ℕ) (W:ℝ):Prop:=
 (w:ℝ)<=W\/(0<=W/\∀i,p i=1->∃T:L[X],form g d T 1≠0/\((form g d T 1).rootMultiplicity 0:ℝ)<=2*W/\
  ∀j,p j=1->X^2∣T*Q j-P j)
theorem u3j.restrict (u:u3j g d P Q p w W) (r:I->Prop):
 u3j g d (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) w W:=by
 rcases u with h|⟨nn,q⟩
 ·exact .inl h
 refine .inr ⟨nn,fun i hi=>?_⟩
 obtain ⟨T,h,k,e⟩:=q i hi
 exact ⟨T,h,k,fun j=>e j⟩
theorem Trial.uD0K [Fintype I] [Infinite L] (t:Trial g d P Q p w)
  (pm:∀i,2*p i<= M i) (b:u3j g d P Q p w W)
  (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
  (h:Fac m g d) {R:ℝ} (rp:0< R)
  {u:ℝ} (un:0<= u) {r:I->ℝ} (rn:∀i,0<= r i)
  (ru:∀s,(Point.paths m).run (v.tag m pos) r s <=
    m.val h.z+u+∑j,s.depth (h.points R rp j)):
  ∑i,r i*p i<= W+u:=by
 rcases b with bw|⟨nn,u'⟩
 ·exact (t.upper v m pos h rp un rn ru).trans (by gcongr)
 by_cases zero:∀i,p i=0
 ·simp[zero,add_nonneg nn un]
 push Not at zero
 obtain ⟨j,nj⟩:=zero
 have pp(i:I):p i=0\/p i=1:=by
  rcases t with a|⟨_,_,_,e⟩
  ·exact .inl (a i)
  rw[e];split <;>simp
 obtain ⟨T,tn,td,eq⟩:=u' j ((pp j).resolve_left nj)
 let s:Point m:=⟨⟨ι T,ι 1,wfU.pol m _,wfU.pol m _,
   Or.inr (normalized m (by simp))⟩,2,by norm_num⟩
 have ns:form (g.map ι) d s.pt.x s.pt.y≠0:=by
  change form (g.map ι) d (ι T) (ι 1)≠0
  rw[<- form_map];exact zVX tn
 have q:m.val h.z+∑j,s.depth (h.points R rp j)<=2*W:=by
  apply (h.upper _ _ rp ns).trans
  change m.val (form (g.map ι) d (ι T) (ι 1))<=_
  rw[<-form_map,m.pol tn];exact td
 have y:2*(∑i,r i*p i)<=(Point.paths m).run (v.tag m pos) r s:=by
  rw[Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm (r i),<-mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rn i)
  rcases pp i with h0|h1
  ·simpa [h0] using (Point.paths m).nn s (v.tag m pos i)
  have two:(2:ℝ)<=(M i:ℝ):=by exact_mod_cast (show 2<=M i by have:=pm i;omega)
  rw[h1,Nat.cast_one,mul_one]
  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,two,?_⟩
  change wfU m (ι T*ι (Q i)-ι 1*ι (P i)) 2
  rw[<-map_mul,<-map_mul,<-map_sub,one_mul]
  simpa using zbC m (eq i h1)
 linarith only[y,ru s,q,un]
end
section
variable {I:Type} [Fintype I] {D:I-> I->ℝ} {p a v:I->ℝ}
theorem u1G (v:I->ℝ) (sym:∀i j,D i j=D j i)
  (ve:∀i,potential D v i=a i)
  (c r m η z ρ:ℝ)
  (cap:∑i,v i*p i<= m)
  (bill:∑i,(3*a i+c*p i)*v i<=r)
  (le:c<=6*η)
  (cov:∀t:I->ℝ,0<=η^2*ρ+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i-3*η^2*ρ+(c-6*η)*m<= r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have act (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[<-ve i,potential,t,mul_sub,Finset.sum_sub_distrib,<-Finset.sum_mul,mul_comm z]
 have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[<-ve]
  apply Finset.sum_congr rfl
  intro j _
  rw[sym i j,mul_comm]
 have cost:(∑i,(3*a i+c*p i)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i*p i):=by
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have residual:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have eq (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[act];unfold t;ring
  simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,av]
  ring
 have hit:(∑i,t i*p i)=(∑i,v i*p i)-z*(∑i,p i):=by
  simp only[t,sub_mul,Finset.sum_sub_distrib,<-Finset.mul_sum]
 have pay:=cov t
 rw[hit,residual] at pay
 rw[cost] at bill
 linarith only[pay,bill,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr le)]
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w V c:ℕ}
theorem uDhy [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i<= M i) {m:ℕ} {W:ℝ} (sh:wuQ P Q p m) (nk:m=1\/m=5\/m=3\/m=2) (b:u3j g d P Q p w W) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V-> B.map (evalRingHom 0)≠0/\Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=wtp m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<= R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0<=(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.wme m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.wo6 m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.wk3 m pos h rp mr (by simpa [vv] using up))
 have cov:=ux5 trial v.pq pm sh nk η
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (trial.uD0K pm b v m pos h rp vn ln lu) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem uDhq [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i<= M i) {m:ℕ} {W:ℝ} (sh:wuQ P Q p m) (nk:m=1\/m=5\/m=3\/m=2) (b:u3j g d P Q p w W) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V-> B.map (evalRingHom 0)≠0/\Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).uDhy (fun i=>i.property) (fun i=>pm i) (sh.restrict r) nk (b.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
end Inputs
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I-> L[X]} {a p k M:I->ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem uBO5 [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i<= M i) (pm:∀i,2*p i<= M i) {m:ℕ} {W:ℝ} (sh:wuQ P Q p m) (nk:m=1\/m=5\/m=3\/m=2) (b:u3j h 4 P Q p w W)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
  <= ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have fr (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0/\
   Seal h (C (X^u)*B) 4 e P Q a (demand a p V c):=by
  obtain ⟨eq,bn⟩:=r.extra hv
  refine ⟨by simpa [eq] using bn,?_⟩
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have pay:=v.uDhq pm sh nk b r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,<-pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[ct] at pay
 push_cast at pay
 exact pay
end Repair
section
variable {I:Type} {P Q:I-> L[X]} {a p:I->ℕ}
structure Paint (P Q:I-> L[X]) (p:I->ℕ) (H:L[X][X]) (x:L) (d:ℕ) where
 y:I-> L
 f:L[X]
 n:f≠0
 b:f.natDegree<=5
 c:(X-C x)^3∣f
 v:d=1-> f.derivative=H.map (evalRingHom 0)
 t:d≠1-> f.derivative=0
 pt: ∀i,(P i).eval 0=y i*(Q i).eval 0/\(Q i).eval 0≠0/\f.eval (y i)=0
 hit: ∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0
namespace Paint
variable {H B:L[X][X]} {x:L} {d e:ℕ} (u:Paint P Q p H x d)
theorem agree (i:I):p i=if u.y i=x then 1 else 0:=by
 rw[u.hit,(u.pt i).1,mul_left_inj' (u.pt i).2.1]
theorem same (i j:I):u.y i=u.y j↔(P i*Q j-Q i*P j).eval 0=0:=by
 rw[eval_sub,eval_mul,eval_mul,sub_eq_zero,(u.pt i).1,(u.pt j).1,mul_assoc,
   mul_left_comm ((Q i).eval 0),mul_left_inj' (mul_ne_zero (u.pt i).2.1 (u.pt j).2.1)]
theorem unique (fd:u.f.derivative=0) (i:I):u.y i=x:=by
 obtain ⟨g,e₁⟩:=u.c
 have e:g.eval x=0:=by
  let l:=X-C x
  have ne:l^2≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
  have h:l^2*(g+l*g.derivative)=0:=by
   rw[e₁,show (X-C x)^3=l^2*l by unfold l;ring,
    mul_assoc,derivative_mul,udk.uc9,derivative_mul] at fd
   simpa [l] using fd
  have g1:=(mul_eq_zero.mp h).resolve_left ne
  simpa [l] using congrArg (fun q:L[X]=>q.eval x) g1
 by_contra neq
 have dx:(X-C x)^4∣u.f:=by
  rw[e₁,show (4:ℕ)=3+1 by decide,pow_add,pow_one]
  exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr e)
 have dy:=xR8 _ _ (u.pt i).2.2 (by rw[fd,eval_zero])
 have cp:IsCoprime (X-C x) (X-C (u.y i)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
   (fun h=>Ne.symm neq (by simpa [IsRoot,sub_eq_zero] using dvd_iff_isRoot.mp h))
 have mn:=natDegree_le_of_dvd (cp.pow.mul_dvd dx dy) u.n
 rw[natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
   natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at mn
 have:=u.b;omega
theorem xhe (fd:d=1) (v:Wall H B e P Q a) (i:I) (nz:u.f.derivative.eval (u.y i)≠0):
  a i=0:=by
 rw[v.eq]
 apply rootMultiplicity_eq_zero
 have q:(Q i).eval 0≠0:=(u.pt i).2.1
 change (form H 4 (P i) (Q i)).eval 0≠0
 rw[u.v fd] at nz
 rw[<-coe_evalRingHom,form_map,coe_evalRingHom,wlv _ _ _ _ q (natDegree_map_le.trans v.hd.le),
  (u.pt i).1,mul_div_cancel_right₀ _ q]
 exact mul_ne_zero (pow_ne_zero _ q) nz
include u
theorem classes (v:Wall H B e P Q a):
  (d=1/\(Nonempty (Cluster P Q p 1)\/(Nonempty (Cluster P Q p 2)/\∀i,p i=0-> a i=0)))\/
  (d≠1/\Nonempty (Cluster P Q p 0)/\∀i,p i=1):=by
 by_cases fd:d=1
 case neg=>
  have root:=u.unique (u.t fd)
  exact Or.inr ⟨fd,⟨⟨u.y,{x},x,by simp,by simp,by simp[root],u.agree,u.same⟩⟩,
   by simp[u.agree,root]⟩
 left
 refine ⟨fd,?_⟩
 rcases qbR u.f x u.n u.b u.c with ⟨y,h⟩|⟨⟨s,hs,n,sf⟩,raw⟩
 ·have card:({x,y}:Finset L).card<=1+1:=by
   have:=Finset.card_insert_le x ({y}:Finset L)
   simpa using this
  left
  refine ⟨⟨u.y,{x,y},x,by simp,card,?_,u.agree,u.same⟩⟩
  exact fun i=>by simpa using h _ (u.pt i).2.2
 right
 refine ⟨⟨⟨u.y,s,x,hs,n,fun i=>sf _ (u.pt i).2.2,u.agree,u.same⟩⟩,?_⟩
 intro i hi
 rw[u.agree] at hi
 exact u.xhe fd v i (raw _ (u.pt i).2.2 (by simpa using hi))
end Paint
end
section
variable {I:Type} {P Q:I-> L[X]} {a p:I->ℕ}
variable {h H:L[X][X]} {A B D:L[X]} {w d:ℕ} {x:L}
theorem qED (src:h=C A*X^4+C B*X^2+C D) (u v:L[X]):
  h.eval (u+v)=h.eval u+(A*v^4+B*v^2):=by
 simp only[src,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 have ep:(u+v)^4=u^4+v^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,pow_mul,pow_mul]
 rw[ep,add_pow_char _ _ 2];ring
theorem xRn (src:h=C A*X^4+C B*X^2+C D)
  (thin:X^2∣B->¬X^4∣h.eval (C x)):
  ∃T:L[X],T.eval 0=x/\¬X^4∣h.eval T:=by
 by_cases bad:X^4∣h.eval (C x)
 case neg=>exact ⟨C x,eval_C,bad⟩
 refine ⟨C x+X,by simp,fun dvd=>thin ?_ bad⟩
 rw[qED src] at dvd
 have q:(X:L[X])^4∣B*X^2:=by
  exact (dvd_add_right (dvd_mul_of_dvd_right (dvd_refl _) A)).mp ((dvd_add_right bad).mp dvd)
 rw[show (4:ℕ)=2+2 by decide,pow_add] at q
 exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
theorem VVt (src:h=C A*X^4+C B*X^2+C D) (fac:h=C (X^d)*H):
  H=C (H.coeff 4)*X^4+C (H.coeff 2)*X^2+C (H.coeff 0):=by
 apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero d (X_ne_zero (R:=L))))
 have e(j:ℕ):(X:L[X])^d*H.coeff j=(C A*X^4+C B*X^2+C D).coeff j:=by
  rw[<-coeff_C_mul,<-fac,src]
 rw[<-fac,src,mul_add,mul_add,<-mul_assoc,<-mul_assoc (C (X^d)) (C (H.coeff 2)),
  <-map_mul,<-map_mul,<-map_mul,e,e,e]
 simp[coeff_C_mul,coeff_X_pow,coeff_C]
theorem zSd [Infinite L] (src:h=C A*X^4+C B*X^2+C D)
  (pr:h.map (evalRingHom 0)≠0) (x:L):
  ∃T:L[X],T.eval 0=x/\¬X^5∣h.eval T:=by
 by_contra! no
 have base:=no (C x) (by simp)
 have tilt (s:L):X^5∣A*(C s*X)^4+B*(C s*X)^2:=by
  have q:=no (C x+C s*X) (by simp)
  rw[qED src] at q
  exact (dvd_add_right base).mp q
 have one:X^5∣A*X^4+B*X^2:=by simpa using tilt 1
 obtain ⟨s,hs⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp at hs
 have n:s^4-s^2≠0:=by
  rw[show s^4-s^2=s^2*(s-1)^2 by linear_combination CharTwo.two_eq_zero (R:=L)*(s^3-s^2)]
  exact mul_ne_zero (pow_ne_zero _ hs.1) (pow_ne_zero _ (sub_ne_zero.mpr hs.2))
 have a5:X^5∣(A*C (s^4-s^2))*X^4:=by
  have d:=dvd_sub (tilt s) (dvd_mul_of_dvd_right one ((C s)^2))
  rwa [show A*(C s*X)^4+B*(C s*X)^2-C s^2*(A*X^4+B*X^2)=
   (A*C (s^4-s^2))*X^4 by rw[map_sub,map_pow,map_pow];ring] at d
 rw[show (5:ℕ)=1+4 by decide,pow_add,pow_one] at a5
 have an:=(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp a5
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_C] at an
 have a0:=(mul_eq_zero.mp an).resolve_right n
 have b3:X^3∣A*X^2+B:=by
  rw[show (5:ℕ)=3+2 by decide,pow_add,show A*X^4+B*X^2=(A*X^2+B)*X^2 by ring] at one
  exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp one
 have b0:=dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(3:ℕ)≠0)).trans
  (by simpa using b3:(X-C 0)^3∣A*X^2+B))
 simp[IsRoot] at b0
 have c0:=dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(5:ℕ)≠0)).trans
  (by simpa using base:(X-C 0)^5∣h.eval (C x)))
 simp[IsRoot,src,a0,b0] at c0
 apply pr
 simp[src,a0,b0,c0]
theorem wnq (hd:h.natDegree=4)
  (pm:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (input:∃T:L[X],T.eval 0=x/\¬X^(w+1)∣h.eval T):Trial h 4 P Q p w:=by
 obtain ⟨T,T₀,he⟩:=input
 have hn:h.eval T≠0:=by intro hz;exact he (hz ▸ dvd_zero _)
 have hc:(h.eval T).rootMultiplicity 0<= w:=by
  by_contra! h
  apply he
  simpa using (le_rootMultiplicity_iff (a:=(0:L)) hn).mp h
 exact Or.inr ⟨T,by rwa [wtf _ _ _ hd.le],by rwa [wtf _ _ _ hd.le],
  fun i=>by rw[T₀,pm]⟩
end
section
variable {I:Type} [Fintype I] {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w c u b:ℕ}
def zEs (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a:I->ℕ):Prop:=
 ∀x:L,∃A:L[X][X],(B+h*A).natDegree<= e/\
   ∀i,(P i).eval 0=x*(Q i).eval 0-> X^(3*a i+1)∣form (B+h*A) e (P i) (Q i)
theorem qbp (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:zEs h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (hi:c<=3*d+1):
  Inputs H B 4 e P Q (shade a d) (fun i=>shade a d i+c) (capW a p 0 1):=by
 obtain ⟨v',eq,_⟩:=v.reduce fac
 refine ⟨v'.hd.le,v'.hn,v'.bd,v'.rn,Or.inl pr,v'.qn,v'.pq,v'.fn,v'.eq,?_,?_⟩
 ·intro i
  unfold capW wuw
  have:=eq i
  omega
 intro i
 let y:=(P i).eval 0/(Q i).eval 0
 obtain ⟨A,deg,pay⟩:=fixed y
 refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
  fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
 intro j meet
 have act:(P j).eval 0=y*(Q j).eval 0:=by
  unfold y
  rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
  rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
 apply dvd_trans _ (pay j act)
 apply pow_dvd_pow
 have:=eq j
 dsimp only
 omega
end
section
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
  {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w c u b g:ℕ} {z:ℝ}
def debt (d:ℕ) (deep:Prop):ℝ:=
 if d=0 then 55/4 else if d=1 then 28 else if deep then 55/4*(3*(d:ℝ)-2)
 else if d=2 then 165/4 else 55/4*(3*(d:ℝ)-4)
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
variable {K:Type} [Field K] {g B:K[X][X]} {d e:ℕ}
theorem qkV (gd:g.natDegree<= d) (bd:B.natDegree<= e)
  (z:resultant g B d e=0):
  ∃p q:K[X][X],p.degree< d/\q.degree< e/\g*q+B*p=0/\(p=0-> q≠0):=by
  have r:=(Matrix.exists_mulVec_eq_zero_iff (M:=sylvester g B d e)).mpr z
  obtain ⟨v,vn,ve⟩:=r
  let b:=((degreeLT.basis K[X] d).prod (degreeLT.basis K[X] e)).reindex finSumFinEquiv
  let c:=degreeLT.basis K[X] (d+e)
  obtain ⟨u,rfl⟩:=b.equivFun.surjective v
  have l:=LinearMap.toMatrix_mulVec_repr b c (sylvesterMap g B gd bd) u
  change (LinearMap.toMatrix b c _).mulVec (b.equivFun u)=c.equivFun _ at l
  dsimp[b,c] at l
  dsimp[b] at ve
  rw[toMatrix_sylvesterMap',ve] at l
  have zz:sylvesterMap g B gd bd u=0:=c.equivFun.injective (by rw[map_zero];exact l.symm)
  refine ⟨u.1.1,u.2.1,mem_degreeLT.mp u.1.2,mem_degreeLT.mp u.2.2,?_,?_⟩
  ·exact congrArg Subtype.val zz
  intro a b'
  have h:u=0:=Prod.ext (Subtype.ext a) (Subtype.ext b')
  exact vn (by rw[h,map_zero])
theorem jkt (gn:g≠0) (gd:g.natDegree<= d) (bd:B.natDegree<= e)
  (top:g.natDegree=d\/B.natDegree=e/\B≠0) (cp:IsRelPrime B g):
  resultant g B d e≠0:=by
  intro z
  obtain ⟨p,q,pd,qd,h,nz⟩:=qkV gd bd z
  have p0:p=0:=by
   rcases top with a|⟨a,b⟩
   ·by_contra pn
    have t:g∣p:=cp.symm.dvd_of_dvd_mul_left ⟨-q,by linear_combination h⟩
    have m:=natDegree_le_of_dvd t pn
    have n:=(natDegree_lt_iff_degree_lt pn).mpr pd
    omega
   have q0:q=0:=by
    by_contra qn
    have t:B∣q:=cp.dvd_of_dvd_mul_left ⟨-p,by linear_combination h⟩
    have m:=natDegree_le_of_dvd t qn
    have n:=(natDegree_lt_iff_degree_lt qn).mpr qd
    omega
   rw[q0,mul_zero,zero_add] at h
   exact (mul_eq_zero.mp h).resolve_left b
  rw[p0,mul_zero,add_zero] at h
  exact nz p0 ((mul_eq_zero.mp h).resolve_left gn)
end
section
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
variable {g B:K[X][X]}
omit [CharP L 2] in
theorem qAz (cp:IsRelPrime B g) (x:L):
  (g.map μ).map (evalRingHom x)≠0\/(B.map μ).map (evalRingHom x)≠0:=by
  by_contra! h
  have div (q:K[X][X]) (z:(q.map μ).map (evalRingHom x)=0):C (minpoly K x)∣q:=by
   apply (C_dvd_iff_dvd_coeff _ _).mpr
   intro i
   apply minpoly.dvd
   have a:=congrArg (·.coeff i) z
   rw[coeff_map,coeff_map,coe_evalRingHom,coeff_zero] at a
   change ((q.coeff i).map ι).eval x=0 at a
   rw[eval_map] at a
   rw[aeval_def];exact a
  have u:=isUnit_C.mp (cp (div B h.2) (div g h.1))
  letI:Algebra.IsIntegral K L:=Algebra.IsAlgebraic.isIntegral
  exact (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=K) x)).ne' (natDegree_eq_zero_of_isUnit u)
omit [CharP L 2] [Algebra.IsAlgebraic K L] in
theorem qDc (gn:g≠0) (cp:IsRelPrime B g)
  {d e:ℕ} (gd:(g.map μ).natDegree<= d) (bd:(B.map μ).natDegree<= e)
  (top:(g.map μ).natDegree=d\/(B.map μ).natDegree=e/\B.map μ≠0):
  resultant (g.map μ) (B.map μ) d e≠0:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  rw[resultant_map_map]
  apply (_root_.map_ne_zero_iff μ mi).mpr
  rw[natDegree_map_eq_of_injective mi] at gd bd
  apply jkt gn gd bd _ cp
  rw[natDegree_map_eq_of_injective mi,natDegree_map_eq_of_injective mi] at top
  exact top.imp_right fun h=>⟨h.1,fun e=>h.2 (by rw[e,Polynomial.map_zero])⟩
end
section
local notation "F" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] F
local notation "V("y")" =>eval₂RingHom ψ y
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
variable {g B:K[X][X]} {w t:ℕ} {P Q:I-> L[X]}
omit [CharP L 2] in
theorem Tier.assemble (a:Tier w t (g.map μ) (B.map μ)) (gn:g≠0) (cp:IsRelPrime B (g^2))
  (qn:∀i,Q i≠0) (pq:∀i,IsCoprime (P i) (Q i))
  (pd:∀i,(P i).natDegree<= w+(Q i).natDegree)
  (an:∀i,V(ψ (P i)/ψ (Q i)) (g.map μ)≠0)
  (sep:Function.Injective (fun i=>ψ (P i)/ψ (Q i))):
  Sheet w a.G a.J a.d a.e (g.map μ) (B.map μ) P Q:=by
  have r:IsRelPrime B g:=cp.of_dvd_right (dvd_pow_self _ (by decide))
  have n:g.map μ≠0:=fun z=>gn (Polynomial.map_injective μ (Polynomial.map_injective ι (ι).injective) (by rwa [Polynomial.map_zero]))
  have lead:a.d*w<=a.G\/a.e*w<=a.J:=by
   rcases a.top with dg|⟨db,_⟩
   ·left;rw[<-dg];exact (zhG _ w).trans (Sheet.zYe a.gc)
   right;rw[<-db];exact (zhG _ w).trans (Sheet.zYe a.bc)
  exact ⟨a.gd,lead,n,a.bd,a.gc,a.bc,a.reach,qDc gn r a.gd a.bd a.top,
   qAz r,qn,fun i=>zbo (pq i),pd,fun i=>zY9 (qn i) a.gd (an i),
   fun i j ne=>xa4 (qn i) (qn j) (fun e=>ne (sep e))⟩
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
theorem wsG (p:BiPoly L) (n:ℕ) (pn:p.natDegree<= n) (hn:Q≠0) (ye:φ Q*y=φ P):
  φ (form p n P Q)=φ Q^n*V(y) p:=by
 have q:φ Q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr hn
 rw[form_map,wlv _ _ _ _ q ((natDegree_map_le).trans pn),<-ye,mul_div_cancel_left₀ _ q,eval_map]
 rfl
include N in
theorem uBdd (hd:h.natDegree<=4) (fd:f.natDegree<=5)
  (hn:Q≠0) (ye:φ Q*y=φ P) (slope:V(y) h*d.d1 y=V(y) f):
  ∃A:L[X],φ Q^14*(V(y) h^3*d.d2 y)=φ A:=by
 let H:=form h 4 P Q
 let F:=form f 5 P Q
 refine ⟨H^2*(H*(Q*hasseDeriv 2 P+hasseDeriv 2 Q*P)+hasseDeriv 1 Q*F),?_⟩
 have der:=congrArg d.d2 ye
 rw[d.m2,N.map2,N.map1,N.map2] at der
 dsimp only[H,F]
 rw[map_mul,map_pow,map_add,map_mul,map_add,map_mul,map_mul,map_mul,wsG h 4 hd hn ye,
  wsG f 5 fd hn ye,<-ye,<-slope,<-der]
 linear_combination -(φ Q^12*V(y) h^2*(V(y) h*φ (hasseDeriv 2 Q)*φ Q*y+φ (hasseDeriv 1 Q)*φ Q*V(y) h*d.d1 y))*CharTwo.two_eq_zero (R:=E)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 510000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
theorem jdH (hd:h.natDegree<=4) (fd:f.natDegree<=5) (gd:g.natDegree<= m)
  (bd:B.natDegree<= e) (room:2*m+14<= e)
  (hn:Q≠0) (ye:φ Q*y=φ P) (slope:V(y) h*d.d1 y=V(y) f)
  (recov:V(y) B=V(y) g^2*(V(y) h^3*d.d2 y)) (ag:X^a∣form g m P Q):
  X^(2*a)∣form B e P Q:=by
 obtain ⟨A,u⟩:=uBdd N hd fd hn ye slope
 have act:(form g m P Q)^2∣form B e P Q:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le room
  refine ⟨A*Q^j,IsFractionRing.injective _ E ?_⟩
  rw[wsG B _ bd hn ye,map_mul,map_pow,map_mul,map_pow,wsG g _ gd hn ye,recov,<-u]
  rw[pow_add,pow_add,pow_mul]
  ring
 rw[mul_comm 2,pow_mul]
 exact dvd_trans (pow_dvd_pow_of_dvd ag 2) act
theorem hpoly {P:L[X]} {i:ℕ} (dv:X^i∣P):high i (φ P):=by
 obtain ⟨p,rfl⟩:=dv
 exact ⟨p,1,by simp,by simp⟩
theorem unpoly {P:L[X]} {i:ℕ} (u:high i (φ P)):X^i∣P:=by
 obtain ⟨a,b,bn,e⟩:=u
 rw[<-map_mul] at e
 have c:IsCoprime X b:=irreducible_X.coprime_iff_not_dvd.mpr (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact bn)
 exact c.pow_left.dvd_of_dvd_mul_left ⟨a,IsFractionRing.injective _ _ e⟩
theorem divreg {y:FractionRing L[X]} (rn:Q.eval 0≠0) {i:ℕ} (hy:high i (φ Q*y)):
  high i y:=by
 obtain ⟨a,b,bn,e⟩:=hy
 exact ⟨a,b*Q,by rw[eval_mul];exact mul_ne_zero bn rn,by rw[map_mul,mul_assoc,e]⟩
include N in
theorem usU (hy:high 0 y):high 0 (d.d1 y)/\high 0 (d.d2 y):=by
 have orig:=hy
 obtain ⟨p,q,qn,eq⟩:=hy
 rw[pow_zero,one_mul] at eq
 have a:=congrArg d.d1 eq
 have b:=congrArg d.d2 eq
 rw[d.m1,N.map1,N.map1] at a
 rw[d.m2,N.map2,N.map1,N.map2] at b
 have h1:high 0 (d.d1 y):=by
  apply divreg qn
  have r:φ q*d.d1 y=φ (hasseDeriv 1 p)+φ (hasseDeriv 1 q)*y:=by
   rw[<-a]
   linear_combination -(φ (hasseDeriv 1 q)*y)*CharTwo.two_eq_zero (R:=E)
  rw[r]
  have h0:=high.mul (high.basic (hasseDeriv 1 q)) orig
  exact high.add (high.basic (hasseDeriv 1 p)) h0
 refine ⟨h1,divreg qn ?_⟩
 have r:φ q*d.d2 y=φ (hasseDeriv 2 p)+(φ (hasseDeriv 2 q)*y+φ (hasseDeriv 1 q)*d.d1 y):=by
  rw[<-b]
  linear_combination -(φ (hasseDeriv 2 q)*y+φ (hasseDeriv 1 q)*d.d1 y)*CharTwo.two_eq_zero (R:=E)
 rw[r]
 have r1:=high.mul (high.basic (hasseDeriv 2 q)) orig
 have r2:=high.mul (high.basic (hasseDeriv 1 q)) h1
 exact high.add (high.basic (hasseDeriv 2 p)) (high.add r1 r2)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 350000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
theorem zoD (c:L) (u:high 1 (y+φ (C c))):
  high 3 (φ X*d.d1 y+(y+φ (C c))+φ X^2*d.d2 y):=by
  obtain ⟨p,q,qn,eq⟩:=u
  have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
   (by intro h;rw[h,eval_zero] at qn;exact qn rfl)
  let r:=φ p/φ q
  have er:φ q*r=φ p:=mul_div_cancel₀ _ n
  have reg:high 0 r:=⟨p,q,qn,by rwa [pow_zero,one_mul]⟩
  have z:=(usU N reg).2
  have h:y+φ (C c)=φ X*r:=by
   apply mul_left_cancel₀ n
   rw[eq,map_mul,pow_one,mul_left_comm,er]
  have d1:=congrArg d.d1 h
  have d2:=congrArg d.d2 h
  rw[map_add,d.m1,N.map1,N.map1] at d1
  rw[map_add,d.m2,N.map2,N.map2,N.map1] at d2
  simp only[hasseDeriv_one,derivative_X,derivative_C,map_zero,map_one,one_mul,add_zero] at d1 d2
  have ax:hasseDeriv 2 (X:L[X])=0:=by ext i;rw[hasseDeriv_coeff,coeff_X];simp
  have ac:hasseDeriv 2 (C c)=0:=by ext i;rw[hasseDeriv_coeff,coeff_C];simp
  simp only[ax,ac,map_zero,add_zero,zero_mul] at d2
  rw[h,d1,d2]
  have w:=high.mul (high.axis 3) z
  rw[map_pow] at w
  convert w using 1
  linear_combination (φ X*r+φ X^2*d.d1 r)*CharTwo.two_eq_zero (R:=E)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
end UnitBlockDarbouxPushTaylor51
section UnitBlockDarbouxPushFinish51
section
set_option maxHeartbeats 580000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
section
theorem peel {r:FractionRing L[X]} {i:ℕ} (u:high (i+1) (φ X*r)):high i r:=by
  obtain ⟨p,q,hn,u⟩:=u
  have n:φ X≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr X_ne_zero
  refine ⟨p,q,hn,mul_left_cancel₀ n ?_⟩
  rw[mul_left_comm,u,pow_succ',mul_assoc,map_mul]
def splitH (h:BiPoly L):=h.map ((C (R:=L)).comp (evalRingHom 0))
theorem uDdR (hd:h.natDegree<=4):(splitH h).natDegree<=4:=natDegree_map_le.trans hd
theorem uBOF (hd:h.natDegree<=4):
  ∃A:BiPoly L,A.natDegree<=4/\h=C X*A+splitH h:=by
  have u:C (X:L[X])∣h-splitH h:=by
   rw[C_dvd_iff_dvd_coeff]
   intro i
   rw[coeff_sub,splitH,coeff_map,X_dvd_iff,RingHom.comp_apply,coe_evalRingHom,
    coeff_sub,coeff_C_zero,coeff_zero_eq_eval_zero,sub_self]
  obtain ⟨A,u⟩:=u
  refine ⟨A,?_,sub_eq_iff_eq_add.mp u⟩
  by_cases e:A=0
  ·simp[e]
  have b:=(natDegree_sub_le h (splitH h)).trans (max_le hd (uDdR hd))
  rw[u,natDegree_mul (C_ne_zero.mpr X_ne_zero) e,natDegree_C,zero_add] at b
  exact b
def FCo (A f h:BiPoly L) (c:L):=
  A^2*(C X*f+(X+C (C c))*h)
theorem uAiW (c:L) (ad:A.natDegree<=4) (fd:f.natDegree<=5) (hd:h.natDegree<=4):
  (FCo A f h c).natDegree<=13:=by
  have p:(A^2).natDegree<=8:=by rw[natDegree_pow];omega
  have r:((X:BiPoly L)+C (C c)).natDegree<=1:=natDegree_add_le _ _ |>.trans (by simp)
  have u:(C (X:L[X])*f).natDegree<=5:=natDegree_mul_le.trans (by rw[natDegree_C];omega)
  have v:(((X:BiPoly L)+C (C c))*h).natDegree<=5:=natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (Nat.add_le_add p ((natDegree_add_le _ _).trans (max_le u v)))
include N in
theorem Fja (s:ℕ) (c:L) (ah:h=C X*A+splitH h)
  (yy:high 0 y) (hit:high 1 (y+φ (C c)))
  (ord:high (s+1) (V(y) h)) (res:high (s+2) (V(y) (splitH h)))
  (slope:V(y) h*d.d1 y=V(y) f):
  high (3*s+4) (V(y) h^3*d.d2 y+V(y) (FCo A f h c)):=by
  have two:=(usU N yy).2
  have t:=zoD N c hit
  have he:V(y) h=φ X*V(y) A+V(y) (splitH h):=by
   simpa only [map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) ah
  have hi:high s (V(y) A):=by
   apply peel
   have ee:φ X*V(y) A=V(y) h+V(y) (splitH h):=by
    rw[he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[ee];exact ord.add (res.down (by omega))
  have rs:=high.mul (high.pow res 2) two
  have hs:=high.mul (high.pow hi 2) t
  have z:=high.mul ord (high.add (high.down rs (show s*2+3<=(s+2)*2+0 by omega)) hs)
  rw[show s+1+(s*2+3)=3*s+4 by omega] at z
  convert z using 1
  rw[FCo,map_mul,map_pow,map_add,map_mul,map_mul,map_add]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *
  rw[<-slope,he]
  linear_combination (φ X*eval₂ φ y A*eval₂ φ y (splitH h)*
   (φ X*eval₂ φ y A+eval₂ φ y (splitH h))*d.d2 y)*CharTwo.two_eq_zero (R:=E)
end
section
theorem zul (gd:g.natDegree<= m) (bd:B.natDegree<= e) (room:2*m+14<= e)
  (an:A.natDegree<=13) (hn:Q≠0) (ye:φ Q*y=φ P)
  (recov:V(y) B=V(y) g^2*(V(y) h^3*d.d2 y)) (ag:X^a∣form g m P Q)
  {k:ℕ} (jet:high k (V(y) h^3*d.d2 y+V(y) A)):
  X^(2*a+k)∣form (B+g^2*A) e P Q:=by
  have b1:(g^2*A).natDegree<=2*m+13:=natDegree_mul_le.trans
   (Nat.add_le_add (by rw[natDegree_pow];omega) an)
  have b2:(B+g^2*A).natDegree<= e:=(natDegree_add_le _ _).trans (max_le bd (by omega))
  apply unpoly
  rw[wsG _ e b2 hn ye,map_add,map_mul,map_pow,recov,<-mul_add]
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 2*m<= e by omega)
  have g1:high a (φ Q^m*V(y) g):=by
   rw[<-wsG g m gd hn ye];exact hpoly ag
  have g2:=high.mul (high.pow g1 2) jet
  have g3:=high.mul (high.pow (high.basic Q) j) g2
  rw[zero_mul,zero_add,mul_comm a 2] at g3
  convert g3 using 1
  rw[pow_add,pow_mul]
  ring
theorem wxk {c:L} (pn:P.eval 0≠0\/Q.eval 0≠0)
  (eq:P.eval 0=c*Q.eval 0) (ye:φ Q*y=φ P):
  high 0 y/\high 1 (y+φ (C c)):=by
  have yn:Q.eval 0≠0:=by
   intro z
   rw[z,mul_zero] at eq
   exact pn.elim (fun h=>h eq) (fun h=>h z)
  refine ⟨divreg yn (by rw[ye];exact high.basic P),divreg yn ?_⟩
  rw[mul_add,ye,<-map_mul,<-map_add]
  apply hpoly
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,eq,mul_comm c,
   CharTwo.add_self_eq_zero]
theorem zXy {c:L} {p q:L[X]} (pn:p.eval 0≠0\/q.eval 0≠0)
  (eq:p.eval 0=c*q.eval 0) (cr:(p*Q-q*P).eval 0=0):
  P.eval 0=c*Q.eval 0:=by
  have yn:q.eval 0≠0:=by
   intro z
   rw[z,mul_zero] at eq
   exact pn.elim (fun h=>h eq) (fun h=>h z)
  rw[eval_sub,eval_mul,eval_mul,sub_eq_zero,eq,mul_comm c,mul_assoc] at cr
  exact (mul_left_cancel₀ yn cr).symm
theorem zL2 (gd:g.natDegree<= m) (bd:B.natDegree<= e) (room:2*m+14<= e)
  (an:A.natDegree<=13):
  (B+g^2*A).natDegree<= e/\g∣(B+g^2*A)-B/\(g.natDegree< m->(B+g^2*A).coeff e=B.coeff e):=by
  have b1:(g^2*A).natDegree<=2*m+13:=natDegree_mul_le.trans
   (Nat.add_le_add (by rw[natDegree_pow];omega) an)
  refine ⟨(natDegree_add_le _ _).trans (max_le bd (by omega)),?_,?_⟩
  ·rw[add_sub_cancel_left,pow_two,mul_assoc];exact dvd_mul_right _ _
  ·intro _
   rw[coeff_add,coeff_eq_zero_of_natDegree_lt (show (g^2*A).natDegree< e by omega),add_zero]
end
section
open ucn ucD
section
theorem wxs (x:L):compRingHom (C x+X)=shifted x:=by
 ext z<;>simp[shifted,taylor_apply,add_comm]
theorem jlG (x c:L) {s:ℕ} (u:high 1 (y+φ (C c)))
  (ord:OrdinaryOrder (shiftBi x c h) s):
  high s (V(y) (h.map (shifted x))):=by
  rw[shiftBi,wxs] at ord
  rw[<-CharTwo.sub_eq_add] at u
  apply high.chartOrder (P:=C c) (k:=1) _ u
  have b:=upL _ _ ord
  change C (X:L[X])^s∣((h.map (shifted x)).comp (C (C c)+X)).comp (C X*X) at b
  rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at b
  rw[order,chartApply,pow_one]
  exact b
theorem qJz (x c:L) (p:BiPoly L):
  (splitH (p.map (shifted x))).comp (C (C c)+X)=splitH (shiftBi x c p):=by
  rw[shiftBi,wxs,splitH,splitH,map_comp,Polynomial.map_add,map_C,map_X,RingHom.comp_apply,
   coe_evalRingHom,eval_C]
theorem qxt (x c:L) {s:ℕ} (u:high 1 (y+φ (C c))) (ev:s%2=0)
  (ord:OrdinaryOrder (shiftBi x c h) (s+1))
  (odd:∀j:ℕ,j%2=1->(shiftBi x c h).coeff j=0):
  high (s+2) (V(y) (splitH (h.map (shifted x)))):=by
  have more:OrdinaryOrder (splitH (shiftBi x c h)) (s+2):=by
   intro i j ij
   rw[splitH,coeff_map,RingHom.comp_apply,coe_evalRingHom,coeff_C]
   split_ifs with iz
   ·by_cases j1:j< s+1
    ·rw[<-coeff_zero_eq_eval_zero];exact ord 0 j (by omega)
    rw[odd j (by omega),eval_zero]
   ·rfl
  rw[<-qJz x c h] at more
  have b:=upL _ _ more
  change C (X:L[X])^(s+2)∣((splitH (h.map (shifted x))).comp (C (C c)+X)).comp (C X*X) at b
  rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at b
  rw[<-CharTwo.sub_eq_add] at u
  apply high.chartOrder (P:=C c) (k:=1) _ u
  rw[order,chartApply,pow_one];exact b
end
section
variable {I:Type}
def xMm (x α:L) (c:ℕ) (h:BiPoly L):Prop:=
 c=0\/∃s:ℕ,s%2=0/\c=3*s+4/\OrdinaryOrder (shiftBi x α h) (s+1)/\
    ∀j:ℕ,j%2=1->(shiftBi x α h).coeff j=0
include N in
theorem qIJ (x α:L) (c:ℕ) (P Q:I-> L[X]) (k:I->ℕ)
  (hd:h.natDegree<=4) (fd:f.natDegree<=5) (gd:g.natDegree<= m)
  (bd:B.natDegree<= e) (room:2*m+14<= e)
  (hn:∀i,Q i≠0) (pair:∀i,(P i).eval x≠0\/(Q i).eval x≠0)
  (y:I-> FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=V(y i) g^2*V(y i) h^3*d.d2 (y i))
  (rank:xMm x α c h)
  (ke:∀i,k i=if (P i).eval x=α*(Q i).eval x then c else 0):
  let p:=fun i=>taylor x (P i)
  let q:=fun i=>taylor x (Q i)
  ziu (g.map (shifted x)) (B.map (shifted x)) m e p q
    (fun i=>(form (g.map (shifted x)) m (p i) (q i)).rootMultiplicity 0) k:=by
  intro p q
  let z:=fun i=>Grove.move x (y i)
  let a:=fun i=>(form (g.map (shifted x)) m (p i) (q i)).rootMultiplicity 0
  have gh:(g.map (shifted x)).natDegree<= m:=natDegree_map_le.trans gd
  have bh:(B.map (shifted x)).natDegree<= e:=natDegree_map_le.trans bd
  have hh:(h.map (shifted x)).natDegree<=4:=natDegree_map_le.trans hd
  have fh:(f.map (shifted x)).natDegree<=5:=natDegree_map_le.trans fd
  have qn (i:I):q i≠0:=(map_ne_zero_iff (taylorEquiv x) (taylorEquiv x).injective).mpr (hn i)
  have pq (i:I):(p i).eval 0≠0\/(q i).eval 0≠0:=by
   simpa only [p,q,taylor_eval,zero_add,add_zero] using pair i
  have kk (i:I):k i=if (p i).eval 0=α*(q i).eval 0 then c else 0:=by
   simpa only [p,q,taylor_eval,zero_add,add_zero] using ke i
  have zy (i:I):φ (q i)*z i=φ (p i):=by
   dsimp only[p,q,z]
   rw[<-move_map,<-move_map,<-map_mul,ye]
  have zs (i:I):V(z i) (h.map (shifted x))*d.d1 (z i)=V(z i) (f.map (shifted x)):=by
   have u:=congrArg (Grove.move x) (slo i).symm
   rw[map_mul,Grove.move_eval,Grove.move_eval,(u4s N x (y i)).1] at u
   exact u
  have zr (i:I):V(z i) (B.map (shifted x))=V(z i) (g.map (shifted x))^2*
   (V(z i) (h.map (shifted x))^3*d.d2 (z i)):=by
   have u:=congrArg (Grove.move x) (recov i)
   rw[map_mul,map_mul,map_pow,map_pow,Grove.move_eval,Grove.move_eval,Grove.move_eval,(u4s N x (y i)).2,mul_assoc] at u
   exact u
  have ag (j:I):X^(a j)∣form (g.map (shifted x)) m (p j) (q j):=by
   simpa only [sub_zero,map_zero] using pow_rootMultiplicity_dvd (form (g.map (shifted x)) m (p j) (q j)) 0
  intro i
  by_cases active:(p i).eval 0=α*(q i).eval 0/\c≠0
  ·obtain ⟨s,sev,ce,ord,odd⟩:=rank.resolve_left active.2
   obtain ⟨A,ad,ah⟩:=uBOF hh
   obtain ⟨size,dv,top⟩:=zL2 gh bh room (uAiW α ad fh hh)
   refine ⟨_,size,dv,top,?_⟩
   intro j cr
   have hit:=zXy (pq i) active.1 cr
   obtain ⟨yy,u⟩:=wxk (pq j) hit (zy j)
   rw[kk j,if_pos hit,ce]
   exact zul gh bh room (uAiW α ad fh hh) (qn j) (zy j) (zr j) (ag j)
    (Fja N s α ah yy u (jlG x α u ord) (qxt x α u sev ord odd) (zs j))
  ·refine ⟨_,bh,by simp,fun _=>rfl,?_⟩
   intro j cr
   have ku:k j=0:=by
    rw[kk j];split_ifs with hit
    ·by_contra hn
     have cr':(p j*q i-q j*p i).eval 0=0:=by
      rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at cr ⊢
      rw[mul_comm,<-cr,mul_comm]
     exact active ⟨zXy (pq j) hit cr',hn⟩
    ·rfl
   rw[ku,Nat.add_zero]
   exact jdH N hh fh gh bh room (qn j) (zy j) (zs j) (zr j) (ag j)
end
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "FracL" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] FracL
local notation "V("y")" =>eval₂RingHom ψ y
def wage (P Q:I-> L[X]) (α:L-> L) (c:L->ℕ):Option L-> I->ℕ
 | none,_=>0
 | some x,i=>if (P i).eval x=α x*(Q i).eval x then c x else 0
namespace Sheet
variable {w G J d e H:ℕ} {g B h f:L[X][X]} {P Q:I-> L[X]}
variable (z:Sheet w G J d e g B P Q) {σ:Hasse (FractionRing L[X])} (N:Native (F:=L) σ)
include z
end Sheet
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}
structure Vert (w t:ℕ) (g B:L[X][X]) where
  G:ℕ
  J:ℕ
  e:ℕ
  low:13<= e
  high:e<=15
  gd:g.natDegree=0
  bd:B.natDegree<= e
  ge:2*G+3*(4*w+t)+w<= J+2
  le:J+1<=2*G+3*(4*w+t)+w
  gc:WeightedCap w G g
  bc:WeightedCap w J B
  reach:(∃j:ℕ,g.coeff j≠0/\(g.coeff j).natDegree+j*w=G)\/(∃j:ℕ,B.coeff j≠0/\(B.coeff j).natDegree+j*w=J)
  lower:13< e-> e*w<= J
  actual14:e=14-> B.natDegree=14
open ukp
omit [CharP L 2] in
theorem qX1 {g B:L[X][X]} {w t:ℕ}
  (gn:g≠0) (gd:g.natDegree=0) (bd:B.natDegree<=15)
  (wl:1048575<= w) (tu:t<=369002):Nonempty (Vert w t g B):=by
  obtain ⟨c⟩:=xnO gn (by omega) (by omega:B.natDegree<=31) wl tu
  let e:=max 13 B.natDegree
  refine ⟨⟨c.G,c.J,e,le_max_left _ _,max_le (by decide) bd,gd,le_max_right _ _,c.ge,c.le,c.gc,c.bc,c.reach,?_,by unfold e;omega⟩⟩
  intro a
  rw[show e=B.natDegree from max_eq_right (by unfold e at a;omega)]
  exact (zhG B w).trans (Sheet.zYe c.bc)
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
variable {g B:K[X][X]} {w t:ℕ} {P Q:I-> L[X]}
omit [CharP L 2] in
theorem Vert.assemble (a:Vert w t (g.map μ) (B.map μ)) (gn:g≠0) (cp:IsRelPrime B (g^2))
  (qn:∀i,Q i≠0) (pq:∀i,IsCoprime (P i) (Q i))
  (pd:∀i,(P i).natDegree<= w+(Q i).natDegree)
  (an:∀i,V(φ (P i)/φ (Q i)) (g.map μ)≠0)
  (sep:Function.Injective (fun i=>φ (P i)/φ (Q i))):
  Sheet w a.G a.J 0 a.e (g.map μ) (B.map μ) P Q:=by
  have r:IsRelPrime B g:=cp.of_dvd_right (dvd_pow_self _ (by decide))
  have n:g.map μ≠0:=fun z=>gn (Polynomial.map_injective μ (Polynomial.map_injective ι (ι).injective) (by rwa [Polynomial.map_zero]))
  exact ⟨a.gd.le,Or.inl (by omega),n,a.bd,a.gc,a.bc,a.reach,qDc gn r a.gd.le a.bd (Or.inl a.gd),
   qAz r,qn,fun i=>zbo (pq i),pd,fun i=>zY9 (qn i) a.gd.le (an i),
   fun i j ne=>xa4 (qn i) (qn j) (fun e=>ne (sep e))⟩
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Jet51
variable {h f A B g p:L[X][X]}
section
omit [CharP L 2] in
theorem uDHY {d e:ℕ} (hd:h.natDegree=d) (pos:0< d) (bd:B.natDegree<= e)
  (flat:∀p:L[X][X],p∣h-> p∣B-> p.natDegree=0):
  resultant h B d e≠0:=by
  intro z
  have hn:h≠0:=fun eq=>by rw[eq,natDegree_zero] at hd;omega
  have bn:B≠0:=by
   intro b
   have m:=flat h dvd_rfl (by rw[b];exact dvd_zero _)
   omega
  obtain ⟨p,q,pd,_,a,u⟩:=qkV hd.le bd z
  have pn:p≠0:=by
   intro n
   rw[n,mul_zero,add_zero] at a
   exact u n ((mul_eq_zero.mp a).resolve_left hn)
  let r:=GCDMonoid.gcd h B
  have rg:r.natDegree=0:=flat r (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have rn:r≠0:=by rintro eq;exact hn (zero_dvd_iff.mp (eq ▸ (show r∣h from gcd_dvd_left _ _)))
  have div:GCDMonoid.lcm h B∣B*p:=lcm_dvd ⟨-q,by linear_combination a⟩ (dvd_mul_right _ _)
  have k:h*B∣r*(B*p):=(GCDMonoid.gcd_mul_lcm h B).symm.dvd.trans (mul_dvd_mul_left _ div)
  rw[mul_left_comm r B,mul_comm h B] at k
  have l:=natDegree_le_of_dvd ((mul_dvd_mul_iff_left bn).mp k) (mul_ne_zero rn pn)
  rw[natDegree_mul rn pn,rg,zero_add,hd] at l
  exact (not_lt.mpr l) ((natDegree_lt_iff_degree_lt pn).mpr pd)
end
section
omit [CharP L 2] in
theorem xCx (hy:h.derivative=0)
  (bez:∃t:L[X],t≠0/\∃m n:L[X][X],C t=h*m+dXBi h*n)
  (div:p∣h):p.derivative=0:=by
  obtain ⟨t,tn,m,n,be⟩:=bez
  have e:p∣C t*p.derivative:=by
   obtain ⟨q,rfl⟩:=div
   rw[be,dXBi_mul]
   rw[derivative_mul] at hy
   refine ⟨q*m*p.derivative-dXBi p*n*q.derivative+dXBi q*n*p.derivative,?_⟩
   linear_combination dXBi p*n*hy
  by_contra pn
  have pr:p.natDegree≠0:=by
   intro z;apply pn;rw[eq_C_of_natDegree_eq_zero z,derivative_C]
  have b:=natDegree_le_of_dvd e (mul_ne_zero (C_ne_zero.mpr tn) pn)
  rw[natDegree_mul (C_ne_zero.mpr tn) pn,natDegree_C,zero_add] at b
  exact (not_le_of_gt (natDegree_derivative_lt pr)) b
omit [CharP L 2] in
theorem uBgZ (ag:h*g^2∣B.derivative+g^2*J51 h f h+h*(D51 h f g)^2)
  (hy:h.derivative=0)
  (bez:∃t:L[X],t≠0/\∃m n:L[X][X],C t=h*m+dXBi h*n)
  (hd:p∣h) (bd:p∣B):
  p∣g^2*(f^2*hasseDeriv 2 h):=by
  have d:p∣B.derivative:=by
   obtain ⟨q,rfl⟩:=bd
   rw[derivative_mul,xCx hy bez hd,zero_mul,zero_add]
   exact dvd_mul_right _ _
  have u:p∣g^2*J51 h f h:=by
   obtain ⟨a,e⟩:=ag
   obtain ⟨c,k⟩:=d
   obtain ⟨r,rfl⟩:=hd
   refine ⟨r*g^2*a-c-r*(D51 (p*r) f g)^2,?_⟩
   linear_combination e-k
  have v:p∣g^2*(h^2*Hxx51 h+h*f*dXBi h.derivative):=by
   obtain ⟨r,rfl⟩:=hd
   exact ⟨g^2*(p*r^2*Hxx51 (p*r)+r*f*dXBi (p*r).derivative),by ring⟩
  rw[J51,mul_add] at u
  exact (dvd_add_right v).mp u
end
section
theorem jDR {e:ℕ} (j:Jet51 h f B g) (cp:IsRelPrime B (g^2))
  (bez:∃t:L[X],t≠0/\∃m n:L[X][X],C t=h*m+dXBi h*n)
  (mid:∃b:L[X],b≠0/\hasseDeriv 2 h=C b)
  (hd:h.natDegree=4) (fd:f.natDegree<=5) (rn:resultant f h 5 4≠0)
  (bd:B.natDegree<= e):
  resultant h B 4 e≠0:=by
  obtain ⟨b,bn,hb⟩:=mid
  obtain ⟨m,n,_,_,eq⟩:=exists_mul_add_mul_eq_C_resultant f h fd hd.le (Or.inr (by decide))
  apply uDHY hd (by decide) bd
  intro p ph pb
  have a:p∣f^2*C b:=by
   rw[<-hb]
   exact (cp.of_dvd_left pb).dvd_of_dvd_mul_left (uBgZ j.aligned j.hy bez ph pb)
  have b':p∣C (resultant f h 5 4)^2*C b:=by
   rw[<-eq,add_sq,CharTwo.two_eq_zero (R:=L[X][X]),zero_mul,zero_mul,add_zero,add_mul,mul_pow]
   exact dvd_add (by rw[mul_right_comm];exact dvd_mul_of_dvd_left a _)
     (dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_left ph _) (by decide)) _)
  rw[<-map_pow,<-map_mul] at b'
  exact Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd b' (C_ne_zero.mpr
   (mul_ne_zero (pow_ne_zero 2 rn) bn))).trans_eq (natDegree_C _))
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>Ext L
local notation "ι" =>emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
def zjE (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a:I->ℕ) (x:L) (V c u:ℕ):Prop:=
 ∃ A:L[X][X],(0< V-> C X∣A)/\(C (X^u)*B+h*A).natDegree<= e/\
  ∀i,(P i).eval 0=x*(Q i).eval 0->X^(3*a i+V+c)∣form (C (X^u)*B+h*A) e (P i) (Q i)
structure Bench (h B:L[X][X]) (e:ℕ) (P Q:I-> L[X]) (a p:I->ℕ) (x:L) (g:ℕ) extends Wall h B e P Q a where
 room:13<= e
 hit: ∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0
 prim:0< g-> B.map (evalRingHom 0)≠0
 raw: ∀i,X^(3*a i+2*g)∣form B e (P i) (Q i)
namespace Bench
variable (v:Bench h B e P Q a p x g)
include v
theorem repair (pr:g=0-> h.map (evalRingHom 0)≠0)
  (tr:Trial h 4 P Q p w) (su:0< g-> u=0)
  (fix:0< c-> zjE h B e P Q a x (2*g) c u):
  Repair h B e P Q a p w (2*g) c u:=by
 refine ⟨tr,v.hd,v.bd,v.rn,?_,fun hv=>⟨su (by omega),v.prim (by omega)⟩,
  v.qn,v.pq,v.fn,v.eq,v.raw,?_⟩
 ·by_cases s:g=0
  ·exact Or.inl (pr s)
  ·exact Or.inr ⟨su (by omega),v.prim (by omega)⟩
 intro hc
 obtain ⟨A,b,d,q⟩:=fix hc
 exact ⟨A,b,d,fun i hi=>q i (by by_contra ne;rw[v.hit,if_neg ne] at hi;omega)⟩
end Bench
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I-> L[X]}
section
omit [CharP L 2] in
theorem pull {b:L[X]} {a:ℕ}
  (r:X^(3*a+2*v)∣X^(2*t)*b):
  X^(3*a+2*(v-t))∣X^(2*(t-v))*b:=by
  have n:X^(2*min v t)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
  apply (mul_dvd_mul_iff_left n).mp
  rw[<-pow_add,<-mul_assoc,<-pow_add,show 2*min v t+(3*a+2*(v-t))=3*a+2*v by omega,
   show 2*min v t+2*(t-v)=2*t by omega]
  exact r
omit [CharP L 2] in
theorem zPo (B:L[X][X]) (e:ℕ) (u v t:L[X]):
  form (C t*B) e u v=t*form B e u v:=by
  simp only[form,coeff_C_mul,Finset.mul_sum,mul_assoc]
omit [CharP L 2] in
theorem charge (h:L[X][X]) (e:ℕ) (u v:L[X]) (c:ℕ)
  (fn:form (C (X^c)*h) e u v≠0):
  form h e u v≠0/\rootMultiplicity 0 (form (C (X^c)*h) e u v)=
    rootMultiplicity 0 (form h e u v)+c:=by
  rw[zPo] at fn ⊢
  have n:=right_ne_zero_of_mul fn
  refine ⟨n,?_⟩
  rw[mul_comm]
  simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c) n
omit [CharP L 2] in
theorem costs (rn:resultant (C (X^c)*h) B 4 e ≠0) (k:ℕ):
  resultant h (C (X^k)*B) 4 e≠0/\
  rootMultiplicity 0 (resultant h (C (X^k)*B) 4 e)+c*e=
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+k*4:=by
  rw[resultant_C_mul_left,<-pow_mul] at rn ⊢
  have n:=right_ne_zero_of_mul rn
  rw[resultant_C_mul_right,<-pow_mul]
  refine ⟨mul_ne_zero (pow_ne_zero _ X_ne_zero) n,?_⟩
  have eq (m:ℕ):rootMultiplicity 0 (X^m*resultant h B 4 e)=
   rootMultiplicity 0 (resultant h B 4 e)+m:=by
   rw[mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=m) n
  rw[eq,eq];omega
end
section
theorem build (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree<= e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v-> B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v)∣
   X^(2*t)*form B e (P i) (Q i)):
  Repair h (C (X^(2*(t-v)))*B) e P Q
   (fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))) (fun _=>0) 0 (2*(v-t)) 0 0:=by
  have n:X^c≠(0:L[X]):=pow_ne_zero _ X_ne_zero
  refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans bd,(costs rn _).1,Or.inl hn,?_,
  qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
  ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
   rw[natDegree_mul (C_ne_zero.mpr n) f,natDegree_C,zero_add] at hd
   exact hd
  ·intro pos
   rw[show t-v=0 by omega,mul_zero,pow_zero,C_1,one_mul]
   exact ⟨rfl,vp (by omega)⟩
  intro i
  rw[zPo]
  have b:=pull (raw i)
  rw[(charge h _ _ _ _ (fn i)).2] at b
  exact (pow_dvd_pow _ (by omega)).trans b
end
section
end
section
end
end Outside
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I-> L[X]} (f:Frame w G H J e g h B P Q)
include f
omit [CharP L 2] in
theorem zjC (x:Option L) (pos:0< wrp w G g x):
  (chart w J B x).map (evalRingHom 0)≠0:=by
  refine (f.sheet.zAb x).resolve_left (not_not.mpr ?_)
  apply Polynomial.ext
  intro i
  rw[coeff_map,coe_evalRingHom,coeff_zero]
  by_cases z:i=0
  ·subst i
   by_contra n
   exact (ne_of_gt pos) (rootMultiplicity_eq_zero n)
  have b:=f.sheet.gd
  have d:=(wkL f.sheet.gn w G x).2
  rw[coeff_eq_zero_of_natDegree_lt (p:=chart w G g x) (by omega),eval_zero]
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
section
structure Xml (t n m r i J ℓ d:ℕ):Prop where
 capMass:ℓ<=n
 small:10*n+6*m+10*J<=138000
 short:r<=1700
 gain:24*t+80*n+92*m+128*r+104*i+80*J<=9152288
 first:2400*t+36200*ℓ+4800*m+51042*r+30281*i+36200*J<783627425+10000*n+9960*d
 firstLarge:4800*t+34200*n+14480*m+63842*r+40681*i+44200*J<1698856225
 second:9600*t+156400*ℓ+19200*m+243202*r+138321*i+156400*J<3256169025+40000*n+43320*d
 secondLarge:4800*t+38000*n+16000*m+76800*r+46400*i+48000*J<1778910800
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
end UnitBlockDarbouxPushFinish51
section UnitDarbouxOrder53
set_option maxHeartbeats 470000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove ucn ucD
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
theorem uBAU {g:BiPoly L} {x:L} {y:E}
  (hi:high 1 (y+φ (C x))) (ord:OrdinaryOrder (g.comp (C (C x)+X)) 3):
  high 3 (V(y) g):=by
 rw[<-CharTwo.sub_eq_add] at hi
 apply high.chartOrder (P:=C x) (k:=1) _ hi
 have b:=upL _ _ ord
 change C (X:L[X])^3∣(g.comp (C (C x)+X)).comp (C X*X) at b
 rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at b
 rw[order,chartApply,pow_one]
 exact b
theorem van53 {g:BiPoly L} {y:E} (hi:high 1 y) (ord:OrdinaryOrder g 3):
  high 3 (V(y) g):=by
 apply uBAU (x:=0)
 ·simpa using hi
 simpa using ord
theorem wgZ (x:L) {h:BiPoly L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X∣b) (cc:X^3∣h.eval (C x)):
  OrdinaryOrder (h.comp (C (C x)+X)) 3:=by
 have hh:h.comp (C (C x)+X)=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 rw[hh]
 have b0:=X_dvd_iff.mp bb
 intro i j hj
 have hju:j<=2:=by omega
 interval_cases j<;>simp only[coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]<;>norm_num
 ·exact X_pow_dvd_iff.mp cc i hj
 ·have:i=0:=by omega
  rw[this];exact b0
theorem uAsv {g:BiPoly L} {x:L} {y:E} (hi:high 1 (y+φ (C x)))
  (low:X^2∣(g.comp (C (C x)+X)).coeff 1)
  (hp:high 3 (V(y) g)):
  let F:=g.comp (C (C x)+X)
  high 3 (φ (F.coeff 0)+φ (F.coeff 2)*(y+φ (C x))^2):=by
 intro F
 let R:=F+(C (F.coeff 0)+C (F.coeff 2)*X^2)
 have o:OrdinaryOrder R 3:=by
  intro i j ij
  unfold R
  have hju:j<=2:=by omega
  interval_cases j<;>simp only[coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] <;>
   norm_num[CharTwo.add_self_eq_zero]
  exact X_pow_dvd_iff.mp low i (by omega)
 have yv:V(y+φ (C x)) F=V(y) g:=by
  unfold F
  simp only[coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
  rw[add_comm y,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have c:=hp.add (van53 hi o)
 unfold R at c
 rw[map_add,yv,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at c
 simpa only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X] using c
theorem uDy4 {p:L[X]} (u:X^3∣p^2):X^2∣p:=by
 by_cases pn:p=0
 ·simp[pn]
 have h:3<=(p*p).rootMultiplicity 0:=by
  rw[le_rootMultiplicity_iff (mul_ne_zero pn pn),C_0,sub_zero,<-pow_two]
  exact u
 rw[rootMultiplicity_mul (mul_ne_zero pn pn)] at h
 simpa using (le_rootMultiplicity_iff (a:=0) pn).mp (show 2<=p.rootMultiplicity 0 by omega)
theorem xW0 (F:BiPoly L) (u:E) (yi:high 1 u)
  (li:high 3 (φ (F.coeff 0)+φ (F.coeff 2)*u^2))
  (fc:X^2∣F.coeff 1) (bad:¬OrdinaryOrder F 3):
  (F.coeff 2).eval 0≠0:=by
 intro z
 have dvd:X^1∣F.coeff 2:=by rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,z]
 have y2:=yi.pow 2
 rw[one_mul] at y2
 have h1:high 1 (φ (F.coeff 2)):=hpoly (i:=1) (P:=F.coeff 2) dvd
 have hu:=h1.mul y2
 rw[show (1:ℕ)+2=3 from rfl] at hu
 have d₀:=li.add hu
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at d₀
 have f0:=unpoly (P:=F.coeff 0) (i:=3) d₀
 apply bad
 intro m v uv
 have hvu:v<=2:=by omega
 interval_cases v
 ·exact X_pow_dvd_iff.mp f0 _ (by omega)
 ·exact X_pow_dvd_iff.mp fc _ (by omega)
 ·exact X_pow_dvd_iff.mp dvd _ (by omega)
theorem sum53 {u v q:E} {P Q A B a b:L[X]}
  (ye:φ Q*u=φ P) (yf:φ B*v=φ A)
  (li:high 3 (φ a+φ b*(u+q)^2)) (lj:high 3 (φ a+φ b*(v+q)^2))
  (nz:b.eval 0≠0):X^2∣P*B-Q*A:=by
 have sq:high 3 ((u+v)^2):=by
  apply divreg nz
  have w:=li.add lj
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-mul_add,
    <-add_pow_char _ _ 2,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at w
  exact w
 apply uDy4
 apply unpoly
 rw[CharTwo.sub_eq_add,map_pow,map_add,map_mul,map_mul,<-ye,<-yf,
  show φ Q*u*φ B+φ Q*(φ B*v)=φ (Q*B)*(u+v) by rw[map_mul];ring,mul_pow]
 have hb:=((high.basic (Q*B)).pow 2).mul sq
 rw[zero_mul,zero_add] at hb
 exact hb
include N in
theorem uCEa {I:Type} {P Q:I-> L[X]} {p:I->ℕ} {y:I-> E} {h f:BiPoly L} {x:L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c)
  (exactm:¬OrdinaryOrder (f.comp (C (C x)+X)) 3\/¬OrdinaryOrder (h.comp (C (C x)+X)) 3)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (bb:X∣b) (cc:X^3∣h.eval (C x)):
  uwB P Q p:=by
 have ho:=wgZ x src bb cc
 let F:=f.comp (C (C x)+X)
 have fc:X^2∣F.coeff 1:=by
  unfold F
  rw[fe,X_pow_dvd_iff]
  intro i hi
  rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
 have pay (i:I) (hi:p i=1):high 1 (y i+φ (C x))/\
   high 3 (φ (F.coeff 0)+φ (F.coeff 2)*(y i+φ (C x))^2):=by
  rw[hit] at hi
  split at hi
  case isFalse=>omega
  rename_i e
  obtain ⟨yr,ys⟩:=wxk (y:=y i) (P:=P i) (Q:=Q i) (c:=x) (pq i) e (ye i)
  refine ⟨ys,uAsv (g:=f) (y:=y i) (x:=x) ys fc ?_⟩
  rw[slo]
  apply high.mul (i:=3) (j:=0)
  ·exact uBAU (g:=h) (y:=y i) (x:=x) ys ho
  exact (usU N yr).1
 intro i j hi hj
 obtain ⟨yi,li⟩:=pay i hi
 obtain ⟨_,lj⟩:=pay j hj
 have nz:=xW0 F _ yi li fc (exactm.resolve_right (fun e=>e ho))
 exact sum53 (q:=φ (C x)) (a:=F.coeff 0) (b:=F.coeff 2) (ye i) (ye j) li lj nz
set_option maxHeartbeats 410000
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
private theorem uCCw
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x))
  (pr:h.map (evalRingHom 0)≠0) (fd:f.natDegree<=5) (hd:h.natDegree<=4):
  ∃G:BiPoly L,G.natDegree<=5/\¬X^5∣G.coeff 5/\
    ∀v y:E,y=φ (C x)+φ X*v->V(v) G=V(y) f+v*V(y) h:=by
 let R:=C (C x)+(X:BiPoly L)
 let F:=f.comp R
 let H:=h.comp R
 have hh:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H R
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have hc:H.coeff 4=a:=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
 have an:a.eval 0≠0:=by
  intro z
  have bv:b.eval 0=0:=by
   rw[<-coeff_zero_eq_eval_zero];exact X_pow_dvd_iff.mp bb _ (by decide)
  have cv:(h.eval (C x)).eval 0=0:=by
   rw[<-coeff_zero_eq_eval_zero];exact X_pow_dvd_iff.mp cc _ (by decide)
  simp[src,z,bv] at cv
  exact pr (by simp[src,z,bv,cv])
 have deg(g:BiPoly L):(blow (g.comp R)).natDegree<=g.natDegree:=by
  change ((g.comp R).comp (C X*X)).natDegree<=_
  have small:R.natDegree<=1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one,natDegree_comp]
  exact (Nat.mul_le_mul_left _ small).trans_eq (mul_one _)
 refine ⟨blow F+X*blow H,(natDegree_add_le _ _).trans (max_le ((deg f).trans fd)
   (natDegree_mul_le.trans ?_)),?_,?_⟩
 ·rw[natDegree_X];have h':(blow H).natDegree<=4:=(deg h).trans hd
  omega
 ·rw[coeff_add,show (5:ℕ)=4+1 from rfl,coeff_X_mul,blow_coeff,blow_coeff,hc]
  intro z
  have v:(X:L[X])^4*X∣X^4*a:=by
   rw[<-pow_succ]
   exact (dvd_add_right (dvd_mul_right _ _)).mp z
  have d:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp v
  exact an (by rw[<-coeff_zero_eq_eval_zero];exact X_dvd_iff.mp d)
 intro v y e
 change eval₂ φ v (F.comp (C X*X)+X*H.comp (C X*X))=_
 unfold F H R
 simp only[eval₂_comp,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,<-e,coe_eval₂RingHom]
private theorem uCCv {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (pr:T.map (evalRingHom 0)≠0) (td:T.natDegree<=5)
  (je:G=C (X^j)*T) (jl:j<5) (qn:Q.eval 0≠0)
  (ve:φ Q*v=φ R) (hv:high 5 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have dv:X^5∣X^j*form T 5 R Q:=by
  apply unpoly
  have eq:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw[map_mul,wsG T 5 td (by intro z;apply qn;rw[z,eval_zero]) ve,je,map_mul]
   rw[show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw[eq]
  have a:=((high.basic Q).pow 5).mul hv
  simpa only [zero_mul,mul_zero,zero_add] using a
 have w:X^j*X∣X^j*form T 5 R Q:=by
  rw[<-pow_succ];exact (pow_dvd_pow _ jl).trans dv
 have zm:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,<-coe_evalRingHom,form_map,coe_evalRingHom,
    wlv _ _ _ _ qn (natDegree_map_le.trans td)] at zm
 exact Multiset.mem_toFinset.mpr ((mem_roots pr).mpr ((mul_eq_zero.mp zm).resolve_left (pow_ne_zero _ qn)))
private theorem Vxg (x:L) {h:BiPoly L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x)):
  OrdinaryOrder (h.comp (C (C x)+X)) 4:=by
 have hh:h.comp (C (C x)+X)=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 rw[hh]
 intro i j hj
 have hju:j<=3:=by omega
 interval_cases j<;>simp only[coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]<;>norm_num
 ·exact X_pow_dvd_iff.mp cc i hj
 ·exact X_pow_dvd_iff.mp bb _ (by omega)
include N in
private theorem uCCq {v y:E}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x))
  (yv:y=φ (C x)+φ X*v) (hv:high 0 v) (slo:V(y) f=V(y) h*d.d1 y):
  high 5 (V(y) f+v*V(y) h):=by
 have hX:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have he:high 4 (V(y) h):=by
  have hi:=high.mul hX hv
  rw[Nat.add_zero,<-show y-φ (C x)=φ X*v by rw[yv,add_sub_cancel_left]] at hi
  apply high.chartOrder (P:=C x) (k:=1) _ hi
  have r:=upL _ _ (Vxg x src bb cc)
  change C (X:L[X])^4∣(h.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,<-map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have dy:d.d1 y=φ X*d.d1 v+v:=by
  rw[yv,map_add,d.m1,N.map1,N.map1,hasseDeriv_one,derivative_C,derivative_X,map_zero,map_one,one_mul,zero_add]
 rw[slo,dy,mul_add,add_assoc,mul_comm v,CharTwo.add_self_eq_zero,add_zero]
 have der:high 0 (d.d1 v):=(usU N hv).1
 have ra:=high.mul he (high.mul hX der)
 norm_num only [Nat.add_zero,show (4:ℕ)+1=5 from rfl] at ra
 exact ra
include N in
theorem uBNx {I:Type} {P Q:I-> L[X]} {p:I->ℕ} {y:I-> E}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x))
  (pr:h.map (evalRingHom 0)≠0) (fd:f.natDegree<=5) (hd:h.natDegree<=4)
  (pq:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0):
  wuQ P Q p 5:=by
 obtain ⟨G,gd,gg,ge⟩:=uCCw src bb cc pr fd hd
 have gn:G≠0:=fun z=>gg (by rw[z,coeff_zero];exact dvd_zero _)
 obtain ⟨j,T,fac,tn⟩:=wfl gn
 have td:T.natDegree<=5:=by rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<5:=by
  by_contra! bad
  apply gg
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1->(Q i).eval 0≠0/\P i=C x*Q i+X*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun u=>False.elim (ip u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain ⟨R,eq⟩:=dv
  exact ⟨R,fun _=>⟨qn,by rw[<-eq];ring⟩⟩
 choose R de using dec
 refine ⟨(T.map (evalRingHom 0)).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le.trans td)),fun i=>(R i).eval 0/(Q i).eval 0,?_,?_⟩
 ·intro i ip
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,<-ve]
   ring
  apply uCCv tn td fac jl qn ve
  rw[ge v _ yv]
  exact uCCq N src bb cc yv hv (slo i)
 intro i l ip lp same
 obtain ⟨n,e⟩:=de i ip
 obtain ⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact (div_eq_div_iff n m).mp same
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end UnitDarbouxOrder53
section UnitBlockDarbouxVertPrice51
section
set_option maxHeartbeats 580000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
section
theorem jDG {b t:L[X]} {v:FractionRing L[X]} {r:ℕ}
  (b0:X∣b) (b1:¬ X^2∣b) (h0:high 1 v)
  (u:high r (φ b*v^2+φ t*v^4)):high (r+1) (v^4):=by
  obtain ⟨p,rfl⟩:=b0
  have pn:p.eval 0≠0:=by
   intro z
   apply b1
   rw[pow_two]
   apply mul_dvd_mul_left
   rwa [X_dvd_iff,coeff_zero_eq_eval_zero]
  have w:high (r-1) (v^2):=by
   have aux(k:ℕ)(hk:k+1<= r):high k (v^2):=by
    induction k with
    | zero=>exact (h0.pow 2).down (by decide)
    | succ k ih=>
     by_cases small:k+1<=2
     ·exact (h0.pow 2).down small
     have v4:high (k+1+1) (φ t*v^4):=by
      rw[show v^4=(v^2)^2 by ring]
      exact ((high.basic t).mul ((ih (by omega)).pow 2)).down (by omega)
     apply divreg pn
     apply peel
     rw[<-mul_assoc,<-map_mul]
     have z:=(u.down hk).add v4
     rwa [add_assoc (φ _*v^2),CharTwo.add_self_eq_zero,add_zero] at z
   by_cases h:r=0
   ·exact (h0.pow 2).down (by omega)
   exact aux _ (by omega)
  by_cases h:r<=3
  ·exact (h0.pow 4).down (by omega)
  rw[show v^4=(v^2)^2 by ring]
  exact (w.pow 2).down (by omega)
theorem qj6 (k:ℕ) (u:high 0 y):
  ∃T:L[X],high k (y+φ T):=by
  obtain ⟨p,q,n,z⟩:=id u
  rw[pow_zero,one_mul] at z
  have h:IsCoprime X q:=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact n)
  obtain ⟨a,b,c⟩:=h.pow_left (m:=k)
  refine ⟨b*p,?_⟩
  have e:y+φ (b*p)=φ (X^k)*φ a*y:=by
   rw[map_mul,<-z,<-mul_assoc,<-map_mul]
   nth_rw 1 [<-one_mul y]
   rw[<-add_mul,<-map_one (algebraMap L[X] E),<-map_add]
   have g:1+b*q=X^k*a:=by
    rw[<-c,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
   rw[g,map_mul]
  rw[e]
  exact (((high.axis k).mul (high.basic a)).mul u).down (by omega)
theorem jsP (v w:FractionRing L[X]):(v+w)^2=v^2+w^2:=by
  linear_combination (v*w)*CharTwo.two_eq_zero (R:=E)
theorem binQu (v w:FractionRing L[X]):(v+w)^4=v^4+w^4:=by
  rw[show (v+w)^4=((v+w)^2)^2 by ring,jsP,jsP];ring
theorem zv2 {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c) (y z:FractionRing L[X]):
  φ b*(y+z)^2+φ a*(y+z)^4=V(y) h+V(z) h:=by
  rw[jsP,binQu,src]
  simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]
  linear_combination (-φ c)*CharTwo.two_eq_zero (R:=E)
theorem xff {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c) {y z:FractionRing L[X]}
  (k:ℕ) (u:high k (y+z)) (s:high k (V(y) h)):high k (V(z) h):=by
  have r:=(((high.basic b).mul (u.pow 2)).down (show k<=0+k*2 by omega)).add
   (((high.basic a).mul (u.pow 4)).down (by omega))
  rw[zv2 src] at r
  have w:=s.add r
  rwa [<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at w
theorem zwO {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c) (T:L[X]):
  V(φ T) h=φ (h.eval T):=by
  rw[src]
  simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,eval_add,eval_mul,eval_C,
   eval_X,eval_pow]
theorem xFh {a b c:L[X]} {α:L} (src:h=C a*X^4+C b*X^2+C c)
  (b2:X^2∣b) (c4:¬X^4∣h.eval (C α)) (hit:high 1 (y+φ (C α)))
  {r:ℕ} (u:high r (V(y) h)):r<=3:=by
  by_contra fail
  have s:=(hpoly b2).mul (hit.pow 2)
  have t:=(high.basic a).mul (hit.pow 4)
  have z:=s.add t
  rw[zv2 src] at z
  have w:=(u.down (show 2+1*2<= r by omega)).add z
  rw[<-add_assoc (V(y) h),CharTwo.add_self_eq_zero (V(y) h),zero_add,zwO src] at w
  exact c4 (unpoly w)
theorem xb0 {I:Type} [Fintype I] {α:L} {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c)
  (b0:X∣b) (m3:X^2∣b->¬X^4∣h.eval (C α))
  (tag:I-> Prop) (val:I-> FractionRing L[X]) (k:I->ℕ)
  (hy:∀i,tag i-> high 0 (val i)/\high 1 (val i+φ (C α)))
  (ord:∀i,tag i-> high (k i) (V(val i) h)):
  ∃T:L[X],T.eval 0=α/\∀i,tag i-> high (k i+1) ((val i+φ T)^4):=by
  let s:=Finset.univ.filter tag
  by_cases sn:s.Nonempty
  ·obtain ⟨i,hi,top⟩:=Finset.exists_max_image s k sn
   have ti:tag i:=(Finset.mem_filter.mp hi).2
   obtain ⟨T,ap⟩:=qj6 (k i+1) (hy i ti).1
   have shift:high 1 (φ (T+C α)):=by
    have hit:=(ap.down (Nat.le_add_left 1 (k i))).add (hy i ti).2
    rw[map_add]
    rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add] at hit
    exact hit
   have eq:=unpoly shift
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_C] at eq
   refine ⟨T,?_,?_⟩
   ·rw[<-CharTwo.sub_eq_add] at eq
    exact sub_eq_zero.mp eq
   intro j tj
   have w:high 1 (val j+φ T):=by
    rw[map_add,add_comm] at shift
    have s:=(hy j tj).2.add shift
    rwa [<-add_assoc,add_assoc (val j),CharTwo.add_self_eq_zero,add_zero] at s
   by_cases b2:X^2∣b
   ·have up:=xFh src b2 (m3 b2) (hy j tj).2 (ord j tj)
    exact (w.pow 4).down (by omega)
   apply jDG (t:=a) b0 b2 w
   rw[zv2 src]
   exact (ord j tj).add (xff src _ (ap.down
    (Nat.le.step (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj⟩))))
     ((ord i ti).down (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj⟩))))
  refine ⟨C α,eval_C,fun j tj=>?_⟩
  exact (sn ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj⟩⟩).elim
end
section
def zFb (A f h:BiPoly L) (c:L):=
  A*(C X*f+(X+C (C c))*h)
theorem uA20 (c:L) (ad:A.natDegree<=4) (fd:f.natDegree<=5) (hd:h.natDegree<=4):
  (zFb A f h c).natDegree<=9:=by
  have r:((X:BiPoly L)+C (C c)).natDegree<=1:=natDegree_add_le _ _ |>.trans (by simp)
  have u:(C (X:L[X])*f).natDegree<=5:=natDegree_mul_le.trans (by rw[natDegree_C];omega)
  have v:(((X:BiPoly L)+C (C c))*h).natDegree<=5:=natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (Nat.add_le_add ad ((natDegree_add_le _ _).trans (max_le u v)))
include N in
theorem jHW (s:ℕ) (c:L) (ah:h=C X*A+g)
  (yy:high 0 y) (hit:high 1 (y+φ (C c)))
  (ord:high s (V(y) h)) (res:high (s+1) (V(y) g))
  (slope:V(y) h*d.d1 y=V(y) f):
  high (3*s+2) (φ X*(V(y) h^3*d.d2 y)+V(y) h*V(y) (zFb A f h c)):=by
  have two:=(usU N yy).2
  have t:=zoD N c hit
  have he:V(y) h=φ X*V(y) A+V(y) g:=by
   simpa only [map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) ah
  have hi:high s (φ X*V(y) A):=by
   have ee:φ X*V(y) A=V(y) h+V(y) g:=by
    rw[he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[ee];exact ord.add (res.down (by omega))
  have rs:=high.mul ((high.axis (K:=L) 2).mul res) two
  have hs:=high.mul hi t
  have z:=high.mul (high.pow ord 2) (high.add hs (high.down rs (by omega)))
  rw[show s*2+(s+3)=3*s+2+1 by omega,map_pow] at z
  apply peel
  convert z using 1
  rw[zFb,map_mul,map_add,map_mul,map_mul,map_add]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *
  rw[<-slope,he]
  ring
theorem qjC (hd:h.natDegree<=4) (fd:f.natDegree<=5) (ad:A.natDegree<=4)
  (c:L)(r:L[X]) (bd:B.natDegree<= e) (room:13<= e):
  (C (X:L[X])*B+h*(C r*zFb A f h c)).natDegree<= e:=by
  have v:=(natDegree_C_mul_le r (zFb A f h c)).trans (uA20 c ad fd hd)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans bd)
   (natDegree_mul_le.trans (by omega)))
include N in
theorem zSu {r:L[X]} {s k:ℕ} (c:L) (ah:h=C X*A+g)
  (yy:high 0 y) (hit:high 1 (y+φ (C c)))
  (ord:high s (V(y) h)) (res:high (s+1) (V(y) g))
  (slope:V(y) h*d.d1 y=V(y) f)
  (recov:V(y) B=φ r*(V(y) h^3*d.d2 y)) (rk:X^k∣r):
  high (3*s+k+2) (V(y) (C X*B+h*(C r*zFb A f h c))):=by
  have z:=(hpoly rk).mul (jHW N s c ah yy hit ord res slope)
  rw[show k+(3*s+2)=3*s+k+2 by omega] at z
  convert z using 1
  rw[map_add,map_mul,map_mul,map_mul,recov]
  simp only[coe_eval₂RingHom,eval₂_C]
  ring
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
theorem zbP {k:ℕ} (qn:Q.eval 0≠0) (hn:Q≠0) (ye:φ Q*y=φ P)
  (hd:h.natDegree<=4) (x:X^k∣form h 4 P Q):high k (V(y) h):=by
  have r:=hpoly x
  rw[wsG h 4 hd hn ye,<-map_pow] at r
  exact divreg (by rw[eval_pow];exact pow_ne_zero 4 qn) r
theorem ziA {k:ℕ} (hn:Q≠0) (ye:φ Q*y=φ P)
  (bd:B.natDegree<= e) (hk:high k (V(y) B)):X^k∣form B e P Q:=by
  apply unpoly
  rw[wsG B e bd hn ye]
  simpa only [zero_mul,zero_add] using ((high.basic Q).pow e).mul hk
variable {I:Type} {r:L[X]} {Vv:ℕ}
theorem zOY (hd:h.natDegree<=4) (h0:h=C X*A):A.natDegree<=4:=by
  by_cases u:A=0
  ·simp[u]
  rw[h0,natDegree_mul (C_ne_zero.mpr X_ne_zero) u,natDegree_C,zero_add] at hd
  exact hd
include N in
theorem ziU (α:L) (P Q:I-> L[X]) (k:I->ℕ)
  (hd:h.natDegree<=4) (fd:f.natDegree<=5) (bd:B.natDegree<= e) (room:13<= e)
  (hn:∀i,Q i≠0) (pair:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (y:I-> FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (hv:C X∣h) (rk:X^Vv∣r) (kh:∀i,X^(k i)∣form h 4 (P i) (Q i)):
  ∃A:BiPoly L,(0< Vv-> C X∣A)/\(B+h*A).natDegree<= e/\
   ∀i,(P i).eval 0=α*(Q i).eval 0-> X^(3*k i+Vv+1)∣form (B+h*A) e (P i) (Q i):=by
  obtain ⟨H,eq⟩:=hv
  have hh:=zOY hd eq
  let D:=C r*(H*(f+(X+C (C α))*H))
  have div:C X*D=C r*zFb H f h α:=by
   dsimp only[D,zFb];rw[eq];ring
  have dx:C X*(B+h*D)=C X*B+h*(C r*zFb H f h α):=by rw[<-div];ring
  have deg:(B+h*D).natDegree<= e:=by
   by_cases z:B+h*D=0
   ·simp[z]
   have db:=qjC hd fd hh α r bd room
   rwa [<-dx,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at db
  refine ⟨D,?_,deg,?_⟩
  ·intro k0
   have w:(X:L[X])∣r:=dvd_trans (dvd_pow_self _ k0.ne') rk
   exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) w) _
  intro i hit
  have qn:(Q i).eval 0≠0:=by
   intro z;rw[z,mul_zero] at hit
   exact (pair i).elim (fun h=>h hit) (fun h=>h z)
  obtain ⟨yy,hi⟩:=wxk (pair i) hit (ye i)
  apply ziA (hn i) (ye i) deg
  apply peel
  have u:=zSu N (s:=k i) α (h:=h) (A:=H) (g:=0) (by rwa [add_zero]) yy hi
   (zbP qn (hn i) (ye i) hd (kh i)) (by rw[map_zero];exact high.vanish _)
   (slo i).symm (recov i) rk
  rw[<-dx,map_mul] at u
  simpa only [coe_eval₂RingHom,eval₂_C] using u
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 580000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
def ze3 (a T:L[X]):BiPoly L:=C a*(X+C T)^4
theorem uA22 {a b c T:L[X]} {α:L} (src:h=C a*X^4+C b*X^2+C c)
  (hd:h.natDegree<=4) (b0:X∣b) (h0:X∣h.eval (C α)) (te:T.eval 0=α):
  ∃A:BiPoly L,A.natDegree<=4/\h=C X*A+ze3 a T:=by
  have b1:b.eval 0=0:=by rwa [X_dvd_iff,coeff_zero_eq_eval_zero] at b0
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
  simp only[eval_add,eval_mul,eval_C,eval_X,eval_pow,b1,zero_mul,add_zero] at h0
  have xr:c.eval 0=a.eval 0*α^4:=by
   rw[add_comm,<-CharTwo.sub_eq_add] at h0;exact sub_eq_zero.mp h0
  have h1:(h-ze3 a T).map (evalRingHom 0)=0:=by
   rw[Polynomial.map_sub,src,ze3]
   simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
    coe_evalRingHom,b1,te,xr,map_zero,zero_mul,add_zero]
   have d:((X:L[X])+C α)^4=X^4+C α^4:=by
    have two(z w:L[X]):(z+w)^2=z^2+w^2:=by
     linear_combination (z*w)*CharTwo.two_eq_zero (R:=L[X])
    rw[show (X+C α)^4=((X+C α)^2)^2 by ring,two,two];ring
   rw[d,map_mul,map_pow,mul_add,sub_self]
  have dd:C X∣h-ze3 a T:=by
   rw[C_dvd_iff_dvd_coeff]
   intro i
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,<-coe_evalRingHom,<-coeff_map,h1,coeff_zero]
  obtain ⟨A,aa⟩:=dd
  refine ⟨A,?_,sub_eq_iff_eq_add.mp aa⟩
  by_cases n:A=0
  ·simp[n]
  have dg:(ze3 a T).natDegree<=4:=by
   unfold ze3
   apply (natDegree_C_mul_le _ _).trans
   have hw:((X:BiPoly L)+C T).natDegree<=1:=(natDegree_add_le _ _).trans (by simp)
   rw[natDegree_pow];omega
  have vb:=(natDegree_sub_le _ _).trans (max_le hd dg)
  rwa [aa,natDegree_mul (C_ne_zero.mpr X_ne_zero) n,natDegree_C,zero_add] at vb
theorem xm4 {D:BiPoly L} (hd:h.natDegree<=4) (bd:B.natDegree<= e)
  (e1:(C X*B+h*D).natDegree<= e) (rk:(C (X:L[X]))^2∣D):
  ∃D':BiPoly L,C X∣D'/\C X*B+h*D=C X*(B+h*D')/\(B+h*D').natDegree<= e:=by
  obtain ⟨slab,rfl⟩:=rk
  have eq:C X*B+h*((C X)^2*slab)=C X*(B+h*(C X*slab)):=by ring
  refine ⟨_,dvd_mul_right _ _,eq,?_⟩
  by_cases z:B+h*(C X*slab)=0
  ·simp[z]
  rwa [eq,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at e1
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
section
variable {I:Type} [Fintype I] {r a b c:L[X]} {Vv:ℕ}
include N in
theorem qPe (α:L) (P Q:I-> L[X]) (k:I->ℕ)
  (hd:h.natDegree<=4) (fd:f.natDegree<=5) (bd:B.natDegree<= e) (room:13<= e)
  (hn:∀i,Q i≠0) (pair:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (y:I-> FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (src:h=C a*X^4+C b*X^2+C c) (b0:X∣b) (h0:X∣h.eval (C α))
  (m3:X^2∣b->¬X^4∣h.eval (C α))
  (rk:X^Vv∣r) (kh:∀i,X^(k i)∣form h 4 (P i) (Q i)) (v:Vv=0\/2<= Vv):
  let u:=if Vv=0 then 1 else 0
  ∃A:BiPoly L,(0< Vv-> C X∣A)/\(C (X^u)*B+h*A).natDegree<= e/\
   ∀i,(P i).eval 0=α*(Q i).eval 0-> X^(3*k i+Vv+(u+1))∣form (C (X^u)*B+h*A) e (P i) (Q i):=by
  let tag:=fun i=>(P i).eval 0=α*(Q i).eval 0
  have hy (i:I)(hi:tag i):high 0 (y i)/\high 1 (y i+φ (C α)):=wxk (pair i) hi (ye i)
  have ho (i:I)(hi:tag i):high (k i) (V(y i) h):=by
   have qn:(Q i).eval 0≠0:=by
    intro zero
    unfold tag at hi
    rw[zero,mul_zero] at hi
    exact (pair i).elim (fun h=>h hi) (fun h=>h zero)
   exact zbP qn (hn i) (ye i) hd (kh i)
  obtain ⟨T,te,peak⟩:=xb0 src b0 m3 tag y k hy ho
  obtain ⟨H,ad,eq⟩:=uA22 src hd b0 h0 te
  let D:=C r*zFb H f h α
  have deg:(C X*B+h*D).natDegree<= e:=qjC hd fd ad α r bd room
  have raw (i:I) (hi:tag i):high (3*k i+Vv+2) (V(y i) (C X*B+h*D)):=by
   apply zSu N α eq (hy i hi).1 (hy i hi).2 (ho i hi) _ (slo i).symm (recov i) rk
   have q:=(high.basic a).mul (peak i hi)
   rw[zero_add] at q
   simpa only [ze3,map_mul,map_add,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] using q
  dsimp only
  by_cases ze:Vv=0
  ·rw[if_pos ze,pow_one]
   refine ⟨D,by omega,deg,fun i hi=>ziA (hn i) (ye i) deg (raw i hi)⟩
  rw[if_neg ze,pow_zero,map_one,one_mul]
  have dd:(C (X:L[X]))^2∣D:=by
   have p:(X:L[X])^2∣r:=dvd_trans (pow_dvd_pow _ (show 2<= Vv by omega)) rk
   rw[<-map_pow]
   exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) p) _
  obtain ⟨U,du,q,deg'⟩:=xm4 hd bd deg dd
  refine ⟨U,fun _=>du,deg',?_⟩
  intro i hi
  apply ziA (hn i) (ye i) deg'
  apply peel
  have hp:=raw i hi
  rw[q,map_mul] at hp
  simpa only [coe_eval₂RingHom,eval₂_C] using hp
end
section
variable {I:Type} {r:L[X]} {Vv:ℕ}
include N in
theorem qBH (α:L) (P Q:I-> L[X]) (k:I->ℕ)
  (hd:h.natDegree<=4) (fd:f.natDegree<=5) (bd:B.natDegree<= e) (room:13<= e)
  (hn:∀i,Q i≠0) (pair:∀i,(P i).eval 0≠0\/(Q i).eval 0≠0)
  (y:I-> FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (hv:4<= Vv) (rk:X^Vv∣r) (kh:∀i,X^(k i)∣form h 4 (P i) (Q i)):
  ∃A:BiPoly L,(0< Vv-> C X∣A)/\(B+h*A).natDegree<= e/\
   ∀i,(P i).eval 0=α*(Q i).eval 0-> X^(3*k i+Vv+1)∣form (B+h*A) e (P i) (Q i):=by
  obtain ⟨p,hp⟩:=rk
  let q:=X^(Vv-2)*p
  have q2:(X:L[X])^2*q=r:=by
   dsimp only[q]
   rw[<-mul_assoc,<-pow_add,Nat.add_sub_of_le (by omega:2<= Vv),hp]
  let D:=C q*zFb h f h α
  have da:D.natDegree<=9:=
   (natDegree_C_mul_le _ _).trans (uA20 α hd fd hd)
  have deg:(B+h*D).natDegree<= e:=
   (natDegree_add_le _ _).trans (max_le bd (natDegree_mul_le.trans (by omega)))
  refine ⟨D,?_,deg,?_⟩
  ·intro _
   have qx:(X:L[X])∣q:=dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
   exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) qx) _
  intro i hit
  have qn:(Q i).eval 0≠0:=by
   intro z;rw[z,mul_zero] at hit
   exact (pair i).elim (fun h=>h hit) (fun h=>h z)
  obtain ⟨yy,hi⟩:=wxk (pair i) hit (ye i)
  apply ziA (hn i) (ye i) deg
  have hh:=zbP qn (hn i) (ye i) hd (kh i)
  have qu:high (Vv-2) (φ q):=hpoly (dvd_mul_right _ _)
  have u:=(qu.mul (hh.pow 3)).mul (zoD N α hi)
  rw[show Vv-2+k i*3+3=3*k i+Vv+1 by omega] at u
  convert u using 1
  dsimp only[D,zFb]
  simp only[_root_.map_add,_root_.map_mul]
  rw[recov,<-q2,map_mul,map_pow,slo]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X]
  ring
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
section
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
end
section
variable {I:Type} {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I-> L[X]}
variable (v:Frame w G H J e g h B P Q)
namespace Frame
include v
theorem uApn (x α:L) (p:I->ℕ)
  (room:13<= e)
  (hit:∀i,p i=if (P i).eval x=α*(Q i).eval x then 1 else 0)
  (raw:∀i,X^(3*we4 w H 4 h P Q (some x) i+2*wrp w G g (some x))∣
   form (chart w J B (some x)) e (up w P Q (some x) i) (dn Q (some x) i)):
  Bench (chart w H h (some x)) (chart w J B (some x)) e (up w P Q (some x)) (dn Q (some x))
   (we4 w H 4 h P Q (some x)) p α (wrp w G g (some x)):=by
 refine ⟨⟨?_,natDegree_map_le.trans v.sheet.bd,?_,fun i=>wjY (v.sheet.qn i) _ _,
   v.sheet.wmf _,?_,fun i=>rfl⟩,room,?_,?_,raw⟩
 ·exact (wkL v.zjW.gn w H _).2.trans v.hd
 ·rw[chart,chart,resultant_map_map]
  exact (map_ne_zero_iff (taylorEquiv x) (taylorEquiv x).injective).mpr v.rn
 ·intro i
  rw[up,dn,wgJ 4 v.hc (v.sheet.pd i)]
  exact wjY (v.fn i) _ _
 ·intro i
  simpa only [up,dn,uni,taylor_eval,zero_add] using hit i
 intro gt
 apply (v.sheet.zAb (some x)).resolve_left
 intro nn
 have gd:(chart w G g (some x)).natDegree=0:=
    Nat.eq_zero_of_le_zero (natDegree_map_le.trans v.sheet.gd)
 rw[eq_C_of_natDegree_eq_zero gd,Polynomial.map_C,coe_evalRingHom] at nn
 have nc:(chart w G g (some x)).coeff 0≠0:=by
   rw[<- gd]
   exact leadingCoeff_ne_zero.mpr (wkL v.sheet.gn w G _).1
 have gv:((chart w G g (some x)).coeff 0).eval 0=0:=(rootMultiplicity_pos nc).mp gt
 exact nn (by rw[gv,C_0])
theorem VsI (x:L) {f:L[X][X]} {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
  (eq:∀i,let y:=φ (P i)/φ (Q i)
     V(y) f=V(y) h*d.d1 y/\
     V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y):
  let h':=chart w H h (some x)
  let f':=f.map (shifted x)
  let g':=chart w G g (some x)
  let B':=chart w J B (some x)
  let r:=(g'.coeff 0)^2
  X^(2*wrp w G g (some x))∣r/\
  ∃y:I-> FractionRing L[X],(∀i,φ (dn Q (some x) i)*y i=φ (up w P Q (some x) i))/\
    (∀i,V(y i) f'=V(y i) h'*d.d1 (y i))/\
    (∀i,V(y i) B'=φ r*(V(y i) h'^3*d.d2 (y i))):=by
  intro h' f' g' B' r
  let y:=fun i=>φ (P i)/φ (Q i)
  refine ⟨?_,fun i=>Grove.move x (y i),?_,?_,?_⟩
  ·rw[mul_comm,pow_mul]
   exact pow_dvd_pow_of_dvd (by simpa only [wrp,g',map_zero,sub_zero] using pow_rootMultiplicity_dvd (g'.coeff 0) 0) _
  ·intro i
   change φ (taylor x (Q i))*Grove.move x (y i)=φ (taylor x (P i))
   rw[<-move_map,<-move_map,<-map_mul]
   have nz:φ (Q i)≠0:=(map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr (v.sheet.qn i)
   rw[show φ (Q i)*y i=φ (P i) from mul_div_cancel₀ _ nz]
  ·intro i
   have u:=congrArg (Grove.move x) (eq i).1
   rw[map_mul,Grove.move_eval,Grove.move_eval,(u4s N x (y i)).1] at u
   exact u
  intro i
  have u:=congrArg (Grove.move x) (eq i).2
  rw[map_mul,map_mul,map_pow,map_pow,Grove.move_eval,Grove.move_eval,Grove.move_eval,(u4s N x (y i)).2,mul_assoc] at u
  have gd:g'.natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_map_le.trans v.sheet.gd)
  have tz:V(Grove.move x (y i)) g'=φ (g'.coeff 0):=by
   exact (congrArg (V(Grove.move x (y i))) (eq_C_of_natDegree_eq_zero gd)).trans (eval₂_C _ _)
  unfold r
  rw[map_pow,<-tz]
  exact u
end Frame
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
end UnitBlockDarbouxVertPrice51
end
