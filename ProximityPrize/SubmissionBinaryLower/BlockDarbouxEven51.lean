import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import Mathlib.Algebra.Polynomial.HasseDeriv
set_option linter.all false















set_option Elab.async false
section
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open scoped Classical BigOperators
def form {R:Type} [CommRing R] (p:R[X]) (n:ℕ) (u v:R):R:=
 ∑i∈Finset.range (n+1),p.coeff i*u^i*v^(n-i)
theorem form_map {R S:Type} [CommRing R] [CommRing S] (f:R→+*S)
  (p:R[X]) (n:ℕ) (u v:R):
  f (form p n u v)=form (p.map f) n (f u) (f v):=by
 simp only[form,map_sum,map_mul,map_pow,coeff_map]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
structure System (N a b c δ p q r s:K[X]):Prop where
 e3:(N*a*p).derivative=δ*p^2
 e2:(N*(a*r+b*p)).derivative=δ*q^2
 e1:(N*(b*r+c*p)).derivative=δ*r^2
 e0:(N*c*r).derivative=δ*s^2
namespace System
variable {N a b c δ p q r s:K[X]}
end System
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
section
open Finset
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open scoped Classical BigOperators
variable {I:Type} [Fintype I]
def potential (D:I→ I→ℝ) (v:I→ℝ) (i:I):= ∑ j,D i j*v j
def energy (D:I→ I→ℝ) (r v:I→ℝ):=
 ∑ i,(2*r i-potential D v i)*v i
def move (v:I→ℝ) (i:I) (u:ℝ):=fun j=> v j+if i=j then u else 0
theorem variation {D:I→ I→ℝ} (sym: ∀ i j,D i j=D j i)
  (r v:I→ℝ) (i:I) (u:ℝ):
  energy D r (move v i u) =
  energy D r v+u*(2*(r i-potential D v i)-D i i*u):=by
 have p (j:I):potential D (move v i u) j=potential D v j+D i j*u:=by
  simp only[potential,move,mul_add,Finset.sum_add_distrib]
  simp[mul_ite,sym j i]
 unfold energy
 simp only[p,move,sub_add_eq_sub_sub,mul_add,sub_mul,Finset.sum_add_distrib,
  Finset.sum_sub_distrib]
 simp only[mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
 simp only[mul_right_comm (D i _) u,←Finset.sum_mul]
 unfold potential
 ring
theorem pivot {D:I→ I→ℝ} (sym: ∀ i j,D i j=D j i)
  (diag: ∀ i,0< D i i) (nn: ∀i j,0≤ D i j)
  (r:I→ℝ) (rn: ∀i,0≤ r i):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,r i≤ potential D v i) ∧
   (∀i,0< v i→ potential D v i=r i):=by
 let c:I→ℝ:=fun i=>r i/D i i
 have hc:(0:I→ℝ)≤ c:=fun i=>div_nonneg (rn i) (diag i).le
 have ct:Continuous (energy D r):=by
  refine continuous_finsetSum _ (fun i _=>Continuous.mul (Continuous.sub continuous_const ?_) (continuous_apply i))
  exact continuous_finsetSum _ (fun j _=>continuous_const.mul (continuous_apply j))
 obtain ⟨v,hv,h⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hc) ct.continuousOn
 have step (i:I) (u:ℝ) (lo:0≤ v i+u) (hi:v i+u≤ c i):
   u*(2*(r i-potential D v i)-D i i*u)≤0:=by
  have mem:move v i u∈Set.Icc (0:I→ℝ) c:=by
   constructor
   ·intro j
    by_cases e:i=j
    ·subst j;simp[move,lo]
    ·simpa [move,e] using hv.1 j
   ·intro j
    by_cases e:i=j
    ·subst j;simp[move,hi]
    ·simpa [move,e] using hv.2 j
  have h':energy D r (move v i u)≤energy D r v:=h mem
  rwa [variation sym,add_le_iff_nonpos_right] at h'
 have lower (i:I):r i≤ potential D v i:=by
  by_contra! h'
  have hpos:=diag i
  let u:=(r i-potential D v i)/D i i
  have hu:0< u:=div_pos (sub_pos.mpr h') hpos
  have huv:D i i*u=r i-potential D v i:=mul_div_cancel₀ _ hpos.ne'
  have base:D i i*v i≤potential D v i:=
   Finset.single_le_sum (f:=fun j=>D i j*v j)
    (fun j _=>mul_nonneg (nn i j) (hv.1 j)) (Finset.mem_univ _)
  have hi:v i+u≤ c i:=by
   apply (le_div_iff₀ hpos).mpr
   linarith
  have q:=step i u (add_nonneg (hv.1 i) hu.le) hi
  exact (not_lt.mpr q) (mul_pos hu (by linarith))
 refine ⟨v,hv.1,lower,?_⟩
 intro i hi
 apply le_antisymm _ (lower i)
 by_contra! h'
 have hp:=diag i
 let u:=min (v i) ((potential D v i-r i)/D i i)
 have hu:0< u:=lt_min hi (div_pos (sub_pos.mpr h') hp)
 have huv:u*D i i≤potential D v i-r i:=(le_div_iff₀ hp).mp (min_le_right _ _)
 have q:=step i (-u) (by linarith [show u≤ v i from min_le_left _ _])
  (le_trans (by linarith) (hv.2 i))
 exact (not_lt.mpr q) (mul_pos_of_neg_of_neg (neg_neg_of_pos hu) (by linarith))
structure Paths (Γ:Type) where
 d:Γ→Γ→ℝ
 self: ∀u,0< d u u
 nn: ∀u v,0≤ d u v
 sym: ∀u v,d u v=d v u
 tree: ∀u v w,min (d u v) (d v w)≤ d u w
variable {Γ:Type}
namespace Paths
variable (p:Paths Γ) (y:I→Γ)
def run (v:I→ℝ) (u:Γ):= ∑i,p.d u (y i)*v i
theorem closest (v:I→ℝ) (vn:∀i,0≤ v i) (u:Γ) (h:0< p.run y v u):
  ∃i,0< v i∧p.run y v u≤p.run y v (y i) ∧
    p.run y v u≤p.d u (y i)*(∑j,v j):=by
 let S:=Finset.univ.filter (fun i=>0< v i)
 have ss:S.Nonempty:=by
  by_contra e
  have vo: ∀i,v i=0:=by
   intro i
   apply le_antisymm _ (vn i)
   exact le_of_not_gt (fun hi=>e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  simp[run,vo] at h
 obtain ⟨i,hi,m⟩:=S.exists_max_image (fun j=>p.d u (y j)) ss
 refine ⟨i,(Finset.mem_filter.mp hi).2,?_,?_⟩
 ·apply Finset.sum_le_sum
  intro j _
  rcases (vn j).eq_or_lt with q|q
  ·simp[←q]
  apply mul_le_mul_of_nonneg_right _ q.le
  have e:=p.tree (y i) u (y j)
  rwa [p.sym (y i) u,min_eq_right (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))] at e
 ·rw[Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases (vn j).eq_or_lt with q|q
  ·simp[←q]
  exact mul_le_mul_of_nonneg_right (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩)) q.le
theorem vertical:
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=1) ∧
   ∀u,p.run y v u≤1:=by
 obtain ⟨v,vn,vl,ve⟩:=pivot (D:=fun i j=>p.d (y i) (y j))
  (fun i j=>p.sym _ _) (fun i=>p.self _) (fun i j=>p.nn _ _) (fun _=>1) (fun _=>by norm_num)
 have ub (u:Γ):p.run y v u≤1:=by
  by_contra! h
  obtain ⟨i,hi,ru,_⟩:=p.closest y v vn u (zero_lt_one.trans h)
  exact (not_lt.mpr (ru.trans (ve i hi).le)) h
 exact ⟨v,vn,fun i=>le_antisymm (ub _) (vl _),ub⟩
theorem root (a:Γ):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a) ∧
   (∀u,p.run y v u≤ p.d u a)∧(∑i,v i)≤1:=by
 obtain ⟨v,vn,vl,ve⟩:=pivot (D:=fun i j=>p.d (y i) (y j))
  (fun i j=>p.sym _ _) (fun i=>p.self _) (fun i j=>p.nn _ _)
  (fun i=>p.d (y i) a) (fun i=>p.nn _ _)
 have mass:(∑i,v i)≤1:=by
  by_contra! h
  let S:=Finset.univ.filter (fun i=>0< v i)
  have ss:S.Nonempty:=by
   by_contra e
   have vo: ∀i,v i=0:=by
    intro i
    apply le_antisymm _ (vn i)
    exact le_of_not_gt (fun hi=>e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
   norm_num[vo] at h
  obtain ⟨i,hi,m⟩:=S.exists_min_image (fun j=>p.d (y j) a) ss
  have vi:0< v i:=(Finset.mem_filter.mp hi).2
  have e:p.run y v (y i)=p.d (y i) a:=ve i vi
  have dn:0< p.d (y i) a:=by
   rw[←e]
   exact lt_of_lt_of_le (mul_pos (p.self _) vi) (Finset.single_le_sum
    (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (vn j))
    (Finset.mem_univ _))
  have sm:p.d (y i) a*(∑j,v j)≤p.run y v (y i):=by
   rw[Finset.mul_sum]
   apply Finset.sum_le_sum
   intro j _
   rcases (vn j).eq_or_lt with q|q
   ·simp[←q]
   apply mul_le_mul_of_nonneg_right _ q.le
   have l:=p.tree (y i) a (y j)
   rwa [p.sym a (y j),min_eq_left (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))] at l
  exact (not_lt.mpr (sm.trans e.le)) (lt_mul_of_one_lt_right dn h)
 have ub (u:Γ):p.run y v u≤p.d u a:=by
  by_contra! h
  obtain ⟨i,hi,ru,q⟩:=p.closest y v vn u ((p.nn _ _).trans_lt h)
  have ra:=h.trans_le (ru.trans (ve i hi).le)
  have du:=h.trans_le (q.trans (mul_le_of_le_one_right (p.nn _ _) mass))
  exact (not_lt.mpr (p.tree u (y i) a)) (lt_min du ra)
 exact ⟨v,vn,fun i=>le_antisymm (ub _) (vl _),ub,mass⟩
end Paths
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Paths
open scoped Classical BigOperators
variable {I A F Γ:Type} [Fintype I] [Fintype A] [Fintype F]
variable (p:Paths Γ) (y:I→Γ)
def near (u:Γ) (v:Γ):ℝ:=if 0< p.d u v then 1 else 0
def count (u:Γ) (β:F→Γ):ℝ:=∑ l,p.near u (β l)
theorem residue {u z v:Γ} (l:0< p.d u z) (r:0< p.d v z):
  0< p.d u v:=
 (lt_min l ((p.sym v z) ▸ r:0<p.d z v)).trans_le (p.tree u z v)
def asks (q:I→ℝ) (u:Γ) (b:ℝ) (β:F→Γ):Prop:=
 ∀i,0< p.d u (y i)→q i≤b + ∑ l,p.d (y i) (β l)
def basal (q:I→ℝ) (β:F→Γ):Prop:=
 ∀ u,∃β':F→Γ,p.asks y q u 0 β'∧p.count u β'≤ p.count u β
def hit (q:I→ℝ) (u:Γ) (price:ℝ) (F:Type) [Fintype F]:Prop:=
 ∃ (b:ℝ) (β:F→Γ),0≤ b∧p.asks y q u b β∧b+∑l,p.d u (β l)≤ price
theorem absorb {q:I→ℝ} {a:Γ} {price:ℝ} (h:p.hit y q a price F):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a) ∧
    ∑i,q i*v i≤ price:=by
 obtain ⟨v,vn,ve,ub,mass⟩:=p.root y a
 obtain ⟨b,β,bn,w,hr⟩:=h
 refine ⟨v,vn,ve,?_⟩
 calc
  _ ≤ ∑i,(b + ∑l,p.d (y i) (β l))*v i:=by
   apply Finset.sum_le_sum
   intro i _
   rcases (vn i).eq_or_lt with qi|qi
   ·simp[←qi]
   have positive:0<p.d a (y i):=by
    rw[p.sym,←ve]
    exact lt_of_lt_of_le (mul_pos (p.self _) qi) (Finset.single_le_sum
     (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (vn j))
     (Finset.mem_univ _))
   exact mul_le_mul_of_nonneg_right (w i positive) qi.le
  _≤b + ∑l,p.d a (β l):=by
   simp only[add_mul,Finset.sum_add_distrib,Finset.sum_mul,←Finset.mul_sum]
   apply add_le_add (mul_le_of_le_one_right bn mass)
   rw[Finset.sum_comm]
   apply Finset.sum_le_sum
   intro l _
   simpa only [run,p.sym (β l)] using ub (β l)
  _≤_:=hr
theorem absorbAt {q v:I→ℝ} {β:F→Γ}
  (h:p.basal y q β) (vn:∀i,0≤ v i) (ub:∀u,p.run y v u≤1)
  (u:Γ) (T:Finset I) (same:∀i∈T,0< p.d u (y i)):
  ∑i∈T,q i*v i≤ p.count u β:=by
 obtain ⟨β',w,le⟩:=h u
 calc
  _ ≤ ∑i∈T,(∑l,p.d (y i) (β' l))*v i:=by
   apply Finset.sum_le_sum
   intro i hi
   apply mul_le_mul_of_nonneg_right _ (vn i)
   simpa only [zero_add] using w i (same i hi)
  _≤p.count u β':=by
   simp only[Finset.sum_mul]
   rw[Finset.sum_comm]
   apply Finset.sum_le_sum
   intro l _
   unfold near
   split
   ·apply le_trans _ (ub (β' l))
    unfold run
    simp only[p.sym (β' l)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
     (fun i _ _=>mul_nonneg (p.nn _ _) (vn i))
   ·rename_i hn
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i hi
    have eq:p.d (y i) (β' l)=0:=by
     rw[p.sym]
     exact le_antisymm (le_of_not_gt (fun e=>hn (p.residue (same i hi) e))) (p.nn _ _)
    rw[eq,zero_mul]
  _≤_:=le
def around (T:Finset I) (a:Γ):ℝ:=if ∃i∈T,0< p.d (y i) a then 1 else 0
theorem absorbAny {q v:I→ℝ} {β:F→Γ}
  (h:p.basal y q β) (vn:∀i,0≤ v i) (ub:∀u,p.run y v u≤1)
  (T:Finset I): ∑i∈T,q i*v i≤∑l,p.around y T (β l):=by
 induction T using Finset.strongInductionOn with
 | _ T ih=>
 rcases T.eq_empty_or_nonempty with ht|⟨j,hj⟩
 ·simp[ht,around]
 let R:I→ Prop:=fun i=>0< p.d (y j) (y i)
 let S:=T.filter (fun i=>¬R i)
 have ss:S ⊂ T:=by
  refine ⟨Finset.filter_subset _ _,fun hst=>?_⟩
  exact (Finset.mem_filter.mp (hst hj)).2 (p.self _)
 have hr:=p.absorbAt y h vn ub (y j) (T.filter R)
  (fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Finset.sum_filter_add_sum_filter_not T R]
 apply le_trans (add_le_add hr (ih S ss))
 unfold count
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro l _
 unfold around near
 by_cases e:0< p.d (y j) (β l)
 ·have no: ¬∃i∈S,0< p.d (y i) (β l):=by
   rintro ⟨i,hi,he⟩
   exact (Finset.mem_filter.mp hi).2 (p.residue e he)
  rw[if_neg no,if_pos e,if_pos (show ∃i∈T,0< p.d (y i) (β l) from ⟨j,hj,e⟩),add_zero]
 ·rw[if_neg e,zero_add]
  split
  ·rename_i ht
   obtain ⟨i,hi,lt⟩:=ht
   rw[if_pos (show ∃i∈T,0< p.d (y i) (β l) from ⟨i,ss.1 hi,lt⟩)]
  ·split<;>norm_num
theorem absorbZero {q:I→ℝ} {β:F→Γ} (h:p.basal y q β):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=1) ∧
    ∑i,q i*v i≤(Fintype.card F:ℝ):=by
 obtain ⟨v,vn,ve,ub⟩:=p.vertical y
 refine ⟨v,vn,ve,le_trans (p.absorbAny y h vn ub Finset.univ) ?_⟩
 suffices (∑l,p.around y Finset.univ (β l))≤∑_l:F,(1:ℝ) by simpa using this
 apply Finset.sum_le_sum
 intro i _
 unfold around
 split<;>norm_num
theorem project (q a:I→ℝ) (α:A→Γ) (u:ℝ) (price:A→ℝ) (un:0≤ u)
  (ae:∀i,a i=u+∑j,p.d (y i) (α j))
  (hf:∀j,p.hit y q (α j) (price j) F)
  (vert:0< u → ∃β:F→Γ,p.basal y q β):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=a i) ∧
    ∑i,q i*v i≤ u*(Fintype.card F:ℝ) + ∑j,price j:=by
 obtain ⟨w,wn,we,wt⟩: ∃w:I→ℝ,(∀i,0≤ w i)∧(∀i,p.run y w (y i)=u) ∧
    ∑i,q i*w i≤ u*(Fintype.card F:ℝ):=by
  rcases un.eq_or_lt with ue|up
  ·exact ⟨fun _=>0,by simp,by simp[run,←ue],by simp[←ue]⟩
  obtain ⟨β,hb⟩:=vert up
  obtain ⟨z,zn,ze,zt⟩:=p.absorbZero y hb
  refine ⟨fun i=>z i*u,fun i=>mul_nonneg (zn i) un,?_,?_⟩
  ·intro i
   simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using
    congrArg (·*u) (ze i)
  ·simp only[←mul_assoc,←Finset.sum_mul]
   rw[mul_comm u]
   exact mul_le_mul_of_nonneg_right zt un
 choose z zn ze zt using fun j=>p.absorb y (hf j)
 refine ⟨fun i=>w i+∑j,z j i,
  fun i=>add_nonneg (wn i) (Finset.sum_nonneg (fun j _=>zn j i)),?_,?_⟩
 ·intro i
  rw[ae,←we i]
  unfold run
  simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw[Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>ze j i
 ·simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add wt
  rw[Finset.sum_comm]
  exact Finset.sum_le_sum fun j _=>zt j
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Paths
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open scoped Classical BigOperators
variable {I A F Γ:Type} [Fintype I] [Fintype A] [Fintype F]
def Cover (D:I→ I→ℝ) (k:I→ℝ) (b:ℝ):Prop:=
 ∀ c:I→ℝ,0≤ b+2*(∑i,c i*k i)+∑i,c i*(∑j,D i j*c j)
theorem bill {D:I→ I→ℝ} {a k:I→ℝ} {b res:ℝ}
  (sym:∀i j,D i j=D j i)
  (v:I→ℝ) (a₀:∀i,potential D v i=a i)
  (lo:∑i,(2*a i+k i)*v i≤res) (cov:Cover D k b) (s:ℝ):
  2*s*(∑i,(4*a i+k i))≤8*res+b+s^2*(∑i,∑j,D i j):=by
 let c:I→ℝ:=fun i=>4*v i-s
 have act (i:I):(∑j,D i j*c j)=4*a i-s*(∑j,D i j):=by
  simp only[←a₀ i,potential,c,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1<;>apply Finset.sum_congr rfl<;>intros<;>ring
 have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[←a₀]
  apply Finset.sum_congr rfl
  intro j _
  rw[sym i j,mul_comm]
 have e:(2*(∑i,c i*k i)+∑i,c i*(∑j,D i j*c j)) =
   8*(∑i,(2*a i+k i)*v i)+s^2*(∑i,∑j,D i j)-2*s*(∑i,(4*a i+k i))
    -4*s*((∑i,v i*(∑j,D i j))-(∑i,a i)):=by
  simp only[act,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only[c,←Finset.mul_sum]
  ring
 rw[av,sub_self,mul_zero,sub_zero] at e
 linarith [cov c]
theorem Paths.price (p:Paths Γ) (y:I→Γ) {k a:I→ℝ} {b res:ℝ}
  (α:A→Γ) (u:ℝ) (cost:A→ℝ) (un:0≤ u)
  (ae:∀i,a i=u+∑j,p.d (y i) (α j))
  (hf:∀j,p.hit y (fun i=>2*a i+k i) (α j) (cost j) F)
  (vert:0< u → ∃β:F→Γ,p.basal y (fun i=>2*a i+k i) β)
  (rc:u*(Fintype.card F:ℝ) + ∑j,cost j≤ res)
  (cov:Cover (fun i j=>p.d (y i) (y j)) k b)
  (s:ℝ):
  2*s*(∑i,(4*a i+k i))≤8*res+b+s^2*(∑i,∑j,p.d (y i) (y j)):=by
 obtain ⟨v,_,ve,le⟩:=p.project y _ a α u cost un ae hf vert
 exact bill (fun i j=>p.sym _ _) v ve (le.trans rc) cov s
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Paths
open scoped Classical BigOperators
variable {I A F Γ:Type} [Fintype I] [Fintype A] [Fintype F]
variable (p:Paths Γ) (y:I→Γ)
theorem absorbPlus {q:I→ℝ} {a:Γ} {price:ℝ} (h:p.hit y q a price F):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a) ∧
    (∀s,p.run y v s≤ p.d s a) ∧ ∑i,q i*v i≤ price:=by
 obtain ⟨v,vn,ve,ub,mass⟩:=p.root y a
 obtain ⟨b,β,bn,w,hr⟩:=h
 refine ⟨v,vn,ve,ub,?_⟩
 calc
  _ ≤ ∑i,(b + ∑l,p.d (y i) (β l))*v i:=by
   apply Finset.sum_le_sum
   intro i _
   rcases (vn i).eq_or_lt with qi|qi
   ·simp[←qi]
   have positive:0<p.d a (y i):=by
    rw[p.sym,←ve]
    exact lt_of_lt_of_le (mul_pos (p.self _) qi) (Finset.single_le_sum
     (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (vn j))
     (Finset.mem_univ _))
   exact mul_le_mul_of_nonneg_right (w i positive) qi.le
  _≤b + ∑l,p.d a (β l):=by
   simp only[add_mul,Finset.sum_add_distrib,Finset.sum_mul,←Finset.mul_sum]
   apply add_le_add (mul_le_of_le_one_right bn mass)
   rw[Finset.sum_comm]
   apply Finset.sum_le_sum
   intro l _
   simpa only [run,p.sym (β l)] using ub (β l)
  _≤_:=hr
theorem absorbZeroPlus {q:I→ℝ} {β:F→Γ} (h:p.basal y q β):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=1) ∧
    (∀s,p.run y v s≤1) ∧ ∑i,q i*v i≤(Fintype.card F:ℝ):=by
 obtain ⟨v,vn,ve,ub⟩:=p.vertical y
 refine ⟨v,vn,ve,ub,le_trans (p.absorbAny y h vn ub Finset.univ) ?_⟩
 suffices (∑l,p.around y Finset.univ (β l))≤∑_l:F,(1:ℝ) by simpa using this
 apply Finset.sum_le_sum
 intro i _
 unfold around
 split<;>norm_num
theorem projectPlus (q a:I→ℝ) (α:A→Γ) (u:ℝ) (price:A→ℝ) (un:0≤ u)
  (ae:∀i,a i=u+∑j,p.d (y i) (α j))
  (hf:∀j,p.hit y q (α j) (price j) F)
  (vert:0< u → ∃β:F→Γ,p.basal y q β):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=a i) ∧
    (∀s,p.run y v s≤ u+∑j,p.d s (α j)) ∧ ∑i,q i*v i≤ u*(Fintype.card F:ℝ) + ∑j,price j:=by
 obtain ⟨w,wn,we,wu,wt⟩: ∃w:I→ℝ,(∀i,0≤ w i)∧(∀i,p.run y w (y i)=u) ∧
    (∀s,p.run y w s≤ u) ∧ ∑i,q i*w i≤ u*(Fintype.card F:ℝ):=by
  rcases un.eq_or_lt with ue|up
  ·exact ⟨fun _=>0,by simp,by simp[run,←ue],by simp[run,←ue],by simp[←ue]⟩
  obtain ⟨β,hb⟩:=vert up
  obtain ⟨z,zn,ze,zu,zt⟩:=p.absorbZeroPlus y hb
  refine ⟨fun i=>z i*u,fun i=>mul_nonneg (zn i) un,?_,?_,?_⟩
  ·intro i
   simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using
    congrArg (·*u) (ze i)
  ·intro s
   simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using
    mul_le_mul_of_nonneg_right (zu s) un
  ·simp only[←mul_assoc,←Finset.sum_mul]
   rw[mul_comm u]
   exact mul_le_mul_of_nonneg_right zt un
 choose z zn ze zu zt using fun j=>p.absorbPlus y (hf j)
 refine ⟨fun i=>w i+∑j,z j i,
  fun i=>add_nonneg (wn i) (Finset.sum_nonneg (fun j _=>zn j i)),?_,?_,?_⟩
 ·intro i
  rw[ae,←we i]
  unfold run
  simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw[Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>ze j i
 ·intro s
  unfold run
  simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add (wu s)
  rw[Finset.sum_comm]
  exact Finset.sum_le_sum fun j _=>zu j s
 ·simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add wt
  rw[Finset.sum_comm]
  exact Finset.sum_le_sum fun j _=>zt j
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Paths
end
end
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
section
open B6401ContactKerD
private theorem dy2 (P:BiPoly K):P.derivative.derivative=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro n
 rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
 rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
 ·rw[CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw[CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
private theorem dx2 (P:BiPoly K):dXBi (dXBi P)=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_dXBi,coeff_zero]
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
 rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
 ·rw[CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw[CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
omit [CharP K 2] in
private theorem dxy (Q:BiPoly K):dXBi Q.derivative=(dXBi Q).derivative:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_derivative,coeff_derivative,coeff_dXBi,
  derivative_mul,←Nat.cast_succ,derivative_natCast,mul_zero,add_zero]
omit [CharP K 2] in
private theorem dxC (e:K[X]):dXBi (C e)=C e.derivative:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 by_cases hk:k=0
 ·rw[hk,coeff_dXBi,coeff_C_zero,coeff_C_zero]
 ·rw[coeff_dXBi,coeff_C_of_ne_zero hk,derivative_zero,coeff_C_of_ne_zero hk]
omit [CharP K 2] in
private theorem dxzero:dXBi (0:BiPoly K)=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_zero,derivative_zero]
def quartic (a b c:K[X]):BiPoly K:=C a*X^4+C b*X^2+C c
def line (δ R:K[X]):BiPoly K:=C δ*X+C R
theorem quartic_derivative (a b c:K[X]):
  (quartic a b c).derivative=0:=by
 have t (P:BiPoly K):derivative (P^2)=0:=by
  rw[derivative_sq,CharTwo.two_eq_zero (R:=K[X]),map_zero,zero_mul,zero_mul]
 rw[quartic,show (X^4:BiPoly K)=(X^2)^2 by ring,map_add,map_add,
   derivative_C_mul,derivative_C_mul,t,t,derivative_C,mul_zero,mul_zero,zero_add,zero_add]
omit [CharP K 2] in
theorem line_derivative (δ R:K[X]):
  (line δ R).derivative=C δ:=by
 rw[line,map_add,derivative_C_mul,derivative_X,derivative_C,mul_one,add_zero]
omit [CharP K 2] in
theorem quartic_dx (a b c:K[X]):
  dXBi (quartic a b c)=quartic a.derivative b.derivative c.derivative:=by
 have powdx (n:ℕ):dXBi (X^n:BiPoly K)=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw[coeff_dXBi,coeff_X_pow,coeff_zero]
  split<;>simp
 simp only[quartic,dXBi_add,dXBi_mul,dxC,powdx,mul_zero,add_zero]
end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
section
open Polynomial B6401ContactKerD
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
def Hxx51 (g:BiPoly K):BiPoly K:=
 ∑ j∈g.support,monomial j (hasseDeriv 2 (g.coeff j))
def D51 (h f A:BiPoly K):=h*dXBi A+f*A.derivative
def J51 (h f A:BiPoly K):=
 h^2*Hxx51 A+h*f*dXBi A.derivative+f^2*hasseDeriv 2 A
def μ51 (h f:BiPoly K):=f*J51 h f h+h*J51 h f f
structure Plane51 (h f:BiPoly K):Prop where
 hy:h.derivative=0
 fx:dXBi f=0
 fy:f.derivative=dXBi h
structure Jet51 (h f B g:BiPoly K):Prop extends Plane51 h f where
 hn:h≠0
 gn:g≠0
 aligned:h*g^2∣B.derivative+g^2*J51 h f h+h*(D51 h f g)^2
 db:D51 h f B=g^2*μ51 h f
 fit:B*(B.derivative+g^2*J51 h f h+h*(D51 h f g)^2) +
  h*g^2*(J51 h f B+dXBi h*g^2*μ51 h f)=0
namespace Jet51
theorem dy2 (P:BiPoly K):P.derivative.derivative=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro n
 rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
 rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
 ·rw[CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw[CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
theorem dx2 (P:BiPoly K):dXBi (dXBi P)=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_dXBi,coeff_zero]
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
 rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
 ·rw[CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw[CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
omit [CharP K 2] in
theorem dxy (Q:BiPoly K):dXBi Q.derivative=(dXBi Q).derivative:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_derivative,coeff_derivative,coeff_dXBi,
  derivative_mul,←Nat.cast_succ,derivative_natCast,mul_zero,add_zero]
omit [CharP K 2] in
theorem dxzero:dXBi (0:BiPoly K)=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_zero,derivative_zero]
omit [CharP K 2] in
lemma coeff_Hxx51 (g:BiPoly K) (j:ℕ):
  (Hxx51 g).coeff j=hasseDeriv 2 (g.coeff j):=by
 unfold Hxx51
 rw[coeff_finset_sum]
 by_cases hj:j∈g.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro k _ hne;simp[hne]
  ·intro hnot;exact absurd hj hnot
 ·have h0:g.coeff j=0:=by simpa [mem_support_iff] using hj
  rw[h0,map_zero]
  apply Finset.sum_eq_zero
  intro k hk
  have hne:k≠j:=fun h=> hj (h ▸ hk)
  simp[hne]
omit [CharP K 2] in
theorem hmul {R:Type} [CommRing R] (P Q:R[X]):
  hasseDeriv 2 (P*Q)=hasseDeriv 2 P*Q+P.derivative*Q.derivative+P*hasseDeriv 2 Q:=by
 rw[hasseDeriv_mul]
 have e:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[e]
 simp[hasseDeriv_zero,hasseDeriv_one]<;>ring
omit [CharP K 2] in
theorem xxmul (P Q:BiPoly K):
  Hxx51 (P*Q)=Hxx51 P*Q+dXBi P*dXBi Q+P*Hxx51 Q:=by
 apply Polynomial.ext;intro j
 simp only[coeff_Hxx51,coeff_add,coeff_mul,coeff_dXBi,map_sum,hmul,Finset.sum_add_distrib]
omit [CharP K 2] in
theorem xxadd (P Q:BiPoly K):
  Hxx51 (P+Q)=Hxx51 P+Hxx51 Q:=by
 apply Polynomial.ext;intro j
 rw[coeff_Hxx51,coeff_add,map_add,coeff_add,coeff_Hxx51,coeff_Hxx51]
omit [CharP K 2] in
theorem hcomm {R:Type} [CommRing R] (P:R[X]):
  (hasseDeriv 2 P).derivative=hasseDeriv 2 P.derivative:=by
 change (derivative.comp (hasseDeriv 2)) P=((hasseDeriv 2).comp derivative) P
 rw[←hasseDeriv_one,hasseDeriv_comp,hasseDeriv_comp]
 rfl
omit [CharP K 2] in
theorem xx_dx (P:BiPoly K):dXBi (Hxx51 P)=Hxx51 (dXBi P):=by
 apply Polynomial.ext;intro j
 rw[coeff_dXBi,coeff_Hxx51,coeff_Hxx51,coeff_dXBi,hcomm]
omit [CharP K 2] in
theorem xx_dy (P:BiPoly K):(Hxx51 P).derivative=Hxx51 P.derivative:=by
 apply Polynomial.ext;intro j
 rw[coeff_derivative,coeff_Hxx51,coeff_Hxx51,coeff_derivative,←Nat.cast_succ,mul_comm _ (↑j.succ:K[X]),mul_comm (P.coeff _) (↑j.succ:K[X]),←nsmul_eq_mul,←nsmul_eq_mul,map_nsmul]
omit [CharP K 2] in
theorem yy_dx (P:BiPoly K):dXBi (hasseDeriv 2 P)=hasseDeriv 2 (dXBi P):=by
 apply Polynomial.ext;intro j
 rw[coeff_dXBi,hasseDeriv_coeff,hasseDeriv_coeff,coeff_dXBi,
  derivative_mul,derivative_natCast,zero_mul,zero_add]
omit [CharP K 2] in
theorem xx_yy (P:BiPoly K):Hxx51 (hasseDeriv 2 P)=hasseDeriv 2 (Hxx51 P):=by
 apply Polynomial.ext;intro j
 rw[coeff_Hxx51,hasseDeriv_coeff,hasseDeriv_coeff,coeff_Hxx51,←nsmul_eq_mul,←nsmul_eq_mul,map_nsmul]
omit [CharP K 2] in
theorem xx_zero:Hxx51 (0:BiPoly K)=0:=by
 apply Polynomial.ext;intro j
 rw[coeff_Hxx51,coeff_zero,map_zero]
theorem yy2 {R:Type} [CommRing R] [CharP R 2] (P:R[X]):
  hasseDeriv 2 (hasseDeriv 2 P)=0:=by
 change ((hasseDeriv 2).comp (hasseDeriv 2)) P=0
 rw[hasseDeriv_comp,LinearMap.smul_apply,nsmul_eq_mul,CharTwo.natCast_eq_mod,
  show Nat.choose (2+2) 2 % 2=0 by decide,Nat.cast_zero,zero_mul]
theorem xx2 (P:BiPoly K):Hxx51 (Hxx51 P)=0:=by
 apply Polynomial.ext;intro j
 rw[coeff_Hxx51,coeff_Hxx51,coeff_zero,yy2]
theorem sqdx (A:BiPoly K):dXBi (A^2)=0:=by
 rw[pow_two,dXBi_mul,mul_comm _ A]
 exact CharTwo.add_self_eq_zero _
theorem sqdy (A:BiPoly K):(A^2).derivative=0:=by
 rw[pow_two,derivative_mul,mul_comm _ A]
 exact CharTwo.add_self_eq_zero _
theorem sqxx (A:BiPoly K):Hxx51 (A^2)=(dXBi A)^2:=by
 rw[pow_two,xxmul]
 linear_combination A*Hxx51 A*CharTwo.two_eq_zero (R:=BiPoly K)
theorem sqyy (A:BiPoly K):hasseDeriv 2 (A^2)=A.derivative^2:=by
 rw[pow_two,hmul]
 linear_combination A*hasseDeriv 2 A*CharTwo.two_eq_zero (R:=BiPoly K)
omit [CharP K 2] in
theorem jadd (h f A B:BiPoly K):J51 h f (A+B)=J51 h f A+J51 h f B:=by
 unfold J51
 rw[xxadd,map_add,dXBi_add,map_add]
 ring
theorem jsq (h f A B:BiPoly K):J51 h f (A^2*B)=A^2*J51 h f B+(D51 h f A)^2*B:=by
 unfold J51 D51
 rw[xxmul,sqdx,sqxx,derivative_mul,sqdy,zero_mul,zero_mul,zero_add,dXBi_mul,sqdx,
  hmul,sqyy,sqdy,CharTwo.add_sq]
 ring
theorem Dadd (h f A B:BiPoly K):D51 h f (A+B)=D51 h f A+D51 h f B:=by
 unfold D51
 rw[dXBi_add,map_add]
 ring
theorem Dmul (h f A B:BiPoly K):D51 h f (A*B)=D51 h f A*B+A*D51 h f B:=by
 unfold D51
 rw[dXBi_mul,derivative_mul]
 ring
end Jet51
namespace Plane51
open Jet51
variable {h f:BiPoly K} (u:Plane51 h f)
include u
theorem D2 (A:BiPoly K):D51 h f (D51 h f A)=dXBi h*D51 h f A:=by
 unfold D51
 rw[dXBi_add,dXBi_mul,dXBi_mul,dx2,u.fx,map_add,derivative_mul,derivative_mul,
  u.hy,u.fy,dy2,dxy]
 linear_combination h*f*(dXBi A).derivative*CharTwo.two_eq_zero (R:=BiPoly K)
theorem py:(J51 h f h).derivative=0:=by
 unfold J51
 rw[u.hy,dxzero,mul_zero,add_zero,map_add,derivative_mul,derivative_mul,
  sqdy,sqdy,xx_dy,hcomm,u.hy,xx_zero,map_zero]
 ring
theorem qy:(J51 h f f).derivative=dXBi (J51 h f h):=by
 unfold J51
 rw[u.hy,dxzero,u.fy,dx2,mul_zero,add_zero,add_zero,
  map_add,derivative_mul,derivative_mul,sqdy,sqdy,xx_dy,hcomm,u.fy,
  dXBi_add,dXBi_mul,dXBi_mul,sqdx,sqdx,xx_dx,yy_dx]
 ring
theorem muy:(μ51 h f).derivative=dXBi h*J51 h f h+h*dXBi (J51 h f h):=by
 unfold μ51
 rw[map_add,derivative_mul,derivative_mul,u.fy,u.hy,u.py,u.qy]
 ring
theorem jjp:J51 h f (J51 h f h)=(dXBi h)^2*J51 h f h:=by
 have hh:J51 h f h=h^2*Hxx51 h+f^2*hasseDeriv 2 h:=by
  unfold J51
  rw[u.hy,dxzero,mul_zero,add_zero]
 have x:J51 h f (Hxx51 h)= f^2*hasseDeriv 2 (Hxx51 h):=by
  unfold J51
  rw[xx2,xx_dy,u.hy,xx_zero,dxzero]
  ring
 have y:J51 h f (hasseDeriv 2 h)= h^2*hasseDeriv 2 (Hxx51 h):=by
  unfold J51
  rw[yy2,hcomm,u.hy,map_zero,dxzero,xx_yy]
  ring
 rw[hh,jadd,jsq,jsq,x,y]
 unfold D51
 rw[u.hy,u.fy,u.fx]
 linear_combination h^2*f^2*hasseDeriv 2 (Hxx51 h)*CharTwo.two_eq_zero (R:=BiPoly K)
theorem jy (A:BiPoly K):
  (J51 h f A).derivative=J51 h f A.derivative+h*dXBi h*dXBi A.derivative:=by
 unfold J51
 rw[map_add,map_add,derivative_mul,derivative_mul,derivative_mul,derivative_mul,
  sqdy,sqdy,xx_dy,hcomm,u.hy,u.fy,←dxy,dy2,dxzero]
 ring
end Plane51
namespace Jet51
variable {h f B g:BiPoly K}
variable (u:Jet51 h f B g)
include u
omit u in
theorem square_of_flat (root: ∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (A:BiPoly K) (ay:A.derivative=0) (ax:dXBi A=0): ∃ U,A=U^2:=by
 have term: ∀ n:ℕ,∃ U:BiPoly K,monomial n (A.coeff n)=U^2:=by
  intro n
  by_cases pn:n%2=0
  ·have h:=congrArg (·.coeff n) ax
   rw[coeff_dXBi,coeff_zero] at h
   obtain ⟨z,e⟩:=root _ h
   exact ⟨monomial (n/2) z,by rw[pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,e,pow_two]⟩
  ·have h:=congrArg (·.coeff (n-1)) ay
   rw[coeff_derivative,←Nat.cast_succ,show Nat.succ (n-1)=n by omega,CharTwo.natCast_eq_mod,
    show n%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show n-1+1=n by omega] at h
   exact ⟨0,by rw[h,map_zero,zero_pow (by decide:(2:ℕ)≠0)]⟩
 have sum: ∀ s:Finset ℕ,∃ U:BiPoly K,(∑ n∈s,monomial n (A.coeff n))=U^2:=by
  intro s
  induction s using Finset.induction_on with
  | empty=> exact ⟨0,by simp⟩
  | @insert n s hn ih=>
   obtain ⟨u,eu⟩:=term n
   obtain ⟨v,ev⟩:=ih
   exact ⟨u+v,by rw[Finset.sum_insert hn,eu,ev,CharTwo.add_sq]⟩
 simpa only [←as_sum_support] using sum A.support
omit u in
theorem r_inj {A B:BiPoly K} (eq:A^2=B^2):A=B:=by
 have t:A+B=0:=by
  apply (pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
  rw[CharTwo.add_sq,eq,CharTwo.add_self_eq_zero]
 linear_combination t-B*CharTwo.two_eq_zero (R:=BiPoly K)
end Jet51
end
end
section
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
section
def heval (a b c δ R:K[X]):=a*R^4+b*R^2*δ^2+c*δ^4
structure Witness (N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]):Prop where
 system:System N a b c δ p q r s
 c4:a+N*(w4+a.derivative)=δ*p
 c3:N*w3=R*p+δ*q
 c2:b+N*(w2+b.derivative)=R*q+δ*r
 c1:N*w1=R*r+δ*s
 c0:c+N*(w0+c.derivative)=R*s
end
section
structure Raw (N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]) (μ:K):Prop where
 system:System N a b c δ p q r s
 c4:C μ*a+N*(w4+a.derivative)=δ*p
 c3:N*w3=R*p+δ*q
 c2:C μ*b+N*(w2+b.derivative)=R*q+δ*r
 c1:N*w1=R*r+δ*s
 c0:C μ*c+N*(w0+c.derivative)=R*s
 nz:p≠0
 flat:(p*r).derivative=0
 pair:p*s+q*r=0
end
section
structure Draft (N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]) (μ:K):Prop where
 system:System N a b c δ p q r s
 c4:C μ*a+N*(w4+a.derivative)=δ*p
 c3:N*w3=R*p+δ*q
 c2:C μ*b+N*(w2+b.derivative)=R*q+δ*r
 c1:N*w1=R*r+δ*s
 c0:C μ*c+N*(w0+c.derivative)=R*s
namespace Draft
variable {N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]} {μ:K}
variable (d:Draft N a b c δ R w4 w3 w2 w1 w0 p q r s μ)
end Draft
end
namespace Draft
