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
import ProximityPrize.SubmissionBinaryLower.JetComplete

set_option Elab.async false

set_option linter.all false

section UnitBlockDarbouxEven51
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
end Draft
end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxEven51

section UnitBlockDarbouxRank51
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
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
section
omit [CharP K 2] in
theorem sep {c:Finset E} {A:BiPoly K} (big:A.natDegree< c.card)
  (all:∀ y∈c,eval₂RingHom φ y A=0):A=0:=by
 by_contra n
 have nz:A.map φ≠0:=by
  intro e
  exact n ((Polynomial.map_injective φ (IsFractionRing.injective K[X] E)) (by simpa using e))
 have sub:c⊆(A.map φ).roots.toFinset:=by
  intro y hy
  rw[Multiset.mem_toFinset,mem_roots nz]
  change (A.map φ).eval y=0
  rw[←eval₂_eq_eval_map]
  exact all y hy
 exact big.not_ge ((Finset.card_le_card sub).trans
  ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)))
include N in
theorem iter (y:E):d.d1 (d.d1 y)=0∧d.d2 (d.d2 y)=0 ∧
  d.d1 (d.d2 y)=d.d2 (d.d1 y):=by
 obtain ⟨p,q,hq,ey⟩:=IsFractionRing.div_surjective K[X] y
 have qn:φ q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr
  (nonZeroDivisors.ne_zero hq)
 have e:(φ q)^4*y=φ (q^3*p):=by
  rw[←ey,map_mul,map_pow]
  field_simp
 have a:∀ x:E,d.d1 ((φ q)^4*x)=(φ q)^4*d.d1 x:=by
  intro x; rw[d.m1,(d.pow4 _).1,zero_mul,add_zero]
 have b:∀ x:E,d.d2 ((φ q)^4*x)=(φ q)^4*d.d2 x:=by
  intro x; rw[d.m2,(d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero]
 have dn (P:K[X]):P.derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with f|f
  ·rw[CharTwo.natCast_eq_mod (n+1),f,Nat.cast_zero,mul_zero]
  ·rw[CharTwo.natCast_eq_mod (n+1+1),f,Nat.cast_zero,mul_zero,zero_mul]
 have mul {x y:E}:(φ q)^4*x=(φ q)^4*y → x=y:=mul_left_cancel₀ (pow_ne_zero 4 qn)
 refine ⟨mul ?_,mul ?_,mul ?_⟩
 ·rw[←a,←a,e,N.map1,N.map1,hasseDeriv_one,dn,map_zero,mul_zero]
 ·rw[←b,←b,e,N.map2,N.map2,yy2,map_zero,mul_zero]
 ·rw[←a,←b,e,N.map2,N.map1,←b,←a,e,N.map1,N.map2,hasseDeriv_one,hcomm]
omit [CharP K 2] in
theorem dxC (a:K[X]):dXBi (C a)=C a.derivative:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_dXBi,coeff_C,coeff_C]
 split<;>simp
omit [CharP K 2] in
theorem xxC (a:K[X]):Hxx51 (C a)=C (hasseDeriv 2 a):=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_Hxx51,coeff_C,coeff_C]
 split<;>simp
omit [CharP K 2] in
theorem dxX:dXBi (X:BiPoly K)=0:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_dXBi,coeff_X,coeff_zero]
 split<;>simp
omit [CharP K 2] in
theorem xxX:Hxx51 (X:BiPoly K)=0:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_Hxx51,coeff_X,coeff_zero]
 split
 ·simpa only [map_one] using (hasseDeriv_C 2 (1:K) (by decide))
 ·exact map_zero _
omit [CharP K 2] in
theorem evC (y:E) (a:K[X]):eval₂RingHom φ y (C a)=φ a:=eval₂_C _ _
omit [CharP K 2] in
theorem evX (y:E):eval₂RingHom φ y X=y:=eval₂_X _ _
omit [CharP K 2] in
include N in
theorem chain (y:E) (A:BiPoly K) :
  let V:=eval₂RingHom φ y
  d.d1 (V A)=V (dXBi A)+d.d1 y*V A.derivative ∧
  d.d2 (V A)=V (Hxx51 A)+d.d1 y *V (dXBi A.derivative)+
   d.d1 y ^2*V (hasseDeriv 2 A)+d.d2 y*V A.derivative:=by
 dsimp only
 induction A using Polynomial.induction_on with
 | C a =>
  simp only[dxC,xxC,evC,derivative_C,dxzero,hasseDeriv_C _ _ (by decide:0<2),
   N.map1,N.map2,hasseDeriv_one,map_zero,mul_zero,add_zero,and_self]
 | add p q hp hq =>
  simp only[dXBi_add,map_add,xxadd,hp.1,hp.2,hq.1,hq.2]
  constructor<;>ring
 | monomial n a h =>
  rw[pow_succ,←mul_assoc]
  generalize hb:C a*X^n=P at h ⊢
  simp only[dXBi_mul,derivative_mul,dXBi_add,xxmul,hmul,dxX,xxX,
   derivative_X,hasseDeriv_X 2 (by decide),map_mul,map_add,
   evX,d.m1,d.m2,h.1,h.2,mul_zero,mul_one,add_zero]
  constructor<;>ring
end
section
variable {h f B g:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
omit [CharP K 2] in
include N in
theorem evD (y:E) (dy:V(y) f=V(y) h*d.d1 y) (A:BiPoly K) :
  V(y) (D51 h f A)=V(y) h*d.d1 (V(y) A):=by
 have t:=(chain N y A).1
 unfold D51
 rw[map_add,map_mul,map_mul,dy,t]
 ring
omit [CharP K 2] in
include N in
theorem evJ (y:E) (dy:V(y) f=V(y) h*d.d1 y) (A:BiPoly K) :
  V(y) (J51 h f A)+V(y) h ^2*d.d2 y*V(y) A.derivative=V(y) h ^2*d.d2 (V(y) A):=by
 have t:=(chain N y A).2
 unfold J51
 simp only[map_add,map_mul,map_pow,dy,t]
 ring
include N in
theorem evZ (hy:h.derivative=0) (fy:f.derivative=dXBi h)
  (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
  let Z:=V(y) h ^3*d.d2 y
  V(y) h*d.d1 Z=V(y) (μ51 h f) ∧
  V(y) h ^3*d.d2 Z=V(y) (J51 h f h)*Z+V(y) h*V(y) (dXBi h)*V(y) (μ51 h f):=by
 dsimp only
 have hn:=(chain N y h).1
 rw[hy,map_zero,mul_zero,add_zero] at hn
 have jh:=evJ N y dy h
 have jf:=evJ N y dy f
 rw[hy,map_zero,mul_zero,add_zero] at jh
 obtain ⟨it,ii,ic⟩:=iter N y
 rw[fy,←hn,dy,d.m2,it,mul_zero,add_zero] at jf
 have z:V(y) h*d.d1 (V(y) h ^3*d.d2 y)=V(y) (μ51 h f):=by
  unfold μ51
  rw[map_add (V(y)),map_mul (V(y)),map_mul (V(y)),dy,jh,d.m1,d.cu1,ic]
  linear_combination -V(y) h*jf+
   (V(y) h^3*d.d1 (V(y) h)*d.d2 y-V(y) h^3*d.d1 y*d.d2 (V(y) h))*
   CharTwo.two_eq_zero (R:=E)
 refine ⟨z,?_⟩
 rw[←z,jh,←hn,d.m2,d.cu2,d.m1,d.cu1,ii,mul_zero,zero_add]
 ring
def fitErr (h f B g:BiPoly K) :=
  B*(B.derivative+g^2*J51 h f h+h*(D51 h f g)^2) +
  h*g^2*(J51 h f B+dXBi h*g^2*μ51 h f)
end
section
variable {h f A B g:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
def diffL (h f A B:BiPoly K) :=
 A*D51 h f B-B*D51 h f A-A^2*μ51 h f
def tailL (h f A B:BiPoly K) :=
 A^2*dXBi h*μ51 h f+A*D51 h f A*μ51 h f+B*J51 h f A-A*J51 h f B
def hasseL (h f A B:BiPoly K) :=
 B^2*A.derivative-A*(B*B.derivative-A*B*J51 h f h-h*tailL h f A B)
include N in
theorem evL (hy:h.derivative=0) (fy:f.derivative=dXBi h)
  (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (aT:V(y) B=V(y) A*(V(y) h ^3*d.d2 y)) :
  V(y) (diffL h f A B)=0∧V(y) (hasseL h f A B)=0:=by
 obtain ⟨z1,z2⟩:=evZ N hy fy y dy
 constructor
 ·unfold diffL
  simp only[map_sub,map_mul,map_pow,evD N y dy B,evD N y dy A,aT,←z1,d.m1]
  ring
 ·have j:=evJ N y dy B
  have k:=evJ N y dy A
  rw[aT,d.m2] at j
  unfold hasseL tailL
  simp only[map_add,map_sub,map_mul,map_pow,evD N y dy A,aT,←z1]
  rw[←z1] at z2
  linear_combination
   -V(y) A^2*V(y) h*j +
   V(y) A^2*V(y) h*(V(y) h ^3*d.d2 y)*k -
   V(y) A^3*z2
omit [CharP K 2] in
theorem dy0 {R:Type} [CommRing R] [IsDomain R] (P:R[X]) (h:P∣P.derivative) :
  P.derivative=0:=by
 by_contra n
 apply (degree_derivative_lt (p:=P) (by intro hp;rw[hp,derivative_zero] at n;exact n rfl)).not_ge
 exact degree_le_of_dvd h n
omit [CharP K 2] in
theorem dx0 (A:BiPoly K) (h:A∣dXBi A):dXBi A=0:=by
 by_contra n
 obtain ⟨Q,hq⟩:=h
 have u:=mul_ne_zero_iff.mp (hq ▸ n:A*Q≠0)
 have bd:(dXBi A).natDegree≤A.natDegree:=by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  rw[coeff_dXBi,coeff_eq_zero_of_natDegree_lt hi,derivative_zero]
 rw[hq,natDegree_mul u.1 u.2] at bd
 have eq:=eq_C_of_natDegree_eq_zero (p:=Q) (by omega)
 rw[eq] at hq
 have a:∀j:ℕ,(A.coeff j)∣(A.coeff j).derivative:=by
  intro j
  exact ⟨Q.coeff 0,by rw[←coeff_dXBi,hq,coeff_mul_C]⟩
 apply n
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_zero,coeff_dXBi,dy0 _ (a i)]
omit [CharP K 2] in
theorem denFlat (hn:h≠0) (an:A≠0) (rel:IsRelPrime A B)
  (di:diffL h f A B=0) (ha:hasseL h f A B=0) :
  A.derivative=0∧dXBi A=0:=by
 unfold hasseL at ha
 have r:IsRelPrime A (B^2):=rel.pow_right
 have ay:=dy0 A (r.dvd_of_dvd_mul_left (z:=A.derivative)
  ⟨_,sub_eq_zero.mp ha⟩)
 rw[ay,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at ha
 have cap:=ha.resolve_left an
 refine ⟨ay,dx0 A (r.dvd_of_dvd_mul_left (z:=dXBi A) ?_)⟩
 refine ⟨B*dXBi B+f*tailL h f A B-A*B*J51 h f f,?_⟩
 apply mul_left_cancel₀ hn
 unfold diffL at di
 unfold D51 μ51 at di
 rw[ay,mul_zero,add_zero] at di
 linear_combination -B*di+A*f*cap
end
section
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
section
theorem bare (hn:h≠0) (hy:h.derivative=0)
  (rr:h*Γ=R^2) (ff:h∣f*Γ) (dr:h*D51 h f R=R^2):h∣Γ:=by
 obtain ⟨P,Q,c,pr,rc,hc⟩:=UniqueFactorizationMonoid.exists_reduced_factors' R h hn
 replace hc:h=Q*c:=hc.symm.trans (mul_comm _ _)
 replace rc:R=P*c:=rc.symm.trans (mul_comm _ _)
 have cn:c≠0:=by intro n;rw[hc,n,mul_zero] at hn;exact hn rfl
 have qh:Q∣h:=⟨c,hc⟩
 have pq:R*Q=h*P:=by rw[rc,hc];ring
 have qp:IsRelPrime Q (P^2):=pr.symm.pow_right
 have qf:Q∣f:=by
  obtain ⟨t,ht⟩:=ff
  apply qp.dvd_of_dvd_mul_right
  refine ⟨Q*t,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 cn)
  calc
   _=f*R^2:=by rw[rc];ring
   _=h*(f*Γ):=by rw[←rr];ring
   _=_:=by rw[ht,hc];ring
 have qd:Q∣D51 h f Q:=dvd_add (dvd_mul_of_dvd_left qh _) (dvd_mul_of_dvd_left qf _)
 have dn:P^2+P*D51 h f Q=Q*(dXBi h*P+D51 h f P):=by
  have e:=congrArg (D51 h f) pq
  rw[Dmul,Dmul,show D51 h f h=h*dXBi h by unfold D51;rw[hy,mul_zero,add_zero]] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  calc
   _=(h*P)^2+h*(h*P)*D51 h f Q:=by ring
   _=h*Q*(D51 h f R*Q+R*D51 h f Q):=by
    rw[←pq]
    linear_combination -Q^2*dr
   _=_:=by rw[e];ring
 have dq:Q∣P^2:=by
  rw[←add_sub_cancel_right (P^2) (P*D51 h f Q)]
  exact dvd_sub ⟨_,dn⟩ (dvd_mul_of_dvd_right qd P)
 have qr:=qp (dvd_refl Q) dq
 obtain ⟨t,ht⟩:=(qr.dvd:Q∣P)
 have hr:R=h*t:=by rw[rc,ht,hc];ring
 exact ⟨t^2,mul_left_cancel₀ hn (by rw[rr,hr];ring)⟩
omit [CharP K 2] in
theorem cancelPair (hn:h≠0) (rel:IsRelPrime A B) (p:BiPoly K)
  (ua:h∣p*A) (ub:h∣p*B):h∣p:=by
 obtain ⟨P,Q,c,pr,rc,hc⟩:=UniqueFactorizationMonoid.exists_reduced_factors' p h hn
 have cn:c≠0:=by intro n;rw[←hc,n,zero_mul] at hn;exact hn rfl
 rw[←rc,←hc,mul_assoc] at ua ub
 have u:=rel (pr.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left cn).mp ua))
  (pr.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left cn).mp ub))
 rw[←rc,←hc]
 exact mul_dvd_mul_left _ u.dvd
structure Pre (h f B g:BiPoly K):Prop extends Plane51 h f where
 hn:h≠0
 gn:g≠0
 rel:IsRelPrime B (g^2)
 db:D51 h f B=g^2*μ51 h f
 fit:fitErr h f B g=0
namespace Pre
variable (u:Pre h f B g)
include u
theorem gamma :
  ∃ Γ:BiPoly K,
   B.derivative+g^2*J51 h f h+h*(D51 h f g)^2=g^2*Γ ∧
   Γ.derivative=0∧dXBi (h*Γ)=0∧h∣f*Γ ∧
   h*J51 h f B=Γ*B+h*dXBi h*g^2*μ51 h f:=by
 have eq:B*(B.derivative+g^2*J51 h f h+h*(D51 h f g)^2) =
   h*g^2*(J51 h f B+dXBi h*g^2*μ51 h f):=CharTwo.add_eq_zero.mp u.fit
 obtain ⟨Γ,hu⟩:=u.rel.symm.dvd_of_dvd_mul_left (y:=B)
  (z:=B.derivative+g^2*J51 h f h+h*(D51 h f g)^2)
  (by rw[eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
 have nz:=pow_ne_zero 2 u.gn
 rw[hu,mul_left_comm B,mul_comm h (g^2),mul_assoc] at eq
 have ef:=mul_left_cancel₀ nz eq
 refine ⟨Γ,hu,?_,?_,?_,?_⟩
 ·have t:=congrArg derivative hu
  simp only[map_add,dy2,derivative_mul,sqdy,u.hy,u.toPlane51.py,mul_zero,zero_mul,add_zero,zero_add] at t
  exact (mul_eq_zero.mp t.symm).resolve_left nz
 ·have t:=congrArg dXBi hu
  simp only[dXBi_add,dXBi_mul,sqdx,mul_zero,zero_mul,add_zero,zero_add] at t
  have x:=congrArg derivative u.db
  unfold D51 at x
  rw[map_add,derivative_mul,derivative_mul,u.hy,u.fy,dy2,←dxy,
   derivative_mul,sqdy,u.toPlane51.muy] at x
  apply mul_left_cancel₀ nz
  rw[dXBi_mul]
  linear_combination -h*t+x-dXBi h*hu+
   (h*dXBi h*(D51 h f g)^2+g^2*dXBi h*J51 h f h+
    h*g^2*dXBi (J51 h f h))*CharTwo.two_eq_zero (R:=BiPoly K)
 ·apply cancelPair u.hn u.rel
  ·refine ⟨f*(J51 h f B+dXBi h*g^2*μ51 h f),?_⟩
   linear_combination f*ef
  ·refine ⟨dXBi B+g^2*J51 h f f+f*(D51 h f g)^2,?_⟩
   have e:=u.db
   unfold D51 μ51 at e
   linear_combination -f*hu+e+
    (f*g^2*J51 h f h-h*dXBi B)*CharTwo.two_eq_zero (R:=BiPoly K)
 ·linear_combination -ef-(h*dXBi h*g^2*μ51 h f)*CharTwo.two_eq_zero (R:=BiPoly K)
omit [CharP K 2] in
theorem jmul (L:BiPoly K) (ly:L.derivative=0) :
  J51 h f (h*L)=h*J51 h f L+L*J51 h f h+h^2*dXBi h*dXBi L:=by
 unfold J51
 simp only[xxmul,hmul,derivative_mul,u.hy,ly,zero_mul,mul_zero,
  add_zero,dxzero]
 ring
theorem residual
  (hu:B.derivative+g^2*J51 h f h+h*(D51 h f g)^2=g^2*Γ)
  (gy:Γ.derivative=0)
  (j:h*J51 h f B=Γ*B+h*dXBi h*g^2*μ51 h f) :
  J51 h f (h*(B.derivative+g^2*J51 h f h))=Γ*(B.derivative+g^2*J51 h f h):=by
 have hh:(dXBi h).derivative=0:=by rw[←dxy,u.hy,dxzero]
 have e:=congrArg derivative j
 simp only[u.toPlane51.jy,map_add,derivative_mul,hh,u.hy,sqdy,u.toPlane51.muy,
  gy,zero_mul,mul_zero,zero_add,add_zero] at e
 have ly:(B.derivative+g^2*J51 h f h).derivative=0:=by
  rw[map_add,dy2,derivative_mul,sqdy,u.toPlane51.py,zero_mul,mul_zero,add_zero,add_zero]
 rw[u.jmul _ ly,jadd,jsq,u.toPlane51.jjp,dXBi_add,dXBi_mul,sqdx,zero_mul,zero_add]
 linear_combination e+J51 h f h*hu+
  (h*(dXBi h)^2*g^2*J51 h f h+h^2*dXBi h*g^2*dXBi (J51 h f h))*
   CharTwo.two_eq_zero (R:=BiPoly K)
theorem dr
  (hu:B.derivative+g^2*J51 h f h+h*(D51 h f g)^2=g^2*Γ)
  (gy:Γ.derivative=0)
  (j:h*J51 h f B=Γ*B+h*dXBi h*g^2*μ51 h f)
  (rr:h*Γ=R^2):h*D51 h f R=R^2:=by
 let L:=B.derivative+g^2*J51 h f h
 let V:=h*D51 h f g+g*R
 have lv:h*L=V^2:=by
  unfold L V
  rw[CharTwo.add_sq,mul_pow,mul_pow,←rr]
  linear_combination h*hu-h^2*(D51 h f g)^2*CharTwo.two_eq_zero (R:=BiPoly K)
 have dv:(D51 h f V)^2=Γ*L:=by
  have jv:J51 h f (h*L)=Γ*L:=u.residual hu gy j
  rw[lv,show J51 h f (V^2)=(D51 h f V)^2 by
    unfold J51 D51;rw[sqxx,sqdy,dxzero,mul_zero,add_zero,sqyy,CharTwo.add_sq,mul_pow,mul_pow]] at jv
  exact jv
 have rv:h*D51 h f V=R*V:=by
  apply r_inj
  rw[mul_pow,mul_pow,dv,←lv,←rr];ring
 unfold V at rv
 rw[Dadd,Dmul,Dmul,u.toPlane51.D2,
  show D51 h f h=h*dXBi h by unfold D51;rw[u.hy,mul_zero,add_zero]] at rv
 apply mul_left_cancel₀ u.gn
 linear_combination rv-h^2*dXBi h*D51 h f g*CharTwo.two_eq_zero (R:=BiPoly K)
theorem aligned (root:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2):Jet51 h f B g:=by
 obtain ⟨Γ,hu,gy,gx,gf,j⟩:=u.gamma
 have y:(h*Γ).derivative=0:=by rw[derivative_mul,u.hy,gy,zero_mul,mul_zero,add_zero]
 obtain ⟨R,rr⟩:=square_of_flat root _ y gx
 obtain ⟨T,ht⟩:=bare u.hn u.hy rr gf (u.dr hu gy j rr)
 refine ⟨u.toPlane51,u.hn,u.gn,⟨T,?_⟩,u.db,u.fit⟩
 rw[hu,ht];ring
end Pre
end
section
theorem squared (p:Plane51 h f) (hn:h≠0) (gn:g≠0) (rel:IsRelPrime B (g^2))
  (di:diffL h f (g^2) B=0) (ha:hasseL h f (g^2) B=0) :
  Pre h f B g:=by
 have gd:D51 h f (g^2)=0:=by unfold D51;rw[sqdx,sqdy,mul_zero,mul_zero,add_zero]
 have gj:J51 h f (g^2)=(D51 h f g)^2:=by
  unfold J51 D51
  rw[sqxx,sqdy,dxzero,mul_zero,add_zero,sqyy,CharTwo.add_sq,mul_pow,mul_pow]
 refine ⟨p,hn,gn,rel,?_,?_⟩
 ·unfold diffL at di
  rw[gd,mul_zero,sub_zero] at di
  apply mul_left_cancel₀ (pow_ne_zero 2 gn)
  linear_combination di
 ·unfold hasseL tailL at ha
  rw[sqdy,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero,gd,gj] at ha
  have cap:=ha.resolve_left (pow_ne_zero 2 gn)
  unfold fitErr
  linear_combination cap+
   (g^2*B*J51 h f h+h*g^4*dXBi h*μ51 h f+h*B*(D51 h f g)^2)*
   CharTwo.two_eq_zero (R:=BiPoly K)
theorem primitive (p:Plane51 h f) (hn:h≠0) (an:A≠0) (rel:IsRelPrime A B)
  (root:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (di:diffL h f A B=0) (ha:hasseL h f A B=0) :
  ∃ g:BiPoly K,A=g^2∧Jet51 h f B g:=by
 obtain ⟨dy,dx⟩:=denFlat hn an rel di ha
 obtain ⟨g,rfl⟩:=square_of_flat root A dy dx
 have gn:g≠0:=fun eq=>an (by rw[eq,zero_pow (by decide:(2:ℕ)≠0)])
 exact ⟨g,rfl,(squared p hn gn rel.symm di ha).aligned root⟩
omit [CharP K 2] in
theorem degdx (A: BiPoly K):(dXBi A).natDegree≤A.natDegree:=by
 refine natDegree_le_iff_coeff_eq_zero.mpr ?_
 intro i hi
 rw[coeff_dXBi,coeff_eq_zero_of_natDegree_lt hi,derivative_zero]
omit [CharP K 2] in
theorem degxx (A: BiPoly K):(Hxx51 A).natDegree≤A.natDegree:=by
 refine natDegree_le_iff_coeff_eq_zero.mpr ?_
 intro i hi
 rw[coeff_Hxx51,coeff_eq_zero_of_natDegree_lt hi,map_zero]
section
omit [CharP K 2]
variable {m n:ℕ} (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
include hm fm
theorem degD (A: BiPoly K):(D51 h f A).natDegree ≤ m+A.natDegree:=by
 refine (natDegree_add_le _ _).trans (max_le
  (natDegree_mul_le.trans (Nat.add_le_add hm (degdx _)))
  (natDegree_mul_le.trans (Nat.add_le_add fm ?_)))
 exact (natDegree_derivative_le A).trans (Nat.sub_le _ _)
theorem degJ (A: BiPoly K):(J51 h f A).natDegree≤2*m+A.natDegree:=by
 have hp:(h^2).natDegree≤2*m:=by rw[natDegree_pow];omega
 have fp:(f^2).natDegree≤2*m:=by rw[natDegree_pow];omega
 have mp:(h*f).natDegree≤2*m:=natDegree_mul_le.trans (by omega)
 refine (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le
   (natDegree_mul_le.trans (Nat.add_le_add hp (degxx _)))
   (natDegree_mul_le.trans (Nat.add_le_add mp ?_))))
  (natDegree_mul_le.trans (Nat.add_le_add fp ?_)))
 ·exact (degdx _).trans ((natDegree_derivative_le A).trans (Nat.sub_le _ _))
 ·exact (natDegree_hasseDeriv_le A 2).trans (Nat.sub_le _ _)
theorem degμ:(μ51 h f).natDegree≤4*m:=by
 have m1:=degJ hm fm h
 have m2:=degJ hm fm f
 refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
  (natDegree_mul_le.trans ?_))<;>omega
theorem degL (an:A.natDegree≤ n) (bn:B.natDegree≤ n) :
  (diffL h f A B).natDegree≤2*n+4*m ∧
  (hasseL h f A B).natDegree≤3*n+6*m:=by
 have da:=(degD hm fm A).trans (Nat.add_le_add_left an _)
 have db:=(degD hm fm B).trans (Nat.add_le_add_left bn _)
 have ja:=(degJ hm fm A).trans (Nat.add_le_add_left an _)
 have jb:=(degJ hm fm B).trans (Nat.add_le_add_left bn _)
 have μ:=degμ hm fm
 have dxh:=(degdx h).trans hm
 have ay:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans an)
 have by':=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bn)
 have ap:(A^2).natDegree≤2*n:=by rw[natDegree_pow];omega
 have bp:(B^2).natDegree≤2*n:=by rw[natDegree_pow];omega
 have t:(tailL h f A B).natDegree≤2*n+5*m:=by
  refine (natDegree_sub_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le
     ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ap dxh)) μ)).trans ?_)
     ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add an da)) μ)).trans ?_)))
    ((natDegree_mul_le.trans (Nat.add_le_add bn ja)).trans ?_)))
   ((natDegree_mul_le.trans (Nat.add_le_add an jb)).trans ?_))<;>omega
 constructor
 ·refine (natDegree_sub_le _ _).trans (max_le
   ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_mul_le.trans (Nat.add_le_add an db)).trans ?_)
    ((natDegree_mul_le.trans (Nat.add_le_add bn da)).trans ?_)))
   ((natDegree_mul_le.trans (Nat.add_le_add ap μ)).trans ?_))<;>omega
 ·have s:(B*B.derivative-A*B*J51 h f h-h*tailL h f A B).natDegree≤2*n+6*m:=by
   refine (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le
     ((natDegree_mul_le.trans (Nat.add_le_add bn by')).trans ?_)
     ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add an bn))
      (degJ hm fm h))).trans ?_)))
    ((natDegree_mul_le.trans (Nat.add_le_add hm t)).trans ?_))<;>omega
  refine (natDegree_sub_le _ _).trans (max_le
   ((natDegree_mul_le.trans (Nat.add_le_add bp ay)).trans ?_)
   ((natDegree_mul_le.trans (Nat.add_le_add an s)).trans ?_))<;>omega
end
end
section
include N in
theorem manyLinear {m n:ℕ} (p:Plane51 h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
  (C F:BiPoly K) (cn:C≠0)
  (cc:C.natDegree≤ n) (fc:F.natDegree≤ n)
  (s:Finset E) (many:4*n+15*m< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (byT:∀y∈s,V(y) F=V(y) C*d.d2 y) :
  ∃ B g c:BiPoly K,
   C=c*g^2∧h^3*F=c*B∧IsRelPrime B (g^2)∧Jet51 h f B g:=by
 obtain ⟨B,A,c,rel,eq,ec⟩:=UniqueFactorizationMonoid.exists_reduced_factors' (h^3*F) C cn
 have ca:=mul_ne_zero_iff.mp (ec.symm ▸ cn:c*A≠0)
 rw[←ec,natDegree_mul ca.1 ca.2] at cc
 have ac:A.natDegree≤ n+3*m:=by omega
 have bc:B.natDegree≤ n+3*m:=by
  by_cases bn:B=0
  ·simp[bn]
  have q:=natDegree_mul_le (p:=h^3) (q:=F)
  rw[←eq,natDegree_mul ca.1 bn,natDegree_pow] at q
  omega
 obtain ⟨dl,hl⟩:=degL hm fm ac bc
 have dl':(c*diffL h f A B).natDegree< s.card:=by
  exact lt_of_le_of_lt natDegree_mul_le (by omega)
 have hl':(c*hasseL h f A B).natDegree< s.card:=by
  exact lt_of_le_of_lt natDegree_mul_le (by omega)
 have ev (y:E) (ys:y∈s) :
   V(y) (c*diffL h f A B)=0∧V(y) (c*hasseL h f A B)=0:=by
  rw[map_mul,map_mul]
  by_cases cy:V(y) c=0
  ·rw[cy,zero_mul,zero_mul];trivial
  have aT:V(y) B=V(y) A*(V(y) h^3*d.d2 y):=by
   apply mul_left_cancel₀ cy
   rw[←map_mul,eq,map_mul,map_pow,byT y ys,←ec,map_mul];ring
  obtain ⟨i,j⟩:=evL N p.hy p.fy y (dy y ys) aT
  rw[i,j,mul_zero];trivial
 have dl0:=(mul_eq_zero.mp (sep dl' (fun y ys => (ev y ys).1))).resolve_left ca.1
 have hl0:=(mul_eq_zero.mp (sep hl' (fun y ys => (ev y ys).2))).resolve_left ca.1
 obtain ⟨g,rfl,t⟩:=primitive p hn ca.2 rel.symm root dl0 hl0
 exact ⟨B,g,c,ec.symm,eq.symm,rel,t⟩
end
section
def Z (h:BiPoly K) (d:Hasse E) (y:E):=V(y) h^3*d.d2 y
def skewX (A B:BiPoly K):=A*dXBi B-B*dXBi A
def skewY (A B:BiPoly K):=A*B.derivative-B*A.derivative
def syzygyZ (h f A B:BiPoly K):=h*(B*J51 h f A-A*J51 h f B+A^2*μ51 h f^2)
include N in
theorem squareCompat (p:Plane51 h f) (y:E)
  (dy:V(y) f=V(y) h*d.d1 y) (byZ:V(y) B=V(y) A*Z h d y^2) :
  V(y) (h*skewX A B+f*skewY A B)=0 ∧
  V(y) (syzygyZ h f A B)=V(y) (skewY A B)*Z h d y:=by
 have zs:V(y) h*d.d1 (Z h d y)=V(y) (μ51 h f):=(evZ N p.hy p.fy y dy).1
 constructor
 ·have eq:h*skewX A B+f*skewY A B=A*D51 h f B-B*D51 h f A:=by
   unfold skewX skewY D51;ring
  rw[eq,map_sub,map_mul,map_mul,evD N y dy B,evD N y dy A,byZ,d.m1,d.sq1,mul_zero,zero_add]
  ring
 ·have b:=evJ N y dy B
  have a:=evJ N y dy A
  rw[byZ,d.m2,d.sq1,d.sq2,mul_zero,add_zero] at b
  unfold syzygyZ skewY
  simp only[map_add,map_sub,map_mul,map_pow,byZ,←zs]
  change V(y) (J51 h f B)+V(y) h ^2*d.d2 y*V(y) B.derivative=_ at b
  unfold Z at b ⊢
  linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^2*a
omit [CharP K 2] in
theorem flatPair (an:A≠0) (rel:IsRelPrime A B)
  (ay:skewY A B=0) (ax:skewX A B=0) :
  A.derivative=0∧dXBi A=0∧B.derivative=0∧dXBi B=0:=by
 unfold skewX at ax
 unfold skewY at ay
 have y:=dy0 A (rel.dvd_of_dvd_mul_left (z:=A.derivative)
  ⟨_,(sub_eq_zero.mp ay).symm⟩)
 have x:=dx0 A (rel.dvd_of_dvd_mul_left (z:=dXBi A)
  ⟨_,(sub_eq_zero.mp ax).symm⟩)
 rw[x,mul_zero,sub_zero] at ax
 rw[y,mul_zero,sub_zero] at ay
 exact ⟨y,x,(mul_eq_zero.mp ay).resolve_left an,(mul_eq_zero.mp ax).resolve_left an⟩
omit [CharP K 2] in
theorem remove (c A B:BiPoly K) (cn:c≠0)
  (ay:skewY (c*A) (c*B)=0) (ax:skewX (c*A) (c*B)=0) :
  skewY A B=0∧skewX A B=0:=by
 unfold skewX at ax ⊢
 unfold skewY at ay ⊢
 rw[derivative_mul,derivative_mul] at ay
 rw[dXBi_mul,dXBi_mul] at ax
 constructor<;>apply mul_left_cancel₀ (pow_ne_zero 2 cn)
 ·linear_combination ay
 ·linear_combination ax
theorem flatRatio {n:ℕ} (an:A≠0)
  (ac:A.natDegree≤ n) (bc:B.natDegree≤ n)
  (root:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (ay:skewY A B=0) (ax:skewX A B=0) (s:Finset E)
  (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^2) :
  ∃ C F:BiPoly K,C≠0∧C.natDegree≤ n∧F.natDegree≤ n ∧
    ∀y∈s,V(y) F=V(y) C*Z h d y:=by
 obtain ⟨B',A',c,rel,rfl,rfl⟩:=UniqueFactorizationMonoid.exists_reduced_factors' B A an
 have ca:=mul_ne_zero_iff.mp an
 obtain ⟨u,v⟩:=remove c A' B' ca.1 ay ax
 obtain ⟨ya,xa,yb,xb⟩:=flatPair ca.2 rel.symm u v
 obtain ⟨a,rfl⟩:=square_of_flat root A' ya xa
 obtain ⟨b,rfl⟩:=square_of_flat root B' yb xb
 have aa:a≠0:=fun e=>ca.2 (by rw[e,zero_pow (by decide:(2:ℕ)≠0)])
 refine ⟨c*a,c*b,mul_ne_zero ca.1 aa,?_,?_,?_⟩
 ·rw[natDegree_mul ca.1 ca.2,natDegree_pow] at ac
  exact natDegree_mul_le.trans (by omega)
 ·by_cases bn:b=0
  ·simp[bn]
  rw[natDegree_mul ca.1 (pow_ne_zero 2 bn),natDegree_pow] at bc
  exact natDegree_mul_le.trans (by omega)
 ·intro y hy
  have e:=byZ y hy
  simp only[map_mul,map_pow] at e ⊢
  apply CharTwo.add_eq_zero.mp
  apply (pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
  rw[CharTwo.add_sq,mul_pow,mul_pow,mul_pow]
  linear_combination V(y) c*e +
   (V(y) c^2*V(y) a^2*Z h d y^2)*CharTwo.two_eq_zero (R:=E)
end
section
include N in
theorem squareDrop {m n:ℕ} (p:Plane51 h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
  (an:A≠0) (ac:A.natDegree≤ n) (bc:B.natDegree≤ n)
  (s:Finset E) (many:2*n+m< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^2) :
  ∃ C F:BiPoly K,C≠0∧C.natDegree≤2*n+9*m∧F.natDegree≤2*n+9*m ∧
    ∀y∈s,V(y) F=V(y) C*Z h d y:=by
 have cmp (y:E) (ys:y∈s):=squareCompat N p y (dy y ys) (byZ y ys)
 by_cases sy:skewY A B=0
 ·have sx:skewX A B=0:=by
   have ex:∀y∈s,V(y) (h*skewX A B)=0:=by
    intro y ys
    have eq:=(cmp y ys).1
    rw[sy,mul_zero,add_zero] at eq
    exact eq
   by_cases sh:h*skewX A B=0
   ·exact (mul_eq_zero.mp sh).resolve_left hn
   have bd:(skewX A B).natDegree≤2*n:=by
    refine (natDegree_sub_le _ _).trans (max_le
     ((natDegree_mul_le.trans (Nat.add_le_add ac ((degdx B).trans bc))).trans ?_)
     ((natDegree_mul_le.trans (Nat.add_le_add bc ((degdx A).trans ac))).trans ?_))<;>omega
   exact False.elim (sh (sep (lt_of_le_of_lt natDegree_mul_le (by omega)) ex))
  obtain ⟨C,F,cn,cc,fc,y⟩:=flatRatio an ac bc root sy sx s byZ
  exact ⟨C,F,cn,by omega,by omega,y⟩
 refine ⟨skewY A B,syzygyZ h f A B,sy,?_,?_,fun y ys=>(cmp y ys).2⟩
 ·have da:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans ac)
  have db:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bc)
  refine (natDegree_sub_le _ _).trans (max_le
   ((natDegree_mul_le.trans (Nat.add_le_add ac db)).trans ?_)
   ((natDegree_mul_le.trans (Nat.add_le_add bc da)).trans ?_))<;>omega
 ·have ja:=degJ hm fm A
  have jb:=degJ hm fm B
  have ja':=natDegree_mul_le.trans (Nat.add_le_add bc ja)
  have jb':=natDegree_mul_le.trans (Nat.add_le_add ac jb)
  have μ:=degμ hm fm
  have q:(A^2*μ51 h f ^2).natDegree≤2*n+8*m:=by
   refine natDegree_mul_le.trans ?_
   rw[natDegree_pow,natDegree_pow];omega
  have r:(B*J51 h f A-A*J51 h f B).natDegree≤2*n+8*m :=
   (natDegree_sub_le _ _).trans (max_le (ja'.trans (by omega)) (jb'.trans (by omega)))
  exact (natDegree_mul_le.trans (Nat.add_le_add hm
   ((natDegree_add_le _ _).trans (max_le r q)))).trans (by omega)
end
section
structure Recovered (d:Hasse E) (h f B g:BiPoly K) (n:ℕ) (s:Finset E):Prop where
 jet:Jet51 h f B g
 rel:IsRelPrime B (g^2)
 bn:B.natDegree≤ n
 gn:2*g.natDegree≤ n
 track:∃ c:BiPoly K,c≠0∧c.natDegree≤ n ∧
  ∀y∈s,V(y) c*V(y) B=V(y) c*V(y) g^2*Z h d y
include N in
theorem recover {m n:ℕ} (p:Plane51 h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
  (C F:BiPoly K) (cn:C≠0)
  (cc:C.natDegree≤ n) (fc:F.natDegree≤ n)
  (s:Finset E) (many:4*n+27*m< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (q:∀y∈s,V(y) F=V(y) C*Z h d y) :
  ∃ B g:BiPoly K,Recovered d h f B g (n+3*m) s:=by
 have hn3:=pow_ne_zero 3 hn
 have hc:(h^3*C).natDegree≤ n+3*m:=by
  rw[natDegree_mul hn3 cn,natDegree_pow];omega
 have job (y:E) (ys:y∈s):V(y) F=V(y) (h^3*C)*d.d2 y:=by
  rw[q y ys,Z,map_mul,map_pow];ring
 obtain ⟨B,g,c,ec,ef,rel,jet⟩:=manyLinear N p hn root hm fm (h^3*C) F
  (mul_ne_zero hn3 cn) hc (fc.trans (by omega)) s (by omega) dy job
 have nn:=mul_ne_zero hn3 cn
 rw[ec] at nn hc
 have cn':=left_ne_zero_of_mul nn
 rw[natDegree_mul cn' (pow_ne_zero 2 jet.gn),natDegree_pow] at hc
 refine ⟨B,g,jet,rel,?_,by omega,c,cn',by omega,?_⟩
 ·by_cases bn:B=0
  ·simp[bn]
  have q:=natDegree_mul_le (p:=h^3) (q:=F)
  rw[ef,natDegree_mul cn' bn,natDegree_pow] at q
  omega
 ·intro y ys
  have e:=congrArg (V(y)) ec
  rw[map_mul,map_mul,map_pow,map_pow] at e
  rw[←map_mul,←ef,map_mul,map_pow,q y ys]
  linear_combination Z h d y*e
def common (h:BiPoly K) (d:Hasse E) (s:Finset E) (A B C:BiPoly K) :=
 ∀y∈s,V(y) C=V(y) A*Z h d y ^2+V(y) B*Z h d y
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
structure Packet (K:Type) [Field K] (M: Type) [AddCommGroup M] [Module K M]
  (k:ℕ) where
 pull : M→ₗ[K] K[X]
 height:∀u,(pull u).natDegree<2*k
 flat:∀u,(pull u).derivative=0
namespace Packet
variable {k:ℕ} (p:Packet K M k)
omit [CharP K 2] [FiniteDimensional K M] in
def obs (p:Packet K M k) : M→ₗ[K] (Fin k→ K) :=
 LinearMap.pi (fun i:Fin k=>(lcoeff K (2*i.val)).comp p.pull)
omit [FiniteDimensional K M] in
theorem zero {u:M} (hu:p.obs u=0):p.pull u=0:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_zero]
 by_cases hi:2*k ≤ i
 ·exact coeff_eq_zero_of_natDegree_lt ((p.height u).trans_le hi)
 rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
 ·rw[e,←two_mul]
  exact congrFun hu (⟨j,by omega⟩:Fin k)
 ·have t:=congrArg (·.coeff (2*j)) (p.flat u)
  rw[coeff_derivative,coeff_zero,←Nat.cast_succ,CharTwo.natCast_eq_mod,
   show Nat.succ (2*j)%2=1 by omega,Nat.cast_one,mul_one] at t
  rw[e]
  exact t
end Packet
end
end
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxRank51

section UnitBlockDarbouxChart51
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
structure Block (K:Type) [Field K] where
 mid:BiPoly K
 e:BiPoly K
 top:BiPoly K
namespace Block
variable {s:Finset (FractionRing K[X])} {C:BiPoly K} {n i j:ℕ} (p:Block K)
def holds (p:Block K) (h:BiPoly K) (d:Hasse E) (s:Finset E) :=
 ∀ y∈s,V(y) p.e=V(y) p.mid*Z h d y^4+V(y) p.top*Z h d y^8
def cap (p:Block K) (n:ℕ) :=
 p.mid.natDegree≤ n∧p.e.natDegree≤ n∧p.top.natDegree≤ n
omit [CharP K 2] in
theorem dm {u v:BiPoly K} (hu:u.natDegree≤ i) (hv:v.natDegree≤ j) :
  (u*v).natDegree≤ i+j:=natDegree_mul_le.trans (Nat.add_le_add hu hv)
omit [CharP K 2] in
theorem da {u v:BiPoly K} (hu:u.natDegree≤ i) (hv:v.natDegree≤ i) :
  (u+v).natDegree≤ i:=(natDegree_add_le _ _).trans (max_le hu hv)
omit [CharP K 2] in
theorem ds {u v:BiPoly K} (hu:u.natDegree≤ i) (hv:v.natDegree≤ i) :
  (u-v).natDegree≤ i:=(natDegree_sub_le _ _).trans (max_le hu hv)
end Block
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
theorem oneRankWitness (r:Finset E) (q:∀y:E,y∈r→ Packet K M k)
  (room:r.card*k< finrank K M) :
  ∃u:M,u≠0∧∀y:E,∀hy:y∈r,(q y hy).pull u=0:=by
 let R : M→ₗ[K] ((y:r)→ Fin k→ K) := LinearMap.pi (fun y:r=>(q y.val y.prop).obs)
 have f:finrank K ((y:r)→ Fin k→ K)=r.card*k:=by
  simp[Module.finrank_pi_fintype]
 have low:R.ker≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (f.trans_lt room)
 obtain ⟨u,hu,un⟩:=Submodule.exists_mem_ne_zero_of_ne_bot low
 exact ⟨u,un,fun y hy=>(q y hy).zero (congrFun (LinearMap.mem_ker.mp hu) (⟨y,hy⟩:r))⟩
theorem twoRankWitness (t r:Finset E) (p:∀y:E,y∈t→ Packet K M k)
  (q:∀y:E,y∈r→ Packet K M j)
  (room:t.card*k+r.card*j< finrank K M) :
  ∃u:M,u≠0∧(∀y:E,∀hy:y∈t,(p y hy).pull u=0) ∧
   (∀y:E,∀hy:y∈r,(q y hy).pull u=0):=by
 let L : M→ₗ[K] ((y:t)→ Fin k→ K) := LinearMap.pi (fun y:t=>(p y.val y.prop).obs)
 let R : M→ₗ[K] ((y:r)→ Fin j→ K) := LinearMap.pi (fun y:r=>(q y.val y.prop).obs)
 have f:finrank K (((y:t)→ Fin k→ K) × ((y:r)→ Fin j→ K))=t.card*k+r.card*j:=by
  simp[Module.finrank_prod,Module.finrank_pi_fintype]
 have low:(L.prod R).ker≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (f.trans_lt room)
 obtain ⟨u,hu,un⟩:=Submodule.exists_mem_ne_zero_of_ne_bot low
 have a:L u=0:=congrArg Prod.fst (LinearMap.mem_ker.mp hu)
 have b:R u=0:=congrArg Prod.snd (LinearMap.mem_ker.mp hu)
 exact ⟨u,un,fun y hy=>(p y hy).zero (congrFun a (⟨y,hy⟩:t)),
  fun y hy=>(q y hy).zero (congrFun b (⟨y,hy⟩:r))⟩
end
section
def R51 (h f:BiPoly K):=C X*(f+X*dXBi h)+X*h
def S51 (h f:BiPoly K):=J51 h f (R51 h f)+(dXBi h)^2*R51 h f
def value51 (h f:BiPoly K) (d:Hasse E) (y:E):=Z h d y+V(y) (S51 h f)
theorem grad (p:Plane51 h f):dXBi (R51 h f)=f∧(R51 h f).derivative=h:=by
 constructor
 ·simp only[R51,dXBi_add,dXBi_mul,dxC,derivative_X,dxX,p.fx,dx2,map_one,
   zero_mul,mul_zero,zero_add,add_zero,one_mul,add_assoc]
  rw[CharTwo.add_self_eq_zero,add_zero]
 ·have e:(dXBi h).derivative=0:=by rw[←dxy,p.hy,dxzero]
  simp only[R51,derivative_C,map_add,derivative_mul,p.fy,e,derivative_X,p.hy,zero_mul,
   mul_zero,zero_add,one_mul,add_zero,CharTwo.add_self_eq_zero]
theorem closed (p:Plane51 h f):D51 h f (R51 h f)=0:=by
 rw[D51,(grad p).1,(grad p).2,mul_comm f h,CharTwo.add_self_eq_zero]
include N in
theorem evFirst (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
  d.d1 (V(y) (R51 h f))=0:=by
 rw[(chain N y _).1,(grad p).1,(grad p).2,dy,mul_comm,CharTwo.add_self_eq_zero]
include N in
theorem evSecond (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
  value51 h f d y =
   V(y) h^2*d.d2 (V(y) (R51 h f))+V(y) (dXBi h)^2*V(y) (R51 h f):=by
 have e:=evJ N y dy (R51 h f)
 rw[(grad p).2] at e
 rw[value51,S51,Z,map_add,map_mul,map_pow]
 linear_combination e
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M]
omit [CharP K 2] in
theorem mulScalar (a:K) (B:BiPoly K):a • B=C (C a)*B:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,smul_eq_C_mul]
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M]
include N in
theorem packValue {k:ℕ} (z:E) (zn:z≠0)
  (B:M→ E)
  (add:∀u v,B (u+v)=B u+B v) (sm:∀(a:K) u,B (a•u)=φ (C a)*B u)
  (df:∀u,d.d1 (B u)=0)
  (cap:∀u,∃G:K[X],G.natDegree<2*k∧φ G=z^2*B u) :
  ∃ q:Packet K M k,∀u,q.pull u=0→ B u=0:=by
 choose G ht eq using cap
 have inj:=IsFractionRing.injective K[X] E
 let L : M→ₗ[K] K[X]:={
  toFun :=G
  map_add':=by
   intro a b
   apply inj
   simp only[eq,add,map_add,mul_add]
  map_smul':=by
   intro a b
   apply inj
   rw[eq,sm,smul_eq_C_mul,map_mul,eq,RingHom.id_apply,mul_left_comm]
 }
 have nd (u:M):(L u).derivative=0:=by
  apply inj
  have e:=congrArg d.d1 (eq u)
  rw[N.map1,hasseDeriv_one,d.m1,d.sq1,df,mul_zero,zero_mul,add_zero] at e
  rw[map_zero]
  exact e
 refine ⟨⟨L,ht,nd⟩,?_⟩
 intro u hu
 change G u=0 at hu
 have e:=eq u
 rw[hu,map_zero] at e
 exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 zn)
include N in
theorem packetValue {k:ℕ} (kp:0< k) (B:M→ E)
  (add:∀u v,B (u+v)=B u+B v) (sm:∀(a:K) u,B (a•u)=φ (C a)*B u)
  (df:∀u,d.d1 (B u)=0)
  (P T:K[X]) (pn:P≠0) (tn:T≠0)
  (cap:∀u,∃G:K[X],G.natDegree<2*(k+T.natDegree)∧T^2∣G ∧
    φ G=φ P^2*B u) :
  ∃ q:Packet K M k,∀u,q.pull u=0→ B u=0:=by
 have inj:=IsFractionRing.injective K[X] E
 have pp:=(_root_.map_ne_zero_iff φ inj).mpr pn
 have tt:=(_root_.map_ne_zero_iff φ inj).mpr tn
 refine packValue N (φ P/φ T) (div_ne_zero pp tt) B add sm df ?_
 ·intro u
  obtain ⟨G,ht,⟨H,rfl⟩,eq⟩:=cap u
  by_cases hn:H=0
  ·have e:=eq
   rw[hn,mul_zero,map_zero] at e
   have z:B u=0:=(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 pp)
   refine ⟨0,?_,by rw[map_zero,z,mul_zero]⟩
   rw[natDegree_zero];omega
  rw[natDegree_mul (pow_ne_zero 2 tn) hn,natDegree_pow] at ht
  refine ⟨H,by omega,?_⟩
  rw[map_mul,map_pow] at eq
  rw[div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 tt),mul_comm]
  exact eq
def paid {M:Type} (k:ℕ) (Q:M→ FractionRing K[X]) :=
 ∃P T:K[X],P≠0∧T≠0∧∀u,∃G:K[X],G.natDegree<2*(k+T.natDegree) ∧
  T^2∣G∧φ G=φ P^2*Q u
include N in
theorem packetPair {k:ℕ} (kp:0< k) (y z:E)
  (dy:V(y) f=V(y) h*d.d1 y) (ny:V(y) h≠0) (dz:d.d1 z=0)
  (A B:M→ₗ[K] BiPoly K) (da:∀u,D51 h f (A u)=0) (db:∀u,D51 h f (B u)=0)
  (pay:paid k (fun u=>V(y) (A u)+V(y) (B u)*z)) :
  ∃ q:Packet K M k,∀u,q.pull u=0→ V(y) (A u)+V(y) (B u)*z=0:=by
 obtain ⟨P,T,pn,tn,cap⟩:=pay
 refine packetValue N kp (fun u=>V(y) (A u)+V(y) (B u)*z) ?_ ?_ ?_ P T pn tn cap
 ·intro a b
  simp only[map_add,add_mul];ring
 ·intro a u
  simp only[map_smul,mulScalar,map_mul,evC];ring
 ·intro u
  have e (U:BiPoly K) (en:D51 h f U=0):d.d1 (V(y) U)=0:=by
   apply mul_left_cancel₀ ny
   rw[←evD N y dy,en,map_zero,mul_zero]
  rw[map_add,d.m1,e _ (da u),e _ (db u),dz,zero_mul,mul_zero,add_zero,add_zero]
include N in
theorem packetSingle {k:ℕ} (kp:0< k) (y:E)
  (dy:V(y) f=V(y) h*d.d1 y) (ny:V(y) h≠0)
  (A:M→ₗ[K] BiPoly K) (da:∀u,D51 h f (A u)=0)
  (pay:paid k (fun u=>V(y) (A u))) :
  ∃ q:Packet K M k,∀u,q.pull u=0→ V(y) (A u)=0:=by
 obtain ⟨P,T,pn,tn,cap⟩:=pay
 refine packetValue N kp (fun u=>V(y) (A u)) ?_ ?_ ?_ P T pn tn cap
 ·intro a b;simp only[map_add]
 ·intro a u;simp only[map_smul,mulScalar,map_mul,evC]
 ·intro u
  apply mul_left_cancel₀ ny
  rw[←evD N y dy,da u,map_zero,mul_zero]
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
section
open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
structure Five60 (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M] where
 mid : M→ₗ[K] BiPoly K
 e : M→ₗ[K] BiPoly K
 top : M→ₗ[K] BiPoly K
namespace Five60
variable (F:Five60 K M)
def shift (S:BiPoly K) (u:M):Block K :=
 ⟨F.mid u,F.e u+F.mid u*S^4+F.top u*S^8,F.top u⟩
def out (y X:E) (u:M):=V(y) (F.mid u)*X^4+V(y) (F.e u)+V(y) (F.top u)*X^8
def four (y:E) (u:M):=V(y) (F.mid u)
omit [FiniteDimensional K M] in
theorem ok (u:M) (q:∀y∈s,F.out y (value51 h f d y) u=0) :
  (F.shift (S51 h f) u).holds h d s:=by
 intro y ys
 have e:=q y ys
 simp only[shift,map_add,map_mul,map_pow]
 unfold out value51 at e
 generalize V(y) (S51 h f)=S at *
 generalize Z h d y=z at *
 generalize V(y) (F.mid u)=m at *
 generalize V(y) (F.top u)=t at *
 rw[show (z+S)^4=z^4+S^4 by rw[show (4:ℕ)=2^2 by decide,add_pow_char_pow],
    show (z+S)^8=z^8+S^8 by rw[show (8:ℕ)=2^3 by decide,add_pow_char_pow]] at e
 linear_combination e-(m*z^4+t*z^8)*CharTwo.two_eq_zero (R:=E)
def faithful := ∀u,F.mid u=0→ F.e u=0→ F.top u=0→ u=0
def flat (h f:BiPoly K) := ∀u,D51 h f (F.mid u)=0
omit [CharP K 2] [FiniteDimensional K M] in
theorem shiftInj (S:BiPoly K) (inj:F.faithful) (u:M)
  (m:(F.shift S u).mid=0) (e:(F.shift S u).e=0) (t:(F.shift S u).top=0):u=0:=by
 change F.mid u=0 at m
 change F.top u=0 at t
 simp only[shift,m,t,zero_mul,add_zero] at e
 exact inj u m e t
end Five60
end
namespace Grove
section
def Budget (K:Type) [Field K] {M:Type} [AddCommGroup M] [Module K M] (n:ℕ) (P:M→ Prop) :=
 ∃ U:Submodule K M,finrank K M≤ finrank K U+n∧∀ u∈U,P u
namespace Budget
variable {i j:ℕ} {P Q:M→ Prop}
omit [CharP K 2] [FiniteDimensional K M] in
theorem map (p:Budget K i P) (h:∀u,P u→ Q u):Budget K i Q:=by
 obtain ⟨U,a,b⟩:=p
 exact ⟨U,a,fun u hu=>h u (b u hu)⟩
omit [CharP K 2] [FiniteDimensional K M] in
theorem free (h:∀u,P u):Budget K 0 P:=by
 exact ⟨⊤,by simp,fun u _=>h u⟩
omit [CharP K 2] in
theorem add (p:Budget K i P) (q:Budget K j Q) :
  Budget K (i+j) (fun u=>P u∧Q u):=by
 obtain ⟨U,a,b⟩:=p
 obtain ⟨W,c,e⟩:=q
 have:=Submodule.finrank_sup_add_finrank_inf_eq U W
 have h:=(U⊔W).finrank_le
 exact ⟨U⊓W,by omega,fun u hu=>⟨b u hu.1,e u hu.2⟩⟩
omit [CharP K 2] in
theorem all {I:Type} {p:I→ M→ Prop} {n:I→ℕ} (s:Finset I) (h:∀i∈s,Budget K (n i) (p i)) :
  Budget K (∑i∈s,n i) (fun u=>∀i∈s,p i u):=by
 induction s using Finset.induction_on with
 | empty => rw[Finset.sum_empty]; exact free (by simp)
 | @insert i s hi ih =>
  rw[Finset.sum_insert hi]
  refine ((h i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))).map ?_
  intro u hu j hj
  rcases Finset.mem_insert.mp hj with rfl|v
  ·exact hu.1
  exact hu.2 j v
omit [CharP K 2] in
theorem tests (J:Type) [Fintype J] (f:J→ M→ₗ[K] K) :
  Budget K (Fintype.card J) (fun u=>∀j,f j u=0):=by
 let L:=LinearMap.pi f
 have h:=L.range.finrank_le
 rw[Module.finrank_pi] at h
 have e:=L.finrank_range_add_finrank_ker
 exact ⟨L.ker,by omega,fun u hu j=>congrFun (LinearMap.mem_ker.mp hu) j⟩
end Budget
def tri (d:ℕ):=d*(d+1)/2
theorem triEq (d:ℕ):(∑i∈Finset.range d,(d-i))=tri d:=by
 have z:(∑i∈Finset.range d,(d-i))+(∑i∈Finset.range d,i)=d*d:=by
  rw[←Finset.sum_add_distrib,Finset.sum_congr rfl
   (fun i h=>Nat.sub_add_cancel (Finset.mem_range.mp h).le),Finset.sum_const,
   Finset.card_range,smul_eq_mul]
 have e:=Finset.sum_range_id_mul_two d
 have q:d*(d-1)+d=d*d:=by
  cases d
  ·simp
  ·simp only[Nat.add_sub_cancel]
   ring
 unfold tri
 rw[mul_add,mul_one]
 omega
end
section
def chart (P:K[X]) (k:ℕ) : BiPoly K→ₗ[K] BiPoly K where
 toFun :=fun A=>A.comp (C P+C (X^k)*X)
 map_add':=fun _ _=>add_comp
 map_smul':=fun a b=>smul_comp a b _
omit [CharP K 2] in
theorem chartApply (P:K[X]) (k:ℕ) (A:BiPoly K) :
  chart P k A=A.comp (C P+C (X^k)*X):=rfl
omit [CharP K 2] in
theorem chartMul (P:K[X]) (k:ℕ) (A B:BiPoly K) :
  chart P k (A*B)=chart P k A*chart P k B:=mul_comp _ _ _
omit [CharP K 2] in
theorem chartPow (P:K[X]) (k:ℕ) (A:BiPoly K) (n:ℕ) :
  chart P k (A^n)=(chart P k A)^n:=pow_comp _ _ _
omit [CharP K 2] in
theorem scaled (A:BiPoly K) (p:K[X]) (i:ℕ) :
  (A.comp (C p*X)).coeff i=p^i*A.coeff i:=by
 induction A using Polynomial.induction_on' with
 | add A B h g =>rw[add_comp,coeff_add,h,g,coeff_add,mul_add]
 | monomial j a =>
  rw[←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←map_pow,
   ←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split_ifs with h
  ·subst j;ring
  ·rw[mul_zero]
omit [CharP K 2] in
theorem chartStep (A:BiPoly K) (P:K[X]) (k i:ℕ) :
  (chart P (k+1) A).coeff i=X^i*(chart P k A).coeff i:=by
 rw[←scaled,chartApply,chartApply,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,
  pow_succ,map_mul,mul_assoc]
def order (P:K[X]) (k d:ℕ) (A:BiPoly K):=C (X^d)∣chart P k A
def sees (P:K[X]) (k d:ℕ) (A:BiPoly K):=order P k (2*d) A
omit [CharP K 2] in
theorem order_iff (P:K[X]) (k d:ℕ) (A:BiPoly K) :
  order P k d A↔∀i,X^d∣(chart P k A).coeff i:=C_dvd_iff_dvd_coeff _ _
omit [CharP K 2] in
theorem rebase (P Q:K[X]) (k d:ℕ) (A:BiPoly K) (share:X^k∣Q-P) :
  order P k d A → order Q k d A:=by
 obtain ⟨z,eq⟩:=share
 rintro ⟨w,e⟩
 refine ⟨w.comp (C z+X),?_⟩
 have t:=congrArg (fun q:BiPoly K=>q.comp (C z+X)) e
 rw[mul_comp,C_comp,chartApply,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,
  mul_add,←add_assoc,←map_mul,←map_add,←eq,add_sub_cancel] at t
 exact t
end
end Grove
end
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxChart51

section UnitBlockDarbouxMotionLayout51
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
section
def look (f:M→ₗ[K] BiPoly K) (P:K[X]) (k i j:ℕ):M→ₗ[K] K where
 toFun:=fun u=>((chart P k (f u)).coeff i).coeff j
 map_add':=by intro u v;simp only[map_add,coeff_add]
 map_smul':=by
  intro a u
  rw[map_smul,map_smul,mulScalar,coeff_C_mul,coeff_C_mul,RingHom.id_apply,smul_eq_mul]
theorem zeroOdd (A:BiPoly K) (i:ℕ) (odd:Odd i):(A^2).coeff i=0:=by
 obtain ⟨j,rfl⟩:=odd
 have t:=congrArg (·.coeff (2*j)) (sqdy A)
 rw[coeff_derivative,coeff_zero,←Nat.cast_succ,CharTwo.natCast_eq_mod,
  show Nat.succ (2*j)%2=1 by omega,Nat.cast_one,mul_one] at t
 exact t
theorem zeroOddX (A:BiPoly K) (i j:ℕ) (odd:Odd j):((A^2).coeff i).coeff j=0:=by
 obtain ⟨u,rfl⟩:=odd
 have e:=congrArg (·.coeff i) (sqdx A)
 rw[coeff_dXBi,coeff_zero] at e
 have t:=congrArg (·.coeff (2*u)) e
 rw[coeff_derivative,coeff_zero,←Nat.cast_succ,CharTwo.natCast_eq_mod,
  show Nat.succ (2*u)%2=1 by omega,Nat.cast_one,mul_one] at t
 exact t
omit [CharP K 2] in
theorem slope (f:M→ₗ[K] BiPoly K) (P:K[X]) (k d n:ℕ):
  Budget K (tri (n-d)) (fun u=>∀i∈Finset.range (n-d),∀j:Fin (n-d-i),
   look f P k (2*i) (2*(j.val+d)) u=0):=by
 rw[←triEq]
 apply Budget.all
 intro i _
 have t:=Budget.tests (Fin (n-d-i)) (fun j=>look f P k (2*i) (2*(j.val+d)))
 rw[Fintype.card_fin] at t
 exact t
theorem descent (f:M→ₗ[K] BiPoly K) (P:K[X]) (k d n:ℕ)
  (sq:∀u,∃A:BiPoly K,f u=A^2):
  Budget K (tri (n-d)) (fun u=>sees P k d (f u)→sees P (k+1) n (f u)):=by
 refine (slope f P k d n).map ?_
 intro u hs hu
 obtain ⟨A,e⟩:=sq u
 rw[sees,order_iff] at hu ⊢
 intro i
 rw[chartStep,X_pow_dvd_iff]
 intro j hj
 rw[coeff_X_pow_mul']
 split_ifs with h
 ·by_cases lo:j-i<2*d
  ·exact X_pow_dvd_iff.mp (hu i) _ lo
  have r:chart P k (f u)=chart P k A^2:=by rw[e,chartPow]
  rcases Nat.even_or_odd i with ⟨a,ha⟩|hi
  ·rcases Nat.even_or_odd (j-i) with ⟨b,hb⟩|hb
   ·have v:=hs a (Finset.mem_range.mpr (by omega)) (⟨b-d,by omega⟩:Fin (n-d-a))
    change ((chart P k (f u)).coeff (2*a)).coeff (2*(b-d+d))=0 at v
    rw[show i=2*a by omega,show j-2*a=2*(b-d+d) by omega]
    exact v
   rw[r,zeroOddX _ _ _ hb]
  rw[r,zeroOdd _ _ hi,coeff_zero]
 ·rfl
end
section
variable {P:K[X]} {i j k l n:ℕ}
omit [CharP K 2] in
theorem order.zero (P:K[X]) (k:ℕ) (A:BiPoly K):order P k 0 A:=by
 rw[order,pow_zero,map_one];exact one_dvd _
omit [CharP K 2] in
theorem order.weaken (a:order P k n A) (e:i≤ n):order P k i A:=by
 rw[order,map_pow] at a ⊢
 exact (pow_dvd_pow _ e).trans a
omit [CharP K 2] in
theorem order.add (a:order P k n A) (b:order P k n B):order P k n (A+B):=by
 rw[order,map_add];exact dvd_add a b
omit [CharP K 2] in
theorem order.mul (a:order P k i A) (b:order P k j B):order P k (i+j) (A*B):=by
 rw[order,chartMul,pow_add,map_mul]
 exact mul_dvd_mul a b
omit [CharP K 2] in
theorem order.pow (a:order P k i A) (j:ℕ):order P k (i*j) (A^j):=by
 rw[order,chartPow,pow_mul,map_pow]
 exact pow_dvd_pow_of_dvd a _
omit [CharP K 2] in
theorem sees.weaken (a:sees P k n A) (e:i≤ n):sees P k i A:=
 order.weaken a (by omega)
omit [CharP K 2] in
theorem sees.add (a:sees P k n A) (b:sees P k n B):sees P k n (A+B):=
 order.add a b
omit [CharP K 2] in
theorem sees.mul (a:sees P k i A) (b:sees P k j B):sees P k (i+j) (A*B):=by
 rw[sees,mul_add];exact order.mul a b
omit [CharP K 2] in
theorem sees.pow (a:sees P k i A) (j:ℕ):sees P k (i*j) (A^j):=by
 rw[sees,←mul_assoc];exact order.pow a _
omit [CharP K 2] in
theorem sees.move (a:sees P k i A) {Q:K[X]} (e:X^k∣Q-P):sees Q k i A:=
 rebase P Q k _ A e a
abbrev lane (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M]:=
  M→ₗ[K] BiPoly K
abbrev Box (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M]:=
  Fin 3→Fin 2→lane K M
def scale (A:BiPoly K) (q:lane K M):lane K M where
 toFun:=fun u=>A*q u
 map_add':=by intro u v;rw[map_add,mul_add]
 map_smul':=by
  intro a u
  rw[map_smul,mulScalar,RingHom.id_apply,mulScalar,mul_left_comm]
def square (q:lane K M):= ∀u:M,∃A:BiPoly K,q u=A^2
omit [FiniteDimensional K M] in
theorem square.add {q t:lane K M} (h:square q) (e:square t):square (q+t):=by
 intro u
 obtain ⟨A,a⟩:=h u
 obtain ⟨B,b⟩:=e u
 exact ⟨A+B,by rw[LinearMap.add_apply,a,b,CharTwo.add_sq]⟩
omit [CharP K 2] [FiniteDimensional K M] in
theorem square.scale {q:lane K M} (h:square q) (e:∃W:BiPoly K,A=W^2):
  square (Grove.scale A q):=by
 intro u
 obtain ⟨B,b⟩:=h u
 obtain ⟨W,rfl⟩:=e
 exact ⟨W*B,by change W^2*q u=_;rw[b,mul_pow]⟩
end
section
def second (F:Box K M) (W:BiPoly K):Box K M:=
 fun i=> ![F i 0+scale W (F i 1),F i 1]
def first (F:Box K M) (G:BiPoly K):Box K M:=
 fun i j=> ![F 0 j+scale (G^4) (F 1 j)+scale (G^8) (F 2 j),F 1 j,F 2 j] i
def center (F:Box K M) (G W:BiPoly K):=first (second F W) G
def smooth (F:Box K M):= ∀i j,square (F i j)
variable {F:Box K M}
omit [FiniteDimensional K M] in
theorem smooth.second (a:smooth F) (e:∃W:BiPoly K,A=W^2):smooth (Grove.second F A):=by
 intro i j
 fin_cases j
 ·exact (a i 0).add ((a i 1).scale e)
 exact a i 1
omit [CharP K 2] in
theorem more (e:∃W:BiPoly K,A=W^2) (j:ℕ): ∃W:BiPoly K,A^j=W^2:=by
 obtain ⟨W,rfl⟩:=e
 exact ⟨W^j,by rw[←pow_mul,←pow_mul,mul_comm]⟩
omit [FiniteDimensional K M] in
theorem smooth.first (a:smooth F) (e:∃W:BiPoly K,A=W^2):smooth (Grove.first F A):=by
 intro i j
 fin_cases i
 ·exact ((a 0 j).add ((a 1 j).scale (more e 4))).add ((a 2 j).scale (more e 8))
 ·exact a 1 j
 exact a 2 j
omit [FiniteDimensional K M] in
theorem smooth.center (a:smooth F) (e:∃W:BiPoly K,A=W^2) (f:∃W:BiPoly K,B=W^2):
  smooth (Grove.center F A B):=(a.second f).first e
omit [CharP K 2] [FiniteDimensional K M] in
theorem scale_apply (A:BiPoly K) (f:lane K M) (u:M):scale A f u=A*f u:=rfl
omit [FiniteDimensional K M] in
theorem twiceFirst (F:Box K M) (A B:BiPoly K):
  first (first F A) B=first F (A+B):=by
 funext i j
 ext1 u
 fin_cases i<;>simp[first,scale_apply]
 rw[show (A+B)^4=A^4+B^4 by rw[show (4:ℕ)=2^2 by decide,add_pow_char_pow],
    show (A+B)^8=A^8+B^8 by rw[show (8:ℕ)=2^3 by decide,add_pow_char_pow]]
 ring
omit [CharP K 2] [FiniteDimensional K M] in
theorem twiceSecond (F:Box K M) (A B:BiPoly K):
  second (second F A) B=second F (A+B):=by
 funext i j
 ext1 u
 fin_cases j<;>simp[second,scale_apply]
 ring
omit [CharP K 2] [FiniteDimensional K M] in
theorem change (F:Box K M) (G W:BiPoly K):
  second (first F G) W=first (second F W) G:=by
 funext i j
 ext1 u
 fin_cases i<;>fin_cases j<;>simp[first,second,scale_apply]<;>ring
omit [FiniteDimensional K M] in
theorem recenter (F:Box K M) (G W G' W':BiPoly K):
  center (center F G W) (G+G') (W+W')=center F G' W':=by
 rw[center,center,change,twiceFirst,twiceSecond,←add_assoc,←add_assoc,
  CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add,zero_add]
 rfl
end
section
def need (m t r:ℕ) (i:Fin 3) (j:Fin 2):=m-(4*i.val*t+j.val*r)
def target (F:Box K M) (P:K[X]) (k m t r:ℕ) (u:M):=
 ∀i j,sees P k (need m t r i j) (F i j u)
variable {F:Box K M} {P Q:K[X]} {u:M} {k m t r:ℕ}
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.changed (a:target F P k m t r u) (e:X^k∣Q-P):target F Q k m t r u:=
 fun i j=>(a i j).move e
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.second (a:target F P k m t r u) (e:sees P k r A):
  target (Grove.second F A) P k m t r u:=by
 intro i j
 fin_cases j
 ·exact (a i 0).add ((e.mul (a i 1)).weaken (by simp[need];omega))
 exact a i 1
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.first (a:target F P k m t r u) (e:sees P k t A):
  target (Grove.first F A) P k m t r u:=by
 intro i j
 fin_cases i
 ·exact ((a 0 j).add (((e.pow 4).mul (a 1 j)).weaken (by simp[need];omega))).add
   (((e.pow 8).mul (a 2 j)).weaken (by simp[need];omega))
 ·exact a 1 j
 exact a 2 j
omit [FiniteDimensional K M] in
theorem target.chart (G W G' W':BiPoly K) (a:target (center F G W) P k m t r u)
  (e:X^k∣Q-P) (d:sees Q k t (G+G')) (f:sees Q k r (W+W')):
  target (center F G' W') Q k m t r u:=by
 rw[←recenter F G W G' W']
 exact ((a.changed e).second f).first d
def fee (m t r m' t' r':ℕ):=
 ∑i:Fin 3,∑j:Fin 2,tri (need m' t' r' i j-need m t r i j)
theorem increment (F:Box K M) (sm:smooth F) (P:K[X]) (k m t r m' t' r':ℕ):
  Budget K (fee m t r m' t' r') (fun u=>
   target F P k m t r u→ target F P (k+1) m' t' r' u):=by
 let c (i:Fin 3) (j:Fin 2):=tri (need m' t' r' i j-need m t r i j)
 let a (i:Fin 3) (j:Fin 2) (u:M):=
  sees P k (need m t r i j) (F i j u)→sees P (k+1) (need m' t' r' i j) (F i j u)
 have pay (i:Fin 3) (j:Fin 2):Budget K (c i j) (a i j):=
  descent (F i j) P k _ _ (sm i j)
 have b (i:Fin 3):=Budget.all (n:=c i) (p:=a i) Finset.univ (fun j _=>pay i j)
 have d:=Budget.all (n:=fun i=>∑j,c i j) (p:=fun i u=>∀j∈Finset.univ,a i j u)
  Finset.univ (fun i _=>b i)
 exact d.map (fun u hu v i j=>hu i (Finset.mem_univ _) j (Finset.mem_univ _) (v i j))
end
section
structure Stamp (K:Type) [Field K] where
 P:K[X]
 depth:ℕ
 mass:ℕ
 t:ℕ
 r:ℕ
 G:BiPoly K
 W:BiPoly K
namespace Stamp
variable (p q:Stamp K)
def charge:=fee p.mass p.t p.r q.mass q.t q.r
def wants (F:Box K M) (u:M):=target (center F p.G p.W) p.P p.depth p.mass p.t p.r u
structure link:Prop where
 step:q.depth=p.depth+1
 share:X^p.depth∣q.P-p.P
 dg:sees q.P p.depth p.t (p.G+q.G)
 dw:sees q.P p.depth p.r (p.W+q.W)
 sg: ∃A:BiPoly K,q.G=A^2
 sw: ∃A:BiPoly K,q.W=A^2
omit [CharP K 2] [FiniteDimensional K M] in
theorem origin (a:p.mass=0) (F:Box K M) (u:M):p.wants F u:=by
 intro i j
 rw[sees,need,a,Nat.zero_sub,mul_zero]
 exact order.zero _ _ _
theorem single (a:p.link q) (F:Box K M) (sm:smooth F):
  Budget K (p.charge q) (fun u=>p.wants F u→ q.wants F u):=by
 refine (increment (center F q.G q.W) (sm.center a.sg a.sw)
  q.P p.depth p.mass p.t p.r q.mass q.t q.r).map ?_
 intro u hu v
 rw[wants,a.step]
 exact hu (target.chart _ _ _ _ v a.share a.dg a.dw)
end Stamp
theorem forest {I:Type} (s:Finset I) (p q:I→ Stamp K) (F:Box K M) (sm:smooth F)
  (link:∀i∈s,(p i).link (q i))
  (prev:∀i∈s,(p i).mass=0∨∃j∈s,q j=p i):
  Budget K (∑i∈s,(p i).charge (q i)) (fun u=>∀i∈s,(q i).wants F u):=by
 refine (Budget.all (p:=fun i u=>(p i).wants F u→(q i).wants F u)
  s (fun i hi=>(p i).single (q i) (link i hi) F sm)).map ?_
 intro u hu
 have recGoal (n:ℕ): ∀i∈s,(q i).depth≤ n→(q i).wants F u:=by
  induction n with
  | zero=>
   intro i hi le
   have:=(link i hi).step
   omega
  | succ n ih=>
   intro i hi le
   apply hu i hi
   rcases prev i hi with a|⟨j,hj,e⟩
   ·exact (p i).origin a F u
   rw[←e]
   have:=(link i hi).step
   exact ih j hj (by rw[e];omega)
 exact fun i hi=>recGoal _ i hi le_rfl
end
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 250000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
def high (k:ℕ) (u:FractionRing K[X]):=
 ∃a b:K[X],b.eval 0≠0∧φ b*u=φ (X^k*a)
namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}
omit [CharP K 2] in
theorem basic (p:K[X]):high 0 (φ p):=by
 refine ⟨p,1,by simp,?_⟩
 rw[map_one,one_mul,pow_zero,one_mul]
omit [CharP K 2] in
theorem vanish (k:ℕ):high k (0:FractionRing K[X]):=by
 exact ⟨0,1,by simp,by simp⟩
omit [CharP K 2] in
theorem axis (k:ℕ):high k (φ (X^k)):=by
 exact ⟨1,1,by simp,by simp⟩
omit [CharP K 2] in
theorem down (h:high i u) (e:j≤ i):high j u:=by
 obtain ⟨a,b,bn,v⟩:=h
 exact ⟨X^(i-j)*a,b,bn,by rw[v,←mul_assoc,←pow_add,Nat.add_sub_of_le e]⟩
omit [CharP K 2] in
theorem add (h:high i u) (l:high i v):high i (u+v):=by
 obtain ⟨a,b,bn,x⟩:=h
 obtain ⟨c,e,en,y⟩:=l
 refine ⟨e*a+b*c,b*e,by rw[eval_mul];exact mul_ne_zero bn en,?_⟩
 rw[map_mul,mul_add,mul_right_comm,x,mul_assoc _ _ v,y,←map_mul,←map_mul,←map_add]
 congr 1
 ring
omit [CharP K 2] in
theorem mul (h:high i u) (l:high j v):high (i+j) (u*v):=by
 obtain ⟨a,b,bn,x⟩:=h
 obtain ⟨c,e,en,y⟩:=l
 refine ⟨a*c,b*e,by rw[eval_mul];exact mul_ne_zero bn en,?_⟩
 rw[map_mul,mul_mul_mul_comm,x,y,←map_mul,pow_add,mul_mul_mul_comm]
omit [CharP K 2] in
theorem pow (h:high i u) (j:ℕ):high (i*j) (u^j):=by
 obtain ⟨a,b,bn,x⟩:=h
 exact ⟨a^j,b^j,by rw[eval_pow];exact pow_ne_zero _ bn,
  by rw[map_pow,←mul_pow,x,←map_pow,mul_pow,←pow_mul]⟩
end high
end Grove
end Sections51
end
end
section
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
section
local notation "V("y")" => eval₂RingHom φ y
namespace Move51
variable {h f:BiPoly K} (p:Plane51 h f)
include p N in
theorem r_ev (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  d.d1 (φ X*V(y) h*y)=V(y) (R51 h f):=by
 rw[d.m1,d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,(chain N y h).1,p.hy,map_zero]
 simp only[R51,map_add,map_mul,evC,evX,dy]
 ring
include p N in
theorem w_ev (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  d.d2 (V(y) h^2*V(y) (R51 h f))=value51 h f d y:=by
 rw[d.m2,d.sq2,d.sq1,zero_mul,add_zero,(chain N y h).1,p.hy,map_zero,mul_zero,
  add_zero,evSecond N p y dy]
def rP (a b H:K[X]):=(X *H*b*a).derivative
def wP (a b H:K[X]):=hasseDeriv 2 (b^2*H^2*rP a b H)
include p N in
theorem clear_r (a b r H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (yn:φ a=φ b*y) (hh:φ r^4*φ H=φ b^4*V(y) h):
  φ r^4*φ (rP a b H)=φ b^6*V(y) (R51 h f):=by
 have eq:φ r^4*φ (X*H*b*a)=φ b^6*(φ X*V(y) h*y):=by
  simp only[map_mul,yn]
  linear_combination φ X*φ b^2*y*hh
 have e:=congrArg d.d1 eq
 rw[d.m1,(d.pow4 _).1,zero_mul,add_zero,N.map1,hasseDeriv_one,d.m1,
   show (φ b)^6=((φ b)^3)^2 by ring,d.sq1,zero_mul,add_zero,r_ev N p y dy] at e
 rw[show (φ b)^6=((φ b)^3)^2 by ring]
 exact e
include p N in
theorem clear_w (a b r H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (yn:φ a=φ b*y) (hh:φ r^4*φ H=φ b^4*V(y) h):
  φ r^12*φ (wP a b H)=φ b^16*value51 h f d y:=by
 have er:=clear_r N p a b r H y dy yn hh
 have eq:φ r^12*φ (b^2*H^2*rP a b H)=φ b^16*(V(y) h^2*V(y) (R51 h f)):=by
  simp only[map_mul,map_pow]
  calc
   _=φ b^2*(φ r^4*φ H)^2*(φ r^4*φ (rP a b H)):=by ring
   _=_:=by rw[hh,er];ring
 have e:=congrArg d.d2 eq
 rw[show (φ r)^12=((φ r)^3)^4 by ring,show (φ b)^16=((φ b)^4)^4 by ring,
   d.m2,(d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero,N.map2,d.m2,
   (d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero,w_ev N p y dy] at e
 rw[show (φ r)^12=((φ r)^3)^4 by ring,show (φ b)^16=((φ b)^4)^4 by ring]
 exact e
end Move51
end
namespace Move51
omit [CharP K 2] in
theorem mulScalar (a:K) (B:BiPoly K):a • B=C (C a)*B:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,smul_eq_C_mul]
def turn (r μ:K[X]) (n w:ℕ):BiPoly K→ₗ[K] BiPoly K where
 toFun:=fun A=> ∑l∈Finset.range (n+1),C (A.coeff (2*l))*C (r^(2*(w-l)))*(X+C μ)^(2*l)
 map_add':=by intro A B;simp[add_mul,Finset.sum_add_distrib]
 map_smul':=by
  intro a A
  rw[RingHom.id_apply,mulScalar,mulScalar,Finset.mul_sum]
  simp only[coeff_C_mul,map_mul,mul_assoc]
variable (r μ:K[X]) (n w:ℕ) (A:BiPoly K)
omit [CharP K 2] in
theorem turn_deg:(turn r μ n w A).natDegree≤2*n:=by
 apply natDegree_sum_le_of_forall_le
 intro l hl
 have eq:=Finset.mem_range.mp hl
 rw[← map_mul]
 refine (natDegree_C_mul_le _ _).trans ?_
 simp only[natDegree_pow,natDegree_X_add_C,mul_one]
 omega
theorem turn_flat (xd:dXBi A=0):
  dXBi (turn r μ n w A)=0∧(turn r μ n w A).derivative=0:=by
 let p:=fun l:ℕ=> C (A.coeff (2*l))*C (r^(2*(w-l)))*(X+C μ)^(2*l)
 suffices hh:∀ s:Finset ℕ,dXBi (∑ l∈s,p l)=0∧derivative (∑ l∈s,p l)=0 from hh _
 intro s
 induction s using Finset.induction_on with
 | empty=> simp[dxzero]
 | @insert l s hl ih=>
  have hy:=congrArg (·.coeff (2*l)) xd
  rw[coeff_dXBi,coeff_zero] at hy
  rw[Finset.sum_insert hl,dXBi_add,derivative_add,ih.1,ih.2]
  simp only[p,pow_mul',map_pow,dXBi_mul,dxC,hy,map_zero,sqdx,derivative_mul,
    derivative_C,sqdy,zero_mul,mul_zero,add_zero,and_self]
theorem turn_inj (rn:r≠0) (ad:A.natDegree≤2*n) (yd:A.derivative=0)
  (zero:turn r μ n w A=0):A=0:=by
 have zz:(∑ l∈ Finset.range (n+1),C (A.coeff (2*l)*r^(2*(w-l)))*X^(2*l))=0:=by
  have e:=congrArg (taylor μ) zero
  simp only[turn,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_zero,taylor_mul,taylor_pow,
   map_add,taylor_X,taylor_C,add_assoc,CharTwo.add_self_eq_zero,add_zero,←map_mul] at e
  exact e
 apply Polynomial.ext
 intro i
 rw[coeff_zero]
 by_cases pn:i%2=0
 ·obtain ⟨l,rfl⟩: ∃l,i=2*l:=⟨i/2,by omega⟩
  by_cases xl:l≤ n
  ·have h:=congrArg (·.coeff (2*l)) zz
   rw[finsetSum_coeff,Finset.sum_eq_single l,coeff_C_mul_X_pow,if_pos rfl,coeff_zero] at h
   ·exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ rn)
   ·intro j _ hj
    rw[coeff_C_mul_X_pow,if_neg (by omega)]
   ·intro hn;exact (hn (Finset.mem_range.mpr (by omega))).elim
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
 ·have h:=congrArg (·.coeff (i-1)) yd
  rw[coeff_derivative,←Nat.cast_succ,show Nat.succ (i-1)=i by omega,CharTwo.natCast_eq_mod,
    show i%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show i-1+1=i by omega] at h
  exact h
end Move51
end Sections51
end
end
section
set_option maxHeartbeats 1700000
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
namespace Move51
local notation "V("y")" => eval₂RingHom φ y
structure Travel51 (d:Hasse E) (h f:BiPoly K) (r μ b:K[X]) (y:E) (D ws R W:ℕ) where
 a:K[X]
 e:K[X]
 g:K[X]
 bd:b.natDegree≤ D
 ad:a.natDegree≤ ws-D
 ed:e.natDegree≤ R+D
 gd:g.natDegree≤ W+3*D
 ae:φ r*φ a=φ b*(y+φ μ)
 er:φ r^4*φ e=φ b^6*V(y) (R51 h f)
 gw:φ r^12*φ g=φ b^16*value51 h f d y
variable {h f:BiPoly K} {r μ b:K[X]} {y:FractionRing K[X]} {D ws R W:ℕ}
variable (u:Travel51 d h f r μ b y D ws R W)
def price (D ws R W n M j k L:ℕ) (A:BiPoly K):Prop:=
 n+3*k+8*j≤ M∧∀ l≤ n,A.coeff (2*l)≠0 →
  (A.coeff (2*l)).natDegree+2*l*(ws-D)+2*(M-l-3*k-8*j)*D+k*(R+D)+j*(W+3*D)≤2*L+12*D
include u in
theorem Travel51.clear (n M j k L i:ℕ) (A:BiPoly K) (hi:i≤ j)
  {t:K[X]} (tb:t∣b)
  (pd:∀l≤n,t^(2*(50-(n-l)))∣A.coeff (2*l))
  (pay:price D ws R W n M j k L A):
  ∃ G:K[X],t^(2*50)∣G ∧
   φ G*(φ r)^(2*(M-6*i))=(φ b)^(2*(M-8*i))*V(y) (turn r μ n (M-6*j-2*k) A) *
    V(y) (R51 h f)^k*(value51 h f d y)^(j-i):=by
 let T:=fun l:ℕ=> A.coeff (2*l)*u.a^(2*l)*b^(2*(M-l-3*k-8*j))*u.e^k*u.g^(j-i)
 refine ⟨∑ l∈Finset.range (n+1),T l,?_,?_⟩
 ·refine Finset.dvd_sum ?_
  intro l hl
  have le:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have m:=pay.1
  have o:2*50≤2*(50-(n-l))+2*(M-l-3*k-8*j):=by omega
  apply (pow_dvd_pow t o).trans
  rw[pow_add]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul
   (dvd_mul_of_dvd_left (pd l le) _) (pow_dvd_pow_of_dvd tb _)) _) _
 ·simp only[map_sum,Finset.sum_mul,T,map_mul,map_pow,turn,LinearMap.coe_mk,AddHom.coe_mk,
   Finset.mul_sum,map_add,evX,evC]
  apply Finset.sum_congr rfl
  intro l hl
  have m:=pay.1
  have le:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have rdot:2*(M-6*i)=2*l+4*k+12*(j-i)+2*(M-6*j-2*k-l):=by omega
  have bdot:2*(M-8*i)=2*l+6*k+16*(j-i)+2*(M-l-3*k-8*j):=by omega
  rw[rdot,bdot]
  simp only[pow_add]
  calc
   _=φ (A.coeff (2*l))*(φ r)^(2*(M-6*j-2*k-l))*(φ b)^(2*(M-l-3*k-8*j)) *
      (φ r*φ u.a)^(2*l)*((φ r)^4*φ u.e)^k*((φ r)^12*φ u.g)^(j-i):=by
     simp only[mul_pow,←pow_mul];ring
   _=_:=by
    have eee:=Travel51.er u
    have eww:=Travel51.gw u
    have eqq:=u.ae
    rw[eqq,eee,eww]
    simp only[mul_pow,←pow_mul]
    ring
end Move51
end Sections51
end
end
section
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
namespace Move51
structure Layout where
 D:ℕ
 ws:ℕ
 R:ℕ
 W:ℕ
 M:ℕ
 L:ℕ
 n:Fin 3→Fin 2→ℕ
 P:Fin 3→Fin 2→ℕ
 wide:2*D≤ ws
 room:3*(W+3*D)≤2*L+12*D
 den: ∀j k,n j k+3*k.val+32*j.val≤ M
 fit: ∀j k,n j k*(ws-2*D)≤ P j k
 pay: ∀j k,2*P j k+2*M*D+4*j.val*W+k.val*R ≤
    2*L+12*D+(52*j.val+5*k.val)*D
namespace Layout
variable (b:Layout)
abbrev space (K:Type):=(j:Fin 3)→(k:Fin 2)→
 (l:Fin (b.n j k+1))→ Fin (b.P j k+1-l.val*(b.ws-2*b.D))→ K
private theorem total {n D p:ℕ} (h:n*D≤ p):
  (∑ l:Fin (n+1),(p+1-l.val*D))=(n+1)*(p+1)-((n+1)*n/2)*D:=by
 have eq:(∑ l:Fin (n+1),(p+1-l.val*D)) + ∑ l:Fin (n+1),l.val*D=(n+1)*(p+1):=by
  have c:(n+1)*(p+1)=∑ _l:Fin (n+1),(p+1):=by simp
  rw[←Finset.sum_add_distrib,c]
  apply Finset.sum_congr rfl
  intro l hl
  exact Nat.sub_add_cancel ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ l.isLt)).trans (Nat.le_succ_of_le h))
 rw[←Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun l:ℕ=>l),Finset.sum_range_id,Nat.add_sub_cancel] at eq
 omega
def count:= ∑ j,∑ k,((b.n j k+1)*(b.P j k+1)-((b.n j k+1)*b.n j k/2)*(b.ws-2*b.D))
omit [CharP K 2] in
theorem dim:Module.finrank K (b.space K)=b.count:=by
 unfold space count
 rw[Module.finrank_pi_fintype]
 apply Finset.sum_congr rfl
 intro j hj
 rw[Module.finrank_pi_fintype]
 apply Finset.sum_congr rfl
 intro k hk
 rw[Module.finrank_pi_fintype]
 simp only[Module.finrank_pi,Fintype.card_fin]
 exact total (b.fit j k)
end Layout
section
variable {R:Type} [CommRing R] {n:ℕ}
def stream (a:Fin n→ R):R[X]:= ∑i,C (a i)*X^(2*i.val)
theorem stream_coeff (a:Fin n→ R) (i:Fin n):(stream a).coeff (2*i.val)=a i:=by
 rw[stream,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
   coeff_C_mul_X_pow,if_pos rfl]
 intro j _ hj
 rw[coeff_C_mul_X_pow,if_neg (by omega)]
theorem stream_deg (a:Fin n→ R):(stream a).natDegree≤2*(n-1):=by
 refine natDegree_sum_le_of_forall_le _ _ ?_
 intro i _
 exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
theorem stream_add (a b:Fin n→ R):
  stream (fun i=>a i+b i)=stream a+stream b:=by
 simp only[stream,map_add,add_mul,Finset.sum_add_distrib]
theorem stream_mul (c:R) (a:Fin n→ R):
  stream (fun i=>c*a i)=C c*stream a:=by
 simp only[stream,map_mul,Finset.mul_sum,mul_assoc]
theorem stream_flat [CharP R 2] (a:Fin n→ R):(stream a).derivative=0:=by
 rw[stream,map_sum]
 apply Finset.sum_eq_zero
 intro i _
 have s (p:R[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm _ p]
  exact CharTwo.add_self_eq_zero _
 rw[pow_mul',derivative_mul,derivative_C,s,zero_mul,mul_zero,add_zero]
end
namespace Layout
variable (b:Layout)
def base (j:Fin 3) (k:Fin 2):b.space K→ₗ[K] BiPoly K where
 toFun:=fun u=> stream fun l=>stream (u j k l)
 map_add':=by
  intro u v
  change stream (fun l=>stream (fun i=>u j k l i+v j k l i))=_
  simp only[stream_add]
 map_smul':=by
  intro c u
  rw[RingHom.id_apply,Move51.mulScalar]
  change stream (fun l=>stream (fun i=>c*u j k l i))=_
  simp only[stream_mul]
variable (j:Fin 3) (k:Fin 2) (u:b.space K)
theorem base_deg:(b.base j k u).natDegree≤2*b.n j k:=by
 exact stream_deg _
theorem base_dx:dXBi (b.base j k u)=0:=by
 let A:=fun l=>C (stream (u j k l))*X^(2*l.val)
 suffices hh:∀s,dXBi (∑ l∈s,A l)=0 from hh _
 intro s
 induction s using Finset.induction_on with
 | empty=> simp[dxzero]
 | @insert l s hl ih=>
  rw[Finset.sum_insert hl,dXBi_add,ih,add_zero]
  unfold A
  rw[dXBi_mul,dxC,stream_flat,map_zero,pow_mul',sqdx,zero_mul,mul_zero,add_zero]
theorem base_price:price b.D b.ws b.R b.W (b.n j k) b.M (4*j.val) k.val b.L (b.base j k u):=by
 refine ⟨by have:=b.den j k;omega,?_⟩
 intro l hl _
 let a:Fin (b.n j k+1):=⟨l,Nat.lt_succ_of_le hl⟩
 have eq:(b.base j k u).coeff (2*l)=stream (u j k a):=stream_coeff _ a
 rw[eq]
 have deg:=(stream_deg (u j k a))
 have p:=b.pay j k
 have nx:=b.den j k
 have hi:=b.fit j k
 have hd:=Nat.mul_le_mul_right (b.ws-2*b.D) hl
 have m:=b.wide
 change _≤2*(b.P j k+1-l*(b.ws-2*b.D)-1) at deg
 rw[Nat.sub_sub,Nat.add_sub_add_right] at deg
 have s1:l≤ b.M:=by omega
 have s2:3*k.val≤ b.M-l:=by omega
 have s3:8*(4*j.val)≤ b.M-l-3*k.val:=by omega
 have s4:b.D≤ b.ws:=by omega
 zify [hd.trans hi,m,s4,s1,s2,s3] at deg p ⊢
 linear_combination deg+p
def pol (b:Layout) (r μ:K[X]) (j:Fin 3) (k:Fin 2):b.space K→ₗ[K] BiPoly K:=
 (turn r μ (b.n j k) (b.M-24*j.val-2*k.val)).comp (b.base j k)
theorem clean (b:Layout) (r μ:K[X]) (j:Fin 3) (k:Fin 2) (u:b.space K):
  dXBi (b.pol r μ j k u)=0∧(b.pol r μ j k u).derivative=0:=
 turn_flat _ _ _ _ _ (b.base_dx _ _ _)
theorem deg (b:Layout) (r μ:K[X]) (j:Fin 3) (k:Fin 2) (u:b.space K):
  (b.pol r μ j k u).natDegree≤2*b.n j k:=
 turn_deg _ _ _ _ _
theorem inject (b:Layout) (r μ:K[X]) (rn:r≠0) (j:Fin 3) (k:Fin 2) (u:b.space K)
  (zero:b.pol r μ j k u=0):u j k=0:=by
 have h:=turn_inj r μ _ _ _ rn (b.base_deg j k u) (stream_flat _) zero
 funext l i
 have v:stream (u j k l)=0:=by
  have e:(b.base j k u).coeff (2*l.val)=stream (u j k l):=stream_coeff _ l
  rw[h,coeff_zero] at e
  exact e.symm
 have e:=stream_coeff (u j k l) i
 rw[v,coeff_zero] at e
 exact e.symm
def combined (b:Layout) (h f:BiPoly K) (r μ:K[X]) (j:Fin 3):
  b.space K→ₗ[K] BiPoly K where
 toFun:=fun u=>b.pol r μ j 0 u+R51 h f*b.pol r μ j 1 u
 map_add':=by intro a d;rw[map_add,map_add,mul_add];ring
 map_smul':=by
  intro a u
  rw[RingHom.id_apply,map_smul,map_smul,Move51.mulScalar,Move51.mulScalar,Move51.mulScalar];ring
def family (b:Layout) (h f:BiPoly K) (r μ:K[X]):Five60 K (b.space K):=
 ⟨b.combined h f r μ 1,b.combined h f r μ 0,b.combined h f r μ 2⟩
end Layout
end Move51
end Sections51
end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxMotionLayout51

section UnitBlockDarbouxOrdersValue51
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
namespace Move51
open Module
variable {L:Type} [Field L] [Algebra K L]
namespace Layout
variable (q:Layout)
def liftSpace (a:q.space K):q.space L:=fun j k l i=>algebraMap K L (a j k l i)
def projSpace (p:L→ₗ[K]K) (a:q.space L):q.space K:=fun j k l i=>p (a j k l i)
def projSub (U:Submodule L (q.space L)):Submodule K (q.space K):=
 Submodule.span K {v | ∃a∈U,∃p:L→ₗ[K]K,v=q.projSpace p a}
omit [CharP K 2] in
theorem projSub_bound (U:Submodule L (q.space L)):
  finrank L U≤finrank K (q.projSub (K:=K) U):=by
 let V:=q.projSub (K:=K) U
 let B:=Module.finBasis K V
 let A:=fun i=>q.liftSpace (L:=L) (B i).val
 let W:=Submodule.span L (Set.range A)
 have ss (v:q.space K) (hv:v∈V):q.liftSpace (L:=L) v∈W:=by
  let x:V:=⟨v,hv⟩
  have e:q.liftSpace v=∑i,algebraMap K L (B.repr x i) • A i:=by
   funext j k l t
   have s:=congrArg (fun z:V=>z.val j k l t) (B.sum_repr x)
   simp only[Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul] at s
   simp only[liftSpace,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A]
   change algebraMap K L (x.val j k l t)=_
   rw[←s,map_sum]
   simp only[map_mul]
  rw[e]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))
 have uw:U≤ W:=by
  intro a ha
  let B₀:=Basis.ofVectorSpace K L
  let J:=Finset.univ.biUnion fun j=>Finset.univ.biUnion fun k=>
    Finset.univ.biUnion fun l=>Finset.univ.biUnion fun t=>
      (B₀.repr (a j k l t)).support
  have e:a=∑i∈J,B₀ i • q.liftSpace (L:=L) (q.projSpace (B₀.coord i) a):=by
   funext j k l t
   have hh:=B₀.linearCombination_repr (a j k l t)
   rw[Finsupp.linearCombination_apply,Finsupp.sum] at hh
   have sub:(B₀.repr (a j k l t)).support⊆J:=by
    intro i hi
    unfold J
    simp only[Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨j,k,l,t,hi⟩
   rw[Finset.sum_subset sub (by intro i _ hi;rw[Finsupp.notMem_support_iff.mp hi,zero_smul])] at hh
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,liftSpace,projSpace]
   refine hh.symm.trans (Finset.sum_congr rfl ?_)
   intro i _
   rw[Algebra.smul_def,mul_comm]
   rfl
  rw[e]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _
    (ss _ (Submodule.subset_span ⟨a,ha,B₀.coord i,rfl⟩)))
 exact (Submodule.finrank_mono uw).trans ((finrank_span_le_card _).trans (by
  rw[Set.toFinset_card];exact (Fintype.card_range_le _).trans (Fintype.card_fin _).le))
end Layout
section
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
section
def liftRat (K L:Type) [Field K] [Field L] [Algebra K L]:FractionRing K[X]→+*FractionRing L[X]:=
 IsFractionRing.lift (g:=(algebraMap L[X] (FractionRing L[X])).comp (mapRingHom (algebraMap K L))) (by
   intro a b h;exact Polynomial.map_injective _ (algebraMap K L).injective ((IsFractionRing.injective L[X] (FractionRing L[X])) h))
omit [CharP K 2] in
theorem liftRat_map (a:K[X]):liftRat K L (φ a)=ψ (μ a):=
 by
  unfold liftRat
  exact IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=(ψ).comp μ) (by intro a b h;exact Polynomial.map_injective _ (algebraMap K L).injective ((IsFractionRing.injective L[X] (FractionRing L[X])) h)) a
def shadow (p:L→ₗ[K]K) (a:L[X]):= ∑i∈a.support,monomial i (p (a.coeff i))
variable (p:L→ₗ[K]K)
omit [CharP K 2] in
theorem shadow_coeff (a:L[X]) (i:ℕ):(shadow p a).coeff i=p (a.coeff i):=by
 rw[shadow,finsetSum_coeff,Finset.sum_eq_single i,coeff_monomial,Finsupp.single_eq_same]
 ·intro j _ hj
  rw[coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm hj)]
 ·intro hn
  rw[notMem_support_iff.mp hn,map_zero,map_zero,coeff_zero]
omit [CharP K 2] in
theorem shadow_mul (a:K[X]) (b:L[X]):shadow p (μ a*b)=a*shadow p b:=by
  apply Polynomial.ext
  intro i
  rw[shadow_coeff,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw[show μ a=a.map ι from rfl,coeff_map,shadow_coeff,←Algebra.smul_def,map_smul,smul_eq_mul]
omit [CharP K 2] in
theorem shadow_add (a b:L[X]):shadow p (a+b)=shadow p a+shadow p b:=by
  apply Polynomial.ext
  intro i
  rw[shadow_coeff,coeff_add,map_add,coeff_add,shadow_coeff,shadow_coeff]
omit [CharP K 2] in
theorem shadow_zero:shadow p 0=0:=by simp[shadow]
omit [CharP K 2] in
theorem shadow_dvd {a:K[X]} {b:L[X]} (dvd:μ a∣b):a∣shadow p b:=by
  obtain ⟨c,rfl⟩:=dvd
  exact ⟨_,shadow_mul _ _ _⟩
def Across (p:L→ₗ[K]K) (x:EL) (y:E):Prop:=
 ∃ (z:L[X]) (b:K[X]),b≠0∧ψ z=ψ (μ b)*x∧φ (shadow p z)=φ b*y
variable {p} {x x':FractionRing L[X]} {y y':FractionRing K[X]}
omit [CharP K 2] in
theorem Across.pol (p:L→ₗ[K]K) (a:L[X]):Across p (ψ a) (φ (shadow p a)):=
 ⟨a,1,one_ne_zero,by rw[map_one,map_one,one_mul],by rw[map_one,one_mul]⟩
omit [CharP K 2] in
theorem Across.add (a:Across p x y) (b:Across p x' y'):Across p (x+x') (y+y'):=by
  obtain ⟨z,c,cn,h₁,h₂⟩:=a
  obtain ⟨w,e,en,h₃,h₄⟩:=b
  refine ⟨μ e*z+μ c*w,c*e,mul_ne_zero cn en,?_,?_⟩
  ·rw[map_add,map_mul,map_mul,map_mul,map_mul,h₁,h₃];ring
  ·rw[shadow_add,shadow_mul,shadow_mul,map_add,map_mul,map_mul,map_mul,h₂,h₄];ring
omit [CharP K 2] in
theorem Across.scale (a:Across p x y) (t:E):Across p (liftRat K L t*x) (t*y):=by
  obtain ⟨z,c,cn,h₁,h₂⟩:=a
  obtain ⟨w,e,en,rfl⟩:=IsFractionRing.div_surjective K[X] t
  have enn:e≠0:=nonZeroDivisors.ne_zero en
  have nn:φ e≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr enn
  have lnn:ψ (μ e)≠0:=by
   rw[←liftRat_map];exact (_root_.map_ne_zero _).mpr nn
  refine ⟨μ w*z,c*e,mul_ne_zero cn enn,?_,?_⟩
  ·rw[map_mul,map_mul,map_mul,map_div₀,liftRat_map,liftRat_map,h₁]
   field_simp
  ·rw[shadow_mul,map_mul,map_mul,h₂]
   field_simp
omit [CharP K 2] in
theorem Across.times (a:Across p x y) (t:E):Across p (x*liftRat K L t) (y*t):=by
  rw[mul_comm,mul_comm y];exact a.scale t
omit [CharP K 2] in
theorem Across.sum {I:Type} (s:Finset I) (a:I→ EL) (b:I→ E)
  (h:∀j∈s,Across p (a j) (b j)):
  Across p (∑j∈s,a j) (∑j∈s,b j):=by
 induction s using Finset.induction_on with
 | empty=> simpa [shadow_zero] using Across.pol p 0
 | @insert j s hj ih=>
  rw[Finset.sum_insert hj,Finset.sum_insert hj]
  exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun l hl=> h l (Finset.mem_insert_of_mem hl)))
omit [CharP K 2] in
theorem Across.recover {g:L[X]} (h:Across p (ψ g) y):φ (shadow p g)=y:=by
 obtain ⟨z,c,cn,h₁,h₂⟩:=h
 rw[←map_mul] at h₁
 rw[IsFractionRing.injective _ _ h₁,shadow_mul,map_mul] at h₂
 exact mul_left_cancel₀ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr cn) h₂
end
section
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
omit [CharP K 2] in
theorem liftRat_eval (y:E) (A:BiPoly K):
  liftRat K L (φ(y) A)=ψ(liftRat K L y) (A.map μ):=by
  induction A using Polynomial.induction_on' with
  | add a b ha hb=> rw[map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n a=>
   rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,evC,evX,map_mul,map_pow,liftRat_map,
     Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,evC,evX]
omit [CharP K 2] in
theorem mapDx (A:BiPoly K):(dXBi A).map μ=dXBi (A.map μ):=by
 apply Polynomial.ext
 intro i
 rw[coeff_map,coeff_dXBi,coeff_dXBi,coeff_map]
 exact (derivative_map _ ι).symm
omit [CharP K 2] in
theorem mapHxx (A:BiPoly K):(Hxx51 A).map μ=Hxx51 (A.map μ):=by
 apply Polynomial.ext
 intro i
 rw[coeff_map,coeff_Hxx51,coeff_Hxx51,coeff_map]
 exact (hasseDeriv_map ι _ _).symm
omit [CharP K 2] in
theorem mapR (h f:BiPoly K):(R51 h f).map μ=R51 (h.map μ) (f.map μ):=by
 have x:μ X=X:=map_X _
 simp only[R51,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,x,mapDx]
omit [CharP K 2] in
theorem mapS (h f:BiPoly K):(S51 h f).map μ=S51 (h.map μ) (f.map μ):=by
 simp only[S51,J51,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,mapR,mapDx,
   mapHxx,←derivative_map,←hasseDeriv_map]
variable [CharP L 2] {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
include N NL
theorem liftRat_d12 (y:E):
  liftRat K L (d.d1 y)=dL.d1 (liftRat K L y) ∧
  liftRat K L (d.d2 y)=dL.d2 (liftRat K L y):=by
 obtain ⟨a,b,bn,e⟩:=IsFractionRing.div_surjective K[X] y
 have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr
    (nonZeroDivisors.ne_zero bn)
 have e1:φ b*y=φ a:=by rw[←e,mul_div_cancel₀ _ n]
 have e2:ψ (μ b)*liftRat K L y=ψ (μ a):=by
  rw[←liftRat_map,←liftRat_map,←map_mul,e1]
 have n':ψ (μ b)≠0:=by rw[←liftRat_map];exact (_root_.map_ne_zero _).mpr n
 have h1:=congrArg (liftRat K L) (congrArg d.d1 e1)
 have h2:=congrArg dL.d1 e2
 rw[d.m1,N.map1,N.map1,map_add,map_mul,map_mul,liftRat_map,liftRat_map,liftRat_map] at h1
 rw[dL.m1,NL.map1,NL.map1] at h2
 simp only[coe_mapRingHom,hasseDeriv_map] at h2
 have s:=mul_left_cancel₀ n' (add_right_cancel (h1.trans h2.symm))
 refine ⟨s,?_⟩
 have h3:=congrArg (liftRat K L) (congrArg d.d2 e1)
 have h4:=congrArg dL.d2 e2
 rw[d.m2,N.map2,N.map1,N.map2] at h3
 simp only[map_add,map_mul,liftRat_map,s] at h3
 rw[dL.m2,NL.map2,NL.map1,NL.map2] at h4
 simp only[coe_mapRingHom,hasseDeriv_map] at h4
 exact mul_left_cancel₀ n' (add_right_cancel (add_right_cancel (h3.trans h4.symm)))
theorem liftRat_value (h f:BiPoly K) (y:E):
  liftRat K L (value51 h f d y)=value51 (h.map μ) (f.map μ) dL (liftRat K L y):=by
  simp only[value51,Z,map_add,map_mul,map_pow,liftRat_eval,mapS,(liftRat_d12 N NL y).2]
end
end
end Move51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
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
namespace Move51
section
local notation "V("y")" => eval₂RingHom φ y
namespace Layout
def Padded (q:Layout) (t:K[X]) (a:q.space K):Prop:=
 ∀(j:Fin 3) (k:Fin 2) (l:ℕ),l≤q.n j k→
  t^(2*(50-(q.n j k-l)))∣(q.base j k a).coeff (2*l)
def Bounded (q:Layout) (r b t:K[X]) (i:ℕ) (v:E):Prop:=
 ∃G:K[X],t^(2*50)∣G ∧
  φ G*φ r^(2*(q.M-24*i))=φ b^(2*(q.M-32*i))*v
variable {q:Layout} {r b t:K[X]} {i:ℕ}
omit [CharP K 2] in
theorem Bounded.add {v z:E} (a:q.Bounded r b t i v) (c:q.Bounded r b t i z):
  q.Bounded r b t i (v+z):=by
 obtain ⟨A,ad,ae⟩:=a
 obtain ⟨C,cd,ce⟩:=c
 refine ⟨A+C,dvd_add ad cd,?_⟩
 rw[map_add,add_mul,ae,ce,mul_add]
variable {h f:BiPoly K} {μ:K[X]} {y:FractionRing K[X]}
variable (u:Travel51 d h f r μ b y q.D q.ws q.R q.W)
variable (a:q.space K) (tb:t∣b) (pd:q.Padded t a)
include u tb pd in
theorem mono (j:Fin 3) (k:Fin 2) (hi:i≤ j.val):
  q.Bounded r b t i (V(y) (q.pol r μ j k a)*V(y) (R51 h f)^k.val*(value51 h f d y)^(4*(j.val-i))):=by
 unfold Bounded pol
 have h:=u.clear _ _ (4*j.val) k.val _ (4*i) _ (by omega) tb (pd j k) (q.base_price j k a)
 rw[show 6*(4*j.val)=24*j.val by ring,show 6*(4*i)=24*i by ring,show 8*(4*i)=32*i by ring,
    show 4*j.val-4*i=4*(j.val-i) by omega] at h
 simpa only [LinearMap.comp_apply,mul_assoc] using h
include u tb pd in
theorem part (j:Fin 3) (hi:i≤ j.val):
  q.Bounded r b t i (V(y) (q.combined h f r μ j a)*(value51 h f d y)^(4*(j.val-i))):=by
  have e:=(mono u a tb pd j 0 hi).add (mono u a tb pd j 1 hi)
  change q.Bounded r b t i
   (V(y) (q.pol r μ j 0 a+R51 h f*q.pol r μ j 1 a)*(value51 h f d y)^(4*(j.val-i)))
  rw[map_add,map_mul,add_mul,mul_comm (V(y) (R51 h f))]
  simpa only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] using e
theorem out (q:Layout) {h f:BiPoly K} {r μ b:K[X]} {y:E}
  (u:Travel51 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (tb:t∣b) (pd:q.Padded t a):
  q.Bounded r b t 0 ((q.family h f r μ).out y (value51 h f d y) a):=by
 have hpart (j:Fin 3):=part (q:=q) u a tb pd j (Nat.zero_le _)
 have e:=((hpart 1).add (hpart 0)).add (hpart 2)
 simpa only [Five60.out,Layout.family,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by rfl,
   Nat.sub_zero,mul_zero,mul_one,pow_zero,mul_one] using e
theorem four (q:Layout) {h f:BiPoly K} {r μ b:K[X]} {y:E}
  (u:Travel51 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (tb:t∣b) (pd:q.Padded t a):
  q.Bounded r b t 1 ((q.family h f r μ).four y a):=by
 have e:=part (q:=q) u a tb pd 1 (i:=1) le_rfl
 simpa only [Five60.four,Layout.family,Fin.val_one,Nat.sub_self,mul_zero,pow_zero,mul_one] using e
end Layout
end
section
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
section
def Contact (r b T:K[X]) (mr mb:ℕ) (v:E):Prop:=
 ∃G:K[X],T^2∣G∧φ G*φ r^(2*mr)=φ b^(2*mb)*v
variable {r b T:K[X]} {mr mb:ℕ} {v v':FractionRing K[X]}
namespace Layout
variable {q:Layout} {i:ℕ}
end Layout
end
section
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" => liftRat K L
variable [CharP L 2]
omit [CharP K 2] [CharP L 2] in
theorem shadowStream (p:L→ₗ[K]K) {n:ℕ} (a:Fin n→ L):
  shadow p (stream a)=stream (fun i=>p (a i)):=by
  apply Polynomial.ext
  intro i
  rw[shadow_coeff,stream,stream,finsetSum_coeff,finsetSum_coeff,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw[coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split<;>simp
namespace Layout
variable (q:Layout) (p:L→ₗ[K]K) (r m:K[X]) (a:q.space L)
variable (y z:FractionRing K[X]) (h f:BiPoly K)
theorem across_pol (j:Fin 3) (k:Fin 2):
  Across p (ψ(σ y) (q.pol (μ r) (μ m) j k a)) (φ(y) (q.pol r m j k (q.projSpace p a))):=by
  simp only[pol,LinearMap.comp_apply,turn,LinearMap.coe_mk,AddHom.coe_mk,
   map_sum,map_mul,map_add,map_pow,evC,evX]
  apply Across.sum
  intro i hi
  have lt:i< q.n j k+1:=Finset.mem_range.mp hi
  let x:Fin (q.n j k+1):=⟨i,lt⟩
  have sl:(q.base j k a).coeff (2*i)=stream (a j k x):=stream_coeff _ x
  have sk:(q.base j k (q.projSpace p a)).coeff (2*i)=stream (fun t=> p (a j k x t)):=stream_coeff _ x
  rw[sl,sk,←shadowStream]
  have b:=((Across.pol p (stream (a j k x))).times ((φ r)^(2*(q.M-24*j.val-2*k.val-i)))).times
   ((y+φ m)^(2*i))
  rw[map_pow,map_pow,map_add,liftRat_map,liftRat_map] at b
  exact b
theorem across_combined (j:Fin 3):
  Across p (ψ(σ y) (q.combined (h.map μ) (f.map μ) (μ r) (μ m) j a))
    (φ(y) (q.combined h f r m j (q.projSpace p a))):=by
  have b:=(q.across_pol p r m a y j 1).scale (φ(y) (R51 h f))
  rw[liftRat_eval,mapR] at b
  have s:=(q.across_pol p r m a y j 0).add b
  simpa only [combined,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_mul] using s
def constraints (q:Layout) (h f:BiPoly K) (r m b T₀ T₁:K[X]) (y z:E) (a:q.space K):=
 let F:=q.family h f r m
 Contact r b T₀ q.M q.M (F.out y z a) ∧
 Contact r b T₁ (q.M-24) (q.M-32) (F.four y a)
variable (b T₀ T₁:K[X])
end Layout
end
end
end Move51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
section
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
section
def row (F:Box K M) (u:M) (y R:E) (i:Fin 3):=
 V(y) (F i 0 u)+V(y) (F i 1 u)*R
def vals (F:Box K M) (u:M) (y R V₀:E):Fin 2→ E:=
 ![row F u y R 0+row F u y R 1*V₀^4+row F u y R 2*V₀^8,row F u y R 1]
omit [FiniteDimensional K M] in
theorem rowSecond (F:Box K M) (u:M) (y R:E) (W:BiPoly K) (i:Fin 3):
  row (second F W) u y (R+V(y) W) i=row F u y R i:=by
 simp only[row,second,Matrix.cons_val_zero,Matrix.cons_val_one,
  LinearMap.add_apply,scale_apply,map_add,map_mul]
 linear_combination (V(y) W*V(y) (F i 1 u))*CharTwo.two_eq_zero (R:=E)
omit [CharP K 2] [FiniteDimensional K M] in
theorem rowFirst (F:Box K M) (u:M) (y R:E) (G:BiPoly K):
  row (first F G) u y R =
   ![row F u y R 0+row F u y R 1*V(y) G^4+row F u y R 2*V(y) G^8,
    row F u y R 1,row F u y R 2]:=by
 funext i
 fin_cases i<;>simp[first,row,scale_apply]<;>ring
omit [FiniteDimensional K M] in
theorem valsFirst (F:Box K M) (u:M) (y R V₀:E) (G:BiPoly K):
  vals (first F G) u y R (V₀+V(y) G)=vals F u y R V₀:=by
 rw[vals,vals,rowFirst]
 generalize V(y) G=q
 generalize row F u y R 0=A
 generalize row F u y R 1=B
 generalize row F u y R 2=C
 funext i
 fin_cases i<;>simp
 rw[show (V₀+q)^4=V₀^4+q^4 by rw[show (4:ℕ)=2^2 by decide,add_pow_char_pow],
    show (V₀+q)^8=V₀^8+q^8 by rw[show (8:ℕ)=2^3 by decide,add_pow_char_pow]]
 linear_combination (B*q^4+C*q^8)*CharTwo.two_eq_zero (R:=E)
omit [FiniteDimensional K M] in
theorem valsCenter (F:Box K M) (u:M) (y R V₀:E) (G W:BiPoly K):
  vals (center F G W) u y (R+V(y) W) (V₀+V(y) G)=vals F u y R V₀:=by
 rw[center,valsFirst]
 simp only[vals,rowSecond]
end
section
def tilt (F:Box K M) (H R:BiPoly K):Box K M:=
 ![![F 0 0+scale (H^4*R^4) (F 1 0)+scale (H^8*R^8) (F 2 0),
   F 0 1+scale (H^4*R^4) (F 1 1)+scale (H^8*R^8) (F 2 1)],
  F 1,F 2]
omit [FiniteDimensional K M] in
theorem smooth.tilt {F:Box K M} (h:smooth F) (R:BiPoly K) (e:∃W:BiPoly K,A=W^2):
  smooth (Grove.tilt F A R):=by
 obtain ⟨W,rfl⟩:=e
 have z:∃x:BiPoly K,(W^2)^4*R^4=x^2:=⟨W^4*R^2,by ring⟩
 have o:∃x:BiPoly K,(W^2)^8*R^8=x^2:=⟨W^8*R^4,by ring⟩
 intro i j
 fin_cases i<;>fin_cases j
 ·exact ((h 0 0).add ((h 1 0).scale z)).add ((h 2 0).scale o)
 ·exact ((h 0 1).add ((h 1 1).scale z)).add ((h 2 1).scale o)
 ·exact h 1 0
 ·exact h 1 1
 ·exact h 2 0
 exact h 2 1
omit [CharP K 2] [FiniteDimensional K M] in
theorem rowTilt (F:Box K M) (H R:BiPoly K) (u:M) (y:E):
  row (tilt F H R) u y (V(y) R)=row (first F (H*R)) u y (V(y) R):=by
 funext i
 fin_cases i<;>simp[tilt,row,first,scale_apply]<;>ring
omit [FiniteDimensional K M] in
theorem valsTilt (F:Box K M) (H R:BiPoly K) (u:M) (y w:E):
  vals (tilt F H R) u y (V(y) R) (w+V(y) (H*R))=vals F u y (V(y) R) w:=by
 rw[←valsFirst F u y (V(y) R) w (H*R),vals,vals,rowTilt]
end
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 180000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}
omit [CharP K 2] in
theorem ev (h:high 0 u) (A:BiPoly K):high 0 (V(u) A):=by
 induction A using Polynomial.induction_on with
 | C a=> rw[evC];exact basic _
 | add p q x y=> rw[map_add];exact x.add y
 | monomial n a _=>
  rw[map_mul,map_pow,evX,evC]
  exact ((basic a).mul (h.pow _)).down (Nat.zero_le _)
omit [CharP K 2] in
theorem split (h:high k u): ∃z:E,high 0 z∧u=φ (X^k)*z:=by
 obtain ⟨a,b,bn,x⟩:=h
 have b0:b≠0:=by intro z;rw[z,eval_zero] at bn;contradiction
 have nb:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr b0
 refine ⟨φ a/φ b,⟨a,b,bn,by rw[pow_zero,one_mul,mul_div_cancel₀ _ nb]⟩,?_⟩
 apply mul_left_cancel₀ nb
 rw[x,map_mul _ (X^k),mul_left_comm,mul_div_cancel₀ _ nb]
omit [CharP K 2] in
theorem chartEq (P:K[X]) (k:ℕ) (u z:E) (t:u-φ P=φ (X^k)*z) (A:BiPoly K):
  V(z) (chart P k A)=V(u) A:=by
  rw[chartApply]
  induction A using Polynomial.induction_on with
  | C a=>rw[C_comp,evC,evC]
  | add a b x y=>rw[add_comp,map_add,x,y,map_add]
  | monomial n a _=>
   have eq:V(z) (C P+C (X^k)*X)=u:=by rw[map_add,map_mul,evC,evC,evX,←t,add_sub_cancel]
   rw[mul_comp,pow_comp,C_comp,X_comp,map_mul,map_mul,evC,evC,map_pow (V(z)),
    map_pow (V(u)),evX,eq]
omit [CharP K 2] in
theorem chartOrder {P:K[X]} (f:order P k i A) (h:high k (u-φ P)):
  high i (V(u) A):=by
 obtain ⟨z,zh,t⟩:=h.split
 rw[←chartEq P k u z t A]
 rw[order] at f
 rcases f with ⟨B,hB⟩
 rw[hB,map_mul,evC]
 have v:high (i+0) (φ (X^i)*V(z) B):=(axis (K:=K) i).mul (zh.ev B)
 rw[Nat.add_zero] at v
 exact v
end high
end Grove
end Sections51
end
end
section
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {F:Box K M} {P:K[X]} {u:M} {k m t r:ℕ}
variable {y U V₀:FractionRing K[X]}
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.row (a:target F P k m t r u)
  (hy:high k (y-φ P)) (hr:high (2*r) U) (i:Fin 3):
  high (2*(m-4*i.val*t)) (Grove.row F u y U i):=by
 have x:=high.chartOrder (a i 0) hy
 have z:=(high.chartOrder (a i 1) hy).mul hr
 rw[Grove.row]
 simp only[need,Fin.val_zero,Fin.val_one,zero_mul,one_mul] at x z
 exact (x.down (by omega)).add (z.down (by omega))
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.done (a:target F P k m t r u)
  (hy:high k (y-φ P)) (hr:high (2*r) U) (ht:high (2*t) V₀):
  ∀j:Fin 2,high (2*(m-4*j.val*t)) (vals F u y U V₀ j):=by
 have x0:=a.row hy hr 0
 have x1:=a.row hy hr 1
 have x2:=a.row hy hr 2
 norm_num at x0 x1 x2
 intro j
 fin_cases j
 ·norm_num[vals]
  exact (x0.add ((x1.mul (ht.pow 4)).down (by omega))).add
   ((x2.mul (ht.pow 8)).down (by omega))
 ·norm_num[vals]
  exact x1
omit [FiniteDimensional K M] in
theorem Stamp.finish (p:Stamp K) (a:p.wants F u)
  (hy:high p.depth (y-φ p.P)) (hr:high (2*p.r) (U+V(y) p.W))
  (ht:high (2*p.t) (V₀+V(y) p.G)):
  ∀j:Fin 2,high (2*(p.mass-4*j.val*p.t)) (vals F u y U V₀ j):=by
 intro j
 rw[←valsCenter F u y U V₀ p.G p.W]
 exact target.done a hy hr ht j
end Grove
end Sections51
end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxOrdersValue51

section UnitBlockDarbouxTiltPeak51
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
section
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
structure Garden (K:Type) [Field K] (I:Type) where
 rows:Finset I
 prev:I→ Stamp K
 node:I→ Stamp K
 link: ∀i∈rows,(prev i).link (node i)
 before: ∀i∈rows,(prev i).mass=0∨∃j∈rows,node j=prev i
 H:BiPoly K
 sq: ∃W:BiPoly K,H=W^2
namespace Garden
variable {I:Type} (p:Garden K I)
def cost:= ∑i∈p.rows,(p.prev i).charge (p.node i)
def serves (R:BiPoly K) (y z:E) (m t:ℕ):=
 ∃i∈p.rows,let s:=p.node i
  s.mass=m∧s.t=t∧high s.depth (y-φ s.P) ∧
  high (2*s.r) (V(y) R+V(y) s.W)∧high (2*s.t) (z+V(y) (p.H*R)+V(y) s.G)
theorem reserve (F:Box K M) (sm:smooth F) (R:BiPoly K):
  Budget K p.cost (fun u=>∀(y z:E) (m t:ℕ),p.serves R y z m t→
   ∀j:Fin 2,high (2*(m-4*j.val*t)) (vals F u y (V(y) R) z j)):=by
 refine (forest p.rows p.prev p.node (tilt F p.H R)
  (sm.tilt R p.sq) p.link p.before).map ?_
 intro u hu y z m t served j
 obtain ⟨i,hi,rfl,rfl,hy,hr,ht⟩:=served
 rw[←valsTilt F p.H R u y z]
 exact (p.node i).finish (hu i hi) hy hr ht j
end Garden
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 90000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}
omit [CharP K 2] in
theorem cancel {b:K[X]} (bn:b.eval 0≠0) (h:high i (φ b*u)):high i u:=by
 obtain ⟨a,c,cn,e⟩:=h
 exact ⟨a,c*b,by rw[eval_mul];exact mul_ne_zero cn bn,by rw[map_mul,mul_assoc,e]⟩
omit [CharP K 2] in
theorem sub (a:high i u) (b:high i v):high i (u-v):=by
 obtain ⟨c,e,en,y⟩:=b
 have bn:high i (-v):=⟨-c,e,en,by rw[mul_neg,y,mul_neg,map_neg]⟩
 rw[sub_eq_add_neg];exact a.add bn
omit [CharP K 2] in
include N in
theorem reg1 (h:high 0 u):high 0 (d.d1 u):=by
 obtain ⟨a,b,bn,e⟩:=h
 rw[pow_zero,one_mul] at e
 have z:=congrArg d.d1 e
 rw[d.m1,N.map1,N.map1] at z
 apply cancel bn
 rw[eq_sub_of_add_eq z]
 have hh:high 0 u:=⟨a,b,bn,by rw[e,pow_zero,one_mul]⟩
 have ha:=basic (hasseDeriv 1 a)
 have hc:=(basic (hasseDeriv 1 b)).mul hh
 exact ha.sub hc
omit [CharP K 2] in
include N in
theorem reg2 (h:high 0 u):high 0 (d.d2 u):=by
 obtain ⟨a,b,bn,e⟩:=h
 have hh:high 0 u:=⟨a,b,bn,e⟩
 have z:=congrArg d.d2 e
 rw[d.m2,N.map2,N.map1,N.map2] at z
 apply cancel bn
 rw[eq_sub_of_add_eq (eq_sub_of_add_eq z)]
 have ha:=basic (hasseDeriv 2 (X^0*a))
 have hc:=(basic (hasseDeriv 2 b)).mul hh
 have hd:=(basic (hasseDeriv 1 b)).mul (reg1 N hh)
 exact (ha.sub hc).sub hd
omit [CharP K 2] in
theorem haxis (i j:ℕ):high (i-j) (φ (hasseDeriv j (X^i))):=by
 have c:(X:K[X])^(i-j)∣hasseDeriv j (X^i):=by
  rw[X_pow_dvd_iff]
  intro t ht
  rw[hasseDeriv_coeff,coeff_X_pow,ite_eq_right (by omega)]
  simp
 obtain ⟨r,e⟩:=c
 exact ⟨r,1,by rw[eval_one];exact one_ne_zero,by rw[map_one,one_mul,e]⟩
omit [CharP K 2] in
include N in
theorem diff1 (h:high i u):high (i-1) (d.d1 u):=by
 obtain ⟨z,zh,t⟩:=h.split
 rw[t,d.m1,N.map1]
 have a:=((axis (K:=K) i).mul (reg1 N zh)).down (j:=i-1) (by omega)
 have b:=(haxis (K:=K) i 1).mul zh
 rw[Nat.add_zero] at b
 exact a.add b
omit [CharP K 2] in
include N in
theorem diff2 (h:high i u):high (i-2) (d.d2 u):=by
 obtain ⟨z,zh,t⟩:=h.split
 rw[t,d.m2,N.map2,N.map1]
 have a:=((axis (K:=K) i).mul (reg2 N zh)).down (j:=i-2) (by omega)
 have b:=((haxis (K:=K) i 1).mul (reg1 N zh)).down (j:=i-2) (by omega)
 have c:=(haxis (K:=K) i 2).mul zh
 rw[Nat.add_zero] at c
 exact (a.add b).add c
end high
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 250000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}
include N in
theorem bump (a:high (2*i+1) u) (f:d.d1 u=0):high (2*i+2) u:=by
 obtain ⟨z,zh,t⟩:=a.split
 rw[t,pow_succ,map_mul φ,mul_assoc,show 2*i=i*2 by omega,pow_mul,map_pow φ,d.m1,d.sq1,zero_mul,
  add_zero] at f
 have xn:φ (X:K[X])≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr X_ne_zero
 have nz:φ (X^i)^2≠0:=by rw[map_pow];exact pow_ne_zero _ (pow_ne_zero _ xn)
 have e:=(mul_eq_zero.mp f).resolve_left nz
 rw[d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,one_mul] at e
 have v:high 1 z:=by
  rw[(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)]
  simpa only [pow_one] using ((axis (K:=K) 1).mul (reg1 N zh))
 rw[t]
 exact ((axis (K:=K) _).mul v).down (by omega)
include N in
theorem fourth (a:high (4*i+2) u) (f:d.d2 u=0):high (4*i+4) u:=by
 obtain ⟨z,zh,t⟩:=a.split
 rw[t,pow_add,map_mul φ,mul_assoc,show 4*i=i*4 by omega,pow_mul,map_pow φ,d.m2,
  (d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero] at f
 have xn:φ (X:K[X])≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr X_ne_zero
 have nz:φ (X^i)^4≠0:=by rw[map_pow];exact pow_ne_zero _ (pow_ne_zero _ xn)
 have e:=(mul_eq_zero.mp f).resolve_left nz
 rw[map_pow,d.m2,d.sq1,d.sq2,N.map1,hasseDeriv_one,derivative_X,map_one,one_pow,one_mul,
  zero_mul,add_zero] at e
 have v:high 2 z:=by
  rw[(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)]
  simpa only [map_pow] using ((axis (K:=K) 2).mul (reg2 N zh))
 rw[t]
 exact ((axis (K:=K) _).mul v).down (by omega)
include N in
theorem even (a:high i u) (f:d.d1 u=0):high (2*((i+1)/2)) u:=by
 rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
 ·exact a.down (by omega)
 rw[e] at a
 exact (bump N a f).down (by omega)
include N in
theorem turn (a:high (2*i) u) (f:d.d2 u=0):high (4*((i+1)/2)) u:=by
 rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
 ·exact a.down (by omega)
 rw[show 2*i=4*j+2 by omega] at a
 exact (fourth N a f).down (by omega)
end high
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 280000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
def tiltAt (mode:Bool) (h:BiPoly K):=if mode then (dXBi h)^2 else 0
def shiftAt (mode:Bool) (h f W:BiPoly K):=
 if mode then (D51 h f W)^2 else (D51 h f W+dXBi h*W)^2
def rRate (k m:ℕ):=(m+k+1)/2
def tRate (mode:Bool) (m r:ℕ):=
 if mode then m+2*(r/2) else 2*((m+r)/2)
def align (d:Hasse E) (mode:Bool) (a b:E):=
 if mode then a^2*d.d2 b else a^2*d.d2 b+d.d1 a^2*b
variable {y u v:FractionRing K[X]} {i k m r:ℕ}
omit [CharP K 2] in
theorem tiltAtSq (mode:Bool) (h:BiPoly K): ∃A:BiPoly K,tiltAt mode h=A^2:=by
 cases mode
 ·exact ⟨0,by simp[tiltAt]⟩
 exact ⟨_,rfl⟩
omit [CharP K 2] in
theorem shiftAtSq (mode:Bool) (h f W:BiPoly K): ∃A:BiPoly K,shiftAt mode h f W=A^2:=by
 cases mode<;>exact ⟨_,rfl⟩
include N in
theorem alignEq (p:Plane51 h f) (dy:V(y) f=V(y) h*d.d1 y) (mode:Bool) (W:BiPoly K):
  value51 h f d y+V(y) (tiltAt mode h*R51 h f)+V(y) (shiftAt mode h f W)=
   align d mode (V(y) h) (V(y) (R51 h f)+V(y) (W^2)):=by
 have dh:=(chain N y h).1
 rw[p.hy,map_zero,mul_zero,add_zero] at dh
 rw[evSecond N p y dy]
 cases mode
 ·simp only[align,tiltAt,shiftAt,Bool.false_eq_true,ite_false,map_pow,zero_mul,map_zero,
   add_zero,map_add,map_mul,CharTwo.add_sq,evD N y dy,dh,d.sq2]
  ring
 ·simp only[align,tiltAt,shiftAt,ite_true,map_pow,map_add,map_mul,evD N y dy,d.sq2]
  linear_combination V(y) (dXBi h)^2*V(y) (R51 h f)*CharTwo.two_eq_zero (R:=E)
include N in
theorem alignFourth (a b:E):d.d2 (align d false a b)=0:=by
 simp only[align,Bool.false_eq_true,ite_false,map_add,d.m2,d.sq1,d.sq2,(iter N b).2.1,
  (iter N a).1,zero_pow (by decide:2≠0),zero_mul,mul_zero,add_zero,zero_add,
  CharTwo.add_self_eq_zero]
include N in
theorem alignHigh (a:high m u) (b:high (2*r) v) (mode:Bool):
  high (2*tRate mode m r) (align d mode u v):=by
 cases mode
 ·have x:=(a.pow 2).mul (high.diff2 N b)
  have z:=((high.diff1 N a).pow 2).mul b
  have e:high (2*(m+r-1)) (align d false u v):=
   (x.down (by omega)).add (z.down (by omega))
  have y:=high.turn N e (alignFourth N _ _)
  simp only[tRate,Bool.false_eq_true,ite_false]
  exact y.down (by omega)
 ·have v2:=high.diff2 N b
  rw[show 2*r-2=2*(r-1) by omega] at v2
  have x:=high.turn N v2 (iter N v).2.1
  simp only[tRate,ite_true,align]
  exact ((a.pow 2).mul x).down (by omega)
include N in
theorem credits (p:Plane51 h f) (dy:V(y) f=V(y) h*d.d1 y) (mode:Bool) (W:BiPoly K)
  (a:high m (V(y) h)) (b:high (m+k) (V(y) (R51 h f)+V(y) (W^2))):
  high (2*rRate k m) (V(y) (R51 h f)+V(y) (W^2)) ∧
  high (2*tRate mode m (rRate k m))
   (value51 h f d y+V(y) (tiltAt mode h*R51 h f)+V(y) (shiftAt mode h f W)):=by
 have v:=high.even N b (by rw[map_add,evFirst N p _ dy,map_pow,d.sq1,add_zero])
 rw[alignEq N p dy]
 exact ⟨v,alignHigh N a v mode⟩
end Grove
end Sections51
end
end
section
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
section
def foot (P:K[X]):BiPoly K:=X+C P
def drift (f h:BiPoly K) (P:K[X]):=f+C P.derivative*h
def correction (h f:BiPoly K) (P:K[X]):=
 R51 h f+C X*drift f h P+foot P*h+C X*foot P*dXBi h
structure Gauge (h f:BiPoly K) (P:K[X]) (k m:ℕ):Prop where
 pk:0< k
 a:order P k m h
 b:order P k (m+k-1) (drift f h P)
variable {P Q:K[X]} {i k m r:ℕ}
theorem fix (p:Plane51 h f) (P:K[X])
  (root:∀a:K[X],a.derivative=0→∃z,a=z^2):
  ∃W:BiPoly K,correction h f P=W^2:=by
 have e:(dXBi h).derivative=0:=by rw[←dxy,p.hy,dxzero]
 apply square_of_flat root
 ·simp only[correction,foot,drift,map_add,(grad p).2,derivative_mul,derivative_C,
   p.fy,p.hy,e,derivative_X,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add]
  linear_combination (h+C X*dXBi h)*CharTwo.two_eq_zero (R:=BiPoly K)
 ·have d:P.derivative.derivative=0:=by
   ext n
   rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
   rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with w|w
   ·rw[CharTwo.natCast_eq_mod (n+1),w,Nat.cast_zero,mul_zero]
   rw[CharTwo.natCast_eq_mod (n+1+1),w,Nat.cast_zero,mul_zero,zero_mul]
  simp only[correction,foot,drift,dXBi_add,(grad p).1,dXBi_mul,dxC,dxX,p.fx,
   d,dx2,derivative_X,map_zero,map_one,zero_mul,mul_zero,one_mul,add_zero,zero_add]
  linear_combination (f+C P.derivative*h+C X*C P.derivative*dXBi h+
   (X+C P)*dXBi h)*CharTwo.two_eq_zero (R:=BiPoly K)
omit [CharP K 2] in
theorem order.axis (P:K[X]) (k:ℕ):order P k 1 (C X):=by
 rw[order,chartApply,C_comp,pow_one]
theorem order.foot (P:K[X]) (k:ℕ):order P k k (Grove.foot P):=by
 rw[order,chartApply,Grove.foot,add_comp,X_comp,C_comp,add_right_comm,
  CharTwo.add_self_eq_zero,zero_add]
 exact dvd_mul_right _ _
omit [CharP K 2] in
theorem cdiv (X A:BiPoly K) (pr:Prime X) (m:ℕ) (a:X^m∣A^2):
  X^((m+1)/2)∣A:=by
 induction m using Nat.strong_induction_on generalizing A with
 | ind m ih=>
  by_cases z:m=0
  ·simp[z]
  have d:X∣A:=pr.dvd_of_dvd_pow ((dvd_pow_self X z).trans a)
  by_cases o:m=1
  ·rw[o,show (1+1)/2=1 by decide,pow_one]
   exact d
  obtain ⟨B,rfl⟩:=d
  rw[show m=m-2+2 by omega,pow_add,mul_pow,mul_comm (X^(m-2))] at a
  have e:=ih (m-2) (by omega) B ((mul_dvd_mul_iff_left (pow_ne_zero 2 pr.ne_zero)).mp a)
  rw[show (m+1)/2=(m-2+1)/2+1 by omega,pow_succ',mul_dvd_mul_iff_left pr.ne_zero]
  exact e
omit [CharP K 2] in
theorem order.squareCut (a:order P k m (A^2)):order P k ((m+1)/2) A:=by
 rw[order,chartPow,map_pow] at a
 rw[order,map_pow]
 exact cdiv _ _ (Polynomial.prime_C_iff.mpr Polynomial.prime_X) m a
end
section
variable {P Q:K[X]} {i k m r:ℕ}
omit [CharP K 2] in
theorem dxcomp (A B:BiPoly K):
  dXBi (A.comp B)=(dXBi A).comp B+A.derivative.comp B*dXBi B:=by
 induction A using Polynomial.induction_on' with
 | add A H h t=>
  rw[add_comp,dXBi_add,h,t,dXBi_add,map_add,add_comp,add_comp]
  ring
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial]
  induction n with
  | zero=>
   rw[pow_zero,mul_one,C_comp,dxC,derivative_C,C_comp,zero_comp,zero_mul,add_zero]
  | succ n ih=>
   rw[pow_succ,←mul_assoc,mul_comp,X_comp,dXBi_mul,ih]
   conv_rhs=> rw[dXBi_mul,dxX,mul_zero,add_zero,derivative_mul,derivative_X,mul_one,
    mul_comp,X_comp,add_comp,mul_comp,X_comp]
   ring
omit [CharP K 2] in
theorem dyChart (P:K[X]) (k:ℕ) (A:BiPoly K):
  (chart P k A).derivative=chart P k A.derivative*C (X^k):=by
 rw[chartApply,derivative_comp,derivative_add,derivative_C,derivative_mul,
  derivative_C,derivative_X,zero_mul,zero_add,zero_add,mul_one,chartApply,mul_comm]
def rot (A:BiPoly K):=C X*dXBi A
theorem dxLift (p:Plane51 h f) (P:K[X]) (k:ℕ) (A:BiPoly K):
  C X*chart P k (D51 h f A) =
   chart P k h*rot (chart P k A)+rot (chart P k (R51 h f))*chart P k A.derivative:=by
 let W:=C P+C (X^k)*X
 rw[D51,map_add,chartMul,chartMul,rot,rot,chartApply P k A,chartApply P k (R51 h f),
  dxcomp,dxcomp,(grad p).1,(grad p).2]
 simp only[chartApply]
 linear_combination -(C X*h.comp W*A.derivative.comp W*dXBi W)*CharTwo.two_eq_zero (R:=BiPoly K)
omit [CharP K 2] in
theorem dxClosed (a:h.derivative=0) (P:K[X]) (k:ℕ):
  rot (chart P k h)=C X*chart P k (dXBi h):=by
 rw[rot,chartApply,dxcomp,a,zero_comp,zero_mul,add_zero,chartApply]
omit [CharP K 2] in
theorem rotRate (a:C (X^m)∣A):C (X^(m+1))∣rot A-(m:BiPoly K)*A:=by
 obtain ⟨B,rfl⟩:=a
 refine ⟨dXBi B,?_⟩
 have t:(X:K[X])*(X^m).derivative=(m:K[X])*X^m:=by
  cases m
  ·simp
  ·rw[derivative_X_pow,Nat.add_sub_cancel,pow_succ,map_natCast];ring
 have e:=congrArg (C:K[X]→+*BiPoly K) t
 rw[map_mul,map_mul,map_natCast] at e
 rw[rot,dXBi_mul,dxC,pow_succ,map_mul]
 linear_combination B*e
omit [CharP K 2] in
theorem rotVal (a:C (X^m)∣A):C (X^m)∣rot A:=by
 have v:(C (X^m):BiPoly K)∣C (X^(m+1)):=
  by rw[pow_succ,map_mul];exact dvd_mul_right _ _
 have e:=dvd_add (v.trans (rotRate a)) (dvd_mul_of_dvd_right a (m:BiPoly K))
 rw[sub_add_cancel] at e
 exact e
omit [CharP K 2] in
theorem kick (k m:ℕ) (A:BiPoly K)
  (e:C (X^m)∣C (X^k)*A):C (X^(m-k))∣A:=by
 by_cases h:m≤ k
 ·rw[Nat.sub_eq_zero_of_le h,pow_zero,map_one];exact one_dvd _
 rw[show m=k+(m-k) by omega,pow_add,map_mul] at e
 exact (mul_dvd_mul_iff_left (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))).mp e
omit [CharP K 2] in
theorem order.dx (a:order P k m h) (e:h.derivative=0):
  order P k (m-1) (dXBi h):=by
 have v:=rotVal a
 rw[dxClosed e] at v
 exact kick 1 m _ (by rw[pow_one];exact v)
omit [CharP K 2] in
theorem order.dy (a:order P k m A):
  order P k (m-k) A.derivative:=by
 obtain ⟨B,e⟩:=a
 have v:=congrArg derivative e
 rw[dyChart,derivative_mul,derivative_C,zero_mul,zero_add,mul_comm (chart _ _ _)] at v
 exact kick k m _ (by rw[v];exact dvd_mul_right _ _)
end
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 125000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {P Q:K[X]} {i k m r:ℕ}
theorem Gauge.field (g:Gauge h f P k m) (p:Plane51 h f):
  order P k (m+k) (R51 h f+correction h f P):=by
 rw[correction,←add_assoc,←add_assoc,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have x:=order.axis P k
 have y:=order.foot P k
 have d:=g.pk
 exact (((x.mul g.b).weaken (by omega)).add ((y.mul g.a).weaken (by omega))).add
  (((x.mul y).mul (g.a.dx p.hy)).weaken (by omega))
theorem Gauge.samefix (g:Gauge h f P k m) (p:Plane51 h f) (W:BiPoly K)
  (e:correction h f P=W^2):order P k (m+k) (R51 h f+W^2):=e ▸ g.field p
omit [CharP K 2] in
theorem order.base {P Q:K[X]} (a:order P k r A) (share:X^k∣Q-P):
  order Q k r A:=rebase P Q k r A share a
omit [CharP K 2] in
theorem Gauge.base (g:Gauge h f P k m) (share:X^k∣Q-P):Gauge h f Q k m:=by
 have a:=g.a.base share
 refine ⟨g.pk,a,?_⟩
 have z:X^(k-1)∣(Q-P).derivative:=by
  rw[X_pow_dvd_iff]
  intro i hi
  rw[coeff_derivative,X_pow_dvd_iff.mp share _ (by omega),zero_mul]
 have z0:order Q k (k-1) (C (Q-P).derivative):=by
  rw[order,chartApply,C_comp]
  obtain ⟨r,e⟩:=z
  rw[e,map_mul]
  exact dvd_mul_right _ _
 rw[show drift f h Q=drift f h P+C (Q-P).derivative*h by
  rw[drift,drift,derivative_sub,map_sub];ring]
 exact (g.b.base share).add ((z0.mul a).weaken (by omega))
theorem Gauge.exchange (g:Gauge h f P k m) (p:Plane51 h f) (X₀ X₁:BiPoly K)
  (a:correction h f P=X₀^2) (b:correction h f Q=X₁^2) (share:X^k∣Q-P):
  order Q k (rRate k m) (X₀+X₁):=by
 have v:=((g.samefix p X₀ a).base share).add ((g.base share).samefix p X₁ b)
 rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←CharTwo.add_sq] at v
 exact v.squareCut
theorem Gauge.spin (g:Gauge h f P k m) (p:Plane51 h f) (W:BiPoly K)
  (e:correction h f P=W^2):
  C (X^(m+k))∣rot (chart P k (R51 h f)) ∧
    ((m+k)%2=0→ C (X^(m+k+1))∣rot (chart P k (R51 h f))):=by
 have v:=g.samefix p W e
 have d:=rotVal v
 have dv:=rotRate v
 rw[map_add,chartPow,rot,dXBi_add,sqdx,add_zero] at d
 refine ⟨d,fun h0=>?_⟩
 rw[CharTwo.natCast_eq_mod,h0,Nat.cast_zero,zero_mul,sub_zero,map_add,chartPow,rot,
  dXBi_add,sqdx,add_zero] at dv
 exact dv
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 210000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {P Q:K[X]} {i k m r:ℕ}
section
def sw (mode:Bool) (h f A:BiPoly K):=if mode then D51 h f A else D51 h f A+dXBi h*A
def part (mode:Bool) (h A:BiPoly K):=if mode then h*rot A else rot (h*A)
theorem spinEq (mode:Bool) (p:Plane51 h f) (P:K[X]) (k:ℕ) (A:BiPoly K):
  C X*chart P k (sw mode h f A) =
   part mode (chart P k h) (chart P k A)+rot (chart P k (R51 h f))*chart P k A.derivative:=by
 cases mode
 ·have d:rot (chart P k h*chart P k A)=
    rot (chart P k h)*chart P k A+chart P k h*rot (chart P k A):=by
   rw[rot,dXBi_mul,rot,rot];ring
  simp only[sw,part,Bool.false_eq_true,ite_false,map_add,chartMul,mul_add,dxLift p,
   d,dxClosed p.hy]
  ring
 exact dxLift p P k A
omit [CharP K 2] in
theorem combine {A B:BiPoly K} (a:C (X^m)∣A) (b:C (X^r)∣B):
  C (X^(m+r))∣A*B:=by
 rw[pow_add,map_mul]
 exact mul_dvd_mul a b
omit [CharP K 2] in
theorem grow {A:BiPoly K} (a:C (X^m)∣A) (d:r≤ m):C (X^r)∣A:=by
 rw[map_pow] at a ⊢
 exact (pow_dvd_pow _ d).trans a
def evenRate (mode:Bool) (m r:ℕ):=(if mode then r else m+r)%2=0
theorem rotRateEven (a:C (X^m)∣A) (z:m%2=0):
  C (X^(m+1))∣rot A:=by
 have v:=rotRate a
 rw[CharTwo.natCast_eq_mod,z,Nat.cast_zero,zero_mul,sub_zero] at v
 exact v
theorem coeffRate (mode:Bool) (ah:C (X^m)∣h) (aa:C (X^r)∣A):
  C (X^(m+r))∣part mode h A ∧
   (evenRate mode m r→ C (X^(m+r+1))∣part mode h A):=by
 cases mode
 ·exact ⟨rotVal (combine ah aa),fun e=>rotRateEven (combine ah aa) e⟩
 exact ⟨combine ah (rotVal aa),fun e=>combine (m:=m) (r:=r+1) ah (rotRateEven aa e)⟩
def tStep (mode:Bool) (k m:ℕ):=
 if (m+k)%2=0 then tRate mode m (rRate k m) else m+rRate k m-1
theorem Gauge.shield (g:Gauge h f P k m) (p:Plane51 h f) (W:BiPoly K)
  (e:correction h f P=W^2) (mode:Bool) (a:order P k (rRate k m) A):
  order P k (tStep mode k m) (sw mode h f A):=by
 let r:=rRate k m
 have t:=g.spin p W e
 have u:=coeffRate (h:=chart P k h) (A:=chart P k A) (m:=m) (r:=r) mode g.a a
 have v:C (X^(r-k))∣chart P k A.derivative:=a.dy
 have low:order P k (m+r-1) (sw mode h f A):=by
  refine kick 1 (m+r) _ ?_
  rw[pow_one,spinEq mode p]
  exact dvd_add u.1 (grow (combine t.1 v) (by omega))
 by_cases z:(m+k)%2=0
 ·rw[tStep,ite_eq_left z]
  by_cases q:evenRate mode m r
  ·have h0:C (X^(m+r+1))∣C (X^1)*chart P k (sw mode h f A):=by
    rw[pow_one,spinEq mode p]
    exact dvd_add (u.2 q) (grow (combine (t.2 z) v) (by omega))
   apply order.weaken (kick 1 (m+r+1) _ h0)
   unfold r tRate
   split_ifs<;>omega
  apply low.weaken
  unfold r evenRate tRate at *
  split_ifs at *<;>omega
 rw[tStep,ite_eq_right z]
 exact low
end
section
structure Patch (h f:BiPoly K) where
 P:K[X]
 depth:ℕ
 height:ℕ
 W:BiPoly K
 good:Gauge h f P depth height
 fix:correction h f P=W^2
namespace Patch
variable (p q:Patch h f)
def stamp (mode:Bool) (mass:ℕ):Stamp K where
 P:=p.P
 depth:=p.depth
 mass:=mass
 t:=tStep mode p.depth p.height
 r:=rRate p.depth p.height
 G:=shiftAt mode h f p.W
 W:=p.W^2
theorem shiftEq (mode:Bool):
  shiftAt mode h f p.W+shiftAt mode h f q.W=(sw mode h f (p.W+q.W))^2:=by
 cases mode
 ·simp only[shiftAt,sw,Bool.false_eq_true,ite_false,Dadd,mul_add,←CharTwo.add_sq]
  congr 1;ring
 simp only[shiftAt,sw,ite_true,Dadd,CharTwo.add_sq]
theorem attach (p₀:Plane51 h f) (mode:Bool) (m n:ℕ)
  (step:q.depth=p.depth+1) (share:X^p.depth∣q.P-p.P):
  (p.stamp mode m).link (q.stamp mode n):=by
 have v:=p.good.exchange p₀ p.W q.W p.fix q.fix share
 refine ⟨step,share,?_,?_,shiftAtSq _ _ _ _,⟨q.W,rfl⟩⟩
 ·have u:=(p.good.base share).shield p₀ q.W q.fix mode v
  simp only[stamp,sees,p.shiftEq q mode]
  rw[mul_comm 2]
  exact u.pow 2
 simp only[stamp,sees,←CharTwo.add_sq]
 rw[mul_comm 2]
 exact v.pow 2
include N in
theorem marks (p₀:Plane51 h f) (mode:Bool) (y:E)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P)):
  high (2*rRate p.depth p.height) (V(y) (R51 h f)+V(y) (p.W^2)) ∧
  high (2*tStep mode p.depth p.height)
   (value51 h f d y+V(y) (tiltAt mode h*R51 h f)+V(y) (shiftAt mode h f p.W)):=by
 have a:=high.chartOrder p.good.a hy
 have b:=high.chartOrder (p.good.samefix p₀ p.W p.fix) hy
 rw[map_add] at b
 have c:=credits N p₀ dy mode p.W a b
 refine ⟨c.1,c.2.down ?_⟩
 unfold tStep tRate
 split_ifs<;>omega
end Patch
def empty (K:Type) [Field K]:Stamp K where
 P:=0
 depth:=0
 mass:=0
 t:=0
 r:=0
 G:=0
 W:=0
omit [CharP K 2] in
theorem Patch.root (p:Patch h f) (mode:Bool) (m:ℕ) (step:p.depth=1):
  (empty K).link (p.stamp mode m):=by
 refine ⟨step,?_,?_,?_,shiftAtSq _ _ _ _,⟨p.W,rfl⟩⟩
 ·simp[empty]
 ·exact order.zero _ _ _
 exact order.zero _ _ _
end
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 750000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {P Q:K[X]} {i k m r:ℕ}
namespace high
variable {a b c:FractionRing K[X]}
include N in
theorem six (u:high 6 b):high 8 (φ (X:K[X])^2*d.d2 b+b):=by
 obtain ⟨z,zh,t⟩:=u.split
 have v:high 8 (φ (X:K[X])^8*d.d2 z):=by
  rw[←map_pow φ]
  exact ((axis (K:=K) 8).mul (reg2 N zh)).down (by decide)
 rw[t,map_pow,show (6:ℕ)=4+2 by decide,pow_add,mul_assoc,d.m2,
  (d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero,
  d.m2,d.sq1,d.sq2,N.map1,hasseDeriv_one,derivative_X,map_one,one_pow,one_mul,
  zero_mul,add_zero]
 convert v using 1
 linear_combination (φ (X:K[X])^6*z)*CharTwo.two_eq_zero (R:=E)
include N in
theorem seven (u:high 5 (a+φ (X:K[X])*c)) (v:high 6 b) (w:high 3 c):
  high 14 (a^2*d.d2 b+c^2*b):=by
 have ua:high 14 ((a+φ (X:K[X])*c)^2*d.d2 b):=((u.pow 2).mul (diff2 N v)).down (by decide)
 have wz:high 14 (c^2*(φ (X:K[X])^2*d.d2 b+b)):=((w.pow 2).mul (six N v)).down (by decide)
 have z:=ua.add wz
 convert z using 1
 rw[CharTwo.add_sq]
 linear_combination -(φ (X:K[X])^2*c^2*d.d2 b)*CharTwo.two_eq_zero (R:=E)
end high
end Grove
end Sections51
end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxTiltPeak51
