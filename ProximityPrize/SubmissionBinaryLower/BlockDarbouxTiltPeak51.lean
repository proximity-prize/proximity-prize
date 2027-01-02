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
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open scoped Classical BigOperators
def form {R:Type} [CommRing R] (p:R[X]) (n:ℕ) (u v:R):R:=
 ∑i∈Finset.range (n+1),p.coeff i*u^i*v^(n-i)
theorem aGb {R S:Type} [CommRing R] [CommRing S] (f:R→+*S)
  (p:R[X]) (n:ℕ) (u v:R):
  f (form p n u v)=form (p.map f) n (f u) (f v):=by
 simp only[form,map_sum,map_mul,map_pow,coeff_map]
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
structure cUR (N a b c δ p q r s:K[X]):Prop where
 e3:(N*a*p).derivative=δ*p^2
 e2:(N*(a*r+b*p)).derivative=δ*q^2
 e1:(N*(b*r+c*p)).derivative=δ*r^2
 e0:(N*c*r).derivative=δ*s^2
namespace cUR
variable {N a b c δ p q r s:K[X]}
end cUR
end
end ProximityPrize.SubmissionBinaryLower.Gy
section
open Finset
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open scoped Classical BigOperators
variable {I:Type} [Fintype I]
def anL (D:I→ I→ℝ) (v:I→ℝ) (i:I):= ∑ j,D i j*v j
def cez (D:I→ I→ℝ) (r v:I→ℝ):=
 ∑ i,(2*r i-anL D v i)*v i
def move (v:I→ℝ) (i:I) (u:ℝ):=fun j=> v j+if i=j then u else 0
theorem variation {D:I→ I→ℝ} (a: ∀ i j,D i j=D j i)
  (r v:I→ℝ) (i:I) (u:ℝ):
  cez D r (move v i u) =
  cez D r v+u*(2*(r i-anL D v i)-D i i*u):=by
 have p (j:I):anL D (move v i u) j=anL D v j+D i j*u:=by
  simp only[anL,move,mul_add,Finset.sum_add_distrib]
  simp[mul_ite,a j i]
 unfold cez
 simp only[p,move,sub_add_eq_sub_sub,mul_add,sub_mul,Finset.sum_add_distrib,
  Finset.sum_sub_distrib]
 simp only[mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
 simp only[mul_right_comm (D i _) u,←Finset.sum_mul]
 unfold anL
 ring
theorem pivot {D:I→ I→ℝ} (s: ∀ i j,D i j=D j i)
  (a: ∀ i,0< D i i) (A: ∀i j,0≤ D i j)
  (r:I→ℝ) (B: ∀i,0≤ r i):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,r i≤ anL D v i) ∧
   (∀i,0< v i→ anL D v i=r i):=by
 let c:I→ℝ:=fun i=>r i/D i i
 have z:(0:I→ℝ)≤ c:=fun i=>div_nonneg (B i) (a i).le
 have x:Continuous (cez D r):=by
  refine continuous_finsetSum _ (fun i _=>Continuous.mul (Continuous.sub continuous_const ?_) (continuous_apply i))
  exact continuous_finsetSum _ (fun j _=>continuous_const.mul (continuous_apply j))
 obtain ⟨v,k,h⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr z) x.continuousOn
 have g (i:I) (u:ℝ) (lo:0≤ v i+u) (hi:v i+u≤ c i):
   u*(2*(r i-anL D v i)-D i i*u)≤0:=by
  have o:move v i u∈Set.Icc (0:I→ℝ) c:=by
   constructor
   ·intro j
    by_cases e:i=j
    ·subst j;simp[move,lo]
    ·simpa [move,e] using k.1 j
   ·intro j
    by_cases e:i=j
    ·subst j;simp[move,hi]
    ·simpa [move,e] using k.2 j
  have l:cez D r (move v i u)≤cez D r v:=h o
  rwa [variation s,add_le_iff_nonpos_right] at l
 have d (i:I):r i≤ anL D v i:=by
  by_contra! l
  have b:=a i
  let u:=(r i-anL D v i)/D i i
  have m:0< u:=div_pos (sub_pos.mpr l) b
  have n:D i i*u=r i-anL D v i:=mul_div_cancel₀ _ b.ne'
  have t:D i i*v i≤anL D v i:=
   Finset.single_le_sum (f:=fun j=>D i j*v j)
    (fun j _=>mul_nonneg (A i j) (k.1 j)) (Finset.mem_univ _)
  have hi:v i+u≤ c i:=by
   apply (le_div_iff₀ b).mpr
   linarith
  have q:=g i u (add_nonneg (k.1 i) m.le) hi
  exact (not_lt.mpr q) (mul_pos m (by linarith))
 refine ⟨v,k.1,d,?_⟩
 intro i hi
 apply le_antisymm _ (d i)
 by_contra! l
 have w:=a i
 let u:=min (v i) ((anL D v i-r i)/D i i)
 have m:0< u:=lt_min hi (div_pos (sub_pos.mpr l) w)
 have n:u*D i i≤anL D v i-r i:=(le_div_iff₀ w).mp (min_le_right _ _)
 have q:=g i (-u) (by linarith [show u≤ v i from min_le_left _ _])
  (le_trans (by linarith) (k.2 i))
 exact (not_lt.mpr q) (mul_pos_of_neg_of_neg (neg_neg_of_pos m) (by linarith))
structure aXj (Γ:Type) where
 d:Γ→Γ→ℝ
 self: ∀u,0< d u u
 nn: ∀u v,0≤ d u v
 sym: ∀u v,d u v=d v u
 tree: ∀u v w,min (d u v) (d v w)≤ d u w
variable {Γ:Type}
namespace aXj
variable (p:aXj Γ) (y:I→Γ)
def run (v:I→ℝ) (u:Γ):= ∑i,p.d u (y i)*v i
theorem f1G (v:I→ℝ) (b:∀i,0≤ v i) (u:Γ) (h:0< p.run y v u):
  ∃i,0< v i∧p.run y v u≤p.run y v (y i) ∧
    p.run y v u≤p.d u (y i)*(∑j,v j):=by
 let S:=Finset.univ.filter (fun i=>0< v i)
 have c:S.Nonempty:=by
  by_contra e
  have f: ∀i,v i=0:=by
   intro i
   apply le_antisymm _ (b i)
   exact le_of_not_gt (fun a=>e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩)
  simp[run,f] at h
 obtain ⟨i,a,m⟩:=S.exists_max_image (fun j=>p.d u (y j)) c
 refine ⟨i,(Finset.mem_filter.mp a).2,?_,?_⟩
 ·apply Finset.sum_le_sum
  intro j _
  rcases (b j).eq_or_lt with q|q
  ·simp[←q]
  apply mul_le_mul_of_nonneg_right _ q.le
  have e:=p.tree (y i) u (y j)
  rwa [p.sym (y i) u,min_eq_right (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))] at e
 ·rw[Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases (b j).eq_or_lt with q|q
  ·simp[←q]
  exact mul_le_mul_of_nonneg_right (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩)) q.le
theorem cR4:
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=1) ∧
   ∀u,p.run y v u≤1:=by
 obtain ⟨v,b,g,f⟩:=pivot (D:=fun i j=>p.d (y i) (y j))
  (fun i j=>p.sym _ _) (fun i=>p.self _) (fun i j=>p.nn _ _) (fun _=>1) (fun _=>by norm_num)
 have a (u:Γ):p.run y v u≤1:=by
  by_contra! h
  obtain ⟨i,c,e,_⟩:=p.f1G y v b u (zero_lt_one.trans h)
  exact (not_lt.mpr (e.trans (f i c).le)) h
 exact ⟨v,b,fun i=>le_antisymm (a _) (g _),a⟩
theorem root (a:Γ):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a) ∧
   (∀u,p.run y v u≤ p.d u a)∧(∑i,v i)≤1:=by
 obtain ⟨v,g,A,n⟩:=pivot (D:=fun i j=>p.d (y i) (y j))
  (fun i j=>p.sym _ _) (fun i=>p.self _) (fun i j=>p.nn _ _)
  (fun i=>p.d (y i) a) (fun i=>p.nn _ _)
 have b:(∑i,v i)≤1:=by
  by_contra! h
  let S:=Finset.univ.filter (fun i=>0< v i)
  have z:S.Nonempty:=by
   by_contra e
   have B: ∀i,v i=0:=by
    intro i
    apply le_antisymm _ (g i)
    exact le_of_not_gt (fun c=>e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,c⟩⟩)
   norm_num[B] at h
  obtain ⟨i,c,m⟩:=S.exists_min_image (fun j=>p.d (y j) a) z
  have o:0< v i:=(Finset.mem_filter.mp c).2
  have e:p.run y v (y i)=p.d (y i) a:=n i o
  have r:0< p.d (y i) a:=by
   rw[←e]
   exact lt_of_lt_of_le (mul_pos (p.self _) o) (Finset.single_le_sum
    (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (g j))
    (Finset.mem_univ _))
  have x:p.d (y i) a*(∑j,v j)≤p.run y v (y i):=by
   rw[Finset.mul_sum]
   apply Finset.sum_le_sum
   intro j _
   rcases (g j).eq_or_lt with q|q
   ·simp[←q]
   apply mul_le_mul_of_nonneg_right _ q.le
   have l:=p.tree (y i) a (y j)
   rwa [p.sym a (y j),min_eq_left (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))] at l
  exact (not_lt.mpr (x.trans e.le)) (lt_mul_of_one_lt_right r h)
 have k (u:Γ):p.run y v u≤p.d u a:=by
  by_contra! h
  obtain ⟨i,c,w,q⟩:=p.f1G y v g u ((p.nn _ _).trans_lt h)
  have t:=h.trans_le (w.trans (n i c).le)
  have s:=h.trans_le (q.trans (mul_le_of_le_one_right (p.nn _ _) b))
  exact (not_lt.mpr (p.tree u (y i) a)) (lt_min s t)
 exact ⟨v,g,fun i=>le_antisymm (k _) (A _),k,b⟩
end aXj
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push.aXj
open scoped Classical BigOperators
variable {I A F Γ:Type} [Fintype I] [Fintype A] [Fintype F]
variable (p:aXj Γ) (y:I→Γ)
def KI (u:Γ) (v:Γ):ℝ:=if 0< p.d u v then 1 else 0
def count (u:Γ) (β:F→Γ):ℝ:=∑ l,p.KI u (β l)
theorem residue {u z v:Γ} (l:0< p.d u z) (r:0< p.d v z):
  0< p.d u v:=
 (lt_min l ((p.sym v z) ▸ r:0<p.d z v)).trans_le (p.tree u z v)
def dRS (q:I→ℝ) (u:Γ) (b:ℝ) (β:F→Γ):Prop:=
 ∀i,0< p.d u (y i)→q i≤b + ∑ l,p.d (y i) (β l)
def bBx (q:I→ℝ) (β:F→Γ):Prop:=
 ∀ u,∃β':F→Γ,p.dRS y q u 0 β'∧p.count u β'≤ p.count u β
def hit (q:I→ℝ) (u:Γ) (a:ℝ) (F:Type) [Fintype F]:Prop:=
 ∃ (b:ℝ) (β:F→Γ),0≤ b∧p.dRS y q u b β∧b+∑l,p.d u (β l)≤ a
theorem i4c {q:I→ℝ} {a:Γ} {e:ℝ} (h:p.hit y q a e F):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a) ∧
    ∑i,q i*v i≤ e:=by
 obtain ⟨v,m,n,s,g⟩:=p.root y a
 obtain ⟨b,β,o,w,r⟩:=h
 refine ⟨v,m,n,?_⟩
 calc
  _ ≤ ∑i,(b + ∑l,p.d (y i) (β l))*v i:=by
   apply Finset.sum_le_sum
   intro i _
   rcases (m i).eq_or_lt with k|k
   ·simp[←k]
   have c:0<p.d a (y i):=by
    rw[p.sym,←n]
    exact lt_of_lt_of_le (mul_pos (p.self _) k) (Finset.single_le_sum
     (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (m j))
     (Finset.mem_univ _))
   exact mul_le_mul_of_nonneg_right (w i c) k.le
  _≤b + ∑l,p.d a (β l):=by
   simp only[add_mul,Finset.sum_add_distrib,Finset.sum_mul,←Finset.mul_sum]
   apply add_le_add (mul_le_of_le_one_right o g)
   rw[Finset.sum_comm]
   apply Finset.sum_le_sum
   intro l _
   simpa only [run,p.sym (β l)] using s (β l)
  _≤_:=r
theorem iKA {q v:I→ℝ} {β:F→Γ}
  (h:p.bBx y q β) (c:∀i,0≤ v i) (k:∀u,p.run y v u≤1)
  (u:Γ) (T:Finset I) (a:∀i∈T,0< p.d u (y i)):
  ∑i∈T,q i*v i≤ p.count u β:=by
 obtain ⟨β',w,j⟩:=h u
 calc
  _ ≤ ∑i∈T,(∑l,p.d (y i) (β' l))*v i:=by
   apply Finset.sum_le_sum
   intro i b
   apply mul_le_mul_of_nonneg_right _ (c i)
   simpa only [zero_add] using w i (a i b)
  _≤p.count u β':=by
   simp only[Finset.sum_mul]
   rw[Finset.sum_comm]
   apply Finset.sum_le_sum
   intro l _
   unfold KI
   split
   ·apply le_trans _ (k (β' l))
    unfold run
    simp only[p.sym (β' l)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
     (fun i _ _=>mul_nonneg (p.nn _ _) (c i))
   ·rename_i g
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i b
    have f:p.d (y i) (β' l)=0:=by
     rw[p.sym]
     exact le_antisymm (le_of_not_gt (fun e=>g (p.residue (a i b) e))) (p.nn _ _)
    rw[f,zero_mul]
  _≤_:=j
def around (T:Finset I) (a:Γ):ℝ:=if ∃i∈T,0< p.d (y i) a then 1 else 0
theorem fP7 {q v:I→ℝ} {β:F→Γ}
  (h:p.bBx y q β) (s:∀i,0≤ v i) (r:∀u,p.run y v u≤1)
  (T:Finset I): ∑i∈T,q i*v i≤∑l,p.around y T (β l):=by
 induction T using Finset.strongInductionOn with
 | _ T ih=>
 rcases T.eq_empty_or_nonempty with c|⟨j,f⟩
 ·simp[c,around]
 let R:I→ Prop:=fun i=>0< p.d (y j) (y i)
 let S:=T.filter (fun i=>¬R i)
 have g:S ⊂ T:=by
  refine ⟨Finset.filter_subset _ _,fun b=>?_⟩
  exact (Finset.mem_filter.mp (b f)).2 (p.self _)
 have m:=p.iKA y h s r (y j) (T.filter R)
  (fun i a=>(Finset.mem_filter.mp a).2)
 rw[←Finset.sum_filter_add_sum_filter_not T R]
 apply le_trans (add_le_add m (ih S g))
 unfold count
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro l _
 unfold around KI
 by_cases e:0< p.d (y j) (β l)
 ·have o: ¬∃i∈S,0< p.d (y i) (β l):=by
   rintro ⟨i,a,k⟩
   exact (Finset.mem_filter.mp a).2 (p.residue e k)
  rw[if_neg o,if_pos e,if_pos (show ∃i∈T,0< p.d (y i) (β l) from ⟨j,f,e⟩),add_zero]
 ·rw[if_neg e,zero_add]
  split
  ·rename_i c
   obtain ⟨i,a,n⟩:=c
   rw[if_pos (show ∃i∈T,0< p.d (y i) (β l) from ⟨i,g.1 a,n⟩)]
  ·split<;>norm_num
theorem iuX {q:I→ℝ} {β:F→Γ} (h:p.bBx y q β):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=1) ∧
    ∑i,q i*v i≤(Fintype.card F:ℝ):=by
 obtain ⟨v,a,c,b⟩:=p.cR4 y
 refine ⟨v,a,c,le_trans (p.fP7 y h a b Finset.univ) ?_⟩
 suffices (∑l,p.around y Finset.univ (β l))≤∑_l:F,(1:ℝ) by simpa using this
 apply Finset.sum_le_sum
 intro i _
 unfold around
 split<;>norm_num
theorem project (q a:I→ℝ) (α:A→Γ) (u:ℝ) (b:A→ℝ) (e:0≤ u)
  (l:∀i,a i=u+∑j,p.d (y i) (α j))
  (n:∀j,p.hit y q (α j) (b j) F)
  (c:0< u → ∃β:F→Γ,p.bBx y q β):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=a i) ∧
    ∑i,q i*v i≤ u*(Fintype.card F:ℝ) + ∑j,b j:=by
 obtain ⟨w,s,r,t⟩: ∃w:I→ℝ,(∀i,0≤ w i)∧(∀i,p.run y w (y i)=u) ∧
    ∑i,q i*w i≤ u*(Fintype.card F:ℝ):=by
  rcases e.eq_or_lt with k|o
  ·exact ⟨fun _=>0,by simp,by simp[run,←k],by simp[←k]⟩
  obtain ⟨β,m⟩:=c o
  obtain ⟨z,g,f,h⟩:=p.iuX y m
  refine ⟨fun i=>z i*u,fun i=>mul_nonneg (g i) e,?_,?_⟩
  ·intro i
   simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using
    congrArg (·*u) (f i)
  ·simp only[←mul_assoc,←Finset.sum_mul]
   rw[mul_comm u]
   exact mul_le_mul_of_nonneg_right h e
 choose z g f h using fun j=>p.i4c y (n j)
 refine ⟨fun i=>w i+∑j,z j i,
  fun i=>add_nonneg (s i) (Finset.sum_nonneg (fun j _=>g j i)),?_,?_⟩
 ·intro i
  rw[l,←r i]
  unfold run
  simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw[Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>f j i
 ·simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add t
  rw[Finset.sum_comm]
  exact Finset.sum_le_sum fun j _=>h j
end ProximityPrize.SubmissionBinaryLower.Gy.Push.aXj
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open scoped Classical BigOperators
variable {I A F Γ:Type} [Fintype I] [Fintype A] [Fintype F]
def Cover (D:I→ I→ℝ) (k:I→ℝ) (b:ℝ):Prop:=
 ∀ c:I→ℝ,0≤ b+2*(∑i,c i*k i)+∑i,c i*(∑j,D i j*c j)
theorem OZ {D:I→ I→ℝ} {a k:I→ℝ} {b f:ℝ}
  (l:∀i j,D i j=D j i)
  (v:I→ℝ) (d:∀i,anL D v i=a i)
  (n:∑i,(2*a i+k i)*v i≤f) (h:Cover D k b) (s:ℝ):
  2*s*(∑i,(4*a i+k i))≤8*f+b+s^2*(∑i,∑j,D i j):=by
 let c:I→ℝ:=fun i=>4*v i-s
 have g (i:I):(∑j,D i j*c j)=4*a i-s*(∑j,D i j):=by
  simp only[←d i,anL,c,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1<;>apply Finset.sum_congr rfl<;>intros<;>ring
 have m:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[←d]
  apply Finset.sum_congr rfl
  intro j _
  rw[l i j,mul_comm]
 have e:(2*(∑i,c i*k i)+∑i,c i*(∑j,D i j*c j)) =
   8*(∑i,(2*a i+k i)*v i)+s^2*(∑i,∑j,D i j)-2*s*(∑i,(4*a i+k i))
    -4*s*((∑i,v i*(∑j,D i j))-(∑i,a i)):=by
  simp only[g,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only[c,←Finset.mul_sum]
  ring
 rw[m,sub_self,mul_zero,sub_zero] at e
 linarith [h c]
theorem aXj.MS (p:aXj Γ) (y:I→Γ) {k a:I→ℝ} {b e:ℝ}
  (α:A→Γ) (u:ℝ) (c:A→ℝ) (o:0≤ u)
  (h:∀i,a i=u+∑j,p.d (y i) (α j))
  (l:∀j,p.hit y (fun i=>2*a i+k i) (α j) (c j) F)
  (f:0< u → ∃β:F→Γ,p.bBx y (fun i=>2*a i+k i) β)
  (n:u*(Fintype.card F:ℝ) + ∑j,c j≤ e)
  (g:Cover (fun i j=>p.d (y i) (y j)) k b)
  (s:ℝ):
  2*s*(∑i,(4*a i+k i))≤8*e+b+s^2*(∑i,∑j,p.d (y i) (y j)):=by
 obtain ⟨v,_,q,m⟩:=p.project y _ a α u c o h l f
 exact OZ (fun i j=>p.sym _ _) v q (m.trans n) g s
end ProximityPrize.SubmissionBinaryLower.Gy.Push
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push.aXj
open scoped Classical BigOperators
variable {I A F Γ:Type} [Fintype I] [Fintype A] [Fintype F]
variable (p:aXj Γ) (y:I→Γ)
theorem iuW {q:I→ℝ} {a:Γ} {e:ℝ} (h:p.hit y q a e F):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a) ∧
    (∀s,p.run y v s≤ p.d s a) ∧ ∑i,q i*v i≤ e:=by
 obtain ⟨v,m,o,n,g⟩:=p.root y a
 obtain ⟨b,β,r,w,t⟩:=h
 refine ⟨v,m,o,n,?_⟩
 calc
  _ ≤ ∑i,(b + ∑l,p.d (y i) (β l))*v i:=by
   apply Finset.sum_le_sum
   intro i _
   rcases (m i).eq_or_lt with k|k
   ·simp[←k]
   have c:0<p.d a (y i):=by
    rw[p.sym,←o]
    exact lt_of_lt_of_le (mul_pos (p.self _) k) (Finset.single_le_sum
     (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (m j))
     (Finset.mem_univ _))
   exact mul_le_mul_of_nonneg_right (w i c) k.le
  _≤b + ∑l,p.d a (β l):=by
   simp only[add_mul,Finset.sum_add_distrib,Finset.sum_mul,←Finset.mul_sum]
   apply add_le_add (mul_le_of_le_one_right r g)
   rw[Finset.sum_comm]
   apply Finset.sum_le_sum
   intro l _
   simpa only [run,p.sym (β l)] using n (β l)
  _≤_:=t
theorem edv {q:I→ℝ} {β:F→Γ} (h:p.bBx y q β):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=1) ∧
    (∀s,p.run y v s≤1) ∧ ∑i,q i*v i≤(Fintype.card F:ℝ):=by
 obtain ⟨v,b,c,a⟩:=p.cR4 y
 refine ⟨v,b,c,a,le_trans (p.fP7 y h b a Finset.univ) ?_⟩
 suffices (∑l,p.around y Finset.univ (β l))≤∑_l:F,(1:ℝ) by simpa using this
 apply Finset.sum_le_sum
 intro i _
 unfold around
 split<;>norm_num
theorem bcC (q a:I→ℝ) (α:A→Γ) (u:ℝ) (b:A→ℝ) (e:0≤ u)
  (m:∀i,a i=u+∑j,p.d (y i) (α j))
  (o:∀j,p.hit y q (α j) (b j) F)
  (c:0< u → ∃β:F→Γ,p.bBx y q β):
  ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=a i) ∧
    (∀s,p.run y v s≤ u+∑j,p.d s (α j)) ∧ ∑i,q i*v i≤ u*(Fintype.card F:ℝ) + ∑j,b j:=by
 obtain ⟨w,x,t,C,B⟩: ∃w:I→ℝ,(∀i,0≤ w i)∧(∀i,p.run y w (y i)=u) ∧
    (∀s,p.run y w s≤ u) ∧ ∑i,q i*w i≤ u*(Fintype.card F:ℝ):=by
  rcases e.eq_or_lt with f|r
  ·exact ⟨fun _=>0,by simp,by simp[run,←f],by simp[run,←f],by simp[←f]⟩
  obtain ⟨β,n⟩:=c r
  obtain ⟨z,h,g,l,k⟩:=p.edv y n
  refine ⟨fun i=>z i*u,fun i=>mul_nonneg (h i) e,?_,?_,?_⟩
  ·intro i
   simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using
    congrArg (·*u) (g i)
  ·intro s
   simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using
    mul_le_mul_of_nonneg_right (l s) e
  ·simp only[←mul_assoc,←Finset.sum_mul]
   rw[mul_comm u]
   exact mul_le_mul_of_nonneg_right k e
 choose z h g l k using fun j=>p.iuW y (o j)
 refine ⟨fun i=>w i+∑j,z j i,
  fun i=>add_nonneg (x i) (Finset.sum_nonneg (fun j _=>h j i)),?_,?_,?_⟩
 ·intro i
  rw[m,←t i]
  unfold run
  simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw[Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>g j i
 ·intro s
  unfold run
  simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add (C s)
  rw[Finset.sum_comm]
  exact Finset.sum_le_sum fun j _=>l j s
 ·simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add B
  rw[Finset.sum_comm]
  exact Finset.sum_le_sum fun j _=>k j
end ProximityPrize.SubmissionBinaryLower.Gy.Push.aXj
end
end
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
section
open ubi
private theorem dy2 (P:BiPoly K):P.derivative.derivative=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro n
 rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
 rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
 ·rw[CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw[CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
private theorem dx2 (P:BiPoly K):KN (KN P)=0:=by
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
private theorem dxy (Q:BiPoly K):KN Q.derivative=(KN Q).derivative:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_derivative,coeff_derivative,coeff_dXBi,
  derivative_mul,←Nat.cast_succ,derivative_natCast,mul_zero,add_zero]
omit [CharP K 2] in
private theorem dxC (e:K[X]):KN (C e)=C e.derivative:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 by_cases a:k=0
 ·rw[a,coeff_dXBi,coeff_C_zero,coeff_C_zero]
 ·rw[coeff_dXBi,coeff_C_of_ne_zero a,derivative_zero,coeff_C_of_ne_zero a]
omit [CharP K 2] in
private theorem a2v:KN (0:BiPoly K)=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_zero,derivative_zero]
def quartic (a b c:K[X]):BiPoly K:=C a*X^4+C b*X^2+C c
def line (δ R:K[X]):BiPoly K:=C δ*X+C R
theorem fu4 (a b c:K[X]):
  (quartic a b c).derivative=0:=by
 have t (P:BiPoly K):derivative (P^2)=0:=by
  rw[derivative_sq,CharTwo.two_eq_zero (R:=K[X]),map_zero,zero_mul,zero_mul]
 rw[quartic,show (X^4:BiPoly K)=(X^2)^2 by ring,map_add,map_add,
   derivative_C_mul,derivative_C_mul,t,t,derivative_C,mul_zero,mul_zero,zero_add,zero_add]
omit [CharP K 2] in
theorem hzG (δ R:K[X]):
  (line δ R).derivative=C δ:=by
 rw[line,map_add,derivative_C_mul,derivative_X,derivative_C,mul_one,add_zero]
omit [CharP K 2] in
theorem ctP (a b c:K[X]):
  KN (quartic a b c)=quartic a.derivative b.derivative c.derivative:=by
 have d (n:ℕ):KN (X^n:BiPoly K)=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw[coeff_dXBi,coeff_X_pow,coeff_zero]
  split<;>simp
 simp only[quartic,aEX,ar0,dxC,d,mul_zero,add_zero]
end
end
end ProximityPrize.SubmissionBinaryLower.Gy
namespace ProximityPrize.SubmissionBinaryLower.Gy
section
open Polynomial ubi
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
def ayn (g:BiPoly K):BiPoly K:=
 ∑ j∈g.support,monomial j (hasseDeriv 2 (g.coeff j))
def D51 (h f A:BiPoly K):=h*KN A+f*A.derivative
def J51 (h f A:BiPoly K):=
 h^2*ayn A+h*f*KN A.derivative+f^2*hasseDeriv 2 A
def μ51 (h f:BiPoly K):=f*J51 h f h+h*J51 h f f
structure Plane51 (h f:BiPoly K):Prop where
 hy:h.derivative=0
 fx:KN f=0
 fy:f.derivative=KN h
structure anM (h f B g:BiPoly K):Prop extends Plane51 h f where
 hn:h≠0
 gn:g≠0
 bPr:h*g^2∣B.derivative+g^2*J51 h f h+h*(D51 h f g)^2
 db:D51 h f B=g^2*μ51 h f
 fit:B*(B.derivative+g^2*J51 h f h+h*(D51 h f g)^2) +
  h*g^2*(J51 h f B+KN h*g^2*μ51 h f)=0
namespace anM
theorem dx2 (P:BiPoly K):KN (KN P)=0:=by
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
theorem dxy (Q:BiPoly K):KN Q.derivative=(KN Q).derivative:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_derivative,coeff_derivative,coeff_dXBi,
  derivative_mul,←Nat.cast_succ,derivative_natCast,mul_zero,add_zero]
omit [CharP K 2] in
theorem a2v:KN (0:BiPoly K)=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw[coeff_dXBi,coeff_zero,derivative_zero]
omit [CharP K 2] in
lemma upm (g:BiPoly K) (j:ℕ):
  (ayn g).coeff j=hasseDeriv 2 (g.coeff j):=by
 unfold ayn
 rw[um8]
 by_cases b:j∈g.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro k _ hne;simp[hne]
  ·intro a;exact absurd b a
 ·have c:g.coeff j=0:=by simpa [mem_support_iff] using b
  rw[c,map_zero]
  apply Finset.sum_eq_zero
  intro k d
  have hne:k≠j:=fun h=> b (h ▸ d)
  simp[hne]
omit [CharP K 2] in
theorem hmul {R:Type} [CommRing R] (P Q:R[X]):
  hasseDeriv 2 (P*Q)=hasseDeriv 2 P*Q+P.derivative*Q.derivative+P*hasseDeriv 2 Q:=by
 rw[hasseDeriv_mul]
 have e:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[e]
 simp[hasseDeriv_zero,hasseDeriv_one]<;>ring
omit [CharP K 2] in
theorem dOa (P Q:BiPoly K):
  ayn (P*Q)=ayn P*Q+KN P*KN Q+P*ayn Q:=by
 apply Polynomial.ext;intro j
 simp only[upm,coeff_add,coeff_mul,coeff_dXBi,map_sum,hmul,Finset.sum_add_distrib]
omit [CharP K 2] in
theorem gzB (P Q:BiPoly K):
  ayn (P+Q)=ayn P+ayn Q:=by
 apply Polynomial.ext;intro j
 rw[upm,coeff_add,map_add,coeff_add,upm,upm]
omit [CharP K 2] in
theorem hcomm {R:Type} [CommRing R] (P:R[X]):
  (hasseDeriv 2 P).derivative=hasseDeriv 2 P.derivative:=by
 change (derivative.comp (hasseDeriv 2)) P=((hasseDeriv 2).comp derivative) P
 rw[←hasseDeriv_one,hasseDeriv_comp,hasseDeriv_comp]
 rfl
omit [CharP K 2] in
theorem gzA (P:BiPoly K):KN (ayn P)=ayn (KN P):=by
 apply Polynomial.ext;intro j
 rw[coeff_dXBi,upm,upm,coeff_dXBi,hcomm]
omit [CharP K 2] in
theorem c1u (P:BiPoly K):(ayn P).derivative=ayn P.derivative:=by
 apply Polynomial.ext;intro j
 rw[coeff_derivative,upm,upm,coeff_derivative,←Nat.cast_succ,mul_comm _ (↑j.succ:K[X]),mul_comm (P.coeff _) (↑j.succ:K[X]),←nsmul_eq_mul,←nsmul_eq_mul,map_nsmul]
omit [CharP K 2] in
theorem gzD (P:BiPoly K):KN (hasseDeriv 2 P)=hasseDeriv 2 (KN P):=by
 apply Polynomial.ext;intro j
 rw[coeff_dXBi,hasseDeriv_coeff,hasseDeriv_coeff,coeff_dXBi,
  derivative_mul,derivative_natCast,zero_mul,zero_add]
omit [CharP K 2] in
theorem jW8 (P:BiPoly K):ayn (hasseDeriv 2 P)=hasseDeriv 2 (ayn P):=by
 apply Polynomial.ext;intro j
 rw[upm,hasseDeriv_coeff,hasseDeriv_coeff,upm,←nsmul_eq_mul,←nsmul_eq_mul,map_nsmul]
omit [CharP K 2] in
theorem ezf:ayn (0:BiPoly K)=0:=by
 apply Polynomial.ext;intro j
 rw[upm,coeff_zero,map_zero]
theorem yy2 {R:Type} [CommRing R] [CharP R 2] (P:R[X]):
  hasseDeriv 2 (hasseDeriv 2 P)=0:=by
 change ((hasseDeriv 2).comp (hasseDeriv 2)) P=0
 rw[hasseDeriv_comp,LinearMap.smul_apply,nsmul_eq_mul,CharTwo.natCast_eq_mod,
  show Nat.choose (2+2) 2 % 2=0 by decide,Nat.cast_zero,zero_mul]
theorem xx2 (P:BiPoly K):ayn (ayn P)=0:=by
 apply Polynomial.ext;intro j
 rw[upm,upm,coeff_zero,yy2]
theorem brd (A:BiPoly K):KN (A^2)=0:=by
 rw[pow_two,ar0,mul_comm _ A]
 exact CharTwo.add_self_eq_zero _
theorem a1A (A:BiPoly K):(A^2).derivative=0:=by
 rw[pow_two,derivative_mul,mul_comm _ A]
 exact CharTwo.add_self_eq_zero _
theorem fk3 (A:BiPoly K):ayn (A^2)=(KN A)^2:=by
 rw[pow_two,dOa]
 linear_combination A*ayn A*CharTwo.two_eq_zero (R:=BiPoly K)
theorem fk4 (A:BiPoly K):hasseDeriv 2 (A^2)=A.derivative^2:=by
 rw[pow_two,hmul]
 linear_combination A*hasseDeriv 2 A*CharTwo.two_eq_zero (R:=BiPoly K)
omit [CharP K 2] in
theorem fjk (h f A B:BiPoly K):J51 h f (A+B)=J51 h f A+J51 h f B:=by
 unfold J51
 rw[gzB,map_add,aEX,map_add]
 ring
theorem jsq (h f A B:BiPoly K):J51 h f (A^2*B)=A^2*J51 h f B+(D51 h f A)^2*B:=by
 unfold J51 D51
 rw[dOa,brd,fk3,derivative_mul,a1A,zero_mul,zero_mul,zero_add,ar0,brd,
  hmul,fk4,a1A,CharTwo.add_sq]
 ring
theorem ePh (h f A B:BiPoly K):D51 h f (A+B)=D51 h f A+D51 h f B:=by
 unfold D51
 rw[aEX,map_add]
 ring
theorem dOn (h f A B:BiPoly K):D51 h f (A*B)=D51 h f A*B+A*D51 h f B:=by
 unfold D51
 rw[ar0,derivative_mul]
 ring
end anM
namespace Plane51
open anM
variable {h f:BiPoly K} (u:Plane51 h f)
include u
theorem D2 (A:BiPoly K):D51 h f (D51 h f A)=KN h*D51 h f A:=by
 unfold D51
 rw[aEX,ar0,ar0,dx2,u.fx,map_add,derivative_mul,derivative_mul,
  u.hy,u.fy,dy2,dxy]
 linear_combination h*f*(KN A).derivative*CharTwo.two_eq_zero (R:=BiPoly K)
theorem py:(J51 h f h).derivative=0:=by
 unfold J51
 rw[u.hy,a2v,mul_zero,add_zero,map_add,derivative_mul,derivative_mul,
  a1A,a1A,c1u,hcomm,u.hy,ezf,map_zero]
 ring
theorem qy:(J51 h f f).derivative=KN (J51 h f h):=by
 unfold J51
 rw[u.hy,a2v,u.fy,dx2,mul_zero,add_zero,add_zero,
  map_add,derivative_mul,derivative_mul,a1A,a1A,c1u,hcomm,u.fy,
  aEX,ar0,ar0,brd,brd,gzA,gzD]
 ring
theorem muy:(μ51 h f).derivative=KN h*J51 h f h+h*KN (J51 h f h):=by
 unfold μ51
 rw[map_add,derivative_mul,derivative_mul,u.fy,u.hy,u.py,u.qy]
 ring
theorem jjp:J51 h f (J51 h f h)=(KN h)^2*J51 h f h:=by
 have a:J51 h f h=h^2*ayn h+f^2*hasseDeriv 2 h:=by
  unfold J51
  rw[u.hy,a2v,mul_zero,add_zero]
 have x:J51 h f (ayn h)= f^2*hasseDeriv 2 (ayn h):=by
  unfold J51
  rw[xx2,c1u,u.hy,ezf,a2v]
  ring
 have y:J51 h f (hasseDeriv 2 h)= h^2*hasseDeriv 2 (ayn h):=by
  unfold J51
  rw[yy2,hcomm,u.hy,map_zero,a2v,jW8]
  ring
 rw[a,fjk,jsq,jsq,x,y]
 unfold D51
 rw[u.hy,u.fy,u.fx]
 linear_combination h^2*f^2*hasseDeriv 2 (ayn h)*CharTwo.two_eq_zero (R:=BiPoly K)
theorem jy (A:BiPoly K):
  (J51 h f A).derivative=J51 h f A.derivative+h*KN h*KN A.derivative:=by
 unfold J51
 rw[map_add,map_add,derivative_mul,derivative_mul,derivative_mul,derivative_mul,
  a1A,a1A,c1u,hcomm,u.hy,u.fy,←dxy,dy2,a2v]
 ring
end Plane51
namespace anM
variable {h f B g:BiPoly K}
variable (u:anM h f B g)
include u
omit u in
theorem uux (b: ∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (A:BiPoly K) (g:A.derivative=0) (f:KN A=0): ∃ U,A=U^2:=by
 have c: ∀ n:ℕ,∃ U:BiPoly K,monomial n (A.coeff n)=U^2:=by
  intro n
  by_cases l:n%2=0
  ·have h:=congrArg (·.coeff n) f
   rw[coeff_dXBi,coeff_zero] at h
   obtain ⟨z,e⟩:=b _ h
   exact ⟨monomial (n/2) z,by rw[pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,e,pow_two]⟩
  ·have h:=congrArg (·.coeff (n-1)) g
   rw[coeff_derivative,←Nat.cast_succ,show Nat.succ (n-1)=n by omega,CharTwo.natCast_eq_mod,
    show n%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show n-1+1=n by omega] at h
   exact ⟨0,by rw[h,map_zero,zero_pow (by decide:(2:ℕ)≠0)]⟩
 have d: ∀ s:Finset ℕ,∃ U:BiPoly K,(∑ n∈s,monomial n (A.coeff n))=U^2:=by
  intro s
  induction s using Finset.induction_on with
  | empty=> exact ⟨0,by simp⟩
  | @insert n s hn ih=>
   obtain ⟨u,j⟩:=c n
   obtain ⟨v,k⟩:=ih
   exact ⟨u+v,by rw[Finset.sum_insert hn,j,k,CharTwo.add_sq]⟩
 simpa only [←as_sum_support] using d A.support
omit u in
theorem jTT {A B:BiPoly K} (a:A^2=B^2):A=B:=by
 have t:A+B=0:=by
  apply (pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
  rw[CharTwo.add_sq,a,CharTwo.add_self_eq_zero]
 linear_combination t-B*CharTwo.two_eq_zero (R:=BiPoly K)
end anM
end
end
section
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
section
def eKT (a b c δ R:K[X]):=a*R^4+b*R^2*δ^2+c*δ^4
structure Witness (N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]):Prop where
 b2E:cUR N a b c δ p q r s
 c4:a+N*(w4+a.derivative)=δ*p
 c3:N*w3=R*p+δ*q
 c2:b+N*(w2+b.derivative)=R*q+δ*r
 c1:N*w1=R*r+δ*s
 c0:c+N*(w0+c.derivative)=R*s
end
section
structure Raw (N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]) (μ:K):Prop where
 b2E:cUR N a b c δ p q r s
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
structure bQ1 (N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]) (μ:K):Prop where
 b2E:cUR N a b c δ p q r s
 c4:C μ*a+N*(w4+a.derivative)=δ*p
 c3:N*w3=R*p+δ*q
 c2:C μ*b+N*(w2+b.derivative)=R*q+δ*r
 c1:N*w1=R*r+δ*s
 c0:C μ*c+N*(w0+c.derivative)=R*s
namespace bQ1
variable {N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]} {μ:K}
variable (d:bQ1 N a b c δ R w4 w3 w2 w1 w0 p q r s μ)
end bQ1
end
namespace bQ1
end bQ1
end
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end UnitBlockDarbouxEven51

section UnitBlockDarbouxRank51
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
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
section
omit [CharP K 2] in
theorem sep {c:Finset E} {A:BiPoly K} (EV:A.natDegree< c.card)
  (a:∀ y∈c,eval₂RingHom φ y A=0):A=0:=by
 by_contra n
 have f:A.map φ≠0:=by
  intro e
  exact n ((Polynomial.map_injective φ (IsFractionRing.injective K[X] E)) (by simpa using e))
 have b:c⊆(A.map φ).roots.toFinset:=by
  intro y d
  rw[Multiset.mem_toFinset,mem_roots f]
  change (A.map φ).eval y=0
  rw[←eval₂_eq_eval_map]
  exact a y d
 exact EV.not_ge ((Finset.card_le_card b).trans
  ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)))
include N in
theorem iter (y:E):d.d1 (d.d1 y)=0∧d.d2 (d.d2 y)=0 ∧
  d.d1 (d.d2 y)=d.d2 (d.d1 y):=by
 obtain ⟨p,q,j,h⟩:=IsFractionRing.div_surjective K[X] y
 have k:φ q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr
  (nonZeroDivisors.ne_zero j)
 have e:(φ q)^4*y=φ (q^3*p):=by
  rw[←h,map_mul,map_pow]
  field_simp
 have a:∀ x:E,d.d1 ((φ q)^4*x)=(φ q)^4*d.d1 x:=by
  intro x; rw[d.m1,(d.awO _).1,zero_mul,add_zero]
 have b:∀ x:E,d.d2 ((φ q)^4*x)=(φ q)^4*d.d2 x:=by
  intro x; rw[d.m2,(d.awO _).1,(d.awO _).2.1,zero_mul,zero_mul,add_zero,add_zero]
 have g (P:K[X]):P.derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with f|f
  ·rw[CharTwo.natCast_eq_mod (n+1),f,Nat.cast_zero,mul_zero]
  ·rw[CharTwo.natCast_eq_mod (n+1+1),f,Nat.cast_zero,mul_zero,zero_mul]
 have c {x y:E}:(φ q)^4*x=(φ q)^4*y → x=y:=mul_left_cancel₀ (pow_ne_zero 4 k)
 refine ⟨c ?_,c ?_,c ?_⟩
 ·rw[←a,←a,e,N.map1,N.map1,hasseDeriv_one,g,map_zero,mul_zero]
 ·rw[←b,←b,e,N.map2,N.map2,yy2,map_zero,mul_zero]
 ·rw[←a,←b,e,N.map2,N.map1,←b,←a,e,N.map1,N.map2,hasseDeriv_one,hcomm]
omit [CharP K 2] in
theorem dxC (a:K[X]):KN (C a)=C a.derivative:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_dXBi,coeff_C,coeff_C]
 split<;>simp
omit [CharP K 2] in
theorem xxC (a:K[X]):ayn (C a)=C (hasseDeriv 2 a):=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[upm,coeff_C,coeff_C]
 split<;>simp
omit [CharP K 2] in
theorem dxX:KN (X:BiPoly K)=0:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_dXBi,coeff_X,coeff_zero]
 split<;>simp
omit [CharP K 2] in
theorem xxX:ayn (X:BiPoly K)=0:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[upm,coeff_X,coeff_zero]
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
  d.d1 (V A)=V (KN A)+d.d1 y*V A.derivative ∧
  d.d2 (V A)=V (ayn A)+d.d1 y *V (KN A.derivative)+
   d.d1 y ^2*V (hasseDeriv 2 A)+d.d2 y*V A.derivative:=by
 dsimp only
 induction A using Polynomial.induction_on with
 | C a =>
  simp only[dxC,xxC,evC,derivative_C,a2v,hasseDeriv_C _ _ (by decide:0<2),
   N.map1,N.map2,hasseDeriv_one,map_zero,mul_zero,add_zero,and_self]
 | add p q hp hq =>
  simp only[aEX,map_add,gzB,hp.1,hp.2,hq.1,hq.2]
  constructor<;>ring
 | monomial n a h =>
  rw[pow_succ,←mul_assoc]
  generalize hb:C a*X^n=P at h ⊢
  simp only[ar0,derivative_mul,aEX,dOa,hmul,dxX,xxX,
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
theorem evZ (c:h.derivative=0) (g:f.derivative=KN h)
  (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
  let Z:=V(y) h ^3*d.d2 y
  V(y) h*d.d1 Z=V(y) (μ51 h f) ∧
  V(y) h ^3*d.d2 Z=V(y) (J51 h f h)*Z+V(y) h*V(y) (KN h)*V(y) (μ51 h f):=by
 dsimp only
 have a:=(chain N y h).1
 rw[c,map_zero,mul_zero,add_zero] at a
 have b:=evJ N y dy h
 have e:=evJ N y dy f
 rw[c,map_zero,mul_zero,add_zero] at b
 obtain ⟨l,k,j⟩:=iter N y
 rw[g,←a,dy,d.m2,l,mul_zero,add_zero] at e
 have z:V(y) h*d.d1 (V(y) h ^3*d.d2 y)=V(y) (μ51 h f):=by
  unfold μ51
  rw[map_add (V(y)),map_mul (V(y)),map_mul (V(y)),dy,b,d.m1,d.cu1,j]
  linear_combination -V(y) h*e+
   (V(y) h^3*d.d1 (V(y) h)*d.d2 y-V(y) h^3*d.d1 y*d.d2 (V(y) h))*
   CharTwo.two_eq_zero (R:=E)
 refine ⟨z,?_⟩
 rw[←z,b,←a,d.m2,d.cu2,d.m1,d.cu1,k,mul_zero,zero_add]
 ring
def f9s (h f B g:BiPoly K) :=
  B*(B.derivative+g^2*J51 h f h+h*(D51 h f g)^2) +
  h*g^2*(J51 h f B+KN h*g^2*μ51 h f)
end
section
variable {h f A B g:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
def bI1 (h f A B:BiPoly K) :=
 A*D51 h f B-B*D51 h f A-A^2*μ51 h f
def cBS (h f A B:BiPoly K) :=
 A^2*KN h*μ51 h f+A*D51 h f A*μ51 h f+B*J51 h f A-A*J51 h f B
def bHO (h f A B:BiPoly K) :=
 B^2*A.derivative-A*(B*B.derivative-A*B*J51 h f h-h*cBS h f A B)
include N in
theorem evL (g:h.derivative=0) (e:f.derivative=KN h)
  (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (a:V(y) B=V(y) A*(V(y) h ^3*d.d2 y)) :
  V(y) (bI1 h f A B)=0∧V(y) (bHO h f A B)=0:=by
 obtain ⟨b,c⟩:=evZ N g e y dy
 constructor
 ·unfold bI1
  simp only[map_sub,map_mul,map_pow,evD N y dy B,evD N y dy A,a,←b,d.m1]
  ring
 ·have j:=evJ N y dy B
  have k:=evJ N y dy A
  rw[a,d.m2] at j
  unfold bHO cBS
  simp only[map_add,map_sub,map_mul,map_pow,evD N y dy A,a,←b]
  rw[←b] at c
  linear_combination
   -V(y) A^2*V(y) h*j +
   V(y) A^2*V(y) h*(V(y) h ^3*d.d2 y)*k -
   V(y) A^3*c
omit [CharP K 2] in
theorem dy0 {R:Type} [CommRing R] [IsDomain R] (P:R[X]) (h:P∣P.derivative) :
  P.derivative=0:=by
 by_contra n
 apply (degree_derivative_lt (p:=P) (by intro a;rw[a,derivative_zero] at n;exact n rfl)).not_ge
 exact degree_le_of_dvd h n
omit [CharP K 2] in
theorem dx0 (A:BiPoly K) (h:A∣KN A):KN A=0:=by
 by_contra n
 obtain ⟨Q,b⟩:=h
 have u:=mul_ne_zero_iff.mp (b ▸ n:A*Q≠0)
 have c:(KN A).natDegree≤A.natDegree:=by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i e
  rw[coeff_dXBi,coeff_eq_zero_of_natDegree_lt e,derivative_zero]
 rw[b,natDegree_mul u.1 u.2] at c
 have d:=eq_C_of_natDegree_eq_zero (p:=Q) (by omega)
 rw[d] at b
 have a:∀j:ℕ,(A.coeff j)∣(A.coeff j).derivative:=by
  intro j
  exact ⟨Q.coeff 0,by rw[←coeff_dXBi,b,coeff_mul_C]⟩
 apply n
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_zero,coeff_dXBi,dy0 _ (a i)]
omit [CharP K 2] in
theorem iVQ (j:h≠0) (g:A≠0) (e:IsRelPrime A B)
  (a:bI1 h f A B=0) (b:bHO h f A B=0) :
  A.derivative=0∧KN A=0:=by
 unfold bHO at b
 have r:IsRelPrime A (B^2):=e.pow_right
 have c:=dy0 A (r.dvd_of_dvd_mul_left (z:=A.derivative)
  ⟨_,sub_eq_zero.mp b⟩)
 rw[c,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at b
 have d:=b.resolve_left g
 refine ⟨c,dx0 A (r.dvd_of_dvd_mul_left (z:=KN A) ?_)⟩
 refine ⟨B*KN B+f*cBS h f A B-A*B*J51 h f f,?_⟩
 apply mul_left_cancel₀ j
 unfold bI1 at a
 unfold D51 μ51 at a
 rw[c,mul_zero,add_zero] at a
 linear_combination -B*a+A*f*d
end
section
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
section
theorem aOn (b:h≠0) (v:h.derivative=0)
  (l:h*Γ=R^2) (s:h∣f*Γ) (r:h*D51 h f R=R^2):h∣Γ:=by
 obtain ⟨P,Q,c,w,d,a⟩:=UniqueFactorizationMonoid.exists_reduced_factors' R h b
 replace a:h=Q*c:=a.symm.trans (mul_comm _ _)
 replace d:R=P*c:=d.symm.trans (mul_comm _ _)
 have m:c≠0:=by intro n;rw[a,n,mul_zero] at b;exact b rfl
 have A:Q∣h:=⟨c,a⟩
 have j:R*Q=h*P:=by rw[d,a];ring
 have k:IsRelPrime Q (P^2):=w.symm.pow_right
 have z:Q∣f:=by
  obtain ⟨t,g⟩:=s
  apply k.dvd_of_dvd_mul_right
  refine ⟨Q*t,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 m)
  calc
   _=f*R^2:=by rw[d];ring
   _=h*(f*Γ):=by rw[←l];ring
   _=_:=by rw[g,a];ring
 have x:Q∣D51 h f Q:=dvd_add (dvd_mul_of_dvd_left A _) (dvd_mul_of_dvd_left z _)
 have o:P^2+P*D51 h f Q=Q*(KN h*P+D51 h f P):=by
  have e:=congrArg (D51 h f) j
  rw[dOn,dOn,show D51 h f h=h*KN h by unfold D51;rw[v,mul_zero,add_zero]] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 b)
  calc
   _=(h*P)^2+h*(h*P)*D51 h f Q:=by ring
   _=h*Q*(D51 h f R*Q+R*D51 h f Q):=by
    rw[←j]
    linear_combination -Q^2*r
   _=_:=by rw[e];ring
 have q:Q∣P^2:=by
  rw[←add_sub_cancel_right (P^2) (P*D51 h f Q)]
  exact dvd_sub ⟨_,o⟩ (dvd_mul_of_dvd_right x P)
 have B:=k (dvd_refl Q) q
 obtain ⟨t,g⟩:=(B.dvd:Q∣P)
 have u:R=h*t:=by rw[d,g,a];ring
 exact ⟨t^2,mul_left_cancel₀ b (by rw[l,u];ring)⟩
omit [CharP K 2] in
theorem iw8 (b:h≠0) (d:IsRelPrime A B) (p:BiPoly K)
  (j:h∣p*A) (k:h∣p*B):h∣p:=by
 obtain ⟨P,Q,c,f,g,a⟩:=UniqueFactorizationMonoid.exists_reduced_factors' p h b
 have e:c≠0:=by intro n;rw[←a,n,zero_mul] at b;exact b rfl
 rw[←g,←a,mul_assoc] at j k
 have u:=d (f.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left e).mp j))
  (f.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left e).mp k))
 rw[←g,←a]
 exact mul_dvd_mul_left _ u.dvd
structure Pre (h f B g:BiPoly K):Prop extends Plane51 h f where
 hn:h≠0
 gn:g≠0
 rel:IsRelPrime B (g^2)
 db:D51 h f B=g^2*μ51 h f
 fit:f9s h f B g=0
namespace Pre
variable (u:Pre h f B g)
include u
theorem gamma :
  ∃ Γ:BiPoly K,
   B.derivative+g^2*J51 h f h+h*(D51 h f g)^2=g^2*Γ ∧
   Γ.derivative=0∧KN (h*Γ)=0∧h∣f*Γ ∧
   h*J51 h f B=Γ*B+h*KN h*g^2*μ51 h f:=by
 have b:B*(B.derivative+g^2*J51 h f h+h*(D51 h f g)^2) =
   h*g^2*(J51 h f B+KN h*g^2*μ51 h f):=CharTwo.add_eq_zero.mp u.fit
 obtain ⟨Γ,a⟩:=u.rel.symm.dvd_of_dvd_mul_left (y:=B)
  (z:=B.derivative+g^2*J51 h f h+h*(D51 h f g)^2)
  (by rw[b]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
 have c:=pow_ne_zero 2 u.gn
 rw[a,mul_left_comm B,mul_comm h (g^2),mul_assoc] at b
 have d:=mul_left_cancel₀ c b
 refine ⟨Γ,a,?_,?_,?_,?_⟩
 ·have t:=congrArg derivative a
  simp only[map_add,dy2,derivative_mul,a1A,u.hy,u.toPlane51.py,mul_zero,zero_mul,add_zero,zero_add] at t
  exact (mul_eq_zero.mp t.symm).resolve_left c
 ·have t:=congrArg KN a
  simp only[aEX,ar0,brd,mul_zero,zero_mul,add_zero,zero_add] at t
  have x:=congrArg derivative u.db
  unfold D51 at x
  rw[map_add,derivative_mul,derivative_mul,u.hy,u.fy,dy2,←dxy,
   derivative_mul,a1A,u.toPlane51.muy] at x
  apply mul_left_cancel₀ c
  rw[ar0]
  linear_combination -h*t+x-KN h*a+
   (h*KN h*(D51 h f g)^2+g^2*KN h*J51 h f h+
    h*g^2*KN (J51 h f h))*CharTwo.two_eq_zero (R:=BiPoly K)
 ·apply iw8 u.hn u.rel
  ·refine ⟨f*(J51 h f B+KN h*g^2*μ51 h f),?_⟩
   linear_combination f*d
  ·refine ⟨KN B+g^2*J51 h f f+f*(D51 h f g)^2,?_⟩
   have e:=u.db
   unfold D51 μ51 at e
   linear_combination -f*a+e+
    (f*g^2*J51 h f h-h*KN B)*CharTwo.two_eq_zero (R:=BiPoly K)
 ·linear_combination -d-(h*KN h*g^2*μ51 h f)*CharTwo.two_eq_zero (R:=BiPoly K)
omit [CharP K 2] in
theorem k2k (L:BiPoly K) (a:L.derivative=0) :
  J51 h f (h*L)=h*J51 h f L+L*J51 h f h+h^2*KN h*KN L:=by
 unfold J51
 simp only[dOa,hmul,derivative_mul,u.hy,a,zero_mul,mul_zero,
  add_zero,a2v]
 ring
theorem residual
  (c:B.derivative+g^2*J51 h f h+h*(D51 h f g)^2=g^2*Γ)
  (a:Γ.derivative=0)
  (j:h*J51 h f B=Γ*B+h*KN h*g^2*μ51 h f) :
  J51 h f (h*(B.derivative+g^2*J51 h f h))=Γ*(B.derivative+g^2*J51 h f h):=by
 have b:(KN h).derivative=0:=by rw[←dxy,u.hy,a2v]
 have e:=congrArg derivative j
 simp only[u.toPlane51.jy,map_add,derivative_mul,b,u.hy,a1A,u.toPlane51.muy,
  a,zero_mul,mul_zero,zero_add,add_zero] at e
 have d:(B.derivative+g^2*J51 h f h).derivative=0:=by
  rw[map_add,dy2,derivative_mul,a1A,u.toPlane51.py,zero_mul,mul_zero,add_zero,add_zero]
 rw[u.k2k _ d,fjk,jsq,u.toPlane51.jjp,aEX,ar0,brd,zero_mul,zero_add]
 linear_combination e+J51 h f h*c+
  (h*(KN h)^2*g^2*J51 h f h+h^2*KN h*g^2*KN (J51 h f h))*
   CharTwo.two_eq_zero (R:=BiPoly K)
theorem dr
  (b:B.derivative+g^2*J51 h f h+h*(D51 h f g)^2=g^2*Γ)
  (l:Γ.derivative=0)
  (j:h*J51 h f B=Γ*B+h*KN h*g^2*μ51 h f)
  (e:h*Γ=R^2):h*D51 h f R=R^2:=by
 let L:=B.derivative+g^2*J51 h f h
 let V:=h*D51 h f g+g*R
 have d:h*L=V^2:=by
  unfold L V
  rw[CharTwo.add_sq,mul_pow,mul_pow,←e]
  linear_combination h*b-h^2*(D51 h f g)^2*CharTwo.two_eq_zero (R:=BiPoly K)
 have k:(D51 h f V)^2=Γ*L:=by
  have c:J51 h f (h*L)=Γ*L:=u.residual b l j
  rw[d,show J51 h f (V^2)=(D51 h f V)^2 by
    unfold J51 D51;rw[fk3,a1A,a2v,mul_zero,add_zero,fk4,CharTwo.add_sq,mul_pow,mul_pow]] at c
  exact c
 have a:h*D51 h f V=R*V:=by
  apply jTT
  rw[mul_pow,mul_pow,k,←d,←e];ring
 unfold V at a
 rw[ePh,dOn,dOn,u.toPlane51.D2,
  show D51 h f h=h*KN h by unfold D51;rw[u.hy,mul_zero,add_zero]] at a
 apply mul_left_cancel₀ u.gn
 linear_combination a-h^2*KN h*D51 h f g*CharTwo.two_eq_zero (R:=BiPoly K)
theorem bPr (b:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2):anM h f B g:=by
 obtain ⟨Γ,d,c,l,k,j⟩:=u.gamma
 have y:(h*Γ).derivative=0:=by rw[derivative_mul,u.hy,c,zero_mul,mul_zero,add_zero]
 obtain ⟨R,e⟩:=uux b _ y l
 obtain ⟨T,m⟩:=aOn u.hn u.hy e k (u.dr d c j e)
 refine ⟨u.toPlane51,u.hn,u.gn,⟨T,?_⟩,u.db,u.fit⟩
 rw[d,m];ring
end Pre
end
section
theorem dtq (p:Plane51 h f) (l:h≠0) (c:g≠0) (e:IsRelPrime B (g^2))
  (b:bI1 h f (g^2) B=0) (d:bHO h f (g^2) B=0) :
  Pre h f B g:=by
 have j:D51 h f (g^2)=0:=by unfold D51;rw[brd,a1A,mul_zero,mul_zero,add_zero]
 have k:J51 h f (g^2)=(D51 h f g)^2:=by
  unfold J51 D51
  rw[fk3,a1A,a2v,mul_zero,add_zero,fk4,CharTwo.add_sq,mul_pow,mul_pow]
 refine ⟨p,l,c,e,?_,?_⟩
 ·unfold bI1 at b
  rw[j,mul_zero,sub_zero] at b
  apply mul_left_cancel₀ (pow_ne_zero 2 c)
  linear_combination b
 ·unfold bHO cBS at d
  rw[a1A,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero,j,k] at d
  have a:=d.resolve_left (pow_ne_zero 2 c)
  unfold f9s
  linear_combination a+
   (g^2*B*J51 h f h+h*g^4*KN h*μ51 h f+h*B*(D51 h f g)^2)*
   CharTwo.two_eq_zero (R:=BiPoly K)
theorem aij (p:Plane51 h f) (k:h≠0) (d:A≠0) (c:IsRelPrime A B)
  (b:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (e:bI1 h f A B=0) (j:bHO h f A B=0) :
  ∃ g:BiPoly K,A=g^2∧anM h f B g:=by
 obtain ⟨m,l⟩:=iVQ k d c e j
 obtain ⟨g,rfl⟩:=uux b A m l
 have o:g≠0:=fun n=>d (by rw[n,zero_pow (by decide:(2:ℕ)≠0)])
 exact ⟨g,rfl,(dtq p k o c.symm e j).bPr b⟩
omit [CharP K 2] in
theorem bBz (A: BiPoly K):(KN A).natDegree≤A.natDegree:=by
 refine natDegree_le_iff_coeff_eq_zero.mpr ?_
 intro i a
 rw[coeff_dXBi,coeff_eq_zero_of_natDegree_lt a,derivative_zero]
omit [CharP K 2] in
theorem eKv (A: BiPoly K):(ayn A).natDegree≤A.natDegree:=by
 refine natDegree_le_iff_coeff_eq_zero.mpr ?_
 intro i a
 rw[upm,coeff_eq_zero_of_natDegree_lt a,map_zero]
section
omit [CharP K 2]
variable {m n:ℕ} (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
include hm fm
theorem eVr (A: BiPoly K):(D51 h f A).natDegree ≤ m+A.natDegree:=by
 refine (natDegree_add_le _ _).trans (max_le
  (natDegree_mul_le.trans (Nat.add_le_add hm (bBz _)))
  (natDegree_mul_le.trans (Nat.add_le_add fm ?_)))
 exact (natDegree_derivative_le A).trans (Nat.sub_le _ _)
theorem bDc (A: BiPoly K):(J51 h f A).natDegree≤2*m+A.natDegree:=by
 have b:(h^2).natDegree≤2*m:=by rw[natDegree_pow];omega
 have a:(f^2).natDegree≤2*m:=by rw[natDegree_pow];omega
 have mp:(h*f).natDegree≤2*m:=natDegree_mul_le.trans (by omega)
 refine (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le
   (natDegree_mul_le.trans (Nat.add_le_add b (eKv _)))
   (natDegree_mul_le.trans (Nat.add_le_add mp ?_))))
  (natDegree_mul_le.trans (Nat.add_le_add a ?_)))
 ·exact (bBz _).trans ((natDegree_derivative_le A).trans (Nat.sub_le _ _))
 ·exact (natDegree_hasseDeriv_le A 2).trans (Nat.sub_le _ _)
theorem degμ:(μ51 h f).natDegree≤4*m:=by
 have a:=bDc hm fm h
 have b:=bDc hm fm f
 refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
  (natDegree_mul_le.trans ?_))<;>omega
theorem kjT (a:A.natDegree≤ n) (b:B.natDegree≤ n) :
  (bI1 h f A B).natDegree≤2*n+4*m ∧
  (bHO h f A B).natDegree≤3*n+6*m:=by
 have g:=(eVr hm fm A).trans (Nat.add_le_add_left a _)
 have l:=(eVr hm fm B).trans (Nat.add_le_add_left b _)
 have o:=(bDc hm fm A).trans (Nat.add_le_add_left a _)
 have q:=(bDc hm fm B).trans (Nat.add_le_add_left b _)
 have μ:=degμ hm fm
 have d:=(bBz h).trans hm
 have j:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans a)
 have c:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans b)
 have e:(A^2).natDegree≤2*n:=by rw[natDegree_pow];omega
 have k:(B^2).natDegree≤2*n:=by rw[natDegree_pow];omega
 have t:(cBS h f A B).natDegree≤2*n+5*m:=by
  refine (natDegree_sub_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le
     ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add e d)) μ)).trans ?_)
     ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add a g)) μ)).trans ?_)))
    ((natDegree_mul_le.trans (Nat.add_le_add b o)).trans ?_)))
   ((natDegree_mul_le.trans (Nat.add_le_add a q)).trans ?_))<;>omega
 constructor
 ·refine (natDegree_sub_le _ _).trans (max_le
   ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_mul_le.trans (Nat.add_le_add a l)).trans ?_)
    ((natDegree_mul_le.trans (Nat.add_le_add b g)).trans ?_)))
   ((natDegree_mul_le.trans (Nat.add_le_add e μ)).trans ?_))<;>omega
 ·have s:(B*B.derivative-A*B*J51 h f h-h*cBS h f A B).natDegree≤2*n+6*m:=by
   refine (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le
     ((natDegree_mul_le.trans (Nat.add_le_add b c)).trans ?_)
     ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add a b))
      (bDc hm fm h))).trans ?_)))
    ((natDegree_mul_le.trans (Nat.add_le_add hm t)).trans ?_))<;>omega
  refine (natDegree_sub_le _ _).trans (max_le
   ((natDegree_mul_le.trans (Nat.add_le_add k j)).trans ?_)
   ((natDegree_mul_le.trans (Nat.add_le_add a s)).trans ?_))<;>omega
end
end
section
include N in
theorem izU {m n:ℕ} (p:Plane51 h f) (T:h≠0)
  (l:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (S:h.natDegree≤ m) (R:f.natDegree≤ m)
  (C F:BiPoly K) (H:C≠0)
  (Q:C.natDegree≤ n) (W:F.natDegree≤ n)
  (s:Finset E) (L:4*n+15*m< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (r:∀y∈s,V(y) F=V(y) C*d.d2 y) :
  ∃ B g c:BiPoly K,
   C=c*g^2∧h^3*F=c*B∧IsRelPrime B (g^2)∧anM h f B g:=by
 obtain ⟨B,A,c,k,w,o⟩:=UniqueFactorizationMonoid.exists_reduced_factors' (h^3*F) C H
 have b:=mul_ne_zero_iff.mp (o.symm ▸ H:c*A≠0)
 rw[←o,natDegree_mul b.1 b.2] at Q
 have O:A.natDegree≤ n+3*m:=by omega
 have P:B.natDegree≤ n+3*m:=by
  by_cases G:B=0
  ·simp[G]
  have q:=natDegree_mul_le (p:=h^3) (q:=F)
  rw[←w,natDegree_mul b.1 G,natDegree_pow] at q
  omega
 obtain ⟨U,hl⟩:=kjT S R O P
 have u:(c*bI1 h f A B).natDegree< s.card:=by
  exact lt_of_le_of_lt natDegree_mul_le (by omega)
 have x:(c*bHO h f A B).natDegree< s.card:=by
  exact lt_of_le_of_lt natDegree_mul_le (by omega)
 have J (y:E) (e:y∈s) :
   V(y) (c*bI1 h f A B)=0∧V(y) (c*bHO h f A B)=0:=by
  rw[map_mul,map_mul]
  by_cases I:V(y) c=0
  ·rw[I,zero_mul,zero_mul];trivial
  have M:V(y) B=V(y) A*(V(y) h^3*d.d2 y):=by
   apply mul_left_cancel₀ I
   rw[←map_mul,w,map_mul,map_pow,r y e,←o,map_mul];ring
  obtain ⟨i,j⟩:=evL N p.hy p.fy y (dy y e) M
  rw[i,j,mul_zero];trivial
 have v:=(mul_eq_zero.mp (sep u (fun y e => (J y e).1))).resolve_left b.1
 have D:=(mul_eq_zero.mp (sep x (fun y e => (J y e).2))).resolve_left b.1
 obtain ⟨g,rfl,t⟩:=aij p T b.2 k.symm l v D
 exact ⟨B,g,c,o.symm,w.symm,k,t⟩
end
section
def Z (h:BiPoly K) (d:Om E) (y:E):=V(y) h^3*d.d2 y
def aPB (A B:BiPoly K):=A*KN B-B*KN A
def aIZ (A B:BiPoly K):=A*B.derivative-B*A.derivative
def ey6 (h f A B:BiPoly K):=h*(B*J51 h f A-A*J51 h f B+A^2*μ51 h f^2)
include N in
theorem iqv (p:Plane51 h f) (y:E)
  (dy:V(y) f=V(y) h*d.d1 y) (c:V(y) B=V(y) A*Z h d y^2) :
  V(y) (h*aPB A B+f*aIZ A B)=0 ∧
  V(y) (ey6 h f A B)=V(y) (aIZ A B)*Z h d y:=by
 have g:V(y) h*d.d1 (Z h d y)=V(y) (μ51 h f):=(evZ N p.hy p.fy y dy).1
 constructor
 ·have e:h*aPB A B+f*aIZ A B=A*D51 h f B-B*D51 h f A:=by
   unfold aPB aIZ D51;ring
  rw[e,map_sub,map_mul,map_mul,evD N y dy B,evD N y dy A,c,d.m1,d.sq1,mul_zero,zero_add]
  ring
 ·have b:=evJ N y dy B
  have a:=evJ N y dy A
  rw[c,d.m2,d.sq1,d.sq2,mul_zero,add_zero] at b
  unfold ey6 aIZ
  simp only[map_add,map_sub,map_mul,map_pow,c,←g]
  change V(y) (J51 h f B)+V(y) h ^2*d.d2 y*V(y) B.derivative=_ at b
  unfold Z at b ⊢
  linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^2*a
omit [CharP K 2] in
theorem fS7 (d:A≠0) (a:IsRelPrime A B)
  (c:aIZ A B=0) (b:aPB A B=0) :
  A.derivative=0∧KN A=0∧B.derivative=0∧KN B=0:=by
 unfold aPB at b
 unfold aIZ at c
 have y:=dy0 A (a.dvd_of_dvd_mul_left (z:=A.derivative)
  ⟨_,(sub_eq_zero.mp c).symm⟩)
 have x:=dx0 A (a.dvd_of_dvd_mul_left (z:=KN A)
  ⟨_,(sub_eq_zero.mp b).symm⟩)
 rw[x,mul_zero,sub_zero] at b
 rw[y,mul_zero,sub_zero] at c
 exact ⟨y,x,(mul_eq_zero.mp c).resolve_left d,(mul_eq_zero.mp b).resolve_left d⟩
omit [CharP K 2] in
theorem remove (c A B:BiPoly K) (d:c≠0)
  (b:aIZ (c*A) (c*B)=0) (a:aPB (c*A) (c*B)=0) :
  aIZ A B=0∧aPB A B=0:=by
 unfold aPB at a ⊢
 unfold aIZ at b ⊢
 rw[derivative_mul,derivative_mul] at b
 rw[ar0,ar0] at a
 constructor<;>apply mul_left_cancel₀ (pow_ne_zero 2 d)
 ·linear_combination b
 ·linear_combination a
theorem iFX {n:ℕ} (o:A≠0)
  (t:A.natDegree≤ n) (D:B.natDegree≤ n)
  (f:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (x:aIZ A B=0) (w:aPB A B=0) (s:Finset E)
  (j:∀y∈s,V(y) B=V(y) A*Z h d y^2) :
  ∃ C F:BiPoly K,C≠0∧C.natDegree≤ n∧F.natDegree≤ n ∧
    ∀y∈s,V(y) F=V(y) C*Z h d y:=by
 obtain ⟨m,l,c,k,rfl,rfl⟩:=UniqueFactorizationMonoid.exists_reduced_factors' B A o
 have g:=mul_ne_zero_iff.mp o
 obtain ⟨u,v⟩:=remove c l m g.1 x w
 obtain ⟨J,H,L,I⟩:=fS7 g.2 k.symm u v
 obtain ⟨a,rfl⟩:=uux f l J H
 obtain ⟨b,rfl⟩:=uux f m L I
 have r:a≠0:=fun e=>g.2 (by rw[e,zero_pow (by decide:(2:ℕ)≠0)])
 refine ⟨c*a,c*b,mul_ne_zero g.1 r,?_,?_,?_⟩
 ·rw[natDegree_mul g.1 g.2,natDegree_pow] at t
  exact natDegree_mul_le.trans (by omega)
 ·by_cases q:b=0
  ·simp[q]
  rw[natDegree_mul g.1 (pow_ne_zero 2 q),natDegree_pow] at D
  exact natDegree_mul_le.trans (by omega)
 ·intro y G
  have e:=j y G
  simp only[map_mul,map_pow] at e ⊢
  apply CharTwo.add_eq_zero.mp
  apply (pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
  rw[CharTwo.add_sq,mul_pow,mul_pow,mul_pow]
  linear_combination V(y) c*e +
   (V(y) c^2*V(y) a^2*Z h d y^2)*CharTwo.two_eq_zero (R:=E)
end
section
include N in
theorem iBM {m n:ℕ} (p:Plane51 h f) (M:h≠0)
  (k:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (l:h.natDegree≤ m) (o:f.natDegree≤ m)
  (G:A≠0) (b:A.natDegree≤ n) (c:B.natDegree≤ n)
  (s:Finset E) (x:2*n+m< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (g:∀y∈s,V(y) B=V(y) A*Z h d y^2) :
  ∃ C F:BiPoly K,C≠0∧C.natDegree≤2*n+9*m∧F.natDegree≤2*n+9*m ∧
    ∀y∈s,V(y) F=V(y) C*Z h d y:=by
 have j (y:E) (e:y∈s):=iqv N p y (dy y e) (g y e)
 by_cases v:aIZ A B=0
 ·have Q:aPB A B=0:=by
   have L:∀y∈s,V(y) (h*aPB A B)=0:=by
    intro y e
    have w:=(j y e).1
    rw[v,mul_zero,add_zero] at w
    exact w
   by_cases D:h*aPB A B=0
   ·exact (mul_eq_zero.mp D).resolve_left M
   have R:(aPB A B).natDegree≤2*n:=by
    refine (natDegree_sub_le _ _).trans (max_le
     ((natDegree_mul_le.trans (Nat.add_le_add b ((bBz B).trans c))).trans ?_)
     ((natDegree_mul_le.trans (Nat.add_le_add c ((bBz A).trans b))).trans ?_))<;>omega
   exact False.elim (D (sep (lt_of_le_of_lt natDegree_mul_le (by omega)) L))
  obtain ⟨C,F,H,S,T,y⟩:=iFX G b c k v Q s g
  exact ⟨C,F,H,by omega,by omega,y⟩
 refine ⟨aIZ A B,ey6 h f A B,v,?_,?_,fun y e=>(j y e).2⟩
 ·have I:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans b)
  have J:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans c)
  refine (natDegree_sub_le _ _).trans (max_le
   ((natDegree_mul_le.trans (Nat.add_le_add b J)).trans ?_)
   ((natDegree_mul_le.trans (Nat.add_le_add c I)).trans ?_))<;>omega
 ·have O:=bDc l o A
  have P:=bDc l o B
  have t:=natDegree_mul_le.trans (Nat.add_le_add c O)
  have u:=natDegree_mul_le.trans (Nat.add_le_add b P)
  have μ:=degμ l o
  have q:(A^2*μ51 h f ^2).natDegree≤2*n+8*m:=by
   refine natDegree_mul_le.trans ?_
   rw[natDegree_pow,natDegree_pow];omega
  have r:(B*J51 h f A-A*J51 h f B).natDegree≤2*n+8*m :=
   (natDegree_sub_le _ _).trans (max_le (t.trans (by omega)) (u.trans (by omega)))
  exact (natDegree_mul_le.trans (Nat.add_le_add l
   ((natDegree_add_le _ _).trans (max_le r q)))).trans (by omega)
end
section
structure aCE (d:Om E) (h f B g:BiPoly K) (n:ℕ) (s:Finset E):Prop where
 LS:anM h f B g
 rel:IsRelPrime B (g^2)
 bn:B.natDegree≤ n
 gn:2*g.natDegree≤ n
 track:∃ c:BiPoly K,c≠0∧c.natDegree≤ n ∧
  ∀y∈s,V(y) c*V(y) B=V(y) c*V(y) g^2*Z h d y
include N in
theorem recover {m n:ℕ} (p:Plane51 h f) (D:h≠0)
  (l:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (L:h.natDegree≤ m) (J:f.natDegree≤ m)
  (C F:BiPoly K) (o:C≠0)
  (M:C.natDegree≤ n) (I:F.natDegree≤ n)
  (s:Finset E) (G:4*n+27*m< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (q:∀y∈s,V(y) F=V(y) C*Z h d y) :
  ∃ B g:BiPoly K,aCE d h f B g (n+3*m) s:=by
 have j:=pow_ne_zero 3 D
 have r:(h^3*C).natDegree≤ n+3*m:=by
  rw[natDegree_mul j o,natDegree_pow];omega
 have t (y:E) (v:y∈s):V(y) F=V(y) (h^3*C)*d.d2 y:=by
  rw[q y v,Z,map_mul,map_pow];ring
 obtain ⟨B,g,c,x,A,u,k⟩:=izU N p D l L J (h^3*C) F
  (mul_ne_zero j o) r (I.trans (by omega)) s (by omega) dy t
 have H:=mul_ne_zero j o
 rw[x] at H r
 have b:=left_ne_zero_of_mul H
 rw[natDegree_mul b (pow_ne_zero 2 k.gn),natDegree_pow] at r
 refine ⟨B,g,k,u,?_,by omega,c,b,by omega,?_⟩
 ·by_cases w:B=0
  ·simp[w]
  have q:=natDegree_mul_le (p:=h^3) (q:=F)
  rw[A,natDegree_mul b w,natDegree_pow] at q
  omega
 ·intro y v
  have e:=congrArg (V(y)) x
  rw[map_mul,map_mul,map_pow,map_pow] at e
  rw[←map_mul,←A,map_mul,map_pow,q y v]
  linear_combination Z h d y*e
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
structure bQf (K:Type) [Field K] (M: Type) [AddCommGroup M] [Module K M]
  (k:ℕ) where
 pull : M→ₗ[K] K[X]
 height:∀u,(pull u).natDegree<2*k
 flat:∀u,(pull u).derivative=0
namespace bQf
variable {k:ℕ} (p:bQf K M k)
omit [CharP K 2] [FiniteDimensional K M] in
def obs (p:bQf K M k) : M→ₗ[K] (Fin k→ K) :=
 LinearMap.pi (fun i:Fin k=>(lcoeff K (2*i.val)).comp p.pull)
omit [FiniteDimensional K M] in
theorem zero {u:M} (b:p.obs u=0):p.pull u=0:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_zero]
 by_cases a:2*k ≤ i
 ·exact coeff_eq_zero_of_natDegree_lt ((p.height u).trans_le a)
 rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
 ·rw[e,←two_mul]
  exact congrFun b (⟨j,by omega⟩:Fin k)
 ·have t:=congrArg (·.coeff (2*j)) (p.flat u)
  rw[coeff_derivative,coeff_zero,←Nat.cast_succ,CharTwo.natCast_eq_mod,
   show Nat.succ (2*j)%2=1 by omega,Nat.cast_one,mul_one] at t
  rw[e]
  exact t
end bQf
end
end
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end UnitBlockDarbouxRank51

section UnitBlockDarbouxChart51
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
def iV (p:Block K) (h:BiPoly K) (d:Om E) (s:Finset E) :=
 ∀ y∈s,V(y) p.e=V(y) p.mid*Z h d y^4+V(y) p.top*Z h d y^8
def cap (p:Block K) (n:ℕ) :=
 p.mid.natDegree≤ n∧p.e.natDegree≤ n∧p.top.natDegree≤ n
omit [CharP K 2] in
theorem dm {u v:BiPoly K} (a:u.natDegree≤ i) (b:v.natDegree≤ j) :
  (u*v).natDegree≤ i+j:=natDegree_mul_le.trans (Nat.add_le_add a b)
omit [CharP K 2] in
theorem da {u v:BiPoly K} (a:u.natDegree≤ i) (b:v.natDegree≤ i) :
  (u+v).natDegree≤ i:=(natDegree_add_le _ _).trans (max_le a b)
omit [CharP K 2] in
theorem ds {u v:BiPoly K} (a:u.natDegree≤ i) (b:v.natDegree≤ i) :
  (u-v).natDegree≤ i:=(natDegree_sub_le _ _).trans (max_le a b)
end Block
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
theorem l7z (r:Finset E) (q:∀y:E,y∈r→ bQf K M k)
  (a:r.card*k< finrank K M) :
  ∃u:M,u≠0∧∀y:E,∀b:y∈r,(q y b).pull u=0:=by
 let R : M→ₗ[K] ((y:r)→ Fin k→ K) := LinearMap.pi (fun y:r=>(q y.val y.prop).obs)
 have f:finrank K ((y:r)→ Fin k→ K)=r.card*k:=by
  simp[Module.finrank_pi_fintype]
 have c:R.ker≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (f.trans_lt a)
 obtain ⟨u,d,e⟩:=Submodule.exists_mem_ne_zero_of_ne_bot c
 exact ⟨u,e,fun y b=>(q y b).zero (congrFun (LinearMap.mem_ker.mp d) (⟨y,b⟩:r))⟩
end
section
def R51 (h f:BiPoly K):=C X*(f+X*KN h)+X*h
def S51 (h f:BiPoly K):=J51 h f (R51 h f)+(KN h)^2*R51 h f
def uiC (h f:BiPoly K) (d:Om E) (y:E):=Z h d y+V(y) (S51 h f)
theorem aRY (p:Plane51 h f):KN (R51 h f)=f∧(R51 h f).derivative=h:=by
 constructor
 ·simp only[R51,aEX,ar0,dxC,derivative_X,dxX,p.fx,dx2,map_one,
   zero_mul,mul_zero,zero_add,add_zero,one_mul,add_assoc]
  rw[CharTwo.add_self_eq_zero,add_zero]
 ·have e:(KN h).derivative=0:=by rw[←dxy,p.hy,a2v]
  simp only[R51,derivative_C,map_add,derivative_mul,p.fy,e,derivative_X,p.hy,zero_mul,
   mul_zero,zero_add,one_mul,add_zero,CharTwo.add_self_eq_zero]
theorem closed (p:Plane51 h f):D51 h f (R51 h f)=0:=by
 rw[D51,(aRY p).1,(aRY p).2,mul_comm f h,CharTwo.add_self_eq_zero]
include N in
theorem f1T (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
  d.d1 (V(y) (R51 h f))=0:=by
 rw[(chain N y _).1,(aRY p).1,(aRY p).2,dy,mul_comm,CharTwo.add_self_eq_zero]
include N in
theorem esb (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
  uiC h f d y =
   V(y) h^2*d.d2 (V(y) (R51 h f))+V(y) (KN h)^2*V(y) (R51 h f):=by
 have e:=evJ N y dy (R51 h f)
 rw[(aRY p).2] at e
 rw[uiC,S51,Z,map_add,map_mul,map_pow]
 linear_combination e
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M]
omit [CharP K 2] in
theorem a8T (a:K) (B:BiPoly K):a • B=C (C a)*B:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,smul_eq_C_mul]
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M]
include N in
theorem iG8 {k:ℕ} (z:E) (m:z≠0)
  (B:M→ E)
  (f:∀u v,B (u+v)=B u+B v) (l:∀(a:K) u,B (a•u)=φ (C a)*B u)
  (h:∀u,d.d1 (B u)=0)
  (cap:∀u,∃G:K[X],G.natDegree<2*k∧φ G=z^2*B u) :
  ∃ q:bQf K M k,∀u,q.pull u=0→ B u=0:=by
 choose G ht eq using cap
 have c:=IsFractionRing.injective K[X] E
 let L : M→ₗ[K] K[X]:={
  toFun :=G
  map_add':=by
   intro a b
   apply c
   simp only[eq,f,map_add,mul_add]
  map_smul':=by
   intro a b
   apply c
   rw[eq,l,smul_eq_C_mul,map_mul,eq,RingHom.id_apply,mul_left_comm]
 }
 have j (u:M):(L u).derivative=0:=by
  apply c
  have e:=congrArg d.d1 (eq u)
  rw[N.map1,hasseDeriv_one,d.m1,d.sq1,h,mul_zero,zero_mul,add_zero] at e
  rw[map_zero]
  exact e
 refine ⟨⟨L,ht,j⟩,?_⟩
 intro u g
 change G u=0 at g
 have e:=eq u
 rw[g,map_zero] at e
 exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 m)
include N in
theorem is0 {k:ℕ} (s:0< k) (B:M→ E)
  (c:∀u v,B (u+v)=B u+B v) (r:∀(a:K) u,B (a•u)=φ (C a)*B u)
  (m:∀u,d.d1 (B u)=0)
  (P T:K[X]) (o:P≠0) (j:T≠0)
  (cap:∀u,∃G:K[X],G.natDegree<2*(k+T.natDegree)∧T^2∣G ∧
    φ G=φ P^2*B u) :
  ∃ q:bQf K M k,∀u,q.pull u=0→ B u=0:=by
 have b:=IsFractionRing.injective K[X] E
 have h:=(_root_.map_ne_zero_iff φ b).mpr o
 have l:=(_root_.map_ne_zero_iff φ b).mpr j
 refine iG8 N (φ P/φ T) (div_ne_zero h l) B c r m ?_
 ·intro u
  obtain ⟨G,n,⟨H,rfl⟩,f⟩:=cap u
  by_cases g:H=0
  ·have e:=f
   rw[g,mul_zero,map_zero] at e
   have z:B u=0:=(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 h)
   refine ⟨0,?_,by rw[map_zero,z,mul_zero]⟩
   rw[natDegree_zero];omega
  rw[natDegree_mul (pow_ne_zero 2 j) g,natDegree_pow] at n
  refine ⟨H,by omega,?_⟩
  rw[map_mul,map_pow] at f
  rw[div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 l),mul_comm]
  exact f
def paid {M:Type} (k:ℕ) (Q:M→ FractionRing K[X]) :=
 ∃P T:K[X],P≠0∧T≠0∧∀u,∃G:K[X],G.natDegree<2*(k+T.natDegree) ∧
  T^2∣G∧φ G=φ P^2*Q u
include N in
theorem ip7 {k:ℕ} (g:0< k) (y:E)
  (dy:V(y) f=V(y) h*d.d1 y) (j:V(y) h≠0)
  (A:M→ₗ[K] BiPoly K) (e:∀u,D51 h f (A u)=0)
  (pay:paid k (fun u=>V(y) (A u))) :
  ∃ q:bQf K M k,∀u,q.pull u=0→ V(y) (A u)=0:=by
 obtain ⟨P,T,l,m,c⟩:=pay
 refine is0 N g (fun u=>V(y) (A u)) ?_ ?_ ?_ P T l m c
 ·intro a b;simp only[map_add]
 ·intro a u;simp only[map_smul,a8T,map_mul,evC]
 ·intro u
  apply mul_left_cancel₀ j
  rw[←evD N y dy,e u,map_zero,mul_zero]
end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
section
open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
structure uoK (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M] where
 mid : M→ₗ[K] BiPoly K
 e : M→ₗ[K] BiPoly K
 top : M→ₗ[K] BiPoly K
namespace uoK
variable (F:uoK K M)
def shift (S:BiPoly K) (u:M):Block K :=
 ⟨F.mid u,F.e u+F.mid u*S^4+F.top u*S^8,F.top u⟩
def out (y X:E) (u:M):=V(y) (F.mid u)*X^4+V(y) (F.e u)+V(y) (F.top u)*X^8
def four (y:E) (u:M):=V(y) (F.mid u)
omit [FiniteDimensional K M] in
theorem ok (u:M) (q:∀y∈s,F.out y (uiC h f d y) u=0) :
  (F.shift (S51 h f) u).iV h d s:=by
 intro y a
 have e:=q y a
 simp only[shift,map_add,map_mul,map_pow]
 unfold out uiC at e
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
theorem esJ (S:BiPoly K) (a:F.faithful) (u:M)
  (m:(F.shift S u).mid=0) (e:(F.shift S u).e=0) (t:(F.shift S u).top=0):u=0:=by
 change F.mid u=0 at m
 change F.top u=0 at t
 simp only[shift,m,t,zero_mul,add_zero] at e
 exact a u m e t
end uoK
end
namespace SV
section
def azi (K:Type) [Field K] {M:Type} [AddCommGroup M] [Module K M] (n:ℕ) (P:M→ Prop) :=
 ∃ U:Submodule K M,finrank K M≤ finrank K U+n∧∀ u∈U,P u
namespace azi
variable {i j:ℕ} {P Q:M→ Prop}
omit [CharP K 2] [FiniteDimensional K M] in
theorem map (p:azi K i P) (h:∀u,P u→ Q u):azi K i Q:=by
 obtain ⟨U,a,b⟩:=p
 exact ⟨U,a,fun u c=>h u (b u c)⟩
omit [CharP K 2] [FiniteDimensional K M] in
theorem free (h:∀u,P u):azi K 0 P:=by
 exact ⟨⊤,by simp,fun u _=>h u⟩
omit [CharP K 2] in
theorem add (p:azi K i P) (q:azi K j Q) :
  azi K (i+j) (fun u=>P u∧Q u):=by
 obtain ⟨U,a,b⟩:=p
 obtain ⟨W,c,e⟩:=q
 have:=Submodule.finrank_sup_add_finrank_inf_eq U W
 have h:=(U⊔W).finrank_le
 exact ⟨U⊓W,by omega,fun u d=>⟨b u d.1,e u d.2⟩⟩
omit [CharP K 2] in
theorem all {I:Type} {p:I→ M→ Prop} {n:I→ℕ} (s:Finset I) (h:∀i∈s,azi K (n i) (p i)) :
  azi K (∑i∈s,n i) (fun u=>∀i∈s,p i u):=by
 induction s using Finset.induction_on with
 | empty => rw[Finset.sum_empty]; exact free (by simp)
 | @insert i s hi ih =>
  rw[Finset.sum_insert hi]
  refine ((h i (Finset.mem_insert_self _ _)).add (ih (fun j a=>h j (Finset.mem_insert_of_mem a)))).map ?_
  intro u b j a
  rcases Finset.mem_insert.mp a with rfl|v
  ·exact b.1
  exact b.2 j v
omit [CharP K 2] in
theorem aiJ (J:Type) [Fintype J] (f:J→ M→ₗ[K] K) :
  azi K (Fintype.card J) (fun u=>∀j,f j u=0):=by
 let L:=LinearMap.pi f
 have h:=L.range.finrank_le
 rw[Module.finrank_pi] at h
 have e:=L.finrank_range_add_finrank_ker
 exact ⟨L.ker,by omega,fun u a j=>congrFun (LinearMap.mem_ker.mp a) j⟩
end azi
def tri (d:ℕ):=d*(d+1)/2
theorem jWn (d:ℕ):(∑i∈Finset.range d,(d-i))=tri d:=by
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
def RG (P:K[X]) (k:ℕ) : BiPoly K→ₗ[K] BiPoly K where
 toFun :=fun A=>A.comp (C P+C (X^k)*X)
 map_add':=fun _ _=>add_comp
 map_smul':=fun a b=>smul_comp a b _
omit [CharP K 2] in
theorem aQ0 (P:K[X]) (k:ℕ) (A:BiPoly K) :
  RG P k A=A.comp (C P+C (X^k)*X):=rfl
omit [CharP K 2] in
theorem cRx (P:K[X]) (k:ℕ) (A B:BiPoly K) :
  RG P k (A*B)=RG P k A*RG P k B:=mul_comp _ _ _
omit [CharP K 2] in
theorem cRy (P:K[X]) (k:ℕ) (A:BiPoly K) (n:ℕ) :
  RG P k (A^n)=(RG P k A)^n:=pow_comp _ _ _
omit [CharP K 2] in
theorem a2C (A:BiPoly K) (p:K[X]) (i:ℕ) :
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
theorem iE7 (A:BiPoly K) (P:K[X]) (k i:ℕ) :
  (RG P (k+1) A).coeff i=X^i*(RG P k A).coeff i:=by
 rw[←a2C,aQ0,aQ0,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,
  pow_succ,map_mul,mul_assoc]
def order (P:K[X]) (k d:ℕ) (A:BiPoly K):=C (X^d)∣RG P k A
def aAJ (P:K[X]) (k d:ℕ) (A:BiPoly K):=order P k (2*d) A
omit [CharP K 2] in
theorem iG6 (P:K[X]) (k d:ℕ) (A:BiPoly K) :
  order P k d A↔∀i,X^d∣(RG P k A).coeff i:=C_dvd_iff_dvd_coeff _ _
omit [CharP K 2] in
theorem eCx (P Q:K[X]) (k d:ℕ) (A:BiPoly K) (a:X^k∣Q-P) :
  order P k d A → order Q k d A:=by
 obtain ⟨z,b⟩:=a
 rintro ⟨w,e⟩
 refine ⟨w.comp (C z+X),?_⟩
 have t:=congrArg (fun q:BiPoly K=>q.comp (C z+X)) e
 rw[mul_comp,C_comp,aQ0,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,
  mul_add,←add_assoc,←map_mul,←map_add,←b,add_sub_cancel] at t
 exact t
end
end SV
end
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end UnitBlockDarbouxChart51

section UnitBlockDarbouxMotionLayout51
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
section
def look (f:M→ₗ[K] BiPoly K) (P:K[X]) (k i j:ℕ):M→ₗ[K] K where
 toFun:=fun u=>((RG P k (f u)).coeff i).coeff j
 map_add':=by intro u v;simp only[map_add,coeff_add]
 map_smul':=by
  intro a u
  rw[map_smul,map_smul,a8T,coeff_C_mul,coeff_C_mul,RingHom.id_apply,smul_eq_mul]
theorem i1K (A:BiPoly K) (i:ℕ) (a:Odd i):(A^2).coeff i=0:=by
 obtain ⟨j,rfl⟩:=a
 have t:=congrArg (·.coeff (2*j)) (a1A A)
 rw[coeff_derivative,coeff_zero,←Nat.cast_succ,CharTwo.natCast_eq_mod,
  show Nat.succ (2*j)%2=1 by omega,Nat.cast_one,mul_one] at t
 exact t
theorem iQd (A:BiPoly K) (i j:ℕ) (a:Odd j):((A^2).coeff i).coeff j=0:=by
 obtain ⟨u,rfl⟩:=a
 have e:=congrArg (·.coeff i) (brd A)
 rw[coeff_dXBi,coeff_zero] at e
 have t:=congrArg (·.coeff (2*u)) e
 rw[coeff_derivative,coeff_zero,←Nat.cast_succ,CharTwo.natCast_eq_mod,
  show Nat.succ (2*u)%2=1 by omega,Nat.cast_one,mul_one] at t
 exact t
omit [CharP K 2] in
theorem slope (f:M→ₗ[K] BiPoly K) (P:K[X]) (k d n:ℕ):
  azi K (tri (n-d)) (fun u=>∀i∈Finset.range (n-d),∀j:Fin (n-d-i),
   look f P k (2*i) (2*(j.val+d)) u=0):=by
 rw[←jWn]
 apply azi.all
 intro i _
 have t:=azi.aiJ (Fin (n-d-i)) (fun j=>look f P k (2*i) (2*(j.val+d)))
 rw[Fintype.card_fin] at t
 exact t
theorem iVT (f:M→ₗ[K] BiPoly K) (P:K[X]) (k d n:ℕ)
  (q:∀u,∃A:BiPoly K,f u=A^2):
  azi K (tri (n-d)) (fun u=>aAJ P k d (f u)→aAJ P (k+1) n (f u)):=by
 refine (slope f P k d n).map ?_
 intro u m g
 obtain ⟨A,e⟩:=q u
 rw[aAJ,iG6] at g ⊢
 intro i
 rw[iE7,X_pow_dvd_iff]
 intro j t
 rw[coeff_X_pow_mul']
 split_ifs with h
 ·by_cases o:j-i<2*d
  ·exact X_pow_dvd_iff.mp (g i) _ o
  have r:RG P k (f u)=RG P k A^2:=by rw[e,cRy]
  rcases Nat.even_or_odd i with ⟨a,s⟩|l
  ·rcases Nat.even_or_odd (j-i) with ⟨b,c⟩|c
   ·have v:=m a (Finset.mem_range.mpr (by omega)) (⟨b-d,by omega⟩:Fin (n-d-a))
    change ((RG P k (f u)).coeff (2*a)).coeff (2*(b-d+d))=0 at v
    rw[show i=2*a by omega,show j-2*a=2*(b-d+d) by omega]
    exact v
   rw[r,iQd _ _ _ c]
  rw[r,i1K _ _ l,coeff_zero]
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
 rw[order,cRx,pow_add,map_mul]
 exact mul_dvd_mul a b
omit [CharP K 2] in
theorem order.pow (a:order P k i A) (j:ℕ):order P k (i*j) (A^j):=by
 rw[order,cRy,pow_mul,map_pow]
 exact pow_dvd_pow_of_dvd a _
omit [CharP K 2] in
theorem aAJ.weaken (a:aAJ P k n A) (e:i≤ n):aAJ P k i A:=
 order.weaken a (by omega)
omit [CharP K 2] in
theorem aAJ.add (a:aAJ P k n A) (b:aAJ P k n B):aAJ P k n (A+B):=
 order.add a b
omit [CharP K 2] in
theorem aAJ.mul (a:aAJ P k i A) (b:aAJ P k j B):aAJ P k (i+j) (A*B):=by
 rw[aAJ,mul_add];exact order.mul a b
omit [CharP K 2] in
theorem aAJ.pow (a:aAJ P k i A) (j:ℕ):aAJ P k (i*j) (A^j):=by
 rw[aAJ,←mul_assoc];exact order.pow a _
omit [CharP K 2] in
theorem aAJ.move (a:aAJ P k i A) {Q:K[X]} (e:X^k∣Q-P):aAJ Q k i A:=
 eCx P Q k _ A e a
abbrev coI (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M]:=
  M→ₗ[K] BiPoly K
abbrev Box (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M]:=
  Fin 3→Fin 2→coI K M
def scale (A:BiPoly K) (q:coI K M):coI K M where
 toFun:=fun u=>A*q u
 map_add':=by intro u v;rw[map_add,mul_add]
 map_smul':=by
  intro a u
  rw[map_smul,a8T,RingHom.id_apply,a8T,mul_left_comm]
def aIM (q:coI K M):= ∀u:M,∃A:BiPoly K,q u=A^2
omit [FiniteDimensional K M] in
theorem aIM.add {q t:coI K M} (h:aIM q) (e:aIM t):aIM (q+t):=by
 intro u
 obtain ⟨A,a⟩:=h u
 obtain ⟨B,b⟩:=e u
 exact ⟨A+B,by rw[LinearMap.add_apply,a,b,CharTwo.add_sq]⟩
omit [CharP K 2] [FiniteDimensional K M] in
theorem aIM.scale {q:coI K M} (h:aIM q) (e:∃W:BiPoly K,A=W^2):
  aIM (SV.scale A q):=by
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
def aXe (F:Box K M):= ∀i j,aIM (F i j)
variable {F:Box K M}
omit [FiniteDimensional K M] in
theorem aXe.second (a:aXe F) (e:∃W:BiPoly K,A=W^2):aXe (SV.second F A):=by
 intro i j
 fin_cases j
 ·exact (a i 0).add ((a i 1).scale e)
 exact a i 1
omit [CharP K 2] in
theorem more (e:∃W:BiPoly K,A=W^2) (j:ℕ): ∃W:BiPoly K,A^j=W^2:=by
 obtain ⟨W,rfl⟩:=e
 exact ⟨W^j,by rw[←pow_mul,←pow_mul,mul_comm]⟩
omit [FiniteDimensional K M] in
theorem aXe.first (a:aXe F) (e:∃W:BiPoly K,A=W^2):aXe (SV.first F A):=by
 intro i j
 fin_cases i
 ·exact ((a 0 j).add ((a 1 j).scale (more e 4))).add ((a 2 j).scale (more e 8))
 ·exact a 1 j
 exact a 2 j
omit [FiniteDimensional K M] in
theorem aXe.center (a:aXe F) (e:∃W:BiPoly K,A=W^2) (f:∃W:BiPoly K,B=W^2):
  aXe (SV.center F A B):=(a.second f).first e
omit [CharP K 2] [FiniteDimensional K M] in
theorem u8k (A:BiPoly K) (f:coI K M) (u:M):scale A f u=A*f u:=rfl
omit [FiniteDimensional K M] in
theorem iCg (F:Box K M) (A B:BiPoly K):
  first (first F A) B=first F (A+B):=by
 funext i j
 ext1 u
 fin_cases i<;>simp[first,u8k]
 rw[show (A+B)^4=A^4+B^4 by rw[show (4:ℕ)=2^2 by decide,add_pow_char_pow],
    show (A+B)^8=A^8+B^8 by rw[show (8:ℕ)=2^3 by decide,add_pow_char_pow]]
 ring
omit [CharP K 2] [FiniteDimensional K M] in
theorem itJ (F:Box K M) (A B:BiPoly K):
  second (second F A) B=second F (A+B):=by
 funext i j
 ext1 u
 fin_cases j<;>simp[second,u8k]
 ring
omit [CharP K 2] [FiniteDimensional K M] in
theorem change (F:Box K M) (G W:BiPoly K):
  second (first F G) W=first (second F W) G:=by
 funext i j
 ext1 u
 fin_cases i<;>fin_cases j<;>simp[first,second,u8k]<;>ring
omit [FiniteDimensional K M] in
theorem iOD (F:Box K M) (G W a b:BiPoly K):
  center (center F G W) (G+a) (W+b)=center F a b:=by
 rw[center,center,change,iCg,itJ,←add_assoc,←add_assoc,
  CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add,zero_add]
 rfl
end
section
def bgX (m t r:ℕ) (i:Fin 3) (j:Fin 2):=m-(4*i.val*t+j.val*r)
def target (F:Box K M) (P:K[X]) (k m t r:ℕ) (u:M):=
 ∀i j,aAJ P k (bgX m t r i j) (F i j u)
variable {F:Box K M} {P Q:K[X]} {u:M} {k m t r:ℕ}
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.changed (a:target F P k m t r u) (e:X^k∣Q-P):target F Q k m t r u:=
 fun i j=>(a i j).move e
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.second (a:target F P k m t r u) (e:aAJ P k r A):
  target (SV.second F A) P k m t r u:=by
 intro i j
 fin_cases j
 ·exact (a i 0).add ((e.mul (a i 1)).weaken (by simp[bgX];omega))
 exact a i 1
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.first (a:target F P k m t r u) (e:aAJ P k t A):
  target (SV.first F A) P k m t r u:=by
 intro i j
 fin_cases i
 ·exact ((a 0 j).add (((e.pow 4).mul (a 1 j)).weaken (by simp[bgX];omega))).add
   (((e.pow 8).mul (a 2 j)).weaken (by simp[bgX];omega))
 ·exact a 1 j
 exact a 2 j
omit [FiniteDimensional K M] in
theorem target.RG (G W b c:BiPoly K) (a:target (center F G W) P k m t r u)
  (e:X^k∣Q-P) (d:aAJ Q k t (G+b)) (f:aAJ Q k r (W+c)):
  target (center F b c) Q k m t r u:=by
 rw[←iOD F G W b c]
 exact ((a.changed e).second f).first d
def kO (m t r a c b:ℕ):=
 ∑i:Fin 3,∑j:Fin 2,tri (bgX a c b i j-bgX m t r i j)
theorem iGl (F:Box K M) (o:aXe F) (P:K[X]) (k m t r e g f:ℕ):
  azi K (kO m t r e g f) (fun u=>
   target F P k m t r u→ target F P (k+1) e g f u):=by
 let c (i:Fin 3) (j:Fin 2):=tri (bgX e g f i j-bgX m t r i j)
 let a (i:Fin 3) (j:Fin 2) (u:M):=
  aAJ P k (bgX m t r i j) (F i j u)→aAJ P (k+1) (bgX e g f i j) (F i j u)
 have h (i:Fin 3) (j:Fin 2):azi K (c i j) (a i j):=
  iVT (F i j) P k _ _ (o i j)
 have b (i:Fin 3):=azi.all (n:=c i) (p:=a i) Finset.univ (fun j _=>h i j)
 have d:=azi.all (n:=fun i=>∑j,c i j) (p:=fun i u=>∀j∈Finset.univ,a i j u)
  Finset.univ (fun i _=>b i)
 exact d.map (fun u l v i j=>l i (Finset.mem_univ _) j (Finset.mem_univ _) (v i j))
end
section
structure aJ8 (K:Type) [Field K] where
 P:K[X]
 depth:ℕ
 mass:ℕ
 t:ℕ
 r:ℕ
 G:BiPoly K
 W:BiPoly K
namespace aJ8
variable (p q:aJ8 K)
def charge:=kO p.mass p.t p.r q.mass q.t q.r
def bSS (F:Box K M) (u:M):=target (center F p.G p.W) p.P p.depth p.mass p.t p.r u
structure link:Prop where
 step:q.depth=p.depth+1
 share:X^p.depth∣q.P-p.P
 dg:aAJ q.P p.depth p.t (p.G+q.G)
 dw:aAJ q.P p.depth p.r (p.W+q.W)
 sg: ∃A:BiPoly K,q.G=A^2
 sw: ∃A:BiPoly K,q.W=A^2
omit [CharP K 2] [FiniteDimensional K M] in
theorem origin (a:p.mass=0) (F:Box K M) (u:M):p.bSS F u:=by
 intro i j
 rw[aAJ,bgX,a,Nat.zero_sub,mul_zero]
 exact order.zero _ _ _
theorem single (a:p.link q) (F:Box K M) (c:aXe F):
  azi K (p.charge q) (fun u=>p.bSS F u→ q.bSS F u):=by
 refine (iGl (center F q.G q.W) (c.center a.sg a.sw)
  q.P p.depth p.mass p.t p.r q.mass q.t q.r).map ?_
 intro u b v
 rw[bSS,a.step]
 exact b (target.RG _ _ _ _ v a.share a.dg a.dw)
end aJ8
theorem i8r {I:Type} (s:Finset I) (p q:I→ aJ8 K) (F:Box K M) (k:aXe F)
  (link:∀i∈s,(p i).link (q i))
  (d:∀i∈s,(p i).mass=0∨∃j∈s,q j=p i):
  azi K (∑i∈s,(p i).charge (q i)) (fun u=>∀i∈s,(q i).bSS F u):=by
 refine (azi.all (p:=fun i u=>(p i).bSS F u→(q i).bSS F u)
  s (fun i c=>(p i).single (q i) (link i c) F k)).map ?_
 intro u g
 have b (n:ℕ): ∀i∈s,(q i).depth≤ n→(q i).bSS F u:=by
  induction n with
  | zero=>
   intro i c h
   have:=(link i c).step
   omega
  | succ n ih=>
   intro i c h
   apply g i c
   rcases d i c with a|⟨j,f,e⟩
   ·exact (p i).origin a F u
   rw[←e]
   have:=(link i c).step
   exact ih j f (by rw[e];omega)
 exact fun i c=>b _ i c le_rfl
end
end SV
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 250000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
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
theorem auu (k:ℕ):high k (φ (X^k)):=by
 exact ⟨1,1,by simp,by simp⟩
omit [CharP K 2] in
theorem down (h:high i u) (e:j≤ i):high j u:=by
 obtain ⟨a,b,c,v⟩:=h
 exact ⟨X^(i-j)*a,b,c,by rw[v,←mul_assoc,←pow_add,Nat.add_sub_of_le e]⟩
omit [CharP K 2] in
theorem add (h:high i u) (l:high i v):high i (u+v):=by
 obtain ⟨a,b,d,x⟩:=h
 obtain ⟨c,e,f,y⟩:=l
 refine ⟨e*a+b*c,b*e,by rw[eval_mul];exact mul_ne_zero d f,?_⟩
 rw[map_mul,mul_add,mul_right_comm,x,mul_assoc _ _ v,y,←map_mul,←map_mul,←map_add]
 congr 1
 ring
omit [CharP K 2] in
theorem mul (h:high i u) (l:high j v):high (i+j) (u*v):=by
 obtain ⟨a,b,d,x⟩:=h
 obtain ⟨c,e,f,y⟩:=l
 refine ⟨a*c,b*e,by rw[eval_mul];exact mul_ne_zero d f,?_⟩
 rw[map_mul,mul_mul_mul_comm,x,y,←map_mul,pow_add,mul_mul_mul_comm]
omit [CharP K 2] in
theorem pow (h:high i u) (j:ℕ):high (i*j) (u^j):=by
 obtain ⟨a,b,c,x⟩:=h
 exact ⟨a^j,b^j,by rw[eval_pow];exact pow_ne_zero _ c,
  by rw[map_pow,←mul_pow,x,←map_pow,mul_pow,←pow_mul]⟩
end high
end SV
end Od
end
end
section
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
section
local notation "V("y")" => eval₂RingHom φ y
namespace ufD
variable {h f:BiPoly K} (p:Plane51 h f)
include p N in
theorem k2L (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  d.d1 (φ X*V(y) h*y)=V(y) (R51 h f):=by
 rw[d.m1,d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,(chain N y h).1,p.hy,map_zero]
 simp only[R51,map_add,map_mul,evC,evX,dy]
 ring
include p N in
theorem m1y (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  d.d2 (V(y) h^2*V(y) (R51 h f))=uiC h f d y:=by
 rw[d.m2,d.sq2,d.sq1,zero_mul,add_zero,(chain N y h).1,p.hy,map_zero,mul_zero,
  add_zero,esb N p y dy]
def rP (a b H:K[X]):=(X *H*b*a).derivative
def wP (a b H:K[X]):=hasseDeriv 2 (b^2*H^2*rP a b H)
include p N in
theorem f1F (a b r H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (yn:φ a=φ b*y) (g:φ r^4*φ H=φ b^4*V(y) h):
  φ r^4*φ (rP a b H)=φ b^6*V(y) (R51 h f):=by
 have c:φ r^4*φ (X*H*b*a)=φ b^6*(φ X*V(y) h*y):=by
  simp only[map_mul,yn]
  linear_combination φ X*φ b^2*y*g
 have e:=congrArg d.d1 c
 rw[d.m1,(d.awO _).1,zero_mul,add_zero,N.map1,hasseDeriv_one,d.m1,
   show (φ b)^6=((φ b)^3)^2 by ring,d.sq1,zero_mul,add_zero,k2L N p y dy] at e
 rw[show (φ b)^6=((φ b)^3)^2 by ring]
 exact e
include p N in
theorem iVG (a b r H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (yn:φ a=φ b*y) (c:φ r^4*φ H=φ b^4*V(y) h):
  φ r^12*φ (wP a b H)=φ b^16*uiC h f d y:=by
 have j:=f1F N p a b r H y dy yn c
 have g:φ r^12*φ (b^2*H^2*rP a b H)=φ b^16*(V(y) h^2*V(y) (R51 h f)):=by
  simp only[map_mul,map_pow]
  calc
   _=φ b^2*(φ r^4*φ H)^2*(φ r^4*φ (rP a b H)):=by ring
   _=_:=by rw[c,j];ring
 have e:=congrArg d.d2 g
 rw[show (φ r)^12=((φ r)^3)^4 by ring,show (φ b)^16=((φ b)^4)^4 by ring,
   d.m2,(d.awO _).1,(d.awO _).2.1,zero_mul,zero_mul,add_zero,add_zero,N.map2,d.m2,
   (d.awO _).1,(d.awO _).2.1,zero_mul,zero_mul,add_zero,add_zero,m1y N p y dy] at e
 rw[show (φ r)^12=((φ r)^3)^4 by ring,show (φ b)^16=((φ b)^4)^4 by ring]
 exact e
end ufD
end
namespace ufD
omit [CharP K 2] in
theorem a8T (a:K) (B:BiPoly K):a • B=C (C a)*B:=by
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,smul_eq_C_mul]
def bgG (r μ:K[X]) (n w:ℕ):BiPoly K→ₗ[K] BiPoly K where
 toFun:=fun A=> ∑l∈Finset.range (n+1),C (A.coeff (2*l))*C (r^(2*(w-l)))*(X+C μ)^(2*l)
 map_add':=by intro A B;simp[add_mul,Finset.sum_add_distrib]
 map_smul':=by
  intro a A
  rw[RingHom.id_apply,a8T,a8T,Finset.mul_sum]
  simp only[coeff_C_mul,map_mul,mul_assoc]
omit [CharP K 2] in
private theorem eval₂_turn {a:Type*} [CommRing a] (f:K[X]→+*a) (y:a)
    (r μ:K[X]) (n w:ℕ) (A:BiPoly K):
    eval₂RingHom f y (bgG r μ n w A) =
    ∑ l∈Finset.range (n+1), f (A.coeff (2*l)) * (f r)^(2*(w-l)) * (y + f μ)^(2*l) := by
  change eval₂RingHom f y (∑ l∈Finset.range (n+1), C (A.coeff (2*l)) * C (r^(2*(w-l))) * (X + C μ)^(2*l)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_add]
  simp only [Polynomial.coe_eval₂RingHom, eval₂_C, eval₂_X]
variable (r μ:K[X]) (n w:ℕ) (A:BiPoly K)
omit [CharP K 2] in
theorem iPB:(bgG r μ n w A).natDegree≤2*n:=by
 apply natDegree_sum_le_of_forall_le
 intro l a
 have b:=Finset.mem_range.mp a
 rw[← map_mul]
 refine (natDegree_C_mul_le _ _).trans ?_
 simp only[natDegree_pow,natDegree_X_add_C,mul_one]
 omega
theorem iID (c:KN A=0):
  KN (bgG r μ n w A)=0∧(bgG r μ n w A).derivative=0:=by
 let p:=fun l:ℕ=> C (A.coeff (2*l))*C (r^(2*(w-l)))*(X+C μ)^(2*l)
 suffices b:∀ s:Finset ℕ,KN (∑ l∈s,p l)=0∧derivative (∑ l∈s,p l)=0 from b _
 intro s
 induction s using Finset.induction_on with
 | empty=> simp[a2v]
 | @insert l s hl ih=>
  have a:=congrArg (·.coeff (2*l)) c
  rw[coeff_dXBi,coeff_zero] at a
  rw[Finset.sum_insert hl,aEX,derivative_add,ih.1,ih.2]
  simp only[p,pow_mul',map_pow,ar0,dxC,a,map_zero,brd,derivative_mul,
    derivative_C,a1A,zero_mul,mul_zero,add_zero,and_self]
theorem iPC (c:r≠0) (f:A.natDegree≤2*n) (yd:A.derivative=0)
  (zero:bgG r μ n w A=0):A=0:=by
 have d:(∑ l∈ Finset.range (n+1),C (A.coeff (2*l)*r^(2*(w-l)))*X^(2*l))=0:=by
  have e:=congrArg (taylor μ) zero
  change taylor μ (∑ l∈Finset.range (n+1), C (A.coeff (2*l))*C (r^(2*(w-l)))*(X+C μ)^(2*l)) = taylor μ 0 at e
  rw [map_sum, map_zero] at e
  have a : (∑ l∈Finset.range (n+1), C (A.coeff (2*l)*r^(2*(w-l)))*X^(2*l)) =
      ∑ l∈Finset.range (n+1), taylor μ (C (A.coeff (2*l))*C (r^(2*(w-l)))*(X+C μ)^(2*l)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [taylor_mul, taylor_mul, taylor_pow, map_add, taylor_X, taylor_C, taylor_C, taylor_C,
      add_assoc, CharTwo.add_self_eq_zero, add_zero, ← map_mul]
  exact a.trans e
 apply Polynomial.ext
 intro i
 rw[coeff_zero]
 by_cases k:i%2=0
 ·obtain ⟨l,rfl⟩: ∃l,i=2*l:=⟨i/2,by omega⟩
  by_cases m:l≤ n
  ·have h:=congrArg (·.coeff (2*l)) d
   rw[finsetSum_coeff,Finset.sum_eq_single l,coeff_C_mul_X_pow,if_pos rfl,coeff_zero] at h
   ·exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ c)
   ·intro j _ g
    rw[coeff_C_mul_X_pow,if_neg (by omega)]
   ·intro b;exact (b (Finset.mem_range.mpr (by omega))).elim
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
 ·have h:=congrArg (·.coeff (i-1)) yd
  rw[coeff_derivative,←Nat.cast_succ,show Nat.succ (i-1)=i by omega,CharTwo.natCast_eq_mod,
    show i%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show i-1+1=i by omega] at h
  exact h
end ufD
end Od
end
end
section
set_option maxHeartbeats 1700000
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
namespace ufD
local notation "V("y")" => eval₂RingHom φ y
structure aQ6 (d:Om E) (h f:BiPoly K) (r μ b:K[X]) (y:E) (D ws R W:ℕ) where
 a:K[X]
 e:K[X]
 g:K[X]
 bd:b.natDegree≤ D
 ad:a.natDegree≤ ws-D
 ed:e.natDegree≤ R+D
 gd:g.natDegree≤ W+3*D
 ae:φ r*φ a=φ b*(y+φ μ)
 er:φ r^4*φ e=φ b^6*V(y) (R51 h f)
 gw:φ r^12*φ g=φ b^16*uiC h f d y
variable {h f:BiPoly K} {r μ b:K[X]} {y:FractionRing K[X]} {D ws R W:ℕ}
variable (u:aQ6 d h f r μ b y D ws R W)
def MS (D a R W n M j k L:ℕ) (A:BiPoly K):Prop:=
 n+3*k+8*j≤ M∧∀ l≤ n,A.coeff (2*l)≠0 →
  (A.coeff (2*l)).natDegree+2*l*(a-D)+2*(M-l-3*k-8*j)*D+k*(R+D)+j*(W+3*D)≤2*L+12*D
include u in
theorem aQ6.clear (n M j k L i:ℕ) (A:BiPoly K) (H:i≤ j)
  {t:K[X]} (C:t∣b)
  (B:∀l≤n,t^(2*(68-(n-l)))∣A.coeff (2*l))
  (pay:MS D ws R W n M j k L A):
  ∃ G:K[X],t^(2*68)∣G ∧
   φ G*(φ r)^(2*(M-6*i))=(φ b)^(2*(M-8*i))*V(y) (bgG r μ n (M-6*j-2*k) A) *
    V(y) (R51 h f)^k*(uiC h f d y)^(j-i):=by
 let T:=fun l:ℕ=> A.coeff (2*l)*u.a^(2*l)*b^(2*(M-l-3*k-8*j))*u.e^k*u.g^(j-i)
 refine ⟨∑ l∈Finset.range (n+1),T l,?_,?_⟩
 ·refine Finset.dvd_sum ?_
  intro l x
  have z:=Nat.le_of_lt_succ (Finset.mem_range.mp x)
  have m:=pay.1
  have o:2*68≤2*(68-(n-l))+2*(M-l-3*k-8*j):=by omega
  apply (pow_dvd_pow t o).trans
  rw[pow_add]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul
   (dvd_mul_of_dvd_left (B l z) _) (pow_dvd_pow_of_dvd C _)) _) _
 ·rw [map_sum, Finset.sum_mul, eval₂_turn, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l x
  dsimp only [T]
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  have m:=pay.1
  have z:=Nat.le_of_lt_succ (Finset.mem_range.mp x)
  have q:2*(M-6*i)=2*l+4*k+12*(j-i)+2*(M-6*j-2*k-l):=by omega
  have c:2*(M-8*i)=2*l+6*k+16*(j-i)+2*(M-l-3*k-8*j):=by omega
  rw[q,c]
  simp only[pow_add]
  calc
   _=φ (A.coeff (2*l))*(φ r)^(2*(M-6*j-2*k-l))*(φ b)^(2*(M-l-3*k-8*j)) *
      (φ r*φ u.a)^(2*l)*((φ r)^4*φ u.e)^k*((φ r)^12*φ u.g)^(j-i):=by
     simp only[mul_pow,←pow_mul];ring
   _=_:=by
    have s:=aQ6.er u
    have w:=aQ6.gw u
    have v:=u.ae
    rw[v,s,w]
    simp only[mul_pow,←pow_mul]
    ring
end ufD
end Od
end
end
section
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
namespace ufD
structure agW where
 D:ℕ
 ws:ℕ
 R:ℕ
 W:ℕ
 M:ℕ
 L:ℕ
 n:Fin 3→Fin 2→ℕ
 P:Fin 3→Fin 2→ℕ
 aIp:2*D≤ ws
 room:3*(W+3*D)≤2*L+12*D
 den: ∀j k,n j k+3*k.val+32*j.val≤ M
 fit: ∀j k,n j k*(ws-2*D)≤ P j k
 pay: ∀j k,2*P j k+2*M*D+4*j.val*W+k.val*R ≤
    2*L+12*D+(52*j.val+5*k.val)*D
namespace agW
variable (b:agW)
abbrev space (K:Type):=(j:Fin 3)→(k:Fin 2)→
 (l:Fin (b.n j k+1))→ Fin (b.P j k+1-l.val*(b.ws-2*b.D))→ K
private theorem total {n D p:ℕ} (h:n*D≤ p):
  (∑ l:Fin (n+1),(p+1-l.val*D))=(n+1)*(p+1)-((n+1)*n/2)*D:=by
 have a:(∑ l:Fin (n+1),(p+1-l.val*D)) + ∑ l:Fin (n+1),l.val*D=(n+1)*(p+1):=by
  have c:(n+1)*(p+1)=∑ _l:Fin (n+1),(p+1):=by simp
  rw[←Finset.sum_add_distrib,c]
  apply Finset.sum_congr rfl
  intro l b
  exact Nat.sub_add_cancel ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ l.isLt)).trans (Nat.le_succ_of_le h))
 rw[←Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun l:ℕ=>l),Finset.sum_range_id,Nat.add_sub_cancel] at a
 omega
def count:= ∑ j,∑ k,((b.n j k+1)*(b.P j k+1)-((b.n j k+1)*b.n j k/2)*(b.ws-2*b.D))
omit [CharP K 2] in
theorem dim:Module.finrank K (b.space K)=b.count:=by
 unfold space count
 rw[Module.finrank_pi_fintype]
 apply Finset.sum_congr rfl
 intro j a
 rw[Module.finrank_pi_fintype]
 apply Finset.sum_congr rfl
 intro k c
 rw[Module.finrank_pi_fintype]
 simp only[Module.finrank_pi,Fintype.card_fin]
 exact total (b.fit j k)
end agW
section
variable {R:Type} [CommRing R] {n:ℕ}
def stream (a:Fin n→ R):R[X]:= ∑i,C (a i)*X^(2*i.val)
theorem cMi (a:Fin n→ R) (i:Fin n):(stream a).coeff (2*i.val)=a i:=by
 rw[stream,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
   coeff_C_mul_X_pow,if_pos rfl]
 intro j _ b
 rw[coeff_C_mul_X_pow,if_neg (by omega)]
theorem epW (a:Fin n→ R):(stream a).natDegree≤2*(n-1):=by
 refine natDegree_sum_le_of_forall_le _ _ ?_
 intro i _
 exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
theorem iB0 (a b:Fin n→ R):
  stream (fun i=>a i+b i)=stream a+stream b:=by
 simp only[stream,map_add,add_mul,Finset.sum_add_distrib]
theorem iB1 (c:R) (a:Fin n→ R):
  stream (fun i=>c*a i)=C c*stream a:=by
 simp only[stream,map_mul,Finset.mul_sum,mul_assoc]
theorem hS8 [CharP R 2] (a:Fin n→ R):(stream a).derivative=0:=by
 rw[stream,map_sum]
 apply Finset.sum_eq_zero
 intro i _
 have s (p:R[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm _ p]
  exact CharTwo.add_self_eq_zero _
 rw[pow_mul',derivative_mul,derivative_C,s,zero_mul,mul_zero,add_zero]
end
namespace agW
variable (b:agW)
def base (j:Fin 3) (k:Fin 2):b.space K→ₗ[K] BiPoly K where
 toFun:=fun u=> stream fun l=>stream (u j k l)
 map_add':=by
  intro u v
  change stream (fun l=>stream (fun i=>u j k l i+v j k l i))=_
  simp only[iB0]
 map_smul':=by
  intro c u
  rw[RingHom.id_apply,ufD.a8T]
  change stream (fun l=>stream (fun i=>c*u j k l i))=_
  simp only[iB1]
variable (j:Fin 3) (k:Fin 2) (u:b.space K)
theorem fSx:(b.base j k u).natDegree≤2*b.n j k:=by
 exact epW _
theorem f0l:KN (b.base j k u)=0:=by
 let A:=fun l=>C (stream (u j k l))*X^(2*l.val)
 suffices a:∀s,KN (∑ l∈s,A l)=0 from a _
 intro s
 induction s using Finset.induction_on with
 | empty=> simp[a2v]
 | @insert l s hl ih=>
  rw[Finset.sum_insert hl,aEX,ih,add_zero]
  unfold A
  rw[ar0,dxC,hS8,map_zero,pow_mul',brd,zero_mul,mul_zero,add_zero]
theorem fNH:MS b.D b.ws b.R b.W (b.n j k) b.M (4*j.val) k.val b.L (b.base j k u):=by
 refine ⟨by have:=b.den j k;omega,?_⟩
 intro l d _
 let a:Fin (b.n j k+1):=⟨l,Nat.lt_succ_of_le d⟩
 have e:(b.base j k u).coeff (2*l)=stream (u j k a):=cMi _ a
 rw[e]
 have c:=(epW (u j k a))
 have p:=b.pay j k
 have s:=b.den j k
 have g:=b.fit j k
 have f:=Nat.mul_le_mul_right (b.ws-2*b.D) d
 have m:=b.aIp
 change _≤2*(b.P j k+1-l*(b.ws-2*b.D)-1) at c
 rw[Nat.sub_sub,Nat.add_sub_add_right] at c
 have h:l≤ b.M:=by omega
 have o:3*k.val≤ b.M-l:=by omega
 have q:8*(4*j.val)≤ b.M-l-3*k.val:=by omega
 have r:b.D≤ b.ws:=by omega
 zify [f.trans g,m,r,h,o,q] at c p ⊢
 linear_combination c+p
def Bk (b:agW) (r μ:K[X]) (j:Fin 3) (k:Fin 2):b.space K→ₗ[K] BiPoly K:=
 (bgG r μ (b.n j k) (b.M-24*j.val-2*k.val)).comp (b.base j k)
theorem clean (b:agW) (r μ:K[X]) (j:Fin 3) (k:Fin 2) (u:b.space K):
  KN (b.Bk r μ j k u)=0∧(b.Bk r μ j k u).derivative=0:=
 iID _ _ _ _ _ (b.f0l _ _ _)
theorem deg (b:agW) (r μ:K[X]) (j:Fin 3) (k:Fin 2) (u:b.space K):
  (b.Bk r μ j k u).natDegree≤2*b.n j k:=
 iPB _ _ _ _ _
theorem b1Y (b:agW) (r μ:K[X]) (a:r≠0) (j:Fin 3) (k:Fin 2) (u:b.space K)
  (zero:b.Bk r μ j k u=0):u j k=0:=by
 have h:=iPC r μ _ _ _ a (b.fSx j k u) (hS8 _) zero
 funext l i
 have v:stream (u j k l)=0:=by
  have e:(b.base j k u).coeff (2*l.val)=stream (u j k l):=cMi _ l
  rw[h,coeff_zero] at e
  exact e.symm
 have e:=cMi (u j k l) i
 rw[v,coeff_zero] at e
 exact e.symm
def bcb (b:agW) (h f:BiPoly K) (r μ:K[X]) (j:Fin 3):
  b.space K→ₗ[K] BiPoly K where
 toFun:=fun u=>b.Bk r μ j 0 u+R51 h f*b.Bk r μ j 1 u
 map_add':=by intro a d;rw[map_add,map_add,mul_add];ring
 map_smul':=by
  intro a u
  rw[RingHom.id_apply,map_smul,map_smul,ufD.a8T,ufD.a8T,ufD.a8T];ring
def family (b:agW) (h f:BiPoly K) (r μ:K[X]):uoK K (b.space K):=
 ⟨b.bcb h f r μ 1,b.bcb h f r μ 0,b.bcb h f r μ 2⟩
end agW
end ufD
end Od
end
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end UnitBlockDarbouxMotionLayout51

section UnitBlockDarbouxOrdersValue51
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
namespace ufD
open Module
variable {L:Type} [Field L] [Algebra K L]
namespace agW
variable (q:agW)
def cue (a:q.space K):q.space L:=fun j k l i=>algebraMap K L (a j k l i)
def cce (p:L→ₗ[K]K) (a:q.space L):q.space K:=fun j k l i=>p (a j k l i)
def bPR (U:Submodule L (q.space L)):Submodule K (q.space K):=
 Submodule.span K {v | ∃a∈U,∃p:L→ₗ[K]K,v=q.cce p a}
omit [CharP K 2] in
theorem hO4 (U:Submodule L (q.space L)):
  finrank L U≤finrank K (q.bPR (K:=K) U):=by
 let V:=q.bPR (K:=K) U
 let B:=Module.finBasis K V
 let A:=fun i=>q.cue (L:=L) (B i).val
 let W:=Submodule.span L (Set.range A)
 have h (v:q.space K) (hv:v∈V):q.cue (L:=L) v∈W:=by
  let x:V:=⟨v,hv⟩
  have e:q.cue v=∑i,algebraMap K L (B.repr x i) • A i:=by
   funext j k l t
   have s:=congrArg (fun z:V=>z.val j k l t) (B.sum_repr x)
   simp only[Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul] at s
   simp only[cue,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A]
   change algebraMap K L (x.val j k l t)=_
   rw[←s,map_sum]
   simp only[map_mul]
  rw[e]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))
 have m:U≤ W:=by
  intro a g
  let b:=Basis.ofVectorSpace K L
  let J:=Finset.univ.biUnion fun j=>Finset.univ.biUnion fun k=>
    Finset.univ.biUnion fun l=>Finset.univ.biUnion fun t=>
      (b.repr (a j k l t)).support
  have e:a=∑i∈J,b i • q.cue (L:=L) (q.cce (b.coord i) a):=by
   funext j k l t
   have c:=b.linearCombination_repr (a j k l t)
   rw[Finsupp.linearCombination_apply,Finsupp.sum] at c
   have f:(b.repr (a j k l t)).support⊆J:=by
    intro i d
    unfold J
    simp only[Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨j,k,l,t,d⟩
   rw[Finset.sum_subset f (by intro i _ d;rw[Finsupp.notMem_support_iff.mp d,zero_smul])] at c
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cue,cce]
   refine c.symm.trans (Finset.sum_congr rfl ?_)
   intro i _
   rw[Algebra.smul_def,mul_comm]
   rfl
  rw[e]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _
    (h _ (Submodule.subset_span ⟨a,g,b.coord i,rfl⟩)))
 exact (Submodule.finrank_mono m).trans ((finrank_span_le_card _).trans (by
  rw[Set.toFinset_card];exact (Fintype.card_range_le _).trans (Fintype.card_fin _).le))
end agW
section
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
section
def awl (K L:Type) [Field K] [Field L] [Algebra K L]:FractionRing K[X]→+*FractionRing L[X]:=
 IsFractionRing.lift (g:=(algebraMap L[X] (FractionRing L[X])).comp (mapRingHom (algebraMap K L))) (by
   intro a b h;exact Polynomial.map_injective _ (algebraMap K L).injective ((IsFractionRing.injective L[X] (FractionRing L[X])) h))
omit [CharP K 2] in
theorem unS (a:K[X]):awl K L (φ a)=ψ (μ a):=
 by
  unfold awl
  exact IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=(ψ).comp μ) (by intro a b h;exact Polynomial.map_injective _ (algebraMap K L).injective ((IsFractionRing.injective L[X] (FractionRing L[X])) h)) a
def a9B (p:L→ₗ[K]K) (a:L[X]):= ∑i∈a.support,monomial i (p (a.coeff i))
variable (p:L→ₗ[K]K)
omit [CharP K 2] in
theorem u8n (a:L[X]) (i:ℕ):(a9B p a).coeff i=p (a.coeff i):=by
 rw[a9B,finsetSum_coeff,Finset.sum_eq_single i,coeff_monomial,Finsupp.single_eq_same]
 ·intro j _ b
  rw[coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm b)]
 ·intro c
  rw[notMem_support_iff.mp c,map_zero,map_zero,coeff_zero]
omit [CharP K 2] in
theorem cQg (a:K[X]) (b:L[X]):a9B p (μ a*b)=a*a9B p b:=by
  apply Polynomial.ext
  intro i
  rw[u8n,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j c
  rw[show μ a=a.map ι from rfl,coeff_map,u8n,←Algebra.smul_def,map_smul,smul_eq_mul]
omit [CharP K 2] in
theorem iBr (a b:L[X]):a9B p (a+b)=a9B p a+a9B p b:=by
  apply Polynomial.ext
  intro i
  rw[u8n,coeff_add,map_add,coeff_add,u8n,u8n]
omit [CharP K 2] in
theorem uBFu:a9B p 0=0:=by simp[a9B]
omit [CharP K 2] in
theorem iBs {a:K[X]} {b:L[X]} (d:μ a∣b):a∣a9B p b:=by
  obtain ⟨c,rfl⟩:=d
  exact ⟨_,cQg _ _ _⟩
def aO9 (p:L→ₗ[K]K) (x:EL) (y:E):Prop:=
 ∃ (z:L[X]) (b:K[X]),b≠0∧ψ z=ψ (μ b)*x∧φ (a9B p z)=φ b*y
variable {p} {x x':FractionRing L[X]} {y y':FractionRing K[X]}
omit [CharP K 2] in
theorem aO9.Bk (p:L→ₗ[K]K) (a:L[X]):aO9 p (ψ a) (φ (a9B p a)):=
 ⟨a,1,one_ne_zero,by rw[map_one,map_one,one_mul],by rw[map_one,one_mul]⟩
omit [CharP K 2] in
theorem aO9.add (a:aO9 p x y) (b:aO9 p x' y'):aO9 p (x+x') (y+y'):=by
  obtain ⟨z,c,j,d,f⟩:=a
  obtain ⟨w,e,k,g,h⟩:=b
  refine ⟨μ e*z+μ c*w,c*e,mul_ne_zero j k,?_,?_⟩
  ·rw[map_add,map_mul,map_mul,map_mul,map_mul,d,g];ring
  ·rw[iBr,cQg,cQg,map_add,map_mul,map_mul,map_mul,f,h];ring
omit [CharP K 2] in
theorem aO9.scale (a:aO9 p x y) (t:E):aO9 p (awl K L t*x) (t*y):=by
  obtain ⟨z,c,g,d,f⟩:=a
  obtain ⟨w,e,h,rfl⟩:=IsFractionRing.div_surjective K[X] t
  have b:e≠0:=nonZeroDivisors.ne_zero h
  have k:φ e≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr b
  have j:ψ (μ e)≠0:=by
   rw[←unS];exact (_root_.map_ne_zero _).mpr k
  refine ⟨μ w*z,c*e,mul_ne_zero g b,?_,?_⟩
  ·rw[map_mul,map_mul,map_mul,map_div₀,unS,unS,d]
   field_simp
  ·rw[cQg,map_mul,map_mul,f]
   field_simp
omit [CharP K 2] in
theorem aO9.times (a:aO9 p x y) (t:E):aO9 p (x*awl K L t) (y*t):=by
  rw[mul_comm,mul_comm y];exact a.scale t
omit [CharP K 2] in
theorem aO9.sum {I:Type} (s:Finset I) (a:I→ EL) (b:I→ E)
  (h:∀j∈s,aO9 p (a j) (b j)):
  aO9 p (∑j∈s,a j) (∑j∈s,b j):=by
 induction s using Finset.induction_on with
 | empty=> simpa [uBFu] using aO9.Bk p 0
 | @insert j s hj ih=>
  rw[Finset.sum_insert hj,Finset.sum_insert hj]
  exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun l c=> h l (Finset.mem_insert_of_mem c)))
omit [CharP K 2] in
theorem aO9.recover {g:L[X]} (h:aO9 p (ψ g) y):φ (a9B p g)=y:=by
 obtain ⟨z,c,d,a,b⟩:=h
 rw[←map_mul] at a
 rw[IsFractionRing.injective _ _ a,cQg,map_mul] at b
 exact mul_left_cancel₀ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr d) b
end
section
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
omit [CharP K 2] in
theorem urU (y:E) (A:BiPoly K):
  awl K L (φ(y) A)=ψ(awl K L y) (A.map μ):=by
  induction A using Polynomial.induction_on' with
  | add a b ha hb=> rw[map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n a=>
   rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,evC,evX,map_mul,map_pow,unS,
     Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,evC,evX]
omit [CharP K 2] in
theorem b4o (A:BiPoly K):(KN A).map μ=KN (A.map μ):=by
 apply Polynomial.ext
 intro i
 rw[coeff_map,coeff_dXBi,coeff_dXBi,coeff_map]
 exact (derivative_map _ ι).symm
omit [CharP K 2] in
theorem i9J (A:BiPoly K):(ayn A).map μ=ayn (A.map μ):=by
 apply Polynomial.ext
 intro i
 rw[coeff_map,upm,upm,coeff_map]
 exact (hasseDeriv_map ι _ _).symm
omit [CharP K 2] in
theorem fjp (h f:BiPoly K):(R51 h f).map μ=R51 (h.map μ) (f.map μ):=by
 have x:μ X=X:=map_X _
 simp only[R51,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,x,b4o]
omit [CharP K 2] in
theorem k2o (h f:BiPoly K):(S51 h f).map μ=S51 (h.map μ) (f.map μ):=by
 simp only[S51,J51,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,fjp,b4o,
   i9J,←derivative_map,←hasseDeriv_map]
variable [CharP L 2] {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
include N NL
theorem cK7 (y:E):
  awl K L (d.d1 y)=dL.d1 (awl K L y) ∧
  awl K L (d.d2 y)=dL.d2 (awl K L y):=by
 obtain ⟨a,b,m,e⟩:=IsFractionRing.div_surjective K[X] y
 have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr
    (nonZeroDivisors.ne_zero m)
 have c:φ b*y=φ a:=by rw[←e,mul_div_cancel₀ _ n]
 have j:ψ (μ b)*awl K L y=ψ (μ a):=by
  rw[←unS,←unS,←map_mul,c]
 have l:ψ (μ b)≠0:=by rw[←unS];exact (_root_.map_ne_zero _).mpr n
 have k:=congrArg (awl K L) (congrArg d.d1 c)
 have f:=congrArg dL.d1 j
 rw[d.m1,N.map1,N.map1,map_add,map_mul,map_mul,unS,unS,unS] at k
 rw[dL.m1,NL.map1,NL.map1] at f
 simp only[coe_mapRingHom,hasseDeriv_map] at f
 have s:=mul_left_cancel₀ l (add_right_cancel (k.trans f.symm))
 refine ⟨s,?_⟩
 have g:=congrArg (awl K L) (congrArg d.d2 c)
 have h:=congrArg dL.d2 j
 rw[d.m2,N.map2,N.map1,N.map2] at g
 simp only[map_add,map_mul,unS,s] at g
 rw[dL.m2,NL.map2,NL.map1,NL.map2] at h
 simp only[coe_mapRingHom,hasseDeriv_map] at h
 exact mul_left_cancel₀ l (add_right_cancel (add_right_cancel (g.trans h.symm)))
theorem hyT (h f:BiPoly K) (y:E):
  awl K L (uiC h f d y)=uiC (h.map μ) (f.map μ) dL (awl K L y):=by
  simp only[uiC,Z,map_add,map_mul,map_pow,urU,k2o,(cK7 N NL y).2]
end
end
end ufD
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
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
namespace ufD
section
local notation "V("y")" => eval₂RingHom φ y
namespace agW
def dFt (q:agW) (t:K[X]) (a:q.space K):Prop:=
 ∀(j:Fin 3) (k:Fin 2) (l:ℕ),l≤q.n j k→
  t^(2*(68-(q.n j k-l)))∣(q.base j k a).coeff (2*l)
def Bounded (q:agW) (r b t:K[X]) (i:ℕ) (v:E):Prop:=
 ∃G:K[X],t^(2*68)∣G ∧
  φ G*φ r^(2*(q.M-24*i))=φ b^(2*(q.M-32*i))*v
variable {q:agW} {r b t:K[X]} {i:ℕ}
omit [CharP K 2] in
theorem Bounded.add {v z:E} (a:q.Bounded r b t i v) (c:q.Bounded r b t i z):
  q.Bounded r b t i (v+z):=by
 obtain ⟨A,d,e⟩:=a
 obtain ⟨C,f,g⟩:=c
 refine ⟨A+C,dvd_add d f,?_⟩
 rw[map_add,add_mul,e,g,mul_add]
variable {h f:BiPoly K} {μ:K[X]} {y:FractionRing K[X]}
variable (u:aQ6 d h f r μ b y q.D q.ws q.R q.W)
variable (a:q.space K) (tb:t∣b) (pd:q.dFt t a)
include u tb pd in
theorem mono (j:Fin 3) (k:Fin 2) (c:i≤ j.val):
  q.Bounded r b t i (V(y) (q.Bk r μ j k a)*V(y) (R51 h f)^k.val*(uiC h f d y)^(4*(j.val-i))):=by
 unfold Bounded Bk
 have h:=u.clear _ _ (4*j.val) k.val _ (4*i) _ (by omega) tb (pd j k) (q.fNH j k a)
 rw[show 6*(4*j.val)=24*j.val by ring,show 6*(4*i)=24*i by ring,show 8*(4*i)=32*i by ring,
    show 4*j.val-4*i=4*(j.val-i) by omega] at h
 simpa only [LinearMap.comp_apply,mul_assoc] using h
include u tb pd in
theorem part (j:Fin 3) (c:i≤ j.val):
  q.Bounded r b t i (V(y) (q.bcb h f r μ j a)*(uiC h f d y)^(4*(j.val-i))):=by
  have e:=(mono u a tb pd j 0 c).add (mono u a tb pd j 1 c)
  change q.Bounded r b t i
   (V(y) (q.Bk r μ j 0 a+R51 h f*q.Bk r μ j 1 a)*(uiC h f d y)^(4*(j.val-i)))
  rw[map_add,map_mul,add_mul,mul_comm (V(y) (R51 h f))]
  simpa only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] using e
theorem out (q:agW) {h f:BiPoly K} {r μ b:K[X]} {y:E}
  (u:aQ6 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (k:t∣b) (g:q.dFt t a):
  q.Bounded r b t 0 ((q.family h f r μ).out y (uiC h f d y) a):=by
 have c (j:Fin 3):=part (q:=q) u a k g j (Nat.zero_le _)
 have e:=((c 1).add (c 0)).add (c 2)
 simpa only [uoK.out,agW.family,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by rfl,
   Nat.sub_zero,mul_zero,mul_one,pow_zero,mul_one] using e
theorem four (q:agW) {h f:BiPoly K} {r μ b:K[X]} {y:E}
  (u:aQ6 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (g:t∣b) (c:q.dFt t a):
  q.Bounded r b t 1 ((q.family h f r μ).four y a):=by
 have e:=part (q:=q) u a g c 1 (i:=1) le_rfl
 simpa only [uoK.four,agW.family,Fin.val_one,Nat.sub_self,mul_zero,pow_zero,mul_one] using e
end agW
end
section
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
section
def b0w (r b T:K[X]) (c a:ℕ) (v:E):Prop:=
 ∃G:K[X],T^2∣G∧φ G*φ r^(2*c)=φ b^(2*a)*v
variable {r b T:K[X]} {mr mb:ℕ} {v v':FractionRing K[X]}
namespace agW
variable {q:agW} {i:ℕ}
end agW
end
section
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" => awl K L
variable [CharP L 2]
omit [CharP K 2] [CharP L 2] in
theorem iqp (p:L→ₗ[K]K) {n:ℕ} (a:Fin n→ L):
  a9B p (stream a)=stream (fun i=>p (a i)):=by
  apply Polynomial.ext
  intro i
  rw[u8n,stream,stream,finsetSum_coeff,finsetSum_coeff,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw[coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split<;>simp
namespace agW
variable (q:agW) (p:L→ₗ[K]K) (r m:K[X]) (a:q.space L)
variable (y z:FractionRing K[X]) (h f:BiPoly K)
theorem fND (j:Fin 3) (k:Fin 2):
  aO9 p (ψ(σ y) (q.Bk (μ r) (μ m) j k a)) (φ(y) (q.Bk r m j k (q.cce p a))):=by
  rw [Bk, Bk, LinearMap.comp_apply, LinearMap.comp_apply, eval₂_turn, eval₂_turn]
  apply aO9.sum
  intro i c
  have d:i< q.n j k+1:=Finset.mem_range.mp c
  let x:Fin (q.n j k+1):=⟨i,d⟩
  have f:(q.base j k a).coeff (2*i)=stream (a j k x):=cMi _ x
  have e:(q.base j k (q.cce p a)).coeff (2*i)=stream (fun t=> p (a j k x t)):=cMi _ x
  rw[f,e,←iqp]
  have b:=((aO9.Bk p (stream (a j k x))).times ((φ r)^(2*(q.M-24*j.val-2*k.val-i)))).times
   ((y+φ m)^(2*i))
  rw[map_pow,map_pow,map_add,unS,unS] at b
  exact b
theorem fmV (j:Fin 3):
  aO9 p (ψ(σ y) (q.bcb (h.map μ) (f.map μ) (μ r) (μ m) j a))
    (φ(y) (q.bcb h f r m j (q.cce p a))):=by
  have b:=(q.fND p r m a y j 1).scale (φ(y) (R51 h f))
  rw[urU,fjp] at b
  have s:=(q.fND p r m a y j 0).add b
  simpa only [bcb,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_mul] using s
def constraints (q:agW) (h f:BiPoly K) (r m b T₀ c:K[X]) (y z:E) (a:q.space K):=
 let F:=q.family h f r m
 b0w r b T₀ q.M q.M (F.out y z a) ∧
 b0w r b c (q.M-24) (q.M-32) (F.four y a)
variable (b T₀ T₁:K[X])
end agW
end
end
end ufD
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
section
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
section
def row (F:Box K M) (u:M) (y R:E) (i:Fin 3):=
 V(y) (F i 0 u)+V(y) (F i 1 u)*R
def awT (F:Box K M) (u:M) (y R a:E):Fin 2→ E:=
 ![row F u y R 0+row F u y R 1*a^4+row F u y R 2*a^8,row F u y R 1]
omit [FiniteDimensional K M] in
theorem iHU (F:Box K M) (u:M) (y R:E) (W:BiPoly K) (i:Fin 3):
  row (second F W) u y (R+V(y) W) i=row F u y R i:=by
 simp only[row,second,Matrix.cons_val_zero,Matrix.cons_val_one,
  LinearMap.add_apply,u8k,map_add,map_mul]
 linear_combination (V(y) W*V(y) (F i 1 u))*CharTwo.two_eq_zero (R:=E)
omit [CharP K 2] [FiniteDimensional K M] in
theorem iOQ (F:Box K M) (u:M) (y R:E) (G:BiPoly K):
  row (first F G) u y R =
   ![row F u y R 0+row F u y R 1*V(y) G^4+row F u y R 2*V(y) G^8,
    row F u y R 1,row F u y R 2]:=by
 funext i
 fin_cases i<;>simp[first,row,u8k]<;>ring
omit [FiniteDimensional K M] in
theorem fRz (F:Box K M) (u:M) (y R a:E) (G:BiPoly K):
  awT (first F G) u y R (a+V(y) G)=awT F u y R a:=by
 rw[awT,awT,iOQ]
 generalize V(y) G=q
 generalize row F u y R 0=A
 generalize row F u y R 1=B
 generalize row F u y R 2=C
 funext i
 fin_cases i<;>simp
 rw[show (a+q)^4=a^4+q^4 by rw[show (4:ℕ)=2^2 by decide,add_pow_char_pow],
    show (a+q)^8=a^8+q^8 by rw[show (8:ℕ)=2^3 by decide,add_pow_char_pow]]
 linear_combination (B*q^4+C*q^8)*CharTwo.two_eq_zero (R:=E)
omit [FiniteDimensional K M] in
theorem fPm (F:Box K M) (u:M) (y R a:E) (G W:BiPoly K):
  awT (center F G W) u y (R+V(y) W) (a+V(y) G)=awT F u y R a:=by
 rw[center,fRz]
 simp only[awT,iHU]
end
section
def ag3 (F:Box K M) (H R:BiPoly K):Box K M:=
 ![![F 0 0+scale (H^4*R^4) (F 1 0)+scale (H^8*R^8) (F 2 0),
   F 0 1+scale (H^4*R^4) (F 1 1)+scale (H^8*R^8) (F 2 1)],
  F 1,F 2]
omit [FiniteDimensional K M] in
theorem aXe.ag3 {F:Box K M} (h:aXe F) (R:BiPoly K) (e:∃W:BiPoly K,A=W^2):
  aXe (SV.ag3 F A R):=by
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
theorem iYA (F:Box K M) (H R:BiPoly K) (u:M) (y:E):
  row (ag3 F H R) u y (V(y) R)=row (first F (H*R)) u y (V(y) R):=by
 funext i
 fin_cases i<;>simp[ag3,row,first,u8k]<;>ring
omit [FiniteDimensional K M] in
theorem fUA (F:Box K M) (H R:BiPoly K) (u:M) (y w:E):
  awT (ag3 F H R) u y (V(y) R) (w+V(y) (H*R))=awT F u y (V(y) R) w:=by
 rw[←fRz F u y (V(y) R) w (H*R),awT,awT,iYA]
end
end SV
end Od
end
end
section
set_option maxHeartbeats 180000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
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
 obtain ⟨a,b,d,x⟩:=h
 have e:b≠0:=by intro z;rw[z,eval_zero] at d;contradiction
 have c:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr e
 refine ⟨φ a/φ b,⟨a,b,d,by rw[pow_zero,one_mul,mul_div_cancel₀ _ c]⟩,?_⟩
 apply mul_left_cancel₀ c
 rw[x,map_mul _ (X^k),mul_left_comm,mul_div_cancel₀ _ c]
omit [CharP K 2] in
theorem iVu (P:K[X]) (k:ℕ) (u z:E) (t:u-φ P=φ (X^k)*z) (A:BiPoly K):
  V(z) (RG P k A)=V(u) A:=by
  rw[aQ0]
  induction A using Polynomial.induction_on with
  | C a=>rw[C_comp,evC,evC]
  | add a b x y=>rw[add_comp,map_add,x,y,map_add]
  | monomial n a _=>
   have c:V(z) (C P+C (X^k)*X)=u:=by rw[map_add,map_mul,evC,evC,evX,←t,add_sub_cancel]
   rw[mul_comp,pow_comp,C_comp,X_comp,map_mul,map_mul,evC,evC,map_pow (V(z)),
    map_pow (V(u)),evX,c]
omit [CharP K 2] in
theorem byK {P:K[X]} (f:order P k i A) (h:high k (u-φ P)):
  high i (V(u) A):=by
 obtain ⟨z,b,t⟩:=h.split
 rw[←iVu P k u z t A]
 rw[order] at f
 rcases f with ⟨B,a⟩
 rw[a,map_mul,evC]
 have v:high (i+0) (φ (X^i)*V(z) B):=(auu (K:=K) i).mul (b.ev B)
 rw[Nat.add_zero] at v
 exact v
end high
end SV
end Od
end
end
section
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
variable {F:Box K M} {P:K[X]} {u:M} {k m t r:ℕ}
variable {y U V₀:FractionRing K[X]}
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.row (a:target F P k m t r u)
  (b:high k (y-φ P)) (c:high (2*r) U) (i:Fin 3):
  high (2*(m-4*i.val*t)) (SV.row F u y U i):=by
 have x:=high.byK (a i 0) b
 have z:=(high.byK (a i 1) b).mul c
 rw[SV.row]
 simp only[bgX,Fin.val_zero,Fin.val_one,zero_mul,one_mul] at x z
 exact (x.down (by omega)).add (z.down (by omega))
omit [CharP K 2] [FiniteDimensional K M] in
theorem target.done (a:target F P k m t r u)
  (c:high k (y-φ P)) (b:high (2*r) U) (e:high (2*t) V₀):
  ∀j:Fin 2,high (2*(m-4*j.val*t)) (awT F u y U V₀ j):=by
 have f:=a.row c b 0
 have d:=a.row c b 1
 have g:=a.row c b 2
 norm_num at f d g
 intro j
 fin_cases j
 ·norm_num[awT]
  exact (f.add ((d.mul (e.pow 4)).down (by omega))).add
   ((g.mul (e.pow 8)).down (by omega))
 ·norm_num[awT]
  exact d
omit [FiniteDimensional K M] in
theorem aJ8.finish (p:aJ8 K) (a:p.bSS F u)
  (d:high p.depth (y-φ p.P)) (b:high (2*p.r) (U+V(y) p.W))
  (c:high (2*p.t) (V₀+V(y) p.G)):
  ∀j:Fin 2,high (2*(p.mass-4*j.val*p.t)) (awT F u y U V₀ j):=by
 intro j
 rw[←fPm F u y U V₀ p.G p.W]
 exact target.done a d b c j
end SV
end Od
end
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end UnitBlockDarbouxOrdersValue51

section UnitBlockDarbouxTiltPeak51
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
section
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
structure bm7 (K:Type) [Field K] (I:Type) where
 rows:Finset I
 prev:I→ aJ8 K
 node:I→ aJ8 K
 link: ∀i∈rows,(prev i).link (node i)
 before: ∀i∈rows,(prev i).mass=0∨∃j∈rows,node j=prev i
 H:BiPoly K
 sq: ∃W:BiPoly K,H=W^2
namespace bm7
variable {I:Type} (p:bm7 K I)
def cost:= ∑i∈p.rows,(p.prev i).charge (p.node i)
def cxW (R:BiPoly K) (y z:E) (m t:ℕ):=
 ∃i∈p.rows,let s:=p.node i
  s.mass=m∧s.t=t∧high s.depth (y-φ s.P) ∧
  high (2*s.r) (V(y) R+V(y) s.W)∧high (2*s.t) (z+V(y) (p.H*R)+V(y) s.G)
theorem a2o (F:Box K M) (g:aXe F) (R:BiPoly K):
  azi K p.cost (fun u=>∀(y z:E) (m t:ℕ),p.cxW R y z m t→
   ∀j:Fin 2,high (2*(m-4*j.val*t)) (awT F u y (V(y) R) z j)):=by
 refine (i8r p.rows p.prev p.node (ag3 F p.H R)
  (g.ag3 R p.sq) p.link p.before).map ?_
 intro u e y z m t a j
 obtain ⟨i,b,rfl,rfl,f,c,d⟩:=a
 rw[←fUA F p.H R u y z]
 exact (p.node i).finish (e i b) f c d j
end bm7
end SV
end Od
end
end
section
set_option maxHeartbeats 90000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}
omit [CharP K 2] in
theorem cancel {b:K[X]} (d:b.eval 0≠0) (h:high i (φ b*u)):high i u:=by
 obtain ⟨a,c,f,e⟩:=h
 exact ⟨a,c*b,by rw[eval_mul];exact mul_ne_zero f d,by rw[map_mul,mul_assoc,e]⟩
omit [CharP K 2] in
theorem sub (a:high i u) (b:high i v):high i (u-v):=by
 obtain ⟨c,e,f,y⟩:=b
 have d:high i (-v):=⟨-c,e,f,by rw[mul_neg,y,mul_neg,map_neg]⟩
 rw[sub_eq_add_neg];exact a.add d
omit [CharP K 2] in
include N in
theorem cKO (h:high 0 u):high 0 (d.d1 u):=by
 obtain ⟨a,b,c,e⟩:=h
 rw[pow_zero,one_mul] at e
 have z:=congrArg d.d1 e
 rw[d.m1,N.map1,N.map1] at z
 apply cancel c
 rw[eq_sub_of_add_eq z]
 have j:high 0 u:=⟨a,b,c,by rw[e,pow_zero,one_mul]⟩
 have f:=basic (hasseDeriv 1 a)
 have g:=(basic (hasseDeriv 1 b)).mul j
 exact f.sub g
omit [CharP K 2] in
include N in
theorem eaV (h:high 0 u):high 0 (d.d2 u):=by
 obtain ⟨a,b,c,e⟩:=h
 have f:high 0 u:=⟨a,b,c,e⟩
 have z:=congrArg d.d2 e
 rw[d.m2,N.map2,N.map1,N.map2] at z
 apply cancel c
 rw[eq_sub_of_add_eq (eq_sub_of_add_eq z)]
 have g:=basic (hasseDeriv 2 (X^0*a))
 have j:=(basic (hasseDeriv 2 b)).mul f
 have k:=(basic (hasseDeriv 1 b)).mul (cKO N f)
 exact (g.sub j).sub k
omit [CharP K 2] in
theorem eKS (i j:ℕ):high (i-j) (φ (hasseDeriv j (X^i))):=by
 have c:(X:K[X])^(i-j)∣hasseDeriv j (X^i):=by
  rw[X_pow_dvd_iff]
  intro t a
  rw[hasseDeriv_coeff,coeff_X_pow,ite_eq_right (by omega)]
  simp
 obtain ⟨r,e⟩:=c
 exact ⟨r,1,by rw[eval_one];exact one_ne_zero,by rw[map_one,one_mul,e]⟩
omit [CharP K 2] in
include N in
theorem eKy (h:high i u):high (i-1) (d.d1 u):=by
 obtain ⟨z,c,t⟩:=h.split
 rw[t,d.m1,N.map1]
 have a:=((auu (K:=K) i).mul (cKO N c)).down (j:=i-1) (by omega)
 have b:=(eKS (K:=K) i 1).mul c
 rw[Nat.add_zero] at b
 exact a.add b
omit [CharP K 2] in
include N in
theorem eKz (h:high i u):high (i-2) (d.d2 u):=by
 obtain ⟨z,e,t⟩:=h.split
 rw[t,d.m2,N.map2,N.map1]
 have a:=((auu (K:=K) i).mul (eaV N e)).down (j:=i-2) (by omega)
 have b:=((eKS (K:=K) i 1).mul (cKO N e)).down (j:=i-2) (by omega)
 have c:=(eKS (K:=K) i 2).mul e
 rw[Nat.add_zero] at c
 exact (a.add b).add c
end high
end SV
end Od
end
end
section
set_option maxHeartbeats 250000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}
include N in
theorem bv9 (a:high (2*i+1) u) (f:d.d1 u=0):high (2*i+2) u:=by
 obtain ⟨z,g,t⟩:=a.split
 rw[t,pow_succ,map_mul φ,mul_assoc,show 2*i=i*2 by omega,pow_mul,map_pow φ,d.m1,d.sq1,zero_mul,
  add_zero] at f
 have c:φ (X:K[X])≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr X_ne_zero
 have b:φ (X^i)^2≠0:=by rw[map_pow];exact pow_ne_zero _ (pow_ne_zero _ c)
 have e:=(mul_eq_zero.mp f).resolve_left b
 rw[d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,one_mul] at e
 have v:high 1 z:=by
  rw[(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)]
  simpa only [pow_one] using ((auu (K:=K) 1).mul (cKO N g))
 rw[t]
 exact ((auu (K:=K) _).mul v).down (by omega)
include N in
theorem GW (a:high (4*i+2) u) (f:d.d2 u=0):high (4*i+4) u:=by
 obtain ⟨z,g,t⟩:=a.split
 rw[t,pow_add,map_mul φ,mul_assoc,show 4*i=i*4 by omega,pow_mul,map_pow φ,d.m2,
  (d.awO _).1,(d.awO _).2.1,zero_mul,zero_mul,add_zero,add_zero] at f
 have c:φ (X:K[X])≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr X_ne_zero
 have b:φ (X^i)^4≠0:=by rw[map_pow];exact pow_ne_zero _ (pow_ne_zero _ c)
 have e:=(mul_eq_zero.mp f).resolve_left b
 rw[map_pow,d.m2,d.sq1,d.sq2,N.map1,hasseDeriv_one,derivative_X,map_one,one_pow,one_mul,
  zero_mul,add_zero] at e
 have v:high 2 z:=by
  rw[(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)]
  simpa only [map_pow] using ((auu (K:=K) 2).mul (eaV N g))
 rw[t]
 exact ((auu (K:=K) _).mul v).down (by omega)
include N in
theorem even (a:high i u) (f:d.d1 u=0):high (2*((i+1)/2)) u:=by
 rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
 ·exact a.down (by omega)
 rw[e] at a
 exact (bv9 N a f).down (by omega)
include N in
theorem bgG (a:high (2*i) u) (f:d.d2 u=0):high (4*((i+1)/2)) u:=by
 rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
 ·exact a.down (by omega)
 rw[show 2*i=4*j+2 by omega] at a
 exact (GW N a f).down (by omega)
end high
end SV
end Od
end
end
section
set_option maxHeartbeats 280000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
def bnz (mode:Bool) (h:BiPoly K):=if mode then (KN h)^2 else 0
def bth (mode:Bool) (h f W:BiPoly K):=
 if mode then (D51 h f W)^2 else (D51 h f W+KN h*W)^2
def aGF (k m:ℕ):=(m+k+1)/2
def bCd (mode:Bool) (m r:ℕ):=
 if mode then m+2*(r/2) else 2*((m+r)/2)
def align (d:Om E) (mode:Bool) (a b:E):=
 if mode then a^2*d.d2 b else a^2*d.d2 b+d.d1 a^2*b
variable {y u v:FractionRing K[X]} {i k m r:ℕ}
omit [CharP K 2] in
theorem iPo (mode:Bool) (h:BiPoly K): ∃A:BiPoly K,bnz mode h=A^2:=by
 cases mode
 ·exact ⟨0,by simp[bnz]⟩
 exact ⟨_,rfl⟩
omit [CharP K 2] in
theorem fQ8 (mode:Bool) (h f W:BiPoly K): ∃A:BiPoly K,bth mode h f W=A^2:=by
 cases mode<;>exact ⟨_,rfl⟩
include N in
theorem f0j (p:Plane51 h f) (dy:V(y) f=V(y) h*d.d1 y) (mode:Bool) (W:BiPoly K):
  uiC h f d y+V(y) (bnz mode h*R51 h f)+V(y) (bth mode h f W)=
   align d mode (V(y) h) (V(y) (R51 h f)+V(y) (W^2)):=by
 have a:=(chain N y h).1
 rw[p.hy,map_zero,mul_zero,add_zero] at a
 rw[esb N p y dy]
 cases mode
 ·simp only[align,bnz,bth,Bool.false_eq_true,ite_false,map_pow,zero_mul,map_zero,
   add_zero,map_add,map_mul,CharTwo.add_sq,evD N y dy,a,d.sq2]
  ring
 ·simp only[align,bnz,bth,ite_true,map_pow,map_add,map_mul,evD N y dy,d.sq2]
  linear_combination V(y) (KN h)^2*V(y) (R51 h f)*CharTwo.two_eq_zero (R:=E)
include N in
theorem iri (a b:E):d.d2 (align d false a b)=0:=by
 simp only[align,Bool.false_eq_true,ite_false,map_add,d.m2,d.sq1,d.sq2,(iter N b).2.1,
  (iter N a).1,zero_pow (by decide:2≠0),zero_mul,mul_zero,add_zero,zero_add,
  CharTwo.add_self_eq_zero]
include N in
theorem iDA (a:high m u) (b:high (2*r) v) (mode:Bool):
  high (2*bCd mode m r) (align d mode u v):=by
 cases mode
 ·have x:=(a.pow 2).mul (high.eKz N b)
  have z:=((high.eKy N a).pow 2).mul b
  have e:high (2*(m+r-1)) (align d false u v):=
   (x.down (by omega)).add (z.down (by omega))
  have y:=high.bgG N e (iri N _ _)
  simp only[bCd,Bool.false_eq_true,ite_false]
  exact y.down (by omega)
 ·have c:=high.eKz N b
  rw[show 2*r-2=2*(r-1) by omega] at c
  have x:=high.bgG N c (iter N v).2.1
  simp only[bCd,ite_true,align]
  exact ((a.pow 2).mul x).down (by omega)
include N in
theorem bdx (p:Plane51 h f) (dy:V(y) f=V(y) h*d.d1 y) (mode:Bool) (W:BiPoly K)
  (a:high m (V(y) h)) (b:high (m+k) (V(y) (R51 h f)+V(y) (W^2))):
  high (2*aGF k m) (V(y) (R51 h f)+V(y) (W^2)) ∧
  high (2*bCd mode m (aGF k m))
   (uiC h f d y+V(y) (bnz mode h*R51 h f)+V(y) (bth mode h f W)):=by
 have v:=high.even N b (by rw[map_add,f1T N p _ dy,map_pow,d.sq1,add_zero])
 rw[f0j N p dy]
 exact ⟨v,iDA N a v mode⟩
end SV
end Od
end
end
section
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
section
def b7f (P:K[X]):BiPoly K:=X+C P
def bRW (f h:BiPoly K) (P:K[X]):=f+C P.derivative*h
def correction (h f:BiPoly K) (P:K[X]):=
 R51 h f+C X*bRW f h P+b7f P*h+C X*b7f P*KN h
structure bef (h f:BiPoly K) (P:K[X]) (k m:ℕ):Prop where
 pk:0< k
 a:order P k m h
 b:order P k (m+k-1) (bRW f h P)
variable {P Q:K[X]} {i k m r:ℕ}
theorem fix (p:Plane51 h f) (P:K[X])
  (b:∀a:K[X],a.derivative=0→∃z,a=z^2):
  ∃W:BiPoly K,correction h f P=W^2:=by
 have e:(KN h).derivative=0:=by rw[←dxy,p.hy,a2v]
 apply uux b
 ·simp only[correction,b7f,bRW,map_add,(aRY p).2,derivative_mul,derivative_C,
   p.fy,p.hy,e,derivative_X,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add]
  linear_combination (h+C X*KN h)*CharTwo.two_eq_zero (R:=BiPoly K)
 ·have d:P.derivative.derivative=0:=by
   ext n
   rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
   rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with w|w
   ·rw[CharTwo.natCast_eq_mod (n+1),w,Nat.cast_zero,mul_zero]
   rw[CharTwo.natCast_eq_mod (n+1+1),w,Nat.cast_zero,mul_zero,zero_mul]
  simp only[correction,b7f,bRW,aEX,(aRY p).1,ar0,dxC,dxX,p.fx,
   d,dx2,derivative_X,map_zero,map_one,zero_mul,mul_zero,one_mul,add_zero,zero_add]
  linear_combination (f+C P.derivative*h+C X*C P.derivative*KN h+
   (X+C P)*KN h)*CharTwo.two_eq_zero (R:=BiPoly K)
omit [CharP K 2] in
theorem order.auu (P:K[X]) (k:ℕ):order P k 1 (C X):=by
 rw[order,aQ0,C_comp,pow_one]
theorem order.b7f (P:K[X]) (k:ℕ):order P k k (SV.b7f P):=by
 rw[order,aQ0,SV.b7f,add_comp,X_comp,C_comp,add_right_comm,
  CharTwo.add_self_eq_zero,zero_add]
 exact dvd_mul_right _ _
omit [CharP K 2] in
theorem cdiv (X A:BiPoly K) (b:Prime X) (m:ℕ) (a:X^m∣A^2):
  X^((m+1)/2)∣A:=by
 induction m using Nat.strong_induction_on generalizing A with
 | ind m ih=>
  by_cases z:m=0
  ·simp[z]
  have d:X∣A:=b.dvd_of_dvd_pow ((dvd_pow_self X z).trans a)
  by_cases o:m=1
  ·rw[o,show (1+1)/2=1 by decide,pow_one]
   exact d
  obtain ⟨B,rfl⟩:=d
  rw[show m=m-2+2 by omega,pow_add,mul_pow,mul_comm (X^(m-2))] at a
  have e:=ih (m-2) (by omega) B ((mul_dvd_mul_iff_left (pow_ne_zero 2 b.ne_zero)).mp a)
  rw[show (m+1)/2=(m-2+1)/2+1 by omega,pow_succ',mul_dvd_mul_iff_left b.ne_zero]
  exact e
omit [CharP K 2] in
theorem order.iIi (a:order P k m (A^2)):order P k ((m+1)/2) A:=by
 rw[order,cRy,map_pow] at a
 rw[order,map_pow]
 exact cdiv _ _ (Polynomial.prime_C_iff.mpr Polynomial.prime_X) m a
end
section
variable {P Q:K[X]} {i k m r:ℕ}
omit [CharP K 2] in
theorem eBw (A B:BiPoly K):
  KN (A.comp B)=(KN A).comp B+A.derivative.comp B*KN B:=by
 induction A using Polynomial.induction_on' with
 | add A H h t=>
  rw[add_comp,aEX,h,t,aEX,map_add,add_comp,add_comp]
  ring
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial]
  induction n with
  | zero=>
   rw[pow_zero,mul_one,C_comp,dxC,derivative_C,C_comp,zero_comp,zero_mul,add_zero]
  | succ n ih=>
   rw[pow_succ,←mul_assoc,mul_comp,X_comp,ar0,ih]
   conv_rhs=> rw[ar0,dxX,mul_zero,add_zero,derivative_mul,derivative_X,mul_one,
    mul_comp,X_comp,add_comp,mul_comp,X_comp]
   ring
omit [CharP K 2] in
theorem iVW (P:K[X]) (k:ℕ) (A:BiPoly K):
  (RG P k A).derivative=RG P k A.derivative*C (X^k):=by
 rw[aQ0,derivative_comp,derivative_add,derivative_C,derivative_mul,
  derivative_C,derivative_X,zero_mul,zero_add,zero_add,mul_one,aQ0,mul_comm]
def rot (A:BiPoly K):=C X*KN A
theorem f9g (p:Plane51 h f) (P:K[X]) (k:ℕ) (A:BiPoly K):
  C X*RG P k (D51 h f A) =
   RG P k h*rot (RG P k A)+rot (RG P k (R51 h f))*RG P k A.derivative:=by
 let W:=C P+C (X^k)*X
 rw[D51,map_add,cRx,cRx,rot,rot,aQ0 P k A,aQ0 P k (R51 h f),
  eBw,eBw,(aRY p).1,(aRY p).2]
 simp only[aQ0]
 linear_combination -(C X*h.comp W*A.derivative.comp W*KN W)*CharTwo.two_eq_zero (R:=BiPoly K)
omit [CharP K 2] in
theorem fS4 (a:h.derivative=0) (P:K[X]) (k:ℕ):
  rot (RG P k h)=C X*RG P k (KN h):=by
 rw[rot,aQ0,eBw,a,zero_comp,zero_mul,add_zero,aQ0]
omit [CharP K 2] in
theorem eyW (a:C (X^m)∣A):C (X^(m+1))∣rot A-(m:BiPoly K)*A:=by
 obtain ⟨B,rfl⟩:=a
 refine ⟨KN B,?_⟩
 have t:(X:K[X])*(X^m).derivative=(m:K[X])*X^m:=by
  cases m
  ·simp
  ·rw[derivative_X_pow,Nat.add_sub_cancel,pow_succ,map_natCast];ring
 have e:=congrArg (C:K[X]→+*BiPoly K) t
 rw[map_mul,map_mul,map_natCast] at e
 rw[rot,ar0,dxC,pow_succ,map_mul]
 linear_combination B*e
omit [CharP K 2] in
theorem dHN (a:C (X^m)∣A):C (X^m)∣rot A:=by
 have v:(C (X^m):BiPoly K)∣C (X^(m+1)):=
  by rw[pow_succ,map_mul];exact dvd_mul_right _ _
 have e:=dvd_add (v.trans (eyW a)) (dvd_mul_of_dvd_right a (m:BiPoly K))
 rw[sub_add_cancel] at e
 exact e
omit [CharP K 2] in
theorem eac (k m:ℕ) (A:BiPoly K)
  (e:C (X^m)∣C (X^k)*A):C (X^(m-k))∣A:=by
 by_cases h:m≤ k
 ·rw[Nat.sub_eq_zero_of_le h,pow_zero,map_one];exact one_dvd _
 rw[show m=k+(m-k) by omega,pow_add,map_mul] at e
 exact (mul_dvd_mul_iff_left (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))).mp e
omit [CharP K 2] in
theorem order.dx (a:order P k m h) (e:h.derivative=0):
  order P k (m-1) (KN h):=by
 have v:=dHN a
 rw[fS4 e] at v
 exact eac 1 m _ (by rw[pow_one];exact v)
omit [CharP K 2] in
theorem order.dy (a:order P k m A):
  order P k (m-k) A.derivative:=by
 obtain ⟨B,e⟩:=a
 have v:=congrArg derivative e
 rw[iVW,derivative_mul,derivative_C,zero_mul,zero_add,mul_comm (RG _ _ _)] at v
 exact eac k m _ (by rw[v];exact dvd_mul_right _ _)
end
end SV
end Od
end
end
section
set_option maxHeartbeats 125000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
variable {P Q:K[X]} {i k m r:ℕ}
theorem bef.field (g:bef h f P k m) (p:Plane51 h f):
  order P k (m+k) (R51 h f+correction h f P):=by
 rw[correction,←add_assoc,←add_assoc,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have x:=order.auu P k
 have y:=order.b7f P k
 have d:=g.pk
 exact (((x.mul g.b).weaken (by omega)).add ((y.mul g.a).weaken (by omega))).add
  (((x.mul y).mul (g.a.dx p.hy)).weaken (by omega))
theorem bef.dDF (g:bef h f P k m) (p:Plane51 h f) (W:BiPoly K)
  (e:correction h f P=W^2):order P k (m+k) (R51 h f+W^2):=e ▸ g.field p
omit [CharP K 2] in
theorem order.base {P Q:K[X]} (a:order P k r A) (b:X^k∣Q-P):
  order Q k r A:=eCx P Q k r A b a
omit [CharP K 2] in
theorem bef.base (g:bef h f P k m) (c:X^k∣Q-P):bef h f Q k m:=by
 have a:=g.a.base c
 refine ⟨g.pk,a,?_⟩
 have z:X^(k-1)∣(Q-P).derivative:=by
  rw[X_pow_dvd_iff]
  intro i j
  rw[coeff_derivative,X_pow_dvd_iff.mp c _ (by omega),zero_mul]
 have d:order Q k (k-1) (C (Q-P).derivative):=by
  rw[order,aQ0,C_comp]
  obtain ⟨r,e⟩:=z
  rw[e,map_mul]
  exact dvd_mul_right _ _
 rw[show bRW f h Q=bRW f h P+C (Q-P).derivative*h by
  rw[bRW,bRW,derivative_sub,map_sub];ring]
 exact (g.b.base c).add ((d.mul a).weaken (by omega))
theorem bef.exchange (g:bef h f P k m) (p:Plane51 h f) (c d:BiPoly K)
  (a:correction h f P=c^2) (b:correction h f Q=d^2) (e:X^k∣Q-P):
  order Q k (aGF k m) (c+d):=by
 have v:=((g.dDF p c a).base e).add ((g.base e).dDF p d b)
 rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←CharTwo.add_sq] at v
 exact v.iIi
theorem bef.k21 (g:bef h f P k m) (p:Plane51 h f) (W:BiPoly K)
  (e:correction h f P=W^2):
  C (X^(m+k))∣rot (RG P k (R51 h f)) ∧
    ((m+k)%2=0→ C (X^(m+k+1))∣rot (RG P k (R51 h f))):=by
 have v:=g.dDF p W e
 have d:=dHN v
 have a:=eyW v
 rw[map_add,cRy,rot,aEX,brd,add_zero] at d
 refine ⟨d,fun b=>?_⟩
 rw[CharTwo.natCast_eq_mod,b,Nat.cast_zero,zero_mul,sub_zero,map_add,cRy,rot,
  aEX,brd,add_zero] at a
 exact a
end SV
end Od
end
end
section
set_option maxHeartbeats 210000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
variable {P Q:K[X]} {i k m r:ℕ}
section
def sw (mode:Bool) (h f A:BiPoly K):=if mode then D51 h f A else D51 h f A+KN h*A
def part (mode:Bool) (h A:BiPoly K):=if mode then h*rot A else rot (h*A)
theorem gbG (mode:Bool) (p:Plane51 h f) (P:K[X]) (k:ℕ) (A:BiPoly K):
  C X*RG P k (sw mode h f A) =
   part mode (RG P k h) (RG P k A)+rot (RG P k (R51 h f))*RG P k A.derivative:=by
 cases mode
 ·have d:rot (RG P k h*RG P k A)=
    rot (RG P k h)*RG P k A+RG P k h*rot (RG P k A):=by
   rw[rot,ar0,rot,rot];ring
  simp only[sw,part,Bool.false_eq_true,ite_false,map_add,cRx,mul_add,f9g p,
   d,fS4 p.hy]
  ring
 exact f9g p P k A
omit [CharP K 2] in
theorem combine {A B:BiPoly K} (a:C (X^m)∣A) (b:C (X^r)∣B):
  C (X^(m+r))∣A*B:=by
 rw[pow_add,map_mul]
 exact mul_dvd_mul a b
omit [CharP K 2] in
theorem gOo {A:BiPoly K} (a:C (X^m)∣A) (d:r≤ m):C (X^r)∣A:=by
 rw[map_pow] at a ⊢
 exact (pow_dvd_pow _ d).trans a
def ese (mode:Bool) (m r:ℕ):=(if mode then r else m+r)%2=0
theorem hRD (a:C (X^m)∣A) (z:m%2=0):
  C (X^(m+1))∣rot A:=by
 have v:=eyW a
 rw[CharTwo.natCast_eq_mod,z,Nat.cast_zero,zero_mul,sub_zero] at v
 exact v
theorem iFk (mode:Bool) (b:C (X^m)∣h) (a:C (X^r)∣A):
  C (X^(m+r))∣part mode h A ∧
   (ese mode m r→ C (X^(m+r+1))∣part mode h A):=by
 cases mode
 ·exact ⟨dHN (combine b a),fun e=>hRD (combine b a) e⟩
 exact ⟨combine b (dHN a),fun e=>combine (m:=m) (r:=r+1) b (hRD a e)⟩
def aFk (mode:Bool) (k m:ℕ):=
 if (m+k)%2=0 then bCd mode m (aGF k m) else m+aGF k m-1
theorem bef.jcd (g:bef h f P k m) (p:Plane51 h f) (W:BiPoly K)
  (e:correction h f P=W^2) (mode:Bool) (a:order P k (aGF k m) A):
  order P k (aFk mode k m) (sw mode h f A):=by
 let r:=aGF k m
 have t:=g.k21 p W e
 have u:=iFk (h:=RG P k h) (A:=RG P k A) (m:=m) (r:=r) mode g.a a
 have v:C (X^(r-k))∣RG P k A.derivative:=a.dy
 have b:order P k (m+r-1) (sw mode h f A):=by
  refine eac 1 (m+r) _ ?_
  rw[pow_one,gbG mode p]
  exact dvd_add u.1 (gOo (combine t.1 v) (by omega))
 by_cases z:(m+k)%2=0
 ·rw[aFk,ite_eq_left z]
  by_cases q:ese mode m r
  ·have c:C (X^(m+r+1))∣C (X^1)*RG P k (sw mode h f A):=by
    rw[pow_one,gbG mode p]
    exact dvd_add (u.2 q) (gOo (combine (t.2 z) v) (by omega))
   apply order.weaken (eac 1 (m+r+1) _ c)
   unfold r bCd
   split_ifs<;>omega
  apply b.weaken
  unfold r ese bCd at *
  split_ifs at *<;>omega
 rw[aFk,ite_eq_right z]
 exact b
end
section
structure beg (h f:BiPoly K) where
 P:K[X]
 depth:ℕ
 height:ℕ
 W:BiPoly K
 good:bef h f P depth height
 fix:correction h f P=W^2
namespace beg
variable (p q:beg h f)
def aXJ (mode:Bool) (mass:ℕ):aJ8 K where
 P:=p.P
 depth:=p.depth
 mass:=mass
 t:=aFk mode p.depth p.height
 r:=aGF p.depth p.height
 G:=bth mode h f p.W
 W:=p.W^2
theorem iYJ (mode:Bool):
  bth mode h f p.W+bth mode h f q.W=(sw mode h f (p.W+q.W))^2:=by
 cases mode
 ·simp only[bth,sw,Bool.false_eq_true,ite_false,ePh,mul_add,←CharTwo.add_sq]
  congr 1;ring
 simp only[bth,sw,ite_true,ePh,CharTwo.add_sq]
theorem attach (b:Plane51 h f) (mode:Bool) (m n:ℕ)
  (c:q.depth=p.depth+1) (a:X^p.depth∣q.P-p.P):
  (p.aXJ mode m).link (q.aXJ mode n):=by
 have v:=p.good.exchange b p.W q.W p.fix q.fix a
 refine ⟨c,a,?_,?_,fQ8 _ _ _ _,⟨q.W,rfl⟩⟩
 ·have u:=(p.good.base a).jcd b q.W q.fix mode v
  simp only[aXJ,aAJ,p.iYJ q mode]
  rw[mul_comm 2]
  exact u.pow 2
 simp only[aXJ,aAJ,←CharTwo.add_sq]
 rw[mul_comm 2]
 exact v.pow 2
include N in
theorem marks (e:Plane51 h f) (mode:Bool) (y:E)
  (dy:V(y) f=V(y) h*d.d1 y) (g:high p.depth (y-φ p.P)):
  high (2*aGF p.depth p.height) (V(y) (R51 h f)+V(y) (p.W^2)) ∧
  high (2*aFk mode p.depth p.height)
   (uiC h f d y+V(y) (bnz mode h*R51 h f)+V(y) (bth mode h f p.W)):=by
 have a:=high.byK p.good.a g
 have b:=high.byK (p.good.dDF e p.W p.fix) g
 rw[map_add] at b
 have c:=bdx N e dy mode p.W a b
 refine ⟨c.1,c.2.down ?_⟩
 unfold aFk bCd
 split_ifs<;>omega
end beg
def empty (K:Type) [Field K]:aJ8 K where
 P:=0
 depth:=0
 mass:=0
 t:=0
 r:=0
 G:=0
 W:=0
omit [CharP K 2] in
theorem beg.root (p:beg h f) (mode:Bool) (m:ℕ) (a:p.depth=1):
  (empty K).link (p.aXJ mode m):=by
 refine ⟨a,?_,?_,?_,fQ8 _ _ _ _,⟨p.W,rfl⟩⟩
 ·simp[empty]
 ·exact order.zero _ _ _
 exact order.zero _ _ _
end
end SV
end Od
end
end
section
set_option maxHeartbeats 750000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
variable {P Q:K[X]} {i k m r:ℕ}
namespace high
variable {a b c:FractionRing K[X]}
include N in
theorem six (u:high 6 b):high 8 (φ (X:K[X])^2*d.d2 b+b):=by
 obtain ⟨z,a,t⟩:=u.split
 have v:high 8 (φ (X:K[X])^8*d.d2 z):=by
  rw[←map_pow φ]
  exact ((auu (K:=K) 8).mul (eaV N a)).down (by decide)
 rw[t,map_pow,show (6:ℕ)=4+2 by decide,pow_add,mul_assoc,d.m2,
  (d.awO _).1,(d.awO _).2.1,zero_mul,zero_mul,add_zero,add_zero,
  d.m2,d.sq1,d.sq2,N.map1,hasseDeriv_one,derivative_X,map_one,one_pow,one_mul,
  zero_mul,add_zero]
 convert v using 1
 linear_combination (φ (X:K[X])^6*z)*CharTwo.two_eq_zero (R:=E)
include N in
theorem b4Z (u:high 5 (a+φ (X:K[X])*c)) (v:high 6 b) (w:high 3 c):
  high 14 (a^2*d.d2 b+c^2*b):=by
 have e:high 14 ((a+φ (X:K[X])*c)^2*d.d2 b):=((u.pow 2).mul (eKz N v)).down (by decide)
 have f:high 14 (c^2*(φ (X:K[X])^2*d.d2 b+b)):=((w.pow 2).mul (six N v)).down (by decide)
 have z:=e.add f
 convert z using 1
 rw[CharTwo.add_sq]
 linear_combination -(φ (X:K[X])^2*c^2*d.d2 b)*CharTwo.two_eq_zero (R:=E)
