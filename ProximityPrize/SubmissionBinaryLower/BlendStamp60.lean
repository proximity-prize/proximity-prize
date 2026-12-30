import ProximityPrize.SubmissionBinaryLower.PlainSharp60
set_option Elab.async false
set_option linter.all false
section UnitBlendLink60
section EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
variable {L:Type} [Field L] [CharP L 2]
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
/-- After a double value the increments along the same section are all at most two.
This keeps three units of the distance past the first level available. -/
theorem uD1P (two:s.m 0=2) (k n:ℕ) (z:ℝ):
  s.wfee51 k n z≤5*s.fee n z+2*max 0 (min (n:ℝ) z-k):=by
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
  have lim (l:ℕ):s.m l≤2:=by
   induction l with
   | zero=>omega
   | succ l ih=>simpa using (s.conc (l+1) (Nat.succ_pos l)).trans (by simpa)
  have net:=mul_le_mul_of_nonneg_right (by exact_mod_cast lim j:(s.m j:ℝ)≤2) (frac_nn j z)
  norm_num
  unfold frac at *
  push_cast at *
  linarith
end Curve.Sect
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
/-- Repetition at the first slope forces equality at the value layer. -/
theorem uB7b [Infinite L] (two:s.m 0=2) (slope:2≤s.m 1):
  2≤∑i,frac 1 (m.dist s.P (f.θ i)):=by
 have eq:f.gap s 1=0:=by
  apply (f.nonneg s 1).eq_or_lt.elim Eq.symm
  intro pos
  have bound:=Layer.uiW f (j:=0) {s}
    (by simp;omega) (by simp) s (fun u _=>u.uAuB) pos
  simp only [Nat.zero_add] at bound
  have mem:s∈Layer.children 0 ({s}:Finset (g.Sect B)) s:=Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,rfl⟩
  have low:=Finset.single_le_sum (f:=fun v:g.Sect B=>v.m 1) (fun _ _=>Nat.zero_le _) mem
  omega
 have h:=local_eq f s 1
 have nn:=f.nonneg s 2
 have h2:s.m 1=2:=le_antisymm (by simpa [two] using s.conc 1 (by decide)) slope
 rw[eq,h2] at h
 simp only[Factors.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
  ←Finset.sum_sub_distrib,mul_zero,add_zero] at h
 unfold frac
 norm_num at h ⊢
 linarith
theorem uCe9 (hp:g.Prim) (two:s.m 0=2) (sas:s∈p.all51) (i:Fin 4):
 (∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+3*frac 1 (m.dist s.P (f.θ i))≤5*f.F i:=by
 obtain ⟨t,_,best,bnd⟩:=p.best51 f 1 i ⟨s,sas⟩
 let z:=m.dist t.P (f.θ i)
 have ord:m.dist s.P (f.θ i)≤z:=best s sas
 by_cases lo:m.dist s.P (f.θ i)≤1
 ·rw[frac_eq (by simpa using lo : m.dist s.P (f.θ i)≤((1:ℕ):ℝ)),mul_zero,add_zero]
  exact bnd.trans (f.uASC t hp i)
 have pos:1<z:=(lt_of_not_ge lo).trans_le ord
 have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr
   (m.dist_share (θ:=f.θ i) (j:=0) (by norm_num;linarith) (by norm_num;change 0<z;linarith))
 have t2:t.m 0=2:=(s.same_m t key).symm.trans two
 have h:=t.uD1P t2 1 B z
 have v:max 0 (min (B:ℝ) z-1)≤z-1:=max_le (by linarith) (sub_le_sub_right (min_le_right _ _) _)
 have q:t.fee B z+z-1≤ f.F i:=f.gain t i (by change 0<z;linarith)
 have ff:frac 1 (m.dist s.P (f.θ i))≤z-1:=by
  unfold frac
  rw[min_eq_left (by norm_num;linarith : ((1:ℕ):ℝ)≤m.dist s.P (f.θ i))]
  push_cast
  linarith [min_le_right (2:ℝ) (m.dist s.P (f.θ i))]
 rw[Nat.cast_one] at h
 change _≤ t.wfee51 1 B z at bnd
 linarith
include f in
theorem umi [Infinite L] (two:s.m 0=2) (slope:2≤s.m 1) (sas:s∈p.all51) (bn:0<B):
  6+(∑j∈Finset.range B,pay51 1 j*∑u∈p.S j,(u.m j)^2)≤5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 have vert:(∑u∈p.S 0,(u.m 0:ℝ))≤5:=by
  have h:(∑u∈p.S 0,u.m 0)≤5:=by
   have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
   unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast h
 have h:=p.flow51 f 1 p.uAP7
 rw[p.base51 f 1 (by decide),ite_eq_left bn,←Finset.sum_mul] at h
 have v:=mul_le_mul_of_nonneg_right vert f.zero
 have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.uCe9 f s p.hp two sas i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at q
 have extra:=uB7b f s two slope
 have t:6+(∑j∈Finset.range B,pay51 1 j*p.E j)≤5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
  rw[f.many]
  unfold Factors.F at q
  linarith
 unfold E at t
 exact_mod_cast t
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end EarlierProof

set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi ucD ucD.Jet49 FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
variable [Fintype I]
theorem rowK60 (P Q:I→ L[X]) (M:I→ ℕ) (c:I→ ℝ) (b:ℕ) (bi:∀i,M i≤b):
 (∑i,c i*(∑j,kernel P Q M i j*c j)) = ∑n∈Finset.range b,fee (tie P Q M n) c Finset.univ:=by
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 rfl
theorem uBFL {A:Type} (S:Finset A) (r:I→ I→ Prop) [DecidableRel r]
 (sy:∀{i j},r i j→ r j i) (tr:∀{i j k},r i j→ r j k→ r i k)
 (c a:I→ ℝ) (u:A→ ℝ) (set0:Finset I) (cl:∀i∈set0,∀j,r i j→ j∈set0)
 (R:I→ A→ Prop)
 (b:∀i∈set0,a i≠0→ r i i∧∃x∈S,R i x∧u x=a i∧∀j,r i j→ a j=a i)
 (e:∀i∈set0,∀j∈set0,a i≠0→ a j≠0→ ∀x∈S,R i x→ R j x→ r i j):
 0≤(∑x∈S,(u x)^2)+2*(∑i∈set0,c i*a i)+fee r c set0:=by
 classical
 induction set0 using Finset.strongInductionOn generalizing S with
 | _ set0 ih =>
 by_cases h:∃i∈set0,a i≠0
 ·obtain ⟨i,hi,ai⟩:=h
  obtain ⟨ii,x,hx,ix,eq,w⟩:=b i hi ai
  have ss:set0.filter (fun j=>¬r i j) ⊂ set0:=
   ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
  have d:=ih _ ss (S.erase x) (retained r tr sy i set0 cl) (by
   intro j hj aj
   obtain ⟨hz,hj⟩:=Finset.mem_filter.mp hj
   obtain ⟨jj,y,hy,jy,ey,z⟩:=b j hz aj
   exact ⟨jj,y,Finset.mem_erase.mpr ⟨fun g=>hj (e i hi j hz ai aj x hx ix (g ▸ jy)),hy⟩,jy,ey,z⟩)
    (fun j hj k hk aj ak y hy=>e j (ss.1 hj) k (ss.1 hk) aj ak y (Finset.mem_of_mem_erase hy))
  have v:(∑j∈set0.filter (r i),c j*a j)=row r c i*a i:=by
   have p:set0.filter (r i)=Finset.univ.filter (r i):=by
    ext j; simp only[Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun l=>l.2,fun l=>⟨cl i hi j l,l⟩⟩
   rw[p,row,←Finset.sum_filter,Finset.sum_mul]
   exact Finset.sum_congr rfl fun j hj=>by rw[w _ (Finset.mem_filter.mp hj).2]
  rw[detach r c sy tr set0 cl i hi,←Finset.sum_filter_add_sum_filter_not set0 (r i) (fun j=>c j*a j),v,
   ←Finset.add_sum_erase S _ hx,eq]
  linarith only[d,sq_nonneg (row r c i+a i)]
 push Not at h
 rw[Finset.sum_eq_zero (s:=set0) (f:=fun i=>c i*a i) (fun i hi=>by rw[h i hi,mul_zero])]
 exact add_nonneg (by positivity) (nn_fee r c sy tr set0 cl)
end
namespace Blend
variable {g:Curve L} {B:ℕ} (p:g.Forest B)
section
def prize (w j:ℕ) (s:g.Sect B):ℕ:=2*s.m j+(if j=0∧s.P.eval 0=0 then w else 0)
def price (w:ℕ) (p:g.Forest B):ℕ:=∑j∈Finset.range B,∑s∈p.S j,(prize w j s)^2
theorem same {w j:ℕ} {s t:g.Sect B} (e:s.key j=t.key j):prize w j s=prize w j t:=by
 rw[prize,prize,s.same_m t e]
 by_cases z:j=0
 ·subst j
  simp only[Curve.Sect.key0,List.cons.injEq,and_true] at e
  rw[e]
 simp[z]
theorem prize_eq {w:ℕ} (wc:∀s:g.Sect B,s.P.eval 0=0→ w≠0→0<s.m 0) {j:ℕ} (s:g.Sect B)
 (u:prize w j s≠0):0<s.m j:=by
 unfold prize at u
 split at u
 ·obtain ⟨rfl,z⟩:=‹j=0∧s.P.eval 0=0›
  by_cases a:w=0
  ·omega
  exact wc _ z a
 omega
theorem won {w:ℕ} (wc:∀s:g.Sect B,s.P.eval 0=0→ w≠0→0<s.m 0) (s:g.Sect B):
 (∑j∈Finset.range B,prize w j s)=2*s.r+(if s.P.eval 0=0 then w else 0):=by
 have total (n:ℕ):(∑j∈Finset.range n,s.m j)=s.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,s.step]
 simp only[prize,Finset.sum_add_distrib,←Finset.mul_sum,total,s.full]
 by_cases pos:0<B
 ·simp[ite_and,Finset.sum_ite_eq',pos]
 have z:=s.rc
 have u:=s.leR (0+1)
 have e:=s.step 0
 rw[s.zero] at e
 have q:=wc s
 have a:Finset.range B=∅:=by rw[show B=0 by omega];rfl
 rw[a,Finset.sum_empty]
 split
 ·rename_i h
  specialize q h
  by_cases a:w=0
  ·omega
  have:=q a;omega
 omega
include p in
theorem priced [Fintype I] (s:I→ g.Sect B) (P Q:I→ L[X]) (M k:I→ℕ) (w:ℕ)
 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
 (wc:∀s:g.Sect B,s.P.eval 0=0→ w≠0→ 0<s.m 0)
 (rel:∀i l j,j<B→ ((s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l))
 (ke:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then w else 0)) (cap:∀i,k i≤M i):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) (price w p):=by
 intro c
 let b:=B+∑i,M i
 have bi (i:I):M i≤b:=Nat.le_add_left_of_le (Finset.single_le_sum
   (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 rw[rowK60 P Q M c b bi]
 have h (j:ℕ) (hj:j∈Finset.range B):0≤
    (∑t∈p.S j,(prize w j t:ℝ)^2)+2*(∑i,c i*(prize w j (s i):ℝ))+fee (tie P Q M j) c Finset.univ:=by
  have e:=Finset.mem_range.mp hj
  have live (i:I) (z:(prize w j (s i):ℝ)≠0):0<(s i).m j∧j<M i:=by
   have q:=prize_eq wc (s i) (j:=j) (by exact_mod_cast z)
   have f:=(CurveBill.live (s i) _ q).trans ((s i).leR _)
   have h:=cap i
   rw[ke] at h
   exact ⟨q,by omega⟩
  refine uBFL (p.S j) (tie P Q M j) (swap P Q M j) (merge P Q M j pq) c
    (fun i=>(prize w j (s i):ℝ)) (fun t=>(prize w j t:ℝ)) _ (fun _ _ _ _=>Finset.mem_univ _)
    (fun i t=>(s i).key j=t.key j) ?_ ?_
  ·intro i _ z
   obtain ⟨q,m⟩:=live i z
   obtain ⟨t,ht,eq⟩:=(p.row j).cover _ q
   refine ⟨⟨m,m,(rel i i j e).mp rfl⟩,t,ht,eq.symm,by rw[same eq],?_⟩
   intro l hl
   rw[same ((rel i l j e).mpr hl.2.2)]
  intro i _ l _ ai al t _ eq el
  exact ⟨(live i ai).2,(live l al).2,(rel i l j e).mp (eq.trans el.symm)⟩
 have bill:=Finset.sum_nonneg h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm (s:=Finset.range B)
    (f:=fun j i=>c i*(prize w j (s i):ℝ))] at bill
 have kt (i:I):(∑j∈Finset.range B,c i*(prize w j (s i):ℝ))=c i*(k i:ℝ):=by
  rw[←Finset.mul_sum,ke,←won wc,Nat.cast_sum]
 simp_rw[kt] at bill
 unfold price
 push_cast
 refine bill.trans (add_le_add_right ?_ _)
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right B _))
  (fun j _ _=>nn_fee (tie P Q M j) c (swap P Q M j) (merge P Q M j pq) _ (fun _ _ _ _=>Finset.mem_univ _))
end
section
def fee0 (grid:Bool) (n:ℕ):ℕ:=if grid=false∨n=0 then 0 else if n≤2 then 2 else if n=5 then 5 else 4
def allowance (grid:Bool) (n:ℕ):ℕ:=if grid=false∨n=0 then 0 else if n≤2 then 12 else if n=3 then 56 else if n=4 then 74 else if n=5 then 125 else 16+16*n
def core (p:g.Forest B):ℕ:=∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2
variable {grid off:Bool} {n:ℕ} (u:Scene.inputs g grid n off)
include u in
theorem may (s:g.Sect B) (z:s.P.eval 0=0) (nz:fee0 grid n≠0):0<s.m 0:=by
 have lo:grid=true∧n≠0:=by cases grid<;>simp[fee0] at nz ⊢<;>split_ifs at nz<;>simp_all
 rw[(u.2.2.2 lo.1).1.first s z]
 exact Nat.pos_of_ne_zero lo.2
theorem costEq (w:ℕ): price w p=4*core p+
  ∑s∈p.S 0,if s.P.eval 0=0 then 4*s.m 0*w+w^2 else 0:=by
 have pay (s:g.Sect B) (j:ℕ):(prize w j s)^2=4*(s.m j)^2+
      (if j=0 then if s.P.eval 0=0 then 4*s.m 0*w+w^2 else 0 else 0):=by
  unfold prize
  split_ifs<;>simp_all<;>ring
 simp only[price,core,pay,Finset.sum_add_distrib,←Finset.mul_sum]
 by_cases nz:0<B
 ·congr 1
  rw[Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr nz)]
  ·simp
  intro j _ ne;simp[ne]
 have le:p.S 0=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro s hs
  have a:=(CurveBill.live s 0 ((p.row 0).pos _ hs)).trans ((s.leR _).trans s.rc)
  omega
 have h:Finset.range B=∅:=by rw[show B=0 by omega];rfl
 simp[le,h]
open Curve.Forest
variable {m:Measure L} (F:Factors g m)
include F in
theorem basic [Infinite L]:core p≤(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 apply (Nat.mul_le_mul_left_iff (show 0<5 by decide)).mp
 apply le_trans _ (p.uAXE F)
 rw[core,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro j _
 exact Nat.mul_le_mul_right _ (by unfold pay51;split<;>decide)
include F u in
theorem reduced [Infinite L] (s:g.Sect B) (hs:s∈p.S 0) (fit:s.P.eval 0=0)
 (gg:grid=true) (eq:n=3):
 core p+2≤(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 subst n grid
 have A:fit51 true s.P=true:=by simp[fit51,fit]
 have st:=gridMarked u s A (markedLevel u s A)
 have co:=(u.2.2.2 rfl).1
 have z:=p.uAsQ F s st hs fit co.pf co.ph
 have bn:1<B:=by have:=st.bds.1;have:=s.rc;omega
 have zz:(∑t∈p.uwh s,(t.m 1)^2)≤∑t∈p.S 1,(t.m 1)^2:=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
 have extra:5*core p+(∑t∈p.S 1,(t.m 1)^2) ≤
    ∑j∈Finset.range B,pay51 1 j*(∑t∈p.S j,(t.m j)^2):=by
  rw[core,Finset.mul_sum]
  let c:=fun j=>∑t∈p.S j,(t.m j)^2
  have e:(∑j∈Finset.range B,if j=1 then c j else 0)=c 1:=by simp[bn]
  change (∑j∈Finset.range B,5*c j)+c 1≤_
  rw[←e,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change 5*c j+_≤_*c j
  unfold pay51
  split_ifs<;>omega
 omega
include F u in
theorem cost [Infinite L] (dbl:¬(grid=true∧n=2)) (quad:¬(grid=true∧n=4)):price (fee0 grid n) p≤
     4*(resultant g.f g.h 5 4).rootMultiplicity 0+allowance grid n:=by
 have b:=basic p F
 rw[costEq]
 by_cases hit:∃s∈p.S 0,s.P.eval 0=0
 ·obtain ⟨s,hs,h⟩:=hit
  rw[Finset.sum_eq_single_of_mem s hs,if_pos h]
  ·cases grid
   ·simp[fee0,allowance];omega
   rw[(u.2.2.2 rfl).1.first s h]
   have nq:n≠4:=fun e=>quad ⟨rfl,e⟩
   have dn:n≠2:=fun e=>dbl ⟨rfl,e⟩
   by_cases e:n=3
   ·have:=reduced p u F s hs h rfl e
    rw[e];norm_num[allowance,fee0];omega
   simp only[allowance,fee0,Bool.true_eq_false,false_or]
   split_ifs<;>omega
  intro t ht ne
  apply if_neg
  intro z
  exact ne ((p.row 0).inj ht hs (by simp only[t.key0,s.key0,z,h]))
 push Not at hit
 rw[Finset.sum_eq_zero (fun t ht=>if_neg (hit _ ht))]
 omega
end
section
open Curve.Forest
variable {off:Bool} (w:Stands g B true 2 off)

/-- At a double point split the two units between the value and the slope. -/
def doublePrize (j:ℕ) (s:g.Sect B):ℕ:=
 2*s.m j+(if j≤1∧s.P.eval 0=0 then 1 else 0)
def doublePrice:ℕ:=∑j∈Finset.range B,∑s∈w.all j,(doublePrize j s)^2

theorem doubleSame {j:ℕ} {s t:g.Sect B} (e:s.key j=t.key j):
 doublePrize j s=doublePrize j t:=by
 rw[doublePrize,doublePrize,s.same_m t e,Stands.firstKey e]

include w in
theorem doubleWon (s:g.Sect B):
 (∑j∈Finset.range B,doublePrize j s)=2*s.r+(if s.P.eval 0=0 then 2 else 0):=by
 have total (n:ℕ):(∑j∈Finset.range n,s.m j)=s.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,s.step]
 simp only[doublePrize,Finset.sum_add_distrib,←Finset.mul_sum,total,s.full]
 by_cases fit:s.P.eval 0=0
 ·have step:2≤B:=by
   have:= (w.u.2.2.2 rfl).1.first s fit
   have:=s.step 0
   have:=s.leR (0+1)
   have:=s.rc
   omega
  have h (j:ℕ):(if j≤1∧s.P.eval 0=0 then 1 else 0:ℕ)=
    (if j=0 then 1 else 0)+(if j=1 then 1 else 0):=by simp only [fit,and_true];split_ifs<;>omega
  simp_rw[h,Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',fit,show 0<B by omega,show 1<B by omega]
 simp[fit]

theorem doubleSquare (j:ℕ):
 (∑s∈w.all j,(doublePrize j s)^2) =
 4*(∑s∈w.p.S j,(s.m j)^2)+
   ∑s∈w.hitSet j,if j≤1 then 4*s.m j+1 else 0:=by
 have r (s:g.Sect B):(doublePrize j s)^2 =
   4*(s.m j)^2+(if fit51 true s.P=true then (if j≤1 then 4*s.m j+1 else 0) else 0):=by
  simp only[doublePrize,fit51,Bool.true_and,decide_eq_true_eq]
  by_cases h:j≤1 <;> by_cases k:s.P.eval 0=0 <;> simp [h,k] <;> ring
 simp only[Stands.hitSet,Finset.sum_filter,r,Finset.sum_add_distrib,←Finset.mul_sum]
 have e:(∑s∈w.all j,(s.m j)^2)=∑s∈w.p.S j,(s.m j)^2:=by
  rw[Stands.all,Finset.sum_union (w.disj j),Finset.sum_eq_zero
   (s:=w.added j) (f:=fun s=>(s.m j)^2) (fun s h=>by rw[(w.zero j s h).1];decide),add_zero]
 rw[e]
def secondSlack:ℕ:=if 1<B ∧ 0<(∑s∈w.p.S 1,(s.m 1)^2) then (if ∃u∈w.hitSet 1,2≤u.m 1 then 2 else 1) else 0

theorem doubleSurcharge (j:ℕ) (hj:j∈Finset.range B):
 (∑s∈w.hitSet j,if j≤1 then 4*s.m j+1 else 0)≤
    (if j=0 then 9 else 0)+(if j=1 then 3+4*secondSlack w else 0):=by
 have z:∀s∈w.hitSet j,s.P.eval 0=0:=by
  intro s hs
  simpa [fit51] using (Finset.mem_filter.mp hs).2
 have inj:Set.InjOn (fun s:g.Sect B=>s.key j) ↑(w.hitSet j):=by
  intro s hs t ht
  exact w.unique _ (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1
 rcases lt_trichotomy j 1 with k|rfl|k
 ·obtain rfl: j=0:=by omega
  by_cases ne:(w.hitSet 0).Nonempty
  ·obtain ⟨s,hs⟩:=ne
   rw[Finset.sum_eq_single_of_mem s hs]
   ·rw[(w.u.2.2.2 rfl).1.first s (z _ hs)]
    norm_num
   intro t ht h
   exact (h (inj ht hs (by simp [Curve.Sect.key0,z _ hs,z _ ht]))).elim
  simp [Finset.not_nonempty_iff_eq_empty.mp ne]
 ·have slope:=Curve.uBNy (w.u.2.2.2 rfl).1 (w.hitSet 1) z inj
  simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at slope
  simp only[le_refl,ite_true,one_ne_zero,ite_false,zero_add,Finset.sum_add_distrib,
   ←Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one]
  by_cases s:(w.hitSet 1).Nonempty
  ·have card:=Finset.card_pos.mpr s
   by_cases a:∃u∈w.hitSet 1,0<u.m 1
   ·obtain ⟨u,hu,pos⟩:=a
    have hp:u∈w.p.S 1:=(Finset.mem_union.mp (Finset.mem_filter.mp hu).1).resolve_right
     (fun h=>pos.ne' (w.zero 1 u h).1)
    have pp:0<(∑s∈w.p.S 1,(s.m 1)^2):=
     (pow_pos pos 2).trans_le (Finset.single_le_sum (f:=fun s:g.Sect B=>(s.m 1)^2)
       (fun _ _=>Nat.zero_le _) hp)
    rw[secondSlack,if_pos ⟨Finset.mem_range.mp hj,pp⟩]
    split
    ·omega
    next small =>
     push Not at small
     have each:(∑v∈w.hitSet 1,v.m 1)≤(w.hitSet 1).card:=by
      simpa using Finset.sum_le_sum (s:=w.hitSet 1) (f:=fun v=>v.m 1) (g:=fun _=>1)
       (fun v hv=>show v.m 1≤1 by have:=small v hv;omega)
     omega
   push Not at a
   have em:(∑s∈w.hitSet 1,s.m 1)=0:=Finset.sum_eq_zero fun u hu=>by have:=a u hu;omega
   omega
  simp [Finset.not_nonempty_iff_eq_empty.mp s]
 simp [not_le.mpr k]

theorem doubleCost [Infinite L] {m:Measure L} (F:Factors g m):
 doublePrice w≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+12:=by
 let R:=(resultant g.f g.h 5 4).rootMultiplicity 0
 let a (j:ℕ):=∑s∈w.p.S j,(s.m j)^2
 have eq:(∑j∈Finset.range B,if j=1 then a j else 0)=(if 1<B then a 1 else 0):=by
  simp [Finset.sum_ite_eq']
 have hbase:5*core w.p+(if 1<B then a 1 else 0)≤
   ∑j∈Finset.range B,pay51 1 j*∑u∈w.p.S j,(u.m j)^2:=by
  rw[core,Finset.mul_sum,←eq,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change 5*a j+_≤_*a j
  unfold pay51
  split_ifs<;>omega
 have b:=hbase.trans (w.p.uAXE F)
 have k:core w.p+secondSlack w≤R:=by
  change 5*core w.p+(if 1<B then a 1 else 0)≤5*R at b
  unfold secondSlack
  change core w.p+(if 1<B∧0<a 1 then (if ∃u∈w.hitSet 1,2≤u.m 1 then 2 else 1) else 0)≤R
  split
  next test =>
   split
   next big =>
    obtain ⟨s,hs,sl⟩:=big
    have hp:s∈w.p.S 1:=(Finset.mem_union.mp (Finset.mem_filter.mp hs).1).resolve_right
     (fun h=>by have:=(w.zero 1 s h).1;omega)
    have fit:s.P.eval 0=0:=by simpa[fit51] using (Finset.mem_filter.mp hs).2
    have two:s.m 0=2:=(w.u.2.2.2 rfl).1.first s fit
    have sa:s∈w.p.all51:=Finset.mem_biUnion.mpr ⟨1,Finset.mem_range.mpr test.1,hp⟩
    have ds:=w.p.umi F s two sl sa (by omega)
    have hl:4≤a 1:=by
     have v:=Finset.single_le_sum (f:=fun u:g.Sect B=>(u.m 1)^2) (fun _ _=>Nat.zero_le _) hp
     exact le_trans (show 4≤(s.m 1)^2 by simpa using Nat.pow_le_pow_left sl 2) v
    change 6+_≤5*R at ds
    simp only [if_pos test.1] at hbase
    omega
   rw[if_pos test.1] at b
   omega
  split at b<;>omega
 have u:=Finset.sum_le_sum (doubleSurcharge w)
 rw[Finset.sum_add_distrib] at u
 simp only[Finset.sum_ite_eq',Finset.mem_range] at u
 unfold doublePrice
 simp only[doubleSquare,Finset.sum_add_distrib,←Finset.mul_sum]
 unfold core at k
 change _≤4*R+12
 unfold secondSlack at *
 split_ifs at *<;>omega
theorem doublePriced [Fintype I] (s:I→ g.Sect B) (P Q:I→ L[X]) (M k:I→ℕ)
 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
 (rel:∀i l j,j<B→ ((s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l))
 (ke:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then 2 else 0)) (cap:∀i,k i≤M i)
 (cov:w.cover (Finset.univ.image s)):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) (doublePrice w):=by
 intro c
 let b:=B+∑i,M i
 have bi (i:I):M i≤b:=Nat.le_add_left_of_le (Finset.single_le_sum
   (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 rw[rowK60 P Q M c b bi]
 have h (j:ℕ) (hj:j∈Finset.range B):0≤
    (∑t∈w.all j,(doublePrize j t:ℝ)^2)+2*(∑i,c i*(doublePrize j (s i):ℝ))+fee (tie P Q M j) c Finset.univ:=by
  have e:=Finset.mem_range.mp hj
  have live (i:I) (z:(doublePrize j (s i):ℝ)≠0):
      (∃t∈w.all j,t.key j=(s i).key j)∧j<M i:=by
   have h:=cap i
   rw[ke] at h
   by_cases pos:0<(s i).m j
   ·obtain ⟨t,ht,eq⟩:=(w.p.row j).cover _ pos
    have f:=(CurveBill.live (s i) _ pos).trans ((s i).leR _)
    exact ⟨⟨t,Finset.mem_union_left _ ht,eq⟩,by omega⟩
   have a:doublePrize j (s i)≠0:=by exact_mod_cast z
   unfold doublePrize at a
   split at a
   case isFalse=>omega
   rename_i ok
   have first:=(w.u.2.2.2 rfl).1.first (s i) ok.2
   have key:fit51 true (s i).P=true:=by simp [fit51,ok.2]
   have jl:j=1:=by by_contra neq;rw[show j=0 by omega] at pos;omega
   obtain ⟨t,ht,eq⟩:=cov (s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
     j (by omega) key (.inr ⟨jl,.inr rfl⟩)
   rw[if_pos ok.2] at h
   exact ⟨⟨t,Finset.mem_union_right _ ht,eq⟩,by omega⟩
  refine uBFL (w.all j) (tie P Q M j) (swap P Q M j) (merge P Q M j pq) c
    (fun i=>(doublePrize j (s i):ℝ)) (fun t=>(doublePrize j t:ℝ)) _ (fun _ _ _ _=>Finset.mem_univ _)
    (fun i t=>(s i).key j=t.key j) ?_ ?_
  ·intro i _ z
   obtain ⟨⟨t,ht,eq⟩,m⟩:=live i z
   refine ⟨⟨m,m,(rel i i j e).mp rfl⟩,t,ht,eq.symm,by rw[doubleSame eq],?_⟩
   intro l hl
   rw[doubleSame ((rel i l j e).mpr hl.2.2)]
  intro i _ l _ ai al t _ eq el
  exact ⟨(live i ai).2,(live l al).2,(rel i l j e).mp (eq.trans el.symm)⟩
 have bill:=Finset.sum_nonneg h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm (s:=Finset.range B)
    (f:=fun j i=>c i*(doublePrize j (s i):ℝ))] at bill
 have kt (i:I):(∑j∈Finset.range B,c i*(doublePrize j (s i):ℝ))=c i*(k i:ℝ):=by
  rw[←Finset.mul_sum,ke,←doubleWon w,Nat.cast_sum]
 simp_rw[kt] at bill
 unfold doublePrice
 push_cast
 refine bill.trans (add_le_add_right ?_ _)
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right B _))
  (fun j _ _=>nn_fee (tie P Q M j) c (swap P Q M j) (merge P Q M j pq) _ (fun _ _ _ _=>Finset.mem_univ _))
end
section
open Curve.Forest
variable {off:Bool} (w:Stands g B true 4 off)

/-- At a fourfold point split four units between the value and the slope. -/
def quadPrize (j:ℕ) (s:g.Sect B):ℕ:=
 2*s.m j+(if j≤1∧s.P.eval 0=0 then (if j=0 then 3 else 1) else 0)
def quadPrice:ℕ:=∑j∈Finset.range B,∑s∈w.all j,(quadPrize j s)^2

theorem quadSame {j:ℕ} {s t:g.Sect B} (e:s.key j=t.key j):
 quadPrize j s=quadPrize j t:=by
 rw[quadPrize,quadPrize,s.same_m t e,Stands.firstKey e]

include w in
theorem quadWon (s:g.Sect B):
 (∑j∈Finset.range B,quadPrize j s)=2*s.r+(if s.P.eval 0=0 then 4 else 0):=by
 have total (n:ℕ):(∑j∈Finset.range n,s.m j)=s.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,s.step]
 simp only[quadPrize,Finset.sum_add_distrib,←Finset.mul_sum,total,s.full]
 by_cases fit:s.P.eval 0=0
 ·have step:2≤B:=by
   have:= (w.u.2.2.2 rfl).1.first s fit
   have:=s.step 0
   have:=s.leR (0+1)
   have:=s.rc
   omega
  have h (j:ℕ):(if j≤1∧s.P.eval 0=0 then (if j=0 then 3 else 1) else 0:ℕ)=
    (if j=0 then 3 else 0)+(if j=1 then 1 else 0):=by simp only [fit,and_true];split_ifs<;>omega
  simp_rw[h,Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',fit,show 0<B by omega,show 1<B by omega]
 simp[fit]

theorem quadSquare (j:ℕ):
 (∑s∈w.all j,(quadPrize j s)^2) =
 4*(∑s∈w.p.S j,(s.m j)^2)+
   ∑s∈w.hitSet j,if j≤1 then (if j=0 then 12*s.m j+9 else 4*s.m j+1) else 0:=by
 have r (s:g.Sect B):(quadPrize j s)^2 =
   4*(s.m j)^2+(if fit51 true s.P=true then (if j≤1 then (if j=0 then 12*s.m j+9 else 4*s.m j+1) else 0) else 0):=by
  simp only[quadPrize,fit51,Bool.true_and,decide_eq_true_eq]
  by_cases e:j=0 <;> by_cases h:j≤1 <;> by_cases k:s.P.eval 0=0 <;> simp [e,h,k] <;> ring
 simp only[Stands.hitSet,Finset.sum_filter,r,Finset.sum_add_distrib,←Finset.mul_sum]
 have e:(∑s∈w.all j,(s.m j)^2)=∑s∈w.p.S j,(s.m j)^2:=by
  rw[Stands.all,Finset.sum_union (w.disj j),Finset.sum_eq_zero
   (s:=w.added j) (f:=fun s=>(s.m j)^2) (fun s h=>by rw[(w.zero j s h).1];decide),add_zero]
 rw[e]
theorem quadSurcharge (j:ℕ) (hj:j∈Finset.range B):
 (∑s∈w.hitSet j,if j≤1 then (if j=0 then 12*s.m j+9 else 4*s.m j+1) else 0)≤
    (if j=0 then 57 else 0)+(if j=1 then 17 else 0):=by
 have z:∀s∈w.hitSet j,s.P.eval 0=0:=by
  intro s hs
  simpa [fit51] using (Finset.mem_filter.mp hs).2
 have inj:Set.InjOn (fun s:g.Sect B=>s.key j) ↑(w.hitSet j):=by
  intro s hs t ht
  exact w.unique _ (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1
 rcases lt_trichotomy j 1 with k|rfl|k
 ·obtain rfl: j=0:=by omega
  by_cases ne:(w.hitSet 0).Nonempty
  ·obtain ⟨s,hs⟩:=ne
   rw[Finset.sum_eq_single_of_mem s hs]
   ·rw[(w.u.2.2.2 rfl).1.first s (z _ hs)]
    norm_num
   intro t ht h
   exact (h (inj ht hs (by simp [Curve.Sect.key0,z _ hs,z _ ht]))).elim
  simp [Finset.not_nonempty_iff_eq_empty.mp ne]
 ·have slope:=Curve.uDa6 (w.u.2.2.2 rfl).1 (w.hitSet 1) z inj
  simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at slope
  simp only[le_refl,ite_true,one_ne_zero,ite_false,zero_add,Finset.sum_add_distrib,
   ←Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one]
  by_cases s:(w.hitSet 1).Nonempty
  ·have card:=Finset.card_pos.mpr s
   split at slope <;> omega
  simp [Finset.not_nonempty_iff_eq_empty.mp s]
 simp [not_le.mpr k]

theorem quadCost [Infinite L] {m:Measure L} (F:Factors g m):
 quadPrice w≤4*(resultant g.f g.h 5 4).rootMultiplicity 0+74:=by
 have k:=basic w.p F
 have u:=Finset.sum_le_sum (quadSurcharge w)
 rw[Finset.sum_add_distrib] at u
 simp only[Finset.sum_ite_eq',Finset.mem_range] at u
 unfold quadPrice
 simp only[quadSquare,Finset.sum_add_distrib,←Finset.mul_sum]
 unfold core at k
 split_ifs at u<;>omega
theorem quadPriced [Fintype I] (s:I→ g.Sect B) (P Q:I→ L[X]) (M k:I→ℕ)
 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
 (rel:∀i l j,j<B→ ((s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l))
 (ke:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then 4 else 0)) (cap:∀i,k i≤M i)
 (cov:w.cover (Finset.univ.image s)):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) (quadPrice w):=by
 intro c
 let b:=B+∑i,M i
 have bi (i:I):M i≤b:=Nat.le_add_left_of_le (Finset.single_le_sum
   (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 rw[rowK60 P Q M c b bi]
 have h (j:ℕ) (hj:j∈Finset.range B):0≤
    (∑t∈w.all j,(quadPrize j t:ℝ)^2)+2*(∑i,c i*(quadPrize j (s i):ℝ))+fee (tie P Q M j) c Finset.univ:=by
  have e:=Finset.mem_range.mp hj
  have live (i:I) (z:(quadPrize j (s i):ℝ)≠0):
      (∃t∈w.all j,t.key j=(s i).key j)∧j<M i:=by
   have h:=cap i
   rw[ke] at h
   by_cases pos:0<(s i).m j
   ·obtain ⟨t,ht,eq⟩:=(w.p.row j).cover _ pos
    have f:=(CurveBill.live (s i) _ pos).trans ((s i).leR _)
    exact ⟨⟨t,Finset.mem_union_left _ ht,eq⟩,by omega⟩
   have a:quadPrize j (s i)≠0:=by exact_mod_cast z
   unfold quadPrize at a
   split at a
   case isFalse=>omega
   rename_i ok
   have first:=(w.u.2.2.2 rfl).1.first (s i) ok.2
   have key:fit51 true (s i).P=true:=by simp [fit51,ok.2]
   have jl:j=1:=by by_contra neq;rw[show j=0 by omega] at pos;omega
   obtain ⟨t,ht,eq⟩:=cov (s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
     j (by omega) key (.inr ⟨jl,.inl rfl⟩)
   rw[if_pos ok.2] at h
   exact ⟨⟨t,Finset.mem_union_right _ ht,eq⟩,by omega⟩
  refine uBFL (w.all j) (tie P Q M j) (swap P Q M j) (merge P Q M j pq) c
    (fun i=>(quadPrize j (s i):ℝ)) (fun t=>(quadPrize j t:ℝ)) _ (fun _ _ _ _=>Finset.mem_univ _)
    (fun i t=>(s i).key j=t.key j) ?_ ?_
  ·intro i _ z
   obtain ⟨⟨t,ht,eq⟩,m⟩:=live i z
   refine ⟨⟨m,m,(rel i i j e).mp rfl⟩,t,ht,eq.symm,by rw[quadSame eq],?_⟩
   intro l hl
   rw[quadSame ((rel i l j e).mpr hl.2.2)]
  intro i _ l _ ai al t _ eq el
  exact ⟨(live i ai).2,(live l al).2,(rel i l j e).mp (eq.trans el.symm)⟩
 have bill:=Finset.sum_nonneg h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm (s:=Finset.range B)
    (f:=fun j i=>c i*(quadPrize j (s i):ℝ))] at bill
 have kt (i:I):(∑j∈Finset.range B,c i*(quadPrize j (s i):ℝ))=c i*(k i:ℝ):=by
  rw[←Finset.mul_sum,ke,←quadWon w,Nat.cast_sum]
 simp_rw[kt] at bill
 unfold quadPrice
 push_cast
 refine bill.trans (add_le_add_right ?_ _)
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right B _))
  (fun j _ _=>nn_fee (tie P Q M j) c (swap P Q M j) (merge P Q M j pq) _ (fun _ _ _ _=>Finset.mem_univ _))
end
end Blend
namespace Blend
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {g:Curve L} {B:ℕ}
theorem compat (s:I→ g.Sect B) (P Q:I→ L[X]) (y:I→ Fr) (z:L[X])
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (apx:∀i,high (8*B+100) (y i-φ (z+(s i).P)))
 (i l:I) (j:ℕ) (jl:j<B):
 (s i).key j=(s l).key j↔X^(j+1)∣P i*Q l-Q i*P l:=by
 have a:=((apx i).sub (apx l)).down (show j+1≤8*B+100 by omega)
 have u:high (j+1) ((y i-y l)-φ ((s i).P-(s l).P)):=by
  convert a using 1
  simp only[map_add,map_sub]
  ring
 have sq:φ (P i*Q l-Q i*P l)=φ (Q i*Q l)*(y i-y l):=by
  rw[map_sub,map_mul,map_mul,map_mul,←rep,←rep];ring
 rw[(s i).keyeq,←CharTwo.sub_eq_add]
 constructor
 ·intro e
  have h:=u.add (hpoly e)
  rw[sub_add_cancel] at h
  apply unpoly
  rw[sq]
  exact ((high.basic _).mul h).down (by omega)
 intro e
 have b:high (j+1) (y i-y l):=by
  apply divreg (Q:=Q i*Q l) (by rw[eval_mul];exact mul_ne_zero (qn _) (qn _))
  rw[←sq];exact hpoly e
 have t:=b.sub u
 rw[sub_sub_cancel] at t
 exact unpoly t
theorem span [Fintype I] [Infinite L] {grid off:Bool} {n:ℕ}
 (u:Scene.inputs g grid n off) (s:I→ g.Sect B) (P Q:I→ L[X]) (y:I→ Fr) (z:L[X])
 (qn:∀i,(Q i).eval 0≠0) (rep:∀i,φ (Q i)*y i=φ (P i))
 (apx:∀i,high (8*B+100) (y i-φ (z+(s i).P)))
 (M k:I→ℕ) (ke:∀i,k i=2*(s i).r+(if (s i).P.eval 0=0 then fee0 grid n else 0))
 (cap:∀i,k i≤M i) (b:ℝ)
 (top:4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+allowance grid n≤b):
 Cover (kernel P Q M) (fun i=>(k i:ℝ)) b:=by
 have ⟨an,hp,rn,_⟩:=u
 obtain ⟨m,mz⟩:=uqR L
 obtain ⟨F⟩:=uAE7 g m mz an rn
 let p:=g.plant B hp
 by_cases dbl:grid=true∧n=2
 ·obtain ⟨rfl,rfl⟩:=dbl
  obtain ⟨w,_,cov⟩:=Stands.selects p u (Finset.univ.image s)
  have l:(doublePrice w:ℝ)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+12:=
   by exact_mod_cast doubleCost w F
  intro c
  refine le_trans (doublePriced w s P Q M k (fun i=>Or.inr (qn i))
   (compat s P Q y z qn rep apx) ke cap cov c) ?_
  norm_num[allowance] at top
  exact add_le_add_left (add_le_add_left (l.trans top) _) _
 by_cases quad:grid=true∧n=4
 ·obtain ⟨rfl,rfl⟩:=quad
  obtain ⟨w,_,cov⟩:=Stands.selects p u (Finset.univ.image s)
  have l:(quadPrice w:ℝ)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+74:=
   by exact_mod_cast quadCost w F
  intro c
  refine le_trans (quadPriced w s P Q M k (fun i=>Or.inr (qn i))
   (compat s P Q y z qn rep apx) ke cap cov c) ?_
  norm_num[allowance] at top
  exact add_le_add_left (add_le_add_left (l.trans top) _) _
 have l:(price (fee0 grid n) p:ℝ)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+allowance grid n:=
  by exact_mod_cast cost p u F dbl quad
 intro c
 refine le_trans (priced p s P Q M k _ (fun i=>Or.inr (qn i)) (may u)
  (compat s P Q y z qn rep apx) ke cap c) ?_
 exact add_le_add_left (add_le_add_left (l.trans top) _) _
end Blend
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end UnitBlendLink60

section UnitBlendStamp60
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
open ucH.Push
open ucH.Push.Blend
def uma (D:ubN) (i:I):ℕ:=if D.k i=0 then 0 else if D.k i=1 then 2 else if D.k i=3 then 5 else 4
def u5u (D:ubN) (i:I):ℕ:=if D.k i=0 then 0 else if D.k i=1 then 12 else
  if D.k i=3 then 125 else if utl D i then 74 else 56
def uvq (D:ubN):L→ℕ:=Function.extend x (uma D) (fun _=>0)
def ur3 (D:ubN):L→ℕ:=Function.extend x (u5u D) (fun _=>0)
def u3w (D:ubN):L→L:=Function.extend x (y D) (fun _=>0)
def tr60 (v:L):K[X]→+*L[X]:=(shifted v).comp (mapRingHom ι)
theorem uAmz (j:I) (m:ℕ) (u:K[X]):
  X^m∣tr60 (x j) u↔(X-C (BinaryIRSProfile.domain j))^m∣u:=by
 change X^m∣taylor (ι (BinaryIRSProfile.domain j)) (u.map ι)↔_
 rw[uqU,←Polynomial.map_dvd_map' ι (x:=(X-C (BinaryIRSProfile.domain j))^m)]
 simp only[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
theorem uBPT (D:ubN) (v:L):
  (h D).map (shifted v)=C (tr60 v (D.gj 2))*X^4+C (tr60 v (D.gj 1))*X^2+C (tr60 v (D.gj 0)):=by
  rw[N47.h,ugW.h0]
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,tr60,
   RingHom.comp_apply]
theorem mark60 (j:I) (ord:OrdinaryOrder (sh D j) 4):utl D j:=by
 let v:=x j
 let z:=y D j
 let c:=D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0
 have e:tr60 v (C (D.y j))=C z:=by
  change taylor _ ((C (D.y j)).map ι)=_
  rw[map_C,taylor_C]
 have q:sh D j=C (tr60 v (D.gj 2))*X^4+C (tr60 v (D.gj 1))*X^2+C (tr60 v c):=by
  rw[sh,uBF2,uBPT]
  simp only[add_comp,mul_comp,pow_comp,X_comp,C_comp]
  change C (tr60 v (D.gj 2))*(C (C z)+X)^4+C (tr60 v (D.gj 1))*(C (C z)+X)^2+C (tr60 v (D.gj 0))=_
  unfold c
  rw[show (C (C z)+X:BiPoly L)^4=C (C z)^4+X^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq]
  simp only[_root_.map_add,_root_.map_mul,_root_.map_pow,e]
  ring
 have q2:(sh D j).coeff 2=tr60 v (D.gj 1):=by rw[q];simp[coeff_C_mul_X_pow,coeff_C]
 have q0:(sh D j).coeff 0=tr60 v c:=by rw[q];simp[coeff_C_mul_X_pow]
 constructor
 ·rw[←uAmz,←q2,X_pow_dvd_iff];intro i hi;exact ord i 2 (by omega)
 ·change (X-C (BinaryIRSProfile.domain j))^4∣c
  rw[←uAmz,←q0,X_pow_dvd_iff];intro i hi;exact ord i 0 (by omega)
theorem uDd7 (ct:ChartNative47 D) (S:ubh D) (k:∀i,D.k i≤3) (v:L)
  (g:Curve L) (an:g.a≠0) (hp:g.Prim) (rn:resultant g.f g.h 5 4≠0)
  (gf:Near47 g.f (shiftBi v (u3w D v) (f D))) (gh:Near47 g.h (shiftBi v (u3w D v) (h D))):
  ∃(grid:Bool) (n:ℕ) (o:Bool),Scene.inputs g grid n o ∧
     uvq D v=fee0 grid n∧allowance grid n≤ur3 D v ∧
     (uvq D v=0∨uvq D v=2∨uvq D v=4∧X∣tr60 v (D.gj 1)∨uvq D v=5) ∧
     (0<uvq D v→grid=true∧uvq D v≤n+1∧(uvq D v=5→5≤n)):=by
 by_cases e:∃i:I,x i=v
 ·obtain ⟨i,rfl⟩:=e
  have u:u3w D (x i)=y D i:=x_inj.extend_apply _ _ _
  rw[u] at gf gh
  rw[show uvq D (x i)=uma D i from x_inj.extend_apply _ _ _,
      show ur3 D (x i)=u5u D i from x_inj.extend_apply _ _ _]
  obtain ⟨n,a,b,c,l,w⟩:=on_stamp ct S i (k i) g gf gh
  refine ⟨true,n,decide (i∈off S),⟨an,hp,rn,fun _=>⟨a,b,c⟩⟩,?_⟩
  have top:=a.top
  by_cases lo:D.k i≤1
  ·obtain ⟨m,s,p,q,d⟩:=ct.low i lo
   have nm:n=m:=by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    ·exact a.ex.elim (fun e=>e ((gf.ord (by omega:n+1≤8)).mpr fun i j ij=>p i j (by omega)))
       (fun e=>e ((gh.ord (by omega:n+1≤8)).mpr fun i j ij=>q i j (by omega)))
    exact d.elim (fun e=>e ((gf.ord (by omega:m+1≤8)).mp fun i j ij=>a.pf i j (by omega)))
     (fun e=>e ((gh.ord (by omega:m+1≤8)).mp fun i j ij=>a.ph i j (by omega)))
   simp only[uma,u5u,fee0,allowance];split_ifs<;>simp_all<;>omega
  have nz:=w (by omega)
  have dv:X∣tr60 (x i) (D.gj 1):=by
   rw[←pow_one (X:L[X]),uAmz]
   exact (pow_dvd_pow _ (by omega:1≤2*D.k i-3)).trans (ujA.ul2 (D:=D) i)
  -- At a triple site both local equations vanish through order four.
  by_cases tri:D.k i=3
  ·obtain ⟨ph,_,corr⟩:=ct.three i tri
   have hn:5≤n:=by
    by_contra! lt
    have pf:=(gf.ord (by decide:5≤8)).mpr (top_five ph corr)
    have pq:=(gh.ord (by decide:5≤8)).mpr ph
    exact a.ex.elim (fun e=>e (fun j k jk=>pf j k (by omega))) (fun e=>e (fun j k jk=>pq j k (by omega)))
   have hn':n=5:=by omega
   simp[hn',uma,u5u,tri,allowance,fee0]
  have ne:n≠5:=by
   intro eq
   obtain ⟨_,_,_,_,ex⟩:=ct.two i (by have:=k i;omega)
   subst n
   exact ex.elim (fun h=>h ((gf.ord (by decide:5≤8)).mp a.pf)) (fun h=>h ((gh.ord (by decide:5≤8)).mp a.ph))
  have eq:uma D i=4:=by unfold uma;split_ifs <;>omega
  rw[eq]
  refine ⟨by simp[fee0,ne,show n≠0 by omega,show ¬n≤2 by omega],?_,.inr (.inr (.inl ⟨rfl,dv⟩)),fun _=>⟨rfl,by omega,by omega⟩⟩
  have mark:n≥4→utl D i:=by
   intro a4
   exact mark60 i ((gh.ord (by decide:4≤8)).mp fun i j ij=>a.ph i j (by omega))
  simp only[u5u,allowance]
  split_ifs<;>first |omega| exact False.elim ((by assumption:¬utl D i) (mark (by omega)))
 refine ⟨false,0,false,⟨an,hp,rn,by intro h;contradiction⟩,?_⟩
 simp[uvq,ur3,Function.extend_apply' _ _ _ e,fee0,allowance]
end ugI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlendStamp60
