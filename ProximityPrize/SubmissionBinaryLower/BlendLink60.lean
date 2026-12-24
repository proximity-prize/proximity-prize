import ProximityPrize.SubmissionBinaryLower.BlendDouble63
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectSky51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSceneLoad51


set_option Elab.async false
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD B6407Prefix B6407Prefix.Jet49 FifthJet Sections51 Sections51.Grove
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
theorem rowSquare60 {A:Type} (S:Finset A) (r:I→ I→ Prop) [DecidableRel r]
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
  refine rowSquare60 (p.S j) (tie P Q M j) (swap P Q M j) (merge P Q M j pq) c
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
def fee0 (grid:Bool) (n:ℕ):ℕ:=if grid=false∨n=0 then 0 else if n≤2 then 2 else 4
def allowance (grid:Bool) (n:ℕ):ℕ:=if grid=false∨n=0 then 0 else if n≤2 then 12 else if n=3 then 56 else 16+16*n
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
 apply le_trans _ (p.simple51 F)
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
 have z:=p.correct51 F s st hs fit co.pf co.ph
 have bn:1<B:=by have:=st.bds.1;have:=s.rc;omega
 have zz:(∑t∈p.cohort51 s,(t.m 1)^2)≤∑t∈p.S 1,(t.m 1)^2:=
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
theorem cost [Infinite L] (dbl:¬(grid=true∧n=2)):price (fee0 grid n) p≤
     4*(resultant g.f g.h 5 4).rootMultiplicity 0+allowance grid n:=by
 have b:=basic p F
 rw[costEq]
 by_cases hit:∃s∈p.S 0,s.P.eval 0=0
 ·obtain ⟨s,hs,h⟩:=hit
  rw[Finset.sum_eq_single_of_mem s hs,if_pos h]
  ·cases grid
   ·simp[fee0,allowance];omega
   rw[(u.2.2.2 rfl).1.first s h]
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
def secondSlack:ℕ:=if 1<B ∧ 0<(∑s∈w.p.S 1,(s.m 1)^2) then 1 else 0

def doubleBump63:ℕ:=if 1<B ∧ ∃s∈w.p.S 1,s.m 0=2 ∧ s.m 1=2 then 1 else 0

theorem doubleSurcharge (j:ℕ) (hj:j∈Finset.range B):
 (∑s∈w.hitSet j,if j≤1 then 4*s.m j+1 else 0)≤
    (if j=0 then 9 else 0)+(if j=1 then 3+4*secondSlack w+4*doubleBump63 w else 0):=by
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
 ·have slope:=Curve.slopeSum60 (w.u.2.2.2 rfl).1 (w.hitSet 1) z inj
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
    by_cases eq:(w.hitSet 1).card=1
    ·have one:w.hitSet 1={u}:=by
      obtain ⟨v,hv⟩:=Finset.card_eq_one.mp eq
      rw[hv] at hu
      rwa[Finset.mem_singleton.mp hu]
     rw[one,Finset.sum_singleton,Finset.card_singleton] at slope
     rw[one,Finset.sum_singleton,Finset.card_singleton]
     by_cases e:u.m 1=2
     ·have h0:u.m 0=2:=(w.u.2.2.2 rfl).1.first u (z u hu)
      rw[doubleBump63,if_pos ⟨Finset.mem_range.mp hj,u,hp,h0,e⟩]
      omega
     omega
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
 have b:5*core w.p+(if 1<B then a 1 else 0)≤5*R:=by
  apply le_trans _ (w.p.simple51 F)
  rw[core,Finset.mul_sum,←eq,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change 5*a j+_≤_*a j
  unfold pay51
  split_ifs<;>omega
 have k:core w.p+secondSlack w+doubleBump63 w≤R:=by
  have base:core w.p+secondSlack w≤R:=by
   change 5*core w.p+(if 1<B then a 1 else 0)≤5*R at b
   change core w.p+(if 1<B∧0<a 1 then 1 else 0)≤R
   split_ifs at b ⊢<;>omega
  unfold doubleBump63
  split_ifs with hc
  ·obtain ⟨bn,s,hs,h0,h1⟩:=hc
   have d:=w.p.doubleLayer63 F s h0 h1 hs bn
   have v:4≤a 1:=by
    have u:=Finset.single_le_sum (f:=fun t:g.Sect B=>(t.m 1)^2)
      (fun _ _=>Nat.zero_le _) hs
    rw[h1] at u
    norm_num at u
    exact u
   have cat:5*core w.p+a 1≤∑j∈Finset.range B,pay51 1 j*∑t∈w.p.S j,(t.m j)^2:=by
    rw[if_pos bn] at eq
    rw[core,Finset.mul_sum,←eq,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    change 5*a j+_≤_*a j
    unfold pay51
    split_ifs<;>omega
   change 6+_≤5*R at d
   unfold secondSlack
   split_ifs<;>omega
  simpa using base
 have u:=Finset.sum_le_sum (doubleSurcharge w)
 rw[Finset.sum_add_distrib] at u
 simp only[Finset.sum_ite_eq',Finset.mem_range] at u
 unfold doublePrice
 simp only[doubleSquare,Finset.sum_add_distrib,←Finset.mul_sum]
 unfold core at k
 change _≤4*R+12
 unfold secondSlack doubleBump63 at *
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
  refine rowSquare60 (w.all j) (tie P Q M j) (swap P Q M j) (merge P Q M j pq) c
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
 obtain ⟨m,mz⟩:=measure_zero_exists L
 obtain ⟨F⟩:=factors_exists g m mz an rn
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
 have l:(price (fee0 grid n) p:ℝ)≤4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+allowance grid n:=
  by exact_mod_cast cost p u F dbl
 intro c
 refine le_trans (priced p s P Q M k _ (fun i=>Or.inr (qn i)) (may u)
  (compat s P Q y z qn rep apx) ke cap c) ?_
 exact add_le_add_left (add_le_add_left (l.trans top) _) _
