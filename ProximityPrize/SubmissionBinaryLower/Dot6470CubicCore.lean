import Mathlib.Tactic

namespace ProximityPrize.SubmissionBinaryLower.Dot6470Cubic
open scoped BigOperators
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
abbrev N:ℕ:=2097152
abbrev wY:ℕ:=1048575
abbrev A:ℕ:=1477300
def fmSumTo (f:ℕ→ℕ) (n:ℕ):ℕ:=
 Nat.rec 0 (fun k acc=> Nat.add acc (f k)) n
def fmE1 (wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (Nat.sub
   (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)) 2))
  0
def fmE (wY W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmE1 wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmE1 wY W k 1) 0)) (Nat.add s 1)
def fmR (m s:ℕ):ℕ:=
 fmSumTo (fun q=>
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2)
   (cond (Nat.ble (Nat.add q 1) s) (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2) 0))
   (cond (Nat.ble (Nat.add q 2) s) (Nat.mul (Nat.sub (Nat.sub s 1) q) (Nat.sub m q)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
def cubicMultiplicity (k:ℕ):ℕ:=max k (2*k-3)
def leadingMultiplicity (b k:ℕ):ℕ :=
 min (2*max (if b<k then 1 else 0) (k-1-b))
  (1+2*max (if b+1<k then 1 else 0) (k-2-b))
def arklibBoundPowQ (q B H:ℕ):ℚ:=
 let theta:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let psi:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+theta*((q:ℚ)*(B:ℚ)+(H:ℚ)*psi) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
abbrev quotCap:ℕ:=18_000_000_000_000_000_000
structure Ticket where
 m:ℕ
 s:ℕ
 tilt:ℕ
 height:ℕ
 weight:ℕ
 credit:ℕ
 multiplier:ℕ
def common65 (k:ℕ):ℕ:=min 3 (k-5)
def Ticket.used65 (t:Ticket) (k:ℕ):ℕ:=if t.credit=0 then 0 else common65 k
/-- Store twice the tilt so the intercept can have the same parity.
    An odd tilt allows an odd total demand.  At odd multiplicities both
    terms have the same residue, so the integer local order is exact. -/
def Ticket.demand (t:Ticket):ℕ:=2*t.m-t.tilt%2
def Ticket.mu (t:Ticket) (k:ℕ):ℕ:=
 t.m-(t.tilt%2+t.tilt*(cubicMultiplicity (min k t.m)-t.used65 (min k t.m)))/2
def Ticket.degree (t:Ticket) (upper:ℕ):ℕ:=
 (3*t.weight+t.s*(upper-3*(wY-1)))/wY
def Ticket.resultantHeight (t:Ticket):ℕ:=3*t.height+t.s*198
def Ticket.orderCost (t:Ticket) (k:ℕ):ℕ:=
 t.height*(fmR (t.mu k) t.s-fmR (t.mu k-k) (t.s-3))
def Ticket.base (t:Ticket) (lower:ℕ):ℤ:=
 (fmE wY t.weight t.s:ℤ)*(t.height+1-(t.weight/(wY-1):ℕ)) -
 (fmE wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1) -
 N*((fmR t.m t.s:ℤ)+fmR t.m (t.s-3)*((198+(t.s-3)+2*t.m:ℕ):ℤ))
def Ticket.valid (upper:ℕ) (t:Ticket):Bool:=
 decide (0<t.m∧3≤t.s∧198+t.s+2*t.m+t.weight/(wY-1)≤t.height∧
  t.weight+t.tilt*(upper-3*(wY-1))<t.demand*A+t.tilt*t.credit ∧
  max (t.resultantHeight:ℚ) (arklibBoundPowQ 1 (t.degree upper) t.resultantHeight)≤quotCap)
structure Interval where
 b:ℕ
 lower:ℕ
 upper:ℕ
 fit:ℕ
 mult:ℕ
 lead:ℕ
 floor:ℤ
 tickets:List Ticket
def Interval.cutoff (c:Interval):ℕ:=
 c.tickets.foldr (fun t n=> max t.m n) 0
def Interval.orderCost (c:Interval) (k:ℕ):ℤ:=
 (c.tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost k)).sum
def Interval.base (c:Interval):ℤ:=
 (c.tickets.map (fun t=> (t.multiplier:ℤ)*t.base c.lower)).sum
/-- At top degrees ten and twelve, use the polar fit constraint.
    The independent leading-coefficient inequality is retained. -/
def fitOrder67 (b k:ℕ):ℕ:=if b=5 ∨ b=6 then 4*k-3 else cubicMultiplicity k
def missOrder67 (b k:ℕ):ℕ:=if b=5 ∨ b=6 then 0 else leadingMultiplicity b k
def cap67 (b W:ℕ):ℕ:=if b=5 ∨ b=6 then 2*W-3*(wY-1) else W-3*(wY-1)
def Interval.fitCost (c:Interval) (k:ℕ):ℤ:=
 -(c.fit:ℤ)+(c.mult:ℤ)*fitOrder67 c.b k
def Interval.missCost (c:Interval) (k:ℕ):ℤ:=
 (c.mult:ℤ) * ↑(missOrder67 c.b k)
def Interval.leadingCost (c:Interval) (k:ℕ):ℤ:=
 (c.lead:ℤ)*leadingMultiplicity c.b k
def Interval.guard65 (c:Interval) (t:Ticket):Bool:=
 decide (t.credit=0 ∨ (c.b=5 ∧ c.tickets.any (fun a=> decide
   (a.m=9 ∧ a.s=3 ∧ a.tilt=0 ∧ a.credit=0 ∧
    (↑(a.height*(255*N+4*t.credit)):ℤ)<a.base c.lower))=true))
def Interval.valid (c:Interval):Prop:=
 c.tickets.all (Ticket.valid c.upper)=true ∧
 (List.range (c.cutoff+1)).all (fun k=> decide
  (c.floor≤c.missCost k+c.leadingCost k-c.orderCost k ∧
   c.floor≤c.fitCost k+c.leadingCost k-c.orderCost k))=true ∧
 -(c.fit:ℤ)*A+(c.mult:ℤ)*(cap67 c.b c.upper:ℕ) +
  (c.lead:ℤ)*(c.upper-3*(wY-1)-2*c.b*wY:ℕ)-c.base<N*c.floor ∧ c.tickets.all c.guard65=true
instance (c:Interval):Decidable c.valid:=by
 unfold Interval.valid
 infer_instance
theorem leadingMultiplicity_mono (b:ℕ):Monotone (leadingMultiplicity b):=by
 intro j k h
 unfold leadingMultiplicity
 have ha:(if b<j then 1 else 0)≤(if b<k then 1 else 0):=by split_ifs<;>omega
 have hc:(if b+1<j then 1 else 0)≤(if b+1<k then 1 else 0):=by split_ifs<;>omega
 apply min_le_min
 ·exact Nat.mul_le_mul_left _ (max_le_max ha (by omega))
 ·exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le_max hc (by omega))) _
theorem le_cutoff {c:Interval} {t:Ticket} (ht:t∈c.tickets):t.m≤c.cutoff:=by
 unfold Interval.cutoff
 revert ht
 induction c.tickets with
 | nil=> simp
 | cons t' ts ih=>
  simp only[List.mem_cons,List.foldr_cons]
  rintro (rfl | hh)
  ·exact le_max_left _ _
  ·exact (ih hh).trans (le_max_right _ _)
theorem clipped_orderCost (c:Interval) (k:ℕ):
  c.orderCost (min k c.cutoff)=c.orderCost k:=by
 unfold Interval.orderCost
 congr 1
 apply List.map_congr_left
 intro t ht
 have hl:=le_cutoff ht
 have hv:t.mu (min k c.cutoff)=t.mu k:=by
  unfold Ticket.mu
  rw[min_assoc,Nat.min_eq_right hl]
 have hm:t.mu k≤t.m:=Nat.sub_le _ _
 simp only[Ticket.orderCost,hv,show t.mu k-min k c.cutoff=t.mu k-k by omega]
theorem sum_leadingCost {ι:Type*} [Fintype ι] (c:Interval) (k:ι→ℕ):
  (∑ i,c.leadingCost (k i)) =
   (c.lead:ℤ) * ↑(∑ i,leadingMultiplicity c.b (k i)):=by
 unfold Interval.leadingCost
 rw[Nat.cast_sum,Finset.mul_sum]
theorem sum_fitCost {ι:Type*} [Fintype ι] [DecidableEq ι] (c:Interval) (k:ι→ℕ) (fit:Finset ι):
  (∑ i,if i∈fit then c.fitCost (k i) else c.missCost (k i)) =
   -(c.fit:ℤ)*(fit.card:ℤ)+(c.mult:ℤ) * ↑(∑ i,if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i)):=by
 classical
 have hfilter:(Finset.univ:Finset ι).filter (·∈fit)=fit:=by ext i;simp
 have step (i:ι):(if i∈fit then c.fitCost (k i) else c.missCost (k i)) =
   (if i∈fit then -(c.fit:ℤ) else 0) +
   (c.mult:ℤ)*↑(if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i)):=by
  by_cases hi:i∈fit<;>simp only[hi,if_true,if_false,Interval.fitCost,Interval.missCost,zero_add]
 simp_rw[step]
 rw[Finset.sum_add_distrib,← Finset.sum_filter,hfilter,Finset.sum_const,nsmul_eq_mul,
  ← Finset.mul_sum,Nat.cast_sum]
 ring
theorem sum_orderCost {ι:Type*} [Fintype ι] (tickets:List Ticket) (k:ι→ℕ):
  (∑ i,(tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost (k i))).sum) =
  (tickets.map (fun t=> (t.multiplier:ℤ) * ↑(∑ i,t.orderCost (k i)))).sum:=by
 induction tickets with
 | nil=> simp
 | cons t ts ih=>
  simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,Nat.cast_sum,Finset.mul_sum]
theorem exists_ticket {ι:Type*} [Fintype ι] [DecidableEq ι] (c:Interval) (hc:c.valid) (k:ι→ℕ) (fit:Finset ι)
  (hN:Fintype.card ι=N) (hfit:A≤fit.card)
  (hmult:(∑ i,if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i))≤cap67 c.b c.upper)
  (hlead: ∑ i,leadingMultiplicity c.b (k i)≤c.upper-3*(wY-1)-2*c.b*wY):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower:=by
 classical
 by_contra! hnone
 have per (i:ι):
   c.floor≤(if i∈fit then c.fitCost (k i) else c.missCost (k i))+c.leadingCost (k i)-c.orderCost (k i):=by
  let j:=min (k i) c.cutoff
  have hj:j∈List.range (c.cutoff+1):=List.mem_range.mpr (by dsimp[j];omega)
  have h:=of_decide_eq_true (List.all_eq_true.mp hc.2.1 j hj)
  have hr:=clipped_orderCost c (k i)
  have hL:c.leadingCost j≤c.leadingCost (k i):=by
   unfold Interval.leadingCost
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact_mod_cast leadingMultiplicity_mono c.b (min_le_left (k i) c.cutoff)
  have hF:c.fitCost j≤c.fitCost (k i):=by
   unfold Interval.fitCost
   have hm:fitOrder67 c.b j≤fitOrder67 c.b (k i):=by
    unfold fitOrder67 cubicMultiplicity
    dsimp only[j]
    split <;> omega
   have hmZ:(fitOrder67 c.b j:ℤ)≤(fitOrder67 c.b (k i):ℤ):=by exact_mod_cast hm
   exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmZ (Int.natCast_nonneg c.mult))
  by_cases hf:i∈fit
  ·rw[if_pos hf];change c.orderCost j=_ at hr;linarith [h.2]
  ·have hM:c.missCost j≤c.missCost (k i):=by
    unfold Interval.missCost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold missOrder67
    split
    ·exact le_rfl
    ·exact_mod_cast leadingMultiplicity_mono c.b (min_le_left (k i) c.cutoff)
   rw[if_neg hf]
   change c.orderCost j=_ at hr
   linarith [h.1]
 have tally:=Finset.sum_le_sum (s:=(Finset.univ:Finset ι)) (fun i _=> per i)
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_fitCost,sum_leadingCost] at tally
 simp only[Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at tally
 change (N:ℤ)*c.floor≤_ at tally
 have hcost:c.base ≤ ∑ i:ι,c.orderCost (k i):=by
  unfold Interval.base Interval.orderCost
  rw[sum_orderCost]
  generalize c.tickets=ts at *
  induction ts with
  | nil=> simp
  | cons t ts ih=>
   simp only[List.map_cons,List.sum_cons]
   exact add_le_add (mul_le_mul_of_nonneg_left (hnone t (by simp)) (by positivity))
    (ih fun v hv=> hnone v (by simp[hv]))
 have ha: -(c.fit:ℤ)*(fit.card:ℤ) ≤ -(c.fit:ℤ)*A:=
  mul_le_mul_of_nonpos_left (by exact_mod_cast hfit) (neg_nonpos.mpr (Int.natCast_nonneg _))
 have hb:(c.mult:ℤ)*↑(∑ i,if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i)) ≤
   (c.mult:ℤ)*(cap67 c.b c.upper:ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hmult) (by positivity)
 have hd:(c.lead:ℤ)*↑(∑ i,leadingMultiplicity c.b (k i)) ≤
   (c.lead:ℤ)*(c.upper-3*(wY-1)-2*c.b*wY:ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hlead) (by positivity)
 linarith [hc.2.2.1]
/- When the leading coefficient has Y-degree ten, every position of order
   six or more contributes even on a miss.  At small total contribution
   a multiplicity-nine interpolant works directly.  Otherwise the other
   tickets can deduct the certified amount from the cost of the tilt. -/
private lemma rank9_65 (k:ℕ) :
 fmR 9 3 - fmR (9-k) 0 ≤ 255+4*common65 k:=by
 by_cases h:k≤8
 ·interval_cases k <;> decide +kernel
 ·rw[show 9-k=0 by omega,show common65 k=3 by unfold common65;omega]
  decide +kernel

private theorem basic65 {ι:Type*} [Fintype ι] (k:ι→ℕ) (t:Ticket)
 (hm:t.m=9) (hs:t.s=3) (hr:t.tilt=0) (hN:Fintype.card ι=N) :
 (∑ i,t.orderCost (k i)) ≤ t.height * (255*N + 4*(∑ i,common65 (k i))):=by
 have h (i:ι) : t.orderCost (k i) ≤ t.height*(255+4*common65 (k i)):=by
  have mu:t.mu (k i)=9:=by simp [Ticket.mu,hr,hm]
  unfold Ticket.orderCost
  rw[mu,hs]
  exact Nat.mul_le_mul_left _ (rank9_65 _)
 have a:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> h i)
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    hN,smul_eq_mul,mul_comm N,←Finset.mul_sum] at a
 exact a

theorem choose65 {ι:Type*} [Fintype ι] [DecidableEq ι] (c:Interval) (hc:c.valid) (k:ι→ℕ) (fit:Finset ι)
  (hN:Fintype.card ι=N) (hfit:A≤fit.card)
  (hmult:(∑ i,if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i))≤cap67 c.b c.upper)
  (hlead: ∑ i,leadingMultiplicity c.b (k i)≤c.upper-3*(wY-1)-2*c.b*wY):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower ∧
    t.credit ≤ ∑ i,common65 (k i) ∧ (t.credit≠0 → c.b=5):=by
 obtain ⟨t,ht,h⟩:=exists_ticket c hc k fit hN hfit hmult hlead
 have guard:=List.all_eq_true.mp hc.2.2.2 t ht
 unfold Interval.guard65 at guard
 rcases of_decide_eq_true guard with none | ⟨hb,guard⟩
 ·exact ⟨t,ht,h,by omega,by simp[none]⟩
 by_cases big:t.credit ≤ ∑ i,common65 (k i)
 ·exact ⟨t,ht,h,big,fun _=> hb⟩
 obtain ⟨a,ha,g⟩:=List.any_eq_true.mp guard
 obtain ⟨hm,hs,hr,hz,ok⟩:=of_decide_eq_true g
 refine ⟨a,ha,?_,by omega,by simp[hz]⟩
 have u:255*N + 4*(∑ i,common65 (k i)) ≤ 255*N+4*t.credit:=by omega
 have v:=(basic65 k a hm hs hr hN).trans (Nat.mul_le_mul_left a.height u)
 exact lt_of_le_of_lt (Int.ofNat_le.mpr v) ok


/-- A box additionally uses the true number of common local orders in [loC,hiC].
No extra geometric assumption is made by the finite cover: for b=5 the sum is
bounded by the leading-order budget. For a guarded row choose65 handles its credit. -/
structure Cell where
 row : Interval
 loC : ℕ
 hiC : ℕ
 upC : ℕ
 downC : ℕ

def Cell.net (a:Cell) : ℤ := (a.upC:ℤ)-(a.downC:ℤ)
def Cell.extra (a:Cell) (k:ℕ) : ℤ := a.net * common65 k
def Cell.valid (a:Cell) : Prop :=
 a.row.tickets.all (Ticket.valid a.row.upper)=true ∧
 a.row.tickets.all (fun t=>decide (t.credit≤a.loC ∧ (t.credit≠0→a.row.b=5)))=true ∧
 (List.range (a.row.cutoff+1)).all (fun k=>decide (
  a.row.floor≤a.row.missCost k+a.row.leadingCost k+a.extra k-a.row.orderCost k ∧
  a.row.floor≤a.row.fitCost k+a.row.leadingCost k+a.extra k-a.row.orderCost k))=true ∧
 -(a.row.fit:ℤ)*A+(a.row.mult:ℤ)*cap67 a.row.b a.row.upper+
 (a.row.lead:ℤ)*(a.row.upper-3*(wY-1)-2*a.row.b*wY:ℕ)+
 (a.upC:ℤ)*a.hiC-(a.downC:ℤ)*a.loC-a.row.base<N*a.row.floor ∧ 8≤a.row.cutoff
instance (a:Cell) : Decidable a.valid := by unfold Cell.valid;infer_instance
end ProximityPrize.SubmissionBinaryLower.Dot6470Cubic
