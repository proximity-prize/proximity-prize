import ProximityPrize.SubmissionLower.PeakJet7114
import ProximityPrize.SubmissionLower.PeakLedger7114
import ProximityPrize.SubmissionLower.RevisedPayment
import ProximityPrize.SubmissionLower.PeakLots7114
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def capped (a : Lot) (n : ℕ) :=
  if a.steps < 100 then squeeze a n
  else if 100*n ≤ (200-a.steps)*a.denom then ceiling (a.weight*100000000*n) a.denom
  else a.price
def reduced (f : ℕ → ℕ) (a : Lot) :=
  if a.slot = 0 ∧ 0 < f a.stop then min a.price (capped a (f a.stop)) else a.price
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ} {a : Lot} {s : Scheme}
variable {n : ℕ} {f : ℕ → ℕ}

theorem cap_bound (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    ∑ i ∈ I, collect a (r i) ≤ budget (capped a n) := by
  by_cases hs : a.steps < 100
  · simpa only [capped,collect,if_pos hs] using shrink h hd hi
  rw [capped,if_neg hs]
  split
  case isFalse => exact total h hd ht
  rename_i he
  have hm : 100*budget n ≤ (100-(↑(a.steps-100 : ℕ) : ℚ))*budget a.denom := by
    have hu := Nat.cast_le (α:=ℚ) |>.mpr he
    have h₀ : 100 ≤ a.steps := by omega
    have h₁ : a.steps ≤ 200 := by omega
    unfold budget
    push_cast [Nat.cast_sub h₀,Nat.cast_sub h₁] at hu ⊢
    linarith only [hu]
  have bound : ∑ i ∈ I, credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay (r i)) ≤ budget n := by
    apply le_trans _ hi
    apply sum_le_sum
    intro i ii
    have hp : a.pay (r i) ≤ budget n := (single_le_sum h.1 ii).trans hi
    rw [credit,if_neg (by linarith only [hm,hp])]
    split
    · exact le_rfl
    exact h.1 i ii
  simp only [collect,if_neg hs,← sum_div,← mul_sum]
  apply (div_le_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left bound (Dual.val_nn a.weight))
  have hq := Nat.cast_le (α:=ℚ) |>.mpr (ceil_ge (a.weight*100000000*n) a.denom hd)
  change value a.weight * budget n ≤ _
  unfold budget value rat
  push_cast at hq ⊢
  linarith only [hq]

def Trim (f : ℕ → ℕ) (a : Lot) (I : Finset ι) (r : ι → Entry) : Prop :=
  a.slot = 0 → 0 < f a.stop → (∑ i ∈ I, a.pay (r i)) ≤ budget (f a.stop)
theorem trim_bound (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150) (hr : Trim f a I r) :
    ∑ i ∈ I, collect a (r i) ≤ budget (reduced f a) := by
  unfold reduced
  split
  · rename_i hp
    rcases le_total a.price (capped a (f a.stop)) with hy|hy
    · rw [min_eq_left hy]
      exact total h hd ht
    rw [min_eq_right hy]
    exact cap_bound h hd ht (hr hp.1 hp.2)
  exact total h hd ht

theorem reduce_all {l : List Lot}
    (h : ∀ a ∈ l, a.Full I (fun v => row (r v) (z v) a.slot))
    (ok : ∀ a ∈ l, 0 < a.denom ∧ a.steps ≤ 150)
    (ht : ∀ a ∈ l, Trim f a I r) :
    ∑ i ∈ I, (l.map (fun a => collect a (row (r i) (z i) a.slot))).sum ≤
      budget (l.map (reduced f)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (reduced f a+(l.map (reduced f)).sum) =
      budget (reduced f a)+budget (l.map (reduced f)).sum by unfold budget;push_cast;ring]
    have ha := ok a (by simp)
    apply add_le_add _ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (fun j hj => ok j (List.mem_cons_of_mem _ hj)) (fun j hj => ht j (List.mem_cons_of_mem _ hj)))
    apply trim_bound (h a (by simp)) ha.1 ha.2
    intro he hp
    have hh := ht a (by simp) he hp
    simp only [he,row,show (0:ℕ) ≠ 4 by decide,if_neg] at *
    exact hh

theorem combined {upper n : ℕ} {x : ℚ}
    (hc : ∀ i ∈ I, (r i).N ≤ charge s (r i) (z i))
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => collect a (row (r i) (z i) a.slot))).sum) ≤ budget n) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main*upper*500000 + n) := by
  have hu := sum_le_sum hc
  unfold charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget n = budget (s.main * upper * 500000 + n) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual Settlement ExtraJet
structure Plan where
  range : ExtraJet.Range
  root : ℕ → ℕ
  table : Rows
  quota : ℕ → ℕ
  proof : PeakComplete range 11431922 root table
/-- Each window pays the full price of its lots in both regimes. -/
def selectPlan (_ : Bin) : Option Plan := none
def tax : Option Plan → ℕ → ℕ
  | some p => p.quota
  | none => fun _ => 0
def fits (c : ExtraJet.Range) (i j : Bin) :=
  0 < c.n ∧ 0 < c.q ∧ 215000 < c.top ∧ c.top-215000 ≤ c.first ∧
  i.stop ≤ c.top ∧ c.q ≤ i.lo ∧ c.first ≤ i.gap ∧ j.gap ≤ c.gap
instance (c : ExtraJet.Range) (i j : Bin) : Decidable (fits c i j) := by unfold fits;infer_instance
def ready (i j : Bin) : Option Plan → Bool
  | none => true
  | some p => decide (fits p.range i j) && (sale i).lots.all
      (fun a => if a.slot=0 ∧ 0 < p.quota a.stop then
          pulse p.table a.stop (p.quota a.stop) else true)
def totalDue (i : Bin) := (sale i).main * i.hi * 500000 +
  ((sale i).lots.map (reduced (tax (selectPlan i)))).sum
def ceilingOk (i j : Bin) := budget (totalDue i) + wide (mkFrame 11431922 15480 i j) < 26494/100
instance (i j : Bin) : Decidable (ceilingOk i j) := by unfold ceilingOk;infer_instance
def approved (i j : Bin) :=
  ready i j (selectPlan i) && decide (100000000 ≤ (sale i).main ∧ ceilingOk i j)
def allApproved := (bp0::peakLane).all fun i => (bp0::peakLane).all fun j =>
  if i.lo = j.lo ∨ i.hi = j.lo then approved i j else true
theorem ok : allApproved = true := by decide +kernel

variable {i j : Bin}
theorem lookup (hi : i ∈ bp0::peakLane) (hj : j ∈ bp0::peakLane)
    (adj : i=j ∨ i.hi=j.lo) :
    ready i j (selectPlan i) = true ∧ 100000000 ≤ (sale i).main ∧ ceilingOk i j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo=j.lo ∨ i.hi=j.lo := adj.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,approved,Bool.and_eq_true,decide_eq_true_eq] using h

open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Module Iris71.Geo
variable {N : Net Ω (Fin 5)} {G C : ℕ} {L : Layers (value 11431922)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {fees : ℕ → ℕ → Prop}
theorem shadow (reg : Register N C (15480/1000) i pool b r)
    (sv : WindowSurvey N G C (15480/1000) L)
    (loc : Located N C L fees (bp0::peakLane) i j)
    (src : FourSources Interval.billPeak N C L i pool r)
    (t : TagShadow N C (value (j.gap+215100)) (304/100)) :
    ∀ a ∈ (sale i).lots, Trim (tax (selectPlan i)) a pool r := by
  have ha := (lookup loc.row loc.chosen loc.adjacent).1
  cases he : selectPlan i with
  | none =>
    intro a _ _ h
    exact (Nat.lt_irrefl _ h).elim
  | some p =>
    rw [he] at ha
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ha
    have base : PeakSource N C L pool (fun P => (r P).g) (fun P => (r P).t) (fun P => (r P).N)
        (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) Interval.mgPeak :=
      ⟨src.g,loc.lower,t,Interval.billPeak.gv⟩
    have times : Mass pool (fun P => (r P).g) (fun P => (r P).t) (value 215000) (value p.range.top) :=
      ⟨src.g.nonneg,reg.time,fun P hp => (reg.stop P hp).trans (Dual.val_le.mpr ha.1.2.2.2.2.1)⟩
    have valid : Valid p.range (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) := by
      obtain ⟨hn,hq,hl,he',ht,hlo,hg,hj⟩ := ha.1
      exact ⟨hn,hq,hl,he',(clock_range loc.valid).2.1,
        Dual.val_le.mpr (Nat.sub_le_sub_right ht _),(rat_le (by decide : 0 < 200)).mpr hlo,
        Dual.val_le.mpr hg,Dual.val_le.mpr (loc.gap.trans hj),Dual.val_le.mpr (Nat.add_le_add_right hj _)⟩
    intro a hm h₀ hp
    change 0 < p.quota a.stop at hp
    have h := List.all_eq_true.mp ha.2 a hm
    simp only [h₀,hp,true_and,if_true] at h
    unfold Lot.pay
    simp only [h₀,coord]
    exact p.proof.moment sv valid base times h
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Settlement Iris71.Dual
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {z : ι → ℚ}

theorem weighted {i j : Bin} {card : ℕ} {x : ℚ}
    (hi : i ∈ bp0::peakLane) (hj : j ∈ bp0::peakLane) (hadj : i=j ∨ i.hi=j.lo)
    (hs : (mkFrame 11431922 15480 i j).safe (peakCost i))
    (hgrid : ∀ a ∈ (sale i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (sale i))
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame 11431922 15480 i j).bill ∨
      ((card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + wide (mkFrame 11431922 15480 i j)) ∧
      (∀ b ∈ (sale i).lots, Trim (tax (selectPlan i)) b I r)) :
    card < 264940000000000000 := by
  have hv := List.all_eq_true.mp auctionOk i hi
  change legal (sale i) i.hi (peakCost i) = true at hv
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have ok : ∀ a ∈ (sale i).lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hv.1.2 a ha,hv.2 a ha⟩
  have hc : ∀ a ∈ I, (r a).N ≤ charge (sale i) (r a) (z a) := by
    intro a ha
    obtain ⟨x,u,h⟩ := hrow a ha
    exact cover u ok h
  obtain ⟨_,spare,hw⟩ := lookup hi hj hadj
  have h₀ := (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr spare)
  have hu (y : ℕ) := combined (n:=y) hc h₀ hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  rcases loss with he|⟨he,ht⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
    have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (peakCost i) := by
      rw [← hv.1.1]
      exact hu _ (collect_all hgrid ok)
    unfold budget at hr
    unfold Settlement.scale at he
    linarith only [hr,hb,he]
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (totalDue i) := hu _ (reduce_all hgrid ok ht)
  unfold ceilingOk at hw
  unfold Settlement.scale at he
  linarith only [hr,he,hw]
end Iris71.Certificate.Corridor.Auction.Peak
end
