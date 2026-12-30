import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.PeakKernel7114
set_option linter.all false

set_option Elab.async false
-- Source module PeakClip7114
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual

def credit (α b y : ℚ) : ℚ :=
  if (100-α)*b < 100*y then b else if α*b < 100*y then y else 0

theorem credit_sum {ι : Type*} {I : Finset ι} {f : ι → ℚ} {α b : ℚ}
    (hb : 0 ≤ b) (ha : α ≤ 50)
    (h : ∀ i ∈ I, 0 ≤ f i) (cap : ∑ i ∈ I, f i ≤ b) :
    ∑ i ∈ I, credit α b (f i) ≤ b := by
  classical
  by_cases large : ∃ i ∈ I, (100-α)*b < 100*f i
  · obtain ⟨i,hi,hi'⟩ := large
    rw [sum_eq_single_of_mem i hi]
    · rw [credit,if_pos hi']
    intro j hj hj'
    have sub : ({j,i} : Finset ι) ⊆ I := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hj
      exact hi
    have both := (sum_le_sum_of_subset_of_nonneg sub (fun a ha _ => h a ha)).trans cap
    rw [sum_pair hj'] at both
    have small : 100*f j ≤ α*b := by linarith only [both,hi']
    have lo : α*b ≤ (100-α)*b := mul_le_mul_of_nonneg_right (by linarith only [ha]) hb
    rw [credit,if_neg (not_lt.mpr (small.trans lo)),if_neg (not_lt.mpr small)]
  push Not at large
  apply le_trans _ cap
  apply sum_le_sum
  intro i hi
  rw [credit,if_neg (not_lt.mpr (large i hi))]
  split
  · exact le_rfl
  exact h i hi

theorem credit_mono {α b y z : ℚ} (ha : 0 ≤ α) (hb : 0 ≤ b) (he : y ≤ z) :
    credit α b y ≤ credit α b z := by
  have pos := mul_nonneg ha hb
  unfold credit
  split_ifs <;> linarith

theorem credit_pct {t b y : ℕ} (ht : t ≤ 100) :
    budget (pct t b y) = credit t (budget b) (budget y) := by
  have hi : (100-t)*b < 100*y ↔ (100-(t:ℚ))*budget b < 100*budget y := by
    rw [← Nat.cast_lt (α:=ℚ)]
    unfold budget
    push_cast [Nat.cast_sub ht]
    constructor <;> intro h <;> linarith
  have lo : t*b < 100*y ↔ (t:ℚ)*budget b < 100*budget y := by
    rw [← Nat.cast_lt (α:=ℚ)]
    unfold budget
    push_cast
    constructor <;> intro h <;> linarith
  unfold pct credit
  simp only [← hi,← lo]
  split_ifs <;> simp [budget]

def collect (a : Lot) (r : Entry) :=
  if a.steps < 100 then a.collect r else
    value a.weight * credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay r) / budget a.denom

variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {a : Lot}
theorem total (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150) :
    ∑ i ∈ I, collect a (r i) ≤ budget a.price := by
  by_cases hs : a.steps < 100
  · simpa only [collect,if_pos hs] using Lot.total h hd
  have hp : 0 < budget a.denom := by unfold budget; positivity
  have hh : (↑(a.steps-100 : ℕ) : ℚ) ≤ 50 := by exact_mod_cast (show a.steps-100 ≤ 50 by omega)
  have hu := credit_sum hp.le hh h.1 h.2
  simp only [collect,if_neg hs,← sum_div,← mul_sum]
  apply (div_le_iff₀ hp).mpr
  apply (mul_le_mul_of_nonneg_left hu (Dual.val_nn a.weight)).trans
  rw [Lot.price,if_neg (show a.steps ≠ 0 by omega)]
  change value a.weight * _ ≤ _
  unfold budget value rat
  push_cast
  exact le_of_eq (by ring)

variable {x : Quote} {e : Entry}
theorem lower (u : x.Applies e) (hd : 0 < a.denom) (ht : a.steps ≤ 150) :
    budget (earned x a)*e.N ≤ collect a e := by
  by_cases hs : a.steps < 100
  · simpa only [earned,collect,if_pos hs] using Quote.lower u hd
  have hp : 0 < budget a.denom := by unfold budget; positivity
  have hh : budget (x.one a.slot*(a.stop-x.time)) ≤ a.pay e := by
    have hx : value (x.one a.slot)*value (a.stop-x.time) ≤ a.pay e :=
      mul_le_mul (u.base _) (Quote.time_pay u) (Dual.val_nn _) ((Dual.val_nn _).trans (u.base _))
    rw [← show value (x.one a.slot)*value (a.stop-x.time) = budget (x.one a.slot*(a.stop-x.time)) by
      unfold budget value rat;push_cast;ring]
    exact hx
  let n := pct (a.steps-100) a.denom (x.one a.slot*(a.stop-x.time))
  have hm : budget n ≤ credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay e) := by
    unfold n
    rw [credit_pct (by omega)]
    exact credit_mono (Nat.cast_nonneg _) hp.le hh
  rw [earned,if_neg hs,collect,if_neg hs]
  apply (le_div_iff₀ hp).mpr
  have hu := Nat.cast_le (α:=ℚ) |>.mpr (Nat.div_mul_le_self (x.size*a.weight*n) a.denom)
  have hl : budget (x.size*a.weight*n/a.denom)*e.N*budget a.denom ≤
      (value x.size*e.N)*(value a.weight*budget n) := by
    have hy := mul_le_mul_of_nonneg_right hu u.nonneg
    unfold value rat budget
    push_cast at hy ⊢
    linarith only [hy]
  apply hl.trans
  apply le_trans (mul_le_mul_of_nonneg_right u.count
    (mul_nonneg (Dual.val_nn _) (by unfold budget;positivity)))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left hm (Dual.val_nn _)
end Iris71.Certificate.Corridor.Auction.Peak
end

-- Source module PeakLedger7114
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def row (r : Entry) (z : ℚ) (j : ℕ) : Entry :=
  {r with J := if j = 4 then z else r.J}
def atSlot (x : Quote) (j : ℕ) : Quote :=
  {x with rate := fun k => if k = j then x.rate k else 0,
          one := fun k => if k = j then x.one k else 0}
def Applies (x : Quote) (r : Entry) (z : ℚ) : Prop :=
  ∀ j, (atSlot x j).Applies (row r z j)
def legal (s : Scheme) (upper limit : ℕ) : Bool :=
  s.valid upper limit && s.lots.all (fun a => decide (a.steps ≤ 150))
def charge (s : Scheme) (r : Entry) (z : ℚ) :=
  value s.main * r.Q + (s.lots.map (fun a => collect a (row r z a.slot))).sum

variable {x : Quote} {e : Entry} {y : ℚ} {s : Scheme} {l : List Lot}
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ}
theorem earn_all (u : Applies x e y) (h : ∀ a ∈ l, 0 < a.denom ∧ a.steps ≤ 150) :
    budget (l.map (earned x)).sum * e.N ≤
      (l.map (fun a => collect a (row e y a.slot))).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    rw [show budget (earned x a+(l.map (earned x)).sum) =
      budget (earned x a)+budget (l.map (earned x)).sum by unfold budget;push_cast;ring,add_mul]
    have ha := h a (by simp)
    have eq : earned (atSlot x a.slot) a = earned x a := by
      simp [earned,Quote.earned,Quote.steps,atSlot]
    have hh := lower (u a.slot) ha.1 ha.2
    rw [eq] at hh
    exact add_le_add hh (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem collect_all (h : ∀ a ∈ l, a.Full I (fun v => row (r v) (z v) a.slot))
    (ok : ∀ a ∈ l, 0 < a.denom ∧ a.steps ≤ 150) :
    ∑ i ∈ I, (l.map (fun a => collect a (row (r i) (z i) a.slot))).sum ≤
      budget (l.map Lot.price).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (a.price+(l.map Lot.price).sum) =
      budget a.price + budget (l.map Lot.price).sum by unfold budget;push_cast;ring]
    have ha := ok a (by simp)
    exact add_le_add (total (h a (by simp)) ha.1 ha.2)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (fun j hj => ok j (List.mem_cons_of_mem _ hj)))

theorem cover (u : Applies x e y) (h : ∀ a ∈ s.lots, 0 < a.denom ∧ a.steps ≤ 150)
    (hc : 10000000000000000 ≤ score x s) : e.N ≤ charge s e y := by
  have hb : 1 ≤ budget (score x s) := by
    unfold budget
    exact (one_le_div (by norm_num : (0:ℚ) < 10000000000000000)).mpr (by exact_mod_cast hc)
  have hp : budget (score x s) = value s.main*value x.q + budget (s.lots.map (earned x)).sum := by
    unfold score budget value rat;push_cast;ring
  rw [hp] at hb
  apply le_trans (le_mul_of_one_le_left (u 0).nonneg hb)
  change (value s.main * value x.q + _) * e.N ≤ _
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (u 0).child (Dual.val_nn _)) (earn_all u h)

theorem settle {upper limit : ℕ} (hs : legal s upper limit = true)
    (hgrid : ∀ a ∈ s.lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x s)
    (hq : (∑ i ∈ I, (r i).Q) ≤ rat 200 upper) :
    ∑ i ∈ I, (r i).N ≤ budget limit := by
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  have ok : ∀ a ∈ s.lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hs.1.2 a ha,hs.2 a ha⟩
  have hc : ∀ i ∈ I, (r i).N ≤ charge s (r i) (z i) := by
    intro i hi
    obtain ⟨x,u,h⟩ := hrow i hi
    exact cover u ok h
  rw [← hs.1.1,Scheme.price]
  apply le_trans (sum_le_sum hc)
  unfold charge
  rw [sum_add_distrib,← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
    (collect_all hgrid ok)) ?_
  unfold budget value rat
  push_cast
  exact le_of_eq (by ring)
end Iris71.Certificate.Corridor.Auction.Peak
end
