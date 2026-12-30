import ProximityPrize.SubmissionLower.SummitClip7114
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
