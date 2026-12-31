import ProximityPrize.SubmissionLower.WideCore7117
set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 36000
set_option maxHeartbeats 2800000
namespace Iris71.Certificate.Corridor.Auction.Peak
namespace Linear
variable (d : ℕ → ℕ → ℕ)

def reprice (a : Lot) : Lot :=
  if a.steps = 0 then {a with denom := d a.slot a.stop} else a

def rate (s : Scheme) : Scheme :=
  {s with lots := s.lots.map (reprice d)}

def program (m : Program) : Program :=
  {m with sheet := {m.sheet with rate := rate d m.sheet.rate}}

def concert (c : Concert) : Concert :=
  {c with core := program d c.core}

theorem same (x : Quote) (a : Lot) : earned x (reprice d a) = earned x a := by
  by_cases e : a.steps = 0
  · simp [reprice,e,earned,Quote.earned]
  simp [reprice,e]

theorem price (x : Quote) (s : Scheme) : score x (rate d s) = score x s := by
  simp only [score,rate,List.map_map]
  have eq : earned x ∘ reprice d = earned x := funext (same d x)
  rw [eq]

theorem leaf (m : Program) (p : Part) (k v y : ℕ) :
    (program d m).wideLeaf p k v y = m.wideLeaf p k v y := by
  unfold Program.wideLeaf
  change _ = (m.vacant p k || (m.sheet.legal p k v y && decide
    (10000000000000000 ≤ score (m.wideBid p k v y) m.sheet.rate)))
  rw [← price d (m.wideBid p k v y) m.sheet.rate]
  rfl

theorem run (m : Program) (s : Script) (n : ℕ) (p : Part) (i : ℕ) :
    (program d m).wideRun s n p i = m.wideRun s n p i := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    rw [Program.wideRun,Program.wideRun]
    simp only [leaf, ih]
    rfl

theorem checked {m : Program} {l : List Script} (h : WideChecked m l) :
    WideChecked (program d m) l := by
  induction h with
  | nil => exact .nil
  | @step s l f _ ih =>
    apply WideChecked.step _ ih
    change (program d (m.forKind s.kind)).wideRun s 30 ((m.forKind s.kind).sheet.beginAt s) 0 = true
    rw [run]
    exact f

theorem certified {c : Concert} (h : WideCertified c) : WideCertified (concert d c) := by
  refine ⟨?_,checked d h.rows⟩
  change 10000000000000000 ≤ score (c.core.free c.stop) (rate d c.core.sheet.rate)
  rw [price]
  exact h.free
end Linear
end Iris71.Certificate.Corridor.Auction.Peak
