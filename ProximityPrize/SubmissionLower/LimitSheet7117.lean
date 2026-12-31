import ProximityPrize.SubmissionLower.PeakKernel7114
import ProximityPrize.SubmissionLower.FarePoint7112
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual

def limitSheet (s : Sheet) (H : ℕ) : Sheet :=
  {s with row := fun j =>
    let w := s.row j
    {w with start := H, H := min w.H (H*100000000), reverse := w.J}}

def limitConcert (c : Concert) (H : ℕ) : Concert :=
  {c with core := {c.core with sheet := limitSheet c.core.sheet H}}

def limitPanel (p : QuotePanel) (H : ℕ) : QuotePanel :=
  {p with sheet := limitSheet p.sheet H}

theorem limitJ (s : Sheet) (H j : ℕ) : ((limitSheet s H).row j).J = (s.row j).J :=
  max_eq_right ((min_le_left ..).trans (le_max_left ..))

theorem limitWell {p : QuotePanel} (H : ℕ) (a : p.well = true) :
    (limitPanel p H).well = true := a

theorem limitObserved {p : QuotePanel} {e : Entry} {H : ℕ} (a : Observed p e)
    (he : e.family = .full → e.H ≤ H) : Observed (limitPanel p H) e := by
  refine ⟨a.start,a.stop,a.count,a.ceiling,a.debit,a.pay,a.control,a.degree,
    a.height,a.other,a.low,a.half,a.plain,?_⟩
  intro j hj hu
  obtain ⟨hG,hH,hJ,hg,hh,h₁,h₂⟩ := a.rows j hj hu
  refine ⟨hG,?_,?_,hg,hh,h₁,h₂⟩
  · dsimp only [limitPanel]
    rw [limitJ]
    by_cases f : e.family = .front
    · rw [if_pos f] at hH ⊢
      exact hH
    rw [if_neg f] at hH ⊢
    change e.sH ≤ val (min (p.sheet.row j).H (H*100000000))
    by_cases hf : e.family = .full
    · rcases le_total (p.sheet.row j).H (H*100000000) with h|h
      · rwa [min_eq_left h]
      rw [min_eq_right h]
      change e.sH ≤ val (H*unit)
      rw [val_whole]
      simpa [Entry.sH,hf,Family.strongH] using he hf
    have h₀ : e.sH = 0 := by
      cases u : e.family <;> simp_all only [Entry.sH,Family.strongH,Bool.false_eq_true,
        if_false,not_true_eq_false]
    rw [h₀]
    exact val_nn _
  · dsimp only [limitPanel]
    rwa [limitJ]

end Iris71.Certificate.Corridor.Auction.Peak
