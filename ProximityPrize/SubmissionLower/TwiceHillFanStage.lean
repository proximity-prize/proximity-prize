import ProximityPrize.SubmissionLower.TwiceHillFanBound
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace Iris71.Geo.Radial.Hill.Mosaic.Fan
open Iris71.Certificate

def staged (book : Book) (w : ℕ → Cue) (pick : ℕ → Bool) (other : ℕ → ℕ × Cue)
    (cards : ℕ → Fan) (arms : ℕ → ℕ → Cue)
    (late : ℕ → Cue) (pick' : ℕ → Bool) (other' : ℕ → ℕ × Cue) (cut count lo hi i : ℕ) :=
  if i < count ∧ 0 < (cards i).size then
    pass (w i) (arms i) (book.row i) lo cut (cards i) &&
    tiltRow book late pick' other' (cut+1) hi i
  else row book w pick other cards arms lo hi i

theorem staged_valid {book : Book} {w : ℕ → Cue} {pick : ℕ → Bool} {other : ℕ → ℕ × Cue}
    {cards : ℕ → Fan} {arms : ℕ → ℕ → Cue} {i cut count lo hi : ℕ}
    {late : ℕ → Cue} {pick' : ℕ → Bool} {other' : ℕ → ℕ × Cue}
    (op : OrderPrice) (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (he : staged book w pick other cards arms late pick' other' cut count lo hi i = true) :
    (book.row i).validHill lo hi := by
  unfold staged at he
  split at he
  · obtain ⟨he₀,he₁⟩ := Bool.and_eq_true_iff.mp he
    have hl : (book.row i).validHill lo cut := valid tp bp sp he₀
    have hh : (book.row i).validHill (cut+1) hi := tilt_single op tp bp sp he₁
    intro P F H g s t Γ h N pk h₀ h₁
    by_cases ht : h ≤ cut
    · exact hl pk h₀ ht
    exact hh pk (by omega) h₁
  exact row_valid op tp bp sp he

end Iris71.Geo.Radial.Hill.Mosaic.Fan
end Twice
