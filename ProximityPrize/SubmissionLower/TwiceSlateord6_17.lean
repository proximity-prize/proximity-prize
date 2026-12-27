-- SkyFourTable
import ProximityPrize.SubmissionLower.TwiceSlateord5_19
set_option Elab.async false
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Iris71.Geo.Radial
open Iris71.Certificate

structure FourCues where
  a : Cue
  b : Cue
  c : Cue
  d : Cue
  k : ℕ
  l : ℕ
  m : ℕ

def tableFirst (four : ℕ → Option FourCues) (v : Book) (w : ℕ → Cue)
    (pick : ℕ → Bool) (other : ℕ → ℕ × Cue) (lo hi i : ℕ) :=
  match four i with
  | some x => Mosaic.testFour x.a x.b x.c x.d (v.row i) lo hi x.k x.l x.m
  | none => tiltRow v w pick other lo hi i

theorem tableFirst_valid {four : ℕ → Option FourCues} {v : Book} {w : ℕ → Cue}
    {pick : ℕ → Bool} {other : ℕ → ℕ × Cue} {lo hi i : ℕ}
    (op : OrderPrice) (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (he : tableFirst four v w pick other lo hi i = true) : (v.row i).Valid lo hi := by
  unfold tableFirst at he
  split at he
  · unfold Mosaic.testFour at he
    exact Mosaic.valid_four tp bp sp he
  exact tilt_single op tp bp sp he

def fourTable (four : ℕ → Option FourCues) (v : Book) (w z : ℕ → Cue)
    (pick second : ℕ → Bool) (u₁ u₂ : ℕ → ℕ × Cue) (l m h cut i : ℕ) :=
  if i < cut then
    tableFirst four v w pick u₁ l m i && tiltRow v z second u₂ (m+1) h i
  else tiltRow v w pick u₁ l h i

theorem fourTable_valid {four : ℕ → Option FourCues} {v : Book} {w z : ℕ → Cue}
    {pick second : ℕ → Bool} {u₁ u₂ : ℕ → ℕ × Cue} {lo hi cut m : ℕ}
    (op : OrderPrice) (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : allN v.size (fourTable four v w z pick second u₁ u₂ lo m hi cut) = true) : v.Valid lo hi := by
  intro i hi'
  have ht := allN_eq.mp ok i hi'
  unfold fourTable at ht
  split at ht
  · have h₀ : (v.row i).Valid lo m := tableFirst_valid op tp bp sp (Bool.and_eq_true_iff.mp ht).1
    have h₁ : (v.row i).Valid (m+1) hi := tilt_single op tp bp sp (Bool.and_eq_true_iff.mp ht).2
    intro P F H g s t Γ h N pk hl hu
    by_cases hm : h ≤ m
    · exact h₀ pk hl hm
    exact h₁ pk (by omega) hu
  exact @tilt_single lo hi v w pick u₁ i op tp bp sp ht
end Iris71.Geo.Radial
end Twice
