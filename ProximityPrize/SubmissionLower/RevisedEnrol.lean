import ProximityPrize.SubmissionLower.RevisedMaps
import ProximityPrize.SubmissionLower.QuinticFlight
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut) (E : ℚ) (pick : Ideal R → Family)
include q

theorem register (gap : i.gap ≤ j.gap) :
    Register N C E i (sponsors N C i Δ cut) isAxis (registerRow N C i E Δ cut pick) where
  time := by
    intro P _
    change value 215000 ≤ closeTime i N C P
    unfold closeTime
    split
    · exact (show value 215000 ≤ value 900000 by norm_num [value,rat]).trans q.time.le
    exact le_max_left _ _
  stop := by
    intro P hp
    by_cases hn : P = ⊥
    · change closeTime i N C P ≤ _
      rw [closeTime,ite_eq_left hn]
    exact (q.sponsor hp hn).2.2
  samples := by
    intro P _
    exact le_max_left ..
  idle := by
    intro P _ he
    simp only [registerRow,ite_eq_left he,and_self]
  parent := fun P hp hn => (q.sponsor hp hn).1
  start := by
    intro P hp hn
    obtain ⟨ht,ho⟩ := (q.sponsor hp hn).2.1
    exact ⟨ht,fun A ha hP hd => (add_le_add le_rfl (Dual.val_le.mpr gap)).trans (ho A ha hP hd)⟩
  jet := fun _ _ hn => if_neg hn
  first := fun _ _ hn => if_neg hn
  second := fun _ _ hn => if_neg hn

end Regular
end Iris71.Certificate.Corridor.Section
end
end
