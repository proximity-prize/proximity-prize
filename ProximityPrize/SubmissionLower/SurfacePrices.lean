import ProximityPrize.SubmissionLower.SurfaceTrace
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Trace

theorem costs {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117485) (hm : r.surface ≤ 75122)
    (hprod : 79000*r.surface + (r.c+1)*1380 ≤ 6067400000) :
    ((r.c+1:ℚ)/l)*(50000/l) ≤ 6087100000/(l:ℚ)^2 ∧
    (79200/(l:ℚ))*(r.surface/l) + ((r.c+1:ℚ)/l)*(1380/l) ≤ 6087100000/(l:ℚ)^2 ∧
    6087100000/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1/l) ≤ 6087300000/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117485 := by exact_mod_cast hc
  have hv : (r.surface:ℚ) ≤ 75122 := by exact_mod_cast hm
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  · linarith only [hh]
  · exact_mod_cast (show 79200*r.surface + (r.c+1)*1380 ≤ 6087100000 by omega)
  · linarith only [hh]

end Aster71.Trace
end
