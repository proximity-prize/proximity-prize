import ProximityPrize.SubmissionLower.SurfaceTrace
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Trace

theorem costs {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117200) (hm : r.surface ≤ 74879)
    (hprod : (r.c+1)*r.surface+117200 ≤ 7650000000) :
    ((r.c+1:ℚ)/l)*(50000/l) ≤ 6060000000/(l:ℚ)^2 ∧
    (79000/(l:ℚ))*(r.surface/l) + ((r.c+1:ℚ)/l)*(1380/l) ≤ 6060000000/(l:ℚ)^2 ∧
    6060000000/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1/l) ≤ 6060500000/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117200 := by exact_mod_cast hc
  have hv : (r.surface:ℚ) ≤ 74879 := by exact_mod_cast hm
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  · linarith only [hh]
  · by_cases hx : r.c+1 ≤ 104000
    · linarith only [hv,show (r.c:ℚ)+1 ≤ 104000 by exact_mod_cast hx]
    have hu : 104000*r.surface ≤ (r.c+1)*r.surface :=
      Nat.mul_le_mul_right _ (by omega)
    have hm' : (r.surface:ℚ) ≤ 73557 := by
      exact_mod_cast (show r.surface ≤ 73557 by omega)
    linarith only [hh,hm']
  · linarith only [hh]

end Aster71.Trace
end
