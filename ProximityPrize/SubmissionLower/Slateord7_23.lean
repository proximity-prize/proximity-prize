-- SweepPrices
import ProximityPrize.SubmissionLower.Slateord7_5
import ProximityPrize.SubmissionLower.Slateord7_22
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Trace

def buffer (v : ℕ) := pulse v * 75163 + 1510 * 104000
def price (v : ℕ) := buffer v + 117532
def cash (v : ℕ) (cut : Bool) := pulse v * 75163 + Shadow.tariffLimit cut * 102900
def fresh (v : ℕ) (cut : Bool) := cash v cut + 117532
theorem fresh_le (v : ℕ) (cut : Bool) : fresh v cut ≤ price v := by
  unfold fresh price cash buffer Shadow.tariffLimit
  split <;> omega

theorem wide_costs (v : ℕ) (cut : Bool) {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117532) (hm : r.surface ≤ 75163)
    (hprod : (r.c+1)*r.surface+117532 ≤ 7695000000) :
    ((r.c+1:ℚ)/l)*(49000/l) ≤ (cash v cut)/(l:ℚ)^2 ∧
    ((pulse v)/(l:ℚ))*(r.surface/l) + ((r.c+1:ℚ)/l)*((Shadow.tariffLimit cut:ℚ)/l) ≤ (cash v cut)/(l:ℚ)^2 ∧
    (cash v cut)/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1/l) ≤ (fresh v cut)/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117532 := by exact_mod_cast hc
  have hv : (r.surface:ℚ) ≤ 75163 := by exact_mod_cast hm
  unfold fresh cash Shadow.tariffLimit pulse
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  · split_ifs <;> push_cast <;> linarith only [hh]
  · by_cases hx : r.c+1 ≤ 102900
    · split_ifs <;> push_cast <;> linarith only [hv,show (r.c:ℚ)+1 ≤ 102900 by exact_mod_cast hx]
    have hu : 102900*r.surface ≤ (r.c+1)*r.surface :=
      Nat.mul_le_mul_right _ (by omega)
    have hm' : (r.surface:ℚ) ≤ 74780 := by
      exact_mod_cast (show r.surface ≤ 74780 by omega)
    split_ifs <;> push_cast <;> linarith only [hh,hm']
  · push_cast; linarith only [hh]

end Aster71.Trace
end
