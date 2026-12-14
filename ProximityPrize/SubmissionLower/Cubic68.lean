import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
open intervalIntegral
namespace CapIntegral68
-- Subdivision evaluates a cubic without the fundamental theorem of calculus.
theorem divide (g : ℝ → ℝ) (hg : Continuous g) (t C : ℝ) :
    (∫ x in (0:ℝ)..t, C + 2 * g (2*x) - (g x + g (x+t))) = t*C := by
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_add (hg.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_const, integral_const_mul, integral_comp_mul_left g (by norm_num),
      integral_comp_add_right g, zero_add, mul_zero, ← two_mul t,
      integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  simp only [smul_eq_mul]
  ring

theorem cubic (f : ℝ → ℝ) (t a b c d : ℝ)
    (h : ∀ x, f x = a*x^3+b*x^2+c*x+d) :
    (∫ x in (0:ℝ)..t, f x) = a*t^4/4+b*t^3/3+c*t^2/2+d*t := by
  let u := a/14
  let v := (b+3*t*u)/6
  let w := (c+3*t^2*u+2*t*v)/2
  let g := fun x : ℝ => u*x^3+v*x^2+w*x
  let C := d+u*t^3+v*t^2+w*t
  have he : f = fun x => C + 2 * g (2*x) - (g x + g (x+t)) := by
    funext x
    rw [h]
    dsimp [g,C,u,v,w]
    ring
  rw [he, divide g (by unfold g; fun_prop)]
  dsimp [C,u,v,w]
  ring
end CapIntegral68
