import ProximityPrize.SubmissionLower.MidGraph
import ProximityPrize.SubmissionLower.MidBound
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
noncomputable section
namespace Aster71
open Koala73.Geometry

theorem MidBound.proved : MidBound := by
  constructor
  intro E k _ _ _ _ _ _ d n l s v₀ b₀ w₀ w₁ f b ι κ₀ r U T j₀ B₀
    hj he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs' hu hb hw hws hi hb' hw' hq hU hu' haux
  have hG := hj.midgraph_reduced he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs'
    hu hb hw hws hi hb' hw' hq (MidPole.midgraph_cut he hs hv hr hmax (by omega)) hU hu' haux
  intro P hP hp hdim
  exact cap_mono (hG P hP hp hdim) (fun _ => le_rfl) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (coeff_nonneg hdim.le))

end Aster71
end
