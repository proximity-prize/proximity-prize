import ProximityPrize.SubmissionLower.Heights99Core

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

set_option autoImplicit false
set_option Elab.async false
namespace Koala6980.Height2415

theorem ray99 (i : ℕ) (hi : i ≤ 5) : RayOrder 2411 3174538 (rhs99 i) (K99 i) := by
  interval_cases i
  · exact fun F G hF hG => Koala6993.Det99_2411.resultant_order_2411_0 F G hF hG
  · exact fun F G hF hG => Koala6993.Det99_2411.resultant_order_2411_1 F G hF hG
  · exact fun F G hF hG => Koala6993.Det99_2411.resultant_order_2411_2 F G hF hG
  · exact fun F G hF hG => Koala6993.Det99_2411.resultant_order_2411_3 F G hF hG
  · exact fun F G hF hG => Koala6993.Det99_2411.resultant_order_2411_4 F G hF hG
  · exact fun F G hF hG => Koala6993.Det99_2411.resultant_order_2411_5 F G hF hG

end Koala6980.Height2415
