import ProximityPrize.SubmissionLower.Mid6984
import ProximityPrize.SubmissionLower.Link08Window

set_option autoImplicit false

/-!
# Upper middle window `[2501, 2863]` at `A = 179594`

This module plugs the retargeted PR 814 Link08 stack into the middle interface of `Mid6984`.
The retarget changes the agreement to `179604 → 179594`, the overhead cap to `2841 → 2863`, the
endpoint degree to `133912 → 133934` (`= 131071 + 2863`), and `A - d` to `45692 → 45660`.

The final helper debit increases by 499201228848. The direct allowance falls by the
same amount to 57718210880304738. The window ceiling stays at 274368767830948827.
The rank supply at height 2501 uses seed degree 1311 and triangle 1311 = 861328.

PR 814 lineage credit: gunjoh001, SinatrasC, Meganpark980320, tianhanz.
-/

namespace Koala6984.Middle
noncomputable section

/-- Link08 at agreement 179594, overheads 2501 through 2863. The lower end moves from 2490
to 2501. With the exact replica, every bank margin certificate of the stack fails on [2490, 2500] at
`A = 179594`: the Link08Rows rows q39/q56/q30/t30/t31/t23, the MidGlue supplies s2a..s4j, and
Seal10Rows mf 7/8. All of them hold on [2501, 2863]. -/
theorem link_window : Window34007 2501 2863 274368767830948827 :=
  Koala6980.Link08.continuation

theorem link_fits : (274368767830948827 : ℕ) ≤ 274817969830805980 := by decide

/-- The middle budget follows from any lower-middle window on `[2400, 2500]` within budget. -/
theorem midBound_of_band {c₁ : ℕ} (band : Window34007 2400 2500 c₁)
    (h₁ : c₁ ≤ 274817969830805980) : Koala6984.Closing.MidBound 274817969830805980 :=
  midBound_of_split (t := 2500) band
    (by rw [show (2500 : ℤ) + 1 = 2501 by norm_num]; exact link_window) h₁ link_fits

end
end Koala6984.Middle

#print axioms Koala6984.Middle.link_window
