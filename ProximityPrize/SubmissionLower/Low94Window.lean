import ProximityPrize.SubmissionLower.Meter88
import ProximityPrize.SubmissionLower.Height2415
import ProximityPrize.SubmissionLower.Merge03Price

/-!
Actual low-window theorem `1..2403` for KoalaBear 69.94 (`radius = 518/1643`,
`A = 179,497`, `H = 34,221`), delivering:

  `Koala6994.LowWindow.priced :
     ∀ M : P1.ModelAt 34221 u D, ∀ F : P1.FamilyAt 179497 M Γ,
       1 ≤ M.overhead → M.overhead ≤ 2403 → Γ.card ≤ 274662973133441317`

Note: `274,662,973,133,441,317 < 274,738,018,510,524,585 = windowBudget(small77, 1)`
(+75.05T slack against the 69.94 Window 1 budget).

Provenance & Attributions (Apache-2.0 preserved):
- Integrates the low-window architecture (`Height2415`, `Supply87`, `Meter88`,
  `Merge03Price`, `Port79_19..42`, `Solve12..15`, `Critical01..10`) from
  `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
  (commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6), and `Join2411Cert6993`
  (director Codex GPT-6.3), adapted to `A = 179,497`, `H = 34,221`, `1 ≤ M.overhead ≤ 2403`,
  `g = 48428`, `M = 5160`, `B = (7003, 7025)`, `U = (10690, 15205)`, reusing
  `Row4Bank24000`, `HeadLedger85`, `Solve15Table`, `Meter88`, `Conclusion88`, and
  `SolveCore88` without touching any shared Middle/Linked/Far/ScalarList modules.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6994.LowWindow
noncomputable section
open P1 (Words I K)
open Polynomial Finset
open scoped Classical Polynomial

variable {u : Words} {D : Finset I} {Γ : Finset K}

theorem priced (M : P1.ModelAt 34221 u D) (F : P1.FamilyAt 179497 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2403) :
    Γ.card ≤ 274662973133441317 := by
  obtain ⟨E, size, A⟩ :=
    Koala6979.Finish14.supply87 (Koala6980.Height2415.family_contact2415 M F lo hi)
  have hm := Koala6979.Part19.messages_of_family M F hi
  obtain ⟨H, full⟩ := Koala6979.Join03.full_head M.word
  have price := Koala6979.Merge03.price_pair Koala6979.Proof07.Retained.all_orders88 hm A H full
  have used : (Γ ∩ E).card ≤ 59600 := (Finset.card_le_card Finset.inter_subset_right).trans size
  omega

theorem priced_le_windowBudget6994 (M : P1.ModelAt 34221 u D) (F : P1.FamilyAt 179497 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2403) :
    Γ.card ≤ 274738018510524585 :=
  (priced M F lo hi).trans (by decide)

end
end Koala6994.LowWindow

#print axioms Koala6994.LowWindow.priced
#print axioms Koala6994.LowWindow.priced_le_windowBudget6994
