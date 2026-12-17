import ProximityPrize.SubmissionLower.Closing93
import ProximityPrize.SubmissionLower.Meter88
import ProximityPrize.SubmissionLower.Height2415
import ProximityPrize.SubmissionLower.Merge03Price

/-!
Actual low-window theorem `1..2411` for KoalaBear 69.93 (`radius = 151/479`,
`A = 179,506`, `H = 34,203`), delivering:

  `Koala6993.LowWindow.low : Koala6993.Closing.Window 1 2411 (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 1)`

Provenance & Attributions (Apache-2.0 preserved):
- Integrates the low-window architecture (`Height2415`, `Supply87`, `Meter88`,
  `Merge03Price`, `Port79_19..42`, `Solve12..15`, `Critical01..10`) from
  `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
  (commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6), adapted to
  `A = 179,506`, `H = 34,203`, `1 ≤ M.overhead ≤ 2411`, `g = 48437`,
  reusing `Join2411Cert6993` (`Dir2411.lean`, director Codex GPT-6.3) and
  `Closing93`/`Front93` (`f5bab782`), with zero edits to shared dependencies.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6993.LowWindow
noncomputable section
open P1 (Words I K)
open Polynomial Finset
open scoped Classical Polynomial

variable {u : Words} {D : Finset I} {Γ : Finset K}

theorem priced (M : P1.ModelAt 34203 u D) (F : P1.FamilyAt 179506 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2411) :
    Γ.card ≤ 274662973133441317 := by
  obtain ⟨E, size, A⟩ :=
    Koala6979.Finish14.supply87 (Koala6980.Height2415.family_contact2415 M F lo hi)
  have hm := Koala6979.Part19.messages_of_family M F hi
  obtain ⟨H, full⟩ := Koala6979.Join03.full_head M.word
  have price := Koala6979.Merge03.price_pair Koala6979.Proof07.Retained.all_orders88 hm A H full
  have used : (Γ ∩ E).card ≤ 59600 := (Finset.card_le_card Finset.inter_subset_right).trans size
  omega

theorem low :
    Koala6993.Closing.Window 1 2411
      (Koala6993.Closing.windowBudget Koala6993.Protocol.markCap 1) :=
  fun _ _ M _ F lo hi => (priced M F lo hi).trans (by decide)

end
end Koala6993.LowWindow

#print axioms Koala6993.LowWindow.priced
#print axioms Koala6993.LowWindow.low
