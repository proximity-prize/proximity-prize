import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000

set_option Elab.async false

namespace Koala6978.Jet4.Subcase2b77AncSupply

open Koala6978.Jet4.Row4Bank24000 (symCount24000 layerNeed24000 sourceRank24000 layerWidth24000)

/-- Unshifted supply required of the spanning 24K row bank. -/
abbrev layerSupply77 : ℕ := 699509680325258762

abbrev shiftOneSupply77 : ℕ := layerSupply77 - symCount24000

theorem source_width_lt : layerWidth24000 * (layerSupply77 - 1) < sourceRank24000 := by decide

theorem order365_lt : 365 * symCount24000 < layerSupply77 := by decide

theorem shiftOneSupply77_eq : shiftOneSupply77 = 697598338040624532 := by decide

theorem persistent_supply_le : layerNeed24000 - symCount24000 ≤ shiftOneSupply77 := by decide

end Koala6978.Jet4.Subcase2b77AncSupply
