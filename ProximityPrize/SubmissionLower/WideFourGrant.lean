import ProximityPrize.SubmissionLower.FibreTables
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.WideEleven






import ProximityPrize.SubmissionLower.WideMid

import ProximityPrize.SubmissionLower.FibreGrants
set_option Elab.async false


set_option linter.all false
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace Aster71.Fibre.Ledger

def ratesFour : List Rate := [
  ⟨1664381, 9, 2100843, 11⟩]

def tableFour : List Dual := [
  ⟨0, 1, 9, 9, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 8, 9, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨2, 2, 14, 18, ⟨0, 0, 2, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨0, 1, 5, 7, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨1, 0, 1, 5, ⟨0, 0, 4, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩⟩,
  ⟨2, 2, 22, 24, ⟨0, 1, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 3, 0, 3, 0, 0⟩⟩,
  ⟨1, 1, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨1, 2, 16, 16, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 3, 18, 18, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 2, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0⟩⟩,
  ⟨1, 5, 32, 32, ⟨0, 0, 0, 0⟩, ⟨0, 5, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 8, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 8, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 8, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 8, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 6, ⟨0, 6, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 7, 9, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 1, 15, 19, ⟨0, 4, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 1, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 4, 0, 0⟩⟩,
  ⟨1, 0, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨8, 4, 60, 60, ⟨0, 0, 0, 0⟩, ⟨2, 6, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨5, 12, 76, 76, ⟨0, 0, 0, 0⟩, ⟨0, 5, 0, 0⟩, ⟨2, 8, 0, 15, 0, 0⟩⟩,
  ⟨4, 8, 54, 60, ⟨3, 0, 0, 0⟩, ⟨1, 4, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 1, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 5, 0, 0⟩⟩,
  ⟨0, 2, 10, 12, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 7, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 7, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 7, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 4, 35, 35, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 4, 32, 40, ⟨0, 8, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 22, 22, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 3, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0⟩⟩,
  ⟨6, 3, 41, 41, ⟨0, 0, 0, 0⟩, ⟨1, 4, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨10, 18, 114, 114, ⟨0, 0, 0, 0⟩, ⟨3, 10, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 5, 45, 45, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 11, 75, 75, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨6, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 3, 15, 15, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0, 0, 0⟩⟩,
  ⟨19, 12, 128, 128, ⟨0, 0, 0, 0⟩, ⟨3, 14, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨20, 3, 105, 105, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨16, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 7, 55, 55, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 13, 81, 81, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨6, 0, 0, 0, 0, 0⟩⟩,
  ⟨26, 16, 150, 150, ⟨0, 0, 0, 0⟩, ⟨4, 23, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨31, 8, 161, 161, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨21, 0, 0, 0, 0, 0⟩⟩,
  ⟨34, 4, 136, 136, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨29, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 9, 63, 63, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 29, 163, 163, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨46, 12, 209, 209, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨25, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 11, 69, 69, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨20, 71, 397, 397, ⟨0, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨26, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 13, 73, 73, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 13, 73, 73, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 7, 9, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 7, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 14, 14, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 4, 0, 7, 0, 0⟩⟩,
  ⟨0, 2, 10, 12, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 7, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 7, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 7, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 1, 5, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 0, 10, 10, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 0, 8, 10, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 16, 16, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨8, 6, 58, 58, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨13, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 5, 33, 33, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 5, 7, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 5, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨3, 2, 20, 20, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 4, 7, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 3, 4, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 9, ⟨4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 9, ⟨5, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 9, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 9, ⟨7, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 7, ⟨7, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩]

theorem checkFour : checkList 7 9 2 4 ratesFour (shapes 9) tableFour = true := by decide +kernel

end Aster71.Fibre.Ledger
end

section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv
local notation "dvdRight" => dvd_mul_of_dvd_right
local notation "dvdLeft" => dvd_mul_of_dvd_left
local notation "dvdAdd" => dvd_add
local notation "divPart" => partial_local
local notation "powDvd" => pow_dvd_pow
local notation "natLiteral" => Nat.cast_ofNat
local notation "Pr7000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q))))))
local notation "Pr8000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))))
local notation "PrA010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q))))))))))
local notation "Pr8100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))))
local notation "Pr8200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))))
local notation "Pr8001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))))
local notation "Pr7100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))))
local notation "Pr7200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))))
local notation "Pr7300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))))
local notation "Pr7101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))))
local notation "Pr7001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))))
local notation "Pr6100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))))
local notation "Pr6200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))))
local notation "Pr6300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))))
local notation "Pr6101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))))
local notation "Pr6010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q))))))
local notation "Pr6001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))
local notation "Pr5200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))
local notation "Pr5300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr5110" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 q))))))
local notation "Pr5101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))
local notation "Pr5020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q))))))
local notation "Pr4100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))
local notation "Pr4300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr4400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr4210" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 q))))))
local notation "Pr4201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))))
local notation "Pr4120" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 2 q))))))
local notation "Pr4010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q))))
local notation "Pr4001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))
local notation "Pr3200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))
local notation "Pr3400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr3310" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 2 q))))))
local notation "Pr3110" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 q))))
local notation "Pr3101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))
local notation "Pr3020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q))))
local notation "Pr3011" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 q))))
local notation "Pr3002" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 3 (divPart 3 q))))
local notation "Pr2300" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr2500" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr2201" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))
local notation "Pr2120" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 2 q))))
local notation "Pr2111" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 3 q))))
local notation "Pr2030" q:max => divPart 0 (divPart 0 (divPart 2 (divPart 2 (divPart 2 q))))
local notation "Pr1400" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr1310" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 2 q))))
local notation "Pr1301" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 3 q))))
local notation "Pr1220" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 2 (divPart 2 q))))
local notation "Pr0500" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr0410" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 2 q))))
local notation "Dr5000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))
local notation "Dr7000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))
local notation "Dr8000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))
local notation "Dr9000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))
local notation "DrA000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))))
local notation "DrB000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))))
local notation "DrA100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))))
local notation "DrA010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))))
local notation "DrA001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))))
local notation "Dr9100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))
local notation "Dr9200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))))
local notation "Dr9110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))))
local notation "Dr9101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))))))
local notation "Dr9010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))))
local notation "Dr9001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))))
local notation "Dr8100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))
local notation "Dr8200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))
local notation "Dr8300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr8210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr8201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))))))))
local notation "Dr8110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))))
local notation "Dr8111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))))))
local notation "Dr8101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))))
local notation "Dr8010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))
local notation "Dr8020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))))
local notation "Dr8030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))))
local notation "Dr8001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))
local notation "Dr7100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))
local notation "Dr7200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))
local notation "Dr7300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr7400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr7310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr7301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))))))
local notation "Dr7210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr7220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))))
local notation "Dr7201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q)))))))))
local notation "Dr7110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))
local notation "Dr7111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))))
local notation "Dr7101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))))
local notation "Dr7010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))
local notation "Dr7020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))))))
local notation "Dr7030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))
local notation "Dr7001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))
local notation "Dr6100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))
local notation "Dr6200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))
local notation "Dr6300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr6400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr6500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr6410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr6310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr6301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))))
local notation "Dr6210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr6220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr6110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))
local notation "Dr6111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))))
local notation "Dr6101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))
local notation "Dr6010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))
local notation "Dr6030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))
local notation "Dr6001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))
local notation "Dr5200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))
local notation "Dr5300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr5400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr5500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr5600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr5110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))
local notation "Dr5111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))
local notation "Dr5101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))
local notation "Dr5030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))
local notation "Dr4100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))
local notation "Dr4300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr4400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))))
local notation "Dr4111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))
local notation "Dr4010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr4001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))
local notation "Dr3200" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))
local notation "Dr3400" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3410" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr3301" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))
local notation "Dr3220" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))
local notation "Dr3110" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))
local notation "Dr3101" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))
local notation "Dr3020" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))
local notation "Dr3011" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q))))
local notation "Dr3002" q:max => pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q))))
local notation "Dr2300" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))
local notation "Dr2500" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr2600" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr2410" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr2201" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))
local notation "Dr2111" q:max => pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))
local notation "Dr2030" q:max => pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))
local notation "Dr1400" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))
local notation "Dr1600" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr1310" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q))))
local notation "Dr1301" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))
local notation "Dr1220" q:max => pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))
local notation "Dr0500" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))
local notation "Dr0410" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))
local notation "D1122" q:max => pd 1 (pd 1 (pd 2 (pd 2 q)))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α

theorem wideFourDrop3x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^8 * T ((Dr8030 H))) =
    (28*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (-420*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (336*z^8) * T (iter 0 0 ((Dr7220 H))) +
    (-1*z^0) * (Dr8300 (T H)) + z^9 * (1*z^5*T (DrB000 H) +
    8*z^4*T (DrA100 H) +
    28*z^3*T (Dr9200 H) +
    56*z^2*T (Dr8300 H) +
    70*z^1*T (Dr7400 H) +
    56*z^0*T (Dr6500 H) +
    -6*z^3*T (DrA010 H) +
    -48*z^2*T (Dr9110 H) +
    -168*z^1*T (Dr8210 H) +
    -336*z^0*T (Dr7310 H) +
    12*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))) +
    96*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))))) := by
    rw [expand00000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀))))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop4x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T ((Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=1080) (by decide) (by decide))
  have eq : (1080:Form k) * (z^8 * T ((Dr8111 H))) =
    (-630*z^8) * T (iter 0 2 ((Dr3600 H))) +
    (-2520*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (7*z^1) * (DrA010 (T H)) +
    (-10*z^0) * (Dr9110 (T H)) + z^9 * (3*z^5*T (DrB000 H) +
    20*z^4*T (DrA100 H) +
    45*z^3*T (Dr9200 H) +
    -210*z^1*T (Dr7400 H) +
    -504*z^0*T (Dr6500 H) +
    18*z^2*T (DrA001 H) +
    120*z^1*T (Dr9101 H) +
    270*z^0*T (Dr8201 H) +
    -20*z^3*T (DrA010 H) +
    -180*z^2*T (Dr9110 H) +
    -720*z^1*T (Dr8210 H) +
    -1680*z^0*T (Dr7310 H) +
    -120*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))))))) := by
    rw [expand00000000002 α β hi,expand00000000012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (PrA010 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop5x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=32) (by decide) (by decide))
  have eq : (32:Form k) * (z^7 * T ((Dr7030 H))) =
    (-224*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (1680*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (9*z^1) * (Dr8200 (T H)) +
    (-4*z^0) * (Dr7300 (T H)) + z^8 * (-5*z^5*T (DrA000 H) +
    -44*z^4*T (Dr9100 H) +
    -168*z^3*T (Dr8200 H) +
    -364*z^2*T (Dr7300 H) +
    -490*z^1*T (Dr6400 H) +
    -420*z^0*T (Dr5500 H) +
    12*z^3*T (Dr9010 H) +
    120*z^2*T (Dr8110 H) +
    504*z^1*T (Dr7210 H) +
    1176*z^0*T (Dr6310 H) +
    12*z^1*T (Dr8020 H) +
    48*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))))) := by
    rw [expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop5x1 (hi : Raw.index H≤6) (hz3 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr8030 H))) =
    (1*z^7) * T (iter 0 0 ((Dr8030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop6x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr6301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  have eq : (504:Form k) * (z^7 * T ((Dr6301 H))) =
    (-84*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (1*z^1) * (Dr9010 (T H)) + z^8 * (-1*z^5*T (DrA000 H) +
    -9*z^4*T (Dr9100 H) +
    -36*z^3*T (Dr8200 H) +
    -84*z^2*T (Dr7300 H) +
    -126*z^1*T (Dr6400 H) +
    -126*z^0*T (Dr5500 H) +
    -6*z^2*T (Dr9001 H) +
    -54*z^1*T (Dr8101 H) +
    -216*z^0*T (Dr7201 H)) := by
    rw [expand0000000002 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop6x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr7301 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=720) (by decide) (by decide))
  have eq : (720:Form k) * (z^7 * T ((Dr7301 H))) =
    (-210*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (1*z^0) * (DrA010 (T H)) + z^8 * (-1*z^5*T (DrB000 H) +
    -10*z^4*T (DrA100 H) +
    -45*z^3*T (Dr9200 H) +
    -120*z^2*T (Dr8300 H) +
    -210*z^1*T (Dr7400 H) +
    -252*z^0*T (Dr6500 H) +
    -6*z^2*T (DrA001 H) +
    -60*z^1*T (Dr9101 H) +
    -270*z^0*T (Dr8201 H)) := by
    rw [expand00000000002 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (PrA010 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop7x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz6 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=96) (by decide) (by decide))
  have eq : (96:Form k) * (z^7 * T ((Dr7111 H))) =
    (28*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (-140*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (336*z^7) * T (iter 0 0 ((Dr6301 H))) +
    (-1*z^0) * (Dr8110 (T H)) + z^8 * (1*z^5*T (DrA000 H) +
    8*z^4*T (Dr9100 H) +
    28*z^3*T (Dr8200 H) +
    56*z^2*T (Dr7300 H) +
    70*z^1*T (Dr6400 H) +
    56*z^0*T (Dr5500 H) +
    -2*z^3*T (Dr9010 H) +
    -16*z^2*T (Dr8110 H) +
    -56*z^1*T (Dr7210 H) +
    -112*z^0*T (Dr6310 H) +
    6*z^2*T (Dr9001 H) +
    48*z^1*T (Dr8101 H) +
    168*z^0*T (Dr7201 H) +
    -12*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))))) := by
    rw [expand0000000012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop7x1 (hi : Raw.index H≤6) (hz4 : ((Dr8111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr8111 H))) =
    (1*z^7) * T (iter 0 0 ((Dr8111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop8x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=140) (by decide) (by decide))
  have eq : (140:Form k) * (z^7 * T ((Dr4410 H))) =
    (28*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (2*z^1) * (Dr8001 (T H)) +
    (8*z^0) * (Dr7101 (T H)) +
    (-5*z^3) * (Dr8100 (T H)) + z^9 * (-5*z^4*T (Dr9000 H) +
    -32*z^3*T (Dr8100 H) +
    -84*z^2*T (Dr7200 H) +
    -112*z^1*T (Dr6300 H) +
    -70*z^0*T (Dr5400 H) +
    6*z^2*T (Dr8010 H) +
    32*z^1*T (Dr7110 H) +
    56*z^0*T (Dr6210 H)) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000001 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop8x1 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5410 H))) =
    (1*z^7) * T (iter 0 0 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop8x2 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6410 H))) =
    (1*z^7) * T (iter 0 1 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop9x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1344) (by decide) (by decide))
  have eq : (1344:Form k) * (z^7 * T ((Dr5220 H))) =
    (-476*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (4480*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (29*z^1) * (Dr8001 (T H)) +
    (-352*z^0) * (Dr7101 (T H)) +
    (336*z^2) * (Dr7200 (T H)) +
    (-224*z^1) * (Dr6300 (T H)) +
    (56*z^0) * (Dr5400 (T H)) + z^9 * (155*z^4*T (Dr9000 H) +
    944*z^3*T (Dr8100 H) +
    2324*z^2*T (Dr7200 H) +
    2856*z^1*T (Dr6300 H) +
    1610*z^0*T (Dr5400 H) +
    -256*z^2*T (Dr8010 H) +
    -1344*z^1*T (Dr7110 H) +
    -2240*z^0*T (Dr6210 H)) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop9x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz5 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^7 * T ((Dr6220 H))) =
    (140*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (-336*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (-64*z^7) * T (iter 0 0 ((Dr7030 H))) +
    (10*z^0) * (Dr9001 (T H)) +
    (-18*z^2) * (Dr9100 (T H)) +
    (21*z^1) * (Dr8200 (T H)) +
    (-8*z^0) * (Dr7300 (T H)) + z^9 * (-5*z^4*T (DrA000 H) +
    -40*z^3*T (Dr9100 H) +
    -132*z^2*T (Dr8200 H) +
    -224*z^1*T (Dr7300 H) +
    -182*z^0*T (Dr6400 H) +
    12*z^1*T (Dr8110 H) +
    48*z^0*T (Dr7210 H) +
    12*z^0*T (Dr8020 H)) := by
    rw [expand0000000003 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 h₀)))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 h₀)))))))))) _)) (dvdRight (Pr8200 h₀) _)) (dvdRight (Pr7300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop9x2 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr7220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop10x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5301 H) + (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=672) (by decide) (by decide))
  have eq : (672:Form k) * (z^7 * T ((Dr5301 H) + (Dr6111 H))) =
    (28*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (-560*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (336*z^7) * T (iter 0 0 ((Dr5220 H))) +
    (-27*z^1) * (Dr8001 (T H)) +
    (72*z^0) * (Dr7101 (T H)) +
    (27*z^2) * (Dr8010 (T H)) +
    (-24*z^2) * (Dr7200 (T H)) +
    (-56*z^1) * (Dr7110 (T H)) +
    (28*z^0) * (Dr6210 (T H)) + z^9 * (-20*z^4*T (Dr9000 H) +
    -112*z^3*T (Dr8100 H) +
    -252*z^2*T (Dr7200 H) +
    -280*z^1*T (Dr6300 H) +
    -140*z^0*T (Dr5400 H) +
    48*z^2*T (Dr8010 H) +
    224*z^1*T (Dr7110 H) +
    336*z^0*T (Dr6210 H) +
    6*z^1*T (Dr8001 H) +
    48*z^0*T (Dr7101 H) +
    -16*z^0*T (Dr7020 H)) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000002 α β hi,expand000000011 α β hi,expand000000012 α β hi,expand000000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀))))))))) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop10x1 (hi : Raw.index H≤6) (hz6 : ((Dr6301 H))=0) (hz7 : ((Dr7111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr6301 H) + (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6301 H) + (Dr7111 H))) =
    (1*z^7) * T (iter 0 0 ((Dr6301 H))) +
    (1*z^7) * T (iter 0 0 ((Dr7111 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop10x2 (hi : Raw.index H≤6) (hz4 : ((Dr8111 H))=0) (hz6 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr7301 H) + (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7301 H) + (Dr8111 H))) =
    (1*z^7) * T (iter 0 0 ((Dr8111 H))) +
    (1*z^7) * T (iter 0 1 ((Dr6301 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop11x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr2600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T ((Dr2600 H))) =
    (-8*z^1) * (Dr7001 (T H)) +
    (3*z^4) * (Dr8000 (T H)) + z^8 * (5*z^4*T (Dr8000 H) +
    32*z^3*T (Dr7100 H) +
    84*z^2*T (Dr6200 H) +
    112*z^1*T (Dr5300 H) +
    70*z^0*T (Dr4400 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdRight (Pr7001 h₀) _) (dvdRight (Pr8000 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop11x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr3600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr3600 H))) =
    (1*z^6) * T (iter 0 0 ((Dr3600 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop11x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr4600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4600 H))) =
    (1*z^6) * T (iter 0 1 ((Dr3600 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop11x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5600 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5600 H))) =
    (1*z^6) * T (iter 0 2 ((Dr3600 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop12x0 (hi : Raw.index H≤6) (hz11 : ((Dr2600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=672) (by decide) (by decide))
  have eq : (672:Form k) * (z^6 * T ((Dr5030 H))) =
    (-224*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (-112*z^1) * (Dr7001 (T H)) +
    (84*z^0) * (Dr6101 (T H)) +
    (192*z^3) * (Dr7100 (T H)) +
    (-420*z^2) * (Dr6200 (T H)) +
    (336*z^1) * (Dr5300 (T H)) +
    (-105*z^0) * (Dr4400 (T H)) + z^8 * (25*z^4*T (Dr8000 H) +
    196*z^3*T (Dr7100 H) +
    630*z^2*T (Dr6200 H) +
    980*z^1*T (Dr5300 H) +
    665*z^0*T (Dr4400 H) +
    48*z^2*T (Dr7010 H) +
    336*z^1*T (Dr6110 H) +
    504*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
    168*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop12x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^6 * T ((Dr6030 H))) =
    (49*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (-210*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (-252*z^6) * T (iter 0 0 ((Dr5220 H))) +
    (9*z^0) * (Dr8001 (T H)) +
    (-15*z^2) * (Dr8100 (T H)) +
    (18*z^1) * (Dr7200 (T H)) +
    (-7*z^0) * (Dr6300 (T H)) + z^8 * (-5*z^4*T (Dr9000 H) +
    -36*z^3*T (Dr8100 H) +
    -105*z^2*T (Dr7200 H) +
    -154*z^1*T (Dr6300 H) +
    -105*z^0*T (Dr5400 H) +
    12*z^1*T (Dr7110 H) +
    42*z^0*T (Dr6210 H) +
    12*z^0*T (Dr7020 H)) := by
    rw [expand000000003 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr8100 h₀) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (Pr6300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop12x2 (hi : Raw.index H≤6) (hz5 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop12x3 (hi : Raw.index H≤6) (hz3 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr8030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr8030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop13x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^5 * T ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) =
    (28*z^1) * (Dr6001 (T H)) +
    (16*z^4) * (Dr7000 (T H)) +
    (-42*z^0) * (Dr5101 (T H)) +
    (-112*z^3) * (Dr6100 (T H)) +
    (210*z^2) * (Dr5200 (T H)) +
    (35*z^0) * (Dr3400 (T H)) +
    (-140*z^1) * (Dr4300 (T H)) + z^8 * (5*z^3*T (Dr7000 H) +
    7*z^2*T (Dr6100 H) +
    -21*z^1*T (Dr5200 H) +
    -35*z^0*T (Dr4300 H) +
    -28*z^1*T (Dr6010 H) +
    -84*z^0*T (Dr5110 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr6001 h₀) _) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop13x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr3600 H) + 15 * (Dr4410 H) + 30 * (Dr5220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (30*z^6) * T (iter 0 0 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop13x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4600 H) + 15 * (Dr5410 H) + 30 * (Dr6220 H))) =
    (1*z^6) * T (iter 0 1 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (30*z^6) * T (iter 0 1 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop13x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5600 H) + 15 * (Dr6410 H) + 30 * (Dr7220 H))) =
    (1*z^6) * T (iter 0 2 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 1 ((Dr5410 H))) +
    (30*z^6) * T (iter 0 0 ((Dr7220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem wideFourDrop14x0 (hi : Raw.index H≤6) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (2 * (Dr1600 H) + 15 * (Dr2410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^6 * T (2 * (Dr1600 H) + 15 * (Dr2410 H))) =
    (84*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-70*z^2) * (Dr6001 (T H)) +
    (-12*z^5) * (Dr7000 (T H)) +
    (126*z^1) * (Dr5101 (T H)) +
    (126*z^4) * (Dr6100 (T H)) +
    (-42*z^0) * (Dr2500 (T H)) +
    (-210*z^3) * (Dr5200 (T H)) +
    (105*z^1) * (Dr3400 (T H)) + z^9 * (-23*z^3*T (Dr7000 H) +
    -63*z^2*T (Dr6100 H) +
    -21*z^1*T (Dr5200 H) +
    35*z^0*T (Dr4300 H) +
    84*z^1*T (Dr6010 H) +
    252*z^0*T (Dr5110 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop14x1 (hi : Raw.index H≤6) (hz11 : ((Dr2600 H))=0) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (2 * (Dr2600 H) + 15 * (Dr3410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=56) (by decide) (by decide))
  have eq : (56:Form k) * (z^6 * T (2 * (Dr2600 H) + 15 * (Dr3410 H))) =
    (-56*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (-168*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (120*z^1) * (Dr7001 (T H)) +
    (123*z^4) * (Dr8000 (T H)) +
    (-168*z^0) * (Dr6101 (T H)) +
    (-720*z^3) * (Dr7100 (T H)) +
    (1260*z^2) * (Dr6200 (T H)) +
    (-840*z^1) * (Dr5300 (T H)) +
    (210*z^0) * (Dr4400 (T H)) + z^9 * (15*z^3*T (Dr8000 H) +
    24*z^2*T (Dr7100 H) +
    -84*z^1*T (Dr6200 H) +
    -168*z^0*T (Dr5300 H) +
    -96*z^1*T (Dr7010 H) +
    -336*z^0*T (Dr6110 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop14x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (2 * (Dr3600 H) + 15 * (Dr4410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (2 * (Dr3600 H) + 15 * (Dr4410 H))) =
    (2*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 0 ((Dr4410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop14x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (2 * (Dr4600 H) + 15 * (Dr5410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (2 * (Dr4600 H) + 15 * (Dr5410 H))) =
    (2*z^6) * T (iter 0 1 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 0 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop14x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (2 * (Dr5600 H) + 15 * (Dr6410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (2 * (Dr5600 H) + 15 * (Dr6410 H))) =
    (2*z^6) * T (iter 0 2 ((Dr3600 H))) +
    (15*z^6) * T (iter 0 1 ((Dr5410 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop15x0 (hi : Raw.index H≤6) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz14 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1680) (by decide) (by decide))
  have eq : (1680:Form k) * (z^6 * T ((Dr4030 H))) =
    (84*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (70*z^6) * T (iter 0 0 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (91*z^2) * (Dr6001 (T H)) +
    (-114*z^5) * (Dr7000 (T H)) +
    (-630*z^1) * (Dr5101 (T H)) +
    (483*z^4) * (Dr6100 (T H)) +
    (630*z^0) * (Dr4201 (T H)) +
    (-21*z^0) * (Dr2500 (T H)) +
    (-420*z^3) * (Dr5200 (T H)) + z^9 * (-19*z^3*T (Dr7000 H) +
    126*z^2*T (Dr6100 H) +
    525*z^1*T (Dr5200 H) +
    490*z^0*T (Dr4300 H) +
    336*z^1*T (Dr6010 H) +
    756*z^0*T (Dr5110 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop15x1 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop15x2 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6030 H))) =
    (1*z^6) * T (iter 0 1 ((Dr5030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop15x3 (hi : Raw.index H≤6) (hz5 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop15x4 (hi : Raw.index H≤6) (hz3 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr8030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr8030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop16x0 (hi : Raw.index H≤6) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz15 : ((Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T ((Dr1600 H) + 20 * (Dr2410 H) + 40 * (Dr3220 H) + 60 * (Dr3301 H) + 60 * (Dr4111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=6)
  apply strip_unit (small_unit (n:=462) (by decide) (by decide))
  have eq : (462:Form k) * (z^6 * T ((Dr1600 H) + 20 * (Dr2410 H) + 40 * (Dr3220 H) + 60 * (Dr3301 H) + 60 * (Dr4111 H))) =
    (1400*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (14000*z^6) * T (iter 0 0 ((Dr4030 H))) +
    (-4998*z^2) * (Dr6001 (T H)) +
    (-615*z^5) * (Dr7000 (T H)) +
    (12558*z^1) * (Dr5101 (T H)) +
    (4620*z^3) * (Dr6010 (T H)) +
    (3745*z^4) * (Dr6100 (T H)) +
    (-7560*z^0) * (Dr4201 (T H)) +
    (-105*z^0) * (Dr2500 (T H)) +
    (1155*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    (-4830*z^3) * (Dr5200 (T H)) +
    (1855*z^1) * (Dr3400 (T H)) +
    (-16170*z^2) * (Dr5110 (T H)) +
    (-1155*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) +
    (16170*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) +
    (-4620*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) + z^10 * (-50*z^2*T (Dr7000 H) +
    -777*z^1*T (Dr6100 H) +
    -1050*z^0*T (Dr5200 H) +
    -854*z^0*T (Dr6010 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000002 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000022 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000012 α β hi,expand0000122 α β hi,expand0000112 α β hi,expand0001112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6010 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5020 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr5110 h₀) _)) (dvdRight (Pr4120 h₀) _)) (dvdRight (Pr4210 h₀) _)) (dvdRight (Pr3310 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideFourDrop16x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0) (hz10 : ((Dr5301 H) + (Dr6111 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr3600 H) + 20 * (Dr4410 H) + 40 * (Dr5220 H) + 60 * (Dr5301 H) + 60 * (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr3600 H) + 20 * (Dr4410 H) + 40 * (Dr5220 H) + 60 * (Dr5301 H) + 60 * (Dr6111 H))) =
    (1*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (20*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (40*z^7) * T (iter 0 0 ((Dr5220 H))) +
    (60*z^7) * T (iter 0 0 ((Dr5301 H) + (Dr6111 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideFourDrop16x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz6 : ((Dr6301 H))=0) (hz7 : ((Dr7111 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr4600 H) + 20 * (Dr5410 H) + 40 * (Dr6220 H) + 60 * (Dr6301 H) + 60 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr4600 H) + 20 * (Dr5410 H) + 40 * (Dr6220 H) + 60 * (Dr6301 H) + 60 * (Dr7111 H))) =
    (1*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (20*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (60*z^7) * T (iter 0 0 ((Dr6301 H))) +
    (60*z^7) * T (iter 0 0 ((Dr7111 H))) +
    (40*z^7) * T (iter 0 1 ((Dr5220 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideFourDrop16x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz4 : ((Dr8111 H))=0) (hz6 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T ((Dr5600 H) + 20 * (Dr6410 H) + 40 * (Dr7220 H) + 60 * (Dr7301 H) + 60 * (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5600 H) + 20 * (Dr6410 H) + 40 * (Dr7220 H) + 60 * (Dr7301 H) + 60 * (Dr8111 H))) =
    (1*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (20*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (40*z^7) * T (iter 0 0 ((Dr7220 H))) +
    (60*z^7) * T (iter 0 0 ((Dr8111 H))) +
    (60*z^7) * T (iter 0 1 ((Dr6301 H))) + z^10 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 10)) _)
theorem wideFourDrop17x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 11-5) ∣ T ((Dr0410 H) + 4 * (Dr1220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=5)
  apply strip_unit (small_unit (n:=180) (by decide) (by decide))
  have eq : (180:Form k) * (z^5 * T ((Dr0410 H) + 4 * (Dr1220 H))) =
    (-70*z^0) * (Dr3002 (T H)) +
    (35*z^3) * (Dr4001 (T H)) +
    (-62*z^1) * (Dr0500 (T H)) +
    (-140*z^0) * (Dr1301 (T H)) +
    (420*z^1) * (Dr3011 (T H)) +
    (-420*z^2) * (Dr3101 (T H)) +
    (630*z^1) * (Dr2201 (T H)) +
    (55*z^0) * (Dr0410 (T H)) +
    (330*z^2) * (Dr1400 (T H)) +
    (55*z^4) * (Dr4010 (T H)) +
    (-90*z^5) * (Dr4100 (T H)) +
    (-70*z^0) * (Dr2030 (T H)) +
    (-420*z^0) * (Dr2111 (T H)) +
    (-240*z^2) * (Dr3020 (T H)) +
    (-620*z^3) * (Dr2300 (T H)) +
    (470*z^4) * (Dr3200 (T H)) +
    (-160*z^1) * (Dr1310 (T H)) +
    (-160*z^3) * (Dr3110 (T H)) +
    (-30*z^0) * (Dr1220 (T H)) +
    (480*z^1) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) + z^11 * (7*z^0*T (Dr5000 H)) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand01122 α β hi,expand00122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr3002 h₀) _) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr1301 h₀) _)) (dvdRight (Pr3011 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr0410 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr2030 h₀) _)) (dvdRight (Pr2111 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (Pr3110 h₀) _)) (dvdRight (Pr1220 h₀) _)) (dvdRight (Pr2120 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop17x2 (hi : Raw.index H≤6) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz14 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr2410 H) + 4 * (Dr3220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^6 * T ((Dr2410 H) + 4 * (Dr3220 H))) =
    (2*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-1*z^6) * T (iter 0 0 (2 * (Dr1600 H) + 15 * (Dr2410 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop17x3 (hi : Raw.index H≤6) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz14 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr3410 H) + 4 * (Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^6 * T ((Dr3410 H) + 4 * (Dr4220 H))) =
    (2*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-1*z^6) * T (iter 0 1 (2 * (Dr1600 H) + 15 * (Dr2410 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop17x4 (hi : Raw.index H≤6) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr4410 H) + 4 * (Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4410 H) + 4 * (Dr5220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (4*z^6) * T (iter 0 0 ((Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop17x5 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr5410 H) + 4 * (Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5410 H) + 4 * (Dr6220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (4*z^6) * T (iter 0 1 ((Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop17x6 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr6410 H) + 4 * (Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6410 H) + 4 * (Dr7220 H))) =
    (1*z^6) * T (iter 0 1 ((Dr5410 H))) +
    (4*z^6) * T (iter 0 0 ((Dr7220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop18x0 (hi : Raw.index H≤6) (hz17 : ((Dr0410 H) + 4 * (Dr1220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-5) ∣ T ((Dr2030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=5)
  apply strip_unit (small_unit (n:=256) (by decide) (by decide))
  have eq : (256:Form k) * (z^5 * T ((Dr2030 H))) =
    (-12*z^5) * T (iter 0 0 ((Dr0410 H) + 4 * (Dr1220 H))) +
    (-10*z^0) * (Dr3002 (T H)) +
    (5*z^3) * (Dr4001 (T H)) +
    (-2*z^1) * (Dr0500 (T H)) +
    (-20*z^0) * (Dr1301 (T H)) +
    (60*z^1) * (Dr3011 (T H)) +
    (-60*z^2) * (Dr3101 (T H)) +
    (90*z^1) * (Dr2201 (T H)) +
    (1*z^0) * (Dr0410 (T H)) +
    (6*z^2) * (Dr1400 (T H)) +
    (1*z^4) * (Dr4010 (T H)) +
    (-6*z^5) * (Dr4100 (T H)) +
    (22*z^0) * (Dr2030 (T H)) +
    (-60*z^0) * (Dr2111 (T H)) +
    (-48*z^2) * (Dr3020 (T H)) +
    (-52*z^3) * (Dr2300 (T H)) +
    (26*z^4) * (Dr3200 (T H)) +
    (32*z^1) * (Dr1310 (T H)) +
    (32*z^3) * (Dr3110 (T H)) +
    (-18*z^0) * (Dr1220 (T H)) + z^11 * (1*z^0*T (Dr5000 H)) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand01122 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz17];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr3002 h₀) _)) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr1301 h₀) _)) (dvdRight (Pr3011 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr0410 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr2030 h₀) _)) (dvdRight (Pr2111 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (Pr3110 h₀) _)) (dvdRight (Pr1220 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop18x2 (hi : Raw.index H≤6) (hz15 : ((Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr4030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop18x3 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop18x4 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6030 H))) =
    (1*z^6) * T (iter 0 1 ((Dr5030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop18x5 (hi : Raw.index H≤6) (hz5 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop18x6 (hi : Raw.index H≤6) (hz3 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr8030 H))) =
    (1*z^6) * T (iter 0 0 ((Dr8030 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop19x0 (hi : Raw.index H≤6) (hz17 : ((Dr0410 H) + 4 * (Dr1220 H))=0) (hz18 : ((Dr2030 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-5) ∣ T ((Dr0410 H) + 24 * (Dr1301 H) + 24 * (Dr2111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=5)
  apply strip_unit (small_unit (n:=6) (by decide) (by decide))
  have eq : (6:Form k) * (z^5 * T ((Dr0410 H) + 24 * (Dr1301 H) + 24 * (Dr2111 H))) =
    (30*z^5) * T (iter 0 0 ((Dr0410 H) + 4 * (Dr1220 H))) +
    (192*z^5) * T (iter 0 0 ((Dr2030 H))) +
    (10*z^0) * (Dr3002 (T H)) +
    (-29*z^3) * (Dr4001 (T H)) +
    (8*z^1) * (Dr0500 (T H)) +
    (44*z^0) * (Dr1301 (T H)) +
    (-72*z^1) * (Dr3011 (T H)) +
    (144*z^2) * (Dr3101 (T H)) +
    (-174*z^1) * (Dr2201 (T H)) +
    (-7*z^0) * (Dr0410 (T H)) +
    (-48*z^2) * (Dr1400 (T H)) +
    (17*z^4) * (Dr4010 (T H)) +
    (12*z^5) * (Dr4100 (T H)) +
    (-14*z^0) * (Dr2030 (T H)) +
    (72*z^0) * (Dr2111 (T H)) +
    (42*z^2) * (Dr3020 (T H)) +
    (116*z^3) * (Dr2300 (T H)) +
    (-68*z^4) * (Dr3200 (T H)) +
    (4*z^1) * (Dr1310 (T H)) +
    (-56*z^3) * (Dr3110 (T H)) + z^11 * (-1*z^0*T (Dr5000 H)) := by
    rw [expand00033 α β hi,expand00003 α β hi,expand11111 α β hi,expand01113 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand11112 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00222 α β hi,expand00123 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz17];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr3002 h₀) _)) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr1301 h₀) _)) (dvdRight (Pr3011 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr0410 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr2030 h₀) _)) (dvdRight (Pr2111 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (Pr3110 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop19x2 (hi : Raw.index H≤6) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz14 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0) (hz16 : ((Dr1600 H) + 20 * (Dr2410 H) + 40 * (Dr3220 H) + 60 * (Dr3301 H) + 60 * (Dr4111 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr2410 H) + 24 * (Dr3301 H) + 24 * (Dr4111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^6 * T ((Dr2410 H) + 24 * (Dr3301 H) + 24 * (Dr4111 H))) =
    (-8*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (1*z^6) * T (iter 0 0 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (6*z^6) * T (iter 0 0 ((Dr1600 H) + 20 * (Dr2410 H) + 40 * (Dr3220 H) + 60 * (Dr3301 H) + 60 * (Dr4111 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop19x3 (hi : Raw.index H≤6) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz14 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0) (hz16 : ((Dr1600 H) + 20 * (Dr2410 H) + 40 * (Dr3220 H) + 60 * (Dr3301 H) + 60 * (Dr4111 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr3410 H) + 24 * (Dr4301 H) + 24 * (Dr5111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=15) (by decide) (by decide))
  have eq : (15:Form k) * (z^6 * T ((Dr3410 H) + 24 * (Dr4301 H) + 24 * (Dr5111 H))) =
    (-8*z^6) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (1*z^6) * T (iter 0 1 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (6*z^6) * T (iter 0 1 ((Dr1600 H) + 20 * (Dr2410 H) + 40 * (Dr3220 H) + 60 * (Dr3301 H) + 60 * (Dr4111 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop19x4 (hi : Raw.index H≤6) (hz8 : ((Dr4410 H))=0) (hz10 : ((Dr5301 H) + (Dr6111 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr4410 H) + 24 * (Dr5301 H) + 24 * (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4410 H) + 24 * (Dr5301 H) + 24 * (Dr6111 H))) =
    (1*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (24*z^6) * T (iter 0 0 ((Dr5301 H) + (Dr6111 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop19x5 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz6 : ((Dr6301 H))=0) (hz7 : ((Dr7111 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr5410 H) + 24 * (Dr6301 H) + 24 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5410 H) + 24 * (Dr6301 H) + 24 * (Dr7111 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5410 H))) +
    (24*z^6) * T (iter 0 0 ((Dr6301 H))) +
    (24*z^6) * T (iter 0 0 ((Dr7111 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop19x6 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz4 : ((Dr8111 H))=0) (hz6 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((Dr6410 H) + 24 * (Dr7301 H) + 24 * (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6410 H) + 24 * (Dr7301 H) + 24 * (Dr8111 H))) =
    (1*z^6) * T (iter 0 1 ((Dr5410 H))) +
    (24*z^6) * T (iter 0 0 ((Dr8111 H))) +
    (24*z^6) * T (iter 0 1 ((Dr6301 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop20x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 11-4) ∣ T ((D1122 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=4)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^4 * T ((D1122 H))) =
    (1*z^2) * (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
    (-2*z^1) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-2*z^3) * (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
    (1*z^0) * (D1122 (T H)) +
    (1*z^2) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (1*z^4) * (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
    (-2*z^1) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    (4*z^2) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-2*z^3) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^11 * (0) := by
    rw [expand1111 α β hi,expand1112 α β hi,expand0111 α β hi,expand1122 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 1 h₀)))) _) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 1 (divPart 1 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 2 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop20x4 (hi : Raw.index H≤6) (hz11 : ((Dr2600 H))=0) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz14 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=30) (by decide) (by decide))
  have eq : (30:Form k) * (z^7 * T ((Dr4220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr2600 H))) +
    (1*z^7) * T (iter 0 1 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-1*z^7) * T (iter 0 1 (2 * (Dr1600 H) + 15 * (Dr2410 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop20x5 (hi : Raw.index H≤6) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop20x6 (hi : Raw.index H≤6) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr6220 H))) =
    (1*z^7) * T (iter 0 1 ((Dr5220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop20x7 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-7) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr7220 H))) =
    (1*z^7) * T (iter 0 0 ((Dr7220 H))) + z^11 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 11)) _)
theorem wideFourDrop21x0 (hi : Raw.index H≤6) (hz17 : ((Dr0410 H) + 4 * (Dr1220 H))=0) (hz18 : ((Dr2030 H))=0) (hz19 : ((Dr0410 H) + 24 * (Dr1301 H) + 24 * (Dr2111 H))=0) (hz20 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T ((Dr3002 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=4)
  apply strip_unit (small_unit (n:=1440) (by decide) (by decide))
  have eq : (1440:Form k) * (z^4 * T ((Dr3002 H))) =
    (80*z^4) * T (iter 0 0 ((Dr0410 H) + 4 * (Dr1220 H))) +
    (80*z^4) * T (iter 0 0 ((Dr2030 H))) +
    (30*z^4) * T (iter 0 0 ((Dr0410 H) + 24 * (Dr1301 H) + 24 * (Dr2111 H))) +
    (400*z^4) * T (iter 0 1 ((D1122 H))) +
    (65*z^2) * (Dr4001 (T H)) +
    (11*z^0) * (Dr0500 (T H)) +
    (-80*z^0) * (Dr3011 (T H)) +
    (-60*z^1) * (Dr3101 (T H)) +
    (30*z^0) * (Dr2201 (T H)) +
    (-145*z^1) * (Dr1400 (T H)) +
    (-120*z^3) * (Dr4010 (T H)) +
    (55*z^4) * (Dr4100 (T H)) +
    (10*z^1) * (Dr3020 (T H)) +
    (360*z^2) * (Dr2300 (T H)) +
    (-290*z^3) * (Dr3200 (T H)) +
    (120*z^0) * (Dr1310 (T H)) +
    (420*z^2) * (Dr3110 (T H)) +
    (30*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
    (-420*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) + z^9 * (14*z^1*T (Dr5000 H) +
    25*z^0*T (Dr4100 H)) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand00122 α β hi,expand00112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz17];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz19];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz20];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr4001 h₀) _)) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr3011 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (Pr3110 h₀) _)) (dvdRight (Pr2120 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem wideFourDrop22x0 (hi : Raw.index H≤6) (hz13 : ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))=0) (hz14 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0) (hz15 : ((Dr4030 H))=0) (hz16 : ((Dr1600 H) + 20 * (Dr2410 H) + 40 * (Dr3220 H) + 60 * (Dr3301 H) + 60 * (Dr4111 H))=0) (hz20 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 11-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 11)) h
  apply cancel_line (m:=min m 11) (w:=6)
  apply strip_unit (small_unit (n:=756) (by decide) (by decide))
  have eq : (756:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) =
    (21*z^6) * T (iter 0 0 ((Dr1600 H) + 15 * (Dr2410 H) + 30 * (Dr3220 H))) +
    (-7*z^6) * T (iter 0 0 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (280*z^6) * T (iter 0 0 ((Dr4030 H))) +
    (42*z^6) * T (iter 0 0 ((Dr1600 H) + 20 * (Dr2410 H) + 40 * (Dr3220 H) + 60 * (Dr3301 H) + 60 * (Dr4111 H))) +
    (210*z^6) * T (iter 0 3 ((D1122 H))) +
    (126*z^2) * (Dr6001 (T H)) +
    (-40*z^5) * (Dr7000 (T H)) +
    (-42*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 (T H)))))))) +
    (-210*z^1) * (Dr5101 (T H)) +
    (-420*z^3) * (Dr6010 (T H)) +
    (525*z^4) * (Dr6100 (T H)) +
    (105*z^0) * (Dr4201 (T H)) +
    (105*z^0) * (Dr2500 (T H)) +
    (-84*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
    (-1680*z^3) * (Dr5200 (T H)) +
    (-840*z^1) * (Dr3400 (T H)) +
    (1925*z^2) * (Dr4300 (T H)) +
    (1470*z^2) * (Dr5110 (T H)) +
    (105*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))))) +
    (-1470*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) +
    (420*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) + z^11 * (5*z^1*T (Dr7000 H) +
    14*z^0*T (Dr6100 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000023 α β hi,expand0000013 α β hi,expand0000002 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000022 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi,expand0000012 α β hi,expand0000122 α β hi,expand0000112 α β hi,expand0001112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz20];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀))))))) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6010 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr4201 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5020 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdRight (Pr5110 h₀) _)) (dvdRight (Pr4120 h₀) _)) (dvdRight (Pr4210 h₀) _)) (dvdRight (Pr3310 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 11)) _)
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option linter.all false
set_option Elab.async false
section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel
open Contact.Triple.QuadCut

theorem Trace.wideFour (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤11) (hs : topSlope H≤14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq8 : (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) < 1580900)
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1673444)
    (hq10 : (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) < 1889322)
    (hq11 : (∑ i,(11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) < 2111920)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 4) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 3 (pd 3 (pd 3 H)))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 11 - 6) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 5 (pd 3 (pd 3 H)))) := by
  have hz0 : ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 H)))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 H))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 H)
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz1 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 1 (pd 2 H)))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 2 H))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 H)
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz2 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))=0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hz := (degreeOf_le_totalDegree (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 0).trans (slope_range _).1
    have ht1 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))
    have ht2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))
    have ht3 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))
    have ht4 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))
    have ht5 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))
    have ht6 := weightedTotalDegree_pderiv_le_sub Bevel.slope 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))
    have ht7 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 1 (pd 2 (pd 2 H)))
    have ht8 := weightedTotalDegree_pderiv_le_sub Bevel.slope 1 (pd 2 (pd 2 H))
    have ht9 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 (pd 2 H)
    have ht10 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    unfold topSlope at hz hs
    simp only [show Bevel.slope 0=1 by decide,show Bevel.slope 1=2 by decide,show Bevel.slope 2=2 by decide,show Bevel.slope 3=2 by decide] at *
    omega
  have hz3 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) 11 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=9) ((((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 8 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop3x0 _ _ hu.le hz0 hz1 hz2 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop3x0 _ _ hu.le hz0 hz1 hz2 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz4 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) 11 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=9) ((((((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 8 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop4x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop4x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 1≤t
        · have he : iter 0 1 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        omega)
    have ht := τ.tight
    omega
  have hz5 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop5x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop5x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop5x1 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop6x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop6x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop6x1 _ _ hu.le hz0 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop7x0 _ _ hu.le hz0 hz1 hz6 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop7x0 _ _ hu.le hz0 hz1 hz6 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop7x1 _ _ hu.le hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop8x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop8x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop8x1 _ _ hu.le hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop8x2 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop9x0 _ _ hu.le hz0 hz8 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop9x0 _ _ hu.le hz0 hz8 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop9x1 _ _ hu.le hz0 hz1 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop9x2 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)).plus (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0)))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop10x0 _ _ hu.le hz0 hz8 hz9 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop10x0 _ _ hu.le hz0 hz8 hz9 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) + (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop10x1 _ _ hu.le hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop10x2 _ _ hu.le hz4 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop11x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop11x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop11x1 _ _ hu.le hz0 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop11x2 _ _ hu.le hz0 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop11x3 _ _ hu.le hz0 (hp i).divides)
    have ht := τ.tight
    omega
  have hz12 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop12x0 _ _ hu.le hz11 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop12x0 _ _ hu.le hz11 (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop12x1 _ _ hu.le hz0 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop12x2 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop12x3 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz13 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 30))
    have hv := τ.collectWide g hh hu hx hn 8 5 1 (by decide) (μ:=μ)
      (fun i => wideFourDrop13x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop13x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (30) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop13x2 _ _ hu.le hz0 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop13x3 _ _ hu.le hz0 hz1 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop13x4 _ _ hu.le hz0 hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz14 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).times 2).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop14x0 _ _ hu.le hz13 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop14x0 _ _ hu.le hz13 (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop14x1 _ _ hu.le hz11 hz13 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop14x2 _ _ hu.le hz0 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop14x3 _ _ hu.le hz0 hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop14x4 _ _ hu.le hz0 hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz15 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => wideFourDrop15x0 _ _ hu.le hz13 hz14 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop15x0 _ _ hu.le hz13 hz14 (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop15x1 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop15x2 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop15x3 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop15x4 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz16 : ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (20) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (20) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 20)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0)).times 40)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0)).times 60)).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0)).times 60))
    have hv := τ.collectWide g hh hu hx hn 10 6 1 (by decide) (μ:=μ)
      (fun i => wideFourDrop16x0 _ _ hu.le hz13 hz15 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop16x0 _ _ hu.le hz13 hz15 (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (20) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) + (40) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop16x2 _ _ hu.le hz0 hz8 hz9 hz10 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop16x3 _ _ hu.le hz0 hz1 hz6 hz7 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop16x4 _ _ hu.le hz0 hz1 hz2 hz4 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz17 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0)).times 4))
    have hv := τ.collectWide g hh hu hx hn 11 5 1 (by decide) (μ:=μ)
      (fun i => wideFourDrop17x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop17x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (4) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop17x2 _ _ hu.le hz13 hz14 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop17x3 _ _ hu.le hz13 hz14 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop17x4 _ _ hu.le hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop17x5 _ _ hu.le hz1 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop17x6 _ _ hu.le hz1 hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz18 : ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 11 5 1 (by decide) (μ:=μ)
      (fun i => wideFourDrop18x0 _ _ hu.le hz17 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop18x0 _ _ hu.le hz17 (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop18x2 _ _ hu.le hz15 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop18x3 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop18x4 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop18x5 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop18x6 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz19 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (24) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (24) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0)).times 24)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0)).times 24))
    have hv := τ.collectWide g hh hu hx hn 11 5 1 (by decide) (μ:=μ)
      (fun i => wideFourDrop19x0 _ _ hu.le hz17 hz18 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop19x0 _ _ hu.le hz17 hz18 (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (24) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop19x2 _ _ hu.le hz13 hz14 hz16 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop19x3 _ _ hu.le hz13 hz14 hz16 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop19x4 _ _ hu.le hz8 hz10 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop19x5 _ _ hu.le hz1 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop19x6 _ _ hu.le hz1 hz4 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz20 : ((pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 2 (pd 2 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 11 4 3 (by decide) (μ:=μ)
      (fun i => wideFourDrop20x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (wideFourDrop20x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((pd 1 (pd 1 (pd 2 (pd 2 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤7 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop20x4 _ _ hu.le hz11 hz13 hz14 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop20x5 _ _ hu.le hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop20x6 _ _ hu.le hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using wideFourDrop20x7 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => wideFourDrop21x0 _ _ hu.le hz17 hz18 hz19 hz20 (hp i).divides,fun i => wideFourDrop22x0 _ _ hu.le hz13 hz14 hz15 hz16 hz20 (hp i).divides⟩

end Aster71.Swell
end
end SpotBalance
end

section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H F : Form k} {D : Polynomial k} {S : Axis k}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv
open Aster71.Contact.Triple Bevel


open Aster71.Fibre Aster71.Fibre.Ledger
theorem Trace.fibreFour (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 11) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1580900 ≤ (∑ i, (8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) ∨
    1673444 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) ∨
    1889322 ≤ (∑ i, (10-μ i)) + altitude (131071+D.natDegree) H + 10*(1007-D.natDegree) ∨
    2111920 ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H + 11*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hz,hx,hw,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 9) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.wideFour g hh hu (by omega) hs hp hz hx hw hy
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 2) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 9) (p := 4) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkFour M.key
    (s := ⟨1664381,9,2100843,11⟩) (by simp [ratesFour])
  change 1664381+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H ∨
    2100843+11*D.natDegree ≤ (∑ i, (11-μ i)) + altitude (131071+D.natDegree) H at hr
  omega
end Aster71.Swell
end
end
