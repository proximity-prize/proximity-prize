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

def ratesPlain : List Rate := [
  ⟨1572844, 8, 1626847, 9⟩]

def tablePlain : List Dual := [
  ⟨0, 1, 7, 7, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 4, 10, 13, ⟨1, 1, 1, 0⟩, ⟨0, 0, 3, 0⟩, ⟨0, 0, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 3, 5, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 1, 5, ⟨0, 0, 4, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩⟩,
  ⟨0, 2, 10, 10, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 3, 0, 0⟩⟩,
  ⟨0, 2, 6, 9, ⟨1, 1, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨0, 3, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 3, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 3, 0, 0⟩⟩,
  ⟨0, 1, 2, 4, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0⟩⟩,
  ⟨0, 2, 6, 10, ⟨0, 2, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 6, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 1, 6, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 6, ⟨0, 6, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 6, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 18, 18, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 3, 0, 6, 0, 0⟩⟩,
  ⟨0, 1, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 3, 4, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 4, 18, 20, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 8, 28, 28, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 2, 0, 10, 0, 0⟩⟩,
  ⟨0, 15, 54, 54, ⟨0, 0, 0, 0⟩, ⟨0, 4, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 6, 9, ⟨1, 1, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 5, 0, 0⟩⟩,
  ⟨0, 4, 10, 20, ⟨0, 5, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 6, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 5, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 4, 28, 28, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 12, 63, 63, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨7, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 3, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 3, 0, 0⟩⟩,
  ⟨0, 6, 21, 21, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 5, 0, 9, 0, 0⟩⟩,
  ⟨0, 27, 113, 113, ⟨0, 0, 0, 0⟩, ⟨1, 7, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 4, 12, 12, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 2, 8, 8, ⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 5, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 5, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 6, 36, 36, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 12, 56, 56, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 8, 28, 28, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 5, 0, 4, 0, 0⟩⟩,
  ⟨3, 50, 192, 192, ⟨0, 0, 0, 0⟩, ⟨3, 14, 0, 0⟩, ⟨16, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 24, 104, 104, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨17, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 4, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 8, 42, 42, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 40, 165, 165, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨13, 0, 0, 0, 0, 0⟩⟩,
  ⟨5, 76, 252, 252, ⟨0, 0, 0, 0⟩, ⟨5, 24, 0, 0⟩, ⟨18, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 19, 75, 75, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 38, 132, 132, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨30, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 10, 46, 46, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 14, 54, 54, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨4, 0, 0, 0, 0, 0⟩⟩,
  ⟨3, 56, 190, 190, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, ⟨26, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 12, 48, 48, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨5, 78, 258, 258, ⟨0, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨18, 0, 0, 0, 0, 0⟩⟩,
  ⟨3, 12, 48, 48, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨5, 12, 48, 48, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 6, 7, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 6, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 3, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 2, 0, 0⟩⟩,
  ⟨0, 1, 2, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 6, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 6, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 6, ⟨0, 4, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 1, 6, ⟨0, 5, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 10, 12, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 8, 10, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 4, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 4, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 5, 22, 22, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 12, 30, 60, ⟨10, 10, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨8, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 6, 24, 24, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 5, 7, ⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 5, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 5, ⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 5, ⟨0, 3, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 6, 12, ⟨3, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 6, 6, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 4, 7, ⟨3, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 4, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 2, 4, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 3, 7, ⟨4, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 2, 7, ⟨5, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 1, 1, 7, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 6, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨1, 0, 0, 6, ⟨6, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩]

theorem checkPlain : checkList 6 7 0 1 ratesPlain (shapes 9) tablePlain = true := by decide +kernel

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
local notation "Pr6000" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 q)))))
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
local notation "Pr6001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))))
local notation "Pr5100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q)))))
local notation "Pr5200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))))
local notation "Pr5300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr5101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))))
local notation "Pr5001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))))
local notation "Pr4100" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 q))))
local notation "Pr4200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))))
local notation "Pr4300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr4400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))))
local notation "Pr4101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))))
local notation "Pr4010" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 q))))
local notation "Pr4001" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 3 q))))
local notation "Pr3200" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 q))))
local notation "Pr3300" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr3400" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr3201" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))))
local notation "Pr3110" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 q))))
local notation "Pr3101" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 3 q))))
local notation "P0002" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 q)))
local notation "Pr3020" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 q))))
local notation "P0003" q:max => divPart 0 (divPart 0 (divPart 0 (divPart 3 q)))
local notation "P0011" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 q)))
local notation "Pr2300" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr2400" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr2500" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))))
local notation "Pr2210" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 q))))
local notation "Pr2201" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 q))))
local notation "P0012" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 2 q)))
local notation "Pr2120" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 2 q))))
local notation "P0013" q:max => divPart 0 (divPart 0 (divPart 1 (divPart 3 q)))
local notation "P0022" q:max => divPart 0 (divPart 0 (divPart 2 (divPart 2 q)))
local notation "P0111" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 q)))
local notation "Pr1400" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "Pr1500" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))))
local notation "Pr1310" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 2 q))))
local notation "P0112" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 2 q)))
local notation "P0113" q:max => divPart 0 (divPart 1 (divPart 1 (divPart 3 q)))
local notation "P012" q:max => divPart 0 (divPart 1 (divPart 2 q))
local notation "P0122" q:max => divPart 0 (divPart 1 (divPart 2 (divPart 2 q)))
local notation "P013" q:max => divPart 0 (divPart 1 (divPart 3 q))
local notation "P023" q:max => divPart 0 (divPart 2 (divPart 3 q))
local notation "P111" q:max => divPart 1 (divPart 1 (divPart 1 q))
local notation "P1111" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 q)))
local notation "Pr0500" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 1 (divPart 1 q))))
local notation "P1112" q:max => divPart 1 (divPart 1 (divPart 1 (divPart 2 q)))
local notation "P112" q:max => divPart 1 (divPart 1 (divPart 2 q))
local notation "P122" q:max => divPart 1 (divPart 2 (divPart 2 q))
local notation "P222" q:max => divPart 2 (divPart 2 (divPart 2 q))
local notation "D0000" q:max => pd 0 (pd 0 (pd 0 (pd 0 q)))
local notation "Dr5000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))
local notation "Dr6000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))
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
local notation "Dr6030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))
local notation "Dr6001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))
local notation "Dr5100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))
local notation "Dr5200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))
local notation "Dr5300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr5400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr5500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr5600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))))
local notation "Dr5210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr5111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))
local notation "Dr5010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))
local notation "Dr5030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))
local notation "Dr4100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))
local notation "Dr4200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))
local notation "Dr4300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr4400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))
local notation "Dr4010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr3200" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))
local notation "Dr3400" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3410" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr3111" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))
local notation "Dr3101" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))
local notation "Dr3030" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))
local notation "D0011" q:max => pd 0 (pd 0 (pd 1 (pd 1 q)))
local notation "Dr2300" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))
local notation "Dr2600" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr2410" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr2301" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))
local notation "Dr2220" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))
local notation "Dr2201" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))
local notation "Dr2111" q:max => pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))
local notation "D0013" q:max => pd 0 (pd 0 (pd 1 (pd 3 q)))
local notation "Dr2030" q:max => pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))
local notation "D0033" q:max => pd 0 (pd 0 (pd 3 (pd 3 q)))
local notation "D0111" q:max => pd 0 (pd 1 (pd 1 (pd 1 q)))
local notation "Dr1400" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))
local notation "Dr1600" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr1410" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))
local notation "Dr1301" q:max => pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))
local notation "Dr1220" q:max => pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))
local notation "D0113" q:max => pd 0 (pd 1 (pd 1 (pd 3 q)))
local notation "D0123" q:max => pd 0 (pd 1 (pd 2 (pd 3 q)))
local notation "D0222" q:max => pd 0 (pd 2 (pd 2 (pd 2 q)))
local notation "D1111" q:max => pd 1 (pd 1 (pd 1 (pd 1 q)))
local notation "Dr0500" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))
local notation "Dr0600" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))
local notation "Dr0410" q:max => pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))
local notation "D1113" q:max => pd 1 (pd 1 (pd 1 (pd 3 q)))
local notation "D1122" q:max => pd 1 (pd 1 (pd 2 (pd 2 q)))
local notation "D123" q:max => pd 1 (pd 2 (pd 3 q))
local notation "D222" q:max => pd 2 (pd 2 (pd 2 q))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α

theorem widePlainDrop3x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0)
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
theorem widePlainDrop4x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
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
theorem widePlainDrop5x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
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
theorem widePlainDrop5x1 (hi : Raw.index H≤6) (hz3 : ((Dr8030 H))=0)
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
theorem widePlainDrop6x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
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
theorem widePlainDrop6x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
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
theorem widePlainDrop7x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz6 : ((Dr6301 H))=0)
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
theorem widePlainDrop7x1 (hi : Raw.index H≤6) (hz4 : ((Dr8111 H))=0)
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
theorem widePlainDrop8x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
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
theorem widePlainDrop8x1 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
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
theorem widePlainDrop8x2 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0)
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
theorem widePlainDrop9x0 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0)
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
theorem widePlainDrop9x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz5 : ((Dr7030 H))=0)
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
theorem widePlainDrop9x2 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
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
theorem widePlainDrop10x0 (hi : Raw.index H≤6)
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
theorem widePlainDrop10x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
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
theorem widePlainDrop10x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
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
theorem widePlainDrop10x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0)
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
theorem widePlainDrop11x0 (hi : Raw.index H≤6) (hz10 : ((Dr2600 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=2520) (by decide) (by decide))
  have eq : (2520:Form k) * (z^6 * T ((Dr4220 H))) =
    (238*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (176*z^1) * (Dr7001 (T H)) +
    (-252*z^0) * (Dr6101 (T H)) +
    (-264*z^3) * (Dr7100 (T H)) +
    (630*z^2) * (Dr6200 (T H)) +
    (-420*z^1) * (Dr5300 (T H)) +
    (105*z^0) * (Dr4400 (T H)) + z^8 * (25*z^4*T (Dr8000 H) +
    28*z^3*T (Dr7100 H) +
    -252*z^2*T (Dr6200 H) +
    -700*z^1*T (Dr5300 H) +
    -595*z^0*T (Dr4400 H) +
    -192*z^2*T (Dr7010 H) +
    -840*z^1*T (Dr6110 H) +
    -1008*z^0*T (Dr5210 H)) := by
    rw [expand00000003 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop11x1 (hi : Raw.index H≤6) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop11x2 (hi : Raw.index H≤6) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6220 H))) =
    (1*z^6) * T (iter 0 1 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop11x3 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop12x0 (hi : Raw.index H≤6) (hz10 : ((Dr2600 H))=0) (hz11 : ((Dr4220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^6 * T ((Dr5030 H))) =
    (7*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (-1260*z^6) * T (iter 0 0 ((Dr4220 H))) +
    (32*z^1) * (Dr7001 (T H)) +
    (-84*z^0) * (Dr6101 (T H)) +
    (-36*z^3) * (Dr7100 (T H)) +
    (105*z^2) * (Dr6200 (T H)) +
    (-42*z^1) * (Dr5300 (T H)) + z^8 * (25*z^4*T (Dr8000 H) +
    112*z^3*T (Dr7100 H) +
    189*z^2*T (Dr6200 H) +
    140*z^1*T (Dr5300 H) +
    35*z^0*T (Dr4400 H) +
    -72*z^2*T (Dr7010 H) +
    -252*z^1*T (Dr6110 H) +
    -252*z^0*T (Dr5210 H) +
    84*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) := by
    rw [expand00000003 α β hi,expand00000013 α β hi,expand00000001 α β hi,expand00000011 α β hi,expand00000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop12x1 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0)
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
theorem widePlainDrop12x2 (hi : Raw.index H≤6) (hz5 : ((Dr7030 H))=0)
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
theorem widePlainDrop12x3 (hi : Raw.index H≤6) (hz3 : ((Dr8030 H))=0)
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
theorem widePlainDrop13x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (2 * (Dr1600 H) + 15 * (Dr2410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=14) (by decide) (by decide))
  have eq : (14:Form k) * (z^6 * T (2 * (Dr1600 H) + 15 * (Dr2410 H))) =
    (7*z^2) * (Dr6001 (T H)) +
    (18*z^5) * (Dr7000 (T H)) +
    (-105*z^4) * (Dr6100 (T H)) +
    (-21*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (210*z^3) * (Dr5200 (T H)) +
    (105*z^1) * (Dr3400 (T H)) +
    (-210*z^2) * (Dr4300 (T H)) + z^9 * (-4*z^3*T (Dr7000 H) +
    -21*z^2*T (Dr6100 H) +
    -42*z^1*T (Dr5200 H) +
    -35*z^0*T (Dr4300 H)) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000001 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr6001 h₀) _) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop13x1 (hi : Raw.index H≤6) (hz10 : ((Dr2600 H))=0) (hz11 : ((Dr4220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (2 * (Dr2600 H) + 15 * (Dr3410 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=224) (by decide) (by decide))
  have eq : (224:Form k) * (z^6 * T (2 * (Dr2600 H) + 15 * (Dr3410 H))) =
    (112*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (-5040*z^6) * T (iter 0 0 ((Dr4220 H))) +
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
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr7001 h₀) _)) (dvdRight (Pr8000 h₀) _)) (dvdRight (Pr6101 h₀) _)) (dvdRight (Pr7100 h₀) _)) (dvdRight (Pr6200 h₀) _)) (dvdRight (Pr5300 h₀) _)) (dvdRight (Pr4400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop13x2 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0)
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
theorem widePlainDrop13x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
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
theorem widePlainDrop13x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0)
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
theorem widePlainDrop14x0 (hi : Raw.index H≤6) (hz13 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1680) (by decide) (by decide))
  have eq : (1680:Form k) * (z^6 * T ((Dr4030 H))) =
    (98*z^6) * T (iter 0 0 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (161*z^2) * (Dr6001 (T H)) +
    (-102*z^5) * (Dr7000 (T H)) +
    (-756*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    (357*z^4) * (Dr6100 (T H)) +
    (630*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H)))))))) +
    (21*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
    (-210*z^3) * (Dr5200 (T H)) +
    (-105*z^1) * (Dr3400 (T H)) + z^9 * (4*z^3*T (Dr7000 H) +
    189*z^2*T (Dr6100 H) +
    546*z^1*T (Dr5200 H) +
    455*z^0*T (Dr4300 H) +
    252*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    504*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000113 α β hi,expand0011111 α β hi,expand0000011 α β hi,expand0001111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 3 h₀))))))) _)) (dvdRight (Pr2500 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop14x1 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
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
theorem widePlainDrop14x2 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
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
theorem widePlainDrop14x3 (hi : Raw.index H≤6) (hz5 : ((Dr7030 H))=0)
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
theorem widePlainDrop14x4 (hi : Raw.index H≤6) (hz3 : ((Dr8030 H))=0)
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
theorem widePlainDrop15x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=4) (by decide) (by decide))
  have eq : (4:Form k) * (z^5 * T ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) =
    (-32*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (4*z^5) * (Dr6000 (T H)) +
    (70*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (-16*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-40*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (80*z^3) * (Dr5010 (T H)) +
    (-72*z^4) * (Dr5100 (T H)) +
    (135*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (20*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
    (250*z^3) * (Dr4200 (T H)) +
    (-300*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-280*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) +
    (-80*z^0) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) +
    (-20*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H))))))) +
    (280*z^1) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) + z^9 * (1*z^2*T (Dr6000 H) +
    2*z^1*T (Dr5100 H) +
    5*z^0*T (Dr4200 H) +
    -4*z^0*T (Dr5010 H)) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000002 α β hi,expand000001 α β hi,expand001111 α β hi,expand000022 α β hi,expand000011 α β hi,expand000111 α β hi,expand000012 α β hi,expand001112 α β hi,expand000122 α β hi,expand000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr5001 h₀) _) (dvdRight (Pr6000 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀)))))) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 (divPart 2 h₀)))))) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (Pr3300 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 2 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 (divPart 2 h₀)))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀)))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop15x3 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr3600 H) + 35 * (Dr4410 H) + 90 * (Dr5220 H) + 120 * (Dr5301 H) + 120 * (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=28) (by decide) (by decide))
  have eq : (28:Form k) * (z^7 * T ((Dr3600 H) + 35 * (Dr4410 H) + 90 * (Dr5220 H) + 120 * (Dr5301 H) + 120 * (Dr6111 H))) =
    (168*z^7) * T (iter 0 0 ((Dr3600 H))) +
    (-1820*z^7) * T (iter 0 0 ((Dr4410 H))) +
    (4200*z^7) * T (iter 0 0 ((Dr5220 H))) +
    (-135*z^1) * (Dr8001 (T H)) +
    (360*z^0) * (Dr7101 (T H)) +
    (135*z^2) * (Dr8010 (T H)) +
    (-120*z^2) * (Dr7200 (T H)) +
    (-280*z^1) * (Dr7110 (T H)) +
    (140*z^0) * (Dr6210 (T H)) + z^9 * (-100*z^4*T (Dr9000 H) +
    -560*z^3*T (Dr8100 H) +
    -1260*z^2*T (Dr7200 H) +
    -1400*z^1*T (Dr6300 H) +
    -700*z^0*T (Dr5400 H) +
    240*z^2*T (Dr8010 H) +
    1120*z^1*T (Dr7110 H) +
    1680*z^0*T (Dr6210 H) +
    30*z^1*T (Dr8001 H) +
    240*z^0*T (Dr7101 H) +
    -80*z^0*T (Dr7020 H)) := by
    rw [expand000000003 α β hi,expand000000013 α β hi,expand000000002 α β hi,expand000000011 α β hi,expand000000012 α β hi,expand000000112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr8001 h₀) _)) (dvdRight (Pr7101 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 2 h₀))))))))) _)) (dvdRight (Pr7200 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 2 h₀))))))))) _)) (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 0 (divPart 1 (divPart 1 (divPart 2 h₀))))))))) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop15x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz6 : ((Dr6301 H))=0) (hz7 : ((Dr7111 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr4600 H) + 35 * (Dr5410 H) + 90 * (Dr6220 H) + 120 * (Dr6301 H) + 120 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr4600 H) + 35 * (Dr5410 H) + 90 * (Dr6220 H) + 120 * (Dr6301 H) + 120 * (Dr7111 H))) =
    (1*z^7) * T (iter 0 1 ((Dr3600 H))) +
    (35*z^7) * T (iter 0 0 ((Dr5410 H))) +
    (120*z^7) * T (iter 0 0 ((Dr6301 H))) +
    (120*z^7) * T (iter 0 0 ((Dr7111 H))) +
    (90*z^7) * T (iter 0 1 ((Dr5220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop15x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz4 : ((Dr8111 H))=0) (hz6 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((Dr5600 H) + 35 * (Dr6410 H) + 90 * (Dr7220 H) + 120 * (Dr7301 H) + 120 * (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^7 * T ((Dr5600 H) + 35 * (Dr6410 H) + 90 * (Dr7220 H) + 120 * (Dr7301 H) + 120 * (Dr8111 H))) =
    (1*z^7) * T (iter 0 2 ((Dr3600 H))) +
    (35*z^7) * T (iter 0 1 ((Dr5410 H))) +
    (90*z^7) * T (iter 0 0 ((Dr7220 H))) +
    (120*z^7) * T (iter 0 0 ((Dr8111 H))) +
    (120*z^7) * T (iter 0 1 ((Dr6301 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop16x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^4 * T (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))) =
    (-105*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    (-9*z^0) * (Dr0500 (T H)) +
    (300*z^1) * (Dr3101 (T H)) +
    (-210*z^0) * (Dr2201 (T H)) +
    (105*z^1) * (Dr1400 (T H)) +
    (120*z^3) * (Dr4010 (T H)) +
    (-15*z^4) * (Dr4100 (T H)) +
    (30*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    (-160*z^2) * (Dr2300 (T H)) +
    (90*z^3) * (Dr3200 (T H)) +
    (-120*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    (-420*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    (-30*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
    (420*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) + z^8 * (4*z^2*T (Dr5000 H) +
    -25*z^1*T (Dr4100 H) +
    -20*z^0*T (Dr3200 H) +
    -60*z^0*T (Dr4010 H)) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand00122 α β hi,expand00112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr4001 h₀) _) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (Pr3110 h₀) _)) (dvdRight (Pr2120 h₀) _)) (dvdRight (Pr2210 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop16x2 (hi : Raw.index H≤6) (hz13 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0) (hz14 : ((Dr4030 H))=0) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (3 * (Dr2410 H) + -40 * (Dr4030 H) + 72 * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + 72 * (Dr4111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=140) (by decide) (by decide))
  have eq : (140:Form k) * (z^5 * T (3 * (Dr2410 H) + -40 * (Dr4030 H) + 72 * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) + 72 * (Dr4111 H))) =
    (84*z^5) * T (iter 0 0 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (-5600*z^5) * T (iter 0 0 ((Dr4030 H))) +
    (84*z^5) * T (iter 0 1 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) +
    (-252*z^1) * (Dr6001 (T H)) +
    (-144*z^4) * (Dr7000 (T H)) +
    (378*z^0) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
    (1008*z^3) * (Dr6100 (T H)) +
    (-1890*z^2) * (Dr5200 (T H)) +
    (-315*z^0) * (Dr3400 (T H)) +
    (1260*z^1) * (Dr4300 (T H)) + z^8 * (-45*z^3*T (Dr7000 H) +
    -63*z^2*T (Dr6100 H) +
    189*z^1*T (Dr5200 H) +
    315*z^0*T (Dr4300 H) +
    252*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
    756*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) := by
    rw [expand0000003 α β hi,expand0000000 α β hi,expand0000013 α β hi,expand0000001 α β hi,expand0000011 α β hi,expand0001111 α β hi,expand0000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr6001 h₀) _)) (dvdRight (Pr7000 h₀) _)) (dvdRight (Pr5101 h₀) _)) (dvdRight (Pr6100 h₀) _)) (dvdRight (Pr5200 h₀) _)) (dvdRight (Pr3400 h₀) _)) (dvdRight (Pr4300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop16x3 (hi : Raw.index H≤6) (hz10 : ((Dr2600 H))=0) (hz11 : ((Dr4220 H))=0) (hz12 : ((Dr5030 H))=0) (hz13 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (3 * (Dr3410 H) + -40 * (Dr5030 H) + 72 * (Dr4301 H) + 72 * (Dr5111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=5) (by decide) (by decide))
  have eq : (5:Form k) * (z^5 * T (3 * (Dr3410 H) + -40 * (Dr5030 H) + 72 * (Dr4301 H) + 72 * (Dr5111 H))) =
    (9*z^5) * T (iter 0 0 ((Dr2600 H))) +
    (-270*z^5) * T (iter 0 0 ((Dr4220 H))) +
    (-200*z^5) * T (iter 0 0 ((Dr5030 H))) +
    (-6*z^5) * T (iter 0 1 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (3*z^5) * T (iter 0 2 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop16x4 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0) (hz12 : ((Dr5030 H))=0) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (3 * (Dr4410 H) + -40 * (Dr6030 H) + 72 * (Dr5301 H) + 72 * (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=5) (by decide) (by decide))
  have eq : (5:Form k) * (z^5 * T (3 * (Dr4410 H) + -40 * (Dr6030 H) + 72 * (Dr5301 H) + 72 * (Dr6111 H))) =
    (-3*z^5) * T (iter 0 0 ((Dr3600 H))) +
    (-90*z^5) * T (iter 0 0 ((Dr4410 H))) +
    (-270*z^5) * T (iter 0 0 ((Dr5220 H))) +
    (-200*z^5) * T (iter 0 1 ((Dr5030 H))) +
    (3*z^5) * T (iter 0 3 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop16x5 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz5 : ((Dr7030 H))=0) (hz6 : ((Dr6301 H))=0) (hz7 : ((Dr7111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (3 * (Dr5410 H) + -40 * (Dr7030 H) + 72 * (Dr6301 H) + 72 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T (3 * (Dr5410 H) + -40 * (Dr7030 H) + 72 * (Dr6301 H) + 72 * (Dr7111 H))) =
    (3*z^5) * T (iter 0 0 ((Dr5410 H))) +
    (-40*z^5) * T (iter 0 0 ((Dr7030 H))) +
    (72*z^5) * T (iter 0 0 ((Dr6301 H))) +
    (72*z^5) * T (iter 0 0 ((Dr7111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop16x6 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz3 : ((Dr8030 H))=0) (hz4 : ((Dr8111 H))=0) (hz6 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (3 * (Dr6410 H) + -40 * (Dr8030 H) + 72 * (Dr7301 H) + 72 * (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T (3 * (Dr6410 H) + -40 * (Dr8030 H) + 72 * (Dr7301 H) + 72 * (Dr8111 H))) =
    (3*z^5) * T (iter 0 1 ((Dr5410 H))) +
    (-40*z^5) * T (iter 0 0 ((Dr8030 H))) +
    (72*z^5) * T (iter 0 0 ((Dr8111 H))) +
    (72*z^5) * T (iter 0 1 ((Dr6301 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop17x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr2030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=80) (by decide) (by decide))
  have eq : (80:Form k) * (z^5 * T ((Dr2030 H))) =
    (-10*z^0) * (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 (T H)))))) +
    (1*z^1) * (Dr0500 (T H)) +
    (20*z^0) * (Dr1301 (T H)) +
    (20*z^2) * (Dr3101 (T H)) +
    (-30*z^1) * (Dr2201 (T H)) +
    (-15*z^2) * (Dr1400 (T H)) +
    (20*z^3) * (Dr2300 (T H)) +
    (-10*z^4) * (Dr3200 (T H)) + z^9 * (4*z^2*T (Dr5000 H) +
    15*z^1*T (Dr4100 H) +
    10*z^0*T (Dr3200 H) +
    10*z^0*T (Dr4010 H)) := by
    rw [expand00033 α β hi,expand11111 α β hi,expand01113 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00111 α β hi,expand00011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 0 (divPart 0 (divPart 3 (divPart 3 h₀))))) _) (dvdRight (Pr0500 h₀) _)) (dvdRight (divPart 0 (divPart 1 (divPart 1 (divPart 1 (divPart 3 h₀))))) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop17x1 (hi : Raw.index H≤6) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0) (hz16 : (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr3030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=320) (by decide) (by decide))
  have eq : (320:Form k) * (z^5 * T ((Dr3030 H))) =
    (12*z^5) * T (iter 0 0 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) +
    (-20*z^5) * T (iter 0 1 (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (-90*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
    (-12*z^5) * (Dr6000 (T H)) +
    (270*z^1) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
    (18*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-180*z^0) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 (T H))))))) +
    (162*z^4) * (Dr5100 (T H)) +
    (-135*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
    (-450*z^3) * (Dr4200 (T H)) +
    (420*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) + z^9 * (-3*z^2*T (Dr6000 H) +
    -36*z^1*T (Dr5100 H) +
    -45*z^0*T (Dr4200 H) +
    -36*z^0*T (Dr5010 H)) := by
    rw [expand000003 α β hi,expand000000 α β hi,expand000013 α β hi,expand011111 α β hi,expand000113 α β hi,expand000001 α β hi,expand001111 α β hi,expand000011 α β hi,expand000111 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (Pr5001 h₀) _)) (dvdRight (Pr6000 h₀) _)) (dvdRight (Pr4101 h₀) _)) (dvdRight (Pr1500 h₀) _)) (dvdRight (Pr3201 h₀) _)) (dvdRight (Pr5100 h₀) _)) (dvdRight (Pr2400 h₀) _)) (dvdRight (Pr4200 h₀) _)) (dvdRight (Pr3300 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop17x2 (hi : Raw.index H≤6) (hz14 : ((Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((Dr4030 H))) =
    (1*z^5) * T (iter 0 0 ((Dr4030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop17x3 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((Dr5030 H))) =
    (1*z^5) * T (iter 0 0 ((Dr5030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop17x4 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((Dr6030 H))) =
    (1*z^5) * T (iter 0 1 ((Dr5030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop17x5 (hi : Raw.index H≤6) (hz5 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((Dr7030 H))) =
    (1*z^5) * T (iter 0 0 ((Dr7030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop17x6 (hi : Raw.index H≤6) (hz3 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=5)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^5 * T ((Dr8030 H))) =
    (1*z^5) * T (iter 0 0 ((Dr8030 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop18x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=4)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^4 * T (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) =
    (-25*z^2) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) +
    (-3*z^0) * (Dr0500 (T H)) +
    (60*z^1) * (Dr3101 (T H)) +
    (-30*z^0) * (Dr2201 (T H)) +
    (45*z^1) * (Dr1400 (T H)) +
    (40*z^3) * (Dr4010 (T H)) +
    (-15*z^4) * (Dr4100 (T H)) +
    (30*z^1) * (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
    (-120*z^2) * (Dr2300 (T H)) +
    (90*z^3) * (Dr3200 (T H)) +
    (-40*z^0) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) +
    (-180*z^2) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
    (-30*z^0) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (T H)))))) +
    (180*z^1) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) + z^9 * (-2*z^1*T (Dr5000 H) +
    -5*z^0*T (Dr4100 H)) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand00122 α β hi,expand00112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (Pr4001 h₀) _) (dvdRight (Pr0500 h₀) _)) (dvdRight (Pr3101 h₀) _)) (dvdRight (Pr2201 h₀) _)) (dvdRight (Pr1400 h₀) _)) (dvdRight (Pr4010 h₀) _)) (dvdRight (Pr4100 h₀) _)) (dvdRight (Pr3020 h₀) _)) (dvdRight (Pr2300 h₀) _)) (dvdRight (Pr3200 h₀) _)) (dvdRight (Pr1310 h₀) _)) (dvdRight (Pr3110 h₀) _)) (dvdRight (Pr2120 h₀) _)) (dvdRight (Pr2210 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop18x5 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz5 : ((Dr7030 H))=0) (hz6 : ((Dr6301 H))=0) (hz7 : ((Dr7111 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (3 * (Dr5410 H) + 24 * (Dr6220 H) + 8 * (Dr7030 H) + 24 * (Dr6301 H) + 72 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T (3 * (Dr5410 H) + 24 * (Dr6220 H) + 8 * (Dr7030 H) + 24 * (Dr6301 H) + 72 * (Dr7111 H))) =
    (3*z^8) * T (iter 0 0 ((Dr5410 H))) +
    (8*z^8) * T (iter 0 0 ((Dr7030 H))) +
    (24*z^8) * T (iter 0 0 ((Dr6301 H))) +
    (72*z^8) * T (iter 0 0 ((Dr7111 H))) +
    (24*z^8) * T (iter 0 1 ((Dr5220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop18x6 (hi : Raw.index H≤6) (hz1 : ((Dr5410 H))=0) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr8030 H))=0) (hz4 : ((Dr8111 H))=0) (hz6 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (3 * (Dr6410 H) + 24 * (Dr7220 H) + 8 * (Dr8030 H) + 24 * (Dr7301 H) + 72 * (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=8)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^8 * T (3 * (Dr6410 H) + 24 * (Dr7220 H) + 8 * (Dr8030 H) + 24 * (Dr7301 H) + 72 * (Dr8111 H))) =
    (3*z^8) * T (iter 0 1 ((Dr5410 H))) +
    (24*z^8) * T (iter 0 0 ((Dr7220 H))) +
    (8*z^8) * T (iter 0 0 ((Dr8030 H))) +
    (72*z^8) * T (iter 0 0 ((Dr8111 H))) +
    (24*z^8) * T (iter 0 1 ((Dr6301 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz1];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop19x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) =
    (-4*z^2) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    (3*z^1) * (D1111 (T H)) +
    (-6*z^0) * (D0113 (T H)) +
    (12*z^1) * (D0013 (T H)) +
    (-4*z^0) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-10*z^2) * (D0111 (T H)) +
    (4*z^3) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    (6*z^1) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (6*z^3) * (D0011 (T H)) +
    (-6*z^0) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    (24*z^1) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-24*z^2) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^8 * (-1*z^1*T (D0000 H) +
    -2*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0013 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P0003 h₀) _) (dvdRight (P1111 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (P0013 h₀) _)) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0002 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdRight (P0112 h₀) _)) (dvdRight (P0012 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop19x4 (hi : Raw.index H≤6) (hz10 : ((Dr2600 H))=0) (hz11 : ((Dr4220 H))=0) (hz12 : ((Dr5030 H))=0) (hz13 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0) (hz18 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (3 * (Dr4220 H) + 2 * (Dr5030 H) + 3 * (Dr4301 H) + 18 * (Dr5111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=80) (by decide) (by decide))
  have eq : (80:Form k) * (z^6 * T (3 * (Dr4220 H) + 2 * (Dr5030 H) + 3 * (Dr4301 H) + 18 * (Dr5111 H))) =
    (-1*z^6) * T (iter 0 0 ((Dr2600 H))) +
    (-90*z^6) * T (iter 0 0 ((Dr4220 H))) +
    (-40*z^6) * T (iter 0 0 ((Dr5030 H))) +
    (2*z^6) * T (iter 0 1 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (-3*z^6) * T (iter 0 2 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) +
    (25*z^6) * T (iter 0 3 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop19x5 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0) (hz12 : ((Dr5030 H))=0) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0) (hz18 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (3 * (Dr5220 H) + 2 * (Dr6030 H) + 3 * (Dr5301 H) + 18 * (Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=80) (by decide) (by decide))
  have eq : (80:Form k) * (z^6 * T (3 * (Dr5220 H) + 2 * (Dr6030 H) + 3 * (Dr5301 H) + 18 * (Dr6111 H))) =
    (3*z^6) * T (iter 0 0 ((Dr3600 H))) +
    (30*z^6) * T (iter 0 0 ((Dr4410 H))) +
    (-90*z^6) * T (iter 0 0 ((Dr5220 H))) +
    (-40*z^6) * T (iter 0 1 ((Dr5030 H))) +
    (-3*z^6) * T (iter 0 3 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) +
    (25*z^6) * T (iter 0 4 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop19x6 (hi : Raw.index H≤6) (hz5 : ((Dr7030 H))=0) (hz6 : ((Dr6301 H))=0) (hz7 : ((Dr7111 H))=0) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (3 * (Dr6220 H) + 2 * (Dr7030 H) + 3 * (Dr6301 H) + 18 * (Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (3 * (Dr6220 H) + 2 * (Dr7030 H) + 3 * (Dr6301 H) + 18 * (Dr7111 H))) =
    (2*z^6) * T (iter 0 0 ((Dr7030 H))) +
    (3*z^6) * T (iter 0 0 ((Dr6301 H))) +
    (18*z^6) * T (iter 0 0 ((Dr7111 H))) +
    (3*z^6) * T (iter 0 1 ((Dr5220 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop19x7 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0) (hz3 : ((Dr8030 H))=0) (hz4 : ((Dr8111 H))=0) (hz6 : ((Dr6301 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (3 * (Dr7220 H) + 2 * (Dr8030 H) + 3 * (Dr7301 H) + 18 * (Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T (3 * (Dr7220 H) + 2 * (Dr8030 H) + 3 * (Dr7301 H) + 18 * (Dr8111 H))) =
    (3*z^6) * T (iter 0 0 ((Dr7220 H))) +
    (2*z^6) * T (iter 0 0 ((Dr8030 H))) +
    (18*z^6) * T (iter 0 0 ((Dr8111 H))) +
    (3*z^6) * T (iter 0 1 ((Dr6301 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz6];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop20x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T ((D1122 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=4)
  apply strip_unit (small_unit (n:=24) (by decide) (by decide))
  have eq : (24:Form k) * (z^4 * T ((D1122 H))) =
    (6*z^0) * (D0033 (T H)) +
    (-4*z^0) * (D1113 (T H)) +
    (3*z^2) * (D1111 (T H)) +
    (12*z^1) * (D0113 (T H)) +
    (-12*z^2) * (D0013 (T H)) +
    (-8*z^3) * (D0111 (T H)) +
    (6*z^4) * (D0011 (T H)) + z^9 * (-3*z^1*T (D0000 H) +
    -4*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H))))) := by
    rw [expand0033 α β hi,expand1113 α β hi,expand1111 α β hi,expand0113 α β hi,expand0013 α β hi,expand0111 α β hi,expand0011 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (divPart 0 (divPart 0 (divPart 3 (divPart 3 h₀)))) _) (dvdRight (divPart 1 (divPart 1 (divPart 1 (divPart 3 h₀)))) _)) (dvdRight (P1111 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (P0013 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop20x3 (hi : Raw.index H≤6) (hz13 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0) (hz14 : ((Dr4030 H))=0) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0) (hz16 : (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz18 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz19 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1080) (by decide) (by decide))
  have eq : (1080:Form k) * (z^6 * T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) =
    (12*z^6) * T (iter 0 0 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (-560*z^6) * T (iter 0 0 ((Dr4030 H))) +
    (-24*z^6) * T (iter 0 1 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) +
    (-5*z^6) * T (iter 0 2 (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (225*z^6) * T (iter 0 2 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (-720*z^6) * T (iter 0 3 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz19];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop20x4 (hi : Raw.index H≤6) (hz11 : ((Dr4220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr4220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr4220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr4220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop20x5 (hi : Raw.index H≤6) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr5220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr5220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr5220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop20x6 (hi : Raw.index H≤6) (hz9 : ((Dr5220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr6220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr6220 H))) =
    (1*z^6) * T (iter 0 1 ((Dr5220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop20x7 (hi : Raw.index H≤6) (hz2 : ((Dr7220 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((Dr7220 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^6 * T ((Dr7220 H))) =
    (1*z^6) * T (iter 0 0 ((Dr7220 H))) + z^9 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz2];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 9)) _)
theorem widePlainDrop21x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T ((D222 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k) * (z^3 * T ((D222 H))) =
    (1*z^0) * (D222 (T H)) +
    (-1*z^3) * (pd 1 (pd 1 (pd 1 (T H)))) +
    (-3*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    (3*z^2) * (pd 1 (pd 1 (pd 2 (T H)))) + z^8 * (0) := by
    rw [expand222 α β hi,expand111 α β hi,expand122 α β hi,expand112 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P222 h₀) _) (dvdRight (P111 h₀) _)) (dvdRight (P122 h₀) _)) (dvdRight (P112 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop21x2 (hi : Raw.index H≤6) (hz17 : ((Dr2030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr2030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((Dr2030 H))) =
    (1*z^4) * T (iter 0 0 ((Dr2030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz17];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop21x3 (hi : Raw.index H≤6) (hz17 : ((Dr2030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr3030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((Dr3030 H))) =
    (1*z^4) * T (iter 0 1 ((Dr2030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz17];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop21x4 (hi : Raw.index H≤6) (hz14 : ((Dr4030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr4030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((Dr4030 H))) =
    (1*z^4) * T (iter 0 0 ((Dr4030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop21x5 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr5030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((Dr5030 H))) =
    (1*z^4) * T (iter 0 0 ((Dr5030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop21x6 (hi : Raw.index H≤6) (hz12 : ((Dr5030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr6030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((Dr6030 H))) =
    (1*z^4) * T (iter 0 1 ((Dr5030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop21x7 (hi : Raw.index H≤6) (hz5 : ((Dr7030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr7030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((Dr7030 H))) =
    (1*z^4) * T (iter 0 0 ((Dr7030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz5];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop21x8 (hi : Raw.index H≤6) (hz3 : ((Dr8030 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr8030 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((Dr8030 H))) =
    (1*z^4) * T (iter 0 0 ((Dr8030 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz3];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop22x0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T ((D123 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=3)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^3 * T ((D123 H))) =
    (-1*z^0) * (D222 (T H)) +
    (-3*z^0) * (D123 (T H)) +
    (3*z^1) * (pd 0 (pd 2 (pd 3 (T H)))) +
    (3*z^2) * (pd 0 (pd 1 (pd 3 (T H)))) +
    (3*z^1) * (pd 1 (pd 2 (pd 2 (T H)))) +
    (-3*z^3) * (pd 0 (pd 1 (pd 2 (T H)))) + z^8 * (-2*z^1*T (pd 0 (pd 0 (pd 0 H))) +
    -3*z^0*T (pd 0 (pd 0 (pd 1 H)))) := by
    rw [expand222 α β hi,expand123 α β hi,expand023 α β hi,expand013 α β hi,expand122 α β hi,expand012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdRight (P222 h₀) _) (dvdRight (divPart 1 (divPart 2 (divPart 3 h₀))) _)) (dvdRight (P023 h₀) _)) (dvdRight (P013 h₀) _)) (dvdRight (P122 h₀) _)) (dvdRight (P012 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop22x2 (hi : Raw.index H≤6) (hz16 : (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz17 : ((Dr2030 H))=0) (hz18 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz19 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0) (hz20 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr2111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=288) (by decide) (by decide))
  have eq : (288:Form k) * (z^4 * T ((Dr2111 H))) =
    (-1*z^4) * T (iter 0 0 (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (-80*z^4) * T (iter 0 0 ((Dr2030 H))) +
    (1*z^4) * T (iter 0 0 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (16*z^4) * T (iter 0 1 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (-72*z^4) * T (iter 0 1 ((D1122 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz17];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz19];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz20];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop22x3 (hi : Raw.index H≤6) (hz16 : (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz17 : ((Dr2030 H))=0) (hz18 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz19 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0) (hz20 : ((D1122 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr3111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=288) (by decide) (by decide))
  have eq : (288:Form k) * (z^4 * T ((Dr3111 H))) =
    (-1*z^4) * T (iter 0 1 (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (-80*z^4) * T (iter 0 1 ((Dr2030 H))) +
    (1*z^4) * T (iter 0 1 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (16*z^4) * T (iter 0 2 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (-72*z^4) * T (iter 0 2 ((D1122 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz17];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz19];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz20];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop22x4 (hi : Raw.index H≤6) (hz13 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0) (hz14 : ((Dr4030 H))=0) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0) (hz16 : (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz18 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0) (hz19 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr4111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=2160) (by decide) (by decide))
  have eq : (2160:Form k) * (z^4 * T ((Dr4111 H))) =
    (-6*z^4) * T (iter 0 0 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (-320*z^4) * T (iter 0 0 ((Dr4030 H))) +
    (12*z^4) * T (iter 0 1 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) +
    (-5*z^4) * T (iter 0 2 (3 * (Dr0410 H) + -40 * (Dr2030 H) + 72 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (-105*z^4) * T (iter 0 2 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) +
    (480*z^4) * T (iter 0 3 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz14];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz16];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz19];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop22x5 (hi : Raw.index H≤6) (hz10 : ((Dr2600 H))=0) (hz11 : ((Dr4220 H))=0) (hz12 : ((Dr5030 H))=0) (hz13 : (2 * (Dr1600 H) + 15 * (Dr2410 H))=0) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0) (hz18 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr5111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=720) (by decide) (by decide))
  have eq : (720:Form k) * (z^4 * T ((Dr5111 H))) =
    (-5*z^4) * T (iter 0 0 ((Dr2600 H))) +
    (-90*z^4) * T (iter 0 0 ((Dr4220 H))) +
    (-120*z^4) * T (iter 0 0 ((Dr5030 H))) +
    (4*z^4) * T (iter 0 1 (2 * (Dr1600 H) + 15 * (Dr2410 H))) +
    (-3*z^4) * T (iter 0 2 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) +
    (15*z^4) * T (iter 0 3 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz10];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz11];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz13];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop22x6 (hi : Raw.index H≤6) (hz0 : ((Dr3600 H))=0) (hz8 : ((Dr4410 H))=0) (hz9 : ((Dr5220 H))=0) (hz12 : ((Dr5030 H))=0) (hz15 : ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))=0) (hz18 : (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr6111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=240) (by decide) (by decide))
  have eq : (240:Form k) * (z^4 * T ((Dr6111 H))) =
    (1*z^4) * T (iter 0 0 ((Dr3600 H))) +
    (20*z^4) * T (iter 0 0 ((Dr4410 H))) +
    (-30*z^4) * T (iter 0 0 ((Dr5220 H))) +
    (-40*z^4) * T (iter 0 1 ((Dr5030 H))) +
    (-1*z^4) * T (iter 0 3 ((Dr0600 H) + 35 * (Dr1410 H) + 90 * (Dr2220 H) + 120 * (Dr2301 H) + 120 * (Dr3111 H))) +
    (5*z^4) * T (iter 0 4 (3 * (Dr0410 H) + 24 * (Dr1220 H) + 8 * (Dr2030 H) + 24 * (Dr1301 H) + 72 * (Dr2111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz0];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz8];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz9];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz12];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz15];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz18];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop22x7 (hi : Raw.index H≤6) (hz7 : ((Dr7111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr7111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((Dr7111 H))) =
    (1*z^4) * T (iter 0 0 ((Dr7111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz7];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop22x8 (hi : Raw.index H≤6) (hz4 : ((Dr8111 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T ((Dr8111 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=4)
  apply strip_unit (small_unit (n:=1) (by decide) (by decide))
  have eq : (1:Form k) * (z^4 * T ((Dr8111 H))) =
    (1*z^4) * T (iter 0 0 ((Dr8111 H))) + z^8 * (0) := by
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [Nat.cast_one,eq]
  exact dvdAdd (by rw [hz4];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop23x0 (hi : Raw.index H≤6) (hz21 : ((D222 H))=0) (hz22 : ((D123 H))=0)
    (h : z^m ∣ T H) : z^(min m 8-2) ∣ T ((pd 0 (pd 3 (pd 3 H)))) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=2)
  apply strip_unit (small_unit (n:=108) (by decide) (by decide))
  have eq : (108:Form k) * (z^2 * T ((pd 0 (pd 3 (pd 3 H))))) =
    (-8*z^2) * T (iter 0 0 ((D222 H))) +
    (-72*z^2) * T (iter 0 0 ((D123 H))) +
    (-3*z^0) * (pd 1 (pd 1 (pd 3 (T H)))) +
    (-6*z^0) * (pd 0 (pd 2 (pd 3 (T H)))) +
    (6*z^1) * (pd 0 (pd 1 (pd 3 (T H)))) +
    (-1*z^2) * (pd 1 (pd 1 (pd 1 (T H)))) +
    (-3*z^0) * (pd 1 (pd 2 (pd 2 (T H)))) +
    (6*z^1) * (pd 1 (pd 1 (pd 2 (T H)))) +
    (6*z^1) * (pd 0 (pd 2 (pd 2 (T H)))) +
    (-6*z^2) * (pd 0 (pd 1 (pd 2 (T H)))) + z^8 * (1*z^0*T (pd 0 (pd 0 (pd 0 H)))) := by
    rw [expand113 α β hi,expand023 α β hi,expand013 α β hi,expand111 α β hi,expand122 α β hi,expand112 α β hi,expand022 α β hi,expand012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz21];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz22];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (divPart 1 (divPart 1 (divPart 3 h₀))) _)) (dvdRight (P023 h₀) _)) (dvdRight (P013 h₀) _)) (dvdRight (P111 h₀) _)) (dvdRight (P122 h₀) _)) (dvdRight (P112 h₀) _)) (dvdRight (divPart 0 (divPart 2 (divPart 2 h₀))) _)) (dvdRight (P012 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 8)) _)
theorem widePlainDrop24x0 (hi : Raw.index H≤6) (hz19 : (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))=0) (hz21 : ((D222 H))=0) (hz22 : ((D123 H))=0)
    (h : z^m ∣ T H) : z^(min m 9-3) ∣ T ((D0033 H)) := by
  have h₀ := dvd_trans (powDvd _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=3)
  apply strip_unit (small_unit (n:=216) (by decide) (by decide))
  have eq : (216:Form k) * (z^3 * T ((D0033 H))) =
    (-8*z^3) * T (iter 0 0 (3 * (D1122 H) + 2 * (D0222 H) + 3 * (D1113 H) + 18 * (D0123 H))) +
    (-16*z^3) * T (iter 0 1 ((D222 H))) +
    (-144*z^3) * T (iter 0 1 ((D123 H))) +
    (-4*z^2) * (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
    (3*z^1) * (D1111 (T H)) +
    (-12*z^0) * (D0113 (T H)) +
    (-12*z^0) * (pd 0 (pd 0 (pd 2 (pd 3 (T H))))) +
    (24*z^1) * (D0013 (T H)) +
    (-4*z^0) * (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-12*z^2) * (D0111 (T H)) +
    (4*z^3) * (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
    (18*z^1) * (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
    (6*z^3) * (D0011 (T H)) +
    (-12*z^0) * (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
    (36*z^1) * (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
    (-36*z^2) * (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) + z^9 * (1*z^0*T (D0000 H)) := by
    rw [expand0003 α β hi,expand1111 α β hi,expand0113 α β hi,expand0023 α β hi,expand0013 α β hi,expand1112 α β hi,expand0111 α β hi,expand0002 α β hi,expand0022 α β hi,expand0011 α β hi,expand0122 α β hi,expand0112 α β hi,expand0012 α β hi]
    try simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero]
    ring1
  rw [natLiteral,eq]
  exact dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (dvdAdd (by rw [hz19];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero]) (by rw [hz21];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (by rw [hz22];simp only [iter_more,iter_zero,map_zero,mul_zero,dvd_zero])) (dvdRight (P0003 h₀) _)) (dvdRight (P1111 h₀) _)) (dvdRight (P0113 h₀) _)) (dvdRight (divPart 0 (divPart 0 (divPart 2 (divPart 3 h₀)))) _)) (dvdRight (P0013 h₀) _)) (dvdRight (P1112 h₀) _)) (dvdRight (P0111 h₀) _)) (dvdRight (P0002 h₀) _)) (dvdRight (P0022 h₀) _)) (dvdRight (P0011 h₀) _)) (dvdRight (P0122 h₀) _)) (dvdRight (P0112 h₀) _)) (dvdRight (P0012 h₀) _)) (dvdLeft (powDvd _ (min_le_right m 9)) _)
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

theorem Trace.widePlain (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree≤11) (hs : topSlope H≤14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hq8 : (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) < 1580900)
    (hq9 : (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) < 1635910)
    : (∀ i, lineX (grid ρ i)^(min (μ i) 8 - 2) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 1 (pd 3 (pd 3 H)))) ∧
    (∀ i, lineX (grid ρ i)^(min (μ i) 9 - 3) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 2 (pd 3 (pd 3 H)))) := by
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
      (fun i => widePlainDrop3x0 _ _ hu.le hz0 hz1 hz2 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop3x0 _ _ hu.le hz0 hz1 hz2 (hp i).divides) t)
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
      (fun i => widePlainDrop4x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop4x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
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
      (fun i => widePlainDrop5x0 _ _ hu.le hz0 hz1 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop5x0 _ _ hu.le hz0 hz1 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop5x1 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz6 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop6x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop6x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop6x1 _ _ hu.le hz0 (hp i).divides)
    have ht := τ.tight
    omega
  have hz7 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) 10 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=8) (((((((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 7 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop7x0 _ _ hu.le hz0 hz1 hz6 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop7x0 _ _ hu.le hz0 hz1 hz6 (hp i).divides) t)
        by_cases hupp : 2≤t
        · have he : iter 0 2 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤1 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop7x1 _ _ hu.le hz4 (hp i).divides)
    have ht := τ.tight
    omega
  have hz8 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop8x0 _ _ hu.le hz0 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop8x0 _ _ hu.le hz0 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop8x1 _ _ hu.le hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop8x2 _ _ hu.le hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz9 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) 9 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=7) ((((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 7 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop9x0 _ _ hu.le hz0 hz8 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop9x0 _ _ hu.le hz0 hz8 (hp i).divides) t)
        by_cases hupp : 3≤t
        · have he : iter 0 3 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤2 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop9x1 _ _ hu.le hz0 hz1 hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop9x2 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz10 : ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop10x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop10x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop10x1 _ _ hu.le hz0 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop10x2 _ _ hu.le hz0 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop10x3 _ _ hu.le hz0 (hp i).divides)
    have ht := τ.tight
    omega
  have hz11 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop11x0 _ _ hu.le hz10 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop11x0 _ _ hu.le hz10 (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop11x1 _ _ hu.le hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop11x2 _ _ hu.le hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop11x3 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz12 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) 8 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=6) (((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 8 6 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop12x0 _ _ hu.le hz10 hz11 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop12x0 _ _ hu.le hz10 hz11 (hp i).divides) t)
        by_cases hupp : 4≤t
        · have he : iter 0 4 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤3 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop12x1 _ _ hu.le hz0 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop12x2 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop12x3 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz13 : ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1).step 0)).times 2).plus ((HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0).step 0)).times 15))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop13x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop13x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((2) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) + (15) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop13x1 _ _ hu.le hz10 hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop13x2 _ _ hu.le hz0 hz8 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop13x3 _ _ hu.le hz0 hz1 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop13x4 _ _ hu.le hz0 hz1 (hp i).divides)
    have ht := τ.tight
    omega
  have hz14 : ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) 7 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=5) ((((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 6 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop14x0 _ _ hu.le hz13 (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop14x0 _ _ hu.le hz13 (hp i).divides) t)
        by_cases hupp : 5≤t
        · have he : iter 0 5 ((pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤4 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop14x1 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop14x2 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop14x3 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop14x4 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz15 : ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (35) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (120) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (120) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (35) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (120) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (120) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) 6 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 1).step 1).step 1).step 1).step 1).step 1)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1).step 0)).times 35)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0).step 0)).times 90)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0).step 0)).times 120)).plus ((HugeStep.base (n:=4) (((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0).step 0)).times 120))
    have hv := τ.collectWide g hh hu hx hn 9 5 2 (by decide) (μ:=μ)
      (fun i => widePlainDrop15x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop15x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 6≤t
        · have he : iter 0 6 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) + (35) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) + (90) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) + (120) * (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) + (120) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤5 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop15x3 _ _ hu.le hz0 hz8 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop15x4 _ _ hu.le hz0 hz1 hz6 hz7 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop15x5 _ _ hu.le hz0 hz1 hz2 hz4 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz16 : ((3) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (-40) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (72) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((3) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (-40) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (72) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) 5 := by
      convert (((((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1)).times 3).plus (((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0)).times 40).minus)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0)).times 72)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0)).times 72)) using 1 <;> push_cast <;> ring
    have hv := τ.collectWide g hh hu hx hn 8 4 1 (by decide) (μ:=μ)
      (fun i => widePlainDrop16x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop16x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((3) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (-40) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (72) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop16x2 _ _ hu.le hz13 hz14 hz15 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop16x3 _ _ hu.le hz10 hz11 hz12 hz13 hz15 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop16x4 _ _ hu.le hz0 hz8 hz9 hz12 hz15 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop16x5 _ _ hu.le hz1 hz5 hz6 hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop16x6 _ _ hu.le hz1 hz3 hz4 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz17 : ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0))
    have hv := τ.collectWide g hh hu hx hn 9 5 0 (by decide) (μ:=μ)
      (fun i => widePlainDrop17x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤0
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop17x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 1≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop17x1 _ _ hu.le hz15 hz16 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop17x2 _ _ hu.le hz14 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop17x3 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop17x4 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop17x5 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop17x6 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz18 : ((3) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (8) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0 := by
    by_contra hn
    have hx : QBase H ((3) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (8) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) 5 := by
      simpa only [Nat.cast_ofNat,neg_mul] using ((((((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 1).step 1).step 1).step 1)).times 3).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1).step 0)).times 24)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0).step 0)).times 8)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1).step 0)).times 24)).plus ((HugeStep.base (n:=3) ((((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0).step 0)).times 72))
    have hv := τ.collectWide g hh hu hx hn 9 4 4 (by decide) (μ:=μ)
      (fun i => widePlainDrop18x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤4
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop18x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 7≤t
        · have he : iter 0 7 ((3) * (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) + (8) * (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) + (24) * (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) + (72) * (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 5≤t := by omega
        have hhi : t≤6 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop18x5 _ _ hu.le hz1 hz5 hz6 hz7 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop18x6 _ _ hu.le hz1 hz2 hz3 hz4 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz19 : ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (2) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (18) * (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (2) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (18) * (pd 0 (pd 1 (pd 2 (pd 3 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (((((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1)).times 3).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 2).step 0)).times 2)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 1).step 1).step 1)).times 3)).plus ((HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 3).step 2).step 1).step 0)).times 18))
    have hv := τ.collectWide g hh hu hx hn 8 3 3 (by decide) (μ:=μ)
      (fun i => widePlainDrop19x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤3
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop19x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((3) * (pd 1 (pd 1 (pd 2 (pd 2 H)))) + (2) * (pd 0 (pd 2 (pd 2 (pd 2 H)))) + (3) * (pd 1 (pd 1 (pd 1 (pd 3 H)))) + (18) * (pd 0 (pd 1 (pd 2 (pd 3 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0),ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 4≤t := by omega
        have hhi : t≤7 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop19x4 _ _ hu.le hz10 hz11 hz12 hz13 hz15 hz18 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop19x5 _ _ hu.le hz0 hz8 hz9 hz12 hz15 hz18 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop19x6 _ _ hu.le hz5 hz6 hz7 hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop19x7 _ _ hu.le hz2 hz3 hz4 hz6 (hp i).divides)
    have ht := τ.tight
    omega
  have hz20 : ((pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 1 (pd 2 (pd 2 H))))) 4 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=2) (((((HugeStep.start hu (by omega)).step 2).step 2).step 1).step 1))
    have hv := τ.collectWide g hh hu hx hn 9 4 2 (by decide) (μ:=μ)
      (fun i => widePlainDrop20x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤2
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop20x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 8≤t
        · have he : iter 0 8 ((pd 1 (pd 1 (pd 2 (pd 2 H))))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 3≤t := by omega
        have hhi : t≤7 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop20x3 _ _ hu.le hz13 hz14 hz15 hz16 hz18 hz19 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop20x4 _ _ hu.le hz11 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop20x5 _ _ hu.le hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop20x6 _ _ hu.le hz9 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop20x7 _ _ hu.le hz2 (hp i).divides)
    have ht := τ.tight
    omega
  have hz21 : ((pd 2 (pd 2 (pd 2 H))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 2 (pd 2 (pd 2 H)))) 3 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=1) ((((HugeStep.start hu (by omega)).step 2).step 2).step 2))
    have hv := τ.collectWide g hh hu hx hn 8 3 1 (by decide) (μ:=μ)
      (fun i => widePlainDrop21x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop21x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((pd 2 (pd 2 (pd 2 H)))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop21x2 _ _ hu.le hz17 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop21x3 _ _ hu.le hz17 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop21x4 _ _ hu.le hz14 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop21x5 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop21x6 _ _ hu.le hz12 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop21x7 _ _ hu.le hz5 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop21x8 _ _ hu.le hz3 (hp i).divides)
    have ht := τ.tight
    omega
  have hz22 : ((pd 1 (pd 2 (pd 3 H))))=0 := by
    by_contra hn
    have hx : QBase H ((pd 1 (pd 2 (pd 3 H)))) 3 := by
      simpa only [Nat.cast_ofNat,neg_mul] using (HugeStep.base (n:=1) ((((HugeStep.start hu (by omega)).step 3).step 2).step 1))
    have hv := τ.collectWide g hh hu hx hn 8 3 1 (by decide) (μ:=μ)
      (fun i => widePlainDrop22x0 _ _ hu.le (hp i).divides) (by
        intro i t ht
        by_cases hl : t≤1
        · exact dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_left hl _))
            (flat_jet_iter (full_box.mp hx.mem).2 (widePlainDrop22x0 _ _ hu.le (hp i).divides) t)
        by_cases hupp : 9≤t
        · have he : iter 0 9 ((pd 1 (pd 2 (pd 3 H)))) = 0 := by
            simp only [iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero,ElevenStep.stop ((((((((((((ElevenStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)]
          rw [after_zero he hupp,map_zero];exact dvd_zero _
        have hlo : 2≤t := by omega
        have hhi : t≤8 := by omega
        interval_cases t
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop22x2 _ _ hu.le hz16 hz17 hz18 hz19 hz20 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop22x3 _ _ hu.le hz16 hz17 hz18 hz19 hz20 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop22x4 _ _ hu.le hz13 hz14 hz15 hz16 hz18 hz19 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop22x5 _ _ hu.le hz10 hz11 hz12 hz13 hz15 hz18 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop22x6 _ _ hu.le hz0 hz8 hz9 hz12 hz15 hz18 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop22x7 _ _ hu.le hz7 (hp i).divides
        · simpa only [Nat.sub_sub,iter_more,iter_zero,map_add,map_neg,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,neg_zero] using widePlainDrop22x8 _ _ hu.le hz4 (hp i).divides)
    have ht := τ.tight
    omega
  exact ⟨fun i => widePlainDrop23x0 _ _ hu.le hz21 hz22 (hp i).divides,fun i => widePlainDrop24x0 _ _ hu.le hz19 hz21 hz22 (hp i).divides⟩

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
theorem Trace.fibrePlain (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hb : H.totalDegree ≤ 11) (hs : topSlope H ≤ 14)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    1580900 ≤ (∑ i, (8-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) ∨
    1635910 ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) := by
  by_contra! he
  obtain ⟨hx,hy⟩ := he
  obtain ⟨t,⟨M⟩⟩ := τ.fibreModel (n := 9) g hh hu ht (by decide) hb
  have h0 := τ.tight
  obtain ⟨ha,hb'⟩ := τ.widePlain g hh hu (by omega) hs hp hx hy
  have ca := M.credit (fibreNe hu ht) (fibrePeaks (a := 6) (p := 0) hu (by omega) hp ha)
  have cb := M.credit (fibreNe hu ht) (fibrePeaks (a := 7) (p := 1) hu (by omega) hp hb')
  have hr := M.totals.claim h0 ca cb checkPlain M.key
    (s := ⟨1572844,8,1626847,9⟩) (by simp [ratesPlain])
  change 1572844+8*D.natDegree ≤ (∑ i, (8-μ i)) + altitude (131071+D.natDegree) H ∨
    1626847+9*D.natDegree ≤ (∑ i, (9-μ i)) + altitude (131071+D.natDegree) H at hr
  omega
end Aster71.Swell
end
end
