import ProximityPrize.SubmissionLower.Extend7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049.Appendix
open Koala7000.Anchor25QCert
noncomputable section
def edge : ℕ → ℕ → ℕ → ℕ
  | 1, 2, 1 => 3516
  | 2, 2, 1 => 3000
  | 3, 2, 1 => 2600
  | 4, 2, 1 => 2200
  | 5, 2, 1 => 2340
  | 6, 2, 1 => 2150
  | 7, 2, 1 => 1760
  | 8, 2, 1 => 2340
  | 5, 3, 1 => 2900
  | 6, 3, 1 => 2900
  | 7, 3, 1 => 2150
  | 8, 3, 1 => 2030
  | 9, 3, 1 => 2340
  | 10, 3, 1 => 2600
  | 11, 3, 1 => 2600
  | 9, 4, 1 => 3100
  | 10, 4, 1 => 3100
  | 11, 4, 1 => 2750
  | 12, 4, 1 => 2750
  | 13, 4, 1 => 3280
  | 9, 4, 2 => 3000
  | 10, 4, 2 => 3200
  | 11, 4, 2 => 2750
  | 12, 4, 2 => 2750
  | 13, 4, 2 => 3280
  | _, _, _ => 0


def through (d r h : ℕ) : ℕ :=
  if 12 < d ∨ 4 < r then 2900 else if 3 < r ∨ 1 < h then 2340 else if 9 < d then 2030 else 1480

def Early : Prop := ∀ d r h : ℕ, tiny d r h → 1 ≤ h → 2*h ≤ r → r-h ≤ d →
  Stamp (through d r h) d r h firstCeil
def Later : Prop := ∀ d r h : ℕ, difficult d r h → 1 ≤ h →
  r-h ≤ d → Stamp (edge d r h) d r h finalCeil

end
end Koala7049.Appendix
