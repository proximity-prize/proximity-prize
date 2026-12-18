import ProximityPrize.SubmissionLower.Anchor25QCertTypes

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

/-- Process the top `count` layers of the difference arrays before checking the rest.
Factoring the largest rank tables this way bounds peak kernel memory. -/
def upperLayers (w u cut : Nat) : Nat → BTree Int → BTree Int → BTree Int × BTree Int
  | 0, a, b => (a, b)
  | n + 1, a, b =>
    let ab := buildWUTables.loopA w u (cut + n) (cut + n + 1) a b
    upperLayers w u cut n ab.1 ab.2

theorem loopQ_split (w u cut count : Nat) (a b : BTree Int) :
    buildWUTables.loopQ w u (cut + count) a b =
      let ab := upperLayers w u cut count a b
      buildWUTables.loopQ w u cut ab.1 ab.2 := by
  induction count generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, buildWUTables.loopQ, upperLayers]
    exact ih _ _


end Koala7000.Anchor25QCert
