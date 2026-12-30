import ProximityPrize.SubmissionLower.QuinticRows
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Motion Finset

/-- The candidate cut positions and the two rates at each cut. -/
structure Sequence72 extends Rows where
  a : ℕ → ℕ
  T : ℕ → ℕ

namespace Sequence72
def checked (r : Sequence72) (i : Bin) (C : DualRate) : Bool :=
  r.toRows.check 215000 i.stop fun j => C.check 100000000 (r.w j) (r.a j) (r.T j)

def packed (last W «Z» A T : ℕ) : Sequence72 :=
  ⟨⟨last, entry 54 W, fun j => if j = 0 then 215000 else entry 23 «Z» (j-1)⟩,
    entry 26 A, entry 26 T⟩
end Sequence72

structure Docket where
  parcel : WindowRows
  jet : Sequence72
  front : Sequence72

namespace Docket
def get (d : Docket) (s : ℕ) := if s=0 then d.jet else d.front
def needed (k : ℕ) (i : Bin) (s : ℕ) :=
  !(WindowRows.serves k i s) && (fees k i).lots.any fun a => a.slot == s
def ok {E : ℚ} (d : Docket) (k M : ℕ) (i : Bin) (D : Interval.Terms E) :=
  d.parcel.clock i M &&
  (if needed k i 0 then d.jet.checked i D.gl else true) &&
  (if needed k i 1 then d.front.checked i D.hl else true) &&
  (fees k i).lots.all fun a => if WindowRows.serves k i a.slot then true else a.affords (d.get a.slot).toRows

variable {E : ℚ} {D : Interval.Terms E} {k M : ℕ} {i : Bin}
theorem push {y : Bin → Docket} {l : List Bin} (head : (y i).ok k M i D = true)
    (tail : ∀ a ∈ l, (y a).ok k M a D = true) : ∀ a ∈ i::l, (y a).ok k M a D = true := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact head
  exact tail a ha
end Docket
end Iris71.Certificate.Corridor.Auction
end
