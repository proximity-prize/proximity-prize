import ProximityPrize.SubmissionLower.P16BevelBank

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
namespace Pine71.Tests

/-- Each packed interval gives its left boundary, selector pair and precision.
The right boundary is either the left one or the upper grid point. -/
def decodeWindow (lo hi x : ℕ) : Window :=
  let l := Nat.mod x 16384
  ⟨lo,hi,l,if Nat.ble 16384 (Nat.mod x 32768) then l else Nat.mul (Nat.sub hi 1) 40,
    Nat.mod (Nat.shiftRight x 32) 1099511627776,
    Nat.mod (Nat.shiftRight x 15) 2048,Nat.mod (Nat.shiftRight x 26) 64⟩

def decodeIntervals (hi : ℕ) : ℕ → ℕ → ℕ → List Window
  | 0, _, _ => []
  | 1, lo, x => [decodeWindow lo hi x]
  | n+2, lo, x =>
    let b := Nat.mod (Nat.shiftRight x 72) 256
    decodeWindow lo b x :: decodeIntervals hi (n+1) (Nat.add b 1) (Nat.shiftRight x 80)

def decodeWindows (hi : ℕ) (rows : List ℕ) : List (List Window) :=
  rows.map fun x =>
    if Nat.ble x 255 then [⟨x,hi,0,0,1,0,0⟩]
    else decodeIntervals hi (Nat.mod (Nat.shiftRight x 8) 32) (Nat.mod x 256) (Nat.shiftRight x 13)
end Pine71.Tests

namespace Pine71.Tests
-- Keep the same Window reader as the smaller tables. Successive intervals
-- cover adjacent points. The 9-bit endpoint here also covers columns 256–270.
private def readWideRow (hi : Nat) : Nat → Nat → Nat → List Window
  | 0, lo, _ => [⟨lo,hi,0,0,1,0,0⟩]
  | 1, lo, x => [decodeWindow lo hi x]
  | n+2, lo, x =>
    let b := Nat.mod (Nat.shiftRight x 72) 512
    decodeWindow lo b x :: readWideRow hi (n+1) (Nat.add b 1) (Nat.shiftRight x 81)

def wideRows (hi : Nat) : Nat → Nat → List (List Window)
  | 0, _ => []
  | n+1, x =>
    let m := Nat.mod (Nat.shiftRight x 6) 8
    let y := Nat.shiftRight x 9
    readWideRow hi m (Nat.mod x 64) y ::
      wideRows hi n (Nat.shiftRight y (Nat.sub (Nat.mul m 81) 9))
end Pine71.Tests
