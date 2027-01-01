import ProximityPrize.SubmissionLower.Grid01
set_option Elab.async false
set_option linter.all false
namespace Aster71.Swell
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
/-- The two coordinates of successive nodes use fixed-width unsigned increments.
The certificates check the unpacked list with the original page predicate. -/
def unpackNodes(start base width levelWidth:ℕ):
  ℕ→ℕ→ℕ→ℕ→ List Node→ List Node
 | 0,_,_,_,tail=>tail
 | n+1,x,y,z,tail=>
  ⟨x,y⟩ :: unpackNodes start base width levelWidth n
   (x+start+Nat.land z ((1 <<< width)-1))
   (y+base+Nat.land (Nat.shiftRight z width) ((1 <<< levelWidth)-1))
   (Nat.shiftRight z (width+levelWidth)) tail
end
end Aster71.Swell
