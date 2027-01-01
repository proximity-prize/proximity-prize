import ProximityPrize.SubmissionLower.OrdinaryJetBase
import ProximityPrize.SubmissionLower.OrdinaryJetHigh
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nnd9(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,28⟩,⟨⟨7,0,0,1⟩,3,-16⟩,⟨⟨8,0,0,0⟩,6,3⟩] 8 7 ⟨⟨1,7,0,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnd6(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=336) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,-154⟩,⟨⟨7,0,0,1⟩,3,40⟩,⟨⟨8,0,0,0⟩,6,6⟩,⟨⟨2,6,0,0⟩,0,14⟩,⟨⟨6,1,0,1⟩,2,252⟩,⟨⟨3,5,0,0⟩,1,-56⟩,⟨⟨7,1,0,0⟩,5,-88⟩,⟨⟨4,3,0,1⟩,0,140⟩,⟨⟨5,2,0,1⟩,1,-336⟩,⟨⟨4,4,0,0⟩,2,35⟩,⟨⟨6,2,0,0⟩,4,70⟩] 336 7 ⟨⟨2,5,1,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnd3(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=1120) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,112⟩,⟨⟨8,0,0,0⟩,6,-6⟩,⟨⟨2,6,0,0⟩,0,-28⟩,⟨⟨6,1,0,1⟩,2,-280⟩,⟨⟨3,5,0,0⟩,1,112⟩,⟨⟨7,1,0,0⟩,5,48⟩,⟨⟨4,3,0,1⟩,0,-140⟩,⟨⟨5,2,0,1⟩,1,336⟩,⟨⟨4,4,0,0⟩,2,-105⟩] 1120 7 ⟨⟨3,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnd2(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=1680) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,126⟩,⟨⟨7,0,0,1⟩,3,-56⟩,⟨⟨8,0,0,0⟩,6,2⟩,⟨⟨2,6,0,0⟩,0,14⟩,⟨⟨6,0,1,1⟩,1,-224⟩,⟨⟨5,0,3,0⟩,0,56⟩,⟨⟨6,1,0,1⟩,2,84⟩,⟨⟨7,0,1,0⟩,4,80⟩,⟨⟨3,5,0,0⟩,1,-56⟩,⟨⟨7,1,0,0⟩,5,-40⟩,⟨⟨4,3,0,1⟩,0,140⟩,⟨⟨5,2,0,1⟩,1,-336⟩,⟨⟨4,4,0,0⟩,2,35⟩,⟨⟨6,2,0,0⟩,4,70⟩,⟨⟨5,1,1,1⟩,0,336⟩,⟨⟨5,1,2,0⟩,1,-168⟩] 1680 7 ⟨⟨3,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnd0(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=4480) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,-154⟩,⟨⟨8,0,0,0⟩,6,12⟩,⟨⟨2,6,0,0⟩,0,70⟩,⟨⟨6,1,0,1⟩,2,420⟩,⟨⟨3,5,0,0⟩,1,-224⟩,⟨⟨7,1,0,0⟩,5,-96⟩,⟨⟨4,3,0,1⟩,0,420⟩,⟨⟨5,2,0,1⟩,1,-672⟩,⟨⟨4,4,0,0⟩,2,105⟩,⟨⟨6,2,0,0⟩,4,70⟩] 4480 7 ⟨⟨4,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc9(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=2520) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨4,3,0,1⟩,0,-490⟩,⟨⟨3,4,1,0⟩,0,-140⟩,⟨⟨2,6,0,0⟩,0,14⟩,⟨⟨6,0,1,1⟩,1,14⟩,⟨⟨5,2,0,1⟩,1,1134⟩,⟨⟨4,3,1,0⟩,1,490⟩,⟨⟨3,5,0,0⟩,1,-112⟩,⟨⟨6,1,0,1⟩,2,-826⟩,⟨⟨5,2,1,0⟩,2,-630⟩,⟨⟨4,4,0,0⟩,2,630⟩,⟨⟨7,0,0,1⟩,3,184⟩,⟨⟨6,1,1,0⟩,3,350⟩,⟨⟨5,3,0,0⟩,3,-1120⟩,⟨⟨7,0,1,0⟩,4,-80⟩,⟨⟨6,2,0,0⟩,4,770⟩,⟨⟨7,1,0,0⟩,5,-192⟩,⟨⟨8,0,0,0⟩,6,11⟩] 2520 7 ⟨⟨4,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc7(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=40320) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,518⟩,⟨⟨7,0,0,1⟩,3,160⟩,⟨⟨8,0,0,0⟩,6,-32⟩,⟨⟨2,6,0,0⟩,0,-154⟩,⟨⟨6,0,1,1⟩,1,-224⟩,⟨⟨5,0,3,0⟩,0,616⟩,⟨⟨6,1,0,1⟩,2,-1820⟩,⟨⟨7,0,1,0⟩,4,-200⟩,⟨⟨3,5,0,0⟩,1,728⟩,⟨⟨7,1,0,0⟩,5,296⟩,⟨⟨4,3,0,1⟩,0,-1820⟩,⟨⟨5,2,0,1⟩,1,2688⟩,⟨⟨4,4,0,0⟩,2,-595⟩,⟨⟨6,2,0,0⟩,4,-490⟩,⟨⟨5,1,1,1⟩,0,336⟩,⟨⟨6,1,1,0⟩,3,1120⟩,⟨⟨3,4,1,0⟩,0,-280⟩,⟨⟨5,1,2,0⟩,1,-1848⟩,⟨⟨4,3,1,0⟩,1,1120⟩] 40320 7 ⟨⟨5,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc6(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=6048) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨6,0,0,2⟩,0,98⟩,⟨⟨7,0,0,1⟩,3,16⟩,⟨⟨8,0,0,0⟩,6,3⟩,⟨⟨2,6,0,0⟩,0,14⟩,⟨⟨6,0,1,1⟩,1,-336⟩,⟨⟨6,1,0,1⟩,2,84⟩,⟨⟨3,5,0,0⟩,1,-56⟩,⟨⟨6,0,2,0⟩,2,168⟩,⟨⟨7,1,0,0⟩,5,-40⟩,⟨⟨4,3,0,1⟩,0,140⟩,⟨⟨5,2,0,1⟩,1,-336⟩,⟨⟨4,4,0,0⟩,2,35⟩,⟨⟨6,2,0,0⟩,4,70⟩,⟨⟨5,1,1,1⟩,0,336⟩,⟨⟨5,1,2,0⟩,1,-168⟩] 6048 7 ⟨⟨5,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nnf1(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 2 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=72) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,1,0,2⟩,0,3⟩,⟨⟨0,0,3,0⟩,1,1⟩,⟨⟨0,1,2,0⟩,2,-3⟩,⟨⟨0,2,0,1⟩,2,-3⟩,⟨⟨0,2,1,0⟩,3,3⟩] 72 3 ⟨⟨0,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnf0(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 1 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨1,0,0,2⟩,1,3⟩,⟨⟨0,0,2,1⟩,0,3⟩,⟨⟨0,0,3,0⟩,1,-2⟩,⟨⟨1,0,1,1⟩,2,-6⟩,⟨⟨1,0,2,0⟩,3,3⟩] 108 3 ⟨⟨0,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne9(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 1 (pd 2 (pd 2 (pd 2 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=32) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨2,0,0,2⟩,1,-6⟩,⟨⟨1,1,0,2⟩,0,-12⟩,⟨⟨0,3,0,1⟩,1,-8⟩,⟨⟨0,4,0,0⟩,3,3⟩,⟨⟨1,0,2,1⟩,0,-12⟩,⟨⟨0,2,1,1⟩,0,12⟩,⟨⟨1,0,3,0⟩,1,8⟩,⟨⟨2,0,1,1⟩,2,12⟩,⟨⟨1,2,0,1⟩,2,12⟩,⟨⟨0,2,2,0⟩,1,-6⟩,⟨⟨2,0,2,0⟩,3,-6⟩,⟨⟨1,3,0,0⟩,4,-4⟩] 32 4 ⟨⟨0,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne8(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 1 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=72) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨2,0,0,2⟩,1,-6⟩,⟨⟨1,1,0,2⟩,0,-12⟩,⟨⟨0,3,0,1⟩,1,-2⟩,⟨⟨0,4,0,0⟩,3,-1⟩,⟨⟨0,1,3,0⟩,0,4⟩,⟨⟨1,0,2,1⟩,0,-12⟩,⟨⟨0,2,1,1⟩,0,6⟩,⟨⟨1,0,3,0⟩,1,4⟩,⟨⟨2,0,1,1⟩,2,6⟩,⟨⟨2,1,0,1⟩,3,6⟩,⟨⟨0,2,2,0⟩,1,-12⟩,⟨⟨0,3,1,0⟩,2,6⟩,⟨⟨1,1,1,1⟩,1,12⟩,⟨⟨2,1,1,0⟩,4,-6⟩] 72 4 ⟨⟨0,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne3(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (pd 2 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=72) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨1,1,0,2⟩,0,3⟩,⟨⟨1,0,3,0⟩,1,1⟩,⟨⟨1,1,2,0⟩,2,-3⟩,⟨⟨1,2,0,1⟩,2,-3⟩,⟨⟨1,2,1,0⟩,3,3⟩] 72 4 ⟨⟨1,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne2(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (pd 1 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨2,0,0,2⟩,1,3⟩,⟨⟨1,0,2,1⟩,0,3⟩,⟨⟨1,0,3,0⟩,1,-2⟩,⟨⟨2,0,1,1⟩,2,-6⟩,⟨⟨2,0,2,0⟩,3,3⟩] 108 4 ⟨⟨1,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne7(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=40) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,4,0,1⟩,0,5⟩,⟨⟨3,0,0,2⟩,1,10⟩,⟨⟨1,3,0,1⟩,1,-20⟩,⟨⟨2,2,0,1⟩,2,30⟩,⟨⟨0,5,0,0⟩,2,-4⟩,⟨⟨3,1,0,1⟩,3,-20⟩,⟨⟨1,4,0,0⟩,3,15⟩,⟨⟨2,3,0,0⟩,4,-20⟩,⟨⟨3,2,0,0⟩,5,10⟩] 40 5 ⟨⟨0,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne6(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,4,0,1⟩,0,-1⟩,⟨⟨1,3,0,1⟩,1,4⟩,⟨⟨0,4,1,0⟩,1,1⟩,⟨⟨2,2,0,1⟩,2,-6⟩,⟨⟨1,3,1,0⟩,2,-4⟩,⟨⟨3,1,0,1⟩,3,4⟩,⟨⟨2,2,1,0⟩,3,6⟩,⟨⟨4,0,0,1⟩,4,-1⟩,⟨⟨3,1,1,0⟩,4,-4⟩,⟨⟨4,0,1,0⟩,5,1⟩] 6 5 ⟨⟨0,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne5(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=4) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨4,0,0,2⟩,1,-10⟩,⟨⟨5,0,0,1⟩,4,2⟩,⟨⟨3,1,0,2⟩,0,10⟩,⟨⟨1,4,0,1⟩,0,-5⟩,⟨⟨1,5,0,0⟩,2,3⟩,⟨⟨4,1,0,1⟩,3,10⟩,⟨⟨2,3,0,1⟩,1,20⟩,⟨⟨2,4,0,0⟩,3,-10⟩,⟨⟨3,2,0,1⟩,2,-30⟩,⟨⟨5,1,0,0⟩,6,-2⟩,⟨⟨3,3,0,0⟩,4,10⟩] 4 6 ⟨⟨0,5,1,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne1(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,6,0,0⟩,1,-2⟩,⟨⟨3,1,0,2⟩,0,60⟩,⟨⟨1,4,0,1⟩,0,-15⟩,⟨⟨1,5,0,0⟩,2,18⟩,⟨⟨2,3,0,1⟩,1,60⟩,⟨⟨2,4,0,0⟩,3,-45⟩,⟨⟨3,2,0,1⟩,2,-90⟩,⟨⟨3,3,0,0⟩,4,40⟩] 120 6 ⟨⟨1,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne0(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨1,4,0,1⟩,0,-1⟩,⟨⟨2,3,0,1⟩,1,4⟩,⟨⟨1,4,1,0⟩,1,1⟩,⟨⟨3,2,0,1⟩,2,-6⟩,⟨⟨2,3,1,0⟩,2,-4⟩,⟨⟨4,1,0,1⟩,3,4⟩,⟨⟨3,2,1,0⟩,3,6⟩,⟨⟨5,0,0,1⟩,4,-1⟩,⟨⟨4,1,1,0⟩,4,-4⟩,⟨⟨5,0,1,0⟩,5,1⟩] 6 6 ⟨⟨1,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnd8(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=160) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨3,1,0,2⟩,0,-30⟩,⟨⟨1,4,0,1⟩,0,-5⟩,⟨⟨1,5,0,0⟩,2,3⟩,⟨⟨3,2,0,1⟩,2,30⟩,⟨⟨3,3,0,0⟩,4,-10⟩] 160 6 ⟨⟨2,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnd7(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=1440) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,6,0,0⟩,1,24⟩,⟨⟨4,0,0,2⟩,1,30⟩,⟨⟨5,0,0,1⟩,4,-30⟩,⟨⟨0,5,1,0⟩,0,-36⟩,⟨⟨3,1,0,2⟩,0,270⟩,⟨⟨1,4,0,1⟩,0,5⟩,⟨⟨1,5,0,0⟩,2,-12⟩,⟨⟨3,0,2,1⟩,0,-90⟩,⟨⟨3,0,3,0⟩,1,140⟩,⟨⟨4,0,1,1⟩,2,90⟩,⟨⟨2,3,0,1⟩,1,100⟩,⟨⟨2,4,0,0⟩,3,-50⟩,⟨⟨5,0,1,0⟩,5,30⟩,⟨⟨3,2,0,1⟩,2,-330⟩,⟨⟨4,0,2,0⟩,3,-120⟩,⟨⟨1,4,1,0⟩,1,-30⟩,⟨⟨2,1,3,0⟩,0,-100⟩,⟨⟨3,3,0,0⟩,4,110⟩,⟨⟨1,3,2,0⟩,0,90⟩,⟨⟨3,1,1,1⟩,1,60⟩] 1440 6 ⟨⟨2,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnd5(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=2880) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨0,6,0,0⟩,1,-8⟩,⟨⟨4,0,0,2⟩,1,-90⟩,⟨⟨5,0,0,1⟩,4,18⟩,⟨⟨0,5,1,0⟩,0,12⟩,⟨⟨3,1,0,2⟩,0,-90⟩,⟨⟨1,4,0,1⟩,0,-15⟩,⟨⟨1,5,0,0⟩,2,-18⟩,⟨⟨3,0,2,1⟩,0,-30⟩,⟨⟨3,0,3,0⟩,1,-20⟩,⟨⟨4,0,1,1⟩,2,90⟩,⟨⟨2,3,0,1⟩,1,-60⟩,⟨⟨2,4,0,0⟩,3,30⟩,⟨⟨5,0,1,0⟩,5,-18⟩,⟨⟨3,2,0,1⟩,2,150⟩,⟨⟨1,4,1,0⟩,1,90⟩,⟨⟨2,1,3,0⟩,0,60⟩,⟨⟨3,3,0,0⟩,4,-50⟩,⟨⟨1,3,2,0⟩,0,-90⟩,⟨⟨3,1,1,1⟩,1,-60⟩] 2880 6 ⟨⟨3,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnd4(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨4,0,0,2⟩,1,3⟩,⟨⟨3,0,2,1⟩,0,3⟩,⟨⟨3,0,3,0⟩,1,-2⟩,⟨⟨4,0,1,1⟩,2,-6⟩,⟨⟨4,0,2,0⟩,3,3⟩] 108 6 ⟨⟨3,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nne4(hi:Raw.index H≤7)
  (h6:∀(a b c d:ℕ),a+b+c+d=6→ b+2*c+3*d=7 →
   iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have h0001222:(pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H))))))=0:=h6 2 1 3 0 Dp Dp
 have h0111112:(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=h6 0 5 1 0 Dp Dp
 have h0011122:(pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0:=h6 1 3 2 0 Dp Dp
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨2,1,3,0⟩,⟨0,5,1,0⟩,⟨1,3,2,0⟩] ⟨h0001222,h0111112,h0011122,True.intro⟩
  [⟨⟨5,0,0,2⟩,0,-63⟩,⟨⟨6,0,0,1⟩,3,-7⟩,⟨⟨1,6,0,0⟩,0,14⟩,⟨⟨7,0,0,0⟩,6,6⟩,⟨⟨2,5,0,0⟩,1,-63⟩,⟨⟨5,1,0,1⟩,2,189⟩,⟨⟨6,1,0,0⟩,5,-35⟩,⟨⟨3,3,0,1⟩,0,70⟩,⟨⟨4,2,0,1⟩,1,-210⟩,⟨⟨3,4,0,0⟩,2,70⟩] 6 6 ⟨⟨0,7,0,0⟩,[]⟩
  [] True.intro (by decide+kernel)
end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace SevenTen
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
open LineEight
theorem tenDrop(hi:Raw.index H≤7)(hx:ord x=7)
  (hn:x.degree≤12)(ht:x.degree%2=0∨x 0=0)
  (h6:x.degree=7→ ∀(a b c d:ℕ),a+b+c+d=6→ b+2*c+3*d=7 →
   iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0)
  (h:z^m∣T H):
  z^(min m 10-(10-max (10-x.degree) ((15-x.degree)/2)))∣T (cut x H):=by
 rw[ord_eq] at hx
 rw[deg_eq] at hn ht h6 ⊢
 unfold cut
 have cases:(x 1=0∧x 2=2∧x 3=1) ∨
   (x 1=1∧x 2=0∧x 3=2) ∨
   (x 1=1∧x 2=3∧x 3=0) ∨
   (x 1=2∧x 2=1∧x 3=1) ∨
   (x 1=3∧x 2=2∧x 3=0) ∨
   (x 1=4∧x 2=0∧x 3=1) ∨
   (x 1=5∧x 2=1∧x 3=0) ∨
   (x 1=7∧x 2=0∧x 3=0):=by
  have table:∀(a:Fin 8)(b:Fin 4)(c:Fin 3),a.val+2*b.val+3*c.val=7 →
   (a.val=0∧b.val=2∧c.val=1) ∨
   (a.val=1∧b.val=0∧c.val=2) ∨
   (a.val=1∧b.val=3∧c.val=0) ∨
   (a.val=2∧b.val=1∧c.val=1) ∨
   (a.val=3∧b.val=2∧c.val=0) ∨
   (a.val=4∧b.val=0∧c.val=1) ∨
   (a.val=5∧b.val=1∧c.val=0) ∨
   (a.val=7∧b.val=0∧c.val=0):=by decide+kernel
  exact table ⟨x 1,by omega⟩ ⟨x 2,by omega⟩ ⟨x 3,by omega⟩ hx
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5∨x 0=7∨x 0=9:=by omega
   rcases hu with hu|hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nnf1 α β hi h
   · exact nne3 α β hi h
   · exact nnd5 α β hi h
   · exact nnc7 α β hi h
   · exact nnb9 α β hi h
   · exact nnb3 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5∨x 0=7∨x 0=9:=by omega
   rcases hu with hu|hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nnf0 α β hi h
   · exact nne2 α β hi h
   · exact nnd4 α β hi h
   · exact nnc6 α β hi h
   · exact nnb8 α β hi h
   · exact nnb2 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=2∨x 0=4∨x 0=6∨x 0=8:=by omega
   rcases hu with hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne9 α β hi h
   · exact nnd8 α β hi h
   · exact nnd0 α β hi h
   · exact nnc2 α β hi h
   · exact nnb5 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=2∨x 0=4∨x 0=6∨x 0=8:=by omega
   rcases hu with hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne8 α β hi h
   · exact nnd7 α β hi h
   · exact nnc9 α β hi h
   · exact nnc1 α β hi h
   · exact nnb4 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5∨x 0=7:=by omega
   rcases hu with hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne7 α β hi h
   · exact nne1 α β hi h
   · exact nnd3 α β hi h
   · exact nnc5 α β hi h
   · exact nnb7 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5∨x 0=7:=by omega
   rcases hu with hu|hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne6 α β hi h
   · exact nne0 α β hi h
   · exact nnd2 α β hi h
   · exact nnc4 α β hi h
   · exact nnb6 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=2∨x 0=4∨x 0=6:=by omega
   rcases hu with hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne5 α β hi h
   · exact nnd6 α β hi h
   · exact nnc8 α β hi h
   · exact nnc0 α β hi h
 · rw[a,b,c] at hn ht h6 ⊢
   have hu:x 0=0∨x 0=1∨x 0=3∨x 0=5:=by omega
   rcases hu with hu|hu|hu|hu<;>rw[hu] at h6 ⊢
   · exact nne4 α β hi (h6 (by decide)) h
   · exact nnd9 α β hi h
   · exact nnd1 α β hi h
   · exact nnc3 α β hi h
theorem cut_affine7(hu:ord x=7)(hm:∀y∈H.support,ord y=7→y.degree≤x.degree+1)
  (hi:Raw.index H=7):topSlope (cut x H)≤1:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤7:=(Finset.le_sup (f:=ord) h).trans hi.le
 have he:ord (y+x)=7:=by
  rw[ord_eq] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[ord_eq] at he hu
 simp only[Finsupp.add_apply] at he
 rw[map_add Finsupp.degree,deg_eq] at hd
 rw[slope_eq,deg_eq]
 omega
end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}
open Contact.Triple.LineEight
theorem flat_jet_iter7{F:Form k}{α β:k}(hr:Raw.index F≤0)
  (h:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-j)∣tube α β (iter 0 j F):=by
 induction j generalizing F m with
 | zero=>simpa only[iter_zero,Nat.sub_zero] using h
 | succ j ih=>
  have step:=partial_local 0 h
  rw[jet0,gone (i:=1) (lt_of_le_of_lt hr (by decide)),map_zero,add_zero] at step
  have hh:=ih (index_lo 0 hr) (cancel_line step)
  rw[Nat.sub_sub,Nat.add_comm 1] at hh
  rw[iter_next]
  exact hh
theorem beyond7{α β:k}(hs:topSlope F≤1)
  (hx:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-1)∣tube α β (iter 0 j F):=by
 obtain⟨hr,hb⟩:=linear_shape hs
 by_cases hj:j≤1
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter7 hr hx j)
 have hn:iter 0 j F=0:=by
  by_contra hh
  obtain⟨x,hx⟩:=support_nonempty.mpr hh
  have hd:=(le_totalDegree (step_mem 0 j hx)).trans hb
  change (x+Finsupp.single (0:Fin 4) j).degree≤1 at hd
  rw[map_add Finsupp.degree] at hd
  simp only[Finsupp.degree_single] at hd
  omega
 rw[hn,map_zero]
 exact dvd_zero _
structure QBase7(H F:Form k) (n:ℕ):Prop where
 mem:F∈box k 10 0 0
 cost:∀(P:Polynomial k) d,P.natDegree≤d→eval (state P) F≠0 →
   (eval (state P) F).natDegree+n*d≤altitude d H
theorem affineCost7{x:Shape}(hn:cut x H≠0)(hs:topSlope (cut x H)≤1):
  QBase7 H (cut x H) x.degree:=by
 obtain⟨hi,hb⟩:=linear_shape hs
 refine⟨full_box.mpr ⟨hb.trans (by decide),hi⟩,?_⟩
 intro P d hp _
 exact(Nat.add_le_add_right (read_degree hp _) _).trans (cut_cost hn d)
theorem Trace.collectWide7(τ:Trace ρ fam D S)(g:Nonempty (Concrete k fam jets))
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=7)
  (hbase:QBase7 H F b)(hn:F≠0)(M κ n:ℕ)(hn₁:n≤M-κ)
  (drop:∀i,lineX (grid ρ i)^(min (μ i) M-κ)∣tube (grid ρ i) (word ρ fam i) F)
  (extra:∀i, ∀j≤10,lineX (grid ρ i)^(min (μ i) M-κ-n)∣tube (grid ρ i) (word ρ fam i) (iter 0 j F)):
  (M-κ)*178295+(M-κ-n)*83849+b*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hdn,hw⟩:=full_box.mp hbase.mem
 have hb:F.totalDegree ≤251:=by omega
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 let val:=fun i=>min (μ i) M-κ
 let v:=fun i=>if i∈J then val i else val i-n
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>exact read_order (hs i hi) (drop i)
  have hdiv:lineX (grid ρ i)^(val i-n)∣F:=by
   refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
   intro j hj
   exact extra i j hj
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans (Nat.le_refl _)
 have hsum:(M-κ)*178295+(M-κ-n)*83849≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178295:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178295+(M-κ-n)*83849=(M-κ-n)*262144+min (M-κ) n*178295 by omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _
open Contact.Triple.SevenTen
end Aster71.Swell
end
end
