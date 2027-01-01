import ProximityPrize.SubmissionLower.OrdinaryJetBase
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
theorem nnd1(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=60) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-5⟩,⟨⟨10,0,0,0⟩,5,2⟩] 60 8 ⟨⟨3,7,0,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc8(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=1260) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨8,1,0,1⟩,1,45⟩,⟨⟨9,0,0,1⟩,2,-5⟩,⟨⟨9,1,0,0⟩,4,-25⟩,⟨⟨10,0,0,0⟩,5,6⟩] 1260 8 ⟨⟨4,5,1,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc5(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=5040) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-5⟩,⟨⟨10,0,0,0⟩,5,18⟩,⟨⟨8,1,0,1⟩,1,90⟩,⟨⟨9,1,0,0⟩,4,-100⟩,⟨⟨7,2,0,1⟩,0,-180⟩,⟨⟨8,2,0,0⟩,3,135⟩] 5040 8 ⟨⟨5,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc4(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=1260) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨8,0,1,1⟩,0,-15⟩,⟨⟨9,0,1,0⟩,3,10⟩,⟨⟨10,0,0,0⟩,5,-2⟩] 1260 8 ⟨⟨5,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc2(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=20160) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,440⟩,⟨⟨10,0,0,0⟩,5,-171⟩,⟨⟨8,1,0,1⟩,1,-1890⟩,⟨⟨9,1,0,0⟩,4,550⟩,⟨⟨7,2,0,1⟩,0,1800⟩,⟨⟨5,5,0,0⟩,0,252⟩,⟨⟨8,2,0,0⟩,3,-225⟩,⟨⟨6,4,0,0⟩,1,-630⟩] 20160 8 ⟨⟨6,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc1(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=30240) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-620⟩,⟨⟨10,0,0,0⟩,5,-99⟩,⟨⟨8,0,1,1⟩,0,270⟩,⟨⟨9,0,1,0⟩,3,650⟩,⟨⟨8,1,0,1⟩,1,1350⟩,⟨⟨9,1,0,0⟩,4,600⟩,⟨⟨7,2,0,1⟩,0,-720⟩,⟨⟨8,2,0,0⟩,3,-675⟩,⟨⟨6,4,0,0⟩,1,210⟩,⟨⟨8,1,1,0⟩,2,-2520⟩,⟨⟨7,2,1,0⟩,1,2520⟩,⟨⟨6,3,1,0⟩,0,-840⟩] 30240 8 ⟨⟨6,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnb9(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=8640) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,350⟩,⟨⟨10,0,0,0⟩,5,123⟩,⟨⟨8,0,1,1⟩,0,-90⟩,⟨⟨9,0,1,0⟩,3,-500⟩,⟨⟨8,1,0,1⟩,1,-720⟩,⟨⟨9,1,0,0⟩,4,-600⟩,⟨⟨7,2,0,1⟩,0,360⟩,⟨⟨8,2,0,0⟩,3,675⟩,⟨⟨6,4,0,0⟩,1,-210⟩,⟨⟨8,1,1,0⟩,2,1890⟩,⟨⟨7,2,1,0⟩,1,-2160⟩,⟨⟨6,3,1,0⟩,0,840⟩] 8640 8 ⟨⟨7,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnb8(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=12960) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,0,0,1⟩,2,-310⟩,⟨⟨10,0,0,0⟩,5,-87⟩,⟨⟨8,0,1,1⟩,0,-180⟩,⟨⟨9,0,1,0⟩,3,350⟩,⟨⟨8,1,0,1⟩,1,1080⟩,⟨⟨9,1,0,0⟩,4,500⟩,⟨⟨8,0,2,0⟩,1,360⟩,⟨⟨7,2,0,1⟩,0,-720⟩,⟨⟨8,2,0,0⟩,3,-675⟩,⟨⟨6,4,0,0⟩,1,210⟩,⟨⟨8,1,1,0⟩,2,-1890⟩,⟨⟨7,1,2,0⟩,0,-360⟩,⟨⟨7,2,1,0⟩,1,2520⟩,⟨⟨6,3,1,0⟩,0,-840⟩] 12960 8 ⟨⟨7,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc3(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=792) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨12,0,0,0⟩,4,1⟩] 792 9 ⟨⟨5,7,0,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnc0(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=11088) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨11,1,0,0⟩,3,-12⟩,⟨⟨12,0,0,0⟩,4,5⟩] 11088 9 ⟨⟨6,5,1,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnb7(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=15840) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨10,2,0,0⟩,2,33⟩,⟨⟨11,1,0,0⟩,3,-36⟩,⟨⟨12,0,0,0⟩,4,10⟩] 15840 9 ⟨⟨7,3,2,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnb6(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=23760) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨11,0,1,0⟩,2,12⟩,⟨⟨12,0,0,0⟩,4,-5⟩] 23760 9 ⟨⟨7,4,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnb5(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=15840) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,3,0,0⟩,1,-220⟩,⟨⟨10,2,0,0⟩,2,462⟩,⟨⟨11,1,0,0⟩,3,-324⟩,⟨⟨12,0,0,0⟩,4,75⟩] 15840 9 ⟨⟨8,1,3,0⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnb4(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=23760) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨10,1,1,0⟩,1,-44⟩,⟨⟨11,0,1,0⟩,2,28⟩,⟨⟨11,1,0,0⟩,3,24⟩,⟨⟨12,0,0,0⟩,4,-15⟩] 23760 9 ⟨⟨8,2,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnb3(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=15840) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨9,2,1,0⟩,0,660⟩,⟨⟨10,1,1,0⟩,1,-1056⟩,⟨⟨11,0,1,0⟩,2,420⟩,⟨⟨10,2,0,0⟩,2,-462⟩,⟨⟨11,1,0,0⟩,3,720⟩,⟨⟨12,0,0,0⟩,4,-275⟩] 15840 9 ⟨⟨9,0,2,1⟩,[]⟩
  [] True.intro (by decide+kernel)
theorem nnb2(hi:Raw.index H≤7)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=23760) Dp Dp)
 exact (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [] True.intro
  [⟨⟨10,0,2,0⟩,0,66⟩,⟨⟨11,0,1,0⟩,2,-84⟩,⟨⟨12,0,0,0⟩,4,25⟩] 23760 9 ⟨⟨9,1,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
end SevenTen
end Triple
end Aster71.Contact
end
end SlopeRows
end
