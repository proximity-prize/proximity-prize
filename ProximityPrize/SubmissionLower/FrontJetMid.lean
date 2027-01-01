import ProximityPrize.SubmissionLower.FrontJetHigh
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
noncomputable section
namespace Aster71.Contact
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable(α β:k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α
theorem ndA4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-4)∣T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=30) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,2,0,1⟩,0,-30⟩,⟨⟨0,5,0,0⟩,0,-3⟩,⟨⟨1,4,0,0⟩,1,45⟩,⟨⟨3,0,2,0⟩,1,30⟩,⟨⟨2,3,0,0⟩,2,-120⟩,⟨⟨4,0,1,0⟩,3,40⟩,⟨⟨4,0,0,1⟩,2,-25⟩,⟨⟨1,3,1,0⟩,0,-40⟩,⟨⟨4,1,0,0⟩,4,-15⟩,⟨⟨3,1,0,1⟩,1,60⟩,⟨⟨3,2,0,0⟩,3,90⟩,⟨⟨2,1,2,0⟩,0,-30⟩,⟨⟨2,2,1,0⟩,1,180⟩,⟨⟨3,1,1,0⟩,2,-180⟩] 30 4 ⟨⟨0,4,1,0⟩,[(8,⟨1,2,2,0⟩),(8,⟨1,3,0,1⟩),(24,⟨2,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nni8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(24•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,2⟩,0,8⟩,⟨⟨2,2,0,2⟩,0,12⟩,⟨⟨1,3,1,1⟩,0,-4⟩,⟨⟨4,1,0,1⟩,4,-3⟩] 6 8 ⟨⟨1,4,1,0⟩,[(8,⟨2,2,2,0⟩),(8,⟨2,3,0,1⟩),(24,⟨3,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem ndA6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-3)∣T (pd 1 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,0⟩,3,-3⟩,⟨⟨1,0,0,2⟩,0,-3⟩,⟨⟨0,1,1,1⟩,0,-3⟩,⟨⟨1,0,1,1⟩,1,3⟩,⟨⟨1,1,0,1⟩,2,3⟩,⟨⟨0,1,2,0⟩,1,3⟩,⟨⟨0,0,3,0⟩,0,-1⟩] 36 3 ⟨⟨0,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnj8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,1⟩,3,-1⟩,⟨⟨0,1,1,2⟩,0,1⟩] 12 7 ⟨⟨1,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnj9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=144) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,2,1⟩,0,-6⟩,⟨⟨1,0,4,0⟩,0,1⟩,⟨⟨0,3,1,1⟩,0,4⟩] 144 7 ⟨⟨2,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnk0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=240) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,4,1,0⟩,1,-5⟩,⟨⟨0,5,1,0⟩,0,4⟩,⟨⟨1,4,0,1⟩,0,5⟩] 240 7 ⟨⟨3,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem ndA9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,0⟩,4,4⟩,⟨⟨2,0,0,2⟩,0,6⟩,⟨⟨3,0,0,1⟩,3,-4⟩,⟨⟨0,2,2,0⟩,0,-6⟩,⟨⟨0,4,0,0⟩,2,-3⟩,⟨⟨1,0,3,0⟩,0,4⟩,⟨⟨0,3,1,0⟩,1,8⟩,⟨⟨2,0,2,0⟩,2,-6⟩] 24 4 ⟨⟨0,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnl5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he3:(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h3
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h3,True.intro⟩)
  [⟨⟨3,0,1,1⟩,2,4⟩,⟨⟨2,0,2,1⟩,0,-6⟩,⟨⟨0,3,2,0⟩,0,-6⟩,⟨⟨0,4,0,1⟩,0,-3⟩,⟨⟨0,4,1,0⟩,1,6⟩,⟨⟨1,1,3,0⟩,0,4⟩] 24 6 ⟨⟨1,3,0,1⟩,[]⟩
  [⟨144,6,⟨⟨2,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnl6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,3,0⟩,0,10⟩,⟨⟨4,0,1,1⟩,1,15⟩,⟨⟨4,0,0,2⟩,0,15⟩,⟨⟨4,0,2,0⟩,2,-30⟩,⟨⟨5,0,1,0⟩,4,18⟩,⟨⟨5,0,0,1⟩,3,-18⟩] 180 6 ⟨⟨2,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nng9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-2)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=2)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,2,1⟩,⟨⟨0,0,0,2⟩,0,1⟩,⟨⟨0,0,1,1⟩,1,-2⟩] 36 2 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nng8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 5-1)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=1)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 5) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,1,1⟩,⟨⟨0,0,1,1⟩,0,-2⟩] 36 1 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nng7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 2-0)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
 apply cancel_line (m:=min m 2) (w:=0)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 2) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,0,1⟩] 36 0 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-3)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=3)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,1,2,0⟩,1,3⟩,⟨⟨0,3,0,0⟩,3,-1⟩,⟨⟨0,2,0,1⟩,1,3⟩,⟨⟨0,1,1,1⟩,0,-6⟩] 108 3 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 6-2)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=2)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,1,1⟩,⟨⟨1,0,1,1⟩,0,-2⟩] 36 2 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 3-1)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 3) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,0,1⟩] 36 1 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,2,1⟩,⟨⟨2,0,0,2⟩,0,1⟩,⟨⟨2,0,1,1⟩,1,-2⟩] 36 4 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,1,1⟩,⟨⟨2,0,1,1⟩,0,-2⟩] 36 3 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 have he6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
  exact h6
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 4) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,True.intro⟩)
  [⟨⟨3,0,1,0⟩,2,-2⟩,⟨⟨2,0,2,0⟩,0,3⟩] 108 2 ⟨⟨2,0,0,2⟩,[]⟩
  [⟨12,2,⟨⟨0,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,1⟩,1,-2⟩,⟨⟨3,0,0,2⟩,0,1⟩,⟨⟨3,0,2,0⟩,2,1⟩] 36 5 ⟨⟨3,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he6:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h6
 have he1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  exact h1
 have he3:(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h3
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=360) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,h3,True.intro⟩)
  [⟨⟨4,0,0,1⟩,2,-15⟩,⟨⟨3,0,1,1⟩,0,-20⟩,⟨⟨3,0,2,0⟩,1,10⟩,⟨⟨4,1,0,0⟩,4,15⟩,⟨⟨3,1,0,1⟩,1,80⟩,⟨⟨2,2,0,1⟩,0,-60⟩,⟨⟨0,5,0,0⟩,0,1⟩,⟨⟨1,4,0,0⟩,1,-15⟩,⟨⟨2,3,0,0⟩,2,70⟩,⟨⟨3,2,0,0⟩,3,-70⟩] 360 4 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨-240,4,⟨⟨1,3,0,1⟩,[]⟩⟩,⟨30,4,⟨⟨0,4,1,0⟩,[(8,⟨1,2,2,0⟩),(8,⟨1,3,0,1⟩),(24,⟨2,1,1,1⟩)]⟩⟩,⟨-720,4,⟨⟨2,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 have he6:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h6
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 5) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,True.intro⟩)
  [⟨⟨4,0,1,0⟩,2,-1⟩,⟨⟨3,0,2,0⟩,0,1⟩] 36 3 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨12,3,⟨⟨1,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nni0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he6:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h6
 have he1:((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(24•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h3
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=3240) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,h3,True.intro⟩)
  [⟨⟨5,0,1,0⟩,3,-20⟩,⟨⟨5,0,0,1⟩,2,-37⟩,⟨⟨4,0,2,0⟩,1,120⟩,⟨⟨4,0,1,1⟩,0,-180⟩,⟨⟨4,2,0,0⟩,3,-270⟩,⟨⟨1,5,0,0⟩,0,-3⟩,⟨⟨4,1,0,1⟩,1,330⟩,⟨⟨3,2,0,1⟩,0,-210⟩,⟨⟨3,3,0,0⟩,2,240⟩,⟨⟨5,1,0,0⟩,4,57⟩,⟨⟨3,1,2,0⟩,0,-30⟩,⟨⟨2,4,0,0⟩,1,-45⟩,⟨⟨2,3,1,0⟩,0,20⟩] 3240 5 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨-1080,5,⟨⟨2,3,0,1⟩,[]⟩⟩,⟨150,5,⟨⟨1,4,1,0⟩,[(8,⟨2,2,2,0⟩),(8,⟨2,3,0,1⟩),(24,⟨3,1,1,1⟩)]⟩⟩,⟨-4320,5,⟨⟨3,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnh9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 have he6:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h6
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,True.intro⟩)
  [⟨⟨5,0,1,0⟩,2,-6⟩,⟨⟨5,0,0,1⟩,1,6⟩,⟨⟨4,0,2,0⟩,0,5⟩] 180 4 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨120,4,⟨⟨2,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem ndB0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-5)∣T ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,0,0⟩,5,2⟩,⟨⟨5,0,0,1⟩,2,-27⟩,⟨⟨2,4,0,0⟩,1,90⟩,⟨⟨1,5,0,0⟩,0,-9⟩,⟨⟨4,1,0,1⟩,1,60⟩,⟨⟨4,0,2,0⟩,1,30⟩,⟨⟨5,0,1,0⟩,3,60⟩,⟨⟨3,2,0,1⟩,0,-30⟩,⟨⟨3,3,0,0⟩,2,-220⟩,⟨⟨5,1,0,0⟩,4,-45⟩,⟨⟨2,3,1,0⟩,0,-60⟩,⟨⟨4,2,0,0⟩,3,180⟩,⟨⟨3,1,2,0⟩,0,-30⟩,⟨⟨4,1,1,0⟩,2,-240⟩,⟨⟨3,2,1,0⟩,1,240⟩] 2 5 ⟨⟨0,6,0,0⟩,[(45,⟨1,4,1,0⟩),(180,⟨2,2,2,0⟩),(180,⟨2,3,0,1⟩),(360,⟨3,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem ndB2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 1 (pd 2 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,0⟩,3,-3⟩,⟨⟨0,3,0,0⟩,3,1⟩,⟨⟨0,2,0,1⟩,1,-3⟩,⟨⟨0,1,1,1⟩,0,3⟩,⟨⟨1,0,1,1⟩,1,-3⟩,⟨⟨1,1,0,1⟩,2,3⟩,⟨⟨0,0,3,0⟩,0,-1⟩,⟨⟨1,0,2,0⟩,2,3⟩] 36 3 ⟨⟨0,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnp5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 1 (pd 2 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=12) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,1⟩,4,-1⟩,⟨⟨0,1,1,2⟩,1,1⟩] 12 8 ⟨⟨1,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnp7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=48) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,2⟩,0,-4⟩,⟨⟨0,1,4,0⟩,0,1⟩,⟨⟨1,0,3,1⟩,0,-2⟩] 48 8 ⟨⟨2,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnp8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=360) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,3,1,1⟩,0,-10⟩,⟨⟨0,5,1,0⟩,1,6⟩,⟨⟨1,4,0,1⟩,1,5⟩] 360 8 ⟨⟨3,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem ndB4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 1 (pd 1 (pd 1 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he3:(pd 0 (pd 1 (pd 2 (pd 3 H))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h3
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h3,True.intro⟩)
  [⟨⟨3,0,1,0⟩,4,4⟩,⟨⟨2,0,0,2⟩,0,6⟩,⟨⟨3,0,0,1⟩,3,-4⟩,⟨⟨0,2,2,0⟩,0,6⟩,⟨⟨0,4,0,0⟩,2,3⟩,⟨⟨1,0,3,0⟩,0,-4⟩,⟨⟨0,3,1,0⟩,1,-16⟩,⟨⟨2,0,2,0⟩,2,-6⟩,⟨⟨1,1,2,0⟩,1,12⟩,⟨⟨0,3,0,1⟩,0,8⟩,⟨⟨1,3,0,0⟩,3,4⟩,⟨⟨1,2,0,1⟩,1,-12⟩] 24 4 ⟨⟨0,3,0,1⟩,[]⟩
  [⟨288,4,⟨⟨1,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnq8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,1⟩,4,1⟩,⟨⟨2,0,1,2⟩,1,-3⟩] 6 8 ⟨⟨1,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnq9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,2⟩,0,20⟩,⟨⟨2,0,4,0⟩,0,-15⟩,⟨⟨0,4,2,0⟩,0,90⟩,⟨⟨0,5,1,0⟩,1,-144⟩] 120 8 ⟨⟨2,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnm3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-3)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,2,1⟩,⟨⟨1,0,0,2⟩,0,1⟩,⟨⟨1,0,1,1⟩,1,-2⟩] 36 3 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnm5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 6-2)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=2)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,1,1⟩,⟨⟨1,0,1,1⟩,0,-2⟩] 36 2 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnm4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 3-1)∣T (pd 0 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 3) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,0,1⟩] 36 1 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnm6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,2,1⟩,⟨⟨2,0,0,2⟩,0,1⟩,⟨⟨2,0,1,1⟩,1,-2⟩] 36 4 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnm8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,1,1⟩,⟨⟨2,0,1,1⟩,0,-2⟩] 36 3 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnm7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (pd 0 (pd 3 (pd 3 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 have he5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
  exact h5
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 4) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨3,0,1,0⟩,2,-2⟩,⟨⟨2,0,2,0⟩,0,3⟩] 108 2 ⟨⟨2,0,0,2⟩,[]⟩
  [⟨12,2,⟨⟨0,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnm9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,1⟩,1,-2⟩,⟨⟨3,0,0,2⟩,0,1⟩,⟨⟨3,0,2,0⟩,2,1⟩] 36 5 ⟨⟨3,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnn1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 have he3:(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h3
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=1440) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨4,0,1,0⟩,3,-20⟩,⟨⟨4,0,0,1⟩,2,20⟩,⟨⟨3,0,1,1⟩,0,-80⟩,⟨⟨3,0,2,0⟩,1,70⟩,⟨⟨3,2,0,0⟩,3,-10⟩,⟨⟨0,5,0,0⟩,0,1⟩,⟨⟨1,4,0,0⟩,1,-15⟩,⟨⟨3,1,0,1⟩,1,20⟩,⟨⟨2,3,0,0⟩,2,10⟩,⟨⟨2,1,2,0⟩,0,-30⟩,⟨⟨1,3,1,0⟩,0,20⟩] 1440 4 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨120,4,⟨⟨1,3,0,1⟩,[]⟩⟩,⟨-720,4,⟨⟨2,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnn0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 have he5:(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 5) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨4,0,1,0⟩,2,-1⟩,⟨⟨3,0,2,0⟩,0,1⟩] 36 3 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨12,3,⟨⟨1,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnn2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨4,0,2,0⟩,2,1⟩,⟨⟨4,0,0,2⟩,0,1⟩,⟨⟨4,0,1,1⟩,1,-2⟩] 36 6 ⟨⟨4,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnn4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h5
 have he3:(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h3
 have he1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
  exact h1
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=4320) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨5,0,1,0⟩,3,-60⟩,⟨⟨5,0,0,1⟩,2,-81⟩,⟨⟨4,0,2,0⟩,1,210⟩,⟨⟨4,0,1,1⟩,0,-240⟩,⟨⟨3,1,2,0⟩,0,-90⟩,⟨⟨4,1,0,1⟩,1,540⟩,⟨⟨6,0,0,0⟩,5,-10⟩,⟨⟨2,4,0,0⟩,1,-210⟩,⟨⟨1,5,0,0⟩,0,21⟩,⟨⟨3,2,0,1⟩,0,-330⟩,⟨⟨3,3,0,0⟩,2,620⟩,⟨⟨5,1,0,0⟩,4,201⟩,⟨⟨4,2,0,0⟩,3,-660⟩,⟨⟨2,3,1,0⟩,0,60⟩] 4320 5 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨-1440,5,⟨⟨2,3,0,1⟩,[]⟩⟩,⟨-5760,5,⟨⟨3,1,1,1⟩,[]⟩⟩,⟨10,5,⟨⟨0,6,0,0⟩,[(45,⟨1,4,1,0⟩),(180,⟨2,2,2,0⟩),(180,⟨2,3,0,1⟩),(360,⟨3,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he3,he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnn3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 have he5:(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h5
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨5,0,1,0⟩,2,-6⟩,⟨⟨5,0,0,1⟩,1,6⟩,⟨⟨4,0,2,0⟩,0,5⟩] 180 4 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨120,4,⟨⟨2,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-2)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=2)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,2,1⟩,⟨⟨0,0,0,2⟩,0,1⟩,⟨⟨0,0,1,1⟩,1,-2⟩] 36 2 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
end LineEight
end Triple
end Aster71.Contact
end
end
section
noncomputable section
namespace Aster71.Contact
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable(α β:k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nni9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=90) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,4,0,1⟩,0,30⟩,⟨⟨4,1,0,2⟩,0,-45⟩,⟨⟨4,0,2,1⟩,0,30⟩,⟨⟨1,5,1,0⟩,0,-36⟩,⟨⟨4,0,3,0⟩,1,-10⟩] 90 8 ⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnj0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=30) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,6,0,0⟩,0,4⟩,⟨⟨6,0,1,1⟩,1,8⟩,⟨⟨6,0,0,2⟩,0,-11⟩,⟨⟨6,1,0,1⟩,2,3⟩,⟨⟨5,1,1,1⟩,0,-12⟩] 30 8 ⟨⟨3,4,1,0⟩,[(8,⟨4,2,2,0⟩),(8,⟨4,3,0,1⟩),(24,⟨5,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnk1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=2160) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨5,1,0,1⟩,2,9⟩,⟨⟨5,0,0,2⟩,0,-33⟩,⟨⟨2,5,0,0⟩,1,9⟩,⟨⟨1,6,0,0⟩,0,6⟩,⟨⟨4,0,3,0⟩,0,20⟩,⟨⟨5,0,1,1⟩,1,84⟩,⟨⟨3,3,0,1⟩,0,-30⟩,⟨⟨5,0,2,0⟩,2,-60⟩] 2160 7 ⟨⟨4,1,1,1⟩,[]⟩
  [⟨90,7,⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnk2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h1
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=20160) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,1,0,0⟩,4,-32⟩,⟨⟨7,0,0,1⟩,2,-16⟩,⟨⟨6,0,1,1⟩,0,224⟩,⟨⟨8,0,0,0⟩,5,39⟩,⟨⟨3,5,0,0⟩,0,112⟩,⟨⟨7,0,1,0⟩,3,-160⟩,⟨⟨6,1,0,1⟩,1,140⟩,⟨⟨4,4,0,0⟩,1,-140⟩] 20160 7 ⟨⟨5,1,1,1⟩,[]⟩
  [⟨840,7,⟨⟨3,4,1,0⟩,[(8,⟨4,2,2,0⟩),(8,⟨4,3,0,1⟩),(24,⟨5,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem ndA8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h3
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=10080) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h3,True.intro⟩)
  [⟨⟨7,0,0,0⟩,5,18⟩,⟨⟨6,0,0,1⟩,2,-322⟩,⟨⟨5,0,2,0⟩,1,-420⟩,⟨⟨6,0,1,0⟩,3,280⟩,⟨⟨4,2,0,1⟩,0,-525⟩,⟨⟨2,5,0,0⟩,0,-210⟩,⟨⟨5,1,0,1⟩,1,798⟩,⟨⟨3,4,0,0⟩,1,840⟩,⟨⟨6,1,0,0⟩,4,-84⟩,⟨⟨4,3,0,0⟩,2,-525⟩,⟨⟨3,3,1,0⟩,0,-280⟩,⟨⟨4,1,2,0⟩,0,420⟩] 10080 6 ⟨⟨3,3,0,1⟩,[]⟩
  [⟨1050,6,⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩⟩,⟨-15120,6,⟨⟨4,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnl0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,1,1⟩,0,-28⟩,⟨⟨7,0,0,1⟩,2,-4⟩,⟨⟨8,0,0,0⟩,5,-3⟩,⟨⟨7,0,1,0⟩,3,20⟩] 840 7 ⟨⟨4,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnl7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  exact h5
 rw[he5,map_zero]
 exact dvd_zero _
theorem nnl8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 rw[he5,map_zero]
 exact dvd_zero _
theorem nni2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  exact h5
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h3
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=3024) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨3,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨6,0,0,1⟩,2,-14⟩,⟨⟨5,0,2,0⟩,1,84⟩,⟨⟨5,0,1,1⟩,0,-168⟩,⟨⟨4,3,0,0⟩,2,-105⟩,⟨⟨2,5,0,0⟩,0,-42⟩,⟨⟨7,0,0,0⟩,5,6⟩,⟨⟨5,1,0,1⟩,1,210⟩,⟨⟨6,1,0,0⟩,4,-28⟩,⟨⟨3,4,0,0⟩,1,140⟩,⟨⟨4,2,0,1⟩,0,-105⟩] 3024 6 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨-1680,6,⟨⟨3,3,0,1⟩,[]⟩⟩,⟨210,6,⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩⟩,⟨-5040,6,⟨⟨4,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nni1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  exact h5
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=756) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩,⟨3,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,1,0⟩,2,-28⟩,⟨⟨6,0,0,1⟩,1,21⟩,⟨⟨5,0,2,0⟩,0,21⟩,⟨⟨7,0,0,0⟩,4,1⟩] 756 5 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨840,5,⟨⟨3,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nni4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=1008) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,2,0⟩,1,28⟩,⟨⟨7,0,0,1⟩,2,16⟩,⟨⟨8,0,0,0⟩,5,-3⟩,⟨⟨6,0,1,1⟩,0,-56⟩] 1008 7 ⟨⟨6,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nni3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1008) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨3,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,2,0⟩,0,28⟩,⟨⟨7,0,0,1⟩,1,24⟩,⟨⟨8,0,0,0⟩,4,3⟩,⟨⟨7,0,1,0⟩,2,-40⟩] 1008 6 ⟨⟨6,0,0,2⟩,[]⟩
  [⟨1680,6,⟨⟨4,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,0,1⟩,5,2⟩,⟨⟨4,0,1,2⟩,0,15⟩,⟨⟨2,4,0,1⟩,1,15⟩,⟨⟨4,1,0,2⟩,1,-45⟩,⟨⟨1,5,1,0⟩,1,-12⟩] 2 9 ⟨⟨1,6,0,0⟩,[(45,⟨2,4,1,0⟩),(180,⟨3,2,2,0⟩),(180,⟨3,3,0,1⟩),(360,⟨4,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,0,2⟩,1,2⟩,⟨⟨2,6,0,0⟩,1,10⟩,⟨⟨5,1,0,2⟩,0,-9⟩,⟨⟨5,0,2,1⟩,0,6⟩,⟨⟨5,0,3,0⟩,1,-2⟩,⟨⟨2,5,1,0⟩,0,-6⟩] 2 9 ⟨⟨2,6,0,0⟩,[(45,⟨3,4,1,0⟩),(180,⟨4,2,2,0⟩),(180,⟨4,3,0,1⟩),(360,⟨5,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnp9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=720) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,6,0,0⟩,1,-24⟩,⟨⟨3,3,0,1⟩,1,-60⟩,⟨⟨2,4,0,1⟩,0,75⟩,⟨⟨4,0,2,1⟩,0,30⟩,⟨⟨4,1,0,2⟩,0,45⟩,⟨⟨6,0,0,1⟩,4,-2⟩,⟨⟨5,0,0,2⟩,1,30⟩,⟨⟨4,0,3,0⟩,1,-10⟩,⟨⟨5,0,1,1⟩,2,-18⟩] 720 8 ⟨⟨4,1,1,1⟩,[]⟩
  [⟨2,8,⟨⟨1,6,0,0⟩,[(45,⟨2,4,1,0⟩),(180,⟨3,2,2,0⟩),(180,⟨3,3,0,1⟩),(360,⟨4,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnq0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=5040) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,1,0,1⟩,2,-21⟩,⟨⟨6,0,0,2⟩,0,-49⟩,⟨⟨7,0,0,1⟩,3,38⟩,⟨⟨2,6,0,0⟩,0,42⟩,⟨⟨6,0,1,1⟩,1,84⟩,⟨⟨3,5,0,0⟩,1,-42⟩,⟨⟨7,0,1,0⟩,4,-60⟩,⟨⟨7,1,0,0⟩,5,18⟩] 5040 8 ⟨⟨5,1,1,1⟩,[]⟩
  [⟨14,8,⟨⟨2,6,0,0⟩,[(45,⟨3,4,1,0⟩),(180,⟨4,2,2,0⟩),(180,⟨4,3,0,1⟩),(360,⟨5,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnr0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨5,0,0,2⟩,1,-9⟩,⟨⟨4,0,2,1⟩,0,-15⟩,⟨⟨4,0,3,0⟩,1,5⟩,⟨⟨5,0,1,1⟩,2,9⟩] 180 8 ⟨⟨3,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnr1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=210) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,0,1⟩,3,-5⟩,⟨⟨6,0,0,2⟩,0,7⟩,⟨⟨6,0,1,1⟩,1,-7⟩,⟨⟨7,0,1,0⟩,4,5⟩] 210 8 ⟨⟨4,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnn5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h5
 have he1:((pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))+(45•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h3
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=12096) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨6,0,1,0⟩,3,-140⟩,⟨⟨6,0,0,1⟩,2,-329⟩,⟨⟨5,0,2,0⟩,1,546⟩,⟨⟨5,0,1,1⟩,0,-672⟩,⟨⟨5,2,0,0⟩,3,-2100⟩,⟨⟨7,0,0,0⟩,5,-34⟩,⟨⟨2,5,0,0⟩,0,21⟩,⟨⟨5,1,0,1⟩,1,1764⟩,⟨⟨6,1,0,0⟩,4,665⟩,⟨⟨4,3,0,0⟩,2,1820⟩,⟨⟨4,2,0,1⟩,0,-1050⟩,⟨⟨3,3,1,0⟩,0,140⟩,⟨⟨3,4,0,0⟩,1,-490⟩,⟨⟨4,1,2,0⟩,0,-210⟩] 12096 6 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨-6720,6,⟨⟨3,3,0,1⟩,[]⟩⟩,⟨42,6,⟨⟨1,6,0,0⟩,[(45,⟨2,4,1,0⟩),(180,⟨3,2,2,0⟩),(180,⟨3,3,0,1⟩),(360,⟨4,1,1,1⟩)]⟩⟩,⟨-20160,6,⟨⟨4,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnn6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h5
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=756) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,1,0⟩,2,-28⟩,⟨⟨6,0,0,1⟩,1,21⟩,⟨⟨5,0,2,0⟩,0,21⟩,⟨⟨7,0,0,0⟩,4,1⟩] 756 5 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨840,5,⟨⟨3,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnn7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h5
 have he1:((pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h1
 have he3:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 A)))))) h3
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=2016) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨6,0,2,0⟩,1,56⟩,⟨⟨7,0,0,1⟩,2,-51⟩,⟨⟨6,0,1,1⟩,0,-112⟩,⟨⟨5,3,0,0⟩,2,-168⟩,⟨⟨8,0,0,0⟩,5,9⟩,⟨⟨3,5,0,0⟩,0,-63⟩,⟨⟨6,1,0,1⟩,1,252⟩,⟨⟨7,1,0,0⟩,4,-15⟩,⟨⟨4,4,0,0⟩,1,210⟩,⟨⟨5,2,0,1⟩,0,-126⟩] 2016 7 ⟨⟨6,0,0,2⟩,[]⟩
  [⟨-2520,7,⟨⟨4,3,0,1⟩,[]⟩⟩,⟨14,7,⟨⟨2,6,0,0⟩,[(45,⟨3,4,1,0⟩),(180,⟨4,2,2,0⟩),(180,⟨4,3,0,1⟩),(360,⟨5,1,1,1⟩)]⟩⟩,⟨-5040,7,⟨⟨5,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnn8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h5
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1008) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,2,0⟩,0,28⟩,⟨⟨7,0,0,1⟩,1,24⟩,⟨⟨8,0,0,0⟩,4,3⟩,⟨⟨7,0,1,0⟩,2,-40⟩] 1008 6 ⟨⟨6,0,0,2⟩,[]⟩
  [⟨1680,6,⟨⟨4,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
end LineEight
end Triple
end Aster71.Contact
end
end
