import ProximityPrize.SubmissionLower.OrdinaryTen
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option linter.all false
section
section SevenExtra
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
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem naj0(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
private theorem naj1(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
private theorem naj2(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
private theorem naj3(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
private theorem naj4(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
private theorem naj5(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem na19(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi))))))) Dp)
private theorem na5X(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi)))))) Dp)
private theorem nb3v(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi))))) Dp)
private theorem ndp7(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi))))) Dp)
private theorem nm9t(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 1 (pd 2 (pd 3 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 3 hi)))) Dp)
private theorem nbk1(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 2 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 2 (index_lo 2 hi)))) Dp)
private theorem nb3w(hi:Raw.index H≤7):(pd 1 (pd 1 (pd 3 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 3 (index_lo 3 hi))) Dp)
private theorem nb3x(hi:Raw.index H≤7):(pd 1 (pd 2 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) Dp)
private theorem nm9u(hi:Raw.index H≤7):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem ndp8(hi:Raw.index H≤7):(pd 2 (pd 2 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 3 hi))) Dp)
private theorem nb3y(hi:Raw.index H≤7):(pd 2 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
private theorem ndp9(hi:Raw.index H≤7):(pd 3 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
end SevenTen
end Triple
end Aster71.Contact
end
end SevenExtra
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable(α β:k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nDy5(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
theorem nDy6(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
theorem nDy7(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
theorem nDy8(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
theorem nDy9(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
theorem nDz0(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
theorem nac7(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) Dp)
theorem nac8(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) Dp)
theorem nad0(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) Dp)
theorem nad2(hi:Raw.index H≤6):(pd 1 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
theorem nDy2(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
theorem nac9(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) Dp)
theorem nad1(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) Dp)
theorem nad4(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) Dp)
theorem nad3(hi:Raw.index H≤6):(pd 1 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
theorem nDy3(hi:Raw.index H≤6):(pd 2 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
theorem nDy4(hi:Raw.index H≤6):(pd 3 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
end LineEight
end Triple
end Aster71.Contact
end
end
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
theorem nni7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=1080) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨9,1,1,0⟩,0,-10⟩,⟨⟨10,0,0,1⟩,0,-9⟩,⟨⟨10,0,1,0⟩,1,7⟩,⟨⟨10,1,0,0⟩,2,6⟩] 1080 8 ⟨⟨8,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnj1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=210) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,1,1⟩,0,68⟩,⟨⟨8,0,0,1⟩,2,-16⟩,⟨⟨7,1,0,1⟩,1,56⟩,⟨⟨4,5,0,0⟩,0,7⟩,⟨⟨7,1,1,0⟩,2,-60⟩] 210 8 ⟨⟨4,4,1,0⟩,[(8,⟨5,2,2,0⟩),(8,⟨5,3,0,1⟩),(24,⟨6,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnj2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=3780) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨9,0,1,0⟩,2,690⟩,⟨⟨9,0,0,1⟩,1,-658⟩,⟨⟨8,1,0,1⟩,0,846⟩,⟨⟨6,4,0,0⟩,0,84⟩,⟨⟨8,1,1,0⟩,1,-945⟩] 3780 8 ⟨⟨5,4,1,0⟩,[(8,⟨6,2,2,0⟩),(8,⟨6,3,0,1⟩),(24,⟨7,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnj3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
  exact h0
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=1260) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨8,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h0,True.intro⟩)
  [⟨⟨10,0,1,0⟩,1,14⟩,⟨⟨10,0,0,1⟩,0,15⟩,⟨⟨10,1,0,0⟩,2,-33⟩,⟨⟨8,3,0,0⟩,0,30⟩] 1260 8 ⟨⟨6,4,1,0⟩,[(8,⟨7,2,2,0⟩),(8,⟨7,3,0,1⟩),(24,⟨8,1,1,1⟩)]⟩
  [⟨30240,8,⟨⟨8,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he0,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnj4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h0
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=3960) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨8,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h0,True.intro⟩)
  [⟨⟨11,0,1,0⟩,0,32⟩,⟨⟨12,0,0,0⟩,2,59⟩,⟨⟨11,1,0,0⟩,1,-230⟩,⟨⟨10,2,0,0⟩,0,176⟩] 3960 8 ⟨⟨7,4,1,0⟩,[(8,⟨8,2,2,0⟩),(8,⟨8,3,0,1⟩),(24,⟨9,1,1,1⟩)]⟩
  [⟨95040,8,⟨⟨9,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he0,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem ndA5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h1
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=60480) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨5,4,0,0⟩,0,504⟩,⟨⟨9,0,0,0⟩,4,248⟩,⟨⟨8,0,0,1⟩,1,432⟩,⟨⟨8,0,1,0⟩,2,-1215⟩,⟨⟨7,1,0,1⟩,0,-144⟩,⟨⟨8,1,0,0⟩,3,-495⟩,⟨⟨6,3,0,0⟩,1,-420⟩,⟨⟨7,1,1,0⟩,1,2520⟩,⟨⟨6,2,1,0⟩,0,-1260⟩] 60480 7 ⟨⟨6,1,1,1⟩,[]⟩
  [⟨3780,7,⟨⟨4,4,1,0⟩,[(8,⟨5,2,2,0⟩),(8,⟨5,3,0,1⟩),(24,⟨6,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnj5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 A)))))) h1
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=90720) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,4,0,0⟩,0,-84⟩,⟨⟨9,0,0,1⟩,1,28⟩,⟨⟨9,0,1,0⟩,2,-60⟩,⟨⟨8,1,0,1⟩,0,99⟩] 90720 8 ⟨⟨7,1,1,1⟩,[]⟩
  [⟨3780,8,⟨⟨5,4,1,0⟩,[(8,⟨6,2,2,0⟩),(8,⟨6,3,0,1⟩),(24,⟨7,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnj6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))):=by
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
  exact h0
 rw[he0,map_zero]
 exact dvd_zero _
theorem nnj7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h0
 rw[he0,map_zero]
 exact dvd_zero _
theorem nnk3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
 have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  exact h2
 rw[he2,map_zero]
 exact dvd_zero _
theorem nnk4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h2
 rw[he2,map_zero]
 exact dvd_zero _
theorem nnk5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))):=by
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
  exact h0
 rw[he0,map_zero]
 exact dvd_zero _
theorem nnk6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h0
 rw[he0,map_zero]
 exact dvd_zero _
theorem ndA7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))+(8•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))+(24•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h1
 have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  exact h2
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=30240) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨6,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h2,True.intro⟩)
  [⟨⟨8,0,0,1⟩,1,-423⟩,⟨⟨9,0,0,0⟩,4,88⟩,⟨⟨6,3,0,0⟩,1,-840⟩,⟨⟨7,1,0,1⟩,0,936⟩,⟨⟨8,1,0,0⟩,3,-45⟩,⟨⟨5,4,0,0⟩,0,504⟩] 30240 7 ⟨⟨5,3,0,1⟩,[]⟩
  [⟨3780,7,⟨⟨4,4,1,0⟩,[(8,⟨5,2,2,0⟩),(8,⟨5,3,0,1⟩),(24,⟨6,1,1,1⟩)]⟩⟩,⟨-90720,7,⟨⟨6,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,he2,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnk7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=504) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨9,0,1,0⟩,2,1⟩,⟨⟨9,0,0,1⟩,1,-1⟩] 504 8 ⟨⟨6,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnk8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=720) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨10,0,1,0⟩,1,1⟩,⟨⟨10,0,0,1⟩,0,-1⟩] 720 8 ⟨⟨7,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnk9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=1980) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨11,0,1,0⟩,0,2⟩,⟨⟨12,0,0,0⟩,2,-1⟩] 1980 8 ⟨⟨8,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnl1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
  exact h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnl2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnl3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnl4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnl9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
  exact h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnm0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnm1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnm2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nni5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
  exact h4
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=432) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨5,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h4,True.intro⟩)
  [⟨⟨7,0,2,0⟩,0,12⟩,⟨⟨8,0,0,1⟩,1,9⟩,⟨⟨9,0,0,0⟩,4,2⟩,⟨⟨8,0,1,0⟩,2,-18⟩] 432 7 ⟨⟨7,0,0,2⟩,[]⟩
  [⟨1008,7,⟨⟨5,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he4,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nni6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h4
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=108) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨5,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h4,True.intro⟩)
  [⟨⟨8,0,2,0⟩,0,3⟩,⟨⟨9,0,0,1⟩,1,-1⟩] 108 8 ⟨⟨8,0,0,2⟩,[]⟩
  [⟨-2016,8,⟨⟨6,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he4,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=1320) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨10,1,1,0⟩,0,-11⟩,⟨⟨11,0,0,1⟩,0,-10⟩,⟨⟨11,0,1,0⟩,1,8⟩,⟨⟨11,1,0,0⟩,2,7⟩] 1320 9 ⟨⟨9,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=14) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,0,2⟩,0,-61⟩,⟨⟨3,6,0,0⟩,0,14⟩,⟨⟨7,0,1,1⟩,1,52⟩,⟨⟨7,1,0,1⟩,2,21⟩,⟨⟨6,1,1,1⟩,0,-70⟩] 14 9 ⟨⟨3,6,0,0⟩,[(45,⟨4,4,1,0⟩),(180,⟨5,2,2,0⟩),(180,⟨5,3,0,1⟩),(360,⟨6,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨9,0,0,1⟩,2,-1055⟩,⟨⟨8,0,1,1⟩,0,3600⟩,⟨⟨8,1,0,1⟩,1,2745⟩,⟨⟨5,5,0,0⟩,0,378⟩,⟨⟨8,1,1,0⟩,2,-3150⟩] 840 9 ⟨⟨4,6,0,0⟩,[(45,⟨5,4,1,0⟩),(180,⟨6,2,2,0⟩),(180,⟨6,3,0,1⟩),(360,⟨7,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=1260) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨10,0,0,1⟩,1,-2974⟩,⟨⟨10,0,1,0⟩,2,3255⟩,⟨⟨9,1,0,1⟩,0,3475⟩,⟨⟨7,4,0,0⟩,0,450⟩,⟨⟨9,1,1,0⟩,1,-4200⟩] 1260 9 ⟨⟨5,6,0,0⟩,[(45,⟨6,4,1,0⟩),(180,⟨7,2,2,0⟩),(180,⟨7,3,0,1⟩),(360,⟨8,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnp0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  exact h0
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=924) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨9,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h0,True.intro⟩)
  [⟨⟨11,0,0,1⟩,0,268⟩,⟨⟨11,0,1,0⟩,1,168⟩,⟨⟨11,1,0,0⟩,2,-504⟩,⟨⟨9,3,0,0⟩,0,385⟩] 924 9 ⟨⟨6,6,0,0⟩,[(45,⟨7,4,1,0⟩),(180,⟨8,2,2,0⟩),(180,⟨8,3,0,1⟩),(360,⟨9,1,1,1⟩)]⟩
  [⟨332640,9,⟨⟨9,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he0,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnp1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h0
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=1716) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨9,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h0,True.intro⟩)
  [⟨⟨13,0,0,0⟩,2,547⟩,⟨⟨12,0,1,0⟩,0,234⟩,⟨⟨12,1,0,0⟩,1,-1950⟩,⟨⟨11,2,0,0⟩,0,1404⟩] 1716 9 ⟨⟨7,6,0,0⟩,[(45,⟨8,4,1,0⟩),(180,⟨9,2,2,0⟩),(180,⟨9,3,0,1⟩),(360,⟨10,1,1,1⟩)]⟩
  [⟨617760,9,⟨⟨10,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he0,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem ndB1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=17280) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,4,0,0⟩,0,210⟩,⟨⟨9,0,0,1⟩,1,154⟩,⟨⟨10,0,0,0⟩,4,113⟩,⟨⟨9,0,1,0⟩,2,-525⟩,⟨⟨8,1,0,1⟩,0,-90⟩,⟨⟨9,1,0,0⟩,3,-185⟩,⟨⟨7,3,0,0⟩,1,-180⟩,⟨⟨8,1,1,0⟩,1,1080⟩,⟨⟨7,2,1,0⟩,0,-540⟩] 17280 8 ⟨⟨7,1,1,1⟩,[]⟩
  [⟨84,8,⟨⟨4,6,0,0⟩,[(45,⟨5,4,1,0⟩),(180,⟨6,2,2,0⟩),(180,⟨6,3,0,1⟩),(360,⟨7,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnp2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 A)))))) h1
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=453600) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,4,0,0⟩,0,-450⟩,⟨⟨10,0,0,1⟩,1,34⟩,⟨⟨10,0,1,0⟩,2,-315⟩,⟨⟨9,1,0,1⟩,0,725⟩] 453600 9 ⟨⟨8,1,1,1⟩,[]⟩
  [⟨1260,9,⟨⟨5,6,0,0⟩,[(45,⟨6,4,1,0⟩),(180,⟨7,2,2,0⟩),(180,⟨7,3,0,1⟩),(360,⟨8,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnp3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  exact h0
 rw[he0,map_zero]
 exact dvd_zero _
theorem nnp4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))):=by
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h0
 rw[he0,map_zero]
 exact dvd_zero _
theorem nnq1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=60480) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨4,5,0,0⟩,0,378⟩,⟨⟨8,0,0,1⟩,2,-225⟩,⟨⟨9,0,0,0⟩,5,172⟩,⟨⟨7,0,1,1⟩,0,720⟩,⟨⟨8,0,1,0⟩,3,-540⟩,⟨⟨7,1,0,1⟩,1,432⟩,⟨⟨8,1,0,0⟩,4,-45⟩,⟨⟨5,4,0,0⟩,1,-504⟩] 60480 8 ⟨⟨6,1,1,1⟩,[]⟩
  [⟨168,8,⟨⟨3,6,0,0⟩,[(45,⟨4,4,1,0⟩),(180,⟨5,2,2,0⟩),(180,⟨5,3,0,1⟩),(360,⟨6,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnq2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  exact h2
 rw[he2,map_zero]
 exact dvd_zero _
theorem nnq3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))):=by
 have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h2
 rw[he2,map_zero]
 exact dvd_zero _
theorem nnq4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  exact h0
 rw[he0,map_zero]
 exact dvd_zero _
theorem nnp6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))):=by
 have he0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h0
 rw[he0,map_zero]
 exact dvd_zero _
theorem ndB3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))+(45•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))))+(180•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))+(360•(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 A))))) h1
 have he2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  exact h2
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=15120) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨7,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h2,True.intro⟩)
  [⟨⟨9,0,0,1⟩,1,-176⟩,⟨⟨10,0,0,0⟩,4,23⟩,⟨⟨7,3,0,0⟩,1,-360⟩,⟨⟨8,1,0,1⟩,0,315⟩,⟨⟨9,1,0,0⟩,3,40⟩,⟨⟨6,4,0,0⟩,0,210⟩] 15120 8 ⟨⟨6,3,0,1⟩,[]⟩
  [⟨84,8,⟨⟨4,6,0,0⟩,[(45,⟨5,4,1,0⟩),(180,⟨6,2,2,0⟩),(180,⟨6,3,0,1⟩),(360,⟨7,1,1,1⟩)]⟩⟩,⟨-30240,8,⟨⟨7,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,he2,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnq5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=720) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨10,0,1,0⟩,2,1⟩,⟨⟨10,0,0,1⟩,1,-1⟩] 720 9 ⟨⟨7,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnq6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=990) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨11,0,1,0⟩,1,1⟩,⟨⟨11,0,0,1⟩,0,-1⟩] 990 9 ⟨⟨8,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnq7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=17160) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨12,0,1,0⟩,0,13⟩,⟨⟨13,0,0,0⟩,2,-7⟩] 17160 9 ⟨⟨9,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnr2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=504) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,1,1⟩,0,-12⟩,⟨⟨9,0,0,0⟩,5,-2⟩,⟨⟨8,0,1,0⟩,3,9⟩] 504 8 ⟨⟨5,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nnr3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
  exact h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnr4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnr5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 A))) h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnr6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))):=by
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 A)))) h4
 rw[he4,map_zero]
 exact dvd_zero _
theorem nnn9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=432) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,2,0⟩,1,12⟩,⟨⟨8,0,0,1⟩,2,9⟩,⟨⟨9,0,0,0⟩,5,-2⟩,⟨⟨7,0,1,1⟩,0,-24⟩] 432 8 ⟨⟨7,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 A)))))) h5
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=432) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨7,0,2,0⟩,0,12⟩,⟨⟨8,0,0,1⟩,1,9⟩,⟨⟨9,0,0,0⟩,4,2⟩,⟨⟨8,0,1,0⟩,2,-18⟩] 432 7 ⟨⟨7,0,0,2⟩,[]⟩
  [⟨1008,7,⟨⟨5,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
  exact h4
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=324) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨6,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h4,True.intro⟩)
  [⟨⟨8,0,2,0⟩,0,9⟩,⟨⟨9,0,0,1⟩,1,6⟩,⟨⟨10,0,0,0⟩,4,2⟩,⟨⟨9,0,1,0⟩,2,-14⟩] 324 8 ⟨⟨8,0,0,2⟩,[]⟩
  [⟨1008,8,⟨⟨6,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he4,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
theorem nno2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h4
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨6,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h4,True.intro⟩)
  [⟨⟨9,0,2,0⟩,0,5⟩,⟨⟨10,0,0,1⟩,1,-2⟩] 180 9 ⟨⟨9,0,0,2⟩,[]⟩
  [⟨-5040,9,⟨⟨7,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he4,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via
end LineEight
end Triple
end Aster71.Contact
end
end
