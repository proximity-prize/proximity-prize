import ProximityPrize.SubmissionLower.FrontJetHigh
import ProximityPrize.SubmissionLower.WideRows
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
import ProximityPrize.SubmissionLower.LowRows107
import ProximityPrize.SubmissionLower.HaltTwelveCore
set_option linter.all false

set_option Elab.async false
section
section
set_option linter.all false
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
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable(α β:k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α
section
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD00" t:max => (pd 0 (pd 0 t))
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD0001" t:max => (pd 0 (pd 0 (pd 0 (pd 1 t))))
local notation "PD0003" t:max => (pd 0 (pd 0 (pd 0 (pd 3 t))))
local notation "PD001" t:max => (pd 0 (pd 0 (pd 1 t)))
local notation "PD00123" t:max => (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 t)))))
local notation "PD0033" t:max => (pd 0 (pd 0 (pd 3 (pd 3 t))))
local notation "PD01" t:max => (pd 0 (pd 1 t))
local notation "PD011" t:max => (pd 0 (pd 1 (pd 1 t)))
local notation "PD033" t:max => (pd 0 (pd 3 (pd 3 t)))
local notation "PD11" t:max => (pd 1 (pd 1 t))
local notation "PD111" t:max => (pd 1 (pd 1 (pd 1 t)))
local notation "PD1113" t:max => (pd 1 (pd 1 (pd 1 (pd 3 t))))
local notation "PD12" t:max => (pd 1 (pd 2 t))
local notation "PD123" t:max => (pd 1 (pd 2 (pd 3 t)))
local notation "PD22" t:max => (pd 2 (pd 2 t))
local notation "PD222" t:max => (pd 2 (pd 2 (pd 2 t)))
local notation "PL0" t:max => (partial_local 0 t)
local notation "PL00" t:max => (partial_local 0 (partial_local 0 t))
local notation "PL000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 t)))
local notation "PL002" t:max => (partial_local 0 (partial_local 0 (partial_local 2 t)))
local notation "PL1" t:max => (partial_local 1 t)
local notation "PL11" t:max => (partial_local 1 (partial_local 1 t))
local notation "PL111" t:max => (partial_local 1 (partial_local 1 (partial_local 1 t)))
local notation "PL2" t:max => (partial_local 2 t)
local notation "PL22" t:max => (partial_local 2 (partial_local 2 t))
local notation "PL3" t:max => (partial_local 3 t)
-- End of the local derivative notation.
theorem frLocal12_step_1_0(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-4)∣T ((PD111 (PD12 H))+(8•(PD011 (PD22 H)))+(8•(pd 0 (PD1113 H)))+(24•(PD00123 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=30) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,2,0,1⟩,0,-30⟩,⟨⟨0,5,0,0⟩,0,-3⟩,⟨⟨1,4,0,0⟩,1,45⟩,⟨⟨3,0,2,0⟩,1,30⟩,⟨⟨2,3,0,0⟩,2,-120⟩,⟨⟨4,0,1,0⟩,3,40⟩,⟨⟨4,0,0,1⟩,2,-25⟩,⟨⟨1,3,1,0⟩,0,-40⟩,⟨⟨4,1,0,0⟩,4,-15⟩,⟨⟨3,1,0,1⟩,1,60⟩,⟨⟨3,2,0,0⟩,3,90⟩,⟨⟨2,1,2,0⟩,0,-30⟩,⟨⟨2,2,1,0⟩,1,180⟩,⟨⟨3,1,1,0⟩,2,-180⟩] 30 4 ⟨⟨0,4,1,0⟩,[(8,⟨1,2,2,0⟩),(8,⟨1,3,0,1⟩),(24,⟨2,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_1_1(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((PD01 (PD11 (PD12 H)))+(8•(PD00 (PD11 (PD22 H))))+(8•(PD00 (PD1113 H)))+(24•(PD000 (PD123 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=6) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,2⟩,0,8⟩,⟨⟨2,2,0,2⟩,0,12⟩,⟨⟨1,3,1,1⟩,0,-4⟩,⟨⟨4,1,0,1⟩,4,-3⟩] 6 8 ⟨⟨1,4,1,0⟩,[(8,⟨2,2,2,0⟩),(8,⟨2,3,0,1⟩),(24,⟨3,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_3_0(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-3)∣T (PD123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,0⟩,3,-3⟩,⟨⟨1,0,0,2⟩,0,-3⟩,⟨⟨0,1,1,1⟩,0,-3⟩,⟨⟨1,0,1,1⟩,1,3⟩,⟨⟨1,1,0,1⟩,2,3⟩,⟨⟨0,1,2,0⟩,1,3⟩,⟨⟨0,0,3,0⟩,0,-1⟩] 36 3 ⟨⟨0,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_3_1(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (PD123 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=12) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,1⟩,3,-1⟩,⟨⟨0,1,1,2⟩,0,1⟩] 12 7 ⟨⟨1,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_3_2(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (PD00123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=144) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,2,1⟩,0,-6⟩,⟨⟨1,0,4,0⟩,0,1⟩,⟨⟨0,3,1,1⟩,0,4⟩] 144 7 ⟨⟨2,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_3_3(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (PD000 (PD123 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=240) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,4,1,0⟩,1,-5⟩,⟨⟨0,5,1,0⟩,0,4⟩,⟨⟨1,4,0,1⟩,0,5⟩] 240 7 ⟨⟨3,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_6_0(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (PD1113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=24) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,0⟩,4,4⟩,⟨⟨2,0,0,2⟩,0,6⟩,⟨⟨3,0,0,1⟩,3,-4⟩,⟨⟨0,2,2,0⟩,0,-6⟩,⟨⟨0,4,0,0⟩,2,-3⟩,⟨⟨1,0,3,0⟩,0,4⟩,⟨⟨0,3,1,0⟩,1,8⟩,⟨⟨2,0,2,0⟩,2,-6⟩] 24 4 ⟨⟨0,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_6_1(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h3:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (PD1113 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he3:(PD00123 H)=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h3
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=24) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h3,True.intro⟩)
  [⟨⟨3,0,1,1⟩,2,4⟩,⟨⟨2,0,2,1⟩,0,-6⟩,⟨⟨0,3,2,0⟩,0,-6⟩,⟨⟨0,4,0,1⟩,0,-3⟩,⟨⟨0,4,1,0⟩,1,6⟩,⟨⟨1,1,3,0⟩,0,4⟩] 24 6 ⟨⟨1,3,0,1⟩,[]⟩
  [⟨144,6,⟨⟨2,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_6_2(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (PD00 (PD1113 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=180) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,3,0⟩,0,10⟩,⟨⟨4,0,1,1⟩,1,15⟩,⟨⟨4,0,0,2⟩,0,15⟩,⟨⟨4,0,2,0⟩,2,-30⟩,⟨⟨5,0,1,0⟩,4,18⟩,⟨⟨5,0,0,1⟩,3,-18⟩] 180 6 ⟨⟨2,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_0_9(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-2)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=2)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,2,1⟩,⟨⟨0,0,0,2⟩,0,1⟩,⟨⟨0,0,1,1⟩,1,-2⟩] 36 2 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_0_5(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 5-1)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=1)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 5) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,1,1⟩,⟨⟨0,0,1,1⟩,0,-2⟩] 36 1 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_0_2(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 2-0)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 2)) h
 apply cancel_line (m:=min m 2) (w:=0)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 2) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,0,1⟩] 36 0 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_1_9(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-3)∣T (PD033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=3)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,1,2,0⟩,1,3⟩,⟨⟨0,3,0,0⟩,3,-1⟩,⟨⟨0,2,0,1⟩,1,3⟩,⟨⟨0,1,1,1⟩,0,-6⟩] 108 3 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_1_6(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 6-2)∣T (PD033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=2)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,1,1⟩,⟨⟨1,0,1,1⟩,0,-2⟩] 36 2 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_1_3(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 3-1)∣T (PD033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 3) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,0,1⟩] 36 1 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_2_9(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (PD0033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,2,1⟩,⟨⟨2,0,0,2⟩,0,1⟩,⟨⟨2,0,1,1⟩,1,-2⟩] 36 4 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_2_7(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (PD0033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,1,1⟩,⟨⟨2,0,1,1⟩,0,-2⟩] 36 3 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_2_4(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h6:(PD1113 H)=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (PD0033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 have he6:(PD1113 H)=0:=by
  exact h6
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 4) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,True.intro⟩)
  [⟨⟨3,0,1,0⟩,2,-2⟩,⟨⟨2,0,2,0⟩,0,3⟩] 108 2 ⟨⟨2,0,0,2⟩,[]⟩
  [⟨12,2,⟨⟨0,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_3_9(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (PD00 (PD033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,1⟩,1,-2⟩,⟨⟨3,0,0,2⟩,0,1⟩,⟨⟨3,0,2,0⟩,2,1⟩] 36 5 ⟨⟨3,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_3_8(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h6:(PD1113 H)=0)(h1:((PD111 (PD12 H))+(8•(PD011 (PD22 H)))+(8•(pd 0 (PD1113 H)))+(24•(PD00123 H)))=0)(h3:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (PD00 (PD033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he6:(pd 0 (PD1113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h6
 have he1:((PD111 (PD12 H))+(8•(PD011 (PD22 H)))+(8•(pd 0 (PD1113 H)))+(24•(PD00123 H)))=0:=by
  exact h1
 have he3:(PD00123 H)=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h3
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=360) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,h3,True.intro⟩)
  [⟨⟨4,0,0,1⟩,2,-15⟩,⟨⟨3,0,1,1⟩,0,-20⟩,⟨⟨3,0,2,0⟩,1,10⟩,⟨⟨4,1,0,0⟩,4,15⟩,⟨⟨3,1,0,1⟩,1,80⟩,⟨⟨2,2,0,1⟩,0,-60⟩,⟨⟨0,5,0,0⟩,0,1⟩,⟨⟨1,4,0,0⟩,1,-15⟩,⟨⟨2,3,0,0⟩,2,70⟩,⟨⟨3,2,0,0⟩,3,-70⟩] 360 4 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨-240,4,⟨⟨1,3,0,1⟩,[]⟩⟩,⟨30,4,⟨⟨0,4,1,0⟩,[(8,⟨1,2,2,0⟩),(8,⟨1,3,0,1⟩),(24,⟨2,1,1,1⟩)]⟩⟩,⟨-720,4,⟨⟨2,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_3_5(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h6:(PD1113 H)=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (PD00 (PD033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 have he6:(pd 0 (PD1113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h6
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 5) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,True.intro⟩)
  [⟨⟨4,0,1,0⟩,2,-1⟩,⟨⟨3,0,2,0⟩,0,1⟩] 36 3 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨12,3,⟨⟨1,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_4_9(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h6:(PD1113 H)=0)(h1:((PD111 (PD12 H))+(8•(PD011 (PD22 H)))+(8•(pd 0 (PD1113 H)))+(24•(PD00123 H)))=0)(h3:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (PD00 (PD0033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he6:(PD00 (PD1113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h6
 have he1:((PD01 (PD11 (PD12 H)))+(8•(PD00 (PD11 (PD22 H))))+(8•(PD00 (PD1113 H)))+(24•(PD000 (PD123 H))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h1
 have he3:(PD000 (PD123 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD000 A)) h3
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=3240) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,h3,True.intro⟩)
  [⟨⟨5,0,1,0⟩,3,-20⟩,⟨⟨5,0,0,1⟩,2,-37⟩,⟨⟨4,0,2,0⟩,1,120⟩,⟨⟨4,0,1,1⟩,0,-180⟩,⟨⟨4,2,0,0⟩,3,-270⟩,⟨⟨1,5,0,0⟩,0,-3⟩,⟨⟨4,1,0,1⟩,1,330⟩,⟨⟨3,2,0,1⟩,0,-210⟩,⟨⟨3,3,0,0⟩,2,240⟩,⟨⟨5,1,0,0⟩,4,57⟩,⟨⟨3,1,2,0⟩,0,-30⟩,⟨⟨2,4,0,0⟩,1,-45⟩,⟨⟨2,3,1,0⟩,0,20⟩] 3240 5 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨-1080,5,⟨⟨2,3,0,1⟩,[]⟩⟩,⟨150,5,⟨⟨1,4,1,0⟩,[(8,⟨2,2,2,0⟩),(8,⟨2,3,0,1⟩),(24,⟨3,1,1,1⟩)]⟩⟩,⟨-4320,5,⟨⟨3,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_4_6(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h6:(PD1113 H)=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (PD00 (PD0033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 have he6:(PD00 (PD1113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h6
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=180) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h6,True.intro⟩)
  [⟨⟨5,0,1,0⟩,2,-6⟩,⟨⟨5,0,0,1⟩,1,6⟩,⟨⟨4,0,2,0⟩,0,5⟩] 180 4 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨120,4,⟨⟨2,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he6,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_1_0(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T ((PD111 (PD111 H))+(45•(PD01 (PD11 (PD12 H))))+(180•(PD00 (PD11 (PD22 H))))+(180•(PD00 (PD1113 H)))+(360•(PD000 (PD123 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=2) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,0,0⟩,5,2⟩,⟨⟨5,0,0,1⟩,2,-27⟩,⟨⟨2,4,0,0⟩,1,90⟩,⟨⟨1,5,0,0⟩,0,-9⟩,⟨⟨4,1,0,1⟩,1,60⟩,⟨⟨4,0,2,0⟩,1,30⟩,⟨⟨5,0,1,0⟩,3,60⟩,⟨⟨3,2,0,1⟩,0,-30⟩,⟨⟨3,3,0,0⟩,2,-220⟩,⟨⟨5,1,0,0⟩,4,-45⟩,⟨⟨2,3,1,0⟩,0,-60⟩,⟨⟨4,2,0,0⟩,3,180⟩,⟨⟨3,1,2,0⟩,0,-30⟩,⟨⟨4,1,1,0⟩,2,-240⟩,⟨⟨3,2,1,0⟩,1,240⟩] 2 5 ⟨⟨0,6,0,0⟩,[(45,⟨1,4,1,0⟩),(180,⟨2,2,2,0⟩),(180,⟨2,3,0,1⟩),(360,⟨3,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_3_0(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-3)∣T (PD123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,0⟩,3,-3⟩,⟨⟨0,3,0,0⟩,3,1⟩,⟨⟨0,2,0,1⟩,1,-3⟩,⟨⟨0,1,1,1⟩,0,3⟩,⟨⟨1,0,1,1⟩,1,-3⟩,⟨⟨1,1,0,1⟩,2,3⟩,⟨⟨0,0,3,0⟩,0,-1⟩,⟨⟨1,0,2,0⟩,2,3⟩] 36 3 ⟨⟨0,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_3_1(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (PD123 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=12) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,1⟩,4,-1⟩,⟨⟨0,1,1,2⟩,1,1⟩] 12 8 ⟨⟨1,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_3_2(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=48) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,1,1,2⟩,0,-4⟩,⟨⟨0,1,4,0⟩,0,1⟩,⟨⟨1,0,3,1⟩,0,-2⟩] 48 8 ⟨⟨2,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_3_3(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD000 (PD123 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=360) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,3,1,1⟩,0,-10⟩,⟨⟨0,5,1,0⟩,1,6⟩,⟨⟨1,4,0,1⟩,1,5⟩] 360 8 ⟨⟨3,1,1,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_5_0(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h3:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (PD1113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he3:(pd 0 (PD123 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h3
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=24) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h3,True.intro⟩)
  [⟨⟨3,0,1,0⟩,4,4⟩,⟨⟨2,0,0,2⟩,0,6⟩,⟨⟨3,0,0,1⟩,3,-4⟩,⟨⟨0,2,2,0⟩,0,6⟩,⟨⟨0,4,0,0⟩,2,3⟩,⟨⟨1,0,3,0⟩,0,-4⟩,⟨⟨0,3,1,0⟩,1,-16⟩,⟨⟨2,0,2,0⟩,2,-6⟩,⟨⟨1,1,2,0⟩,1,12⟩,⟨⟨0,3,0,1⟩,0,8⟩,⟨⟨1,3,0,0⟩,3,4⟩,⟨⟨1,2,0,1⟩,1,-12⟩] 24 4 ⟨⟨0,3,0,1⟩,[]⟩
  [⟨288,4,⟨⟨1,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_5_1(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (PD1113 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=6) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,1⟩,4,1⟩,⟨⟨2,0,1,2⟩,1,-3⟩] 6 8 ⟨⟨1,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_5_2(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD00 (PD1113 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=120) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,2⟩,0,20⟩,⟨⟨2,0,4,0⟩,0,-15⟩,⟨⟨0,4,2,0⟩,0,90⟩,⟨⟨0,5,1,0⟩,1,-144⟩] 120 8 ⟨⟨2,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_0_10(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-3)∣T (PD033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,2,1⟩,⟨⟨1,0,0,2⟩,0,1⟩,⟨⟨1,0,1,1⟩,1,-2⟩] 36 3 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_0_6(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 6-2)∣T (PD033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=2)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,1,1⟩,⟨⟨1,0,1,1⟩,0,-2⟩] 36 2 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_0_3(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 3-1)∣T (PD033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 3) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,0,2,0⟩,0,1⟩] 36 1 ⟨⟨1,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_1_10(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (PD0033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,2,1⟩,⟨⟨2,0,0,2⟩,0,1⟩,⟨⟨2,0,1,1⟩,1,-2⟩] 36 4 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_1_7(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (PD0033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,0,2,0⟩,1,1⟩,⟨⟨2,0,1,1⟩,0,-2⟩] 36 3 ⟨⟨2,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_1_4(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h5:(PD1113 H)=0)
  (h:z^m∣T H):z^(min m 4-2)∣T (PD0033 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 have he5:(PD1113 H)=0:=by
  exact h5
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 4) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨3,0,1,0⟩,2,-2⟩,⟨⟨2,0,2,0⟩,0,3⟩] 108 2 ⟨⟨2,0,0,2⟩,[]⟩
  [⟨12,2,⟨⟨0,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_2_10(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (PD00 (PD033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨3,0,1,1⟩,1,-2⟩,⟨⟨3,0,0,2⟩,0,1⟩,⟨⟨3,0,2,0⟩,2,1⟩] 36 5 ⟨⟨3,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_2_8(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h5:(PD1113 H)=0)(h3:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (PD00 (PD033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (PD1113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 have he3:(PD00123 H)=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h3
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=1440) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨4,0,1,0⟩,3,-20⟩,⟨⟨4,0,0,1⟩,2,20⟩,⟨⟨3,0,1,1⟩,0,-80⟩,⟨⟨3,0,2,0⟩,1,70⟩,⟨⟨3,2,0,0⟩,3,-10⟩,⟨⟨0,5,0,0⟩,0,1⟩,⟨⟨1,4,0,0⟩,1,-15⟩,⟨⟨3,1,0,1⟩,1,20⟩,⟨⟨2,3,0,0⟩,2,10⟩,⟨⟨2,1,2,0⟩,0,-30⟩,⟨⟨1,3,1,0⟩,0,20⟩] 1440 4 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨120,4,⟨⟨1,3,0,1⟩,[]⟩⟩,⟨-720,4,⟨⟨2,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_2_5(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h5:(PD1113 H)=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (PD00 (PD033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 have he5:(pd 0 (PD1113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 5) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨4,0,1,0⟩,2,-1⟩,⟨⟨3,0,2,0⟩,0,1⟩] 36 3 ⟨⟨3,0,0,2⟩,[]⟩
  [⟨12,3,⟨⟨1,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_3_10(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD00 (PD0033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨4,0,2,0⟩,2,1⟩,⟨⟨4,0,0,2⟩,0,1⟩,⟨⟨4,0,1,1⟩,1,-2⟩] 36 6 ⟨⟨4,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_3_9(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h5:(PD1113 H)=0)(h3:(PD123 H)=0)(h1:((PD111 (PD111 H))+(45•(PD01 (PD11 (PD12 H))))+(180•(PD00 (PD11 (PD22 H))))+(180•(PD00 (PD1113 H)))+(360•(PD000 (PD123 H))))=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (PD00 (PD0033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(PD00 (PD1113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h5
 have he3:(PD000 (PD123 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD000 A)) h3
 have he1:((PD111 (PD111 H))+(45•(PD01 (PD11 (PD12 H))))+(180•(PD00 (PD11 (PD22 H))))+(180•(PD00 (PD1113 H)))+(360•(PD000 (PD123 H))))=0:=by
  exact h1
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=4320) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨5,0,1,0⟩,3,-60⟩,⟨⟨5,0,0,1⟩,2,-81⟩,⟨⟨4,0,2,0⟩,1,210⟩,⟨⟨4,0,1,1⟩,0,-240⟩,⟨⟨3,1,2,0⟩,0,-90⟩,⟨⟨4,1,0,1⟩,1,540⟩,⟨⟨6,0,0,0⟩,5,-10⟩,⟨⟨2,4,0,0⟩,1,-210⟩,⟨⟨1,5,0,0⟩,0,21⟩,⟨⟨3,2,0,1⟩,0,-330⟩,⟨⟨3,3,0,0⟩,2,620⟩,⟨⟨5,1,0,0⟩,4,201⟩,⟨⟨4,2,0,0⟩,3,-660⟩,⟨⟨2,3,1,0⟩,0,60⟩] 4320 5 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨-1440,5,⟨⟨2,3,0,1⟩,[]⟩⟩,⟨-5760,5,⟨⟨3,1,1,1⟩,[]⟩⟩,⟨10,5,⟨⟨0,6,0,0⟩,[(45,⟨1,4,1,0⟩),(180,⟨2,2,2,0⟩),(180,⟨2,3,0,1⟩),(360,⟨3,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he3,he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_3_6(hi:Raw.index H≤6)(h222:(PD222 H)=0)(h5:(PD1113 H)=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (PD00 (PD0033 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 have he5:(PD00 (PD1113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h5
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=180) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 6) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨5,0,1,0⟩,2,-6⟩,⟨⟨5,0,0,1⟩,1,6⟩,⟨⟨4,0,2,0⟩,0,5⟩] 180 4 ⟨⟨4,0,0,2⟩,[]⟩
  [⟨120,4,⟨⟨2,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_scalar_0_0(hi:Raw.index H≤6)(h222:(PD222 H)=0)
  (h:z^m∣T H):z^(min m 10-2)∣T (pd 3 (pd 3 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=2)
 apply strip_unit (small_unit (n:=36) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨0,0,2,0⟩,2,1⟩,⟨⟨0,0,0,2⟩,0,1⟩,⟨⟨0,0,1,1⟩,1,-2⟩] 36 2 ⟨⟨0,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

end
end LineEight
end Triple
end Aster71.Contact
end
end
end
section
section
set_option linter.all false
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
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable(α β:k)
open Aster71.SparseJet (Frame)
local notation "T" => tube α β
local notation "z" => lineX α
section
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD00" t:max => (pd 0 (pd 0 t))
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD00000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))
local notation "PD000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t))))))
local notation "PD0000000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 t)))))))
local notation "PD00001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))
local notation "PD000012" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 t))))))
local notation "PD0000123" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 t)))))))
local notation "PD00011" t:max => (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 t)))))
local notation "PD0001113" t:max => (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 t)))))))
local notation "PD001" t:max => (pd 0 (pd 0 (pd 1 t)))
local notation "PD0011112" t:max => (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 t)))))))
local notation "PD111" t:max => (pd 1 (pd 1 (pd 1 t)))
local notation "PD112" t:max => (pd 1 (pd 1 (pd 2 t)))
local notation "PL00" t:max => (partial_local 0 (partial_local 0 t))
local notation "PL000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 t)))
local notation "PL0000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 t))))
local notation "PL0001" t:max => (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 t))))
local notation "PL11" t:max => (partial_local 1 (partial_local 1 t))
local notation "PL111" t:max => (partial_local 1 (partial_local 1 (partial_local 1 t)))
local notation "PL2" t:max => (partial_local 2 t)
local notation "PL3" t:max => (partial_local 3 t)
-- End of the local derivative notation.
theorem frLocal12_step_1_2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((PD0011112 H)+(8•(PD000 (PD112 (pd 2 H))))+(8•(PD0001113 H))+(24•(PD0000123 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=90) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,4,0,1⟩,0,30⟩,⟨⟨4,1,0,2⟩,0,-45⟩,⟨⟨4,0,2,1⟩,0,30⟩,⟨⟨1,5,1,0⟩,0,-36⟩,⟨⟨4,0,3,0⟩,1,-10⟩] 90 8 ⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_1_3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-8)∣T ((PD00011 (PD112 H))+(8•(PD0000 (PD112 (pd 2 H))))+(8•(pd 0 (PD0001113 H)))+(24•(pd 0 (PD0000123 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=30) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨2,6,0,0⟩,0,4⟩,⟨⟨6,0,1,1⟩,1,8⟩,⟨⟨6,0,0,2⟩,0,-11⟩,⟨⟨6,1,0,1⟩,2,3⟩,⟨⟨5,1,1,1⟩,0,-12⟩] 30 8 ⟨⟨3,4,1,0⟩,[(8,⟨4,2,2,0⟩),(8,⟨4,3,0,1⟩),(24,⟨5,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_3_4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (PD112 H)))+(8•(pd 0 (PD112 (pd 2 H))))+(8•(pd 0 (PD111 (pd 3 H))))+(24•(PD001 (pd 2 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (PD0000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((PD0011112 H)+(8•(PD000 (PD112 (pd 2 H))))+(8•(PD0001113 H))+(24•(PD0000123 H)))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h1
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=2160) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨5,1,0,1⟩,2,9⟩,⟨⟨5,0,0,2⟩,0,-33⟩,⟨⟨2,5,0,0⟩,1,9⟩,⟨⟨1,6,0,0⟩,0,6⟩,⟨⟨4,0,3,0⟩,0,20⟩,⟨⟨5,0,1,1⟩,1,84⟩,⟨⟨3,3,0,1⟩,0,-30⟩,⟨⟨5,0,2,0⟩,2,-60⟩] 2160 7 ⟨⟨4,1,1,1⟩,[]⟩
  [⟨90,7,⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_3_5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (PD112 H)))+(8•(pd 0 (PD112 (pd 2 H))))+(8•(pd 0 (PD111 (pd 3 H))))+(24•(PD001 (pd 2 (pd 3 H)))))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (PD0000123 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((PD00011 (PD112 H))+(8•(PD0000 (PD112 (pd 2 H))))+(8•(pd 0 (PD0001113 H)))+(24•(pd 0 (PD0000123 H))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD000 A)) h1
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=20160) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,1,0,0⟩,4,-32⟩,⟨⟨7,0,0,1⟩,2,-16⟩,⟨⟨6,0,1,1⟩,0,224⟩,⟨⟨8,0,0,0⟩,5,39⟩,⟨⟨3,5,0,0⟩,0,112⟩,⟨⟨7,0,1,0⟩,3,-160⟩,⟨⟨6,1,0,1⟩,1,140⟩,⟨⟨4,4,0,0⟩,1,-140⟩] 20160 7 ⟨⟨5,1,1,1⟩,[]⟩
  [⟨840,7,⟨⟨3,4,1,0⟩,[(8,⟨4,2,2,0⟩),(8,⟨4,3,0,1⟩),(24,⟨5,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_5_0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((pd 1 (pd 1 (PD112 H)))+(8•(pd 0 (PD112 (pd 2 H))))+(8•(pd 0 (PD111 (pd 3 H))))+(24•(PD001 (pd 2 (pd 3 H)))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (PD0001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he1:((PD0011112 H)+(8•(PD000 (PD112 (pd 2 H))))+(8•(PD0001113 H))+(24•(PD0000123 H)))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h1
 have he3:(PD0000123 H)=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD0000 A)) h3
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=10080) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h3,True.intro⟩)
  [⟨⟨7,0,0,0⟩,5,18⟩,⟨⟨6,0,0,1⟩,2,-322⟩,⟨⟨5,0,2,0⟩,1,-420⟩,⟨⟨6,0,1,0⟩,3,280⟩,⟨⟨4,2,0,1⟩,0,-525⟩,⟨⟨2,5,0,0⟩,0,-210⟩,⟨⟨5,1,0,1⟩,1,798⟩,⟨⟨3,4,0,0⟩,1,840⟩,⟨⟨6,1,0,0⟩,4,-84⟩,⟨⟨4,3,0,0⟩,2,-525⟩,⟨⟨3,3,1,0⟩,0,-280⟩,⟨⟨4,1,2,0⟩,0,420⟩] 10080 6 ⟨⟨3,3,0,1⟩,[]⟩
  [⟨1050,6,⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩⟩,⟨-15120,6,⟨⟨4,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_5_1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (pd 0 (PD0001113 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=840) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,1,1⟩,0,-28⟩,⟨⟨7,0,0,1⟩,2,-4⟩,⟨⟨8,0,0,0⟩,5,-3⟩,⟨⟨7,0,1,0⟩,3,20⟩] 840 7 ⟨⟨4,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_step_6_3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(PD0001113 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (PD0001113 H):=by
 have he5:(PD0001113 H)=0:=by
  exact h5
 rw[he5,map_zero]
 exact dvd_zero _

theorem frLocal12_step_6_4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(PD0001113 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (pd 0 (PD0001113 H)):=by
 have he5:(pd 0 (PD0001113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 rw[he5,map_zero]
 exact dvd_zero _

theorem frLocal12_end_5_9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(PD0001113 H)=0)(h1:((pd 1 (pd 1 (PD112 H)))+(8•(pd 0 (PD112 (pd 2 H))))+(8•(pd 0 (PD111 (pd 3 H))))+(24•(PD001 (pd 2 (pd 3 H)))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (PD00000 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 have he5:(PD0001113 H)=0:=by
  exact h5
 have he1:((PD0011112 H)+(8•(PD000 (PD112 (pd 2 H))))+(8•(PD0001113 H))+(24•(PD0000123 H)))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h1
 have he3:(PD0000123 H)=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD0000 A)) h3
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=3024) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩,⟨3,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨6,0,0,1⟩,2,-14⟩,⟨⟨5,0,2,0⟩,1,84⟩,⟨⟨5,0,1,1⟩,0,-168⟩,⟨⟨4,3,0,0⟩,2,-105⟩,⟨⟨2,5,0,0⟩,0,-42⟩,⟨⟨7,0,0,0⟩,5,6⟩,⟨⟨5,1,0,1⟩,1,210⟩,⟨⟨6,1,0,0⟩,4,-28⟩,⟨⟨3,4,0,0⟩,1,140⟩,⟨⟨4,2,0,1⟩,0,-105⟩] 3024 6 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨-1680,6,⟨⟨3,3,0,1⟩,[]⟩⟩,⟨210,6,⟨⟨2,4,1,0⟩,[(8,⟨3,2,2,0⟩),(8,⟨3,3,0,1⟩),(24,⟨4,1,1,1⟩)]⟩⟩,⟨-5040,6,⟨⟨4,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_5_7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(PD0001113 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (PD00000 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 have he5:(PD0001113 H)=0:=by
  exact h5
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=756) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩,⟨3,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,1,0⟩,2,-28⟩,⟨⟨6,0,0,1⟩,1,21⟩,⟨⟨5,0,2,0⟩,0,21⟩,⟨⟨7,0,0,0⟩,4,1⟩] 756 5 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨840,5,⟨⟨3,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_6_9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (PD000000 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 9) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,2,0⟩,1,28⟩,⟨⟨7,0,0,1⟩,2,16⟩,⟨⟨8,0,0,0⟩,5,-3⟩,⟨⟨6,0,1,1⟩,0,-56⟩] 1008 7 ⟨⟨6,0,0,2⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal12_end_6_8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(PD0001113 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (PD000000 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (PD0001113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h5
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨3,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,2,0⟩,0,28⟩,⟨⟨7,0,0,1⟩,1,24⟩,⟨⟨8,0,0,0⟩,4,3⟩,⟨⟨7,0,1,0⟩,2,-40⟩] 1008 6 ⟨⟨6,0,0,2⟩,[]⟩
  [⟨1680,6,⟨⟨4,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_1_1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((pd 0 (PD111 (PD111 H)))+(45•(PD0011112 H))+(180•(PD000 (PD112 (pd 2 H))))+(180•(PD0001113 H))+(360•(PD0000123 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=2) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,0,1⟩,5,2⟩,⟨⟨4,0,1,2⟩,0,15⟩,⟨⟨2,4,0,1⟩,1,15⟩,⟨⟨4,1,0,2⟩,1,-45⟩,⟨⟨1,5,1,0⟩,1,-12⟩] 2 9 ⟨⟨1,6,0,0⟩,[(45,⟨2,4,1,0⟩),(180,⟨3,2,2,0⟩),(180,⟨3,3,0,1⟩),(360,⟨4,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_1_2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-9)∣T ((PD00 (PD111 (PD111 H)))+(45•(PD00011 (PD112 H)))+(180•(PD0000 (PD112 (pd 2 H))))+(180•(pd 0 (PD0001113 H)))+(360•(pd 0 (PD0000123 H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=9)
 apply strip_unit (small_unit (n:=2) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,0,0,2⟩,1,2⟩,⟨⟨2,6,0,0⟩,1,10⟩,⟨⟨5,1,0,2⟩,0,-9⟩,⟨⟨5,0,2,1⟩,0,6⟩,⟨⟨5,0,3,0⟩,1,-2⟩,⟨⟨2,5,1,0⟩,0,-6⟩] 2 9 ⟨⟨2,6,0,0⟩,[(45,⟨3,4,1,0⟩),(180,⟨4,2,2,0⟩),(180,⟨4,3,0,1⟩),(360,⟨5,1,1,1⟩)]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_3_4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((PD111 (PD111 H))+(45•(pd 0 (pd 1 (pd 1 (PD112 H)))))+(180•(PD00 (PD112 (pd 2 H))))+(180•(PD00 (PD111 (pd 3 H))))+(360•(pd 0 (PD001 (pd 2 (pd 3 H))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD0000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((pd 0 (PD111 (PD111 H)))+(45•(PD0011112 H))+(180•(PD000 (PD112 (pd 2 H))))+(180•(PD0001113 H))+(360•(PD0000123 H)))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=720) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨1,6,0,0⟩,1,-24⟩,⟨⟨3,3,0,1⟩,1,-60⟩,⟨⟨2,4,0,1⟩,0,75⟩,⟨⟨4,0,2,1⟩,0,30⟩,⟨⟨4,1,0,2⟩,0,45⟩,⟨⟨6,0,0,1⟩,4,-2⟩,⟨⟨5,0,0,2⟩,1,30⟩,⟨⟨4,0,3,0⟩,1,-10⟩,⟨⟨5,0,1,1⟩,2,-18⟩] 720 8 ⟨⟨4,1,1,1⟩,[]⟩
  [⟨2,8,⟨⟨1,6,0,0⟩,[(45,⟨2,4,1,0⟩),(180,⟨3,2,2,0⟩),(180,⟨3,3,0,1⟩),(360,⟨4,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_3_5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h1:((PD111 (PD111 H))+(45•(pd 0 (pd 1 (pd 1 (PD112 H)))))+(180•(PD00 (PD112 (pd 2 H))))+(180•(PD00 (PD111 (pd 3 H))))+(360•(pd 0 (PD001 (pd 2 (pd 3 H))))))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (PD0000123 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he1:((PD00 (PD111 (PD111 H)))+(45•(PD00011 (PD112 H)))+(180•(PD0000 (PD112 (pd 2 H))))+(180•(pd 0 (PD0001113 H)))+(360•(pd 0 (PD0000123 H))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h1
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=5040) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨6,1,0,1⟩,2,-21⟩,⟨⟨6,0,0,2⟩,0,-49⟩,⟨⟨7,0,0,1⟩,3,38⟩,⟨⟨2,6,0,0⟩,0,42⟩,⟨⟨6,0,1,1⟩,1,84⟩,⟨⟨3,5,0,0⟩,1,-42⟩,⟨⟨7,0,1,0⟩,4,-60⟩,⟨⟨7,1,0,0⟩,5,18⟩] 5040 8 ⟨⟨5,1,1,1⟩,[]⟩
  [⟨14,8,⟨⟨2,6,0,0⟩,[(45,⟨3,4,1,0⟩),(180,⟨4,2,2,0⟩),(180,⟨4,3,0,1⟩),(360,⟨5,1,1,1⟩)]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he1,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_5_3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD0001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=180) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨5,0,0,2⟩,1,-9⟩,⟨⟨4,0,2,1⟩,0,-15⟩,⟨⟨4,0,3,0⟩,1,5⟩,⟨⟨5,0,1,1⟩,2,9⟩] 180 8 ⟨⟨3,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_step_5_4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (PD0001113 H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=8)
 apply strip_unit (small_unit (n:=210) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,True.intro⟩)
  [⟨⟨7,0,0,1⟩,3,-5⟩,⟨⟨6,0,0,2⟩,0,7⟩,⟨⟨6,0,1,1⟩,1,-7⟩,⟨⟨7,0,1,0⟩,4,5⟩] 210 8 ⟨⟨4,3,0,1⟩,[]⟩
  [] True.intro (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_4_10(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(PD111 (pd 3 H))=0)(h1:((PD111 (PD111 H))+(45•(pd 0 (pd 1 (pd 1 (PD112 H)))))+(180•(PD00 (PD112 (pd 2 H))))+(180•(PD00 (PD111 (pd 3 H))))+(360•(pd 0 (PD001 (pd 2 (pd 3 H))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD00000 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he5:(PD0001113 H)=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD000 A)) h5
 have he1:((pd 0 (PD111 (PD111 H)))+(45•(PD0011112 H))+(180•(PD000 (PD112 (pd 2 H))))+(180•(PD0001113 H))+(360•(PD0000123 H)))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(pd 0 A)) h1
 have he3:(PD0000123 H)=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD0000 A)) h3
 apply cancel_line (m:=min m 10) (w:=6)
 apply strip_unit (small_unit (n:=12096) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨6,0,1,0⟩,3,-140⟩,⟨⟨6,0,0,1⟩,2,-329⟩,⟨⟨5,0,2,0⟩,1,546⟩,⟨⟨5,0,1,1⟩,0,-672⟩,⟨⟨5,2,0,0⟩,3,-2100⟩,⟨⟨7,0,0,0⟩,5,-34⟩,⟨⟨2,5,0,0⟩,0,21⟩,⟨⟨5,1,0,1⟩,1,1764⟩,⟨⟨6,1,0,0⟩,4,665⟩,⟨⟨4,3,0,0⟩,2,1820⟩,⟨⟨4,2,0,1⟩,0,-1050⟩,⟨⟨3,3,1,0⟩,0,140⟩,⟨⟨3,4,0,0⟩,1,-490⟩,⟨⟨4,1,2,0⟩,0,-210⟩] 12096 6 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨-6720,6,⟨⟨3,3,0,1⟩,[]⟩⟩,⟨42,6,⟨⟨1,6,0,0⟩,[(45,⟨2,4,1,0⟩),(180,⟨3,2,2,0⟩),(180,⟨3,3,0,1⟩),(360,⟨4,1,1,1⟩)]⟩⟩,⟨-20160,6,⟨⟨4,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_4_7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(PD111 (pd 3 H))=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (PD00000 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 have he5:(PD0001113 H)=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD000 A)) h5
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=756) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 7) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,1,0⟩,2,-28⟩,⟨⟨6,0,0,1⟩,1,21⟩,⟨⟨5,0,2,0⟩,0,21⟩,⟨⟨7,0,0,0⟩,4,1⟩] 756 5 ⟨⟨5,0,0,2⟩,[]⟩
  [⟨840,5,⟨⟨3,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_5_10(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(PD111 (pd 3 H))=0)(h1:((PD111 (PD111 H))+(45•(pd 0 (pd 1 (pd 1 (PD112 H)))))+(180•(PD00 (PD112 (pd 2 H))))+(180•(PD00 (PD111 (pd 3 H))))+(360•(pd 0 (PD001 (pd 2 (pd 3 H))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (h:z^m∣T H):z^(min m 10-7)∣T (PD000000 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 have he5:(pd 0 (PD0001113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD0000 A)) h5
 have he1:((PD00 (PD111 (PD111 H)))+(45•(PD00011 (PD112 H)))+(180•(PD0000 (PD112 (pd 2 H))))+(180•(pd 0 (PD0001113 H)))+(360•(pd 0 (PD0000123 H))))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00 A)) h1
 have he3:(pd 0 (PD0000123 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD00000 A)) h3
 apply cancel_line (m:=min m 10) (w:=7)
 apply strip_unit (small_unit (n:=2016) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 10) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩,⟨0,1,1,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,h3,True.intro⟩)
  [⟨⟨6,0,2,0⟩,1,56⟩,⟨⟨7,0,0,1⟩,2,-51⟩,⟨⟨6,0,1,1⟩,0,-112⟩,⟨⟨5,3,0,0⟩,2,-168⟩,⟨⟨8,0,0,0⟩,5,9⟩,⟨⟨3,5,0,0⟩,0,-63⟩,⟨⟨6,1,0,1⟩,1,252⟩,⟨⟨7,1,0,0⟩,4,-15⟩,⟨⟨4,4,0,0⟩,1,210⟩,⟨⟨5,2,0,1⟩,0,-126⟩] 2016 7 ⟨⟨6,0,0,2⟩,[]⟩
  [⟨-2520,7,⟨⟨4,3,0,1⟩,[]⟩⟩,⟨14,7,⟨⟨2,6,0,0⟩,[(45,⟨3,4,1,0⟩),(180,⟨4,2,2,0⟩),(180,⟨4,3,0,1⟩),(360,⟨5,1,1,1⟩)]⟩⟩,⟨-5040,7,⟨⟨5,1,1,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,he1,he3,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

theorem frLocal13_end_5_8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h5:(PD111 (pd 3 H))=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (PD000000 (pd 3 (pd 3 H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 have he5:(pd 0 (PD0001113 H))=0:=by
  simpa only[map_add,map_nsmul,map_zero] using congrArg (fun A:Form k=>(PD0000 A)) h5
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
 have via := (Aster71.Contact.Triple.SevenTen.jetFrame α β).gain (H:=H) hi (min_le_right m 8) h₀ [⟨0,0,3,0⟩,⟨0,3,0,1⟩] (by simp only [Frame.kills,Frame.act,Frame.rep]; exact ⟨h222,h5,True.intro⟩)
  [⟨⟨6,0,2,0⟩,0,28⟩,⟨⟨7,0,0,1⟩,1,24⟩,⟨⟨8,0,0,0⟩,4,3⟩,⟨⟨7,0,1,0⟩,2,-40⟩] 1008 6 ⟨⟨6,0,0,2⟩,[]⟩
  [⟨1680,6,⟨⟨4,3,0,1⟩,[]⟩⟩] (by simp only [Frame.free,Frame.target,Frame.finish,Frame.act,Frame.rep]; exact ⟨he5,True.intro⟩) (by decide+kernel)
 simp only [Frame.target,Frame.finish,Frame.act,Frame.rep] at via
 exact via

end
end LineEight
end Triple
end Aster71.Contact
end
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
namespace LineEight
set_option Elab.async false

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem cut_affine(hu:ord x=6)(hm:∀y∈H.support,ord y=6→y.degree≤x.degree+1)
  (hi:Raw.index H=6):topSlope (cut x H)≤1:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤6:=(Finset.le_sup (f:=ord) h).trans hi.le
 have he:ord (y+x)=6:=by
  rw[ord_eq] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[ord_eq] at he hu
 simp only[Finsupp.add_apply] at he
 rw[map_add Finsupp.degree,deg_eq] at hd
 rw[slope_eq,deg_eq]
 omega

theorem even10(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hn:x.degree≤12)(he:x.degree%2=0)(i:ι):
  lineX (pin i)^(min (μ i) 10-(10-(14-x.degree)/2))∣tube (pin i) (msg i) (cut x H):=by
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn he ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤9:=by omega
   interval_cases x 0
   · omega
   · exact force10_0222 _ _ hu.le hz hh
   · omega
   · exact force10_000222 _ _ hu.le hz hh
   · omega
   · exact force10_00000222 _ _ hu.le hz hh
   · omega
   · exact force10_0000000222 _ _ hu.le hz hh
   · omega
   · exact force10_000000000222 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤9:=by omega
   interval_cases x 0
   · omega
   · exact force10_0123 _ _ hu.le hz hh
   · omega
   · exact force10_000123 _ _ hu.le hz hh
   · omega
   · exact force10_00000123 _ _ hu.le hz hh
   · omega
   · exact force10_0000000123 _ _ hu.le hz hh
   · omega
   · exact force10_000000000123 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact force10_1122 _ _ hu.le hz hh
   · omega
   · exact force10_001122 _ _ hu.le hz hh
   · omega
   · exact force10_00001122 _ _ hu.le hz hh
   · omega
   · exact force10_0000001122 _ _ hu.le hz hh
   · omega
   · exact force10_000000001122 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact force10_1113 _ _ hu.le hz hh
   · omega
   · exact force10_001113 _ _ hu.le hz hh
   · omega
   · exact force10_00001113 _ _ hu.le hz hh
   · omega
   · exact force10_0000001113 _ _ hu.le hz hh
   · omega
   · exact force10_000000001113 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · omega
   · exact force10_011112 _ _ hu.le hz hh
   · omega
   · exact force10_00011112 _ _ hu.le hz hh
   · omega
   · exact force10_0000011112 _ _ hu.le hz hh
   · omega
   · exact force10_000000011112 _ _ hu.le hz hh
 · rw[a,b,c] at hn he ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force10_111111 _ _ hu.le hz hh
   · omega
   · exact force10_00111111 _ _ hu.le hz hh
   · omega
   · exact force10_0000111111 _ _ hu.le hz hh
   · omega
   · exact force10_000000111111 _ _ hu.le hz hh

theorem low10(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hn:x.degree≤5)(he:x.degree%2=1)(i:ι):
  lineX (pin i)^(min (μ i) 10-(10-(15-x.degree)/2))∣tube (pin i) (msg i) (cut x H):=by
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn he ⊢
 unfold cut
 have cases:
  (x 0=0∧x 1=0∧x 2=3∧x 3=0) ∨
  (x 0=0∧x 1=1∧x 2=1∧x 3=1) ∨
  (x 0=0∧x 1=4∧x 2=1∧x 3=0) ∨
  (x 0=1∧x 1=2∧x 2=2∧x 3=0) ∨
  (x 0=2∧x 1=0∧x 2=3∧x 3=0) ∨
  (x 0=1∧x 1=3∧x 2=0∧x 3=1) ∨
  (x 0=2∧x 1=1∧x 2=1∧x 3=1):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩
 · rw[a,b,c,e]
   exact LowRows.low10_222 _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.low10_123 _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.low10_11112 _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.low10_01122 _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.low10_00222 _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.low10_01113 _ _ hu.le hz hh
 · rw[a,b,c,e]
   exact LowRows.low10_00123 _ _ hu.le hz hh

theorem smallOdd(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hd:131071≤d)
  (v:Shape)(hq:ord v=6)(hv:v∈H.support)(hl:v.degree≤5)(hpv:v.degree%2=1)
  (hmax:∀y∈H.support,ord y=6→y.degree≤v.degree):
  1757043≤(∑i,(10-μ i))+altitude d H:=by
 have hn:=cut_ne hv (by omega)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq hmax hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(15-v.degree)/2
 let val:=fun i=>min (μ i) 10-(10-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (low10 hp hu ht v hq ht' hl hpv i)) y)
 have hv:R*262144≤(∑i,(10-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 interval_cases v.degree<;>omega

end LineEight
end Triple
end Aster71.Contact
end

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

theorem affineCost{x:Shape}(hn:cut x H≠0)(hs:topSlope (cut x H)≤1):
  QBase H (cut x H) x.degree:=by
 obtain⟨hi,hb⟩:=linear_shape hs
 refine⟨full_box.mpr ⟨hb.trans (by decide),hi⟩,?_⟩
 intro P d hp _
 exact(Nat.add_le_add_right (read_degree hp _) _).trans (cut_cost hn d)

theorem beyond{α β:k}(hs:topSlope F≤1)
  (hx:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-1)∣tube α β (iter 0 j F):=by
 obtain⟨hr,hb⟩:=linear_shape hs
 by_cases hj:j≤1
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hx j)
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

theorem Trace.oddTen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1):
  1757043≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+6*(980-D.natDegree):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 by_cases hsmall:v.degree≤5
 · exact(smallOdd (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
    v hq hv hsmall ho hm).trans (Nat.le_add_right ..)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hn:=cut_ne hv (by omega)
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 have h₀:0<v 0:=by
  rw[deg_eq] at ho hsmall
  rw[ord_eq] at hq
  omega
 let x:=v-Finsupp.single (0:Fin 4) 1
 have hx:x 0+1=v 0∧x 1=v 1∧x 2=v 2∧x 3=v 3:=by
  simp[x,Finsupp.single_apply];omega
 have hd':x.degree+1=v.degree:=by rw[deg_eq,deg_eq];omega
 have hi:ord x=6:=by rw[ord_eq] at hq ⊢;omega
 have hdiff:pd 0 (cut x H)=cut v H:=by
  unfold cut
  rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
 have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
 have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans hd'.ge) hu
 have drop:=even10 hp hu ht x hi (by omega) (by omega) (by omega)
 have short:=τ.short
 have pos:=τ.positive
 have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(14-x.degree)/2) 1
  (by omega) drop (fun i j _=>beyond hs (drop i) j)
 have lo:6≤x.degree:=by omega
 have up:x.degree≤12:=by omega
 interval_cases x.degree<;>omega
end Aster71.Swell
end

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
namespace LineEight
set_option Elab.async false

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem short_crest(hu:Raw.index H≤6)(hd:H.totalDegree≤7):
  (crest H).totalDegree≤4∧Raw.index (crest H)≤0:=by
 have hd' (i j q:Coord):(pd i (pd j (pd q H))).totalDegree≤4:=
  degree_step i (degree_step j (degree_step q hd))
 have hb (i j q:Coord) (hv:i.val+j.val+q.val=6):
   pd i (pd j (pd q H))∈box k 4 0 0:=by
  have ht:=index_lo i (index_lo j (index_lo q hu))
  exact full_box.mpr ⟨hd' _ _ _,by omega⟩
 apply full_box.mp
 unfold crest
 have step (i j q:Coord) (hv:i.val+j.val+q.val=6) (t:ℕ):
   (t:Form k)* pd i (pd j (pd q H))∈box k 4 0 0:=by
  induction t with
  | zero=>rw[Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
  | succ t ih=>rw[Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
 exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
  (by simpa only[Nat.cast_ofNat] using step 2 2 2 (by decide) 8)
  (by simpa only[Nat.cast_ofNat] using step 1 2 3 (by decide) 72))
  (by simpa only[Nat.cast_ofNat] using step 0 3 3 (by decide) 108))

end LineEight
end Triple
end Aster71.Contact
end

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

theorem beyondFour{α β:k}(hr:Raw.index F≤0)(hb:F.totalDegree≤4)
  (hx:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-4)∣tube α β (iter 0 j F):=by
 by_cases hj:j≤4
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hx j)
 have hn:iter 0 j F=0:=by
  by_contra hh
  obtain⟨x,hx⟩:=support_nonempty.mpr hh
  have hd:=(le_totalDegree (step_mem 0 j hx)).trans hb
  change (x+Finsupp.single (0:Fin 4) j).degree≤4 at hd
  rw[map_add Finsupp.degree] at hd
  simp only[Finsupp.degree_single] at hd
  omega
 rw[hn,map_zero]
 exact dvd_zero _

theorem Trace.quadSevenReserve(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (M:ℕ)(hm:7≤M)(hu':M≤8)(hb:H.totalDegree≤7)(hd₀:620<D.natDegree):
  (if M=7 then 1322587 else 1500892) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by

 by_cases hz:crest H=0
 case neg=>
  obtain⟨hd,hw⟩:=short_crest hu.le hb
  have qb:QBase H (crest H) 3:=
   ⟨full_box.mpr ⟨hd.trans (by decide),hw⟩,fun _ _ hP hn=>crest_height hP hn⟩
  have drop (i:I):lineX (grid ρ i)^(min (μ i) M-2) ∣
    tube (grid ρ i) (word ρ fam i) (crest H):=
   (pow_dvd_pow _ (show min (μ i) M-2≤ min (μ i) 8-2 by omega)).trans
    (crest_drop hu.le (hp i).divides)
  have hr:=τ.collectWide (μ:=μ) g hh hu qb hz M 2 4 (by omega) drop
   (fun i j _=>beyondFour hw hd (drop i) j)
  split<;>omega
 let F:=pd 3 (pd 3 H)
 have hl:F.totalDegree≤M-2:=(degree_step 3 (degree_step 3 hb)).trans (by omega)
 have hn:F≠0:=twice_ne ht
 have hw:Raw.index F≤0:=index_lo 3 (index_lo 3 hu.le)
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hl.trans (by omega:M-2≤251),hw.trans (by decide:0≤109)⟩)
   hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz',hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz'
 have hdeg:=read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
 let v:=fun i=>if i∈J then μ i-2 else min (μ i-(M-2)) 2
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>
   apply read_order (hs i hi)
   simpa only[Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
  have hdiv:lineX (grid ρ i)^min (μ i-(M-2)) 2∣F:=by
   by_cases h9:M≤μ i
   · rw[min_eq_right (by omega:2≤μ i-(M-2))]
     interval_cases M
     · exact crest_twice7 (hp i).divides h9 hu.le hz hl
     exact crest_twice8 (hp i).divides h9 hu.le hz hl
   by_cases h8:M-1≤μ i
   · rw[show min (μ i-(M-2)) 2=1 by omega,pow_one]
     exact crest_flat (hp i).divides (by omega:M-2≤μ i) (by omega) (by omega) hu.le hz hl
   rw[show min (μ i-(M-2)) 2=0 by omega,pow_zero]
   exact one_dvd _
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans hdeg
 have hsum:2*262144+(M-4)*178305≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hu':(∑_:I,(2:ℕ))=2*262144:=by simp[IRSProfile.card_index]
  have hj:(∑i:I,if i∈J then M-4 else (0:ℕ))=(M-4)*178305:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[←hu',←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have he:altitude (131071+D.natDegree) F+2*(131071+D.natDegree) ≤
   altitude (131071+D.natDegree) H:=twice_height hn _
 split<;>omega

end Aster71.Swell
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{H:Form k}
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}

/-- A derivative at maximal weight with a positive zeroth coordinate has no
support when all top terms of that degree omit the zeroth coordinate. -/
theorem pure_vanish{a b c d n:ℕ}(hu:Raw.index H=6)
  (hm:∀y∈H.support,ord y=6→n≤y.degree→y 0=0)
  (h0:0<a)(hw:b+2*c+3*d=6)(hd:n≤a+b+c+d):
  iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0:=by
 by_contra hn
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let v:Shape:=y+Finsupp.single 0 a+Finsupp.single 1 b +
  Finsupp.single 2 c+Finsupp.single 3 d
 have hx:v∈H.support:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 have hl:ord v≤6:=(Finset.le_sup (f:=ord) hx).trans hu.le
 have he:ord v=6:=by
  rw[ord_eq] at hl ⊢
  simp[v,Finsupp.single_apply] at hl ⊢
  omega
 have hd':n≤v.degree:=by
  rw[deg_eq]
  simp[v,Finsupp.single_apply]
  omega
 have hv:=hm v hx he hd'
 simp[v,Finsupp.single_apply] at hv
 omega

theorem pure_drop(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hs:x.degree≤6)
  (he:x.degree%2=0)(h0:x 0=0)
  (hm:∀y∈H.support,ord y=6→x.degree≤y.degree→y 0=0)(i:ι):
  lineX (pin i)^(min (μ i) 10-(10-(16-x.degree)/2))∣tube (pin i) (msg i) (cut x H):=by
 have hz:=two_zero ht
 have hd:=deg_eq x
 rw[ord_eq] at hx
 have cases:(x 1=2∧x 2=2∧x 3=0)∨(x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · have h0222:=pure_vanish (a:=1) (b:=0) (c:=3) (d:=0) hu hm (by decide) (by decide) (by omega)
   have h0123:=pure_vanish (a:=1) (b:=1) (c:=1) (d:=1) hu hm (by decide) (by decide) (by omega)
   rw[deg_eq,cut,h0,a,b,c]
   simp only[iter_more,iter_zero] at h0222 h0123 ⊢
   exact pure10_1122 _ _ hu.le hz h0222 h0123 (hp i).divides
 · have h0123:=pure_vanish (a:=1) (b:=1) (c:=1) (d:=1) hu hm (by decide) (by decide) (by omega)
   rw[deg_eq,cut,h0,a,b,c]
   simp only[iter_more,iter_zero] at h0123 ⊢
   exact pure10_1113 _ _ hu.le hz h0123 (hp i).divides
 · have h000222:=pure_vanish (a:=3) (b:=0) (c:=3) (d:=0) hu hm (by decide) (by decide) (by omega)
   have h000123:=pure_vanish (a:=3) (b:=1) (c:=1) (d:=1) hu hm (by decide) (by decide) (by omega)
   have h011112:=pure_vanish (a:=1) (b:=4) (c:=1) (d:=0) hu hm (by decide) (by decide) (by omega)
   rw[deg_eq,cut,h0,a,b,c]
   simp only[iter_more,iter_zero] at h000222 h000123 h011112 ⊢
   exact pure10_111111 _ _ hu.le hz h000222 h000123 h011112 (hp i).divides

/- At positive height each even summit has degree at least four.
Keeping the measured cost of these four derivatives strengthens the bound. -/
theorem plusBudget8'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=0)(hd:0<h)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1572860+4*h≤(∑i,(8-μ i))+altitude (131071+h) H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn (131071+h)
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 by_cases hl:11≤v.degree
 · have hbase:=Nat.mul_le_mul_right (131071+h) (show 12≤v.degree by omega)
   omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling (131071+h) _ y hy
 unfold R at hv
 have hlow:4≤v.degree:=by
  have hdeg:=deg_eq v
  rw[ord_eq] at hq
  omega
 have hup:v.degree≤10:=by omega
 interval_cases v.degree<;>omega

set_option maxHeartbeats 8000000 in
theorem plusReserve8'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=0)(hd:0<h):
  1572860+4*h≤(∑i,(8-μ i))+altitude (131071+h) H:=by
 apply plusBudget8' hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force8_222 _ _ hu.le hz hh
   · exact force8_0222 _ _ hu.le hz hh
   · exact force8_00222 _ _ hu.le hz hh
   · exact force8_000222 _ _ hu.le hz hh
   · exact force8_0000222 _ _ hu.le hz hh
   · exact force8_00000222 _ _ hu.le hz hh
   · exact force8_000000222 _ _ hu.le hz hh
   · exact force8_0000000222 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force8_123 _ _ hu.le hz hh
   · exact force8_0123 _ _ hu.le hz hh
   · exact force8_00123 _ _ hu.le hz hh
   · exact force8_000123 _ _ hu.le hz hh
   · exact force8_0000123 _ _ hu.le hz hh
   · exact force8_00000123 _ _ hu.le hz hh
   · exact force8_000000123 _ _ hu.le hz hh
   · exact force8_0000000123 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force8_1122 _ _ hu.le hz hh
   · exact force8_01122 _ _ hu.le hz hh
   · exact force8_001122 _ _ hu.le hz hh
   · exact force8_0001122 _ _ hu.le hz hh
   · exact force8_00001122 _ _ hu.le hz hh
   · exact force8_000001122 _ _ hu.le hz hh
   · exact force8_0000001122 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force8_1113 _ _ hu.le hz hh
   · exact force8_01113 _ _ hu.le hz hh
   · exact force8_001113 _ _ hu.le hz hh
   · exact force8_0001113 _ _ hu.le hz hh
   · exact force8_00001113 _ _ hu.le hz hh
   · exact force8_000001113 _ _ hu.le hz hh
   · exact force8_0000001113 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact force8_11112 _ _ hu.le hz hh
   · exact force8_011112 _ _ hu.le hz hh
   · exact force8_0011112 _ _ hu.le hz hh
   · exact force8_00011112 _ _ hu.le hz hh
   · exact force8_000011112 _ _ hu.le hz hh
   · exact force8_0000011112 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact force8_111111 _ _ hu.le hz hh
   · exact force8_0111111 _ _ hu.le hz hh
   · exact force8_00111111 _ _ hu.le hz hh
   · exact force8_000111111 _ _ hu.le hz hh
   · exact force8_0000111111 _ _ hu.le hz hh

/- An odd summit of weight six has degree at least three.
The actual height contributes once for each derivative. -/
theorem plusBudget9'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=1)(hd:0<h)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤11 →
   ∀i,lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1703933+3*h≤(∑i,(9-μ i))+altitude (131071+h) H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn (131071+h)
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 by_cases hl:12≤v.degree
 · have hbase:=Nat.mul_le_mul_right (131071+h) (show 13≤v.degree by omega)
   omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(13-v.degree)/2
 let val:=fun i=>min (μ i) 9-(9-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(9-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling (131071+h) _ y hy
 unfold R at hv
 have hlow:3≤v.degree:=by
  have hdeg:=deg_eq v
  rw[ord_eq] at hq
  omega
 have hup:v.degree≤11:=by omega
 interval_cases v.degree<;>omega

set_option maxHeartbeats 8000000 in
theorem plusReserve9'{h:ℕ}(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=1)(hd:0<h):
  1703933+3*h≤(∑i,(9-μ i))+altitude (131071+h) H:=by
 apply plusBudget9' hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact force9_222 _ _ hu.le hz hh
   · exact force9_0222 _ _ hu.le hz hh
   · exact force9_00222 _ _ hu.le hz hh
   · exact force9_000222 _ _ hu.le hz hh
   · exact force9_0000222 _ _ hu.le hz hh
   · exact force9_00000222 _ _ hu.le hz hh
   · exact force9_000000222 _ _ hu.le hz hh
   · exact force9_0000000222 _ _ hu.le hz hh
   · exact force9_00000000222 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact force9_123 _ _ hu.le hz hh
   · exact force9_0123 _ _ hu.le hz hh
   · exact force9_00123 _ _ hu.le hz hh
   · exact force9_000123 _ _ hu.le hz hh
   · exact force9_0000123 _ _ hu.le hz hh
   · exact force9_00000123 _ _ hu.le hz hh
   · exact force9_000000123 _ _ hu.le hz hh
   · exact force9_0000000123 _ _ hu.le hz hh
   · exact force9_00000000123 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force9_1122 _ _ hu.le hz hh
   · exact force9_01122 _ _ hu.le hz hh
   · exact force9_001122 _ _ hu.le hz hh
   · exact force9_0001122 _ _ hu.le hz hh
   · exact force9_00001122 _ _ hu.le hz hh
   · exact force9_000001122 _ _ hu.le hz hh
   · exact force9_0000001122 _ _ hu.le hz hh
   · exact force9_00000001122 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force9_1113 _ _ hu.le hz hh
   · exact force9_01113 _ _ hu.le hz hh
   · exact force9_001113 _ _ hu.le hz hh
   · exact force9_0001113 _ _ hu.le hz hh
   · exact force9_00001113 _ _ hu.le hz hh
   · exact force9_000001113 _ _ hu.le hz hh
   · exact force9_0000001113 _ _ hu.le hz hh
   · exact force9_00000001113 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force9_11112 _ _ hu.le hz hh
   · exact force9_011112 _ _ hu.le hz hh
   · exact force9_0011112 _ _ hu.le hz hh
   · exact force9_00011112 _ _ hu.le hz hh
   · exact force9_000011112 _ _ hu.le hz hh
   · exact force9_0000011112 _ _ hu.le hz hh
   · exact force9_00000011112 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact force9_111111 _ _ hu.le hz hh
   · exact force9_0111111 _ _ hu.le hz hh
   · exact force9_00111111 _ _ hu.le hz hh
   · exact force9_000111111 _ _ hu.le hz hh
   · exact force9_0000111111 _ _ hu.le hz hh
   · exact force9_00000111111 _ _ hu.le hz hh

theorem even_cost(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hu:Raw.index H=6)(v:Shape)(hq:ord v=6)(hv:v∈H.support)
  (hl:v.degree≤12)(hmax:∀y∈H.support,ord y=6→y.degree≤v.degree)
  (d R:ℕ)(hr:R≤10)
  (drop:∀i,lineX (pin i)^(min (μ i) 10-(10-R))∣tube (pin i) (msg i) (cut v H)):
  R*262144+v.degree*d≤(∑i,(10-μ i))+altitude d H:=by
 have hn:=cut_ne hv (by omega)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq hmax hu
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let val:=fun i=>min (μ i) 10-(10-R)
 have hroots:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop i)) y)
 have hv:R*262144≤(∑i,(10-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val;omega)
 have he:=Raw.ceiling d _ y hy
 have haux:=hroots.trans ((Nat.le_add_right _ _).trans he)
 apply(Nat.add_le_add_right hv _).trans
 rw[Nat.add_assoc]
 exact add_le_add le_rfl ((Nat.add_le_add_right haux _).trans hcost)

end LineEight
end Triple
end Aster71.Contact
end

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

theorem Trace.evenTen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=0):
  1842840≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+8*(980-D.natDegree):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have short:=τ.short
 have pos:=τ.positive
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 by_cases hlarge:8≤v.degree
 · have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
    (131071+D.natDegree) ((14-v.degree)/2) (by omega) (even10 hp hu ht v hq h₃ hl ho)
   interval_cases v.degree<;>omega
 by_cases hex:∃w∈H.support,ord w=6∧w.degree=v.degree∧0<w 0
 · obtain⟨w,hw,hwq,hwdeg,hw₀⟩:=hex
   have hn:=cut_ne hw (by omega)
   have hw₃:w 3≤1:=by
    rw[←Clipped.tag_eq]
    exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
   let x:=w-Finsupp.single (0:Fin 4) 1
   have hx:x 0+1=w 0∧x 1=w 1∧x 2=w 2∧x 3=w 3:=by
    simp[x,Finsupp.single_apply];omega
   have hd':x.degree+1=w.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord x=6:=by rw[ord_eq] at hwq ⊢;omega
   have hdiff:pd 0 (cut x H)=cut w H:=by
    unfold cut
    rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
   have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
   have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans (by omega)) hu
   have drop:=low10 hp hu ht x hi (by omega) (by omega) (by omega)
   have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
    (by omega) drop (fun i j _=>beyond hs (drop i) j)
   have up:x.degree≤5:=by omega
   interval_cases x.degree<;>omega
 have hpure:∀y∈H.support,ord y=6→v.degree≤y.degree→y 0=0:=by
  intro y hy he hy'
  by_contra hne
  exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
 have hv0:=hpure v hv hq le_rfl
 have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
  (131071+D.natDegree) ((16-v.degree)/2) (by omega) (pure_drop hp hu ht v hq h₃ (by omega) ho hv0 hpure)
 interval_cases v.degree<;>omega
end Aster71.Swell
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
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

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
-- PD and PL record derivative indices from the outside in.
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD00001" t:max => (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 t)))))
local notation "PD11" t:max => (pd 1 (pd 1 t))
local notation "PD111" t:max => (pd 1 (pd 1 (pd 1 t)))
local notation "PD123" t:max => (pd 1 (pd 2 (pd 3 t)))
local notation "PD22" t:max => (pd 2 (pd 2 t))
local notation "PL00" t:max => (partial_local 0 (partial_local 0 t))
local notation "PL000" t:max => (partial_local 0 (partial_local 0 (partial_local 0 t)))
local notation "PL1" t:max => (partial_local 1 t)
local notation "PL11" t:max => (partial_local 1 (partial_local 1 t))
local notation "PL2" t:max => (partial_local 2 t)
local notation "PL3" t:max => (partial_local 3 t)
-- End of the local derivative notation.
theorem lineEight_flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
theorem lineEight_flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
theorem lineEight_flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
theorem lineEight_flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
theorem lineEight_flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
theorem lineEight_flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem die1111111(hi:Raw.index H≤6):(PD11 (PD11 (PD111 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem die111112(hi:Raw.index H≤6):(PD11 (PD111 (pd 2 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem die11122(hi:Raw.index H≤6):(PD111 (PD22 H))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem die1222(hi:Raw.index H≤6):(pd 1 (pd 2 (PD22 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die2222(hi:Raw.index H≤6):(PD22 (PD22 H))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die11113(hi:Raw.index H≤6):(PD11 (PD11 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
private theorem die1123(hi:Raw.index H≤6):(pd 1 (PD123 H))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
theorem lineEight_die223(hi:Raw.index H≤6):(PD22 (pd 3 H))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
theorem lineEight_maxPower{rowX rowY:Form k}{a b:ℕ}(h:rowX^a∣rowY)(h':rowX^b∣rowY):
  rowX^(max a b)∣rowY:=by
 rcases le_total a b with h₀|h₀
 · rwa[max_eq_right h₀]
 rwa[max_eq_left h₀]

theorem plus10_0123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H):z^(min m 10-4)∣T (pd 0 (PD123 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 144 ⟨1,1,1,1⟩
  [18877441,18882656,14811264,27265088,50405441,50398304,16973921,52438049,100730913,102892609] (by decide+kernel)

theorem guard123(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(Aster71.Odd.due3 m j)∣T (iter 0 j (PD123 H)):=by
 unfold Aster71.Odd.due3
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_123 α β hi ht h) (plus5_123 α β hi ht h)) (plus3_123 α β hi ht h)) (plus1_123 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_0123 α β hi ht h) (plus6_0123 α β hi ht h)) (plus4_0123 α β hi ht h)) (plus2_0123 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.low10_00123 α β hi ht h) (force7_00123 α β hi ht h)) (plus5_00123 α β hi ht h)) (plus3_00123 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (force10_000123 α β hi ht h) (force8_000123 α β hi ht h)) (plus6_000123 α β hi ht h)) (plus4_000123 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (force9_0000123 α β hi ht h) (force7_0000123 α β hi ht h)) (plus5_0000123 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (force10_00000123 α β hi ht h) (force8_00000123 α β hi ht h)) (plus6_00000123 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (force9_000000123 α β hi ht h) (force7_000000123 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (force10_0000000123 α β hi ht h) (force8_0000000123 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(force9_00000000123 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(force10_000000000123 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · rw[show max (min m 10-3-10) ((min m 10+1-10)/2)=0 by omega,pow_zero]
   exact one_dvd _

theorem guard222(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0) 
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(Aster71.Odd.due3 m j)∣T (iter 0 j (pd 2 (PD22 H))):=by
 unfold Aster71.Odd.due3
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_222 α β hi ht h) (plus5_222 α β hi h)) (plus3_222 α β hi h)) (plus1_222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_0222 α β hi ht h) (plus6_0222 α β hi h)) (plus4_0222 α β hi h)) (plus2_0222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.low10_00222 α β hi ht h) (force7_00222 α β hi ht h)) (plus5_00222 α β hi h)) (plus3_00222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (force10_000222 α β hi ht h) (force8_000222 α β hi ht h)) (plus6_000222 α β hi h)) (plus4_000222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (force9_0000222 α β hi ht h) (force7_0000222 α β hi ht h)) (plus5_0000222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (force10_00000222 α β hi ht h) (force8_00000222 α β hi ht h)) (plus6_00000222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (force9_000000222 α β hi ht h) (force7_000000222 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (force10_0000000222 α β hi ht h) (force8_0000000222 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(force9_00000000222 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(force10_000000000222 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · rw[show max (min m 10-3-10) ((min m 10+1-10)/2)=0 by omega,pow_zero]
   exact one_dvd _

theorem plus10_1113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (PD22 H))=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (PD111 (pd 3 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 4 24 ⟨0,3,0,1⟩
  [50348034,18877441,33562720,12714112,19079171,25167936,52503554,52502593,69272672,16973921,50399265,17040387] (by decide+kernel)

theorem plus10_0001113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (PD22 H))=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 10-6)∣T (PD000 (PD111 (pd 3 H))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 6 840 ⟨3,3,0,1⟩
  [471998470,4521991,354427909,90177698,616630277,1585520677,587400198,734068867,149159974,882909252,1470234724,881000517,442501156,2644640805,589300835,2642478148] (by decide+kernel)

theorem guard1113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (PD22 H))=0)(h123:(PD123 H)=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤7):
  z^(Aster71.Odd.due4 m j)∣T (iter 0 j (PD111 (pd 3 H))):=by
 unfold Aster71.Odd.due4
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_1113 α β hi ht h222 h123 h) (plus6_1113 α β hi ht h222 h123 h)) (plus4_1113 α β hi ht h222 h123 h)) (plus2_1113 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.low10_01113 α β hi ht h) (force7_01113 α β hi ht h)) (plus5_01113 α β hi ht h222 h123 h)) (plus3_01113 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (force10_001113 α β hi ht h) (force8_001113 α β hi ht h)) (plus6_001113 α β hi ht h222 h123 h)) (plus4_001113 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (plus10_0001113 α β hi ht h222 h123 h) (force7_0001113 α β hi ht h)) (plus5_0001113 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (force10_00001113 α β hi ht h) (force8_00001113 α β hi ht h)) (plus6_00001113 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (force9_000001113 α β hi ht h) (force7_000001113 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (force10_0000001113 α β hi ht h) (force8_0000001113 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(force9_00000001113 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv

theorem plus10_1122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (PD22 H))=0)(h123:(PD123 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (PD11 (PD22 H)):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 4 24 ⟨0,2,2,0⟩
  [25182210,35654657,16785504,37879936,50333760,102827104,52568098,19071073,50399265,25428034] (by decide+kernel)

theorem guard1122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (PD22 H))=0)(h123:(PD123 H)=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤7):
  z^(Aster71.Odd.due4 m j)∣T (iter 0 j (PD11 (PD22 H))):=by
 unfold Aster71.Odd.due4
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (plus10_1122 α β hi ht h222 h123 h) (plus6_1122 α β hi ht h222 h123 h)) (plus4_1122 α β hi ht h222 h123 h)) (plus2_1122 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.low10_01122 α β hi ht h) (force7_01122 α β hi ht h)) (plus5_01122 α β hi ht h222 h123 h)) (plus3_01122 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (force10_001122 α β hi ht h) (force8_001122 α β hi ht h)) (plus6_001122 α β hi ht h222 h123 h)) (plus4_001122 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (plus10_0001122 α β hi ht h222 h123 h) (force7_0001122 α β hi ht h)) (plus5_0001122 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (force10_00001122 α β hi ht h) (force8_00001122 α β hi ht h)) (plus6_00001122 α β hi ht h222 h123 h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (force9_000001122 α β hi ht h) (force7_000001122 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (force10_0000001122 α β hi ht h) (force8_0000001122 α β hi ht h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(force9_00000001122 α β hi ht h)
   exact(pow_dvd_pow _ (by omega)).trans hv

theorem plus10_00000011112(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (PD22 H))=0)(h123:(PD123 H)=0)(h1113:(PD111 (pd 3 H))=0)(h1122:(PD11 (PD22 H))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (PD000 (PD000 (PD11 (PD11 (pd 2 H))))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 8 1848 ⟨6,4,1,0⟩
  [46145546,67305483,325189674,369164361,140509288] (by decide+kernel)

theorem plus10_00000111111(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)(h222:(pd 2 (PD22 H))=0)(h123:(PD123 H)=0)(h1113:(PD111 (pd 3 H))=0)(h1122:(PD11 (PD22 H))=0)
  (h:z^m∣T H):z^(min m 10-8)∣T (pd 0 (PD0000 (PD111 (PD111 H)))):=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 8 462 ⟨5,6,0,0⟩
  [48242698,25362443] (by decide+kernel)

end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
namespace LineEight
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}

theorem singleOfCut(hi:Raw.index H=6)(hu:ord x=6)
  (hm:∀y∈H.support,ord y=6→y.degree≤r+x.degree)
  (hn:cut x H≠0)(d:ℕ):
  ∃P:Polynomial (Polynomial k),Odd.lift P=cut x H∧P≠0∧P.natDegree≤r ∧
   Odd.height d P+d*x.degree≤altitude d H:=by
 have hs (y:Shape) (hy:y∈(cut x H).support):y=Finsupp.single 0 (y 0)∧y.degree≤r:=by
  unfold cut at hy
  have hv:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
    + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at hv
  have hl:ord (y+x)≤6:=(Finset.le_sup (f:=ord) hv).trans hi.le
  have he:ord (y+x)=6∧y 1=0∧y 2=0∧y 3=0:=by
   rw[ord_eq] at hu hl ⊢
   simp only[Finsupp.add_apply] at hl ⊢
   omega
  have hd:=hm _ hv he.1
  rw[map_add Finsupp.degree] at hd
  refine⟨?_,by omega⟩
  ext i
  fin_cases i<;>simp[he.2.1,he.2.2.1,he.2.2.2]
 obtain⟨P,hp⟩:=Odd.from_single (G:=cut x H) (fun y hy=>(hs y hy).1)
 have hp':P≠0:=by intro he;exact hn (hp.symm.trans (by simp[he,Odd.lift]))
 have hy (i:ℕ) (hc:P.coeff i≠0):Finsupp.single 0 i∈(cut x H).support:=by
  rwa[MvPolynomial.mem_support_iff,←hp,Odd.lift_coeff]
 refine⟨P,hp,hp',?_,?_⟩
 · simpa using (hs _ (hy _ (Polynomial.leadingCoeff_ne_zero.mpr hp'))).2
 have hv:Odd.height d P≤altitude d (cut x H):=by
  refine Odd.height_upper hp' fun i hc=> ?_
  have hx:=Raw.ceiling d _ _ (hy i hc)
  rwa[←hp,Odd.lift_coeff,Finsupp.degree_single,hp] at hx
 rw[Nat.mul_comm d]
 exact(Nat.add_le_add_right hv _).trans (cut_cost hn d)

theorem atTube(α β:k):
  eval (0:Fin 4→ Polynomial k) (tube α β (xx 0))=Polynomial.C β:=by
 simp[tube_X,lead]

theorem mapCut{P:Polynomial (Polynomial k)}(hp:Odd.lift P=F)(hj:j≤10)
  (h:lineX α^m∣tube α β (iter 0 j F)):
  (Polynomial.X-Polynomial.C α)^m∣(Polynomial.taylor (Polynomial.C β) P).coeff j:=by
 rw[←hp] at h
 exact Odd.lift_divides (atTube α β) hj h

def axis22(a b c:ℕ):Shape:=Finsupp.equivFunOnFinite.symm ![0,a,b,c]

theorem axisOrd(a b c:ℕ):ord (axis22 a b c)=a+2*b+3*c:=by
 rw[ord_eq]<;>rfl

theorem axisDegree(a b c:ℕ):(axis22 a b c).degree=a+b+c:=by
 rw[deg_eq]
 change 0+a+b+c=a+b+c
 rw[Nat.zero_add]

theorem axisCut(a b c:ℕ)(H:Form k):
  cut (axis22 a b c) H=iter 1 a (iter 2 b (iter 3 c H)):=by
 have h0:axis22 a b c 0=0:=rfl
 have h1:axis22 a b c 1=a:=rfl
 have h2:axis22 a b c 2=b:=rfl
 have h3:axis22 a b c 3=c:=rfl
 rw[cut,h0,iter_zero,h1,h2,h3]

theorem axisNil(n:ℕ):iter 0 n (0:Form k)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[iter_more,ih,map_zero]

theorem tight22(hi:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (hs:topSlope H≤16∨H.totalDegree≤12)(hb:H.totalDegree≤13)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (ho:summit H%2=1):summit H≤11:=by
 have h₁:summit H≤12:=by
  apply Finset.sup_le
  intro x hx
  obtain⟨hx,he⟩:=mem_filter.mp hx
  have h₃:x 3≤1:=by
   rw[←Clipped.tag_eq]
   exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
  have hd:x.degree≤13:=(le_totalDegree hx).trans hb
  have hn:=cut_ne hx (by omega)
  rcases hs with hs|hs
  swap
  · exact(le_totalDegree hx).trans hs
  have hl:=(Finset.le_sup (f:=Finsupp.weight slope) hx).trans hs
  rw[slope_eq] at hl
  by_contra! hu
  rw[ord_eq] at he
  rw[deg_eq] at hu hl
  have hs:(x 1=0∧x 2=3∧x 3=0)∨(x 1=1∧x 2=1∧x 3=1):=by omega
  apply hn
  unfold cut
  rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩
  · rw[a,b,c]
    change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0
    rw[h222]
    exact axisNil _
  rw[a,b,c]
  change iter 0 _ (pd 1 (pd 2 (pd 3 H)))=0
  rw[h123]
  exact axisNil _
 omega

section EvenSummit
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem evenGuard1113(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤8):
  z^(Aster71.Odd.due4 m j)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 by_cases he:j≤7
 · exact guard1113 α β hi ht h222 h123 h j he
 rw[show j=8 by omega,show Aster71.Odd.due4 m 8=min m 10-9 by unfold Aster71.Odd.due4;omega]
 exact force10_000000001113 α β hi ht h

theorem evenGuard1122(hi:Raw.index H≤6)(ht:pd 3 (pd 3 H)=0)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤8):
  z^(Aster71.Odd.due4 m j)∣T (iter 0 j (pd 1 (pd 1 (pd 2 (pd 2 H))))):=by
 by_cases he:j≤7
 · exact guard1122 α β hi ht h222 h123 h j he
 rw[show j=8 by omega,show Aster71.Odd.due4 m 8=min m 10-9 by unfold Aster71.Odd.due4;omega]
 exact force10_000000001122 α β hi ht h

end EvenSummit

section QuadContact
theorem three22(hu:Raw.index H=6)(hpair:Bevel.topPair H=3)
  (hb:H.totalDegree≤13):pd 2 (pd 2 (pd 2 H))≠0:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (Finsupp.weight DoubleCut.tag)
 have hp:Finsupp.weight DoubleCut.tag x=3:=he.symm.trans hpair
 rw[DoubleCut.tag_eq] at hp
 have hq:ord x≤6:=(Finset.le_sup (f:=ord) hx).trans hu.le
 have hv:=cut_ne hx ((le_totalDegree hx).trans (show H.totalDegree≤16 by omega))
 rw[ord_eq] at hq
 unfold cut at hv
 rw[show x 3=0 by omega,show x 2=3 by omega,show x 1=0 by omega] at hv
 intro hz
 apply hv
 change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0
 rw[hz]
 exact axisNil _

variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem quadBase(hi:Raw.index H≤6)(h:z^m∣T H):
  z^(m-3)∣T (pd 2 (pd 2 (pd 2 H))):=by
 apply cancel_line (m:=m) (w:=3)
 apply strip_unit (small_unit (n:=8) (by decide) (by decide))
 have eq:(8:Form k)*(z^3*T (pd 2 (pd 2 (pd 2 H)))) =
   pd 2 (pd 2 (pd 2 (T H)))-3*z*pd 1 (pd 2 (pd 2 (T H))) +
   3*z^2*pd 1 (pd 1 (pd 2 (T H)))-z^3*pd 1 (pd 1 (pd 1 (T H))):=by
  simp only[jet1,jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,lineEight_flip10,lineEight_flip20,lineEight_flip21,lineEight_flip30,lineEight_flip31,lineEight_flip32,lineEight_die223 hi,gone (i:=2) (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide)),gone (i:=3) (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact dvd_sub (dvd_add (dvd_sub (partial_local 2 (partial_local 2 (partial_local 2 h))) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h))) _)

theorem quadGuard(hi:Raw.index H≤6)
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(Aster71.Odd.due3 m j)∣T (iter 0 j (pd 2 (pd 2 (pd 2 H)))):=by
 have hbase:=quadBase α β hi h
 have hidx:Raw.index (pd 2 (pd 2 (pd 2 H)))≤0:=
  index_lo 2 (index_lo 2 (index_lo 2 hi))
 unfold Aster71.Odd.due3
 interval_cases j
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 0) (plus5_222 α β hi h)) (plus3_222 α β hi h)) (plus1_222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 1) (plus6_0222 α β hi h)) (plus4_0222 α β hi h)) (plus2_0222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 2) (qforce7_00222 α β hi h)) (plus5_00222 α β hi h)) (plus3_00222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (qforce10_000222 α β hi h) (qforce8_000222 α β hi h)) (plus6_000222 α β hi h)) (plus4_000222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (qforce9_0000222 α β hi h) (qforce7_0000222 α β hi h)) (plus5_0000222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (lineEight_maxPower (qforce10_00000222 α β hi h) (qforce8_00000222 α β hi h)) (plus6_00000222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (qforce9_000000222 α β hi h) (qforce7_000000222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(lineEight_maxPower (qforce10_0000000222 α β hi h) (qforce8_0000000222 α β hi h))
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(qforce9_00000000222 α β hi h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · have hv:=(qforce10_000000000222 α β hi h)
   exact(pow_dvd_pow _ (by omega)).trans hv
 · rw[show max (min m 10-3-10) ((min m 10+1-10)/2)=0 by omega,pow_zero]
   exact one_dvd _

end QuadContact

theorem drop22(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (h1113:pd 1 (pd 1 (pd 1 (pd 3 H)))=0)(h1122:pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
  (x:Shape)(hx:ord x=6)(h₃:x 3≤1)(hn:x.degree≤11)(he:x.degree%2=1)
  (hne:cut x H≠0)(i:ι):
  lineX (pin i)^(min (μ i) 10-(10-(15-x.degree)/2))∣tube (pin i) (msg i) (cut x H):=by
 by_cases hs:x.degree≤5
 · exact low10 hp hu ht x hx h₃ hs he i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn he hs ⊢
 unfold cut at hne ⊢
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by
  have hx₂:x 2≤3:=by omega
  interval_cases x 3<;>interval_cases x 2<;>simp<;>omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hne
   exact False.elim (hne (by change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0;rw[h222];exact axisNil _))
 · rw[a,b,c] at hne
   exact False.elim (hne (by change iter 0 _ (pd 1 (pd 2 (pd 3 H)))=0;rw[h123];exact axisNil _))
 · rw[a,b,c] at hne
   exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 2 (pd 2 H))))=0;rw[h1122];exact axisNil _))
 · rw[a,b,c] at hne
   exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 1 (pd 3 H))))=0;rw[h1113];exact axisNil _))
 · rw[a,b,c] at hn he hs ⊢
   have hv:x 0=2∨x 0=4∨x 0=6:=by omega
   rcases hv with hv|hv|hv<;>rw[hv]
   · exact plus10_0011112 _ _ hu.le hz h222 h123 h1113 h1122 hh
   · exact plus10_000011112 _ _ hu.le hz h222 h123 h1113 h1122 hh
   · exact plus10_00000011112 _ _ hu.le hz h222 h123 h1113 h1122 hh
 · rw[a,b,c] at hn he hs ⊢
   have hv:x 0=1∨x 0=3∨x 0=5:=by omega
   rcases hv with hv|hv|hv<;>rw[hv]
   · exact plus10_0111111 _ _ hu.le hz h222 h123 h1113 h1122 hh
   · exact plus10_000111111 _ _ hu.le hz h222 h123 h1113 h1122 hh
   · exact plus10_00000111111 _ _ hu.le hz h222 h123 h1113 h1122 hh

theorem small22(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hd:131071≤d)
  (h222:pd 2 (pd 2 (pd 2 H))=0)(h123:pd 1 (pd 2 (pd 3 H))=0)
  (h1113:pd 1 (pd 1 (pd 1 (pd 3 H)))=0)(h1122:pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
  (v:Shape)(hq:ord v=6)(hv:v∈H.support)(hl:v.degree≤11)(hpv:v.degree%2=1)
  (hmax:∀y∈H.support,ord y=6→y.degree≤v.degree):
  1831168≤(∑i,(10-μ i))+altitude d H:=by
 have hn:=cut_ne hv (by omega)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq hmax hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(15-v.degree)/2
 let val:=fun i=>min (μ i) 10-(10-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop22 hp hu ht h222 h123 h1113 h1122 v hq ht' hl hpv hn i)) y)
 have hv:R*262144≤(∑i,(10-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 interval_cases v.degree<;>omega

end LineEight
end Triple
end Aster71.Contact
end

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

theorem Trace.oddSamples(τ:Trace ρ fam D S):
  Odd.Samples (grid ρ) (word ρ fam) (131071+D.natDegree) 178305:=by
 refine⟨IRSProfile.card_index,?_,?_⟩
 · intro U V hv
   obtain⟨z,hz,y,hy,hzy⟩:=fam.pair
   have hex:∃a∈fam.labels,U+V*((fam.g a).map ρ)≠0:=by
    by_contra! he
    have hp:=add_left_cancel ((he z hz).trans (he y hy).symm)
    exact fam.distinct hz hy hzy (Polynomial.map_injective ρ ρ.injective (mul_left_cancel₀ hv hp))
   obtain⟨a,ha,hne⟩:=hex
   obtain⟨J,hJ,hits⟩:=chosen ρ fam ha
   exact⟨_,J,(Polynomial.natDegree_map_le ..).trans (τ.fits _ ha),hJ,hits,hne⟩
 intro P m hn hd
 exact roots_bound (J:=univ) (μ:=m) (grid_inj ρ) hn (fun i _=>hd i)

private theorem widen3{n l p q a b:ℕ}
  (h:1831168≤n+(l+p)+22*((131071+b)-(131071+a))):
  1831168≤n+(l+max p (13081+q))+22*(b-a):=by
 rw[Nat.add_sub_add_left] at h
 omega

private theorem widen4{n l p q a b:ℕ}
  (h:1818087≤n+(l+q)+22*((131071+b)-(131071+a))):
  1831168≤n+(l+max p (13081+q))+22*(b-a):=by
 rw[Nat.add_sub_add_left] at h
 omega

private theorem widenSmall{n l p q a b:ℕ}
  (h:1831168≤n+l):
  1831168≤n+(l+max p (13081+q))+22*(b-a):=by omega

theorem Trace.quadNineteen(τ:Trace ρ fam D S)(hu:Raw.index H=6)
  (hpair:Bevel.topPair H=3)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hD:D.natDegree≤980):
  let level22:ℕ:=altitude (131071+D.natDegree) H
  2916044≤(∑i,(10-μ i))+(level22+(632*level22+999)/1000)+22*(980-D.natDegree):=by
 intro level22
 have hx:ord (axis22 0 3 0)=6:=by rw[axisOrd]<;>decide
 have hl:(axis22 0 3 0).degree=3:=by rw[axisDegree]<;>decide
 have hn:cut (axis22 0 3 0) H≠0:=by
  rw[axisCut]
  exact three22 hu hpair hb
 have hmax (y:Shape) (hy:y∈H.support) (_:ord y=6):
   y.degree≤10+(axis22 0 3 0).degree:=by
  rw[hl]
  exact(le_totalDegree hy).trans hb
 obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
 rw[hl] at hm
 have hv (i:I) (j:ℕ) (hj:j≤10):
   lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut (axis22 0 3 0) H)):=by
  rw[axisCut]
  exact quadGuard _ _ hu.le (hp i).divides j hj
 have hh:=Odd.barrier τ.oddSamples (by omega) Odd.rate3Paid hn' hr Odd.cover3
  (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
 change 233203302400+163200*((131071+D.natDegree)*(10+3))≤221735266240 +
  163200*(altitude (131071+D.natDegree) H)+100000*∑i,(10-μ i) at hh
 dsimp[level22]
 omega

private theorem evenAffine{p n h t:ℕ}(hl:5≤t)(hu:t≤11)(ho:t%2=1)
  (hr:(10-(10-(15-t)/2))*178305+(10-(10-(15-t)/2)-1)*83839+
   t*(131071+h)≤p+n):
  1887000≤p+(n+(632*(n-1558000)+999)/1000)+22*(980-h):=by
 have hf:1887000≤p+n+22*(980-h):=by interval_cases t<;>omega
 exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

private theorem evenFlat{p n h t:ℕ}(hu:t≤6)(ho:t%2=0)
  (hr:(16-t)/2*262144+t*(131071+h)≤p+n):
  1887000≤p+(n+(632*(n-1558000)+999)/1000)+22*(980-h):=by
 have hf:1887000≤p+n+22*(980-h):=by interval_cases t<;>omega
 exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

theorem Trace.evenBoost(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=0)(hD:D.natDegree≤980):
  let level17:ℕ:=altitude (131071+D.natDegree) H
  1887000≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
   22*(980-D.natDegree):=by
 intro level17
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1887000≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
    22*(980-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.evenCollect3 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  rw[show 22*(132051-(131071+D.natDegree))=22*(980-D.natDegree) by omega] at hc
  exact hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤8+x.degree)
   (hv:∀i j,j≤8→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1887000≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
    22*(980-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.evenCollect4 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  rw[show 22*(132051-(131071+D.natDegree))=22*(980-D.natDegree) by omega] at hc
  exact hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard222 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard123 _ _ hu.le hz (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have hh₀:summit H≤12:=by rw[hs₁];exact hl
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact evenGuard1113 _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact evenGuard1122 _ _ hu.le hz h222 h123 (hp i).divides j hj
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 by_cases hex:∃w∈H.support,ord w=6∧w.degree=v.degree∧0<w 0
 · obtain⟨w,hw,hwq,hwdeg,hw₀⟩:=hex
   have hn:=cut_ne hw (by omega)
   have hw₃:w 3≤1:=by
    rw[←Clipped.tag_eq]
    exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
   let x:=w-Finsupp.single (0:Fin 4) 1
   have hx:x 0+1=w 0∧x 1=w 1∧x 2=w 2∧x 3=w 3:=by
    simp[x,Finsupp.single_apply];omega
   have hd':x.degree+1=w.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord x=6:=by rw[ord_eq] at hwq ⊢;omega
   have hdiff:pd 0 (cut x H)=cut w H:=by
    unfold cut
    rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
   have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
   have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans (by omega)) hu
   have hlo:5≤x.degree:=by
    by_contra! hhx
    have hodd:x.degree%2=1:=by omega
    rw[deg_eq] at hhx hodd
    rw[ord_eq] at hi
    have hvx:(x 1=0∧x 2=3∧x 3=0)∨(x 1=1∧x 2=1∧x 3=1):=by omega
    apply hn'
    unfold cut
    rcases hvx with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw[a,b,c]
      change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0
      rw[h222]
      exact axisNil _
    rw[a,b,c]
    change iter 0 _ (pd 1 (pd 2 (pd 3 H)))=0
    rw[h123]
    exact axisNil _
   have drop:=drop22 hp hu ht h222 h123 h1113 h1122 x hi (by omega) (by omega) (by omega) hn'
   have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
    (by omega) drop (fun i j _=>beyond hs (drop i) j)
   exact evenAffine (t:=x.degree) hlo (by omega) (by omega) hr
 have hpure:∀y∈H.support,ord y=6→v.degree≤y.degree→y 0=0:=by
  intro y hy he hy'
  by_contra hne
  exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
 have hv0:=hpure v hv hq le_rfl
 have hsmall:v.degree≤6:=by rw[deg_eq];rw[ord_eq] at hq;omega
 have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
  (131071+D.natDegree) ((16-v.degree)/2) (by omega) (pure_drop hp hu ht v hq h₃ hsmall ho hv0 hpure)
 exact evenFlat hsmall ho hr

theorem Trace.oddSixteen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hpair:Bevel.topPair H=3)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hD:D.natDegree≤980):
  let level16:ℕ:=altitude (131071+D.natDegree) H
  1805200≤(∑i,(10-μ i))+(level16+(level16-1787000+1)/2) +
   22*(980-D.natDegree):=by
 intro level16
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1805200≤(∑i,(10-μ i))+(level16+(level16-1787000+1)/2) +
    22*(980-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd3 (H:=980) (h:=D.natDegree) τ.oddSamples (by decide) hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact hc
 have h222:=three22 hu hpair hb
 refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
 · rw[axisCut]
   exact h222
 · intro y hy he
   rw[axisDegree]
   exact(le_totalDegree hy).trans hb
 intro i j hj
 rw[axisCut]
 exact guard222 _ _ hu.le hz (hp i).divides j hj

theorem Trace.oddFifteen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hs:topSlope H≤16∨H.totalDegree≤12)(hD:D.natDegree≤980):
  let level15:ℕ:=altitude (131071+D.natDegree) H
  1804200≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
   22*(980-D.natDegree):=by
 intro level15
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1804200≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
    22*(980-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd3 (H:=980) (h:=D.natDegree) τ.oddSamples (by decide) hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact Odd.lower15 (n:=level15) (w:=980-D.natDegree) hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤7+x.degree)
   (hv:∀i j,j≤7→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1804200≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
    22*(980-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd4 (H:=980) (h:=D.natDegree) τ.oddSamples (by decide) hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard222 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard123 _ _ hu.le hz (hp i).divides j hj
 have hh₀:=tight22 hu ht hs hb h222 h123 ho
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact guard1113 _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact guard1122 _ _ hu.le hz h222 h123 (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hc:=small22 (d:=131071+D.natDegree) (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
  h222 h123 h1113 h1122 v hq hv (by omega) ho hm
 change 1831168≤(∑i,(10-μ i))+level15 at hc
 omega

theorem Trace.oddTwentyTwo(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hs:topSlope H≤16∨H.totalDegree≤12)(hD:D.natDegree≤980):
  let level22:ℕ:=altitude (131071+D.natDegree) H
  let delta22:ℕ:=level22-13*(131071+980)
  1831168≤(∑i,(10-μ i))+(level22+max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
   22*(980-D.natDegree):=by
 intro level22 delta22
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1831168≤(∑i,(10-μ i))+(level22+max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
    22*(980-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.collect3 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact widen3 (b:=980) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤7+x.degree)
   (hv:∀i j,j≤7→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1831168≤(∑i,(10-μ i))+(level22+max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
    22*(980-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.collect4 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact widen4 (b:=980) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard222 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard123 _ _ hu.le hz (hp i).divides j hj
 have hh₀:=tight22 hu ht hs hb h222 h123 ho
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact guard1113 _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact guard1122 _ _ hu.le hz h222 h123 (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hc:=small22 (d:=131071+D.natDegree) (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
  h222 h123 h1113 h1122 v hq hv (by omega) ho hm
 exact widenSmall (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
end Aster71.Swell
end
