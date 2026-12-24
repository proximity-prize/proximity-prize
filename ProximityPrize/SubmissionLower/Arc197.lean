import ProximityPrize.SubmissionLower.Arc196
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterSmallRows71 -/
section
/-! Positive exact surplus for the bounded short interpolant through degree 131848. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Brook
open Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def shortRow (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 18 then
    loop (fun c => loop (fun b => g b c d) (67-3*d-2*c+1)) ((67-3*d)/2+1) else 0

def shortCols (d : ℕ) := shortRow (rowCols 164 131848 (122*178460)) d
def shortFees (d : ℕ) := shortRow (rowFee 164 67 18 122) d

set_option maxHeartbeats 3500000
theorem sr0 : shortCols 0 = 1385129688320 ∧ shortFees 0 = 4682525 := by decide +kernel
theorem sr1 : shortCols 1 = 1275857548944 ∧ shortFees 1 = 4397563 := by decide +kernel
theorem sr2 : shortCols 2 = 1169851807232 ∧ shortFees 2 = 4113516 := by decide +kernel
theorem sr3 : shortCols 3 = 1068356466600 ∧ shortFees 3 = 3834990 := by decide +kernel
theorem sr4 : shortCols 4 = 970280954608 ∧ shortFees 4 = 3557186 := by decide +kernel
theorem sr5 : shortCols 5 = 876891310488 ∧ shortFees 5 = 3285191 := by decide +kernel
theorem sr6 : shortCols 6 = 787083759800 ∧ shortFees 6 = 3014303 := by decide +kernel
theorem sr7 : shortCols 7 = 702146509440 ∧ shortFees 7 = 2750108 := by decide +kernel
theorem sr8 : shortCols 8 = 620962451120 ∧ shortFees 8 = 2487983 := by decide +kernel
theorem sr9 : shortCols 9 = 544842091248 ∧ shortFees 9 = 2234031 := by decide +kernel
theorem sr10 : shortCols 10 = 472654855840 ∧ shortFees 10 = 1983690 := by decide +kernel
theorem sr11 : shortCols 11 = 405733682664 ∧ shortFees 11 = 1743598 := by decide +kernel
theorem sr12 : shortCols 12 = 342934400192 ∧ shortFees 12 = 1509236 := by decide +kernel
theorem sr13 : shortCols 13 = 285612509400 ∧ shortFees 13 = 1287795 := by decide +kernel
theorem sr14 : shortCols 14 = 232610109368 ∧ shortFees 14 = 1074781 := by decide +kernel
theorem sr15 : shortCols 15 = 185305396128 ∧ shortFees 15 = 877956 := by decide +kernel
theorem sr16 : shortCols 16 = 142526607520 ∧ shortFees 16 = 692837 := by decide +kernel
theorem sr17 : shortCols 17 = 105674766480 ∧ shortFees 17 = 527783 := by decide +kernel
theorem sr18 : shortCols 18 = 73564117760 ∧ shortFees 18 = 378308 := by decide +kernel
theorem sr19 : shortCols 19 = 0 ∧ shortFees 19 = 0 := by decide +kernel
theorem sr20 : shortCols 20 = 0 ∧ shortFees 20 = 0 := by decide +kernel
theorem sr21 : shortCols 21 = 0 ∧ shortFees 21 = 0 := by decide +kernel
theorem sr22 : shortCols 22 = 0 ∧ shortFees 22 = 0 := by decide +kernel
def shortValues : List (ℕ × ℕ) := [(1385129688320, 4682525), (1275857548944, 4397563), (1169851807232, 4113516), (1068356466600, 3834990), (970280954608, 3557186), (876891310488, 3285191), (787083759800, 3014303), (702146509440, 2750108), (620962451120, 2487983), (544842091248, 2234031), (472654855840, 1983690), (405733682664, 1743598), (342934400192, 1509236), (285612509400, 1287795), (232610109368, 1074781), (185305396128, 877956), (142526607520, 692837), (105674766480, 527783), (73564117760, 378308), (0, 0), (0, 0), (0, 0), (0, 0)]
def storedCols (i : ℕ) := (shortValues[i]?.getD (0,0)).1
def storedFees (i : ℕ) := (shortValues[i]?.getD (0,0)).2

theorem short_values (i : ℕ) (hi : i<23) :
    shortCols i = storedCols i ∧ shortFees i = storedFees i := by
  interval_cases i
  · exact sr0
  · exact sr1
  · exact sr2
  · exact sr3
  · exact sr4
  · exact sr5
  · exact sr6
  · exact sr7
  · exact sr8
  · exact sr9
  · exact sr10
  · exact sr11
  · exact sr12
  · exact sr13
  · exact sr14
  · exact sr15
  · exact sr16
  · exact sr17
  · exact sr18
  · exact sr19
  · exact sr20
  · exact sr21
  · exact sr22

theorem table_eq (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<23 → shortRow g i = data i) :
    rows 67 18 g = loop data 23 := by
  unfold rows
  rw [show 67/3+1=23 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join_short {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+75066432) :
    a = 262144*b+75066432 := by rw [ha,hb,he]

theorem surplus :
    columns 164 67 18 131848 (122*178460) =
      262144*cost 164 67 18 122 + 75066432 := by
  have hc := table_eq (rowCols 164 131848 (122*178460)) storedCols
    (fun i hi => (short_values i hi).1)
  have hf := table_eq (rowFee 164 67 18 122) storedFees
    (fun i hi => (short_values i hi).2)
  have hc' := (rows_cols (show 0 < 131848 by decide) 164 67 18 (122*178460)).symm.trans hc
  have hf' := (rows_fee 164 67 18 122).symm.trans hf
  exact join_short hc' hf' (by decide +kernel)

theorem small_pick {ι : Type} [Fintype ι] (pin msg : ι → k) (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 122 164 67 18 131848 (122*178460),F ≠ 0 := by
  apply pick
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.Brook
end
end
section
/-! Sample jets, interpolation order, and the initial physical polynomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}


open ProximityPrize.Benchmark Koala73.Protocol
variable [CharP k 2130706433]
theorem brook_seed (ρ : K →+* k) (fam : Family) (ht : Fits fam 131848) :
    ∃ F : Form k,Seed fam (fieldJet E ρ fam) F ∧ F.totalDegree ≤ 164 ∧ Raw.index F ≤ 67 := by
  obtain ⟨F,hF,hn⟩ := Brook.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 18 ≤ 67) hb)
  refine ⟨F,⟨hn,by omega,by omega,?_,?_⟩,hd,hi⟩
  · refine lt_of_le_of_lt (altitude_iff.mpr ?_) (by decide : 25000000 < 145*178460)
    intro x hx
    have hu := altitude_iff.mp hh.le x hx
    have hx' := le_totalDegree hx
    omega
  intro z hz
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46612) hz (ht z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha
end Aster71.Contact
end
end
