import ProximityPrize.SubmissionLower.Arc202
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterSmallRows71 -/
section
/-! Positive exact surplus for the bounded short interpolant through degree 131961. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.GroveSeed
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
  if d ≤ 22 then
    loop (fun c => loop (fun b => g b c d) (77-3*d-2*c+1)) ((77-3*d)/2+1) else 0

def shortCols (d : ℕ) := shortRow (rowCols 184 131961 (137*178460)) d
def shortFees (d : ℕ) := shortRow (rowFee 184 77 22 137) d

set_option maxHeartbeats 3500000
theorem sr0 : shortCols 0 = 2259213822060 ∧ shortFees 0 = 7612836 := by decide +kernel
theorem sr1 : shortCols 1 = 2103426589533 ∧ shortFees 1 = 7208636 := by decide +kernel
theorem sr2 : shortCols 2 = 1951656006384 ∧ shortFees 2 = 6805779 := by decide +kernel
theorem sr3 : shortCols 3 = 1805435365300 ∧ shortFees 3 = 6409890 := by decide +kernel
theorem sr4 : shortCols 4 = 1663399039236 ∧ shortFees 4 = 6014901 := by decide +kernel
theorem sr5 : shortCols 5 = 1527104374016 ∧ shortFees 5 = 5626933 := by decide +kernel
theorem sr6 : shortCols 6 = 1395170530845 ∧ shortFees 6 = 5240000 := by decide +kernel
theorem sr7 : shortCols 7 = 1269179040645 ∧ shortFees 7 = 4860737 := by decide +kernel
theorem sr8 : shortCols 8 = 1147733720910 ∧ shortFees 8 = 4483222 := by decide +kernel
theorem sr9 : shortCols 9 = 1032440419621 ∧ shortFees 9 = 4114622 := by decide +kernel
theorem sr10 : shortCols 10 = 921887478600 ∧ shortFees 10 = 3749061 := by decide +kernel
theorem sr11 : shortCols 11 = 817705194848 ∧ shortFees 11 = 3394256 := by decide +kernel
theorem sr12 : shortCols 12 = 718466302554 ∧ shortFees 12 = 3044359 := by decide +kernel
theorem sr13 : shortCols 13 = 625825679700 ∧ shortFees 13 = 2707655 := by decide +kernel
theorem sr14 : shortCols 14 = 538340320881 ∧ shortFees 14 = 2378306 := by decide +kernel
theorem sr15 : shortCols 15 = 457689817021 ∧ shortFees 15 = 2065183 := by decide +kernel
theorem sr16 : shortCols 16 = 382415291160 ∧ shortFees 16 = 1762440 := by decide +kernel
theorem sr17 : shortCols 17 = 314221179125 ∧ shortFees 17 = 1479552 := by decide +kernel
theorem sr18 : shortCols 18 = 251632600440 ∧ shortFees 18 = 1210648 := by decide +kernel
theorem sr19 : shortCols 19 = 196378967796 ∧ shortFees 19 = 965832 := by decide +kernel
theorem sr20 : shortCols 20 = 146969265240 ∧ shortFees 20 = 739197 := by decide +kernel
theorem sr21 : shortCols 21 = 105158014288 ∧ shortFees 21 = 541495 := by decide +kernel
theorem sr22 : shortCols 22 = 69437931549 ∧ shortFees 22 = 366765 := by decide +kernel
theorem sr23 : shortCols 23 = 0 ∧ shortFees 23 = 0 := by decide +kernel
theorem sr24 : shortCols 24 = 0 ∧ shortFees 24 = 0 := by decide +kernel
theorem sr25 : shortCols 25 = 0 ∧ shortFees 25 = 0 := by decide +kernel
def shortValues : List (ℕ × ℕ) := [(2259213822060, 7612836), (2103426589533, 7208636), (1951656006384, 6805779), (1805435365300, 6409890), (1663399039236, 6014901), (1527104374016, 5626933), (1395170530845, 5240000), (1269179040645, 4860737), (1147733720910, 4483222), (1032440419621, 4114622), (921887478600, 3749061), (817705194848, 3394256), (718466302554, 3044359), (625825679700, 2707655), (538340320881, 2378306), (457689817021, 2065183), (382415291160, 1762440), (314221179125, 1479552), (251632600440, 1210648), (196378967796, 965832), (146969265240, 739197), (105158014288, 541495), (69437931549, 366765), (0, 0), (0, 0), (0, 0)]
def storedCols (i : ℕ) := (shortValues[i]?.getD (0,0)).1
def storedFees (i : ℕ) := (shortValues[i]?.getD (0,0)).2

theorem short_values (i : ℕ) (hi : i<26) :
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
  · exact sr23
  · exact sr24
  · exact sr25

theorem table_eq (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<26 → shortRow g i = data i) :
    rows 77 22 g = loop data 26 := by
  unfold rows
  rw [show 77/3+1=26 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join_short {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+2389832) :
    a = 262144*b+2389832 := by rw [ha,hb,he]

theorem surplus :
    columns 184 77 22 131961 (137*178460) =
      262144*cost 184 77 22 137 + 2389832 := by
  have hc := table_eq (rowCols 184 131961 (137*178460)) storedCols
    (fun i hi => (short_values i hi).1)
  have hf := table_eq (rowFee 184 77 22 137) storedFees
    (fun i hi => (short_values i hi).2)
  have hc' := (rows_cols (show 0 < 131961 by decide) 184 77 22 (137*178460)).symm.trans hc
  have hf' := (rows_fee 184 77 22 137).symm.trans hf
  exact join_short hc' hf' (by decide +kernel)

theorem small_pick {ι : Type} [Fintype ι] (pin msg : ι → k) (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 137 184 77 22 131961 (137*178460),F ≠ 0 := by
  apply pick
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.GroveSeed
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
theorem groveseed_seed (ρ : K →+* k) (fam : Family) (ht : Fits fam 131961) :
    ∃ F : Form k,Seed fam (fieldJet E ρ fam) F ∧ F.totalDegree ≤ 184 ∧ Raw.index F ≤ 77 := by
  obtain ⟨F,hF,hn⟩ := GroveSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 22 ≤ 77) hb)
  refine ⟨F,⟨hn,by omega,by omega,?_,?_⟩,hd,hi⟩
  · refine lt_of_le_of_lt (altitude_iff.mpr ?_) (by decide : 25000000 < 145*178460)
    intro x hx
    have hu := altitude_iff.mp hh.le x hx
    have hx' := le_totalDegree hx
    omega
  intro z hz
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46499) hz (ht z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha
end Aster71.Contact
end
end
