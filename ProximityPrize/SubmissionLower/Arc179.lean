import ProximityPrize.SubmissionLower.Arc178
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterSmallRows71 -/
section
/-! Positive exact surplus for the bounded short interpolant through degree 131950. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Shoal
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
  if d ≤ 21 then
    loop (fun c => loop (fun b => g b c d) (77-3*d-2*c+1)) ((77-3*d)/2+1) else 0

def shortCols (d : ℕ) := shortRow (rowCols 187 131950 (139*178450)) d
def shortFees (d : ℕ) := shortRow (rowFee 187 77 21 139) d

set_option maxHeartbeats 3500000
theorem sr0 : shortCols 0 = 2341969552000 ∧ shortFees 0 = 7904171 := by decide +kernel
theorem sr1 : shortCols 1 = 2180285834950 ∧ shortFees 1 = 7483843 := by decide +kernel
theorem sr2 : shortCols 2 = 2022791061900 ∧ shortFees 2 = 7064791 := by decide +kernel
theorem sr3 : shortCols 3 = 1871074248750 ∧ shortFees 3 = 6652894 := by decide +kernel
theorem sr4 : shortCols 4 = 1723718679650 ∧ shortFees 4 = 6241922 := by decide +kernel
theorem sr5 : shortCols 5 = 1582337779200 ∧ shortFees 5 = 5838256 := by decide +kernel
theorem sr6 : shortCols 6 = 1445499263500 ∧ shortFees 6 = 5435742 := by decide +kernel
theorem sr7 : shortCols 7 = 1314841097800 ∧ shortFees 7 = 5041281 := by decide +kernel
theorem sr8 : shortCols 8 = 1188915298200 ∧ shortFees 8 = 4648777 := by decide +kernel
theorem sr9 : shortCols 9 = 1069384502550 ∧ shortFees 9 = 4265669 := by decide +kernel
theorem sr10 : shortCols 10 = 954784895000 ∧ shortFees 10 = 3885901 := by decide +kernel
theorem sr11 : shortCols 11 = 846803917950 ∧ shortFees 11 = 3517468 := by decide +kernel
theorem sr12 : shortCols 12 = 743961791650 ∧ shortFees 12 = 3154336 := by decide +kernel
theorem sr13 : shortCols 13 = 647970895000 ∧ shortFees 13 = 2805074 := by decide +kernel
theorem sr14 : shortCols 14 = 557335352400 ∧ shortFees 14 = 2463652 := by decide +kernel
theorem sr15 : shortCols 15 = 473792611200 ∧ shortFees 15 = 2139231 := by decide +kernel
theorem sr16 : shortCols 16 = 395830568000 ∧ shortFees 16 = 1825767 := by decide +kernel
theorem sr17 : shortCols 17 = 325211870550 ∧ shortFees 17 = 1533031 := by decide +kernel
theorem sr18 : shortCols 18 = 260408055700 ∧ shortFees 18 = 1254951 := by decide +kernel
theorem sr19 : shortCols 19 = 203207103550 ∧ shortFees 19 = 1001934 := by decide +kernel
theorem sr20 : shortCols 20 = 152064059250 ∧ shortFees 20 = 767866 := by decide +kernel
theorem sr21 : shortCols 21 = 108792367200 ∧ shortFees 21 = 563808 := by decide +kernel
theorem sr22 : shortCols 22 = 0 ∧ shortFees 22 = 0 := by decide +kernel
theorem sr23 : shortCols 23 = 0 ∧ shortFees 23 = 0 := by decide +kernel
theorem sr24 : shortCols 24 = 0 ∧ shortFees 24 = 0 := by decide +kernel
theorem sr25 : shortCols 25 = 0 ∧ shortFees 25 = 0 := by decide +kernel
def shortValues : List (ℕ × ℕ) := [
  (2341969552000,7904171),
  (2180285834950,7483843),
  (2022791061900,7064791),
  (1871074248750,6652894),
  (1723718679650,6241922),
  (1582337779200,5838256),
  (1445499263500,5435742),
  (1314841097800,5041281),
  (1188915298200,4648777),
  (1069384502550,4265669),
  (954784895000,3885901),
  (846803917950,3517468),
  (743961791650,3154336),
  (647970895000,2805074),
  (557335352400,2463652),
  (473792611200,2139231),
  (395830568000,1825767),
  (325211870550,1533031),
  (260408055700,1254951),
  (203207103550,1001934),
  (152064059250,767866),
  (108792367200,563808),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]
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
    rows 77 21 g = loop data 26 := by
  unfold rows
  rw [show 77/3+1=26 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join_short {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+194563390) :
    a = 262144*b+194563390 := by rw [ha,hb,he]

theorem surplus :
    columns 187 77 21 131950 (139*178450) =
      262144*cost 187 77 21 139 + 194563390 := by
  have hc := table_eq (rowCols 187 131950 (139*178450)) storedCols
    (fun i hi => (short_values i hi).1)
  have hf := table_eq (rowFee 187 77 21 139) storedFees
    (fun i hi => (short_values i hi).2)
  have hc' := (rows_cols (show 0 < 131950 by decide) 187 77 21 (139*178450)).symm.trans hc
  have hf' := (rows_fee 187 77 21 139).symm.trans hf
  exact join_short hc' hf' (by decide +kernel)

theorem small_pick {ι : Type} [Fintype ι] (pin msg : ι → k) (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 139 187 77 21 131950 (139*178450),F ≠ 0 := by
  apply pick
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.Shoal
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
theorem shoal_seed (ρ : K →+* k) (fam : Family) (hcount : 245500000000000000 = fam.labels.card) (ht : Fits fam 131950) :
    ∃ F : Form k,Seed fam (fieldJet E ρ fam) F ∧ F.totalDegree ≤ 187 ∧ Raw.index F ≤ 77 := by
  obtain ⟨F,hF,hn⟩ := Shoal.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 21 ≤ 77) hb)
  refine ⟨F,⟨hn,by omega,by omega,?_,?_,hcount⟩,hd,hi⟩
  · refine lt_of_le_of_lt (altitude_iff.mpr ?_) (by decide : 25000000 < 145*178450)
    intro x hx
    have hu := altitude_iff.mp hh.le x hx
    have hx' := le_totalDegree hx
    omega
  intro z hz
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46500) hz (ht z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha
end Aster71.Contact
end
end
