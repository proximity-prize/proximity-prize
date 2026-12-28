import ProximityPrize.SubmissionLower.LBudgetU
import ProximityPrize.SubmissionLower.Linear789
set_option Elab.async false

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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem reserve7 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d) :
    1310710 ≤ (∑ i,(7-μ i)) + altitude d H := by
  apply budget7 hi hc hp hu ht hb hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force7_222 _ _ hu.le hz hh
    · exact force7_0222 _ _ hu.le hz hh
    · exact force7_00222 _ _ hu.le hz hh
    · exact force7_000222 _ _ hu.le hz hh
    · exact force7_0000222 _ _ hu.le hz hh
    · exact force7_00000222 _ _ hu.le hz hh
    · exact force7_000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force7_123 _ _ hu.le hz hh
    · exact force7_0123 _ _ hu.le hz hh
    · exact force7_00123 _ _ hu.le hz hh
    · exact force7_000123 _ _ hu.le hz hh
    · exact force7_0000123 _ _ hu.le hz hh
    · exact force7_00000123 _ _ hu.le hz hh
    · exact force7_000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force7_1122 _ _ hu.le hz hh
    · exact force7_01122 _ _ hu.le hz hh
    · exact force7_001122 _ _ hu.le hz hh
    · exact force7_0001122 _ _ hu.le hz hh
    · exact force7_00001122 _ _ hu.le hz hh
    · exact force7_000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force7_1113 _ _ hu.le hz hh
    · exact force7_01113 _ _ hu.le hz hh
    · exact force7_001113 _ _ hu.le hz hh
    · exact force7_0001113 _ _ hu.le hz hh
    · exact force7_00001113 _ _ hu.le hz hh
    · exact force7_000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact force7_11112 _ _ hu.le hz hh
    · exact force7_011112 _ _ hu.le hz hh
    · exact force7_0011112 _ _ hu.le hz hh
    · exact force7_00011112 _ _ hu.le hz hh
    · exact force7_000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤3 := by omega
    interval_cases x 0
    · exact force7_111111 _ _ hu.le hz hh
    · exact force7_0111111 _ _ hu.le hz hh
    · exact force7_00111111 _ _ hu.le hz hh
    · exact force7_000111111 _ _ hu.le hz hh
theorem reserve8 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d) :
    1441781 ≤ (∑ i,(8-μ i)) + altitude d H := by
  apply budget8 hi hc hp hu ht hb hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force8_222 _ _ hu.le hz hh
    · exact force8_0222 _ _ hu.le hz hh
    · exact force8_00222 _ _ hu.le hz hh
    · exact force8_000222 _ _ hu.le hz hh
    · exact force8_0000222 _ _ hu.le hz hh
    · exact force8_00000222 _ _ hu.le hz hh
    · exact force8_000000222 _ _ hu.le hz hh
    · exact force8_0000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force8_123 _ _ hu.le hz hh
    · exact force8_0123 _ _ hu.le hz hh
    · exact force8_00123 _ _ hu.le hz hh
    · exact force8_000123 _ _ hu.le hz hh
    · exact force8_0000123 _ _ hu.le hz hh
    · exact force8_00000123 _ _ hu.le hz hh
    · exact force8_000000123 _ _ hu.le hz hh
    · exact force8_0000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force8_1122 _ _ hu.le hz hh
    · exact force8_01122 _ _ hu.le hz hh
    · exact force8_001122 _ _ hu.le hz hh
    · exact force8_0001122 _ _ hu.le hz hh
    · exact force8_00001122 _ _ hu.le hz hh
    · exact force8_000001122 _ _ hu.le hz hh
    · exact force8_0000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force8_1113 _ _ hu.le hz hh
    · exact force8_01113 _ _ hu.le hz hh
    · exact force8_001113 _ _ hu.le hz hh
    · exact force8_0001113 _ _ hu.le hz hh
    · exact force8_00001113 _ _ hu.le hz hh
    · exact force8_000001113 _ _ hu.le hz hh
    · exact force8_0000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force8_11112 _ _ hu.le hz hh
    · exact force8_011112 _ _ hu.le hz hh
    · exact force8_0011112 _ _ hu.le hz hh
    · exact force8_00011112 _ _ hu.le hz hh
    · exact force8_000011112 _ _ hu.le hz hh
    · exact force8_0000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact force8_111111 _ _ hu.le hz hh
    · exact force8_0111111 _ _ hu.le hz hh
    · exact force8_00111111 _ _ hu.le hz hh
    · exact force8_000111111 _ _ hu.le hz hh
    · exact force8_0000111111 _ _ hu.le hz hh
theorem reserve9 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d) :
    1572852 ≤ (∑ i,(9-μ i)) + altitude d H := by
  apply budget9 hi hc hp hu ht hb hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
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
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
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
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force9_1122 _ _ hu.le hz hh
    · exact force9_01122 _ _ hu.le hz hh
    · exact force9_001122 _ _ hu.le hz hh
    · exact force9_0001122 _ _ hu.le hz hh
    · exact force9_00001122 _ _ hu.le hz hh
    · exact force9_000001122 _ _ hu.le hz hh
    · exact force9_0000001122 _ _ hu.le hz hh
    · exact force9_00000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force9_1113 _ _ hu.le hz hh
    · exact force9_01113 _ _ hu.le hz hh
    · exact force9_001113 _ _ hu.le hz hh
    · exact force9_0001113 _ _ hu.le hz hh
    · exact force9_00001113 _ _ hu.le hz hh
    · exact force9_000001113 _ _ hu.le hz hh
    · exact force9_0000001113 _ _ hu.le hz hh
    · exact force9_00000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force9_11112 _ _ hu.le hz hh
    · exact force9_011112 _ _ hu.le hz hh
    · exact force9_0011112 _ _ hu.le hz hh
    · exact force9_00011112 _ _ hu.le hz hh
    · exact force9_000011112 _ _ hu.le hz hh
    · exact force9_0000011112 _ _ hu.le hz hh
    · exact force9_00000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force9_111111 _ _ hu.le hz hh
    · exact force9_0111111 _ _ hu.le hz hh
    · exact force9_00111111 _ _ hu.le hz hh
    · exact force9_000111111 _ _ hu.le hz hh
    · exact force9_0000111111 _ _ hu.le hz hh
    · exact force9_00000111111 _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
