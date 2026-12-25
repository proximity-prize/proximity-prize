import ProximityPrize.SubmissionLower.Arc038
import ProximityPrize.SubmissionLower.Arc039
import ProximityPrize.SubmissionLower.Arc040
import ProximityPrize.SubmissionLower.Arc041
import ProximityPrize.SubmissionLower.Arc042
import ProximityPrize.SubmissionLower.Arc043
import ProximityPrize.SubmissionLower.Arc044
import ProximityPrize.SubmissionLower.Arc045
import ProximityPrize.SubmissionLower.Arc046
import ProximityPrize.SubmissionLower.Arc047
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def garden (b u : ℕ) :=
  (u=3 ∧ 10≤b ∧ b≤13) ∨ (u=4 ∧ 5≤b ∧ b≤16) ∨
  (u=5 ∧ 2≤b ∧ b≤18) ∨ (u=6 ∧ 2≤b ∧ b≤20) ∨
  (u=7 ∧ 3≤b ∧ b≤22) ∨ (u=8 ∧ 3≤b ∧ b≤23) ∨ (u=9 ∧ 11≤b ∧ b≤20)

def crest (b u : ℕ) :=
  68 ≤ u ∧ u ≤ 83 ∧ u ≤ 3*b ∧ b ≤ 194 ∧ (edge u ≤ b ∨ (u=83 ∧ b≤32))

theorem routes {b u : ℕ} (p : remaining b u) :
    garden b u ∨ crest b u ∨ graphI b u (primary.price u) true ∨
      Contact.GridCertificate 131944 b u (primary.price u) := by
  obtain ⟨⟨hl,hu,hb,hx⟩,hp⟩ := p
  rcases hp with he | ⟨he,hj⟩
  · interval_cases u
    · have h : broad.limit 3 = 38 := by decide +kernel
      rw [h] at hx
      have hm : 1 ≤ b := by omega
      by_cases hg : b < 10
      · right; right; left; interval_cases b <;> decide +kernel
      by_cases hg' : b ≤ 13
      · left;unfold garden;omega
      right;right;right
      interval_cases b
      · exact box3_14
      · exact box3_15
      · exact box3_16
      · exact box3_17
      · exact box3_18
      · exact box3_19
      · exact box3_20
      · exact box3_21
      · exact box3_22
      · exact box3_23
      · exact box3_24
      · exact box3_25
      · exact box3_26
      · exact box3_27
      · exact box3_28
      · exact box3_29
      · exact box3_30
      · exact box3_31
      · exact box3_32
      · exact box3_33
      · exact box3_34
      · exact box3_35
      · exact box3_36
      · exact box3_37
      · exact box3_38
    · have h : broad.limit 4 = 35 := by decide +kernel
      rw [h] at hx
      have hm : 2 ≤ b := by omega
      by_cases hg : b < 5
      · right; right; left; interval_cases b <;> decide +kernel
      by_cases hg' : b ≤ 16
      · left;unfold garden;omega
      right;right;right
      interval_cases b
      · exact box4_17
      · exact box4_18
      · exact box4_19
      · exact box4_20
      · exact box4_21
      · exact box4_22
      · exact box4_23
      · exact box4_24
      · exact box4_25
      · exact box4_26
      · exact box4_27
      · exact box4_28
      · exact box4_29
      · exact box4_30
      · exact box4_31
      · exact box4_32
      · exact box4_33
      · exact box4_34
      · exact box4_35
    · have h : broad.limit 5 = 33 := by decide +kernel
      rw [h] at hx
      have hm : 2 ≤ b := by omega
      by_cases hg' : b ≤ 18
      · left;unfold garden;omega
      right;right;right
      interval_cases b
      · exact box5_19
      · exact box5_20
      · exact box5_21
      · exact box5_22
      · exact box5_23
      · exact box5_24
      · exact box5_25
      · exact box5_26
      · exact box5_27
      · exact box5_28
      · exact box5_29
      · exact box5_30
      · exact box5_31
      · exact box5_32
      · exact box5_33
    · have h : broad.limit 6 = 31 := by decide +kernel
      rw [h] at hx
      have hm : 2 ≤ b := by omega
      by_cases hg' : b ≤ 20
      · left;unfold garden;omega
      right;right;right
      interval_cases b
      · exact box6_21
      · exact box6_22
      · exact box6_23
      · exact box6_24
      · exact box6_25
      · exact box6_26
      · exact box6_27
      · exact box6_28
      · exact box6_29
      · exact box6_30
      · exact box6_31
    · have h : broad.limit 7 = 28 := by decide +kernel
      rw [h] at hx
      have hm : 3 ≤ b := by omega
      by_cases hg' : b ≤ 22
      · left;unfold garden;omega
      right;right;right
      interval_cases b
      · exact box7_23
      · exact box7_24
      · exact box7_25
      · exact box7_26
      · exact box7_27
      · exact box7_28
    · have h : broad.limit 8 = 25 := by decide +kernel
      rw [h] at hx
      have hm : 3 ≤ b := by omega
      by_cases hg' : b ≤ 23
      · left;unfold garden;omega
      right;right;right
      interval_cases b
      · exact box8_24
      · exact box8_25
    · have h : broad.limit 9 = 20 := by decide +kernel
      rw [h] at hx
      have hm : 3 ≤ b := by omega
      by_cases hh : 11 ≤ b
      · left; unfold garden; omega
      right;right;right
      interval_cases b
      · exact box9_3
      · exact box9_4
      · exact box9_5
      · exact box9_6
      · exact box9_7
      · exact box9_8
      · exact box9_9
      · exact box9_10
    · have h : broad.limit 10 = 14 := by decide +kernel
      rw [h] at hx
      have hm : 4 ≤ b := by omega
      right;right;right
      interval_cases b
      · exact box10_4
      · exact box10_5
      · exact box10_6
      · exact box10_7
      · exact box10_8
      · exact box10_9
      · exact box10_10
      · exact box10_11
      · exact box10_12
      · exact box10_13
      · exact box10_14
    · have h : broad.limit 11 = 7 := by decide +kernel
      rw [h] at hx
      have hm : 4 ≤ b := by omega
      right;right;right
      interval_cases b
      · exact box11_4
      · exact box11_5
      · exact box11_6
      · exact box11_7
  · right;left
    have hz : broad.limit u = 194 := by interval_cases u <;> decide +kernel
    exact ⟨he,hu,hb,by omega,hj⟩
end Aster71.Tests
end

/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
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

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

open Tests
theorem confined (ρ : K →+* k) (fam : Family) (hcount : 245350000000000000 = fam.labels.card) :
    ∃ R H, Source ρ fam R E ∧ First fam (fieldJet E ρ fam) R H ∧
      (garden H.totalDegree (Raw.index H) ∨ crest H.totalDegree (Raw.index H)) := by
  obtain ⟨R,H,g,h⟩ := alternatives (E:=E) Biv.sources ρ fam hcount
  obtain ⟨q⟩ := g.table
  refine ⟨R,H,g,h,?_⟩
  rcases routes (h.remaining g.seed q) with h₁|h₁|h₁|h₁
  · exact Or.inl h₁
  · exact Or.inr h₁
  · exact (h.toRich.reject q g.seed (graph_sound h₁)).elim
  · exact (grid_reject g h.toRich h₁ le_rfl (fun _ hz => fam.degree hz)).elim
end Aster71.Contact
end
end
