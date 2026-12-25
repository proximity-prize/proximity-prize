import ProximityPrize.SubmissionLower.Arc038
import ProximityPrize.SubmissionLower.Arc039
import ProximityPrize.SubmissionLower.Arc040
import ProximityPrize.SubmissionLower.Arc041
import ProximityPrize.SubmissionLower.Arc042
import ProximityPrize.SubmissionLower.Arc043
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def garden (b u : ℕ) :=
  (u=3 ∧ 12≤b ∧ b≤13) ∨ (u=4 ∧ 6≤b ∧ b≤16) ∨ (u=5 ∧ 2≤b ∧ b≤18) ∨ (u=6 ∧ 2≤b ∧ b≤20) ∨ (u=7 ∧ 3≤b ∧ b≤22) ∨ (u=8 ∧ 3≤b ∧ b≤23) ∨ (u=9 ∧ 3≤b ∧ b≤22) ∨ (u=10 ∧ 6≤b ∧ b≤15)

def crest (_ _ : ℕ) : Prop := False

theorem routes {b u : ℕ} (p : remaining b u) :
    garden b u ∨ crest b u ∨ graphI b u (primary.price u) true ∨
      Contact.GridCertificate 131996 b u (primary.price u) := by
  obtain ⟨⟨hl,hu,hb,hx⟩,h11⟩ := p
  interval_cases u
  · have h : broad.limit 3 = 40 := by decide +kernel
    rw [h] at hx
    have hm : 1 ≤ b := by omega
    by_cases hg : b ≤ 11
    · right; right; left; interval_cases b <;> decide +kernel
    by_cases hg' : 12 ≤ b ∧ b ≤ 13
    · left; unfold garden; omega
    right; right; right
    have hlo : 14 ≤ b := by omega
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
    · exact box3_39
    · exact box3_40
  · have h : broad.limit 4 = 36 := by decide +kernel
    rw [h] at hx
    have hm : 2 ≤ b := by omega
    by_cases hg : b ≤ 5
    · right; right; left; interval_cases b <;> decide +kernel
    by_cases hg' : 6 ≤ b ∧ b ≤ 16
    · left; unfold garden; omega
    right; right; right
    have hlo : 17 ≤ b := by omega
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
    · exact box4_36
  · have h : broad.limit 5 = 34 := by decide +kernel
    rw [h] at hx
    have hm : 2 ≤ b := by omega
    by_cases hg' : 2 ≤ b ∧ b ≤ 18
    · left; unfold garden; omega
    right; right; right
    have hlo : 19 ≤ b := by omega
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
    · exact box5_34
  · have h : broad.limit 6 = 32 := by decide +kernel
    rw [h] at hx
    have hm : 2 ≤ b := by omega
    by_cases hg' : 2 ≤ b ∧ b ≤ 20
    · left; unfold garden; omega
    right; right; right
    have hlo : 21 ≤ b := by omega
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
    · exact box6_32
  · have h : broad.limit 7 = 29 := by decide +kernel
    rw [h] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg' : 3 ≤ b ∧ b ≤ 22
    · left; unfold garden; omega
    right; right; right
    have hlo : 23 ≤ b := by omega
    interval_cases b
    · exact box7_23
    · exact box7_24
    · exact box7_25
    · exact box7_26
    · exact box7_27
    · exact box7_28
    · exact box7_29
  · have h : broad.limit 8 = 26 := by decide +kernel
    rw [h] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg' : 3 ≤ b ∧ b ≤ 23
    · left; unfold garden; omega
    right; right; right
    have hlo : 24 ≤ b := by omega
    interval_cases b
    · exact box8_24
    · exact box8_25
    · exact box8_26
  · have h : broad.limit 9 = 22 := by decide +kernel
    rw [h] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg' : 3 ≤ b ∧ b ≤ 22
    · left; unfold garden; omega
    omega
  · have h : broad.limit 10 = 16 := by decide +kernel
    rw [h] at hx
    have hm : 4 ≤ b := by omega
    by_cases hg' : 6 ≤ b ∧ b ≤ 15
    · left; unfold garden; omega
    right; right; right
    rcases (show b = 4 ∨ b = 5 ∨ b = 16 by omega) with rfl | rfl | rfl
    · exact box10_4
    · exact box10_5
    · exact box10_16
  · have h : broad.limit 11 = 9 := by decide +kernel
    rw [h] at hx
    have hm : 4 ≤ b := by omega
    right; right; right
    interval_cases b
    · exact box11_4
    · exact box11_5
    · exact box11_6
    · exact box11_7
    · exact box11_8
    · exact box11_9
end Aster71.Tests
end

section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {E : Type} [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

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
