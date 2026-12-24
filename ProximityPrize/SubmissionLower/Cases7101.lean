import ProximityPrize.SubmissionLower.ChordJet7101
import ProximityPrize.SubmissionLower.SupplyShort7101
import ProximityPrize.SubmissionLower.SupplyLong7101

/- Remaining chord estimate, by excess interval. The two large supports
   produce actual polynomials, without assuming the factor estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock7101
open Geometry Finset Koala73.Protocol Filtration
open Filtration.Third7101 Pivot7101.Tail
open scoped Classical

def Contact (g : Decoders) (t : Finset K) (W B s : ℕ) : Prop :=
  ∃ f : Forms, f ≠ 0 ∧ cap W B f ∧
    ∀ x ∈ strand 3 g '' (t : Set K), f ∈ thick x s

def Near (g : Decoders) (t : Finset K) : Prop :=
  Contact g t 3300 8082 72 ∧ Contact g t 3299 7652 74 ∧ Contact g t 6891 15988 156

theorem near {r : I → K} {g F : Decoders} {t : Finset K} {a : ℕ}
    {w : K} {B V : Polynomial K} (h : Chord r g t B V F a w)
    (hm : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card)
    (ha : a < B.natDegree) (hs : B.natDegree ≤ a+940)
    (jets : Jets g t (131071+B.natDegree-a)) : Near g t := by
  have hg : Sprig7101 r g t 132011 := ⟨h.inj, fun z hz => (h.degree z hz).trans (by omega)⟩
  exact ⟨jets 71 (below941 (by omega) (by omega)),
    Short.interpolant hg hm, Long.interpolant hg hm⟩

def RangeBound (lo hi : ℕ) (Q : Decoders → Finset K → Prop) : Prop :=
  ∀ (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K) (F : Decoders)
    (a : ℕ) (w : K), Chord r g t B V F a w → 186150464405449706 ≤ t.card →
    (∀ z ∈ t, 178460 ≤ (marks r (g z)).card) →
    B.natDegree + a ≤ 11219 → a + lo ≤ B.natDegree → B.natDegree ≤ a + hi →
    Jets g t (131071+B.natDegree-a) → Q g t → False

abbrev Range (lo hi : ℕ) := RangeBound lo hi (fun _ _ => True)

theorem by_ranges (small : RangeBound 1 940 Near)
    (middle : Range 941 1154) (high : Range 1155 5310)
    (terminal : Range 5311 11219) : WithJets := by
  intro r g t B V F a w h ht hm ha hb jets
  by_cases hs : B.natDegree ≤ a+940
  · exact small r g t B V F a w h ht hm hb (by omega) hs jets (near h hm ha hs jets)
  by_cases h₁ : B.natDegree ≤ a+1154
  · exact middle r g t B V F a w h ht hm hb (by omega) h₁ jets trivial
  by_cases h₂ : B.natDegree ≤ a+5310
  · exact high r g t B V F a w h ht hm hb (by omega) h₂ jets trivial
  exact terminal r g t B V F a w h ht hm hb (by omega) (by omega) jets trivial
end Koala73.Slices.Orbit.Hemlock7101
end
