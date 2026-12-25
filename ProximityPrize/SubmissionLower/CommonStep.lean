import ProximityPrize.SubmissionLower.Arc029
set_option Elab.async true
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

/-- A prime of high degree but small index leaves little room for the
index of the complementary factor. Charge these primes separately. -/
theorem low_index_spread (W V : Trial) {cut level : ℕ} (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (hb : R.totalDegree ≤ a) (hu : index R ≤ w) (hc : W.c ≤ V.c)
    (h : ∀ H, Atom R H → (locus y T H).card ≤ W.price (index H) ∨
      index H ≤ level ∧ cut ≤ H.totalDegree ∧ (locus y T H).card ≤ V.price (index H)) :
    (locus y T R).card ≤ a + max (W.price w) (V.price (level + 3*(a-cut))) := by
  by_cases hs : index R ≤ level + 3*(a-cut)
  · refine (spread V hr hj ?_).trans (Nat.add_le_add hb
      ((V.price_mono hs).trans (le_max_right ..)))
    intro H hH
    rcases h H hH with h₁|h₂
    · exact h₁.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    · exact h₂.2.2
  refine (spread W hr hj ?_).trans (Nat.add_le_add hb
    ((W.price_mono hu).trans (le_max_left ..)))
  intro H hH
  rcases h H hH with h₁|⟨h₁,h₂,_⟩
  · exact h₁
  exfalso
  apply hs
  obtain ⟨G,rfl⟩ := hH.divides
  have hf := left_ne_zero_of_mul hr
  have hg := right_ne_zero_of_mul hr
  rw [totalDegree_mul_of_isDomain hf hg] at hb
  rw [index_mul hf hg]
  have := index_le_degree G
  omega

theorem step930 (hr : R ≠ 0) (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (hb : R.totalDegree ≤ 198) (hu : index R ≤ 85)
    (h : ∀ H, Atom R H → (locus y T H).card ≤ 288 * index H * 10000000000000 ∨
      index H ≤ 3 ∧ 185 ≤ H.totalDegree ∧ (locus y T H).card ≤ 370 * index H * 10000000000000) :
    (locus y T R).card < 245700000000000000 :=
  lt_of_le_of_lt (low_index_spread ⟨288,0,0,0,[]⟩ ⟨370,0,0,0,[]⟩
    (cut:=185) (level:=3) hr hj hb hu (by decide) h)
    (by decide +kernel)
end Aster71.Raw
end
end
