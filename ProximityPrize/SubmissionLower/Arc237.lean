import ProximityPrize.SubmissionLower.Arc228
import ProximityPrize.SubmissionLower.Arc230
import ProximityPrize.SubmissionLower.Arc231
import ProximityPrize.SubmissionLower.Arc232
import ProximityPrize.SubmissionLower.Arc233
import ProximityPrize.SubmissionLower.Arc234
import ProximityPrize.SubmissionLower.Arc235
import ProximityPrize.SubmissionLower.Arc236
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Tests.Grove
theorem Trace.grove (fit : Contact.Fits fam 131961) (τ : Trace ρ fam D S) (src : Inlet ρ fam R E)
    (h : First fam jets R H) (pick : ShortPick fam jets R H)
    (hA : R.totalDegree ≤ 184) (hi : Raw.index R ≤ 77)
    (hh : PrimeCase fam jets R H) (cut : D.natDegree ≤ 890) : False := by
  by_cases he : D.natDegree ≤ Bank.level H.totalDegree (Raw.index H)
  · exact τ.halt src hh (bounds hh.band).2.2.2.1 he
  have hw : ((H.totalDegree=10 ∨ H.totalDegree=11 ∨ H.totalDegree=12) ∧ Raw.index H=5) ∨
      ((H.totalDegree=8 ∨ H.totalDegree=9 ∨ H.totalDegree=10 ∨ H.totalDegree=11 ∨ H.totalDegree=12 ∨ H.totalDegree=13) ∧ Raw.index H=6) ∨
      (H.totalDegree=13 ∧ Raw.index H=5) := by
    have bad : Bank.level H.totalDegree (Raw.index H) < 890 := by omega
    unfold Bank.level at bad
    split_ifs at bad <;> omega
  have port : GrovePole.Plan H.totalDegree (Raw.index H) ∧
      GrovePole.groveIncome H.totalDegree (Raw.index H) < (hits fam jets H).card := by
    rcases hw with ⟨hb,hu⟩|⟨hb,hu⟩|⟨hb,hu⟩
    · exfalso
      obtain ⟨q⟩ := src.table
      rcases hb with hb|hb|hb
      · have g := Inlet.grovePruned (W:=sprout222) (next:=follow 10) (n:=101800000000000000)
          fit hA hi src h pick hh (by decide +kernel) Pass222.sprout222_checked
          (fun e v => (lastStem _ _).property) (by rw [hb,hu];decide +kernel)
        exact g.reject q src.seed (graph_sound (by rw [hb,hu];decide +kernel))
      · have g := Inlet.grovePruned (W:=sprout222) (next:=follow 11) (n:=115200000000000000)
          fit hA hi src h pick hh (by decide +kernel) Pass222.sprout222_checked
          (fun e v => (lastStem _ _).property) (by rw [hb,hu];decide +kernel)
        exact g.reject q src.seed (graph_sound (by rw [hb,hu];decide +kernel))
      · have g := Inlet.grovePruned (W:=sprout223) (next:=follow 12) (n:=128500000000000000)
          fit hA hi src h pick hh (by decide +kernel) Pass223.sprout223_checked
          (fun e v => (lastStem _ _).property) (by rw [hb,hu];decide +kernel)
        exact g.reject q src.seed (graph_sound (by rw [hb,hu];decide +kernel))
    · rcases hb with hb|hb|hb|hb|hb|hb
      · have inc := hh.large
        rw [hb,hu] at inc ⊢
        exact ⟨GrovePole.sailPlan6_8,inc⟩
      · have inc := hh.large
        rw [hb,hu] at inc ⊢
        exact ⟨GrovePole.sailPlan6_9,inc⟩
      · have g := Inlet.grovePruned (W:=sprout225) (next:=follow 10) (n:=129000000000000000)
          fit hA hi src h pick hh (by decide +kernel) Pass225.sprout225_checked
          (fun e v => (lastStem _ _).property) (by rw [hb,hu];decide +kernel)
        rw [hb,hu]
        exact ⟨GrovePole.sailPlan6_10,g.large⟩
      · have inc := hh.large
        rw [hb,hu] at inc ⊢
        exact ⟨GrovePole.sailPlan6_11,inc⟩
      · have g := Inlet.grovePruned (W:=sprout225) (next:=follow 12) (n:=129000000000000000)
          fit hA hi src h pick hh (by decide +kernel) Pass225.sprout225_checked
          (fun e v => (lastStem _ _).property) (by rw [hb,hu];decide +kernel)
        rw [hb,hu]
        exact ⟨GrovePole.sailPlan6_12,g.large⟩
      · have inc := hh.large
        rw [hb,hu] at inc ⊢
        exact ⟨GrovePole.sailPlan6_13,inc⟩
    · have g := Inlet.grovePruned (W:=sprout224) (next:=follow 13) (n:=129000000000000000)
        fit hA hi src h pick hh (by decide +kernel) Pass224.sprout224_checked
        (fun e v => (lastStem _ _).property) (by rw [hb,hu];decide +kernel)
      rw [hb,hu]
      exact ⟨GrovePole.sailPlan5_13,g.large⟩
  obtain ⟨port,large⟩ := port
  have hu := (bounds hh.band).2.2.2.1
  let d := 131071+D.natDegree
  have hd : d≤132011 := (Nat.add_le_add_left τ.short 131071)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178460 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich src he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := port
  obtain ⟨m,e,δ,he,hallow,hF⟩ := hfund D.natDegree (altitude d H)
    cut (altitude_degree d hh.prime.ne_zero) hL
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Banner.interpolate hh.toAtom τ.positive
    (π:=S.swap l) (fun P hv => S.stable P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := src.table
  exact GrovePole.reject hh.full table large hh.band (hh.toAtom.short src.seed) hh.mixed hφ hf
    ρ h₀ hroof p (hs n hn) cut he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end
end
