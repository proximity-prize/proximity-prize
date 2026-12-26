import ProximityPrize.SubmissionLower.Arc180
import ProximityPrize.SubmissionLower.Arc116
import ProximityPrize.SubmissionLower.Slateord9_9
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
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

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}

namespace Inlet

theorem sixth (h : Rich fam jets R H n) (hv : Raw.index H = 6)
    (he : 2 ≤ H.totalDegree) (he' : H.totalDegree ≤ 5)
    (none : ∀ G, ¬ PrimeCase fam jets R G) :
    (hits fam jets H).card ≤ income H.totalDegree (Raw.index H) := by
  by_contra! hi
  have hn : narrow H.totalDegree (Raw.index H) := by unfold narrow;omega
  apply none H
  refine ⟨⟨h.toAtom,h.full,hi⟩,⟨Or.inl hn,by omega⟩,fun hu => ?_,?_⟩
  · omega
  exact (priced_base hn).2.2.2.sound


theorem short_branch (src : Source ρ fam R E) (fit : Fits fam 132038)
    (τ : Swell.Trace ρ fam D S)
    (hit : ∃ H, Excess fam jets R 1 H primary ∧
      (Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H))) :
    ∃ H, Inlet ρ fam R E ∧ PrimeCase fam jets R H := by
  have g : Inlet ρ fam R E := ⟨src.seed,fit,src.table⟩
  by_cases halt : ∃ G, PrimeCase fam jets R G
  · obtain ⟨G,hg⟩ := halt
    exact ⟨G,g,hg⟩
  have none : ∀ G, ¬PrimeCase fam jets R G := fun G hG => halt ⟨G,hG⟩
  rcases short_or_prime g hit with ⟨H,h,pick,hg⟩|h
  · obtain ⟨q⟩ := g.table
    obtain ⟨test,next,graph,high⟩ := priced_base hg
    have first := advance src fit τ h.toRich pick
      (fun hx => early_bound g hx) (fun hx h1 h2 h3 => sixth hx h1 h2 h3 none) test
    have hr : Rich fam jets R H (income H.totalDegree (Raw.index H)) := by
      rcases next with he | ht
      · rw [←he]
        exact first
      exact advance src fit τ first pick
        (fun hx => early_bound g hx) (fun hx h1 h2 h3 => sixth hx h1 h2 h3 none) ht
    refine ⟨H,g,hr,⟨Or.inl hg,?_⟩,?_,high.sound⟩
    · intro hu
      by_contra! hsmall
      have hh := graph hu
      rw [decide_eq_true (by omega : H.totalDegree ≤ 14)] at hh
      exact hr.reject q g.seed (graph_sound hh)
    intro hu
    by_contra hx
    exact hr.large.not_ge (hr.graph q g.seed (graph_sound (graph hu)) (fun he => (hx he).elim))
  exact (halt h).elim

end Inlet
end Aster71.Contact
end
