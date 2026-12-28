import ProximityPrize.SubmissionLower.SeventhComplete
import ProximityPrize.SubmissionLower.Bentmix6_7
import ProximityPrize.SubmissionLower.Bentmix6_10
import ProximityPrize.SubmissionLower.Bentmix6_9
import ProximityPrize.SubmissionLower.Bentmix6_11
import ProximityPrize.SubmissionLower.Bentmix6_4
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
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


open Clipped Bevel


theorem linear_cases (hc : 2≤b) (hr : b≤16) (hu : u=6) (hn : ¬(9≤b ∧ b≤11)) : PlanM b u := by
  subst u
  interval_cases b
  · exact plan_mix6_2
  · exact plan_mix6_3
  · exact plan_mix6_4
  · exact plan_mix6_5
  · exact plan_mix6_6
  · exact plan_mix6_7
  · exact plan_mix6_8
  · omega
  · omega
  · omega
  · exact plan_mix6_12
  · exact plan_mix6_13
  · exact plan_mix6_14
  · exact plan_mix6_15
  · exact plan_mix6_16

theorem Trace.quadratic_six (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) :
    Raw.index H=6 ∧ 2≤H.totalDegree ∧ H.totalDegree≤16 ∧ endWeight H=2 := by
  have hu := (bounds hh.band).2.2.2.1
  obtain ⟨hi,hb,hr⟩ := τ.index_six g hh
  refine ⟨hi,hb,hr,?_⟩
  by_contra htop
  have ht : endWeight (toE H) ≤ 1 := by
    rw [base_top];have := cap₆ hi;omega
  by_cases hd : pderiv 2 (pderiv 3 (toE H))=0
  · obtain ⟨table⟩ := g.table
    exact (hh.close_sixteen table g.seed hi (by omega) (by omega) ht hd).elim
  by_cases hn : 9≤H.totalDegree ∧ H.totalDegree≤11
  · obtain ⟨χ,hm,hinc,hg⟩ := τ.split_labels g hh (Or.inl hi)
    refine τ.gapLine g hh hu hi ht hd (Or.inl hi) (by omega) ?_ hm hinc hg ?_
    · rw [hi]
      obtain ⟨hl,hr'⟩ := hn
      interval_cases H.totalDegree <;> decide
    rw [hi]
    have hχ : χ=30 ∨ χ=31 := by omega
    obtain ⟨hl,hr'⟩ := hn
    rcases hχ with rfl | rfl <;> interval_cases H.totalDegree
    · exact plan_mix6_9_30
    · exact plan_mix6_10_30
    · exact plan_mix6_11_30
    · exact plan_mix6_9_31
    · exact plan_mix6_10_31
    · exact plan_mix6_11_31
  exact τ.haltM g hh hu hi ht hd (linear_cases hb hr hi hn)

end Aster71.Swell
end
end
