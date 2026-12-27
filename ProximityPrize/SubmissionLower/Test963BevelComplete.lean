import ProximityPrize.SubmissionLower.Test963BevelHalt
import ProximityPrize.SubmissionLower.Test963Slateord10_10
import ProximityPrize.SubmissionLower.Test963Slateord10_11
import ProximityPrize.SubmissionLower.Test963Slateord10_12
import ProximityPrize.SubmissionLower.Test963Slateord10_13
import ProximityPrize.SubmissionLower.Test963Slateord10_14
import ProximityPrize.SubmissionLower.Test963Slateord10_15
import ProximityPrize.SubmissionLower.Test963Slateord10_16
import ProximityPrize.SubmissionLower.Test963Slateord10_17
import ProximityPrize.SubmissionLower.Test963Slateord10_18
import ProximityPrize.SubmissionLower.Test963Slateord10_19
import ProximityPrize.SubmissionLower.Test963Slateord10_20
import ProximityPrize.SubmissionLower.Test963Slateord10_21
import ProximityPrize.SubmissionLower.Test963Slateord10_22
import ProximityPrize.SubmissionLower.Test963Slateord10_23
import ProximityPrize.SubmissionLower.Test963Slateord10_6
import ProximityPrize.SubmissionLower.Test963Slateord10_7
import ProximityPrize.SubmissionLower.Test963Bentcrop6_5
import ProximityPrize.SubmissionLower.Test963Bentmix6_7
import ProximityPrize.SubmissionLower.Test963Bentcrop6_4
import ProximityPrize.SubmissionLower.Test963Bentmix6_10
import ProximityPrize.SubmissionLower.Test963Bentmix6_9
import ProximityPrize.SubmissionLower.Test963Bentmix6_11
import ProximityPrize.SubmissionLower.Test963Bentmix6_4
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


/-- Dispatch the coverage tables, keeping only the special sixth-order stratum. -/
theorem dispatch (hc : core b u) : Options b u ∨ (u=6 ∧ 6≤b ∧ b≤14 ∧ PlanM b u) := by
  have hl := (bounds hc).2.2.1
  have hr := (bounds hc).2.2.2.1
  unfold core narrow at hc
  interval_cases u
  · have h₁ : 15≤b := by omega
    have h₂ : b≤19 := by omega
    interval_cases b
    · exact Or.inl (Or.inl plan_ord5_15)
    · exact Or.inl (Or.inl plan_ord5_16)
    · exact Or.inl (Or.inl plan_ord5_17)
    · exact Or.inl (Or.inl plan_ord5_18)
    · exact Or.inl (Or.inl plan_ord5_19)
  · have h₁ : 2≤b := by omega
    have h₂ : b≤21 := by omega
    interval_cases b
    · exact Or.inl (Or.inr ⟨rfl,by decide,by decide,Or.inl plan_crop6_2,plan_mix6_2⟩)
    · exact Or.inl (Or.inr ⟨rfl,by decide,by decide,Or.inl plan_crop6_3,plan_mix6_3⟩)
    · exact Or.inl (Or.inr ⟨rfl,by decide,by decide,Or.inl plan_crop6_4,plan_mix6_4⟩)
    · exact Or.inl (Or.inr ⟨rfl,by decide,by decide,Or.inl plan_crop6_5,plan_mix6_5⟩)
    · exact Or.inr ⟨rfl,by decide,by decide,plan_mix6_6⟩
    · exact Or.inr ⟨rfl,by decide,by decide,plan_mix6_7⟩
    · exact Or.inr ⟨rfl,by decide,by decide,plan_mix6_8⟩
    · exact Or.inr ⟨rfl,by decide,by decide,plan_mix6_9⟩
    · exact Or.inr ⟨rfl,by decide,by decide,plan_mix6_10⟩
    · exact Or.inr ⟨rfl,by decide,by decide,plan_mix6_11⟩
    · exact Or.inr ⟨rfl,by decide,by decide,plan_mix6_12⟩
    · exact Or.inr ⟨rfl,by decide,by decide,plan_mix6_13⟩
    · exact Or.inr ⟨rfl,by decide,by decide,plan_mix6_14⟩
    · exact Or.inl (Or.inr ⟨rfl,by decide,by decide,Or.inl plan_crop6_15,plan_mix6_15⟩)
    · exact Or.inl (Or.inr ⟨rfl,by decide,by decide,Or.inl plan_crop6_16,plan_mix6_16⟩)
    · exact Or.inl (Or.inl plan_ord6_17)
    · exact Or.inl (Or.inl plan_ord6_18)
    · exact Or.inl (Or.inl plan_ord6_19)
    · exact Or.inl (Or.inl plan_ord6_20)
    · exact Or.inl (Or.inl plan_ord6_21)
  · have h₁ : 3≤b := by omega
    have h₂ : b≤24 := by omega
    interval_cases b
    · exact Or.inl (Or.inl plan_ord7_3)
    · exact Or.inl (Or.inl plan_ord7_4)
    · exact Or.inl (Or.inl plan_ord7_5)
    · exact Or.inl (Or.inl plan_ord7_6)
    · exact Or.inl (Or.inl plan_ord7_7)
    · exact Or.inl (Or.inl plan_ord7_8)
    · exact Or.inl (Or.inl plan_ord7_9)
    · exact Or.inl (Or.inl plan_ord7_10)
    · exact Or.inl (Or.inl plan_ord7_11)
    · exact Or.inl (Or.inl plan_ord7_12)
    · exact Or.inl (Or.inl plan_ord7_13)
    · exact Or.inl (Or.inl plan_ord7_14)
    · exact Or.inl (Or.inl plan_ord7_15)
    · exact Or.inl (Or.inl plan_ord7_16)
    · exact Or.inl (Or.inl plan_ord7_17)
    · exact Or.inl (Or.inl plan_ord7_18)
    · exact Or.inl (Or.inl plan_ord7_19)
    · exact Or.inl (Or.inl plan_ord7_20)
    · exact Or.inl (Or.inl plan_ord7_21)
    · exact Or.inl (Or.inl plan_ord7_22)
    · exact Or.inl (Or.inl plan_ord7_23)
    · exact Or.inl (Or.inl plan_ord7_24)
  · have h₁ : 3≤b := by omega
    have h₂ : b≤26 := by omega
    interval_cases b
    · exact Or.inl (Or.inl plan_ord8_3)
    · exact Or.inl (Or.inl plan_ord8_4)
    · exact Or.inl (Or.inl plan_ord8_5)
    · exact Or.inl (Or.inl plan_ord8_6)
    · exact Or.inl (Or.inl plan_ord8_7)
    · exact Or.inl (Or.inl plan_ord8_8)
    · exact Or.inl (Or.inl plan_ord8_9)
    · exact Or.inl (Or.inl plan_ord8_10)
    · exact Or.inl (Or.inl plan_ord8_11)
    · exact Or.inl (Or.inl plan_ord8_12)
    · exact Or.inl (Or.inl plan_ord8_13)
    · exact Or.inl (Or.inl plan_ord8_14)
    · exact Or.inl (Or.inl plan_ord8_15)
    · exact Or.inl (Or.inl plan_ord8_16)
    · exact Or.inl (Or.inl plan_ord8_17)
    · exact Or.inl (Or.inl plan_ord8_18)
    · exact Or.inl (Or.inl plan_ord8_19)
    · exact Or.inl (Or.inl plan_ord8_20)
    · exact Or.inl (Or.inl plan_ord8_21)
    · exact Or.inl (Or.inl plan_ord8_22)
    · exact Or.inl (Or.inl plan_ord8_23)
    · exact Or.inl (Or.inl plan_ord8_24)
    · exact Or.inl (Or.inl plan_ord8_25)
    · exact Or.inl (Or.inl plan_ord8_26)
  · have h₁ : 3≤b := by omega
    have h₂ : b≤28 := by omega
    interval_cases b
    · exact Or.inl (Or.inl plan_ord9_3)
    · exact Or.inl (Or.inl plan_ord9_4)
    · exact Or.inl (Or.inl plan_ord9_5)
    · exact Or.inl (Or.inl plan_ord9_6)
    · exact Or.inl (Or.inl plan_ord9_7)
    · exact Or.inl (Or.inl plan_ord9_8)
    · exact Or.inl (Or.inl plan_ord9_9)
    · exact Or.inl (Or.inl plan_ord9_10)
    · exact Or.inl (Or.inl plan_ord9_11)
    · exact Or.inl (Or.inl plan_ord9_12)
    · exact Or.inl (Or.inl plan_ord9_13)
    · exact Or.inl (Or.inl plan_ord9_14)
    · exact Or.inl (Or.inl plan_ord9_15)
    · exact Or.inl (Or.inl plan_ord9_16)
    · exact Or.inl (Or.inl plan_ord9_17)
    · exact Or.inl (Or.inl plan_ord9_18)
    · exact Or.inl (Or.inl plan_ord9_19)
    · exact Or.inl (Or.inl plan_ord9_20)
    · exact Or.inl (Or.inl plan_ord9_21)
    · exact Or.inl (Or.inl plan_ord9_22)
    · exact Or.inl (Or.inl plan_ord9_23)
    · exact Or.inl (Or.inl plan_ord9_24)
    · exact Or.inl (Or.inl plan_ord9_25)
    · exact Or.inl (Or.inl plan_ord9_26)
    · exact Or.inl (Or.inl plan_ord9_27)
    · exact Or.inl (Or.inl plan_ord9_28)
  · have h₁ : 4≤b := by omega
    have h₂ : b≤26 := by omega
    interval_cases b
    · exact Or.inl (Or.inl plan_ord10_4)
    · exact Or.inl (Or.inl plan_ord10_5)
    · exact Or.inl (Or.inl plan_ord10_6)
    · exact Or.inl (Or.inl plan_ord10_7)
    · exact Or.inl (Or.inl plan_ord10_8)
    · exact Or.inl (Or.inl plan_ord10_9)
    · exact Or.inl (Or.inl plan_ord10_10)
    · exact Or.inl (Or.inl plan_ord10_11)
    · exact Or.inl (Or.inl plan_ord10_12)
    · exact Or.inl (Or.inl plan_ord10_13)
    · exact Or.inl (Or.inl plan_ord10_14)
    · exact Or.inl (Or.inl plan_ord10_15)
    · exact Or.inl (Or.inl plan_ord10_16)
    · exact Or.inl (Or.inl plan_ord10_17)
    · exact Or.inl (Or.inl plan_ord10_18)
    · exact Or.inl (Or.inl plan_ord10_19)
    · exact Or.inl (Or.inl plan_ord10_20)
    · exact Or.inl (Or.inl plan_ord10_21)
    · exact Or.inl (Or.inl plan_ord10_22)
    · exact Or.inl (Or.inl plan_ord10_23)
    · exact Or.inl (Or.inl plan_ord10_24)
    · exact Or.inl (Or.inl plan_ord10_25)
    · exact Or.inl (Or.inl plan_ord10_26)
  · by_cases hb : b≤14
    · have h₁ : 7≤b := by omega
      have h₂ : b≤14 := by omega
      interval_cases b
      · exact Or.inl (Or.inl plan_ord11_7)
      · exact Or.inl (Or.inl plan_ord11_8)
      · exact Or.inl (Or.inl plan_ord11_9)
      · exact Or.inl (Or.inl plan_ord11_10)
      · exact Or.inl (Or.inl plan_ord11_11)
      · exact Or.inl (Or.inl plan_ord11_12)
      · exact Or.inl (Or.inl plan_ord11_13)
      · exact Or.inl (Or.inl plan_ord11_14)
    · have h₁ : 18≤b := by omega
      have h₂ : b≤21 := by omega
      interval_cases b
      · exact Or.inl (Or.inl plan_ord11_18)
      · exact Or.inl (Or.inl plan_ord11_19)
      · exact Or.inl (Or.inl plan_ord11_20)
      · exact Or.inl (Or.inl plan_ord11_21)
  · have h₁ : 14≤b := by omega
    have h₂ : b≤15 := by omega
    interval_cases b
    · exact Or.inl (Or.inl plan_ord12_14)
    · exact Or.inl (Or.inl plan_ord12_15)

theorem Trace.only_six (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) :
    Raw.index H=6 ∧ 6≤H.totalDegree ∧ H.totalDegree≤14 ∧ endWeight H=2 ∧
    (H.totalDegree=6 → DoubleCut.topPair H=2) := by
  have hu := (bounds hh.band).2.2.2.1
  rcases dispatch hh.band with hp|⟨hi,hl,hr,hm⟩
  · exact (τ.options g hh hu hp).elim
  by_cases htop : endWeight H = 2
  · refine ⟨hi,hl,hr,htop,?_⟩
    intro hb
    rcases topPair_cases hi htop with hv|hv
    · exact hv
    exact (τ.haltD g hh hu hi htop hv (by rw [hi,hb];exact plan_double6_6_3)).elim
  have ht : endWeight (toE H) ≤ 1 := by
    rw [base_top];have := cap₆ hi;omega
  by_cases hd : pderiv 2 (pderiv 3 (toE H))=0
  · obtain ⟨table⟩ := g.table
    exact (hh.close_sixteen table g.seed hi (by omega) (by omega) ht hd).elim
  exact (τ.haltM g hh hu hi ht hd hm).elim

end Aster71.Swell
end
end

#print axioms Aster71.Swell.Trace.only_six
