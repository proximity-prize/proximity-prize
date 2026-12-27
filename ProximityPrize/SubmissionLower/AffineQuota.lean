import ProximityPrize.SubmissionLower.AffineTrace
import ProximityPrize.SubmissionLower.Slateord6_21
import ProximityPrize.SubmissionLower.QuadraticComplete
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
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


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv


def Affine.Uses (b χ : ℕ) :=
  if b=11 then χ=10 ∨ χ=11 ∨ χ=13 ∨ χ=20 ∨ χ=21 ∨ χ=23 else χ=15 ∨ χ=25

def Affine.All : Prop := ∀ b r χ, 8 ≤ b → b ≤ 15 → (r=2 ∨ r=3) → Affine.Uses b χ → Affine.Plan b 6 r χ

theorem Trace.reject_affine (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (plans : Affine.All) : False := by
  obtain ⟨hu₆,hl,hr,htop⟩ := τ.quadratic_center g hh
  have hp := topPair_cases hu₆ htop
  let F := pd 3 (pd 3 H)
  let mode := if H.totalDegree=11 then
    (if fourth H≠0 then 0 else if F.totalDegree=8 then 1 else 3) else 5
  let gap := ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
  let χ := if gap then 10+mode else 20+mode
  have hc : Affine.Uses H.totalDegree χ := by
    unfold Affine.Uses χ mode
    split_ifs <;> simp
  have hs : 10≤χ ∧ χ%10=mode ∧ (χ<20 ↔ gap) := by
    have hm : mode≤5 := by unfold mode;split_ifs <;> decide
    unfold χ
    by_cases h : gap
    · rw [if_pos h];exact ⟨by omega,by omega,iff_of_true (by omega) h⟩
    rw [if_neg h];exact ⟨by omega,by omega,iff_of_false (by omega) h⟩
  have ha : mode=0 → fourth H≠0 := by
    intro he hn
    simp [mode,hn] at he
    split_ifs at he <;> contradiction
  apply τ.affine (χ:=χ) g hh (by omega) hu₆ htop rfl hl hr (fun h => ha (by omega)) _ _
    (by rw [hu₆];exact plans _ _ _ hl hr hp hc)
  · by_cases hg : gap
    · exact Or.inl (hs.2.2.mpr hg)
    unfold gap at hg
    push Not at hg
    right
    refine lt_of_lt_of_le (show 250490000000000000 < fam.labels.card by
      rw [←g.seed.count];decide) (Finset.card_le_card ?_)
    intro z hz
    exact mem_filter.mpr ⟨hz,hg z hz⟩
  intro μ hμ L₀ L₁ y hS M
  let d := 131071+D.natDegree
  have hd : d≤262144 := by have := τ.short;unfold d;omega
  have hv : ∀ n : ℕ, 1 ≤ n → n ≤ (if L₀-L₁<y then L₁-H.totalDegree else 0) →
      H.totalDegree+n≤topSlope H := by
    intro n hn hx
    split at hx <;> omega
  rw [Bevel.credit,if_neg (by omega : ¬ χ<10),enhanced,hs.2.1]
  generalize (if L₀-L₁<y then L₁-H.totalDegree else 0) = G at hv ⊢
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · split
    next ht =>
      obtain ⟨z,hz,hz'⟩ := hs.2.2.mp ht
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hμ (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  · split
    next h =>
      have hin := τ.second_reserve g hh hu₆ htop hμ M h.2
      exact le_trans (by omega) hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hb⟩ := h
      have hin := τ.floor_reserve g hh hu₆ htop hμ 8 (by decide) (by decide) hb
      exact le_trans (by simp) hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hs',hm,hb⟩ := h
      have hin := slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆
        (hv 4 (by decide) hs') (by omega) hb (by omega) d hd
      rw [Nat.mul_comm (H.totalDegree-1)]
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hs',rfl,hb⟩ := h
      have h₃ := hv 3 (by decide) hs'
      exact le_trans (by omega) (τ.slope_three g hh hu₆ hb hμ (by omega))
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      have ha' : fourth H=0 ∧ F.totalDegree=8 := by
        unfold mode at hm
        split_ifs at hm <;> simp_all
      exact le_trans (by unfold d; omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop ha'.1
        ha'.2 (by decide) (by decide) d)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      have ha' : fourth H=0 ∧ F.totalDegree≠8 ∧ H.totalDegree=11 := by
        unfold mode at hm
        split_ifs at hm <;> simp_all
      have hdeg : F.totalDegree ≤ 9 := degree_step 3 (degree_step 3 ha'.2.2.le)
      by_cases hmin : F.totalDegree ≤ 7
      · exact le_trans (by omega) (τ.fourth_low_reserve g hh hu₆ htop ha'.1 hmin hμ)
      have he : F.totalDegree=9 := by omega
      exact le_trans (by unfold d;omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop ha'.1
        he (by decide) (by decide) d)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      exact le_trans (by omega) (τ.fourth_reserve g hh hu₆ (ha hm) hμ 9 (by decide))
    exact Nat.zero_le _
end Aster71.Swell
end
end


