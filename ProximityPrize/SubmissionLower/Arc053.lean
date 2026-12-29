import ProximityPrize.SubmissionLower.BevelRetries
import ProximityPrize.SubmissionLower.ExtraTrials
import ProximityPrize.SubmissionLower.Dues
import ProximityPrize.SubmissionLower.Arc048
import ProximityPrize.SubmissionLower.Arc049
import ProximityPrize.SubmissionLower.Arc050
import ProximityPrize.SubmissionLower.Arc051
import ProximityPrize.SubmissionLower.Arc052
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section Arc053
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
theorem lowGrid_certificate {b u : ℕ} (h : LowGrid b u) :
    Contact.GridCertificate 132078 b u (primary.price u) := by
  rcases h with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩
  · interval_cases b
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
    · exact box3_41
    · exact box3_42
    · exact box3_43
    · exact box3_44
    · exact box3_45
  · interval_cases b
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
    · exact box4_37
    · exact box4_38
    · exact box4_39
    · exact box4_40
    · exact box4_41
    · exact box4_42
theorem early {b u : ℕ} (hu : 3≤u) (hv : u≤4) (hb : b≤40) :
    graphI b u (due u) true ∨ Contact.GridCertificate 132078 b u (primary.price u) := by
  interval_cases u
  · by_cases he : b ≤ 14
    · left
      interval_cases b <;> decide +kernel
    exact Or.inr (lowGrid_certificate (Or.inl ⟨rfl,by omega,by omega⟩))
  · by_cases he : b ≤ 17
    · left
      interval_cases b <;> decide +kernel
    exact Or.inr (lowGrid_certificate (Or.inr ⟨rfl,by omega,by omega⟩))

theorem garden_four {b : ℕ} (lo : 5≤b) (hi : b≤17) : GardenFour b 4 := by
  interval_cases b
  · exact garden4_5
  · exact garden4_6
  · exact garden4_7
  · exact garden4_8
  · exact garden4_9
  · exact garden4_10
  · exact garden4_11
  · exact garden4_12
  · exact garden4_13
  · exact garden4_14
  · exact garden4_15
  · exact garden4_16
  · exact garden4_17

end Aster71.Tests
end
end Arc053

section Arc064
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def wideGarden (b u : ℕ) :=
  narrow b u ∨
  (u=5 ∧ b=20) ∨ (u=6 ∧ b=22) ∨ (u=7 ∧ b=24) ∨
  (u=8 ∧ 25≤b ∧ b≤27) ∨ (u=9 ∧ 26≤b ∧ b≤29) ∨
  (u=10 ∧ (b=4 ∨ b=5 ∨ 24≤b ∧ b≤35)) ∨
  (u=11 ∧ 4≤b ∧ b≤31) ∨ (u=12 ∧ 12≤b ∧ b≤26)

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    wideGarden b u := by
  unfold garden at hg
  rcases hg with ⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩|
    ⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩ <;>
    norm_num [wideGarden,narrow] at * <;> omega

end Aster71.Tests
end
end Arc064

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 5000000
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


namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
theorem early_bound_wide (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 40) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  obtain ⟨q⟩ := src.table
  rcases early h.full.low hu hb with he|hc
  · exact h.graph q src.seed (graph_sound he) (fun _ => rfl)
  have he : (hits fam jets H).card ≤ primary.price (Raw.index H) :=
    le_of_not_gt (fun hm => grid_reject src ⟨h.toAtom,h.full,hm⟩ hc le_rfl src.small)
  exact he.trans (by
    have hh := h.full.low
    generalize Raw.index H = i at hu hh ⊢
    interval_cases i <;> decide +kernel)


theorem early_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 30) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  exact early_bound_wide src h hu (hb.trans (by decide))


theorem early_bound40 (src : Inlet ρ fam R E) (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 40) :
    (hits fam jets H).card ≤ due (Raw.index H) :=
  src.early_bound_wide h hu hb

theorem lowGrid_bound (src : Inlet ρ fam R E) (h : Rich fam jets R H n)
    (hg : LowGrid H.totalDegree (Raw.index H)) :
    (hits fam jets H).card ≤ primary.price (Raw.index H) := by
  apply le_of_not_gt
  intro hb
  exact grid_reject src ⟨h.toAtom,h.full,hb⟩ (lowGrid_certificate hg) le_rfl src.small

theorem beyond_four (src : Source ρ fam R E) (fit : Fits fam 132078)
    (h : Rich fam jets R H (primary.price (Raw.index H)))
    (pick : ShortPick fam jets R H)
    (noHigh : ∀ {S₀ Q : Form k}, Seed fam jets S₀ → Rich fam jets S₀ Q (primary.price (Raw.index Q)) →
      5 ≤ Raw.index Q → Raw.index Q ≤ 12 → Q.totalDegree ≤ broad.limit (Raw.index Q) → False)
    (hg : garden H.totalDegree (Raw.index H)) :
    5 ≤ Raw.index H := by
  by_contra! hs
  have hb := hg
  unfold garden at hb
  have hu : Raw.index H = 3 ∨ Raw.index H = 4 := by omega
  rcases hu with hu|hu
  · apply reject_gardenDirect src fit h pick
    rw [hu]
    exact garden_three (by omega) (by omega)
  · refine reject_gardenFour src fit h pick (fun hr0 hG hg' =>
      lowGrid_bound ⟨hr0,fit,src.table⟩ hG hg') noHigh ?_
    rw [hu]
    exact garden_four (by omega) (by omega)

end Inlet
end Aster71.Contact
end
