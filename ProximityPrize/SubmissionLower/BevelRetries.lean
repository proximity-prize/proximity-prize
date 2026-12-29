-- EarlyRoute
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.Arc053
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


structure Inlet (ρ : K →+* k) (fam : Family) (R : Form k) (E : Type)
    [Field E] [Algebra (Polynomial k) E] : Prop where
  seed : Seed fam (fieldJet E ρ fam) R
  small : Fits fam 132078
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
theorem tall_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178324 ≤ altitude d H)
    (hd : d ≤ 132078) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (251+H.totalDegree) (109+Raw.index H) := by
  obtain ⟨P₀,hs,h₀⟩ := new_seed (E:=E) ρ fam (fun {_} hz => g.small _ hz) g.seed.count
  obtain ⟨G,hb,hn,t,hg,ha⟩ := remove_tall h.toAtom hh hs.ne
    ((altitude_mono hd P₀).trans_lt hs.height) h₀
    (full_box.mpr ⟨hs.degree,hs.order⟩)
  obtain ⟨table⟩ := g.table
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _ => t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩

theorem grid_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

theorem grid_reject (g : Inlet ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132078) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178324 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Aster71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Aster71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
  · exact hc.sound.not_ge (Aster71.Contact.slope_cost h g.table hf hm hg).le
  exact tight_cost h g.seed g.table hf hm hg hc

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
