import ProximityPrize.SubmissionLower.BevelTangent
import ProximityPrize.SubmissionLower.ExtraTrials
import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.Arc050
import ProximityPrize.SubmissionLower.Arc051
import ProximityPrize.SubmissionLower.Arc052
import ProximityPrize.SubmissionLower.Arc033

set_option linter.all false
set_option Elab.async false

section UnitArc048
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def garden (b u : ℕ) :=
  (u=3 ∧ 10≤b ∧ b≤14) ∨
  (u=4 ∧ 5≤b ∧ b≤17) ∨
  (u=5 ∧ 2≤b ∧ b≤20) ∨
  (u=6 ∧ 2≤b ∧ b≤22) ∨
  (u=7 ∧ 3≤b ∧ b≤24) ∨
  (u=8 ∧ 3≤b ∧ b≤27) ∨
  (u=9 ∧ 3≤b ∧ b≤29) ∨
  (u=10 ∧ 4≤b ∧ b≤35) ∨
  (u=11 ∧ 4≤b ∧ b≤31) ∨
  (u=12 ∧ 12≤b ∧ b≤26)

theorem routes {b u : ℕ} (p : possible broad b u) (he : u ≤ 12) :
    garden b u ∨ graphI b u (primary.price u) true ∨
      Contact.GridCertificate 132078 b u (primary.price u) := by
  obtain ⟨hl,hu,hb,hx⟩ := p
  interval_cases u
  · have hx' : broad.limit 3 = 45 := by decide +kernel
    rw [hx'] at hx
    have hm : 1 ≤ b := by omega
    by_cases h₁ : b < 10
    · right;left;interval_cases b <;> decide +kernel
    by_cases hg : 10 ≤ b ∧ b ≤ 14
    · left;unfold garden;omega
    have hbl : 14 < b := by omega
    right;right;interval_cases b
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
  · have hx' : broad.limit 4 = 42 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases h₁ : b < 5
    · right;left;interval_cases b <;> decide +kernel
    by_cases hg : 5 ≤ b ∧ b ≤ 17
    · left;unfold garden;omega
    have hbl : 17 < b := by omega
    right;right;interval_cases b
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
  · have hx' : broad.limit 5 = 40 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases hg : 2 ≤ b ∧ b ≤ 20
    · left;unfold garden;omega
    have hbl : 20 < b := by omega
    right;right;interval_cases b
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
    · exact box5_35
    · exact box5_36
    · exact box5_37
    · exact box5_38
    · exact box5_39
    · exact box5_40
  · have hx' : broad.limit 6 = 38 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases hg : 2 ≤ b ∧ b ≤ 22
    · left;unfold garden;omega
    have hbl : 22 < b := by omega
    right;right;interval_cases b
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
    · exact box6_33
    · exact box6_34
    · exact box6_35
    · exact box6_36
    · exact box6_37
    · exact box6_38
  · have hx' : broad.limit 7 = 36 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg : 3 ≤ b ∧ b ≤ 24
    · left;unfold garden;omega
    have hbl : 24 < b := by omega
    right;right;interval_cases b
    · exact box7_25
    · exact box7_26
    · exact box7_27
    · exact box7_28
    · exact box7_29
    · exact box7_30
    · exact box7_31
    · exact box7_32
    · exact box7_33
    · exact box7_34
    · exact box7_35
    · exact box7_36
  · have hx' : broad.limit 8 = 33 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg : 3 ≤ b ∧ b ≤ 27
    · left;unfold garden;omega
    have hbl : 27 < b := by omega
    right;right;interval_cases b
    · exact box8_28
    · exact box8_29
    · exact box8_30
    · exact box8_31
    · exact box8_32
    · exact box8_33
  · have hx' : broad.limit 9 = 30 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg : 3 ≤ b ∧ b ≤ 29
    · left;unfold garden;omega
    have hbl : 29 < b := by omega
    right;right;interval_cases b
    · exact box9_30
  · have hx' : broad.limit 10 = 35 := by decide +kernel
    rw [hx'] at hx
    left
    unfold garden
    omega
  · have hx' : broad.limit 11 = 31 := by decide +kernel
    rw [hx'] at hx
    left
    unfold garden
    omega
  · have hx' : broad.limit 12 = 26 := by decide +kernel
    rw [hx'] at hx
    have hm : 4 ≤ b := by omega
    by_cases hg : 12 ≤ b ∧ b ≤ 26
    · left;unfold garden;omega
    have hbh : b < 12 := by omega
    right;right;interval_cases b
    · exact box12_4
    · exact box12_5
    · exact box12_6
    · exact box12_7
    · exact box12_8
    · exact box12_9
    · exact box12_10
    · exact box12_11
end Aster71.Tests
end
end UnitArc048

section UnitArc053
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
end UnitArc053

section UnitBevelRetries
-- EarlyRoute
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
    (hh : (H.totalDegree+Raw.index H)*178344 ≤ altitude d H)
    (hd : d ≤ 132078) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (247+H.totalDegree) (106+Raw.index H) := by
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
  by_cases he : (H.totalDegree+Raw.index H)*178344 ≤ altitude d H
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
    (pick : ShortPick fam jets R H) (hg : garden H.totalDegree (Raw.index H)) :
    5 ≤ Raw.index H := by
  by_contra! hs
  have hb := hg
  unfold garden at hb
  have hu : Raw.index H = 3 ∨ Raw.index H = 4 := by omega
  rcases hu with hu|hu
  · apply reject_gardenDirect src fit h pick
    rw [hu]
    exact garden_three (by omega) (by omega)
  · refine reject_gardenFour src fit h pick (fun hG hg' =>
      lowGrid_bound ⟨src.seed,fit,src.table⟩ hG hg') ?_
    rw [hu]
    exact garden_four (by omega) (by omega)

end Inlet
end Aster71.Contact
end
end
end UnitBevelRetries

section UnitBevelCards
-- EarlyRoute
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Aster71.Tests
open Layers Raw Census Finset Biv
theorem stopped {W : Trial} {b t : ℕ}
    (hl : limits W (fun e i => decide (graphI e i (W.price i) true)) = true)
    (h : possible W b t) : GraphStop b t (W.price t) true :=
  graph_sound (of_decide_eq_true (limits_sound hl h))

end Aster71.Tests
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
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
end Inlet
end Aster71.Contact
end
end
end UnitBevelCards
