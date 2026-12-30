import ProximityPrize.SubmissionLower.P16Arc029
import ProximityPrize.SubmissionLower.P16BevelPoint
import ProximityPrize.SubmissionLower.P16QuinticRelation

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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


theorem small_range {u : ℕ} (h : 3≤u) (hi : u≤59) :
    (u ≤ 22 → 275 ≤ top7110 u) ∧ (u ≤ 59 → 137 ≤ top7110 u) ∧
      (u≤18 ∨ bottom7110 u ≤ (u+2)/3) := by
  have hc : check (fun i => decide ((i+3 ≤ 22 → 275 ≤ top7110 (i+3)) ∧
      (i+3 ≤ 59 → 137 ≤ top7110 (i+3)) ∧
      (i+3≤18 ∨ bottom7110 (i+3) ≤ (i+3+2)/3))) 57 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u = i+3 := ⟨u-3,by omega⟩
  exact of_decide_eq_true (checked hc (show i < 57 by omega))

theorem Launch.fast_first (h : Launch ρ fam F E) (hc : fam.labels.card = 264940000000000000)
    (fit : Fits fam 132102) (g : Concrete k fam jets)
    (mode : (F.totalDegree ≤ 137 ∧ Raw.index F ≤ 61) ∨ (MoreData (ρ:=ρ) g ∧
        ((F.totalDegree ≤ 222 ∧ Raw.index F ≤ 96) ∨ MotionData (ρ:=ρ) g))) :
    ∃ H, Atom F H ∧ ((Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) ∨
      Edge H.totalDegree (Raw.index H)) ∧
      openingPrice H.totalDegree (Raw.index H) < (hits fam jets H).card := by
  by_contra! no
  have cap (H) (hH : Atom F H) : (locus jets fam.labels H).card ≤ screenPrice H.totalDegree (Raw.index H) := by
    by_contra! hn
    have hl : openingPrice H.totalDegree (Raw.index H) < (hits fam jets H).card := by
      have hle : openingPrice H.totalDegree (Raw.index H) ≤ screenPrice H.totalDegree (Raw.index H) :=
        Nat.mul_le_mul_right _ (by unfold charge15 enlarged;omega)
      exact hle.trans_lt hn
    have hg : Excess fam jets F 1 H ⟨0,0,0,0,[]⟩ := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      exact lt_of_le_of_lt (by simp [Trial.price]) hl
    have hd := Reserve.one (W:=focusOnly) fam jets F rfl rfl
    have hq := fun x hx => (site_mem.mp (show x ∈ sites fam jets 1 H from hx)).1.2
    have hx := (degree_factor h.ne hH.divides).trans h.low
    have hi := (index_factor h.ne hH.divides).trans h.thin
    have hu : PolyBox k (204*178315) (toE H) :=
      polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
    have bill : bill15 (Raw.index H) ≤ (sites fam jets 1 H).card := by
      rw [sites_one]
      exact (bill15_le (index_le_degree H) hi).trans hn.le
    obtain ⟨hf,ha⟩ := Aperture.focus g hg.incidence hd.prior hq hg.positive hx hi hu (by decide) bill
    have low := hf.low
    have he : broad.limit (Raw.index H) < H.totalDegree := by
      by_contra! hh
      have small : Raw.index H ≤ 12 := by
        by_contra! hbig
        have hu : broad.limit (Raw.index H) = 0 := by
          unfold broad Trial.limit
          rw [List.getElem?_eq_none (by simp;omega)]
          rfl
        exact hH.degree_pos.not_ge (hh.trans hu.le)
      exact (no H hH (Or.inl ⟨small,hh⟩)).not_gt hl
    have hu₀ := index_le_degree H
    by_cases hover : 81 ≤ Raw.index H
    · have htest := fastScan.sound fastReady hover hi hu₀ hx low
      have hm := mode.resolve_left fun hsmall => by
        have := (index_factor h.ne hH.divides).trans hsmall.2
        omega
      have hh := hf.price_fast (compact_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) htest hi hm.1
        (hm.2.imp_left (fun hsmall => ⟨(degree_factor h.ne hH.divides).trans hsmall.1,
          (index_factor h.ne hH.divides).trans hsmall.2⟩))
      rw [sites_one] at hh
      exact hn.not_ge hh
    by_cases hmid : 23 ≤ Raw.index H ∧ midStart (Raw.index H) ≤ H.totalDegree
    · have hm := mode.symm.imp (fun h => h.1) (fun hsmall =>
        And.intro ((degree_factor h.ne hH.divides).trans hsmall.1)
          ((index_factor h.ne hH.divides).trans hsmall.2))
      have htest := midScan.sound midReady hmid.1 (by omega) hmid.2 hx low
      have hh := hf.price_mid (compact_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) htest (by omega) hm
      rw [sites_one] at hh
      exact hn.not_ge hh
    have hu₁ : Raw.index H ≤ 59 := by
      unfold midStart at hmid
      split at hmid <;> omega
    obtain ⟨hw,_,hw'⟩ := small_range low hu₁
    have clear : bottom7110 (Raw.index H) ≤ H.totalDegree ∧ H.totalDegree ≤ top7110 (Raw.index H) := by
      have hh : H.totalDegree ≤ top7110 (Raw.index H) := by
        unfold midStart at hmid
        rw [ite_eq_left hu₁] at hmid
        omega
      refine ⟨?_,hh⟩
      by_contra! hbad
      exact (no H hH (Or.inr ⟨low,by omega,hu₀,he,hbad⟩)).not_gt hl
    obtain ⟨n₀,hpos,hle,Hstart⟩ := screenScan.sound screened low low hi clear.1 clear.2
    have hh := hf.price_start (tiny_supply ρ fam (fun {_} hz => fit _ hz))
      (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
      g hd.prior hq ha hu (by decide) hpos Hstart low
    rw [sites_one] at hh
    exact hn.not_ge (hh.le.trans hle)
  have ht := spread_fast h.ne g.jets.values cap
  have he : locus jets fam.labels F = fam.labels := filter_true_of_mem h.vanishes
  rw [he,hc] at ht
  unfold screenPrice enlarged charge15 at ht
  have := h.low
  have := h.thin
  omega

end Pine71.Contact
end
