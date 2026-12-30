import ProximityPrize.SubmissionLower.P16SixthCollect
import ProximityPrize.SubmissionLower.P16Vale7x14
import ProximityPrize.SubmissionLower.P16SeventhPlane
import ProximityPrize.SubmissionLower.P16LinearMotion107

set_option linter.all false
set_option Elab.async false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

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

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Spire Spire.Third

theorem Trace.comparison (τ : Trace ρ fam D S) :
    Comparison (grid ρ) (word ρ fam) (131071+D.natDegree) := by
  intro A B hB
  have pick : ∃ z∈fam.labels,(fam.g z).map ρ*B≠A := by
    by_contra! h
    obtain ⟨x,hx,y,hy,he⟩ := Finset.one_lt_card.mp fam.many
    have hm := mul_right_cancel₀ hB ((h x hx).trans (h y hy).symm)
    exact fam.distinct hx hy he (Polynomial.map_injective ρ ρ.injective hm)
  obtain ⟨z,hz,he⟩ := pick
  obtain ⟨J,hJ,hv⟩ := Contact.chosen ρ fam hz
  exact ⟨_,(Polynomial.natDegree_map_le ..).trans (τ.fits z hz),he,J,hJ.ge,hv⟩

theorem Trace.receive (τ : Trace ρ fam D S) (hh : PrimeCase fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hl : 2≤sz) (hr : sz≤17) (hu : 6≤wt ∧ wt≤7)
    (hs : Station H v) (hv : l≤v ∧ v≤h) (pay : Credit T sz wt (endWeight H) tp l h) :
    award T sz alt (131071+D.natDegree) μ := by
  obtain ⟨s,hs,rfl,hj,hc⟩ := hs
  have ht := fun i => (hμ i).divides
  have hb : sz < 2130706433 := by omega
  have hd : 131071+D.natDegree ≤ 132102 := by have := τ.short;omega
  have bs : Broad s := enough s (by omega)
  specialize pay _ hv.1 hv.2
  split at pay
  next rule =>
    have h₀ : s=⟨7,0,0⟩ := by
      obtain ⟨a,b,c⟩ := s
      simp only [Slot.mk.injEq]
      simp only [Slot.load] at hs
      simp only [Slot.size] at rule
      omega
    subst s
    have hh₀ : Ceiling H 7 7 := by
      rcases hc with hy|hy
      · simp [Spire.Peak] at hy
      rw [rule.1] at hy
      exact hy
    have hout : pencil H ⟨0,3,0⟩ = 0 := by
      by_contra hn
      obtain ⟨x,hx,he⟩ := located hn
      have hh₁ : Finsupp.weight DoubleCut.tag x ≤ tp := Finset.le_sup hx
      rw [DoubleCut.tag_eq] at hh₁
      simp only [triplet,Slot.mk.injEq] at he
      omega
    obtain ⟨U,hU,hg⟩ := collectGlen hh.prime hl hb (grid_inj ρ) IRSProfile.card_index ht τ.comparison
      hs.ge hh₀ hout bs glow77 hj
    exact pay hU hg IRSProfile.card_index hd
  next rule =>
    have hall : ∃ U : Spire.Third.Split I, U.Valid sz wt s.size (131071+D.natDegree) alt μ := by
      rcases hc with hk|hc
      · exact collectPeak hh.prime hl hb (grid_inj ρ) IRSProfile.card_index ht τ.comparison hs.ge hk hj
      rw [←hs] at hc
      exact Spire.Third.collect hh.prime hl hb (grid_inj ρ) IRSProfile.card_index ht τ.comparison hs.ge hc bs hj
    obtain ⟨U,hU⟩ := hall
    exact pay hU IRSProfile.card_index hd

end Pine71.Swell
end
end
