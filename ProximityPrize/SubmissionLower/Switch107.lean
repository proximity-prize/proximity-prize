import ProximityPrize.SubmissionLower.Fork107
import ProximityPrize.SubmissionLower.Quad107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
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

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

inductive Ready14 (b u r t g i j : ℕ) : Prop where
  | fixed (h : Aster71.Step14.Covered ⟨b,u,r,t,0,0⟩ g i j)
  | pair (h₁ : Aster71.Step14.Covered ⟨b,u,r,t,1,0⟩ g i j) (h₂ : Aster71.Step14.Covered ⟨b,u,r,t,2,0⟩ g i j)
  | both (ht : t=1) (hb : b≤13) (h₁ : Aster71.Step14.Covered ⟨b,u,r,t,1,1⟩ g i j) (h₂ : Aster71.Step14.Covered ⟨b,u,r,t,1,2⟩ g i j)
    (h₃ : Aster71.Step14.Covered ⟨b,u,r,t,2,1⟩ g i j) (h₄ : Aster71.Step14.Covered ⟨b,u,r,t,2,2⟩ g i j)
  | fork (ht : t=1) (hb : b≤13) (h₁ : Aster71.Step14.Covered ⟨b,u,r,t,1,1⟩ g i j) (h₂ : Aster71.Step14.Covered ⟨b,u,r,t,1,2⟩ g i j)
    (h₃ : Aster71.Step14.Covered ⟨b,u,r,t,2,1⟩ g i j) (h₄ : Forked b r g i j)

theorem Ready14.get (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (h : Ready14 H.totalDegree (Raw.index H) r t v i j) :
    ∃ gap parity : ℕ, Means ρ fam E H (data14 H r t gap parity) ∧
      (parity=1 → H.totalDegree≤13 ∧ summit H%2=0) ∧
      (parity=2 → H.totalDegree≤13 ∧ summit H%2=1) ∧
      (t=2 → parity=0) ∧
      (Aster71.Step14.Covered (data14 H r t gap parity) v i j ∨
        t=1 ∧ gap=2 ∧ parity=2 ∧ Forked H.totalDegree r v i j) := by
  have hsplit : ∃ gap : ℕ, (gap=1 ∨ gap=2) ∧ ∀ p, Means ρ fam E H (data14 H r t gap p) := by
    by_cases hg : ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
    · exact ⟨1,Or.inl rfl,fun _ => ⟨by simpa [data14,Info.lane,Affine.lane,Affine.budget] using hh.large,fun _ => hg⟩⟩
    have hv : 250219999999999999 < (hits fam jets H).card := by
      push Not at hg
      refine lt_of_lt_of_le (show 250219999999999999 < fam.labels.card by
        rw [←g.seed.count];decide) (Finset.card_le_card ?_)
      intro z hz
      exact mem_filter.mpr ⟨hz,hg z hz⟩
    exact ⟨2,Or.inr rfl,fun _ => ⟨by simpa [data14,Info.lane,Affine.lane,Affine.budget] using hv,fun h => by cases h⟩⟩
  obtain ⟨gap,hg,hm⟩ := hsplit
  cases h with
  | fixed h => exact ⟨0,0,Means.standard hh rfl,by omega,by omega,by omega,Or.inl h⟩
  | pair h₁ h₂ =>
    refine ⟨gap,0,hm 0,by omega,by omega,by omega,Or.inl ?_⟩
    rcases hg with rfl|rfl
    · exact h₁
    exact h₂
  | both ht hb h₁ h₂ h₃ h₄ =>
    by_cases he : summit H%2=0
    · refine ⟨gap,1,hm 1,fun _ => ⟨hb,he⟩,by omega,by omega,Or.inl ?_⟩
      rcases hg with rfl|rfl
      · exact h₁
      exact h₃
    refine ⟨gap,2,hm 2,by omega,fun _ => ⟨hb,by omega⟩,by omega,Or.inl ?_⟩
    rcases hg with rfl|rfl
    · exact h₂
    exact h₄
  | fork ht hb h₁ h₂ h₃ h₄ =>
    by_cases he : summit H%2=0
    · refine ⟨gap,1,hm 1,fun _ => ⟨hb,he⟩,by omega,by omega,Or.inl ?_⟩
      rcases hg with rfl|rfl
      · exact h₁
      exact h₃
    refine ⟨gap,2,hm 2,by omega,fun _ => ⟨hb,by omega⟩,by omega,?_⟩
    rcases hg with rfl|rfl
    · exact Or.inl h₂
    exact Or.inr ⟨ht,rfl,rfl,h₄⟩

theorem pairDegree14 (H : Form k) : Bevel.topPair H≤H.totalDegree := by
  refine Finset.sup_le fun x hx => ?_
  refine le_trans ?_ (show x.degree≤H.totalDegree from le_totalDegree hx)
  rw [DoubleCut.tag_eq,deg_eq]
  omega

theorem pairHigh14 (hi : Raw.index H≤7) : Bevel.topPair H≤3 := by
  refine Finset.sup_le fun x hx => ?_
  have h : ord x≤Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  rw [ord_eq] at h
  rw [DoubleCut.tag_eq]
  omega

theorem noMixed14 {F : MvPolynomial Coord E} (hu : idx F=7) (ht : Clipped.endWeight F≤1)
    (hm : pderiv 2 (pderiv 3 F)=0) : Banner.width F≤6 := by
  refine Finset.sup_le fun x hx => ?_
  have h : ord x≤7 := (Koala73.Loom.highest Fin.val F _ hx).trans hu.le
  have h' : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag F _ hx).trans ht
  rw [Clipped.tag_eq] at h'
  rw [ord_eq] at h
  change Banner.tail x≤6
  rw [Banner.tail_eq]
  by_contra! hhigh
  have he : x 3=1 ∧ x 2=2 := by omega
  obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
  simp [Finsupp.single_apply] at he
  obtain ⟨z,rfl⟩ := lower_term (show 0<y 2 by omega)
  have hz : z 3=0 ∧ z 2=1 := by
    simp [Finsupp.single_apply] at he
    omega
  have hzero := congrArg (fun f : MvPolynomial Coord E => f.coeff z) hm
  have hunit : (1:E)+1 ≠ 0 := by
    rw [one_add_one_eq_two]
    exact_mod_cast (CharP.cast_eq_zero_iff E 2130706433 2).not.mpr (by decide)
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_of_ne (by decide : (3:Coord)≠2),
    hz.1,hz.2,add_zero,Nat.cast_zero,Nat.cast_one,zero_add,mul_one] at hzero
  exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
end Aster71.Swell
end
