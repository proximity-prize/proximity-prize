import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.Odd107
import ProximityPrize.SubmissionLower.Slateord7_10
import ProximityPrize.SubmissionLower.Band107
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

structure Means (ρ : K →+* k) (fam : Family) (E : Type) [Field E]
    [Algebra (Polynomial k) E] (H : Form k) (f : Info) : Prop where
  money : Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H)<(hits fam (fieldJet E ρ fam) H).card
  spare : f.gap=1 → ∃ z ∈ fam.labels, eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) H) ≠ 0

theorem Trace.grant (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hf : Means ρ fam E H f)
    (hd : 705<D.natDegree) (hb : f.b=H.totalDegree) (hu : f.u=Raw.index H)
    (hs : topSlope H=f.b+j)
    (hD : f.family=2 → Clipped.endWeight H=2)
    (hL : f.family=1 → Raw.index H=6 ∧ Clipped.endWeight H≤1)
    (hE : f.parity=1 → f.b≤13 ∧ summit H%2=0)
    (hO : f.parity=2 → f.b≤13 ∧ summit H%2=1)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    (f.fund j).met (altitude (131071+D.natDegree) H) D.natDegree μ := by
  intro M
  simp only [Info.fund,max_le_iff]
  have h₀ : 131071 ≤ 131071+D.natDegree := Nat.le_add_right ..
  constructor
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.common
    split
    next hv =>
      obtain ⟨z,hz,hz'⟩ := hf.spare hv
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hp (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  split
  next h₂ =>
    apply le_trans _ (Nat.le_add_right ..)
    unfold Info.double
    split
    next h =>
      have : M=7 := h.2.2
      subst M
      exact τ.floor_reserve g hh (by omega) (hD h₂) hp 7 (by decide) (by decide) (by omega) hd
    split
    next h =>
      have : M=8 := h.2.2
      subst M
      exact τ.floor_reserve g hh (by omega) (hD h₂) hp 8 (by decide) (by decide) (by omega) hd
    exact Nat.zero_le _
  split
  next h₁ =>
    obtain ⟨hi,ht⟩ := hL h₁
    rw [max_le_iff,max_le_iff]
    refine ⟨?_,?_,?_⟩
    · apply le_trans _ (Nat.le_add_right ..)
      unfold Info.linear
      split_ifs with hl he he' he''
      · subst M
        exact reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
      · subst M
        exact reserve8 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
      · subst M
        exact reserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
      · exact Nat.zero_le _
      exact Nat.zero_le _
    · unfold Info.summit
      split
      next he =>
        obtain ⟨hl,hv⟩ := hE he
        apply le_trans _ (Nat.le_add_right ..)
        split_ifs with ha ha'
        · subst M
          exact plusReserve8 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀
        · subst M
          exact plusReserve10 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀
        exact Nat.zero_le _
      split
      next ho =>
        obtain ⟨hl,hv⟩ := hO ho
        split_ifs with ha ha'
        · subst M
          exact (plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans (Nat.le_add_right ..)
        · subst M
          rw [Info.depth,if_pos ⟨h₁,ho,rfl⟩]
          exact τ.oddTen g hh hi ht (by omega) hp hv
        exact Nat.zero_le _
      exact Nat.zero_le _
    · apply le_trans _ (Nat.le_add_right ..)
      unfold Info.slope
      split
      next hv =>
        have hx := slope_seven (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm hi
          (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have := τ.tight;omega)
        rw [Nat.mul_comm (131071+D.natDegree)] at hx
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₀) _) hx
      exact Nat.zero_le _
  exact Nat.zero_le _
end Aster71.Swell
end
