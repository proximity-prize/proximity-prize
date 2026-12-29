import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.PairLin
import ProximityPrize.SubmissionLower.SlopeLinear
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Aster71.Bevel

theorem slope_seven (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+4 ≤ topSlope H)
    (hl : 7≤b) (hr : b≤13) (hm : b≤m+3) (d : ℕ) (hd : d≤262144) :
    262144 + d*(b-1) ≤ (∑ i,(m-μ i)) + altitude d H := by
  by_cases hb8 : 8≤b
  · exact slope_four hi hc hp hb hu hs hb8 hr hm d hd
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  have hdeg : b-1 ≤ x.degree := by omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
    (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)
end Triple
end Aster71.Contact
end
end TripleFour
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
theorem Trace.spill_seven {χ L₀ L₁ y : ℕ} (τ : Trace ρ fam D S)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 7≤H.totalDegree)
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : topSlope H=L₁ ∨ y≤L₀-L₁)
    (hlin : Raw.index H=6 → H.totalDegree≤11 → Clipped.endWeight H≤1 := by omega) :
    Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) y μ := by
  refine ⟨?_,by
    intro hχ hb₁
    have hu : Raw.index H=6 := by omega
    have ht := hlin hu hb₁.le
    have hb' : H.totalDegree≤16 := by omega
    have hd : 131071≤131071+D.natDegree := by omega
    by_cases he : Aster71.Contact.Triple.LineEight.summit H%2=0
    · have a := Aster71.Contact.Triple.LineEight.plusReserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' he hd
      have b := Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a
    have a := Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
    have ho : Aster71.Contact.Triple.LineEight.summit H%2=1 := by omega
    have b := Aster71.Contact.Triple.LineEight.plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' ho hd
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a⟩
  intro M
  have hu : (if χ≤31 then 6 else 7)=Raw.index H := by split <;> omega
  rw [Bevel.credit,if_pos (by omega : χ<100),Bevel.baseCredit,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),spill]
  try dsimp only
  rw [hu,max_le_iff,max_le_iff,max_le_iff]
  have hv : ∀ n : ℕ, 1≤n → n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
      H.totalDegree+n≤topSlope H := by
    intro n hn hn'
    split at hn' <;> omega
  generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
  refine ⟨?_,?_,?_,?_⟩
  · split
    next h =>
      obtain ⟨h₆,h₁⟩ := h
      split_ifs with h₇ h₈ h₉
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve7 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      exact Nat.zero_le _
    exact Nat.zero_le _
  · split
    next ht =>
      obtain ⟨z,hz,hz'⟩ := hg ht
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hp (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  · split
    next h =>
      have hin := spill_crest (m:=M) (j:=G) (grid_inj ρ) IRSProfile.card_index hp rfl rfl
        (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _
  · split
    next h =>
      have hin := slope_seven (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl h.1
        (hv 4 (by decide) h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have := τ.tight;omega)
      rw [Nat.mul_comm (H.totalDegree-1)]
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _

end Aster71.Swell
end
