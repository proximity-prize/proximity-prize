import ProximityPrize.SubmissionLower.Test963Arc029
import ProximityPrize.SubmissionLower.Test963DoubleStrip
import ProximityPrize.SubmissionLower.Test963FacetCurve
import ProximityPrize.SubmissionLower.Test963DoubleMomentCount
import ProximityPrize.SubmissionLower.Test963DoubleMomentDepth
import ProximityPrize.SubmissionLower.Test963DoubleMomentDegree
import ProximityPrize.SubmissionLower.Test963DoubleMomentPoles
import ProximityPrize.SubmissionLower.Test963DoubleRowThree
import ProximityPrize.SubmissionLower.Test963CroppedPages

set_option autoImplicit false

section DoubleGuard
set_option autoImplicit false
/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

open DoubleCut

variable {Z₀ J M : ℕ}

theorem pair_total (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hp : h∈roofC φ l a b Z₀ J M n) (i : ℕ) :
    Ribbon φ (fun _ => 1) (f.coeff i) (copies h f) a := by
  apply ribbon_factor hφ hh hf _ i
  refine cloud_le.mpr fun j => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 j
  have hv : WeightCap (fun _ => 1) a P := by
    intro x hx
    rw [←Finsupp.degree_eq_weight_one]
    exact (strip_memC.mp (tail_memC.mp hP x hx)).1
  exact ⟨P,hv,hv,he⟩


theorem pair_cap (hp : h∈roofC φ r a b Z₀ J M (n+1)) :
    cloud E h≤sheet φ (DoubleCut.rate M) (DoubleCut.rate M) n n := by
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  have hv : WeightCap (DoubleCut.rate M) n P := fun x hx =>
    Nat.le_of_lt_succ (strip_memC.mp (tail_memC.mp hP x hx)).2.2.2.2
  exact ⟨P,hv,hv,he⟩

theorem pair_guarded [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p) (ht : H.totalDegree*a<p)
    (hm : Multiplicity φ δ l) (hu : 6*n < 6*l*(k+1))
    (hh : h≠0) (hr : h∈roofC φ r a b Z₀ J M (n+1))
    (hM : M=2 ∨ M=3) (hW : spanIndex M H=2*M) : Guarded E δ h k := by
  intro f hf he hk i
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (pair_total hφ hh hf hr i) (copies_pos hf) ht ?_ hz
  by_contra hx
  obtain ⟨u,hi⟩ := hm _ hz hx
  have h₂ : DoubleCut.rate M 2=2 := by rcases hM with rfl|rfl <;> decide
  have h₃ : DoubleCut.rate M 3=M := by rcases hM with rfl|rfl <;> decide
  have hc : Cut φ 2 (DoubleCut.rate M) (2*M) :=
    make_cut (by decide) (by omega) (by omega) (Koala73.Loom.cap_equiv.mp hW.le)
      ((hp H).mpr (dvd_refl _)) hn
  have hw := hc.width_bound hφ (ribbon_factor hφ hh hf (pair_cap hr) i) (trans_block hx hi)
  rw [h₂,h₃,mul_comm _ (2*M)] at hw
  have he := Nat.le_of_mul_le_mul_left hw (by omega)
  have := (Nat.mul_le_mul_left (6*l) hk).trans (show 6*l*copies h f ≤ 6*n by
    rw [mul_assoc];omega)
  exact hu.not_ge this
end Aster71.Plane
end
end
end DoubleGuard

section BevelRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {L δ i' h' k' : ℕ}

structure WindowFit (a w z q₀ : ℕ) : Prop where
  cap : Clipped.Fits a w z
  large : 2*z+2≤q₀
  small : 2*q₀≤w
  short : w≤2*q₀+z

def fitD (a w z q₀ : ℕ) :=
  fitsTest a w z && decide (2*z+2≤q₀ ∧ 2*q₀≤w ∧ w≤2*q₀+z)

theorem fitD_sound (h : fitD a w z q₀=true) : WindowFit a w z q₀ := by
  simp only [fitD,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fits_sound h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def countD (a w z q₀ r₀ b u t : ℕ) :=
  DoubleCut.volume a w z q₀ r₀ 0 t-DoubleCut.volume (a-b) (w-u) (z-2) (q₀-r₀) r₀ (2*r₀) t

def rowSeries (f : ℕ → ℕ) (w u q r i x : ℕ) : List Node → ℕ
  | [] => Contact.loop (fun n => f (r+n)*x) (w+1-r)
  | ⟨j,y⟩ :: xs =>
    let s := max r (stop w u q j)
    Contact.loop (fun n =>
      let t := r+n
      f t * (x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
      rowSeries f w u q s j y xs

theorem rowSeries_eq (f : ℕ → ℕ) (hq : 0<q) (hr : r≤w+1) (i x : ℕ) (xs : List Node) :
    rowSeries f w u q r i x xs =
      ∑ t ∈ Ico r (w+1),f t*bdr u q i x xs t := by
  induction xs generalizing r i x with
  | nil =>
    rw [rowSeries,Contact.loop_eq,sum_Ico_eq_sum_range]
    rfl
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    have hi : r≤max r (stop w u q j) := le_max_left _ _
    have he : stop w u q j≤w+1 := min_le_left ..
    have hs : max r (stop w u q j)≤w+1 := max_le hr he
    rw [rowSeries,←sum_Ico_consecutive _ hi hs,ih hs,Contact.loop_eq]
    refine congrArg₂ (·+·) ?_ ?_
    · rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun n hn => ?_
      have ht : r+n<stop w u q j := by rw [mem_range] at hn; omega
      rw [bdr,march,ite_eq_left ((stop_iff hq (ht.trans_le he)).mp ht)]
    · refine sum_congr rfl fun t ht => ?_
      obtain ⟨hb,ht⟩ := mem_Ico.mp ht
      have hj := (le_max_right r (stop w u q j)).trans hb
      simp only [bdr,march,ite_eq_right (mt (stop_iff hq ht).mpr (not_lt.mpr hj))]

end Aster71.Swell
end
end BevelRows
