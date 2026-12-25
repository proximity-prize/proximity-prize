import ProximityPrize.SubmissionLower.LegacyPart096
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option Elab.async true

section GroupLegacyPart097
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {T S : Finset (σ → k)} {P : Ideal (MvPolynomial σ k)} {b : ℚ}
  {t : (σ → k) → ℕ} {g : MvPolynomial σ k} {L : ℕ}
theorem Concentrated.spread_cap (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (hg : g ∉ P) (ht : ∀ x ∈ S, t x ≤ L) (hv : ∀ x ∈ S, g ∈ thick x (t x))
    {q : ℚ} (hq : g.totalDegree < q * b) :
    Cap (spread P S t) (dim P) (q * rate h.p P) := by
  let J := P ⊔ Ideal.span {g}
  obtain ⟨hd,hc⟩ :=
    principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime h.prime hg le_rfl
  have hp := h.positive
  have hj : dim J < dim P := hd.trans_lt (Nat.sub_lt hp (by decide))
  have hi := ((h.chosen.below J hj).sub hs).at_degree hd
  have hpos : 0 < q := by
    by_contra! hq'
    have hm := mul_nonpos_of_nonpos_of_nonneg
      hq' hb.le
    exact (Nat.cast_nonneg _).not_gt (hq.trans_le hm)
  refine Cap.accumulate (t := 1) (F := fun n => volume J S (n+L)) (spread_step hv ht)
    (hi.shift L) (by decide) hp (mul_pos hpos (rate_pos h.pos h.prime)) ?_
  have hcoef : 0 < (affineHilbertPolynomial P).leadingCoeff :=
    leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hh : 0 < (dim P : ℚ) := by exact_mod_cast hp
  have hh' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hq hh) hcoef
  have hv' : 0 < q * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff :=
    mul_pos (mul_pos hpos hh) hcoef
  calc
    _ ≤ h.p (dim P - 1) * (g.totalDegree * (dim P : ℚ) *
        (affineHilbertPolynomial P).leadingCoeff) := mul_le_mul_of_nonneg_left hc (h.pos _).le
    _ < _ := mul_lt_mul_of_pos_left hh' (h.pos (dim P-1))
    _ = h.p (dim P - 1) * b *
        (q * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.gap hv'.le
    _ = _ := by rw [rate]; push_cast; ring
theorem Concentrated.spread_price (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (hg : g ∉ P) (ht : ∀ x ∈ S, t x ≤ L)
    (hv : ∀ x ∈ S, g ∈ thick x (t x)) :
    ∀ᶠ n : ℕ in atTop, (∑ x ∈ S, (localSize P x n : ℚ)*t x)*b <
      ((g.totalDegree : ℚ)+1) * (rate h.p P * (n : ℚ)^dim P) := by
  let q := ((g.totalDegree : ℚ)+1/2)/b
  have hq : (g.totalDegree : ℚ) < q * b := by
    rw [show q*b = _ from div_mul_cancel₀ _ hb.ne']
    linarith
  have hq' : q < ((g.totalDegree : ℚ)+1)/b := div_lt_div_of_pos_right (by linarith) hb
  have he := (h.spread_cap hb hs hg ht hv hq).strict
    (mul_lt_mul_of_pos_right hq' (rate_pos h.pos h.prime))
  filter_upwards [he] with n hn
  have hm : (∑ x ∈ S, (localSize P x n : ℚ)*t x) ≤ spread P S t n := by
    exact_mod_cast spread_ge n
  apply (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm hb.le) _)
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hn hb)
  field_simp
end Koala73.Geometry
end
end
end GroupLegacyPart097

section GroupLegacyPart098
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {T S : Finset (σ → k)} {P : Ideal (MvPolynomial σ k)} {b : ℚ}
  {t : (σ → k) → ℕ} {g : MvPolynomial σ k} {L : ℕ}
theorem Concentrated.same_orders (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (ht : ∀ x ∈ S, t x ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ g : R, g ∉ P → (∀ x ∈ S, g ∈ thick x (t x)) →
      (∑ x ∈ S, (localSize P x n : ℚ)*t x)*b <
        ((g.totalDegree : ℚ)+1) * (rate h.p P * (n : ℚ)^dim P) := by
  let D (r : ℕ) := ∃ g : R, g ∉ P ∧ (∀ x ∈ S, g ∈ thick x (t x)) ∧ g.totalDegree = r
  by_cases hd : ∃ r, D r
  · obtain ⟨p,hp,hv,hdp⟩ := Nat.find_spec hd
    filter_upwards [h.spread_price hb hs hp ht hv] with n hn g hg hvg
    have hle : p.totalDegree ≤ g.totalDegree :=
      hdp.trans_le (Nat.find_min' hd ⟨g,hg,hvg,rfl⟩)
    have hr := rate_pos h.pos h.prime
    exact hn.trans_le (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hle) _) (by positivity))
  · exact Eventually.of_forall fun n g hg hv => (hd ⟨_,g,hg,hv,rfl⟩).elim
theorem Concentrated.all_orders (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : (σ → k) → ℕ, (∀ x ∈ S, t x ≤ L) →
      ∀ g : R, g ∉ P → (∀ x ∈ S, g ∈ thick x (t x)) →
      (∑ x ∈ S, (localSize P x n : ℚ)*t x)*b <
        ((g.totalDegree : ℚ)+1) * (rate h.p P * (n : ℚ)^dim P) := by
  let ext (a : S → Fin (L+1)) (x : σ → k) := if hx : x ∈ S then (a ⟨x,hx⟩).val else 0
  have he : ∀ᶠ n : ℕ in atTop, ∀ a ∈ (univ : Finset (S → Fin (L+1))),
      ∀ g : R, g ∉ P → (∀ x ∈ S, g ∈ thick x (ext a x)) →
      (∑ x ∈ S, (localSize P x n : ℚ)*ext a x)*b <
        ((g.totalDegree : ℚ)+1) * (rate h.p P * (n : ℚ)^dim P) := by
    refine (eventually_all_finset _).mpr fun a _ => h.same_orders hb hs (L := L) ?_
    intro x hx
    simp only [ext,dite_eq_left hx]
    exact Nat.le_of_lt_succ (a ⟨x,hx⟩).isLt
  filter_upwards [he] with n hn t ht g hg hv
  let a : S → Fin (L+1) := fun x => ⟨t x.val,Nat.lt_succ_of_le (ht _ x.property)⟩
  have ha (x : σ → k) (hx : x ∈ S) : ext a x = t x := by simp [ext,hx,a]
  convert hn a (mem_univ _) g hg (fun x hx => by rw [ha x hx]; exact hv x hx) using 2
  apply sum_congr rfl
  intro x hx
  rw [ha x hx]
end Koala73.Geometry
end
end
end GroupLegacyPart098

section GroupLegacyPart099
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {T S : Finset (σ → k)} {P : Ideal (MvPolynomial σ k)} {b : ℚ}
  {t : (σ → k) → ℕ} {g : MvPolynomial σ k} {L : ℕ}
theorem Concentrated.raw_mass (h : Concentrated b T P) (hb : 0 < b) (L : ℕ) :
    ∃ m : (σ → k) → ℚ, (∀ x ∈ sites T P, 0 ≤ m x) ∧ (∑ x ∈ sites T P, m x) = b ∧
      ∀ t : (σ → k) → ℕ, (∀ x ∈ sites T P, t x ≤ L) →
      ∀ g : R, g ∉ P → (∀ x ∈ sites T P, g ∈ thick x (t x)) →
      (∑ x ∈ sites T P, m x*t x) ≤ (g.totalDegree : ℚ)+1 := by
  obtain ⟨n,hn,he⟩ := (h.often.and_eventually
    (h.all_orders (S := sites T P) hb (filter_subset _ _) L)).exists
  let A := (volume P (sites T P) n : ℚ)
  have hr := rate_pos h.pos h.prime
  have ha : 0 < A := lt_of_le_of_lt (by positivity) hn
  refine ⟨fun x => (localSize P x n : ℚ)*(b/A),fun x _ => by positivity,?_,?_⟩
  · rw [←sum_mul,←Nat.cast_sum]
    change A * (b/A) = b
    field_simp
  intro t ht g hg hv
  have hl : (∑ x ∈ sites T P, (localSize P x n : ℚ)*t x)*b ≤ (g.totalDegree+1 : ℚ)*A :=
    (he t ht g hg hv).le.trans (mul_le_mul_of_nonneg_left hn.le (by positivity))
  simp_rw [mul_right_comm _ (b/A)]
  rw [←sum_mul,←mul_div_assoc,div_le_iff₀ ha]
  exact hl
def parcels {U Z : Type*} (s : Finset U) (e : U → Z) (m : U → ℚ) (z : Z) :=
  ∑ x ∈ s, if e x = z then m x else 0
theorem sum_parcels {U Z : Type*} {s : Finset U} {c : Finset Z} {e : U → Z}
    (he : ∀ x ∈ s, e x ∈ c) (m : U → ℚ) (f : Z → ℚ) :
    (∑ z ∈ c, parcels s e m z * f z) = ∑ x ∈ s, m x * f (e x) := by
  unfold parcels
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp [ite_mul,he x hx]
end Koala73.Geometry
end
end
end GroupLegacyPart099

section GroupLegacyPart100
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
structure Weights (c : Finset Z) (j : Z → σ → k) (w : σ → ℕ) (P : Ideal R) (L : ℕ) where
  m : Z → ℚ
  pos : ∀ z ∈ c, 0 ≤ m z
  cut : ∀ {g : R} {n : ℕ}, g ∉ P → WeightCap w n g →
    ∀ t : Z → ℕ, (∀ z ∈ c, t z ≤ L) → (∀ z ∈ c, g ∈ thick (j z) (t z)) →
      (∑ z ∈ c, m z*t z) ≤ (n : ℚ)+1
theorem Concentrated.weights [Fintype σ] {T : Finset (σ → k)} {v : σ → k}
    (h : Concentrated b T P) (hb : 0 < b) (L : ℕ)
    (hj : ∀ x ∈ sites T P, ∃ z ∈ c, project w v x = j z) :
    ∃ W : Weights c j w (downstairs w v P) L, (∑ z ∈ c, W.m z) = b := by
  obtain ⟨m,hm,hm',he⟩ := h.raw_mass hb L
  obtain ⟨x₀,hx₀⟩ := h.samples hb
  let label (x : σ → k) := if hx : x ∈ sites T P then (hj x hx).choose else (hj x₀ hx₀).choose
  have hl (x : σ → k) (hx : x ∈ sites T P) : label x ∈ c ∧ project w v x = j (label x) := by
    rw [show label x = (hj x hx).choose from dite_eq_left hx]
    exact (hj x hx).choose_spec
  have hl' (x : σ → k) (hx : x ∈ sites T P) := (hl x hx).1
  refine ⟨⟨parcels (sites T P) label m,?_,?_⟩,?_⟩
  · intro z _
    exact sum_nonneg fun x hx => by split; exact hm x hx; exact le_rfl
  · intro g n hg hc t ht hv
    rw [sum_parcels hl']
    refine (he (fun x => t (label x)) (fun x hx => ht _ (hl' x hx))
      (pull w v g) hg ?_).trans (add_le_add_left (Nat.cast_le.mpr (hc.fee v)) _)
    intro x hx
    apply thick_pull
    rw [(hl x hx).2]
    exact hv _ (hl' x hx)
  · simpa only [mul_one,hm'] using sum_parcels hl' m (fun _ => 1)
end Koala73.Geometry
end
end
end GroupLegacyPart100

section GroupLegacyPart101
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
namespace Weights
variable (W : Weights c j w P L) {n : ℕ} {g : MvPolynomial σ k}
def trim (hu : u ⊆ c) : Weights u j w P L where
  m := W.m
  pos := fun z hz => W.pos z (hu hz)
  cut := by
    intro g n hg hc t ht hv
    let r (z : Z) := if z ∈ u then t z else 0
    have h1 (z : Z) (_ : z ∈ c) : r z ≤ L := by
      unfold r
      split
      · exact ht _ (by assumption)
      · exact Nat.zero_le _
    have h2 (z : Z) (_ : z ∈ c) : g ∈ thick (j z) (r z) := by
      unfold r
      split
      · exact hv _ (by assumption)
      · exact in_thick.mpr fun _ h => by omega
    refine le_trans (le_of_eq ?_) (W.cut hg hc r h1 h2)
    calc
      _ = ∑ z ∈ u, W.m z * r z := sum_congr rfl fun z hz => by simp [r,hz]
      _ = _ := sum_subset hu fun z _ hz => by simp [r,hz]
theorem cost (hl : 0 < L) (hg : g ∉ P) (hc : WeightCap w n g) (hv : ∀ z ∈ c, eval (j z) g = 0) :
    (∑ z ∈ c, W.m z) ≤ n+1 := by
  simpa using W.cut hg hc (fun _ => 1) (fun _ _ => hl)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval]; exact hv z hz))
theorem atom (hl : 0 < L) (hg : g ∉ P) (hc : WeightCap w n g) {z : Z} (hz : z ∈ c)
    (hv : eval (j z) g = 0) : W.m z ≤ n+1 := by
  simpa only [sum_singleton,trim] using (W.trim (singleton_subset_iff.mpr hz)).cost
    hl hg hc (fun i hi => by rwa [mem_singleton.mp hi])
theorem retain (hu : u ⊆ c) (hl : 0 < L) (hg : g ∉ P) (hc : WeightCap w n g)
    (hv : ∀ z ∈ c, z ∉ u → eval (j z) g = 0) :
    (∑ z ∈ c, W.m z) - (n+1) ≤ ∑ z ∈ u, (W.trim hu).m z := by
  have hh : (∑ z ∈ c \ u, W.m z) ≤ n+1 :=
    (W.trim sdiff_subset).cost hl hg hc
      (fun z hz => hv z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2)
  change _ ≤ ∑ z ∈ u, W.m z
  rw [sum_sdiff_eq_sub hu] at hh
  linarith
end Weights
end Koala73.Geometry
end
end
end GroupLegacyPart101

section GroupLegacyPart102
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
namespace Weights
variable (W : Weights c j w P L)
def total := ∑ z ∈ c, W.m z
end Weights
end Koala73.Geometry
end
end
end GroupLegacyPart102

section GroupLegacyPart103
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : Z → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem missing_test {T : Finset ι} {x : σ → k} {e : ℕ}
    (hv : Function.Injective v) (hn : ∀ i ∈ T, v i ≠ 0)
    (ht : e+d ≤ T.card) (hb : eval x B ≠ 0)
    (H : Finset ι) (he : ∀ i ∈ T, eval x (tests d v r B G i) = 0 ↔ i ∈ H) :
    (short d e T v r B G).det ∈ thick x (e - (T \ H).card) ∧
    ((T \ H).card = e → eval x (short d e T v r B G).det ≠ 0) := by
  have he' : T.filter (fun i => eval x (tests d v r B G i) ≠ 0) = T \ H := by
    ext i
    rw [mem_filter,Finset.mem_sdiff]
    exact and_congr_right fun hi => not_congr (he i hi)
  constructor
  · by_cases heq : (T \ H).card ≤ e
    · apply short_order hv hn ht hb
      rw [he']
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      exact in_thick.mpr fun _ h => by omega
  · intro heq
    exact short_exact hv hn ht hb (by rwa [he'])
theorem test_weight (v r : ι → k) (hv : Function.Injective v)
    (hn : ∀ i ∈ S, v i ≠ 0) (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests d v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ d, WeightCap w (m+l*n) (G l))
    {T : Finset ι} (ht : T ⊆ S)
    {e : ℕ} (hsize : e+d ≤ T.card) {z : Z} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
    ∃ g : R, g ∉ P ∧ WeightCap w (e*m+spanCost e*n) g ∧
      ∀ y ∈ c, g ∈ thick (j y) (e - (T \ A y).card) := by
  have hi (y : Z) (hy : y ∈ c) :=
    missing_test hv (fun i h => hn i (ht h)) hsize (hb y hy)
      (A y) (v := v) (r := r) (G := G) (fun i h => he y hy i (ht h))
  exact ⟨_,fun hh => (hi z hz).2 hmiss (hon _ hh z hz),short_price hc hg,fun y hy => (hi y hy).1⟩
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
variable {τ : Type*} {F : τ → MvPolynomial σ k} {j' : Z → τ → k} {w' : τ → ℕ}
theorem mapped_eval {x : σ → k} {y : τ → k} (hx : ∀ i, eval x (F i) = y i)
    (p : MvPolynomial τ k) : eval x (aeval (R := k) F p) = eval y p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,aeval_X,eval_X,hx]
theorem mapped_thick {x : σ → k} {y : τ → k} (hx : ∀ i, eval x (F i) = y i)
    {p : MvPolynomial τ k} (hp : p ∈ thick y L) : aeval (R := k) F p ∈ thick x L := by
  have h1 : (thick y 1).map (aeval (R := k) F) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    change aeval (R := k) F g ∈ thick x 1
    rw [thick_one,aeval_eq_eval,mapped_eval hx,←aeval_eq_eval]
    exact thick_one.mp hg
  have ht : (thick y L).map (aeval (R := k) F) ≤ thick x L := by
    rw [thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
    exact Ideal.pow_right_mono h1 _
  exact ht (Ideal.mem_map_of_mem _ hp)
theorem mapped_price [Fintype τ] (hf : ∀ i, (F i).totalDegree ≤ w' i)
    {p : MvPolynomial τ k} (hp : WeightCap w' L p) : (aeval (R := k) F p).totalDegree ≤ L := by
  have hh : WeightCap (fun _ => 1) L (aeval (R := k) F p) := by
    refine hp.substitute (aeval (R := k) F).toRingHom (fun r => ?_) (fun i => ?_)
    · change WeightCap _ _ (aeval (R := k) F (C r))
      rw [aeval_C]
      exact WeightCap.const _
    · change WeightCap _ _ (aeval (R := k) F (X i))
      rw [aeval_X]
      exact WeightCap.of_total (hf _)
  apply Finset.sup_le
  intro i hi
  change Finsupp.degree i ≤ L
  rw [Finsupp.degree_eq_weight_one]
  exact hh i hi
theorem Concentrated.mapped_weights [Finite σ] [Fintype τ] {T : Finset (σ → k)}
    (h : Concentrated b T P) (hb : 0 < b) (L : ℕ) (hf : ∀ i, (F i).totalDegree ≤ w' i)
    (hj : ∀ x ∈ sites T P, ∃ z ∈ c, ∀ i, eval x (F i) = j' z i) :
    ∃ W : Weights c j' w' (P.comap (aeval (R := k) F).toRingHom) L, (∑ z ∈ c, W.m z) = b := by
  obtain ⟨m,hm,hm',he⟩ := h.raw_mass hb L
  obtain ⟨x₀,hx₀⟩ := h.samples hb
  let label (x : σ → k) := if hx : x ∈ sites T P then (hj x hx).choose else (hj x₀ hx₀).choose
  have hl (x : σ → k) (hx : x ∈ sites T P) : label x ∈ c ∧ ∀ i, eval x (F i) = j' (label x) i := by
    rw [show label x = (hj x hx).choose from dite_eq_left hx]
    exact (hj x hx).choose_spec
  have hl' (x : σ → k) (hx : x ∈ sites T P) := (hl x hx).1
  refine ⟨⟨parcels (sites T P) label m,?_,?_⟩,?_⟩
  · intro z _
    exact sum_nonneg fun x hx => by split; exact hm x hx; exact le_rfl
  · intro g n hg hc t ht hv
    rw [sum_parcels hl']
    refine (he (fun x => t (label x)) (fun x hx => ht _ (hl' x hx))
      (aeval (R := k) F g) hg ?_).trans (add_le_add_left (Nat.cast_le.mpr (mapped_price hf hc)) _)
    exact fun x hx => mapped_thick (hl x hx).2 (hv _ (hl' x hx))
  · simpa only [mul_one,hm'] using sum_parcels hl' m (fun _ => 1)
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {R : Type*} [CommRing R] {a b : R} {h k m n u v d E : ℕ} {P Q : R[X]}
namespace Size
variable (s : Size R)
def within (a : R) (u h : ℕ) := a ≠ 0 → ∃ v, s.ok a v ∧ v + u ≤ h
theorem within_zero : s.within 0 u h := fun hn => (hn rfl).elim
theorem within_ok (h₁ : s.within a u h) (hh : h ≤ k+u) : s.ok a k := by
  by_cases ha : a = 0
  · rw [ha]; exact s.zero _
  obtain ⟨i,hi,hv⟩ := h₁ ha
  exact s.up hi (by omega)
theorem within_mul (ha : s.within a u h) (hb : s.within b v k) :
    s.within (a*b) (u+v) (h+k) := by
  intro hn
  obtain ⟨i,hi,hi'⟩ := ha (fun he => hn (he ▸ zero_mul b))
  obtain ⟨j,hj,hj'⟩ := hb (fun he => hn (he ▸ mul_zero a))
  exact ⟨_,s.mul hi hj,by omega⟩
theorem within_prod {I : Type*} {t : Finset I} {f : I → R} {u h : I → ℕ}
    (ha : ∀ i ∈ t, s.within (f i) (u i) (h i)) :
    s.within (∏ i ∈ t, f i) (∑ i ∈ t, u i) (∑ i ∈ t, h i) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty]
    exact fun _ => ⟨0,s.one,le_rfl⟩
  | @insert i t hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact s.within_mul (ha i (mem_insert_self _ _))
      (ih (fun j hj => ha _ (mem_insert_of_mem hj)))
def graded (P : R[X]) (h d : ℕ) := ∀ i, s.within (P.coeff i) (i*d) h
theorem entry (hp : s.graded P h d) {i j : ℕ} (hi : j ≤ i) :
    s.within (P.coeff (i-j)) (i*d) (h+j*d) := by
  intro ha
  obtain ⟨e,he,he'⟩ := hp (i-j) ha
  have : (i-j)*d+j*d = i*d := by rw [← add_mul,Nat.sub_add_cancel hi]
  exact ⟨e,he,by omega⟩
end Size
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {R : Type*} [CommRing R] {a b : R} {h k m n u v d E : ℕ} {P Q : R[X]}
namespace Size
variable (s : Size R)
theorem graded_res (hp : s.graded P h d) (hq : s.graded Q k d)
    (hs : m*k+n*h ≤ E+m*n*d) : s.ok (resultant P Q m n) E := by
  let M := P.sylvester Q m n
  change s.ok M.det _
  rw [Matrix.det_apply]
  apply s.sum_ok
  intro π _
  let w := fun i : Fin (m+n) => (π i).val * d
  have hl (l : Fin m) : s.within (M (π (l.castAdd n)) (l.castAdd n))
      (w (l.castAdd n)) (k+l.val*d) := by
    simp only [M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
    split
    · next he => exact s.entry hq he.1
    · exact s.within_zero
  have hr (l : Fin n) : s.within (M (π (l.natAdd m)) (l.natAdd m))
      (w (l.natAdd m)) (h+l.val*d) := by
    simp only [M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
    split
    · next he => exact s.entry hp he.1
    · exact s.within_zero
  have hu := s.within_mul (s.within_prod (t:=univ) (fun l _ => hl l))
    (s.within_prod (t:=univ) (fun l _ => hr l))
  have he : s.ok (∏ i, M (π i) i) E := by
    rw [Fin.prod_univ_add]
    apply s.within_ok hu
    rw [← Fin.sum_univ_add w]
    change _ ≤ E+∑ i, (π i).val*d
    rw [Equiv.sum_comp π (fun i => i.val*d),Fin.sum_univ_add (fun i => i.val*d)]
    simp only [Fin.val_natAdd,Fin.val_castAdd,add_mul,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
    rw [show n*(m*d)=m*n*d by ring]
    omega
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with ee | ee
  · simpa [ee] using he
  · simpa [ee] using s.neg he
end Size
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {m n u v d E e : ℕ}
  {P Q R : Polynomial (Polynomial A)} {l U : A[X]}
theorem Fit.tall (h : Fit P E d) (he : E ≤ e) : Fit P e d :=
  fun i hi => (h i hi).trans he
theorem Fit.times_const (h : Fit P E d) (hl : l.natDegree ≤ n) :
    Fit (C l * P) (n+E) d := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have hk := h i (right_ne_zero_of_mul hi)
  have := natDegree_mul_le (p:=l) (q:=P.coeff i)
  omega
theorem Fit.difference (h : Fit P E d) (hk : Fit Q E d) :
    Fit (P-Q) E d := by
  intro i hi
  rw [coeff_sub] at hi ⊢
  by_cases hp : P.coeff i = 0
  · rw [hp,zero_sub,natDegree_neg]
    exact hk _ (fun he => hi (by rw [hp,he,sub_zero]))
  by_cases hq : Q.coeff i = 0
  · rw [hq,sub_zero]; exact h _ hp
  exact (Nat.add_le_add_right (natDegree_sub_le ..) _).trans (by
    have := h _ hp; have := hk _ hq; omega)
theorem Fit.radial (h : Fit P E d) :
    Fit (Polynomial.X*derivative P) E d := by
  intro i hi
  cases i with
  | zero => simp at hi
  | succ i =>
    rw [coeff_X_mul,coeff_derivative] at hi ⊢
    have hc : (↑i+1 : A[X]) = C ((i : A)+1) := by simp
    rw [hc]
    exact (Nat.add_le_add_right (natDegree_mul_C_le ..) _).trans
      (h _ (left_ne_zero_of_mul hi))
theorem Fit.base (h : Fit P E d) : Fit (byCoeff (speed A) P) E d := by
  intro i hi
  rw [byCoeff_at,speed_eq] at hi ⊢
  have hp := h i (fun he => hi (by rw [he,map_zero]))
  exact (Nat.add_le_add_right ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) _).trans hp
theorem Fit.packed (h : Fit P E d) :
    (Size.deg A).lift.graded (P.map C) E d := by
  intro i
  rw [coeff_map]
  exact fun hn => ⟨_, (Size.deg A).c_ok (v:=P.coeff i) (show (Size.deg A).ok _ (P.coeff i).natDegree from le_rfl),
    h _ (fun he => hn (by rw [he,map_zero]))⟩
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {m n u v d E e : ℕ}
  {P Q R : Polynomial (Polynomial A)} {l U : A[X]}
theorem cubic_graded (hP : Fit P E d) (hQ : Fit Q E d) (hR : Fit R E d) :
    (Size.deg A).lift.graded (cubic P Q R 0) E d := by
  let δ := Size.deg A
  intro i
  simp only [cubic,Polynomial.map_zero,zero_mul,add_zero,coeff_add,coeff_mul_C,coeff_map]
  intro hn
  have hg : i*d ≤ E := by
    by_contra! hu
    have ha (Y : Polynomial (Polynomial A)) (hy : Fit Y E d) : Y.coeff i = 0 := by
      by_contra hh
      have := hy _ hh
      omega
    rw [ha _ hP,ha _ hQ,ha _ hR,map_zero,zero_mul,zero_mul,add_zero,add_zero] at hn
    exact hn rfl
  refine ⟨E-i*d,?_,by omega⟩
  apply δ.lift.add
  · apply δ.lift.add
    · exact δ.c_ok (hP.slice i)
    · exact δ.lift.mul (δ.c_ok (hQ.slice i)) (δ.x_ok 0)
  · exact δ.lift.mul (δ.c_ok (hR.slice i)) (δ.xp_ok 2)
theorem seed_graded (hP : Fit P E d) (hl : l.natDegree ≤ n) (hu : U.natDegree ≤ n)
    (hh : m*(n+E)+m*E ≤ e+m*m*d) :
    ∀ i, ((seed m l U P).coeff i).natDegree ≤ e := by
  apply (Size.deg A).lift.graded_res hP.packed _ hh
  have hs := hP.dy.tall (Nat.sub_le E d)
  apply cubic_graded _ (hP.base.times_const hl) (hs.times_const hl)
  rw [sub_mul]
  exact (hP.radial.tall (Nat.le_add_left _ _)).difference (hs.times_const hu)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
structure UnitJet (R : Type) [CommRing R] where
  t : R
  u : R
  v : R
  w : R
namespace UnitJet
variable (J : UnitJet R)
def raw (h a b c : ℕ) : R := J.t^h * J.u^a * J.v^b * J.w^c
def one : R := J.u-J.t*J.v
def two : R := J.one+J.t^2*J.w
def cross : R := J.u*J.v-J.t*J.v^2+J.t*J.u*J.w
def block (i j k h a b c : ℕ) : R :=
  J.two^i*J.cross^j*J.one^k*J.raw h a b c
theorem plain : J.block 0 0 0 h a b c = J.raw h a b c := by simp [block]
theorem break_one :
    J.block i j (k+1) h a b c =
      J.block i j k h (a+1) b c - J.block i j k (h+1) a (b+1) c := by
  simp only [block,pow_succ,raw,one];ring
theorem break_two :
    J.block (i+1) j k h a b c =
      J.block i j k h (a+1) b c - J.block i j k (h+1) a (b+1) c +
        J.block i j k (h+2) a b (c+1) := by
  simp only [block,pow_succ,raw,two,one];ring
theorem break_cross :
    J.block i (j+1) k h a b c =
      J.block i j k h (a+1) (b+1) c - J.block i j k (h+1) a (b+2) c +
        J.block i j k (h+1) (a+1) b (c+1) := by
  simp only [block,pow_succ,raw,cross];ring
end UnitJet
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
namespace UnitJet
variable (J : UnitJet R) (S : Submodule F R)
theorem plus_mem {x y : R} (h : x-y ∈ S) (hy : y ∈ S) : x ∈ S := by
  simpa using S.add_mem h hy
theorem exchange (L : ℕ) (hn : i+j+k ≤ n) (hc : b+j+2*c ≥ L)
    (hb : a+b+c+i+2*j+k ≤ B) (hw : b+2*c+2*i+2*j+k ≤ W)
    (hf : ∀ h a b c, a+b+c ≤ B → L < b+2*c → b+2*c ≤ W → J.raw h a b c ∈ S) :
    J.block i j k h a b c - J.raw h (a+i+j+k) (b+j) c ∈ S := by
  induction n generalizing i j k h a b c with
  | zero =>
    obtain ⟨rfl,rfl,rfl⟩ : i=0 ∧ j=0 ∧ k=0 := by omega
    simp [plain]
  | succ n ih =>
    have tail (i j k h a b c : ℕ) (hn : i+j+k ≤ n) (hc : L < b+j+2*c)
        (hb : a+b+c+i+2*j+k ≤ B) (hw : b+2*c+2*i+2*j+k ≤ W) :
        J.block i j k h a b c ∈ S := by
      exact plus_mem S (ih hn hc.le hb hw) (hf _ _ _ _ (by omega) (by omega) (by omega))
    cases k with
    | succ k =>
      rw [break_one,sub_right_comm,show a+i+j+(k+1) = a+1+i+j+k by omega]
      exact S.sub_mem (ih (by omega) (by omega) (by omega) (by omega))
        (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    | zero =>
      cases j with
      | succ j =>
        rw [break_cross,add_sub_right_comm,sub_right_comm,
          show a+i+(j+1)+0 = a+1+i+j+0 by omega,show b+(j+1) = b+1+j by omega]
        exact S.add_mem (S.sub_mem (ih (by omega) (by omega) (by omega) (by omega))
          (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)))
          (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      | zero =>
        cases i with
        | zero => simp [plain]
        | succ i =>
          rw [break_two,add_sub_right_comm,sub_right_comm,
            show a+(i+1)+0+0 = a+1+i+0+0 by omega]
          exact S.add_mem (S.sub_mem (ih (by omega) (by omega) (by omega) (by omega))
            (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)))
            (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
end UnitJet
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
def gap (W b c : ℕ) := min (2*(W-(b+2*c))) (W-2*c)
def count (W m a b c : ℕ) := m-(a+min (2*a) (gap W b c))
theorem pack (hw : b+2*c ≤ W) (hh : count W m a b c ≤ h) :
    ∃ i j k r s : ℕ, a=r+i+j+k ∧ b=s+j ∧
      s+2*c+2*i+2*j+k ≤ W ∧ m ≤ h+r+3*i+3*j+2*k := by
  unfold count gap at hh
  let d := min (2*a) (min (2*(W-(b+2*c))) (W-2*c))
  let u := d/2
  let j := min b u
  exact ⟨u-j,j,d%2,a-u-d%2,b-j,by omega⟩
namespace UnitJet
variable (J : UnitJet R) (S : Submodule F R)
structure Hit (J : UnitJet R) (m : ℕ) : Prop where
  gone : J.t^m = 0
  first : J.t ∣ J.u
  next : J.t^2 ∣ J.one
  last : J.t^3 ∣ J.two
  cross_ok : J.t^3 ∣ J.cross
theorem zero_block (hp : J.Hit m) (hh : m ≤ h+a+3*i+3*j+2*k) :
    J.block i j k h a b c = 0 := by
  have he : J.t^(h+a+3*i+3*j+2*k) = 0 := by
    have := pow_dvd_pow J.t hh
    rwa [hp.gone,zero_dvd_iff] at this
  have hd : J.t^(h+a+3*i+3*j+2*k) ∣ J.block i j k h a b c := by
    rw [show h+a+3*i+3*j+2*k=3*i+3*j+2*k+(h+a) by omega,block,raw,
      pow_add,pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hp.last i)
      (pow_dvd_pow_of_dvd hp.cross_ok j)) (pow_dvd_pow_of_dvd hp.next k))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl
        (pow_dvd_pow_of_dvd hp.first a)) _) _)
  rwa [he,zero_dvd_iff] at hd
theorem reduce (hp : J.Hit m)
    (hs : ∀ h a b c, a+b+c ≤ B → b+2*c ≤ W → h < count W m a b c → J.raw h a b c ∈ S)
    (hb : a+b+c ≤ B) (hw : b+2*c ≤ W) : J.raw h a b c ∈ S := by
  suffices ∀ n h a b c, a+b+c ≤ B → b+2*c ≤ W → W-(b+2*c) < n → J.raw h a b c ∈ S from
    this (W+1) _ _ _ _ hb hw (by omega)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro h a b c h₁ h₂ h₃
    by_cases hh : h < count W m a b c
    · exact hs _ _ _ _ h₁ h₂ hh
    obtain ⟨i,j,k,r,s,rfl,rfl,h₄,h₅⟩ := pack h₂ (le_of_not_gt hh)
    have he := J.exchange S (h:=h) (a:=r) (s+j+2*c) (B:=B) (i:=i) (j:=j) (k:=k)
      le_rfl le_rfl (by omega) h₄ (fun _ _ _ _ h₁ h₂ h₃ => ih _ _ _ _ h₁ h₃ (by omega))
    rwa [J.zero_block hp h₅,zero_sub,Submodule.neg_mem_iff] at he
end UnitJet
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
abbrev localIdeal (x : F) (m : ℕ) := Ideal.span {(Polynomial.X - C x)^m}
abbrev Here (x : F) (m : ℕ) := F[X] ⧸ localIdeal x m
abbrev inc (x : F) (m : ℕ) := Ideal.Quotient.mkₐ F (localIdeal x m)
abbrev At (x y : F) := {g : F[X] // g.eval x = y}
abbrev Place (x y : F) (m : ℕ) := At x y → Here x m
def adjust (x y : F) (m : ℕ) : UnitJet (Place x y m) where
  t := fun _ => inc x m (Polynomial.X - C x)
  u := fun g => inc x m (g.val - C y)
  v := fun g => inc x m (hasseDeriv 1 g.val)
  w := fun g => inc x m (hasseDeriv 2 g.val)
theorem inc_eq {x : F} {f : F[X]} :
    inc x m f = 0 ↔ (Polynomial.X-C x)^m ∣ f := by
  rw [inc,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
theorem expand {x y : F} (g : At x y) :
    ∃ f : F[X], g.val-C y=(Polynomial.X-C x)*f ∧
      hasseDeriv 1 g.val = (Polynomial.X-C x)*derivative f+f ∧
      hasseDeriv 2 g.val = (Polynomial.X-C x)*hasseDeriv 2 f+derivative f := by
  have hd : Polynomial.X-C x ∣ g.val-C y := dvd_iff_isRoot.mpr (by
    rw [IsRoot.def,eval_sub,eval_C,g.property,sub_self])
  obtain ⟨f,hf⟩ := hd
  refine ⟨f,hf,?_,?_⟩
  · rw [hasseDeriv_one,← sub_add_cancel g.val (C y),hf,derivative_add,derivative_C,add_zero,
      derivative_mul,derivative_sub,derivative_C,derivative_X]
    ring
  rw [← sub_add_cancel g.val (C y),hf,map_add,hasseDeriv_C _ _ (by decide),add_zero,hasseDeriv_mul,
    show 2=1+1 from rfl,Nat.sum_antidiagonal_succ,Nat.sum_antidiagonal_succ]
  simp [hasseDeriv_zero,hasseDeriv_one,hasseDeriv_X _ (by decide : 1 < 2),
    hasseDeriv_C _ _ (by decide : 0 < 2)]
theorem hit (x y : F) (m : ℕ) : (adjust x y m).Hit m := by
  choose f h₀ h₁ h₂ using fun g : At x y => expand g
  have hu : (adjust x y m).t ∣ (adjust x y m).u := by
    refine ⟨fun g => inc x m (f g),?_⟩
    funext g
    simp only [Pi.mul_apply,adjust,h₀ g,map_mul]
  have hv : (adjust x y m).t^2 ∣ (adjust x y m).one := by
    refine ⟨fun g => -inc x m (derivative (f g)),?_⟩
    funext g
    simp only [UnitJet.one,adjust,Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,h₀ g,h₁ g,map_mul,map_add]
    ring
  have hw : (adjust x y m).t^3 ∣ (adjust x y m).two := by
    refine ⟨fun g => inc x m (hasseDeriv 2 (f g)),?_⟩
    funext g
    simp only [UnitJet.two,UnitJet.one,adjust,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
      h₀ g,h₁ g,h₂ g,map_mul,map_add]
    ring
  refine ⟨?_,hu,hv,hw,?_⟩
  · funext g
    simp only [adjust,Pi.pow_apply,Pi.zero_apply,← map_pow]
    exact inc_eq.mpr dvd_rfl
  · let J := adjust x y m
    rw [show J.cross = J.two*J.v + J.t*J.one*J.w by unfold UnitJet.cross UnitJet.two UnitJet.one;ring]
    refine dvd_add (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_left ?_ _)
    rw [show 3=2+1 from rfl,pow_succ']
    exact mul_dvd_mul dvd_rfl hv
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
variable {N : ℕ → ℕ → ℕ → ℕ}
abbrev Box (W B : ℕ) (N : ℕ → ℕ → ℕ → ℕ) :=
  Σ c : Fin (W/2+1), Σ b : Fin (W-2*c.val+1), Σ a : Fin (B-b.val-c.val+1), Fin (N a b c)
namespace Box
variable (i : Box W B N)
abbrev z := i.1.val
abbrev y := i.2.1.val
abbrev x := i.2.2.1.val
abbrev t := i.2.2.2.val
theorem time : i.t < N i.x i.y i.z := i.2.2.2.isLt
theorem cw : i.y+2*i.z ≤ W := by
  have := i.2.1.isLt
  have := i.1.isLt
  unfold y z
  omega
theorem cb (hw : W ≤ B) : i.x+i.y+i.z ≤ B := by
  have := i.cw
  have := i.2.2.1.isLt
  unfold x y z at *
  omega
theorem pick (hb : a+b+c ≤ B) (hw : b+2*c ≤ W)
    (ht : h < N a b c) :
    ∃ i : Box W B N, i.t = h ∧ i.x = a ∧ i.y = b ∧ i.z = c :=
  ⟨⟨⟨c,by omega⟩,⟨b,by change b < W-2*c+1;omega⟩,⟨a,by change a < B-b-c+1;omega⟩,⟨h,ht⟩⟩,rfl,rfl,rfl,rfl⟩
theorem together {j : Box W B N} (ht : i.t=j.t) (hx : i.x=j.x) (hy : i.y=j.y)
    (hz : i.z=j.z) : i=j := by
  rcases i with ⟨c,b,a,h⟩
  rcases j with ⟨c',b',a',h'⟩
  obtain rfl := Fin.ext (show c.val=c'.val from hz)
  obtain rfl := Fin.ext (show b.val=b'.val from hy)
  obtain rfl := Fin.ext (show a.val=a'.val from hx)
  obtain rfl := Fin.ext (show h.val=h'.val from ht)
  rfl
end Box
def width (W B : ℕ) (N : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ c ∈ range (W/2+1), ∑ b ∈ range (W-2*c+1), ∑ a ∈ range (B-b-c+1), N a b c
theorem card_width : Fintype.card (Box W B N) = width W B N := by
  simp only [Box,Fintype.card_sigma,Fintype.card_fin]
  unfold width
  simp_rw [← Fin.sum_univ_eq_sum_range]
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
variable {N : ℕ → ℕ → ℕ → ℕ}
def expon (i : Box W B N) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i.x,i.y,i.z]
def assemble (p : Box W B N → F) : MvPolynomial (Fin 3) F[X] :=
  ∑ i, MvPolynomial.monomial (expon i) (C (p i)*Polynomial.X^i.t)
theorem recover (p : Box W B N → F) (i : Box W B N) :
    ((assemble p).coeff (expon i)).coeff i.t = p i := by
  rw [assemble,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,sum_eq_single i]
  · rw [MvPolynomial.coeff_monomial,if_pos rfl,coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one]
  · intro j _ hji
    rw [MvPolynomial.coeff_monomial]
    split
    · rename_i h
      have ht : i.t ≠ j.t := fun ht => hji (j.together ht.symm
        (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 2))
      rw [coeff_C_mul,coeff_X_pow,if_neg ht,mul_zero]
    · rw [Polynomial.coeff_zero]
  · simp
theorem assemble_ne {p : Box W B N → F} (hp : ∃ i, p i ≠ 0) : assemble p ≠ 0 := by
  obtain ⟨i,hi⟩ := hp
  intro hz
  apply hi
  rw [← recover p i,hz]
  simp
def jets (g : F[X]) (j : Fin 3) := hasseDeriv j.val g
theorem mon_eval (g : F[X]) (i : Box W B N) (v : F) :
    MvPolynomial.eval (jets g) (MvPolynomial.monomial (expon i) (C v*Polynomial.X^i.t)) =
    C v*(Polynomial.X^i.t*g^i.x*(hasseDeriv 1 g)^i.y*(hasseDeriv 2 g)^i.z) := by
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  change C v*Polynomial.X^i.t*((hasseDeriv 0 g)^i.x * ((hasseDeriv 1 g)^i.y *
    ((hasseDeriv 2 g)^i.z*1))) = _
  simp only [hasseDeriv_zero,LinearMap.id_apply,mul_one,mul_assoc]
end Koala73.Trim
end
end
end GroupLegacyPart103
