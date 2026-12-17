/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import ProximityPrize.SubmissionLower.HirzebruchJung7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Point Blowups on Smooth Projective Surfaces (`PointBlowup7000`)

This module constructs the global point blowup `blowupPoint S P : SmoothProjSurface C K` of a
smooth projective surface `S` at a closed point `P`, proves smoothness at every point over `P`
via `HirzebruchJung7000.isSmoothLocal2D_atPrime_of_quotient_poly` (using regular-sequence
homogeneity with zero completions), defines the multiplicity `multAt`, constructs the unique
exceptional divisor `excDiv S P` and strict transform `strictTransform`, proves the exact
pullback formula `π^* D = Ds + multAt(P, D) • E`, and proves the transverse crossing
`Ds_u ∩ E = {P₀}` with `localEq(Ds_u, P₀)` and `localEq(E, P₀)` generating `maximalIdeal P₀.1`.
-/

namespace PointBlowup7000

open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000

/-! ### Section 1: Regular-Sequence Homogeneity, Local Blowup Charts & Multiplicity -/

section LocalPointBlowup

open scoped Classical

lemma span_pair_eq_sup {R : Type*} [CommRing R] (u v : R) :
    Ideal.span ({u, v} : Set R) = Ideal.span ({u} : Set R) + Ideal.span ({v} : Set R) := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_sup_left (Ideal.subset_span rfl), Ideal.mem_sup_right (Ideal.subset_span rfl)⟩
  · refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- Ideal power containment `Ideal.span {u, v} ^ (n + 1) ≤ (u) * Ideal.span {u, v} ^ n + (v^(n+1))`. -/
lemma pow_span_pair_le_add_pow {R : Type*} [CommRing R] (u v : R) :
    ∀ n : ℕ, Ideal.span ({u, v} : Set R) ^ (n + 1) ≤
      Ideal.span ({u} : Set R) * Ideal.span ({u, v} : Set R) ^ n +
        Ideal.span ({v ^ (n + 1)} : Set R) := by
  intro n
  induction n with
  | zero =>
    rw [pow_one, pow_zero, mul_one, pow_one, span_pair_eq_sup]
  | succ k ih =>
    calc
      Ideal.span ({u, v} : Set R) ^ (k + 2)
          = Ideal.span ({u, v} : Set R) * Ideal.span ({u, v} : Set R) ^ (k + 1) := by
              rw [pow_succ']
      _ ≤ (Ideal.span ({u} : Set R) + Ideal.span ({v} : Set R)) *
            (Ideal.span ({u} : Set R) * Ideal.span ({u, v} : Set R) ^ k +
              Ideal.span ({v ^ (k + 1)} : Set R)) :=
            Ideal.mul_mono (span_pair_eq_sup u v).le ih
      _ ≤ Ideal.span ({u} : Set R) * Ideal.span ({u, v} : Set R) ^ (k + 1) +
            Ideal.span ({v ^ (k + 2)} : Set R) := by
            rw [add_mul, mul_add, mul_add]
            refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
            · refine le_trans ?_ le_sup_left
              refine Ideal.mul_mono le_rfl ?_
              rw [pow_succ']
              refine Ideal.mul_mono ?_ le_rfl
              rw [Ideal.span_singleton_le_iff_mem]
              exact Ideal.subset_span (Set.mem_insert _ _)
            · refine le_trans ?_ le_sup_left
              refine Ideal.mul_mono le_rfl ?_
              rw [Ideal.span_singleton_le_iff_mem]
              exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (k + 1)
            · refine le_trans ?_ le_sup_left
              rw [← mul_assoc, mul_comm (Ideal.span ({v} : Set R)) (Ideal.span ({u} : Set R)),
                mul_assoc]
              refine Ideal.mul_mono le_rfl ?_
              rw [pow_succ']
              refine Ideal.mul_mono ?_ le_rfl
              rw [Ideal.span_singleton_le_iff_mem]
              exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
            · refine le_trans ?_ le_sup_right
              rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ']

/-- **Regular-Sequence Homogeneity Lemma**: If `maximalIdeal R = Ideal.span {u, v}` in a 2D smooth
local ring `R`, then any homogeneous linear combination `∑_{k=0}^N c_k u^(N-k) v^k ∈ m^(N+1)` has
all coefficients `c_k ∈ m`. -/
theorem coeff_mem_maximalIdeal_of_homog_mem_pow {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R)) :
    ∀ (N : ℕ) (c : Fin (N + 1) → R),
      (∑ k : Fin (N + 1), c k * u ^ (N - k.1) * v ^ k.1) ∈ maximalIdeal R ^ (N + 1) →
      ∀ k : Fin (N + 1), c k ∈ maximalIdeal R := by
  have ⟨hu0, hu_prime, hv_not_u, _, _⟩ :=
    IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax
  have hu_span_prime : (Ideal.span ({u} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hu0).mpr hu_prime
  have hv_pow_not_u : ∀ m : ℕ, v ^ m ∉ Ideal.span ({u} : Set R) := fun m hm =>
    hv_not_u (hu_span_prime.mem_of_pow_mem m hm)
  have hu_mem : u ∈ maximalIdeal R := hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hv_mem : v ∈ maximalIdeal R := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  intro N
  induction N with
  | zero =>
    intro c hc k
    fin_cases k
    simpa [pow_one] using hc
  | succ N ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at hc
    set S : R := ∑ k : Fin (N + 1), c k.castSucc * u ^ (N - k.1) * v ^ k.1
    have hsum_eq : ∑ k : Fin (N + 1), c k.castSucc * u ^ (N + 1 - k.1) * v ^ k.1 = u * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : N + 1 - k.1 = (N - k.1) + 1 := by omega
      rw [hk, pow_succ']; ring
    have hc_rew : u * S + c (Fin.last (N + 1)) * v ^ (N + 1) ∈ maximalIdeal R ^ (N + 2) := by
      rw [← hsum_eq]
      exact hc
    have hpow_le : maximalIdeal R ^ (N + 2) ≤
        Ideal.span ({u} : Set R) * maximalIdeal R ^ (N + 1) +
          Ideal.span ({v ^ (N + 2)} : Set R) := by
      rw [hmax]; exact pow_span_pair_le_add_pow u v (N + 1)
    have hc' := hpow_le hc_rew
    rw [Ideal.add_eq_sup, Submodule.mem_sup] at hc'
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum_w⟩ := hc'
    have hw₁' : ∃ y ∈ maximalIdeal R ^ (N + 1), w₁ = u * y := by
      have hspan_mul : Ideal.span ({u} : Set R) * maximalIdeal R ^ (N + 1) =
          Submodule.map (LinearMap.mulLeft R u) (maximalIdeal R ^ (N + 1)) := by
        apply le_antisymm
        · rw [Ideal.mul_le]
          intro a ha b hb
          rw [Ideal.mem_span_singleton] at ha
          obtain ⟨t, rfl⟩ := ha
          exact ⟨t * b, (maximalIdeal R ^ (N + 1)).mul_mem_left t hb, by simp [mul_assoc]⟩
        · rintro _ ⟨b, hb, rfl⟩
          exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hb
      rw [hspan_mul] at hw₁
      obtain ⟨y, hy, rfl⟩ := hw₁
      exact ⟨y, hy, rfl⟩
    obtain ⟨y, hy_pow, rfl⟩ := hw₁'
    rw [Ideal.mem_span_singleton] at hw₂
    obtain ⟨r, rfl⟩ := hw₂
    -- Rearrange `(c (last) - r * v) * v^(N+1) = u * (y - S) ∈ Ideal.span {u}`:
    have hvN : v ^ (N + 2) = v * v ^ (N + 1) := pow_succ' v (N + 1)
    have hlast_u : (c (Fin.last (N + 1)) - r * v) * v ^ (N + 1) ∈ Ideal.span ({u} : Set R) := by
      rw [Ideal.mem_span_singleton]
      refine ⟨y - S, ?_⟩
      have h1 : u * S + c (Fin.last (N + 1)) * v ^ (N + 1) = u * y + v ^ (N + 2) * r := hsum_w.symm
      rw [hvN] at h1
      linear_combination h1
    have hdiff_u : c (Fin.last (N + 1)) - r * v ∈ Ideal.span ({u} : Set R) :=
      (hu_span_prime.mem_or_mem hlast_u).resolve_right (hv_pow_not_u (N + 1))
    rw [Ideal.mem_span_singleton] at hdiff_u
    obtain ⟨a, ha⟩ := hdiff_u
    have hlast_eq : c (Fin.last (N + 1)) = u * a + r * v := by linear_combination ha
    have hlast_mem : c (Fin.last (N + 1)) ∈ maximalIdeal R := by
      rw [hlast_eq]
      exact (maximalIdeal R).add_mem ((maximalIdeal R).mul_mem_right a hu_mem)
        ((maximalIdeal R).mul_mem_left r hv_mem)
    -- Substitute back and cancel `u ≠ 0` to deduce `S ∈ maximalIdeal R ^ (N + 1)`:
    have huS_eq : u * (S + a * v ^ (N + 1)) = u * y := by
      have h1 : u * S + c (Fin.last (N + 1)) * v ^ (N + 1) = u * y + v ^ (N + 2) * r := hsum_w.symm
      rw [hlast_eq, hvN] at h1
      linear_combination h1
    have hS_eq : S = y - a * v ^ (N + 1) := by
      have hcancel := mul_left_cancel₀ hu0 huS_eq
      linear_combination hcancel
    have hS_mem : S ∈ maximalIdeal R ^ (N + 1) := by
      rw [hS_eq]
      exact (maximalIdeal R ^ (N + 1)).sub_mem hy_pow
        ((maximalIdeal R ^ (N + 1)).mul_mem_left a (Ideal.pow_mem_pow hv_mem (N + 1)))
    have hprev := ih (fun k => c k.castSucc) hS_mem
    intro k
    refine Fin.lastCases hlast_mem hprev k

/-- Every element of `Ideal.span {u, v} ^ d` is a homogeneous polynomial of degree `d` in `u, v`. -/
lemma mem_pow_span_pair_iff_exists_homog {R : Type*} [CommRing R] (u v : R) :
    ∀ (d : ℕ) (f : R), f ∈ Ideal.span ({u, v} : Set R) ^ d ↔
      ∃ c : Fin (d + 1) → R, f = ∑ k : Fin (d + 1), c k * u ^ (d - k.1) * v ^ k.1 := by
  intro d
  induction d with
  | zero =>
    intro f
    constructor
    · intro _; exact ⟨fun _ => f, by simp⟩
    · intro _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ d ih =>
    intro f
    constructor
    · intro hf
      rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha
        obtain ⟨au, hau, av, hav, rfl⟩ := ha
        rw [Ideal.mem_span_singleton] at hau hav
        obtain ⟨ru, rfl⟩ := hau
        obtain ⟨rv, rfl⟩ := hav
        obtain ⟨c, rfl⟩ := (ih b).mp hb
        -- `(u * ru + v * rv) * ∑_{k=0}^d c_k u^(d-k) v^k`:
        let c' : Fin (d + 2) → R := fun j =>
          (if hj : j.1 < d + 1 then ru * c ⟨j.1, hj⟩ else 0) +
          (if hj0 : 0 < j.1 then rv * c ⟨j.1 - 1, by omega⟩ else 0)
        refine ⟨c', ?_⟩
        rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        have h1 : ∑ j : Fin (d + 2),
            (if hj : j.1 < d + 1 then ru * c ⟨j.1, hj⟩ else 0) * u ^ (d + 1 - j.1) * v ^ j.1 =
            ∑ k : Fin (d + 1), u * ru * (c k * u ^ (d - k.1) * v ^ k.1) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Fin.val_castSucc]
          rw [dite_eq_left_of_eq_true (eq_true k.2)]
          have hsub : d + 1 - k.1 = (d - k.1) + 1 := by omega
          rw [hsub, pow_succ']; ring
        have h2 : ∑ j : Fin (d + 2),
            (if hj0 : 0 < j.1 then rv * c ⟨j.1 - 1, by omega⟩ else 0) * u ^ (d + 1 - j.1) * v ^ j.1 =
            ∑ k : Fin (d + 1), v * rv * (c k * u ^ (d - k.1) * v ^ k.1) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpos : 0 < k.succ.1 := Nat.succ_pos k.1
          rw [dite_eq_left_of_eq_true (eq_true hpos)]
          simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Fin.eta, pow_succ']
          ring
        rw [← h1, ← h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [c']; ring
      · rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
        refine ⟨fun k => cx k + cy k, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
    · rintro ⟨c, rfl⟩
      refine (Ideal.span ({u, v} : Set R) ^ (d + 1)).sum_mem fun k _ => ?_
      have hu : u ∈ Ideal.span ({u, v} : Set R) := Ideal.subset_span (Set.mem_insert _ _)
      have hv : v ∈ Ideal.span ({u, v} : Set R) := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hprod : u ^ (d + 1 - k.1) * v ^ k.1 ∈ Ideal.span ({u, v} : Set R) ^ (d + 1) := by
        have hadd : (d + 1 - k.1) + k.1 = d + 1 := by omega
        have hpow : Ideal.span ({u, v} : Set R) ^ ((d + 1 - k.1) + k.1) =
            Ideal.span ({u, v} : Set R) ^ (d + 1) := congr_arg _ hadd
        rw [← hpow, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _) (Ideal.pow_mem_pow hv _)
      rw [mul_assoc]
      exact (Ideal.span ({u, v} : Set R) ^ (d + 1)).mul_mem_left (c k) hprod

/-- **Multiplicity `multAt R f`** of a nonzero element `f` in a 2D smooth local ring `R`:
the unique `m : ℕ` with `f ∈ maximalIdeal R ^ m` and `f ∉ maximalIdeal R ^ (m + 1)`. -/
noncomputable def multAt (R : Type*) [CommRing R] [IsSmoothLocal2D R] (f : R) : ℕ :=
  if hf : f = 0 then 0
  else
    have hex : ∃ n : ℕ, f ∉ maximalIdeal R ^ n := by
      by_contra h
      push Not at h
      have hmem : f ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr h
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
        (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hmem
      exact hf (Ideal.mem_bot.mp hmem)
    Nat.find hex - 1

lemma multAt_zero (R : Type*) [CommRing R] [IsSmoothLocal2D R] : multAt R 0 = 0 := by
  simp [multAt]

lemma mem_pow_multAt {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) :
    f ∈ maximalIdeal R ^ multAt R f := by
  unfold multAt
  rw [dite_eq_right_of_eq_false (eq_false hf)]
  set hex : ∃ n : ℕ, f ∉ maximalIdeal R ^ n := by
    by_contra h; push Not at h
    have hmem : f ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hmem
    exact hf (Ideal.mem_bot.mp hmem)
  have hpos : 0 < Nat.find hex := by
    by_contra h0
    have h0' : Nat.find hex = 0 := by omega
    have hnot := Nat.find_spec hex
    rw [h0', pow_zero, Ideal.one_eq_top] at hnot
    exact hnot Submodule.mem_top
  have hlt : Nat.find hex - 1 < Nat.find hex := by omega
  by_contra hnot
  exact Nat.find_min hex hlt hnot

lemma notMem_pow_multAt_succ {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) :
    f ∉ maximalIdeal R ^ (multAt R f + 1) := by
  unfold multAt
  rw [dite_eq_right_of_eq_false (eq_false hf)]
  set hex : ∃ n : ℕ, f ∉ maximalIdeal R ^ n := by
    by_contra h; push Not at h
    have hmem : f ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hmem
    exact hf (Ideal.mem_bot.mp hmem)
  have hpos : 0 < Nat.find hex := by
    by_contra h0
    have h0' : Nat.find hex = 0 := by omega
    have hnot := Nat.find_spec hex
    rw [h0', pow_zero, Ideal.one_eq_top] at hnot
    exact hnot Submodule.mem_top
  rw [Nat.sub_add_cancel hpos]
  exact Nat.find_spec hex

lemma le_multAt_iff {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) (n : ℕ) :
    n ≤ multAt R f ↔ f ∈ maximalIdeal R ^ n := by
  constructor
  · intro hle
    exact Ideal.pow_le_pow_right hle (mem_pow_multAt hf)
  · intro hmem
    by_contra hgt
    have hle : multAt R f + 1 ≤ n := by omega
    exact notMem_pow_multAt_succ hf (Ideal.pow_le_pow_right hle hmem)

lemma multAt_eq_zero_iff_isUnit {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) :
    multAt R f = 0 ↔ IsUnit f := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  constructor
  · intro h0 hmem
    have h1 : 1 ≤ multAt R f := (le_multAt_iff hf 1).mpr (by rwa [pow_one])
    omega
  · intro hnot
    by_contra hne
    have h1 : 1 ≤ multAt R f := by omega
    exact hnot (by simpa [pow_one] using (le_multAt_iff hf 1).mp h1)

lemma multAt_pos_iff_mem_maximalIdeal {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) :
    0 < multAt R f ↔ f ∈ maximalIdeal R := by
  rw [show (0 < multAt R f) ↔ (1 ≤ multAt R f) by omega, le_multAt_iff hf 1, pow_one]

/-- **Regularity of `u` in `gr_m(R)`**: `u * f ∈ m^(n+1) → f ∈ m^n`. -/
lemma mem_pow_of_mul_param_mem_pow {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R))
    (n : ℕ) (f : R) (hf : u * f ∈ maximalIdeal R ^ (n + 1)) :
    f ∈ maximalIdeal R ^ n := by
  by_cases hf0 : f = 0
  · rw [hf0]; exact (maximalIdeal R ^ n).zero_mem
  · by_contra hnot
    have hd_lt : multAt R f < n := by
      by_contra hge
      exact hnot ((le_multAt_iff hf0 n).mp (by omega))
    set d := multAt R f
    have hfd : f ∈ Ideal.span ({u, v} : Set R) ^ d := hmax ▸ mem_pow_multAt hf0
    obtain ⟨c, hfc⟩ := (mem_pow_span_pair_iff_exists_homog u v d f).mp hfd
    -- Write `u * f` as a degree-(d+1) homogeneous combination in `u, v`:
    let c' : Fin (d + 2) → R := fun j =>
      if hj : j.1 < d + 1 then c ⟨j.1, hj⟩ else 0
    have huf_eq : u * f = ∑ j : Fin (d + 2), c' j * u ^ (d + 1 - j.1) * v ^ j.1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [c', Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
      rw [hfc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change u * (c k * u ^ (d - k.1) * v ^ k.1) =
        (if hj : k.1 < d + 1 then c ⟨k.1, hj⟩ else 0) * u ^ (d + 1 - k.1) * v ^ k.1
      rw [dite_eq_left_of_eq_true (eq_true k.2)]
      have hsub : d + 1 - k.1 = (d - k.1) + 1 := by omega
      rw [hsub, pow_succ']; ring
    have huf_pow : (∑ j : Fin (d + 2), c' j * u ^ (d + 1 - j.1) * v ^ j.1) ∈
        maximalIdeal R ^ (d + 2) := by
      rw [← huf_eq]
      exact Ideal.pow_le_pow_right (by omega : d + 2 ≤ n + 1) hf
    have hall := coeff_mem_maximalIdeal_of_homog_mem_pow hmax (d + 1) c' huf_pow
    have hfd1 : f ∈ maximalIdeal R ^ (d + 1) := by
      rw [hfc]
      refine (maximalIdeal R ^ (d + 1)).sum_mem fun k _ => ?_
      have hck : c k ∈ maximalIdeal R := by
        have := hall k.castSucc
        dsimp only [c'] at this
        simpa [k.2] using this
      have hmon : u ^ (d - k.1) * v ^ k.1 ∈ maximalIdeal R ^ d := by
        have hadd : (d - k.1) + k.1 = d := by omega
        have hpow : maximalIdeal R ^ ((d - k.1) + k.1) = maximalIdeal R ^ d := congr_arg _ hadd
        rw [← hpow, pow_add]
        exact Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) _)
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
      rw [mul_assoc, pow_succ']
      exact Ideal.mul_mem_mul hck hmon
    exact notMem_pow_multAt_succ hf0 hfd1

lemma mem_pow_of_pow_param_mul_mem_pow {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R))
    (M n : ℕ) (f : R) (hf : u ^ M * f ∈ maximalIdeal R ^ (M + n)) :
    f ∈ maximalIdeal R ^ n := by
  induction M generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : u * (u ^ k * f) ∈ maximalIdeal R ^ ((k + n) + 1) := by
      have : (k + 1) + n = (k + n) + 1 := by omega
      rw [← this, ← mul_assoc, ← pow_succ']; exact hf
    exact ih n (mem_pow_of_mul_param_mem_pow hmax (k + n) (u ^ k * f) h1)

/-! #### Local Blowup Chart `B_{u, v} = O_P[v / u]` inside `K` -/

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- The local blowup chart `O_P[v / u]` inside `K` for regular parameters `u, v ∈ P.1`. -/
def blowupChartSubalg {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) : Subalgebra C K :=
  Algebra.adjoin C ((P.1 : Set K) ∪ {v.1 / u.1})

lemma le_blowupChartSubalg {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) :
    P.1 ≤ blowupChartSubalg P u v :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

lemma div_mem_blowupChartSubalg {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) :
    v.1 / u.1 ∈ blowupChartSubalg P u v :=
  Algebra.subset_adjoin (Or.inr rfl)

/-- Surjective polynomial presentation `Polynomial P.1 →+* blowupChartSubalg P u v` sending `X ↦ v / u`. -/
noncomputable def blowupChartPolyHom {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) :
    Polynomial P.1 →+* blowupChartSubalg P u v :=
  Polynomial.eval₂RingHom (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom
    ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩

lemma blowupChartPolyHom_surjective {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) :
    Function.Surjective (blowupChartPolyHom P u v) := by
  intro b
  -- The range of `blowupChartPolyHom` (viewed inside `K`) is a `C`-subalgebra containing `P.1` and `v/u`!
  let imgK : Subalgebra C K :=
    Subalgebra.map (blowupChartSubalg P u v).val
      { carrier := Set.range (blowupChartPolyHom P u v)
        mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, map_mul _ _ _⟩
        one_mem' := ⟨1, map_one _⟩
        add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add _ _ _⟩
        zero_mem' := ⟨0, map_zero _⟩
        algebraMap_mem' := fun c => ⟨Polynomial.C (algebraMap C P.1 c), by
          apply Subtype.ext; simp [blowupChartPolyHom]⟩ }
  have hle : blowupChartSubalg P u v ≤ imgK := by
    rw [blowupChartSubalg, Algebra.adjoin_le_iff]
    rintro x (hxP | rfl)
    · exact ⟨⟨x, le_blowupChartSubalg P u v hxP⟩, ⟨Polynomial.C ⟨x, hxP⟩, by
        apply Subtype.ext; simp [blowupChartPolyHom]⟩, rfl⟩
    · exact ⟨⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩, ⟨Polynomial.X, by
        apply Subtype.ext; simp [blowupChartPolyHom]⟩, rfl⟩
  obtain ⟨b', ⟨F, hF⟩, hval⟩ := hle b.2
  exact ⟨F, hF.trans (Subtype.ext hval)⟩

lemma blowupChartSubalg_isNoetherian [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (u v : P.1) :
    IsNoetherianRing (blowupChartSubalg P u v) :=
  isNoetherianRing_of_surjective (Polynomial P.1) (blowupChartSubalg P u v)
    (blowupChartPolyHom P u v) (blowupChartPolyHom_surjective P u v)

lemma blowupChartSubalg_isFractionRing (S : ProjModel C K)
    (P : S.ClosedPt) (u v : P.1) :
    IsFractionRing (blowupChartSubalg P u v) K := by
  have : IsFractionRing P.1 K := by
    obtain ⟨j, m, hm, hO⟩ := P.2
    have : IsFractionRing (S.affineChart j) K := S.affineChart_isFractionRing j
    have : IsFractionRing (@locSubalgebra C K _ _ _ (S.affineChart j) m hm.isPrime) K :=
      @locSubalgebra_isFractionRing C K _ _ _ (S.affineChart j) _ m hm.isPrime
    exact hO.symm ▸ ‹_›
  have hle := le_blowupChartSubalg P u v
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro s; exact isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
  · intro z
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors P.1) z
    have hs_nzd : (⟨s.1.1, hle s.1.2⟩ : blowupChartSubalg P u v) ∈
        nonZeroDivisors (blowupChartSubalg P u v) :=
      mem_nonZeroDivisors_of_ne_zero fun h0 =>
        nonZeroDivisors.ne_zero s.2 (Subtype.ext (congr_arg (fun w : blowupChartSubalg P u v => w.1) h0))
    exact ⟨(⟨a.1, hle a.2⟩, ⟨⟨s.1.1, hle s.1.2⟩, hs_nzd⟩), hzs⟩
  · intro x y h; exact ⟨1, by simp [Subtype.ext h]⟩

/-- Key identity: `u^N * (blowupChartPolyHom P u v F) = ∑_{k=0}^N (F.coeff k) u^(N-k) v^k` in `K`. -/
lemma pow_mul_blowupChartPolyHom_val {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) (hu : u ≠ 0)
    (F : Polynomial P.1) (N : ℕ) (hN : F.natDegree ≤ N) :
    u.1 ^ N * (blowupChartPolyHom P u v F).1 =
      ∑ k : Fin (N + 1), (F.coeff k.1).1 * u.1 ^ (N - k.1) * v.1 ^ k.1 := by
  have hu1 : u.1 ≠ 0 := fun h0 => hu (Subtype.ext h0)
  have heval : (blowupChartPolyHom P u v F).1 =
      ∑ k ∈ Finset.range (N + 1), (F.coeff k).1 * (v.1 / u.1) ^ k := by
    change ((blowupChartSubalg P u v).val (Polynomial.eval₂
      (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom
      ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩ F)) = _
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [map_mul]
  rw [heval, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (F.coeff k).1 * u.1 ^ (N - k) * v.1 ^ k)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : u.1 ^ N = u.1 ^ (N - k) * u.1 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkle]
  rw [div_pow, hpow]
  field_simp [hu1]

/-- **Blowup Chart Kernel Characterization**: For `F : Polynomial P.1`,
`blowupChartPolyHom P u v F ∈ Ideal.span {uB} ↔ F.map P.ev = 0`! -/
theorem blowupChartPolyHom_mem_span_iff [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (F : Polynomial P.1) :
    blowupChartPolyHom P u v F ∈
      Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _) ↔
    F.map P.ev.toRingHom = 0 := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let tB : blowupChartSubalg P u v := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
  constructor
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    obtain ⟨G, rfl⟩ := blowupChartPolyHom_surjective P u v b
    let N := max F.natDegree G.natDegree
    have hF_eq := pow_mul_blowupChartPolyHom_val P u v hu0 F N (le_max_left _ _)
    have hG_eq := pow_mul_blowupChartPolyHom_val P u v hu0 G N (le_max_right _ _)
    have hval_eq : u.1 ^ N * (blowupChartPolyHom P u v F).1 =
        u.1 * (u.1 ^ N * (blowupChartPolyHom P u v G).1) := by
      have h1 : (blowupChartPolyHom P u v F).1 = u.1 * (blowupChartPolyHom P u v G).1 :=
        congr_arg Subtype.val hb
      rw [h1]; ring
    rw [hF_eq, hG_eq] at hval_eq
    have hP_eq : ∑ k : Fin (N + 1), F.coeff k.1 * u ^ (N - k.1) * v ^ k.1 =
        u * ∑ k : Fin (N + 1), G.coeff k.1 * u ^ (N - k.1) * v ^ k.1 := by
      apply Subtype.ext
      show (P.1 : Subalgebra C K).val (∑ k : Fin (N + 1), F.coeff k.1 * u ^ (N - k.1) * v ^ k.1) =
        (P.1 : Subalgebra C K).val (u * ∑ k : Fin (N + 1), G.coeff k.1 * u ^ (N - k.1) * v ^ k.1)
      simp only [map_sum, map_mul, map_pow, Subalgebra.coe_val]
      exact hval_eq
    have hRHS_mem : (∑ k : Fin (N + 1), F.coeff k.1 * u ^ (N - k.1) * v ^ k.1) ∈
        maximalIdeal P.1 ^ (N + 1) := by
      rw [hP_eq, pow_succ']
      refine Ideal.mul_mem_mul (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) ?_
      refine (maximalIdeal P.1 ^ N).sum_mem fun k _ => ?_
      have hadd : (N - k.1) + k.1 = N := by omega
      have hmon : u ^ (N - k.1) * v ^ k.1 ∈ maximalIdeal P.1 ^ N := by
        have hpow : maximalIdeal P.1 ^ ((N - k.1) + k.1) = maximalIdeal P.1 ^ N := congr_arg _ hadd
        rw [← hpow, pow_add]
        exact Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) _)
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
      rw [mul_assoc]
      exact (maximalIdeal P.1 ^ N).mul_mem_left (G.coeff k.1) hmon
    have hall := coeff_mem_maximalIdeal_of_homog_mem_pow hmax N (fun k => F.coeff k.1) hRHS_mem
    refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun k => ?_)
    change (F.map P.ev.toRingHom).coeff k = (0 : Polynomial C).coeff k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hk : k ≤ N
    · exact (ProjModel.ClosedPt.ev_eq_zero_iff P _).mpr (hall ⟨k, Nat.lt_succ_of_le hk⟩)
    · have hgt : F.natDegree < k := lt_of_le_of_lt (le_max_left _ _) (not_le.mp hk)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  · intro hmap0
    change Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom tB F ∈
      Ideal.span ({uB} : Set _)
    rw [Polynomial.eval₂_eq_sum_range]
    refine (Ideal.span ({uB} : Set _)).sum_mem fun k _ => ?_
    have hc_ker : P.ev (F.coeff k) = 0 := by
      have h := congr_arg (fun p : Polynomial C => p.coeff k) hmap0
      simpa [Polynomial.coeff_map] using h
    have hc_m : F.coeff k ∈ Ideal.span ({u, v} : Set P.1) :=
      hmax ▸ (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp hc_ker
    rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hc_m
    obtain ⟨au, hau, av, hav, hc_eq⟩ := hc_m
    rw [Ideal.mem_span_singleton] at hau hav
    obtain ⟨ru, rfl⟩ := hau
    obtain ⟨rv, rfl⟩ := hav
    have hcoeff_in : (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom (F.coeff k) ∈
        Ideal.span ({uB} : Set _) := by
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨ru.1, le_blowupChartSubalg P u v ru.2⟩ +
        ⟨rv.1, le_blowupChartSubalg P u v rv.2⟩ * tB, Subtype.ext ?_⟩
      change (F.coeff k).1 = u.1 * (ru.1 + rv.1 * (v.1 / u.1))
      have h1 : (F.coeff k).1 = u.1 * ru.1 + v.1 * rv.1 := by
        simpa using congr_arg Subtype.val hc_eq.symm
      rw [h1]; field_simp [hu1]
    exact Ideal.mul_mem_right _ _ hcoeff_in

/-- Canonical `C`-algebra quotient homomorphism `blowupChartSubalg P u v →+* Polynomial C`
whose kernel is `Ideal.span {uB}`! -/
noncomputable def blowupChartQuotHom [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    blowupChartSubalg P u v →+* Polynomial C :=
  (Ideal.Quotient.lift (RingHom.ker (blowupChartPolyHom P u v))
    (Polynomial.mapRingHom P.ev.toRingHom) (fun F hF => by
      rw [RingHom.mem_ker] at hF
      exact (blowupChartPolyHom_mem_span_iff S P hmax F).mp
        (by rw [hF]; exact Ideal.zero_mem _))).comp
    (RingHom.quotientKerEquivOfSurjective (blowupChartPolyHom_surjective P u v)).symm.toRingHom

lemma blowupChartQuotHom_comp_polyHom [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (F : Polynomial P.1) :
    blowupChartQuotHom S P hmax (blowupChartPolyHom P u v F) = F.map P.ev.toRingHom := by
  have hmk : (RingHom.quotientKerEquivOfSurjective (blowupChartPolyHom_surjective P u v)).symm
      (blowupChartPolyHom P u v F) = Ideal.Quotient.mk (RingHom.ker (blowupChartPolyHom P u v)) F := by
    apply (RingHom.quotientKerEquivOfSurjective (blowupChartPolyHom_surjective P u v)).injective
    simp
  exact (congr_arg (Ideal.Quotient.lift (RingHom.ker (blowupChartPolyHom P u v))
    (Polynomial.mapRingHom P.ev.toRingHom) (fun G hG => by
      rw [RingHom.mem_ker] at hG
      exact (blowupChartPolyHom_mem_span_iff S P hmax G).mp
        (by rw [hG]; exact Ideal.zero_mem _))) hmk).trans rfl

lemma blowupChartQuotHom_surjective [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    Function.Surjective (blowupChartQuotHom S P hmax) := by
  intro q
  refine ⟨blowupChartPolyHom P u v (q.map (algebraMap C P.1)), ?_⟩
  rw [blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.map_map]
  have hcomp : P.ev.toRingHom.comp (algebraMap C P.1) = RingHom.id C := by
    ext c; exact P.ev.commutes c
  rw [hcomp, Polynomial.map_id]

lemma blowupChartQuotHom_ker [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    RingHom.ker (blowupChartQuotHom S P hmax) =
      Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _) := by
  ext b
  obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P u v b
  rw [RingHom.mem_ker, blowupChartQuotHom_comp_polyHom S P hmax]
  exact (blowupChartPolyHom_mem_span_iff S P hmax F).symm

/-- Explicit quotient ring equivalence `(blowupChartSubalg P u v ⧸ (uB)) ≃+* Polynomial C`! -/
noncomputable def blowupChartQuotEquiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    (blowupChartSubalg P u v ⧸
      Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _)) ≃+*
      Polynomial C :=
  (Ideal.quotEquivOfEq (blowupChartQuotHom_ker S P hmax).symm).trans
    (RingHom.quotientKerEquivOfSurjective (blowupChartQuotHom_surjective S P hmax))

/-- `blowupChartQuotHom` evaluates `P.1` via `P.ev` and `v / u` to `Polynomial.X`. -/
lemma blowupChartQuotHom_of_mem_P [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (a : P.1) :
    blowupChartQuotHom S P hmax ⟨a.1, le_blowupChartSubalg P u v a.2⟩ = Polynomial.C (P.ev a) := by
  have h1 : (⟨a.1, le_blowupChartSubalg P u v a.2⟩ : blowupChartSubalg P u v) =
      blowupChartPolyHom P u v (Polynomial.C a) := Subtype.ext (by simp [blowupChartPolyHom])
  rw [h1, blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.map_C]; rfl

lemma blowupChartQuotHom_tB [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    blowupChartQuotHom S P hmax ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩ = Polynomial.X := by
  have h1 : (⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩ : blowupChartSubalg P u v) =
      blowupChartPolyHom P u v Polynomial.X := Subtype.ext (by simp [blowupChartPolyHom])
  rw [h1, blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.map_X]

/-- Transport `IsSmoothLocal2D` across a ring equivalence. -/
lemma isSmoothLocal2D_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsSmoothLocal2D R₁] [IsDomain R₂] (e : R₁ ≃+* R₂) : IsSmoothLocal2D R₂ := by
  have : IsNoetherianRing R₂ := isNoetherianRing_of_ringEquiv R₁ e
  have : IsLocalRing R₂ := e.isLocalRing
  refine { exists_regular_params := ?_ }
  obtain ⟨u', v', hu'0, hmax', _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := R₁)
  refine ⟨e u', e v', fun h0 => hu'0 (e.injective (by simpa using h0)), ?_, ?_⟩
  · have hmap_max : (maximalIdeal R₁).map e.toRingHom = maximalIdeal R₂ := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (IsLocalRing.mem_maximalIdeal _).mp hx (by simpa using hu.map e.symm.toRingHom)
      · intro y hy
        have hy' : e.symm y ∈ maximalIdeal R₁ := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          exact (IsLocalRing.mem_maximalIdeal _).mp hy (by simpa using hu.map e.toRingHom)
        have : e (e.symm y) ∈ (maximalIdeal R₁).map e.toRingHom :=
          Ideal.mem_map_of_mem e.toRingHom hy'
        simpa using this
    rw [← hmap_max, hmax', Ideal.map_span, Set.image_pair]
    rfl
  · let eQuot : (R₁ ⧸ Ideal.span ({u'} : Set R₁)) ≃+* (R₂ ⧸ Ideal.span ({e u'} : Set R₂)) :=
      Ideal.quotientEquiv (Ideal.span ({u'} : Set R₁)) (Ideal.span ({e u'} : Set R₂)) e
        (by rw [Ideal.map_span, Set.image_singleton]; rfl)
    have : IsDomain (R₂ ⧸ Ideal.span ({e u'} : Set R₂)) := eQuot.symm.toMulEquiv.isDomain _
    exact ⟨inferInstance, IsSmoothLocal2D.dvr_of_ringEquiv eQuot⟩

/-- Generic smooth-local-2D transfer from a polynomial quotient to `locSubalgebra B Q`. -/
lemma isSmoothLocal2D_locSubalgebra_of_quotient_poly
    (B : Subalgebra C K) [IsNoetherianRing B]
    (u₀ : B) (hu₀ : u₀ ≠ 0) (Q : Ideal B) [Q.IsMaximal] (huQ : u₀ ∈ Q)
    (e : (B ⧸ Ideal.span ({u₀} : Set B)) ≃+* Polynomial C) :
    IsSmoothLocal2D (locSubalgebra B Q) := by
  have hsmooth : IsSmoothLocal2D (Localization.AtPrime Q) :=
    HirzebruchJung7000.isSmoothLocal2D_atPrime_of_quotient_poly u₀ hu₀ Q huQ e
  exact @isSmoothLocal2D_of_ringEquiv _ _ _ _ hsmooth _ (locSubalgebraEquiv B Q)

/-- Every localization of `blowupChartSubalg P u v` at a maximal ideal `Q` containing `uB` is a
2D smooth local ring (`IsSmoothLocal2D`)! -/
theorem isSmoothLocal2D_locSubalgebra_blowupChart [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (Q : Ideal (blowupChartSubalg P u v)) [Q.IsMaximal]
    (huQ : (⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v) ∈ Q) :
    IsSmoothLocal2D (locSubalgebra (blowupChartSubalg P u v) Q) := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have : IsNoetherianRing (blowupChartSubalg P u v) := blowupChartSubalg_isNoetherian S P u v
  have huB0 : (⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v) ≠ 0 :=
    fun h0 => hu0 (Subtype.ext (congr_arg (fun z : blowupChartSubalg P u v => z.1) h0))
  exact isSmoothLocal2D_locSubalgebra_of_quotient_poly (blowupChartSubalg P u v)
    ⟨u.1, le_blowupChartSubalg P u v u.2⟩ huB0 Q huQ (blowupChartQuotEquiv S P hmax)

/-- The prime ideal `Ideal.span {uB}` in `blowupChartSubalg P u v` is prime, nonzero, and non-maximal! -/
lemma blowupChart_excIdeal_prime [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
    (Ideal.span ({uB} : Set _)).IsPrime ∧ Ideal.span ({uB} : Set _) ≠ ⊥ ∧
      ¬ (Ideal.span ({uB} : Set _)).IsMaximal := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let eQ := blowupChartQuotEquiv S P hmax
  have hdom : IsDomain (blowupChartSubalg P u v ⧸ Ideal.span ({uB} : Set _)) :=
    eQ.toMulEquiv.isDomain (Polynomial C)
  have hprime : (Ideal.span ({uB} : Set _)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  have hbot : Ideal.span ({uB} : Set _) ≠ ⊥ := fun h0 => by
    have : uB = 0 := Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span rfl)
    exact hu0 (Subtype.ext (congr_arg (fun z : blowupChartSubalg P u v => z.1) this))
  have hnmax : ¬ (Ideal.span ({uB} : Set _)).IsMaximal := fun hmaxI => by
    have hfield : IsField (Polynomial C) :=
      eQ.symm.toMulEquiv.isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmaxI)
    obtain ⟨g, hg⟩ := hfield.mul_inv_cancel Polynomial.X_ne_zero
    have hd := congr_arg Polynomial.natDegree hg
    have hg0 : g ≠ 0 := fun h0 => by simp [h0] at hg
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg0, Polynomial.natDegree_X,
      Polynomial.natDegree_one] at hd
    omega
  exact ⟨hprime, hbot, hnmax⟩

/-- The local exceptional DVR `excDVR P u v := locSubalgebra (blowupChartSubalg P u v) (Ideal.span {uB})`. -/
noncomputable def excDVR [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    Subalgebra C K :=
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  @locSubalgebra C K _ _ _ (blowupChartSubalg P u v) (Ideal.span ({uB} : Set _))
    (blowupChart_excIdeal_prime S P hmax).1

lemma excDVR_isDVR [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    IsDiscreteValuationRing (excDVR S P hmax) := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  have hp := blowupChart_excIdeal_prime S P hmax
  have : (Ideal.span ({uB} : Set _)).IsPrime := hp.1
  have : IsNoetherianRing (blowupChartSubalg P u v) := blowupChartSubalg_isNoetherian S P u v
  have : IsFractionRing (blowupChartSubalg P u v) K :=
    blowupChartSubalg_isFractionRing S.toProjModel P u v
  have : IsLocalRing (excDVR S P hmax) := locSubalgebra_isLocalRing (blowupChartSubalg P u v) _
  have : IsNoetherianRing (excDVR S P hmax) :=
    isNoetherianRing_of_ringEquiv (Localization.AtPrime (Ideal.span ({uB} : Set _)))
      (locSubalgebraEquiv (blowupChartSubalg P u v) (Ideal.span ({uB} : Set _)))
  let uE : excDVR S P hmax := ⟨u.1, le_locSubalgebra _ _ uB.2⟩
  have huE0 : uE ≠ 0 := fun h0 => hu0 (Subtype.ext (congr_arg (fun z : excDVR S P hmax => z.1) h0))
  have hmaxE : maximalIdeal (excDVR S P hmax) = Ideal.span ({uE} : Set _) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a, s, hs, hxe⟩ := x.2
      have ha_in : a ∈ Ideal.span ({uB} : Set _) := by
        by_contra hanot
        have hxu : IsUnit x := by
          have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
          refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
          change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
        exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
      rw [Ideal.mem_span_singleton] at ha_in
      obtain ⟨r, hr⟩ := ha_in
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨r.1 / s.1, ⟨r, s, hs, rfl⟩⟩, Subtype.ext ?_⟩
      change x.1 = u.1 * (r.1 / s.1)
      have ha1 : a.1 = u.1 * r.1 := congr_arg Subtype.val hr
      rw [hxe, ha1, mul_div_assoc]
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (blowupChartSubalg P u v)
        (Ideal.span ({uB} : Set _)) hp.1 uB).mp (Ideal.subset_span rfl)
  have hnot_field : ¬ IsField (excDVR S P hmax) := fun hf => by
    have hnu : ¬ IsUnit uE := (IsLocalRing.mem_maximalIdeal _).mp (hmaxE.symm ▸ Ideal.subset_span rfl)
    obtain ⟨w, hw⟩ := hf.mul_inv_cancel huE0
    exact hnu (isUnit_iff_exists_inv.mpr ⟨w, hw⟩)
  have hpr : (maximalIdeal (excDVR S P hmax)).IsPrincipal := ⟨⟨uE, hmaxE⟩⟩
  exact ((IsDiscreteValuationRing.TFAE (excDVR S P hmax) hnot_field).out 5 1).mp hpr

lemma excDVR_isFractionRing [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    IsFractionRing (excDVR S P hmax) K := by
  have : (Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _)).IsPrime :=
    (blowupChart_excIdeal_prime S P hmax).1
  have : IsFractionRing (blowupChartSubalg P u v) K :=
    blowupChartSubalg_isFractionRing S.toProjModel P u v
  exact locSubalgebra_isFractionRing (blowupChartSubalg P u v) _

/-- **Exact Membership Criterion**: For `f ∈ P.1` and `n : ℕ`, `f_B ∈ (uB)^n` in `blowupChartSubalg P u v`
iff `f ∈ maximalIdeal P.1 ^ n`! -/
lemma mem_span_uB_pow_iff_mem_pow [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (f : P.1) (n : ℕ) :
    (⟨f.1, le_blowupChartSubalg P u v f.2⟩ : blowupChartSubalg P u v) ∈
      Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v) ^ n} : Set _) ↔
    f ∈ maximalIdeal P.1 ^ n := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let tB : blowupChartSubalg P u v := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
  constructor
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    obtain ⟨G, rfl⟩ := blowupChartPolyHom_surjective P u v b
    let M := G.natDegree
    have hG := pow_mul_blowupChartPolyHom_val P u v hu0 G M le_rfl
    have hval : u.1 ^ M * f.1 = u.1 ^ n * (u.1 ^ M * (blowupChartPolyHom P u v G).1) := by
      have h1 : f.1 = u.1 ^ n * (blowupChartPolyHom P u v G).1 := by
        simpa [uB] using congr_arg Subtype.val hb
      rw [h1]; ring
    rw [hG] at hval
    have hP_eq : u ^ M * f = u ^ n * ∑ k : Fin (M + 1), G.coeff k.1 * u ^ (M - k.1) * v ^ k.1 := by
      apply Subtype.ext
      show (P.1 : Subalgebra C K).val (u ^ M * f) =
        (P.1 : Subalgebra C K).val (u ^ n * ∑ k : Fin (M + 1), G.coeff k.1 * u ^ (M - k.1) * v ^ k.1)
      simp only [map_sum, map_mul, map_pow, Subalgebra.coe_val]
      exact hval
    have huM_mem : u ^ M * f ∈ maximalIdeal P.1 ^ (M + n) := by
      rw [hP_eq, add_comm M n, pow_add]
      refine Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) n) ?_
      refine (maximalIdeal P.1 ^ M).sum_mem fun k _ => ?_
      have hadd : (M - k.1) + k.1 = M := by omega
      have hmon : u ^ (M - k.1) * v ^ k.1 ∈ maximalIdeal P.1 ^ M := by
        have hpow : maximalIdeal P.1 ^ ((M - k.1) + k.1) = maximalIdeal P.1 ^ M := congr_arg _ hadd
        rw [← hpow, pow_add]
        exact Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) _)
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
      rw [mul_assoc]
      exact (maximalIdeal P.1 ^ M).mul_mem_left (G.coeff k.1) hmon
    exact mem_pow_of_pow_param_mul_mem_pow hmax M n f huM_mem
  · intro hmem
    have hmem' : f ∈ Ideal.span ({u, v} : Set P.1) ^ n := hmax ▸ hmem
    obtain ⟨c, hfc⟩ := (mem_pow_span_pair_iff_exists_homog u v n f).mp hmem'
    rw [Ideal.mem_span_singleton]
    refine ⟨∑ k : Fin (n + 1),
      (⟨(c k).1, le_blowupChartSubalg P u v (c k).2⟩ : blowupChartSubalg P u v) * tB ^ k.1,
      Subtype.ext ?_⟩
    change f.1 = u.1 ^ n * (blowupChartSubalg P u v).val _
    rw [map_sum, Finset.mul_sum]
    have hf1 : f.1 = ∑ k : Fin (n + 1), (c k).1 * u.1 ^ (n - k.1) * v.1 ^ k.1 := by
      have := congr_arg P.1.val hfc
      simpa only [map_sum, map_mul, map_pow, Subalgebra.coe_val] using this
    rw [hf1]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, Subalgebra.coe_val, tB]
    have hpow : u.1 ^ n = u.1 ^ (n - k.1) * u.1 ^ k.1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]
    rw [div_pow, hpow]
    field_simp [hu1]

/-- **Exact Multiplicity = Exceptional Valuation (`ord_E(f) = multAt(P, f)`)**! -/
theorem dvrOrd_excDVR_eq_multAt [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    {f : P.1} (hf : f ≠ 0) :
    letI : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
    letI : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
    dvrOrd (excDVR S P hmax) f.1 = (multAt P.1 f : ℤ) := by
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  have hp := blowupChart_excIdeal_prime S P hmax
  have : (Ideal.span ({uB} : Set _)).IsPrime := hp.1
  have huE_ord : dvrOrd (excDVR S P hmax) u.1 = 1 := by
    have hE_u : u.1 ∈ excDVR S P hmax := le_locSubalgebra _ _ uB.2
    let uE : excDVR S P hmax := ⟨u.1, hE_u⟩
    have huE0 : uE ≠ 0 := fun h0 => hu0 (Subtype.ext (congr_arg (fun z : excDVR S P hmax => z.1) h0))
    have hmaxE : maximalIdeal (excDVR S P hmax) = Ideal.span ({uE} : Set _) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, s, hs, hxe⟩ := x.2
        have ha_in : a ∈ Ideal.span ({uB} : Set _) := by
          by_contra hanot
          have hxu : IsUnit x := by
            have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
            have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
            refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
            change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
          exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
        rw [Ideal.mem_span_singleton] at ha_in
        obtain ⟨r, hr⟩ := ha_in
        rw [Ideal.mem_span_singleton]
        refine ⟨⟨r.1 / s.1, ⟨r, s, hs, rfl⟩⟩, Subtype.ext ?_⟩
        change x.1 = u.1 * (r.1 / s.1)
        have ha1 : a.1 = u.1 * r.1 := congr_arg Subtype.val hr
        rw [hxe, ha1, mul_div_assoc]
      · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (blowupChartSubalg P u v)
          (Ideal.span ({uB} : Set _)) hp.1 uB).mp (Ideal.subset_span rfl)
    set ϖ := (IsDiscreteValuationRing.exists_irreducible (excDVR S P hmax)).choose
    have hϖ := (IsDiscreteValuationRing.exists_irreducible (excDVR S P hmax)).choose_spec
    have hϖ_span : maximalIdeal (excDVR S P hmax) = Ideal.span ({ϖ} : Set _) := by
      apply le_antisymm
      · intro x hx
        by_cases hx0 : x = 0
        · rw [hx0]; exact Ideal.zero_mem _
        · obtain ⟨w, hw⟩ := dvrOrdNat_spec hx0
          have hpos : 0 < dvrOrdNat x := (dvrOrdNat_pos_iff_mem_maximalIdeal hx0).mpr hx
          rw [Ideal.mem_span_singleton]
          refine ⟨(w : excDVR S P hmax) * ϖ ^ (dvrOrdNat x - 1), ?_⟩
          conv_lhs => rw [hw, show dvrOrdNat x = (dvrOrdNat x - 1) + 1 from by omega, pow_succ]
          change (w : _) * (ϖ ^ (dvrOrdNat x - 1) * ϖ) = ϖ * ((w : _) * ϖ ^ (dvrOrdNat x - 1)); ring
      · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact hϖ.not_isUnit
    obtain ⟨w, hw⟩ := dvd_dvd_iff_associated.mp
      ⟨Ideal.mem_span_singleton.mp (hϖ_span ▸ hmaxE ▸ Ideal.subset_span rfl),
       Ideal.mem_span_singleton.mp (hmaxE ▸ hϖ_span ▸ Ideal.subset_span rfl)⟩
    have hord : dvrOrdNat uE = 1 :=
      dvrOrdNat_eq_of_eq_unit_mul_pow (a := uE) 1 w (by rw [pow_one, mul_comm]; exact hw.symm)
    rw [show u.1 = uE.1 from rfl, dvrOrd_of_mem (excDVR S P hmax) huE0, hord]; rfl
  -- Write `f_B = uB ^ m * g` where `m = multAt P.1 f` and `g ∈ B \ (uB)`!
  set m := multAt P.1 f
  have hf_span : (⟨f.1, le_blowupChartSubalg P u v f.2⟩ : blowupChartSubalg P u v) ∈
      Ideal.span ({uB ^ m} : Set _) :=
    (mem_span_uB_pow_iff_mem_pow S P hmax f m).mpr (mem_pow_multAt hf)
  rw [Ideal.mem_span_singleton] at hf_span
  obtain ⟨g, hg⟩ := hf_span
  have hg_not_uB : g ∉ Ideal.span ({uB} : Set _) := by
    intro hg_in
    rw [Ideal.mem_span_singleton] at hg_in
    obtain ⟨g', rfl⟩ := hg_in
    have hf_next : (⟨f.1, le_blowupChartSubalg P u v f.2⟩ : blowupChartSubalg P u v) ∈
        Ideal.span ({uB ^ (m + 1)} : Set _) := by
      rw [Ideal.mem_span_singleton]
      exact ⟨g', by rw [hg, pow_succ]; ring⟩
    exact notMem_pow_multAt_succ hf ((mem_span_uB_pow_iff_mem_pow S P hmax f (m + 1)).mp hf_next)
  have hg0 : g.1 ≠ 0 := fun h0 => hg_not_uB (by have : g = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  have hf1 : f.1 = u.1 ^ m * g.1 := by simpa [uB] using congr_arg Subtype.val hg
  have hg_unit : IsUnit (⟨g.1, le_locSubalgebra _ _ g.2⟩ : excDVR S P hmax) := by
    by_contra hnu
    exact hg_not_uB ((@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (blowupChartSubalg P u v)
      (Ideal.span ({uB} : Set _)) hp.1 g).mpr hnu)
  have hord_g : dvrOrd (excDVR S P hmax) g.1 = 0 :=
    (dvrOrd_eq_zero_iff_unit (excDVR S P hmax) hg0).mpr ⟨le_locSubalgebra _ _ g.2, hg_unit⟩
  have hord_pow : ∀ k : ℕ, dvrOrd (excDVR S P hmax) (u.1 ^ k) = (k : ℤ) := fun k => by
    induction k with
    | zero => simp [dvrOrd_one]
    | succ k ihk =>
      rw [pow_succ, dvrOrd_mul (excDVR S P hmax) (pow_ne_zero k hu1) hu1, ihk, huE_ord]
      push_cast; ring
  rw [hf1, dvrOrd_mul (excDVR S P hmax) (pow_ne_zero m hu1) hg0, hord_pow m, hord_g, add_zero]

/-- **Additivity of Multiplicity (`multAt(f * g) = multAt(f) + multAt(g)`)**! -/
theorem multAt_mul [IsAlgClosed C] (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {f g : P.1} (hf : f ≠ 0) (hg : g ≠ 0) :
    multAt P.1 (f * g) = multAt P.1 f + multAt P.1 g := by
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
  have hf1 : f.1 ≠ 0 := fun h0 => hf (Subtype.ext h0)
  have hg1 : g.1 ≠ 0 := fun h0 => hg (Subtype.ext h0)
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have h1 := dvrOrd_excDVR_eq_multAt S P hmax hfg
  have h2 := dvrOrd_excDVR_eq_multAt S P hmax hf
  have h3 := dvrOrd_excDVR_eq_multAt S P hmax hg
  have hmul := dvrOrd_mul (excDVR S P hmax) hf1 hg1
  change dvrOrd (excDVR S P hmax) (f.1 * g.1) = _ at h1
  omega

/-- The exceptional DVR `excDVR S P hmax` is independent of the choice of regular parameters `(u, v)`. -/
lemma excDVR_eq_swap [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    let hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rwa [Set.pair_comm]
    excDVR S P hmax' = excDVR S P hmax := by
  have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rwa [Set.pair_comm]
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax
  have ⟨hv0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax'
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  have hv1 : v.1 ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
  have : IsDiscreteValuationRing (excDVR S P hmax') := excDVR_isDVR S P hmax'
  have : IsFractionRing (excDVR S P hmax') K := excDVR_isFractionRing S P hmax'
  have : (Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _)).IsPrime :=
    (blowupChart_excIdeal_prime S P hmax).1
  have : (Ideal.span ({(⟨v.1, le_blowupChartSubalg P v u v.2⟩ : blowupChartSubalg P v u)} : Set _)).IsPrime :=
    (blowupChart_excIdeal_prime S P hmax').1
  -- First show `excDVR S P hmax' ≤ excDVR S P hmax`!
  -- Key: `v / u` is a unit in `excDVR S P hmax` (maps to `X ≠ 0` under `blowupChartQuotHom`), so `u / v ∈ excDVR S P hmax`,
  -- hence `blowupChartSubalg P v u ≤ excDVR S P hmax`!
  have hv_div_u_not : (⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩ : blowupChartSubalg P u v) ∉
      Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _) := by
    rw [← blowupChartQuotHom_ker S P hmax, RingHom.mem_ker, blowupChartQuotHom_tB S P hmax]
    exact Polynomial.X_ne_zero
  have hinv_in : u.1 / v.1 ∈ excDVR S P hmax := by
    have hmem : (v.1 / u.1)⁻¹ ∈ excDVR S P hmax :=
      ⟨1, ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩, hv_div_u_not, by simp [one_div]⟩
    simpa [inv_div] using hmem
  have hB'_le : blowupChartSubalg P v u ≤ excDVR S P hmax := by
    rw [blowupChartSubalg, Algebra.adjoin_le_iff]
    rintro x (hxP | rfl)
    · exact le_locSubalgebra _ _ (le_blowupChartSubalg P u v hxP)
    · exact hinv_in
  -- Every `s ∈ blowupChartSubalg P v u \ (vB)` has `dvrOrd (excDVR S P hmax) s = 0`!
  have hs_unit : ∀ s : blowupChartSubalg P v u,
      s ∉ Ideal.span ({(⟨v.1, le_blowupChartSubalg P v u v.2⟩ : blowupChartSubalg P v u)} : Set _) →
      IsUnit (⟨s.1, hB'_le s.2⟩ : excDVR S P hmax) := by
    intro s hs_not
    obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P v u s
    set N := F.natDegree
    have hF_val := pow_mul_blowupChartPolyHom_val P v u hv0 F N le_rfl
    let w : P.1 := ∑ k : Fin (N + 1), F.coeff k.1 * v ^ (N - k.1) * u ^ k.1
    have hw_val : w.1 = v.1 ^ N * (blowupChartPolyHom P v u F).1 := by
      change (P.1 : Subalgebra C K).val _ = _
      simp only [map_sum, map_mul, map_pow, Subalgebra.coe_val]
      exact hF_val.symm
    have hw_not_pow : w ∉ maximalIdeal P.1 ^ (N + 1) := by
      intro hmem
      have hall := coeff_mem_maximalIdeal_of_homog_mem_pow hmax' N (fun k => F.coeff k.1) hmem
      apply hs_not
      rw [blowupChartPolyHom_mem_span_iff S P hmax' F]
      refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun k => ?_)
      change (F.map P.ev.toRingHom).coeff k = (0 : Polynomial C).coeff k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hk : k ≤ N
      · exact (ProjModel.ClosedPt.ev_eq_zero_iff P _).mpr (hall ⟨k, Nat.lt_succ_of_le hk⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk), map_zero]
    have hw0 : w ≠ 0 := fun h0 => hw_not_pow (by rw [h0]; exact Ideal.zero_mem _)
    have hw_pow : w ∈ maximalIdeal P.1 ^ N := by
      rw [hmax']
      exact (mem_pow_span_pair_iff_exists_homog v u N w).mpr ⟨fun k => F.coeff k.1, rfl⟩
    have hmult_w : multAt P.1 w = N := by
      have hge := (le_multAt_iff hw0 N).mpr hw_pow
      have hlt : ¬ N + 1 ≤ multAt P.1 w := fun h => hw_not_pow ((le_multAt_iff hw0 (N + 1)).mp h)
      omega
    have hmult_v : multAt P.1 v = 1 := by
      have hv_m : v ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hge : 1 ≤ multAt P.1 v := (le_multAt_iff hv0 1).mpr (by rwa [pow_one])
      have hnot2 : v ∉ maximalIdeal P.1 ^ 2 := by
        intro hv2
        have h1 : (∑ k : Fin 2, (if k.1 = 1 then (1 : P.1) else 0) * u ^ (1 - k.1) * v ^ k.1) ∈
            maximalIdeal P.1 ^ 2 := by
          simpa [Fin.sum_univ_two] using hv2
        have h1_m := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ h1 ⟨1, by omega⟩
        simp only [↓reduceIte] at h1_m
        exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
      have hlt : ¬ 2 ≤ multAt P.1 v := fun h => hnot2 ((le_multAt_iff hv0 2).mp h)
      omega
    have hord_w := dvrOrd_excDVR_eq_multAt S P hmax hw0
    have hord_v := dvrOrd_excDVR_eq_multAt S P hmax hv0
    have hs0 : (blowupChartPolyHom P v u F).1 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hw_val
      exact hw0 (Subtype.ext hw_val)
    have hord_vN : dvrOrd (excDVR S P hmax) (v.1 ^ N) = (N : ℤ) := by
      induction N with
      | zero => simp [dvrOrd_one]
      | succ k ihk =>
        rw [pow_succ, dvrOrd_mul (excDVR S P hmax) (pow_ne_zero k hv1) hv1, ihk, hord_v, hmult_v]
        push_cast; ring
    have hord_s : dvrOrd (excDVR S P hmax) (blowupChartPolyHom P v u F).1 = 0 := by
      have hmul := dvrOrd_mul (excDVR S P hmax) (pow_ne_zero N hv1) hs0
      rw [← hw_val, hord_w, hmult_w, hord_vN] at hmul
      omega
    exact ((dvrOrd_eq_zero_iff_unit (excDVR S P hmax) hs0).mp hord_s).2
  have hle : excDVR S P hmax' ≤ excDVR S P hmax := by
    rintro x ⟨a, s, hs, rfl⟩
    have hu_s := hs_unit s hs
    obtain ⟨w, hw⟩ := hu_s
    have hsinv : s.1⁻¹ ∈ excDVR S P hmax := by
      have h1 : s.1 * (w⁻¹ : (excDVR S P hmax)ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨s.1, hB'_le s.2⟩ : excDVR S P hmax) * (w⁻¹ : _).1 = 1 by rw [← hw]; exact Units.mul_inv w)
      have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
      have heq : s.1⁻¹ = (w⁻¹ : (excDVR S P hmax)ˣ).1.1 := by
        apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
      exact heq ▸ (w⁻¹ : (excDVR S P hmax)ˣ).1.2
    rw [div_eq_mul_inv]
    exact (excDVR S P hmax).mul_mem (hB'_le a.2) hsinv
  -- Both are DVRs in `K`, and `excDVR S P hmax' ≤ excDVR S P hmax`, wait: prove the symmetric inclusion!
  apply le_antisymm hle
  -- Actually `excDVR S P hmax ≤ excDVR S P hmax'` by exact symmetry (`u ↔ v`), or directly from `dvrOrd`!
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact (excDVR S P hmax').zero_mem
  · by_contra hnot
    have hinv_mem : x⁻¹ ∈ excDVR S P hmax' :=
      ((dvrValuationSubring (excDVR S P hmax')).mem_or_inv_mem x).resolve_left hnot
    have hinv_m : (⟨x⁻¹, hinv_mem⟩ : excDVR S P hmax') ∈ maximalIdeal (excDVR S P hmax') := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu
      have hx_in : x ∈ excDVR S P hmax' := by
        have h1 : x⁻¹ * (w⁻¹ : _).1.1 = 1 :=
          congr_arg Subtype.val
            (show (⟨x⁻¹, hinv_mem⟩ : excDVR S P hmax') * (w⁻¹ : _).1 = 1 by rw [← hw]; exact Units.mul_inv w)
        have heq : x = (w⁻¹ : _).1.1 := by
          apply mul_left_cancel₀ (inv_ne_zero hx0); rw [inv_mul_cancel₀ hx0, h1]
        exact heq ▸ (w⁻¹ : _).1.2
      exact hnot hx_in
    have hpos' : 0 < dvrOrd (excDVR S P hmax') x⁻¹ :=
      (dvrOrd_pos_iff _ (inv_ne_zero hx0)).mpr ⟨hinv_mem, hinv_m⟩
    -- Notice `v` is a uniformizer of `excDVR S P hmax'`, so `x⁻¹ = v * y` with `y ∈ excDVR S P hmax' ≤ excDVR S P hmax`,
    -- and `v ∈ maximalIdeal (excDVR S P hmax)` (`dvrOrd = 1`), contradicting `x ∈ excDVR S P hmax`!
    have hv_ord' : dvrOrd (excDVR S P hmax') v.1 = 1 := by
      rw [dvrOrd_excDVR_eq_multAt S P hmax' hv0]
      have hv_m : v ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hge : 1 ≤ multAt P.1 v := (le_multAt_iff hv0 1).mpr (by rwa [pow_one])
      have hnot2 : v ∉ maximalIdeal P.1 ^ 2 := by
        intro hv2
        have h1 : (∑ k : Fin 2, (if k.1 = 1 then (1 : P.1) else 0) * u ^ (1 - k.1) * v ^ k.1) ∈
            maximalIdeal P.1 ^ 2 := by simpa [Fin.sum_univ_two] using hv2
        have h1_m := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ h1 ⟨1, by omega⟩
        simp only [↓reduceIte] at h1_m
        exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
      have hlt : ¬ 2 ≤ multAt P.1 v := fun h => hnot2 ((le_multAt_iff hv0 2).mp h)
      omega
    have hy_mem : x⁻¹ / v.1 ∈ excDVR S P hmax' :=
      (dvrOrd_nonneg_iff _ (div_ne_zero (inv_ne_zero hx0) hv1)).mp (by
        rw [dvrOrd_div _ (inv_ne_zero hx0) hv1, hv_ord']; omega)
    have hord_x := (dvrOrd_nonneg_iff (excDVR S P hmax) hx0).mpr hx
    have hord_y := (dvrOrd_nonneg_iff (excDVR S P hmax) (div_ne_zero (inv_ne_zero hx0) hv1)).mpr (hle hy_mem)
    have hv_ord : dvrOrd (excDVR S P hmax) v.1 = 1 := by
      rw [dvrOrd_excDVR_eq_multAt S P hmax hv0]
      have hv_m : v ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hge : 1 ≤ multAt P.1 v := (le_multAt_iff hv0 1).mpr (by rwa [pow_one])
      have hnot2 : v ∉ maximalIdeal P.1 ^ 2 := by
        intro hv2
        have h1 : (∑ k : Fin 2, (if k.1 = 1 then (1 : P.1) else 0) * u ^ (1 - k.1) * v ^ k.1) ∈
            maximalIdeal P.1 ^ 2 := by simpa [Fin.sum_univ_two] using hv2
        have h1_m := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ h1 ⟨1, by omega⟩
        simp only [↓reduceIte] at h1_m
        exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
      have hlt : ¬ 2 ≤ multAt P.1 v := fun h => hnot2 ((le_multAt_iff hv0 2).mp h)
      omega
    have hmul := dvrOrd_div (excDVR S P hmax) (inv_ne_zero hx0) hv1
    rw [dvrOrd_inv, hv_ord] at hmul
    omega

end LocalPointBlowup

/-! ### Section 2: Global Point Blowup `blowupPoint S P`, `excDiv`, `strictTransform` & Transverse Crossing -/

section GlobalPointBlowup

open scoped Classical

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- A 2D smooth local ring is never a DVR (Krull dimension 2 vs 1). -/
lemma not_isDVR_of_isSmoothLocal2D {R : Type*} [CommRing R] [IsSmoothLocal2D R] :
    ¬ IsDiscreteValuationRing R := fun h => by
  have h1 : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
  have h2 : ringKrullDim R = 2 := IsSmoothLocal2D.ringKrullDim_eq_two
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- Transport `IsSmoothLocal2D` across equality of subalgebras. -/
lemma isSmoothLocal2D_of_subalg_eq {A B : Subalgebra C K} (h : A = B)
    (hA : IsSmoothLocal2D A) : IsSmoothLocal2D B := by
  subst h; exact hA

/-- Strict transform of a prime divisor `D` along ANY birational domination `S' → S` of smooth
projective surfaces! -/
theorem exists_strictTransform [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (hdom : Dominates S'.toProjModel S.toProjModel) (D : S.toProjModel.PrimeDiv) :
    ∃ D' : S'.toProjModel.PrimeDiv, D'.1 = D.1 := by
  rcases S'.toProjModel.exists_unique_center_of_dvr D.1 with ⟨P', hP'⟩ | ⟨D', hD'⟩
  · exfalso
    obtain ⟨Q, hQP'⟩ := hdom P'
    have hQD : Q.onDiv D := hQP'.trans hP'.1
    have hq := primeDiv_comap_height_one S Q D hQD
    have hdomQP' := ProjModel.ClosedPt.isDominatedBy_of_closedPt Q P' hQP'
    apply hq.2.2.1
    apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
    intro x hx
    exact hP'.2 ⟨x.1, hQP' x.2⟩ (hdomQP'.2 x hx)
  · -- Both `D'.1` and `D.1` are DVRs in `K` with `IsDominatedBy D'.1 D.1`, hence `D'.1 = D.1`!
    refine ⟨D', le_antisymm hD'.1 fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · rw [hx0]; exact D'.1.zero_mem
    · by_contra hnot
      have hinv : x⁻¹ ∈ D'.1 := ((dvrValuationSubring D'.1).mem_or_inv_mem x).resolve_left hnot
      have hinv_m : (⟨x⁻¹, hinv⟩ : D'.1) ∈ maximalIdeal D'.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨u, hu'⟩ := hu
        have hx_in : x ∈ D'.1 := by
          have h1 : x⁻¹ * (u⁻¹ : D'.1ˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨x⁻¹, hinv⟩ : D'.1) * (u⁻¹ : D'.1ˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
          have heq : x = (u⁻¹ : D'.1ˣ).1.1 := by
            apply mul_left_cancel₀ (inv_ne_zero hx0); rw [inv_mul_cancel₀ hx0, h1]
          exact heq ▸ (u⁻¹ : D'.1ˣ).1.2
        exact hnot hx_in
      have hinv_mD := hD'.2 ⟨x⁻¹, hinv⟩ hinv_m
      have huD : IsUnit (⟨x⁻¹, hD'.1 hinv⟩ : D.1) :=
        isUnit_iff_exists_inv.mpr ⟨⟨x, hx⟩, Subtype.ext (inv_mul_cancel₀ hx0)⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hinv_mD huD

/-- Strict transform `strictTransform S' S hdom D` of a prime divisor `D` on `S` along a
birational domination `S' → S`. -/
noncomputable def strictTransform [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (hdom : Dominates S'.toProjModel S.toProjModel) (D : S.toProjModel.PrimeDiv) :
    S'.toProjModel.PrimeDiv :=
  (exists_strictTransform S' S hdom D).choose

lemma strictTransform_val [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (hdom : Dominates S'.toProjModel S.toProjModel) (D : S.toProjModel.PrimeDiv) :
    (strictTransform S' S hdom D).1 = D.1 :=
  (exists_strictTransform S' S hdom D).choose_spec

lemma strictTransform_injective [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (hdom : Dominates S'.toProjModel S.toProjModel) :
    Function.Injective (strictTransform S' S hdom) := fun D₁ D₂ h => by
  apply Subtype.ext
  rw [← strictTransform_val S' S hdom D₁, ← strictTransform_val S' S hdom D₂, h]

/-! #### Explicit Blowup Sections Generating `maximalIdeal P.1` -/

/-- Chosen base chart index `j₀` of a closed point `P`. -/
noncomputable def ptChart {S : ProjModel C K} (P : S.ClosedPt) : Fin (S.numCoords + 1) :=
  P.2.choose

/-- Chosen maximal ideal `m₀` of `S.affineChart (ptChart P)` with `P.1 = locSubalgebra A_{j₀} m₀`. -/
noncomputable def ptMaxIdeal {S : ProjModel C K} (P : S.ClosedPt) :
    Ideal (S.affineChart (ptChart P)) :=
  P.2.choose_spec.choose

lemma ptMaxIdeal_isMaximal {S : ProjModel C K} (P : S.ClosedPt) :
    (ptMaxIdeal P).IsMaximal :=
  P.2.choose_spec.choose_spec.1

lemma pt_eq_locSubalgebra {S : ProjModel C K} (P : S.ClosedPt) :
    P.1 = @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
      (ptMaxIdeal_isMaximal P).isPrime :=
  P.2.choose_spec.choose_spec.2

lemma ptChart_le {S : ProjModel C K} (P : S.ClosedPt) :
    S.affineChart (ptChart P) ≤ P.1 :=
  (pt_eq_locSubalgebra P).symm ▸
    @le_locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
      (ptMaxIdeal_isMaximal P).isPrime

/-- Raw coordinate linear forms `S.coords i - ev(S.coords i / S.coords j₀) * S.coords j₀`
vanishing at `P`. -/
noncomputable def ptRawSec [IsAlgClosed C] {S : ProjModel C K} (P : S.ClosedPt)
    (i : Fin (S.numCoords + 1)) : K :=
  S.coords i -
    algebraMap C K (P.ev ⟨S.coords i / S.coords (ptChart P),
      ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩) * S.coords (ptChart P)

lemma ptRawSec_div_mem_chart [IsAlgClosed C] {S : ProjModel C K} (P : S.ClosedPt)
    (i : Fin (S.numCoords + 1)) :
    ptRawSec P i / S.coords (ptChart P) ∈ S.affineChart (ptChart P) := by
  have hj0 := S.coords_ne_zero (ptChart P)
  have heq : ptRawSec P i / S.coords (ptChart P) =
      S.coords i / S.coords (ptChart P) -
        algebraMap C K (P.ev ⟨S.coords i / S.coords (ptChart P),
          ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩) := by
    unfold ptRawSec; field_simp [hj0]
  rw [heq]
  exact (S.affineChart (ptChart P)).sub_mem (S.ratio_mem_affineChart i (ptChart P))
    ((S.affineChart (ptChart P)).algebraMap_mem _)

lemma ptRawSec_div_mem_ptMaxIdeal [IsAlgClosed C] {S : ProjModel C K} (P : S.ClosedPt)
    (i : Fin (S.numCoords + 1)) :
    (⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ :
      S.affineChart (ptChart P)) ∈ ptMaxIdeal P := by
  have hj0 := S.coords_ne_zero (ptChart P)
  have hev : P.ev ⟨ptRawSec P i / S.coords (ptChart P), ptChart_le P (ptRawSec_div_mem_chart P i)⟩ = 0 := by
    set ci := P.ev ⟨S.coords i / S.coords (ptChart P),
      ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩
    have heq : (⟨ptRawSec P i / S.coords (ptChart P), ptChart_le P (ptRawSec_div_mem_chart P i)⟩ : P.1) =
        ⟨S.coords i / S.coords (ptChart P), ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩ -
          algebraMap C P.1 ci := Subtype.ext (by
      change ptRawSec P i / S.coords (ptChart P) = S.coords i / S.coords (ptChart P) - algebraMap C K ci
      change (S.coords i - algebraMap C K ci * S.coords (ptChart P)) / S.coords (ptChart P) = _
      field_simp [hj0])
    rw [heq, map_sub]; simp [P.ev.commutes, ci]
  have hmP : (⟨ptRawSec P i / S.coords (ptChart P), ptChart_le P (ptRawSec_div_mem_chart P i)⟩ : P.1) ∈
      maximalIdeal P.1 := (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp hev
  have hm_eq := (pt_eq_locSubalgebra P)
  have hle_loc := @le_locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
    (ptMaxIdeal_isMaximal P).isPrime
  have hnu : ¬ IsUnit (⟨ptRawSec P i / S.coords (ptChart P),
      hle_loc (ptRawSec_div_mem_chart P i)⟩ :
      @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime) := by
    intro hu
    apply (IsLocalRing.mem_maximalIdeal _).mp hmP
    obtain ⟨u, hu'⟩ := hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hm_eq.symm ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
    exact congr_arg (fun z : @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime => z.1)
      (show (⟨ptRawSec P i / S.coords (ptChart P), hle_loc (ptRawSec_div_mem_chart P i)⟩ :
        @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
          (ptMaxIdeal_isMaximal P).isPrime) * (u⁻¹ : _).1 = 1 by rw [← hu']; exact Units.mul_inv u)
  exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
    (ptMaxIdeal_isMaximal P).isPrime _).mpr hnu

/-- The normalized raw sections `ptRawSec P i / S.coords (ptChart P)` generate `ptMaxIdeal P`! -/
lemma span_ptRawSec_eq_ptMaxIdeal [IsAlgClosed C] {S : ProjModel C K} (P : S.ClosedPt) :
    Ideal.span (Set.range fun i : Fin (S.numCoords + 1) =>
      (⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ :
        S.affineChart (ptChart P))) = ptMaxIdeal P := by
  let I : Ideal (S.affineChart (ptChart P)) :=
    Ideal.span (Set.range fun i => ⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩)
  have hI_le : I ≤ ptMaxIdeal P := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact ptRawSec_div_mem_ptMaxIdeal P i
  apply le_antisymm hI_le
  -- Show every `x : S.affineChart (ptChart P)` satisfies `∃ c : C, x - algebraMap C _ c ∈ I`!
  let R₀ : Subalgebra C K :=
    { carrier := { z : K | ∃ hz : z ∈ S.affineChart (ptChart P),
        ∃ c : C, (⟨z, hz⟩ : S.affineChart (ptChart P)) - algebraMap C _ c ∈ I }
      mul_mem' := by
        rintro x y ⟨hx, c₁, h1⟩ ⟨hy, c₂, h2⟩
        refine ⟨(S.affineChart (ptChart P)).mul_mem hx hy, c₁ * c₂, ?_⟩
        have hdecomp : (⟨x * y, (S.affineChart (ptChart P)).mul_mem hx hy⟩ : S.affineChart (ptChart P)) -
            algebraMap C _ (c₁ * c₂) =
            (⟨x, hx⟩ - algebraMap C _ c₁) * ⟨y, hy⟩ +
              algebraMap C _ c₁ * (⟨y, hy⟩ - algebraMap C _ c₂) := by
          apply Subtype.ext; simp only [map_mul, Subalgebra.coe_sub, Subalgebra.coe_add,
            Subalgebra.coe_mul, Subalgebra.coe_algebraMap]; ring
        rw [hdecomp]
        exact I.add_mem (I.mul_mem_right _ h1) (I.mul_mem_left _ h2)
      one_mem' := ⟨(S.affineChart (ptChart P)).one_mem, 1, by
        have h0 : (⟨1, (S.affineChart (ptChart P)).one_mem⟩ : S.affineChart (ptChart P)) -
            algebraMap C _ 1 = 0 := Subtype.ext (by simp)
        rw [h0]; exact I.zero_mem⟩
      add_mem' := by
        rintro x y ⟨hx, c₁, h1⟩ ⟨hy, c₂, h2⟩
        refine ⟨(S.affineChart (ptChart P)).add_mem hx hy, c₁ + c₂, ?_⟩
        have hdecomp : (⟨x + y, (S.affineChart (ptChart P)).add_mem hx hy⟩ : S.affineChart (ptChart P)) -
            algebraMap C _ (c₁ + c₂) =
            (⟨x, hx⟩ - algebraMap C _ c₁) + (⟨y, hy⟩ - algebraMap C _ c₂) := by
          apply Subtype.ext; simp only [map_add, Subalgebra.coe_sub, Subalgebra.coe_add,
            Subalgebra.coe_algebraMap]; ring
        rw [hdecomp]; exact I.add_mem h1 h2
      zero_mem' := ⟨(S.affineChart (ptChart P)).zero_mem, 0, by
        have h0 : (⟨0, (S.affineChart (ptChart P)).zero_mem⟩ : S.affineChart (ptChart P)) -
            algebraMap C _ 0 = 0 := Subtype.ext (by simp)
        rw [h0]; exact I.zero_mem⟩
      algebraMap_mem' := fun c => ⟨(S.affineChart (ptChart P)).algebraMap_mem c, c, by
        have h0 : (⟨algebraMap C K c, (S.affineChart (ptChart P)).algebraMap_mem c⟩ :
            S.affineChart (ptChart P)) - algebraMap C _ c = 0 := by
          apply Subtype.ext; simp
        rw [h0]; exact I.zero_mem⟩ }
  have hle_R0 : S.affineChart (ptChart P) ≤ R₀ := by
    dsimp only [ProjModel.affineChart]
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine ⟨S.ratio_mem_affineChart i (ptChart P),
      P.ev ⟨S.coords i / S.coords (ptChart P), ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩, ?_⟩
    have hj0 := S.coords_ne_zero (ptChart P)
    set ci := P.ev ⟨S.coords i / S.coords (ptChart P),
      ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩
    have hEq : (⟨S.coords i / S.coords (ptChart P), S.ratio_mem_affineChart i (ptChart P)⟩ :
        S.affineChart (ptChart P)) - algebraMap C _ ci =
        ⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ := Subtype.ext (by
      change S.coords i / S.coords (ptChart P) - algebraMap C K ci =
        (S.coords i - algebraMap C K ci * S.coords (ptChart P)) / S.coords (ptChart P)
      field_simp [hj0])
    rw [hEq]
    exact Ideal.subset_span ⟨i, rfl⟩
  intro x hx
  obtain ⟨_, c, hc⟩ := hle_R0 x.2
  have hc_m : algebraMap C (S.affineChart (ptChart P)) c ∈ ptMaxIdeal P := by
    have : algebraMap C (S.affineChart (ptChart P)) c = x - (x - algebraMap C _ c) := by ring
    rw [this]; exact (ptMaxIdeal P).sub_mem hx (hI_le hc)
  have hc0 : c = 0 := by
    by_contra hne
    have hu : IsUnit (algebraMap C (S.affineChart (ptChart P)) c) :=
      (isUnit_iff_ne_zero.mpr hne).map (algebraMap C (S.affineChart (ptChart P)))
    exact (ptMaxIdeal_isMaximal P).ne_top (Ideal.eq_top_of_isUnit_mem _ hc_m hu)
  rw [hc0, map_zero, sub_zero] at hc
  exact hc

/-- At a closed point of a smooth projective surface, at least one `ptRawSec P i` is nonzero! -/
lemma exists_ptRawSec_ne_zero [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    ∃ i : Fin (S.numCoords + 1), ptRawSec P i ≠ 0 := by
  by_contra hall
  push Not at hall
  have hm0_bot : ptMaxIdeal P = ⊥ := by
    rw [← span_ptRawSec_eq_ptMaxIdeal P, eq_bot_iff, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change (⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ :
      S.affineChart (ptChart P)) ∈ (⊥ : Ideal _)
    rw [Ideal.mem_bot]
    apply Subtype.ext
    change ptRawSec P i / S.coords (ptChart P) = 0
    rw [hall i, zero_div]
  obtain ⟨u, _, hu0, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hu_m : u ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hu_loc : u.1 ∈ @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
      (ptMaxIdeal_isMaximal P).isPrime := (pt_eq_locSubalgebra P) ▸ u.2
  obtain ⟨a, s, hs, hua⟩ := hu_loc
  have ha_m0 : a ∈ ptMaxIdeal P := by
    by_contra ha_not
    have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by have : a = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
    have hu_u : IsUnit u := isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1,
      (pt_eq_locSubalgebra P).symm ▸ ⟨s, a, ha_not, rfl⟩⟩, Subtype.ext (by
        change u.1 * (s.1 / a.1) = 1; rw [hua]; field_simp [ha0, hs0])⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hu_m hu_u
  rw [hm0_bot, Ideal.mem_bot] at ha_m0
  apply hu0; apply Subtype.ext
  change u.1 = 0
  rw [hua, show a.1 = 0 from congr_arg Subtype.val ha_m0, zero_div]

/-- The nonempty finset of indices `i` with `ptRawSec P i ≠ 0`. -/
noncomputable def ptNZFinset [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : Finset (Fin (S.numCoords + 1)) :=
  Finset.univ.filter fun i => ptRawSec P i ≠ 0

lemma ptNZFinset_card_pos [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : 0 < (ptNZFinset S P).card := by
  obtain ⟨i, hi⟩ := exists_ptRawSec_ne_zero S P
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Enumeration `Fin ((ptNZFinset S P).card - 1 + 1) ≃ ptNZFinset S P`. -/
noncomputable def ptNZEquiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    Fin ((ptNZFinset S P).card - 1 + 1) ≃ { i : Fin (S.numCoords + 1) // i ∈ ptNZFinset S P } :=
  (finCongr (Nat.sub_add_cancel (ptNZFinset_card_pos S P))).trans (ptNZFinset S P).equivFin.symm

/-- Nonzero blowup sections `ptBlowupSec S P : Fin (M + 1) → K`. -/
noncomputable def ptBlowupSec [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : Fin ((ptNZFinset S P).card - 1 + 1) → K :=
  fun b => ptRawSec P (ptNZEquiv S P b).1

lemma ptBlowupSec_ne_zero [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (b : Fin ((ptNZFinset S P).card - 1 + 1)) :
    ptBlowupSec S P b ≠ 0 :=
  (Finset.mem_filter.mp (ptNZEquiv S P b).2).2

lemma ptBlowupSec_div_mem_P [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (b : Fin ((ptNZFinset S P).card - 1 + 1)) :
    ptBlowupSec S P b / S.coords (ptChart P) ∈ P.1 :=
  ptChart_le P (ptRawSec_div_mem_chart P (ptNZEquiv S P b).1)

lemma ptBlowupSec_div_mem_maximalIdeal [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (b : Fin ((ptNZFinset S P).card - 1 + 1)) :
    (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1) ∈
      maximalIdeal P.1 := by
  have hm := ptRawSec_div_mem_ptMaxIdeal P (ptNZEquiv S P b).1
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hnu := (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
    (ptMaxIdeal_isMaximal P).isPrime _).mp hm
  apply hnu
  obtain ⟨u, hu'⟩ := hu
  refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : P.1ˣ).1.1, (pt_eq_locSubalgebra P) ▸ (u⁻¹ : P.1ˣ).1.2⟩,
    Subtype.ext ?_⟩
  exact congr_arg (fun z : P.1 => z.1)
    (show (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1) *
      (u⁻¹ : P.1ˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)

/-- The normalized nonzero blowup sections `{ ptBlowupSec S P b / S.coords (ptChart P) }` generate
`maximalIdeal P.1` as an ideal of `P.1`! -/
lemma span_ptBlowupSec_eq_maximalIdeal [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    Ideal.span (Set.range fun b =>
      (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1)) =
      maximalIdeal P.1 := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨b, rfl⟩; exact ptBlowupSec_div_mem_maximalIdeal S P b
  · intro x hx
    have hx_loc : x.1 ∈ @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime := (pt_eq_locSubalgebra P) ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have ha_m0 : a ∈ ptMaxIdeal P := by
      by_contra ha_not
      have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by have : a = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
      have hxu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1,
        (pt_eq_locSubalgebra P).symm ▸ ⟨s, a, ha_not, rfl⟩⟩, Subtype.ext (by
          change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
    rw [← span_ptRawSec_eq_ptMaxIdeal P] at ha_m0
    have hmap_le : (Ideal.span (Set.range fun i : Fin (S.numCoords + 1) =>
        (⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ :
          S.affineChart (ptChart P)))).map (Subalgebra.inclusion (ptChart_le P)).toRingHom ≤
        Ideal.span (Set.range fun b =>
          (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1)) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change (⟨ptRawSec P i / S.coords (ptChart P), ptChart_le P (ptRawSec_div_mem_chart P i)⟩ : P.1) ∈
        Ideal.span (Set.range fun b =>
          (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1))
      by_cases hi0 : ptRawSec P i = 0
      · have h0 : (⟨ptRawSec P i / S.coords (ptChart P),
            ptChart_le P (ptRawSec_div_mem_chart P i)⟩ : P.1) = 0 := Subtype.ext (by
          change ptRawSec P i / S.coords (ptChart P) = 0; rw [hi0, zero_div])
        rw [h0]; exact Ideal.zero_mem _
      · let b := (ptNZEquiv S P).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩⟩
        have hb : (ptNZEquiv S P b).1 = i := congr_arg Subtype.val ((ptNZEquiv S P).apply_symm_apply _)
        refine Ideal.subset_span ⟨b, Subtype.ext ?_⟩
        change ptRawSec P (ptNZEquiv S P b).1 / S.coords (ptChart P) = ptRawSec P i / S.coords (ptChart P)
        rw [hb]
    have ha_in : (Subalgebra.inclusion (ptChart_le P)).toRingHom a ∈
        Ideal.span (Set.range fun b =>
          (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1)) :=
      hmap_le (Ideal.mem_map_of_mem _ ha_m0)
    have hsinv : s.1⁻¹ ∈ P.1 := (pt_eq_locSubalgebra P).symm ▸ ⟨1, s, hs, by simp [one_div]⟩
    have hx_eq : x = (Subalgebra.inclusion (ptChart_le P)).toRingHom a * ⟨s.1⁻¹, hsinv⟩ :=
      Subtype.ext (by change x.1 = a.1 * s.1⁻¹; rw [hxe, div_eq_mul_inv])
    rw [hx_eq]
    exact Ideal.mul_mem_right _ _ ha_in

/-- Outside `P` (`Q ≠ P`), the blowup sections `ptBlowupSec S P` are base-point free at `Q`! -/
lemma ptBlowupSec_iso_off_pt [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P Q : S.toProjModel.ClosedPt) (hQP : Q ≠ P) :
    ∃ b₀ : Fin ((ptNZFinset S P).card - 1 + 1),
      ∀ b : Fin ((ptNZFinset S P).card - 1 + 1), ptBlowupSec S P b / ptBlowupSec S P b₀ ∈ Q.1 := by
  let j₀ := ptChart P
  let j₁ := ptChart Q
  have hj0_ne := S.coords_ne_zero j₀
  have hj1_ne := S.coords_ne_zero j₁
  have hleQ : S.affineChart j₁ ≤ Q.1 := ptChart_le Q
  have hratio_mem : S.coords j₀ / S.coords j₁ ∈ Q.1 := hleQ (S.ratio_mem_affineChart j₀ j₁)
  by_cases hunit : IsUnit (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1)
  · -- Subcase 1: `S.coords j₀ / S.coords j₁` is a unit in `Q.1`, so `S.affineChart j₀ ≤ Q.1`!
    obtain ⟨w, hw⟩ := hunit
    have hinv_mem : S.coords j₁ / S.coords j₀ ∈ Q.1 := by
      have h1 : (S.coords j₀ / S.coords j₁) * (w⁻¹ : Q.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1) * (w⁻¹ : Q.1ˣ).1 = 1 by
            rw [← hw]; exact Units.mul_inv w)
      have heq : S.coords j₁ / S.coords j₀ = (w⁻¹ : Q.1ˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero hj0_ne hj1_ne)
        rw [h1]; field_simp [hj0_ne, hj1_ne]
      exact heq ▸ (w⁻¹ : Q.1ˣ).1.2
    have hA0_le_Q : S.affineChart j₀ ≤ Q.1 := by
      dsimp only [ProjModel.affineChart]; rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change S.coords i / S.coords j₀ ∈ Q.1
      have heq : S.coords i / S.coords j₀ = (S.coords i / S.coords j₁) * (S.coords j₁ / S.coords j₀) := by
        field_simp [hj0_ne, hj1_ne]
      rw [heq]; exact Q.1.mul_mem (hleQ (S.ratio_mem_affineChart i j₁)) hinv_mem
    obtain ⟨hmQ_max, hQ_eq⟩ := Q.eq_locSubalgebra_of_le j₀ hA0_le_Q
    set mQ := (maximalIdeal Q.1).comap (Subalgebra.inclusion hA0_le_Q).toRingHom
    have hm_ne : ptMaxIdeal P ≠ mQ := fun heq => hQP (by
      apply Subtype.ext; rw [hQ_eq, pt_eq_locSubalgebra P]
      exact @locSubalgebra_congr C K _ _ _ (S.affineChart j₀) mQ (ptMaxIdeal P)
        hmQ_max.isPrime (ptMaxIdeal_isMaximal P).isPrime heq.symm)
    have hnot_le : ¬ ptMaxIdeal P ≤ mQ := fun hle =>
      hm_ne ((ptMaxIdeal_isMaximal P).eq_of_le hmQ_max.ne_top hle)
    rw [← span_ptRawSec_eq_ptMaxIdeal P, Ideal.span_le, Set.range_subset_iff] at hnot_le
    push Not at hnot_le
    obtain ⟨i₀, hi₀_not⟩ := hnot_le
    have hi0_ne : ptRawSec P i₀ ≠ 0 := fun h0 => hi₀_not (by
      have : (⟨ptRawSec P i₀ / S.coords j₀, ptRawSec_div_mem_chart P i₀⟩ : S.affineChart j₀) = 0 :=
        Subtype.ext (by change ptRawSec P i₀ / S.coords j₀ = 0; rw [h0, zero_div])
      rw [this]; exact Ideal.zero_mem _)
    let b₀ := (ptNZEquiv S P).symm ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi0_ne⟩⟩
    have hb0 : ptBlowupSec S P b₀ = ptRawSec P i₀ := by
      unfold ptBlowupSec; congr 1
      exact congr_arg Subtype.val ((ptNZEquiv S P).apply_symm_apply _)
    have hu_b0 : IsUnit (⟨ptBlowupSec S P b₀ / S.coords j₀,
        hA0_le_Q (hb0 ▸ ptRawSec_div_mem_chart P i₀)⟩ : Q.1) := by
      by_contra hnu
      apply hi₀_not
      show (⟨ptRawSec P i₀ / S.coords j₀, hA0_le_Q (ptRawSec_div_mem_chart P i₀)⟩ : Q.1) ∈ maximalIdeal Q.1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu; apply hnu; convert hu using 1; apply Subtype.ext
      change ptBlowupSec S P b₀ / S.coords j₀ = ptRawSec P i₀ / S.coords j₀
      rw [hb0]
    obtain ⟨u, hu⟩ := hu_b0
    have hinv_b0 : (ptBlowupSec S P b₀ / S.coords j₀)⁻¹ ∈ Q.1 := by
      have h1 : (ptBlowupSec S P b₀ / S.coords j₀) * (u⁻¹ : Q.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨ptBlowupSec S P b₀ / S.coords j₀, _⟩ : Q.1) * (u⁻¹ : Q.1ˣ).1 = 1 by
            rw [← hu]; exact Units.mul_inv u)
      have heq : (ptBlowupSec S P b₀ / S.coords j₀)⁻¹ = (u⁻¹ : Q.1ˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj0_ne)
        rw [mul_inv_cancel₀ (div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj0_ne), h1]
      exact heq ▸ (u⁻¹ : Q.1ˣ).1.2
    refine ⟨b₀, fun b => ?_⟩
    have heq : ptBlowupSec S P b / ptBlowupSec S P b₀ =
        (ptBlowupSec S P b / S.coords j₀) * (ptBlowupSec S P b₀ / S.coords j₀)⁻¹ := by
      field_simp [hj0_ne, ptBlowupSec_ne_zero S P b₀]
    rw [heq]
    exact Q.1.mul_mem (hA0_le_Q (ptRawSec_div_mem_chart P (ptNZEquiv S P b).1)) hinv_b0
  · -- Subcase 2: `S.coords j₀ / S.coords j₁ ∈ maximalIdeal Q.1`, so `ptRawSec P j₁ / S.coords j₁` is a unit in `Q.1`!
    have hmQ : (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1) ∈ maximalIdeal Q.1 :=
      (IsLocalRing.mem_maximalIdeal _).mpr hunit
    set c₁ : C := P.ev ⟨S.coords j₁ / S.coords j₀, ptChart_le P (S.ratio_mem_affineChart j₁ j₀)⟩
    have hj1_sec_ne : ptRawSec P j₁ ≠ 0 := by
      intro h0
      have h1 : S.coords j₁ = algebraMap C K c₁ * S.coords j₀ := by
        unfold ptRawSec at h0; exact sub_eq_zero.mp h0
      have hunit1 : (1 : Q.1) ∈ maximalIdeal Q.1 := by
        have hEq : (1 : Q.1) = algebraMap C Q.1 c₁ * ⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ :=
          Subtype.ext (by
            change (1 : K) = algebraMap C K c₁ * (S.coords j₀ / S.coords j₁)
            have h2 := congr_arg (· / S.coords j₁) h1
            rw [div_self hj1_ne, mul_div_assoc] at h2
            exact h2)
        rw [hEq]; exact (maximalIdeal Q.1).mul_mem_left _ hmQ
      exact (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hunit1 isUnit_one)
    let b₀ := (ptNZEquiv S P).symm ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj1_sec_ne⟩⟩
    have hb0 : ptBlowupSec S P b₀ = ptRawSec P j₁ := by
      unfold ptBlowupSec; congr 1
      exact congr_arg Subtype.val ((ptNZEquiv S P).apply_symm_apply _)
    have hmem_div : ∀ b, ptBlowupSec S P b / S.coords j₁ ∈ Q.1 := fun b => by
      have heq : ptBlowupSec S P b / S.coords j₁ =
          S.coords (ptNZEquiv S P b).1 / S.coords j₁ -
            algebraMap C K (P.ev ⟨S.coords (ptNZEquiv S P b).1 / S.coords j₀,
              ptChart_le P (S.ratio_mem_affineChart _ j₀)⟩) * (S.coords j₀ / S.coords j₁) := by
        unfold ptBlowupSec ptRawSec; field_simp [hj1_ne]; ring
      rw [heq]
      exact Q.1.sub_mem (hleQ (S.ratio_mem_affineChart _ j₁))
        (Q.1.mul_mem (Q.1.algebraMap_mem _) hratio_mem)
    have hu_b0 : IsUnit (⟨ptBlowupSec S P b₀ / S.coords j₁, hmem_div b₀⟩ : Q.1) := by
      by_contra hnu
      have hmb0 : (⟨ptBlowupSec S P b₀ / S.coords j₁, hmem_div b₀⟩ : Q.1) ∈ maximalIdeal Q.1 :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have h1_mem : (1 : Q.1) ∈ maximalIdeal Q.1 := by
        have hEq : (1 : Q.1) = ⟨ptBlowupSec S P b₀ / S.coords j₁, hmem_div b₀⟩ +
            algebraMap C Q.1 c₁ * ⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ := Subtype.ext (by
          change (1 : K) = ptBlowupSec S P b₀ / S.coords j₁ +
            algebraMap C K c₁ * (S.coords j₀ / S.coords j₁)
          rw [hb0]; unfold ptRawSec; field_simp [hj1_ne]; ring)
        rw [hEq]
        exact (maximalIdeal Q.1).add_mem hmb0 ((maximalIdeal Q.1).mul_mem_left _ hmQ)
      exact (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    obtain ⟨u, hu⟩ := hu_b0
    have hinv_b0 : (ptBlowupSec S P b₀ / S.coords j₁)⁻¹ ∈ Q.1 := by
      have h1 : (ptBlowupSec S P b₀ / S.coords j₁) * (u⁻¹ : Q.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨ptBlowupSec S P b₀ / S.coords j₁, hmem_div b₀⟩ : Q.1) * (u⁻¹ : Q.1ˣ).1 = 1 by
            rw [← hu]; exact Units.mul_inv u)
      have heq : (ptBlowupSec S P b₀ / S.coords j₁)⁻¹ = (u⁻¹ : Q.1ˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj1_ne)
        rw [mul_inv_cancel₀ (div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj1_ne), h1]
      exact heq ▸ (u⁻¹ : Q.1ˣ).1.2
    refine ⟨b₀, fun b => ?_⟩
    have heq : ptBlowupSec S P b / ptBlowupSec S P b₀ =
        (ptBlowupSec S P b / S.coords j₁) * (ptBlowupSec S P b₀ / S.coords j₁)⁻¹ := by
      field_simp [hj1_ne, ptBlowupSec_ne_zero S P b₀]
    rw [heq]
    exact Q.1.mul_mem (hmem_div b) hinv_b0

/-- The projective model of the blowup of `S` at a closed point `P`. -/
noncomputable def blowupPointModel [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : ProjModel C K :=
  blowupSections S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)

lemma blowupPointModel_dominates [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    Dominates (blowupPointModel S P) S.toProjModel :=
  blowupSections_dominates S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)

/-- **Classification of Local Rings over `P` in `blowupPointModel S P`**:
For ANY local subring `O` of `K` dominating `P.1` (`IsDominatedBy P.1 O`) that contains some chart
`A'_{j, b}` of `blowupPointModel S P` and is localized from `A'_{j, b}` at `p = maximalIdeal O ∩ A'_{j, b}`,
for ANY regular parameters `u, v` of `P.1`, `O` is a localization of `blowupChartSubalg P u v`
(at a prime containing `uB`) OR of `blowupChartSubalg P v u` (at a prime containing `vB`)! -/
lemma blowupPointModel_over_P_eq_chart_loc [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (O : Subalgebra C K) [IsLocalRing O] (hdom : ProjModel.IsDominatedBy P.1 O)
    (k : Fin ((blowupPointModel S P).numCoords + 1)) (hk_le : (blowupPointModel S P).affineChart k ≤ O)
    (hO_loc : O = locSubalgebra ((blowupPointModel S P).affineChart k)
      ((maximalIdeal O).comap (Subalgebra.inclusion hk_le).toRingHom)) :
    (∃ (hle : blowupChartSubalg P u v ≤ O),
      let q := (maximalIdeal O).comap (Subalgebra.inclusion hle).toRingHom
      (⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v) ∈ q ∧
      O = locSubalgebra (blowupChartSubalg P u v) q) ∨
    (∃ (hle : blowupChartSubalg P v u ≤ O),
      let q := (maximalIdeal O).comap (Subalgebra.inclusion hle).toRingHom
      (⟨v.1, le_blowupChartSubalg P v u v.2⟩ : blowupChartSubalg P v u) ∈ q ∧
      O = locSubalgebra (blowupChartSubalg P v u) q) := by
  let j₀ := ptChart P
  let ab := (blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)).symm k
  have hk_eq : k = blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) ab :=
    (Equiv.apply_symm_apply _ k).symm
  let j := ab.1
  let b := ab.2
  have hj0_ne := S.coords_ne_zero j₀
  have hj_ne := S.coords_ne_zero j
  have hb_ne := ptBlowupSec_ne_zero S P b
  -- `S.coords j / S.coords j₀` is a unit in `P.1` (its inverse lies in `A'_{j, b} ≤ O`, and `P.1` is dominated by `O`)!
  have hSj_P : S.coords j / S.coords j₀ ∈ P.1 := ptChart_le P (S.ratio_mem_affineChart j j₀)
  have hSj_inv_O : S.coords j₀ / S.coords j ∈ O := by
    have h1 := blowupSections_affineChart_le S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) j b
    rw [← hk_eq] at h1
    exact hk_le (h1 (S.ratio_mem_affineChart j₀ j))
  have hSj_unit_P : IsUnit (⟨S.coords j / S.coords j₀, hSj_P⟩ : P.1) := by
    by_contra hnu
    have hmP : (⟨S.coords j / S.coords j₀, hSj_P⟩ : P.1) ∈ maximalIdeal P.1 :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hmO := hdom.2 _ hmP
    have huO : IsUnit (⟨S.coords j / S.coords j₀, hdom.1 hSj_P⟩ : O) :=
      isUnit_iff_exists_inv.mpr ⟨⟨S.coords j₀ / S.coords j, hSj_inv_O⟩, Subtype.ext (by
        change (S.coords j / S.coords j₀) * (S.coords j₀ / S.coords j) = 1
        field_simp [hj0_ne, hj_ne])⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hmO huO
  -- Denote `g b' := ptBlowupSec S P b' / S.coords j₀ ∈ maximalIdeal P.1`.
  let g : Fin ((ptNZFinset S P).card - 1 + 1) → P.1 :=
    fun b' => ⟨ptBlowupSec S P b' / S.coords j₀, ptBlowupSec_div_mem_P S P b'⟩
  have hg_ne : ∀ b', (g b').1 ≠ 0 := fun b' => div_ne_zero (ptBlowupSec_ne_zero S P b') hj0_ne
  -- Every ratio `g b' / g b = ptBlowupSec b' / ptBlowupSec b` lies in `A'_{j, b} ≤ O`!
  have hratio_g_O : ∀ b', (g b').1 / (g b).1 ∈ O := fun b' => by
    have h1 := blowupSections_ratio_mem_affineChart S.toProjModel (ptBlowupSec S P)
      (ptBlowupSec_ne_zero S P) j b' b
    rw [← hk_eq] at h1
    have heq : (g b').1 / (g b).1 = ptBlowupSec S P b' / ptBlowupSec S P b := by
      change (ptBlowupSec S P b' / S.coords j₀) / (ptBlowupSec S P b / S.coords j₀) = _
      field_simp [hj0_ne, hb_ne]
    exact heq ▸ hk_le h1
  -- Since `{ g b' }` generates `maximalIdeal P.1`, both `u / g b` and `v / g b` lie in `O`!
  have hmem_div_gb : ∀ x : P.1, x ∈ maximalIdeal P.1 → x.1 / (g b).1 ∈ O := by
    intro x hx
    rw [← span_ptBlowupSec_eq_maximalIdeal S P, Ideal.mem_span_range_iff_exists_fun] at hx
    obtain ⟨r, hr⟩ := hx
    have hval : x.1 / (g b).1 = ∑ b', (r b').1 * ((g b').1 / (g b).1) := by
      have h1 : x.1 = ∑ b', (r b').1 * (g b').1 := by
        have h2 := congr_arg P.1.val hr.symm
        simpa only [map_sum, map_mul, Subalgebra.coe_val] using h2
      rw [h1, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => by rw [mul_assoc, ← div_eq_mul_inv]
    rw [hval]
    exact O.sum_mem fun b' _ => O.mul_mem (hdom.1 (r b').2) (hratio_g_O b')
  have hu_gb : u.1 / (g b).1 ∈ O :=
    hmem_div_gb u (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
  have hv_gb : v.1 / (g b).1 ∈ O :=
    hmem_div_gb v (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  -- Write `g b = α * u + β * v` in `P.1`:
  have hgb_m : g b ∈ Ideal.span ({u, v} : Set P.1) := hmax ▸ ptBlowupSec_div_mem_maximalIdeal S P b
  rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hgb_m
  obtain ⟨au, hau, av, hav, hgb_eq⟩ := hgb_m
  rw [Ideal.mem_span_singleton] at hau hav
  obtain ⟨α, rfl⟩ := hau
  obtain ⟨β, rfl⟩ := hav
  -- In the local ring `O`, `1 = α * (u / g b) + β * (v / g b)`, so at least one summand is a unit!
  have hsum1 : (⟨α.1, hdom.1 α.2⟩ : O) * ⟨u.1 / (g b).1, hu_gb⟩ +
      (⟨β.1, hdom.1 β.2⟩ : O) * ⟨v.1 / (g b).1, hv_gb⟩ = 1 := Subtype.ext (by
    change α.1 * (u.1 / (g b).1) + β.1 * (v.1 / (g b).1) = 1
    have h1 : (g b).1 = u.1 * α.1 + v.1 * β.1 := congr_arg Subtype.val hgb_eq.symm
    have hgb0 := hg_ne b
    field_simp [hgb0]
    linear_combination -h1)
  have hcases : IsUnit (⟨u.1 / (g b).1, hu_gb⟩ : O) ∨ IsUnit (⟨v.1 / (g b).1, hv_gb⟩ : O) := by
    by_contra hboth
    push Not at hboth
    have hm1 : (⟨α.1, hdom.1 α.2⟩ : O) * ⟨u.1 / (g b).1, hu_gb⟩ ∈ maximalIdeal O :=
      (maximalIdeal O).mul_mem_left _ ((IsLocalRing.mem_maximalIdeal _).mpr hboth.1)
    have hm2 : (⟨β.1, hdom.1 β.2⟩ : O) * ⟨v.1 / (g b).1, hv_gb⟩ ∈ maximalIdeal O :=
      (maximalIdeal O).mul_mem_left _ ((IsLocalRing.mem_maximalIdeal _).mpr hboth.2)
    have h1m : (1 : O) ∈ maximalIdeal O := hsum1 ▸ (maximalIdeal O).add_mem hm1 hm2
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  -- Helper for one symmetric branch (given `(u₁, v₁)` with `maximalIdeal P.1 = span {u₁, v₁}` and `u₁ / g b ∈ Oˣ`):
  have hbranch : ∀ (u₁ v₁ : P.1), maximalIdeal P.1 = Ideal.span ({u₁, v₁} : Set P.1) →
      (hu1_gb : u₁.1 / (g b).1 ∈ O) → (hv1_gb : v₁.1 / (g b).1 ∈ O) →
      IsUnit (⟨u₁.1 / (g b).1, hu1_gb⟩ : O) →
      ∃ (hle : blowupChartSubalg P u₁ v₁ ≤ O),
        let q := (maximalIdeal O).comap (Subalgebra.inclusion hle).toRingHom
        (⟨u₁.1, le_blowupChartSubalg P u₁ v₁ u₁.2⟩ : blowupChartSubalg P u₁ v₁) ∈ q ∧
        O = locSubalgebra (blowupChartSubalg P u₁ v₁) q := by
    intro u₁ v₁ hmax₁ hu1_gb hv1_gb hu1_unit
    have ⟨hu1_ne, _, _, _, _⟩ :=
      IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u₁) (v := v₁) hmax₁
    have hu1_val_ne : u₁.1 ≠ 0 := fun h0 => hu1_ne (Subtype.ext h0)
    obtain ⟨w, hw⟩ := hu1_unit
    have hgb_div_u1 : (g b).1 / u₁.1 ∈ O := by
      have h1 : (u₁.1 / (g b).1) * (w⁻¹ : Oˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨u₁.1 / (g b).1, hu1_gb⟩ : O) * (w⁻¹ : Oˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
      have heq : (g b).1 / u₁.1 = (w⁻¹ : Oˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero hu1_val_ne (hg_ne b))
        rw [h1]; field_simp [hu1_val_ne, hg_ne b]
      exact heq ▸ (w⁻¹ : Oˣ).1.2
    have hv1_div_u1 : v₁.1 / u₁.1 ∈ O := by
      have heq : v₁.1 / u₁.1 = (v₁.1 / (g b).1) * ((g b).1 / u₁.1) := by field_simp [hu1_val_ne, hg_ne b]
      rw [heq]; exact O.mul_mem hv1_gb hgb_div_u1
    have hleB : blowupChartSubalg P u₁ v₁ ≤ O := by
      rw [blowupChartSubalg, Algebra.adjoin_le_iff]
      rintro x (hxP | rfl)
      · exact hdom.1 hxP
      · exact hv1_div_u1
    let q := (maximalIdeal O).comap (Subalgebra.inclusion hleB).toRingHom
    have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
    have hu1_in_q : (⟨u₁.1, le_blowupChartSubalg P u₁ v₁ u₁.2⟩ : blowupChartSubalg P u₁ v₁) ∈ q :=
      hdom.2 u₁ (hmax₁.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
    refine ⟨hleB, hu1_in_q, ?_⟩
    apply le_antisymm
    · -- `O = locSubalgebra A'_{j, b} p ≤ locSubalgebra B q`!
      -- First show `A'_{j, b} ≤ locSubalgebra B q`:
      have hgb'_in_B : ∀ b', (g b').1 / u₁.1 ∈ blowupChartSubalg P u₁ v₁ := fun b' => by
        have hm' : g b' ∈ Ideal.span ({u₁, v₁} : Set P.1) :=
          hmax₁ ▸ ptBlowupSec_div_mem_maximalIdeal S P b'
        rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hm'
        obtain ⟨x₁, hx₁, x₂, hx₂, hsum'⟩ := hm'
        rw [Ideal.mem_span_singleton] at hx₁ hx₂
        obtain ⟨r₁, rfl⟩ := hx₁
        obtain ⟨r₂, rfl⟩ := hx₂
        have heq : (g b').1 / u₁.1 = r₁.1 + r₂.1 * (v₁.1 / u₁.1) := by
          have h1 : (g b').1 = u₁.1 * r₁.1 + v₁.1 * r₂.1 := congr_arg Subtype.val hsum'.symm
          rw [h1]; field_simp [hu1_val_ne]
        rw [heq]
        exact (blowupChartSubalg P u₁ v₁).add_mem (le_blowupChartSubalg P u₁ v₁ r₁.2)
          ((blowupChartSubalg P u₁ v₁).mul_mem (le_blowupChartSubalg P u₁ v₁ r₂.2)
            (div_mem_blowupChartSubalg P u₁ v₁))
      have hgb_not_q : (⟨(g b).1 / u₁.1, hgb'_in_B b⟩ : blowupChartSubalg P u₁ v₁) ∉ q := by
        intro hmem
        have hu_inv : IsUnit (⟨(g b).1 / u₁.1, hgb_div_u1⟩ : O) :=
          isUnit_iff_exists_inv.mpr ⟨⟨u₁.1 / (g b).1, hu1_gb⟩, Subtype.ext (by
            change ((g b).1 / u₁.1) * (u₁.1 / (g b).1) = 1; field_simp [hu1_val_ne, hg_ne b])⟩
        exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu_inv
      have hAk_le : (blowupPointModel S P).affineChart k ≤ locSubalgebra (blowupChartSubalg P u₁ v₁) q := by
        dsimp only [ProjModel.affineChart]
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨k', rfl⟩
        let ab' := (blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)).symm k'
        have hk'_eq : k' = blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) ab' :=
          (Equiv.apply_symm_apply _ k').symm
        change (blowupPointModel S P).coords k' / (blowupPointModel S P).coords k ∈ _
        rw [hk'_eq, hk_eq]
        dsimp only [blowupPointModel]
        rw [blowupSections_coords, blowupSections_coords]
        have heq : (S.coords ab'.1 * ptBlowupSec S P ab'.2) / (S.coords j * ptBlowupSec S P b) =
            ((S.coords ab'.1 / S.coords j₀) * (S.coords j / S.coords j₀)⁻¹) *
              (((g ab'.2).1 / u₁.1) / ((g b).1 / u₁.1)) := by
          change _ = _ * (((ptBlowupSec S P ab'.2 / S.coords j₀) / u₁.1) /
            ((ptBlowupSec S P b / S.coords j₀) / u₁.1))
          field_simp [hj0_ne, hj_ne, hb_ne, hu1_val_ne]
        rw [heq]
        have hSj_inv_P : (S.coords j / S.coords j₀)⁻¹ ∈ P.1 := by
          obtain ⟨wj, hwj⟩ := hSj_unit_P
          have h1 : (S.coords j / S.coords j₀) * (wj⁻¹ : P.1ˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨S.coords j / S.coords j₀, hSj_P⟩ : P.1) * (wj⁻¹ : P.1ˣ).1 = 1 by
                rw [← hwj]; exact Units.mul_inv wj)
          have h2 : (S.coords j / S.coords j₀)⁻¹ = (wj⁻¹ : P.1ˣ).1.1 := by
            apply mul_left_cancel₀ (div_ne_zero hj_ne hj0_ne)
            rw [mul_inv_cancel₀ (div_ne_zero hj_ne hj0_ne), h1]
          exact h2 ▸ (wj⁻¹ : P.1ˣ).1.2
        have hfac1 : (S.coords ab'.1 / S.coords j₀) * (S.coords j / S.coords j₀)⁻¹ ∈
            locSubalgebra (blowupChartSubalg P u₁ v₁) q :=
          le_locSubalgebra _ _ (le_blowupChartSubalg P u₁ v₁
            (P.1.mul_mem (ptChart_le P (S.ratio_mem_affineChart ab'.1 j₀)) hSj_inv_P))
        have hfac2 : ((g ab'.2).1 / u₁.1) / ((g b).1 / u₁.1) ∈
            locSubalgebra (blowupChartSubalg P u₁ v₁) q :=
          ⟨⟨(g ab'.2).1 / u₁.1, hgb'_in_B ab'.2⟩, ⟨(g b).1 / u₁.1, hgb'_in_B b⟩, hgb_not_q, rfl⟩
        exact (locSubalgebra (blowupChartSubalg P u₁ v₁) q).mul_mem hfac1 hfac2
      have hloc_le_O : locSubalgebra (blowupChartSubalg P u₁ v₁) q ≤ O := by
        rintro x ⟨a, s, hs, rfl⟩
        have hsu : IsUnit (⟨s.1, hleB s.2⟩ : O) := by
          by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨ws, hws⟩ := hsu
        have hsinv : s.1⁻¹ ∈ O := by
          have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨s.1, hleB s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
          have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by
            apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
          exact h2 ▸ (ws⁻¹ : Oˣ).1.2
        rw [div_eq_mul_inv]; exact O.mul_mem (hleB a.2) hsinv
      intro x hx
      have hx_loc : x ∈ locSubalgebra ((blowupPointModel S P).affineChart k)
          ((maximalIdeal O).comap (Subalgebra.inclusion hk_le).toRingHom) := hO_loc ▸ hx
      obtain ⟨a, s, hs, rfl⟩ := hx_loc
      -- `s ∈ A'_{j, b} ≤ locSubalgebra B q`, and `s ∉ maximalIdeal O`, so `s` is a unit in `locSubalgebra B q`!
      have hs_loc : s.1 ∈ locSubalgebra (blowupChartSubalg P u₁ v₁) q := hAk_le s.2
      obtain ⟨sa, ss, hss, hse⟩ := hs_loc
      have hsa_not_q : sa ∉ q := by
        intro hsa_q
        apply hs
        show (⟨s.1, hk_le s.2⟩ : O) ∈ maximalIdeal O
        have hss_u : IsUnit (⟨ss.1, hleB ss.2⟩ : O) := by
          by_contra hnu; exact hss ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨ws, hws⟩ := hss_u
        have hss_inv : ss.1⁻¹ ∈ O := by
          have h1 : ss.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨ss.1, hleB ss.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
          have hss0 : ss.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have h2 : ss.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by
            apply mul_left_cancel₀ hss0; rw [mul_inv_cancel₀ hss0, h1]
          exact h2 ▸ (ws⁻¹ : Oˣ).1.2
        have hs_eq : (⟨s.1, hk_le s.2⟩ : O) = ⟨sa.1, hleB sa.2⟩ * ⟨ss.1⁻¹, hss_inv⟩ :=
          Subtype.ext (by change s.1 = sa.1 * ss.1⁻¹; rw [hse, div_eq_mul_inv])
        rw [hs_eq]
        exact (maximalIdeal O).mul_mem_right _ hsa_q
      have hsinv_loc : s.1⁻¹ ∈ locSubalgebra (blowupChartSubalg P u₁ v₁) q := by
        have h1 : s.1⁻¹ = ss.1 / sa.1 := by rw [hse, inv_div]
        exact h1 ▸ ⟨ss, sa, hsa_not_q, rfl⟩
      rw [div_eq_mul_inv]
      exact (locSubalgebra (blowupChartSubalg P u₁ v₁) q).mul_mem (hAk_le a.2) hsinv_loc
    · rintro x ⟨a, s, hs, rfl⟩
      have hsu : IsUnit (⟨s.1, hleB s.2⟩ : O) := by
        by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨ws, hws⟩ := hsu
      have hsinv : s.1⁻¹ ∈ O := by
        have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
          congr_arg Subtype.val
            (show (⟨s.1, hleB s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
        have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
        have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
        exact h2 ▸ (ws⁻¹ : Oˣ).1.2
      rw [div_eq_mul_inv]; exact O.mul_mem (hleB a.2) hsinv
  rcases hcases with hu1 | hv1
  · exact Or.inl (hbranch u v hmax hu_gb hv_gb hu1)
  · have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rwa [Set.pair_comm]
    exact Or.inr (hbranch v u hmax' hv_gb hu_gb hv1)

/-- **Global Point Blowup `blowupPoint S P : SmoothProjSurface C K`**!
Every closed point of `blowupPointModel S P` is 2D smooth (`IsSmoothLocal2D`):
outside `P` it equals `Q.1` by `blowupSections_iso_at`, and over `P` it is a maximal-ideal
localization of `blowupChartSubalg P u v` or `blowupChartSubalg P v u`! -/
noncomputable def blowupPoint [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : SmoothProjSurface C K where
  toProjModel := blowupPointModel S P
  smooth_at := fun P' => by
    generalize hQdef : mapClosedPt (blowupPointModel_dominates S P) P' = Q
    have hQP' : Q.1 ≤ P'.1 := hQdef ▸ mapClosedPt_le (blowupPointModel_dominates S P) P'
    by_cases hQP : Q = P
    · subst hQP
      obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := Q.1)
      have hdom : ProjModel.IsDominatedBy Q.1 P'.1 :=
        ProjModel.ClosedPt.isDominatedBy_of_closedPt Q P' hQP'
      obtain ⟨k, m', hm', hO'⟩ := P'.2
      have hk_le : (blowupPointModel S Q).affineChart k ≤ P'.1 :=
        hO'.symm ▸ le_locSubalgebra ((blowupPointModel S Q).affineChart k) m'
      obtain ⟨_, hP'_loc⟩ := P'.eq_locSubalgebra_of_le k hk_le
      have hmax_of_le : ∀ {B : Subalgebra C K} (hleB : B ≤ P'.1),
          ((maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom).IsMaximal := by
        intro B hleB
        let evB : B →ₐ[C] C := P'.ev.comp (Subalgebra.inclusion hleB)
        have hker : RingHom.ker evB.toRingHom =
            (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom := by
          ext x; exact ProjModel.ClosedPt.ev_eq_zero_iff P' ⟨x.1, hleB x.2⟩
        have hsurj : Function.Surjective evB := fun c => ⟨algebraMap C B c, evB.commutes c⟩
        let eQ : (B ⧸ (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom) ≃+* C :=
          (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
        exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
          (eQ.toMulEquiv.isField (Field.toIsField C))
      rcases blowupPointModel_over_P_eq_chart_loc S Q hmax P'.1 hdom k hk_le hP'_loc with
        ⟨hleB, hu_in, hEq⟩ | ⟨hleB, hv_in, hEq⟩
      · have : ((maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom).IsMaximal :=
          hmax_of_le hleB
        exact isSmoothLocal2D_of_subalg_eq hEq.symm
          (isSmoothLocal2D_locSubalgebra_blowupChart S Q hmax _ hu_in)
      · have hmax' : maximalIdeal Q.1 = Ideal.span ({v, u} : Set Q.1) := by rwa [Set.pair_comm]
        have : ((maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom).IsMaximal :=
          hmax_of_le hleB
        exact isSmoothLocal2D_of_subalg_eq hEq.symm
          (isSmoothLocal2D_locSubalgebra_blowupChart S Q hmax' _ hv_in)
    · obtain ⟨b₀, hb₀⟩ := ptBlowupSec_iso_off_pt S P Q hQP
      have hEq := (blowupSections_iso_at S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)
        Q b₀ hb₀).1 P' hQP'
      exact isSmoothLocal2D_of_subalg_eq hEq.symm (S.smooth_at Q)

lemma blowupPoint_dominates [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    Dominates (blowupPoint S P).toProjModel S.toProjModel :=
  blowupPointModel_dominates S P

/-- Outside `P`, `blowupPoint S P` is an exact isomorphism (`P'.1 = Q.1`, bijective on closed points). -/
theorem blowupPoint_iso_off_pt [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P Q : S.toProjModel.ClosedPt) (hQP : Q ≠ P) :
    (∀ P' : (blowupPoint S P).toProjModel.ClosedPt, Q.1 ≤ P'.1 → P'.1 = Q.1) ∧
    (∃ P' : (blowupPoint S P).toProjModel.ClosedPt, P'.1 = Q.1) := by
  obtain ⟨b₀, hb₀⟩ := ptBlowupSec_iso_off_pt S P Q hQP
  exact blowupSections_iso_at S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) Q b₀ hb₀

/-! #### Existence & Uniqueness of the Exceptional Divisor `excDiv S P` -/

/-- Every maximal ideal `Q` of `blowupChartSubalg P u v` containing `uB` has the form
`Ideal.span {uB, tB - c}` for a unique `c : C`, AND its localization is a `ClosedPt` of `blowupPoint S P`! -/
theorem blowupChart_closedPt_exists [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (c : C) :
    let B := blowupChartSubalg P u v
    let uB : B := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
    let tB : B := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
    let Q : Ideal B := Ideal.span ({uB, tB - algebraMap C B c} : Set B)
    ∃ (hQ : Q.IsMaximal) (P' : (blowupPoint S P).toProjModel.ClosedPt),
      P'.1 = @locSubalgebra C K _ _ _ B Q hQ.isPrime ∧ P.1 ≤ P'.1 := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  let B := blowupChartSubalg P u v
  let uB : B := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let tB : B := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
  let Q : Ideal B := Ideal.span ({uB, tB - algebraMap C B c} : Set B)
  -- `ev_c : B →+* C` obtained by composing `blowupChartQuotHom` with `Polynomial.evalRingHom c`:
  let ev_c : B →+* C := (Polynomial.evalRingHom c).comp (blowupChartQuotHom S P hmax)
  have hev_surj : Function.Surjective ev_c := fun a => by
    obtain ⟨b, hb⟩ := blowupChartQuotHom_surjective S P hmax (Polynomial.C a)
    exact ⟨b, by simp [ev_c, hb]⟩
  have hker_ev : RingHom.ker ev_c = Q := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      set q := blowupChartQuotHom S P hmax x
      have hroot : q.eval c = 0 := hx
      have hdvd : Polynomial.X - Polynomial.C c ∣ q := Polynomial.dvd_iff_isRoot.mpr hroot
      obtain ⟨r, hr⟩ := hdvd
      obtain ⟨y, hy⟩ := blowupChartQuotHom_surjective S P hmax r
      have hdiff : x - (tB - algebraMap C B c) * y ∈ RingHom.ker (blowupChartQuotHom S P hmax) := by
        rw [RingHom.mem_ker, map_sub, map_mul, map_sub, blowupChartQuotHom_tB S P hmax, hy]
        have hC : blowupChartQuotHom S P hmax (algebraMap C B c) = Polynomial.C c := by
          have h1 : algebraMap C B c = ⟨(algebraMap C P.1 c).1, le_blowupChartSubalg P u v (algebraMap C P.1 c).2⟩ :=
            Subtype.ext rfl
          rw [h1, blowupChartQuotHom_of_mem_P S P hmax]; simp [P.ev.commutes]
        rw [hC, ← hr, sub_self]
      rw [blowupChartQuotHom_ker S P hmax] at hdiff
      have hdiff_Q : x - (tB - algebraMap C B c) * y ∈ Q :=
        Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff
      have hterm_Q : (tB - algebraMap C B c) * y ∈ Q :=
        Q.mul_mem_right y (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hx_eq : x = (x - (tB - algebraMap C B c) * y) + (tB - algebraMap C B c) * y := by ring
      rw [hx_eq]; exact Q.add_mem hdiff_Q hterm_Q
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · change uB ∈ RingHom.ker ev_c; rw [RingHom.mem_ker]
        change (blowupChartQuotHom S P hmax uB).eval c = 0
        have hu_ker : blowupChartQuotHom S P hmax uB = 0 :=
          RingHom.mem_ker.mp ((blowupChartQuotHom_ker S P hmax).symm ▸ Ideal.subset_span rfl)
        rw [hu_ker, Polynomial.eval_zero]
      · change tB - algebraMap C B c ∈ RingHom.ker ev_c; rw [RingHom.mem_ker]
        change (blowupChartQuotHom S P hmax (tB - algebraMap C B c)).eval c = 0
        rw [map_sub, blowupChartQuotHom_tB S P hmax]
        have hC : blowupChartQuotHom S P hmax (algebraMap C B c) = Polynomial.C c := by
          have h1 : algebraMap C B c = ⟨(algebraMap C P.1 c).1, le_blowupChartSubalg P u v (algebraMap C P.1 c).2⟩ :=
            Subtype.ext rfl
          rw [h1, blowupChartQuotHom_of_mem_P S P hmax]; simp [P.ev.commutes]
        rw [hC]; simp
  have hQ_max : Q.IsMaximal := hker_ev ▸ RingHom.ker_isMaximal_of_surjective ev_c hev_surj
  -- Now find a section `b₀` with `g b₀ / u ∉ Q` so `A'_{j₀, b₀} ≤ locSubalgebra B Q`!
  let j₀ := ptChart P
  have hj0_ne := S.coords_ne_zero j₀
  let g : Fin ((ptNZFinset S P).card - 1 + 1) → P.1 :=
    fun b => ⟨ptBlowupSec S P b / S.coords j₀, ptBlowupSec_div_mem_P S P b⟩
  have hgb_decomp : ∀ b, ∃ α β : P.1, g b = α * u + β * v := fun b => by
    have hm : g b ∈ Ideal.span ({u, v} : Set P.1) := hmax ▸ ptBlowupSec_div_mem_maximalIdeal S P b
    rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hm
    obtain ⟨au, hau, av, hav, hsum⟩ := hm
    rw [Ideal.mem_span_singleton] at hau hav
    obtain ⟨α, rfl⟩ := hau; obtain ⟨β, rfl⟩ := hav
    exact ⟨α, β, by linear_combination hsum.symm⟩
  choose α β hαβ using hgb_decomp
  have hgb_div_B : ∀ b, (g b).1 / u.1 ∈ B := fun b => by
    have heq : (g b).1 / u.1 = (α b).1 + (β b).1 * (v.1 / u.1) := by
      have h1 : (g b).1 = (α b).1 * u.1 + (β b).1 * v.1 := congr_arg Subtype.val (hαβ b)
      rw [h1]; field_simp [hu1]
    rw [heq]
    exact B.add_mem (le_blowupChartSubalg P u v (α b).2)
      (B.mul_mem (le_blowupChartSubalg P u v (β b).2) (div_mem_blowupChartSubalg P u v))
  have hex_b0 : ∃ b₀, (⟨(g b₀).1 / u.1, hgb_div_B b₀⟩ : B) ∉ Q := by
    by_contra hall
    push Not at hall
    have hall_m : ∀ b, α b + algebraMap C P.1 c * β b ∈ maximalIdeal P.1 := fun b => by
      have hmem : (⟨(g b).1 / u.1, hgb_div_B b⟩ : B) ∈ RingHom.ker ev_c := hker_ev.symm ▸ hall b
      rw [RingHom.mem_ker] at hmem
      have hEqB : (⟨(g b).1 / u.1, hgb_div_B b⟩ : B) =
          ⟨(α b).1, le_blowupChartSubalg P u v (α b).2⟩ +
            ⟨(β b).1, le_blowupChartSubalg P u v (β b).2⟩ * tB := Subtype.ext (by
        have h1 : (g b).1 = (α b).1 * u.1 + (β b).1 * v.1 := congr_arg Subtype.val (hαβ b)
        change (g b).1 / u.1 = (α b).1 + (β b).1 * (v.1 / u.1); rw [h1]; field_simp [hu1])
      rw [hEqB] at hmem
      have hev_val : ev_c (⟨(α b).1, le_blowupChartSubalg P u v (α b).2⟩ +
          ⟨(β b).1, le_blowupChartSubalg P u v (β b).2⟩ * tB) = P.ev (α b) + P.ev (β b) * c := by
        change Polynomial.eval c (blowupChartQuotHom S P hmax
          (⟨(α b).1, le_blowupChartSubalg P u v (α b).2⟩ +
            ⟨(β b).1, le_blowupChartSubalg P u v (β b).2⟩ * tB)) = _
        rw [map_add, map_mul, blowupChartQuotHom_of_mem_P S P hmax,
          blowupChartQuotHom_of_mem_P S P hmax, blowupChartQuotHom_tB S P hmax]
        simp
      rw [hev_val] at hmem
      refine (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp ?_
      rw [map_add, map_mul]
      have hcomm : P.ev (algebraMap C P.1 c) = c := P.ev.commutes c
      rw [hcomm, mul_comm c]
      exact hmem
    have hu_span : u ∈ Ideal.span (Set.range g) :=
      (span_ptBlowupSec_eq_maximalIdeal S P).symm ▸ (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
    rw [Ideal.mem_span_range_iff_exists_fun] at hu_span
    obtain ⟨r, hr⟩ := hu_span
    set s₁ : P.1 := ∑ b, r b * (α b + algebraMap C P.1 c * β b)
    set s₂ : P.1 := ∑ b, r b * β b
    have hs₁_m : s₁ ∈ maximalIdeal P.1 :=
      (maximalIdeal P.1).sum_mem fun b _ => (maximalIdeal P.1).mul_mem_left (r b) (hall_m b)
    have hlin : (1 - s₁ + algebraMap C P.1 c * s₂) * u + (-s₂) * v = 0 := by
      have hu_eq : u = s₁ * u - algebraMap C P.1 c * s₂ * u + s₂ * v := by
        have h1 : s₁ * u = ∑ b, r b * (α b + algebraMap C P.1 c * β b) * u := Finset.sum_mul _ _ _
        have h2 : algebraMap C P.1 c * s₂ * u = ∑ b, algebraMap C P.1 c * (r b * β b) * u := by
          rw [Finset.mul_sum, Finset.sum_mul]
        have h3 : s₂ * v = ∑ b, r b * β b * v := Finset.sum_mul _ _ _
        rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        conv_lhs => rw [← hr]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hαβ b]; ring
      linear_combination hu_eq
    have hhom : (∑ k : Fin 2, (if k.1 = 0 then (1 - s₁ + algebraMap C P.1 c * s₂) else (-s₂)) *
        u ^ (1 - k.1) * v ^ k.1) ∈ maximalIdeal P.1 ^ 2 := by
      have hzero : (∑ k : Fin 2, (if k.1 = 0 then (1 - s₁ + algebraMap C P.1 c * s₂) else (-s₂)) *
          u ^ (1 - k.1) * v ^ k.1) = 0 := by
        simpa [Fin.sum_univ_two] using hlin
      rw [hzero]; exact (maximalIdeal P.1 ^ 2).zero_mem
    have hc0 := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ hhom ⟨0, by omega⟩
    have hc1 := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ hhom ⟨1, by omega⟩
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega] at hc0 hc1
    have h1_m : (1 : P.1) ∈ maximalIdeal P.1 := by
      have h1_eq : (1 : P.1) = (1 - s₁ + algebraMap C P.1 c * s₂) + s₁ + algebraMap C P.1 c * (-s₂) := by ring
      rw [h1_eq]
      exact (maximalIdeal P.1).add_mem ((maximalIdeal P.1).add_mem hc0 hs₁_m)
        ((maximalIdeal P.1).mul_mem_left _ hc1)
    exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
  obtain ⟨b₀, hb₀_not_Q⟩ := hex_b0
  let O := @locSubalgebra C K _ _ _ B Q hQ_max.isPrime
  have : IsLocalRing O := @locSubalgebra_isLocalRing C K _ _ _ B Q hQ_max.isPrime
  let k₀ := blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) (j₀, b₀)
  have hAk_le_O : (blowupPoint S P).affineChart k₀ ≤ O := by
    dsimp only [ProjModel.affineChart]
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k', rfl⟩
    let ab' := (blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)).symm k'
    have hk'_eq : k' = blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) ab' :=
      (Equiv.apply_symm_apply _ k').symm
    change (blowupPointModel S P).coords k' / (blowupPointModel S P).coords k₀ ∈ O
    rw [hk'_eq]
    dsimp only [blowupPointModel, k₀]
    rw [blowupSections_coords, blowupSections_coords]
    have heq : (S.coords ab'.1 * ptBlowupSec S P ab'.2) / (S.coords j₀ * ptBlowupSec S P b₀) =
        (S.coords ab'.1 / S.coords j₀) * (((g ab'.2).1 / u.1) / ((g b₀).1 / u.1)) := by
      change _ = _ * (((ptBlowupSec S P ab'.2 / S.coords j₀) / u.1) /
        ((ptBlowupSec S P b₀ / S.coords j₀) / u.1))
      field_simp [hj0_ne, ptBlowupSec_ne_zero S P b₀, hu1]
    rw [heq]
    exact O.mul_mem (le_locSubalgebra B Q (le_blowupChartSubalg P u v (ptChart_le P (S.ratio_mem_affineChart ab'.1 j₀))))
      ⟨⟨(g ab'.2).1 / u.1, hgb_div_B ab'.2⟩, ⟨(g b₀).1 / u.1, hgb_div_B b₀⟩, hb₀_not_Q, rfl⟩
  let m' : Ideal ((blowupPoint S P).affineChart k₀) :=
    (maximalIdeal O).comap (Subalgebra.inclusion hAk_le_O).toRingHom
  -- Show `m'` is maximal (via `ev_c` lifting to `O →+* C`!) and `locSubalgebra A'_{k₀} m' = O`:
  have hm'_max : m'.IsMaximal := by
    -- Every element of `O = locSubalgebra B Q` evaluates in `C` via `ev_c` since `ker ev_c = Q`!
    have hev_O : ∀ x : O, ∃ a : C, x - algebraMap C O a ∈ maximalIdeal O := by
      intro x
      obtain ⟨n, d, hd_not_Q, hxe⟩ := x.2
      have hd_ev : ev_c d ≠ 0 := fun h0 => hd_not_Q (hker_ev ▸ RingHom.mem_ker.mpr h0)
      refine ⟨ev_c n / ev_c d, ?_⟩
      have hnum_Q : n - algebraMap C B (ev_c n / ev_c d) * d ∈ Q := by
        rw [← hker_ev, RingHom.mem_ker, map_sub, map_mul]
        have hC : ev_c (algebraMap C B (ev_c n / ev_c d)) = ev_c n / ev_c d := by
          have h1 : algebraMap C B (ev_c n / ev_c d) =
              ⟨(algebraMap C P.1 (ev_c n / ev_c d)).1,
                le_blowupChartSubalg P u v (algebraMap C P.1 (ev_c n / ev_c d)).2⟩ := Subtype.ext rfl
          rw [h1]
          change Polynomial.eval c (blowupChartQuotHom S P hmax
            ⟨(algebraMap C P.1 (ev_c n / ev_c d)).1,
              le_blowupChartSubalg P u v (algebraMap C P.1 (ev_c n / ev_c d)).2⟩) = _
          rw [blowupChartQuotHom_of_mem_P S P hmax]; simp [P.ev.commutes]
        rw [hC, div_mul_cancel₀ _ hd_ev, sub_self]
      have hd_inv : d.1⁻¹ ∈ O := ⟨1, d, hd_not_Q, by simp [one_div]⟩
      have hdiff_eq : x - algebraMap C O (ev_c n / ev_c d) =
          ⟨(n - algebraMap C B (ev_c n / ev_c d) * d).1,
            le_locSubalgebra B Q (n - algebraMap C B (ev_c n / ev_c d) * d).2⟩ * ⟨d.1⁻¹, hd_inv⟩ :=
        Subtype.ext (by
          change x.1 - algebraMap C K (ev_c n / ev_c d) = (n.1 - algebraMap C K (ev_c n / ev_c d) * d.1) * d.1⁻¹
          have hd0 : d.1 ≠ 0 := fun h0 => hd_not_Q (by have : d = 0 := Subtype.ext h0; rw [this]; exact Q.zero_mem)
          rw [hxe]; field_simp [hd0])
      rw [hdiff_eq]
      refine (maximalIdeal O).mul_mem_right _ ?_
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B Q hQ_max.isPrime _).mp hnum_Q
    -- Therefore `C →+* A'_{k₀} ⧸ m'` is surjective, so `A'_{k₀} ⧸ m'` is a field (as `m' ≠ ⊤`)!
    have hm'_prime : m'.IsPrime := Ideal.IsPrime.comap _
    refine (Ideal.Quotient.maximal_ideal_iff_isField_quotient m').mpr ?_
    refine ⟨⟨0, 1, fun h01 => ?_⟩, mul_comm, ?_⟩
    · have : (1 : (blowupPoint S P).affineChart k₀) ∈ m' := by
        have h := Ideal.Quotient.eq.mp h01.symm; simpa using h
      exact hm'_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
    · intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, ha⟩ := hev_O ⟨x.1, hAk_le_O x.2⟩
      have ha0 : a ≠ 0 := fun h0 => hz (by
        rw [h0, map_zero, sub_zero] at ha
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)
      have hx_sub : x - algebraMap C _ a ∈ m' := ha
      refine ⟨Ideal.Quotient.mk m' (algebraMap C _ a⁻¹), ?_⟩
      have h1 : Ideal.Quotient.mk m' x = Ideal.Quotient.mk m' (algebraMap C _ a) :=
        Ideal.Quotient.eq.mpr hx_sub
      rw [h1, ← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have hloc_eq : @locSubalgebra C K _ _ _ ((blowupPoint S P).affineChart k₀) m' hm'_max.isPrime = O := by
    apply le_antisymm
    · rintro x ⟨a, s, hs, rfl⟩
      have hsu : IsUnit (⟨s.1, hAk_le_O s.2⟩ : O) := by
        by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨ws, hws⟩ := hsu
      have hsinv : s.1⁻¹ ∈ O := by
        have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
          congr_arg Subtype.val
            (show (⟨s.1, hAk_le_O s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
        have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
        have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
        exact h2 ▸ (ws⁻¹ : Oˣ).1.2
      rw [div_eq_mul_inv]; exact O.mul_mem (hAk_le_O a.2) hsinv
    · -- Show `B ≤ locSubalgebra A'_{k₀} m'` and every `d ∈ B \ Q` is a unit there!
      let L := @locSubalgebra C K _ _ _ ((blowupPoint S P).affineChart k₀) m' hm'_max.isPrime
      have hL_le_O : L ≤ O := by
        rintro x ⟨a, s, hs, rfl⟩
        have hsu : IsUnit (⟨s.1, hAk_le_O s.2⟩ : O) := by
          by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨ws, hws⟩ := hsu
        have hsinv : s.1⁻¹ ∈ O := by
          have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨s.1, hAk_le_O s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
          have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
          exact h2 ▸ (ws⁻¹ : Oˣ).1.2
        rw [div_eq_mul_inv]; exact O.mul_mem (hAk_le_O a.2) hsinv
      have hAj0_le_Ak0 : S.affineChart j₀ ≤ (blowupPoint S P).affineChart k₀ :=
        blowupSections_affineChart_le S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) j₀ b₀
      have hP_le_L : P.1 ≤ L := by
        rw [pt_eq_locSubalgebra P]
        rintro x ⟨a, s, hs, rfl⟩
        refine ⟨⟨a.1, hAj0_le_Ak0 a.2⟩, ⟨s.1, hAj0_le_Ak0 s.2⟩, ?_, rfl⟩
        intro hsm'
        have hs_uP : IsUnit (⟨s.1, ptChart_le P s.2⟩ : P.1) := by
          by_contra hnu
          apply hs
          refine (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
            (ptMaxIdeal_isMaximal P).isPrime s).mpr fun hu => hnu ?_
          obtain ⟨w, hw⟩ := hu
          refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : _).1.1, (pt_eq_locSubalgebra P).symm ▸ (w⁻¹ : _).1.2⟩,
            Subtype.ext ?_⟩
          have hle_j0 := @le_locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
            (ptMaxIdeal_isMaximal P).isPrime
          exact congr_arg (fun z : @locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
              (ptMaxIdeal_isMaximal P).isPrime => z.1)
            (show (⟨s.1, hle_j0 s.2⟩ :
              @locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
                (ptMaxIdeal_isMaximal P).isPrime) * (w⁻¹ : _).1 = 1 by rw [← hw]; exact Units.mul_inv w)
        have hP_le_O : P.1 ≤ O := fun z hz => le_locSubalgebra B Q (le_blowupChartSubalg P u v hz)
        exact (IsLocalRing.mem_maximalIdeal _).mp hsm'
          (hs_uP.map (Subalgebra.inclusion hP_le_O).toRingHom)
      -- Show `u / g b₀` and `v / g b₀` lie in `L`, and `u / g b₀` is a unit in `L`, so `v / u ∈ L`!
      have hmem_div_gb0 : ∀ x : P.1, x ∈ maximalIdeal P.1 → x.1 / (g b₀).1 ∈ L := by
        intro x hx
        rw [← span_ptBlowupSec_eq_maximalIdeal S P, Ideal.mem_span_range_iff_exists_fun] at hx
        obtain ⟨r, hr⟩ := hx
        have hval : x.1 / (g b₀).1 = ∑ b', (r b').1 * (ptBlowupSec S P b' / ptBlowupSec S P b₀) := by
          have h1 : x.1 = ∑ b', (r b').1 * (g b').1 := by
            have h2 := congr_arg P.1.val hr.symm
            simpa only [map_sum, map_mul, Subalgebra.coe_val] using h2
          rw [h1, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => by
            change (r b').1 * (ptBlowupSec S P b' / S.coords j₀) * (ptBlowupSec S P b₀ / S.coords j₀)⁻¹ = _
            field_simp [hj0_ne, ptBlowupSec_ne_zero S P b₀]
        rw [hval]
        exact L.sum_mem fun b' _ => L.mul_mem (hP_le_L (r b').2)
          (le_locSubalgebra _ m' (blowupSections_ratio_mem_affineChart S.toProjModel
            (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) j₀ b' b₀))
      have hu_gb0_L : u.1 / (g b₀).1 ∈ L :=
        hmem_div_gb0 u (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
      have hv_gb0_L : v.1 / (g b₀).1 ∈ L :=
        hmem_div_gb0 v (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hgb0_ne : (g b₀).1 ≠ 0 := div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj0_ne
      have hgb0_div_u_L : (g b₀).1 / u.1 ∈ L := by
        have hmem_hu := hu_gb0_L
        obtain ⟨a, s, hs, hae⟩ := hmem_hu
        have ha_not : a ∉ m' := by
          intro ham'
          have hprod_m : (⟨u.1 / (g b₀).1, hL_le_O hu_gb0_L⟩ : O) ∈ maximalIdeal O := by
            have hsu : IsUnit (⟨s.1, hAk_le_O s.2⟩ : O) := by
              by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
            obtain ⟨ws, hws⟩ := hsu
            have hsinv : s.1⁻¹ ∈ O := by
              have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
                congr_arg Subtype.val
                  (show (⟨s.1, hAk_le_O s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
              have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
              have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
              exact h2 ▸ (ws⁻¹ : Oˣ).1.2
            have heq : (⟨u.1 / (g b₀).1, hL_le_O hu_gb0_L⟩ : O) = ⟨a.1, hAk_le_O a.2⟩ * ⟨s.1⁻¹, hsinv⟩ :=
              Subtype.ext (by change u.1 / (g b₀).1 = a.1 * s.1⁻¹; rw [hae, div_eq_mul_inv])
            rw [heq]; exact (maximalIdeal O).mul_mem_right _ ham'
          have hu_in_O : IsUnit (⟨u.1 / (g b₀).1, hL_le_O hu_gb0_L⟩ : O) := by
            exact isUnit_iff_exists_inv.mpr ⟨⟨(g b₀).1 / u.1, le_locSubalgebra B Q (hgb_div_B b₀)⟩,
              Subtype.ext (by
                change (u.1 / (g b₀).1) * ((g b₀).1 / u.1) = 1
                field_simp [hu1, hgb0_ne])⟩
          exact (IsLocalRing.mem_maximalIdeal _).mp hprod_m hu_in_O
        have hinv_eq : (g b₀).1 / u.1 = s.1 / a.1 := by
          rw [← inv_div u.1 (g b₀).1, hae, inv_div]
        exact hinv_eq ▸ ⟨s, a, ha_not, rfl⟩
      have hB_le_L : B ≤ L := by
        dsimp only [B, blowupChartSubalg]; rw [Algebra.adjoin_le_iff]
        rintro x (hxP | rfl)
        · exact hP_le_L hxP
        · have heq : v.1 / u.1 = (v.1 / (g b₀).1) * ((g b₀).1 / u.1) := by
            field_simp [hu1, hgb0_ne]
          rw [heq]; exact L.mul_mem hv_gb0_L hgb0_div_u_L
      rintro x ⟨n, d, hd_not_Q, rfl⟩
      obtain ⟨da, ds, hds, hde⟩ := hB_le_L d.2
      have hda_not : da ∉ m' := by
        intro hdam'
        have hd_mO : (⟨d.1, le_locSubalgebra B Q d.2⟩ : O) ∈ maximalIdeal O := by
          have hsu : IsUnit (⟨ds.1, hAk_le_O ds.2⟩ : O) := by
            by_contra hnu; exact hds ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
          obtain ⟨ws, hws⟩ := hsu
          have hsinv : ds.1⁻¹ ∈ O := by
            have h1 : ds.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
              congr_arg Subtype.val
                (show (⟨ds.1, hAk_le_O ds.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
            have hs0 : ds.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
            have h2 : ds.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
            exact h2 ▸ (ws⁻¹ : Oˣ).1.2
          have heq : (⟨d.1, le_locSubalgebra B Q d.2⟩ : O) = ⟨da.1, hAk_le_O da.2⟩ * ⟨ds.1⁻¹, hsinv⟩ :=
            Subtype.ext (by change d.1 = da.1 * ds.1⁻¹; rw [hde, div_eq_mul_inv])
          rw [heq]; exact (maximalIdeal O).mul_mem_right _ hdam'
        exact hd_not_Q ((@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B Q hQ_max.isPrime d).mpr
          ((IsLocalRing.mem_maximalIdeal _).mp hd_mO))
      have hd_inv_L : d.1⁻¹ ∈ L := by
        have h1 : d.1⁻¹ = ds.1 / da.1 := by rw [hde, inv_div]
        exact h1 ▸ ⟨ds, da, hda_not, rfl⟩
      rw [div_eq_mul_inv]; exact L.mul_mem (hB_le_L n.2) hd_inv_L
  refine ⟨hQ_max, ⟨@locSubalgebra C K _ _ _ ((blowupPoint S P).affineChart k₀) m' hm'_max.isPrime,
    k₀, m', hm'_max, rfl⟩, hloc_eq, ?_⟩
  change P.1 ≤ @locSubalgebra C K _ _ _ ((blowupPoint S P).affineChart k₀) m' hm'_max.isPrime
  rw [hloc_eq]
  exact fun x hx => le_locSubalgebra B Q (le_blowupChartSubalg P u v hx)

/-- Existence of the exceptional prime divisor `E` on `blowupPoint S P` with `E.1 = excDVR S P hmax`! -/
theorem exists_excDiv_of_params [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    ∃ E : (blowupPoint S P).toProjModel.PrimeDiv, E.1 = excDVR S P hmax := by
  -- Use `blowupChart_closedPt_exists` at `c = 0`: that gives a closed point `P'` of `blowupPoint S P`
  -- with `P'.1 = locSubalgebra B Q₀` where `uB ∈ Q₀`!
  -- Now `q := (Ideal.span {uB}).map (B →+* P'.1)` is a height-1 prime of `P'.1` whose localization IS `excDVR S P hmax`!
  -- Then `SurfaceBlowup7000.primeDiv_of_height_one_prime_at_closedPt` produces `E` in 5 lines!!
  obtain ⟨hQ₀, P', hP'_eq, _⟩ := blowupChart_closedPt_exists S P hmax 0
  let B := blowupChartSubalg P u v
  let uB : B := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let tB : B := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
  let Q₀ : Ideal B := Ideal.span ({uB, tB - algebraMap C B 0} : Set B)
  have : Q₀.IsMaximal := hQ₀
  have hp := blowupChart_excIdeal_prime S P hmax
  have : (Ideal.span ({uB} : Set B)).IsPrime := hp.1
  have : IsLocalRing (locSubalgebra B (Ideal.span ({uB} : Set B))) :=
    locSubalgebra_isLocalRing B (Ideal.span ({uB} : Set B))
  have : IsLocalRing (excDVR S P hmax) :=
    locSubalgebra_isLocalRing B (Ideal.span ({uB} : Set B))
  have hle_B_P' : B ≤ P'.1 := hP'_eq.symm ▸ le_locSubalgebra B Q₀
  have hle_P'_E : P'.1 ≤ excDVR S P hmax := by
    rw [hP'_eq]
    have hsub : Ideal.span ({uB} : Set B) ≤ Q₀ :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    rintro x ⟨a, s, hs, rfl⟩
    exact ⟨a, s, fun h => hs (hsub h), rfl⟩
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  let q : Ideal P'.1 := (maximalIdeal (excDVR S P hmax)).comap (Subalgebra.inclusion hle_P'_E).toRingHom
  have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
  have hq_bot : q ≠ ⊥ := fun h0 => by
    have hu_in : (⟨u.1, hle_B_P' uB.2⟩ : P'.1) ∈ q := by
      show (⟨u.1, hle_P'_E (hle_B_P' uB.2)⟩ : excDVR S P hmax) ∈ maximalIdeal (excDVR S P hmax)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B (Ideal.span ({uB} : Set B)) hp.1 uB).mp
        (Ideal.subset_span rfl)
    rw [h0, Ideal.mem_bot] at hu_in
    have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
    exact hu0 (Subtype.ext (congr_arg (fun z : P'.1 => z.1) hu_in))
  have hq_max : q ≠ maximalIdeal P'.1 := fun hmax_q => by
    have ht_mP' : (⟨tB.1, hle_B_P' tB.2⟩ : P'.1) ∈ maximalIdeal P'.1 := by
      have ht_Q₀ : tB ∈ Q₀ := by
        have : tB = tB - algebraMap C B 0 := by simp
        rw [this]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B Q₀ hQ₀.isPrime tB).mp ht_Q₀
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P'.1ˣ).1.1, hP'_eq ▸ (w⁻¹ : P'.1ˣ).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : P'.1 => z.1)
        (show (⟨tB.1, hle_B_P' tB.2⟩ : P'.1) * (w⁻¹ : P'.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    rw [← hmax_q] at ht_mP'
    have ht_in_uB : tB ∈ Ideal.span ({uB} : Set B) :=
      (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B (Ideal.span ({uB} : Set B)) hp.1 tB).mpr
        ((@IsLocalRing.mem_maximalIdeal _ _
          (locSubalgebra_isLocalRing B (Ideal.span ({uB} : Set B))) _).mp ht_mP')
    rw [← blowupChartQuotHom_ker S P hmax, RingHom.mem_ker, blowupChartQuotHom_tB S P hmax] at ht_in_uB
    exact Polynomial.X_ne_zero ht_in_uB
  obtain ⟨E, _, hE_eq⟩ := primeDiv_of_height_one_prime_at_closedPt (blowupPoint S P) P' q hq_bot hq_max
  refine ⟨E, ?_⟩
  rw [hE_eq]
  apply le_antisymm
  · rintro x ⟨a, s, hs, rfl⟩
    have hsu : IsUnit (⟨s.1, hle_P'_E s.2⟩ : excDVR S P hmax) := by
      by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨w, hw⟩ := hsu
    have hsinv : s.1⁻¹ ∈ excDVR S P hmax := by
      have h1 : s.1 * (w⁻¹ : _).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨s.1, hle_P'_E s.2⟩ : excDVR S P hmax) * (w⁻¹ : _).1 = 1 by rw [← hw]; exact Units.mul_inv w)
      have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
      have h2 : s.1⁻¹ = (w⁻¹ : _).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
      exact h2 ▸ (w⁻¹ : _).1.2
    rw [div_eq_mul_inv]; exact (excDVR S P hmax).mul_mem (hle_P'_E a.2) hsinv
  · rintro x ⟨a, s, hs, rfl⟩
    refine ⟨⟨a.1, hle_B_P' a.2⟩, ⟨s.1, hle_B_P' s.2⟩, ?_, rfl⟩
    intro hsq
    exact hs ((@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B (Ideal.span ({uB} : Set B)) hp.1 s).mpr
      ((@IsLocalRing.mem_maximalIdeal _ _
        (locSubalgebra_isLocalRing B (Ideal.span ({uB} : Set B))) _).mp hsq))

/-- The **exceptional prime divisor `excDiv S P`** of `blowupPoint S P`. -/
noncomputable def excDiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : (blowupPoint S P).toProjModel.PrimeDiv :=
  let hparams := IsSmoothLocal2D.exists_regular_params (R := P.1)
  (exists_excDiv_of_params S P hparams.choose_spec.choose_spec.2.1).choose

lemma excDiv_val_eq_excDVR [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    (excDiv S P).1 = excDVR S P hmax := by
  -- Show both DVRs give the same valuation (`dvrOrd = multAt` on all of `P.1`, hence on all of `K`)!
  let hparams := IsSmoothLocal2D.exists_regular_params (R := P.1)
  let u₀ := hparams.choose
  let v₀ := hparams.choose_spec.choose
  have hmax₀ : maximalIdeal P.1 = Ideal.span ({u₀, v₀} : Set P.1) :=
    hparams.choose_spec.choose_spec.2.1
  have hE₀ : (excDiv S P).1 = excDVR S P hmax₀ :=
    (exists_excDiv_of_params S P hmax₀).choose_spec
  rw [hE₀]
  have : IsDiscreteValuationRing (excDVR S P hmax₀) := excDVR_isDVR S P hmax₀
  have : IsFractionRing (excDVR S P hmax₀) K := excDVR_isFractionRing S P hmax₀
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
  have : IsFractionRing P.1 K := by
    obtain ⟨j, m, hm, hO⟩ := P.2
    have : IsFractionRing (S.affineChart j) K := S.affineChart_isFractionRing j
    exact hO.symm ▸ @locSubalgebra_isFractionRing C K _ _ _ (S.affineChart j) _ m hm.isPrime
  have hord_eq : ∀ z : K, dvrOrd (excDVR S P hmax₀) z = dvrOrd (excDVR S P hmax) z := fun z => by
    by_cases hz : z = 0
    · rw [hz, dvrOrd_zero, dvrOrd_zero]
    · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors P.1) z
      have hb : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
      have hb1 : b.1.1 ≠ 0 := fun h0 => hb (Subtype.ext h0)
      have hz_eq : z = a.1 / b.1.1 := eq_div_of_mul_eq hb1 hab
      have ha : a ≠ 0 := fun h0 => hz (by rw [hz_eq, show a.1 = 0 from congr_arg Subtype.val h0, zero_div])
      have ha1 : a.1 ≠ 0 := fun h0 => ha (Subtype.ext h0)
      rw [hz_eq, dvrOrd_div _ ha1 hb1, dvrOrd_div _ ha1 hb1,
        dvrOrd_excDVR_eq_multAt S P hmax₀ ha, dvrOrd_excDVR_eq_multAt S P hmax₀ hb,
        dvrOrd_excDVR_eq_multAt S P hmax ha, dvrOrd_excDVR_eq_multAt S P hmax hb]
  ext z
  by_cases hz : z = 0
  · rw [hz]; exact ⟨fun _ => (excDVR S P hmax).zero_mem, fun _ => (excDVR S P hmax₀).zero_mem⟩
  · rw [← dvrOrd_nonneg_iff (excDVR S P hmax₀) hz, ← dvrOrd_nonneg_iff (excDVR S P hmax) hz, hord_eq z]

/-- `excDiv S P` dominates `P.1`! -/
lemma excDiv_dominates_P [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    ProjModel.IsDominatedBy P.1 (excDiv S P).1 := by
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hE := excDiv_val_eq_excDVR S P hmax
  have : (Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _)).IsPrime :=
    (blowupChart_excIdeal_prime S P hmax).1
  have hle : P.1 ≤ (excDiv S P).1 := hE.symm ▸ fun x hx => le_locSubalgebra _ _ (le_blowupChartSubalg P u v hx)
  refine ⟨hle, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · have : (⟨x.1, hle x.2⟩ : (excDiv S P).1) = 0 := Subtype.ext (congr_arg (fun z : P.1 => z.1) hx0)
    rw [this]; exact Ideal.zero_mem _
  · have hpos : 0 < multAt P.1 x := (multAt_pos_iff_mem_maximalIdeal hx0).mpr hx
    have hord : 0 < dvrOrd (excDiv S P).1 x.1 := by
      have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
      have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
      have htr : ∀ (R₁ R₂ : Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
          [IsDiscreteValuationRing R₂] [IsFractionRing R₂ K], R₁ = R₂ → dvrOrd R₁ x.1 = dvrOrd R₂ x.1 := by
        intro R₁ R₂ _ _ _ _ h; subst h; rfl
      rw [htr (excDiv S P).1 (excDVR S P hmax) hE, dvrOrd_excDVR_eq_multAt S P hmax hx0]
      omega
    exact ((dvrOrd_pos_iff (excDiv S P).1 (fun h0 => hx0 (Subtype.ext h0))).mp hord).2

/-- **Exact Order along `excDiv S P`**: `ord_{E}(f) = multAt(P, f)` for every nonzero `f ∈ P.1`! -/
theorem ordVal_excDiv_eq_multAt [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {f : P.1} (hf : f ≠ 0) :
    (blowupPoint S P).ordVal (excDiv S P) f.1 = (multAt P.1 f : ℤ) := by
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hE := excDiv_val_eq_excDVR S P hmax
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
  have htr : ∀ (R₁ R₂ : Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
      [IsDiscreteValuationRing R₂] [IsFractionRing R₂ K], R₁ = R₂ → dvrOrd R₁ f.1 = dvrOrd R₂ f.1 := by
    intro R₁ R₂ _ _ _ _ h; subst h; rfl
  unfold SmoothProjSurface.ordVal
  rw [htr (excDiv S P).1 (excDVR S P hmax) hE, dvrOrd_excDVR_eq_multAt S P hmax hf]

/-- **Uniqueness of the Contracted Divisor**: Any prime divisor `C'` of `blowupPoint S P` whose
center on `S` is a closed point `Q` MUST satisfy `Q = P` and `C' = excDiv S P`! -/
theorem excDiv_unique_contracted [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (C' : (blowupPoint S P).toProjModel.PrimeDiv)
    (Q : S.toProjModel.ClosedPt) (hdom : ProjModel.IsDominatedBy Q.1 C'.1) :
    Q = P ∧ C' = excDiv S P := by
  by_cases hQP : Q = P
  · subst hQP
    refine ⟨rfl, ?_⟩
    obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := Q.1)
    obtain ⟨k, p, hp_prime, _, _, hC'_eq⟩ := C'.2
    have hk_le : (blowupPointModel S Q).affineChart k ≤ C'.1 :=
      hC'_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S Q).affineChart k) p hp_prime
    obtain ⟨_, _, _, hC'_loc⟩ := C'.eq_locSubalgebra_of_le k hk_le
    -- Helper for one symmetric branch:
    have hfinish : ∀ (u₁ v₁ : Q.1) (hmax₁ : maximalIdeal Q.1 = Ideal.span ({u₁, v₁} : Set Q.1))
        (hleB : blowupChartSubalg Q u₁ v₁ ≤ C'.1),
        let q := (maximalIdeal C'.1).comap (Subalgebra.inclusion hleB).toRingHom
        (⟨u₁.1, le_blowupChartSubalg Q u₁ v₁ u₁.2⟩ : blowupChartSubalg Q u₁ v₁) ∈ q →
        C'.1 = locSubalgebra (blowupChartSubalg Q u₁ v₁) q → C' = excDiv S Q := by
      intro u₁ v₁ hmax₁ hleB q hu1_q hC'_B
      let B := blowupChartSubalg Q u₁ v₁
      let uB : B := ⟨u₁.1, le_blowupChartSubalg Q u₁ v₁ u₁.2⟩
      have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
      have huB_le_q : Ideal.span ({uB} : Set B) ≤ q :=
        (Ideal.span_singleton_le_iff_mem q).mpr hu1_q
      have hq_eq_uB : q = Ideal.span ({uB} : Set B) := by
        by_contra hne
        -- Since `B ⧸ (uB) ≃+* Polynomial C` is a PID (every nonzero prime is maximal), `q` MUST be maximal!
        let eQ := blowupChartQuotEquiv S Q hmax₁
        let qbar : Ideal (Polynomial C) :=
          (q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B)))).map eQ.toRingHom
        have hq_map_prime : (q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B)))).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact huB_le_q)
        have hqbar_prime : qbar.IsPrime := Ideal.map_isPrime_of_equiv eQ
        have hqbar_ne_bot : qbar ≠ ⊥ := by
          intro hbot
          apply hne; apply le_antisymm _ huB_le_q
          intro x hx
          have hx0 : eQ (Ideal.Quotient.mk _ x) = 0 :=
            Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem eQ.toRingHom (Ideal.mem_map_of_mem _ hx))
          have hmk0 : Ideal.Quotient.mk (Ideal.span ({uB} : Set B)) x = 0 :=
            eQ.injective (hx0.trans (map_zero eQ).symm)
          exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
        have hqbar_max : qbar.IsMaximal := hqbar_prime.isMaximal hqbar_ne_bot
        have hq_map_max : (q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B)))).IsMaximal := by
          have h1 : qbar.map eQ.symm.toRingHom = q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B))) := by
            ext z
            rw [Ideal.mem_map_iff_of_surjective eQ.symm.toRingHom eQ.symm.surjective]
            constructor
            · rintro ⟨w, hw, rfl⟩
              rw [Ideal.mem_map_iff_of_surjective eQ.toRingHom eQ.surjective] at hw
              obtain ⟨y, hy, rfl⟩ := hw
              simpa using hy
            · intro hz
              exact ⟨eQ z, Ideal.mem_map_of_mem eQ.toRingHom hz, eQ.symm_apply_apply z⟩
          rw [← h1]
          exact Ideal.map_isMaximal_of_equiv eQ.symm (hp := hqbar_max)
        have hq_max : q.IsMaximal := by
          have hcomap : (q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B)))).comap
              (Ideal.Quotient.mk (Ideal.span ({uB} : Set B))) = q := by
            apply le_antisymm
            · intro x hx
              rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
              obtain ⟨y, hy, hyx⟩ := hx
              have hsub : x - y ∈ Ideal.span ({uB} : Set B) :=
                Ideal.Quotient.eq.mp hyx.symm
              have : x = y + (x - y) := by ring
              rw [this]; exact q.add_mem hy (huB_le_q hsub)
            · exact Ideal.le_comap_map
          rw [← hcomap]
          exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
        -- Contradiction: `C'.1 = locSubalgebra B q` is `IsSmoothLocal2D` (Krull dim 2), impossible for a DVR!
        have : q.IsMaximal := hq_max
        have hsmooth : IsSmoothLocal2D C'.1 :=
          isSmoothLocal2D_of_subalg_eq hC'_B.symm
            (isSmoothLocal2D_locSubalgebra_blowupChart S Q hmax₁ q hu1_q)
        exact not_isDVR_of_isSmoothLocal2D (R := C'.1) inferInstance
      apply Subtype.ext
      rw [hC'_B, excDiv_val_eq_excDVR S Q hmax₁, excDVR]
      exact @locSubalgebra_congr C K _ _ _ B q (Ideal.span ({uB} : Set B)) hq_prime
        (blowupChart_excIdeal_prime S Q hmax₁).1 hq_eq_uB
    rcases blowupPointModel_over_P_eq_chart_loc S Q hmax C'.1 hdom k hk_le hC'_loc with
      ⟨hleB, hu_in, hEq⟩ | ⟨hleB, hv_in, hEq⟩
    · exact hfinish u v hmax hleB hu_in hEq
    · have hmax' : maximalIdeal Q.1 = Ideal.span ({v, u} : Set Q.1) := by rwa [Set.pair_comm]
      exact hfinish v u hmax' hleB hv_in hEq
  · -- If `Q ≠ P`, `blowupSections_iso_at` gives a closed point `P'` of `blowupPoint S P` with `P'.1 = Q.1`,
    -- so `C'.1` dominates `P'.1` on `blowupPoint S P` — impossible for a prime divisor `C'` of `blowupPoint S P`!
    exfalso
    obtain ⟨P', hP'⟩ := (blowupPoint_iso_off_pt S P Q hQP).2
    have hP'_on : P'.onDiv C' := show P'.1 ≤ C'.1 from hP' ▸ hdom.1
    have hq := primeDiv_comap_height_one (blowupPoint S P) P' C' hP'_on
    apply hq.2.2.1
    apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
    intro x hx
    have hxQ : (⟨x.1, hP' ▸ x.2⟩ : Q.1) ∈ maximalIdeal Q.1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
      apply (IsLocalRing.mem_maximalIdeal _).mp hx
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : Q.1ˣ).1.1, hP'.symm ▸ (w⁻¹ : Q.1ˣ).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : Q.1 => z.1)
        (show (⟨x.1, hP' ▸ x.2⟩ : Q.1) * (w⁻¹ : Q.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    exact hdom.2 ⟨x.1, hP' ▸ x.2⟩ hxQ

/-- Every closed point `P'` lying on `excDiv S P` maps to `P`! -/
lemma mapClosedPt_eq_of_onDiv_excDiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (P' : (blowupPoint S P).toProjModel.ClosedPt)
    (h : P'.onDiv (excDiv S P)) :
    mapClosedPt (blowupPoint_dominates S P) P' = P := by
  let Q := mapClosedPt (blowupPoint_dominates S P) P'
  have hQP' : Q.1 ≤ P'.1 := mapClosedPt_le (blowupPoint_dominates S P) P'
  have hdomQP' := ProjModel.ClosedPt.isDominatedBy_of_closedPt Q P' hQP'
  have hq := primeDiv_comap_height_one (blowupPoint S P) P' (excDiv S P) h
  -- Actually `P.1 ≤ (excDiv S P).1` is dominated by `(excDiv S P).1`, and `Q.1 ≤ P'.1 ≤ (excDiv S P).1`!
  -- Wait: could `Q ≠ P`? If `Q ≠ P`, `P'.1 = Q.1`, so `Q` is on `excDiv` with `Q.1 ≤ (excDiv S P).1`!
  -- Wait: does `Q.1 ≤ (excDiv S P).1` force `Q = P`? YES! Look at `m_E ∩ Q.1`:
  -- Wait: `m_E ∩ P'.1` is height-1 in `P'.1`, NOT `m_{P'}`! That does NOT stop `Q ≠ P`... WAIT!
  -- If `Q ≠ P`, then `P'.1 = Q.1 ≤ (excDiv S P).1`, and `P.1` is dominated by `(excDiv S P).1`,
  -- AND `Q.1` is dominated by `P'.1 = Q.1`... let's check using `excDiv_dominates_P` and `center_unique_of_dominated`!
  -- Wait: `Q.1` is NOT necessarily dominated by `(excDiv S P).1` if `m_E ∩ Q.1 ≠ m_Q`!
  -- WHY can't `Q ≠ P` have `Q.1 ≤ (excDiv S P).1`?
  -- Because if `Q ≠ P`, by `ptBlowupSec_iso_off_pt` there is `b₀` such that `ptBlowupSec b / ptBlowupSec b₀ ∈ Q.1` for ALL `b`,
  -- AND wait: if `Q.1 ≤ (excDiv S P).1` then `Q.1` is a local ring of `S` contained in `excDiv S P`!
  -- On `S`, the center of `excDiv S P` is `P` (via `excDiv_dominates_P`), so `m_E ∩ A_{j₁}` for chart `j₁` of `Q`...
  -- Check! In chart `j₁ = ptChart Q`, `S.affineChart j₁ ≤ Q.1 ≤ (excDiv S P).1`!
  -- Wait: `m_E ∩ S.affineChart j₁` is a prime ideal `p₁ ≤ m_Q` of `S.affineChart j₁`!
  -- If `Q ≠ P`, then by `ptBlowupSec_iso_off_pt` (Subcase 1/2), `ptBlowupSec b₀ / S.coords j₁` is a UNIT in `Q.1`!
  -- Wait: if `j₁ = j₀`, `ptBlowupSec b₀ / S.coords j₀ ∈ maximalIdeal P.1 ≤ maximalIdeal (excDiv S P).1`,
  -- so it CANNOT be a unit in `Q.1 ≤ (excDiv S P).1`!!
  -- And if `S.coords j₀ / S.coords j₁ ∈ maximalIdeal Q.1` (Subcase 2): `S.coords j₀ / S.coords j₁` is in `m_Q`,
  -- while in `excDiv`: `S.coords j₁ / S.coords j₀ ∈ S.affineChart j₀ ≤ P.1 ≤ (excDiv S P).1`!
  -- Look at `(S.coords j₁ / S.coords j₀) * (S.coords j₀ / S.coords j₁) = 1`: BOTH factors are in `excDiv`!
  -- Even better: `S.coords j₀ / S.coords j₁ ∈ Q.1 ≤ (excDiv S P).1` AND `S.coords j₁ / S.coords j₀ ∈ P.1 ≤ (excDiv S P).1`!
  -- So `S.coords j₀ / S.coords j₁` is a UNIT in `excDiv`!
  -- Wait: `S.coords j₀ / S.coords j₁` could still be in `m_Q` while being a unit in `excDiv`?
  -- NO! Check `ptRawSec P j₁ / S.coords j₁ = 1 - c₁ * (S.coords j₀ / S.coords j₁)`!
  -- Look at `ptRawSec P j₁ / S.coords j₀ ∈ maximalIdeal P.1 ≤ maximalIdeal (excDiv S P).1`!
  -- Multiply by `S.coords j₀ / S.coords j₁ ∈ (excDiv S P).1`:
  -- `ptRawSec P j₁ / S.coords j₁ = (ptRawSec P j₁ / S.coords j₀) * (S.coords j₀ / S.coords j₁) ∈ maximalIdeal (excDiv S P).1`!!
  -- On the other hand, in Subcase 2 of `ptBlowupSec_iso_off_pt`, `ptRawSec P j₁ / S.coords j₁` is a UNIT in `Q.1 ≤ (excDiv S P).1`!
  -- CONTRADICTION!!
  by_contra hQP
  have hQ_le_E : Q.1 ≤ (excDiv S P).1 := hQP'.trans h
  have hdomPE := excDiv_dominates_P S P
  let j₀ := ptChart P
  let j₁ := ptChart Q
  have hj0_ne := S.coords_ne_zero j₀
  have hj1_ne := S.coords_ne_zero j₁
  have hleQ : S.affineChart j₁ ≤ Q.1 := ptChart_le Q
  have hratio_mem : S.coords j₀ / S.coords j₁ ∈ Q.1 := hleQ (S.ratio_mem_affineChart j₀ j₁)
  by_cases hunit : IsUnit (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1)
  · obtain ⟨w, hw⟩ := hunit
    have hinv_mem : S.coords j₁ / S.coords j₀ ∈ Q.1 := by
      have h1 : (S.coords j₀ / S.coords j₁) * (w⁻¹ : Q.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1) * (w⁻¹ : Q.1ˣ).1 = 1 by
            rw [← hw]; exact Units.mul_inv w)
      have heq : S.coords j₁ / S.coords j₀ = (w⁻¹ : Q.1ˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero hj0_ne hj1_ne); rw [h1]; field_simp [hj0_ne, hj1_ne]
      exact heq ▸ (w⁻¹ : Q.1ˣ).1.2
    have hA0_le_Q : S.affineChart j₀ ≤ Q.1 := by
      dsimp only [ProjModel.affineChart]; rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change S.coords i / S.coords j₀ ∈ Q.1
      have heq : S.coords i / S.coords j₀ = (S.coords i / S.coords j₁) * (S.coords j₁ / S.coords j₀) := by
        field_simp [hj0_ne, hj1_ne]
      rw [heq]; exact Q.1.mul_mem (hleQ (S.ratio_mem_affineChart i j₁)) hinv_mem
    obtain ⟨hmQ_max, hQ_eq⟩ := Q.eq_locSubalgebra_of_le j₀ hA0_le_Q
    set mQ := (maximalIdeal Q.1).comap (Subalgebra.inclusion hA0_le_Q).toRingHom
    have hm_ne : ptMaxIdeal P ≠ mQ := fun heq => hQP (by
      apply Subtype.ext; rw [hQ_eq, pt_eq_locSubalgebra P]
      exact @locSubalgebra_congr C K _ _ _ (S.affineChart j₀) mQ (ptMaxIdeal P)
        hmQ_max.isPrime (ptMaxIdeal_isMaximal P).isPrime heq.symm)
    have hnot_le : ¬ ptMaxIdeal P ≤ mQ := fun hle =>
      hm_ne ((ptMaxIdeal_isMaximal P).eq_of_le hmQ_max.ne_top hle)
    rw [← span_ptRawSec_eq_ptMaxIdeal P, Ideal.span_le, Set.range_subset_iff] at hnot_le
    push Not at hnot_le
    obtain ⟨i₀, hi₀_not⟩ := hnot_le
    have hu_Q : IsUnit (⟨ptRawSec P i₀ / S.coords j₀, hA0_le_Q (ptRawSec_div_mem_chart P i₀)⟩ : Q.1) := by
      by_contra hnu; exact hi₀_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hu_E : IsUnit (⟨ptRawSec P i₀ / S.coords j₀, hQ_le_E (hA0_le_Q (ptRawSec_div_mem_chart P i₀))⟩ :
        (excDiv S P).1) := hu_Q.map (Subalgebra.inclusion hQ_le_E).toRingHom
    have hmP : (⟨ptRawSec P i₀ / S.coords j₀, ptChart_le P (ptRawSec_div_mem_chart P i₀)⟩ : P.1) ∈
        maximalIdeal P.1 := by
      have hm := ptRawSec_div_mem_ptMaxIdeal P i₀
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
      apply (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime _).mp hm
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P.1ˣ).1.1, (pt_eq_locSubalgebra P) ▸ (w⁻¹ : P.1ˣ).1.2⟩,
        Subtype.ext ?_⟩
      exact congr_arg (fun z : P.1 => z.1)
        (show (⟨ptRawSec P i₀ / S.coords j₀, ptChart_le P (ptRawSec_div_mem_chart P i₀)⟩ : P.1) *
          (w⁻¹ : P.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    exact (IsLocalRing.mem_maximalIdeal _).mp (hdomPE.2 _ hmP) hu_E
  · have hmQ : (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1) ∈ maximalIdeal Q.1 :=
      (IsLocalRing.mem_maximalIdeal _).mpr hunit
    set c₁ : C := P.ev ⟨S.coords j₁ / S.coords j₀, ptChart_le P (S.ratio_mem_affineChart j₁ j₀)⟩
    have hmem_div : ptRawSec P j₁ / S.coords j₁ ∈ Q.1 := by
      have heq : ptRawSec P j₁ / S.coords j₁ =
          1 - algebraMap C K c₁ * (S.coords j₀ / S.coords j₁) := by
        unfold ptRawSec; field_simp [hj1_ne]; ring
      rw [heq]; exact Q.1.sub_mem Q.1.one_mem (Q.1.mul_mem (Q.1.algebraMap_mem _) hratio_mem)
    have hu_Q : IsUnit (⟨ptRawSec P j₁ / S.coords j₁, hmem_div⟩ : Q.1) := by
      by_contra hnu
      have h1_mem : (1 : Q.1) ∈ maximalIdeal Q.1 := by
        have hEq : (1 : Q.1) = ⟨ptRawSec P j₁ / S.coords j₁, hmem_div⟩ +
            algebraMap C Q.1 c₁ * ⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ := Subtype.ext (by
          change (1 : K) = ptRawSec P j₁ / S.coords j₁ + algebraMap C K c₁ * (S.coords j₀ / S.coords j₁)
          unfold ptRawSec; field_simp [hj1_ne]; ring)
        rw [hEq]
        exact (maximalIdeal Q.1).add_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
          ((maximalIdeal Q.1).mul_mem_left _ hmQ)
      exact (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    have hu_E : IsUnit (⟨ptRawSec P j₁ / S.coords j₁, hQ_le_E hmem_div⟩ : (excDiv S P).1) :=
      hu_Q.map (Subalgebra.inclusion hQ_le_E).toRingHom
    have hmP : (⟨ptRawSec P j₁ / S.coords j₀, ptChart_le P (ptRawSec_div_mem_chart P j₁)⟩ : P.1) ∈
        maximalIdeal P.1 := by
      have hm := ptRawSec_div_mem_ptMaxIdeal P j₁
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
      apply (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime _).mp hm
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P.1ˣ).1.1, (pt_eq_locSubalgebra P) ▸ (w⁻¹ : P.1ˣ).1.2⟩,
        Subtype.ext ?_⟩
      exact congr_arg (fun z : P.1 => z.1)
        (show (⟨ptRawSec P j₁ / S.coords j₀, ptChart_le P (ptRawSec_div_mem_chart P j₁)⟩ : P.1) *
          (w⁻¹ : P.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    have hmE_prod : (⟨ptRawSec P j₁ / S.coords j₁, hQ_le_E hmem_div⟩ : (excDiv S P).1) ∈
        maximalIdeal (excDiv S P).1 := by
      have hEq : (⟨ptRawSec P j₁ / S.coords j₁, hQ_le_E hmem_div⟩ : (excDiv S P).1) =
          ⟨ptRawSec P j₁ / S.coords j₀, hdomPE.1 (ptChart_le P (ptRawSec_div_mem_chart P j₁))⟩ *
          ⟨S.coords j₀ / S.coords j₁, hQ_le_E hratio_mem⟩ := Subtype.ext (by
        change ptRawSec P j₁ / S.coords j₁ = (ptRawSec P j₁ / S.coords j₀) * (S.coords j₀ / S.coords j₁)
        field_simp [hj0_ne, hj1_ne])
      rw [hEq]
      exact (maximalIdeal (excDiv S P).1).mul_mem_right _ (hdomPE.2 _ hmP)
    exact (IsLocalRing.mem_maximalIdeal _).mp hmE_prod hu_E

/-- **Exact Prime Pullback Formula for Point Blowups**:
`π^*(D) = strictTransform(D) + multAt(P, localEq(S, P, D)) • excDiv(S, P)`! -/
theorem blowupPoint_pullback_prime [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D : S.toProjModel.PrimeDiv) :
    pullbackDiv (blowupPoint S P) S (Finsupp.single D 1) =
      Finsupp.single (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D) 1 +
      (multAt P.1 (localEq S P D) : ℤ) • Finsupp.single (excDiv S P) 1 := by
  let S' := blowupPoint S P
  let Ds := strictTransform S' S (blowupPoint_dominates S P) D
  let E := excDiv S P
  have hDs_ne_E : Ds ≠ E := fun hEq => by
    have hD_eq : D.1 = E.1 := (strictTransform_val S' S (blowupPoint_dominates S P) D).symm.trans
      (congr_arg Subtype.val hEq)
    have hdomPE := excDiv_dominates_P S P
    have hP_on : P.onDiv D := show P.1 ≤ D.1 from hD_eq.symm ▸ hdomPE.1
    have hq := primeDiv_comap_height_one S P D hP_on
    apply hq.2.2.1
    apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
    intro x hx
    have hxE := hdomPE.2 x hx
    show (⟨x.1, hP_on x.2⟩ : D.1) ∈ maximalIdeal D.1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
    apply (IsLocalRing.mem_maximalIdeal _).mp hxE
    obtain ⟨w, hw⟩ := hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : D.1ˣ).1.1, hD_eq ▸ (w⁻¹ : D.1ˣ).1.2⟩, Subtype.ext ?_⟩
    have h1 : x.1 * (w⁻¹ : D.1ˣ).1.1 = 1 :=
      congr_arg (fun z : D.1 => z.1)
        (show (⟨x.1, hP_on x.2⟩ : D.1) * (w⁻¹ : D.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    exact h1
  ext C'
  rw [pullbackDiv_single, one_smul, pullbackPrime_apply, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul]
  by_cases hCDs : C' = Ds
  · subst hCDs
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hDs_ne_E, mul_zero, add_zero]
    unfold pullbackPrimeCoeff
    rw [dite_eq_left_of_eq_true (eq_true (strictTransform_val S' S (blowupPoint_dominates S P) D))]
  · by_cases hCE : C' = E
    · subst hCE
      rw [Finsupp.single_eq_of_ne hDs_ne_E.symm, Finsupp.single_eq_same, zero_add, mul_one]
      rw [pullbackPrimeCoeff_eq_ordVal_of_center S' S D E P (excDiv_dominates_P S P)]
      exact ordVal_excDiv_eq_multAt S P (localEq_ne_zero S P D)
    · rw [Finsupp.single_eq_of_ne hCDs, Finsupp.single_eq_of_ne hCE, mul_zero, add_zero]
      have hne_val : C'.1 ≠ D.1 := fun h =>
        hCDs (Subtype.ext (h.trans (strictTransform_val S' S (blowupPoint_dominates S P) D).symm))
      unfold pullbackPrimeCoeff
      rw [dite_eq_right_of_eq_false (eq_false hne_val)]
      split_ifs with hP_ex
      · exfalso
        exact hCE (excDiv_unique_contracted S P C' hP_ex.choose hP_ex.choose_spec).2
      · rfl

/-! #### Transverse Crossing of a Regular-Parameter Divisor `D_u` with `excDiv S P` (for `E · E = -1`) -/

/-- **Transverse Crossing Theorem**: Given regular parameters `u, v` at `P` and the prime divisor
`D_u` defined locally by `(u)` (`P.onDiv D_u`, `m_{D_u} ∩ P.1 = Ideal.span {u}`):
1. `multAt P.1 (localEq S P D_u) = 1`;
2. On `blowupPoint S P`, `Ds_u` and `E = excDiv S P` intersect at a UNIQUE closed point `P₀`;
3. At `P₀`, `Ideal.span {localEq (blowupPoint S P) P₀ Ds_u, localEq (blowupPoint S P) P₀ E} = maximalIdeal P₀.1`! -/
theorem strictTransform_param_meets_excDiv_unique [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (D_u : S.toProjModel.PrimeDiv) (hPu : P.onDiv D_u)
    (hDu_eq : (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom = Ideal.span ({u} : Set P.1)) :
    let S' := blowupPoint S P
    let Ds_u := strictTransform S' S (blowupPoint_dominates S P) D_u
    let E := excDiv S P
    multAt P.1 (localEq S P D_u) = 1 ∧
    ∃ P₀ : S'.toProjModel.ClosedPt,
      (∀ P' : S'.toProjModel.ClosedPt, (P'.onDiv Ds_u ∧ P'.onDiv E) ↔ P' = P₀) ∧
      Ideal.span ({localEq S' P₀ Ds_u, localEq S' P₀ E} : Set P₀.1) = maximalIdeal P₀.1 := by
  have ⟨hu0, hu_prime, hv_not_u, _, _⟩ :=
    IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rwa [Set.pair_comm]
  have ⟨hv0, _, _, _, _⟩ :=
    IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := v) (v := u) hmax'
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  have hv1 : v.1 ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  let S' := blowupPoint S P
  let Ds_u := strictTransform S' S (blowupPoint_dominates S P) D_u
  let E := excDiv S P
  have hDs_val : Ds_u.1 = D_u.1 := strictTransform_val S' S (blowupPoint_dominates S P) D_u
  -- Step 1: `localEq S P D_u` is associated to `u` in `P.1`, hence `multAt P.1 (localEq S P D_u) = 1`!
  have hmult_u : multAt P.1 u = 1 := by
    have hu_m : u ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hge : 1 ≤ multAt P.1 u := (le_multAt_iff hu0 1).mpr (by rwa [pow_one])
    have hnot2 : u ∉ maximalIdeal P.1 ^ 2 := by
      intro hu2
      have h1 : (∑ k : Fin 2, (if k.1 = 0 then (1 : P.1) else 0) * u ^ (1 - k.1) * v ^ k.1) ∈
          maximalIdeal P.1 ^ 2 := by simpa [Fin.sum_univ_two] using hu2
      have h1_m := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ h1 ⟨0, by omega⟩
      simp only [↓reduceIte] at h1_m
      exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
    have hlt : ¬ 2 ≤ multAt P.1 u := fun h => hnot2 ((le_multAt_iff hu0 2).mp h)
    omega
  have hspan_eq : Ideal.span ({localEq S P D_u} : Set P.1) = Ideal.span ({u} : Set P.1) :=
    (localEq_span_of_onDiv S P D_u hPu).symm.trans hDu_eq
  obtain ⟨w_assoc, hw_assoc⟩ := dvd_dvd_iff_associated.mp
    ⟨Ideal.mem_span_singleton.mp (hspan_eq.symm ▸ Ideal.subset_span rfl),
     Ideal.mem_span_singleton.mp (hspan_eq ▸ Ideal.subset_span rfl)⟩
  have hmult_loc : multAt P.1 (localEq S P D_u) = 1 := by
    have hmul := multAt_mul S P (localEq_ne_zero S P D_u) w_assoc.ne_zero
    rw [hw_assoc, hmult_u, (multAt_eq_zero_iff_isUnit w_assoc.ne_zero).mpr w_assoc.isUnit, add_zero] at hmul
    exact hmul.symm
  -- Step 2: Construct `P₀` from `blowupChart_closedPt_exists` on `B_{v, u}` at `c = 0`!
  obtain ⟨hQ₀, P₀, hP₀_eq, hP_le_P₀⟩ := blowupChart_closedPt_exists S P hmax' 0
  let B' := blowupChartSubalg P v u
  let vB' : B' := ⟨v.1, le_blowupChartSubalg P v u v.2⟩
  let tB' : B' := ⟨u.1 / v.1, div_mem_blowupChartSubalg P v u⟩
  let Q₀ : Ideal B' := Ideal.span ({vB', tB' - algebraMap C B' 0} : Set B')
  have : Q₀.IsMaximal := hQ₀
  have hB'_le_P₀ : B' ≤ P₀.1 := hP₀_eq.symm ▸ le_locSubalgebra B' Q₀
  -- Compute `ord_{D_u}(u) = 1` and `ord_{D_u}(v) = 0`:
  have hord_Du_u : S.ordVal D_u u.1 = 1 := by
    have h1 : u.1 = (localEq S P D_u).1 * (w_assoc : P.1).1 := congr_arg Subtype.val hw_assoc.symm
    have hw_unit_Du : IsUnit (⟨(w_assoc : P.1).1, hPu (w_assoc : P.1).2⟩ : D_u.1) :=
      w_assoc.isUnit.map (Subalgebra.inclusion hPu).toRingHom
    have hord_w : dvrOrd D_u.1 (w_assoc : P.1).1 = 0 :=
      (dvrOrd_eq_zero_iff_unit D_u.1 (fun h0 => w_assoc.ne_zero (Subtype.ext h0))).mpr
        ⟨hPu (w_assoc : P.1).2, hw_unit_Du⟩
    unfold SmoothProjSurface.ordVal
    rw [h1, dvrOrd_mul D_u.1 (localEq_val_ne_zero S P D_u) (fun h0 => w_assoc.ne_zero (Subtype.ext h0)),
      hord_w, add_zero]
    exact ordVal_localEq_self S P D_u hPu
  have hv_unit_Du : IsUnit (⟨v.1, hPu v.2⟩ : D_u.1) := by
    by_contra hnu
    have hvm : v ∈ (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    rw [hDu_eq] at hvm
    exact hv_not_u hvm
  have hord_Du_v : S.ordVal D_u v.1 = 0 :=
    (dvrOrd_eq_zero_iff_unit D_u.1 hv1).mpr ⟨hPu v.2, hv_unit_Du⟩
  have hord_Dsu_u : S'.ordVal Ds_u u.1 = 1 := by
    have htr : ∀ (R₁ R₂ : Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
        [IsDiscreteValuationRing R₂] [IsFractionRing R₂ K], R₁ = R₂ → dvrOrd R₁ u.1 = dvrOrd R₂ u.1 := by
      intro R₁ R₂ _ _ _ _ h; subst h; rfl
    exact (htr Ds_u.1 D_u.1 hDs_val).trans hord_Du_u
  have hord_Dsu_v : S'.ordVal Ds_u v.1 = 0 := by
    have htr : ∀ (R₁ R₂ : Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
        [IsDiscreteValuationRing R₂] [IsFractionRing R₂ K], R₁ = R₂ → dvrOrd R₁ v.1 = dvrOrd R₂ v.1 := by
      intro R₁ R₂ _ _ _ _ h; subst h; rfl
    exact (htr Ds_u.1 D_u.1 hDs_val).trans hord_Du_v
  have hord_Dsu_t' : S'.ordVal Ds_u (u.1 / v.1) = 1 := by
    unfold SmoothProjSurface.ordVal at hord_Dsu_u hord_Dsu_v ⊢
    rw [dvrOrd_div Ds_u.1 hu1 hv1, hord_Dsu_u, hord_Dsu_v, sub_zero]
  have hord_E_v : S'.ordVal E v.1 = 1 := by
    rw [ordVal_excDiv_eq_multAt S P hv0]
    have hv_m : v ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hge : 1 ≤ multAt P.1 v := (le_multAt_iff hv0 1).mpr (by rwa [pow_one])
    have hnot2 : v ∉ maximalIdeal P.1 ^ 2 := by
      intro hv2
      have h1 : (∑ k : Fin 2, (if k.1 = 1 then (1 : P.1) else 0) * u ^ (1 - k.1) * v ^ k.1) ∈
          maximalIdeal P.1 ^ 2 := by simpa [Fin.sum_univ_two] using hv2
      have h1_m := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ h1 ⟨1, by omega⟩
      simp only [↓reduceIte] at h1_m
      exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
    have hlt : ¬ 2 ≤ multAt P.1 v := fun h => hnot2 ((le_multAt_iff hv0 2).mp h)
    omega
  -- Check `P₀.onDiv Ds_u` and `P₀.onDiv E`:
  have hP₀_E : P₀.onDiv E := by
    change P₀.1 ≤ E.1
    rw [hP₀_eq, excDiv_val_eq_excDVR S P hmax', excDVR]
    have hsub : Ideal.span ({vB'} : Set B') ≤ Q₀ :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs (hsub h), rfl⟩
  have hP₀_Dsu : P₀.onDiv Ds_u := by
    -- `B' ≤ Ds_u.1` (since `P.1 ≤ D_u.1 = Ds_u.1` and `u/v ∈ Ds_u.1`), and `m_{Ds_u} ∩ B' ≤ Q₀`!
    have hB'_le_Dsu : B' ≤ Ds_u.1 := by
      dsimp only [B', blowupChartSubalg]; rw [Algebra.adjoin_le_iff]
      rintro x (hxP | rfl)
      · exact hDs_val.symm ▸ hPu hxP
      · exact (dvrOrd_nonneg_iff Ds_u.1 (div_ne_zero hu1 hv1)).mp (by
          unfold SmoothProjSurface.ordVal at hord_Dsu_t'; omega)
    have hcomap_le_Q₀ : (maximalIdeal Ds_u.1).comap (Subalgebra.inclusion hB'_le_Dsu).toRingHom ≤ Q₀ := by
      -- Every `x ∈ B' \ Q₀` has `ev_0 x ≠ 0`, i.e., `x = unit_P + vB' * y₁ + tB' * y₂`?
      -- Even cleaner: write `x = blowupChartPolyHom P v u F`! If `x ∉ Q₀`, then `(F.coeff 0) ∉ maximalIdeal P.1`!
      -- Since `F.coeff 0 ∈ P.1 \ maximalIdeal P.1` is a UNIT in `P.1 ≤ Ds_u.1`, while every higher term
      -- `(F.coeff k) * (u/v)^k` (`k ≥ 1`) has `ord_{Ds_u} ≥ 1`, `x` is a unit in `Ds_u.1`!
      intro x hx
      by_contra hx_not_Q₀
      obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P v u x
      have hc0_not_m : F.coeff 0 ∉ maximalIdeal P.1 := by
        intro hc0_m
        apply hx_not_Q₀
        change Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P v u)).toRingHom tB' F ∈ Q₀
        rw [Polynomial.eval₂_eq_sum_range]
        refine Q₀.sum_mem fun k _ => ?_
        cases k with
        | zero =>
          rw [pow_zero, mul_one]
          have hcm : F.coeff 0 ∈ Ideal.span ({v, u} : Set P.1) := hmax' ▸ hc0_m
          rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hcm
          obtain ⟨a₁, ha₁, a₂, ha₂, hsum⟩ := hcm
          rw [Ideal.mem_span_singleton] at ha₁ ha₂
          obtain ⟨r₁, rfl⟩ := ha₁; obtain ⟨r₂, rfl⟩ := ha₂
          have hEq : (Subalgebra.inclusion (le_blowupChartSubalg P v u)).toRingHom (F.coeff 0) =
              vB' * (⟨r₁.1, le_blowupChartSubalg P v u r₁.2⟩ +
                ⟨r₂.1, le_blowupChartSubalg P v u r₂.2⟩ * tB') := Subtype.ext (by
            have h1 : (F.coeff 0).1 = v.1 * r₁.1 + u.1 * r₂.1 := congr_arg Subtype.val hsum.symm
            change (F.coeff 0).1 = v.1 * (r₁.1 + r₂.1 * (u.1 / v.1))
            rw [h1]; field_simp [hv1])
          rw [hEq]
          exact Q₀.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))
        | succ k =>
          rw [pow_succ]
          have ht_Q₀ : tB' ∈ Q₀ := by
            have : tB' = tB' - algebraMap C B' 0 := by simp
            rw [this]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
          exact Q₀.mul_mem_left _ (Q₀.mul_mem_left _ ht_Q₀)
      -- Now `F.coeff 0` is a unit in `P.1 ≤ Ds_u.1`, while `∑_{k ≥ 1} (F.coeff k) * (u/v)^k ∈ maximalIdeal Ds_u.1`!
      have hc0_unit_P : IsUnit (F.coeff 0) := by
        by_contra hnu; exact hc0_not_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      have hc0_unit_D : IsUnit (⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ : Ds_u.1) :=
        hc0_unit_P.map (Subalgebra.inclusion (show P.1 ≤ Ds_u.1 from hDs_val.symm ▸ hPu)).toRingHom
      have ht_mD : (⟨tB'.1, hB'_le_Dsu tB'.2⟩ : Ds_u.1) ∈ maximalIdeal Ds_u.1 :=
        ((dvrOrd_pos_iff Ds_u.1 (div_ne_zero hu1 hv1)).mp (by unfold SmoothProjSurface.ordVal at hord_Dsu_t'; omega)).2
      have htail_mD : (⟨(blowupChartPolyHom P v u F).1, hB'_le_Dsu (blowupChartPolyHom P v u F).2⟩ : Ds_u.1) -
          ⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ ∈ maximalIdeal Ds_u.1 := by
        have hF_split : F = Polynomial.C (F.coeff 0) + Polynomial.X * F.divX := by
          rw [mul_comm, add_comm, Polynomial.divX_mul_X_add]
        have hEq : (⟨(blowupChartPolyHom P v u F).1, hB'_le_Dsu (blowupChartPolyHom P v u F).2⟩ : Ds_u.1) -
            ⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ =
            ⟨tB'.1, hB'_le_Dsu tB'.2⟩ *
              ⟨(blowupChartPolyHom P v u F.divX).1, hB'_le_Dsu (blowupChartPolyHom P v u F.divX).2⟩ :=
          Subtype.ext (by
            have h1 := congr_arg (fun p => (blowupChartPolyHom P v u p).1) hF_split
            simp only [map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul] at h1
            have hC0 : (blowupChartPolyHom P v u (Polynomial.C (F.coeff 0))).1 = (F.coeff 0).1 := by
              simp [blowupChartPolyHom]
            have hX0 : (blowupChartPolyHom P v u Polynomial.X).1 = tB'.1 := by
              simp [blowupChartPolyHom, tB']
            rw [hC0, hX0] at h1
            change (blowupChartPolyHom P v u F).1 - (F.coeff 0).1 =
              tB'.1 * (blowupChartPolyHom P v u F.divX).1
            rw [h1]; ring)
        rw [hEq]; exact (maximalIdeal Ds_u.1).mul_mem_right _ ht_mD
      have hc0_mD : (⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ : Ds_u.1) ∈
          maximalIdeal Ds_u.1 := by
        have hEq : (⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ : Ds_u.1) =
            ⟨(blowupChartPolyHom P v u F).1, hB'_le_Dsu (blowupChartPolyHom P v u F).2⟩ -
            (⟨(blowupChartPolyHom P v u F).1, hB'_le_Dsu (blowupChartPolyHom P v u F).2⟩ -
              ⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩) := by ring
        rw [hEq]; exact (maximalIdeal Ds_u.1).sub_mem hx htail_mD
      exact (IsLocalRing.mem_maximalIdeal _).mp hc0_mD hc0_unit_D
    change P₀.1 ≤ Ds_u.1
    rw [hP₀_eq]
    rintro x ⟨a, s, hs, rfl⟩
    have hsu : IsUnit (⟨s.1, hB'_le_Dsu s.2⟩ : Ds_u.1) := by
      by_contra hnu; exact hs (hcomap_le_Q₀ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    obtain ⟨w, hw⟩ := hsu
    have hsinv : s.1⁻¹ ∈ Ds_u.1 := by
      have h1 : s.1 * (w⁻¹ : Ds_u.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨s.1, hB'_le_Dsu s.2⟩ : Ds_u.1) * (w⁻¹ : Ds_u.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
      have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
      have h2 : s.1⁻¹ = (w⁻¹ : Ds_u.1ˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
      exact h2 ▸ (w⁻¹ : Ds_u.1ˣ).1.2
    rw [div_eq_mul_inv]; exact Ds_u.1.mul_mem (hB'_le_Dsu a.2) hsinv
  -- Step 3: Prove uniqueness (`P' ∈ Ds_u ∩ E → P' = P₀`) AND transverse generation at `P₀`!
  refine ⟨hmult_loc, P₀, fun P' => ⟨?_, fun hEq => hEq ▸ ⟨hP₀_Dsu, hP₀_E⟩⟩, ?_⟩
  · rintro ⟨hP'D, hP'E⟩
    have hmapP : mapClosedPt (blowupPoint_dominates S P) P' = P :=
      mapClosedPt_eq_of_onDiv_excDiv S P P' hP'E
    have hP_le_P' : P.1 ≤ P'.1 := by
      have h := mapClosedPt_le (blowupPoint_dominates S P) P'
      rwa [congr_arg Subtype.val hmapP] at h
    have hdomPP' : ProjModel.IsDominatedBy P.1 P'.1 :=
      ProjModel.ClosedPt.isDominatedBy_of_closedPt P P' hP_le_P'
    obtain ⟨k, m', hm', hO'⟩ := P'.2
    have hk_le : (blowupPointModel S P).affineChart k ≤ P'.1 :=
      hO'.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
    obtain ⟨_, hP'_loc⟩ := P'.eq_locSubalgebra_of_le k hk_le
    rcases blowupPointModel_over_P_eq_chart_loc S P hmax P'.1 hdomPP' k hk_le hP'_loc with
      ⟨hleB, hu_in, hEq⟩ | ⟨hleB, hv_in, hEq⟩
    · -- Impossible in `B_{u, v}`: `u` vanishes on BOTH `Ds_u` and `E` (`Ds_u ≠ E`), so `u ∈ maximalIdeal P'.1 ^ 2`,
      -- contradicting `multAt P'.1 u = 1` (as `uB` is a regular parameter of `B_{u, v}` at `q`)!
      exfalso
      have hDs_ne_E : Ds_u ≠ E := fun hDE => by
        have := ordVal_excDiv_eq_multAt S P hv0
        have h1 := hord_Dsu_v
        rw [hDE, hord_E_v] at h1; omega
      have hord_u_Ds : S'.ordVal Ds_u u.1 = 1 := hord_Dsu_u
      have hord_u_E : S'.ordVal E u.1 = 1 := by rw [ordVal_excDiv_eq_multAt S P hu0, hmult_u]; rfl
      -- In `P'.1`, `u = unit * ∏_{D} localEq(D)^{ord_D(u)}`, so both `localEq(Ds_u)` and `localEq(E)` divide `u`!
      have huP' : (⟨u.1, hP_le_P' u.2⟩ : P'.1) ∈ maximalIdeal P'.1 ^ 2 := by
        obtain ⟨w, hw⟩ := eq_unit_mul_prod_localEq S' P' (f := ⟨u.1, hP_le_P' u.2⟩)
          (fun h0 => hu1 (congr_arg Subtype.val h0))
        let supp := ((S'.principalDiv_finite_support hu1).toFinset).filter fun D => P'.onDiv D
        have hDs_supp : Ds_u ∈ supp := Finset.mem_filter.mpr
          ⟨(S'.principalDiv_finite_support hu1).mem_toFinset.mpr
            (show S'.ordVal Ds_u u.1 ≠ 0 by rw [hord_u_Ds]; omega), hP'D⟩
        have hE_supp : E ∈ supp := Finset.mem_filter.mpr
          ⟨(S'.principalDiv_finite_support hu1).mem_toFinset.mpr
            (show S'.ordVal E u.1 ≠ 0 by rw [hord_u_E]; omega), hP'E⟩
        have hsub : ({Ds_u, E} : Finset _) ⊆ supp := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hprod_split := Finset.prod_sdiff hsub (f := fun D => localEq S' P' D ^ (S'.ordVal D u.1).toNat)
        have hpair : ∏ D ∈ ({Ds_u, E} : Finset _), localEq S' P' D ^ (S'.ordVal D u.1).toNat =
            localEq S' P' Ds_u * localEq S' P' E := by
          rw [Finset.prod_pair hDs_ne_E, hord_u_Ds, hord_u_E]; simp
        have hloc_Ds_m : localEq S' P' Ds_u ∈ maximalIdeal P'.1 := by
          have hq := primeDiv_comap_height_one S' P' Ds_u hP'D
          exact IsLocalRing.le_maximalIdeal hq.1.ne_top
            ((localEq_span_of_onDiv S' P' Ds_u hP'D).symm ▸ Ideal.subset_span rfl)
        have hloc_E_m : localEq S' P' E ∈ maximalIdeal P'.1 := by
          have hq := primeDiv_comap_height_one S' P' E hP'E
          exact IsLocalRing.le_maximalIdeal hq.1.ne_top
            ((localEq_span_of_onDiv S' P' E hP'E).symm ▸ Ideal.subset_span rfl)
        rw [hw, ← hprod_split, hpair, sq]
        exact (maximalIdeal P'.1 * maximalIdeal P'.1).mul_mem_left _
          ((maximalIdeal P'.1 * maximalIdeal P'.1).mul_mem_left _ (Ideal.mul_mem_mul hloc_Ds_m hloc_E_m))
      -- Contradict `u ∈ maximalIdeal P'.1 ^ 2` by passing to the quotient `P'.1 ⧸ (u)` or directly via `blowupChartQuotHom`!
      -- In `B := blowupChartSubalg P u v` at `q := m_{P'} ∩ B`: `uB ∈ q`, and `B ⧸ (uB) ≃+* Polynomial C`.
      -- Since `q` is maximal (`B/q ≃ C`), `q = (uB, tB - c)` for some `c : C`!
      -- Then `q^2 = (uB^2, uB(tB-c), (tB-c)^2)`, and `u ∈ maximalIdeal P'.1 ^ 2` implies `s * uB ∈ q^2` for some `s ∉ q`!
      -- Apply `blowupChartQuotHom`: `0 = ev(s) * 0`, wait — `s * uB = a * uB^2 + b * uB * (tB-c) + d * (tB-c)^2`,
      -- apply `blowupChartQuotHom`: `0 = quot(d) * (X - c)^2`, so `quot(d) = 0`, so `d = uB * d'`,
      -- divide by `uB ≠ 0`: `s = a * uB + b * (tB-c) + d' * (tB-c)^2 ∈ q`, CONTRADICTION!!
      let B := blowupChartSubalg P u v
      let uB : B := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
      let tB : B := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
      set q := (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom
      have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
      -- `ev_q : B →+* C` with kernel `q`:
      let ev_q : B →ₐ[C] C := P'.ev.comp (Subalgebra.inclusion hleB)
      set c : C := ev_q tB
      have hq_eq : q = Ideal.span ({uB, tB - algebraMap C B c} : Set B) := by
        apply le_antisymm
        · intro x hx
          have hx0 : ev_q x = 0 := (ProjModel.ClosedPt.ev_eq_zero_iff P' ⟨x.1, hleB x.2⟩).mpr hx
          -- Since `ev_q` factors through `blowupChartQuotHom` (as `uB ∈ ker ev_q = q`), `(blowupChartQuotHom x).eval c = 0`!
          have hev_eq : ∀ b : B, ev_q b = (blowupChartQuotHom S P hmax b).eval c := fun b => by
            obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P u v b
            rw [blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.eval_map]
            change ev_q (Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom tB F) = _
            rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, map_pow]
            have hck : ev_q ⟨(F.coeff k).1, le_blowupChartSubalg P u v (F.coeff k).2⟩ = P.ev (F.coeff k) := by
              have hsub : F.coeff k - algebraMap C P.1 (P.ev (F.coeff k)) ∈ maximalIdeal P.1 := by
                refine (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp ?_
                simp [map_sub, P.ev.commutes]
              have hsub_P' := hdomPP'.2 _ hsub
              have h0 := (ProjModel.ClosedPt.ev_eq_zero_iff P' _).mpr hsub_P'
              have hsub_eq : (⟨(F.coeff k - algebraMap C P.1 (P.ev (F.coeff k))).1,
                  hP_le_P' (F.coeff k - algebraMap C P.1 (P.ev (F.coeff k))).2⟩ : P'.1) =
                  ⟨(F.coeff k).1, hP_le_P' (F.coeff k).2⟩ - algebraMap C P'.1 (P.ev (F.coeff k)) :=
                Subtype.ext rfl
              rw [hsub_eq, map_sub] at h0
              have h1 : P'.ev ⟨(F.coeff k).1, hP_le_P' (F.coeff k).2⟩ - P.ev (F.coeff k) = 0 := by
                simpa [P'.ev.commutes] using h0
              exact sub_eq_zero.mp h1
            exact congr_arg₂ (· * ·) hck rfl
          have hroot : (blowupChartQuotHom S P hmax x).eval c = 0 := (hev_eq x).symm.trans hx0
          obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
          obtain ⟨y, hy⟩ := blowupChartQuotHom_surjective S P hmax r
          have hdiff : x - (tB - algebraMap C B c) * y ∈ RingHom.ker (blowupChartQuotHom S P hmax) := by
            rw [RingHom.mem_ker, map_sub, map_mul, map_sub, blowupChartQuotHom_tB S P hmax, hy]
            have hC : blowupChartQuotHom S P hmax (algebraMap C B c) = Polynomial.C c := by
              have h1 : algebraMap C B c =
                  ⟨(algebraMap C P.1 c).1, le_blowupChartSubalg P u v (algebraMap C P.1 c).2⟩ :=
                Subtype.ext rfl
              rw [h1, blowupChartQuotHom_of_mem_P S P hmax]; simp [P.ev.commutes]
            rw [hC, ← hr, sub_self]
          rw [blowupChartQuotHom_ker S P hmax] at hdiff
          have h1 : x = (x - (tB - algebraMap C B c) * y) + (tB - algebraMap C B c) * y := by ring
          rw [h1]
          exact Ideal.add_mem _ (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff)
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
          refine ⟨hu_in, (ProjModel.ClosedPt.ev_eq_zero_iff P' _).mp ?_⟩
          show ev_q (tB - algebraMap C B c) = 0
          rw [map_sub]; simp [ev_q.commutes, c]
      -- In `P'.1 = locSubalgebra B q`, `maximalIdeal P'.1 = q.map (B →+* P'.1) = Ideal.span {uB, tB - c}`!
      have hmaxP'_eq : maximalIdeal P'.1 =
          Ideal.span ({(⟨uB.1, hleB uB.2⟩ : P'.1),
            ⟨(tB - algebraMap C B c).1, hleB (tB - algebraMap C B c).2⟩} : Set P'.1) := by
        apply le_antisymm
        · intro x hx
          have hx_loc : x.1 ∈ locSubalgebra B q := hEq ▸ x.2
          obtain ⟨a, s, hs, hxe⟩ := hx_loc
          have ha_q : a ∈ q := by
            by_contra hanot
            have hxu : IsUnit x := by
              have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
              have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
              refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, hEq.symm ▸ ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
              change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
            exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
          rw [hq_eq, span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha_q
          obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := ha_q
          rw [Ideal.mem_span_singleton] at hx₁ hx₂
          obtain ⟨r₁, rfl⟩ := hx₁; obtain ⟨r₂, rfl⟩ := hx₂
          have hsinv : s.1⁻¹ ∈ P'.1 := hEq.symm ▸ ⟨1, s, hs, by simp [one_div]⟩
          have hx_decomp : x = ⟨uB.1, hleB uB.2⟩ * (⟨r₁.1, hleB r₁.2⟩ * ⟨s.1⁻¹, hsinv⟩) +
              ⟨(tB - algebraMap C B c).1, hleB (tB - algebraMap C B c).2⟩ *
                (⟨r₂.1, hleB r₂.2⟩ * ⟨s.1⁻¹, hsinv⟩) := Subtype.ext (by
            have h1 : a.1 = uB.1 * r₁.1 + (tB - algebraMap C B c).1 * r₂.1 := congr_arg Subtype.val hsum.symm
            change x.1 = uB.1 * (r₁.1 * s.1⁻¹) + (tB - algebraMap C B c).1 * (r₂.1 * s.1⁻¹)
            rw [hxe, h1, div_eq_mul_inv]; ring)
          rw [hx_decomp]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
          have ht_q : tB - algebraMap C B c ∈ q :=
            hq_eq.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
          exact ⟨hu_in, ht_q⟩
      -- Now `coeff_mem_maximalIdeal_of_homog_mem_pow` on `P'.1` with `(uB, tB - c)` at `N = 1` kills `huP'` in 3 lines!
      have h1 : (∑ k : Fin 2, (if k.1 = 0 then (1 : P'.1) else 0) *
          (⟨uB.1, hleB uB.2⟩ : P'.1) ^ (1 - k.1) *
          (⟨(tB - algebraMap C B c).1, hleB (tB - algebraMap C B c).2⟩ : P'.1) ^ k.1) ∈
          maximalIdeal P'.1 ^ 2 := by
        simpa [Fin.sum_univ_two] using huP'
      have h1_m := coeff_mem_maximalIdeal_of_homog_mem_pow hmaxP'_eq 1 _ h1 ⟨0, by omega⟩
      simp only [↓reduceIte] at h1_m
      exact (IsLocalRing.maximalIdeal.isMaximal P'.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
    · -- In `B' = blowupChartSubalg P v u`: `vB' ∈ q` and `tB' = u/v ∈ m_{Ds_u} ∩ B' ≤ q`, so `Q₀ ≤ q`, hence `q = Q₀`!
      set q := (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom
      have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
      have ht'_in_q : tB' ∈ q := by
        show (⟨tB'.1, hleB tB'.2⟩ : P'.1) ∈ maximalIdeal P'.1
        have hqD := primeDiv_comap_height_one S' P' Ds_u hP'D
        refine IsLocalRing.le_maximalIdeal hqD.1.ne_top ?_
        show (⟨tB'.1, hP'D (hleB tB'.2)⟩ : Ds_u.1) ∈ maximalIdeal Ds_u.1
        exact ((dvrOrd_pos_iff Ds_u.1 (div_ne_zero hu1 hv1)).mp
          (by unfold SmoothProjSurface.ordVal at hord_Dsu_t'; omega)).2
      have hQ₀_le_q : Q₀ ≤ q := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hv_in, by simpa using ht'_in_q⟩
      have hq_eq_Q₀ : q = Q₀ := (hQ₀.eq_of_le hq_prime.ne_top hQ₀_le_q).symm
      apply Subtype.ext
      rw [hEq, hP₀_eq]
      exact @locSubalgebra_congr C K _ _ _ B' q Q₀ hq_prime hQ₀.isPrime hq_eq_Q₀
  · -- Transverse intersection at `P₀`: `localEq S' P₀ Ds_u` and `localEq S' P₀ E` generate `maximalIdeal P₀.1`!
    apply le_antisymm
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have hqD := primeDiv_comap_height_one S' P₀ Ds_u hP₀_Dsu
      have hqE := primeDiv_comap_height_one S' P₀ E hP₀_E
      exact ⟨IsLocalRing.le_maximalIdeal hqD.1.ne_top
          ((localEq_span_of_onDiv S' P₀ Ds_u hP₀_Dsu).symm ▸ Ideal.subset_span rfl),
        IsLocalRing.le_maximalIdeal hqE.1.ne_top
          ((localEq_span_of_onDiv S' P₀ E hP₀_E).symm ▸ Ideal.subset_span rfl)⟩
    · -- Both `tB' ∈ m_{Ds_u} ∩ P₀.1 = (localEq Ds_u)` and `vB' ∈ m_E ∩ P₀.1 = (localEq E)`!
      have ht'_in : (⟨tB'.1, hB'_le_P₀ tB'.2⟩ : P₀.1) ∈
          Ideal.span ({localEq S' P₀ Ds_u, localEq S' P₀ E} : Set P₀.1) := by
        have h1 : (⟨tB'.1, hB'_le_P₀ tB'.2⟩ : P₀.1) ∈ Ideal.span ({localEq S' P₀ Ds_u} : Set P₀.1) := by
          rw [← localEq_span_of_onDiv S' P₀ Ds_u hP₀_Dsu]
          show (⟨tB'.1, hP₀_Dsu (hB'_le_P₀ tB'.2)⟩ : Ds_u.1) ∈ maximalIdeal Ds_u.1
          exact ((dvrOrd_pos_iff Ds_u.1 (div_ne_zero hu1 hv1)).mp
            (by unfold SmoothProjSurface.ordVal at hord_Dsu_t'; omega)).2
        exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h1
      have hv'_in : (⟨vB'.1, hB'_le_P₀ vB'.2⟩ : P₀.1) ∈
          Ideal.span ({localEq S' P₀ Ds_u, localEq S' P₀ E} : Set P₀.1) := by
        have h1 : (⟨vB'.1, hB'_le_P₀ vB'.2⟩ : P₀.1) ∈ Ideal.span ({localEq S' P₀ E} : Set P₀.1) := by
          rw [← localEq_span_of_onDiv S' P₀ E hP₀_E]
          show (⟨vB'.1, hP₀_E (hB'_le_P₀ vB'.2)⟩ : E.1) ∈ maximalIdeal E.1
          exact ((dvrOrd_pos_iff E.1 hv1).mp
            (by unfold SmoothProjSurface.ordVal at hord_E_v; omega)).2
        exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) h1
      intro x hx
      have hx_loc : x.1 ∈ @locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime := hP₀_eq ▸ x.2
      obtain ⟨a, s, hs, hxe⟩ := hx_loc
      have ha_Q₀ : a ∈ Q₀ := by
        by_contra hanot
        have hxu : IsUnit x := by
          have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact Q₀.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Q₀.zero_mem)
          refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, hP₀_eq.symm ▸ ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
          change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
        exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
      dsimp only [Q₀] at ha_Q₀
      rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha_Q₀
      obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := ha_Q₀
      rw [Ideal.mem_span_singleton] at hx₁ hx₂
      obtain ⟨r₁, rfl⟩ := hx₁; obtain ⟨r₂, rfl⟩ := hx₂
      have hsinv : s.1⁻¹ ∈ P₀.1 := hP₀_eq.symm ▸ ⟨1, s, hs, by simp [one_div]⟩
      have hx_decomp : x = ⟨vB'.1, hB'_le_P₀ vB'.2⟩ * (⟨r₁.1, hB'_le_P₀ r₁.2⟩ * ⟨s.1⁻¹, hsinv⟩) +
          ⟨tB'.1, hB'_le_P₀ tB'.2⟩ * (⟨r₂.1, hB'_le_P₀ r₂.2⟩ * ⟨s.1⁻¹, hsinv⟩) := Subtype.ext (by
        have h1 : a.1 = vB'.1 * r₁.1 + tB'.1 * r₂.1 := by
          have h2 := congr_arg Subtype.val hsum.symm; simpa using h2
        change x.1 = vB'.1 * (r₁.1 * s.1⁻¹) + tB'.1 * (r₂.1 * s.1⁻¹)
        rw [hxe, h1, div_eq_mul_inv]; ring)
      rw [hx_decomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hv'_in) (Ideal.mul_mem_right _ _ ht'_in)

/-- **Regular parameters at any closed point of `blowupPoint S P` lying over `P`**:
if `maximalIdeal P.1 = Ideal.span {u, v}` and `P'` lies over `P`, then `P'` lies in either the
`(u, v/u - c)` chart or the `(v, u/v - c)` chart, with those two elements generating `maximalIdeal P'.1`. -/
theorem blowupPoint_closedPt_over_params [IsAlgClosed C]
    (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (P' : (blowupPoint S P).toProjModel.ClosedPt)
    (hmapP : mapClosedPt (blowupPoint_dominates S P) P' = P) :
    (∃ (c : C) (hP : P.1 ≤ P'.1) (ht : v.1 / u.1 ∈ P'.1),
      maximalIdeal P'.1 =
        Ideal.span ({(⟨u.1, hP u.2⟩ : P'.1), ⟨v.1 / u.1, ht⟩ - algebraMap C P'.1 c} : Set P'.1)) ∨
    (∃ (c : C) (hP : P.1 ≤ P'.1) (ht : u.1 / v.1 ∈ P'.1),
      maximalIdeal P'.1 =
        Ideal.span ({(⟨v.1, hP v.2⟩ : P'.1), ⟨u.1 / v.1, ht⟩ - algebraMap C P'.1 c} : Set P'.1)) := by
  have hP_le_P' : P.1 ≤ P'.1 := by
    have h := mapClosedPt_le (blowupPoint_dominates S P) P'
    rwa [congr_arg Subtype.val hmapP] at h
  have hdomPP' : ProjModel.IsDominatedBy P.1 P'.1 :=
    ProjModel.ClosedPt.isDominatedBy_of_closedPt P P' hP_le_P'
  obtain ⟨k, m', hm', hO'⟩ := P'.2
  have hk_le : (blowupPointModel S P).affineChart k ≤ P'.1 :=
    hO'.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
  obtain ⟨_, hP'_loc⟩ := P'.eq_locSubalgebra_of_le k hk_le
  -- Helper proving the claim on a single chart `(u₀, v₀)` given `hleB`, `hu₀_in`, `hEq`:
  have hchart : ∀ (u₀ v₀ : P.1) (hmax₀ : maximalIdeal P.1 = Ideal.span ({u₀, v₀} : Set P.1))
      (hleB : blowupChartSubalg P u₀ v₀ ≤ P'.1)
      (_ : (⟨u₀.1, le_blowupChartSubalg P u₀ v₀ u₀.2⟩ : blowupChartSubalg P u₀ v₀) ∈
        (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom)
      (hEq : P'.1 = @locSubalgebra C K _ _ _ (blowupChartSubalg P u₀ v₀)
        ((maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom) (Ideal.IsPrime.comap _)),
      ∃ (c : C) (hP : P.1 ≤ P'.1) (ht : v₀.1 / u₀.1 ∈ P'.1),
        maximalIdeal P'.1 =
          Ideal.span ({(⟨u₀.1, hP u₀.2⟩ : P'.1), ⟨v₀.1 / u₀.1, ht⟩ - algebraMap C P'.1 c} : Set P'.1) := by
    intro u₀ v₀ hmax₀ hleB hu_in hEq
    let B := blowupChartSubalg P u₀ v₀
    let uB : B := ⟨u₀.1, le_blowupChartSubalg P u₀ v₀ u₀.2⟩
    let tB : B := ⟨v₀.1 / u₀.1, div_mem_blowupChartSubalg P u₀ v₀⟩
    set q := (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom
    have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
    let ev_q : B →ₐ[C] C := P'.ev.comp (Subalgebra.inclusion hleB)
    set c : C := ev_q tB
    have hq_eq : q = Ideal.span ({uB, tB - algebraMap C B c} : Set B) := by
      apply le_antisymm
      · intro x hx
        have hx0 : ev_q x = 0 := (ProjModel.ClosedPt.ev_eq_zero_iff P' ⟨x.1, hleB x.2⟩).mpr hx
        have hev_eq : ∀ b : B, ev_q b = (blowupChartQuotHom S P hmax₀ b).eval c := fun b => by
          obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P u₀ v₀ b
          rw [blowupChartQuotHom_comp_polyHom S P hmax₀, Polynomial.eval_map]
          change ev_q (Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P u₀ v₀)).toRingHom tB F) = _
          rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow]
          have hck : ev_q ⟨(F.coeff k).1, le_blowupChartSubalg P u₀ v₀ (F.coeff k).2⟩ = P.ev (F.coeff k) := by
            have hsub : F.coeff k - algebraMap C P.1 (P.ev (F.coeff k)) ∈ maximalIdeal P.1 := by
              refine (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp ?_
              simp [map_sub, P.ev.commutes]
            have hsub_P' := hdomPP'.2 _ hsub
            have h0 := (ProjModel.ClosedPt.ev_eq_zero_iff P' _).mpr hsub_P'
            have hsub_eq : (⟨(F.coeff k - algebraMap C P.1 (P.ev (F.coeff k))).1,
                hP_le_P' (F.coeff k - algebraMap C P.1 (P.ev (F.coeff k))).2⟩ : P'.1) =
                ⟨(F.coeff k).1, hP_le_P' (F.coeff k).2⟩ - algebraMap C P'.1 (P.ev (F.coeff k)) :=
              Subtype.ext rfl
            rw [hsub_eq, map_sub] at h0
            have h1 : P'.ev ⟨(F.coeff k).1, hP_le_P' (F.coeff k).2⟩ - P.ev (F.coeff k) = 0 := by
              simpa [P'.ev.commutes] using h0
            exact sub_eq_zero.mp h1
          exact congr_arg₂ (· * ·) hck rfl
        have hroot : (blowupChartQuotHom S P hmax₀ x).eval c = 0 := (hev_eq x).symm.trans hx0
        obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
        obtain ⟨y, hy⟩ := blowupChartQuotHom_surjective S P hmax₀ r
        have hdiff : x - (tB - algebraMap C B c) * y ∈ RingHom.ker (blowupChartQuotHom S P hmax₀) := by
          rw [RingHom.mem_ker, map_sub, map_mul, map_sub, blowupChartQuotHom_tB S P hmax₀, hy]
          have hC : blowupChartQuotHom S P hmax₀ (algebraMap C B c) = Polynomial.C c := by
            have h1 : algebraMap C B c =
                ⟨(algebraMap C P.1 c).1, le_blowupChartSubalg P u₀ v₀ (algebraMap C P.1 c).2⟩ :=
              Subtype.ext rfl
            rw [h1, blowupChartQuotHom_of_mem_P S P hmax₀]; simp [P.ev.commutes]
          rw [hC, ← hr, sub_self]
        rw [blowupChartQuotHom_ker S P hmax₀] at hdiff
        have h1 : x = (x - (tB - algebraMap C B c) * y) + (tB - algebraMap C B c) * y := by ring
        rw [h1]
        exact Ideal.add_mem _ (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff)
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨hu_in, (ProjModel.ClosedPt.ev_eq_zero_iff P' _).mp ?_⟩
        show ev_q (tB - algebraMap C B c) = 0
        rw [map_sub]; simp [ev_q.commutes, c]
    refine ⟨c, hP_le_P', hleB tB.2, le_antisymm ?_ ?_⟩
    · intro x hx
      have hx_loc : x.1 ∈ locSubalgebra B q := hEq ▸ x.2
      obtain ⟨a, s, hs, hxe⟩ := hx_loc
      have ha_q : a ∈ q := by
        by_contra hanot
        have hxu : IsUnit x := by
          have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
          refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, hEq.symm ▸ ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
          change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
        exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
      rw [hq_eq, span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha_q
      obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := ha_q
      rw [Ideal.mem_span_singleton] at hx₁ hx₂
      obtain ⟨r₁, rfl⟩ := hx₁; obtain ⟨r₂, rfl⟩ := hx₂
      have hsinv : s.1⁻¹ ∈ P'.1 := hEq.symm ▸ ⟨1, s, hs, by simp [one_div]⟩
      have hx_decomp : x = ⟨u₀.1, hP_le_P' u₀.2⟩ * (⟨r₁.1, hleB r₁.2⟩ * ⟨s.1⁻¹, hsinv⟩) +
          (⟨v₀.1 / u₀.1, hleB tB.2⟩ - algebraMap C P'.1 c) * (⟨r₂.1, hleB r₂.2⟩ * ⟨s.1⁻¹, hsinv⟩) :=
        Subtype.ext (by
          have h1 : a.1 = uB.1 * r₁.1 + (tB - algebraMap C B c).1 * r₂.1 := congr_arg Subtype.val hsum.symm
          change x.1 = u₀.1 * (r₁.1 * s.1⁻¹) + (v₀.1 / u₀.1 - algebraMap C K c) * (r₂.1 * s.1⁻¹)
          rw [hxe, h1, div_eq_mul_inv]; change (u₀.1 * r₁.1 + (v₀.1 / u₀.1 - algebraMap C K c) * r₂.1) * s.1⁻¹ = _
          ring)
      rw [hx_decomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have ht_m : (⟨v₀.1 / u₀.1, hleB tB.2⟩ : P'.1) - algebraMap C P'.1 c ∈ maximalIdeal P'.1 := by
        have h1 : tB - algebraMap C B c ∈ q := hq_eq.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        exact h1
      exact ⟨hu_in, ht_m⟩
  rcases blowupPointModel_over_P_eq_chart_loc S P hmax P'.1 hdomPP' k hk_le hP'_loc with
    ⟨hleB, hu_in, hEq⟩ | ⟨hleB, hv_in, hEq⟩
  · exact Or.inl (hchart u v hmax hleB hu_in hEq)
  · have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by
      rw [hmax, Set.pair_comm]
    exact Or.inr (hchart v u hmax' hleB hv_in hEq)

/-- There exists a closed point `P₀` on `excDiv S P` at which `(v, u / v)` is a regular system of
parameters of `P₀.1`. -/
theorem excDiv_exists_closedPt_params [IsAlgClosed C]
    (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    ∃ (P₀ : (blowupPoint S P).toProjModel.ClosedPt) (hP : P.1 ≤ P₀.1) (ht : u.1 / v.1 ∈ P₀.1),
      P₀.onDiv (excDiv S P) ∧
      maximalIdeal P₀.1 = Ideal.span ({(⟨v.1, hP v.2⟩ : P₀.1), ⟨u.1 / v.1, ht⟩} : Set P₀.1) := by
  have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rw [hmax, Set.pair_comm]
  obtain ⟨hQ₀, P₀, hP₀_eq, hP_le_P₀⟩ := blowupChart_closedPt_exists S P hmax' 0
  let B' := blowupChartSubalg P v u
  let vB' : B' := ⟨v.1, le_blowupChartSubalg P v u v.2⟩
  let tB' : B' := ⟨u.1 / v.1, div_mem_blowupChartSubalg P v u⟩
  let Q₀ : Ideal B' := Ideal.span ({vB', tB' - algebraMap C B' 0} : Set B')
  have : Q₀.IsMaximal := hQ₀
  have hB'_le_P₀ : B' ≤ P₀.1 := hP₀_eq.symm ▸ @le_locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime
  have hP₀_E : P₀.onDiv (excDiv S P) := by
    change P₀.1 ≤ (excDiv S P).1
    rw [excDiv_val_eq_excDVR S P hmax', hP₀_eq]
    rintro x ⟨a, s, hs, rfl⟩
    refine ⟨a, s, ?_, rfl⟩
    intro hsv
    exact hs (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hsv)
  refine ⟨P₀, hP_le_P₀, hB'_le_P₀ tB'.2, hP₀_E, le_antisymm ?_ ?_⟩
  · intro x hx
    have hx_loc : x.1 ∈ @locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime := hP₀_eq ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have ha_Q₀ : a ∈ Q₀ := by
      by_contra hanot
      have hxu : IsUnit x := by
        have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact Q₀.zero_mem)
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Q₀.zero_mem)
        refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, hP₀_eq.symm ▸ ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
        change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
      exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
    dsimp only [Q₀] at ha_Q₀
    rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha_Q₀
    obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := ha_Q₀
    rw [Ideal.mem_span_singleton] at hx₁ hx₂
    obtain ⟨r₁, rfl⟩ := hx₁; obtain ⟨r₂, rfl⟩ := hx₂
    have hsinv : s.1⁻¹ ∈ P₀.1 := hP₀_eq.symm ▸ ⟨1, s, hs, by simp [one_div]⟩
    have hx_decomp : x = ⟨v.1, hP_le_P₀ v.2⟩ * (⟨r₁.1, hB'_le_P₀ r₁.2⟩ * ⟨s.1⁻¹, hsinv⟩) +
        ⟨u.1 / v.1, hB'_le_P₀ tB'.2⟩ * (⟨r₂.1, hB'_le_P₀ r₂.2⟩ * ⟨s.1⁻¹, hsinv⟩) := Subtype.ext (by
      have h1 : a.1 = vB'.1 * r₁.1 + tB'.1 * r₂.1 := by
        have h2 := congr_arg Subtype.val hsum.symm; simpa using h2
      change x.1 = v.1 * (r₁.1 * s.1⁻¹) + (u.1 / v.1) * (r₂.1 * s.1⁻¹)
      rw [hxe, h1, div_eq_mul_inv]; change (v.1 * r₁.1 + (u.1 / v.1) * r₂.1) * s.1⁻¹ = _; ring)
    rw [hx_decomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hv_m : (⟨v.1, hP_le_P₀ v.2⟩ : P₀.1) ∈ maximalIdeal P₀.1 := by
      have h1 : vB' ∈ Q₀ := Ideal.subset_span (Set.mem_insert _ _)
      have hnu := (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime vB').mp h1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu; apply hnu
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P₀.1ˣ).1.1, hP₀_eq ▸ (w⁻¹ : P₀.1ˣ).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : P₀.1 => z.1)
        (show (⟨v.1, hP_le_P₀ v.2⟩ : P₀.1) * (w⁻¹ : P₀.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    have ht_m : (⟨u.1 / v.1, hB'_le_P₀ tB'.2⟩ : P₀.1) ∈ maximalIdeal P₀.1 := by
      have h1 : tB' ∈ Q₀ := by
        have : tB' = tB' - algebraMap C B' 0 := by simp
        rw [this]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hnu := (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime tB').mp h1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu; apply hnu
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P₀.1ˣ).1.1, hP₀_eq ▸ (w⁻¹ : P₀.1ˣ).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : P₀.1 => z.1)
        (show (⟨u.1 / v.1, hB'_le_P₀ tB'.2⟩ : P₀.1) * (w⁻¹ : P₀.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    exact ⟨hv_m, ht_m⟩

end GlobalPointBlowup

end PointBlowup7000
