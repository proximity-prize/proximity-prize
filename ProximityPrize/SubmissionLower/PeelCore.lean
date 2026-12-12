import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Recursive Finite-Difference Kronecker-Pascal Peeling Core (`PeelCore.lean`)

Proves the characteristic-free Theorem 1 (`PEEL_LB`) over EVERY field `K`
of EVERY characteristic (including `ZMod 2` and `KoalaBear`), with zero hex receipts,
zero `native_decide`, zero `set_option`, and zero `sorry`:

1. **Exact Finite-Difference Binomial Identity (`finDiff_choose_int`, `finDiff_choose_cast`):**
   `∑ q ∈ range (r + 1), (-1)^(r - q) * C(r, q) * C(a + q, u) = if r ≤ u then C(a, u - r) else 0`
   over `ℤ` and hence over every commutative ring / field `K`.
2. **Unimodular Finite-Difference Peeling Step (`kroneckerPascal_peel_rank_ge`):**
   For any `H, T ⊆ (Fin (d + 1) → ℕ)` whose `0`-th coordinate fibers are prefixes on `H` and
   contiguous intervals on `T`, `∑ r < R, rank (P^{⊗ d})_{H_r, T_r} ≤ rank (P^{⊗ (d+1)})_{H, T}`.
3. **Zero-Defect Short-Circuit (`kroneckerPascal_rank_ge_of_subset`):**
   Whenever `H ⊆ T`, `(P^{⊗ d})_{H, T}` contains the unit-lower-triangular square submatrix
   `(P^{⊗ d})_{H, H}`, so `H.card ≤ rank (P^{⊗ d})_{H, T}` (defect `= 0`).
4. **Self-Similar Contiguity Invariant & Exact 4-Line Defect Recurrence (`peelSlice_rank_ge`,
   `regionIII_dual_rank_ge`):**
   Proves `H.card - peelDefect d s A gap L ≤ rank (P^{⊗ d})_{peelH, peelT}` for all `d ≥ 1`
   and `regionIII_H.card - peelDefect0 D m J s k ≤ rank (P^{⊗ D})_{regionIII_H, regionIII_Tc}`
   on every Region-III block (`k < J` and `m ≤ s + k`).
-/

namespace ProximityPrize.SubmissionLower.PeelCore

open Matrix Finset
open scoped BigOperators

/-! ### 1. Characteristic-Free Finite-Difference Binomial Identity -/

/-- Forward finite difference of order `r` applied to `q ↦ (a + q).choose u` over `ℤ`. -/
def finDiffChoose (a u r : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) * ((a + q).choose u : ℤ)

private theorem finDiffChoose_succ (a u r : ℕ) :
    finDiffChoose a u (r + 1) = finDiffChoose (a + 1) u r - finDiffChoose a u r := by
  unfold finDiffChoose
  rw [Finset.sum_range_succ', Nat.sub_zero, Nat.choose_zero_right, Nat.add_zero]
  rw [Finset.sum_range_succ (fun q => (-1 : ℤ) ^ (r + 1 - (q + 1)) *
    ((r + 1).choose (q + 1) : ℤ) * ((a + (q + 1)).choose u : ℤ)) r]
  have hmid :
      (∑ q ∈ Finset.range r, (-1 : ℤ) ^ (r + 1 - (q + 1)) *
        ((r + 1).choose (q + 1) : ℤ) * ((a + (q + 1)).choose u : ℤ)) =
      (∑ q ∈ Finset.range r, (-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) * (((a + 1) + q).choose u : ℤ)) -
      (∑ q ∈ Finset.range r, (-1 : ℤ) ^ (r - (q + 1)) * (r.choose (q + 1) : ℤ) *
        ((a + (q + 1)).choose u : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqr : q < r := Finset.mem_range.mp hq
    have hsub1 : r + 1 - (q + 1) = r - q := by omega
    have hsub2 : r - q = (r - (q + 1)) + 1 := by omega
    have hadd : a + (q + 1) = (a + 1) + q := by omega
    rw [hsub1, Nat.choose_succ_succ r q, Nat.cast_add]
    have hneg : (-1 : ℤ) ^ (r - q) = -((-1 : ℤ) ^ (r - (q + 1))) := by
      rw [hsub2, pow_succ]; ring
    rw [hadd]
    calc
      (-1 : ℤ) ^ (r - q) * ((r.choose q : ℤ) + (r.choose (q + 1) : ℤ)) *
          (((a + 1) + q).choose u : ℤ)
        = (-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) * (((a + 1) + q).choose u : ℤ) +
          (-1 : ℤ) ^ (r - q) * (r.choose (q + 1) : ℤ) * (((a + 1) + q).choose u : ℤ) := by ring
      _ = (-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) * (((a + 1) + q).choose u : ℤ) -
          (-1 : ℤ) ^ (r - (q + 1)) * (r.choose (q + 1) : ℤ) * (((a + 1) + q).choose u : ℤ) := by
          rw [hneg]; ring
      _ = _ := by rw [← hadd]
  rw [hmid]
  have hrhs1 :
      ∑ q ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) *
        (((a + 1) + q).choose u : ℤ) =
      (∑ q ∈ Finset.range r, (-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) *
        (((a + 1) + q).choose u : ℤ)) +
      ((a + (r + 1)).choose u : ℤ) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      one_mul, one_mul, show a + 1 + r = a + (r + 1) by omega]
  have hrhs2 :
      ∑ q ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) * ((a + q).choose u : ℤ) =
      (∑ q ∈ Finset.range r, (-1 : ℤ) ^ (r - (q + 1)) * (r.choose (q + 1) : ℤ) *
        ((a + (q + 1)).choose u : ℤ)) +
      (-1 : ℤ) ^ r * ((a.choose u : ℤ)) := by
    rw [Finset.sum_range_succ', Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.add_zero]
  rw [hrhs1, hrhs2, Nat.sub_self, pow_zero, Nat.choose_self]
  simp only [Nat.cast_one, one_mul, mul_one, pow_succ, Nat.add_zero]
  ring

/-- Exact finite-difference binomial identity over `ℤ`. -/
theorem finDiff_choose_int (a u r : ℕ) :
    finDiffChoose a u r = if r ≤ u then (a.choose (u - r) : ℤ) else 0 := by
  induction r generalizing a with
  | zero =>
    simp [finDiffChoose]
  | succ r ih =>
    rw [finDiffChoose_succ, ih (a + 1), ih a]
    by_cases hru : r + 1 ≤ u
    · have hr : r ≤ u := by omega
      rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hru]
      have hsub : u - r = (u - (r + 1)) + 1 := by omega
      rw [hsub, Nat.choose_succ_succ a (u - (r + 1)), Nat.cast_add]
      ring
    · by_cases hr : r ≤ u
      · have heq : u - r = 0 := by omega
        rw [ite_eq_left hr, ite_eq_left hr, ite_eq_right hru, heq, Nat.choose_zero_right,
          Nat.choose_zero_right]
        ring
      · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hru, sub_self]

/-- Cast version of `finDiff_choose_int` over any commutative ring `R` (arbitrary characteristic). -/
theorem finDiff_choose_cast (R : Type*) [CommRing R] (a u r : ℕ) :
    (∑ q ∈ Finset.range (r + 1),
      (((-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) : ℤ) : R) * (((a + q).choose u : ℕ) : R)) =
      if r ≤ u then ((a.choose (u - r) : ℕ) : R) else 0 := by
  have h := congrArg (Int.cast : ℤ → R) (finDiff_choose_int a u r)
  unfold finDiffChoose at h
  rw [Int.cast_sum] at h
  have hlhs :
      (∑ q ∈ Finset.range (r + 1),
        (((-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) * ((a + q).choose u : ℤ) : ℤ) : R)) =
      (∑ q ∈ Finset.range (r + 1),
        (((-1 : ℤ) ^ (r - q) * (r.choose q : ℤ) : ℤ) : R) * (((a + q).choose u : ℕ) : R)) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Int.cast_mul, Int.cast_natCast]
  rw [hlhs] at h
  rw [h]
  split_ifs <;> simp

/-! ### 2. Kronecker-Pascal Matrices & Characteristic-Free Peeling Step -/

/-- The `d`-fold Kronecker-Pascal submatrix `(P^{⊗ d})_{H, T}` over any field `K`. -/
def kroneckerPascalMat {d : ℕ} (K : Type*) [Field K]
    (H T : Finset (Fin d → ℕ)) : Matrix H T K :=
  fun u v => ∏ i : Fin d, (((v.1 i).choose (u.1 i) : ℕ) : K)

noncomputable section

private theorem matrix_rank_ge_of_li {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    {K : Type*} [Field K] (M : Matrix m n K) (f : ι → (n → K))
    (hli : LinearIndependent K (fun i => M.mulVec (f i))) :
    Fintype.card ι ≤ M.rank := by
  classical
  let g : ι → LinearMap.range M.mulVecLin := fun i => ⟨M.mulVec (f i), ⟨f i, rfl⟩⟩
  have hg : LinearIndependent K g :=
    LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype hli
  exact hg.fintype_card_le_finrank

private theorem exists_li_preimage {m n : Type*} [Fintype m] [Fintype n]
    {K : Type*} [Field K] (M : Matrix m n K) :
    ∃ f : Fin M.rank → (n → K), LinearIndependent K (fun i => M.mulVec (f i)) := by
  classical
  let b : Module.Basis (Fin M.rank) K (LinearMap.range M.mulVecLin) :=
    Module.finBasis K (LinearMap.range M.mulVecLin)
  have hmem (i : Fin M.rank) : ∃ v : n → K, M.mulVec v = (b i).1 := (b i).2
  choose f hf using hmem
  refine ⟨f, ?_⟩
  have hsub : LinearIndependent K (fun i : Fin M.rank => ((b i) : m → K)) :=
    b.linearIndependent.map' (LinearMap.range M.mulVecLin).subtype
      (Submodule.ker_subtype _)
  simpa only [hf] using hsub

/-- **Zero-Defect Short-Circuit (`kroneckerPascal_rank_ge_of_subset`):**
Whenever `H ⊆ T`, the columns indexed by `H` form a unit-lower-triangular square submatrix
of `(P^{⊗ d})_{H, T}`, proving `H.card ≤ rank_K((P^{⊗ d})_{H, T})` over every field `K`. -/
theorem kroneckerPascal_rank_ge_of_subset {d : ℕ} (K : Type*) [Field K]
    {H T : Finset (Fin d → ℕ)} (hHT : H ⊆ T) :
    H.card ≤ (kroneckerPascalMat K H T).rank := by
  classical
  let f : H → (T → K) := fun u v => if v.1 = u.1 then 1 else 0
  have hli : LinearIndependent K (fun u => (kroneckerPascalMat K H T).mulVec (f u)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hsupp : (Finset.univ.filter fun u : H => c u ≠ 0).Nonempty := by
      push Not at hne
      rcases hne with ⟨u, hu⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    let S := Finset.univ.filter fun u : H => c u ≠ 0
    obtain ⟨u0, hu0S, hu0max⟩ :=
      Finset.exists_max_image S (fun u : H => ∑ i : Fin d, u.1 i) hsupp
    have hc0 : c u0 ≠ 0 := (Finset.mem_filter.mp hu0S).2
    have hev := congrFun hc u0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    have hmulVec (u : H) :
        (kroneckerPascalMat K H T).mulVec (f u) u0 =
          ∏ i : Fin d, (((u.1 i).choose (u0.1 i) : ℕ) : K) := by
      rw [Matrix.mulVec, dotProduct]
      let uT : T := ⟨u.1, hHT u.2⟩
      rw [Finset.sum_eq_single uT]
      · simp [kroneckerPascalMat, f, uT]
      · intro v _ hv
        have hne' : v.1 ≠ u.1 := fun h => hv (Subtype.ext h)
        simp [f, hne']
      · intro h; exact (h (Finset.mem_univ uT)).elim
    have hterm (u : H) (hu : u ≠ u0) :
        c u * (kroneckerPascalMat K H T).mulVec (f u) u0 = 0 := by
      by_cases hcu : c u = 0
      · rw [hcu, zero_mul]
      · rw [hmulVec u]
        have hle : (∑ i : Fin d, u.1 i) ≤ ∑ i : Fin d, u0.1 i :=
          hu0max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩)
        have hex : ∃ i : Fin d, u.1 i < u0.1 i := by
          by_contra hall
          push Not at hall
          have hge : ∀ i : Fin d, u0.1 i ≤ u.1 i := hall
          have heq_coord : ∀ i : Fin d, u.1 i = u0.1 i := by
            intro i
            by_contra hneq
            have hlt : u0.1 i < u.1 i := lt_of_le_of_ne (hge i) (Ne.symm hneq)
            have hsum_lt : (∑ j : Fin d, u0.1 j) < ∑ j : Fin d, u.1 j :=
              Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hlt⟩
            omega
          exact hu (Subtype.ext (funext heq_coord))
        obtain ⟨i, hi⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi]),
          mul_zero]
    rw [Finset.sum_eq_single u0 (fun u _ hu => hterm u hu)
      (fun h => (h (Finset.mem_univ u0)).elim)] at hev
    rw [hmulVec u0] at hev
    have hdiag : (∏ i : Fin d, (((u0.1 i).choose (u0.1 i) : ℕ) : K)) = 1 := by
      simp
    rw [hdiag, mul_one] at hev
    exact hc0 hev
  have hcard := matrix_rank_ge_of_li (kroneckerPascalMat K H T) f hli
  simpa only [Fintype.card_coe] using hcard

/-- **Lemma 1.1 (Unimodular Finite-Difference Peeling Step, Characteristic-Free):**
Peeling coordinate `0` of `(P^{⊗ (d+1)})_{H, T}` when every fiber of `H` is a prefix `[0, h σ)`
and every fiber of `T` is a contiguous interval `[a σ, a σ + t σ)`. -/
theorem kroneckerPascal_peel_rank_ge {d : ℕ} (K : Type*) [Field K]
    (H T : Finset (Fin (d + 1) → ℕ))
    (h a t : (Fin d → ℕ) → ℕ)
    (hH : ∀ u : Fin (d + 1) → ℕ, u ∈ H ↔ u 0 < h (Fin.tail u))
    (hT : ∀ v : Fin (d + 1) → ℕ, v ∈ T ↔ a (Fin.tail v) ≤ v 0 ∧ v 0 < a (Fin.tail v) + t (Fin.tail v))
    (R : ℕ)
    (Hr Tr : ℕ → Finset (Fin d → ℕ))
    (hHr : ∀ r < R, ∀ σ : Fin d → ℕ, σ ∈ Hr r ↔ r < h σ)
    (hTr : ∀ r < R, ∀ σ : Fin d → ℕ, σ ∈ Tr r ↔ r < t σ) :
    (∑ r ∈ Finset.range R, (kroneckerPascalMat K (Hr r) (Tr r)).rank) ≤
      (kroneckerPascalMat K H T).rank := by
  classical
  let rk (r : Fin R) : ℕ := (kroneckerPascalMat K (Hr r.val) (Tr r.val)).rank
  have hex (r : Fin R) := exists_li_preimage (kroneckerPascalMat K (Hr r.val) (Tr r.val))
  choose base hbase using hex
  let liftVec (r : Fin R) (w : Tr r.val → K) : T → K := fun v =>
    let σ := Fin.tail v.1
    if hσ : σ ∈ Tr r.val then
      if v.1 0 ≤ a σ + r.val then
        w ⟨σ, hσ⟩ * (((-1 : ℤ) ^ (r.val - (v.1 0 - a σ)) *
          (r.val.choose (v.1 0 - a σ) : ℤ) : ℤ) : K)
      else 0
    else 0
  have hmul_eval (r : Fin R) (w : Tr r.val → K) (u : H) :
      (kroneckerPascalMat K H T).mulVec (liftVec r w) u =
        if r.val ≤ u.1 0 then
          ∑ σ : Tr r.val,
            (((a σ.1).choose (u.1 0 - r.val) : ℕ) : K) *
            (∏ i : Fin d, (((σ.1 i).choose (Fin.tail u.1 i) : ℕ) : K)) * w σ
        else 0 := by
    rw [Matrix.mulVec, dotProduct]
    have hsplit :
        (∑ v : T, kroneckerPascalMat K H T u v * liftVec r w v) =
        ∑ σ : Tr r.val, ∑ q ∈ Finset.range (r.val + 1),
          (((a σ.1 + q).choose (u.1 0) : ℕ) : K) *
          (∏ i : Fin d, (((σ.1 i).choose (Fin.tail u.1 i) : ℕ) : K)) *
          (w σ * (((-1 : ℤ) ^ (r.val - q) * (r.val.choose q : ℤ) : ℤ) : K)) := by
      have hTmem (σ : Tr r.val) (q : ℕ) (hq : q < r.val + 1) :
          Fin.cons (a σ.1 + q) σ.1 ∈ T := by
        rw [hT]
        have ht : r.val < t σ.1 := (hTr r.val r.isLt σ.1).mp σ.2
        simp only [Fin.cons_zero, Fin.tail_cons]
        omega
      let g : (Σ σ : Tr r.val, Fin (r.val + 1)) → T :=
        fun p => ⟨Fin.cons (a p.1.1 + p.2.val) p.1.1, hTmem p.1 p.2.val p.2.isLt⟩
      have hginj : Function.Injective g := by
        intro p1 p2 hp
        have hval := congrArg Subtype.val hp
        have htail : p1.1.1 = p2.1.1 := by
          have := congrArg Fin.tail hval
          simpa only [g, Fin.tail_cons] using this
        have hhead : a p1.1.1 + p1.2.val = a p2.1.1 + p2.2.val := by
          have := congrFun hval 0
          simpa only [g, Fin.cons_zero] using this
        have h1 : p1.1 = p2.1 := Subtype.ext htail
        have h2 : p1.2 = p2.2 := Fin.ext (by rw [htail] at hhead; omega)
        cases p1; cases p2; simp only at h1 h2; subst h1; subst h2; rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
      · rw [Finset.sum_image (fun x _ y _ h => hginj h), Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hterm (y : Fin (r.val + 1)) :
            kroneckerPascalMat K H T u (g ⟨σ, y⟩) * liftVec r w (g ⟨σ, y⟩) =
            (((a σ.1 + y.val).choose (u.1 0) : ℕ) : K) *
            (∏ i : Fin d, (((σ.1 i).choose (Fin.tail u.1 i) : ℕ) : K)) *
            (w σ * (((-1 : ℤ) ^ (r.val - y.val) * (r.val.choose y.val : ℤ) : ℤ) : K)) := by
          have hqle : y.val ≤ r.val := Nat.lt_succ_iff.mp y.isLt
          have hval0 : (g ⟨σ, y⟩).1 0 = a σ.1 + y.val := by simp [g]
          have htailv : Fin.tail (g ⟨σ, y⟩).1 = σ.1 := by simp [g]
          have hprod : kroneckerPascalMat K H T u (g ⟨σ, y⟩) =
              (((a σ.1 + y.val).choose (u.1 0) : ℕ) : K) *
              (∏ i : Fin d, (((σ.1 i).choose (Fin.tail u.1 i) : ℕ) : K)) := by
            unfold kroneckerPascalMat
            rw [Fin.prod_univ_succ, hval0]
            rfl
          have hlv : liftVec r w (g ⟨σ, y⟩) =
              w σ * (((-1 : ℤ) ^ (r.val - y.val) * (r.val.choose y.val : ℤ) : ℤ) : K) := by
            unfold liftVec
            simp only [htailv, σ.2, ↓reduceDIte, hval0, Nat.add_le_add_iff_left, hqle, ↓reduceIte,
              Nat.add_sub_cancel_left]
          rw [hprod, hlv]
        simp_rw [hterm]
        exact Fin.sum_univ_eq_sum_range (fun q =>
          (((a σ.1 + q).choose (u.1 0) : ℕ) : K) *
          (∏ i : Fin d, (((σ.1 i).choose (Fin.tail u.1 i) : ℕ) : K)) *
          (w σ * (((-1 : ℤ) ^ (r.val - q) * (r.val.choose q : ℤ) : ℤ) : K))) (r.val + 1)
      · intro v _ hv
        have hzero : liftVec r w v = 0 := by
          unfold liftVec
          by_cases hσ : Fin.tail v.1 ∈ Tr r.val
          · rw [dite_eq_left hσ]
            by_cases hle : v.1 0 ≤ a (Fin.tail v.1) + r.val
            · exfalso
              apply hv
              have hlo : a (Fin.tail v.1) ≤ v.1 0 := ((hT v.1).mp v.2).1
              let q : Fin (r.val + 1) := ⟨v.1 0 - a (Fin.tail v.1), by omega⟩
              refine Finset.mem_image.mpr ⟨⟨⟨Fin.tail v.1, hσ⟩, q⟩, Finset.mem_univ _, ?_⟩
              apply Subtype.ext
              funext j
              refine Fin.cases ?_ ?_ j
              · simp [g, q]; omega
              · intro i; simp [g, Fin.tail]
            · rw [ite_eq_right hle]
          · rw [dite_eq_right hσ]
        rw [hzero, mul_zero]
    rw [hsplit]
    have hinner (σ : Tr r.val) :
        (∑ q ∈ Finset.range (r.val + 1),
          (((a σ.1 + q).choose (u.1 0) : ℕ) : K) *
          (∏ i : Fin d, (((σ.1 i).choose (Fin.tail u.1 i) : ℕ) : K)) *
          (w σ * (((-1 : ℤ) ^ (r.val - q) * (r.val.choose q : ℤ) : ℤ) : K))) =
        (if r.val ≤ u.1 0 then (((a σ.1).choose (u.1 0 - r.val) : ℕ) : K) else 0) *
          ((∏ i : Fin d, (((σ.1 i).choose (Fin.tail u.1 i) : ℕ) : K)) * w σ) := by
      rw [← finDiff_choose_cast K (a σ.1) (u.1 0) r.val, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    simp_rw [hinner]
    split_ifs with hle
    · refine Finset.sum_congr rfl fun σ _ => by ring
    · simp
  let Idx := Σ r : Fin R, Fin (rk r)
  let fam : Idx → (T → K) := fun p => liftVec p.1 (base p.1 p.2)
  have hli : LinearIndependent K (fun p => (kroneckerPascalMat K H T).mulVec (fam p)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex_nz : ∃ r : Fin R, ∃ j : Fin (rk r), c ⟨r, j⟩ ≠ 0 := by
      push Not at hne
      rcases hne with ⟨⟨r, j⟩, hcj⟩
      exact ⟨r, j, hcj⟩
    let S : Finset (Fin R) := Finset.univ.filter fun r => ∃ j : Fin (rk r), c ⟨r, j⟩ ≠ 0
    have hSne : S.Nonempty := by
      rcases hex_nz with ⟨r, j, hcj⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, j, hcj⟩⟩
    obtain ⟨r0, hr0S, hr0min⟩ := Finset.exists_min_image S (fun r : Fin R => r.val) hSne
    have hzero_lt (r : Fin R) (hr : r.val < r0.val) (j : Fin (rk r)) : c ⟨r, j⟩ = 0 := by
      by_contra hcj
      have hle := hr0min r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, j, hcj⟩)
      omega
    have hlin0 :
        ∑ j : Fin (rk r0),
          c ⟨r0, j⟩ • (kroneckerPascalMat K (Hr r0.val) (Tr r0.val)).mulVec (base r0 j) = 0 := by
      funext σ
      have hmemH : Fin.cons r0.val σ.1 ∈ H := by
        rw [hH]
        simpa only [Fin.cons_zero, Fin.tail_cons] using (hHr r0.val r0.isLt σ.1).mp σ.2
      let u0 : H := ⟨Fin.cons r0.val σ.1, hmemH⟩
      have hev := congrFun hc u0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
      rw [Fintype.sum_sigma] at hev
      rw [Finset.sum_eq_single r0] at hev
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Eq.trans ?_ hev
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        dsimp only [fam]
        rw [hmul_eval r0 (base r0 j) u0]
        have hu0 : u0.1 0 = r0.val := by simp [u0]
        have htu0 : Fin.tail u0.1 = σ.1 := by simp [u0]
        rw [hu0, ite_eq_left le_rfl, Nat.sub_self, htu0]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp [kroneckerPascalMat]
      · intro r _ hrne
        by_cases hlt : r.val < r0.val
        · exact Finset.sum_eq_zero fun j _ => by rw [hzero_lt r hlt j, zero_mul]
        · have hgt : r0.val < r.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (fun h => hrne (Fin.ext h.symm))
          exact Finset.sum_eq_zero fun j _ => by
            dsimp only [fam]
            rw [hmul_eval r (base r j) u0]
            have hu0 : u0.1 0 = r0.val := by simp [u0]
            rw [hu0, ite_eq_right (by omega), mul_zero]
      · intro h; exact (h (Finset.mem_univ r0)).elim
    have hcoeff0 := (Fintype.linearIndependent_iff.mp (hbase r0)) (fun j => c ⟨r0, j⟩) hlin0
    obtain ⟨j0, hj0⟩ := (Finset.mem_filter.mp hr0S).2
    exact hj0 (hcoeff0 j0)
  have hcard := matrix_rank_ge_of_li (kroneckerPascalMat K H T) fam hli
  have hsum : Fintype.card Idx = ∑ r ∈ Finset.range R, (kroneckerPascalMat K (Hr r) (Tr r)).rank := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, rk]
    exact Fin.sum_univ_eq_sum_range (fun r => (kroneckerPascalMat K (Hr r) (Tr r)).rank) R
  rwa [hsum] at hcard

/-! ### 3. Self-Similar Contiguous Slice Family & Exact 4-Line Defect Recurrence -/

/-- Total coordinate weight `W(u) = ∑ j, u j`. -/
def vecW {d : ℕ} (u : Fin d → ℕ) : ℕ := ∑ j : Fin d, u j

/-- Descending weight `U(u) = ∑ j, (d - j) * u j`. -/
def vecU {d : ℕ} (u : Fin d → ℕ) : ℕ := ∑ j : Fin d, (d - j.val) * u j

/-- Ascending weight `V(u) = ∑ j, (j + 1) * u j`. -/
def vecV {d : ℕ} (u : Fin d → ℕ) : ℕ := ∑ j : Fin d, (j.val + 1) * u j

theorem vecU_add_vecV {d : ℕ} (u : Fin d → ℕ) :
    vecU u + vecV u = (d + 1) * vecW u := by
  unfold vecU vecV vecW
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < d := j.isLt
  have hadd : (d - j.val) + (j.val + 1) = d + 1 := by omega
  rw [← Nat.add_mul, hadd]

theorem vecW_cons {d : ℕ} (x : ℕ) (σ : Fin d → ℕ) :
    vecW (Fin.cons x σ) = x + vecW σ := by
  unfold vecW
  rw [Fin.sum_univ_succ]
  simp

theorem vecU_cons {d : ℕ} (x : ℕ) (σ : Fin d → ℕ) :
    vecU (Fin.cons x σ) = (d + 1) * x + vecU σ := by
  unfold vecU
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : d + 1 - (j.val + 1) = d - j.val := by omega
  rw [hsub]

theorem vecV_cons {d : ℕ} (x : ℕ) (σ : Fin d → ℕ) :
    vecV (Fin.cons x σ) = x + vecV σ + vecW σ := by
  unfold vecV vecW
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, one_mul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
  have hsplit :
      (∑ j : Fin d, (j.val + 1 + 1) * σ j) =
      (∑ j : Fin d, (j.val + 1) * σ j) + ∑ j : Fin d, σ j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  omega

/-- Finite ambient cube `[0, s]^d` containing every vector with `vecW u ≤ s`. -/
def boundedBox (d s : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.range (s + 1))

theorem mem_boundedBox_of_vecW_le {d s : ℕ} {u : Fin d → ℕ} (hw : vecW u ≤ s) :
    u ∈ boundedBox d s := by
  rw [boundedBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hi : u i ≤ vecW u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Self-similar peeled row set `H_p(s, A)`. -/
def peelH (d s A : ℕ) : Finset (Fin d → ℕ) :=
  (boundedBox d s).filter fun u => vecW u ≤ s ∧ vecU u ≤ A

/-- Self-similar peeled column set `T_p(s, B, L)`. -/
def peelT (d s B L : ℕ) : Finset (Fin d → ℕ) :=
  (boundedBox d s).filter fun v => vecW v ≤ s ∧ vecU v ≤ B ∧ L ≤ vecV v

theorem mem_peelH {d s A : ℕ} {u : Fin d → ℕ} :
    u ∈ peelH d s A ↔ vecW u ≤ s ∧ vecU u ≤ A := by
  unfold peelH
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_boundedBox_of_vecW_le h.1, h⟩⟩

theorem mem_peelT {d s B L : ℕ} {v : Fin d → ℕ} :
    v ∈ peelT d s B L ↔ vecW v ≤ s ∧ vecU v ≤ B ∧ L ≤ vecV v := by
  unfold peelT
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_boundedBox_of_vecW_le h.1, h⟩⟩

/-- Exact ceiling update `L_{p+1} = max(0, L_p - s', ceil((d * L_p - B') / (d + 1)))`. -/
def nextL (d s' B' L : ℕ) : ℕ :=
  max (L - s') (if B' < d * L then (d * L - B' + d) / (d + 1) else 0)

private theorem ceil_div_le_iff {num d V : ℕ} (hd : 0 < d) :
    (num + (d - 1)) / d ≤ V ↔ num ≤ d * V := by
  constructor
  · intro h
    have hmul := Nat.mul_le_mul_left d h
    have hdiv := Nat.div_add_mod (num + (d - 1)) d
    have hmod := Nat.mod_lt (num + (d - 1)) hd
    omega
  · intro h
    exact (Nat.div_le_iff_le_mul_add_pred hd).mpr (by omega)

theorem nextL_le_iff (d s' B' L V : ℕ) :
    nextL d s' B' L ≤ V ↔ L ≤ s' + V ∧ d * L ≤ B' + (d + 1) * V := by
  unfold nextL
  rw [max_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    split_ifs at h2 with hlt
    · have hc := (ceil_div_le_iff (num := d * L - B') (d := d + 1) (V := V) (Nat.succ_pos d)).mp
        (by simpa only [Nat.add_sub_cancel] using h2)
      omega
    · omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    split_ifs with hlt
    · have hc := (ceil_div_le_iff (num := d * L - B') (d := d + 1) (V := V) (Nat.succ_pos d)).mpr
        (by omega)
      simpa only [Nat.add_sub_cancel] using hc
    · exact Nat.zero_le V

/-- **4-Line Closed-Form `peelDefect` Recurrence (Theorem 1):**
Computes the exact peeling upper bound on dual rank defect `|H| - rank((P^{⊗ d})_{H, T})`. -/
def peelDefect : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, L => if L = 0 then 0 else 1
  | 1, s, A, gap, L =>
      if L = 0 then 0
      else
        let h := min s A + 1
        let b := min s (A + gap)
        let t := if L ≤ b then b + 1 - L else 0
        h - t
  | d + 2, s, A, gap, L =>
      if L = 0 then 0
      else
        ∑ r ∈ Finset.range (min s (A / (d + 2)) + 1),
          peelDefect (d + 1) (s - r) (A - (d + 2) * r) gap
            (nextL (d + 2) (s - r) (A - (d + 2) * r + gap) L)

private theorem peelH_card_one (s A : ℕ) :
    (peelH 1 s A).card = min s A + 1 := by
  let g : ℕ → (Fin 1 → ℕ) := fun x _ => x
  have heq : peelH 1 s A = (Finset.range (min s A + 1)).image g := by
    ext u
    rw [mem_peelH, Finset.mem_image]
    simp only [vecW, vecU, Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, one_mul, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨u 0, by omega, ?_⟩
      funext i; fin_cases i; rfl
    · rintro ⟨x, hx, rfl⟩
      simp only [g]
      omega
  rw [heq, Finset.card_image_of_injective _ (fun x y h => congrFun h 0), Finset.card_range]

private theorem peelT_card_one (s B L : ℕ) :
    (peelT 1 s B L).card = if L ≤ min s B then min s B + 1 - L else 0 := by
  split_ifs with hL
  · let g : ℕ → (Fin 1 → ℕ) := fun q _ => L + q
    have heq : peelT 1 s B L = (Finset.range (min s B + 1 - L)).image g := by
      ext v
      rw [mem_peelT, Finset.mem_image]
      simp only [vecW, vecU, vecV, Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, zero_add, one_mul,
        Finset.mem_range]
      constructor
      · intro ⟨h1, h2, h3⟩
        refine ⟨v 0 - L, by omega, ?_⟩
        funext i; fin_cases i
        change L + (v 0 - L) = v 0
        omega
      · rintro ⟨q, hq, rfl⟩
        simp only [g]
        omega
    rw [heq, Finset.card_image_of_injective _ (fun x y h => by
      have := congrFun h 0; dsimp only [g] at this; omega), Finset.card_range]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_peelT] at hv
    simp only [vecW, vecU, vecV, Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, zero_add, one_mul]
      at hv
    omega

private theorem peelH_card_succ (d s A : ℕ) :
    (peelH (d + 1) s A).card =
      ∑ r ∈ Finset.range (min s (A / (d + 1)) + 1),
        (peelH d (s - r) (A - (d + 1) * r)).card := by
  classical
  let R := min s (A / (d + 1)) + 1
  let fiber (r : ℕ) : Finset (Fin (d + 1) → ℕ) := (peelH (d + 1) s A).filter fun u => u 0 = r
  have hpart : (peelH (d + 1) s A).card = ∑ r ∈ Finset.range R, (fiber r).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_range, fiber, Finset.mem_filter]
      constructor
      · intro hu
        have hu' := mem_peelH.mp hu
        have hr1 : u 0 ≤ s := by
          have : u 0 ≤ vecW u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
          omega
        have hr2 : (d + 1) * u 0 ≤ A := by
          have h0 : (d + 1) * u 0 ≤ vecU u := by
            unfold vecU
            have := Finset.single_le_sum (f := fun j : Fin (d + 1) => (d + 1 - j.val) * u j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
            simpa only [Fin.val_zero, Nat.sub_zero] using this
          omega
        have hr3 : u 0 ≤ A / (d + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr
          (by rw [Nat.mul_comm]; exact hr2)
        exact ⟨u 0, by dsimp only [R]; omega, hu, rfl⟩
      · rintro ⟨_, _, hu, _⟩; exact hu
    · intro r1 _ r2 _ hne
      change Disjoint (fiber r1) (fiber r2)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt : r < R := Finset.mem_range.mp hr
  have hrs : r ≤ s := by dsimp only [R] at hrlt; omega
  have hrA : (d + 1) * r ≤ A := by
    have hdiv : r ≤ A / (d + 1) := by dsimp only [R] at hrlt; omega
    have hm := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mp hdiv
    rw [Nat.mul_comm] at hm; exact hm
  have himg : fiber r = (peelH d (s - r) (A - (d + 1) * r)).image (Fin.cons r) := by
    ext u
    simp only [fiber, Finset.mem_filter, mem_peelH, Finset.mem_image]
    constructor
    · rintro ⟨⟨hw, hu⟩, hu0⟩
      refine ⟨Fin.tail u, ⟨?_, ?_⟩, ?_⟩
      · have := vecW_cons (u 0) (Fin.tail u)
        rw [Fin.cons_self_tail, hu0] at this; omega
      · have := vecU_cons (u 0) (Fin.tail u)
        rw [Fin.cons_self_tail, hu0] at this; omega
      · rw [← hu0, Fin.cons_self_tail]
    · rintro ⟨σ, ⟨hw, hu⟩, rfl⟩
      rw [vecW_cons, vecU_cons, Fin.cons_zero]
      exact ⟨⟨by omega, by omega⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective _ (fun x y h => by
    have := congrArg Fin.tail h; simpa only [Fin.tail_cons] using this)]

/-- **Theorem 1 (Self-Similar `peelSlice` Rank Lower Bound, Characteristic-Free):**
For EVERY `d s A gap L : ℕ` and EVERY field `K` of EVERY characteristic:
`(peelH d s A).card - peelDefect d s A gap L ≤ rank_K((P^{⊗ d})_{peelH, peelT})`. -/
theorem peelSlice_rank_ge (d : ℕ) (K : Type*) [Field K] :
    ∀ s A gap L : ℕ,
      (peelH d s A).card - peelDefect d s A gap L ≤
        (kroneckerPascalMat K (peelH d s A) (peelT d s (A + gap) L)).rank := by
  induction d with
  | zero =>
    intro s A gap L
    by_cases hL : L = 0
    · subst hL
      simp only [peelDefect, ↓reduceIte, Nat.sub_zero]
      exact kroneckerPascal_rank_ge_of_subset K (fun u hu => by
        rw [mem_peelH] at hu; rw [mem_peelT]; exact ⟨hu.1, by omega, Nat.zero_le _⟩)
    · simp only [peelDefect, hL, ↓reduceIte]
      have hcard : (peelH 0 s A).card ≤ 1 := by
        have hsub : (peelH 0 s A).card ≤ Fintype.card (Fin 0 → ℕ) := by
          have : peelH 0 s A ⊆ Finset.univ := Finset.subset_univ _
          exact (Finset.card_le_card this).trans (by simp)
        simpa using hsub
      omega
  | succ d ih =>
    cases d with
    | zero =>
      intro s A gap L
      by_cases hL : L = 0
      · subst hL
        simp only [peelDefect, ↓reduceIte, Nat.sub_zero]
        exact kroneckerPascal_rank_ge_of_subset K (fun u hu => by
          rw [mem_peelH] at hu; rw [mem_peelT]; exact ⟨hu.1, by omega, Nat.zero_le _⟩)
      · simp only [peelDefect, hL, ↓reduceIte]
        rw [peelH_card_one]
        let h1 := min s A + 1
        let b1 := min s (A + gap)
        let t1 := if L ≤ b1 then b1 + 1 - L else 0
        let R := min h1 t1
        have hpeel := kroneckerPascal_peel_rank_ge (d := 0) K
          (peelH 1 s A) (peelT 1 s (A + gap) L)
          (fun _ => h1) (fun _ => L) (fun _ => t1)
          (fun u => by
            rw [mem_peelH]
            simp only [vecW, vecU, Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, one_mul, h1]
            omega)
          (fun v => by
            rw [mem_peelT]
            simp only [vecW, vecU, vecV, Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, zero_add,
              one_mul, t1, b1]
            split_ifs <;> omega)
          R
          (fun _ => peelH 0 0 0) (fun _ => peelT 0 0 0 0)
          (fun r hr σ => by
            have hmem : σ ∈ peelH 0 0 0 := by rw [mem_peelH]; simp [vecW, vecU]
            have hlt : r < h1 := by dsimp only [R] at hr; omega
            exact ⟨fun _ => hlt, fun _ => hmem⟩)
          (fun r hr σ => by
            have hmem : σ ∈ peelT 0 0 0 0 := by rw [mem_peelT]; simp [vecW, vecU, vecV]
            have hlt : r < t1 := by dsimp only [R] at hr; omega
            exact ⟨fun _ => hlt, fun _ => hmem⟩)
        have hones : (∑ r ∈ Finset.range R, (kroneckerPascalMat K (peelH 0 0 0) (peelT 0 0 0 0)).rank) ≥ R := by
          have hr1 : 1 ≤ (kroneckerPascalMat K (peelH 0 0 0) (peelT 0 0 0 0)).rank := by
            have hc : (peelH 0 0 0).card = 1 := by
              rw [Finset.card_eq_one]
              refine ⟨Fin.elim0, ?_⟩
              ext u
              rw [mem_peelH, Finset.mem_singleton]
              exact ⟨fun _ => funext fun i => i.elim0, fun _ => by simp [vecW, vecU]⟩
            rw [← hc]
            exact kroneckerPascal_rank_ge_of_subset K (fun u hu => by
              rw [mem_peelH] at hu; rw [mem_peelT]; exact ⟨hu.1, hu.2, Nat.zero_le _⟩)
          calc
            R = ∑ _ ∈ Finset.range R, 1 := by simp
            _ ≤ ∑ _ ∈ Finset.range R, (kroneckerPascalMat K (peelH 0 0 0) (peelT 0 0 0 0)).rank :=
              Finset.sum_le_sum fun _ _ => hr1
        have hmin_eq : h1 - (h1 - t1) = R := by dsimp only [R]; omega
        rw [hmin_eq]
        exact hones.trans hpeel
    | succ d' =>
      intro s A gap L
      by_cases hL : L = 0
      · subst hL
        simp only [peelDefect, ↓reduceIte, Nat.sub_zero]
        exact kroneckerPascal_rank_ge_of_subset K (fun u hu => by
          rw [mem_peelH] at hu; rw [mem_peelT]; exact ⟨hu.1, by omega, Nat.zero_le _⟩)
      · simp only [peelDefect, hL, ↓reduceIte]
        let B := A + gap
        let R := min s (A / (d' + 2)) + 1
        have hd2 : 0 < d' + 2 := Nat.succ_pos (d' + 1)
        let h_fib (σ : Fin (d' + 1) → ℕ) : ℕ :=
          if vecW σ ≤ s ∧ vecU σ ≤ A then min (s - vecW σ) ((A - vecU σ) / (d' + 2)) + 1 else 0
        let a_fib (σ : Fin (d' + 1) → ℕ) : ℕ := L - (vecV σ + vecW σ)
        let b_fib (σ : Fin (d' + 1) → ℕ) : ℕ :=
          if vecW σ ≤ s ∧ vecU σ ≤ B then min (s - vecW σ) ((B - vecU σ) / (d' + 2)) + 1 else 0
        let t_fib (σ : Fin (d' + 1) → ℕ) : ℕ := b_fib σ - a_fib σ
        let Hr (r : ℕ) := peelH (d' + 1) (s - r) (A - (d' + 2) * r)
        let Tr (r : ℕ) := peelT (d' + 1) (s - r) (A - (d' + 2) * r + gap)
          (nextL (d' + 2) (s - r) (A - (d' + 2) * r + gap) L)
        have hH_iff : ∀ u : Fin (d' + 2) → ℕ, u ∈ peelH (d' + 2) s A ↔ u 0 < h_fib (Fin.tail u) := by
          intro u
          rw [mem_peelH]
          have hw := vecW_cons (u 0) (Fin.tail u)
          have hu := vecU_cons (u 0) (Fin.tail u)
          rw [Fin.cons_self_tail] at hw hu
          change vecU u = (d' + 2) * u 0 + vecU (Fin.tail u) at hu
          rw [hw, hu]
          dsimp only [h_fib]
          split_ifs with hc
          · rw [Nat.lt_succ_iff, le_min_iff, Nat.le_div_iff_mul_le hd2,
              Nat.mul_comm (u 0) (d' + 2)]
            omega
          · constructor
            · intro ⟨h1, h2⟩; exfalso; exact hc ⟨by omega, by omega⟩
            · intro h; omega
        have hT_iff : ∀ v : Fin (d' + 2) → ℕ,
            v ∈ peelT (d' + 2) s B L ↔
              a_fib (Fin.tail v) ≤ v 0 ∧ v 0 < a_fib (Fin.tail v) + t_fib (Fin.tail v) := by
          intro v
          rw [mem_peelT]
          have hw := vecW_cons (v 0) (Fin.tail v)
          have hu := vecU_cons (v 0) (Fin.tail v)
          have hv := vecV_cons (v 0) (Fin.tail v)
          rw [Fin.cons_self_tail] at hw hu hv
          change vecU v = (d' + 2) * v 0 + vecU (Fin.tail v) at hu
          rw [hw, hu, hv]
          dsimp only [t_fib, b_fib, a_fib]
          split_ifs with hc
          · constructor
            · rintro ⟨h1, h2, h3⟩
              have hdiv : v 0 ≤ (B - vecU (Fin.tail v)) / (d' + 2) :=
                (Nat.le_div_iff_mul_le hd2).mpr (by rw [Nat.mul_comm]; omega)
              omega
            · rintro ⟨h1, h2⟩
              have hle : v 0 ≤ min (s - vecW (Fin.tail v)) ((B - vecU (Fin.tail v)) / (d' + 2)) := by
                omega
              have hdiv := (le_min_iff.mp hle).2
              have hmul := (Nat.le_div_iff_mul_le hd2).mp hdiv
              rw [Nat.mul_comm] at hmul
              omega
          · constructor
            · rintro ⟨h1, h2, _⟩; exfalso; exact hc ⟨by omega, by omega⟩
            · rintro ⟨_, h2⟩; omega
        have hHr_iff : ∀ r < R, ∀ σ : Fin (d' + 1) → ℕ, σ ∈ Hr r ↔ r < h_fib σ := by
          intro r hr σ
          have hr1 : r ≤ s := by dsimp only [R] at hr; omega
          have hr2 : (d' + 2) * r ≤ A := by
            have hdiv : r ≤ A / (d' + 2) := by dsimp only [R] at hr; omega
            have hm := (Nat.le_div_iff_mul_le hd2).mp hdiv
            rw [Nat.mul_comm] at hm; exact hm
          dsimp only [Hr, h_fib]
          rw [mem_peelH]
          split_ifs with hc
          · rw [Nat.lt_succ_iff, le_min_iff, Nat.le_div_iff_mul_le hd2,
              Nat.mul_comm r (d' + 2)]
            omega
          · constructor
            · intro ⟨h1, h2⟩; exfalso; exact hc ⟨by omega, by omega⟩
            · intro h; omega
        have hTr_iff : ∀ r < R, ∀ σ : Fin (d' + 1) → ℕ, σ ∈ Tr r ↔ r < t_fib σ := by
          intro r hr σ
          have hr1 : r ≤ s := by dsimp only [R] at hr; omega
          have hr2 : (d' + 2) * r ≤ A := by
            have hdiv : r ≤ A / (d' + 2) := by dsimp only [R] at hr; omega
            have hm := (Nat.le_div_iff_mul_le hd2).mp hdiv
            rw [Nat.mul_comm] at hm; exact hm
          have hB' : A - (d' + 2) * r + gap = B - (d' + 2) * r := by dsimp only [B]; omega
          have hUV := vecU_add_vecV σ
          dsimp only [Tr, t_fib, b_fib, a_fib]
          rw [mem_peelT, hB', nextL_le_iff]
          split_ifs with hc
          · constructor
            · rintro ⟨hw, hu, hv1, hv2⟩
              have ha1 : L - (vecV σ + vecW σ) + r ≤ s - vecW σ := by omega
              have ha2 : (d' + 2) * (L - (vecV σ + vecW σ) + r) ≤ B - vecU σ := by
                by_cases hLV : vecV σ + vecW σ ≤ L
                · have hsub : (d' + 2) * (L - (vecV σ + vecW σ) + r) + (d' + 2) * (vecV σ + vecW σ) =
                      (d' + 2) * L + (d' + 2) * r := by
                    rw [← Nat.mul_add, Nat.add_right_comm, Nat.sub_add_cancel hLV, Nat.mul_add]
                  have hlin : (d' + 2) * (vecV σ + vecW σ) =
                      (d' + 2 + 1) * vecV σ + vecU σ := by
                    have : (d' + 2) * vecW σ = vecU σ + vecV σ := hUV.symm
                    linarith
                  omega
                · have hz : L - (vecV σ + vecW σ) = 0 := by omega
                  rw [hz, zero_add]; omega
              have hdiv : L - (vecV σ + vecW σ) + r ≤ (B - vecU σ) / (d' + 2) :=
                (Nat.le_div_iff_mul_le hd2).mpr (by rw [Nat.mul_comm]; exact ha2)
              omega
            · intro hlt
              have hle : L - (vecV σ + vecW σ) + r ≤
                  min (s - vecW σ) ((B - vecU σ) / (d' + 2)) := by omega
              obtain ⟨h1, h2⟩ := le_min_iff.mp hle
              have hmul := (Nat.le_div_iff_mul_le hd2).mp h2
              rw [Nat.mul_comm] at hmul
              have hrle : (d' + 2) * r ≤ (d' + 2) * (L - (vecV σ + vecW σ) + r) :=
                Nat.mul_le_mul_left _ (Nat.le_add_left r _)
              have hlin : (d' + 2) * (vecV σ + vecW σ) = (d' + 2 + 1) * vecV σ + vecU σ := by
                have : (d' + 2) * vecW σ = vecU σ + vecV σ := hUV.symm
                linarith
              refine ⟨by omega, by omega, by omega, ?_⟩
              by_cases hLV : vecV σ + vecW σ ≤ L
              · have hsub : (d' + 2) * (L - (vecV σ + vecW σ) + r) + (d' + 2) * (vecV σ + vecW σ) =
                    (d' + 2) * L + (d' + 2) * r := by
                  rw [← Nat.mul_add, Nat.add_right_comm, Nat.sub_add_cancel hLV, Nat.mul_add]
                omega
              · have hmulL : (d' + 2) * L ≤ (d' + 2) * (vecV σ + vecW σ) :=
                  Nat.mul_le_mul_left _ (by omega)
                omega
          · constructor
            · rintro ⟨hw, hu, _, _⟩; exfalso; exact hc ⟨by omega, by omega⟩
            · intro hlt; omega
        have hpeel := kroneckerPascal_peel_rank_ge (d := d' + 1) K
          (peelH (d' + 2) s A) (peelT (d' + 2) s B L)
          h_fib a_fib t_fib hH_iff hT_iff R Hr Tr hHr_iff hTr_iff
        have hih_sum :
            (∑ r ∈ Finset.range R,
              ((Hr r).card - peelDefect (d' + 1) (s - r) (A - (d' + 2) * r) gap
                (nextL (d' + 2) (s - r) (A - (d' + 2) * r + gap) L))) ≤
            ∑ r ∈ Finset.range R, (kroneckerPascalMat K (Hr r) (Tr r)).rank :=
          Finset.sum_le_sum fun r _ =>
            ih (s - r) (A - (d' + 2) * r) gap (nextL (d' + 2) (s - r) (A - (d' + 2) * r + gap) L)
        have hsub_sum :
            (∑ r ∈ Finset.range R, (Hr r).card) -
              (∑ r ∈ Finset.range R, peelDefect (d' + 1) (s - r) (A - (d' + 2) * r) gap
                (nextL (d' + 2) (s - r) (A - (d' + 2) * r + gap) L)) ≤
            ∑ r ∈ Finset.range R,
              ((Hr r).card - peelDefect (d' + 1) (s - r) (A - (d' + 2) * r) gap
                (nextL (d' + 2) (s - r) (A - (d' + 2) * r + gap) L)) := by
          have hadd :
              (∑ r ∈ Finset.range R, (Hr r).card) ≤
                (∑ r ∈ Finset.range R,
                  ((Hr r).card - peelDefect (d' + 1) (s - r) (A - (d' + 2) * r) gap
                    (nextL (d' + 2) (s - r) (A - (d' + 2) * r + gap) L))) +
                (∑ r ∈ Finset.range R, peelDefect (d' + 1) (s - r) (A - (d' + 2) * r) gap
                  (nextL (d' + 2) (s - r) (A - (d' + 2) * r + gap) L)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun r _ => by omega
          omega
        rw [peelH_card_succ (d' + 1) s A]
        exact (hsub_sum.trans hih_sum).trans hpeel

/-! ### 4. Base `p = 0 → 1` Region-III Dual Block Peeling (`regionIII_dual_rank_ge`) -/

/-- Dual Region-III row set `H ⊆ ℕ^D`: `W(u) ≤ s ∧ U(u) ≤ D * s - J - 1` (empty when `D * s ≤ J`). -/
def regionIII_H (D J s : ℕ) : Finset (Fin D → ℕ) :=
  if J < D * s then peelH D s (D * s - J - 1) else ∅

/-- Dual Region-III column set `T^c ⊆ ℕ^D`:
`W(v) ≤ s`, `T_max ≤ D * v 0 + V_tail(v)`, `lo + v 0 ≤ s + V_tail(v)`. -/
def regionIII_Tc (D m J s k : ℕ) : Finset (Fin (D + 1) → ℕ) :=
  let lo := J - k
  let Tmax := m + J - s - k
  (boundedBox (D + 1) s).filter fun v =>
    vecW v ≤ s ∧ Tmax ≤ (D + 1) * v 0 + vecV (Fin.tail v) ∧ lo + v 0 ≤ s + vecV (Fin.tail v)

/-- Initial lower-bound update `L_1` after peeling coordinate `0` of Region III. -/
def initL1 (D Tmax lo s1 : ℕ) : ℕ :=
  max (lo - s1) (if D * s1 < Tmax + D * lo then (Tmax + D * lo - D * s1 + D) / (D + 1) else 0)

theorem initL1_le_iff (D Tmax lo s1 V : ℕ) :
    initL1 D Tmax lo s1 ≤ V ↔ lo ≤ s1 + V ∧ Tmax + D * lo ≤ D * s1 + (D + 1) * V := by
  unfold initL1
  rw [max_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    split_ifs at h2 with hlt
    · have hc := (ceil_div_le_iff (num := Tmax + D * lo - D * s1) (d := D + 1) (V := V)
        (Nat.succ_pos D)).mp (by simpa only [Nat.add_sub_cancel] using h2)
      omega
    · omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    split_ifs with hlt
    · have hc := (ceil_div_le_iff (num := Tmax + D * lo - D * s1) (d := D + 1) (V := V)
        (Nat.succ_pos D)).mpr (by omega)
      simpa only [Nat.add_sub_cancel] using hc
    · exact Nat.zero_le V

/-- Closed-form Region-III peeling defect upper bound for `D = d + 1` (`d ≥ 0`). -/
def peelDefect0 (D m J s k : ℕ) : ℕ :=
  if J < D * s then
    let lo := J - k
    let Tmax := m + J - s - k
    let gap := J + 1 - Tmax
    let R := min s ((D * s - J - 1) / D) + 1
    ∑ r ∈ Finset.range R,
      peelDefect (D - 1) (s - r) (D * (s - r) - J - 1) gap (initL1 D Tmax lo (s - r))
  else 0

/-- **Region-III Base `p = 0 → 1` Dual Rank Lower Bound (`regionIII_dual_rank_ge`):**
For EVERY `d ≥ 0` (`D = d + 1`), EVERY Region-III block (`k < J`, `m ≤ s + k`), and EVERY field `K`:
`(regionIII_H (d + 1) J s).card - peelDefect0 (d + 1) m J s k ≤ rank_K((P^{⊗ (d+1)})_{H, T^c})`. -/
theorem regionIII_dual_rank_ge (d m J s k : ℕ) (K : Type*) [Field K]
    (hreg : m ≤ s + k) (hk : k < J) :
    (regionIII_H (d + 1) J s).card - peelDefect0 (d + 1) m J s k ≤
      (kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k)).rank := by
  classical
  let D := d + 1
  by_cases hJ : J < (d + 1) * s
  · have hJD : J < D * s := hJ
    have hHeq : regionIII_H (d + 1) J s = peelH D s (D * s - J - 1) := by
      simp [regionIII_H, hJ, D]
    have hDeq : peelDefect0 (d + 1) m J s k =
        ∑ r ∈ Finset.range (min s ((D * s - J - 1) / D) + 1),
          peelDefect d (s - r) (D * (s - r) - J - 1) (J + 1 - (m + J - s - k))
            (initL1 D (m + J - s - k) (J - k) (s - r)) := by
      simp [peelDefect0, hJ, D]
    rw [hHeq, hDeq]
    let lo := J - k
    let Tmax := m + J - s - k
    let gap := J + 1 - Tmax
    have hTmax_le : Tmax ≤ J := by dsimp only [Tmax]; omega
    let A0 := D * s - J - 1
    let R := min s (A0 / D) + 1
    let h_fib (σ : Fin d → ℕ) : ℕ :=
      if vecW σ ≤ s ∧ vecU σ ≤ A0 then min (s - vecW σ) ((A0 - vecU σ) / D) + 1 else 0
    let a_fib (σ : Fin d → ℕ) : ℕ :=
      if vecV σ < Tmax then (Tmax - vecV σ + d) / D else 0
    let b_fib (σ : Fin d → ℕ) : ℕ :=
      if vecW σ ≤ s ∧ lo ≤ s + vecV σ then min (s - vecW σ) (s + vecV σ - lo) + 1 else 0
    let t_fib (σ : Fin d → ℕ) : ℕ := b_fib σ - a_fib σ
    let Hr (r : ℕ) := peelH d (s - r) (D * (s - r) - J - 1)
    let Tr (r : ℕ) := peelT d (s - r) (D * (s - r) - J - 1 + gap) (initL1 D Tmax lo (s - r))
    have hH_iff : ∀ u : Fin D → ℕ, u ∈ peelH D s A0 ↔ u 0 < h_fib (Fin.tail u) := by
      intro u
      rw [mem_peelH]
      have hw := vecW_cons (u 0) (Fin.tail u)
      have hu := vecU_cons (u 0) (Fin.tail u)
      rw [Fin.cons_self_tail] at hw hu
      rw [hw, hu]
      dsimp only [h_fib, D]
      split_ifs with hc
      · rw [Nat.lt_succ_iff, le_min_iff, Nat.le_div_iff_mul_le (Nat.succ_pos d),
          Nat.mul_comm (u 0) (d + 1)]
        omega
      · constructor
        · intro ⟨h1, h2⟩; exfalso; exact hc ⟨by omega, by omega⟩
        · intro h; omega
    have hT_iff : ∀ v : Fin D → ℕ,
        v ∈ regionIII_Tc d m J s k ↔
          a_fib (Fin.tail v) ≤ v 0 ∧ v 0 < a_fib (Fin.tail v) + t_fib (Fin.tail v) := by
      intro v
      unfold regionIII_Tc
      rw [Finset.mem_filter]
      have hw := vecW_cons (v 0) (Fin.tail v)
      rw [Fin.cons_self_tail] at hw
      have hlo_iff : a_fib (Fin.tail v) ≤ v 0 ↔ Tmax ≤ D * v 0 + vecV (Fin.tail v) := by
        dsimp only [a_fib, D]
        split_ifs with hlt
        · have hc := ceil_div_le_iff (num := Tmax - vecV (Fin.tail v)) (d := d + 1) (V := v 0)
            (Nat.succ_pos d)
          simpa only [Nat.add_sub_cancel] using hc.trans (by omega)
        · constructor
          · intro _; omega
          · intro _; exact Nat.zero_le _
      dsimp only [t_fib, b_fib]
      constructor
      · rintro ⟨_, h1, h2, h3⟩
        rw [hw] at h1
        have ha : a_fib (Fin.tail v) ≤ v 0 := hlo_iff.mpr h2
        have hc : vecW (Fin.tail v) ≤ s ∧ lo ≤ s + vecV (Fin.tail v) := ⟨by omega, by omega⟩
        rw [ite_eq_left hc]
        exact ⟨ha, by omega⟩
      · rintro ⟨ha, hlt⟩
        split_ifs at hlt with hc
        · have h1 : vecW v ≤ s := by rw [hw]; omega
          have h2 : Tmax ≤ D * v 0 + vecV (Fin.tail v) := hlo_iff.mp ha
          have h3 : lo + v 0 ≤ s + vecV (Fin.tail v) := by omega
          exact ⟨mem_boundedBox_of_vecW_le h1, h1, h2, h3⟩
        · omega
    have hHr_iff : ∀ r < R, ∀ σ : Fin d → ℕ, σ ∈ Hr r ↔ r < h_fib σ := by
      intro r hr σ
      have hr1 : r ≤ s := by dsimp only [R] at hr; omega
      have hr2 : D * r ≤ A0 := by
        have hdiv : r ≤ A0 / D := by dsimp only [R] at hr; omega
        have hm := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mp hdiv
        rw [Nat.mul_comm] at hm; exact hm
      have hAeq : D * (s - r) - J - 1 = A0 - D * r := by
        dsimp only [A0]
        have hmul : D * (s - r) + D * r = D * s := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hr1]
        omega
      dsimp only [Hr, h_fib]
      rw [hAeq, mem_peelH]
      split_ifs with hc
      · rw [Nat.lt_succ_iff, le_min_iff, Nat.le_div_iff_mul_le (Nat.succ_pos d),
          Nat.mul_comm r D]
        omega
      · constructor
        · intro ⟨h1, h2⟩; exfalso; exact hc ⟨by omega, by omega⟩
        · intro h; omega
    have hTr_iff : ∀ r < R, ∀ σ : Fin d → ℕ, σ ∈ Tr r ↔ r < t_fib σ := by
      intro r hr σ
      have hr1 : r ≤ s := by dsimp only [R] at hr; omega
      have hr2 : D * r ≤ A0 := by
        have hdiv : r ≤ A0 / D := by dsimp only [R] at hr; omega
        have hm := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mp hdiv
        rw [Nat.mul_comm] at hm; exact hm
      have hBeq : D * (s - r) - J - 1 + gap = D * (s - r) - Tmax := by
        have hmul : D * (s - r) + D * r = D * s := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hr1]
        dsimp only [A0, gap] at hr2 ⊢
        omega
      have hUV : vecU σ + vecV σ = D * vecW σ := vecU_add_vecV σ
      have hD1V : (D + 1) * vecV σ = D * vecV σ + vecV σ := by ring
      have ha_le (u : ℕ) : a_fib σ ≤ u ↔ Tmax ≤ D * u + vecV σ := by
        dsimp only [a_fib, D]
        split_ifs with hlt
        · have hc := ceil_div_le_iff (num := Tmax - vecV σ) (d := d + 1) (V := u) (Nat.succ_pos d)
          simpa only [Nat.add_sub_cancel] using hc.trans (by omega)
        · exact ⟨fun _ => by omega, fun _ => Nat.zero_le _⟩
      dsimp only [Tr, t_fib, b_fib]
      rw [mem_peelT, hBeq, initL1_le_iff]
      split_ifs with hc
      · constructor
        · rintro ⟨hw, hu, hlo1, hlo2⟩
          have h1 : a_fib σ + r ≤ s - vecW σ := by
            have hle : a_fib σ ≤ s - r - vecW σ := by
              rw [ha_le]
              have hmul : D * (s - r - vecW σ) + D * vecW σ = D * (s - r) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hw]
              omega
            omega
          have h2 : a_fib σ + r ≤ s + vecV σ - lo := by
            have hle : a_fib σ ≤ (s - r) + vecV σ - lo := by
              rw [ha_le]
              have hmul : D * ((s - r) + vecV σ - lo) + D * lo = D * (s - r) + D * vecV σ := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hlo1, Nat.mul_add]
              omega
            omega
          omega
        · intro hlt
          have hle : a_fib σ + r ≤ min (s - vecW σ) (s + vecV σ - lo) := by omega
          obtain ⟨h1, h2⟩ := le_min_iff.mp hle
          have hw : vecW σ ≤ s - r := by omega
          have hlo1 : lo ≤ (s - r) + vecV σ := by omega
          have ha1 := (ha_le (s - r - vecW σ)).mp (by omega)
          have ha2 := (ha_le ((s - r) + vecV σ - lo)).mp (by omega)
          have hmul1 : D * (s - r - vecW σ) + D * vecW σ = D * (s - r) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hw]
          have hmul2 : D * ((s - r) + vecV σ - lo) + D * lo = D * (s - r) + D * vecV σ := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hlo1, Nat.mul_add]
          refine ⟨hw, by omega, hlo1, by omega⟩
      · constructor
        · rintro ⟨hw, _, hlo1, _⟩; exfalso; exact hc ⟨by omega, by omega⟩
        · intro hlt; omega
    have hpeel := kroneckerPascal_peel_rank_ge (d := d) K
      (peelH D s A0) (regionIII_Tc d m J s k)
      h_fib a_fib t_fib hH_iff hT_iff R Hr Tr hHr_iff hTr_iff
    have hih_sum :
        (∑ r ∈ Finset.range R,
          ((Hr r).card - peelDefect d (s - r) (D * (s - r) - J - 1) gap (initL1 D Tmax lo (s - r)))) ≤
        ∑ r ∈ Finset.range R, (kroneckerPascalMat K (Hr r) (Tr r)).rank :=
      Finset.sum_le_sum fun r _ =>
        peelSlice_rank_ge d K (s - r) (D * (s - r) - J - 1) gap (initL1 D Tmax lo (s - r))
    have hsub_sum :
        (∑ r ∈ Finset.range R, (Hr r).card) -
          (∑ r ∈ Finset.range R,
            peelDefect d (s - r) (D * (s - r) - J - 1) gap (initL1 D Tmax lo (s - r))) ≤
        ∑ r ∈ Finset.range R,
          ((Hr r).card - peelDefect d (s - r) (D * (s - r) - J - 1) gap (initL1 D Tmax lo (s - r))) := by
      have hadd :
          (∑ r ∈ Finset.range R, (Hr r).card) ≤
            (∑ r ∈ Finset.range R,
              ((Hr r).card - peelDefect d (s - r) (D * (s - r) - J - 1) gap
                (initL1 D Tmax lo (s - r)))) +
            (∑ r ∈ Finset.range R,
              peelDefect d (s - r) (D * (s - r) - J - 1) gap (initL1 D Tmax lo (s - r))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun r _ => by omega
      omega
    have hcard_eq : (peelH D s A0).card = ∑ r ∈ Finset.range R, (Hr r).card := by
      rw [peelH_card_succ d s A0]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : r ≤ s := by
        dsimp only [R] at hr
        exact Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (min_le_left _ _)
      have hmul : D * (s - r) + D * r = D * s := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hr1]
      have hAeq : D * (s - r) - J - 1 = A0 - D * r := by dsimp only [A0]; omega
      dsimp only [Hr]
      rw [hAeq]
    rw [hcard_eq]
    exact (hsub_sum.trans hih_sum).trans hpeel
  · have hHeq : regionIII_H (d + 1) J s = ∅ := by simp [regionIII_H, hJ]
    rw [hHeq, Finset.card_empty, Nat.zero_sub]
    exact Nat.zero_le _

end

end ProximityPrize.SubmissionLower.PeelCore
