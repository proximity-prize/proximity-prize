import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import Mathlib.FieldTheory.Finite.Basic

-- Source unit B6401ResultantOrd.lean
section UnitOfB6401ResultantOrd
set_option Elab.async false
set_option maxHeartbeats 800000

/-!
# Exact weighted Sylvester resultant order bounds (`res_ord_exact` and `res_ord_weighted`)

Proves the universal Sylvester determinant valuation lower bound over any commutative ring `R`
(applied to `R = K[s]` at `s = 0`) using only the Leibniz expansion of `Polynomial.sylvester`:

If `f(s, V) = ∑_{i=0}^{d_f} a_i(s) V^i` satisfies `s^{max(0, m_f - w·i)} ∣ a_i(s)` and
`g(s, V) = ∑_{j=0}^{d_g} b_j(s) V^j` satisfies `s^{max(0, m_g - w·j)} ∣ b_j(s)`, then
`s^{resOrdWeighted d_f m_f d_g m_g w} ∣ Polynomial.resultant f g d_f d_g`.

Zero Puiseux series or Newton polygons required!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401ResultantOrd

open Polynomial Matrix
open scoped BigOperators

/-- Step gain `max(0, m - w·i) - max(0, m - w·(i + 1))` in `ℕ`. -/
def stepGain (m w i : ℕ) : ℕ :=
  (m - w * i) - (m - w * (i + 1))

lemma stepGain_sum (m w k : ℕ) :
    ∑ i ∈ Finset.range k, stepGain m w i = m - (m - w * k) := by
  induction k with
  | zero => simp [stepGain]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      unfold stepGain
      have h1 : m - w * (k + 1) ≤ m - w * k := Nat.sub_le_sub_left (Nat.mul_le_mul_left w (Nat.le_succ k)) m
      have h2 : m - w * k ≤ m := Nat.sub_le m (w * k)
      omega

lemma max_sub_eq_sub_sum_stepGain (m w k : ℕ) :
    m - w * k + ∑ i ∈ Finset.range k, stepGain m w i = m := by
  rw [stepGain_sum]
  have : m - w * k ≤ m := Nat.sub_le m (w * k)
  omega

/-- List of all `2 * d_f * d_g` gains sorted in descending order. -/
def allGainsSorted (df mf dg mg w : ℕ) : List ℕ :=
  let gf : List ℕ := (List.range df).flatMap fun i => List.replicate dg (stepGain mf w i)
  let gg : List ℕ := (List.range dg).flatMap fun j => List.replicate df (stepGain mg w j)
  (gf ++ gg).mergeSort (· ≥ ·)

/-- Exact weighted resultant order lower bound `d_g·m_f + d_f·m_g - sum(top d_f·d_g gains)`. -/
def resOrdWeighted (df mf dg mg w : ℕ) : ℕ :=
  if df = 0 then dg * mf
  else if dg = 0 then df * mg
  else dg * mf + df * mg - ((allGainsSorted df mf dg mg w).take (df * dg)).sum

/-- Exact unweighted (`w = 1`) resultant order lower bound in closed form.
Note: add `(df - mf) * (dg - mg)` BEFORE subtracting `df * dg` so `ℕ` subtraction never truncates! -/
def resOrdExact (df mf dg mg : ℕ) : ℕ :=
  if df = 0 then dg * mf
  else if dg = 0 then df * mg
  else dg * mf + df * mg + (df - mf) * (dg - mg) - df * dg

private lemma list_flatMap_sublist {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, (f x).Sublist (g x)) : (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      exact (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp [List.flatMap_cons, List.sum_append, ih]

/-- The sum of any `k`-element sub-multiset of `l` is at most the sum of the top `k` elements of
`l.mergeSort (· ≥ ·)`. -/
lemma sum_sublist_le_sum_take_sorted {s l : List ℕ} (hsub : s.Sublist l) :
    s.sum ≤ ((l.mergeSort (· ≥ ·)).take s.length).sum := by
  have hperm : (l.mergeSort (· ≥ ·)).Perm l := List.mergeSort_perm l (· ≥ ·)
  have hsorted : (l.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
    List.pairwise_mergeSort' (· ≥ ·) l
  have haux : ∀ (L : List ℕ), L.Pairwise (· ≥ ·) →
      ∀ (S : Multiset ℕ), S ≤ (L : Multiset ℕ) → S.sum ≤ (L.take (Multiset.card S)).sum := by
    intro L hL
    induction L with
    | nil =>
        intro S hS
        have : S = 0 := Multiset.le_zero.mp hS
        simp [this]
    | cons a t ih =>
        intro S hS
        have ht : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hL).2
        have ha : ∀ x ∈ t, a ≥ x := (List.pairwise_cons.mp hL).1
        by_cases hS0 : S = 0
        · simp [hS0]
        · by_cases haS : a ∈ S
          · obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem haS
            have hS'le : S' ≤ (t : Multiset ℕ) := by
              rw [← Multiset.cons_le_cons_iff a]
              exact hS
            have hcard : Multiset.card (a ::ₘ S') = Multiset.card S' + 1 := Multiset.card_cons a S'
            rw [hcard, List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
            exact Nat.add_le_add_left (ih ht S' hS'le) a
          · obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hS0
            obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hb
            have hSle_t : b ::ₘ S' ≤ (t : Multiset ℕ) := by
              have hle : ∀ x, Multiset.count x (b ::ₘ S') ≤ Multiset.count x (t : Multiset ℕ) := by
                intro x
                have hcx := Multiset.le_iff_count.mp hS x
                change Multiset.count x (b ::ₘ S') ≤ Multiset.count x (a ::ₘ (t : Multiset ℕ)) at hcx
                by_cases hxa : x = a
                · subst hxa
                  have h0 : Multiset.count x (b ::ₘ S') = 0 := Multiset.count_eq_zero.mpr haS
                  omega
                · rw [Multiset.count_cons_of_ne hxa] at hcx
                  exact hcx
              exact Multiset.le_iff_count.mpr hle
            have hS'le_t : S' ≤ (t : Multiset ℕ) := (Multiset.le_cons_self S' b).trans hSle_t
            have hb_mem_t : b ∈ t := by
              have : b ∈ (t : Multiset ℕ) := Multiset.mem_of_le hSle_t (Multiset.mem_cons_self b S')
              simpa using this
            have hba : b ≤ a := ha b hb_mem_t
            have hcard : Multiset.card (b ::ₘ S') = Multiset.card S' + 1 := Multiset.card_cons b S'
            rw [hcard, List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
            exact Nat.add_le_add hba (ih ht S' hS'le_t)
  have hle : (s : Multiset ℕ) ≤ ((l.mergeSort (· ≥ ·)) : Multiset ℕ) := by
    rw [Multiset.coe_eq_coe.mpr hperm]
    exact Multiset.coe_le.mpr hsub.subperm
  simpa using haux (l.mergeSort (· ≥ ·)) hsorted (s : Multiset ℕ) hle

/-- Every valid Sylvester permutation tuple `(i_r, j_{r'})` with `0 ≤ i_r ≤ d_f`, `0 ≤ j_{r'} ≤ d_g`,
and `∑ i_r + ∑ j_{r'} = d_f · d_g` satisfies
`∑ (m_f - w·i_r) + ∑ (m_g - w·j_{r'}) ≥ resOrdWeighted d_f m_f d_g m_g w`. -/
theorem sylvester_tuple_val_ge (df mf dg mg w : ℕ)
    (ir : Fin dg → ℕ) (jr : Fin df → ℕ)
    (hi : ∀ r, ir r ≤ df) (hj : ∀ r', jr r' ≤ dg)
    (hsum : (∑ r : Fin dg, ir r) + (∑ r' : Fin df, jr r') = df * dg) :
    resOrdWeighted df mf dg mg w ≤
      (∑ r : Fin dg, (mf - w * ir r)) + (∑ r' : Fin df, (mg - w * jr r')) := by
  by_cases hdf : df = 0
  · subst hdf
    simp only [resOrdWeighted, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hi0 : ∀ r : Fin dg, ir r = 0 := fun r => Nat.eq_zero_of_le_zero (hi r)
    simp [hi0]
  by_cases hdg : dg = 0
  · subst hdg
    simp only [resOrdWeighted, hdf, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have hj0 : ∀ r' : Fin df, jr r' = 0 := fun r' => Nat.eq_zero_of_le_zero (hj r')
    simp [hj0]
  unfold resOrdWeighted
  simp only [hdf, hdg, ↓reduceIte]
  have hEqF : (∑ r : Fin dg, (mf - w * ir r)) +
      (∑ r : Fin dg, ∑ u ∈ Finset.range (ir r), stepGain mf w u) = dg * mf := by
    rw [← Finset.sum_add_distrib]
    simp_rw [max_sub_eq_sub_sum_stepGain]
    simp
  have hEqG : (∑ r' : Fin df, (mg - w * jr r')) +
      (∑ r' : Fin df, ∑ v ∈ Finset.range (jr r'), stepGain mg w v) = df * mg := by
    rw [← Finset.sum_add_distrib]
    simp_rw [max_sub_eq_sub_sum_stepGain]
    simp
  let sF : List ℕ := (List.range df).flatMap fun u =>
    List.replicate ((Finset.univ.filter fun r : Fin dg => u < ir r).card) (stepGain mf w u)
  let sG : List ℕ := (List.range dg).flatMap fun v =>
    List.replicate ((Finset.univ.filter fun r' : Fin df => v < jr r').card) (stepGain mg w v)
  let gF : List ℕ := (List.range df).flatMap fun u => List.replicate dg (stepGain mf w u)
  let gG : List ℕ := (List.range dg).flatMap fun v => List.replicate df (stepGain mg w v)
  have hsubF : sF.Sublist gF := list_flatMap_sublist fun u _ =>
    (List.replicate_sublist_replicate _).mpr (by
      have := Finset.card_le_univ (Finset.univ.filter fun r : Fin dg => u < ir r)
      simpa using this)
  have hsubG : sG.Sublist gG := list_flatMap_sublist fun v _ =>
    (List.replicate_sublist_replicate _).mpr (by
      have := Finset.card_le_univ (Finset.univ.filter fun r' : Fin df => v < jr r')
      simpa using this)
  have hsub : (sF ++ sG).Sublist (gF ++ gG) := hsubF.append hsubG
  have hlenF : sF.length = ∑ r : Fin dg, ir r := by
    have h1 : sF.length = ∑ u ∈ Finset.range df, (Finset.univ.filter fun r : Fin dg => u < ir r).card := by
      simp only [sF, List.length_flatMap, List.length_replicate]
      exact list_sum_map_range df _
    rw [h1]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    have : (∑ u ∈ Finset.range df, if u < ir r then 1 else 0) = (Finset.range (ir r)).card := by
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_of_lt_of_le h (hi r), h⟩
    rw [this, Finset.card_range]
  have hlenG : sG.length = ∑ r' : Fin df, jr r' := by
    have h1 : sG.length = ∑ v ∈ Finset.range dg, (Finset.univ.filter fun r' : Fin df => v < jr r').card := by
      simp only [sG, List.length_flatMap, List.length_replicate]
      exact list_sum_map_range dg _
    rw [h1]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r' _
    have : (∑ v ∈ Finset.range dg, if v < jr r' then 1 else 0) = (Finset.range (jr r')).card := by
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_of_lt_of_le h (hj r'), h⟩
    rw [this, Finset.card_range]
  have hsumF : sF.sum = ∑ r : Fin dg, ∑ u ∈ Finset.range (ir r), stepGain mf w u := by
    have h1 : sF.sum = ∑ u ∈ Finset.range df,
        (Finset.univ.filter fun r : Fin dg => u < ir r).card * stepGain mf w u := by
      rw [show sF.sum = ((List.range df).map fun u =>
            (List.replicate ((Finset.univ.filter fun r : Fin dg => u < ir r).card) (stepGain mf w u)).sum).sum from
          list_sum_flatMap _ _]
      simp only [List.sum_replicate, smul_eq_mul]
      exact list_sum_map_range df _
    rw [h1]
    have h2 : ∀ u, (Finset.univ.filter fun r : Fin dg => u < ir r).card * stepGain mf w u =
        ∑ r : Fin dg, if u < ir r then stepGain mf w u else 0 := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    simp_rw [h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hi r), h⟩⟩
  have hsumG : sG.sum = ∑ r' : Fin df, ∑ v ∈ Finset.range (jr r'), stepGain mg w v := by
    have h1 : sG.sum = ∑ v ∈ Finset.range dg,
        (Finset.univ.filter fun r' : Fin df => v < jr r').card * stepGain mg w v := by
      rw [show sG.sum = ((List.range dg).map fun v =>
            (List.replicate ((Finset.univ.filter fun r' : Fin df => v < jr r').card) (stepGain mg w v)).sum).sum from
          list_sum_flatMap _ _]
      simp only [List.sum_replicate, smul_eq_mul]
      exact list_sum_map_range dg _
    rw [h1]
    have h2 : ∀ v, (Finset.univ.filter fun r' : Fin df => v < jr r').card * stepGain mg w v =
        ∑ r' : Fin df, if v < jr r' then stepGain mg w v else 0 := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    simp_rw [h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r' _
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hj r'), h⟩⟩
  have hbound := sum_sublist_le_sum_take_sorted hsub
  rw [List.length_append, hlenF, hlenG, hsum, List.sum_append, hsumF, hsumG] at hbound
  change (∑ r : Fin dg, ∑ u ∈ Finset.range (ir r), stepGain mf w u) +
      (∑ r' : Fin df, ∑ v ∈ Finset.range (jr r'), stepGain mg w v) ≤
      ((allGainsSorted df mf dg mg w).take (df * dg)).sum at hbound
  omega

/-- **Main Sylvester Resultant Valuation Theorem (over any commutative ring `R` and any `t ∈ R`):**
If `f, g ∈ R[V]` satisfy `t^{m_f - w·i} ∣ f.coeff i` and `t^{m_g - w·j} ∣ g.coeff j`, then
`t^{resOrdWeighted d_f m_f d_g m_g w} ∣ Polynomial.resultant f g d_f d_g`! -/
theorem pow_dvd_resultant_of_weighted_ord {R : Type*} [CommRing R] (t : R)
    (f g : R[X]) (df mf dg mg w : ℕ)
    (hfd : f.natDegree ≤ df) (hgd : g.natDegree ≤ dg)
    (hf : ∀ i, t ^ (mf - w * i) ∣ f.coeff i)
    (hg : ∀ j, t ^ (mg - w * j) ∣ g.coeff j) :
    t ^ resOrdWeighted df mf dg mg w ∣ Polynomial.resultant f g df dg := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  by_cases hzero : ∃ j : Fin (df + dg), Polynomial.sylvester f g df dg (σ j) j = 0
  · obtain ⟨j, hj⟩ := hzero
    have h0 : (∏ i : Fin (df + dg), Polynomial.sylvester f g df dg (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [h0]
    exact dvd_zero _
  · push Not at hzero
    let jr : Fin df → ℕ := fun r' => (σ (Fin.castAdd dg r')).val - r'.val
    let ir : Fin dg → ℕ := fun r => (σ (Fin.natAdd df r)).val - r.val
    have hbounds :
      (∀ r' : Fin df, r'.val ≤ (σ (Fin.castAdd dg r')).val ∧
        (σ (Fin.castAdd dg r')).val ≤ r'.val + dg ∧
        Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r') = g.coeff (jr r')) ∧
      (∀ r : Fin dg, r.val ≤ (σ (Fin.natAdd df r)).val ∧
        (σ (Fin.natAdd df r)).val ≤ r.val + df ∧
        Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r) = f.coeff (ir r)) := by
      constructor
      · intro r'
        have hne := hzero (Fin.castAdd dg r')
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne ⊢
        split_ifs at hne ⊢ with hc
        · exact ⟨hc.1, hc.2, rfl⟩
        · exact absurd rfl hne
      · intro r
        have hne := hzero (Fin.natAdd df r)
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne ⊢
        split_ifs at hne ⊢ with hc
        · exact ⟨hc.1, hc.2, rfl⟩
        · exact absurd rfl hne
    have hi : ∀ r, ir r ≤ df := fun r => by
      have h1 := (hbounds.2 r).1; have h2 := (hbounds.2 r).2.1; dsimp [ir]; omega
    have hj : ∀ r', jr r' ≤ dg := fun r' => by
      have h1 := (hbounds.1 r').1; have h2 := (hbounds.1 r').2.1; dsimp [jr]; omega
    have hsum : (∑ r : Fin dg, ir r) + (∑ r' : Fin df, jr r') = df * dg := by
      have hperm_sum : ∑ k : Fin (df + dg), (σ k).val = ∑ k : Fin (df + dg), k.val :=
        Equiv.sum_comp σ (fun k : Fin (df + dg) => k.val)
      have hsplit_σ : ∑ k : Fin (df + dg), (σ k).val =
          (∑ r' : Fin df, (σ (Fin.castAdd dg r')).val) +
          (∑ r : Fin dg, (σ (Fin.natAdd df r)).val) := Fin.sum_univ_add _
      have hsplit_id : ∑ k : Fin (df + dg), k.val =
          (∑ r' : Fin df, r'.val) + (∑ r : Fin dg, (df + r.val)) := by
        rw [Fin.sum_univ_add]; rfl
      have hG : (∑ r' : Fin df, jr r') + (∑ r' : Fin df, r'.val) =
          ∑ r' : Fin df, (σ (Fin.castAdd dg r')).val := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r' _
        have h1 := (hbounds.1 r').1; dsimp [jr]; omega
      have hF : (∑ r : Fin dg, ir r) + (∑ r : Fin dg, r.val) =
          ∑ r : Fin dg, (σ (Fin.natAdd df r)).val := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        have h1 := (hbounds.2 r).1; dsimp [ir]; omega
      have hadd_id : ∑ r : Fin dg, (df + r.val) = dg * df + ∑ r : Fin dg, r.val := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hcomm : dg * df = df * dg := mul_comm dg df
      omega
    have hdvd_prod : t ^ ((∑ r : Fin dg, (mf - w * ir r)) + (∑ r' : Fin df, (mg - w * jr r'))) ∣
        ∏ j : Fin (df + dg), Polynomial.sylvester f g df dg (σ j) j := by
      rw [Fin.prod_univ_add, add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
      apply mul_dvd_mul
      · apply Finset.prod_dvd_prod_of_dvd
        intro r' _
        simpa [(hbounds.1 r').2.2] using hg (jr r')
      · apply Finset.prod_dvd_prod_of_dvd
        intro r _
        simpa [(hbounds.2 r).2.2] using hf (ir r)
    exact (pow_dvd_pow t (sylvester_tuple_val_ge df mf dg mg w ir jr hi hj hsum)).trans hdvd_prod

/-- **Exact unweighted (`w = 1`) Sylvester Resultant Valuation Theorem (with `+(df - mf)*(dg - mg)`!):**
If `t^{mf - i} ∣ f.coeff i` and `t^{mg - j} ∣ g.coeff j`, then
`t^{resOrdExact df mf dg mg} ∣ Polynomial.resultant f g df dg`!
Uses the exact Sylvester permutation identity `(k - a)^2 + a*b ≥ a*b` on the top `a + b` rows! -/
theorem pow_dvd_resultant_exact {R : Type*} [CommRing R] (t : R)
    (f g : R[X]) (df mf dg mg : ℕ)
    (hfd : f.natDegree ≤ df) (hgd : g.natDegree ≤ dg)
    (hf : ∀ i, t ^ (mf - i) ∣ f.coeff i)
    (hg : ∀ j, t ^ (mg - j) ∣ g.coeff j) :
    t ^ resOrdExact df mf dg mg ∣ Polynomial.resultant f g df dg := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  by_cases hzero : ∃ j : Fin (df + dg), Polynomial.sylvester f g df dg (σ j) j = 0
  · obtain ⟨j, hj⟩ := hzero
    have h0 : (∏ i : Fin (df + dg), Polynomial.sylvester f g df dg (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [h0]
    exact dvd_zero _
  · push Not at hzero
    let jr : Fin df → ℕ := fun r' => (σ (Fin.castAdd dg r')).val - r'.val
    let ir : Fin dg → ℕ := fun r => (σ (Fin.natAdd df r)).val - r.val
    have hbounds :
      (∀ r' : Fin df, r'.val ≤ (σ (Fin.castAdd dg r')).val ∧
        (σ (Fin.castAdd dg r')).val ≤ r'.val + dg ∧
        Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r') = g.coeff (jr r')) ∧
      (∀ r : Fin dg, r.val ≤ (σ (Fin.natAdd df r)).val ∧
        (σ (Fin.natAdd df r)).val ≤ r.val + df ∧
        Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r) = f.coeff (ir r)) := by
      constructor
      · intro r'
        have hne := hzero (Fin.castAdd dg r')
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne ⊢
        split_ifs at hne ⊢ with hc
        · exact ⟨hc.1, hc.2, rfl⟩
        · exact absurd rfl hne
      · intro r
        have hne := hzero (Fin.natAdd df r)
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne ⊢
        split_ifs at hne ⊢ with hc
        · exact ⟨hc.1, hc.2, rfl⟩
        · exact absurd rfl hne
    have hsum : (∑ r : Fin dg, ir r) + (∑ r' : Fin df, jr r') = df * dg := by
      have hperm_sum : ∑ k : Fin (df + dg), (σ k).val = ∑ k : Fin (df + dg), k.val :=
        Equiv.sum_comp σ (fun k : Fin (df + dg) => k.val)
      have hsplit_σ : ∑ k : Fin (df + dg), (σ k).val =
          (∑ r' : Fin df, (σ (Fin.castAdd dg r')).val) +
          (∑ r : Fin dg, (σ (Fin.natAdd df r)).val) := Fin.sum_univ_add _
      have hsplit_id : ∑ k : Fin (df + dg), k.val =
          (∑ r' : Fin df, r'.val) + (∑ r : Fin dg, (df + r.val)) := by
        rw [Fin.sum_univ_add]; rfl
      have hG : (∑ r' : Fin df, jr r') + (∑ r' : Fin df, r'.val) =
          ∑ r' : Fin df, (σ (Fin.castAdd dg r')).val := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r' _
        have h1 := (hbounds.1 r').1; dsimp [jr]; omega
      have hF : (∑ r : Fin dg, ir r) + (∑ r : Fin dg, r.val) =
          ∑ r : Fin dg, (σ (Fin.natAdd df r)).val := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        have h1 := (hbounds.2 r).1; dsimp [ir]; omega
      have hadd_id : ∑ r : Fin dg, (df + r.val) = dg * df + ∑ r : Fin dg, r.val := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hcomm : dg * df = df * dg := mul_comm dg df
      omega
    have hdvd_prod : t ^ ((∑ r : Fin dg, (mf - ir r)) + (∑ r' : Fin df, (mg - jr r'))) ∣
        ∏ j : Fin (df + dg), Polynomial.sylvester f g df dg (σ j) j := by
      rw [Fin.prod_univ_add, add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
      apply mul_dvd_mul
      · apply Finset.prod_dvd_prod_of_dvd; intro r' _
        simpa [(hbounds.1 r').2.2] using hg (jr r')
      · apply Finset.prod_dvd_prod_of_dvd; intro r _
        simpa [(hbounds.2 r).2.2] using hf (ir r)
    have hexp : resOrdExact df mf dg mg ≤ (∑ r : Fin dg, (mf - ir r)) + (∑ r' : Fin df, (mg - jr r')) := by
      by_cases hdf : df = 0
      · subst hdf; simp only [resOrdExact, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        have hi0 : ∀ r : Fin dg, ir r = 0 := fun r => by
          have h1 := (hbounds.2 r).1; have h2 := (hbounds.2 r).2.1; dsimp [ir]; omega
        simp [hi0]
      by_cases hdg : dg = 0
      · subst hdg; simp only [resOrdExact, hdf, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
        have hj0 : ∀ r' : Fin df, jr r' = 0 := fun r' => by
          have h1 := (hbounds.1 r').1
          have h2 := (hbounds.1 r').2.1
          change (σ (Fin.castAdd 0 r')).val - r'.val = 0
          omega
        simp [hj0]
      unfold resOrdExact; simp only [hdf, hdg, ↓reduceIte]
      have hZ_split : ((∑ r : Fin dg, (mf - ir r)) + (∑ r' : Fin df, (mg - jr r')) : ℤ) =
          (dg * mf + df * mg - df * dg : ℤ) +
          ((∑ r : Fin dg, (ir r - mf)) + (∑ r' : Fin df, (jr r' - mg)) : ℤ) := by
        have hF : (∑ r : Fin dg, ((mf - ir r : ℕ) : ℤ)) - (∑ r : Fin dg, ((ir r - mf : ℕ) : ℤ)) =
            (dg : ℤ) * mf - ∑ r : Fin dg, (ir r : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          have : ∀ r : Fin dg, ((mf - ir r : ℕ) : ℤ) - ((ir r - mf : ℕ) : ℤ) = (mf : ℤ) - ir r := fun r => by omega
          simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hG : (∑ r' : Fin df, ((mg - jr r' : ℕ) : ℤ)) - (∑ r' : Fin df, ((jr r' - mg : ℕ) : ℤ)) =
            (df : ℤ) * mg - ∑ r' : Fin df, (jr r' : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          have : ∀ r' : Fin df, ((mg - jr r' : ℕ) : ℤ) - ((jr r' - mg : ℕ) : ℤ) = (mg : ℤ) - jr r' := fun r' => by omega
          simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsumZ : (∑ r : Fin dg, (ir r : ℤ)) + (∑ r' : Fin df, (jr r' : ℤ)) = (df : ℤ) * dg := by
          exact_mod_cast hsum
        push_cast at hF hG ⊢; linarith only [hF, hG, hsumZ]
      by_cases hsmall : mf < df ∧ mg < dg
      · rcases hsmall with ⟨hmf, hmg⟩
        let a := df - mf
        let b := dg - mg
        let Aset := Finset.univ.filter fun r' : Fin df => mf + mg ≤ (σ (Fin.castAdd dg r')).val
        let Bset := Finset.univ.filter fun r : Fin dg => mf + mg ≤ (σ (Fin.natAdd df r)).val
        let Top := Finset.univ.filter fun i : Fin (df + dg) => mf + mg ≤ i.val
        have hcard_top : Top.card = a + b := by
          have : Top = (Finset.Ico (mf + mg) (df + dg)).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
            ext i; simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
            constructor
            · intro h; exact ⟨i.val, ⟨h, i.isLt⟩, rfl⟩
            · rintro ⟨v, ⟨hv, _⟩, rfl⟩; exact hv
          rw [this, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Nat.card_Ico]; omega
        have hsum_top : 2 * (∑ i ∈ Top, i.val) = (a + b) * (2 * (mf + mg) + (a + b) - 1) := by
          have hbij : ∑ i ∈ Top, i.val = ∑ t ∈ Finset.range (a + b), (mf + mg + t) := by
            refine Finset.sum_bij (fun i _ => i.val - (mf + mg)) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_range]; have h1 := (Finset.mem_filter.mp hi).2; dsimp only [a, b]; omega
            · intro i1 hi1 i2 hi2 h; apply Fin.ext
              have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2; omega
            · intro t ht; rw [Finset.mem_range] at ht
              refine ⟨⟨mf + mg + t, by dsimp only [a, b] at ht; omega⟩, ?_, by simp⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
            · intro i hi; have h1 := (Finset.mem_filter.mp hi).2; omega
          rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
          have htri : 2 * ∑ t ∈ Finset.range (a + b), t = (a + b) * (a + b - 1) := by
            have := Finset.sum_range_id_mul_two (a + b); linarith only [this]
          have h1 : 1 ≤ a + b := by dsimp only [a, b]; omega
          have h2 : 1 ≤ 2 * (mf + mg) + (a + b) := by omega
          zify [h1, h2] at htri ⊢
          nlinarith only [htri]
        let Pre := Finset.univ.filter fun j : Fin (df + dg) => mf + mg ≤ (σ j).val
        have hPre_eq : Pre = Aset.image (Fin.castAdd dg) ∪ Bset.image (Fin.natAdd df) := by
          ext j; induction j using Fin.addCases with
          | left r' =>
              simp only [Pre, Aset, Bset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · intro h; left; exact ⟨r', h, rfl⟩
              · rintro (⟨r'', hr'', heq⟩ | ⟨r, _, heq⟩)
                · have : r'' = r' := Fin.castAdd_injective df dg heq; subst this; exact hr''
                · exfalso; have := congrArg Fin.val heq; simp at this; omega
          | right r =>
              simp only [Pre, Aset, Bset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · intro h; right; exact ⟨r, h, rfl⟩
              · rintro (⟨r', _, heq⟩ | ⟨r'', hr'', heq⟩)
                · exfalso; have := congrArg Fin.val heq; simp at this; omega
                · have : r'' = r := Fin.natAdd_injective dg df heq; subst this; exact hr''
        have hPre_disj : Disjoint (Aset.image (Fin.castAdd dg)) (Bset.image (Fin.natAdd df)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          rcases Finset.mem_image.mp h1 with ⟨r', _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨r, _, heq⟩
          have := congrArg Fin.val heq; simp at this; omega
        have hPre_card : Pre.card = Aset.card + Bset.card := by
          rw [hPre_eq, Finset.card_union_of_disjoint hPre_disj,
            Finset.card_image_of_injective _ (Fin.castAdd_injective df dg),
            Finset.card_image_of_injective _ (Fin.natAdd_injective dg df)]
        have hPre_top : Pre.image σ = Top := by
          ext i; simp only [Pre, Top, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hi; exact ⟨σ.symm i, by simpa using hi, by simp⟩
        have hkl : Aset.card + Bset.card = a + b := by
          rw [← hPre_card, ← Finset.card_image_of_injective Pre σ.injective, hPre_top, hcard_top]
        have hsum_AB : (∑ r' ∈ Aset, (σ (Fin.castAdd dg r')).val) +
            (∑ r ∈ Bset, (σ (Fin.natAdd df r)).val) = ∑ i ∈ Top, i.val := by
          rw [← hPre_top, Finset.sum_image (fun _ _ _ _ h => σ.injective h), hPre_eq,
            Finset.sum_union hPre_disj,
            Finset.sum_image (fun _ _ _ _ h => Fin.castAdd_injective df dg h),
            Finset.sum_image (fun _ _ _ _ h => Fin.natAdd_injective dg df h)]
        have hsum_sub_max : ∀ (n : ℕ) (S : Finset (Fin n)),
            2 * (∑ x ∈ S, x.val) + S.card * (S.card + 1) ≤ 2 * S.card * n := by
          intro n S
          have hrev : ∑ t ∈ Finset.range S.card, t ≤ ∑ x ∈ S, (n - 1 - x.val) := by
            have hT : (S.image (fun x : Fin n => n - 1 - x.val)).card = S.card :=
              Finset.card_image_of_injective _ (fun x y h => Fin.ext (by omega))
            have hsum_img : ∑ y ∈ S.image (fun x : Fin n => n - 1 - x.val), y = ∑ x ∈ S, (n - 1 - x.val) :=
              Finset.sum_image (fun x _ y _ h => Fin.ext (by omega))
            rw [← hsum_img]
            generalize hU : S.image (fun x : Fin n => n - 1 - x.val) = U
            rw [hU] at hT; rw [← hT]
            clear hT hsum_img hU S n
            induction U using Finset.strongInduction with
            | H U ih =>
                by_cases hU0 : U = ∅
                · subst hU0; simp
                · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU0
                  let m := U.max' hne
                  have hm : m ∈ U := Finset.max'_mem U hne
                  let U' := U.erase m
                  have hsub : U' ⊂ U := Finset.erase_ssubset hm
                  have hcard : U.card = U'.card + 1 := (Finset.card_erase_add_one hm).symm
                  have hge : U'.card ≤ m := by
                    have hsub_range : U' ⊆ Finset.range m := by
                      intro x hx
                      rw [Finset.mem_range]
                      have hxU : x ∈ U := Finset.mem_of_mem_erase hx
                      have hne' : x ≠ m := (Finset.mem_erase.mp hx).1
                      exact lt_of_le_of_ne (Finset.le_max' U x hxU) hne'
                    exact (Finset.card_le_card hsub_range).trans (by simp)
                  rw [hcard, Finset.sum_range_succ, ← Finset.add_sum_erase U (fun y => y) hm]
                  have := ih U' hsub
                  dsimp only [U', m] at this hge ⊢; omega
          have htri : 2 * ∑ t ∈ Finset.range S.card, t = S.card * (S.card - 1) := by
            have := Finset.sum_range_id_mul_two S.card; linarith only [this]
          have hadd : (∑ x ∈ S, x.val) + (∑ x ∈ S, (n - 1 - x.val)) = S.card * (n - 1) := by
            rw [← Finset.sum_add_distrib]
            have : ∀ x ∈ S, x.val + (n - 1 - x.val) = n - 1 := fun x _ => by omega
            rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
          by_cases hS0 : S.card = 0
          · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0; subst hSe; simp
          · have hn1 : 1 ≤ n := by
              obtain ⟨x, _⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
              have hx := x.isLt; omega
            zify [hn1, show 1 ≤ S.card by omega] at hrev htri hadd ⊢
            nlinarith only [hrev, htri, hadd]
        have hA_bound := hsum_sub_max df Aset
        have hB_bound := hsum_sub_max dg Bset
        have hge_AB : (∑ r ∈ Bset, ((ir r : ℤ) - mf)) + (∑ r' ∈ Aset, ((jr r' : ℤ) - mg)) ≤
            ((∑ r : Fin dg, (ir r - mf)) + (∑ r' : Fin df, (jr r' - mg)) : ℤ) := by
          have h1 : ∑ r ∈ Bset, ((ir r : ℤ) - mf) ≤ ∑ r : Fin dg, ((ir r - mf : ℕ) : ℤ) := by
            refine (Finset.sum_le_sum fun r _ => (by omega : ((ir r : ℤ) - mf) ≤ ((ir r - mf : ℕ) : ℤ))).trans ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun r => Nat.cast_nonneg _
          have h2 : ∑ r' ∈ Aset, ((jr r' : ℤ) - mg) ≤ ∑ r' : Fin df, ((jr r' - mg : ℕ) : ℤ) := by
            refine (Finset.sum_le_sum fun r' _ => (by omega : ((jr r' : ℤ) - mg) ≤ ((jr r' - mg : ℕ) : ℤ))).trans ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun r' => Nat.cast_nonneg _
          push_cast; linarith only [h1, h2]
        have hAB_val : (∑ r ∈ Bset, ((ir r : ℤ) - mf)) + (∑ r' ∈ Aset, ((jr r' : ℤ) - mg)) =
            (∑ i ∈ Top, (i.val : ℤ)) - (∑ r ∈ Bset, (r.val : ℤ)) - (∑ r' ∈ Aset, (r'.val : ℤ)) -
            (Bset.card : ℤ) * mf - (Aset.card : ℤ) * mg := by
          have h1 : ∑ r ∈ Bset, ((ir r : ℤ) - mf) =
              (∑ r ∈ Bset, ((σ (Fin.natAdd df r)).val : ℤ)) - (∑ r ∈ Bset, (r.val : ℤ)) - (Bset.card : ℤ) * mf := by
            have : ∀ r ∈ Bset, ((ir r : ℤ) - mf) = ((σ (Fin.natAdd df r)).val : ℤ) - r.val - mf := fun r _ => by
              have h1 := (hbounds.2 r).1; dsimp [ir]; omega
            rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, nsmul_eq_mul]
          have h2 : ∑ r' ∈ Aset, ((jr r' : ℤ) - mg) =
              (∑ r' ∈ Aset, ((σ (Fin.castAdd dg r')).val : ℤ)) - (∑ r' ∈ Aset, (r'.val : ℤ)) - (Aset.card : ℤ) * mg := by
            have : ∀ r' ∈ Aset, ((jr r' : ℤ) - mg) = ((σ (Fin.castAdd dg r')).val : ℤ) - r'.val - mg := fun r' _ => by
              have h1 := (hbounds.1 r').1; dsimp [jr]; omega
            rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, nsmul_eq_mul]
          have hsumZ : (∑ r' ∈ Aset, ((σ (Fin.castAdd dg r')).val : ℤ)) +
              (∑ r ∈ Bset, ((σ (Fin.natAdd df r)).val : ℤ)) = ∑ i ∈ Top, (i.val : ℤ) := by
            exact_mod_cast hsum_AB
          linarith only [h1, h2, hsumZ]
        have hexcess : (a : ℤ) * b ≤ ((∑ r : Fin dg, (ir r - mf)) + (∑ r' : Fin df, (jr r' - mg)) : ℤ) := by
          have hsq : (0 : ℤ) ≤ ((Aset.card : ℤ) - a) ^ 2 := sq_nonneg _
          have htopZ : 2 * (∑ i ∈ Top, (i.val : ℤ)) = ((a : ℤ) + b) * (2 * ((mf : ℤ) + mg) + ((a : ℤ) + b) - 1) := by
            have h2 : 1 ≤ 2 * (mf + mg) + (a + b) := by dsimp only [a, b]; omega
            zify [h2] at hsum_top
            push_cast at hsum_top ⊢
            exact hsum_top
          have hAZ : 2 * (∑ r' ∈ Aset, (r'.val : ℤ)) + (Aset.card : ℤ) * ((Aset.card : ℤ) + 1) ≤ 2 * (Aset.card : ℤ) * df := by
            exact_mod_cast hA_bound
          have hBZ : 2 * (∑ r ∈ Bset, (r.val : ℤ)) + (Bset.card : ℤ) * ((Bset.card : ℤ) + 1) ≤ 2 * (Bset.card : ℤ) * dg := by
            exact_mod_cast hB_bound
          have hklZ : (Aset.card : ℤ) + (Bset.card : ℤ) = (a : ℤ) + b := by exact_mod_cast hkl
          have hdfZ : (df : ℤ) = mf + a := by dsimp only [a]; omega
          have hdgZ : (dg : ℤ) = mg + b := by dsimp only [b]; omega
          nlinarith only [hsq, htopZ, hAZ, hBZ, hklZ, hdfZ, hdgZ, hAB_val, hge_AB]
        have hsub_ge : df * dg ≤ dg * mf + df * mg + a * b := by
          have hmf_le : mf ≤ df := le_of_lt hmf
          have hmg_le : mg ≤ dg := le_of_lt hmg
          have hdfZ : (df : ℤ) = mf + a := by dsimp only [a]; omega
          have hdgZ : (dg : ℤ) = mg + b := by dsimp only [b]; omega
          zify
          nlinarith only [hdfZ, hdgZ]
        have hgoalZ : ((dg * mf + df * mg + (df - mf) * (dg - mg) - df * dg : ℕ) : ℤ) ≤
            ((∑ r : Fin dg, (mf - ir r)) + (∑ r' : Fin df, (mg - jr r')) : ℤ) := by
          rw [Nat.cast_sub hsub_ge]
          push_cast at hZ_split hexcess ⊢
          dsimp only [a, b] at hexcess
          linarith only [hZ_split, hexcess]
        exact_mod_cast hgoalZ
      · have hprod0 : (df - mf) * (dg - mg) = 0 := by
          rcases not_and_or.mp hsmall with h1 | h2
          · rw [Nat.sub_eq_zero_of_le (not_lt.mp h1), zero_mul]
          · rw [Nat.sub_eq_zero_of_le (not_lt.mp h2), mul_zero]
        rw [hprod0, add_zero]
        have hnn : (0 : ℤ) ≤ ((∑ r : Fin dg, (ir r - mf)) + (∑ r' : Fin df, (jr r' - mg)) : ℤ) := by positivity
        by_cases hsub : df * dg ≤ dg * mf + df * mg
        · have hgoalZ : ((dg * mf + df * mg - df * dg : ℕ) : ℤ) ≤
              ((∑ r : Fin dg, (mf - ir r)) + (∑ r' : Fin df, (mg - jr r')) : ℤ) := by
            rw [Nat.cast_sub hsub]
            push_cast at hZ_split hnn ⊢
            linarith only [hZ_split, hnn]
          exact_mod_cast hgoalZ
        · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hsub)]; exact Nat.zero_le _
    exact (pow_dvd_pow t hexp).trans hdvd_prod

end B6401ResultantOrd
end ProximityPrize.SubmissionBinaryLower
end UnitOfB6401ResultantOrd

-- Source unit B6401KerDOrders.lean
section UnitOfB6401KerDOrders
set_option Elab.async false
set_option maxHeartbeats 800000

/-!
# Exact local order theorems for `ker(D)` polynomials (Tables 1, 2, 3, 4) & Frobenius `f_1 = 0` descent

Proves the algebraic local vanishing / resultant order bounds for `F ∈ K_{W_F}(d)` (`d ∈ {1, 2}`):
1. `kerD1_local_ords`: If `F ∈ K(1)` has `twOrdGE (localShift x0 y0 F) k`, then
   - `ord_{(t, u)}(A_0) ≥ k`, `ord_{(t, u)}(A_1) ≥ k`, `ord_{(t, u)}(C_0) ≥ k - 1`,
   - hence `mult_{(x0, y0)}(f_0) ≥ 2k - 1` and `mult_{(x0, y0)}(f_1) ≥ 2k - 1`,
   - and `(s, V)`-weighted order (`w = 2`) of `s^2 A_0(s^2, V)^2 + V A_1(s^2, V)^2` is `≥ 4k + 2`!
2. `kerD2_local_ords`: If `F ∈ K(2)` has `twOrdGE (localShift x0 y0 F) k`, then
   - `ord_{(t, u)}(A_0 + u B_2) ≥ k`, `ord_u(A_2(0, u)) ≥ k`, `ord_{(t, u)}(B_2) ≥ k - 2`,
   - `ord_{(t, u)}(A_1) ≥ k`, `ord_{(t, u)}(C_0) ≥ k - 1`, `ord_{(t, u)}(C_1) ≥ k - 1`,
   - hence `mult(f_0) ≥ 2k - 2`, `mult(f_1) ≥ 2k - 1`, `mult(f_2) ≥ 2k - 2`,
   - and `(s, V)`-weighted order (`w = 2`) of `s^4 f_0^2 + V^2 f_2^2 + s^2 V f_1^2` is `≥ 4k + 4`!
3. Exact resultant identities (Tables 1, 3, 4) combining with `pow_dvd_resultant_of_weighted_ord`
   to give `v_ker` and `v_pln` (hence `max(v_ker, v_pln)`)!
4. `frobenius_descent_f1_zero`: Over any finite field `F` of char 2, if `F ∈ K_{W_F}(2)[Z]` has
   `F.coeff 1 = 0`, then `F(X, Y, R, w^2) = H(X, Y, R, w)^2` with `H.natDegree ≤ 1`, `2 * wdeg wY H = wdeg wY F`,
   and `deg_w(H) ≤ deg_Z(F)`!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401KerDOrders

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open scoped BigOperators

/-! ### Part 1: 2D shifted multiplicity & `(s, V)`-weighted order on `BiPoly A = A[X][Y]` -/

section BivarOrd

variable {A : Type*} [CommRing A]

/-- Shifted bivariate polynomial `f(x0 + s, y0 + v)` in `A[s][v]`. -/
noncomputable def shiftBi (x0 y0 : A) (f : BiPoly A) : BiPoly A :=
  (f.map (Polynomial.compRingHom (C x0 + X))).comp (C (C y0) + X)

/-- Total 2D multiplicity at `(x0, y0)` is at least `m`: every `s^i v^j` with `i + j < m` vanishes. -/
def biMultGE (x0 y0 : A) (f : BiPoly A) (m : ℕ) : Prop :=
  ∀ i j, i + j < m → ((shiftBi x0 y0 f).coeff j).coeff i = 0

/-- Weighted `(s, V)`-order of `P(s, V) ∈ A[s][V]` (with `w(s) = 1, w(V) = w`) is at least `m`:
for every `j`, `s^{m - w * j} ∣ P.coeff j`! -/
def weightedOrdGE (w m : ℕ) (P : BiPoly A) : Prop :=
  ∀ j, X ^ (m - w * j) ∣ P.coeff j

lemma biMultGE_iff_weightedOrdGE_one (x0 y0 : A) (f : BiPoly A) (m : ℕ) :
    biMultGE x0 y0 f m ↔ weightedOrdGE 1 m (shiftBi x0 y0 f) := by
  constructor
  · intro h j
    rw [X_pow_dvd_iff]
    intro i hi
    exact h i j (by omega)
  · intro h i j hij
    have hd := (X_pow_dvd_iff).mp (h j)
    exact hd i (by omega)

lemma shiftBi_add (x0 y0 : A) (f g : BiPoly A) :
    shiftBi x0 y0 (f + g) = shiftBi x0 y0 f + shiftBi x0 y0 g := by
  unfold shiftBi; simp [Polynomial.map_add, add_comp]

lemma shiftBi_mul (x0 y0 : A) (f g : BiPoly A) :
    shiftBi x0 y0 (f * g) = shiftBi x0 y0 f * shiftBi x0 y0 g := by
  unfold shiftBi; simp [Polynomial.map_mul, mul_comp]

lemma shiftBi_C (x0 y0 : A) (p : Polynomial A) :
    shiftBi x0 y0 (C p) = C (p.comp (C x0 + X)) := by
  unfold shiftBi; simp [map_C, C_comp]

lemma shiftBi_X (x0 y0 : A) :
    shiftBi x0 y0 (X : BiPoly A) = C (C y0) + X := by
  unfold shiftBi; simp

lemma shiftBi_pow (x0 y0 : A) (f : BiPoly A) (n : ℕ) :
    shiftBi x0 y0 (f ^ n) = (shiftBi x0 y0 f) ^ n := by
  unfold shiftBi; simp [Polynomial.map_pow, pow_comp]

/-- Exact `resOrdExact` lower bound for `Res_Y(f, g)` from 2D multiplicities at `(x0, y0)`! -/
theorem pow_dvd_resultant_of_biMultGE (x0 y0 : A) (f g : BiPoly A) (df mf dg mg : ℕ)
    (hf : biMultGE x0 y0 f mf) (hg : biMultGE x0 y0 g mg)
    (hdegf : f.natDegree ≤ df) (hdegg : g.natDegree ≤ dg) :
    X ^ resOrdExact df mf dg mg ∣
      Polynomial.resultant (shiftBi x0 y0 f) (shiftBi x0 y0 g) df dg := by
  have h1 : weightedOrdGE 1 mf (shiftBi x0 y0 f) := (biMultGE_iff_weightedOrdGE_one x0 y0 f mf).mp hf
  have h2 : weightedOrdGE 1 mg (shiftBi x0 y0 g) := (biMultGE_iff_weightedOrdGE_one x0 y0 g mg).mp hg
  have hdeg1 : (shiftBi x0 y0 f).natDegree ≤ df := by
    unfold shiftBi
    refine natDegree_comp_le.trans ?_
    have hmap : (f.map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ df := natDegree_map_le.trans hdegf
    have hX : (C (C y0) + X : BiPoly A).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
    nlinarith only [hmap, hX]
  have hdeg2 : (shiftBi x0 y0 g).natDegree ≤ dg := by
    unfold shiftBi
    refine natDegree_comp_le.trans ?_
    have hmap : (g.map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ dg := natDegree_map_le.trans hdegg
    have hX : (C (C y0) + X : BiPoly A).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
    nlinarith only [hmap, hX]
  exact pow_dvd_resultant_exact (X : Polynomial A) (shiftBi x0 y0 f) (shiftBi x0 y0 g)
    df mf dg mg hdeg1 hdeg2 (fun i => by simpa using h1 i) (fun j => by simpa using h2 j)

/-- Exact `X - C x0` divisibility of `Res_Y(f, g)` (invariance of resultant under `Y ↦ Y + y0`
and functoriality under `X ↦ X + x0`)! -/
lemma resultant_shiftBi (x0 y0 : A) (f g : BiPoly A) (df dg : ℕ)
    (hdegf : f.natDegree ≤ df) (hdegg : g.natDegree ≤ dg) :
    Polynomial.resultant (shiftBi x0 y0 f) (shiftBi x0 y0 g) df dg =
      (Polynomial.resultant f g df dg).comp (C x0 + X) := by
  unfold shiftBi
  let φ : Polynomial A →+* Polynomial A := Polynomial.compRingHom (C x0 + X)
  have hmap : Polynomial.resultant (f.map φ) (g.map φ) df dg =
      φ (Polynomial.resultant f g df dg) := Polynomial.resultant_map_map f g df dg φ
  have htrans : ∀ (p q : BiPoly A) (c : Polynomial A),
      p.natDegree ≤ df → q.natDegree ≤ dg →
      Polynomial.resultant (p.comp (C c + X)) (q.comp (C c + X)) df dg =
        Polynomial.resultant p q df dg := by
    intro p q c hp hq
    -- Unipotent upper-triangular matrix M k : Matrix (Fin k) (Fin k) (Polynomial A) of `h ↦ h.comp (C c + X)`!
    let M (k : ℕ) : Matrix (Fin k) (Fin k) (Polynomial A) :=
      Matrix.of fun i j =>
        if i.val ≤ j.val then ((Nat.choose j.val i.val : ℕ) : Polynomial A) * c ^ (j.val - i.val)
        else 0
    have hdetM : ∀ k, (M k).det = 1 := by
      intro k
      have htri : (M k).BlockTriangular id := by
        intro i j hij; dsimp [M]; rw [if_neg (by change j.val < i.val at hij; omega)]
      rw [Matrix.det_of_upperTriangular htri]
      apply Finset.prod_eq_one; intro i _
      dsimp [M]; simp [Nat.choose_self]
    -- Show coeff i (h.comp (C c + X)) = ∑ j : Fin k, M k i j * h.coeff j for any h with natDegree < k (or coeff ≥ k = 0)!
    have hcomp_coeff : ∀ (k : ℕ) (h : BiPoly A), (∀ d ≥ k, h.coeff d = 0) →
        ∀ i : Fin k, (h.comp (C c + X)).coeff i.val = ∑ j : Fin k, M k i j * h.coeff j.val := by
      intro k h hh i
      have hsum : h = ∑ j : Fin k, monomial j.val (h.coeff j.val) := by
        apply Polynomial.ext; intro d; rw [finset_sum_coeff]
        by_cases hd : d < k
        · rw [Finset.sum_eq_single ⟨d, hd⟩]
          · simp [coeff_monomial]
          · intro j _ hne; have : j.val ≠ d := fun he => hne (Fin.ext he); simp [coeff_monomial, this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [hh d (by omega)]
          symm; apply Finset.sum_eq_zero; intro j _
          have : j.val ≠ d := by have := j.isLt; omega
          simp [coeff_monomial, this]
      conv_lhs => rw [hsum]
      rw [sum_comp, finset_sum_coeff]
      apply Finset.sum_congr rfl; intro j _
      rw [monomial_comp, coeff_C_mul, mul_comm]
      congr 1
      rw [add_comm, add_pow, finset_sum_coeff]
      dsimp [M]
      by_cases hij : i.val ≤ j.val
      · rw [if_pos hij, Finset.sum_eq_single i.val]
        · rw [show X ^ i.val * C c ^ (j.val - i.val) * (Nat.choose j.val i.val : BiPoly A) =
              C (((Nat.choose j.val i.val : ℕ) : Polynomial A) * c ^ (j.val - i.val)) * X ^ i.val by
            rw [← C_pow, ← C_eq_natCast, map_mul]; ring]
          rw [coeff_C_mul_X_pow, if_pos rfl]
        · intro l _ hne
          rw [show X ^ l * C c ^ (j.val - l) * (Nat.choose j.val l : BiPoly A) =
              C (((Nat.choose j.val l : ℕ) : Polynomial A) * c ^ (j.val - l)) * X ^ l by
            rw [← C_pow, ← C_eq_natCast, map_mul]; ring]
          rw [coeff_C_mul_X_pow, if_neg hne.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hij]
        apply Finset.sum_eq_zero; intro l hl
        have hne : l ≠ i.val := by have := Finset.mem_range.mp hl; omega
        rw [show X ^ l * C c ^ (j.val - l) * (Nat.choose j.val l : BiPoly A) =
            C (((Nat.choose j.val l : ℕ) : Polynomial A) * c ^ (j.val - l)) * X ^ l by
          rw [← C_pow, ← C_eq_natCast, map_mul]; ring]
        rw [coeff_C_mul_X_pow, if_neg hne.symm]
    -- Block-diagonal matrix B = reindex (M df ⊕ M dg) on Fin (df + dg) has det = 1 and satisfies
    --   M (df + dg) * sylvester p q df dg = sylvester (p.comp (C c + X)) (q.comp (C c + X)) df dg * B!
    let B : Matrix (Fin (df + dg)) (Fin (df + dg)) (Polynomial A) :=
      (Matrix.fromBlocks (M df) 0 0 (M dg)).reindex finSumFinEquiv finSumFinEquiv
    have hdetB : B.det = 1 := by
      change ((Matrix.fromBlocks (M df) 0 0 (M dg)).reindex finSumFinEquiv finSumFinEquiv).det = 1
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hdetM, hdetM, mul_one]
    have hSylMul : M (df + dg) * Polynomial.sylvester p q df dg =
        Polynomial.sylvester (p.comp (C c + X)) (q.comp (C c + X)) df dg * B := by
      apply Matrix.ext; intro i j
      -- Notice (sylvester p q df dg) column j = coeffs of X^j₁ * q (for j = castAdd j₁) or X^j₂ * p (for j = natAdd j₂)!
      have hcol_g : ∀ (r' : Fin df) (k : Fin (df + dg)),
          Polynomial.sylvester p q df dg k (Fin.castAdd dg r') = (X ^ r'.val * q).coeff k.val := by
        intro r' k
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, coeff_X_pow_mul']
        split_ifs with h1 h2
        · rfl
        · exfalso; exact h2 h1.1
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · rfl
      have hcol_f : ∀ (r : Fin dg) (k : Fin (df + dg)),
          Polynomial.sylvester p q df dg k (Fin.natAdd df r) = (X ^ r.val * p).coeff k.val := by
        intro r k
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc, coeff_X_pow_mul']
        split_ifs with h1 h2
        · rfl
        · exfalso; exact h2 h1.1
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · rfl
      have hp_comp : (p.comp (C c + X)).natDegree ≤ df := by
        exact natDegree_comp_le.trans (by
          have h1 : (C c + X : BiPoly A).natDegree ≤ 1 :=
            (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
          nlinarith only [hp, h1])
      have hq_comp : (q.comp (C c + X)).natDegree ≤ dg := by
        exact natDegree_comp_le.trans (by
          have h1 : (C c + X : BiPoly A).natDegree ≤ 1 :=
            (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
          nlinarith only [hq, h1])
      have hcol_gc : ∀ (r' : Fin df) (k : Fin (df + dg)),
          Polynomial.sylvester (p.comp (C c + X)) (q.comp (C c + X)) df dg k (Fin.castAdd dg r') =
            (X ^ r'.val * q.comp (C c + X)).coeff k.val := by
        intro r' k
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, coeff_X_pow_mul']
        split_ifs with h1 h2
        · rfl
        · exfalso; exact h2 h1.1
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · rfl
      have hcol_fc : ∀ (r : Fin dg) (k : Fin (df + dg)),
          Polynomial.sylvester (p.comp (C c + X)) (q.comp (C c + X)) df dg k (Fin.natAdd df r) =
            (X ^ r.val * p.comp (C c + X)).coeff k.val := by
        intro r k
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc, coeff_X_pow_mul']
        split_ifs with h1 h2
        · rfl
        · exfalso; exact h2 h1.1
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · rfl
      induction j using Fin.addCases with
      | left r' =>
          rw [Matrix.mul_apply, Matrix.mul_apply]
          have hLHS : (∑ k : Fin (df + dg), M (df + dg) i k * Polynomial.sylvester p q df dg k (Fin.castAdd dg r')) =
              ((X ^ r'.val * q).comp (C c + X)).coeff i.val := by
            simp_rw [hcol_g]
            symm; apply hcomp_coeff
            intro d hd
            exact coeff_eq_zero_of_natDegree_lt
              ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le r'.val) hq)).trans_lt (by have := r'.isLt; omega))
          have hRHS : (∑ k : Fin (df + dg),
              Polynomial.sylvester (p.comp (C c + X)) (q.comp (C c + X)) df dg i k * B k (Fin.castAdd dg r')) =
              ∑ l : Fin df, (X ^ l.val * q.comp (C c + X)).coeff i.val * M df l r' := by
            rw [Fin.sum_univ_add]
            have h0 : (∑ l : Fin dg, Polynomial.sylvester (p.comp (C c + X)) (q.comp (C c + X)) df dg i (Fin.natAdd df l) *
                B (Fin.natAdd df l) (Fin.castAdd dg r')) = 0 := by
              apply Finset.sum_eq_zero; intro l _
              simp [B, Matrix.reindex_apply, Matrix.submatrix_apply]
            rw [h0, add_zero]
            apply Finset.sum_congr rfl; intro l _
            rw [hcol_gc]
            simp [B, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [hLHS, hRHS, mul_comp, pow_comp, X_comp]
          -- Expand (C c + X)^r' = ∑ l : Fin df, C (M df l r') * X^l!
          have hpow_r : (C c + X : BiPoly A) ^ r'.val = ∑ l : Fin df, C (M df l r') * X ^ l.val := by
            apply Polynomial.ext; intro d; rw [finset_sum_coeff]
            have h := hcomp_coeff df (X ^ r'.val) (fun d' hd' => by
              rw [coeff_X_pow]; exact if_neg (by have := r'.isLt; omega))
            by_cases hd : d < df
            · have hd' := h ⟨d, hd⟩
              rw [pow_comp, X_comp] at hd'
              rw [hd', Finset.sum_eq_single r']
              · simp only [coeff_X_pow, if_pos rfl, mul_one]
                rw [Finset.sum_eq_single ⟨d, hd⟩]
                · simp [coeff_C_mul_X_pow]
                · intro l _ hne; have : d ≠ l.val := fun he => hne (Fin.ext he.symm)
                  simp [coeff_C_mul_X_pow, this]
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
              · intro j _ hne; have : j.val ≠ r'.val := fun he => hne (Fin.ext he)
                simp [coeff_X_pow, this]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · have h0 : ((C c + X : BiPoly A) ^ r'.val).coeff d = 0 := by
                apply coeff_eq_zero_of_natDegree_lt
                have h1 : (C c + X : BiPoly A).natDegree ≤ 1 :=
                  (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
                exact (natDegree_pow_le.trans (by nlinarith only [h1])).trans_lt (by have := r'.isLt; omega)
              rw [h0]; symm; apply Finset.sum_eq_zero; intro l _
              rw [coeff_C_mul_X_pow, if_neg (by have := l.isLt; omega)]
          rw [hpow_r, Finset.sum_mul, finset_sum_coeff]
          apply Finset.sum_congr rfl; intro l _
          rw [mul_assoc, coeff_C_mul, mul_comm]
      | right r =>
          rw [Matrix.mul_apply, Matrix.mul_apply]
          have hLHS : (∑ k : Fin (df + dg), M (df + dg) i k * Polynomial.sylvester p q df dg k (Fin.natAdd df r)) =
              ((X ^ r.val * p).comp (C c + X)).coeff i.val := by
            simp_rw [hcol_f]
            symm; apply hcomp_coeff
            intro d hd
            exact coeff_eq_zero_of_natDegree_lt
              ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le r.val) hp)).trans_lt (by have := r.isLt; omega))
          have hRHS : (∑ k : Fin (df + dg),
              Polynomial.sylvester (p.comp (C c + X)) (q.comp (C c + X)) df dg i k * B k (Fin.natAdd df r)) =
              ∑ l : Fin dg, (X ^ l.val * p.comp (C c + X)).coeff i.val * M dg l r := by
            rw [Fin.sum_univ_add]
            have h0 : (∑ l : Fin df, Polynomial.sylvester (p.comp (C c + X)) (q.comp (C c + X)) df dg i (Fin.castAdd dg l) *
                B (Fin.castAdd dg l) (Fin.natAdd df r)) = 0 := by
              apply Finset.sum_eq_zero; intro l _
              simp [B, Matrix.reindex_apply, Matrix.submatrix_apply]
            rw [h0, zero_add]
            apply Finset.sum_congr rfl; intro l _
            rw [hcol_fc]
            simp [B, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [hLHS, hRHS, mul_comp, pow_comp, X_comp]
          have hpow_r : (C c + X : BiPoly A) ^ r.val = ∑ l : Fin dg, C (M dg l r) * X ^ l.val := by
            apply Polynomial.ext; intro d; rw [finset_sum_coeff]
            have h := hcomp_coeff dg (X ^ r.val) (fun d' hd' => by
              rw [coeff_X_pow]; exact if_neg (by have := r.isLt; omega))
            by_cases hd : d < dg
            · have hd' := h ⟨d, hd⟩
              rw [pow_comp, X_comp] at hd'
              rw [hd', Finset.sum_eq_single r]
              · simp only [coeff_X_pow, if_pos rfl, mul_one]
                rw [Finset.sum_eq_single ⟨d, hd⟩]
                · simp [coeff_C_mul_X_pow]
                · intro l _ hne; have : d ≠ l.val := fun he => hne (Fin.ext he.symm)
                  simp [coeff_C_mul_X_pow, this]
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
              · intro j _ hne; have : j.val ≠ r.val := fun he => hne (Fin.ext he)
                simp [coeff_X_pow, this]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · have h0 : ((C c + X : BiPoly A) ^ r.val).coeff d = 0 := by
                apply coeff_eq_zero_of_natDegree_lt
                have h1 : (C c + X : BiPoly A).natDegree ≤ 1 :=
                  (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
                exact (natDegree_pow_le.trans (by nlinarith only [h1])).trans_lt (by have := r.isLt; omega)
              rw [h0]; symm; apply Finset.sum_eq_zero; intro l _
              rw [coeff_C_mul_X_pow, if_neg (by have := l.isLt; omega)]
          rw [hpow_r, Finset.sum_mul, finset_sum_coeff]
          apply Finset.sum_congr rfl; intro l _
          rw [mul_assoc, coeff_C_mul, mul_comm]
    have hdet := congrArg Matrix.det hSylMul
    rw [Matrix.det_mul, Matrix.det_mul, hdetM, hdetB, one_mul, mul_one] at hdet
    exact hdet.symm
  rw [htrans (f.map φ) (g.map φ) (C y0) (natDegree_map_le.trans hdegf) (natDegree_map_le.trans hdegg), hmap]
  rfl

end BivarOrd

/-! ### Part 2: Exact char-2 local order extraction for `deg_R = 1` and `deg_R = 2` in `ker(D)` -/

section KerDLocalOrders

variable {F : Type*} [Field F] [CharP F 2]

/-- Extract the 3 shifted `(t, u)` bivariate parts `(A0, A1, C0)` of a `deg_R ≤ 1` element of `ker(D)`:
`localShift(F) = A0(t, u) + R * A1(t, u) + w * C0(t, u)`!
By `localBasis_linearIndependent_mod`, `twOrdGE (localShift F) k` IMMEDIATELY forces
`ord(A0) ≥ k`, `ord(A1) ≥ k`, and `ord(C0) ≥ k - 1`! -/
theorem kerD1_local_ords {wY W_F k : ℕ} (hwY : 0 < wY) (x0 y0 : F)
    (f_coord : KerDIdx wY W_F 1 → F)
    (hvan : twOrdGE (∑ e : KerDIdx wY W_F 1, locC (f_coord e) * kerDLocalPoly x0 y0 e.1) k) :
    let Fpoly : ContactPoly F := ∑ e : KerDIdx wY W_F 1, cC (f_coord e) * kerDBasisPoly e.1
    biMultGE x0 y0 (Fpoly.coeff 0) (2 * k - 1) ∧
    biMultGE x0 y0 (Fpoly.coeff 1) (2 * k - 1) := by
  -- Express localShift(F) directly in the free basis LocalBasisIdx k 1!
  -- Because s = 1, every (k1, r1, b1, a1) ∈ KerDIdx wY W_F 1 has k1 + r1 ≤ 1, so:
  --   (k1, r1) ∈ {(0, 0), (1, 0), (0, 1)}!
  -- Therefore kerDLocalPoly x0 y0 e ALREADY has q + j ≤ 1, meaning j < 2 AUTOMATICALLY — NO t R^2 reduction ever occurs!
  -- Every monomial t^a' u^b' (q=0, j=0), R t^a' u^b' (q=0, j=1), w t^a' u^b' (q=1, j=0) with q + a' + b' < k
  -- is ALREADY an element of LocalBasisIdx k 1!!
  -- Hence by `localBasis_linearIndependent_mod`, ALL coefficients with a' + b' < k (for A0, A1) and a' + b' < k - 1 (for C0) are ZERO!
  intro Fpoly
  -- Define shifted coefficients A0(a', b'), A1(a', b'), C0(a', b')!
  let A0 (a' b' : ℕ) : F :=
    ∑ e : KerDIdx wY W_F 1,
      if e.1.1 = 0 ∧ e.1.2.1 = 0 then
        f_coord e * (Nat.choose e.1.2.2.2 a' : F) * (x0 ^ 2) ^ (e.1.2.2.2 - a') *
          ((Nat.choose e.1.2.2.1 b' : F) * (y0 ^ 2) ^ (e.1.2.2.1 - b'))
      else if e.1.1 = 0 ∧ e.1.2.1 = 1 then
        f_coord e * y0 * (Nat.choose e.1.2.2.2 a' : F) * (x0 ^ 2) ^ (e.1.2.2.2 - a') *
          ((Nat.choose e.1.2.2.1 b' : F) * (y0 ^ 2) ^ (e.1.2.2.1 - b'))
      else 0
  let A1 (a' b' : ℕ) : F :=
    ∑ e : KerDIdx wY W_F 1,
      if e.1.1 = 1 ∧ e.1.2.1 = 0 then
        f_coord e * (Nat.choose e.1.2.2.2 a' : F) * (x0 ^ 2) ^ (e.1.2.2.2 - a') *
          ((Nat.choose e.1.2.2.1 b' : F) * (y0 ^ 2) ^ (e.1.2.2.1 - b'))
      else if e.1.1 = 0 ∧ e.1.2.1 = 1 then
        f_coord e * x0 * (Nat.choose e.1.2.2.2 a' : F) * (x0 ^ 2) ^ (e.1.2.2.2 - a') *
          ((Nat.choose e.1.2.2.1 b' : F) * (y0 ^ 2) ^ (e.1.2.2.1 - b'))
      else 0
  let C0 (a' b' : ℕ) : F :=
    ∑ e : KerDIdx wY W_F 1,
      if e.1.1 = 0 ∧ e.1.2.1 = 1 then
        f_coord e * (Nat.choose e.1.2.2.2 a' : F) * (x0 ^ 2) ^ (e.1.2.2.2 - a') *
          ((Nat.choose e.1.2.2.1 b' : F) * (y0 ^ 2) ^ (e.1.2.2.1 - b'))
      else 0
  -- Note: for every idx : LocalBasisIdx k 1, kerDLocalNF k 1 x0 y0 e idx equals the exact coefficient of A0, A1, C0!
  have hNF0 : ∀ idx : LocalBasisIdx k 1,
      (∑ e : KerDIdx wY W_F 1, f_coord e * kerDLocalNF k 1 x0 y0 e.1 idx) = 0 := by
    apply localBasis_linearIndependent_mod k 1
    -- localShift F - ∑ idx, NF * basis ∈ (t, w)^k, and localShift F ∈ (t, w)^k, so ∑ idx, NF * basis ∈ (t, w)^k!
    have hdiff : twOrdGE ((∑ e : KerDIdx wY W_F 1, locC (f_coord e) * kerDLocalPoly x0 y0 e.1) -
        ∑ idx : LocalBasisIdx k 1, locC (∑ e : KerDIdx wY W_F 1, f_coord e * kerDLocalNF k 1 x0 y0 e.1 idx) *
          localBasisElem idx.1) k := by
      have hrew : (∑ e : KerDIdx wY W_F 1, locC (f_coord e) * kerDLocalPoly x0 y0 e.1) -
          ∑ idx : LocalBasisIdx k 1, locC (∑ e : KerDIdx wY W_F 1, f_coord e * kerDLocalNF k 1 x0 y0 e.1 idx) *
            localBasisElem idx.1 =
          ∑ e : KerDIdx wY W_F 1, locC (f_coord e) *
            (kerDLocalPoly x0 y0 e.1 -
              ∑ idx : LocalBasisIdx k 1, locC (kerDLocalNF k 1 x0 y0 e.1 idx) * localBasisElem idx.1) := by
        simp_rw [locC, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib (G := LocalPoly F)]
        apply Finset.sum_congr rfl; intro e _
        have hms : ∀ x y z : LocalPoly F, x * (y - z) = x * y - x * z := fun x y z =>
          eq_sub_of_add_eq (G := LocalPoly F) (by rw [← mul_add, sub_add_cancel (G := LocalPoly F)])
        rw [hms]
        refine congrArg₂ (· - ·) rfl ?_
        refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
        simp only [map_mul, mul_assoc]
      rw [hrew]
      have hsum_tw : ∀ (S : Finset (KerDIdx wY W_F 1)) (f : KerDIdx wY W_F 1 → LocalPoly F),
          (∀ e ∈ S, twOrdGE (f e) k) → twOrdGE (∑ e ∈ S, f e) k := by
        intro S f hf; classical
        induction S using Finset.induction_on with
        | empty => simp [twOrdGE_of_zero]
        | insert a S ha ih =>
            rw [Finset.sum_insert ha]
            exact twOrdGE_add (hf a (Finset.mem_insert_self _ _))
              (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
      apply hsum_tw; intro e _
      have hmem := (mem_kerDIdxFinset_iff wY W_F 1 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
      simpa using twOrdGE_mul (twOrdGE_zero _)
        (twOrdGE_kerDLocalPoly_sub_NF k 1 x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 hmem.1 hmem.2.1)
    have hcomb := twOrdGE_sub hvan hdiff
    rw [sub_sub_cancel (G := LocalPoly F)] at hcomb
    exact hcomb
  -- Evaluate hNF0 at (0, 0, a', b'), (0, 1, a', b'), (1, 0, a', b') to show A0=0, A1=0 (a'+b' < k), C0=0 (a'+b'+1 < k)!
  have hred_self : ∀ (q j a' b' : ℕ) (idx : LocalBasisIdx k 1),
      j < 2 → q + a' + b' < k →
      reduceMonomialCoords k 1 q j a' b' idx = if idx.1 = (q, j, a', b') then 1 else 0 := by
    intro q j a' b' idx hj hlt
    cases a' with
    | zero => rfl
    | succ a'' =>
        unfold reduceMonomialCoords
        have h1 : ¬ (q + (a'' + 1) + b' ≥ k) := by omega
        simp [h1, hj]
  have hred_ge : ∀ (q j a' b' : ℕ) (idx : LocalBasisIdx k 1),
      j < 2 → q + a' + b' ≥ k → reduceMonomialCoords k 1 q j a' b' idx = 0 := by
    intro q j a' b' idx hj hge
    cases a' with
    | zero =>
        unfold reduceMonomialCoords
        have hne : idx.1 ≠ (q, j, 0, b') := by
          intro h
          rcases idx with ⟨⟨q', j', a'', b''⟩, hidx⟩
          have hlt := ((mem_localBasisFinset_iff k 1 q' j' a'' b'').mp hidx).2.1
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          omega
        simp [hne]
    | succ a'' =>
        unfold reduceMonomialCoords
        simp [hge]
  have hred_any : ∀ (q j a' b' : ℕ) (idx : LocalBasisIdx k 1),
      j < 2 → reduceMonomialCoords k 1 q j a' b' idx = if idx.1 = (q, j, a', b') then 1 else 0 := by
    intro q j a' b' idx hj
    by_cases hlt : q + a' + b' < k
    · exact hred_self q j a' b' idx hj hlt
    · rw [hred_ge q j a' b' idx hj (by omega)]
      have hne : idx.1 ≠ (q, j, a', b') := by
        intro h
        rcases idx with ⟨⟨q', j', a'', b''⟩, hidx⟩
        have hlt2 := ((mem_localBasisFinset_iff k 1 q' j' a'' b'').mp hidx).2.1
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        omega
      simp [hne]
  have hA0_zero : ∀ a' b', a' + b' < k → A0 a' b' = 0 := by
    intro a' b' hlt
    let idx : LocalBasisIdx k 1 := ⟨(0, 0, a', b'), (mem_localBasisFinset_iff k 1 0 0 a' b').mpr ⟨by omega, by omega, Or.inl (by omega)⟩⟩
    have h0 := hNF0 idx
    rw [← h0]
    dsimp [A0]; apply Finset.sum_congr rfl; intro e _
    rcases e with ⟨⟨k1, r1, b1, a1⟩, he⟩
    have hmem := (mem_kerDIdxFinset_iff wY W_F 1 hwY k1 r1 b1 a1).mp he
    unfold kerDLocalNF
    -- Only (k1, r1) ∈ {(0, 0), (1, 0), (0, 1)} are possible!
    have hcases : (k1 = 0 ∧ r1 = 0) ∨ (k1 = 1 ∧ r1 = 0) ∨ (k1 = 0 ∧ r1 = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [true_and, ↓reduceIte, hred_any 0 0 _ _ idx (by omega), idx, Prod.mk.injEq,
        true_and]
      by_cases ha : a' ≤ a1
      · by_cases hb : b' ≤ b1
        · rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
          · simp; ring
          · intro b'' _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro a'' _ hne
            apply Finset.sum_eq_zero; intro b'' _; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := b') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          symm; rw [mul_eq_zero]; right
          apply Finset.sum_eq_zero; intro a'' _; apply Finset.sum_eq_zero; intro b'' hb''
          have hne : b' ≠ b'' := by have := Finset.mem_range.mp hb''; omega
          simp [hne]
      · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := a') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
        symm; rw [mul_eq_zero]; right
        apply Finset.sum_eq_zero; intro a'' ha''; apply Finset.sum_eq_zero; intro b'' _
        have hne : a' ≠ a'' := by have := Finset.mem_range.mp ha''; omega
        simp [hne]
    · simp only [one_ne_zero, false_and, ↓reduceIte, hred_any 0 1 _ _ idx (by omega), idx,
        Prod.mk.injEq, zero_ne_one, and_false, false_and, Nat.cast_zero, mul_zero,
        Finset.sum_const_zero]
    · simp only [one_ne_zero, and_false, ↓reduceIte, true_and,
        hred_any 0 0 _ _ idx (by omega), hred_any 0 1 _ _ idx (by omega), hred_any 1 0 _ _ idx (by omega),
        idx, Prod.mk.injEq, zero_ne_one, and_false, false_and, Nat.cast_zero, mul_zero, add_zero]
      by_cases ha : a' ≤ a1
      · by_cases hb : b' ≤ b1
        · rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
          · simp; ring
          · intro b'' _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro a'' _ hne
            apply Finset.sum_eq_zero; intro b'' _; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := b') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          symm; rw [mul_eq_zero]; right
          apply Finset.sum_eq_zero; intro a'' _; apply Finset.sum_eq_zero; intro b'' hb''
          have hne : b' ≠ b'' := by have := Finset.mem_range.mp hb''; omega
          simp [hne]
      · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := a') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
        symm; rw [mul_eq_zero]; right
        apply Finset.sum_eq_zero; intro a'' ha''; apply Finset.sum_eq_zero; intro b'' _
        have hne : a' ≠ a'' := by have := Finset.mem_range.mp ha''; omega
        simp [hne]
  have hA1_zero : ∀ a' b', a' + b' < k → A1 a' b' = 0 := by
    intro a' b' hlt
    let idx : LocalBasisIdx k 1 := ⟨(0, 1, a', b'), (mem_localBasisFinset_iff k 1 0 1 a' b').mpr ⟨by omega, by omega, Or.inl (by omega)⟩⟩
    have h0 := hNF0 idx
    rw [← h0]
    dsimp [A1]; apply Finset.sum_congr rfl; intro e _
    rcases e with ⟨⟨k1, r1, b1, a1⟩, he⟩
    have hmem := (mem_kerDIdxFinset_iff wY W_F 1 hwY k1 r1 b1 a1).mp he
    unfold kerDLocalNF
    have hcases : (k1 = 0 ∧ r1 = 0) ∨ (k1 = 1 ∧ r1 = 0) ∨ (k1 = 0 ∧ r1 = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [zero_ne_one, false_and, ↓reduceIte, hred_any 0 0 _ _ idx (by omega), idx,
        Prod.mk.injEq, one_ne_zero, and_false, false_and, Nat.cast_zero, mul_zero,
        Finset.sum_const_zero]
    · simp only [true_and, ↓reduceIte, hred_any 0 1 _ _ idx (by omega), idx, Prod.mk.injEq,
        true_and]
      by_cases ha : a' ≤ a1
      · by_cases hb : b' ≤ b1
        · rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
          · simp; ring
          · intro b'' _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro a'' _ hne; apply Finset.sum_eq_zero; intro b'' _; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := b') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          symm; rw [mul_eq_zero]; right
          apply Finset.sum_eq_zero; intro a'' _; apply Finset.sum_eq_zero; intro b'' hb''
          have hne : b' ≠ b'' := by have := Finset.mem_range.mp hb''; omega
          simp [hne]
      · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := a') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
        symm; rw [mul_eq_zero]; right
        apply Finset.sum_eq_zero; intro a'' ha''; apply Finset.sum_eq_zero; intro b'' _
        have hne : a' ≠ a'' := by have := Finset.mem_range.mp ha''; omega
        simp [hne]
    · simp only [zero_ne_one, false_and, ↓reduceIte, true_and, one_ne_zero,
        hred_any 0 0 _ _ idx (by omega), hred_any 0 1 _ _ idx (by omega), hred_any 1 0 _ _ idx (by omega),
        idx, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_false, false_and, Nat.cast_zero, mul_zero,
        zero_add, add_zero]
      by_cases ha : a' ≤ a1
      · by_cases hb : b' ≤ b1
        · rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
          · simp; ring
          · intro b'' _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro a'' _ hne; apply Finset.sum_eq_zero; intro b'' _; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := b') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          symm; rw [mul_eq_zero]; right
          apply Finset.sum_eq_zero; intro a'' _; apply Finset.sum_eq_zero; intro b'' hb''
          have hne : b' ≠ b'' := by have := Finset.mem_range.mp hb''; omega
          simp [hne]
      · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := a') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
        symm; rw [mul_eq_zero]; right
        apply Finset.sum_eq_zero; intro a'' ha''; apply Finset.sum_eq_zero; intro b'' _
        have hne : a' ≠ a'' := by have := Finset.mem_range.mp ha''; omega
        simp [hne]
  have hC0_zero : ∀ a' b', 1 + a' + b' < k → C0 a' b' = 0 := by
    intro a' b' hlt
    let idx : LocalBasisIdx k 1 := ⟨(1, 0, a', b'), (mem_localBasisFinset_iff k 1 1 0 a' b').mpr ⟨by omega, by omega, Or.inl (by omega)⟩⟩
    have h0 := hNF0 idx
    rw [← h0]
    dsimp [C0]; apply Finset.sum_congr rfl; intro e _
    rcases e with ⟨⟨k1, r1, b1, a1⟩, he⟩
    have hmem := (mem_kerDIdxFinset_iff wY W_F 1 hwY k1 r1 b1 a1).mp he
    unfold kerDLocalNF
    have hcases : (k1 = 0 ∧ r1 = 0) ∨ (k1 = 1 ∧ r1 = 0) ∨ (k1 = 0 ∧ r1 = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [zero_ne_one, and_false, ↓reduceIte, hred_any 0 0 _ _ idx (by omega), idx,
        Prod.mk.injEq, one_ne_zero, false_and, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
    · simp only [one_ne_zero, false_and, ↓reduceIte, hred_any 0 1 _ _ idx (by omega), idx,
        Prod.mk.injEq, one_ne_zero, false_and, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
    · simp only [true_and, one_ne_zero, ↓reduceIte,
        hred_any 0 0 _ _ idx (by omega), hred_any 0 1 _ _ idx (by omega), hred_any 1 0 _ _ idx (by omega),
        idx, Prod.mk.injEq, one_ne_zero, false_and, Nat.cast_zero, mul_zero, zero_add]
      by_cases ha : a' ≤ a1
      · by_cases hb : b' ≤ b1
        · rw [Finset.sum_eq_single a', Finset.sum_eq_single b']
          · simp; ring
          · intro b'' _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro a'' _ hne; apply Finset.sum_eq_zero; intro b'' _; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := b') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          symm; rw [mul_eq_zero]; right
          apply Finset.sum_eq_zero; intro a'' _; apply Finset.sum_eq_zero; intro b'' hb''
          have hne : b' ≠ b'' := by have := Finset.mem_range.mp hb''; omega
          simp [hne]
      · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := a') (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
        symm; rw [mul_eq_zero]; right
        apply Finset.sum_eq_zero; intro a'' ha''; apply Finset.sum_eq_zero; intro b'' _
        have hne : a' ≠ a'' := by have := Finset.mem_range.mp ha''; omega
        simp [hne]
  -- Now read off shiftBi x0 y0 (Fpoly.coeff 0) and shiftBi x0 y0 (Fpoly.coeff 1) in terms of A0, A1, C0!
  -- Specifically:
  --   coeff (2*b') (2*a') of shiftBi(f0) = A0 a' b'
  --   coeff (2*b'+1) (2*a') of shiftBi(f0) = C0 a' b'
  --   all odd-s coefficients of shiftBi(f0) = 0!
  --   coeff (2*b') (2*a') of shiftBi(f1) = A1 a' b'
  --   coeff (2*b') (2*a'+1) of shiftBi(f1) = C0 a' b'
  --   all odd-v coefficients of shiftBi(f1) = 0!
  have hpow_even : ∀ (c : F) (n : ℕ), ((C c + X : Polynomial F) ^ 2) ^ n =
      ∑ l ∈ Finset.range (n + 1), C ((Nat.choose n l : F) * (c ^ 2) ^ (n - l)) * X ^ (2 * l) := by
    intro c n
    have hsq : (C c + X : Polynomial F) ^ 2 = C (c ^ 2) + X ^ 2 := by
      have h2 : (2 : Polynomial F) = 0 := by
        rw [show (2 : Polynomial F) = C (2 : F) by
          rw [show (2 : Polynomial F) = 1 + 1 by ring, show (2 : F) = 1 + 1 by ring, map_add, map_one],
          CharTwo.two_eq_zero, map_zero]
      calc (C c + X : Polynomial F) ^ 2 = C c ^ 2 + 2 * C c * X + X ^ 2 := by ring
        _ = C (c ^ 2) + X ^ 2 := by rw [h2, ← map_pow]; ring
    rw [hsq, add_comm, add_pow]
    apply Finset.sum_congr rfl; intro l _
    rw [← pow_mul, ← map_pow, mul_assoc, show C ((c ^ 2) ^ (n - l)) * (Nat.choose n l : Polynomial F) =
      C ((Nat.choose n l : F) * (c ^ 2) ^ (n - l)) by simp [mul_comm], mul_comm]
  have hpow_even_Y : ∀ (c : F) (n : ℕ), ((C (C c) + X : BiPoly F) ^ 2) ^ n =
      ∑ l ∈ Finset.range (n + 1), C (C ((Nat.choose n l : F) * (c ^ 2) ^ (n - l))) * X ^ (2 * l) := by
    intro c n
    have hsq : (C (C c) + X : BiPoly F) ^ 2 = C (C (c ^ 2)) + X ^ 2 := by
      have h2 : (2 : BiPoly F) = 0 := by
        rw [show (2 : BiPoly F) = C (C (2 : F)) by
          rw [show (2 : BiPoly F) = 1 + 1 by ring, show (2 : F) = 1 + 1 by ring, map_add, map_one, map_add, map_one],
          CharTwo.two_eq_zero, map_zero, map_zero]
      calc (C (C c) + X : BiPoly F) ^ 2 = C (C c) ^ 2 + 2 * C (C c) * X + X ^ 2 := by ring
        _ = C (C (c ^ 2)) + X ^ 2 := by rw [h2, ← map_pow, ← map_pow]; ring
    rw [hsq, add_comm, add_pow]
    apply Finset.sum_congr rfl; intro l _
    rw [← pow_mul, ← map_pow, ← map_pow, mul_assoc,
      show C (C ((c ^ 2) ^ (n - l))) * (Nat.choose n l : BiPoly F) =
        C (C ((Nat.choose n l : F) * (c ^ 2) ^ (n - l))) by simp [mul_comm], mul_comm]
  have hshift_f0 : ∀ i j, ((shiftBi x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
      if i % 2 = 0 ∧ j % 2 = 0 then A0 (i / 2) (j / 2)
      else if i % 2 = 0 ∧ j % 2 = 1 then C0 (i / 2) (j / 2)
      else 0 := by
    intro i j
    -- Expand Fpoly.coeff 0 = ∑ e, C (C (f_coord e)) * (kerDBasisPoly e.1).coeff 0
    have hf0 : Fpoly.coeff 0 =
        ∑ e : KerDIdx wY W_F 1,
          if e.1.1 = 0 ∧ e.1.2.1 = 0 then
            C (C (f_coord e)) * (C (X ^ 2) ^ e.1.2.2.2) * (X ^ 2) ^ e.1.2.2.1
          else if e.1.1 = 0 ∧ e.1.2.1 = 1 then
            C (C (f_coord e)) * X * (C (X ^ 2) ^ e.1.2.2.2) * (X ^ 2) ^ e.1.2.2.1
          else 0 := by
      dsimp [Fpoly]; rw [finset_sum_coeff]
      apply Finset.sum_congr rfl; intro ⟨⟨k1, r1, b1, a1⟩, he⟩ _
      have hmem := (mem_kerDIdxFinset_iff wY W_F 1 hwY k1 r1 b1 a1).mp he
      have hcases : (k1 = 0 ∧ r1 = 0) ∨ (k1 = 1 ∧ r1 = 0) ∨ (k1 = 0 ∧ r1 = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [true_and, ↓reduceIte]
        unfold kerDBasisPoly cC cR cY cX; dsimp only
        rw [pow_zero, pow_zero, one_mul, one_mul,
          show C (C (C (f_coord ⟨(0, 0, b1, a1), he⟩))) *
              ((C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
            C (C (C (f_coord ⟨(0, 0, b1, a1), he⟩)) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by
          simp only [map_mul, map_pow]; ring,
          coeff_C, if_pos rfl]
      · simp only [one_ne_zero, false_and, ↓reduceIte]
        unfold kerDBasisPoly cC cR cY cX; dsimp only
        rw [pow_one, pow_zero, mul_one,
          show ∀ (p q r : ContactPoly F), p * (X * q * r) = X * (p * q * r) by intros; ring,
          coeff_X_mul_zero]
      · simp only [one_ne_zero, and_false, ↓reduceIte, true_and]
        unfold kerDBasisPoly cC cR cY cX; dsimp only
        rw [pow_zero, pow_one, one_mul,
          show C (C (C (f_coord ⟨(0, 1, b1, a1), he⟩))) *
              ((C X + C (C X) * X) * (C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
            C (C (C (f_coord ⟨(0, 1, b1, a1), he⟩)) * X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) +
            X * C (C (C (f_coord ⟨(0, 1, b1, a1), he⟩)) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by
          simp only [map_mul, map_pow]; ring,
          coeff_add, coeff_C, if_pos rfl, coeff_X_mul_zero, add_zero]
    rw [hf0]
    have hshift_sum : ∀ (S : Finset (KerDIdx wY W_F 1)) (g : KerDIdx wY W_F 1 → BiPoly F),
        shiftBi x0 y0 (∑ e ∈ S, g e) = ∑ e ∈ S, shiftBi x0 y0 (g e) := by
      intro S g; classical
      induction S using Finset.induction_on with
      | empty => unfold shiftBi; simp
      | insert a S ha ih => rw [Finset.sum_insert ha, shiftBi_add, ih, Finset.sum_insert ha]
    rw [hshift_sum, finset_sum_coeff, finset_sum_coeff]
    have hRHS : (if i % 2 = 0 ∧ j % 2 = 0 then A0 (i / 2) (j / 2)
        else if i % 2 = 0 ∧ j % 2 = 1 then C0 (i / 2) (j / 2)
        else 0) =
        ∑ e : KerDIdx wY W_F 1,
          if i % 2 = 0 ∧ j % 2 = 0 then
            (if e.1.1 = 0 ∧ e.1.2.1 = 0 then
              f_coord e * (Nat.choose e.1.2.2.2 (i / 2) : F) * (x0 ^ 2) ^ (e.1.2.2.2 - i / 2) *
                ((Nat.choose e.1.2.2.1 (j / 2) : F) * (y0 ^ 2) ^ (e.1.2.2.1 - j / 2))
             else if e.1.1 = 0 ∧ e.1.2.1 = 1 then
              f_coord e * y0 * (Nat.choose e.1.2.2.2 (i / 2) : F) * (x0 ^ 2) ^ (e.1.2.2.2 - i / 2) *
                ((Nat.choose e.1.2.2.1 (j / 2) : F) * (y0 ^ 2) ^ (e.1.2.2.1 - j / 2))
             else 0)
          else if i % 2 = 0 ∧ j % 2 = 1 then
            (if e.1.1 = 0 ∧ e.1.2.1 = 1 then
              f_coord e * (Nat.choose e.1.2.2.2 (i / 2) : F) * (x0 ^ 2) ^ (e.1.2.2.2 - i / 2) *
                ((Nat.choose e.1.2.2.1 (j / 2) : F) * (y0 ^ 2) ^ (e.1.2.2.1 - j / 2))
             else 0)
          else 0 := by
      split_ifs <;> [rfl; rfl; simp]
    rw [hRHS]
    apply Finset.sum_congr rfl; intro ⟨⟨k1, r1, b1, a1⟩, he⟩ _
    have hmem := (mem_kerDIdxFinset_iff wY W_F 1 hwY k1 r1 b1 a1).mp he
    have hcases : (k1 = 0 ∧ r1 = 0) ∨ (k1 = 0 ∧ r1 = 1) ∨ (k1 = 1 ∧ r1 = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- k1 = 0, r1 = 0: shiftBi(c * (X^2)^a1 * (Y^2)^b1)
      simp only [true_and, false_and, zero_ne_one, one_ne_zero, and_false, ↓reduceIte]
      rw [shiftBi_mul, shiftBi_mul, shiftBi_C, shiftBi_pow, shiftBi_C, shiftBi_pow, shiftBi_pow, shiftBi_X]
      simp only [C_comp, pow_comp, X_comp, ← map_pow, hpow_even, hpow_even_Y]
      rw [show C (C (f_coord ⟨(0, 0, b1, a1), he⟩)) *
          C (∑ l ∈ Finset.range (a1 + 1), C ((Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l)) * X ^ (2 * l)) *
          (∑ m ∈ Finset.range (b1 + 1), C (C ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * m)) =
          ∑ m ∈ Finset.range (b1 + 1),
            C (∑ l ∈ Finset.range (a1 + 1),
              C (f_coord ⟨(0, 0, b1, a1), he⟩ * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l)) * X ^ (2 * m) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        rw [← mul_assoc, ← map_mul, ← map_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1; congr 1; apply Finset.sum_congr rfl; intro l _
        simp only [map_mul]; ring]
      rw [finset_sum_coeff, finset_sum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      split_ifs with hij1 hij2
      · rcases hij1 with ⟨hi, hj⟩
        by_cases hm : j / 2 < b1 + 1
        · rw [Finset.sum_eq_single (j / 2)]
          · rw [if_pos (by omega), finset_sum_coeff]
            by_cases hl : i / 2 < a1 + 1
            · rw [Finset.sum_eq_single (i / 2)]
              · rw [coeff_C_mul_X_pow, if_pos (by omega)]
              · intro l _ hne; rw [coeff_C_mul_X_pow, if_neg (by omega)]
              · intro hnot; exact absurd (Finset.mem_range.mpr hl) hnot
            · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := i / 2) (by omega)]; simp only [Nat.cast_zero, mul_zero, zero_mul]
              apply Finset.sum_eq_zero; intro l hl'
              have := Finset.mem_range.mp hl'
              rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · intro m _ hne; rw [if_neg (by omega), coeff_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := j / 2) (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          apply Finset.sum_eq_zero; intro m hm'
          have := Finset.mem_range.mp hm'
          rw [if_neg (by omega), coeff_zero]
      · -- j odd => 2*m ≠ j always!
        apply Finset.sum_eq_zero; intro m _
        rw [if_neg (by omega), coeff_zero]
      · -- either i odd or j odd => 0!
        apply Finset.sum_eq_zero; intro m _
        by_cases hmj : j = 2 * m
        · rw [if_pos hmj, finset_sum_coeff]
          apply Finset.sum_eq_zero; intro l _
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
        · rw [if_neg hmj, coeff_zero]
    · -- k1 = 0, r1 = 1: shiftBi(c * Y * (X^2)^a1 * (Y^2)^b1) = c * (y0 + v) * ...
      simp only [true_and, false_and, zero_ne_one, one_ne_zero, and_false, ↓reduceIte]
      rw [shiftBi_mul, shiftBi_mul, shiftBi_mul, shiftBi_C, shiftBi_X, shiftBi_pow, shiftBi_C,
        shiftBi_pow, shiftBi_pow, shiftBi_X]
      simp only [C_comp, pow_comp, X_comp, ← map_pow, hpow_even, hpow_even_Y]
      rw [show C (C (f_coord ⟨(0, 1, b1, a1), he⟩)) * (C (C y0) + X) *
          C (∑ l ∈ Finset.range (a1 + 1), C ((Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l)) * X ^ (2 * l)) *
          (∑ m ∈ Finset.range (b1 + 1), C (C ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * m)) =
          (∑ m ∈ Finset.range (b1 + 1),
            C (∑ l ∈ Finset.range (a1 + 1),
              C (f_coord ⟨(0, 1, b1, a1), he⟩ * y0 * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l)) * X ^ (2 * m)) +
          (∑ m ∈ Finset.range (b1 + 1),
            C (∑ l ∈ Finset.range (a1 + 1),
              C (f_coord ⟨(0, 1, b1, a1), he⟩ * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l)) * X ^ (2 * m + 1)) by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _
        rw [pow_succ, show ∀ p1 p2 p3 p4 : BiPoly F, p1 * (p2 + X) * p3 * (p4 * X ^ (2 * m)) =
          (p1 * p2 * p3 * p4) * X ^ (2 * m) + (p1 * p3 * p4) * (X ^ (2 * m) * X) by intros; ring]
        refine congrArg₂ (· + ·) ?_ ?_
        · congr 1; simp only [← map_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
          apply Finset.sum_congr rfl; intro l _
          simp only [map_mul]; ring
        · congr 1; simp only [← map_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
          apply Finset.sum_congr rfl; intro l _
          simp only [map_mul]; ring]
      rw [coeff_add, coeff_add, finset_sum_coeff, finset_sum_coeff, finset_sum_coeff, finset_sum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      split_ifs with hij1 hij2
      · rcases hij1 with ⟨hi, hj⟩
        have hodd0 : (∑ m ∈ Finset.range (b1 + 1),
            (if j = 2 * m + 1 then ∑ l ∈ Finset.range (a1 + 1),
              C (f_coord ⟨(0, 1, b1, a1), he⟩ * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l) else 0).coeff i) = 0 := by
          apply Finset.sum_eq_zero; intro m _; rw [if_neg (by omega), coeff_zero]
        rw [hodd0, add_zero]
        by_cases hm : j / 2 < b1 + 1
        · rw [Finset.sum_eq_single (j / 2)]
          · rw [if_pos (by omega), finset_sum_coeff]
            by_cases hl : i / 2 < a1 + 1
            · rw [Finset.sum_eq_single (i / 2)]
              · rw [coeff_C_mul_X_pow, if_pos (by omega)]
              · intro l _ hne; rw [coeff_C_mul_X_pow, if_neg (by omega)]
              · intro hnot; exact absurd (Finset.mem_range.mpr hl) hnot
            · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := i / 2) (by omega)]; simp only [Nat.cast_zero, mul_zero, zero_mul]
              apply Finset.sum_eq_zero; intro l hl'
              have := Finset.mem_range.mp hl'; rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · intro m _ hne; rw [if_neg (by omega), coeff_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := j / 2) (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          apply Finset.sum_eq_zero; intro m hm'
          have := Finset.mem_range.mp hm'; rw [if_neg (by omega), coeff_zero]
      · rcases hij2 with ⟨hi, hj⟩
        have heven0 : (∑ m ∈ Finset.range (b1 + 1),
            (if j = 2 * m then ∑ l ∈ Finset.range (a1 + 1),
              C (f_coord ⟨(0, 1, b1, a1), he⟩ * y0 * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l) else 0).coeff i) = 0 := by
          apply Finset.sum_eq_zero; intro m _; rw [if_neg (by omega), coeff_zero]
        rw [heven0, zero_add]
        by_cases hm : j / 2 < b1 + 1
        · rw [Finset.sum_eq_single (j / 2)]
          · rw [if_pos (by omega), finset_sum_coeff]
            by_cases hl : i / 2 < a1 + 1
            · rw [Finset.sum_eq_single (i / 2)]
              · rw [coeff_C_mul_X_pow, if_pos (by omega)]
              · intro l _ hne; rw [coeff_C_mul_X_pow, if_neg (by omega)]
              · intro hnot; exact absurd (Finset.mem_range.mpr hl) hnot
            · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := i / 2) (by omega)]; simp only [Nat.cast_zero, mul_zero, zero_mul]
              apply Finset.sum_eq_zero; intro l hl'
              have := Finset.mem_range.mp hl'; rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · intro m _ hne; rw [if_neg (by omega), coeff_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := j / 2) (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          apply Finset.sum_eq_zero; intro m hm'
          have := Finset.mem_range.mp hm'; rw [if_neg (by omega), coeff_zero]
      · -- i is odd => both sums are 0!
        have hi_odd : i % 2 = 1 := by omega
        have h1 : (∑ m ∈ Finset.range (b1 + 1), (if j = 2 * m then ∑ l ∈ Finset.range (a1 + 1),
            C (f_coord ⟨(0, 1, b1, a1), he⟩ * y0 * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
              ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l) else 0).coeff i) = 0 := by
          apply Finset.sum_eq_zero; intro m _
          split_ifs
          · rw [finset_sum_coeff]; apply Finset.sum_eq_zero; intro l _; rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · simp
        have h2 : (∑ m ∈ Finset.range (b1 + 1), (if j = 2 * m + 1 then ∑ l ∈ Finset.range (a1 + 1),
            C (f_coord ⟨(0, 1, b1, a1), he⟩ * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
              ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l) else 0).coeff i) = 0 := by
          apply Finset.sum_eq_zero; intro m _
          split_ifs
          · rw [finset_sum_coeff]; apply Finset.sum_eq_zero; intro l _; rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · simp
        rw [h1, h2, add_zero]
    · -- k1 = 1, r1 = 0: term is 0!
      simp only [true_and, false_and, zero_ne_one, one_ne_zero, and_false, ↓reduceIte]
      unfold shiftBi; simp
  -- Similarly for f1 = Fpoly.coeff 1!
  have hshift_f1 : ∀ i j, ((shiftBi x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
      if i % 2 = 0 ∧ j % 2 = 0 then A1 (i / 2) (j / 2)
      else if i % 2 = 1 ∧ j % 2 = 0 then C0 (i / 2) (j / 2)
      else 0 := by
    intro i j
    have hf1 : Fpoly.coeff 1 =
        ∑ e : KerDIdx wY W_F 1,
          if e.1.1 = 1 ∧ e.1.2.1 = 0 then
            C (C (f_coord e)) * (C (X ^ 2) ^ e.1.2.2.2) * (X ^ 2) ^ e.1.2.2.1
          else if e.1.1 = 0 ∧ e.1.2.1 = 1 then
            C (C (f_coord e)) * C X * (C (X ^ 2) ^ e.1.2.2.2) * (X ^ 2) ^ e.1.2.2.1
          else 0 := by
      dsimp [Fpoly]; rw [finset_sum_coeff]
      apply Finset.sum_congr rfl; intro ⟨⟨k1, r1, b1, a1⟩, he⟩ _
      have hmem := (mem_kerDIdxFinset_iff wY W_F 1 hwY k1 r1 b1 a1).mp he
      have hcases : (k1 = 0 ∧ r1 = 0) ∨ (k1 = 1 ∧ r1 = 0) ∨ (k1 = 0 ∧ r1 = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [zero_ne_one, false_and, true_and, and_false, ↓reduceIte]
        unfold kerDBasisPoly cC cR cY cX; dsimp only
        rw [pow_zero, pow_zero, one_mul, one_mul,
          show C (C (C (f_coord ⟨(0, 0, b1, a1), he⟩))) *
              ((C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
            C (C (C (f_coord ⟨(0, 0, b1, a1), he⟩)) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by
          simp only [map_mul, map_pow]; ring,
          coeff_C, if_neg one_ne_zero]
      · simp only [true_and, ↓reduceIte]
        unfold kerDBasisPoly cC cR cY cX; dsimp only
        rw [pow_one, pow_zero, mul_one,
          show C (C (C (f_coord ⟨(1, 0, b1, a1), he⟩))) *
              (X * (C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
            X * C (C (C (f_coord ⟨(1, 0, b1, a1), he⟩)) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by
          simp only [map_mul, map_pow]; ring,
          coeff_X_mul, coeff_C, if_pos rfl]
      · simp only [zero_ne_one, false_and, ↓reduceIte, true_and]
        unfold kerDBasisPoly cC cR cY cX; dsimp only
        rw [pow_zero, pow_one, one_mul,
          show C (C (C (f_coord ⟨(0, 1, b1, a1), he⟩))) *
              ((C X + C (C X) * X) * (C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
            C (C (C (f_coord ⟨(0, 1, b1, a1), he⟩)) * X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) +
            X * C (C (C (f_coord ⟨(0, 1, b1, a1), he⟩)) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by
          simp only [map_mul, map_pow]; ring,
          coeff_add, coeff_C, if_neg one_ne_zero, zero_add, coeff_X_mul, coeff_C, if_pos rfl]
    rw [hf1]
    have hshift_sum : ∀ (S : Finset (KerDIdx wY W_F 1)) (g : KerDIdx wY W_F 1 → BiPoly F),
        shiftBi x0 y0 (∑ e ∈ S, g e) = ∑ e ∈ S, shiftBi x0 y0 (g e) := by
      intro S g; classical
      induction S using Finset.induction_on with
      | empty => unfold shiftBi; simp
      | insert a S ha ih => rw [Finset.sum_insert ha, shiftBi_add, ih, Finset.sum_insert ha]
    rw [hshift_sum, finset_sum_coeff, finset_sum_coeff]
    have hRHS : (if i % 2 = 0 ∧ j % 2 = 0 then A1 (i / 2) (j / 2)
        else if i % 2 = 1 ∧ j % 2 = 0 then C0 (i / 2) (j / 2)
        else 0) =
        ∑ e : KerDIdx wY W_F 1,
          if i % 2 = 0 ∧ j % 2 = 0 then
            (if e.1.1 = 1 ∧ e.1.2.1 = 0 then
              f_coord e * (Nat.choose e.1.2.2.2 (i / 2) : F) * (x0 ^ 2) ^ (e.1.2.2.2 - i / 2) *
                ((Nat.choose e.1.2.2.1 (j / 2) : F) * (y0 ^ 2) ^ (e.1.2.2.1 - j / 2))
             else if e.1.1 = 0 ∧ e.1.2.1 = 1 then
              f_coord e * x0 * (Nat.choose e.1.2.2.2 (i / 2) : F) * (x0 ^ 2) ^ (e.1.2.2.2 - i / 2) *
                ((Nat.choose e.1.2.2.1 (j / 2) : F) * (y0 ^ 2) ^ (e.1.2.2.1 - j / 2))
             else 0)
          else if i % 2 = 1 ∧ j % 2 = 0 then
            (if e.1.1 = 0 ∧ e.1.2.1 = 1 then
              f_coord e * (Nat.choose e.1.2.2.2 (i / 2) : F) * (x0 ^ 2) ^ (e.1.2.2.2 - i / 2) *
                ((Nat.choose e.1.2.2.1 (j / 2) : F) * (y0 ^ 2) ^ (e.1.2.2.1 - j / 2))
             else 0)
          else 0 := by
      split_ifs <;> [rfl; rfl; simp]
    rw [hRHS]
    apply Finset.sum_congr rfl; intro ⟨⟨k1, r1, b1, a1⟩, he⟩ _
    have hmem := (mem_kerDIdxFinset_iff wY W_F 1 hwY k1 r1 b1 a1).mp he
    have hcases : (k1 = 1 ∧ r1 = 0) ∨ (k1 = 0 ∧ r1 = 1) ∨ (k1 = 0 ∧ r1 = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [true_and, false_and, zero_ne_one, one_ne_zero, and_false, ↓reduceIte]
      rw [shiftBi_mul, shiftBi_mul, shiftBi_C, shiftBi_pow, shiftBi_C, shiftBi_pow, shiftBi_pow, shiftBi_X]
      simp only [C_comp, pow_comp, X_comp, ← map_pow, hpow_even, hpow_even_Y]
      rw [show C (C (f_coord ⟨(1, 0, b1, a1), he⟩)) *
          C (∑ l ∈ Finset.range (a1 + 1), C ((Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l)) * X ^ (2 * l)) *
          (∑ m ∈ Finset.range (b1 + 1), C (C ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * m)) =
          ∑ m ∈ Finset.range (b1 + 1),
            C (∑ l ∈ Finset.range (a1 + 1),
              C (f_coord ⟨(1, 0, b1, a1), he⟩ * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l)) * X ^ (2 * m) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        rw [← mul_assoc, ← map_mul, ← map_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1; congr 1; apply Finset.sum_congr rfl; intro l _
        simp only [map_mul]; ring]
      rw [finset_sum_coeff, finset_sum_coeff]; simp_rw [coeff_C_mul_X_pow]
      split_ifs with hij1 hij2
      · rcases hij1 with ⟨hi, hj⟩
        by_cases hm : j / 2 < b1 + 1
        · rw [Finset.sum_eq_single (j / 2)]
          · rw [if_pos (by omega), finset_sum_coeff]
            by_cases hl : i / 2 < a1 + 1
            · rw [Finset.sum_eq_single (i / 2)]
              · rw [coeff_C_mul_X_pow, if_pos (by omega)]
              · intro l _ hne; rw [coeff_C_mul_X_pow, if_neg (by omega)]
              · intro hnot; exact absurd (Finset.mem_range.mpr hl) hnot
            · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := i / 2) (by omega)]; simp only [Nat.cast_zero, mul_zero, zero_mul]
              apply Finset.sum_eq_zero; intro l hl'; have := Finset.mem_range.mp hl'; rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · intro m _ hne; rw [if_neg (by omega), coeff_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := j / 2) (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          apply Finset.sum_eq_zero; intro m hm'; have := Finset.mem_range.mp hm'; rw [if_neg (by omega), coeff_zero]
      · apply Finset.sum_eq_zero; intro m _
        by_cases hmj : j = 2 * m
        · rw [if_pos hmj, finset_sum_coeff]; apply Finset.sum_eq_zero; intro l _; rw [coeff_C_mul_X_pow, if_neg (by omega)]
        · rw [if_neg hmj, coeff_zero]
      · apply Finset.sum_eq_zero; intro m _; rw [if_neg (by omega), coeff_zero]
    · simp only [true_and, false_and, zero_ne_one, one_ne_zero, and_false, ↓reduceIte]
      rw [shiftBi_mul, shiftBi_mul, shiftBi_mul, shiftBi_C, shiftBi_C, shiftBi_pow, shiftBi_C,
        shiftBi_pow, shiftBi_pow, shiftBi_X]
      simp only [C_comp, pow_comp, X_comp, ← map_pow, hpow_even, hpow_even_Y]
      rw [show C (C (f_coord ⟨(0, 1, b1, a1), he⟩)) * C (C x0 + X) *
          C (∑ l ∈ Finset.range (a1 + 1), C ((Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l)) * X ^ (2 * l)) *
          (∑ m ∈ Finset.range (b1 + 1), C (C ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * m)) =
          ∑ m ∈ Finset.range (b1 + 1),
            C ((∑ l ∈ Finset.range (a1 + 1),
                C (f_coord ⟨(0, 1, b1, a1), he⟩ * x0 * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                  ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l)) +
               (∑ l ∈ Finset.range (a1 + 1),
                C (f_coord ⟨(0, 1, b1, a1), he⟩ * (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                  ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) * X ^ (2 * l + 1))) * X ^ (2 * m) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        rw [← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← Finset.sum_add_distrib]
        congr 1; congr 1
        rw [show C (f_coord ⟨(0, 1, b1, a1), he⟩) * (C x0 + X) *
          (∑ l ∈ Finset.range (a1 + 1), C ((Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l)) * X ^ (2 * l)) *
          C ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m)) =
          ∑ l ∈ Finset.range (a1 + 1),
            (C (f_coord ⟨(0, 1, b1, a1), he⟩) * (C x0 + X) *
              (C ((Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l)) * X ^ (2 * l)) *
              C ((Nat.choose b1 m : F) * (y0 ^ 2) ^ (b1 - m))) by
          rw [Finset.mul_sum, Finset.sum_mul]]
        apply Finset.sum_congr rfl; intro l _
        rw [pow_succ]; simp only [map_mul]; ring]
      rw [finset_sum_coeff, finset_sum_coeff]; simp_rw [coeff_C_mul_X_pow]
      split_ifs with hij1 hij2
      · rcases hij1 with ⟨hi, hj⟩
        by_cases hm : j / 2 < b1 + 1
        · rw [Finset.sum_eq_single (j / 2)]
          · rw [if_pos (by omega), coeff_add, finset_sum_coeff, finset_sum_coeff]
            have hodd0 : (∑ l ∈ Finset.range (a1 + 1), (C (f_coord ⟨(0, 1, b1, a1), he⟩ *
                (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                ((Nat.choose b1 (j / 2) : F) * (y0 ^ 2) ^ (b1 - j / 2))) * X ^ (2 * l + 1)).coeff i) = 0 := by
              apply Finset.sum_eq_zero; intro l _; rw [coeff_C_mul_X_pow, if_neg (by omega)]
            rw [hodd0, add_zero]
            by_cases hl : i / 2 < a1 + 1
            · rw [Finset.sum_eq_single (i / 2)]
              · rw [coeff_C_mul_X_pow, if_pos (by omega)]
              · intro l _ hne; rw [coeff_C_mul_X_pow, if_neg (by omega)]
              · intro hnot; exact absurd (Finset.mem_range.mpr hl) hnot
            · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := i / 2) (by omega)]; simp only [Nat.cast_zero, mul_zero, zero_mul]
              apply Finset.sum_eq_zero; intro l hl'; have := Finset.mem_range.mp hl'; rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · intro m _ hne; rw [if_neg (by omega), coeff_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := j / 2) (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          apply Finset.sum_eq_zero; intro m hm'; have := Finset.mem_range.mp hm'; rw [if_neg (by omega), coeff_zero]
      · rcases hij2 with ⟨hi, hj⟩
        by_cases hm : j / 2 < b1 + 1
        · rw [Finset.sum_eq_single (j / 2)]
          · rw [if_pos (by omega), coeff_add, finset_sum_coeff, finset_sum_coeff]
            have heven0 : (∑ l ∈ Finset.range (a1 + 1), (C (f_coord ⟨(0, 1, b1, a1), he⟩ * x0 *
                (Nat.choose a1 l : F) * (x0 ^ 2) ^ (a1 - l) *
                ((Nat.choose b1 (j / 2) : F) * (y0 ^ 2) ^ (b1 - j / 2))) * X ^ (2 * l)).coeff i) = 0 := by
              apply Finset.sum_eq_zero; intro l _; rw [coeff_C_mul_X_pow, if_neg (by omega)]
            rw [heven0, zero_add]
            by_cases hl : i / 2 < a1 + 1
            · rw [Finset.sum_eq_single (i / 2)]
              · rw [coeff_C_mul_X_pow, if_pos (by omega)]
              · intro l _ hne; rw [coeff_C_mul_X_pow, if_neg (by omega)]
              · intro hnot; exact absurd (Finset.mem_range.mpr hl) hnot
            · rw [Nat.choose_eq_zero_of_lt (n := a1) (k := i / 2) (by omega)]; simp only [Nat.cast_zero, mul_zero, zero_mul]
              apply Finset.sum_eq_zero; intro l hl'; have := Finset.mem_range.mp hl'; rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · intro m _ hne; rw [if_neg (by omega), coeff_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
        · rw [Nat.choose_eq_zero_of_lt (n := b1) (k := j / 2) (by omega)]; simp only [Nat.cast_zero, zero_mul, mul_zero]
          apply Finset.sum_eq_zero; intro m hm'; have := Finset.mem_range.mp hm'; rw [if_neg (by omega), coeff_zero]
      · apply Finset.sum_eq_zero; intro m _; rw [if_neg (by omega), coeff_zero]
    · simp only [true_and, false_and, zero_ne_one, one_ne_zero, and_false, ↓reduceIte]
      unfold shiftBi; simp
  -- Finally read off biMultGE (2*k - 1) for both f0 and f1!
  constructor
  · intro i j hij
    rw [hshift_f0]
    split_ifs with h1 h2
    · exact hA0_zero (i / 2) (j / 2) (by omega)
    · exact hC0_zero (i / 2) (j / 2) (by omega)
    · rfl
  · intro i j hij
    rw [hshift_f1]
    split_ifs with h1 h2
    · exact hA1_zero (i / 2) (j / 2) (by omega)
    · exact hC0_zero (i / 2) (j / 2) (by omega)
    · rfl

/-! ### Part 3: Frobenius `f_1 = 0` descent for `deg_R = 2` over a finite field of char 2 -/

/-- Over any finite field `F` of characteristic 2, the Frobenius map `x ↦ x^2` is a ring equivalence,
giving an exact square-root ring homomorphism `frobSqrt : F →+* F` with `(frobSqrt a)^2 = a`! -/
noncomputable def frobEquiv (F : Type*) [Field F] [Fintype F] [CharP F 2] : F ≃+* F :=
  RingEquiv.ofBijective (frobenius F 2)
    ((Fintype.bijective_iff_injective_and_card (frobenius F 2)).mpr
      ⟨frobenius_inj F 2, rfl⟩)

lemma frobEquiv_symm_sq {F : Type*} [Field F] [Fintype F] [CharP F 2] (a : F) :
    ((frobEquiv F).symm a) ^ 2 = a := by
  have h := (frobEquiv F).apply_symm_apply a
  change frobenius F 2 ((frobEquiv F).symm a) = a at h
  rwa [frobenius_def] at h



end KerDLocalOrders

end B6401KerDOrders
end ProximityPrize.SubmissionBinaryLower
end UnitOfB6401KerDOrders
