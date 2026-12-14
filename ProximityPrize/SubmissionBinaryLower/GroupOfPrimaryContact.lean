import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp

-- Source unit FilteredJets.lean
section UnitOfFilteredJets
set_option Elab.async false

/-! Refine the global interpolation of PR 694 by retaining the seed degree of
each local normal-form coefficient. All polynomial spaces below are the ones
in the promoted binary submission, with its original Lean 4.36 toolchain. -/

namespace ProximityPrize.SubmissionBinaryLower.B6402FilteredJets

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

def localWeight (e : ℕ × ℕ × ℕ × ℕ) : ℕ := e.1 + e.2.1 + 2*e.2.2.2

theorem reduction_preserves_weight (m s q j a b : ℕ) (idx : LocalBasisIdx m s)
    (hn : reduceMonomialCoords m s q j a b idx ≠ 0) :
    localWeight idx.1 = q+j+2*b := by
  induction a generalizing q j b with
  | zero =>
    simp only [reduceMonomialCoords] at hn
    split at hn
    · rename_i h; rw [h]; rfl
    · contradiction
  | succ a ih =>
    simp only [reduceMonomialCoords] at hn
    split at hn
    · contradiction
    · split at hn
      · dsimp only at hn
        split at hn
        · rename_i h; rw [h]; rfl
        · contradiction
      · dsimp only at hn
        by_cases h : reduceMonomialCoords m s q (j-2) a (b+1) idx = 0
        · rw [h, zero_add] at hn
          have := ih _ _ _ hn
          omega
        · have := ih _ _ _ h
          omega

private theorem graded_tail {F : Type*} [Field F] (m s k r a' b' : ℕ)
    (idx : LocalBasisIdx m s) (x0 : F) (y0 : Polynomial F) (hy : y0.natDegree ≤ 1)
    (hr : r < 2) :
    let t : Polynomial F := if r = 0 then
        ((reduceMonomialCoords m s 0 k a' b' idx : ℕ) : Polynomial F)
      else y0 * ((reduceMonomialCoords m s 0 k a' b' idx : ℕ) : Polynomial F) +
        C x0 * ((reduceMonomialCoords m s 0 (k+1) a' b' idx : ℕ) : Polynomial F) +
        ((reduceMonomialCoords m s 1 k a' b' idx : ℕ) : Polynomial F)
    t ≠ 0 → t.natDegree + localWeight idx.1 ≤ k+r+2*b' := by
  dsimp only
  have hconst (n : ℕ) : ((n : ℕ) : Polynomial F).natDegree = 0 := natDegree_natCast n
  by_cases h0 : r = 0
  · simp only [h0, ↓reduceIte]
    intro hn
    have hn' : reduceMonomialCoords m s 0 k a' b' idx ≠ 0 := by
      intro h; simp [h] at hn
    rw [hconst, reduction_preserves_weight _ _ _ _ _ _ _ hn']
    omega
  · simp only [h0, ↓reduceIte]
    intro hn
    by_cases h : reduceMonomialCoords m s 0 k a' b' idx = 0
    · rw [h] at hn ⊢
      simp only [Nat.cast_zero, mul_zero, zero_add] at hn ⊢
      have hw : localWeight idx.1 = k+1+2*b' := by
        by_cases h' : reduceMonomialCoords m s 0 (k+1) a' b' idx = 0
        · rw [h'] at hn
          simp only [Nat.cast_zero, mul_zero, zero_add] at hn
          have hh : reduceMonomialCoords m s 1 k a' b' idx ≠ 0 := by
            intro hh; simp [hh] at hn
          have := reduction_preserves_weight _ _ _ _ _ _ _ hh
          omega
        · simpa using reduction_preserves_weight _ _ _ _ _ _ _ h'
      have hdeg := natDegree_add_le
        (C x0 * (reduceMonomialCoords m s 0 (k+1) a' b' idx : Polynomial F))
        (reduceMonomialCoords m s 1 k a' b' idx : Polynomial F)
      have hmul := natDegree_mul_le (p := C x0)
        (q := (reduceMonomialCoords m s 0 (k+1) a' b' idx : Polynomial F))
      simp only [natDegree_C, natDegree_natCast, zero_add, Nat.max_zero] at hdeg hmul
      omega
    · have hw := reduction_preserves_weight _ _ _ _ _ _ _ h
      have hd : (y0 * (reduceMonomialCoords m s 0 k a' b' idx : Polynomial F) +
          C x0 * (reduceMonomialCoords m s 0 (k+1) a' b' idx : Polynomial F) +
          (reduceMonomialCoords m s 1 k a' b' idx : Polynomial F)).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact natDegree_mul_le.trans (by simp_all)
          · exact natDegree_mul_le.trans (by simp)
        · simp
      omega

theorem localNF_degree {F : Type*} [Field F] {wY W s m : ℕ} (hwY : 1 ≤ wY)
    (x0 : F) (y0 : Polynomial F) (hy : y0.natDegree ≤ 1)
    (e : KerDIdx wY W s) (idx : LocalBasisIdx m s)
    (hne : kerDLocalNF m s (C x0) y0 e.1 idx ≠ 0) :
    (kerDLocalNF m s (C x0) y0 e.1 idx).natDegree + (localWeight idx.1 - s)
      ≤ 2*e.1.2.2.1+e.1.2.1 := by
  have plain := natDegree_kerDLocalNF_le_exact (dy := 1) hwY x0 y0 hy e idx
  simp only [one_mul] at plain
  by_cases hsmall : localWeight idx.1 ≤ s
  · omega
  rcases e with ⟨⟨k,r,b,a⟩, hem⟩
  have hm := (mem_kerDIdxFinset_iff wY W s hwY k r b a).mp hem
  dsimp only at plain ⊢
  let term (i j : ℕ) := (Nat.choose a i : Polynomial F) * (C x0 ^ 2) ^ (a-i) *
    ((Nat.choose b j : Polynomial F) * (y0^2)^(b-j)) *
    (if r = 0 then ((reduceMonomialCoords m s 0 k i j idx : ℕ) : Polynomial F)
     else y0 * ((reduceMonomialCoords m s 0 k i j idx : ℕ) : Polynomial F) +
       C x0 * ((reduceMonomialCoords m s 0 (k+1) i j idx : ℕ) : Polynomial F) +
       ((reduceMonomialCoords m s 1 k i j idx : ℕ) : Polynomial F))
  change (∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1), term i j) ≠ 0 at hne
  change (∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1), term i j).natDegree + _ ≤ _
  have ht (i j : ℕ) (hj : j ≤ b) (hn : term i j ≠ 0) :
      (term i j).natDegree + localWeight idx.1 ≤ k+r+2*b := by
    unfold term at hn ⊢
    have htail := graded_tail m s k r i j idx x0 y0 hy hm.1 (right_ne_zero_of_mul hn)
    have hC : (((a.choose i : Polynomial F) * (C x0 ^ 2) ^ (a-i))).natDegree = 0 := by
      have heq : ((a.choose i : Polynomial F) * (C x0 ^ 2) ^ (a-i)) =
          C ((a.choose i : F) * (x0 ^ 2) ^ (a-i)) := by simp
      rw [heq,natDegree_C]
    have hy' : ((b.choose j : Polynomial F) * (y0^2)^(b-j)).natDegree ≤ 2*(b-j) := by
      apply natDegree_mul_le.trans
      simp only [natDegree_natCast, zero_add]
      apply natDegree_pow_le.trans
      have hh := natDegree_pow_le (p := y0) (n := 2)
      nlinarith [Nat.mul_le_mul_left (b-j) (show (y0^2).natDegree ≤ 2 by omega)]
    have hp := natDegree_mul_le (p := (a.choose i : Polynomial F) * (C x0 ^ 2) ^ (a-i))
      (q := (b.choose j : Polynomial F) * (y0^2)^(b-j))
    exact (Nat.add_le_add_right natDegree_mul_le _).trans (by omega)
  obtain ⟨i,hi,his⟩ : ∃ i ∈ Finset.range (a+1), (∑ j ∈ Finset.range (b+1), term i j) ≠ 0 := by
    by_contra! hn; exact hne (Finset.sum_eq_zero hn)
  obtain ⟨j,hj,hjs⟩ : ∃ j ∈ Finset.range (b+1), term i j ≠ 0 := by
    by_contra! hn; exact his (Finset.sum_eq_zero hn)
  have one := ht i j (by simpa using hj) hjs
  have hsum : (∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1), term i j).natDegree ≤
      k+r+2*b-localWeight idx.1 := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x _ => ?_)
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun y hy' => ?_)
    by_cases hn : term x y = 0
    · simp [hn]
    · have := ht x y (by simpa using hy') hn
      dsimp only [Function.comp_apply]
      omega
  omega

/-- Adapted from PR 694's weighted interpolation theorem. Each local coordinate
only contributes coefficients up to its own possible seed degree. -/
theorem exists_global_contact_interpolant_filtered {F ι : Type*} [Field F] [CharP F 2] [Fintype ι]
    (x : ι → F) (y : ι → Polynomial F) {wY W0 s0 m0 D_ZF : ℕ}
    (hwY : 1 ≤ wY) (hy : ∀ i, (y i).natDegree ≤ 1)
    (hD_ge : W0 / wY ≤ D_ZF)
    (hloc : ∀ idx : LocalBasisIdx m0 s0, localWeight idx.1 - s0 ≤ D_ZF)
    (hsurplus : Fintype.card ι * (∑ idx ∈ localBasisFinset m0 s0, (D_ZF+1-(localWeight idx-s0))) + yWeightSum wY W0 s0 <
      varsKerDExact wY W0 s0 * (D_ZF + 1)) :
    ∃ (Q : ContactPoly (Polynomial F)) (f_coord : KerDIdx wY W0 s0 → Polynomial F),
      Q = ∑ e : KerDIdx wY W0 s0, cC (f_coord e) * kerDBasisPoly e.1 ∧
      Q ≠ 0 ∧ contactDeriv Q = 0 ∧ Q.natDegree ≤ s0 ∧ wdeg wY Q ≤ W0 ∧
      wYZ 1 Q ≤ D_ZF ∧
      (∀ e : KerDIdx wY W0 s0, (f_coord e).natDegree + (2 * e.1.2.2.1 + e.1.2.1) ≤ D_ZF) ∧
      ∀ i : ι, twOrdGE (∑ e : KerDIdx wY W0 s0, locC (f_coord e) * kerDLocalPoly (C (x i)) (y i) e.1) m0 := by
  classical
  let cap (e : KerDIdx wY W0 s0) : ℕ := D_ZF + 1 - (2 * e.1.2.2.1 + e.1.2.1)
  have hbr_le : ∀ e : KerDIdx wY W0 s0, (2 * e.1.2.2.1 + e.1.2.1) ≤ D_ZF := by
    intro ⟨⟨k, r, b, a⟩, he⟩
    have hmem := (mem_kerDIdxFinset_iff wY W0 s0 (by omega) k r b a).mp he
    have h1 : (2 * b + r) * wY ≤ W0 := by nlinarith [hmem.2.2]
    have h2 : 2 * b + r ≤ W0 / wY := (Nat.le_div_iff_mul_le (by omega : 0 < wY)).mpr h1
    exact h2.trans hD_ge
  let I := Σ e : KerDIdx wY W0 s0, Fin (cap e)
  let rowCap (idx : LocalBasisIdx m0 s0) := D_ZF + 1 - (localWeight idx.1 - s0)
  let J := ι × (Σ idx : LocalBasisIdx m0 s0, Fin (rowCap idx))
  let cPoly (v : I → F) (e : KerDIdx wY W0 s0) : Polynomial F :=
    ∑ t : Fin (cap e), C (v ⟨e, t⟩) * X ^ t.val
  let L : (I → F) →ₗ[F] (J → F) :=
    { toFun := fun v j =>
        let i := j.1
        let idx := j.2.1
        let t := j.2.2
        (∑ e : KerDIdx wY W0 s0, cPoly v e * kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx).coeff t.val
      map_add' := by
        intro v1 v2; funext ⟨i, idx, t⟩
        have hc : ∀ e, cPoly (v1 + v2) e = cPoly v1 e + cPoly v2 e := fun e => by
          dsimp [cPoly]; simp [add_mul, Finset.sum_add_distrib]
        simp only [hc, add_mul, Finset.sum_add_distrib, coeff_add, finset_sum_coeff, Pi.add_apply]
      map_smul' := by
        intro a v; funext ⟨i, idx, t⟩
        have hc : ∀ e, cPoly (a • v) e = C a * cPoly v e := fun e => by
          dsimp [cPoly]; simp [Finset.mul_sum, mul_assoc]
        simp only [hc, mul_assoc, ← Finset.mul_sum, finset_sum_coeff, coeff_C_mul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply] }
  have hcard : Fintype.card J < Fintype.card I := by
    have hI_eq : Fintype.card I + yWeightSum wY W0 s0 = varsKerDExact wY W0 s0 * (D_ZF + 1) := by
      simp only [I, Fintype.card_sigma, Fintype.card_fin]
      have hsum_y : yWeightSum wY W0 s0 = ∑ e : KerDIdx wY W0 s0, (2 * e.1.2.2.1 + e.1.2.1) := by
        unfold yWeightSum; rw [← Finset.sum_coe_sort]
      rw [hsum_y, ← Finset.sum_add_distrib]
      trans ∑ _e : KerDIdx wY W0 s0, (D_ZF + 1)
      · apply Finset.sum_congr rfl; intro e _
        have hle := hbr_le e
        dsimp [cap]; omega
      · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_kerDIdx wY W0 s0 (by omega)]
    have hJ : Fintype.card J = Fintype.card ι *
        (∑ idx ∈ localBasisFinset m0 s0, (D_ZF+1-(localWeight idx-s0))) := by
      simp only [J, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, rowCap]
      exact congrArg (Fintype.card ι * ·) (Finset.sum_coe_sort (localBasisFinset m0 s0) (fun idx => D_ZF+1-(localWeight idx-s0)))
    omega
  obtain ⟨v, hv_ne, hLv⟩ := exists_ne_zero_ker_linearMap L hcard
  let Q : ContactPoly (Polynomial F) := ∑ e : KerDIdx wY W0 s0, cC (cPoly v e) * kerDBasisPoly e.1
  have hQne : Q ≠ 0 := by
    intro hQ0; apply hv_ne; funext ⟨e, t⟩
    have hc0 : cPoly v e = 0 := by
      rcases e with ⟨⟨k, r, b, a⟩, he⟩
      have hr := ((mem_kerDIdxFinset_iff wY W0 s0 (by omega) k r b a).mp he).1
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have h := congrArg (fun P : ContactPoly (Polynomial F) => ((P.coeff k).coeff (2 * b)).coeff (2 * a)) hQ0
        dsimp only [Q] at h; rw [coeff_sum_kerDBasisPoly (by omega), coeff_zero, coeff_zero, coeff_zero] at h
        simpa [he] using h
      · have h := congrArg (fun P : ContactPoly (Polynomial F) => ((P.coeff k).coeff (2 * b + 1)).coeff (2 * a)) hQ0
        dsimp only [Q] at h; rw [coeff_sum_kerDBasisPoly (by omega), coeff_zero, coeff_zero, coeff_zero] at h
        have h1 : (2 * b + 1) % 2 = 1 := by omega
        have h2 : (2 * a) % 2 = 0 := by omega
        have h3 : (2 * b + 1) / 2 = b := by omega
        have h4 : (2 * a) / 2 = a := by omega
        simpa [h1, h2, h3, h4, he] using h
    have ht := congrArg (fun p : Polynomial F => p.coeff t.val) hc0
    dsimp only [cPoly] at ht; rw [finset_sum_coeff, coeff_zero, Finset.sum_eq_single t] at ht
    · simpa [coeff_C_mul, coeff_X_pow] using ht
    · intro t' _ hne; have : t'.val ≠ t.val := fun h => hne (Fin.ext h)
      simp [coeff_C_mul, coeff_X_pow, this.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQmem : contactDeriv Q = 0 ∧ Q.natDegree ≤ s0 ∧ wdeg wY Q ≤ W0 := by
    refine (mem_kerD_iff_exists_unique_coords hwY Q).mpr ⟨cPoly v, rfl, ?_⟩
    intro c' hc'; funext ⟨⟨k, r, b, a⟩, he⟩
    have hr := ((mem_kerDIdxFinset_iff wY W0 s0 (by omega) k r b a).mp he).1
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · have h := congrArg (fun P : ContactPoly (Polynomial F) => ((P.coeff k).coeff (2 * b)).coeff (2 * a)) hc'
      dsimp only [Q] at h; rw [coeff_sum_kerDBasisPoly (by omega), coeff_sum_kerDBasisPoly (by omega)] at h
      simpa [he] using h.symm
    · have h := congrArg (fun P : ContactPoly (Polynomial F) => ((P.coeff k).coeff (2 * b + 1)).coeff (2 * a)) hc'
      dsimp only [Q] at h; rw [coeff_sum_kerDBasisPoly (by omega), coeff_sum_kerDBasisPoly (by omega)] at h
      have h1 : (2 * b + 1) % 2 = 1 := by omega
      have h2 : (2 * a) % 2 = 0 := by omega
      have h3 : (2 * b + 1) / 2 = b := by omega
      have h4 : (2 * a) / 2 = a := by omega
      simpa [h1, h2, h3, h4, he] using h.symm
  have hc_wtd : ∀ e : KerDIdx wY W0 s0, (cPoly v e).natDegree + (2 * e.1.2.2.1 + e.1.2.1) ≤ D_ZF := by
    intro e
    have hle := hbr_le e
    have hdeg : (cPoly v e).natDegree ≤ D_ZF - (2 * e.1.2.2.1 + e.1.2.1) := by
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ => ?_)
      have ht := t.isLt; dsimp [cap] at ht
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    omega
  have hwQ : wYZ 1 Q ≤ D_ZF := wYZ_sum_kerDBasisPoly_le (by omega) (cPoly v) (fun e _ => by simpa using hc_wtd e)
  refine ⟨Q, cPoly v, rfl, hQne, hQmem.1, hQmem.2.1, hQmem.2.2, hwQ, hc_wtd, ?_⟩
  intro i
  have hNF0 : ∀ idx : LocalBasisIdx m0 s0,
      (∑ e : KerDIdx wY W0 s0, cPoly v e * kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx) = 0 := by
    intro idx
    have hdeg : (∑ e : KerDIdx wY W0 s0, cPoly v e * kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx).natDegree ≤
        D_ZF - (localWeight idx.1 - s0) := by
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
      dsimp only [Function.comp_apply]
      by_cases hn : kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx = 0
      · simp [hn]
      · have h1 := hc_wtd e
        have h2 := localNF_degree hwY (x i) (y i) (hy i) e idx hn
        exact natDegree_mul_le.trans (by omega)
    ext t; rw [coeff_zero]
    by_cases ht : t < rowCap idx
    · exact congrFun hLv (i, ⟨idx, ⟨t, ht⟩⟩)
    · have := hloc idx; dsimp only [rowCap] at ht
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hEq : (∑ e : KerDIdx wY W0 s0, locC (cPoly v e) * kerDLocalPoly (C (x i)) (y i) e.1) =
      ∑ e : KerDIdx wY W0 s0, locC (cPoly v e) *
        (kerDLocalPoly (C (x i)) (y i) e.1 -
          ∑ idx : LocalBasisIdx m0 s0, locC (kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx) * localBasisElem idx.1) := by
    have hzero : (∑ e : KerDIdx wY W0 s0, locC (cPoly v e) *
        ∑ idx : LocalBasisIdx m0 s0, locC (kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx) * localBasisElem idx.1) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro idx _
      have hsum : (∑ e : KerDIdx wY W0 s0, locC (cPoly v e) *
            (locC (kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx) * localBasisElem idx.1)) =
          locC (∑ e : KerDIdx wY W0 s0, cPoly v e * kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx) *
            localBasisElem idx.1 := by
        rw [show locC (∑ e : KerDIdx wY W0 s0, cPoly v e * kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx) =
              ∑ e : KerDIdx wY W0 s0, locC (cPoly v e * kerDLocalNF m0 s0 (C (x i)) (y i) e.1 idx)
              from by unfold locC; simp [map_sum], Finset.sum_mul]
        apply Finset.sum_congr rfl; intro e _; unfold locC; simp [map_mul, mul_assoc]
      rw [hsum, hNF0 idx]; simp [locC]
    rw [← sub_zero (G := LocalPoly (Polynomial F)) (∑ e : KerDIdx wY W0 s0, _), ← hzero,
      ← Finset.sum_sub_distrib (G := LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl; intro e _
    have hms : ∀ a b c : LocalPoly (Polynomial F), a * (b - c) = a * b - a * c := fun a b c =>
      eq_sub_of_add_eq (G := LocalPoly (Polynomial F)) (by rw [← mul_add, sub_add_cancel (G := LocalPoly (Polynomial F))])
    exact (hms _ _ _).symm
  rw [hEq]; apply twOrdGE_sum; intro e _
  have hmem := (mem_kerDIdxFinset_iff wY W0 s0 (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using twOrdGE_mul (twOrdGE_zero _)
    (twOrdGE_kerDLocalPoly_sub_NF m0 s0 (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 hmem.1 hmem.2.1)


theorem seed1811_surplus :
    2097152 * (∑ idx ∈ localBasisFinset 9 2, (1811+1-(localWeight idx-2))) +
      yWeightSum 1048575 (2*1482750*9-1) 2 <
      varsKerDExact 1048575 (2*1482750*9-1) 2 * (1811+1) := by
  rw [yWeightSum_eq_closed 1048575 (2*1482750*9-1) 2 (by decide)]
  have rows : (∑ idx ∈ localBasisFinset 9 2, (1811+1-(localWeight idx-2))) = 359724 := by decide
  rw [rows]
  norm_num [varsKerDExact,yWeightSumClosed,yWeightSumBlock,Finset.sum_range_succ,Finset.sum_range_zero]

/-- One global polynomial for every receiver, including all legal witnesses with
at least 1,482,750 matches. The source and target use the promoted formal basis. -/
theorem initial_interpolant_6402 {F ι : Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
    (hN : Fintype.card ι = 2097152) (x : ι ↪ F) (y : ι → Polynomial F)
    (hy : ∀ i, (y i).natDegree ≤ 1) :
    ∃ Q : ContactPoly (Polynomial F), Q ≠ 0 ∧ contactDeriv Q = 0 ∧
      Q.natDegree ≤ 2 ∧ wdeg 1048575 Q ≤ 26689499 ∧ wYZ 1 Q ≤ 1811 ∧
      ∀ (z : F) (P : Polynomial F) (S : Finset ι), P.natDegree ≤ 1048575 →
        1482750 ≤ S.card → (∀ i ∈ S, P.eval (x i) = (y i).eval z) →
        evalContact (evalZContact Q z) P = 0 := by
  have localCap (idx : LocalBasisIdx 9 2) : localWeight idx.1-2 ≤ 1811 := by
    rcases idx with ⟨⟨q,j,a,b⟩,h⟩
    have hh := (mem_localBasisFinset_iff 9 2 q j a b).mp h
    dsimp [localWeight]
    omega
  obtain ⟨Q,c,hQ,hn,hD,hR,hW,hYZ,_,hv⟩ :=
    exists_global_contact_interpolant_filtered (wY := 1048575) (W0 := 2*1482750*9-1) (D_ZF := 1811)
      (s0 := 2) (m0 := 9) x y (by decide) hy (by decide) localCap (by simpa only [hN] using seed1811_surplus)
  refine ⟨Q,hn,hD,hR,hW,hYZ,?_⟩
  intro z P S hP hS hfit
  rw [hQ]
  exact evalContact_eq_zero_of_global_coords x y (by decide) (by decide : 26689499 < 2*1482750*9)
    c hv z P hP S hS hfit

end ProximityPrize.SubmissionBinaryLower.B6402FilteredJets
end UnitOfFilteredJets

-- Source unit MixedDegree.lean
section UnitOfMixedDegree
set_option Elab.async false

/-! The mixed seed degree charged when removing genuine polynomial multiples
in the 6402 interpolation. Scaling R by Z^q reduces additivity to the
promoted weighted degree on Y and Z. -/

namespace ProximityPrize.SubmissionBinaryLower.B6402MixedDegree
open Polynomial B6401ContactKerD B6401QuotInterp
set_option autoImplicit false

variable {K : Type*} [Field K]
local notation "CP" => ContactPoly (Polynomial K)

noncomputable def slopeScale (q : ℕ) : BiPoly (Polynomial K) :=
  C (C ((Polynomial.X : Polynomial K)^q))

noncomputable def tilt (q : ℕ) (f : CP) : CP :=
  f.comp (C (slopeScale q)*Polynomial.X)

noncomputable def mixed (q : ℕ) (f : CP) : ℕ := wYZ q (tilt q f)

theorem coeff_tilt (q : ℕ) (f : CP) (k j i : ℕ) :
    ((((tilt q f).coeff k).coeff j).coeff i) =
      (((f.coeff k).coeff j).coeff i) * (Polynomial.X : Polynomial K)^(q*k) := by
  unfold tilt slopeScale
  rw [comp_C_mul_X_coeff,← C_pow,← C_pow,coeff_mul_C,coeff_mul_C,←pow_mul]

theorem tilt_ne_zero (q : ℕ) {f : CP} (hf : f≠0) : tilt q f ≠ 0 := by
  have hs : slopeScale (K:=K) q ≠ 0 := by
    unfold slopeScale; exact C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
  intro h
  apply hf
  exact (Polynomial.comp_C_mul_X_eq_zero_iff (p:=f) (mem_nonZeroDivisors_of_ne_zero hs)).mp h

theorem mixed_mul (q : ℕ) {f g : CP} (hf : f≠0) (hg : g≠0) :
    mixed q (f*g) = mixed q f + mixed q g := by
  unfold mixed tilt
  rw [mul_comp]
  exact wYZ_mul q (tilt_ne_zero q hf) (tilt_ne_zero q hg)

theorem mixed_le_iff (q bound : ℕ) (f : CP) :
    mixed q f ≤ bound ↔
      ∀ k j i, ((f.coeff k).coeff j).coeff i ≠ 0 →
        (((f.coeff k).coeff j).coeff i).natDegree + q*(j+k) ≤ bound := by
  unfold mixed
  rw [wYZ_le_iff]
  constructor
  · intro h k j i hn
    have hc : (((tilt q f).coeff k).coeff j).coeff i ≠ 0 := by
      rw [coeff_tilt]; exact mul_ne_zero hn (pow_ne_zero _ X_ne_zero)
    specialize h k j i hc
    rw [coeff_tilt,natDegree_mul hn (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at h
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
  · intro h k j i hn
    rw [coeff_tilt] at hn ⊢
    have hc := left_ne_zero_of_mul hn
    specialize h k j i hc
    rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h

theorem at_most_input (q : ℕ) (f : CP) :
    mixed q f ≤ wYZ q f + q*f.natDegree := by
  rw [mixed_le_iff]
  intro k j i hn
  have hcoeff : f.coeff k ≠ 0 := by intro h; simp [h] at hn
  have hk := le_natDegree_of_ne_zero hcoeff
  have hseed := (wYZ_le_iff q _ f).mp le_rfl k j i hn
  rw [Nat.mul_add]
  have hkr := Nat.mul_le_mul_left q hk
  omega

/-- The hard coefficient of Y^4 R supplies the lower endpoint of the price test. -/
theorem quartic_lower (q : ℕ) (f : CP) (hd : (f.coeff 1).natDegree=4) :
    5*q ≤ mixed q f := by
  have ha : f.coeff 1 ≠ 0 := by intro he; simp [he] at hd
  have hc : (f.coeff 1).coeff 4 ≠ 0 := by
    simpa only [←hd,coeff_natDegree] using leadingCoeff_ne_zero.mpr ha
  let a := (f.coeff 1).coeff 4
  have hz : a.coeff a.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hc
  have h := (mixed_le_iff q _ f).mp le_rfl 1 4 a.natDegree hz
  omega

theorem cofactor_cap (q T : ℕ) {f g : CP} (hf : f≠0) (hg : g≠0)
    (h : mixed q (f*g) ≤ T) : mixed q g ≤ T-mixed q f := by
  rw [mixed_mul q hf hg] at h; omega

lemma coordinate_bound {F : Type*} [Field F] [CharP F 2] {wY W s dy D : ℕ} (hwY : 0 < wY)
    (c : KerDIdx wY W s → Polynomial F)
    (hw : mixed dy (∑ e : KerDIdx wY W s, cC (c e) * kerDBasisPoly e.1) ≤ D) :
    ∀ e : KerDIdx wY W s, c e ≠ 0 → (c e).natDegree + dy * (2 * e.1.2.2.1 + e.1.2.1 + e.1.1) ≤ D := by
  intro ⟨⟨k, r, b, a⟩, he⟩ hne
  have hr := ((mem_kerDIdxFinset_iff wY W s hwY k r b a).mp he).1
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · have hcoeff : (((∑ e : KerDIdx wY W s, cC (c e) * kerDBasisPoly e.1).coeff k).coeff (2 * b)).coeff (2 * a) =
        c ⟨(k, 0, b, a), he⟩ := by
      rw [coeff_sum_kerDBasisPoly hwY]; simp [he]
    have hle := (mixed_le_iff dy D _).mp hw k (2 * b) (2 * a) (hcoeff.symm ▸ hne)
    rw [hcoeff] at hle; simpa using hle
  · have hcoeff : (((∑ e : KerDIdx wY W s, cC (c e) * kerDBasisPoly e.1).coeff k).coeff (2 * b + 1)).coeff (2 * a) =
        c ⟨(k, 1, b, a), he⟩ := by
      rw [coeff_sum_kerDBasisPoly hwY]
      have h1 : (2 * b + 1) % 2 = 1 := by omega
      have h2 : (2 * a) % 2 = 0 := by omega
      have h3 : (2 * b + 1) / 2 = b := by omega
      have h4 : (2 * a) / 2 = a := by omega
      simp [h1, h2, h3, h4, he]
    have hle := (mixed_le_iff dy D _).mp hw k (2 * b + 1) (2 * a) (hcoeff.symm ▸ hne)
    rw [hcoeff] at hle; simpa using hle

lemma sum_bound {F : Type*} [Field F] [CharP F 2] {wY W s dy D : ℕ} (hwY : 0 < wY)
    (c : KerDIdx wY W s → Polynomial F)
    (hc : ∀ e : KerDIdx wY W s, c e ≠ 0 → (c e).natDegree + dy * (2 * e.1.2.2.1 + e.1.2.1 + e.1.1) ≤ D) :
    mixed dy (∑ e : KerDIdx wY W s, cC (c e) * kerDBasisPoly e.1) ≤ D := by
  rw [mixed_le_iff]
  intro k j i hnz
  rw [coeff_sum_kerDBasisPoly hwY] at hnz ⊢
  by_cases h00 : j % 2 = 0 ∧ i % 2 = 0
  · simp only [h00, and_self, ↓reduceIte] at hnz ⊢
    split_ifs at hnz ⊢ with hm1
    · have hle := hc ⟨(k, 0, j / 2, i / 2), hm1⟩ hnz
      dsimp only at hle
      have hj : 2 * (j / 2) + 0 = j := by omega
      rw [hj] at hle; exact hle
    · exact absurd rfl hnz
  · simp only [h00, ↓reduceIte] at hnz ⊢
    by_cases h10 : j % 2 = 1 ∧ i % 2 = 0
    · simp only [h10, and_self, ↓reduceIte] at hnz ⊢
      split_ifs at hnz ⊢ with hm2
      · have hle := hc ⟨(k, 1, j / 2, i / 2), hm2⟩ hnz
        dsimp only at hle
        have hj : 2 * (j / 2) + 1 = j := by omega
        rw [hj] at hle; exact hle
      · exact absurd rfl hnz
    · simp only [h10, ↓reduceIte] at hnz ⊢
      by_cases h01 : j % 2 = 0 ∧ i % 2 = 1 ∧ 0 < k
      · simp only [h01, and_self, ↓reduceIte] at hnz ⊢
        split_ifs at hnz ⊢ with hm3
        · have hle := hc ⟨(k - 1, 1, j / 2, i / 2), hm3⟩ hnz
          dsimp only at hle
          have hj : 2 * (j / 2) + 1 + (k-1) = j+k := by omega
          rw [hj] at hle; exact hle
        · exact absurd rfl hnz
      · simp only [h01, ↓reduceIte] at hnz; exact absurd rfl hnz

end ProximityPrize.SubmissionBinaryLower.B6402MixedDegree
end UnitOfMixedDegree

-- Source unit PrimaryContact.lean
section UnitOfPrimaryContact
set_option Elab.async false

-- merged module ProductJets
section Merged_ProductJets
set_option Elab.async false

/-! Seed-degree bounds in the local quotient equations at q=1 and q=2.
The input weight includes the ordinate and the slope. -/

namespace ProximityPrize.SubmissionBinaryLower.B6402ProductJets
open Polynomial B6401ContactKerD B6401QuotInterp B6402FilteredJets
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K : Type*} [Field K]

/-- The zero coefficient consumes no seed variables, whatever its row weight. -/
def Fits (p : K[X]) (out cap : ℕ) : Prop := p ≠ 0 → p.natDegree+out≤cap

private theorem fits_add {p r : K[X]} {out cap : ℕ} (hp : Fits p out cap)
    (hr : Fits r out cap) : Fits (p+r) out cap := by
  intro hn
  by_cases h : p=0
  · subst p; simpa using hr (by simpa using hn)
  by_cases h' : r=0
  · subst r; simpa using hp h
  have a:=hp h; have b:=hr h'; have := natDegree_add_le p r; omega

private theorem fits_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) {o c : ℕ}
    (h : ∀ i∈s, Fits (f i) o c) : Fits (∑ i ∈ s,f i) o c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Fits]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact fits_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem fits_comp {p r : K[X]} {h k o c : ℕ} (hp : Fits p h k)
    (hr : Fits r o (h+c)) : Fits (p*r) o (k+c) := by
  intro hn
  have a:=hp (left_ne_zero_of_mul hn); have b:=hr (right_ne_zero_of_mul hn)
  have := natDegree_mul_le (p:=p) (q:=r); omega

private theorem fits_shift {p r : K[X]} {o c a : ℕ} (hp : p.natDegree≤a)
    (hr : Fits r o c) : Fits (p*r) o (a+c) := by
  apply fits_comp (h:=0) (k:=a)
  · simpa [Fits] using (fun _ : p ≠ 0 => hp)
  · simpa using hr

private theorem fits_mono {p : K[X]} {o c d : ℕ} (h : Fits p o c) (hcd : c≤d) :
    Fits p o d := fun hn => (h hn).trans hcd

private theorem reduced (m s q j a b dy : ℕ) (idx : LocalBasisIdx m s) :
    Fits ((reduceMonomialCoords m s q j a b idx : ℕ) : K[X])
      (dy*localWeight idx.1) (dy*(q+j+2*b)) := by
  intro hn
  have hr : reduceMonomialCoords m s q j a b idx≠0 := by intro h; simp [h] at hn
  simp [reduction_preserves_weight m s q j a b idx hr]

private theorem tail (m s q j a b dy r : ℕ) (idx : LocalBasisIdx m s)
    (x : K) (y : K[X]) (hy : y.natDegree ≤ dy) (hr : r<2) :
    Fits (if r=0 then ((reduceMonomialCoords m s q j a b idx : ℕ) : K[X])
          else y*((reduceMonomialCoords m s q j a b idx : ℕ) : K[X]) +
            C x*((reduceMonomialCoords m s q (j+1) a b idx : ℕ) : K[X]) +
            ((reduceMonomialCoords m s (q+1) j a b idx : ℕ) : K[X]))
      (dy*localWeight idx.1) (dy*(q+j+2*b+r)) := by
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · simpa using reduced m s q j a b dy idx
  · simp only [one_ne_zero,↓reduceIte]
    apply fits_add
    · apply fits_add
      · convert fits_shift hy (reduced m s q j a b dy idx) using 1; ring
      · have h:=fits_shift (p:=C x) (a:=0) (by simp) (reduced m s q (j+1) a b dy idx)
        convert h using 1; ring
    · convert reduced (K:=K) m s (q+1) j a b dy idx using 1; ring

/-- One shifted global basis element times a local multiplier basis element.
The two indicated grades bound its nonzero output coefficient. -/
private theorem entry (m s dy k r b a u j v c : ℕ) (idx : LocalBasisIdx m s)
    (x : K) (y : K[X]) (hy : y.natDegree≤dy) (hr : r<2) :
    Fits (∑ i ∈ Finset.range (a+1), ∑ h ∈ Finset.range (b+1),
      (Nat.choose a i : K[X]) * (C x ^ 2) ^ (a-i) *
        ((Nat.choose b h : K[X]) * (y^2)^(b-h)) *
        (if r=0 then ((reduceMonomialCoords m s u (k+j) (i+v) (h+c) idx : ℕ) : K[X])
         else y*((reduceMonomialCoords m s u (k+j) (i+v) (h+c) idx : ℕ) : K[X]) +
           C x*((reduceMonomialCoords m s u (k+1+j) (i+v) (h+c) idx : ℕ) : K[X]) +
           ((reduceMonomialCoords m s (u+1) (k+j) (i+v) (h+c) idx : ℕ) : K[X])))
       (dy*localWeight idx.1) (dy*(2*b+r+k)+dy*(u+j+2*c)) := by
  apply fits_sum; intro i _
  apply fits_sum; intro h hh
  have hb : h≤b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have hx : ((Nat.choose a i : K[X])*(C x^2)^(a-i)).natDegree=0 := by
    rw [show ((Nat.choose a i : K[X])*(C x^2)^(a-i))=C ((Nat.choose a i : K)*(x^2)^(a-i)) by simp,natDegree_C]
  have hyy : ((Nat.choose b h : K[X])*(y^2)^(b-h)).natDegree ≤ 2*(b-h)*dy := by
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_natCast,zero_add]
    refine natDegree_pow_le.trans ?_
    have hh' : (y^2).natDegree≤2*dy :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hy)
    calc (b-h)*(y^2).natDegree ≤ (b-h)*(2*dy) := Nat.mul_le_mul_left _ hh'
      _ = _ := by ring
  have hxy : (((Nat.choose a i : K[X])*(C x^2)^(a-i))*
      ((Nat.choose b h : K[X])*(y^2)^(b-h))).natDegree ≤ 2*(b-h)*dy :=
    natDegree_mul_le.trans (by omega)
  rw [show k+1+j=k+j+1 by omega]
  apply fits_mono (fits_shift hxy (tail m s u (k+j) (i+v) (h+c) dy r idx x y hy hr))
  have hb' : b-h+h=b := Nat.sub_add_cancel hb
  nlinarith only [congrArg (fun t : ℕ => 2*t*dy) hb']

theorem product_local_degree [CharP K 2] {wY W d m s dy H : ℕ}
    (hw : 0<wY) (x : K) (y : K[X]) (hy : y.natDegree≤dy)
    (f : KerDIdx wY W d → K[X])
    (hf : B6402MixedDegree.mixed dy (∑ e : KerDIdx wY W d, cC (f e)*kerDBasisPoly e.1)≤H)
    (β : ℕ × ℕ × ℕ × ℕ) (idx : LocalBasisIdx m s) :
    Fits (prodLocalNF (C x) y f β idx) (dy*localWeight idx.1) (H+dy*localWeight β) := by
  rcases β with ⟨u,j,v,c⟩
  unfold prodLocalNF
  apply fits_sum; intro e _
  rcases e with ⟨⟨k,r,b,a⟩,he⟩
  have hr := ((mem_kerDIdxFinset_iff wY W d hw k r b a).mp he).1
  apply fits_comp (h:=dy*(2*b+r+k)) (k:=H)
  · exact B6402MixedDegree.coordinate_bound hw f hf _
  · exact entry m s dy k r b a u j v c idx x y hy hr

theorem global_local_degree {wY W s m dy : ℕ} (hw : 0<wY) (x : K) (y : K[X])
    (hy : y.natDegree≤dy) (e : KerDIdx wY W s) (idx : LocalBasisIdx m s) :
    Fits (kerDLocalNF m s (C x) y e.1 idx) (dy*localWeight idx.1)
      (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) := by
  rcases e with ⟨⟨k,r,b,a⟩,he⟩
  have hr := ((mem_kerDIdxFinset_iff wY W s hw k r b a).mp he).1
  simpa only [kerDLocalNF, zero_add,add_zero,mul_zero] using
    entry m s dy k r b a 0 0 0 0 idx x y hy hr

theorem primary_row_degree [CharP K 2] {wY W WF d m s k dy H T : ℕ}
    (hw : 0<wY) (x : K) (y : K[X]) (hy : y.natDegree≤dy) (ht : H≤T)
    (f : KerDIdx wY WF d → K[X]) (g : KerDIdx wY W s → K[X])
    (v : LocalBasisIdx (m-k) (s-d) → K[X])
    (hf : B6402MixedDegree.mixed dy (∑ e : KerDIdx wY WF d, cC (f e)*kerDBasisPoly e.1)≤H)
    (hg : ∀ e : KerDIdx wY W s, Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
    (hv : ∀ i, Fits (v i) (dy*localWeight i.1) (T-H)) (idx : LocalBasisIdx m s) :
    Fits ((∑ e : KerDIdx wY W s, g e*kerDLocalNF m s (C x) y e.1 idx) -
          (∑ i : LocalBasisIdx (m-k) (s-d), v i*prodLocalNF (C x) y f i.1 idx))
      (dy*localWeight idx.1) T := by
  classical
  have a : Fits (∑ e : KerDIdx wY W s, g e*kerDLocalNF m s (C x) y e.1 idx) (dy*localWeight idx.1) T := by
    apply fits_sum; intro e _
    exact (by simpa using fits_comp (c:=0) (hg e) (by simpa using global_local_degree hw x y hy e idx))
  have b : Fits (∑ i : LocalBasisIdx (m-k) (s-d), v i*prodLocalNF (C x) y f i.1 idx) (dy*localWeight idx.1) T := by
    apply fits_sum; intro i _
    have hp := product_local_degree hw x y hy f hf i.1 idx
    have hc := fits_comp (c:=H) (hv i) (by simpa only [Nat.add_comm H] using hp)
    simpa only [Nat.sub_add_cancel ht] using hc
  have bn : Fits (-(∑ i : LocalBasisIdx (m-k) (s-d), v i*prodLocalNF (C x) y f i.1 idx)) (dy*localWeight idx.1) T := by
    simpa [Fits] using b
  simpa only [sub_eq_add_neg] using fits_add a bn

end ProximityPrize.SubmissionBinaryLower.B6402ProductJets

end Merged_ProductJets

-- merged module PrimaryContact
section Merged_PrimaryContact
set_option Elab.async false

/-! The refined number of seed coefficients suffices for the full primary
local congruence. Adapted from the normal-form argument in PR 694. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402PrimaryContact
open Polynomial B6401ContactKerD B6401QuotInterp B6402FilteredJets B6402ProductJets
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K : Type*} [Field K] [CharP K 2]

theorem congruence_of_filtered_rows {wY W W_F d m s k dy H T : ℕ}
    (hwY : 0<wY) (hd : d≤s) (x : K) (y : K[X]) (hy : y.natDegree≤dy) (ht : H≤T)
    (f_coord : KerDIdx wY W_F d → K[X]) (g : KerDIdx wY W s → K[X])
    (v : LocalBasisIdx (m-k) (s-d) → K[X])
    (hf : B6402MixedDegree.mixed dy (∑ e : KerDIdx wY W_F d, cC (f_coord e)*kerDBasisPoly e.1) ≤ H)
    (hg : ∀ e : KerDIdx wY W s, Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
    (hv : ∀ i, Fits (v i) (dy*localWeight i.1) (T-H))
    (tested : ∀ idx : LocalBasisIdx m s, ∀ n, n + dy*localWeight idx.1 ≤ T →
       ((∑ e : KerDIdx wY W s, g e*kerDLocalNF m s (C x) y e.1 idx) -
         ∑ j : LocalBasisIdx (m-k) (s-d), v j*prodLocalNF (C x) y f_coord j.1 idx).coeff n = 0) :
    twOrdGE ((∑ e : KerDIdx wY W s, locC (g e) * kerDLocalPoly (C x) y e.1) -
        (∑ e : KerDIdx wY W_F d, locC (f_coord e) * kerDLocalPoly (C x) y e.1) *
        (∑ j : LocalBasisIdx (m-k) (s-d), locC (v j)*localBasisElem j.1)) m := by
  classical
  have hNF_zero (idx : LocalBasisIdx m s) :
      (∑ e : KerDIdx wY W s, g e*kerDLocalNF m s (C x) y e.1 idx) -
        (∑ j : LocalBasisIdx (m-k) (s-d), v j*prodLocalNF (C x) y f_coord j.1 idx) = 0 := by
    by_contra hn
    have cap := primary_row_degree hwY x y hy ht f_coord g v hf hg hv idx hn
    have hz := tested idx _ cap
    rw [coeff_natDegree] at hz
    exact (leadingCoeff_ne_zero.mpr hn) hz
  have h1 : twOrdGE ((∑ e : KerDIdx wY W s, locC (g e) * kerDLocalPoly (C x) y e.1) -
      ∑ idx : LocalBasisIdx m s, locC (∑ e : KerDIdx wY W s, g e * kerDLocalNF m s (C x) y e.1 idx) *
        localBasisElem idx.1) m := by
    have hrew : (∑ e : KerDIdx wY W s, locC (g e) * kerDLocalPoly (C x) y e.1) -
        ∑ idx : LocalBasisIdx m s, locC (∑ e : KerDIdx wY W s, g e * kerDLocalNF m s (C x) y e.1 idx) *
          localBasisElem idx.1 =
        ∑ e : KerDIdx wY W s, locC (g e) *
          (kerDLocalPoly (C x) y e.1 -
            ∑ idx : LocalBasisIdx m s, locC (kerDLocalNF m s (C x) y e.1 idx) * localBasisElem idx.1) := by
      simp_rw [locC, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib (G := LocalPoly (Polynomial K))]
      apply Finset.sum_congr rfl; intro e _
      have hms : ∀ a b c : LocalPoly (Polynomial K), a * (b - c) = a * b - a * c := fun a b c =>
        eq_sub_of_add_eq (G := LocalPoly (Polynomial K)) (by rw [← mul_add, sub_add_cancel (G := LocalPoly (Polynomial K))])
      rw [hms]; congr 1
      refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
      simp only [map_mul, mul_assoc]
    rw [hrew]; apply twOrdGE_sum; intro e _
    have hmem := (mem_kerDIdxFinset_iff wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    simpa using twOrdGE_mul (twOrdGE_zero _)
      (twOrdGE_kerDLocalPoly_sub_NF m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 hmem.1 hmem.2.1)
  have h2 : twOrdGE ((∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) *
      (∑ b : LocalBasisIdx (m - k) (s - d), locC (v b) * localBasisElem b.1) -
      ∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k) (s - d),
        v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1) m := by
    have hrew : (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) *
        (∑ b : LocalBasisIdx (m - k) (s - d), locC (v b) * localBasisElem b.1) -
        ∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k) (s - d),
          v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1 =
        ∑ b : LocalBasisIdx (m - k) (s - d), locC (v b) *
          ((∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) * localBasisElem b.1 -
            ∑ idx : LocalBasisIdx m s, locC (prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1) := by
      have h2a : (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) *
          (∑ b : LocalBasisIdx (m - k) (s - d), locC (v b) * localBasisElem b.1) =
          ∑ b : LocalBasisIdx (m - k) (s - d),
            (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) *
            (locC (v b) * localBasisElem b.1) := Finset.mul_sum _ _ _
      have h2b : (∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k) (s - d),
            v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1) =
          ∑ b : LocalBasisIdx (m - k) (s - d), ∑ idx : LocalBasisIdx m s,
            locC (v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1 := by
        trans ∑ idx : LocalBasisIdx m s, ∑ b : LocalBasisIdx (m - k) (s - d),
            locC (v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1
        · apply Finset.sum_congr rfl; intro idx _; unfold locC; simp only [map_sum, Finset.sum_mul]
        · exact Finset.sum_comm
      rw [h2a, h2b, ← Finset.sum_sub_distrib (G := LocalPoly (Polynomial K))]
      apply Finset.sum_congr rfl; intro b _
      have hms : ∀ a b' c : LocalPoly (Polynomial K), a * (b' - c) = a * b' - a * c := fun a b' c =>
        eq_sub_of_add_eq (G := LocalPoly (Polynomial K)) (by rw [← mul_add, sub_add_cancel (G := LocalPoly (Polynomial K))])
      rw [hms]
      refine congrArg₂ (· - ·) (by rw [← mul_assoc, mul_comm _ (locC (v b)), mul_assoc]) ?_
      refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
      unfold locC; simp only [map_mul, mul_assoc]
    rw [hrew]; apply twOrdGE_sum; intro b _
    have hb := ((mem_localBasisFinset_iff (m - k) (s - d) _ _ _ _).mp b.2).1
    simpa using twOrdGE_mul (twOrdGE_zero _)
      (twOrdGE_prodLocal_sub_NF (by omega) hd (C x) y f_coord b.1 hb)
  have hNF_eq : (∑ idx : LocalBasisIdx m s, locC (∑ e : KerDIdx wY W s,
      g e * kerDLocalNF m s (C x) y e.1 idx) * localBasisElem idx.1) =
      ∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k) (s - d),
        v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1 := by
    apply Finset.sum_congr rfl; intro idx _; rw [sub_eq_zero.mp (hNF_zero idx)]
  have hcomb := twOrdGE_sub h1 h2
  rwa [hNF_eq, sub_sub_sub_cancel_right] at hcomb

/-- On the primary kernel the local multiplier is unique. This prevents
the local variables alone from accounting for a strict surplus. -/
theorem multiplier_unique {A : Type*} [CommRing A] [IsDomain A] {F : LocalPoly A}
    {m k s d : ℕ} (v : LocalBasisIdx (m-k) (s-d) → A)
    (hF : twOrdGE F k) (hexact : ∃ i j, i+j=k ∧ twCoeff F i j ≠ 0)
    (hprod : twOrdGE (F*(∑ j : LocalBasisIdx (m-k) (s-d), locC (v j)*localBasisElem j.1)) m) :
    ∀ j, v j=0 := by
  by_cases hk : k<m
  · apply localBasis_linearIndependent_mod (m-k) (s-d) v
    by_contra hn
    have bad := not_twOrdGE_mul_of_exact_ord hF hexact hn
    rw [Nat.add_sub_cancel' hk.le] at bad
    exact bad hprod
  · intro j
    have hm : m-k=0 := by omega
    have h := ((mem_localBasisFinset_iff (m-k) (s-d) _ _ _ _).mp j.2).2.1
    omega

end ProximityPrize.SubmissionBinaryLower.B6402PrimaryContact

end Merged_PrimaryContact
end UnitOfPrimaryContact
