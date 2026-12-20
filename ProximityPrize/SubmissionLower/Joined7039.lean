import ProximityPrize.SubmissionLower.Fast070

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Koala7039
noncomputable section
open MvPolynomial K1_11
open scoped BigOperators

-- Component bound of Fast070, also used on cuts common to different charts.
theorem prime_count_with_terminal {F σ ι : Type*} [Field F] [Finite σ] [Fintype ι]
    (s : MvPolynomial σ F) (cuts : ι → MvPolynomial σ F) {A L M : ℕ}
    (hLA : L ≤ A) (hdeg : ∀ i, (cuts i).totalDegree ≤ M) {R : ℚ} (hR : 1 ≤ R)
    (hratio : ∀ m < L, (((Fintype.card ι - m) * M : ℕ) : ℚ) ≤ R * ((A - m : ℕ) : ℚ))
    (S : Finset (σ → F)) (hreg : ∀ x ∈ S, aeval x s ≠ 0)
    (hA : ∀ x ∈ S, A ≤ {i | aeval x (cuts i) = 0}.ncard)
    (hterminal : ∀ J : Ideal (MvPolynomial σ F), L ≤ {i | cuts i ∈ J}.ncard →
      (((S : Set (σ → F)) ∩ zeroLocus F J).ncard : ℚ) ≤ R)
    (P : Ideal (MvPolynomial σ F)) [P.IsPrime] (W : Finset (σ → F)) (hW : W ⊆ S)
    (hzero : ∀ x ∈ W, x ∈ zeroLocus F P) :
    (W.card : ℚ) ≤ affineDegree P * R ^ (affineHilbertPolynomial P).natDegree := by
  classical
  generalize hd : (affineHilbertPolynomial P).natDegree = d
  induction d using Nat.strong_induction_on generalizing P W with
  | ind d ih =>
    rcases W.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simpa using mul_nonneg (affineDegree_nonneg P) (pow_nonneg (zero_le_one.trans hR) d)
    rcases d with _ | e
    · have hfin := finite_zeroLocus_and_ncard_le_affineDegree (K := F) P hd
      have hcard := Set.ncard_le_ncard
        (fun x (hx : x ∈ (W : Set (σ → F))) => hzero x hx) hfin.1
      rw [Set.ncard_coe_finset] at hcard
      simpa using (by exact_mod_cast hcard : (W.card : ℚ) ≤ _).trans hfin.2
    let keep : Finset ι := Finset.univ.filter fun i => cuts i ∈ P
    have hkeep : keep.card = {i | cuts i ∈ P}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      simp [keep]
    by_cases hpers : L ≤ keep.card
    · have hc : W.card ≤ ((S : Set (σ → F)) ∩ zeroLocus F P).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun x hx => ⟨hW hx, hzero x hx⟩)
      have hdegP := one_le_degree_of_point P x₀ (hzero x₀ hx₀)
      calc
        (W.card : ℚ) ≤ (((S : Set (σ → F)) ∩ zeroLocus F P).ncard : ℚ) := by exact_mod_cast hc
        _ ≤ R := hterminal P (hkeep ▸ hpers)
        _ ≤ affineDegree P * R ^ (e+1) := by
          calc
            R = 1 * R ^ (1 : ℕ) := by ring
            _ ≤ affineDegree P * R ^ (e+1) :=
              mul_le_mul hdegP (pow_le_pow_right₀ hR (by omega)) (by positivity) (by linarith)
    let rel : (σ → F) → ι → Prop := fun x i => aeval x (cuts i) = 0
    let c : ℚ := ((A - keep.card : ℕ) : ℚ)
    have hc : 0 < c := by
      change (0 : ℚ) < ((A - keep.card : ℕ) : ℚ)
      exact_mod_cast (by omega : 0 < A - keep.card)
    have hlowNat : W.card * (A - keep.card) ≤ ∑ i ∈ keepᶜ, (W.bipartiteBelow rel i).card := by
      refine Finset.card_mul_sub_card_le_sum_compl_card_bipartiteBelow rel keep fun x hx => ?_
      rw [← Set.ncard_coe_finset, Finset.coe_bipartiteAbove]
      simpa [rel] using hA x (hW hx)
    have hlow : (W.card : ℚ) * c ≤ ∑ i ∈ keepᶜ, ((W.bipartiteBelow rel i).card : ℚ) := by
      change (W.card : ℚ) * ((A - keep.card : ℕ) : ℚ) ≤ _
      exact_mod_cast hlowNat
    have hcut : ∀ i ∈ keepᶜ, ((W.bipartiteBelow rel i).card : ℚ) ≤ M * affineDegree P * R^e := by
      intro i hi
      have hiP : cuts i ∉ P := by simpa [keep] using hi
      rw [← Set.ncard_coe_finset, Finset.coe_bipartiteBelow]
      refine ncard_inter_cut_le_of_retained_le s hiP (hdeg i) W
        (fun x hx => ⟨hzero x hx, hreg x (hW hx)⟩) (by positivity) fun Q hQ => ?_
      have hQmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
      letI : Q.IsPrime := hQmin.isPrime
      have hQdim : (affineHilbertPolynomial Q).natDegree = e := by
        have := principalCut_natDegree_affineHilbertPolynomial_add_one hiP hQmin
        omega
      rw [ncard_inter_filter]
      exact ih e (by omega) Q _ (fun _ hx => hW (Finset.mem_filter.mp hx).1)
        (fun _ hx => (Finset.mem_filter.mp hx).2) hQdim
    have hupp : ∑ i ∈ keepᶜ, ((W.bipartiteBelow rel i).card : ℚ) ≤
        ((Fintype.card ι - keep.card : ℕ) : ℚ) * (M * affineDegree P * R^e) := by
      refine (Finset.sum_le_card_nsmul _ _ _ hcut).trans_eq ?_
      rw [nsmul_eq_mul, Finset.card_compl]
    refine le_of_mul_le_mul_right (hlow.trans (hupp.trans ?_)) hc
    calc
      ((Fintype.card ι - keep.card : ℕ) : ℚ) * (M * affineDegree P * R^e) =
          (((Fintype.card ι - keep.card) * M : ℕ) : ℚ) * (affineDegree P * R^e) := by
        rw [Nat.cast_mul]
        ring
      _ ≤ (R * c) * (affineDegree P * R^e) :=
        mul_le_mul_of_nonneg_right (hratio keep.card (by omega))
          (mul_nonneg (affineDegree_nonneg P) (pow_nonneg (zero_le_one.trans hR) e))
      _ = (affineDegree P * R^(e+1)) * c := by rw [pow_succ]; ring

variable {F : Type*} [Field F]
abbrev Pol (F : Type*) [Field F] := MvPolynomial (Fin 3) F
abbrev PlanePt (F : Type*) := Fin 3 → F

def Supported (S : Finset (PlanePt F)) (R : ℚ) : Prop :=
  ∀ (Q : Ideal (Pol F)) [Q.IsPrime] (W : Finset (PlanePt F)), W ⊆ S →
    (∀ x ∈ W, x ∈ zeroLocus F Q) →
    (W.card : ℚ) ≤ affineDegree Q * R ^ (affineHilbertPolynomial Q).natDegree

private lemma one_large (f : Fin 5 → ℚ) (t b : ℚ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hf : ∀ i, f i ≤ t) (h : ∀ i j, i < j → b < f i → f j ≤ b) :
    ∑ i, f i ≤ t + 5*b := by
  classical
  by_cases he : ∃ i, b < f i
  · obtain ⟨i,hi⟩ := he
    have hp (j : Fin 5) : f j ≤ b + if j = i then t else 0 := by
      by_cases hj : j = i
      · rw [if_pos hj]; linarith [hf j]
      rw [if_neg hj,add_zero]
      rcases lt_or_gt_of_ne hj with hj | hj
      · exact le_of_not_gt (fun hm => hi.not_ge (h j i hj hm))
      · exact h i j hj hi
    calc
      _ ≤ ∑ j, (b + if j = i then t else 0) := Finset.sum_le_sum (fun j _ => hp j)
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  · push Not at he
    have hs := Finset.sum_le_card_nsmul Finset.univ f b (fun i _ => he i)
    simp only [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at hs
    linarith

/-- A proper section of a surface only needs a curve estimate. -/
lemma section_bound {P : Ideal (Pol F)} [P.IsPrime]
    (hd : (affineHilbertPolynomial P).natDegree ≤ 2)
    {S W : Finset (PlanePt F)} {R : ℚ} (hr : 1 ≤ R) (hs : Supported S R)
    (hw : W ⊆ S) (hon : ∀ x ∈ W, x ∈ zeroLocus F P)
    {f : Pol F} (hn : f ∉ P) {D : ℕ} (hf : f.totalDegree ≤ D)
    (hz : ∀ x ∈ W, aeval x f = 0) :
    (W.card : ℚ) ≤ D * affineDegree P * R := by
  classical
  have hcut : (((W : Set (PlanePt F)) ∩ {x | aeval x f = 0}).ncard : ℚ) ≤
      D * affineDegree P * R := by
    refine ncard_inter_cut_le_of_retained_le 1 hn hf W
      (fun x hx => ⟨hon x hx, by simp⟩) (by linarith) ?_
    intro Q hQ
    have hmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
    letI : Q.IsPrime := hmin.isPrime
    have hdq := principalCut_natDegree_affineHilbertPolynomial_add_one hn hmin
    have hdim : (affineHilbertPolynomial Q).natDegree ≤ 1 := by omega
    rw [ncard_inter_filter]
    refine (hs Q _ (fun x hx => hw (Finset.mem_filter.mp hx).1)
      (fun x hx => (Finset.mem_filter.mp hx).2)).trans ?_
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hr hdim).trans_eq (pow_one _))
      (affineDegree_nonneg Q)
  rwa [Set.inter_eq_self_of_subset_left (show (W : Set (PlanePt F)) ⊆ {x | aeval x f = 0}
      from fun x hx => hz x hx),Set.ncard_coe_finset] at hcut

/-- All five strata lie on one surface. On each component, once a derivative
does not vanish identically, all later strata lie in its proper section. -/
theorem joined (S : Fin 5 → Finset (PlanePt F)) (g : Pol F) (s : Fin 5 → Pol F)
    (hg : g ≠ 0) {D : ℕ} (hd : g.totalDegree ≤ D) (hds : ∀ i, (s i).totalDegree ≤ D)
    (hz : ∀ i, ∀ x ∈ S i, aeval x g = 0)
    (he : ∀ i, ∀ x ∈ S i, aeval x (s i) ≠ 0)
    (hl : ∀ i j, i < j → ∀ x ∈ S j, aeval x (s i) = 0)
    {R : ℚ} (hr : 1 ≤ R) (hs : ∀ i, Supported (S i) R) :
    (∑ i, ((S i).card : ℚ)) ≤ (D : ℚ) * (R^2 + 5*D*R) := by
  classical
  let family := (Ideal.span {g}).retainedMinimalPrimes 1
  have hmem (Q) (hQ : Q ∈ family) : g ∈ Q :=
    (Ideal.mem_retainedMinimalPrimes.mp hQ).1.le (Ideal.mem_span_singleton_self g)
  have hdim (Q) (hQ : Q ∈ family) : (affineHilbertPolynomial Q).natDegree ≤ 2 := by
    simpa [Nat.card_eq_fintype_card] using natDegree_affineHilbertPolynomial_le_of_mem hg (hmem Q hQ)
  have hsum : ∑ Q ∈ family, affineDegree Q ≤ (D : ℚ) := by
    letI : (⊥ : Ideal (Pol F)).IsPrime := Ideal.isPrime_bot
    have hnot : g ∉ (⊥ : Ideal (Pol F)) := by simpa using hg
    simpa only [family, bot_sup_eq, affineDegree_bot, mul_one] using
      principalCut_sum_affineDegree_retainedMinimalPrimes_le (1 : Pol F) hnot hd
  let W := fun (Q : Ideal (Pol F)) i => (S i).filter fun x => x ∈ zeroLocus F Q
  have hw (Q) (i) : W Q i ⊆ S i := Finset.filter_subset _ _
  have hon (Q) (i) : ∀ x ∈ W Q i, x ∈ zeroLocus F Q :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  have hcard (i) : ((S i).card : ℚ) ≤ ∑ Q ∈ family, ((W Q i).card : ℚ) := by
    have hsub : S i ⊆ family.biUnion (fun Q => W Q i) := by
      intro x hx
      have hxg : x ∈ zeroLocus F (Ideal.span {g}) := mem_zeroLocus_iff_le_ker_aeval.mpr
        ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hz i x hx)))
      obtain ⟨Q,hQ,hxQ⟩ := exists_retainedMinimalPrime_of_mem_zeroLocus _ (1 : Pol F) x hxg (by simp)
      exact Finset.mem_biUnion.mpr ⟨Q,hQ,Finset.mem_filter.mpr ⟨hx,hxQ⟩⟩
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hq (Q) (hQ : Q ∈ family) :
      ∑ i, ((W Q i).card : ℚ) ≤ affineDegree Q * (R^2 + 5*D*R) := by
    letI : Q.IsPrime := (Ideal.mem_retainedMinimalPrimes.mp hQ).1.isPrime
    have hn := affineDegree_nonneg Q
    rw [show affineDegree Q * (R^2 + 5*D*R) =
      affineDegree Q * R^2 + 5 * ((D : ℚ) * affineDegree Q * R) by ring]
    apply one_large _ _ _ (by positivity) (by positivity)
    · intro i
      exact (hs i Q _ (hw Q i) (hon Q i)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (hdim Q hQ)) hn)
    · intro i j hij hi
      have hne : (W Q i).Nonempty := by
        by_contra hm
        rw [Finset.not_nonempty_iff_eq_empty.mp hm,Finset.card_empty,Nat.cast_zero] at hi
        exact hi.not_ge (by positivity)
      obtain ⟨x,hx⟩ := hne
      have hproper : s i ∉ Q := fun h => he i x (hw Q i hx) (hon Q i x hx _ h)
      exact section_bound (hdim Q hQ) hr (hs j) (hw Q j) (hon Q j) hproper
        (hds i) (fun x hx => hl i j hij x (hw Q j hx))
  calc
    _ ≤ ∑ i, ∑ Q ∈ family, ((W Q i).card : ℚ) := Finset.sum_le_sum (fun i _ => hcard i)
    _ = ∑ Q ∈ family, ∑ i, ((W Q i).card : ℚ) := Finset.sum_comm
    _ ≤ ∑ Q ∈ family, affineDegree Q * (R^2 + 5*D*R) := Finset.sum_le_sum hq
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum (by positivity)

end
end Koala7039
