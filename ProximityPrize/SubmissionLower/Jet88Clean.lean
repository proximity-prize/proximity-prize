import ProximityPrize.SubmissionLower.Jet88Ref

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] {G H : Word F} {r s g v : ℕ}

theorem lift_cut (hr : 0 < r) (hs : 0 < s) {h : MvPolynomial (pts 1 r s) F} :
    (cut G (pack F r s h)).comap (pack F r s) =
      (Ideal.span {G}).comap (pack F r s) ⊔ Ideal.span {h} := by
  let f := pack F r s
  have hf : Function.Surjective f := pack_surj hr hs
  let P := (Ideal.span {G}).comap f ⊔ Ideal.span {h}
  have eq : Ideal.map f P = cut G (f h) := by
    rw [show P = _ from rfl, Ideal.map_sup, Ideal.map_comap_of_surjective f hf,
      Ideal.map_span,Set.image_singleton]
    rfl
  change (cut G (f h)).comap f = P
  rw [← eq,Ideal.comap_map_of_surjective f hf]
  exact sup_eq_left.mpr ((Ideal.comap_mono (f:=f) bot_le).trans le_sup_left)

theorem clean (p : Prime G) (nh : ¬ G ∣ H) (hr : 0 < r) (hs : 0 < s)
    (Q : Ideal (MvPolynomial (pts 1 r s) F))
    (hQ : Q ∈ ((cut G H).comap (pack F r s)).minimalPrimesFinset) :
    (affineHilbertPolynomial Q).natDegree = 2 ∧
    (affineHilbertPolynomial ((cut G H).comap (pack F r s))).natDegree = 2 := by
  obtain ⟨h,rfl⟩ := pack_surj hr hs H
  have q := Ideal.mem_minimalPrimesFinset.mp hQ
  rw [lift_cut hr hs] at q ⊢
  let P := (Ideal.span {G}).comap (pack F r s)
  have gp := (Ideal.span_singleton_prime p.ne_zero).mpr p
  have dim : (affineHilbertPolynomial P).natDegree = 3 := by
    have d := natDegree_affineHilbertPolynomial_span_singleton_add_one p.ne_zero gp.ne_top
    have v : Nat.card Coord = 4 := by simp [Coord,Base,Nat.card_eq_fintype_card]
    unfold P
    rw [natDegree_affineHilbertPolynomial_comap_of_surjective _ (pack_surj hr hs)]
    omega
  have pin : P.IsPrime := Ideal.comap_isPrime _ _
  have hm : h ∉ P := fun e => nh (Ideal.mem_span_singleton.mp e)
  have d1 := principalCut_natDegree_affineHilbertPolynomial_add_one hm q
  have reg : IsLeftRegular (Ideal.Quotient.mk P h) :=
    fun x y hxy => mul_left_cancel₀ (fun e => hm (Ideal.Quotient.eq_zero_iff_mem.mp e)) hxy
  have d2 := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le reg le_rfl).1
  have d3 := natDegree_affineHilbertPolynomial_le_of_le q.le
  change (affineHilbertPolynomial Q).natDegree = 2 ∧
    (affineHilbertPolynomial (P ⊔ Ideal.span {h})).natDegree = 2
  unfold P at *
  omega

theorem charges (p : Prime G) (nh : ¬ G ∣ H) (hr : 0 < r) (hs : 0 < s)
    (bG : G ∈ box F 1 (r+1) s) (bH : H ∈ box F 0 g v) :
    (∑ Q ∈ ((cut G H).comap (pack F r s)).minimalPrimesFinset, affineDegree Q) ≤
      (rate r s g v : ℚ) := by
  rcases ((cut G H).comap (pack F r s)).minimalPrimesFinset.eq_empty_or_nonempty with e|⟨q,hq⟩
  · rw [e,Finset.sum_empty]; exact Nat.cast_nonneg _
  have hv := (clean p nh hr hs q hq).2
  refine (sum_affineDegree_minimalPrimes_le fun Q hQ => (clean p nh hr hs Q hQ).1.trans hv.symm).trans ?_
  obtain ⟨h0,h1,h2⟩ := mem_box.mp bH
  refine (incidence p nh bG (Nat.eq_zero_of_le_zero h0) rfl rfl hr hs hv).trans ?_
  rw [Nat.cast_le]
  unfold rate
  gcongr

end Research6969.Jet88
