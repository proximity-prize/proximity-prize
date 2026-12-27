-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart149
import ProximityPrize.SubmissionLower.LegacyPart150
import ProximityPrize.SubmissionLower.LegacyPart153
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Fast072
set_option autoImplicit true
section
namespace K1_14_2_2_7_3_3_1_2
theorem proof : K1_14_2_2_7_3_3_1.c2 :=
  K1_14_3R_3_1_3_2.proof
end K1_14_2_2_7_3_3_1_2
end
section
namespace K1_14_4
noncomputable section
open K1_14 Finset
open scoped BigOperators
theorem shapeSum_swap (s : Shape) (g : ℕ → ℕ → ℕ) :
    (∑ j ∈ range (s.J + 1), ∑ q ∈ Ico j (s.B + 1), g q j) = shapeSum s g := by
  have h (j : ℕ) : (range (s.B + 1)).filter (j ≤ ·) = Ico j (s.B + 1) := by
    ext q
    simp [and_comm]
  simp_rw [← h, sum_filter, shapeSum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter]
  congr 1
  ext j
  simp
  omega
theorem slots_antitone (U : ℕ) : Antitone (slots U) := by
  intro a b hab
  by_cases hb : b ≤ U
  · have ha := hab.trans hb
    rw [slots, ite_eq_left hb, slots, ite_eq_left ha]
    unfold triangle
    have h := Nat.sub_le_sub_left hab U
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  · simp [slots, hb]
theorem sum_slot_drops (A : ℕ → ℕ) (hm : Antitone A) (n L : ℕ) :
    (∑ r ∈ range n, if r < L then A r - A (r + 1) else 0) + A (min n L) = A 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : n < L
    · rw [min_eq_left h.le] at ih
      rw [ite_eq_left h, min_eq_left (by omega : n + 1 ≤ L)]
      rw [add_assoc, Nat.sub_add_cancel (hm (show n ≤ n + 1 by omega))]
      exact ih
    · rw [min_eq_right (by omega : L ≤ n)] at ih
      rwa [ite_eq_right h, add_zero, min_eq_right (by omega : L ≤ n + 1)]
theorem sum_interval (top j t d c : ℕ) (hj : j ≤ t) :
    (∑ W ∈ range top, if t ≤ W + j ∧ W + d < top then c else 0) =
      c * (top + j - t - d) := by
  have hI : (range top).filter (fun W => t ≤ W + j ∧ W + d < top) =
      Ico (t - j) (top - d) := by
    ext W
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← sum_filter, hI]
  have hwidth : top - d - (t - j) = top + j - t - d := by omega
  simp [hwidth, Nat.mul_comm]
theorem power_threshold (top step W j r : ℕ) (hW : W < top) (hs : 0 < step) :
    r < 1 + (top - 1 - W) / step - j ↔ W + step * (j + r) < top := by
  have h : r < 1 + (top - 1 - W) / step - j ↔ j + r ≤ (top - 1 - W) / step := by omega
  rw [h, Nat.le_div_iff_mul_le hs, Nat.mul_comm (j + r)]
  omega
end
end K1_14_4
end
end Merged_Fast072
section Merged_Fast074
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_3
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
def c1 : Prop :=
  ∀ (I : Ideal Ambient) (hI : Active I) (f : Equation),
    dual I → Irreducible f → 0 < f.natDegree → f.natDegree < p →
    I.comap ordinaryIncl = Ideal.span {f} →
    letI : I.IsPrime := hI.prime
    let a := parentLocalMap I
    Prime (a (ordinaryIncl f)) ∧ ∃ t, I.map a = Ideal.span {a (ordinaryIncl f), t}
def c2 : Prop :=
  ∀ (I : Ideal Ambient) (hI : Active I) (f : Equation),
    ¬ dual I → Irreducible f → 0 < f.natDegree → seedDegree f < p →
    I.comap ordinaryIncl = Ideal.span {f} →
    letI : I.IsPrime := hI.prime
    let a := parentLocalMap I
    let q := jetQuotientMap I
    let f' := q (a (ordinaryIncl f))
    Function.Injective (fun x : JetQuotient I => f' * x) ∧
      (I.map a).map q = Ideal.span {f'}
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_2_4.c3 := by
  intro H P I m r hH hs hy hI hr hrm hhigh ho
  by_cases hmem : ordinaryIncl H ∈ I
  · obtain ⟨f, g, e, hfac, he, hf, hpos, hdeg, hseed, hcontract, hg⟩ :=
      ordinary_factorization hI hH hhigh hmem
    have hpow : orderOn I (C (f ^ e) * P) m := by
      have hrow : C H * P = C g * (C (f ^ e) * P) := by
        rw [hfac, map_mul, mul_comm (C (f ^ e)) (C g), mul_assoc]
      apply cancel_unit hI.prime hg
      rwa [← hrow]
    refine cancel_power (f := f) ?_ he hrm hpow
    have : I.IsPrime := hI.prime
    intro Q n hQ
    by_cases hd : dual I
    · obtain ⟨hprime, t, ht⟩ := h1 I hI f hd hf hpos (hdeg.trans_lt hy) hcontract
      apply (order_dual_iff I hd Q n).mpr
      apply cancel_pair hprime ht
      simpa only [map_mul, ordinaryIncl_apply] using
        (order_dual_iff I hd (C f * Q) (n + 1)).mp hQ
    · obtain ⟨hinj, hgen⟩ := h2 I hI f hd hf hpos (hseed.trans_lt hs) hcontract
      apply (order_rankOne_iff I hd Q n).mpr
      apply cancel_principal hgen hinj
      simpa only [map_mul, ordinaryIncl_apply] using
        (order_rankOne_iff I hd (C f * Q) (n + 1)).mp hQ
  · exact lower_order (by omega) (cancel_unit hI.prime hmem ho)
end
end K1_14_2_2_4_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4_3_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev Reduction (I : Ideal Ambient) := MvPolynomial (Fin 2) (JetImageRing I)
abbrev GenericFibre (I : Ideal Ambient) := MvPolynomial (Fin 2) (JetImageField I)
def reduceJets (I : Ideal Ambient) : Ambient →+* Reduction I :=
  specializeJets (Ideal.Quotient.mk (I.comap jetInclude))
abbrev fibreDenominators (I : Ideal Ambient) : Submonoid (Reduction I) :=
  (JetImageRing I)⁰.map (MvPolynomial.C (σ := Fin 2))
private theorem presentation_jetInclude : seedPresentation.toRingHom.comp jetInclude = MvPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · simp [jetInclude]
  · intro i
    change seedPresentation (MvPolynomial.rename (Fin.natAdd 2) (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X]
    exact seedPresentation_jet i
theorem specialize_jetInclude {A : Type*} [CommRing A] (q : Seeds →+* A) (s : Seeds) :
    specializeJets q (jetInclude s) = MvPolynomial.C (q s) := by
  change MvPolynomial.map q (seedPresentation (jetInclude s)) = _
  rw [show seedPresentation (jetInclude s) = MvPolynomial.C s from
      RingHom.congr_fun presentation_jetInclude s,
    MvPolynomial.map_C]
theorem reduce_surjective (I : Ideal Ambient) : Function.Surjective (reduceJets I) :=
  (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp seedPresentation.surjective
theorem reduce_kernel (I : Ideal Ambient) : RingHom.ker (reduceJets I) = jetImageIdeal I := by
  rw [reduceJets, specializeJets, ← RingHom.comap_ker, MvPolynomial.ker_map,
    ← presentation_jetInclude, ← Ideal.map_map,
    Ideal.comap_map_of_bijective seedPresentation.toRingHom seedPresentation.bijective, Ideal.mk_ker]
  exact (imageIdeal_eq I).symm
theorem fibre_comp (I : Ideal Ambient) :
    imageFibreMap I = (algebraMap (Reduction I) (GenericFibre I)).comp (reduceJets I) := by
  apply RingHom.ext
  intro z
  change MvPolynomial.map ((algebraMap (JetImageRing I) (JetImageField I)).comp
    (Ideal.Quotient.mk (I.comap jetInclude))) (seedPresentation z) = _
  rw [← MvPolynomial.map_map]
  rfl
theorem image_le (I : Ideal Ambient) : jetImageIdeal I ≤ I :=
  Ideal.map_le_iff_le_comap.mpr le_rfl
private theorem disjoint_denominators (I : Ideal Ambient) [I.IsPrime] :
    Disjoint (fibreDenominators I : Set (Reduction I)) (I.map (reduceJets I) : Set (Reduction I)) := by
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  rw [Set.disjoint_left]
  rintro _ ⟨d, hd, rfl⟩ hm
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.comap jetInclude) d
  have hs : reduceJets I (jetInclude s) = MvPolynomial.C (Ideal.Quotient.mk (I.comap jetInclude) s) :=
    specialize_jetInclude _ s
  rw [← hs] at hm
  change jetInclude s ∈ (I.map (reduceJets I)).comap (reduceJets I) at hm
  rw [Ideal.comap_map_of_surjective _ (reduce_surjective I), ← RingHom.ker_eq_comap_bot, reduce_kernel,
    sup_eq_left.mpr (image_le I)] at hm
  exact (nonZeroDivisors.ne_zero hd) (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
theorem fibre_prime (I : Ideal Ambient) [I.IsPrime] : (I.map (imageFibreMap I)).IsPrime := by
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  have hp : (I.map (reduceJets I)).IsPrime :=
    Ideal.map_isPrime_of_surjective (reduce_surjective I) (reduce_kernel I ▸ image_le I)
  rw [fibre_comp, ← Ideal.map_map]
  exact IsLocalization.isPrime_of_isPrime_disjoint (fibreDenominators I) (GenericFibre I)
    _ hp (disjoint_denominators I)
theorem fibre_comap (I : Ideal Ambient) [I.IsPrime] :
    (I.map (imageFibreMap I)).comap (imageFibreMap I) = I := by
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  have hp : (I.map (reduceJets I)).IsPrime :=
    Ideal.map_isPrime_of_surjective (reduce_surjective I) (reduce_kernel I ▸ image_le I)
  have hu := IsLocalization.under_map_of_isPrime_disjoint (fibreDenominators I)
    (GenericFibre I) hp (disjoint_denominators I)
  rw [Ideal.under_def] at hu
  rw [fibre_comp, ← Ideal.map_map, ← Ideal.comap_comap, hu,
    Ideal.comap_map_of_surjective _ (reduce_surjective I), ← RingHom.ker_eq_comap_bot, reduce_kernel,
    sup_eq_left.mpr (image_le I)]
private theorem image_ne_bot (I : Ideal Ambient) (hI : Active I) (hd : ¬ dual I) :
    jetImageIdeal I ≠ ⊥ := by
  have : I.IsPrime := hI.prime
  intro hJ
  let S := Seeds⁰.map (MvPolynomial.C (σ := Fin 2))
  let e := seedPresentation.toRingHom
  have hdisj : Disjoint (S : Set (MvPolynomial (Fin 2) Seeds)) (I.map e : Set _) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    rw [← show e (jetInclude s) = MvPolynomial.C s from RingHom.congr_fun presentation_jetInclude s] at h
    change jetInclude s ∈ (I.map e).comap e at h
    rw [Ideal.comap_map_of_bijective e seedPresentation.bijective] at h
    have hj : jetInclude s ∈ jetImageIdeal I := by
      rw [jetImageIdeal, imageIdeal_eq]
      exact Ideal.mem_map_of_mem jetInclude h
    have hz : jetInclude s = 0 := Ideal.mem_bot.mp (hJ ▸ hj)
    have hinj : Function.Injective jetInclude := MvPolynomial.rename_injective _ (Fin.natAdd_injective 2 2)
    exact nonZeroDivisors.ne_zero hs (hinj (hz.trans (map_zero jetInclude).symm))
  have he : mapGenericJets = (algebraMap (MvPolynomial (Fin 2) Seeds) FibreRing).comp e := by
    rw [mapGenericJets_eq]
    rfl
  have hp : (I.map e).IsPrime := by
    exact Ideal.map_isPrime_of_surjective (f := e) seedPresentation.surjective (by
      rw [(RingHom.injective_iff_ker_eq_bot e).mp seedPresentation.injective]
      exact bot_le)
  have hprime : (I.map mapGenericJets).IsPrime := by
    rw [he, ← Ideal.map_map]
    exact IsLocalization.isPrime_of_isPrime_disjoint S FibreRing _ hp hdisj
  have : Nontrivial (OverJets I) := Ideal.Quotient.nontrivial_iff.mpr hprime.ne_top
  have := hI.jet_finite
  exact hd Module.finrank_pos
private theorem fibre_height_le_one (I : Ideal Ambient) (hI : Active I) (hd : ¬ dual I) :
    (I.map (imageFibreMap I)).height ≤ 1 := by
  have : I.IsPrime := hI.prime
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  let F := imageFibreMap I
  let J := I.map F
  have hprime : J.IsPrime := fibre_prime I
  let E : Ideal (GenericFibre I) ↪o Ideal Ambient :=
    (IsLocalization.orderEmbedding (fibreDenominators I) (GenericFibre I)).comp
      (Ideal.orderEmbeddingOfSurjective (reduceJets I) (reduce_surjective I))
  have hE (P : Ideal (GenericFibre I)) : E P = P.comap F := by
    change (P.comap (algebraMap (Reduction I) (GenericFibre I))).comap (reduceJets I) =
      P.comap (imageFibreMap I)
    rw [Ideal.comap_comap, fibre_comp]
  rw [show (I.map (imageFibreMap I)).height = Order.height (⟨J, hprime⟩ : PrimeSpectrum _) from
    PrimeSpectrum.height_eq_orderHeight ⟨J, hprime⟩]
  by_contra! hh
  obtain ⟨P, Q, hQP, hPJ⟩ := Order.one_lt_height_iff.mp hh
  have : (E Q.asIdeal).IsPrime := (hE Q.asIdeal).symm ▸ Ideal.comap_isPrime F Q.asIdeal
  have : (E P.asIdeal).IsPrime := (hE P.asIdeal).symm ▸ Ideal.comap_isPrime F P.asIdeal
  have hQP' : E Q.asIdeal < E P.asIdeal := E.strictMono (show Q.asIdeal < P.asIdeal from hQP)
  have hPI : E P.asIdeal < I := by
    have h := E.strictMono (show P.asIdeal < J from hPJ)
    rwa [hE J, fibre_comap I] at h
  have hQ : (⊥ : Ideal Ambient) < E Q.asIdeal := by
    refine (bot_lt_iff_ne_bot.mpr (image_ne_bot I hI hd)).trans_le ?_
    rw [hE, show F = imageFibreMap I from rfl, fibre_comp, ← Ideal.comap_comap,
      ← reduce_kernel, RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  have hdim : ringKrullDim Ambient = 4 := by simp [Ambient, ringKrullDim_eq_zero_of_field]
  have hbad : (5 : WithBot ℕ∞) ≤ 4 := calc
    5 = ((ringKrullDim (CoordinateRing I) + 1) + 1) + 1 := by rw [hI.dimension]; decide
    _ ≤ (ringKrullDim (Ambient ⧸ E P.asIdeal) + 1) + 1 :=
      add_le_add (add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hPI) le_rfl) le_rfl
    _ ≤ ringKrullDim (Ambient ⧸ E Q.asIdeal) + 1 :=
      add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hQP') le_rfl
    _ ≤ ringKrullDim (Ambient ⧸ (⊥ : Ideal Ambient)) :=
      Ideal.ringKrullDim_quotient_succ_le_of_lt hQ
    _ = 4 := (RingEquiv.quotientBot Ambient).ringKrullDim.trans hdim
  exact (by decide : ¬ (5 : WithBot ℕ∞) ≤ 4) hbad
theorem fibre_principal (I : Ideal Ambient) (hI : Active I) (hd : ¬ dual I)
    (hne : I.map (imageFibreMap I) ≠ ⊥) :
    ∃ g : GenericFibre I, I.map (imageFibreMap I) = Ideal.span {g} := by
  have : I.IsPrime := hI.prime
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  have : UniqueFactorizationMonoid (JetImageField I) := PrincipalIdealRing.to_uniqueFactorizationMonoid
  have : UniqueFactorizationMonoid (GenericFibre I) := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  have := fibre_prime I
  have hlt : (⊥ : Ideal (GenericFibre I)) < I.map (imageFibreMap I) := bot_lt_iff_ne_bot.mpr hne
  have hlo : 1 ≤ (I.map (imageFibreMap I)).height := by
    simpa only [Ideal.height_bot, zero_add] using Ideal.height_add_one_le_of_lt_of_isPrime hlt
  exact (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (le_antisymm (fibre_height_le_one I hI hd) hlo)).principal
end
end K1_14_2_2_4_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_3_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2_4_3 Polynomial
private def lastEquiv (n : ℕ) :
    Polynomial (MvPolynomial (Fin n) FX) ≃+* MvPolynomial (Fin (n + 1)) FX :=
  (MvPolynomial.optionEquivLeft FX (Fin n)).symm.toRingEquiv.trans
    (MvPolynomial.renameEquiv FX (finSuccEquivLast (n := n)).symm).toRingEquiv
private theorem lastEquiv_X (n : ℕ) :
    lastEquiv n Polynomial.X = MvPolynomial.X (Fin.last n) := by
  change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft FX (Fin n)).symm Polynomial.X) = _
  simp
private theorem lastEquiv_C (n : ℕ) (x : MvPolynomial (Fin n) FX) :
    lastEquiv n (C x) = MvPolynomial.rename Fin.castSucc x := by
  have h : (MvPolynomial.optionEquivLeft FX (Fin n)).symm (C x) =
      MvPolynomial.rename some x := by
    change (Polynomial.aevalTower (MvPolynomial.rename some) (MvPolynomial.X none)) (C x) = _
    simp
  change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft FX (Fin n)).symm (C x)) = _
  have he : (finSuccEquivLast (n := n)).symm ∘ some = Fin.castSucc := by
    funext i
    simp
  rw [h, MvPolynomial.rename_rename, he]
private theorem castLE_succ (n : ℕ) :
    (Fin.castLE (Nat.le_succ n) : Fin n → Fin (n + 1)) = Fin.castSucc := by
  funext i
  apply Fin.ext
  rfl
private def jetEquiv : Jet ≃+* Ambient :=
  (Polynomial.mapEquiv (lastEquiv 2)).trans (lastEquiv 3)
private theorem jetEquiv_toRingHom : jetEquiv.toRingHom = toJet := by
  have hroot : (lastEquiv 2).toRingHom = toRoot := by
    apply Polynomial.ringHom_ext
    · intro x
      simpa [toRoot, rootSeeds, castLE_succ] using lastEquiv_C 2 x
    · simpa [toRoot, Polynomial.coe_eval₂RingHom] using lastEquiv_X 2
  apply Polynomial.ringHom_ext
  · intro x
    change lastEquiv 3 ((C x).map (lastEquiv 2).toRingHom) = toJet (C x)
    rw [Polynomial.map_C, lastEquiv_C, hroot]
    simp [toJet, rootIncl, castLE_succ]
  · change lastEquiv 3 (Polynomial.X.map (lastEquiv 2).toRingHom) = toJet Polynomial.X
    rw [Polynomial.map_X, lastEquiv_X]
    simp [toJet]
attribute [local instance] Polynomial.algebra in
private theorem generators_of_contraction {R T : Type*} [CommRing R] [CommRing T]
    (P : Ideal (Polynomial R)) [P.IsPrime] (f : R) (hf : P.comap C = Ideal.span {f})
    (b : (Polynomial R) →+* T) (hb : ∀ x ∉ P, IsUnit (b x)) :
    ∃ t, P.map b = Ideal.span {b (C f), t} := by
  let q := P.comap C
  let Rq := Localization.AtPrime q
  let M := q.primeCompl.map (C : R →+* (Polynomial R))
  let g : (Polynomial R) →+* (Polynomial Rq) := algebraMap (Polynomial R) (Polynomial Rq)
  have : IsLocalization M (Polynomial Rq) := Polynomial.isLocalization q.primeCompl Rq
  let J := P.map g
  have hdisjoint : Disjoint (M : Set (Polynomial R)) (P : Set (Polynomial R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  let : J.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial Rq) P inferInstance hdisjoint
  have hqspan : q.map (algebraMap R Rq) = Ideal.span {algebraMap R Rq f} := by
    change (P.comap C).map _ = _
    rw [hf, Ideal.map_span, Set.image_singleton]
  have hm : IsLocalRing.maximalIdeal Rq = Ideal.span {algebraMap R Rq f} :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal q Rq).symm.trans hqspan
  have hCg : g (C f) = C (algebraMap R Rq f) := by
    change (C f).map (algebraMap R Rq) = _
    rw [Polynomial.map_C]
  have hfP : C f ∈ P := by
    change f ∈ P.comap C
    rw [hf]
    exact Ideal.mem_span_singleton_self f
  have hcontract : J.comap C = IsLocalRing.maximalIdeal Rq := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime (J.comap C)) ?_
    rw [hm, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ← hCg]
    exact Ideal.mem_map_of_mem g hfP
  have hbase : (J.comap C).map C = Ideal.span {g (C f)} := by
    rw [hcontract, hm, Ideal.map_span, Set.image_singleton, hCg]
  obtain ⟨v, hv⟩ : ∃ v : (Polynomial Rq), J = Ideal.span {g (C f), v} := by
    by_cases he : J = (J.comap C).map C
    · exact ⟨0, by rw [he, hbase, Ideal.span_pair_zero]⟩
    · have hmax : (J.comap C).IsMaximal :=
        hcontract.symm ▸ IsLocalRing.maximalIdeal.isMaximal Rq
      obtain ⟨v, _, hv⟩ := Polynomial.exists_monic_span_sup_map_eq Rq J hmax he
      exact ⟨v, by rw [hv, hbase, Ideal.span_insert]⟩
  have hu : ∀ y : M, IsUnit (b y) := by
    rintro ⟨_, x, hx, rfl⟩
    exact hb _ hx
  let l := IsLocalization.lift (S := (Polynomial Rq)) hu
  have hl (x : (Polynomial R)) : l (g x) = b x := IsLocalization.lift_eq hu x
  have hcomp : l.comp g = b := RingHom.ext hl
  refine ⟨l v, ?_⟩
  calc
    P.map b = J.map l := by
      change P.map b = (P.map g).map l
      rw [Ideal.map_map, hcomp]
    _ = Ideal.span {b (C f), l v} := by
      rw [hv, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hl]
theorem proof : K1_14_2_2_4_3.c1 := by
  intro I hI f _ hirr _ _ hcon
  let : I.IsPrime := hI.prime
  let a := parentLocalMap I
  change Prime (a (ordinaryIncl f)) ∧ ∃ t, I.map a = Ideal.span {a (ordinaryIncl f), t}
  have he : jetEquiv.toRingHom.comp (C : Equation →+* Jet) = ordinaryIncl := by
    rw [jetEquiv_toRingHom, ordinaryIncl]
  have heval : jetEquiv (C f) = ordinaryIncl f := RingHom.congr_fun he f
  have hfPrime : Prime f := by
    apply (Ideal.span_singleton_prime hirr.ne_zero).mp
    rw [← hcon]
    infer_instance
  have hfAmbient : Prime (ordinaryIncl f) := by
    rw [← heval]
    exact (MulEquiv.prime_iff jetEquiv).mpr (Polynomial.prime_C_iff.mpr hfPrime)
  have hle : Ideal.span {ordinaryIncl f} ≤ I := by
    rw [Ideal.span_singleton_le_iff_mem]
    change f ∈ I.comap ordinaryIncl
    rw [hcon]
    exact Ideal.mem_span_singleton_self f
  have hprime : Prime (a (ordinaryIncl f)) := by
    have hne : a (ordinaryIncl f) ≠ 0 := by
      simpa only [a, map_zero] using
        (IsLocalization.injective (ParentLocal I) I.primeCompl_le_nonZeroDivisors).ne
          hfAmbient.ne_zero
    apply (Ideal.span_singleton_prime hne).mp
    rw [← Set.image_singleton, ← Ideal.map_span]
    have : (Ideal.span {ordinaryIncl f}).IsPrime :=
      (Ideal.span_singleton_prime hfAmbient.ne_zero).mpr hfAmbient
    exact Ideal.isPrime_map_of_isLocalizationAtPrime I hle
  refine ⟨hprime, ?_⟩
  let P := I.comap jetEquiv.toRingHom
  let b := a.comp jetEquiv.toRingHom
  have hp : P.comap C = Ideal.span {f} := by
    change (I.comap jetEquiv.toRingHom).comap C = _
    rw [Ideal.comap_comap, he, hcon]
  have hb (x : Jet) (hx : x ∉ P) : IsUnit (b x) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (ParentLocal I) I (jetEquiv x)).mpr hx
  obtain ⟨t, ht⟩ := generators_of_contraction P f hp b hb
  refine ⟨t, ?_⟩
  have hmap : P.map b = I.map a := by
    change P.map (a.comp jetEquiv.toRingHom) = _
    rw [← Ideal.map_map]
    congr 1
    exact Ideal.map_comap_of_surjective jetEquiv.toRingHom jetEquiv.surjective I
  rw [← hmap, ht]
  change Ideal.span {a (jetEquiv (C f)), t} = _
  rw [heval]
end
end K1_14_2_2_4_3_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4_3_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3
open MvPolynomial
open scoped Polynomial
private def seedView : Equation ≃ₐ[FX] MvPolynomial (Fin 2) (Polynomial FX) :=
  (optionEquivLeft FX (Fin 2)).symm.trans (optionEquivRight FX (Fin 2))
private theorem seedView_C (a : Seeds) : seedView (Polynomial.C a) = map Polynomial.C a := by
  have h : seedView.toRingHom.comp (Polynomial.C : Seeds →+* Equation) =
      map (Polynomial.C : FX →+* (Polynomial FX)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [seedView, optionEquivLeft_symm_C_C]
    · intro i
      simp [seedView, optionEquivLeft_symm_C_X]
  exact RingHom.congr_fun h a
private theorem seedView_X : seedView Polynomial.X = C (Polynomial.X : (Polynomial FX)) := by
  simp [seedView, optionEquivLeft_symm_X]
private theorem seedView_coeff (f : Equation) (j : ℕ) (d : Fin 2 →₀ ℕ) :
    ((seedView f).coeff d).coeff j = (f.coeff j).coeff d := by
  change ((optionEquivRight FX (Fin 2) ((optionEquivLeft FX (Fin 2)).symm f)).coeff d).coeff j = _
  rw [optionEquivRight_coeff_coeff, ← optionEquivLeft_coeff_coeff]
  simp
private theorem seedView_degree_le (f : Equation) :
    (seedView f).totalDegree ≤ K1_14_2_2_4.seedDegree f := by
  rw [totalDegree, Finset.sup_le_iff]
  intro d hd
  obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
  rw [Polynomial.mem_support_iff, seedView_coeff, ← MvPolynomial.mem_support_iff] at hj
  have hle := le_totalDegree hj
  exact hle.trans (Finset.le_sup (f := fun j => (f.coeff j).totalDegree)
    (Polynomial.mem_support_iff.mpr (fun hz => MvPolynomial.mem_support_iff.mp hj (by simp [hz]))))
private def ordinateSeed : (Polynomial FX) →+* Seeds :=
  Polynomial.eval₂RingHom C (MvPolynomial.X 0)
private theorem ordinateSeed_include : jetInclude.comp ordinateSeed = ordinateIncl := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [ordinateSeed, ordinateIncl, jetInclude]
  · simp [ordinateSeed, ordinateIncl, jetInclude]
private theorem specialize_ordinary {A : Type*} [CommRing A] (q : Seeds →+* A) (f : Equation) :
    specializeJets q (ordinaryIncl f) = map (q.comp ordinateSeed) (seedView f) := by
  have hs : (specializeJets q).comp (rootIncl.comp rootSeeds) =
      MvPolynomial.map (q.comp MvPolynomial.C) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [rootIncl, rootSeeds, specializeJets]
    · intro i
      simp only [RingHom.comp_apply, rootIncl, rootSeeds, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.rename_X, MvPolynomial.map_X]
      exact specialize_seed_var q i
  have ho : (specializeJets q).comp ordinaryIncl =
      (map (q.comp ordinateSeed)).comp seedView.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ordinaryIncl_apply, toJet, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      change specializeJets q (rootIncl (toRoot (Polynomial.C a))) =
        map (q.comp ordinateSeed) (seedView (Polynomial.C a))
      rw [seedView_C, map_map]
      have hc : (q.comp ordinateSeed).comp (Polynomial.C : FX →+* (Polynomial FX)) = q.comp C := by
        ext c
        simp [ordinateSeed]
      rw [hc]
      simpa only [RingHom.comp_apply, toRoot, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using
        RingHom.congr_fun hs a
    · simp only [RingHom.comp_apply, ordinaryIncl_apply, toJet, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      change specializeJets q (rootIncl (toRoot Polynomial.X)) =
        map (q.comp ordinateSeed) (seedView Polynomial.X)
      rw [seedView_X, map_C]
      simp only [toRoot, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, rootIncl,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
        RingHom.comp_apply, ordinateSeed]
      rw [show Fin.castLE (by decide : 3 ≤ 4) (2 : Fin 3) = Fin.natAdd 2 (0 : Fin 2) from rfl]
      exact specialize_jet_var q 0
  exact RingHom.congr_fun ho f
private theorem ordinate_injective (I : Ideal Ambient) (hI : Active I) :
    Function.Injective ((jetImageMap I).comp ordinateSeed) := by
  have : I.IsPrime := hI.prime
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  refine (IsFractionRing.injective (JetImageRing I) (JetImageField I)).comp ?_
  change Function.Injective ((Ideal.Quotient.mk (I.comap jetInclude)).comp ordinateSeed)
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hm : ordinateSeed f ∈ I.comap jetInclude := Ideal.Quotient.eq_zero_iff_mem.mp hf
  change jetInclude (ordinateSeed f) ∈ I at hm
  rw [← RingHom.comp_apply, ordinateSeed_include] at hm
  exact (injective_iff_map_eq_zero _).mp hI.ordinate_dominant f
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
theorem separant (I : Ideal Ambient) (hI : Active I) (f : Equation) (hf : f ≠ 0)
    (hdeg : K1_14_2_2_4.seedDegree f < p) (hcontract : I.comap ordinaryIncl = Ideal.span {f}) :
    ∃ i : Fin 2, pderiv i (imageFibreMap I (ordinaryIncl f)) ∉ I.map (imageFibreMap I) := by
  have : I.IsPrime := hI.prime
  have : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  let F := imageFibreMap I
  let P := I.map F
  have hP : P.IsPrime := fibre_prime I
  let v := seedView f
  let e := (jetImageMap I).comp ordinateSeed
  have hv : v ≠ 0 := map_ne_zero_iff seedView seedView.injective |>.mpr hf
  have hfe (a : Equation) : F (ordinaryIncl a) = map e (seedView a) :=
    specialize_ordinary (jetImageMap I) a
  have hfI : ordinaryIncl f ∈ I := by
    change f ∈ I.comap ordinaryIncl
    rw [hcontract]
    exact Ideal.mem_span_singleton_self f
  have hvars : v.vars.Nonempty := by
    by_contra! h
    have hc := vars_eq_empty_iff_eq_C.mp h
    have hn : v.coeff 0 ≠ 0 := fun hz => hv (by rw [hc, hz, map_zero])
    have hu : IsUnit (F (ordinaryIncl f)) := by
      rw [hfe f, ← show v = seedView f from rfl, hc, map_C]
      exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e (ordinate_injective I hI)).mpr hn)).map C
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem F hfI) hu)
  obtain ⟨i, hi⟩ := hvars
  have hi' : 0 < v.degreeOf i := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
  have hlt : v.degreeOf i < p :=
    ((degreeOf_le_totalDegree v i).trans (seedView_degree_le f)).trans_lt hdeg
  let : CharP FX p := charP_of_injective_ringHom seedEmbedding.injective p
  let : CharP (Polynomial FX) p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := FX)) p
  have hcast : (v.degreeOf i : (Polynomial FX)) ≠ 0 := by
    intro h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hi' ((CharP.cast_eq_zero_iff _ _ _).mp h))
  have hn := pderiv_ne_zero_of_natCast_ne_zero i v hcast
  have hb := degreeOf_pderiv_le_sub_one i v
  let g := seedView.symm (pderiv i v)
  have hg : seedView g = pderiv i v := seedView.apply_symm_apply _
  refine ⟨i, ?_⟩
  intro hm
  change pderiv i (F (ordinaryIncl f)) ∈ P at hm
  rw [hfe, show seedView f = v from rfl, pderiv_map, ← hg, ← hfe] at hm
  change ordinaryIncl g ∈ P.comap F at hm
  rw [fibre_comap I] at hm
  change g ∈ I.comap ordinaryIncl at hm
  rw [hcontract, Ideal.mem_span_singleton] at hm
  obtain ⟨k, hk⟩ := hm
  have heq : pderiv i v = v * seedView k := by simpa only [hk, map_mul] using hg.symm
  have hkn : seedView k ≠ 0 := fun hz => hn (by rw [heq, hz, mul_zero])
  rw [heq, degreeOf_mul_eq hv hkn] at hb
  omega
end
end K1_14_2_2_4_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4_3_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem proof : K1_14_2_2_4_3.c2 := by
  intro I hI f hd hf _ hdeg hcontract
  let : I.IsPrime := hI.prime
  let : (I.comap jetInclude).IsPrime := Ideal.IsPrime.comap jetInclude
  dsimp only
  let a := parentLocalMap I
  letI : CommRing (JetQuotient I) := Ideal.Quotient.commRing ((jetImageIdeal I).map a)
  let q := jetQuotientMap I
  let φ := q.comp a
  let F := imageFibreMap I
  let P := I.map F
  have hF : F = (algebraMap (Reduction I) (GenericFibre I)).comp (reduceJets I) :=
    fibre_comp I
  have hfi : ordinaryIncl f ∈ I := by
    change f ∈ I.comap ordinaryIncl
    rw [hcontract]
    exact Ideal.mem_span_singleton_self f
  have hfe : F (ordinaryIncl f) ∈ P := Ideal.mem_map_of_mem F hfi
  obtain ⟨i, hi⟩ := separant I hI f hf.ne_zero hdeg hcontract
  have hnonzero : F (ordinaryIncl f) ≠ 0 := by
    intro hz
    apply hi
    rw [hz, map_zero]
    exact P.zero_mem
  have hP : P ≠ ⊥ := fun he => hnonzero (Ideal.mem_bot.mp (he ▸ hfe))
  obtain ⟨g, hg⟩ := fibre_principal I hI hd hP
  change P = Ideal.span {g} at hg
  obtain ⟨b, hb⟩ : g ∣ F (ordinaryIncl f) := Ideal.mem_span_singleton.mp (hg ▸ hfe)
  have hbP : b ∉ P := by
    intro h
    apply hi
    change MvPolynomial.pderiv i (F (ordinaryIncl f)) ∈ P
    rw [hb, MvPolynomial.pderiv_mul]
    have hgP : g ∈ P := hg.symm ▸ Ideal.mem_span_singleton_self g
    exact P.add_mem (P.mul_mem_left _ h) (P.mul_mem_right _ hgP)
  have : (jetImageIdeal I).IsPrime := by
    rw [← reduce_kernel]
    exact RingHom.ker_isPrime _
  have : ((jetImageIdeal I).map a).IsPrime :=
    Ideal.isPrime_map_of_isLocalizationAtPrime (S := ParentLocal I) I (image_le I)
  have : IsDomain (JetQuotient I) := Ideal.Quotient.isDomain _
  have hker : RingHom.ker φ = jetImageIdeal I := by
    change RingHom.ker ((Ideal.Quotient.mk ((jetImageIdeal I).map a)).comp a) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact Ideal.under_map_of_isLocalizationAtPrime (S := ParentLocal I) I (image_le I)
  have hf' : φ (ordinaryIncl f) ≠ 0 := by
    intro hzero
    have hm := RingHom.mem_ker.mpr hzero
    rw [hker, ← reduce_kernel] at hm
    exact hnonzero (by rw [hF, RingHom.comp_apply, RingHom.mem_ker.mp hm, map_zero])
  change Function.Injective (fun x : JetQuotient I => φ (ordinaryIncl f) * x) ∧
    (I.map a).map q = Ideal.span {φ (ordinaryIncl f)}
  refine ⟨fun _ _ h => mul_left_cancel₀ hf' h, ?_⟩
  have hunit (x : Ambient) (hx : x ∉ I) : IsUnit (φ x) :=
    ((IsLocalization.AtPrime.isUnit_to_map_iff (ParentLocal I) I x).mpr hx).map q
  let φ₀ : Reduction I →+* JetQuotient I :=
    (reduceJets I).liftOfSurjective (reduce_surjective I) ⟨φ, by rw [hker, reduce_kernel]⟩
  have hφ₀ (x : Ambient) : φ₀ (reduceJets I x) = φ x :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  have hu (s : fibreDenominators I) : IsUnit (φ₀ s) := by
    obtain ⟨d, hd, hds⟩ := s.property
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.comap jetInclude) d
    have hs : (s : Reduction I) = reduceJets I (jetInclude y) := by
      rw [← hds, reduceJets, specialize_jetInclude]
    rw [hs, hφ₀]
    exact hunit _ (fun hy => nonZeroDivisors.ne_zero hd (Ideal.Quotient.eq_zero_iff_mem.mpr hy))
  let l := IsLocalization.lift (S := GenericFibre I) (P := JetQuotient I) hu
  have hl (y : Ambient) : l (F y) = φ y := by
    rw [hF, RingHom.comp_apply]
    exact (IsLocalization.lift_eq (S := GenericFibre I) (P := JetQuotient I) hu _).trans (hφ₀ y)
  have hbunit : IsUnit (l b) := by
    obtain ⟨n, s, hs⟩ := IsLocalization.exists_mk'_eq (fibreDenominators I) b
    obtain ⟨x, rfl⟩ := reduce_surjective I n
    have hx : x ∉ I := by
      intro h
      apply hbP
      rw [← hs, IsLocalization.mk'_mem_iff]
      have hfx := Ideal.mem_map_of_mem F h
      change F x ∈ P at hfx
      rwa [hF, RingHom.comp_apply] at hfx
    have heq : l b * l (algebraMap (Reduction I) (GenericFibre I) s) = φ x := by
      rw [← map_mul, ← hs, IsLocalization.mk'_spec]
      exact (congrArg l (RingHom.congr_fun hF x).symm).trans (hl x)
    exact isUnit_of_mul_isUnit_left (heq.symm ▸ hunit x hx)
  have hφ : l.comp F = φ := RingHom.ext hl
  rw [Ideal.map_map, show q.comp a = l.comp F from hφ.symm, ← Ideal.map_map]
  change P.map l = _
  rw [hg, Ideal.map_span, Set.image_singleton, ← hl, hb, map_mul,
    Ideal.span_singleton_mul_right_unit hbunit]
end
end K1_14_2_2_4_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_4_5_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 K1_14_2_2_4_5
open scoped BigOperators
private theorem minimal_of_section {F : Type} [Field F] {φ : Ambient →+* Plane F}
    {k : Fin 4} (chart : SectionChart F φ k) {J I : Ideal Ambient}
    [Module.Finite F (PlaneSection φ J)] (hI : I.IsPrime) (hIJ : J ≤ I)
    (hsurv : I.map φ ≠ ⊤) : I ∈ J.minimalPrimes := by
  refine ⟨⟨hI, hIJ⟩, ?_⟩
  intro H hH hHI
  have hmap : H.map φ ≤ I.map φ := Ideal.map_mono hHI
  have hHsurv : H.map φ ≠ ⊤ := ne_top_of_le_ne_top hsurv hmap
  obtain ⟨hHprime, hHcomap⟩ := chart.prime_over H hH.1 hHsurv
  have hIcomap := (chart.prime_over I hI hsurv).2
  have hle : J.map φ ≤ H.map φ := Ideal.map_mono hH.2
  let : Module.Finite F (PlaneSection φ H) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ F hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  let : (H.map φ).IsPrime := hHprime
  let : IsArtinianRing (PlaneSection φ H) := IsArtinianRing.of_finite F _
  have hmax : (H.map φ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have heq : H.map φ = I.map φ := hmax.eq_of_le hsurv hmap
  exact ((hIcomap.symm.trans (congrArg (Ideal.comap φ) heq.symm)).trans hHcomap).le
theorem proof : K1_14_2_2_4_5.c1 := by
  classical
  intro F _ φ k chart P Q S d hfin hd hlocal
  let : Algebra Ambient (Plane F) := φ.toAlgebra
  let : Module.Flat Ambient (Plane F) := chart.flat
  let J := RowIdeal P Q
  let : Module.Finite F (PlaneSection φ J) := hfin
  let T := S.filter fun I => sectionDegree I k ≠ 0
  have active (I : T) : Active (I : Ideal Ambient) :=
    (hlocal I (Finset.mem_filter.mp I.property).1).choose
  let point : T ↪ PrimeSpectrum Ambient :=
    ⟨fun I => ⟨I, (active I).prime⟩, fun _ _ h => Subtype.ext (congrArg PrimeSpectrum.asIdeal h)⟩
  have rank_eq (I : T) : Module.finrank F (PlaneSection φ I) = sectionDegree I k :=
    (chart.finite_rank I (active I)).2
  have length_ge (I : T) : (d : ℕ∞) ≤ K1_14_3_4_4.localColength (point I) J := by
    exact (hlocal I (Finset.mem_filter.mp I.property).1).choose_spec
      (Finset.mem_filter.mp I.property).2
  have survives (I : T) : (I : Ideal Ambient).map φ ≠ ⊤ := by
    intro htop
    let : Subsingleton (PlaneSection φ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact (Finset.mem_filter.mp I.property).2
      ((rank_eq I).symm.trans (Module.finrank_eq_zero_of_subsingleton F _))
  have minimal (I : T) : (point I).asIdeal ∈ J.minimalPrimes := by
    have hle : J ≤ (point I).asIdeal := by
      by_contra hn
      have h := length_ge I
      rw [K1_14_3_4_4.localColength_eq_zero_of_not_le hn] at h
      exact hd.not_ge (ENat.natCast_le_natCast.mp (show (d : ℕ∞) ≤ (0 : ℕ) from h))
    exact minimal_of_section chart (active I).prime hle (survives I)
  let qs := T.attach.map point
  have hmin (q : PrimeSpectrum Ambient) (hq : q ∈ qs) : q.asIdeal ∈ J.minimalPrimes := by
    obtain ⟨I, _, rfl⟩ := Finset.mem_map.mp hq
    exact minimal I
  have hweighted := K1_14_3_4_4.weighted_lengths
    (S := Plane F) (k := F) J qs hmin J le_rfl
  change (∑ q ∈ qs, K1_14_3_4_4.localColength q J *
    Module.length F (PlaneSection φ q.asIdeal)) ≤ Module.length F (PlaneSection φ J)
    at hweighted
  rw [Module.length_eq_finrank F (PlaneSection φ J),
    show qs = T.attach.map point from rfl, Finset.sum_map] at hweighted
  have hsum : (∑ I ∈ T.attach, (d : ℕ∞) * (sectionDegree (I : Ideal Ambient) k : ℕ∞)) ≤
      (Module.finrank F (PlaneSection φ J) : ℕ∞) := by
    refine (Finset.sum_le_sum fun I _ => ?_).trans hweighted
    change _ ≤ K1_14_3_4_4.localColength (point I) J * Module.length F (PlaneSection φ I)
    let : Module.Finite F (PlaneSection φ I) := (chart.finite_rank I (active I)).1
    rw [Module.length_eq_finrank, rank_eq I]
    exact mul_le_mul_left (length_ge I) _
  rw [Finset.sum_attach T (fun I => (d : ℕ∞) * (sectionDegree I k : ℕ∞)),
    ← Finset.mul_sum] at hsum
  have hmass : (∑ I ∈ T, sectionDegree I k) = mass S k := Finset.sum_filter_ne_zero _
  rw [← Nat.cast_sum, hmass, ← Nat.cast_mul] at hsum
  exact ENat.natCast_le_natCast.mp hsum
end
end K1_14_2_2_4_5_1
end
end Merged_Fast074
end
