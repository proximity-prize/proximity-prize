-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart153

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
namespace K1_13_6_2_4_1
noncomputable section
open K1_13_6 MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem standard_piece_rank {σ : Type} (s : σ → Fin 5) (m : MonomialOrder σ)
    (J : Ideal (MvPolynomial σ GeoField)) (hJ : J.IsHomogeneous (piece s)) (t : Grade) :
    gradedHilbert s J t =
      {a ∈ m.standardExponents J | Finsupp.weight (slotWeight s) a = t}.ncard := by
  let A := {a ∈ m.standardExponents J | Finsupp.weight (slotWeight s) a = t}
  let S := restrictSupport GeoField A
  let T := (piece s t).map (Ideal.Quotient.mkₐ GeoField J).toLinearMap
  let L : S →ₗ[GeoField] T :=
    ((Ideal.Quotient.mkₐ GeoField J).toLinearMap.domRestrict S).codRestrict T fun z =>
      ⟨z.val, fun _ he => (z.property (mem_support_iff.mpr he)).2, rfl⟩
  have hinj : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    apply m.eq_of_mem_standardSpace_of_sub_mem
    · exact fun _ ha => (x.property ha).1
    · exact fun _ ha => (y.property ha).1
    · exact Ideal.Quotient.eq.mp (congrArg Subtype.val h)
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨b, hb, hby⟩ := y.property
    obtain ⟨q, hq, hbq, _⟩ := m.exists_mem_standardSpace_sub_mem J b
    let r := weightedHomogeneousComponent (slotWeight s) t q
    have hr : r ∈ S := by
      intro a ha
      have hw : r.IsWeightedHomogeneous (slotWeight s) t :=
        weightedHomogeneousComponent_isWeightedHomogeneous t q
      refine ⟨hq ?_, hw (mem_support_iff.mp ha)⟩
      change a ∈ (weightedHomogeneousComponent (slotWeight s) t q).support at ha
      rw [support_weightedHomogeneousComponent] at ha
      exact (Finset.mem_filter.mp ha).1
    have hbr : b - r ∈ J := by
      have hc := weightedHomogeneousComponent_mem_of_mem _ _ hJ hbq t
      rwa [map_sub, weightedHomogeneousComponent_eq_self (show
        b.IsWeightedHomogeneous (slotWeight s) t from hb)] at hc
    exact ⟨⟨r, hr⟩, Subtype.ext ((Ideal.Quotient.eq.mpr hbr).symm.trans hby)⟩
  let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  change Module.finrank GeoField T = A.ncard
  rw [← e.finrank_eq, Module.finrank_eq_nat_card_basis (basisRestrictSupport GeoField A),
    Nat.card_coe_set_eq]
theorem forms_of_counts
    (hc : ∀ (σ : Type) [Finite σ] (s : σ → Fin 5) (A C : Finset (σ →₀ ℕ)),
      outside C ⊆ outside A → ∃ p q : Form,
        Represents p (fun t => sliceCount s A t) ∧
        Represents q (fun t => sliceCount s C t) ∧ TopNonnegative (p - q))
    (σ : Type) [Finite σ] (s : σ → Fin 5) (J K : Ideal (MvPolynomial σ GeoField))
    (hJ : J.IsHomogeneous (piece s)) (hK : K.IsHomogeneous (piece s)) (hJK : J ≤ K) :
    ∃ p q : Form, Represents p (fun t => gradedHilbert s J t) ∧
      Represents q (fun t => gradedHilbert s K t) ∧ TopNonnegative (p - q) := by
  let _ := Fintype.ofFinite σ
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m : MonomialOrder σ := MonomialOrder.degLex
  obtain ⟨A, hA⟩ := m.exists_finset_standardExponents_iff J
  obtain ⟨C, hC⟩ := m.exists_finset_standardExponents_iff K
  have hJA : m.standardExponents J = outside A := Set.ext hA
  have hKC : m.standardExponents K = outside C := Set.ext hC
  have hsub : outside C ⊆ outside A := by
    rw [← hJA, ← hKC]
    intro a ha p hp
    exact ha p (hJK hp)
  obtain ⟨p, q, hp, hq, hpq⟩ := hc σ s A C hsub
  have hilbertJ (t : Grade) : gradedHilbert s J t = sliceCount s A t := by
    rw [standard_piece_rank s m J hJ t, hJA]
    rfl
  have hilbertK (t : Grade) : gradedHilbert s K t = sliceCount s C t := by
    rw [standard_piece_rank s m K hK t, hKC]
    rfl
  exact ⟨p, q, by simpa only [hilbertJ] using hp, by simpa only [hilbertK] using hq, hpq⟩
end
end K1_13_6_2_4_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1 MvPolynomial
open scoped BigOperators
private theorem degree_add_eq_max {p q : Form} (hp : TopNonnegative p)
    (hq : TopNonnegative q) : (p + q).totalDegree = max p.totalDegree q.totalDegree := by
  classical
  rcases lt_trichotomy p.totalDegree q.totalDegree with h | h | h
  · rw [totalDegree_add_eq_right_of_totalDegree_lt h, max_eq_right h.le]
  · rw [← h, max_self]
    refine le_antisymm ((totalDegree_add p q).trans_eq (by rw [← h, max_self])) ?_
    by_cases he : p = 0
    · simp [he]
    obtain ⟨a, ha, hd⟩ := p.support.exists_mem_eq_sup (by simpa using he)
      (fun m : Grade => m.degree)
    change p.totalDegree = a.degree at hd
    have hpa : 0 < p.coeff a :=
      lt_of_le_of_ne (hp a hd.le) (Ne.symm (mem_support_iff.mp ha))
    have hqa := hq a (h.symm.trans_le hd.le)
    have hsum : a ∈ (p + q).support := mem_support_iff.mpr (by
      change p.coeff a + q.coeff a ≠ 0
      exact (add_pos_of_pos_of_nonneg hpa hqa).ne')
    exact hd.le.trans (le_totalDegree hsum)
  · rw [totalDegree_add_eq_left_of_totalDegree_lt h, max_eq_left h.le]
private theorem top_add {p q : Form} (hp : TopNonnegative p) (hq : TopNonnegative q) :
    TopNonnegative (p + q) := by
  intro a ha
  rw [degree_add_eq_max hp hq] at ha
  change 0 ≤ p.coeff a + q.coeff a
  exact add_nonneg (hp a ((le_max_left _ _).trans ha)) (hq a ((le_max_right _ _).trans ha))
theorem top_sum {ι : Type} (S : Finset ι) (f : ι → Form)
    (h : ∀ i ∈ S, TopNonnegative (f i)) : TopNonnegative (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [TopNonnegative]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact top_add (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private theorem top_mul {p q : Form} (hp : TopNonnegative p) (hq : TopNonnegative q) :
    TopNonnegative (p * q) := by
  classical
  by_cases hpn : p = 0
  · simp [hpn, TopNonnegative]
  by_cases hqn : q = 0
  · simp [hqn, TopNonnegative]
  intro a ha
  rw [totalDegree_mul_of_isDomain hpn hqn] at ha
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro bc hbc
  have hd := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hbc)
  rw [map_add] at hd
  by_cases hb : p.totalDegree < bc.1.degree
  · rw [coeff_eq_zero_of_totalDegree_lt hb, zero_mul]
  by_cases hc : q.totalDegree < bc.2.degree
  · rw [coeff_eq_zero_of_totalDegree_lt hc, mul_zero]
  exact mul_nonneg (hp _ (by omega)) (hq _ (by omega))
private theorem top_C {r : ℚ} (hr : 0 ≤ r) : TopNonnegative (C r : Form) := by
  intro a _
  rw [coeff_C]
  split <;> simp_all
private theorem top_prod {ι : Type} (S : Finset ι) (f : ι → Form)
    (h : ∀ i ∈ S, TopNonnegative (f i)) : TopNonnegative (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (top_C (r := 1) zero_le_one)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact top_mul (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private theorem top_linear (j : Fin 5) (r : ℚ) : TopNonnegative (MvPolynomial.X j + C r : Form) := by
  classical
  intro a ha
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by simp), totalDegree_X] at ha
  have hr : (C r : Form).totalDegree < a.degree := by
    simpa only [totalDegree_C] using Nat.lt_of_succ_le ha
  change 0 ≤ (MvPolynomial.X j : Form).coeff a + (C r : Form).coeff a
  rw [coeff_eq_zero_of_totalDegree_lt hr, add_zero, coeff_X]
  split <;> simp
noncomputable def slotForm (j : Fin 5) (d k : ℕ) : Form :=
  C ((d.factorial : ℚ)⁻¹) *
    ∏ r ∈ Finset.range d, (MvPolynomial.X j + C ((r : ℚ) + 1 - (k : ℚ)))
theorem slotForm_top (j : Fin 5) (d k : ℕ) : TopNonnegative (slotForm j d k) := by
  exact top_mul (top_C (by positivity))
    (top_prod _ _ fun r _ => top_linear j _)
private theorem asc_eval (d : ℕ) (z : ℚ) :
    (ascPochhammer ℚ d).eval z = ∏ r ∈ Finset.range d, (z + (r : ℚ)) := by
  induction d with
  | zero => simp [ascPochhammer_zero]
  | succ d ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]
theorem slotForm_eval (j : Fin 5) (d k : ℕ) (t : Grade) (h : k ≤ t j + d) :
    eval (fun i => (t i : ℚ)) (slotForm j d k) = ((t j + d - k).choose d : ℚ) := by
  rw [← Polynomial.preHilbertPoly_eq_choose_add_sub ℚ d h]
  simp only [slotForm, map_mul, eval_C, map_prod, map_add, eval_X, Polynomial.preHilbertPoly,
    Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, asc_eval]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by ring
theorem top_product (f : Fin 5 → Form) (h : ∀ i, TopNonnegative (f i)) :
    TopNonnegative (∏ i, f i) :=
  top_prod _ _ fun i _ => h i
end K1_13_6_2_4_1_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1
open scoped BigOperators
abbrev Cell {σ : Type} (b : σ →₀ ℕ) := (x : σ) → Fin (b x + 1)
def clip {σ : Type} (b a : σ →₀ ℕ) : Cell b :=
  fun x => ⟨min (a x) (b x), Nat.lt_succ_of_le (min_le_right _ _)⟩
noncomputable def base {σ : Type} [Finite σ] {b : σ →₀ ℕ} (u : Cell b) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => (u x).val
@[simp] theorem base_apply {σ : Type} [Finite σ] {b : σ →₀ ℕ} (u : Cell b) (x : σ) :
    base u x = (u x).val := rfl
private theorem outside_clip {σ : Type} [Finite σ] {b : σ →₀ ℕ}
    {A : Finset (σ →₀ ℕ)} (hA : ∀ d ∈ A, d ≤ b) (a : σ →₀ ℕ) :
    base (clip b a) ∈ outside A ↔ a ∈ outside A := by
  change (∀ d ∈ A, ¬ d ≤ base (clip b a)) ↔ (∀ d ∈ A, ¬ d ≤ a)
  have hd (d : σ →₀ ℕ) (hm : d ∈ A) : d ≤ base (clip b a) ↔ d ≤ a := by
    constructor
    · intro h x
      exact (h x).trans (min_le_left _ _)
    · intro h x
      exact le_min (h x) (hA d hm x)
  exact ⟨fun h d hm hle => h d hm ((hd d hm).mpr hle),
    fun h d hm hle => h d hm ((hd d hm).mp hle)⟩
theorem weight_apply_slot {σ : Type} [Fintype σ] (s : σ → Fin 5) (a : σ →₀ ℕ)
    (j : Fin 5) : Finsupp.weight (slotWeight s) a j =
      ∑ x ∈ Finset.univ.filter (fun x => s x = j), a x := by
  rw [Finsupp.weight_eq_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : s x = j
  · simp [slotWeight, unitGrade, h]
  · simp [slotWeight, unitGrade, h, Ne.symm h]
private theorem finite_weight_fiber {σ : Type} [Fintype σ] (s : σ → Fin 5) (t : Grade) :
    {a : σ →₀ ℕ | Finsupp.weight (slotWeight s) a = t}.Finite := by
  classical
  apply (Finsupp.finite_of_degree_le (σ := σ) (∑ x : σ, t (s x))).subset
  intro a ha
  change Finsupp.weight (slotWeight s) a = t at ha
  rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← ha, weight_apply_slot]
  exact Finset.single_le_sum (f := fun v => a v) (fun _ _ => Nat.zero_le _)
    (by simp)
def cellSlice {σ : Type} (s : σ → Fin 5) {b : σ →₀ ℕ} (u : Cell b)
    (t : Grade) : Set (σ →₀ ℕ) :=
  {a | clip b a = u ∧ Finsupp.weight (slotWeight s) a = t}
noncomputable def cells {σ : Type} [Fintype σ] {b : σ →₀ ℕ}
    (A : Finset (σ →₀ ℕ)) : Finset (Cell b) := by
  classical
  exact Finset.univ.filter fun u => base u ∈ outside A
theorem cells_mono {σ : Type} [Fintype σ] {b : σ →₀ ℕ} {A C : Finset (σ →₀ ℕ)}
    (h : outside C ⊆ outside A) : cells (b := b) C ⊆ cells A := by
  classical
  intro u hu
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact h hu
theorem sliceCount_eq_sum {σ : Type} [Fintype σ] (s : σ → Fin 5)
    (b : σ →₀ ℕ) (A : Finset (σ →₀ ℕ)) (hA : ∀ d ∈ A, d ≤ b) (t : Grade) :
    sliceCount s A t = ∑ u ∈ cells (b := b) A, (cellSlice s u t).ncard := by
  classical
  let S := cells (b := b) A
  have heq : {a ∈ outside A | Finsupp.weight (slotWeight s) a = t} =
      ⋃ u ∈ (S : Set (Cell b)), cellSlice s u t := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, cellSlice]
    constructor
    · rintro ⟨ha, ht⟩
      exact ⟨clip b a, by simpa [S, cells] using (outside_clip hA a).mpr ha, rfl, ht⟩
    · rintro ⟨u, hu, rfl, ht⟩
      exact ⟨(outside_clip hA a).mp (by simpa [S, cells] using hu), ht⟩
  have hf (u : Cell b) : (cellSlice s u t).Finite :=
    (finite_weight_fiber s t).subset fun _ ha => ha.2
  have hd : (S : Set (Cell b)).PairwiseDisjoint (fun u => cellSlice s u t) := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr fun _ ha hb => huv (ha.1.symm.trans hb.1)
  rw [sliceCount, heq,
    (Finset.finite_toSet S).ncard_biUnion (fun u _ => hf u) hd,
    finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet S)]
  have hS : (Finset.finite_toSet S).toFinset = S := by
    ext u
    rw [Set.Finite.mem_toFinset, Finset.mem_coe]
  rw [hS]
end K1_13_6_2_4_1_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1_1
open K1_13_6_2_4_1 MvPolynomial
open scoped BigOperators
section
variable {σ : Type} [Fintype σ] {b : σ →₀ ℕ}
private theorem clip_eq_iff (u : Cell b) (a : σ →₀ ℕ) :
    clip b a = u ↔ base u ≤ a ∧ ∀ x, (u x).val < b x → a x = base u x := by
  constructor
  · intro h
    have hx (x : σ) : min (a x) (b x) = (u x).val :=
      congrArg (fun v : Cell b => (v x).val) h
    refine ⟨fun x => (hx x).symm.le.trans (min_le_left _ _), fun x hlt => ?_⟩
    have hm := hx x
    change a x = (u x).val
    rw [min_def] at hm
    split at hm <;> omega
  · rintro ⟨hle, hfix⟩
    funext x
    apply Fin.ext
    change min (a x) (b x) = (u x).val
    have hcap := Nat.le_of_lt_succ (u x).isLt
    by_cases hlt : (u x).val < b x
    · have hfixx : a x = (u x).val := hfix x hlt
      rw [hfixx, min_eq_left hcap]
    · have he : (u x).val = b x := by omega
      have hlex : (u x).val ≤ a x := hle x
      rw [he, min_eq_right (he ▸ hlex)]
private def free (s : σ → Fin 5) (u : Cell b) (j : Fin 5) : Finset σ :=
  Finset.univ.filter fun x => s x = j ∧ (u x).val = b x
private theorem mem_free {s : σ → Fin 5} {u : Cell b} {j : Fin 5} {x : σ} :
    x ∈ free s u j ↔ s x = j ∧ (u x).val = b x := by
  simp [free]
private noncomputable def offset (s : σ → Fin 5) (u : Cell b) : Grade :=
  Finsupp.weight (slotWeight s) (base u)
omit [Fintype σ] in
private theorem zero_off {S : Finset σ} {r : σ →₀ ℕ} (hs : r.support ⊆ S)
    {x : σ} (hx : x ∉ S) : r x = 0 :=
  Finsupp.notMem_support_iff.mp (fun hm => hx (hs hm))
private abbrev Choices [DecidableEq σ] (s : σ → Fin 5) (u : Cell b) (t : Grade) :=
  ∀ j : Fin 5, (free s u j).finsuppAntidiag (t j - offset s u j)
private noncomputable def toChoices [DecidableEq σ] (s : σ → Fin 5) (u : Cell b)
    (t : Grade) (a : cellSlice s u t) : Choices s u t := by
  let r := a.val - base u
  have hc := (clip_eq_iff u a.val).mp a.prop.1
  have hrt : r + base u = a.val := tsub_add_cancel_of_le hc.1
  have hw := congrArg (fun e : σ →₀ ℕ => Finsupp.weight (slotWeight s) e) hrt
  rw [map_add, a.prop.2] at hw
  intro j
  refine ⟨r.filter (fun x => s x = j), Finset.mem_finsuppAntidiag.mpr ⟨?_, ?_⟩⟩
  · have h := congrArg (fun g : Grade => g j) hw
    change Finsupp.weight (slotWeight s) r j + offset s u j = t j at h
    have hrj : Finsupp.weight (slotWeight s) r j = t j - offset s u j := by omega
    rw [← hrj, weight_apply_slot]
    calc
      _ = ∑ x ∈ free s u j, r x := by
        exact Finset.sum_congr rfl fun x hx =>
          Finsupp.filter_apply_pos _ _ (mem_free.mp hx).1
      _ = _ := Finset.sum_subset
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_free.mp hx).1⟩)
        (fun x hx hn => by
          have he : (u x).val ≠ b x := fun he =>
            hn (mem_free.mpr ⟨(Finset.mem_filter.mp hx).2, he⟩)
          have hlt : (u x).val < b x :=
            lt_of_le_of_ne (Nat.le_of_lt_succ (u x).isLt) he
          change (a.val - base u) x = 0
          rw [Finsupp.tsub_apply, hc.2 x hlt, tsub_self])
  · intro x hx
    rw [Finsupp.support_filter, Finset.mem_filter] at hx
    refine mem_free.mpr ⟨hx.2, ?_⟩
    by_contra he
    have hlt : (u x).val < b x := lt_of_le_of_ne (Nat.le_of_lt_succ (u x).isLt) he
    exact (Finsupp.mem_support_iff.mp hx.1) (by
      change (a.val - base u) x = 0
      rw [Finsupp.tsub_apply, hc.2 x hlt, tsub_self])
private noncomputable def fromChoices [DecidableEq σ] (s : σ → Fin 5) (u : Cell b)
    (t : Grade) (ht : ∀ j, offset s u j ≤ t j) (v : Choices s u t) : cellSlice s u t := by
  let r : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun x => (v (s x)).val x)
  have hv (j : Fin 5) := Finset.mem_finsuppAntidiag.mp (v j).prop
  refine ⟨base u + r, (clip_eq_iff u _).mpr ⟨le_add_right le_rfl, ?_⟩, ?_⟩
  · intro x hx
    have hr : r x = 0 := zero_off (hv (s x)).2 (fun h => hx.ne (mem_free.mp h).2)
    simp [hr]
  · rw [map_add]
    ext j
    change offset s u j + Finsupp.weight (slotWeight s) r j = t j
    rw [weight_apply_slot]
    have hs : (∑ x ∈ Finset.univ.filter (fun x => s x = j), r x) =
        ∑ x ∈ free s u j, (v j).val x := by
      calc
        _ = ∑ x ∈ Finset.univ.filter (fun x => s x = j), (v j).val x := by
          apply Finset.sum_congr rfl
          intro x hx
          change (v (s x)).val x = (v j).val x
          rw [(Finset.mem_filter.mp hx).2]
        _ = _ := (Finset.sum_subset
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_free.mp hx).1⟩)
          (fun _ _ h => zero_off (hv j).2 h)).symm
    rw [hs, (hv j).1]
    exact Nat.add_sub_of_le (ht j)
private noncomputable def cellEquiv [DecidableEq σ] (s : σ → Fin 5) (u : Cell b)
    (t : Grade) (ht : ∀ j, offset s u j ≤ t j) : cellSlice s u t ≃ Choices s u t where
  toFun := toChoices s u t
  invFun := fromChoices s u t ht
  left_inv a := by
    apply Subtype.ext
    ext x
    change base u x + (toChoices s u t a (s x)).val x = a.val x
    change base u x + ((a.val - base u).filter fun y => s y = s x) x = a.val x
    rw [Finsupp.filter_apply, ite_eq_left (rfl : s x = s x), Finsupp.tsub_apply]
    exact Nat.add_sub_of_le ((clip_eq_iff u a.val).mp a.prop.1 |>.1 x)
  right_inv v := by
    funext j
    apply Subtype.ext
    ext x
    let r : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun y => (v (s y)).val y)
    change ((base u + r - base u).filter fun y => s y = j) x = (v j).val x
    rw [add_comm (base u) r, add_tsub_cancel_right, Finsupp.filter_apply]
    split
    · rename_i hx
      change (v (s x)).val x = (v j).val x
      rw [hx]
    · rename_i hx
      exact (zero_off (Finset.mem_finsuppAntidiag.mp (v j).prop).2
        (fun h => hx (mem_free.mp h).1)).symm
private theorem cellSlice_ncard (s : σ → Fin 5) (u : Cell b) (t : Grade)
    (ht : ∀ j, offset s u j ≤ t j) :
    (cellSlice s u t).ncard = ∏ j, (free s u j).card.multichoose (t j - offset s u j) := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (cellEquiv s u t ht),
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose]
noncomputable def cellForm (s : σ → Fin 5) (u : Cell b) : Form :=
  ∏ j : Fin 5, if (free s u j).card = 0 then 0
    else slotForm j ((free s u j).card - 1) (offset s u j)
theorem cellForm_top (s : σ → Fin 5) (u : Cell b) : TopNonnegative (cellForm s u) := by
  apply top_product
  intro j
  split
  · simp [TopNonnegative]
  · exact slotForm_top _ _ _
private theorem offset_le (s : σ → Fin 5) (u : Cell b) (j : Fin 5) :
    offset s u j ≤ b.degree := by
  rw [offset, weight_apply_slot, Finsupp.degree_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_ |>.trans ?_
  · exact fun _ _ _ => Nat.zero_le _
  · exact Finset.sum_le_sum fun x _ => Nat.le_of_lt_succ (u x).isLt
theorem cellForm_eval (s : σ → Fin 5) (u : Cell b) (t : Grade)
    (ht : ∀ j, b.degree < t j) :
    eval (fun j => (t j : ℚ)) (cellForm s u) = ((cellSlice s u t).ncard : ℚ) := by
  have ho (j : Fin 5) : offset s u j < t j := (offset_le s u j).trans_lt (ht j)
  rw [cellSlice_ncard s u t (fun j => (ho j).le), Nat.cast_prod, cellForm, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hk : (free s u j).card with
  | zero =>
    have hh : t j - offset s u j = (t j - offset s u j - 1) + 1 := by
      have := ho j
      omega
    rw [ite_eq_left rfl, map_zero, hh, Nat.multichoose_zero_succ, Nat.cast_zero]
  | succ d =>
    have hh := ho j
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, slotForm_eval _ _ _ _ (by omega),
      Nat.multichoose_eq]
    congr 1
    rw [show d.succ + (t j - offset s u j) - 1 = t j + d - offset s u j by omega]
    exact Nat.choose_symm_of_eq_add (by omega : t j + d - offset s u j =
      d + (t j - offset s u j))
end
end K1_13_6_2_4_1_1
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
