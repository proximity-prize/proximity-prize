-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart152
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option maxHeartbeats 800000
namespace K1_14_2_2_4_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
open scoped Classical
private abbrev Variables := Option (Option (Fin 2))
private abbrev Flat := MvPolynomial Variables FX
private def unflatten : Flat ≃+* Jet :=
  (MvPolynomial.optionEquivLeft FX (Option (Fin 2))).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.optionEquivLeft FX (Fin 2)).toRingEquiv)
private theorem unflatten_apply (q : Flat) :
    unflatten q =
      (MvPolynomial.optionEquivLeft FX (Option (Fin 2)) q).map
        (MvPolynomial.optionEquivLeft FX (Fin 2)).toRingHom := rfl
private theorem flatten_coeff (P : Jet) (j i : ℕ) (d : Fin 2 →₀ ℕ) :
    (unflatten.symm P).coeff ((d.optionElim i).optionElim j) =
      ((P.coeff j).coeff i).coeff d := by
  have h := congrArg (fun Q : Jet => ((Q.coeff j).coeff i).coeff d)
    (unflatten.apply_symm_apply P)
  rw [unflatten_apply, coeff_map] at h
  change (((MvPolynomial.optionEquivLeft FX (Fin 2)
    ((MvPolynomial.optionEquivLeft FX (Option (Fin 2)) (unflatten.symm P)).coeff j)).coeff i).coeff d)
    = _ at h
  rw [MvPolynomial.optionEquivLeft_coeff_coeff, MvPolynomial.optionEquivLeft_coeff_coeff] at h
  exact h
private def ambientIndex : Fin 4 ≃ Variables :=
  finSuccEquivLast.trans (Equiv.optionCongr finSuccEquivLast)
def ambientToJet : Ambient ≃+* Jet :=
  (MvPolynomial.renameEquiv FX ambientIndex).toRingEquiv.trans unflatten
theorem toJet_equiv : toJet = ambientToJet.symm.toRingHom := by
  have h : toJet.comp ambientToJet.toRingHom = RingHom.id Ambient := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change toJet (unflatten (MvPolynomial.rename ambientIndex (MvPolynomial.C a))) = _
      simp [unflatten_apply, toJet, toRoot, rootIncl, rootSeeds]
    · intro k
      change toJet (unflatten (MvPolynomial.rename ambientIndex (MvPolynomial.X k))) = _
      have hseed (i : Fin 2) : ambientIndex i.castSucc.castSucc = some (some i) := by
        unfold ambientIndex
        rw [Equiv.trans_apply, finSuccEquivLast_castSucc]
        change some (finSuccEquivLast i.castSucc) = _
        rw [finSuccEquivLast_castSucc]
      have h0 : ambientIndex 0 = some (some 0) := hseed 0
      have h1 : ambientIndex 1 = some (some 1) := hseed 1
      have h2 : ambientIndex 2 = some none := by
        change ambientIndex (Fin.last 2).castSucc = _
        unfold ambientIndex
        rw [Equiv.trans_apply, finSuccEquivLast_castSucc]
        change some (finSuccEquivLast (Fin.last 2)) = _
        rw [finSuccEquivLast_last]
      have h3 : ambientIndex 3 = none := by
        change ambientIndex (Fin.last 3) = _
        unfold ambientIndex
        rw [Equiv.trans_apply, finSuccEquivLast_last]
        rfl
      fin_cases k <;>
        simp [unflatten_apply, h0, h1, h2, h3, toJet, toRoot, rootIncl, rootSeeds]
  apply RingHom.ext
  intro P
  have hp := DFunLike.congr_fun h (ambientToJet.symm P)
  change toJet (ambientToJet (ambientToJet.symm P)) = ambientToJet.symm P at hp
  rwa [RingEquiv.apply_symm_apply] at hp
private def jetWeight : Variables → ℕ := fun o => o.elim 1 (fun a => a.elim 1 fun _ => 0)
private def seedWeight : Variables → ℕ := fun o => o.elim 0 (fun a => a.elim 0 fun _ => 1)
private theorem jetWeight_apply (j i : ℕ) (d : Fin 2 →₀ ℕ) :
    ((d.optionElim i).optionElim j).weight jetWeight = i + j := by
  unfold jetWeight
  rw [Finsupp.weight_optionElim, Finsupp.weight_elim_one_zero,
    Finsupp.optionElim_apply_none, one_mul, Nat.add_comm]
private theorem seedWeight_apply (j i : ℕ) (d : Fin 2 →₀ ℕ) :
    ((d.optionElim i).optionElim j).weight seedWeight = d.degree := by
  unfold seedWeight
  rw [Finsupp.weight_optionElim, Finsupp.weight_optionElim,
    zero_mul, zero_add, zero_mul, zero_add, ← Finsupp.degree_eq_weight_one]
private def rowDegree (weight : Variables → ℕ) (P : Jet) : ℕ :=
  (unflatten.symm P).weightedTotalDegree weight
private theorem rowDegree_mul (weight : Variables → ℕ) {P Q : Jet}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    rowDegree weight (P * Q) = rowDegree weight P + rowDegree weight Q := by
  unfold rowDegree
  rw [map_mul, MvPolynomial.weightedTotalDegree_mul]
  · simpa using hP
  · simpa using hQ
private theorem rowDegree_le_iff (weight : Variables → ℕ) (P : Jet) (n : ℕ) :
    rowDegree weight P ≤ n ↔
      ∀ j i (d : Fin 2 →₀ ℕ), ((P.coeff j).coeff i).coeff d ≠ 0 →
        ((d.optionElim i).optionElim j).weight weight ≤ n := by
  rw [rowDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  constructor
  · intro h j i d hd
    apply h
    exact MvPolynomial.mem_support_iff.mpr (by rwa [flatten_coeff])
  · intro h e he
    have heq : (e.some.some.optionElim (e.some none)).optionElim (e none) = e := by
      rw [Finsupp.optionElim_some, Finsupp.optionElim_some]
    rw [← heq]
    exact h _ _ _ (by rw [← flatten_coeff, heq]; exact MvPolynomial.mem_support_iff.mp he)
private theorem jetDegree_le_iff (P : Jet) (b : ℕ) :
    rowDegree jetWeight P ≤ b ↔
      ∀ j i, (P.coeff j).coeff i ≠ 0 → i + j ≤ b := by
  rw [rowDegree_le_iff]
  simp only [jetWeight_apply]
  constructor
  · intro h j i hji
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun hz => hji (MvPolynomial.support_eq_empty.mp hz))
    exact h j i d (MvPolynomial.mem_support_iff.mp hd)
  · intro h j i d hd
    exact h j i (fun hz => hd (by simp [hz]))
private theorem seedDegree_le_iff (P : Jet) (u : ℕ) :
    rowDegree seedWeight P ≤ u ↔ ∀ j i, ((P.coeff j).coeff i).totalDegree ≤ u := by
  rw [rowDegree_le_iff]
  simp only [seedWeight_apply, MvPolynomial.totalDegree, Finset.sup_le_iff,
    MvPolynomial.mem_support_iff]
  exact ⟨fun h j i d hd => h j i d hd, fun h j i d hd => h j i d hd⟩
private theorem ordinary_degrees {H : Equation} (hH : H ≠ 0) :
    H.natDegree ≤ rowDegree jetWeight (C H) ∧
      seedDegree H ≤ rowDegree seedWeight (C H) := by
  constructor
  · have htop : H.coeff H.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hH
    simpa using (jetDegree_le_iff _ _).mp le_rfl 0 H.natDegree (by simpa using htop)
  · apply Finset.sup_le
    intro i _
    simpa using (seedDegree_le_iff (C H) _).mp le_rfl 0 i
theorem factor_caps {P D T : Jet} {H : Equation} {s : Shape}
    (hP : P ≠ 0) (hH : H ≠ 0) (hcap : RowCaps P s)
    (hf : P = D * (C H * T)) :
    seedDegree H ≤ s.U ∧ H.natDegree ≤ s.B ∧
      RowCaps T (residualShape s (seedDegree H) H.natDegree) := by
  have hprod : D * (C H * T) ≠ 0 := by rw [← hf]; exact hP
  have hD := left_ne_zero_of_mul hprod
  have hCT := right_ne_zero_of_mul hprod
  have hC := left_ne_zero_of_mul hCT
  have hT := right_ne_zero_of_mul hCT
  have hB : rowDegree jetWeight P ≤ s.B :=
    (jetDegree_le_iff _ _).mpr fun j i h => (hcap j i h).1
  have hU : rowDegree seedWeight P ≤ s.U := (seedDegree_le_iff _ _).mpr fun j i => by
    by_cases h : (P.coeff j).coeff i = 0
    · simp [h]
    · exact (hcap j i h).2.2
  have hJ : P.natDegree ≤ s.J := by
    have hp : P.coeff P.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hP
    obtain ⟨i, hi⟩ := support_nonempty.mpr hp
    exact (hcap _ i (mem_support_iff.mp hi)).2.1
  rw [hf, rowDegree_mul _ hD hCT, rowDegree_mul _ hC hT] at hB hU
  rw [hf, natDegree_mul hD hCT, natDegree_mul hC hT] at hJ
  obtain ⟨hOrd, hSeed⟩ := ordinary_degrees hH
  refine ⟨by omega, by omega, ?_⟩
  have hbT : rowDegree jetWeight T ≤ s.B - H.natDegree := by omega
  have huT : rowDegree seedWeight T ≤ s.U - seedDegree H := by omega
  intro j i hij
  have hb := (jetDegree_le_iff T _).mp hbT j i hij
  have hu := (seedDegree_le_iff T _).mp huT j i
  have hjT := le_natDegree_of_ne_zero (show T.coeff j ≠ 0 from fun hz => hij (by simp [hz]))
  exact ⟨hb, Nat.le_min.mpr ⟨by omega, by omega⟩, hu⟩
theorem natDegree_zero_of_factors (D : Jet)
    (h : ∀ G : Jet, Irreducible G → G ∣ D → G.natDegree = 0) : D.natDegree = 0 := by
  induction D using WfDvdMonoid.induction_on_irreducible with
  | zero => exact natDegree_zero
  | unit D hD => exact natDegree_eq_zero_of_isUnit hD
  | mul Q G hQ hG ih =>
    rw [natDegree_mul hG.ne_zero hQ, h G hG (dvd_mul_right _ _),
      ih (fun F hF hd => h F hF (dvd_mul_of_dvd_right hd G)), zero_add]
theorem dvd_of_dvd_residual {P F : Jet} {s : Shape} (A : FixedPart P s)
    (h : F ∣ A.residual) : F ∣ P :=
  calc
    F ∣ fixedIncl A.equation * A.residual :=
      dvd_mul_of_dvd_right (α := Jet) h (fixedIncl A.equation)
    _ = P := A.factorization.symm
end
end K1_14_2_2_4_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace K1_14_2_2_7_3_3_1
noncomputable section
open K1_13_6_3_5_3 (CurveField CurvePlace poleOrder)
open K1_13_6_3_5_3_3 (finite_of_transcendental poleOrder_eq_zero_iff)
open K1_14_2_2_7_3_3 (PoleProfile)
open K1_14_3R_3_1 (functionDegree jetPencilDegree pencilAlgebra toFunction)
open K1_14_3R_3_1_3 (GaussAt PlaceResidue exists_gauss_extension inverseChart pencilAlgebra_polynomial placeWeight weightedPoleDegree)
open scoped BigOperators Polynomial WithZero
def c1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (x : F),
    Transcendental k x → Module.Finite (IntermediateField.adjoin k {x}) F →
      Module.Finite (Polynomial k) (inverseChart (k := k) x)
def c2 : Prop := K1_14_3R_3_1_3.c2
def c3 : Prop := K1_14_3R_3_1_3.c4
def c4 : Prop := K1_14_3R_3_1_3.c5
section Poles
variable {k F : Type} [Field k] [Field F] [Algebra k F]
private theorem pole_value_mono : Monotone (fun a : ℤᵐ⁰ => (WithZero.log a).toNat) := by
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  · exact Int.toNat_le_toNat ((WithZero.log_le_log ha
      (ne_of_gt ((WithZero.pos_iff_ne_zero.mpr ha).trans_le hab))).mpr hab)
private theorem pole_add (p : CurvePlace k F) (a b : F) :
    poleOrder p.value (a + b) ≤ max (poleOrder p.value a) (poleOrder p.value b) :=
  (pole_value_mono (p.value.map_add a b)).trans pole_value_mono.map_max.le
private theorem pole_mul (p : CurvePlace k F) (a b : F) :
    poleOrder p.value (a * b) ≤ poleOrder p.value a + poleOrder p.value b := by
  unfold poleOrder
  obtain rfl | ha := eq_or_ne a 0
  · simp
  obtain rfl | hb := eq_or_ne b 0
  · simp
  rw [map_mul, WithZero.log_mul (by simpa using ha) (by simpa using hb)]
  omega
private theorem pole_scalar (p : CurvePlace k F) (a : k) :
    poleOrder p.value (algebraMap k F a) = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [poleOrder]
  · simp [poleOrder, p.on_constants a ha]
private theorem pole_of_algebraic (p : CurvePlace k F) {x : F} (hx : IsAlgebraic k x) :
    poleOrder p.value x = 0 := by
  let : p.value.IsTrivialOn k := ⟨p.on_constants⟩
  obtain rfl | hx0 := eq_or_ne x 0
  · simp [poleOrder]
  · have hv : p.value x = 1 := by
      by_contra h
      exact (Valuation.transcendental_of_ne_one k x hx0 h) hx
    simp [poleOrder, hv]
private theorem poles_and_degree (h1 : c1) (h2 : c2) (hF : CurveField k F) (x : F) :
    (fun p : CurvePlace k F => poleOrder p.value x).HasFiniteSupport ∧
      (∀ p : CurvePlace k F, poleOrder p.value x ≠ 0 →
        FiniteDimensional k (PlaceResidue p)) ∧
      weightedPoleDegree (k := k) x = functionDegree k x := by
  by_cases hx : IsAlgebraic k x
  · have hp : ∀ p : CurvePlace k F, poleOrder p.value x = 0 :=
      fun p => pole_of_algebraic p hx
    refine ⟨?_, fun p h => (h (hp p)).elim, ?_⟩
    · simp [Function.HasFiniteSupport, Function.support, hp]
    · simp [weightedPoleDegree, functionDegree, hx, hp]
  · have hfinite := finite_of_transcendental hF hx
    exact h2 k F x hx hfinite (h1 k F x hx hfinite)
private theorem residue_finite (h1 : c1) (h2 : c2) (hF : CurveField k F) (p : CurvePlace k F) :
    FiniteDimensional k (PlaceResidue p) := by
  obtain ⟨a, ha⟩ := p.normalized (WithZero.exp 1)
  have h : poleOrder p.value a ≠ 0 := by simp [poleOrder, ha]
  exact (poles_and_degree h1 h2 hF a).2.1 p h
end Poles
section Pencil
variable {k F : Type} [Field k] [Field F] [Algebra k F]
local instance : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k (F := F)
private theorem gauss_constants {p : CurvePlace k F} {q : CurvePlace (RatFunc k) (RatFunc F)}
    (h : GaussAt p q) (x : F) : q.value (RatFunc.C x) = p.value x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · simpa [Polynomial.support_C hx] using h (Polynomial.C x)
private theorem place_ext {p q : CurvePlace k F} (h : p.value = q.value) : p = q := by
  cases p
  cases q
  cases h
  rfl
private theorem gauss_unique {p : CurvePlace k F} {q r : CurvePlace (RatFunc k) (RatFunc F)}
    (hq : GaussAt p q) (hr : GaussAt p r) : q = r := by
  apply place_ext
  apply Valuation.ext
  intro a
  induction a using RatFunc.induction_on with
  | _ P Q hQ => rw [q.value.map_div, r.value.map_div, hq P, hq Q, hr P, hr Q]
private def pencil (x y : F) : RatFunc F := RatFunc.C x + RatFunc.X * RatFunc.C y
private theorem gauss_pencil {p : CurvePlace k F} {q : CurvePlace (RatFunc k) (RatFunc F)}
    (h : GaussAt p q) (x y : F) :
    poleOrder q.value (pencil x y) = max (poleOrder p.value x) (poleOrder p.value y) := by
  let P : (Polynomial F) := Polynomial.C x + Polynomial.X * Polynomial.C y
  have hP : algebraMap (Polynomial F) (RatFunc F) P = pencil x y := by
    simp only [P, pencil, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hc0 : P.coeff 0 = x := by simp [P]
  have hc1 : P.coeff 1 = y := by simp [P]
  have hrest (i : ℕ) (hi : 2 ≤ i) : P.coeff i = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp [P, add_comm]
  have hmax : P.support.sup (fun i => p.value (P.coeff i)) = max (p.value x) (p.value y) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases h0 : i = 0
      · simp [h0, hc0]
      by_cases h1 : i = 1
      · simp [h1, hc1]
      · simp [hrest i (by omega)]
    · have hcoeff (i : ℕ) : p.value (P.coeff i) ≤ P.support.sup (fun j => p.value (P.coeff j)) := by
        by_cases hi : P.coeff i = 0
        · simp [hi]
        · exact Finset.le_sup (f := fun j => p.value (P.coeff j))
            (Polynomial.mem_support_iff.mpr hi)
      exact max_le (hc0 ▸ hcoeff 0) (hc1 ▸ hcoeff 1)
  unfold poleOrder
  rw [← hP, h P, hmax, pole_value_mono.map_max]
private theorem pencil_pole_degree (h1 : c1) (h2 : c2) (h3 : c3) (h4 : c4)
    (hF : CurveField k F) (x y : F) :
    (∑ᶠ p : CurvePlace k F, placeWeight p * max (poleOrder p.value x) (poleOrder p.value y)) =
      jetPencilDegree k x y := by
  classical
  let lift (p : CurvePlace k F) := (exists_gauss_extension p).choose
  have hlift (p : CurvePlace k F) : GaussAt p (lift p) := (exists_gauss_extension p).choose_spec
  have hinj : Function.Injective lift := by
    intro p r he
    apply place_ext
    apply Valuation.ext
    intro a
    rw [← gauss_constants (hlift p), ← gauss_constants (hlift r), he]
  let g (q : CurvePlace (RatFunc k) (RatFunc F)) := placeWeight q * poleOrder q.value (pencil x y)
  have hsupp : Function.support g ⊆ Set.range lift := by
    intro q hq
    rcases h4 k F (residue_finite h1 h2 hF) q with htriv | ⟨p, hp⟩
    · have halg : algebraMap (RatFunc k) (RatFunc F) RatFunc.X = RatFunc.X := by
        simpa only [Polynomial.map_X, RatFunc.algebraMap_X] using
          (pencilAlgebra_polynomial (k := k) (F := F) Polynomial.X)
      have hX : q.value (RatFunc.X : RatFunc F) = 1 := by
        rw [← halg]
        exact q.on_constants _ RatFunc.X_ne_zero
      have hle : q.value (pencil x y) ≤ 1 := by
        unfold pencil
        apply (q.value.map_add _ _).trans
        rw [map_mul, hX, one_mul]
        exact max_le (htriv x) (htriv y)
      exact (hq (by simp [g, (poleOrder_eq_zero_iff _ _).2 hle])).elim
    · exact ⟨p, gauss_unique (hlift p) hp⟩
  have hsum : (∑ᶠ q, g q) = ∑ᶠ q ∈ Set.range lift, g q := by
    rw [← finsum_mem_support g]
    apply finsum_mem_inter_support_eq'
    intro q hq
    simp [hq, hsupp hq]
  calc
    _ = ∑ᶠ p, g (lift p) := by
      apply finsum_congr
      intro p
      simp only [g, gauss_pencil (hlift p), h3 k F p (residue_finite h1 h2 hF p) _ (hlift p)]
    _ = ∑ᶠ q ∈ Set.range lift, g q := (finsum_mem_range hinj).symm
    _ = weightedPoleDegree (k := RatFunc k) (pencil x y) := hsum.symm
    _ = jetPencilDegree k x y := (poles_and_degree h1 h2 (pencil_curve_field hF) _).2.2
end Pencil
theorem of_children (h1 : c1) (h2 : c2) (h3 : c3) (h4 : c4) : K1_14_2_2_7_3_3.c1 := by
  classical
  intro k A _ _ _ _ hft hdim x y
  let F := FractionRing A
  have hF : CurveField k F := affine_curve_field hdim
  let order (p : CurvePlace k F) (a : A) := poleOrder p.value (toFunction a)
  have hdegree (a : A) := poles_and_degree h1 h2 hF (toFunction a)
  obtain ⟨T, hT⟩ := hft.out
  let E : Set (CurvePlace k F) := ⋃ a : ↥T, Function.support (fun p => order p a.1)
  have hE : E.Finite := Set.finite_iUnion fun a : ↥T => (hdegree a.1).1
  let S := hE.toFinset
  have hz (p : CurvePlace k F) (hp : p ∉ S) (a : A) : order p a = 0 := by
    have ha : a ∈ Algebra.adjoin k (↑T : Set A) := by rw [hT]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem b hb =>
      by_contra hne
      apply hp
      exact hE.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hne⟩)
    | algebraMap c =>
      simpa [order, toFunction, IsScalarTower.algebraMap_apply k A F] using
        pole_scalar (F := F) p c
    | add a b _ _ ha hb =>
      exact Nat.eq_zero_of_le_zero (by simpa [order, toFunction, ha, hb] using
        (pole_add p (toFunction a) (toFunction b)).trans (show
          max (order p a) (order p b) ≤ 0 by simp [ha, hb]))
    | mul a b _ _ ha hb =>
      exact Nat.eq_zero_of_le_zero (by simpa [order, toFunction, ha, hb] using
        (pole_mul p (toFunction a) (toFunction b)).trans (show
          order p a + order p b ≤ 0 by simp [ha, hb]))
  let e := S.equivFin.symm
  have hsum (g : CurvePlace k F → ℕ) (hg : ∀ p ∉ S, g p = 0) :
      (∑ i, g (e i)) = ∑ᶠ p, g p := by
    rw [e.sum_comp (fun p : S => g p), Finset.sum_coe_sort]
    exact (finsum_eq_finsetSum_of_support_subset _ (fun p hp => by
      by_contra h
      exact hp (hg p h))).symm
  refine ⟨{
    places := S.card
    order := fun i => order (e i)
    weight := fun i => placeWeight (e i : CurvePlace k F)
    scalar := fun i c => by
      simpa [order, toFunction, IsScalarTower.algebraMap_apply k A F] using
        pole_scalar (F := F) (e i) c
    add := fun i a b => by simpa [order, toFunction] using pole_add (e i : CurvePlace k F) (toFunction a) (toFunction b)
    mul := fun i a b => by simpa [order, toFunction] using pole_mul (e i : CurvePlace k F) (toFunction a) (toFunction b)
    degree_eq := fun a => (hsum (fun p => placeWeight p * order p a)
      (fun p hp => by simp [hz p hp a])).trans (hdegree a).2.2
    pencil_eq := ?_ }⟩
  exact (hsum (fun p => placeWeight p * max (order p x) (order p y))
    (fun p hp => by simp [hz p hp x, hz p hp y])).trans
      (pencil_pole_degree h1 h2 h3 h4 hF _ _)
end
end K1_14_2_2_7_3_3_1
end
section
set_option autoImplicit false
namespace K1_14_2_2_7_3_3_1_1
open K1_14_3R_3_1_3 (chartAlgebra)
open K1_14_3R_3_1_3_1 (adjoin_inv finite_normalization fraction_chart fractionChartAlgebra polynomial_frobenius_lattices)
open scoped Polynomial
theorem proof : K1_14_2_2_7_3_3_1.c1 := by
  intro k F _ _ _ x hx hfinite
  have hxi : Transcendental k x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.mp h)
  let K := IntermediateField.adjoin k ({x⁻¹} : Set F)
  let : Algebra (Polynomial k) F := chartAlgebra x⁻¹
  let : Algebra (Polynomial k) K := fractionChartAlgebra x⁻¹ hxi
  have : IsFractionRing (Polynomial k) K := (fraction_chart hxi).1
  have : IsScalarTower (Polynomial k) K F := (fraction_chart hxi).2
  have : Module.Finite K F := by
    change Module.Finite (IntermediateField.adjoin k ({x⁻¹} : Set F)) F
    rwa [adjoin_inv]
  exact finite_normalization (Polynomial k) K F (polynomial_frobenius_lattices k)
end K1_14_2_2_7_3_3_1_1
end
section
namespace K1_14_2_2_7_3_3_1_3
theorem proof : K1_14_2_2_7_3_3_1.c3 :=
  K1_14_3R_3_1_3_4.proof
end K1_14_2_2_7_3_3_1_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace K1_14_3R_3_1_3_2
noncomputable section
open K1_13_6_3_5_3 (CurvePlace poleOrder)
open K1_14_3R_3_1 (functionDegree)
open K1_14_3R_3_1_3 (PlaceResidue chartAlgebra placeConstants placeWeight weightedPoleDegree)
open scoped BigOperators Polynomial
section Residues
variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [IsScalarTower k (Polynomial k) F]
variable [IsDedekindDomain (Normalization k F)] [IsFractionRing (Normalization k F) F]
variable [Algebra k (Normalization k F)] [IsScalarTower k (Polynomial k) (Normalization k F)]
private def primeResidueEquiv (x : F) (hx : x ≠ 0) (hu : coordinate k F = x⁻¹)
    (P : OriginPrimes k F) [P.val.IsPrime] :
    P.val.ResidueField ≃ₐ[k] PlaceResidue (primePole x hx hu P).val := by
  let B := Normalization k F
  let p := (primePole x hx hu P).val
  let Q := primeAtOrigin (hu.symm ▸ inv_ne_zero hx) P
  let T := Q.valuationSubringAtPrime F
  have : IsLocalization P.val.primeCompl T := by
    change IsLocalization Q.asIdeal.primeCompl (Q.valuationSubringAtPrime F)
    infer_instance
  let loc : Localization.AtPrime P.val ≃ₐ[B] T :=
    IsLocalization.algEquiv P.val.primeCompl _ _
  have hT : T.toSubring = p.value.valuationSubring.toSubring :=
    congrArg ValuationSubring.toSubring (Q.valuationSubringAtPrime_eq_valuationSubring (K := F))
  let e : Localization.AtPrime P.val ≃+* p.value.valuationSubring :=
    loc.toRingEquiv.trans (RingEquiv.subringCongr hT)
  refine { IsLocalRing.ResidueField.mapEquiv e with commutes' := fun a => ?_ }
  change IsLocalRing.ResidueField.mapEquiv e
      (IsLocalRing.residue _ (algebraMap k (Localization.AtPrime P.val) a)) =
    IsLocalRing.residue _ (placeConstants p a)
  rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
  congr 1
  apply Subtype.ext
  rw [IsScalarTower.algebraMap_apply k B (Localization.AtPrime P.val)]
  change (RingEquiv.subringCongr hT (loc (algebraMap B _ (algebraMap k B a)))).val = _
  rw [RingEquiv.coe_subringCongr_apply, loc.commutes]
  change algebraMap B F (algebraMap k B a) = algebraMap k F a
  rw [IsScalarTower.algebraMap_apply k (Polynomial k) B, ← IsScalarTower.algebraMap_apply (Polynomial k) B F,
    ← IsScalarTower.algebraMap_apply k (Polynomial k) F]
private theorem primePole_residue [Module.Finite (Polynomial k) (Normalization k F)]
    (x : F) (hx : x ≠ 0) (hu : coordinate k F = x⁻¹) (P : OriginPrimes k F) :
    FiniteDimensional k (PlaceResidue (primePole x hx hu P).val) ∧
      placeWeight (primePole x hx hu P).val = P.val.inertiaDeg (Polynomial k) := by
  let B := Normalization k F
  let p := origin k
  let Q := P.val
  let R := (Polynomial k) ⧸ p
  let S := B ⧸ Q
  have : Q.IsPrime := P.property.1
  have : Q.LiesOver p := P.property.2
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  let : Field R := Ideal.Quotient.field p
  let : Field S := Ideal.Quotient.field Q
  let e : S ≃ₐ[k] PlaceResidue (primePole x hx hu P).val :=
    (AlgEquiv.ofBijective (IsScalarTower.toAlgHom k S Q.ResidueField)
      Q.bijective_algebraMap_quotient_residueField).trans (primeResidueEquiv x hx hu P)
  have : Module.Finite k R := Module.Finite.of_surjective
    (originQuotient (k := k)).symm.toLinearMap (originQuotient (k := k)).symm.surjective
  have : Module.Finite (Polynomial k) S := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom (Polynomial k) B S).toLinearMap (Ideal.Quotient.mk_surjective (I := Q))
  have : Module.Finite R S := Module.Finite.of_restrictScalars_finite (Polynomial k) R S
  have : Module.Finite k S := Module.Finite.trans R S
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
  have hrank : Module.finrank k R = 1 :=
    (originQuotient (k := k)).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  rw [placeWeight, ← e.toLinearEquiv.finrank_eq, Ideal.inertiaDeg_eq_of_isMaximal p Q,
    ← Module.finrank_mul_finrank k R S, hrank, one_mul]
end Residues
theorem proof : K1_14_3R_3_1_3.c2 := by
  classical
  intro k F _ _ _ x hx hfield hnorm
  let : Algebra (Polynomial k) F := chartAlgebra (k := k) x⁻¹
  have : IsScalarTower k (Polynomial k) F := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap k F a = Polynomial.aeval x⁻¹ (Polynomial.C a)
    rw [Polynomial.aeval_C]
  have hu : coordinate k F = x⁻¹ := Polynomial.aeval_X _
  have htr : Transcendental k (coordinate k F) := by
    rw [hu]
    exact fun hi => hx (IsAlgebraic.inv_iff.mp hi)
  have : FiniteDimensional (chartField (k := k) (coordinate k F)) F := by
    rw [hu, chartField_inv]
    exact hfield
  let B := Normalization k F
  have : Module.Finite (Polynomial k) B := hnorm
  have : IsDedekindDomain B := normalization_dedekind htr
  have : IsFractionRing B F := normalization_fraction htr
  let : Algebra k B := Algebra.compHom B (algebraMap k (Polynomial k))
  have : IsScalarTower k (Polynomial k) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.IsTorsionFree (Polynomial k) B := normalization_torsionFree htr
  have : Module.Free (Polynomial k) B := inferInstance
  let e := Equiv.ofBijective (primePole x hx.ne_zero hu) (primePole_bijective x hx.ne_zero hu)
  have hres (P : OriginPrimes k F) :=
    primePole_residue x hx.ne_zero hu P
  have : Fintype (PolePlaces k F x) := Fintype.ofEquiv (OriginPrimes k F) e
  let f := fun v : CurvePlace k F => placeWeight v * poleOrder v.value x
  have hf : Finite (Function.support (fun v : CurvePlace k F => poleOrder v.value x)) := by
    change Finite (PolePlaces k F x)
    infer_instance
  refine ⟨Set.finite_coe_iff.mp hf, ?_, ?_⟩
  · intro v hv
    obtain ⟨P, hP⟩ := e.surjective ⟨v, hv⟩
    have hv' : (primePole x hx.ne_zero hu P).val = v := congrArg Subtype.val hP
    rw [← hv']
    exact (hres P).1
  change finsum f = functionDegree k x
  calc
    finsum f = ∑ᶠ v : PolePlaces k F x, f v.val := by
      rw [finsum_subtype_eq_finsum_cond, ← finsum_mem_univ f]
      exact finsum_mem_inter_support_eq' f Set.univ {v | poleOrder v.value x ≠ 0}
        fun v hv => iff_of_true (Set.mem_univ _) (fun h => hv (by simp [f, h]))
    _ = ∑ᶠ P : OriginPrimes k F, P.val.ramificationIdx (Polynomial k) * P.val.inertiaDeg (Polynomial k) := by
      symm
      apply finsum_eq_of_bijective e e.bijective
      intro P
      change _ = placeWeight (primePole x hx.ne_zero hu P).val *
        poleOrder (primePole x hx.ne_zero hu P).val.value x
      rw [(hres P).2, primePole_order, mul_comm]
    _ = Module.finrank (Polynomial k) B := by
      rw [finsum_eq_sum_of_fintype, Ideal.sum_ramification_inertia_eq_finrank]
    _ = functionDegree k x := by
      rw [normalization_rank htr, hu, chartField_inv, functionDegree, ite_eq_right hx]
end
end K1_14_3R_3_1_3_2
end
end
