import ProximityPrize.SubmissionLower.Order2BankCore
import ProximityPrize.SubmissionLower.Solve09Rank
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.Fast050

/-! Second-order pole tests and the upper contact bound at (60,82,23).
The adjacent chart already has a balanced deformation. Its underlying
regular deformation suffices for the specialization of the pole tests. -/

set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2.Seal83
noncomputable section
open K1_14 (L)
/-- Contact subspace at a single node `(x, rL)` of order `m`. -/
def singleContact2 (x rL : L) (m : ℕ) : Submodule L Source2 where
  carrier := {P | ∀ e a u, a + 3 * e 0 < m → coeffAt2 (atPhysical2 x rL P) e a u = 0}
  zero_mem' := fun e a u _ => by simp [coeffAt2]
  add_mem' := fun hP hQ e a u hlt => by
    rw [map_add, coeffAt2_add, hP e a u hlt, hQ e a u hlt, add_zero]
  smul_mem' := fun c _ hP e a u hlt => by
    rw [map_smul, coeffAt2_smul, hP e a u hlt, mul_zero]
end
end Koala6971.Order2.Seal83

namespace Koala6971.Order2.Seal83

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

/-! ### 1. Generalized Order-2 Source, Forward Map, and Pole-Cancellation Predicate -/

/-- Functorial coefficient map on `JetPolys2`. -/
def jetMap2 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    JetPolys2 R →+* JetPolys2 S :=
  MvPolynomial.map (Polynomial.mapRingHom f)

/-- Functorial scalar map on `TrueSource2`. -/
def mapSource2 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    TrueSource2 R →+* TrueSource2 S :=
  jetMap2 (MvPolynomial.map f)

/-- Coefficient readout on `TrueSource2 R`. -/
def sourceCoeff2 {R : Type} [CommSemiring R] (P : TrueSource2 R)
    (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Exponent) : R :=
  ((P.coeff e).coeff a).coeff u

/-- Support shape predicate on `TrueSource2 R`. -/
def Shaped2 {R : Type} [CommSemiring R] (B J U : ℕ) (P : TrueSource2 R) : Prop :=
  ∀ e a u, sourceCoeff2 P e a u ≠ 0 →
    grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ seedWeight u ≤ U

private theorem shaped2_map {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {B J U : ℕ} {P : TrueSource2 R} (h : Shaped2 B J U P) :
    Shaped2 B J U (mapSource2 f P) := by
  intro e a u hne
  apply h e a u
  intro hz
  apply hne
  simpa [sourceCoeff2, mapSource2, jetMap2, MvPolynomial.coeff_map, Polynomial.coeff_map] using
    (congrArg f hz).trans (map_zero f)

private theorem shaped2_combination {F ι : Type} [Field F] [Fintype ι]
    {B J U : ℕ} {P : ι → TrueSource2 F} (hP : ∀ k, Shaped2 B J U (P k)) (v : ι → F) :
    Shaped2 B J U (Fintype.linearCombination F P v) := by
  intro e a u hne
  by_contra hbad
  apply hne
  rw [Fintype.linearCombination_apply]
  change ((((∑ k, v k • P k).coeff e).coeff a).coeff u) = 0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro k _
  have hz : sourceCoeff2 (P k) e a u = 0 := by
    by_contra hc
    exact hbad (hP k e a u hc)
  change v k * sourceCoeff2 (P k) e a u = 0
  rw [hz, mul_zero]

private theorem contacted2_shaped2 {h m B J U W : ℕ} {word : I → L}
    {P : Source2} (hP : P ∈ contacted2 h word m B J U W) :
    Shaped2 B J U P := by
  intro e a u hne
  have he : trueEligible2 h B J U W e a u := by
    by_contra hnot
    exact hne (hP.1 e a u hnot)
  exact ⟨he.1, he.2.1, he.2.2.1⟩

/-- Generalized order-2 CRT forward map over any field `F`. -/
def forward2Gen {F : Type} [Field F] (H : Polynomial F) (lift : Polynomial (SeedFrac F)) :
    TrueSource2 F →ₐ[F] JetPolys2 (SeedFrac F) :=
  let h : Polynomial (SeedFrac F) := H.map (algebraMap F (SeedFrac F))
  { toRingHom := MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
      (fun j : Fin 3 =>
        ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C lift,
          MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0 +
            MvPolynomial.C lift.derivative,
          MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)] j)
    commutes' := fun c => by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (Polynomial.C (MvPolynomial.C c))) = _
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      change MvPolynomial.C (Polynomial.C (algebraMap (Seed F) (SeedFrac F) (MvPolynomial.C c))) =
        MvPolynomial.C (Polynomial.C (algebraMap F (SeedFrac F) c))
      rw [IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq] }

private theorem forward2Gen_eq_eval₂ {F : Type} [Field F]
    (H : Polynomial F) (lift : Polynomial (SeedFrac F)) :
    (forward2Gen H lift).toRingHom =
      MvPolynomial.eval₂Hom
        (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
        (fun j : Fin 3 =>
          let h := H.map (algebraMap F (SeedFrac F))
          ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C lift,
            MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0 +
              MvPolynomial.C lift.derivative,
            MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)] j) :=
  rfl

private theorem forward2Gen_eq_forward2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (P : Source2) :
    forward2Gen (poleProduct D) (crtPolynomial Crt) P = forward2 Crt P := by
  change (forward2Gen (poleProduct D) (crtPolynomial Crt)).toRingHom P = (forward2 Crt).toRingHom P
  congr 1
  rw [forward2Gen_eq_eval₂]
  apply MvPolynomial.ringHom_ext
  · intro p
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, forward2, forward2Raw, AlgHom.coe_comp, Function.comp_apply,
      MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, AlgHom.coe_restrictScalars',
      MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
      K1_14_1.genericCoefficients]
    rfl
  · intro j
    fin_cases j <;> simp [forward2, forward2Raw, rawBlock]

/-- Generalized pole-divisibility condition over any field `F`. -/
def PoleTest2 (B J : ℕ) {F : Type} [Field F]
    (H : Polynomial F) (lift : Polynomial (SeedFrac F)) (P : TrueSource2 F) : Prop :=
  (MvPolynomial.C ((H.map (algebraMap F (SeedFrac F))) ^ (B + J)) : JetPolys2 (SeedFrac F)) ∣
    forward2Gen H lift P

private theorem poleTest2_iff_mem_poleSpace2 {h B J : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (P : Source2) :
    PoleTest2 B J (poleProduct D) (crtPolynomial Crt) P ↔ P ∈ poleSpace2 Crt B J := by
  unfold PoleTest2 poleSpace2
  rw [forward2Gen_eq_forward2]
  rfl

/-- Local-to-global pole divisibility for `SimplePoles`. -/
private theorem poleTest2_of_local (B J : ℕ) {F : Type} [Field F] {h : ℕ}
    {H : Polynomial F} {lift : Polynomial (SeedFrac F)} (G : SimplePoles h H lift)
    (P : TrueSource2 F)
    (hd : ∀ t, (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) (G.root t))) ^
        (B + J)) : JetPolys2 (SeedFrac F)) ∣ forward2Gen H lift P) :
    PoleTest2 B J H lift P := by
  let r : Fin (2 * h) → Polynomial (SeedFrac F) := fun t =>
    Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) (G.root t))
  have hr : Pairwise (Function.onFun IsCoprime r) :=
    Polynomial.pairwise_coprime_X_sub_C
      ((algebraMap F (SeedFrac F)).injective.comp G.distinct)
  have hcop : Pairwise (Function.onFun IsCoprime
      (fun t => (MvPolynomial.C (r t ^ (B + J)) : JetPolys2 (SeedFrac F)))) := by
    intro t u hne
    exact ((hr hne).pow).map MvPolynomial.C
  have hp := Fintype.prod_dvd_of_coprime hcop hd
  have hprod : H.map (algebraMap F (SeedFrac F)) = ∏ t, r t := by
    rw [G.factorization, Polynomial.map_prod]
    simp [r]
  unfold PoleTest2
  rw [hprod, ← Finset.prod_pow, map_prod]
  exact hp

/-! ### 2. Local Single-Pole Reduction (`transfer_dvd2`, `linear_pole_dvd2`, `local_pole_tests2`) -/

private theorem hasse2_X_sub_C {R : Type*} [CommRing R] (a : R) :
    hasse2 (Polynomial.X - Polynomial.C a) = 0 := by
  have h1 : Polynomial.X - Polynomial.C a = Polynomial.X + Polynomial.C (-a) := by
    rw [map_neg, sub_eq_add_neg]
  rw [h1, hasse2_add, hasse2_X, hasse2_C, add_zero]

/-- Transfer local divisibility from `(X - C α, C z)` to any `(H, lift)` vanishing at `α` with value `z`. -/
private theorem transfer_dvd2 {F : Type} [Field F] (H : Polynomial F)
    (lift : Polynomial (SeedFrac F)) (α : F) (z : SeedFrac F) (N : ℕ) (P : TrueSource2 F)
    (hH : H.eval α = 0) (hz : lift.eval (algebraMap F (SeedFrac F) α) = z)
    (hd : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z) P) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen H lift P := by
  let a := algebraMap F (SeedFrac F) α
  let x : Polynomial (SeedFrac F) := Polynomial.X - Polynomial.C a
  let h := H.map (algebraMap F (SeedFrac F))
  have hh : x ∣ h := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [h, Polynomial.IsRoot, hH, a]
  have hl : x ∣ lift - Polynomial.C z := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot, hz, a]
  obtain ⟨u, hu⟩ := hh
  obtain ⟨δ, hδ⟩ := hl
  have hlift : lift = x * δ + Polynomial.C z := by rw [← hδ, sub_add_cancel]
  have hx1 : x.derivative = 1 := by simp [x]
  have hx2 : hasse2 x = 0 := hasse2_X_sub_C a
  have hmap : (Polynomial.X - Polynomial.C α).map (algebraMap F (SeedFrac F)) = x := by simp [x, a]
  let c : Polynomial (SeedFrac F) →+* JetPolys2 (SeedFrac F) := MvPolynomial.C
  let E : JetPolys2 (SeedFrac F) →+* JetPolys2 (SeedFrac F) :=
    MvPolynomial.eval₂Hom c
      ![c u * MvPolynomial.X 0 + c δ,
        c u * MvPolynomial.X 1 + c u.derivative * MvPolynomial.X 0 + c δ.derivative,
        c u * MvPolynomial.X 2 + c u.derivative * MvPolynomial.X 1 +
          c (hasse2 u) * MvPolynomial.X 0 + c (hasse2 δ)]
  have he : E.comp (forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z)).toRingHom =
      (forward2Gen H lift).toRingHom := by
    rw [forward2Gen_eq_eval₂, forward2Gen_eq_eval₂]
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [E, c]
    · intro j
      have hu' : H.map (algebraMap F (SeedFrac F)) = x * u := hu
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_zero,
          hmap, map_add, map_mul, E, c, MvPolynomial.eval₂Hom_C, hu', hlift]
        ring
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero, hmap, hx1, Polynomial.derivative_C, map_add, map_mul, map_one,
          map_zero, one_mul, add_zero, E, c, MvPolynomial.eval₂Hom_C, hu', hlift,
          Polynomial.derivative_add, Polynomial.derivative_mul]
        ring
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_two,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, hmap, hx1, hx2,
          hasse2_C, map_add, map_mul, map_one, map_zero, one_mul, zero_mul, add_zero, E, c,
          MvPolynomial.eval₂Hom_C, hu', hlift, Polynomial.derivative_mul, hasse2_add, hasse2_mul]
        ring
  have hp := map_dvd E hd
  rw [show E (MvPolynomial.C (x ^ N)) = MvPolynomial.C (x ^ N) from MvPolynomial.eval₂Hom_C _ _ _] at hp
  exact (DFunLike.congr_fun he P) ▸ hp

/-- Center `P` at `(α, z)` via Taylor shift `X ↦ X + α` and `y₀ ↦ y₀ + z`. -/
def centered2 {F : Type} [Field F] (α : F) (z : SeedFrac F) :
    TrueSource2 F →+* JetPolys2 (SeedFrac F) :=
  let a := algebraMap F (SeedFrac F) α
  let base : Polynomial (Seed F) →+* JetPolys2 (SeedFrac F) :=
    MvPolynomial.C.comp
      ((Polynomial.taylorAlgHom a).toRingHom.comp
        (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
  MvPolynomial.eval₂Hom base
    ![MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C z), MvPolynomial.X 1, MvPolynomial.X 2]

/-- Undo Taylor shift `X ↦ X - a` on coefficients of `JetPolys2 R`. -/
private def undoTaylor2 {R : Type} [CommRing R] (a : R) : JetPolys2 R →+* JetPolys2 R :=
  MvPolynomial.map (Polynomial.taylorAlgHom (-a)).toRingHom

/-- Reduce local linear-pole divisibility to `K1_13_4_2_3_1.canonical Polynomial.X`. -/
private theorem linear_pole_dvd2 {F : Type} [Field F] (α : F) (z : SeedFrac F) (N : ℕ)
    (P : TrueSource2 F)
    (hd : (MvPolynomial.C ((Polynomial.X : Polynomial (SeedFrac F)) ^ N) : JetPolys2 (SeedFrac F)) ∣
      canonical (Polynomial.X : Polynomial (SeedFrac F)) (centered2 α z P)) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z) P := by
  let a := algebraMap F (SeedFrac F) α
  let x : Polynomial (SeedFrac F) := Polynomial.X - Polynomial.C a
  have hx1 : x.derivative = 1 := by simp [x]
  have hx2 : hasse2 x = 0 := hasse2_X_sub_C a
  have ht : Polynomial.taylor (-a) Polynomial.X = x := by simp [x, sub_eq_add_neg]
  have hmap : (Polynomial.X - Polynomial.C α).map (algebraMap F (SeedFrac F)) = x := by simp [x, a]
  have he : (undoTaylor2 a).comp ((canonical (Polynomial.X : Polynomial (SeedFrac F))).comp (centered2 α z)) =
      (forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z)).toRingHom := by
    rw [forward2Gen_eq_eval₂]
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_C, canonical_C,
        undoTaylor2, MvPolynomial.map_C]
      change MvPolynomial.C (Polynomial.taylor (-a) (Polynomial.taylor a _)) = MvPolynomial.C _
      rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
    · intro j
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_X', Fin.isValue,
          Matrix.cons_val_zero, map_add, canonical_X, canonicalJet, canonical_C,
          undoTaylor2, MvPolynomial.map_C, MvPolynomial.map_X, map_mul, hmap]
        change MvPolynomial.C (Polynomial.taylor (-a) Polynomial.X) * MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.taylor (-a) (Polynomial.C z)) = _
        rw [ht, Polynomial.taylor_C]
      · simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_X', Fin.isValue,
          Matrix.cons_val_one, Matrix.cons_val_zero, canonical_X, canonicalJet,
          undoTaylor2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
          hmap, hx1, Polynomial.derivative_C, map_one, map_zero, one_mul, add_zero]
        change MvPolynomial.X 0 + MvPolynomial.C (Polynomial.taylor (-a) Polynomial.X) * MvPolynomial.X 1 = _
        rw [ht]; ring
      · simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_X', Fin.isValue,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, canonical_X, canonicalJet,
          undoTaylor2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
          hmap, hx1, hx2, hasse2_C, map_one, map_zero, one_mul, zero_mul, add_zero]
        change MvPolynomial.X 1 + MvPolynomial.C (Polynomial.taylor (-a) Polynomial.X) * MvPolynomial.X 2 = _
        rw [ht]; ring
  have hp := map_dvd (undoTaylor2 a) hd
  rw [show undoTaylor2 a (MvPolynomial.C ((Polynomial.X (R := SeedFrac F)) ^ N)) =
      MvPolynomial.C (x ^ N) by
    simp only [undoTaylor2, MvPolynomial.map_C]
    change MvPolynomial.C (Polynomial.taylor (-a) ((Polynomial.X (R := SeedFrac F)) ^ N)) = _
    rw [Polynomial.taylor_pow, ht]] at hp
  exact (DFunLike.congr_fun he P) ▸ hp

/-- Integral numerator `a * Z` and denominator `b + c * Z` for `residue side a b c`. -/
private def resNum {F : Type} [Field F] (side : Fin 2) (a : F) : Seed F :=
  MvPolynomial.C a * MvPolynomial.X side

private def resDen {F : Type} [Field F] (side : Fin 2) (b c : F) : Seed F :=
  MvPolynomial.C b + MvPolynomial.C c * MvPolynomial.X side

private theorem resDen_ne_zero {F : Type} [Field F] (side : Fin 2) {b : F} (hb : b ≠ 0) (c : F) :
    resDen side b c ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : F))) h
  simp [resDen] at h0
  exact hb h0

private theorem residue_eq_div {F : Type} [Field F] (side : Fin 2) (a b c : F) :
    residue side a b c =
      algebraMap (Seed F) (SeedFrac F) (resNum side a) /
        algebraMap (Seed F) (SeedFrac F) (resDen side b c) := by
  simp only [residue, resNum, resDen, map_add, map_mul,
    IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]

/-- Taylor shift of a polynomial coefficient of `P : TrueSource2 F` at `α : F`. -/
private def inputTaylor2 {F : Type} [Field F] (α : F) (P : TrueSource2 F) (e : Fin 3 →₀ ℕ) :
    Polynomial (Seed F) :=
  (P.coeff e).taylor (MvPolynomial.C α)

private theorem inputTaylor2_add {F : Type} [Field F] (α : F) (P Q : TrueSource2 F) (e : Fin 3 →₀ ℕ) :
    inputTaylor2 α (P + Q) e = inputTaylor2 α P e + inputTaylor2 α Q e := by
  simp [inputTaylor2, MvPolynomial.coeff_add, map_add]

private theorem inputTaylor2_smul {F : Type} [Field F] (α r : F) (P : TrueSource2 F) (e : Fin 3 →₀ ℕ) :
    inputTaylor2 α (r • P) e = Polynomial.C (MvPolynomial.C r) * inputTaylor2 α P e := by
  have h1 : (r • P).coeff e = Polynomial.C (MvPolynomial.C r) * P.coeff e := by
    rw [MvPolynomial.coeff_smul]
    ext a
    simp [Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [inputTaylor2, h1]
  change (Polynomial.taylorAlgHom (MvPolynomial.C α)) (Polynomial.C (MvPolynomial.C r) * P.coeff e) = _
  rw [map_mul, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C]
  rfl

private theorem inputTaylor2_totalDegree {F : Type} [Field F] {B J U : ℕ} (α : F)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) (e : Fin 3 →₀ ℕ) (t : ℕ) :
    ((inputTaylor2 α P e).coeff t).totalDegree ≤ U := by
  have hc (a : ℕ) : ((P.coeff e).coeff a).totalDegree ≤ U := by
    apply Finset.sup_le
    intro u hu
    exact (hP e a u (MvPolynomial.mem_support_iff.mp hu)).2.2
  rw [inputTaylor2, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  rw [Polynomial.hasseDeriv_coeff]
  have he : ((k + t).choose t : Seed F) * (P.coeff e).coeff (k + t) * (MvPolynomial.C α) ^ k =
      MvPolynomial.C (((k + t).choose t : F) * α ^ k) * (P.coeff e).coeff (k + t) := by
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [he]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (by simpa only [MvPolynomial.totalDegree_C, zero_add] using hc (k + t))

private theorem seedWindow_mul_factor {F : Type} [Field F] {U d : ℕ} (side : Fin 2)
    {g f : Seed F} (hg : g.totalDegree ≤ U)
    (hf : ∀ u, f.coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ d) :
    SeedWindow U d side (f * g) := by
  intro w hw
  rw [MvPolynomial.coeff_mul] at hw
  obtain ⟨⟨u, v⟩, huv, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hu := hf u (left_ne_zero_of_mul hprod)
  have hv_le : seedWeight v ≤ U := by
    have hmem : v ∈ g.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hprod)
    have hle := Finset.le_sup (f := fun s : Exponent => s.sum fun _ e => e) hmem
    exact hle.trans hg
  have hw_eq : u + v = w := Finset.mem_antidiagonal.mp huv
  have hv_sum : seedWeight v = v side + v (otherBlock side) :=
    K1_14_1_7_2.seedWeight_add side v
  have hw0 : w (otherBlock side) = u (otherBlock side) + v (otherBlock side) := by
    rw [← hw_eq, Finsupp.add_apply]
  have hw1 : w side = u side + v side := by
    rw [← hw_eq, Finsupp.add_apply]
  omega

private theorem seedWindow_resFactor {F : Type} [Field F] (side : Fin 2) (a b c : F)
    (d k : ℕ) (hk : k ≤ d) :
    ∀ u, (resDen side b c ^ (d - k) * resNum side a ^ k).coeff u ≠ 0 →
      u (otherBlock side) = 0 ∧ u side ≤ d := by
  have hpow : ∀ (p : Seed F) (n : ℕ),
      (∀ u, p.coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ 1) →
      ∀ u, (p ^ n).coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ n := by
    intro p n hp
    induction n with
    | zero =>
      intro u hu
      simp only [pow_zero, MvPolynomial.coeff_one] at hu
      have : u = 0 := by by_contra h; exact hu (if_neg (Ne.symm h))
      subst this; simp
    | succ n ih =>
      intro u hu
      rw [pow_succ, MvPolynomial.coeff_mul] at hu
      obtain ⟨⟨u₁, u₂⟩, hadd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have h1 := ih u₁ (left_ne_zero_of_mul hne)
      have h2 := hp u₂ (right_ne_zero_of_mul hne)
      have heq : u₁ + u₂ = u := Finset.mem_antidiagonal.mp hadd
      rw [← heq, Finsupp.add_apply, Finsupp.add_apply]
      omega
  have hden : ∀ u, (resDen side b c).coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ 1 := by
    intro u hu
    simp only [resDen, MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X'] at hu
    by_cases h0 : u = 0
    · subst h0; simp
    · by_cases hs : u = Finsupp.single side 1
      · subst hs
        have hne : otherBlock side ≠ side := by fin_cases side <;> decide
        simp [Finsupp.single_eq_of_ne hne]
      · exfalso; apply hu
        rw [if_neg (Ne.symm h0), if_neg (Ne.symm hs)]; simp
  have hnum : ∀ u, (resNum side a).coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ 1 := by
    intro u hu
    simp only [resNum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X'] at hu
    by_cases hs : u = Finsupp.single side 1
    · subst hs
      have hne : otherBlock side ≠ side := by fin_cases side <;> decide
      simp [Finsupp.single_eq_of_ne hne]
    · exfalso; apply hu; rw [if_neg (Ne.symm hs), mul_zero]
  intro u hu
  rw [MvPolynomial.coeff_mul] at hu
  obtain ⟨⟨u₁, u₂⟩, hadd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h1 := hpow _ (d - k) hden u₁ (left_ne_zero_of_mul hne)
  have h2 := hpow _ k hnum u₂ (right_ne_zero_of_mul hne)
  have heq : u₁ + u₂ = u := Finset.mem_antidiagonal.mp hadd
  rw [← heq, Finsupp.add_apply, Finsupp.add_apply]
  omega

/-- Grade-`q` exponents with `jetOrder2 ≤ J`. -/
def gradeExpFinset2 (B J q : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (jetExpFinset B J).filter (fun e => grade2 e = q)

theorem card_gradeExpFinset2 {B J q : ℕ} (hq : q ≤ B) :
    (gradeExpFinset2 B J q).card = gradeCount2 q J :=
  card_jetExp_grade B J q hq

/-- Integral denominator-cleared grade-`q` part of `centered2 α (residue side a b c) P`. -/
private def clearedPart2 {F : Type} [Field F] (B J q : ℕ) (α : F)
    (side : Fin 2) (a b c : F) (P : TrueSource2 F) : JetPolys2 (Seed F) :=
  ∑ e ∈ gradeExpFinset2 B J q,
    MvPolynomial.monomial e
      (∑ k ∈ Finset.range (B - q + 1),
        Polynomial.C (MvPolynomial.C (((e 0 + k).choose k : F)) *
          (resDen side b c ^ (B - q - k) * resNum side a ^ k)) *
        inputTaylor2 α P (e + Finsupp.single 0 k))

private theorem clearedPart2_add {F : Type} [Field F] (B J q : ℕ) (α : F)
    (side : Fin 2) (a b c : F) (P Q : TrueSource2 F) :
    clearedPart2 B J q α side a b c (P + Q) =
      clearedPart2 B J q α side a b c P + clearedPart2 B J q α side a b c Q := by
  unfold clearedPart2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  rw [← map_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [inputTaylor2_add, mul_add]

private theorem clearedPart2_smul {F : Type} [Field F] (B J q : ℕ) (α r : F)
    (side : Fin 2) (a b c : F) (P : TrueSource2 F) :
    clearedPart2 B J q α side a b c (r • P) =
      MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) * clearedPart2 B J q α side a b c P := by
  unfold clearedPart2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [MvPolynomial.C_mul_monomial]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [inputTaylor2_smul]; ring

private theorem clearedPart2_support {F : Type} [Field F] (B J q : ℕ) (α : F)
    (side : Fin 2) (a b c : F) (P : TrueSource2 F) {e : Fin 3 →₀ ℕ}
    (he : e ∈ (clearedPart2 B J q α side a b c P).support) :
    e ∈ gradeExpFinset2 B J q := by
  have hne : (clearedPart2 B J q α side a b c P).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  by_contra hnot
  apply hne
  unfold clearedPart2
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero; intro e' he'
  rw [MvPolynomial.coeff_monomial]
  exact ite_eq_right (fun (h : e' = e) => hnot (h ▸ he'))

private theorem clearedPart2_coeff_window {F : Type} [Field F] {B J U q : ℕ}
    (α : F) (side : Fin 2) (a b c : F) {P : TrueSource2 F} (hP : Shaped2 B J U P)
    (e : Fin 3 →₀ ℕ) (t : ℕ) :
    SeedWindow U (B - q) side (((clearedPart2 B J q α side a b c P).coeff e).coeff t) := by
  unfold clearedPart2
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  have hsum : ∀ (S : Finset (Fin 3 →₀ ℕ)) (g : (Fin 3 →₀ ℕ) → Seed F),
      (∀ x ∈ S, SeedWindow U (B - q) side (g x)) → SeedWindow U (B - q) side (∑ x ∈ S, g x) := by
    intro S g hg u hu
    by_contra hbad
    apply hu
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun x hx => not_imp_comm.mp (hg x hx u) hbad
  apply hsum; intro e' _
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · rw [Polynomial.finsetSum_coeff]
    have hsum2 : ∀ (S : Finset ℕ) (g : ℕ → Seed F),
        (∀ k ∈ S, SeedWindow U (B - q) side (g k)) → SeedWindow U (B - q) side (∑ k ∈ S, g k) := by
      intro S g hg u hu
      by_contra hbad; apply hu; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun k hk => not_imp_comm.mp (hg k hk u) hbad
    apply hsum2; intro k hk
    have hkle : k ≤ B - q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, mul_assoc]
    have hsc : SeedWindow U (B - q) side
        ((resDen side b c ^ (B - q - k) * resNum side a ^ k) *
          (inputTaylor2 α P (e' + Finsupp.single 0 k)).coeff t) :=
      seedWindow_mul_factor side (inputTaylor2_totalDegree α hP _ t)
        (seedWindow_resFactor side a b c (B - q) k hkle)
    intro u hu
    rw [MvPolynomial.coeff_C_mul] at hu
    exact hsc u (right_ne_zero_of_mul hu)
  · intro u hu; simp at hu

/-- Key algebraic identity: `centered2` splits into homogeneous parts equal to
`D^{-(B-q)} * clearedPart2`. -/
private theorem centered2_coeff {F : Type} [Field F] {B J U : ℕ} (α : F) (z : SeedFrac F)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) (e : Fin 3 →₀ ℕ) :
    (centered2 α z P).coeff e =
      if grade2 e ≤ B ∧ jetOrder2 e ≤ J then
        ∑ k ∈ Finset.range (B - grade2 e + 1),
          Polynomial.C (((e 0 + k).choose k : SeedFrac F) * z ^ k) *
            ((inputTaylor2 α P (e + Finsupp.single 0 k)).map (algebraMap (Seed F) (SeedFrac F)))
      else 0 := by
  classical
  let a := algebraMap F (SeedFrac F) α
  let inc := algebraMap (Seed F) (SeedFrac F)
  have hmon (d : Fin 3 →₀ ℕ) (p : Polynomial (Seed F)) :
      centered2 α z (MvPolynomial.monomial d p) =
        ∑ r ∈ Finset.range (d 0 + 1),
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm ![r, d 1, d 2])
            (Polynomial.C (((d 0).choose r : SeedFrac F) * z ^ (d 0 - r)) *
              (p.map inc).taylor a) := by
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : centered2 α z (MvPolynomial.C p) = MvPolynomial.C ((p.map inc).taylor a) := by
      simp [centered2, a, inc]
    have hprod : centered2 α z (d.prod fun j k => (MvPolynomial.X j : TrueSource2 F) ^ k) =
        (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C z)) ^ d 0 *
          MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 := by
      rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
        map_mul, map_mul, map_pow, map_pow, map_pow]
      simp [centered2, mul_assoc]
    rw [hC, hprod, add_pow, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r hr
    have hrm : (Finsupp.equivFunOnFinite.symm ![r, d 1, d 2] : Fin 3 →₀ ℕ) =
        Finsupp.single 0 r + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
      ext j; fin_cases j <;> simp
    rw [hrm, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three]
    have hc0 : (Finsupp.single (0 : Fin 3) r + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) : Fin 3 →₀ ℕ) 0 = r := by simp
    have hc1 : (Finsupp.single (0 : Fin 3) r + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) : Fin 3 →₀ ℕ) 1 = d 1 := by simp
    have hc2 : (Finsupp.single (0 : Fin 3) r + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) : Fin 3 →₀ ℕ) 2 = d 2 := by simp
    rw [hc0, hc1, hc2, ← map_pow, ← map_pow, map_mul, map_mul, map_natCast, map_mul, map_natCast]
    ring
  have hexpand : centered2 α z P =
      ∑ d ∈ P.support, ∑ r ∈ Finset.range (d 0 + 1),
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm ![r, d 1, d 2])
          (Polynomial.C (((d 0).choose r : SeedFrac F) * z ^ (d 0 - r)) *
            ((P.coeff d).map inc).taylor a) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro d _; exact hmon d (P.coeff d)
  have hsupp_sub : P.support ⊆ jetExpFinset B J := by
    intro d hd
    have hne : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    obtain ⟨t, ht⟩ : ∃ t, (P.coeff d).coeff t ≠ 0 := by
      by_contra! hall; apply hne; apply Polynomial.ext; intro t; simpa using hall t
    obtain ⟨u, hu⟩ : ∃ u, ((P.coeff d).coeff t).coeff u ≠ 0 := by
      by_contra! hall; apply ht; apply MvPolynomial.ext; intro u; simpa using hall u
    have hsh := hP d t u hu
    exact mem_jetExpFinset.mpr ⟨hsh.1, hsh.2.1⟩
  have htaylor_map (d : Fin 3 →₀ ℕ) :
      ((P.coeff d).map inc).taylor a = (inputTaylor2 α P d).map inc := by
    have ha_eq : a = inc (MvPolynomial.C α) := by
      simp [a, inc, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
    unfold inputTaylor2
    rw [ha_eq]
    induction P.coeff d using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      change (Polynomial.taylorAlgHom (inc (MvPolynomial.C α))) (Polynomial.C (inc c) * Polynomial.X ^ n) =
        ((Polynomial.taylorAlgHom (MvPolynomial.C α)) (Polynomial.C c * Polynomial.X ^ n)).map inc
      simp only [map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C,
        Polynomial.taylor_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_X]
  rw [hexpand, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  split_ifs with he
  · have hinner (d : Fin 3 →₀ ℕ) :
        (∑ r ∈ Finset.range (d 0 + 1),
          if Finsupp.equivFunOnFinite.symm ![r, d 1, d 2] = e then
            Polynomial.C (((d 0).choose r : SeedFrac F) * z ^ (d 0 - r)) *
              ((P.coeff d).map inc).taylor a
          else 0) =
        if d 1 = e 1 ∧ d 2 = e 2 ∧ e 0 ≤ d 0 then
          Polynomial.C (((d 0).choose (e 0) : SeedFrac F) * z ^ (d 0 - e 0)) *
            ((P.coeff d).map inc).taylor a
        else 0 := by
      split_ifs with hd
      · rw [Finset.sum_eq_single (e 0)]
        · have heq : (Finsupp.equivFunOnFinite.symm ![e 0, d 1, d 2] : Fin 3 →₀ ℕ) = e := by
            ext j; fin_cases j <;> simp [hd.1, hd.2.1]
          rw [if_pos heq]
        · intro r _ hr
          refine if_neg (fun h => hr ?_)
          simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · apply Finset.sum_eq_zero; intro r hr
        refine if_neg (fun h => hd ⟨?_, ?_, ?_⟩)
        · simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
        · simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
        · have h0 : r = e 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
          have := Finset.mem_range.mp hr; omega
    simp_rw [hinner]
    have hsum_all : (∑ d ∈ P.support,
          if d 1 = e 1 ∧ d 2 = e 2 ∧ e 0 ≤ d 0 then
            Polynomial.C (((d 0).choose (e 0) : SeedFrac F) * z ^ (d 0 - e 0)) *
              ((P.coeff d).map inc).taylor a
          else 0) =
        ∑ d ∈ jetExpFinset B J,
          if d 1 = e 1 ∧ d 2 = e 2 ∧ e 0 ≤ d 0 then
            Polynomial.C (((d 0).choose (e 0) : SeedFrac F) * z ^ (d 0 - e 0)) *
              ((P.coeff d).map inc).taylor a
          else 0 := by
      apply Finset.sum_subset hsupp_sub
      intro d _ hnot
      have h0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
      simp [h0]
    rw [hsum_all, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij'
      (fun k => e + Finsupp.single 0 k)
      (fun d => d 0 - e 0) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkle : k ≤ B - grade2 e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · unfold grade2 at he hkle ⊢
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero]
        omega
      · unfold jetOrder2 at he ⊢
        simp only [Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero]
        exact he.2
      · simp
      · simp
      · simp
    · intro d hd
      obtain ⟨hdmem, hd1, hd2, hd0⟩ := Finset.mem_filter.mp hd
      have hdg := (mem_jetExpFinset.mp hdmem).1
      exact Finset.mem_range.mpr (by unfold grade2 at hdg he ⊢; omega)
    · intro k _; simp
    · intro d hd
      obtain ⟨_, hd1, hd2, hd0⟩ := Finset.mem_filter.mp hd
      ext j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      · simp [hd1]
      · simp [hd2]
    · intro k _
      have hch : (e 0 + k).choose (e 0) = (e 0 + k).choose k := by
        rw [← Nat.choose_symm_add, Nat.add_comm]
      have hadd0 : (e + Finsupp.single (0 : Fin 3) k) 0 = e 0 + k := by simp
      rw [htaylor_map, hadd0, Nat.add_sub_cancel_left, hch]
  · apply Finset.sum_eq_zero; intro d hd
    apply Finset.sum_eq_zero; intro r hr
    refine if_neg (fun h => he ⟨?_, ?_⟩)
    · have hdg := (mem_jetExpFinset.mp (hsupp_sub hd)).1
      have h0 : r = e 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
      have h1 : d 1 = e 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
      have h2 : d 2 = e 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
      have hrle : r ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      unfold grade2 at hdg ⊢; omega
    · have hdr := (mem_jetExpFinset.mp (hsupp_sub hd)).2
      have h1 : d 1 = e 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
      have h2 : d 2 = e 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
      unfold jetOrder2 at hdr ⊢; omega

/-- `clearedPart2` mapped into `SeedFrac F` equals `D^(B-q) * homogeneousComponent q (centered2)`. -/
private theorem jetMap2_clearedPart2 {F : Type} [Field F] {B J U q : ℕ} (hq : q ≤ B)
    (α : F) (side : Fin 2) (a b c : F) (hb : b ≠ 0) {P : TrueSource2 F} (hP : Shaped2 B J U P) :
    jetMap2 (algebraMap (Seed F) (SeedFrac F)) (clearedPart2 B J q α side a b c P) =
      MvPolynomial.C (Polynomial.C (algebraMap (Seed F) (SeedFrac F) (resDen side b c) ^ (B - q))) *
        MvPolynomial.homogeneousComponent q (centered2 α (residue side a b c) P) := by
  let inc := algebraMap (Seed F) (SeedFrac F)
  have hDne : inc (resDen side b c) ≠ 0 := by
    intro hz
    exact resDen_ne_zero side hb c (IsFractionRing.injective (Seed F) (SeedFrac F) (hz.trans (map_zero _).symm))
  apply MvPolynomial.ext; intro e
  rw [jetMap2, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
  have hdeg_eq : e 0 + e 1 + e 2 = grade2 e := by unfold grade2; omega
  rw [hdeg_eq]
  by_cases hmem : e ∈ gradeExpFinset2 B J q
  · have hq_e : grade2 e = q := (Finset.mem_filter.mp hmem).2
    have hbj : grade2 e ≤ B ∧ jetOrder2 e ≤ J := mem_jetExpFinset.mp (Finset.mem_filter.mp hmem).1
    rw [if_pos hq_e, centered2_coeff α (residue side a b c) hP e, if_pos hbj, hq_e]
    unfold clearedPart2
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.coe_mapRingHom,
        Polynomial.map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      have hkle : k ≤ B - q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.map_mul, Polynomial.map_C]
      conv_rhs => rw [← mul_assoc, ← Polynomial.C_mul]
      congr 1
      apply congrArg Polynomial.C
      rw [map_mul, map_mul, map_pow, map_pow, residue_eq_div, div_pow]
      have hsplit : inc (resDen side b c) ^ (B - q) =
          inc (resDen side b c) ^ (B - q - k) * inc (resDen side b c) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkle]
      have hcast : inc (MvPolynomial.C (((e 0 + k).choose k : F))) = ((e 0 + k).choose k : SeedFrac F) := by
        simp only [map_natCast]
      dsimp only [inc] at hDne hsplit hcast ⊢
      rw [hcast, hsplit]
      field_simp [hDne]
    · intro e' _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
    · intro hnot; exact (hnot hmem).elim
  · have hzero_lhs : (clearedPart2 B J q α side a b c P).coeff e = 0 := by
      unfold clearedPart2
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero; intro e' he'
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right (fun (h : e' = e) => hmem (h ▸ he'))
    rw [hzero_lhs, map_zero]
    symm
    split_ifs with hq_e
    · have hnotbj : ¬ (grade2 e ≤ B ∧ jetOrder2 e ≤ J) := by
        intro hbj; exact hmem (Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr hbj, hq_e⟩)
      rw [centered2_coeff α (residue side a b c) hP e, if_neg hnotbj, mul_zero]
    · rw [mul_zero]

/-- Concrete index type for all local pole tests at a single simple pole:
`(q, i, e)` with `q ≤ B`, `i < B + J - q`, `e ∈ gradeExpFinset2 B J q`. -/
abbrev LocalPoleIndex2 (B J : ℕ) :=
  Σ q : Fin (B + 1), Fin (B + J - q.val) × gradeExpFinset2 B J q.val

private theorem card_localPoleIndex2 (B J : ℕ) :
    Fintype.card (LocalPoleIndex2 B J) = poleRows2 B J := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun q => (B + J - q) * (gradeExpFinset2 B J q).card)]
  unfold poleRows2
  apply Finset.sum_congr rfl; intro q hq
  rw [card_gradeExpFinset2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]

private theorem sum_degree_localPoleIndex2 (B J : ℕ) :
    ∑ r : LocalPoleIndex2 B J, (B - r.1.val) = poleMoment2 B J := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun q => (B + J - q) * (gradeExpFinset2 B J q).card * (B - q))]
  unfold poleMoment2
  apply Finset.sum_congr rfl; intro q hq
  rw [card_gradeExpFinset2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
  ring

/-- `probe` on `clearedPart2` is `F`-linear in `P` and lands in `SeedWindow U (B - q) side`. -/
private def localProbe2 {F : Type} [Field F] (B J : ℕ) (α : F) (side : Fin 2) (a b c : F)
    (r : LocalPoleIndex2 B J) : TrueSource2 F →ₗ[F] Seed F where
  toFun P := probe r.1.val r.2.2.val r.2.1.val (clearedPart2 B J r.1.val α side a b c P)
  map_add' P Q := by
    rw [clearedPart2_add]
    unfold probe
    split_ifs
    · simp only [MvPolynomial.coeff_add, Polynomial.coeff_add]
    · simp only [map_add, MvPolynomial.coeff_add, Polynomial.coeff_add]
  map_smul' s P := by
    rw [clearedPart2_smul]
    unfold probe
    split_ifs
    · simp only [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, RingHom.id_apply,
        MvPolynomial.smul_eq_C_mul]
    · simp only [map_mul, canonical_C, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        RingHom.id_apply, MvPolynomial.smul_eq_C_mul]

private theorem localProbe2_window {F : Type} [Field F] {B J U : ℕ}
    (α : F) (side : Fin 2) (a b c : F) (r : LocalPoleIndex2 B J)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) :
    SeedWindow U (B - r.1.val) side (localProbe2 B J α side a b c r P) := by
  change SeedWindow U (B - r.1.val) side
    (probe r.1.val r.2.2.val r.2.1.val (clearedPart2 B J r.1.val α side a b c P))
  unfold probe
  split_ifs
  · exact clearedPart2_coeff_window α side a b c hP r.2.2.val r.2.1.val
  · -- `canonical X` on a `JetPolys2 (Seed F)` only forms `ℕ`-linear combinations of shifted `Seed F` coeffs!
    let G := clearedPart2 B J r.1.val α side a b c P
    have hG_win : ∀ e t, SeedWindow U (B - r.1.val) side ((G.coeff e).coeff t) :=
      clearedPart2_coeff_window α side a b c hP
    suffices hcan : ∀ (Q : JetPolys2 (Seed F)),
        (∀ e t, SeedWindow U (B - r.1.val) side ((Q.coeff e).coeff t)) →
        ∀ e t, SeedWindow U (B - r.1.val) side (((canonical Polynomial.X Q).coeff e).coeff t) from
      hcan G hG_win r.2.2.val (r.1.val + r.2.1.val)
    intro Q hQ
    have hwin_add : ∀ {x y : Seed F}, SeedWindow U (B - r.1.val) side x →
        SeedWindow U (B - r.1.val) side y → SeedWindow U (B - r.1.val) side (x + y) := by
      intro x y hx hy u hu
      by_contra hbad; apply hu; rw [MvPolynomial.coeff_add]
      rw [not_imp_comm.mp (hx u) hbad, not_imp_comm.mp (hy u) hbad, add_zero]
    have hwin_sum : ∀ {ι : Type} (S : Finset ι) (g : ι → Seed F),
        (∀ k ∈ S, SeedWindow U (B - r.1.val) side (g k)) →
        SeedWindow U (B - r.1.val) side (∑ k ∈ S, g k) := by
      intro ι S g hg u hu
      by_contra hbad; apply hu; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun k hk => not_imp_comm.mp (hg k hk u) hbad
    have hwin_mul_C : ∀ {p : Polynomial (Seed F)} {M : JetPolys2 (Seed F)},
        (∀ t, SeedWindow U (B - r.1.val) side (p.coeff t)) →
        (∀ e t, ∃ n : ℤ, ((M.coeff e).coeff t) = (n : Seed F)) →
        ∀ e t, SeedWindow U (B - r.1.val) side (((MvPolynomial.C p * M).coeff e).coeff t) := by
      intro p M hp hM e t
      rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_mul]
      apply hwin_sum; intro k _
      obtain ⟨n, hn⟩ := hM e k.2
      rw [hn]
      intro u hu
      have hcast : (p.coeff k.1 * (n : Seed F)).coeff u = (n : F) * (p.coeff k.1).coeff u := by
        rw [mul_comm, ← map_intCast (MvPolynomial.C (σ := Fin 2) (R := F)), MvPolynomial.coeff_C_mul]
      rw [hcast] at hu
      exact hp k.1 u (right_ne_zero_of_mul hu)
    have hnat_canon : ∀ (d : Fin 3 →₀ ℕ) (e : Fin 3 →₀ ℕ) (t : ℕ),
        ∃ n : ℤ, (((canonical (Polynomial.X : Polynomial (Seed F))
          (MvPolynomial.monomial d (1 : Polynomial (Seed F)))).coeff e).coeff t) = (n : Seed F) := by
      intro d
      let φ : JetPolys2 ℤ →+* JetPolys2 (Seed F) := jetMap2 (Int.castRingHom (Seed F))
      have hcomm : canonical (Polynomial.X : Polynomial (Seed F)) (MvPolynomial.monomial d 1) =
          φ (canonical (Polynomial.X : Polynomial ℤ) (MvPolynomial.monomial d 1)) := by
        have heq : (canonical (Polynomial.X : Polynomial (Seed F))).comp φ =
            φ.comp (canonical (Polynomial.X : Polynomial ℤ)) := by
          apply MvPolynomial.ringHom_ext
          · intro p; simp [φ, jetMap2]
          · intro j; fin_cases j <;> simp [φ, jetMap2, canonicalJet]
        have h1 : φ (MvPolynomial.monomial d (1 : Polynomial ℤ)) = MvPolynomial.monomial d 1 := by
          simp [φ, jetMap2]
        rw [← h1]
        exact DFunLike.congr_fun heq (MvPolynomial.monomial d 1)
      intro e t
      refine ⟨(((canonical (Polynomial.X : Polynomial ℤ) (MvPolynomial.monomial d 1)).coeff e).coeff t), ?_⟩
      rw [hcomm]
      dsimp only [φ, jetMap2]
      rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      simp
    intro e t
    rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
    apply hwin_sum; intro d _
    have hmono : MvPolynomial.monomial d (Q.coeff d) =
        MvPolynomial.C (Q.coeff d) * MvPolynomial.monomial d 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmono, map_mul, canonical_C]
    exact hwin_mul_C (hQ d) (hnat_canon d) e t

/-- Single simple-pole sufficiency: vanishing of all `localProbe2` tests implies
`(X - α)^(B + J) ∣ forward2Gen H lift P`. -/
private theorem local_pole_tests2 {F : Type} [Field F] (B J U : ℕ)
    (H : Polynomial F) (lift : Polynomial (SeedFrac F))
    (α : F) (side : Fin 2) (a b c : F)
    (hH : H.eval α = 0) (hb : b ≠ 0)
    (hlift : lift.eval (algebraMap F (SeedFrac F) α) = residue side a b c)
    {P : TrueSource2 F} (hP : Shaped2 B J U P)
    (hzero : ∀ r : LocalPoleIndex2 B J, localProbe2 B J α side a b c r P = 0) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ (B + J)) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen H lift P := by
  apply transfer_dvd2 H lift α (residue side a b c) (B + J) P hH hlift
  apply linear_pole_dvd2 α (residue side a b c) (B + J) P
  let G := centered2 α (residue side a b c) P
  have hG_sum : G = ∑ q ∈ Finset.range (B + 1), MvPolynomial.homogeneousComponent q G := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_sum]
    by_cases hle : grade2 e ≤ B
    · rw [Finset.sum_eq_single (grade2 e)]
      · rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
        have : e 0 + e 1 + e 2 = grade2 e := by unfold grade2; omega
        rw [this, if_pos rfl]
      · intro q _ hne
        rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
        have : e 0 + e 1 + e 2 = grade2 e := by unfold grade2; omega
        rw [this, if_neg (Ne.symm hne)]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
    · have h0 : G.coeff e = 0 := by
        rw [centered2_coeff α (residue side a b c) hP e, if_neg (fun h => hle h.1)]
      rw [h0]
      symm
      apply Finset.sum_eq_zero; intro q hq
      have hqle : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
      have : e 0 + e 1 + e 2 = grade2 e := by unfold grade2; omega
      rw [this, if_neg (by omega)]
  change MvPolynomial.C ((Polynomial.X : Polynomial (SeedFrac F)) ^ (B + J)) ∣
    canonical Polynomial.X G
  rw [hG_sum, map_sum]
  apply Finset.dvd_sum; intro q hq
  have hqle : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  let Cq := clearedPart2 B J q α side a b c P
  have hCq_supp : ∀ e ∈ Cq.support, K1_13_4_2_3_1.grade e = q ∧
      q + K1_13_4_2_3_1.weight e ≤ B + J := by
    intro e he
    have hm := clearedPart2_support B J q α side a b c P he
    have hbj := mem_jetExpFinset.mp (Finset.mem_filter.mp hm).1
    have hge := (Finset.mem_filter.mp hm).2
    refine ⟨hge, ?_⟩
    change q + jetOrder2 e ≤ B + J
    omega
  have hdvd_C : MvPolynomial.C ((Polynomial.X : Polynomial (Seed F)) ^ (B + J)) ∣
      canonical Polynomial.X Cq := by
    rw [grade_probe_iff q (B + J) Cq hCq_supp (by omega)]
    intro e i hi
    by_cases hmem : e ∈ gradeExpFinset2 B J q
    · exact hzero ⟨⟨q, Nat.lt_succ_of_le hqle⟩, ⟨i, hi⟩, ⟨e, hmem⟩⟩
    · unfold probe
      split_ifs
      · have hnot : e ∉ Cq.support := fun h => hmem (clearedPart2_support B J q α side a b c P h)
        rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
      · have hnot : e ∉ (canonical Polynomial.X Cq).support := by
          intro h
          obtain ⟨d, hd, hgr, hwt, _⟩ := canonical_support Polynomial.X Cq h
          have hdm := clearedPart2_support B J q α side a b c P hd
          have hdbj := mem_jetExpFinset.mp (Finset.mem_filter.mp hdm).1
          have hdgr := (Finset.mem_filter.mp hdm).2
          have hegr : grade2 e = q := hgr.trans hdgr
          have hewt : jetOrder2 e ≤ J := hwt.trans hdbj.2
          exact hmem (Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨by omega, hewt⟩, hegr⟩)
        rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
  let inc := algebraMap (Seed F) (SeedFrac F)
  have hdvd_frac := map_dvd (jetMap2 inc) hdvd_C
  have hcomm : jetMap2 inc (canonical Polynomial.X Cq) =
      canonical Polynomial.X (jetMap2 inc Cq) := by
    have heq : (jetMap2 inc).comp (canonical (Polynomial.X : Polynomial (Seed F))) =
        (canonical (Polynomial.X : Polynomial (SeedFrac F))).comp (jetMap2 inc) := by
      apply MvPolynomial.ringHom_ext
      · intro p; simp [jetMap2]
      · intro j; fin_cases j <;> simp [jetMap2, canonicalJet]
    exact DFunLike.congr_fun heq Cq
  have hXmap : jetMap2 inc (MvPolynomial.C ((Polynomial.X : Polynomial (Seed F)) ^ (B + J))) =
      MvPolynomial.C ((Polynomial.X : Polynomial (SeedFrac F)) ^ (B + J)) := by
    simp [jetMap2]
  rw [hXmap, hcomm, jetMap2_clearedPart2 hqle α side a b c hb hP, map_mul, canonical_C] at hdvd_frac
  have hDne : inc (resDen side b c) ≠ 0 := by
    intro hz
    exact resDen_ne_zero side hb c (IsFractionRing.injective (Seed F) (SeedFrac F) (hz.trans (map_zero _).symm))
  have hunit : IsUnit (MvPolynomial.C (Polynomial.C (inc (resDen side b c) ^ (B - q))) :
      JetPolys2 (SeedFrac F)) :=
    ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ hDne)).map Polynomial.C).map MvPolynomial.C
  exact hunit.dvd_mul_left.mp hdvd_frac

/-! ### 3. Parameter-Deformation Specialization & Parametric `pole_bound2` -/

private abbrev seedAt2 {F : Type} [Field F] (point : Parameter →+* F) :
    Seed Parameter →+* SeedFrac F :=
  (algebraMap (Seed F) (SeedFrac F)).comp (MvPolynomial.map point)

private abbrev scalarJet2 {R : Type} [CommSemiring R] (d : R) : JetPolys2 R :=
  MvPolynomial.C (Polynomial.C d)

private def clearedFwd2 (B : ℕ) (H : Polynomial Parameter) (N : Polynomial (Seed Parameter))
    (d : Seed Parameter) (P : Source2) : TrueSource2 Parameter :=
  let h : Polynomial (Seed Parameter) := H.map (MvPolynomial.C (σ := Fin 2))
  let y0 : TrueSource2 Parameter :=
    scalarJet2 d * (MvPolynomial.C h * MvPolynomial.X 0) + MvPolynomial.C N
  let y1 : TrueSource2 Parameter :=
    scalarJet2 d * (MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0) +
      MvPolynomial.C N.derivative
  let y2 : TrueSource2 Parameter :=
    scalarJet2 d * (MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
      MvPolynomial.C (hasse2 h) * MvPolynomial.X 0) + MvPolynomial.C (hasse2 N)
  ∑ e ∈ P.support,
    scalarJet2 d ^ (B - grade2 e) *
      (MvPolynomial.C ((P.coeff e).map (MvPolynomial.map (Polynomial.C (R := L)))) *
        y0 ^ e 0 * y1 ^ e 1 * y2 ^ e 2)

private theorem clearedFwd2_specializes {F : Type} [Field F] (point : Parameter →+* F)
    {B J U : ℕ} (H : Polynomial Parameter) (N : Polynomial (Seed Parameter))
    (d : Seed Parameter) (hd : MvPolynomial.map point d ≠ 0)
    {P : Source2} (hP : Shaped2 B J U P) :
    jetMap2 (seedAt2 point) (clearedFwd2 B H N d P) =
      scalarJet2 (seedAt2 point d) ^ B *
        forward2Gen (H.map point) (liftAt point N d)
          (mapSource2 (point.comp (Polynomial.C (R := L))) P) := by
  let s := seedAt2 point
  let d' := s d
  have hd' : d' ≠ 0 := by
    intro hz
    exact hd (IsFractionRing.injective (Seed F) (SeedFrac F) (hz.trans (map_zero _).symm))
  let lift := liftAt point N d
  let hF : Polynomial (SeedFrac F) := (H.map point).map (algebraMap F (SeedFrac F))
  have hh_map : (H.map (MvPolynomial.C (σ := Fin 2))).map s = hF := by
    dsimp only [hF]
    rw [Polynomial.map_map, Polynomial.map_map]
    apply congrArg (fun φ : Parameter →+* SeedFrac F => H.map φ)
    apply Polynomial.ringHom_ext
    · intro x
      simp [s, seedAt2, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
    · simp [s, seedAt2, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
  have hN_map : N.map s = Polynomial.C d' * lift := by
    change N.map s = Polynomial.C d' * (d'⁻¹ • N.map s)
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hd', map_one, one_mul]
  have hN1 : N.derivative.map s = Polynomial.C d' * lift.derivative := by
    rw [← Polynomial.derivative_map, hN_map, Polynomial.derivative_C_mul]
  have hN2 : (hasse2 N).map s = Polynomial.C d' * hasse2 lift := by
    rw [← hasse2_map, hN_map, hasse2_mul, hasse2_C, Polynomial.derivative_C, zero_mul, zero_mul,
      add_zero, add_zero]
  have hf := forward2Gen_eq_eval₂ (H.map point) lift
  have hfy0 : forward2Gen (H.map point) lift (MvPolynomial.X 0) =
      MvPolynomial.C hF * MvPolynomial.X 0 + MvPolynomial.C lift := by
    change (forward2Gen (H.map point) lift).toRingHom (MvPolynomial.X 0) = _; rw [hf]; simp [hF]
  have hfy1 : forward2Gen (H.map point) lift (MvPolynomial.X 1) =
      MvPolynomial.C hF * MvPolynomial.X 1 + MvPolynomial.C hF.derivative * MvPolynomial.X 0 +
        MvPolynomial.C lift.derivative := by
    change (forward2Gen (H.map point) lift).toRingHom (MvPolynomial.X 1) = _; rw [hf]; simp [hF]
  have hfy2 : forward2Gen (H.map point) lift (MvPolynomial.X 2) =
      MvPolynomial.C hF * MvPolynomial.X 2 + MvPolynomial.C hF.derivative * MvPolynomial.X 1 +
        MvPolynomial.C (hasse2 hF) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift) := by
    change (forward2Gen (H.map point) lift).toRingHom (MvPolynomial.X 2) = _; rw [hf]; simp [hF]
  have hmap_base (p : Polynomial SeedPoly) :
      forward2Gen (H.map point) lift (MvPolynomial.C (p.map (MvPolynomial.map (point.comp Polynomial.C)))) =
        MvPolynomial.C ((p.map (MvPolynomial.map (Polynomial.C (R := L)))).map s) := by
    change (forward2Gen (H.map point) lift).toRingHom _ = _
    rw [hf, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_map, Polynomial.map_map]
    congr 1; apply congrArg (fun φ => p.map φ)
    apply MvPolynomial.ringHom_ext
    · intro a; simp [s, seedAt2]
    · intro j; simp [s, seedAt2]
  have hsupp_grade : ∀ e ∈ P.support, grade2 e ≤ B := by
    intro e he
    have hne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    obtain ⟨t, ht⟩ : ∃ t, (P.coeff e).coeff t ≠ 0 := by
      by_contra! hall; apply hne; apply Polynomial.ext; intro t; simpa using hall t
    obtain ⟨u, hu⟩ : ∃ u, ((P.coeff e).coeff t).coeff u ≠ 0 := by
      by_contra! hall; apply ht; apply MvPolynomial.ext; intro u; simpa using hall u
    exact (hP e t u hu).1
  unfold clearedFwd2
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e he
  have hge := hsupp_grade e he
  have hmon_rhs : forward2Gen (H.map point) lift
      (mapSource2 (point.comp (Polynomial.C (R := L))) (MvPolynomial.monomial e (P.coeff e))) =
      MvPolynomial.C (((P.coeff e).map (MvPolynomial.map (Polynomial.C (R := L)))).map s) *
        (forward2Gen (H.map point) lift (MvPolynomial.X 0)) ^ e 0 *
        (forward2Gen (H.map point) lift (MvPolynomial.X 1)) ^ e 1 *
        (forward2Gen (H.map point) lift (MvPolynomial.X 2)) ^ e 2 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
    simp only [map_mul, map_pow, mapSource2, jetMap2, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.coe_mapRingHom]
    rw [hmap_base]
    ring
  rw [hmon_rhs]
  have hy0 : jetMap2 s (scalarJet2 d * (MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))) * MvPolynomial.X 0) +
      MvPolynomial.C N) = scalarJet2 d' * forward2Gen (H.map point) lift (MvPolynomial.X 0) := by
    simp only [jetMap2, scalarJet2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.coe_mapRingHom, Polynomial.map_C, hh_map, hN_map, hfy0]
    ring
  have hy1 : jetMap2 s (scalarJet2 d * (MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))) * MvPolynomial.X 1 +
      MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))).derivative * MvPolynomial.X 0) +
      MvPolynomial.C N.derivative) = scalarJet2 d' * forward2Gen (H.map point) lift (MvPolynomial.X 1) := by
    simp only [jetMap2, scalarJet2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.derivative_map, hh_map, hN1, hfy1]
    ring
  have hy2 : jetMap2 s (scalarJet2 d * (MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))) * MvPolynomial.X 2 +
      MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))).derivative * MvPolynomial.X 1 +
      MvPolynomial.C (hasse2 (H.map (MvPolynomial.C (σ := Fin 2)))) * MvPolynomial.X 0) +
      MvPolynomial.C (hasse2 N)) = scalarJet2 d' * forward2Gen (H.map point) lift (MvPolynomial.X 2) := by
    simp only [jetMap2, scalarJet2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.derivative_map, ← hasse2_map,
      hh_map, hN2, hfy2]
    ring
  dsimp only [s] at hy0 hy1 hy2
  simp only [map_mul, map_pow, hy0, hy1, hy2]
  have hdmap : jetMap2 (seedAt2 point) (scalarJet2 d) = scalarJet2 d' := by simp [jetMap2, scalarJet2, d', s]
  have hCmap : jetMap2 (seedAt2 point) (MvPolynomial.C ((P.coeff e).map (MvPolynomial.map (Polynomial.C (R := L))))) =
      MvPolynomial.C (((P.coeff e).map (MvPolynomial.map (Polynomial.C (R := L)))).map s) := by
    simp [jetMap2, s]
  rw [hdmap, hCmap, mul_pow, mul_pow, mul_pow]
  have hpow : scalarJet2 d' ^ (B - grade2 e) * scalarJet2 d' ^ e 0 *
      scalarJet2 d' ^ e 1 * scalarJet2 d' ^ e 2 = scalarJet2 d' ^ B := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; unfold grade2 at hge ⊢; omega
  rw [← hpow]; ring

private abbrev Row2 := (Fin 3 →₀ ℕ) × ℕ × Exponent

private def readRow2 {R : Type} [CommRing R] (Q : TrueSource2 R) (G : Polynomial (Seed R))
    (r : Row2) : R :=
  (((Q.coeff r.1) %ₘ G).coeff r.2.1).coeff r.2.2

private def rowsOfColumn2 (Q : TrueSource2 Parameter) (G : Polynomial (Seed Parameter)) :
    Finset Row2 :=
  Q.support.biUnion fun e =>
    let p := Q.coeff e %ₘ G
    p.support.biUnion fun a => (p.coeff a).support.image fun u => (e, a, u)

private theorem mem_rowsOfColumn2 (Q : TrueSource2 Parameter) (G : Polynomial (Seed Parameter))
    (r : Row2) (hr : readRow2 Q G r ≠ 0) : r ∈ rowsOfColumn2 Q G := by
  obtain ⟨e, a, u⟩ := r
  refine Finset.mem_biUnion.mpr ⟨e, MvPolynomial.mem_support_iff.mpr ?_, ?_⟩
  · intro h; exact hr (by simp [readRow2, h])
  refine Finset.mem_biUnion.mpr ⟨a, Polynomial.mem_support_iff.mpr ?_, ?_⟩
  · intro h; exact hr (by simp [readRow2, h])
  exact Finset.mem_image.mpr ⟨u, MvPolynomial.mem_support_iff.mpr hr, rfl⟩

private theorem readRow2_map {F : Type} [Field F] (point : Parameter →+* F)
    (Q : TrueSource2 Parameter) {G : Polynomial (Seed Parameter)} (hG : G.Monic) (r : Row2) :
    readRow2 (mapSource2 point Q) (G.map (MvPolynomial.map point)) r = point (readRow2 Q G r) := by
  simp only [readRow2, mapSource2, jetMap2, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
    ← Polynomial.map_modByMonic (MvPolynomial.map point) hG, Polynomial.coeff_map,
    MvPolynomial.coeff_map]

private def readRow2Linear {F : Type} [Field F] (G : Polynomial (Seed F)) (r : Row2) :
    TrueSource2 F →ₗ[F] F :=
  (MvPolynomial.lcoeff F r.2.2).comp <|
    ((Polynomial.lcoeff (Seed F) r.2.1).restrictScalars F).comp <|
    ((Polynomial.modByMonicHom G).restrictScalars F).comp <|
    ((MvPolynomial.lcoeff (Polynomial (Seed F)) r.1).restrictScalars F)

private theorem readRow2_sum {F ι : Type} [Field F] [Fintype ι]
    (Q : ι → TrueSource2 F) (v : ι → F) (G : Polynomial (Seed F)) (r : Row2) :
    readRow2 (∑ k, v k • Q k) G r = ∑ k, v k * readRow2 (Q k) G r := by
  change readRow2Linear G r (∑ k, v k • Q k) = ∑ k, v k • readRow2Linear G r (Q k)
  simp only [map_sum, map_smul]

private theorem dvd_iff_read2 {F : Type} [Field F] (Q : TrueSource2 F)
    {G : Polynomial (Seed F)} (hG : G.Monic) :
    (MvPolynomial.C (G.map (algebraMap (Seed F) (SeedFrac F))) : JetPolys2 (SeedFrac F)) ∣
      jetMap2 (algebraMap (Seed F) (SeedFrac F)) Q ↔ ∀ r, readRow2 Q G r = 0 := by
  let f := algebraMap (Seed F) (SeedFrac F)
  have h : (MvPolynomial.C (G.map f) : JetPolys2 (SeedFrac F)) ∣ jetMap2 f Q ↔
      ∀ e, Q.coeff e %ₘ G = 0 := by
    simp only [MvPolynomial.C_dvd_iff_dvd_coeff, jetMap2, MvPolynomial.coeff_map,
      Polynomial.coe_mapRingHom]
    apply forall_congr'; intro e
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hG.map f), ← Polynomial.map_modByMonic f hG,
      Polynomial.map_eq_zero_iff (IsFractionRing.injective (Seed F) (SeedFrac F))]
  rw [h]
  constructor
  · intro hz r; simp [readRow2, hz]
  · intro hz e
    apply Polynomial.ext; intro a; rw [Polynomial.coeff_zero]
    apply MvPolynomial.ext; intro u
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact hz (e, a, u)

private theorem matrix_of_columns2 {ι : Type} [Fintype ι]
    (Q : ι → TrueSource2 Parameter) (G : Polynomial (Seed Parameter)) (hG : G.Monic) :
    ∃ n : ℕ, ∃ M : Matrix (Fin n) ι Parameter,
      ∀ (F : Type) [Field F] (point : Parameter →+* F) (v : ι → F),
        (M.map point).mulVec v = 0 ↔
          (MvPolynomial.C (G.map (seedAt2 point)) : JetPolys2 (SeedFrac F)) ∣
            ∑ k, v k • jetMap2 (seedAt2 point) (Q k) := by
  classical
  let rows := Finset.univ.biUnion fun k => rowsOfColumn2 (Q k) G
  let eqv : Fin rows.card ≃ ↥rows := (Fintype.equivFinOfCardEq (Fintype.card_coe rows)).symm
  let M : Matrix (Fin rows.card) ι Parameter := fun r k => readRow2 (Q k) G (eqv r).val
  refine ⟨rows.card, M, ?_⟩
  intro F _ point v
  let inc := algebraMap (Seed F) (SeedFrac F)
  let incAlg : TrueSource2 F →ₐ[F] JetPolys2 (SeedFrac F) :=
    MvPolynomial.mapAlgHom (Polynomial.mapAlgHom (IsScalarTower.toAlgHom F (Seed F) (SeedFrac F)))
  let G' := G.map (MvPolynomial.map point)
  let Q' : ι → TrueSource2 F := fun k => mapSource2 point (Q k)
  let q := ∑ k, v k • Q' k
  have hcomp (k : ι) : incAlg (Q' k) = jetMap2 (seedAt2 point) (Q k) := by
    apply MvPolynomial.ext; intro e
    apply Polynomial.ext; intro a
    simp only [incAlg, Q', mapSource2, jetMap2, MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map,
      Polynomial.coe_mapRingHom, Polynomial.coeff_map, seedAt2, RingHom.comp_apply]
    change (Polynomial.map (algebraMap (Seed F) (SeedFrac F))
        (Polynomial.map (MvPolynomial.map point) ((Q k).coeff e))).coeff a = _
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
  have hq : jetMap2 inc q = ∑ k, v k • jetMap2 (seedAt2 point) (Q k) := by
    change incAlg (∑ k, v k • Q' k) = _
    simp only [map_sum, map_smul, hcomp]
  rw [← hq, ← Polynomial.map_map (MvPolynomial.map point) inc, dvd_iff_read2 q (hG.map _)]
  have hread (r : Row2) : readRow2 q G' r = ∑ k, v k * point (readRow2 (Q k) G r) := by
    rw [readRow2_sum]
    simp only [Q', G', readRow2_map point _ hG]
  have heval (r : Fin rows.card) : ((M.map point).mulVec v) r = readRow2 q G' (eqv r).val := by
    rw [hread]
    change ∑ k, point (readRow2 (Q k) G (eqv r).val) * v k = _
    simp only [mul_comm]
  change (M.map point).mulVec v = 0 ↔ ∀ r, readRow2 q G' r = 0
  constructor
  · intro hv r
    by_cases hr : r ∈ rows
    · have he := congrFun hv (eqv.symm ⟨r, hr⟩)
      rw [heval] at he
      simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using he
    · rw [hread]
      apply Finset.sum_eq_zero; intro k _
      have hz : readRow2 (Q k) G r = 0 := by
        by_contra hn
        exact hr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, mem_rowsOfColumn2 _ _ _ hn⟩)
      rw [hz, map_zero, mul_zero]
  · intro hv
    funext r
    exact (heval r).trans (hv (eqv r).val)

private theorem deformation_matrix2 {h B J U : ℕ} {D : PoleData h} {Crt : CRTLift D}
    (E : RegularDeformation D Crt) (ι : Type) [Fintype ι] (P : ι → Source2)
    (hP : ∀ k, Shaped2 B J U (P k)) :
    ∃ n : ℕ, ∃ M : Matrix (Fin n) ι Parameter,
      (∀ v : ι → L, (M.map specialPoint).mulVec v = 0 ↔
        PoleTest2 B J (poleProduct D) (crtPolynomial Crt) (Fintype.linearCombination L P v)) ∧
      ∀ v : ι → GenericField, (M.map genericPoint).mulVec v = 0 ↔
        PoleTest2 B J (E.H.map genericPoint) (liftAt genericPoint E.num E.den)
          (Fintype.linearCombination GenericField
            (fun k => mapSource2 (genericPoint.comp (Polynomial.C (R := L))) (P k)) v) := by
  classical
  let G := (E.H.map (MvPolynomial.C (σ := Fin 2))) ^ (B + J)
  obtain ⟨n, M, hM⟩ := matrix_of_columns2 (fun k => clearedFwd2 B E.H E.num E.den (P k)) G
    ((E.monic.map _).pow _)
  have fibre {F : Type} [Field F] (point : Parameter →+* F)
      (hd : MvPolynomial.map point E.den ≠ 0) (v : ι → F) :
      (M.map point).mulVec v = 0 ↔
        PoleTest2 B J (E.H.map point) (liftAt point E.num E.den)
          (Fintype.linearCombination F
            (fun k => mapSource2 (point.comp (Polynomial.C (R := L))) (P k)) v) := by
    let f := forward2Gen (E.H.map point) (liftAt point E.num E.den)
    let d := scalarJet2 (seedAt2 point E.den)
    have hu : IsUnit d := by
      have hn : seedAt2 point E.den ≠ 0 := by
        intro hz
        exact hd (IsFractionRing.injective (Seed F) (SeedFrac F) (hz.trans (map_zero _).symm))
      exact ((isUnit_iff_ne_zero.mpr hn).map Polynomial.C).map MvPolynomial.C
    rw [hM F point v]
    simp only [clearedFwd2_specializes point E.H E.num E.den hd (hP _)]
    have hsum : (∑ k, v k • (d ^ B * f (mapSource2 (point.comp (Polynomial.C (R := L))) (P k)))) =
        d ^ B * f (Fintype.linearCombination F
          (fun k => mapSource2 (point.comp (Polynomial.C (R := L))) (P k)) v) := by
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    have hG : G.map (seedAt2 point) =
        ((E.H.map point).map (algebraMap F (SeedFrac F))) ^ (B + J) := by
      simp only [G, Polynomial.map_pow, Polynomial.map_map]
      congr 1; apply congrArg (fun φ => E.H.map φ)
      apply Polynomial.ringHom_ext
      · intro x
        simp [seedAt2, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
      · simp [seedAt2, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
    rw [hsum, (hu.pow B).dvd_mul_left, hG]
    rfl
  refine ⟨n, M, ?_, fibre genericPoint E.genericDen⟩
  intro v
  have hpoint : specialPoint.comp (Polynomial.C (R := L)) = RingHom.id L := by
    ext a; simp [specialPoint]
  have hmap (Q : Source2) : mapSource2 (RingHom.id L) Q = Q := by
    apply MvPolynomial.ext; intro e
    apply Polynomial.ext; intro a
    simp only [mapSource2, jetMap2, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, MvPolynomial.map_id]
  simpa only [E.specialH, E.specialLift, hpoint, hmap] using fibre specialPoint E.specialDen v

private abbrev ScalarRow2 (h B J U : ℕ) :=
  Σ _t : Fin (2 * h), Σ r : LocalPoleIndex2 B J, Fin (triangle U + (U + 1) * (B - r.1.val))

private theorem scalarRow2_card_eq (h B J U : ℕ) :
    Fintype.card (ScalarRow2 h B J U) =
      poleCredit2 h B J U + 2 * h * (U + 1) * poleMoment2 B J := by
  simp only [ScalarRow2, Fintype.card_sigma, Fintype.card_fin]
  have hinner : ∑ r : LocalPoleIndex2 B J, (triangle U + (U + 1) * (B - r.1.val)) =
      poleRows2 B J * triangle U + (U + 1) * poleMoment2 B J := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      card_localPoleIndex2, sum_degree_localPoleIndex2, smul_eq_mul]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold poleCredit2; ring

private theorem simple_rank_le2 {F ι : Type} [Field F] [Fintype ι] {h B J U : ℕ}
    {H : Polynomial F} {lift : Polynomial (SeedFrac F)} (G : SimplePoles h H lift)
    (P : ι → TrueSource2 F) (hP : ∀ k, Shaped2 B J U (P k)) {n : ℕ}
    (M : Matrix (Fin n) ι F)
    (hM : ∀ v, M.mulVec v = 0 ↔ PoleTest2 B J H lift (Fintype.linearCombination F P v)) :
    M.rank ≤ poleCredit2 h B J U + 2 * h * (U + 1) * poleMoment2 B J := by
  classical
  have hread (t : Fin (2 * h)) (r : LocalPoleIndex2 B J) :=
    seedWindow_read F U (B - r.1.val) (G.side t)
  choose read hread using hread
  let f : (ι → F) →ₗ[F] (ScalarRow2 h B J U → F) :=
    LinearMap.pi fun x =>
      ((LinearMap.proj x.2.2).comp (read x.1 x.2.1)).comp
        ((localProbe2 B J (G.root x.1) (G.side x.1) (G.a x.1) (G.b x.1) (G.c x.1) x.2.1).comp
          (Fintype.linearCombination F P))
  have hker : LinearMap.ker f ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply (hM v).mpr
    apply poleTest2_of_local B J G
    intro t
    have hv' := shaped2_combination hP v
    apply local_pole_tests2 B J U H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
      (G.vanishes t) (G.b_ne t) (G.centre t) hv'
    intro r
    apply hread t r _ (localProbe2_window (G.root t) (G.side t) (G.a t) (G.b t) (G.c t) r hv')
    funext k
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨t, r, k⟩
  have hn := Submodule.finrank_mono hker
  have hr : Module.finrank F (LinearMap.range f) ≤
      poleCredit2 h B J U + 2 * h * (U + 1) * poleMoment2 B J := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [Module.finrank_pi, scalarRow2_card_eq]
  have hf := f.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

/-- Parametric pole-cancellation rank bound for the Order-2 CRT pole bank. -/
theorem pole_bound2 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (m B J U W : ℕ) :
    Module.finrank L (contacted2 h word m B J U W) ≤
      poleCredit2 h B J U + 2 * h * (U + 1) * poleMoment2 B J +
        Module.finrank L (complete2 Crt word m B J U W) := by
  classical
  obtain ⟨E, _⟩ := KoalaRectPole.balanced_deformation hpos hchar D Crt
  let A := contacted2 h word m B J U W
  haveI : Module.Finite L A := contacted2_finite h word m B J U W
  let d := Module.finrank L A
  let basis := Module.finBasis L A
  let P : Fin d → Source2 := fun k => basis k
  have hP (k : Fin d) : Shaped2 B J U (P k) := contacted2_shaped2 (basis k).property
  obtain ⟨n, M, hspecial, hgeneric⟩ := deformation_matrix2 E (Fin d) P hP
  let embed := genericPoint.comp (Polynomial.C (R := L))
  have hgen := simple_rank_le2 E.genericPoles
    (fun k => mapSource2 embed (P k)) (fun k => shaped2_map embed (hP k)) _ hgeneric
  have hrank := (specialization_rank_le M).trans hgen
  let f := (M.map specialPoint).mulVecLin
  have hf : ∀ v : Fin d → L,
      Fintype.linearCombination L P v = ((basis.equivFun.symm v : A) : Source2) := by
    intro v
    rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
    symm
    simpa only [map_smul, Submodule.subtype_apply, P] using
      map_sum A.subtype (fun k => v k • basis k) Finset.univ
  have hker_le : Module.finrank L (LinearMap.ker f) ≤
      Module.finrank L (complete2 Crt word m B J U W) := by
    let g : LinearMap.ker f →ₗ[L] complete2 Crt word m B J U W :=
      { toFun := fun v =>
          ⟨((basis.equivFun.symm v.1 : A) : Source2),
            (basis.equivFun.symm v.1).property,
            (poleTest2_iff_mem_poleSpace2 Crt _).mp (by
              rw [← hf v.1]
              exact (hspecial v.1).mp (LinearMap.mem_ker.mp v.2))⟩
        map_add' := fun u v => by
          apply Subtype.ext
          change ((basis.equivFun.symm (u.1 + v.1) : A) : Source2) = _
          rw [map_add]; rfl
        map_smul' := fun c v => by
          apply Subtype.ext
          change ((basis.equivFun.symm (c • v.1) : A) : Source2) = _
          rw [map_smul]; rfl }
    have hinj : Function.Injective g := by
      intro u v huv
      apply Subtype.ext
      apply basis.equivFun.symm.injective
      apply Subtype.ext
      exact congrArg (fun x : complete2 Crt word m B J U W => (x : Source2)) huv
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hdim := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  change d ≤ _
  have hrf : Module.finrank L (LinearMap.range f) = (M.map specialPoint).rank := rfl
  omega

/-- Closed-form summary moments for evaluating `rawSlotVolume2` linearly in `h`. -/
def sumSlots2 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ r ∈ Finset.range (min J (2 * q) + 1), slotCount2 q r

def sumOrd2 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ r ∈ Finset.range (min J (2 * q) + 1), slotCount2 q r * r

def sumDeg2 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ r ∈ Finset.range (min J (2 * q) + 1), slotCount2 q r * q

/-- Sum of `e 1 + e 2` over all `(e 0, e 1, e 2)` with `grade2 e ≤ B` and `jetOrder2 e ≤ J`. -/
def sumJetBC2 (B J : ℕ) : ℕ :=
  ∑ e ∈ jetExpFinset B J, (e 1 + e 2)

/-- Computable formula for `sumJetBC2 B J`. -/
def sumJetBC2Formula (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ e2 ∈ Finset.range (min q (J / 2) + 1),
    ∑ e1 ∈ Finset.range (min (q - e2) (J - 2 * e2) + 1), (e1 + e2)

theorem sumJetBC2_eq_formula (B J : ℕ) : sumJetBC2 B J = sumJetBC2Formula B J := by
  have hpart : jetExpFinset B J =
      (Finset.range (B + 1)).biUnion fun q =>
        (Finset.range (min q (J / 2) + 1)).biUnion fun e2 =>
          (Finset.range (min (q - e2) (J - 2 * e2) + 1)).image fun e1 =>
            Finsupp.equivFunOnFinite.symm ![q - e1 - e2, e1, e2] := by
    ext e
    simp only [mem_jetExpFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hq, hr⟩
      refine ⟨grade2 e, by omega, e 2, ?_, e 1, ?_, ?_⟩
      · unfold grade2 at hq ⊢; unfold jetOrder2 at hr; omega
      · unfold grade2 at hq ⊢; unfold jetOrder2 at hr; omega
      · ext j; fin_cases j <;> simp [grade2] <;> omega
    · rintro ⟨q, hq, e2, he2, e1, he1, rfl⟩
      constructor
      · unfold grade2; simp; omega
      · unfold jetOrder2; simp; omega
  unfold sumJetBC2 sumJetBC2Formula
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro e2 _
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro e1 _; simp
      · intro a _ b _ h
        simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
    · intro a _ b _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
      exact hne (by simpa using (congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq).symm)
  · intro q1 hq1 q2 hq2 hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨e2, he2, e1, he1, rfl⟩ := h1
    obtain ⟨e2', he2', e1', he1', heq⟩ := h2
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
    have h1' := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
    have h2' := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
    simp at h0 h1' h2'
    omega

theorem rawSlotVolume2_eq {h B J W : ℕ} (hw : rawWidthCond2 h B J W) :
    rawSlotVolume2 h B J W + (131071 - h) * sumDeg2 B J =
      (W + 1) * sumSlots2 B J + sumOrd2 B J := by
  unfold rawSlotVolume2 sumDeg2 sumSlots2 sumOrd2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro q hq
  have hqle : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r hr
  have hrle : r ≤ min J (2 * q) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hle := hw q hqle r hrle
  have hsub : slotCount2 q r * (W + 1 + r - q * (131071 - h)) +
      slotCount2 q r * (q * (131071 - h)) = slotCount2 q r * (W + 1 + r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  calc slotCount2 q r * (W + 1 + r - q * (131071 - h)) + (131071 - h) * (slotCount2 q r * q)
      = slotCount2 q r * (W + 1 + r - q * (131071 - h)) + slotCount2 q r * (q * (131071 - h)) := by ring
    _ = slotCount2 q r * (W + 1 + r) := hsub
    _ = (W + 1) * slotCount2 q r + slotCount2 q r * r := by ring

end

end Koala6971.Order2.Seal83

namespace Koala6979.Solve09.Order2Peel

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly PoleData CRTLift nodeL)
open Koala6971.Order2 Koala6971.Order2.Seal83
open Koala6979.Solve09.Euler
open Koala6979.Solve09 (contact_rank_le rankCap)
open scoped Polynomial BigOperators

noncomputable section

/-! ### 1. Seed-Coefficient Slicing `Source2 →ₗ[L] JetPoly 2 L` and Commutation -/

/-- Extract the coefficient of seed monomial `u : Fin 2 →₀ ℕ` from each `X`-coefficient of
`p : Polynomial SeedPoly`. -/
def polySeedSlice (u : Fin 2 →₀ ℕ) : Polynomial SeedPoly →ₗ[L] Polynomial L where
  toFun p := ∑ a ∈ p.support, Polynomial.monomial a ((p.coeff a).coeff u)
  map_add' p q := by
    classical
    ext a
    have hc (r : Polynomial SeedPoly) :
        (∑ k ∈ r.support, Polynomial.monomial k ((r.coeff k).coeff u)).coeff a =
          (r.coeff a).coeff u := by
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      by_cases ha : a ∈ r.support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp ha]; simp
        · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb); simp [hba]
    change (∑ k ∈ (p + q).support, Polynomial.monomial k (((p + q).coeff k).coeff u)).coeff a =
      (∑ k ∈ p.support, Polynomial.monomial k ((p.coeff k).coeff u)).coeff a +
        (∑ k ∈ q.support, Polynomial.monomial k ((q.coeff k).coeff u)).coeff a
    rw [hc (p + q), hc p, hc q, Polynomial.coeff_add]
    exact Finsupp.add_apply _ _ _
  map_smul' c p := by
    classical
    ext a
    have hc (r : Polynomial SeedPoly) :
        (∑ k ∈ r.support, Polynomial.monomial k ((r.coeff k).coeff u)).coeff a =
          (r.coeff a).coeff u := by
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      by_cases ha : a ∈ r.support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp ha]; simp
        · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb); simp [hba]
    simp only [RingHom.id_apply]
    change (∑ k ∈ (c • p).support, Polynomial.monomial k (((c • p).coeff k).coeff u)).coeff a =
      (c • ∑ k ∈ p.support, Polynomial.monomial k ((p.coeff k).coeff u)).coeff a
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hc (c • p), hc p,
      AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]

theorem coeff_polySeedSlice (u : Fin 2 →₀ ℕ) (p : Polynomial SeedPoly) (a : ℕ) :
    (polySeedSlice u p).coeff a = (p.coeff a).coeff u := by
  classical
  change (∑ k ∈ p.support, Polynomial.monomial k ((p.coeff k).coeff u)).coeff a =
    (p.coeff a).coeff u
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases ha : a ∈ p.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp ha]; simp
    · intro b hb; have hba : b ≠ a := fun h => ha (h ▸ hb); simp [hba]

/-- Extract the coefficient of seed monomial `u : Fin 2 →₀ ℕ` from every `(e, a)` slot of
`P : Source2`, landing in `JetPoly 2 L`. -/
def seedSlice2 (u : Fin 2 →₀ ℕ) : Source2 →ₗ[L] JetPoly 2 L where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e (polySeedSlice u (P.coeff e))
  map_add' P Q := by
    classical
    apply MvPolynomial.ext
    intro e
    have hc (R : Source2) :
        (∑ d ∈ R.support, MvPolynomial.monomial d (polySeedSlice u (R.coeff d))).coeff e =
          polySeedSlice u (R.coeff e) := by
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ R.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hbe; simp [hbe]
        · intro h; exact absurd he h
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
        · intro b hb; have hbe : b ≠ e := fun h => he (h ▸ hb); simp [hbe]
    have hadd_r :
        (∑ d ∈ P.support, MvPolynomial.monomial d (polySeedSlice u (P.coeff d)) +
          ∑ d ∈ Q.support, MvPolynomial.monomial d (polySeedSlice u (Q.coeff d))).coeff e =
        (∑ d ∈ P.support, MvPolynomial.monomial d (polySeedSlice u (P.coeff d))).coeff e +
          (∑ d ∈ Q.support, MvPolynomial.monomial d (polySeedSlice u (Q.coeff d))).coeff e :=
      Finsupp.add_apply _ _ _
    have hadd_pq : (P + Q).coeff e = P.coeff e + Q.coeff e := Finsupp.add_apply _ _ _
    rw [hadd_r, hc (P + Q), hc P, hc Q, hadd_pq, map_add]
  map_smul' c P := by
    classical
    apply MvPolynomial.ext
    intro e
    have hc (R : Source2) :
        (∑ d ∈ R.support, MvPolynomial.monomial d (polySeedSlice u (R.coeff d))).coeff e =
          polySeedSlice u (R.coeff e) := by
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ R.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hbe; simp [hbe]
        · intro h; exact absurd he h
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
        · intro b hb; have hbe : b ≠ e := fun h => he (h ▸ hb); simp [hbe]
    let S : JetPoly 2 L := ∑ d ∈ P.support, MvPolynomial.monomial d (polySeedSlice u (P.coeff d))
    have hsmul_r : (c • S).coeff e = c • S.coeff e := by
      ext a
      have hcc : c • S = MvPolynomial.C (Polynomial.C c) * S := by
        rw [← MvPolynomial.smul_eq_C_mul]
        apply MvPolynomial.ext; intro d
        simp [Polynomial.smul_eq_C_mul]
      rw [hcc, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    have hsmul_p : (c • P).coeff e = c • P.coeff e := by
      ext a v
      change coeffAt2 (c • P) e a v = ((c • P.coeff e).coeff a).coeff v
      rw [coeffAt2_smul, AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_smul, smul_eq_mul,
        coeffAt2]
    simp only [RingHom.id_apply]
    change (∑ d ∈ (c • P).support, MvPolynomial.monomial d (polySeedSlice u ((c • P).coeff d))).coeff e =
      (c • S).coeff e
    rw [hsmul_r, hc (c • P), hsmul_p, map_smul]
    exact congrArg (c • ·) (hc P).symm

theorem jetCoeff_seedSlice2 (u : Fin 2 →₀ ℕ) (P : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    jetCoeff (seedSlice2 u P) e a = coeffAt2 P e a u := by
  classical
  unfold jetCoeff coeffAt2
  have hc : (seedSlice2 u P).coeff e = polySeedSlice u (P.coeff e) := by
    change (∑ d ∈ P.support, MvPolynomial.monomial d (polySeedSlice u (P.coeff d))).coeff e = _
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hbe; simp [hbe]
      · intro h; exact absurd he h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
      · intro b hb; have hbe : b ≠ e := fun h => he (h ▸ hb); simp [hbe]
  rw [hc, coeff_polySeedSlice]

/-- Canonical `L`-algebra map `Polynomial L →ₐ[L] Polynomial SeedPoly` lifting coefficients via `MvPolynomial.C`. -/
private def liftPolyL : Polynomial L →ₐ[L] Polynomial SeedPoly where
  toRingHom := Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly)
  commutes' c := by
    change Polynomial.map (MvPolynomial.C : L →+* SeedPoly) (Polynomial.C c) =
      Polynomial.C (MvPolynomial.C c)
    exact Polynomial.map_C _

/-- Canonical `L`-algebra embedding `JetPoly 2 L →ₐ[L] Source2` sending scalar `c : L` to
constant seed `MvPolynomial.C c : SeedPoly`. -/
def liftJet2 : JetPoly 2 L →ₐ[L] Source2 :=
  MvPolynomial.mapAlgHom (R := L) liftPolyL

private theorem coeffAt2_C_C_mul_liftJet2 (s : SeedPoly) (Q : JetPoly 2 L)
    (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) :
    coeffAt2 (MvPolynomial.C (Polynomial.C s) * liftJet2 Q) e a u =
      s.coeff u * jetCoeff Q e a := by
  unfold coeffAt2 jetCoeff liftJet2 liftPolyL
  rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  change (s * ((MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly)) Q).coeff e).coeff a).coeff u = _
  rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    mul_comm s, MvPolynomial.coeff_C_mul, mul_comm]

private theorem seedSlice2_C_C_mul_liftJet2 (u : Fin 2 →₀ ℕ) (s : SeedPoly) (Q : JetPoly 2 L) :
    seedSlice2 u (MvPolynomial.C (Polynomial.C s) * liftJet2 Q) = (s.coeff u) • Q := by
  apply MvPolynomial.ext; intro e
  ext a
  change jetCoeff (seedSlice2 u (MvPolynomial.C (Polynomial.C s) * liftJet2 Q)) e a =
    jetCoeff ((s.coeff u) • Q) e a
  rw [jetCoeff_seedSlice2, coeffAt2_C_C_mul_liftJet2, jetCoeff_smul]

private theorem atPhysical2_comp_liftJet2 (x r : L) (Q : JetPoly 2 L) :
    atPhysical2 x r (liftJet2 Q) = liftJet2 (atPhysical 2 x r Q) := by
  change ((atPhysical2 x r).comp liftJet2) Q = (liftJet2.comp (atPhysical 2 x r)) Q
  congr 1
  apply MvPolynomial.algHom_ext'
  · apply Polynomial.algHom_ext
    change atPhysical2 x r (liftJet2 (MvPolynomial.C Polynomial.X)) =
      liftJet2 (atPhysical 2 x r (MvPolynomial.C Polynomial.X))
    have hL : liftJet2 (MvPolynomial.C Polynomial.X) = MvPolynomial.C (Polynomial.X (R := SeedPoly)) := by
      change MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly))
        (MvPolynomial.C Polynomial.X) = _
      rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X]
    have hA1 : atPhysical2 x r (MvPolynomial.C (Polynomial.X (R := SeedPoly))) =
        MvPolynomial.C (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x)) := by
      simp [atPhysical2]
    have hA2 : atPhysical 2 x r (MvPolynomial.C Polynomial.X) =
        MvPolynomial.C (Polynomial.X + Polynomial.C x) := by
      simp [atPhysical, rawShift, backShiftMap, MvPolynomial.algebraMap_eq]
    rw [hL, hA1, hA2]
    change MvPolynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C x)) =
      MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly))
        (MvPolynomial.C (Polynomial.X + Polynomial.C x))
    rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
  · intro j
    change atPhysical2 x r (liftJet2 (MvPolynomial.X j)) =
      liftJet2 (atPhysical 2 x r (MvPolynomial.X j))
    have hLX : liftJet2 (MvPolynomial.X j) = MvPolynomial.X j := by
      simp [liftJet2]
    rw [hLX]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
    · have h1 : atPhysical2 x r (MvPolynomial.X 0) =
          MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
            MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 := by
        simp [atPhysical2]
      have h2 : atPhysical 2 x r (MvPolynomial.X 0) =
          MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0 +
            MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 := by
        simp only [atPhysical, rawShift, backShiftMap, backShiftCoeff, AlgHom.comp_apply,
          AlgHom.coe_restrictScalars', MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X,
          MvPolynomial.aeval_X, Fin.cases_zero, map_add, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two, pow_zero, pow_one, one_mul, neg_mul,
          map_neg, map_pow]
        ring
      rw [h1, h2]
      have hmapC (p : Polynomial L) :
          liftJet2 (MvPolynomial.C p) = MvPolynomial.C (p.map (MvPolynomial.C : L →+* SeedPoly)) := by
        change MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly)) (MvPolynomial.C p) = _
        rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom]
      rw [map_sub, map_add, map_add, map_mul, map_mul, hmapC, hmapC, hmapC]
      simp only [Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, liftJet2,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
    · have h1 : atPhysical2 x r (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [atPhysical2]
      have h2 : atPhysical 2 x r (MvPolynomial.X 1) = MvPolynomial.X 1 := by
        change backShiftMap 2 L (rawShift 2 x r (MvPolynomial.X (0 : Fin 2).succ)) =
          MvPolynomial.X (0 : Fin 2).succ
        simp only [rawShift, backShiftMap, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, MvPolynomial.aeval_X, Fin.cases_succ]
      rw [h1, h2]; simp [liftJet2]
    · have h1 : atPhysical2 x r (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [atPhysical2]
      have h2 : atPhysical 2 x r (MvPolynomial.X 2) = MvPolynomial.X 2 := by
        change backShiftMap 2 L (rawShift 2 x r (MvPolynomial.X (1 : Fin 2).succ)) =
          MvPolynomial.X (1 : Fin 2).succ
        simp only [rawShift, backShiftMap, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, MvPolynomial.aeval_X, Fin.cases_succ]
      rw [h1, h2]; simp [liftJet2]

/-- **Exact Seed-Slice Commutation (`seedSlice2_atPhysical2`):**
`atPhysical2 x r` acts purely on `(X, y₀, y₁, y₂)` and therefore commutes with extracting any
seed-monomial slice `u : Fin 2 →₀ ℕ`. -/
theorem seedSlice2_atPhysical2 (u : Fin 2 →₀ ℕ) (x r : L) (P : Source2) :
    seedSlice2 u (atPhysical2 x r P) = atPhysical 2 x r (seedSlice2 u P) := by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | monomial e p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add (MvPolynomial.monomial e), map_add, map_add, map_add, map_add, h₁, h₂]
    | monomial a s =>
      have hfac : MvPolynomial.monomial e (Polynomial.monomial a s) =
          MvPolynomial.C (Polynomial.C s) * liftJet2 (jetMon L e a) := by
        apply MvPolynomial.ext; intro e'
        ext a' v
        change (((MvPolynomial.monomial e (Polynomial.monomial a s)).coeff e').coeff a').coeff v =
          coeffAt2 (MvPolynomial.C (Polynomial.C s) * liftJet2 (jetMon L e a)) e' a' v
        rw [coeffAt2_C_C_mul_liftJet2]
        unfold jetMon jetCoeff
        rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases he : e = e'
        · subst he
          simp only [ite_true, Polynomial.coeff_monomial]
          by_cases ha : a = a'
          · subst ha; simp
          · simp [ha]
        · simp [he]
      have hat_C : atPhysical2 x r (MvPolynomial.C (Polynomial.C s)) =
          MvPolynomial.C (Polynomial.C s) := by
        simp [atPhysical2]
      rw [hfac, map_mul, hat_C, atPhysical2_comp_liftJet2, seedSlice2_C_C_mul_liftJet2,
        seedSlice2_C_C_mul_liftJet2, map_smul]

/-! ### 2. `rankCap`-Powered Physical Codimension and Telescoping Bank Supply -/

private theorem grade_eq_grade2 (e : Fin 3 →₀ ℕ) : grade e = grade2 e := by
  simp [grade, grade2, Fin.sum_univ_three, add_assoc]

private theorem jetIdx_eq_jetOrder2 (e : Fin 3 →₀ ℕ) : jetIdx e = jetOrder2 e := by
  simp [jetIdx, jetOrder2, Fin.sum_univ_three]

theorem seedSlice2_mem_boxSpace {h B J U W : ℕ} (u : Fin 2 →₀ ℕ) {P : Source2}
    (hP : P ∈ ambient2 h B J U W) : seedSlice2 u P ∈ BoxSpace 2 B J L := by
  intro e he
  have hne : (seedSlice2 u P).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have ⟨a, ha⟩ : ∃ a, jetCoeff (seedSlice2 u P) e a ≠ 0 := by
    by_contra! h0
    apply hne
    ext a
    exact h0 a
  rw [jetCoeff_seedSlice2] at ha
  have hel : trueEligible2 h B J U W e a u := by
    by_contra hnot
    exact ha (hP e a u hnot)
  rw [grade_eq_grade2, jetIdx_eq_jetOrder2]
  exact ⟨hel.1, hel.2.1⟩

private theorem totalDegree_backShiftMap_le (R : JetPoly 2 L) :
    (backShiftMap 2 L R).totalDegree ≤ R.totalDegree := by
  have hX (i : Fin 3) : (MvPolynomial.X i : JetPoly 2 L).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_X]
  have hCmul (p : Polynomial L) (Q : JetPoly 2 L) :
      (MvPolynomial.C p * Q).totalDegree ≤ Q.totalDegree := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
  have hvar (i : Fin 3) :
      (backShiftMap 2 L (MvPolynomial.X i)).totalDegree ≤ 1 := by
    fin_cases i
    · simp only [backShiftMap, backShiftCoeff, MvPolynomial.aeval_X,
        Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hX 0) ?_)
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((hCmul _ _).trans (hX 1)) ((hCmul _ _).trans (hX 2)))
    · simp only [backShiftMap, MvPolynomial.aeval_X]; exact hX 1
    · simp only [backShiftMap, MvPolynomial.aeval_X]; exact hX 2
  have hmon (e : Fin 3 →₀ ℕ) (p : Polynomial L) :
      (backShiftMap 2 L (MvPolynomial.monomial e p)).totalDegree ≤ grade e := by
    rw [MvPolynomial.monomial_eq, map_mul]
    have hCp : backShiftMap 2 L (MvPolynomial.C p) = MvPolynomial.C p := by
      simp [backShiftMap, MvPolynomial.algebraMap_eq]
    rw [hCp]
    refine (hCmul p _).trans ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_three]
    simp only [map_pow]
    have h0 : (backShiftMap 2 L (MvPolynomial.X 0) ^ e 0).totalDegree ≤ e 0 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 0) (hvar 0))
    have h1 : (backShiftMap 2 L (MvPolynomial.X 1) ^ e 1).totalDegree ≤ e 1 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 1) (hvar 1))
    have h2 : (backShiftMap 2 L (MvPolynomial.X 2) ^ e 2).totalDegree ≤ e 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e 2) (hvar 2))
    have hm1 := MvPolynomial.totalDegree_mul
      (backShiftMap 2 L (MvPolynomial.X 0) ^ e 0 * backShiftMap 2 L (MvPolynomial.X 1) ^ e 1)
      (backShiftMap 2 L (MvPolynomial.X 2) ^ e 2)
    have hm2 := MvPolynomial.totalDegree_mul
      (backShiftMap 2 L (MvPolynomial.X 0) ^ e 0) (backShiftMap 2 L (MvPolynomial.X 1) ^ e 1)
    have hg : grade e = e 0 + e 1 + e 2 := by simp [grade, Fin.sum_univ_three, add_assoc]
    omega
  have hsum_td : ∀ (S : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → JetPoly 2 L),
      (∑ e ∈ S, f e).totalDegree ≤ S.sup fun e => (f e).totalDegree := by
    classical
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine (hsum_td R.support _).trans (Finset.sup_le fun e he => ?_)
  refine (hmon e (R.coeff e)).trans ?_
  have hle := MvPolynomial.le_totalDegree he
  simpa [grade, Finsupp.sum_fintype] using hle

private theorem localContact_range_finite (m B J : ℕ) (x r : L) :
    Module.Finite L (LinearMap.range ((localContact 2 m x r).domRestrict (BoxSpace 2 B J L))) := by
  classical
  let T : Finset ((Fin 3 →₀ ℕ) × ℕ) := boxExpFinset 2 B (2 * B) ×ˢ Finset.range m
  let SpanT : Submodule L (JetPoly 2 L) :=
    Submodule.span L ((T.image fun p => jetMon L p.1 p.2 : Finset (JetPoly 2 L)) : Set (JetPoly 2 L))
  have hSpan_fin : Module.Finite L SpanT :=
    Module.Finite.span_of_finite L (Finset.finite_toSet _)
  have hsub : LinearMap.range ((localContact 2 m x r).domRestrict (BoxSpace 2 B J L)) ≤ SpanT := by
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    change localContact 2 m x r P ∈ SpanT
    let Q := localContact 2 m x r P
    have hQ_decomp : Q = ∑ e ∈ Q.support, ∑ a ∈ (Q.coeff e).support,
        (jetCoeff Q e a) • jetMon L e a := by
      conv_lhs => rw [Q.as_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      conv_lhs => rw [(Q.coeff e).as_sum_support]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold jetMon jetCoeff
      apply MvPolynomial.ext; intro e0
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs
      · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
      · simp
    change Q ∈ SpanT
    rw [hQ_decomp]
    apply Submodule.sum_mem; intro e _
    apply Submodule.sum_mem; intro a ha
    apply Submodule.smul_mem
    have hnz : jetCoeff Q e a ≠ 0 := Polynomial.mem_support_iff.mp ha
    have htr := jetCoeff_truncContact (D := 2) (m := m) (atPhysical 2 x r P) e a
    change jetCoeff Q e a = _ at htr
    have hlt : a + 3 * e 0 < m := by
      by_contra hge
      rw [ite_eq_right hge] at htr
      exact hnz htr
    rw [ite_eq_left hlt] at htr
    rw [htr] at hnz
    have hraw : rawShift 2 x r P ∈ BoxSpace 2 B J L := rawShift_mem_box x r hP
    have hraw_td : (rawShift 2 x r P).totalDegree ≤ B := by
      apply Finset.sup_le; intro e₀ he₀
      have hgr := (hraw e₀ he₀).1
      simpa [grade, Finsupp.sum_fintype] using hgr
    have hmem_bs : e ∈ (backShiftMap 2 L (rawShift 2 x r P)).support := by
      rw [MvPolynomial.mem_support_iff]
      intro hz
      apply hnz
      change ((backShiftMap 2 L (rawShift 2 x r P)).coeff e).coeff a = 0
      rw [hz, Polynomial.coeff_zero]
    have hgrade_le : grade e ≤ B := by
      have hle := (MvPolynomial.le_totalDegree hmem_bs).trans
        ((totalDegree_backShiftMap_le (rawShift 2 x r P)).trans hraw_td)
      simpa [grade, Finsupp.sum_fintype] using hle
    have hmemT : (e, a) ∈ T := by
      refine Finset.mem_product.mpr ⟨(mem_boxExpFinset_iff 2 B (2 * B) e).mpr ⟨hgrade_le, ?_⟩,
        Finset.mem_range.mpr (by omega)⟩
      exact (jetIdx_le_mul_grade e).trans (Nat.mul_le_mul_left 2 hgrade_le)
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(e, a), hmemT, rfl⟩))
  have : IsNoetherian L SpanT := isNoetherian_of_isNoetherianRing_of_finite L SpanT
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

/-- **Single-Node Physical Contact Codimension (`single_node_codim_le2_peel`):**
Use the interval count on each Euler block. -/
theorem single_node_codim_le2_peel {h m B J U W : ℕ} (x rL : L) :
    Module.finrank L (ambient2 h B J U W) ≤
      triangle U * rankCap m B J +
        Module.finrank L (ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) := by
  have : Module.Finite L (ambient2 h B J U W) := ambient2_finite h B J U W
  let R := LinearMap.range ((localContact 2 m x rL).domRestrict (BoxSpace 2 B J L))
  have : Module.Finite L R := localContact_range_finite m B J x rL
  let nodeIn (u : seedExpFinset U) : ambient2 h B J U W →ₗ[L] BoxSpace 2 B J L :=
    ((seedSlice2 u.1).comp (ambient2 h B J U W).subtype).codRestrict (BoxSpace 2 B J L)
      (fun P => seedSlice2_mem_boxSpace u.1 P.2)
  let A : ambient2 h B J U W →ₗ[L] (seedExpFinset U → R) :=
    LinearMap.pi fun u => ((localContact 2 m x rL).domRestrict (BoxSpace 2 B J L)).rangeRestrict.comp (nodeIn u)
  have hker_mem (P : LinearMap.ker A) : (P.1 : Source2) ∈ singleContact2 x rL m := by
    intro e a u hlt
    by_cases hu : u ∈ seedExpFinset U
    · have h0 := congrFun (LinearMap.mem_ker.mp P.2) ⟨u, hu⟩
      have hval : localContact 2 m x rL (seedSlice2 u P.1.1) = 0 := congrArg Subtype.val h0
      have hc := congrArg (fun Q : JetPoly 2 L => jetCoeff Q e a) hval
      rw [jetCoeff_zero] at hc
      change jetCoeff (truncContact 2 m L (atPhysical 2 x rL (seedSlice2 u P.1.1))) e a = 0 at hc
      rw [jetCoeff_truncContact, ite_eq_left hlt, ← seedSlice2_atPhysical2, jetCoeff_seedSlice2] at hc
      exact hc
    · have hsl0 : seedSlice2 u P.1.1 = 0 := by
        apply MvPolynomial.ext; intro e'
        ext a'
        change jetCoeff (seedSlice2 u P.1.1) e' a' = 0
        rw [jetCoeff_seedSlice2]
        exact P.1.2 e' a' u (fun hel => hu (mem_seedExpFinset.mpr hel.2.2.1))
      have h0 : seedSlice2 u (atPhysical2 x rL P.1.1) = 0 := by
        rw [seedSlice2_atPhysical2, hsl0, map_zero]
      have hc := congrArg (fun Q : JetPoly 2 L => jetCoeff Q e a) h0
      rw [jetCoeff_seedSlice2, jetCoeff_zero] at hc
      exact hc
  let f : LinearMap.ker A →ₗ[L] (ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) :=
    ((ambient2 h B J U W).subtype.comp (LinearMap.ker A).subtype).codRestrict _
      (fun P => Submodule.mem_inf.mpr ⟨P.1.2, hker_mem P⟩)
  have hf : Function.Injective f := fun P Q hPQ => by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : ↥(ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) =>
      (x : Source2)) hPQ
  have : IsNoetherian L (ambient2 h B J U W) :=
    isNoetherian_of_isNoetherianRing_of_finite L (ambient2 h B J U W)
  have : Module.Finite L (ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr : Module.finrank L (LinearMap.range A) ≤ triangle U * rankCap m B J := by
    refine (Submodule.finrank_le (LinearMap.range A)).trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      card_seedExpFinset, nsmul_eq_mul]
    exact Nat.mul_le_mul_left _ (contact_rank_le m B J x rL)
  have hnull := LinearMap.finrank_range_add_finrank_ker A
  omega

private theorem codim_inf_le2_peel (V U W : Submodule L Source2) [Module.Finite L V] :
    Module.finrank L V - Module.finrank L (V ⊓ (U ⊓ W) : Submodule L Source2) ≤
      (Module.finrank L V - Module.finrank L (V ⊓ U : Submodule L Source2)) +
      (Module.finrank L V - Module.finrank L (V ⊓ W : Submodule L Source2)) := by
  have he : (V ⊓ U) ⊓ (V ⊓ W) = V ⊓ (U ⊓ W) := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
    · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (le_inf inf_le_left (inf_le_right.trans inf_le_right))
  have : IsNoetherian L V := isNoetherian_of_isNoetherianRing_of_finite L V
  have : Module.Finite L (V ⊓ U : Submodule L Source2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  have : Module.Finite L (V ⊓ W : Submodule L Source2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ U) (V ⊓ W)
  rw [he] at h
  have hsup : Module.finrank L ((V ⊓ U) ⊔ (V ⊓ W) : Submodule L Source2) ≤ Module.finrank L V :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  omega

/-- **Global `rankCap` Physical Contact Codimension (`physical_codim_le2_peel`):** -/
theorem physical_codim_le2_peel {h m B J U W : ℕ} (word : I → L) :
    Module.finrank L (ambient2 h B J U W) ≤
      Fintype.card I * (triangle U * rankCap m B J) +
        Module.finrank L (contacted2 h word m B J U W) := by
  have : Module.Finite L (ambient2 h B J U W) := ambient2_finite h B J U W
  have hphys : physical2 word m = (Finset.univ : Finset I).inf (fun k => singleContact2 (nodeL k) (word k) m) := by
    ext P
    simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, Finset.mem_univ, forall_true_left]
    rfl
  have hind : ∀ T : Finset I,
      Module.finrank L (ambient2 h B J U W) -
        Module.finrank L (ambient2 h B J U W ⊓ T.inf (fun k => singleContact2 (nodeL k) (word k) m) : Submodule L Source2) ≤
      T.card * (triangle U * rankCap m B J) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [show (∅ : Finset I).inf (fun k => singleContact2 (nodeL k) (word k) m) = ⊤ from rfl,
        inf_top_eq, Finset.card_empty, Nat.zero_mul, Nat.sub_self]
    | insert k T hk ih =>
      rw [Finset.inf_insert, Finset.card_insert_of_notMem hk, Nat.succ_mul]
      have h1 : Module.finrank L (ambient2 h B J U W) -
          Module.finrank L (ambient2 h B J U W ⊓ singleContact2 (nodeL k) (word k) m : Submodule L Source2) ≤
          triangle U * rankCap m B J := by
        have := single_node_codim_le2_peel (h := h) (m := m) (B := B) (J := J) (U := U) (W := W) (nodeL k) (word k)
        omega
      exact (codim_inf_le2_peel _ _ _).trans (by omega)
  have hall := hind Finset.univ
  rw [← hphys, Finset.card_univ] at hall
  change Module.finrank L (ambient2 h B J U W) -
      Module.finrank L (contacted2 h word m B J U W) ≤ _ at hall
  omega

/-- **`rankCap` Complete-Space Lower Bound (`complete2_finrank_ge_peel`):** -/
theorem complete2_finrank_ge_peel {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131071)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * rankCap m B J) +
      2 * h * (U + 1) * poleMoment2 B J +
      Module.finrank L (complete2 Crt word m B J U W) := by
  have hamb := finrank_ambient2 (U := U) hhi hw
  have hphys := physical_codim_le2_peel (h := h) (m := m) (B := B) (J := J) (U := U) (W := W) word
  have hpole := pole_bound2 hpos hchar Crt word m B J U W
  omega

/-- **`rankCap` Telescoping Supply Bound (`evaluated2_sum_ge_peel`):**
Sum the residual dimensions over all widths. -/
theorem evaluated2_sum_ge_peel {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131069)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * rankCap m B J) +
      2 * h * (U + 1) * poleMoment2 B J +
      ∑ k ∈ Finset.range (W + 1), Module.finrank FX (evaluated2 Crt word m B J U k) := by
  have hcomp := complete2_finrank_ge_peel hpos hchar (by omega) Crt word (m := m) (U := U) hw
  have htel := telescope2 hhi Crt word m B J U W
  omega

end

end Koala6979.Solve09.Order2Peel

#print axioms Koala6971.Order2.Seal83.pole_bound2
#print axioms Koala6979.Solve09.Order2Peel.evaluated2_sum_ge_peel
