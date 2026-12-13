import ProximityPrize.SubmissionLower.Fast068
import ProximityPrize.SubmissionLower.Z6969Pack0096
import ProximityPrize.SubmissionLower.R6966ProofNearBook
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry
import ProximityPrize.SubmissionLower.Z6969Pack0534

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Centered Fixed-Square (`![U / 2, U / 2]`) Vertical-Slice Bezout & Vertex-Cut Ledger

Provides the complete, self-contained algebraic foundation for centered fixed-square
seed bounding on `A = 179,652`, `H = 33,911`, `M.overhead <= 2733`:

1. **Fixed-Square Geometry (`SquareGeometry`)**:
   Exact pole-to-volume identity, 2D AM-GM seed-slot survival, and axis/total-degree caps
   for `KoalaRect.rectEvaluated Crt word s W ![U / 2, U / 2]`.
2. **Coordinate-Axis Vertical-Slice Bidegree Bezout (`AxisSliceBezout`)**:
   Parametric over `ax : Fin 2`, proves localization prime transport, coprimality transport,
   bidegree colength via `K1_14_2_2_2_4_3.proof`, and the projected `KoalaRect.axisDegree H ax`
   bound for `ProjectedProduct parents H`, plus the `1/2` fixed-square `Slice .jets` colength
   bound.
3. **Single-Axis Marked Tariff (`OwnedCountS2`)**:
   Specializes `Research6969.NearMarked.count64` at `A = 179,652` with `NativeMarkedTariff.width`
   axis-degree bounds (`x + p * y`), proving `owned_count_s2_6978`, `marked_fee_s2`, and
   `marked_debit_s2_bound`.
4. **Sound Ordinary Ledger & Vertex-Cut Surface Bound (`OrdinaryLedgerS2`)**:
   Proves `counts_s2_zero_seed`, `counts_s2_marked`, `counts_s2_surface`, and
   `counts_s2_surface_vc` (exact linear-program vertex bound over
   `0 <= offAxis0 <= M, 0 <= offAxis1 <= M, offAxis1 + onSeed <= 2 * M`).
-/

namespace Koala6978.ShaveS2Core

open Finset Polynomial
open K1 (K I p)
open K1_14 (FX Seeds Equation Jet graphEval atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet generic SeedField FibreRing OverJets)
open K1_14_2_2_2 (ComponentsOn)
open K1_14_3_2 (ProperPair)
open K1_14_2_2_2_4 (Plane PlaneProper ColengthAtMost PairQuotient)
open K1_14_3 (Surface ProjectedProduct)

/-! ## Section 1: Fixed-Square `![U / 2, U / 2]` Geometry and AM-GM Slot Survival -/
section SquareGeometry

def squareSide (U : ℕ) : ℕ := U / 2

def squareBox (U : ℕ) : Fin 2 → ℕ := ![U / 2, U / 2]

@[simp] theorem squareBox_zero (U : ℕ) : squareBox U 0 = U / 2 := rfl
@[simp] theorem squareBox_one (U : ℕ) : squareBox U 1 = U / 2 := rfl

theorem squareBox_sum_le (U : ℕ) : squareBox U 0 + squareBox U 1 ≤ U := by
  simp only [squareBox_zero, squareBox_one]
  omega

theorem square_area_eq (U : ℕ) : KoalaRect.area (squareBox U) = (U / 2 + 1) ^ 2 := by
  simp [KoalaRect.area, squareBox, pow_two]

theorem square_pole_ratio_mul_eq (u : ℕ) :
    (2 * (u + 1)) * (2 * u + 2) = 4 * (u + 1) ^ 2 := by
  ring

theorem nat_amgm_two (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

theorem square_slot_survival_nat (u a b S : ℕ)
    (ha : a ≤ u + 1) (hb : b ≤ u + 1) (hS : S ≤ a + b) :
    4 * ((u + 1 - a) * (u + 1 - b)) ≤ (2 * (u + 1) - S) ^ 2 := by
  have hsum : (u + 1 - a) + (u + 1 - b) ≤ 2 * (u + 1) - S := by omega
  exact (nat_amgm_two (u + 1 - a) (u + 1 - b)).trans (Nat.pow_le_pow_left hsum 2)

theorem rectEvaluated_square_axis {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → K1_14.L)
    {s : K1_14.Shape} {W U : ℕ} {P : Jet}
    (hP : P ∈ KoalaRect.rectEvaluated Crt word s W (squareBox U))
    (j i : ℕ) (z : Fin 2) :
    ((P.coeff j).coeff i).degreeOf z ≤ U / 2 := by
  have hax := KoalaRect.rectEvaluated_axis Crt word hP j i z
  fin_cases z <;> simpa [squareBox] using hax

theorem rectEvaluated_square_total {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → K1_14.L)
    {s : K1_14.Shape} {W U : ℕ} {P : Jet}
    (hP : P ∈ KoalaRect.rectEvaluated Crt word s W (squareBox U))
    (j i : ℕ) :
    ((P.coeff j).coeff i).totalDegree ≤ U := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun d hd => ?_
  have h0 : d 0 ≤ U / 2 :=
    (MvPolynomial.degreeOf_le_iff.mp (rectEvaluated_square_axis Crt word hP j i 0)) d hd
  have h1 : d 1 ≤ U / 2 :=
    (MvPolynomial.degreeOf_le_iff.mp (rectEvaluated_square_axis Crt word hP j i 1)) d hd
  have hsum : (d.sum fun _ e => e) = d 0 + d 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  rw [hsum]
  omega

theorem axisDegree_le_of_dvd {f g : Equation} (h : f ∣ g) (hg : g ≠ 0) (z : Fin 2) :
    KoalaRect.axisDegree f z ≤ KoalaRect.axisDegree g z := by
  rcases h with ⟨q, rfl⟩
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hq : q ≠ 0 := right_ne_zero_of_mul hg
  rw [KoalaRect.axisDegree_mul hf hq z]
  exact Nat.le_add_right _ _

theorem axisDegree_le_seedDegree (f : Equation) (z : Fin 2) :
    KoalaRect.axisDegree f z ≤ K1_14_4.seedDegree f := by
  rw [KoalaRect.axisDegree_le_iff]
  intro i
  have htot := (K1_14_4.seedDegree_le_iff f (K1_14_4.seedDegree f)).mp le_rfl i
  exact (MvPolynomial.degreeOf_le_totalDegree (f.coeff i) z).trans htot

theorem bezout_jets_square (u1 u2 : ℕ) :
    2 * ((u1 / 2) * (u2 / 2)) ≤ (u1 * u2) / 2 := by
  have h1 : 2 * (u1 / 2) ≤ u1 := Nat.mul_div_le u1 2
  have h2 : 2 * (u2 / 2) ≤ u2 := Nat.mul_div_le u2 2
  have hmul : 4 * ((u1 / 2) * (u2 / 2)) ≤ u1 * u2 := by
    calc
      4 * ((u1 / 2) * (u2 / 2)) = (2 * (u1 / 2)) * (2 * (u2 / 2)) := by ring
      _ ≤ u1 * u2 := Nat.mul_le_mul h1 h2
  omega

theorem bezout_axis_slice_square (u1 u2 j1 j2 : ℕ) :
    (u1 / 2) * j2 + (u2 / 2) * j1 ≤ (u1 * j2 + u2 * j1) / 2 := by
  have h1 : 2 * (u1 / 2) ≤ u1 := Nat.mul_div_le u1 2
  have h2 : 2 * (u2 / 2) ≤ u2 := Nat.mul_div_le u2 2
  have hmul1 : 2 * ((u1 / 2) * j2) ≤ u1 * j2 := by
    calc
      2 * ((u1 / 2) * j2) = (2 * (u1 / 2)) * j2 := by ring
      _ ≤ u1 * j2 := Nat.mul_le_mul_right j2 h1
  have hmul2 : 2 * ((u2 / 2) * j1) ≤ u2 * j1 := by
    calc
      2 * ((u2 / 2) * j1) = (2 * (u2 / 2)) * j1 := by ring
      _ ≤ u2 * j1 := Nat.mul_le_mul_right j1 h2
  omega

end SquareGeometry

/-! ## Section 2: Coordinate-Axis Vertical-Slice Bidegree Bezout (`ax : Fin 2`) -/
section AxisSliceBezout
noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

private abbrev SplitPoly := MvPolynomial (Fin 2) Seeds

private def fromAmbient : Ambient →+* Jet :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C))
    ![Polynomial.C (Polynomial.C (MvPolynomial.X 0)),
      Polynomial.C (Polynomial.C (MvPolynomial.X 1)),
      Polynomial.C Polynomial.X, Polynomial.X]

private theorem fromAmbient_seed :
    fromAmbient.comp (K1_14_2.rootIncl.comp K1_14_2.rootSeeds) =
      (Polynomial.C : Equation →+* Jet).comp (Polynomial.C : Seeds →+* Equation) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [fromAmbient, K1_14_2.rootIncl, K1_14_2.rootSeeds]
  · intro i
    fin_cases i <;> simp [fromAmbient, K1_14_2.rootIncl, K1_14_2.rootSeeds]

private theorem fromAmbient_left_inv : fromAmbient.comp toJet = RingHom.id Jet := by
  apply Polynomial.ringHom_ext
  · intro A
    change ((fromAmbient.comp toJet).comp (Polynomial.C : Equation →+* Jet)) A =
      (Polynomial.C : Equation →+* Jet) A
    suffices h : (fromAmbient.comp toJet).comp (Polynomial.C : Equation →+* Jet) = Polynomial.C from
      RingHom.congr_fun h A
    apply Polynomial.ringHom_ext
    · intro B
      change fromAmbient (toJet (Polynomial.C (Polynomial.C B))) = Polynomial.C (Polynomial.C B)
      rw [K1_14_2_2_2_4.toJet_seed]
      exact RingHom.congr_fun fromAmbient_seed B
    · simp [RingHom.comp_apply, K1_14_2_2_2_4.toJet_ordinate, fromAmbient]
  · simp [RingHom.comp_apply, K1_14_2_2_2_4.toJet_derivative, fromAmbient]

private theorem fromAmbient_right_inv : toJet.comp fromAmbient = RingHom.id Ambient := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [fromAmbient, K1_14_2_2_2_4.toJet_seed, K1_14_2.rootIncl, K1_14_2.rootSeeds]
  · intro i
    fin_cases i <;> simp [fromAmbient, K1_14_2_2_2_4.toJet_seed,
      K1_14_2_2_2_4.toJet_ordinate, K1_14_2_2_2_4.toJet_derivative,
      K1_14_2.rootIncl, K1_14_2.rootSeeds]

def jetEquiv : Jet ≃+* Ambient :=
  { toJet with
    invFun := fromAmbient
    left_inv := RingHom.congr_fun fromAmbient_left_inv
    right_inv := RingHom.congr_fun fromAmbient_right_inv }

theorem toJet_injective : Function.Injective toJet := jetEquiv.injective

theorem toJet_surjective : Function.Surjective toJet := jetEquiv.surjective

theorem toJet_isUnit_iff (a : Jet) : IsUnit (toJet a) ↔ IsUnit a := by
  constructor
  · intro h
    have h' : IsUnit (fromAmbient (toJet a)) := h.map fromAmbient
    rwa [← RingHom.comp_apply, fromAmbient_left_inv, RingHom.id_apply] at h'
  · intro h
    exact h.map toJet

private def axisVarEquiv (ax : Fin 2) : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  match ax with
  | ⟨0, _⟩ =>
    { toFun := ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]
      invFun := Sum.elim ![0, 3] ![1, 2]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
  | ⟨1, _⟩ =>
    { toFun := ![Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1]
      invFun := Sum.elim ![1, 3] ![0, 2]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }

private def axisChart (ax : Fin 2) : Ambient ≃+* SplitPoly :=
  ((MvPolynomial.renameEquiv FX (axisVarEquiv ax)).trans
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv

def axisPlaneMap (ax : Fin 2) : Ambient →+* Plane SeedField :=
  (algebraMap SplitPoly FibreRing).comp (axisChart ax).toRingHom

def axisRowMap (ax : Fin 2) : Jet →+* Plane SeedField :=
  (axisPlaneMap ax).comp toJet

abbrev AxisQuotient (ax : Fin 2) (I : Ideal Ambient) :=
  Plane SeedField ⧸ I.map (axisPlaneMap ax)

def axisLength (ax : Fin 2) (I : Ideal Ambient) : ℕ :=
  Module.finrank SeedField (AxisQuotient ax I)

private abbrev splitDenoms : Submonoid SplitPoly :=
  (nonZeroDivisors Seeds).map MvPolynomial.C

private theorem axis_isLocalization (ax : Fin 2) :
    letI := (axisPlaneMap ax).toAlgebra
    IsLocalization (splitDenoms.map (axisChart ax).symm) FibreRing :=
  IsLocalization.isLocalization_of_base_ringEquiv splitDenoms FibreRing (axisChart ax).symm

theorem axis_flat (ax : Fin 2) :
    @Module.Flat Ambient (Plane SeedField) _ _ (@Algebra.toModule _ _ _ _ (axisPlaneMap ax).toAlgebra) := by
  let : Algebra Ambient (Plane SeedField) := (axisPlaneMap ax).toAlgebra
  let M : Submonoid Ambient := splitDenoms.map (axisChart ax).symm
  let : IsLocalization M FibreRing := axis_isLocalization ax
  exact IsLocalization.flat FibreRing M

theorem axisPlaneMap_injective (ax : Fin 2) : Function.Injective (axisPlaneMap ax) := by
  have hinj1 : Function.Injective (algebraMap SplitPoly FibreRing) :=
    MvPolynomial.map_injective (algebraMap Seeds SeedField) (IsFractionRing.injective Seeds SeedField)
  exact hinj1.comp (axisChart ax).injective

theorem axisRowMap_injective (ax : Fin 2) : Function.Injective (axisRowMap ax) :=
  (axisPlaneMap_injective ax).comp toJet_injective

private theorem axisPlaneMap_apply_X (ax : Fin 2) (i : Fin 4) :
    axisPlaneMap ax (MvPolynomial.X i) =
      Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (generic j)) (axisVarEquiv ax i) := by
  change algebraMap SplitPoly FibreRing
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
      (MvPolynomial.renameEquiv FX (axisVarEquiv ax) (MvPolynomial.X i))) = _
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.algebraMap_def]
  cases h : axisVarEquiv ax i <;> simp [generic]

private theorem axisPlaneMap_apply_C (ax : Fin 2) (c : FX) :
    axisPlaneMap ax (MvPolynomial.C c) = MvPolynomial.C (algebraMap FX SeedField c) := by
  change algebraMap SplitPoly FibreRing
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
      (MvPolynomial.renameEquiv FX (axisVarEquiv ax) (MvPolynomial.C c))) = _
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes]
  change MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.C (MvPolynomial.C c)) = _
  rw [MvPolynomial.map_C]
  rfl

private theorem relPrime_of_loc {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [DecompositionMonoid R] (M : Submonoid R) [IsLocalization M S] {a b : R}
    (hab : IsRelPrime a b) : IsRelPrime (algebraMap R S a) (algebraMap R S b) := by
  intro d ha hb
  obtain ⟨c, u, rfl⟩ := IsLocalization.exists_mk'_eq M d
  have hcu := IsLocalization.mk'_spec S c u
  have clear_den (x : R) (hx : IsLocalization.mk' S c u ∣ algebraMap R S x) :
      ∃ t : M, c ∣ (t : R) * x := by
    have hmem : algebraMap R S x ∈ (Ideal.span {c}).map (algebraMap R S) := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, ← hcu,
        (IsLocalization.map_units S u).mul_right_dvd]
      exact hx
    obtain ⟨t, ht, htx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M S _ _).mp hmem
    exact ⟨⟨t, ht⟩, Ideal.mem_span_singleton.mp htx⟩
  obtain ⟨m, hm⟩ := clear_den a ha
  obtain ⟨n, hn⟩ := clear_den b hb
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hm
  have hyn : y ∣ (n : R) :=
    (hab.of_dvd_left hy).dvd_of_dvd_mul_right ((dvd_mul_left y x).trans hn)
  have hu : IsUnit (algebraMap R S (x * y)) := by
    rw [map_mul]
    exact (isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.map_units S m)).mul
      (isUnit_of_dvd_unit (map_dvd _ hyn) (IsLocalization.map_units S n))
  exact isUnit_of_dvd_unit (by rw [← hcu]; exact dvd_mul_right _ _) hu

theorem axis_prime_transport (ax : Fin 2) (I : Ideal Ambient) (hI : I.IsPrime) :
    I.map (axisPlaneMap ax) = ⊤ ∨
      (I.map (axisPlaneMap ax)).IsPrime ∧ (I.map (axisPlaneMap ax)).comap (axisPlaneMap ax) = I := by
  let : Algebra Ambient FibreRing := (axisPlaneMap ax).toAlgebra
  let M : Submonoid Ambient := splitDenoms.map (axisChart ax).symm
  let : IsLocalization M FibreRing := axis_isLocalization ax
  by_cases htop : I.map (axisPlaneMap ax) = ⊤
  · exact Or.inl htop
  · right
    have hd := (IsLocalization.map_algebraMap_ne_top_iff_disjoint M FibreRing I).mp htop
    exact ⟨IsLocalization.isPrime_of_isPrime_disjoint M FibreRing I hI hd,
      IsLocalization.under_map_of_isPrime_disjoint M FibreRing hI hd⟩

theorem axis_rowMap_proper (ax : Fin 2) (P Q : Jet) (hp : ProperPair P Q) :
    PlaneProper (axisRowMap ax P) (axisRowMap ax Q) := by
  let : Algebra Ambient FibreRing := (axisPlaneMap ax).toAlgebra
  let M : Submonoid Ambient := splitDenoms.map (axisChart ax).symm
  let : IsLocalization M FibreRing := axis_isLocalization ax
  have hrelA : IsRelPrime (toJet P) (toJet Q) := by
    intro d hdP hdQ
    let : UniqueFactorizationMonoid Ambient := MvPolynomial.uniqueFactorizationMonoid (Fin 4)
    by_contra hnu
    have hd0 : d ≠ 0 := by
      intro h0
      subst h0
      exact hp.left_ne (toJet_injective (by simpa [zero_dvd_iff] using hdP))
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
    have hqP : q ∣ toJet P := hq_dvd.trans hdP
    have hqQ : q ∣ toJet Q := hq_dvd.trans hdQ
    obtain ⟨G, hG_eq⟩ := toJet_surjective q
    have hG_irr : Irreducible G := by
      rw [← hG_eq] at hq_irr
      exact ⟨fun hu => hq_irr.1 (hu.map toJet), fun a b hab => by
        rcases hq_irr.2 (by rw [← map_mul toJet, hab]) with ha | hb
        · left
          exact (toJet_isUnit_iff a).mp ha
        · right
          exact (toJet_isUnit_iff b).mp hb⟩
    have hGP : G ∣ P := by
      rcases hqP with ⟨r, hr⟩
      obtain ⟨R, rfl⟩ := toJet_surjective r
      exact ⟨R, toJet_injective (by rw [map_mul, hG_eq, hr])⟩
    have hGQ : G ∣ Q := by
      rcases hqQ with ⟨r, hr⟩
      obtain ⟨R, rfl⟩ := toJet_surjective r
      exact ⟨R, toJet_injective (by rw [map_mul, hG_eq, hr])⟩
    exact hp.no_common G hG_irr hGP hGQ
  have hrel : IsRelPrime (axisRowMap ax P) (axisRowMap ax Q) := relPrime_of_loc M hrelA
  have hne (R : Jet) (hR : R ≠ 0) : axisRowMap ax R ≠ 0 := by
    intro h0
    have hsub : toJet R ≠ 0 := fun hz => hR (toJet_injective (hz.trans (map_zero _).symm))
    exact hsub (axisPlaneMap_injective ax (h0.trans (map_zero _).symm))
  refine ⟨hne P hp.left_ne, hne Q hp.right_ne, ?_⟩
  intro D hD hDP hDQ
  exact hD.not_isUnit (hrel hDP hDQ)

private theorem axisPlaneMap_seed_eq (ax : Fin 2) (c : Seeds) :
    axisPlaneMap ax (K1_14_2.toJet (Polynomial.C (Polynomial.C c))) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
        (fun j : Fin 2 =>
          if j = ax then MvPolynomial.X (0 : Fin 2) else MvPolynomial.C (generic 0)) c := by
  let φ1 : Seeds →+* Plane SeedField :=
    (axisPlaneMap ax).comp ((toJet.comp Polynomial.C).comp Polynomial.C)
  let φ2 : Seeds →+* Plane SeedField :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
      (fun j : Fin 2 =>
        if j = ax then MvPolynomial.X (0 : Fin 2) else MvPolynomial.C (generic 0))
  have heq : φ1 = φ2 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ1, φ2, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        K1_14_2_2_2_4.toJet_seed, K1_14_2.rootIncl, K1_14_2.rootSeeds,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, axisPlaneMap_apply_C]
    · intro j
      simp only [φ1, φ2, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
        K1_14_2_2_2_4.toJet_seed]
      fin_cases ax <;> fin_cases j <;>
        simp [K1_14_2.rootIncl, K1_14_2.rootSeeds, axisPlaneMap_apply_X, axisVarEquiv]
  exact DFunLike.congr_fun heq c

private theorem axisPlaneMap_seed_deg0 (ax : Fin 2) (c : Seeds) (u : ℕ)
    (hc : c.degreeOf ax ≤ u) :
    (axisPlaneMap ax (K1_14_2.toJet (Polynomial.C (Polynomial.C c)))).degreeOf 0 ≤ u := by
  rw [axisPlaneMap_seed_eq, c.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
  simp only [RingHom.comp_apply]
  rw [MvPolynomial.degreeOf_C, zero_add, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hm_ax : m ax ≤ u := (MvPolynomial.degreeOf_le_iff.mp hc) m hm
  fin_cases ax
  · have hne01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.zero_eta, ↓reduceIte, hne01]
    refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
    have h0 : ((MvPolynomial.X (0 : Fin 2) : Plane SeedField) ^ (m 0)).degreeOf 0 ≤ m 0 :=
      (MvPolynomial.degreeOf_pow_le 0 _ _).trans (by simp)
    have h1 : ((MvPolynomial.C (generic 0) : Plane SeedField) ^ (m 1)).degreeOf 0 = 0 := by
      rw [← map_pow]; exact MvPolynomial.degreeOf_C _ 0
    have hm0 : m 0 ≤ u := hm_ax
    omega
  · have hne10 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Fin.mk_one, ↓reduceIte, hne10]
    refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
    have h0 : ((MvPolynomial.C (generic 0) : Plane SeedField) ^ (m 0)).degreeOf 0 = 0 := by
      rw [← map_pow]; exact MvPolynomial.degreeOf_C _ 0
    have h1 : ((MvPolynomial.X (0 : Fin 2) : Plane SeedField) ^ (m 1)).degreeOf 0 ≤ m 1 :=
      (MvPolynomial.degreeOf_pow_le 0 _ _).trans (by simp)
    have hm1 : m 1 ≤ u := hm_ax
    omega

private theorem axisPlaneMap_seed_deg1 (ax : Fin 2) (c : Seeds) :
    (axisPlaneMap ax (K1_14_2.toJet (Polynomial.C (Polynomial.C c)))).degreeOf 1 = 0 := by
  rw [axisPlaneMap_seed_eq, c.as_sum, map_sum]
  apply Nat.eq_zero_of_le_zero
  refine (MvPolynomial.degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun m _ => ?_)
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
  simp only [RingHom.comp_apply]
  rw [MvPolynomial.degreeOf_C, zero_add, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
  have hX0 : ∀ n, ((MvPolynomial.X (0 : Fin 2) : Plane SeedField) ^ n).degreeOf 1 ≤ 0 := fun n =>
    (MvPolynomial.degreeOf_pow_le 1 _ _).trans (by simp [MvPolynomial.degreeOf_X])
  have hC0 : ∀ n, ((MvPolynomial.C (generic 0) : Plane SeedField) ^ n).degreeOf 1 ≤ 0 := fun n => by
    rw [← map_pow, MvPolynomial.degreeOf_C]
  fin_cases ax
  · have hne01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.zero_eta, ↓reduceIte, hne01]
    exact Nat.add_le_add (hX0 _) (hC0 _)
  · have hne10 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Fin.mk_one, ↓reduceIte, hne10]
    exact Nat.add_le_add (hC0 _) (hX0 _)

theorem axisRowMap_caps (ax : Fin 2) (P : Jet) {u J : ℕ}
    (hu : ∀ j i, ((P.coeff j).coeff i).degreeOf ax ≤ u)
    (hJ : P.natDegree ≤ J) :
    (axisRowMap ax P).degreeOf 0 ≤ u ∧ (axisRowMap ax P).degreeOf 1 ≤ J := by
  have hy : axisPlaneMap ax (toJet (Polynomial.C Polynomial.X)) = MvPolynomial.C (generic 1) := by
    rw [K1_14_2_2_2_4.toJet_ordinate]
    fin_cases ax <;> simp [axisPlaneMap_apply_X, axisVarEquiv]
  have hv : axisPlaneMap ax (toJet Polynomial.X) = MvPolynomial.X 1 := by
    rw [K1_14_2_2_2_4.toJet_derivative]
    fin_cases ax <;> simp [axisPlaneMap_apply_X, axisVarEquiv]
  have hcoeff (j : ℕ) :
      (axisRowMap ax (Polynomial.C (P.coeff j))).degreeOf 0 ≤ u ∧
      (axisRowMap ax (Polynomial.C (P.coeff j))).degreeOf 1 = 0 := by
    rw [(P.coeff j).as_sum_range, map_sum Polynomial.C, map_sum]
    constructor
    · refine (MvPolynomial.degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun i _ => ?_)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
      have h1 : (axisRowMap ax (Polynomial.C (Polynomial.C ((P.coeff j).coeff i)))).degreeOf 0 ≤ u :=
        axisPlaneMap_seed_deg0 ax ((P.coeff j).coeff i) u (hu j i)
      have h2 : (axisRowMap ax (Polynomial.C Polynomial.X) ^ i).degreeOf 0 = 0 := by
        change (axisPlaneMap ax (toJet (Polynomial.C Polynomial.X)) ^ i).degreeOf 0 = 0
        rw [hy, ← map_pow, MvPolynomial.degreeOf_C]
      omega
    · apply Nat.eq_zero_of_le_zero
      refine (MvPolynomial.degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun i _ => ?_)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
      have h1 : (axisRowMap ax (Polynomial.C (Polynomial.C ((P.coeff j).coeff i)))).degreeOf 1 = 0 :=
        axisPlaneMap_seed_deg1 ax ((P.coeff j).coeff i)
      have h2 : (axisRowMap ax (Polynomial.C Polynomial.X) ^ i).degreeOf 1 = 0 := by
        change (axisPlaneMap ax (toJet (Polynomial.C Polynomial.X)) ^ i).degreeOf 1 = 0
        rw [hy, ← map_pow, MvPolynomial.degreeOf_C]
      omega
  rw [P.as_sum_range, map_sum]
  constructor
  · refine (MvPolynomial.degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun j _ => ?_)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
    have h1 := (hcoeff j).1
    have h2 : (axisRowMap ax Polynomial.X ^ j).degreeOf 0 ≤ 0 := by
      change (axisPlaneMap ax (toJet Polynomial.X) ^ j).degreeOf 0 ≤ 0
      rw [hv]
      exact (MvPolynomial.degreeOf_pow_le 0 _ _).trans (by simp [MvPolynomial.degreeOf_X])
    omega
  · refine (MvPolynomial.degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun j hj => ?_)
    have hjle : j ≤ J := by
      have := Finset.mem_range.mp hj
      omega
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
    have h1 := (hcoeff j).2
    have h2 : (axisRowMap ax Polynomial.X ^ j).degreeOf 1 ≤ j := by
      change (axisPlaneMap ax (toJet Polynomial.X) ^ j).degreeOf 1 ≤ j
      rw [hv]
      exact (MvPolynomial.degreeOf_pow_le 1 _ _).trans (by simp)
    omega

private theorem sum_quotient_le_aux {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {ι : Type*} (L : Ideal R) (J : ι → Ideal R) (qs : Finset ι)
    [Module.Finite k (R ⧸ L)]
    (hcont : ∀ q ∈ qs, L ≤ J q)
    (hprime : ∀ q ∈ qs, J q = ⊤ ∨ (J q).IsPrime)
    (hdisjoint : ∀ q ∈ qs, ∀ r ∈ qs, J q ≠ ⊤ → J r ≠ ⊤ → J q = J r → q = r) :
    (∑ q ∈ qs, Module.finrank k (R ⧸ J q)) ≤ Module.finrank k (R ⧸ L) := by
  classical
  let T := qs.filter fun q => J q ≠ ⊤
  let J' : T → Ideal R := fun q => J q
  have hT (q : T) : (q : ι) ∈ qs := (Finset.mem_filter.mp q.property).1
  have hne (q : T) : J q ≠ ⊤ := (Finset.mem_filter.mp q.property).2
  have hle (q : T) : L ≤ J q := hcont q (hT q)
  let (q : T) : Module.Finite k (R ⧸ J' q) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ k (hle q)).toLinearMap
      (Ideal.Quotient.factor_surjective (hle q))
  have hJM (q : T) : (J q).IsMaximal := by
    let : (J' q).IsPrime := (hprime q (hT q)).resolve_left (hne q)
    let : IsArtinianRing (R ⧸ J' q) := IsArtinianRing.of_finite k _
    exact Ideal.Quotient.maximal_of_isField (J' q) (IsArtinianRing.isField_of_isDomain _)
  have hcop : Pairwise fun q r => IsCoprime (J' q) (J' r) := by
    intro q r hqr
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply (hJM q).coprime_of_ne (hJM r)
    exact fun h => hqr (Subtype.ext (hdisjoint q (hT q) r (hT r) (hne q) (hne r) h))
  let f : R ⧸ L →ₗ[k] ∀ q : T, R ⧸ J' q :=
    LinearMap.pi fun q => (Ideal.Quotient.factorₐ k (hle q)).toLinearMap
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj hcop x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk L a, funext fun q => congrFun hy q⟩
  have hd := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi_fintype] at hd
  change (∑ q : T, Module.finrank k (R ⧸ J q)) ≤ _ at hd
  rw [Finset.sum_coe_sort T (fun q => Module.finrank k (R ⧸ J q))] at hd
  change (∑ q ∈ qs.filter (fun q => J q ≠ ⊤), Module.finrank k (R ⧸ J q)) ≤ _ at hd
  rw [Finset.sum_filter] at hd
  convert hd using 1
  symm
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : J q = ⊤
  · let : Subsingleton (R ⧸ J q) := Ideal.Quotient.subsingleton_iff.mpr h
    have hzero : Module.finrank k (R ⧸ J q) = 0 := Module.finrank_eq_zero_of_subsingleton k _
    simp only [hzero, ite_self]
  · simp [h]

/-- Exact bidegree vertical-slice colength bound on `ax : Fin 2`:
for any coprime pair `P, Q` with `axisDegree P ax <= u1, P.natDegree <= J1` and
`axisDegree Q ax <= u2, Q.natDegree <= J2`, the sum of axis-slice component lengths
is at most `u1 * J2 + u2 * J1`. -/
theorem axis_colength_bound (ax : Fin 2) (P Q : Jet) (hp : ProperPair P Q)
    {u1 J1 u2 J2 : ℕ}
    (hP1 : ∀ j i, ((P.coeff j).coeff i).degreeOf ax ≤ u1) (hPJ : P.natDegree ≤ J1)
    (hQ1 : ∀ j i, ((Q.coeff j).coeff i).degreeOf ax ≤ u2) (hQJ : Q.natDegree ≤ J2)
    (S : Finset (Ideal Ambient)) (hS : ComponentsOn P Q S) :
    (∀ I ∈ S, Module.Finite SeedField (AxisQuotient ax I)) ∧
    (∑ I ∈ S, axisLength ax I) ≤ u1 * J2 + u2 * J1 := by
  have hPc := axisRowMap_caps ax P hP1 hPJ
  have hQc := axisRowMap_caps ax Q hQ1 hQJ
  have hB : ColengthAtMost (axisRowMap ax P) (axisRowMap ax Q) (u1 * J2 + u2 * J1) :=
    K1_14_2_2_2_4_3.proof SeedField (axisRowMap ax P) (axisRowMap ax Q) u1 J1 u2 J2
      (axis_rowMap_proper ax P Q hp) hPc.1 hPc.2 hQc.1 hQc.2
  let L := Ideal.span ({axisRowMap ax P, axisRowMap ax Q} : Set (Plane SeedField))
  let Jf (I : Ideal Ambient) := I.map (axisPlaneMap ax)
  let : Module.Finite SeedField (Plane SeedField ⧸ L) := hB.1
  have hcont (I : Ideal Ambient) (hi : I ∈ S) : L ≤ Jf I := by
    change Ideal.span ({axisRowMap ax P, axisRowMap ax Q} : Set (Plane SeedField)) ≤ Jf I
    rw [Ideal.span_insert, sup_le_iff]
    exact ⟨(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ (hS I hi).2.2.1),
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ (hS I hi).2.2.2)⟩
  refine ⟨fun I hi => Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ SeedField (hcont I hi)).toLinearMap
    (Ideal.Quotient.factor_surjective (hcont I hi)), ?_⟩
  refine (sum_quotient_le_aux L Jf S hcont
    (fun I hi => (axis_prime_transport ax I (hS I hi).1).imp_right And.left) ?_).trans hB.2
  intro I hi I' hi' hn hn' heq
  rw [← ((axis_prime_transport ax I (hS I hi).1).resolve_left hn).2,
    ← ((axis_prime_transport ax I' (hS I' hi').1).resolve_left hn').2,
    show I.map (axisPlaneMap ax) = I'.map (axisPlaneMap ax) from heq]

/-- Fixed-square `1/2` vertical-slice `Slice .jets` colength bound using `K1_14_2_2_2_4_3.proof`. -/
theorem jets_square_colength_bound (P Q : Jet) (hp : ProperPair P Q)
    {u1 u2 : ℕ}
    (hP : ∀ j i (z : Fin 2), ((P.coeff j).coeff i).degreeOf z ≤ u1)
    (hQ : ∀ j i (z : Fin 2), ((Q.coeff j).coeff i).degreeOf z ≤ u2)
    (S : Finset (Ideal Ambient)) (hS : ComponentsOn P Q S) :
    (∑ I ∈ S, Module.finrank SeedField (OverJets I)) ≤ 2 * (u1 * u2) := by
  have hdeg (R : Jet) (u : ℕ) (hR : ∀ j i (z : Fin 2), ((R.coeff j).coeff i).degreeOf z ≤ u)
      (z : Fin 2) : (K1_14_2_2_2_4.rowMap .jets R).degreeOf z ≤ u := by
    rw [R.as_sum_range, map_sum]
    refine (MvPolynomial.degreeOf_sum_le z _ _).trans (Finset.sup_le fun j _ => ?_)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    refine (MvPolynomial.degreeOf_mul_le z _ _).trans ?_
    have hv0 : (K1_14_2_2_2_4.rowMap .jets Polynomial.X ^ j).degreeOf z = 0 := by
      have hval : K1_14_2_2_2_4.rowMap .jets Polynomial.X =
          (MvPolynomial.C (generic 1) : Plane (K1_14_2_2_2_4.SliceField .jets)) := by
        simp [K1_14_2_2_2_4.rowMap, K1_14_2_2_2_4.planeMap, K1_14_2_2_2_4.coordinates,
          K1_14_2_2_2_4.derivativeCoordinate]
      rw [hval, ← map_pow, MvPolynomial.degreeOf_C]
    rw [hv0, add_zero, (R.coeff j).as_sum_range, map_sum Polynomial.C, map_sum]
    refine (MvPolynomial.degreeOf_sum_le z _ _).trans (Finset.sup_le fun i _ => ?_)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    refine (MvPolynomial.degreeOf_mul_le z _ _).trans ?_
    have hy0 : (K1_14_2_2_2_4.rowMap .jets (Polynomial.C Polynomial.X) ^ i).degreeOf z = 0 := by
      have hval : K1_14_2_2_2_4.rowMap .jets (Polynomial.C Polynomial.X) =
          (MvPolynomial.C (generic 0) : Plane (K1_14_2_2_2_4.SliceField .jets)) := by
        simp [K1_14_2_2_2_4.rowMap, K1_14_2_2_2_4.planeMap, K1_14_2_2_2_4.coordinates,
          K1_14_2_2_2_4.ordinateCoordinate]
      rw [hval, ← map_pow, MvPolynomial.degreeOf_C]
    rw [hy0, add_zero]
    let fK : FX →+* K1_14_2_2_2_4.SliceField .jets := K1_14_2_2_2_4.coefficients .jets
    have hc : K1_14_2_2_2_4.rowMap .jets (Polynomial.C (Polynomial.C ((R.coeff j).coeff i))) =
        MvPolynomial.map fK ((R.coeff j).coeff i) := by
      let φ1 : Seeds →+* Plane (K1_14_2_2_2_4.SliceField .jets) :=
        (K1_14_2_2_2_4.rowMap .jets).comp (Polynomial.C.comp Polynomial.C)
      have heq : φ1 = MvPolynomial.map fK := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp only [φ1, RingHom.comp_apply, K1_14_2_2_2_4.rowMap, MvPolynomial.map_C]
          rw [K1_14_2_2_2_4.toJet_seed]
          simp [K1_14_2.rootIncl, K1_14_2.rootSeeds, K1_14_2_2_2_4.planeMap, fK]
        · intro k
          simp only [φ1, RingHom.comp_apply, K1_14_2_2_2_4.rowMap, MvPolynomial.map_X]
          rw [K1_14_2_2_2_4.toJet_seed]
          fin_cases k <;>
            simp [K1_14_2.rootIncl, K1_14_2.rootSeeds, K1_14_2_2_2_4.planeMap,
              K1_14_2_2_2_4.coordinates, K1_14_2_2_2_4.seedCoordinates]
      exact DFunLike.congr_fun heq ((R.coeff j).coeff i)
    rw [hc, MvPolynomial.degreeOf_le_iff]
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hd
    exact (MvPolynomial.degreeOf_le_iff.mp (hR j i z)) d
      (MvPolynomial.mem_support_iff.mpr fun hz => hd (by simp [hz]))
  have hB : ColengthAtMost (K1_14_2_2_2_4.rowMap .jets P) (K1_14_2_2_2_4.rowMap .jets Q)
      (u1 * u2 + u2 * u1) :=
    K1_14_2_2_2_4_3.proof SeedField _ _ u1 u1 u2 u2
      (K1_14_2_2_2_4.rowMap_proper .jets K1_14_2_2_2_4.jets_transport P Q hp)
      (hdeg P u1 hP 0) (hdeg P u1 hP 1) (hdeg Q u2 hQ 0) (hdeg Q u2 hQ 1)
  have hlen := K1_14_2_2_2_4.plane_lengths .jets P Q S hS K1_14_2_2_2_4.jets_transport _ hB
  have hmul : u1 * u2 + u2 * u1 = 2 * (u1 * u2) := by ring
  rw [hmul] at hlen
  exact hlen.2

/-! ### Exact Projected `KoalaRect.axisDegree H ax` Bound (Mirror of `NativeSeedSlice` + `NativeSeedDegree`) -/

private def otherAxis (ax : Fin 2) : Fin 2 := if ax = 0 then 1 else 0

private def zEq (i : Fin 2) : Equation := Polynomial.C (MvPolynomial.X i)

private def axisBackBase (ax : Fin 2) : Seeds →+* Equation :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    ![zEq (otherAxis ax), Polynomial.X]

private def axisBack (ax : Fin 2) : Seeds[X] →+* Equation :=
  Polynomial.eval₂RingHom (axisBackBase ax) (zEq ax)

local instance (priority := 1100) quotientSemiring (J : Ideal Ambient) :
    CommSemiring (Ambient ⧸ J) :=
  (Ideal.Quotient.commRing J).toCommSemiring

private def axisSend (J : Ideal Ambient) : Equation →+* Ambient ⧸ J :=
  ((Ideal.Quotient.mk J).comp toJet).comp Polynomial.C

private def axisPlace (ax : Fin 2) (J : Ideal Ambient) : Seeds →+* Ambient ⧸ J :=
  (axisSend J).comp (axisBackBase ax)

private def axisDenom (ax : Fin 2) (J : Ideal Ambient) : Submonoid (Ambient ⧸ J) :=
  (nonZeroDivisors Seeds).map (axisPlace ax J).toMonoidHom

private abbrev AxisTarget (ax : Fin 2) (J : Ideal Ambient) := Localization (axisDenom ax J)

private theorem axis_annihilator (ax : Fin 2) (J : Ideal Ambient)
    (hfin : Module.Finite SeedField (AxisQuotient ax J)) :
    ∃ p : Seeds[X], p ≠ 0 ∧ p.natDegree ≤ axisLength ax J ∧ axisSend J (axisBack ax p) = 0 := by
  classical
  let loc := algebraMap (Ambient ⧸ J) (AxisTarget ax J)
  have hunits : ∀ s : nonZeroDivisors Seeds, IsUnit ((loc.comp (axisPlace ax J)) s) := fun s =>
    IsLocalization.map_units (AxisTarget ax J) (⟨axisPlace ax J s, ⟨s.val, s.property, rfl⟩⟩ : axisDenom ax J)
  let fieldMap : SeedField →+* AxisTarget ax J :=
    IsLocalization.lift (M := nonZeroDivisors Seeds) (g := loc.comp (axisPlace ax J)) hunits
  have hfb : ∀ s : Seeds, fieldMap (algebraMap Seeds SeedField s) = loc (axisPlace ax J s) :=
    IsLocalization.lift_eq hunits
  let qmap : Plane SeedField →+* AxisTarget ax J :=
    MvPolynomial.eval₂Hom fieldMap
      ![loc (Ideal.Quotient.mk J (MvPolynomial.X (if ax = 0 then 0 else 1))),
        loc (Ideal.Quotient.mk J (MvPolynomial.X 3))]
  have hcomp : qmap.comp (axisPlaneMap ax) = loc.comp (Ideal.Quotient.mk J) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change qmap (axisPlaneMap ax (MvPolynomial.C c)) = loc (Ideal.Quotient.mk J (MvPolynomial.C c))
      rw [axisPlaneMap_apply_C]
      simp only [qmap, MvPolynomial.eval₂Hom_C]
      have : algebraMap FX SeedField c = algebraMap Seeds SeedField (MvPolynomial.C c) := rfl
      rw [this, hfb]
      simp [axisPlace, axisSend, axisBackBase, K1_14_2_2_2_4.toJet_seed,
        K1_14_2.rootIncl, K1_14_2.rootSeeds]
    · intro i
      change qmap (axisPlaneMap ax (MvPolynomial.X i)) = loc (Ideal.Quotient.mk J (MvPolynomial.X i))
      rw [axisPlaneMap_apply_X]
      fin_cases ax <;> fin_cases i <;> simp [qmap, axisVarEquiv, generic]
      · exact (hfb (MvPolynomial.X 0)).trans (by
          simp [axisPlace, axisSend, axisBackBase, zEq, otherAxis, K1_14_2_2_2_4.toJet_seed,
            K1_14_2.rootIncl, K1_14_2.rootSeeds])
      · exact (hfb (MvPolynomial.X 1)).trans (by
          simp [axisPlace, axisSend, axisBackBase, K1_14_2_2_2_4.toJet_ordinate])
      · exact (hfb (MvPolynomial.X 0)).trans (by
          simp [axisPlace, axisSend, axisBackBase, zEq, otherAxis, K1_14_2_2_2_4.toJet_seed,
            K1_14_2.rootIncl, K1_14_2.rootSeeds])
      · exact (hfb (MvPolynomial.X 1)).trans (by
          simp [axisPlace, axisSend, axisBackBase, K1_14_2_2_2_4.toJet_ordinate])
  have hker : J.map (axisPlaneMap ax) ≤ RingHom.ker qmap := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    change qmap (axisPlaneMap ax q) = 0
    rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
  let φ : AxisQuotient ax J →+* AxisTarget ax J := Ideal.Quotient.lift (J.map (axisPlaneMap ax)) qmap hker
  let y : AxisQuotient ax J := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let m := minpoly SeedField y
  have mn : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := SeedField) y)
  have md : m.natDegree ≤ axisLength ax J := minpoly.natDegree_le _
  let d := IsLocalization.integerNormalization (nonZeroDivisors Seeds) m
  obtain ⟨a, ha, scaled⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Seeds) m
  have integral : d.map (algebraMap Seeds SeedField) = Polynomial.C (algebraMap Seeds SeedField a) * m := by
    simpa only [Algebra.smul_def, Polynomial.algebraMap_apply] using scaled
  have dn : d ≠ 0 := (IsFractionRing.integerNormalization_eq_zero_iff (A := Seeds) (p := m)).not.mpr mn
  have an : algebraMap Seeds SeedField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Seeds SeedField)).mpr (nonZeroDivisors.ne_zero ha)
  have hdeg : d.natDegree = m.natDegree := by
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective Seeds SeedField) d, integral,
      natDegree_C_mul an]
  have hcomm : loc.comp ((axisSend J).comp (axisBack ax)) =
      (φ.comp (Polynomial.aeval y).toRingHom).comp (Polynomial.mapRingHom (algebraMap Seeds SeedField)) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro b
      simp only [RingHom.comp_apply, axisBack, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C]
      change loc (axisPlace ax J b) = qmap (MvPolynomial.C (algebraMap Seeds SeedField b))
      rw [← hfb]
      simp [qmap]
    · simp only [RingHom.comp_apply, axisBack, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.coe_mapRingHom, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X]
      change loc (axisSend J (zEq ax)) = qmap (MvPolynomial.X 0)
      fin_cases ax <;>
        simp [qmap, axisSend, zEq, K1_14_2_2_2_4.toJet_seed, K1_14_2.rootIncl, K1_14_2.rootSeeds]
  have hclear : loc (axisSend J (axisBack ax d)) = 0 := by
    change (loc.comp ((axisSend J).comp (axisBack ax))) d = 0
    rw [hcomm]
    change φ (Polynomial.aeval y (d.map (algebraMap Seeds SeedField))) = 0
    rw [integral, map_mul, show Polynomial.aeval y m = 0 from minpoly.aeval .., mul_zero, map_zero]
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (axisDenom ax J) (AxisTarget ax J) _).mp hclear
  obtain ⟨c, hc, he⟩ := s.property
  have cn : c ≠ 0 := nonZeroDivisors.ne_zero hc
  refine ⟨Polynomial.C c * d, mul_ne_zero (Polynomial.C_ne_zero.mpr cn) dn, ?_, ?_⟩
  · rwa [natDegree_C_mul cn, hdeg]
  · have hs' : axisSend J (axisBackBase ax c) * axisSend J (axisBack ax d) = 0 := by
      have h1 : (s : Ambient ⧸ J) * axisSend J (axisBack ax d) = 0 := hs
      rw [← he] at h1
      exact h1
    rw [map_mul, map_mul]
    simpa only [axisBack, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using hs'

private def axisForwardSeed (ax : Fin 2) : Seeds →+* Seeds[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun j : Fin 2 => if j = ax then Polynomial.X else Polynomial.C (MvPolynomial.X 0))

private def axisForward (ax : Fin 2) : Equation →+* Seeds[X] :=
  Polynomial.eval₂RingHom (axisForwardSeed ax) (Polynomial.C (MvPolynomial.X 1))

private theorem axisForward_back (ax : Fin 2) (f : Seeds[X]) :
    axisForward ax (axisBack ax f) = f := by
  have eq : (axisForward ax).comp (axisBack ax) = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro c
        simp [axisForward, axisForwardSeed, axisBack, axisBackBase]
      · intro i
        fin_cases ax <;> fin_cases i <;>
          simp [axisForward, axisForwardSeed, axisBack, axisBackBase, zEq, otherAxis]
    · fin_cases ax <;> simp [axisForward, axisForwardSeed, axisBack, zEq]
  exact DFunLike.congr_fun eq f

private theorem axisForward_deg_ge (ax : Fin 2) (H : Equation) (i : ℕ) :
    (H.coeff i).degreeOf ax ≤ (axisForward ax H).natDegree := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  let k := m ax
  -- Extract coefficient of `X^k` in `axisForward ax H` as a bivariate polynomial in `(X 0, X 1)` over `FX`
  have hcoeff_fwd : ((axisForward ax H).coeff k).coeff
      (Finsupp.single (0 : Fin 2) (m (otherAxis ax)) + Finsupp.single (1 : Fin 2) i) =
      (H.coeff i).coeff m := by
    -- Compute `axisForward ax` term-by-term on `H.as_sum_support` and `(H.coeff j).as_sum`
    have hterm (j : ℕ) (n : Fin 2 →₀ ℕ) (a : FX) :
        axisForward ax (Polynomial.monomial j (MvPolynomial.monomial n a)) =
          Polynomial.monomial (n ax)
            (MvPolynomial.monomial (Finsupp.single 0 (n (otherAxis ax)) + Finsupp.single 1 j) a) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp only [axisForward, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [axisForwardSeed, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, ← Polynomial.C_pow]
      fin_cases ax
      · have hne01 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.zero_eta, otherAxis, ↓reduceIte, hne01, RingHom.comp_apply]
        rw [← Polynomial.C_pow, ← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq,
          Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp only [Finsupp.prod_single_index, pow_zero, map_mul]
        ring
      · have hne10 : (0 : Fin 2) ≠ 1 := by decide
        have hne10' : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.mk_one, otherAxis, ↓reduceIte, hne10, hne10', RingHom.comp_apply]
        rw [← Polynomial.C_pow, ← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq,
          Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp only [Finsupp.prod_single_index, pow_zero, map_mul]
        ring
    conv_lhs => rw [Polynomial.as_sum_support H]
    rw [map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    have hinner : ∀ j ∈ H.support,
        ((axisForward ax (Polynomial.monomial j (H.coeff j))).coeff k).coeff
          (Finsupp.single 0 (m (otherAxis ax)) + Finsupp.single 1 i) =
        if j = i then (H.coeff i).coeff m else 0 := by
      intro j _
      conv_lhs => rw [(H.coeff j).as_sum]
      rw [map_sum (Polynomial.monomial j), map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [hterm, Polynomial.coeff_monomial, Finsupp.single_apply]
        simp only [k, ↓reduceIte, MvPolynomial.coeff_monomial]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : Finsupp.single (0 : Fin 2) (m (otherAxis ax)) + Finsupp.single 1 j ≠
              Finsupp.single 0 (m (otherAxis ax)) + Finsupp.single 1 i := fun h => by
            have h1 := DFunLike.congr_fun h 1
            simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
            exact hji (by simpa using h1)
          simp [hji, hne]
      · intro n _ hnm
        rw [hterm, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hk : n ax = k
        · rw [ite_eq_left_iff.mpr (fun h => (h hk).elim), MvPolynomial.coeff_monomial]
          have hne : Finsupp.single (0 : Fin 2) (n (otherAxis ax)) + Finsupp.single 1 j ≠
              Finsupp.single 0 (m (otherAxis ax)) + Finsupp.single 1 i := fun heq => by
            apply hnm
            ext z
            have h0 := DFunLike.congr_fun heq 0
            simp only [Finsupp.add_apply, Finsupp.single_apply] at h0
            fin_cases ax <;> fin_cases z <;> simp [otherAxis, k] at h0 hk ⊢ <;> omega
          simp [hne]
        · rw [ite_eq_right_iff.mpr (fun h => (hk h).elim)]
          rfl
      · intro hm_not
        rw [MvPolynomial.notMem_support_iff.mp hm_not]
        simp
    rw [Finset.sum_congr rfl hinner]
    by_cases hi : i ∈ H.support
    · simp [hi]
    · have hz : H.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      exfalso
      exact (MvPolynomial.mem_support_iff.mp hm) (by rw [hz]; rfl)
  have hne_coeff : (axisForward ax H).coeff k ≠ 0 := by
    intro h0
    have := hcoeff_fwd
    rw [h0, AddMonoidAlgebra.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this.symm
  exact Polynomial.le_natDegree_of_ne_zero hne_coeff

theorem axisRowMap_C_deg0_eq (ax : Fin 2) (f : Equation) :
    (axisRowMap ax (Polynomial.C f)).degreeOf 0 = KoalaRect.axisDegree f ax := by
  apply le_antisymm
  · refine (axisRowMap_caps ax (Polynomial.C f) (u := KoalaRect.axisDegree f ax) (J := 0) ?_
      (by simp)).1
    intro j i
    cases j with
    | zero =>
      rw [Polynomial.coeff_C_zero]
      exact (KoalaRect.axisDegree_le_iff f ax _).mp le_rfl i
    | succ j =>
      simp [Polynomial.coeff_C_succ]
  · let emb : Seeds[X] →+* Plane SeedField :=
      Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap Seeds SeedField)) (MvPolynomial.X 0)
    have hcomp : emb.comp (axisForward ax) = (axisRowMap ax).comp Polynomial.C := by
      apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, axisForward, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            axisForwardSeed, MvPolynomial.eval₂Hom_C, emb, axisRowMap, K1_14_2_2_2_4.toJet_seed,
            K1_14_2.rootIncl, K1_14_2.rootSeeds, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.rename_C, axisPlaneMap_apply_C]
          rfl
        · intro j
          simp only [RingHom.comp_apply, axisForward, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            axisRowMap, K1_14_2_2_2_4.toJet_seed]
          fin_cases ax <;> fin_cases j <;>
            simp [emb, axisForwardSeed, axisPlaneMap_apply_X, axisVarEquiv, generic,
              K1_14_2.rootIncl, K1_14_2.rootSeeds]
      · simp only [RingHom.comp_apply, axisForward, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          axisRowMap, K1_14_2_2_2_4.toJet_ordinate]
        fin_cases ax <;> simp [emb, axisPlaneMap_apply_X, axisVarEquiv, generic]
    have heq : axisRowMap ax (Polynomial.C f) = emb (axisForward ax f) :=
      (DFunLike.congr_fun hcomp f).symm
    have hcoeff_emb (p : Seeds[X]) (k : ℕ) :
        (emb p).coeff (Finsupp.single (0 : Fin 2) k) = algebraMap Seeds SeedField (p.coeff k) := by
      conv_lhs => rw [Polynomial.as_sum_support p]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hterm (n : ℕ) :
          (emb (Polynomial.monomial n (p.coeff n))).coeff (Finsupp.single (0 : Fin 2) k) =
            if n = k then algebraMap Seeds SeedField (p.coeff k) else 0 := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp only [emb, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
          RingHom.comp_apply]
        rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        by_cases hnk : n = k
        · subst hnk; simp
        · have hne : Finsupp.single (0 : Fin 2) n ≠ Finsupp.single (0 : Fin 2) k := fun h =>
            hnk (by simpa using DFunLike.congr_fun h 0)
          simp [hnk, hne]
      rw [Finset.sum_congr rfl fun n _ => hterm n]
      by_cases hk : k ∈ p.support
      · simp [hk]
      · simp [Polynomial.notMem_support_iff.mp hk]
    rw [KoalaRect.axisDegree_le_iff]
    intro i
    refine (axisForward_deg_ge ax f i).trans ?_
    by_cases hf0 : axisForward ax f = 0
    · simp [hf0]
    · set d := (axisForward ax f).natDegree
      have hlead : (axisForward ax f).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
      have hmem : Finsupp.single (0 : Fin 2) d ∈ (axisRowMap ax (Polynomial.C f)).support := by
        rw [MvPolynomial.mem_support_iff, heq, hcoeff_emb]
        exact (map_ne_zero_iff _ (IsFractionRing.injective Seeds SeedField)).mpr hlead
      have hle : (Finsupp.single (0 : Fin 2) d) 0 ≤ (axisRowMap ax (Polynomial.C f)).degreeOf 0 :=
        (MvPolynomial.degreeOf_le_iff.mp (le_refl _)) _ hmem
      simpa using hle

theorem axisRowMap_C_deg1 (ax : Fin 2) (f : Equation) :
    (axisRowMap ax (Polynomial.C f)).degreeOf 1 = 0 :=
  Nat.eq_zero_of_le_zero (axisRowMap_caps ax (Polynomial.C f) (u := KoalaRect.axisDegree f ax)
    (J := 0) (fun j i => by
      cases j with
      | zero => rw [Polynomial.coeff_C_zero]; exact (KoalaRect.axisDegree_le_iff f ax _).mp le_rfl i
      | succ j => simp [Polynomial.coeff_C_succ]) (by simp)).2

/-- Projected `KoalaRect.axisDegree H ax` bound from any finite set of ambient sources
covering `parents`: `KoalaRect.axisDegree H ax <= ∑ J ∈ sources, axisLength ax J`. -/
theorem projected_axisDegree_le (ax : Fin 2) {parents : Finset Surface} {H : Equation}
    (proj : ProjectedProduct parents H) (sources : Finset (Ideal Ambient))
    (hfin : ∀ J ∈ sources, Module.Finite SeedField (AxisQuotient ax J))
    (origins : ∀ q ∈ parents, ∃ J ∈ sources, q.asIdeal = J.comap toJet) :
    KoalaRect.axisDegree H ax ≤ ∑ J ∈ sources, axisLength ax J := by
  classical
  choose p pn pd vanish using fun J : sources => axis_annihilator ax J.val (hfin J.val J.property)
  let D : Seeds[X] := ∏ J : sources, p J
  have dn : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun J _ => pn J
  have hdeg : D.natDegree ≤ ∑ J ∈ sources, axisLength ax J := by
    calc
      D.natDegree = ∑ J : sources, (p J).natDegree := Polynomial.natDegree_prod _ _ (fun J _ => pn J)
      _ ≤ ∑ J : sources, axisLength ax J.val := Finset.sum_le_sum fun J _ => pd J
      _ = ∑ J ∈ sources, axisLength ax J := Finset.sum_attach sources (axisLength ax)
  have hdiv : H ∣ axisBack ax D := by
    apply _root_.Research6966.NativeOrdinateMass.divides_of_member proj
    intro q hq
    obtain ⟨J, hJ, eq⟩ := origins q hq
    rw [eq]
    change toJet (Polynomial.C (axisBack ax D)) ∈ J
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change axisSend J (axisBack ax D) = 0
    have hprod : axisSend J (axisBack ax D) = ∏ x : sources, axisSend J (axisBack ax (p x)) := by
      simp only [D, map_prod]
    rw [hprod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨J, hJ⟩ : sources)) (vanish ⟨J, hJ⟩)
  have hdivF : axisForward ax H ∣ D := by
    have h := map_dvd (axisForward ax) hdiv
    rwa [axisForward_back] at h
  rw [KoalaRect.axisDegree_le_iff]
  intro i
  exact (axisForward_deg_ge ax H i).trans ((Polynomial.natDegree_le_of_dvd hdivF dn).trans hdeg)

end
end AxisSliceBezout

/-! ## Section 3: Single-Axis `NearMarked.count64` Price and `markedDebitS2` (`A = 179,652`) -/
section OwnedCountS2
open _root_.Research6966 _root_.Research6969

def coeffP (e : ℕ) : ℕ :=
  if e = 0 then 0 else Near6969FactorPrice.rate (max 3 e) + 2 * e - 1

theorem coeffP_zero : coeffP 0 = 0 := rfl

theorem coeffP_pos_eq {e : ℕ} (he : e ≠ 0) :
    coeffP e = Near6969FactorPrice.rate (max 3 e) + 2 * e - 1 := by
  simp [coeffP, he]

theorem coeffP_mul_p_eq {e : ℕ} (he : e ≠ 0) :
    coeffP e * p = JointLedger.coefficient e := by
  simp [coeffP, he, JointLedger.coefficient]

theorem coeffP_mono : Monotone coeffP := by
  intro i j hij
  by_cases hi : i = 0
  · subst hi; simp [coeffP]
  · have hj : j ≠ 0 := by omega
    rw [coeffP_pos_eq hi, coeffP_pos_eq hj]
    exact Nat.sub_le_sub_right
      (Nat.add_le_add (Near6969FactorPrice.rate_mono (max_le_max_left 3 hij))
        (Nat.mul_le_mul_left 2 hij)) _

/-- Two-axis marked tariff using `NativeMarkedTariff.width v x y <= x + p * y`. -/
def priceS2Axis (e x y : ℕ) : ℕ :=
  if e = 0 then 0 else coeffP e * (x + p * y) + (max 3 e - 1) * e

def priceS2 (e v vy : ℕ) : ℕ := priceS2Axis e v vy

theorem owned_count_s2_axis_6978 {u del} {M : P1.ModelAt 33911 u del} {Γ S : Finset K}
    (F : P1.FamilyAt 179652 M Γ) (sub : S ⊆ Γ) (hi : M.overhead.toNat ≤ 2733) (f : Equation)
    (prim : f.IsPrimitive) (sep : (f.map (algebraMap Seeds SeedField)).Separable)
    (grade : f.natDegree < 64) {v x y : ℕ}
    (cap : K1_14_4.seedDegree f ≤ v)
    (capX : KoalaRect.axisDegree f 0 ≤ x) (capY : KoalaRect.axisDegree f 1 ≤ y)
    (small : (2 * f.natDegree - 1) * x < p)
    (roots : ∀ γ ∈ S, (f.map (graphEval (M.label γ))).eval (atX (F.scalar γ)) = 0) :
    S.card ≤ priceS2Axis f.natDegree x y := by
  by_cases hz : f.natDegree = 0
  · have hEmpty : S = ∅ := by
      have unit := Research6969.JointOwnership.zero_grade_unit prim hz
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hzm
      have nu : IsUnit ((f.map (graphEval (M.label z))).eval (atX (F.scalar z))) :=
        (unit.map (Polynomial.mapRingHom (graphEval (M.label z)))).map
          (Polynomial.evalRingHom (atX (F.scalar z)))
      exact nu.ne_zero (roots z hzm)
    simp [hEmpty]
  · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero hz
    have all : ∀ i, (f.coeff i).totalDegree ≤ v := (K1_14_4.seedDegree_le_iff ..).mp cap
    have hc := NearMarked.count64 F sub hi hpos sep (max 3 f.natDegree) v x y
      (le_max_left ..) (max_lt (by decide) grade) (le_max_right ..) all capX capY
      ((Nat.mul_le_mul_left _ capX).trans_lt small) roots
    rw [priceS2Axis, ite_eq_right_iff.mpr (fun h => (hz h).elim), coeffP_pos_eq hz]
    exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _)

theorem owned_count_s2_6978 {u del} {M : P1.ModelAt 33911 u del} {Γ S : Finset K}
    (F : P1.FamilyAt 179652 M Γ) (sub : S ⊆ Γ) (hi : M.overhead.toNat ≤ 2733) (f : Equation)
    (prim : f.IsPrimitive) (sep : (f.map (algebraMap Seeds SeedField)).Separable)
    (grade : f.natDegree < 64) {v vy : ℕ}
    (cap : K1_14_4.seedDegree f ≤ v) (capY : KoalaRect.axisDegree f 1 ≤ vy)
    (small : (2 * f.natDegree - 1) * v < p)
    (roots : ∀ γ ∈ S, (f.map (graphEval (M.label γ))).eval (atX (F.scalar γ)) = 0) :
    S.card ≤ priceS2 f.natDegree v vy :=
  owned_count_s2_axis_6978 F sub hi f prim sep grade cap
    ((axisDegree_le_seedDegree f 0).trans cap) capY small roots

theorem marked_fee_s2 {e n x y grade : ℕ} (le : e ≤ n) (bound : e ≤ grade) (ge : 3 ≤ grade) :
    priceS2Axis e x y ≤ coeffP n * (x + p * y) + grade ^ 2 := by
  by_cases zero : e = 0
  · simp [zero, priceS2Axis]
  · rw [priceS2Axis, ite_eq_right_iff.mpr (fun h => (zero h).elim), pow_two]
    have tail : max 3 e - 1 ≤ grade := (Nat.sub_le ..).trans (max_le ge bound)
    exact Nat.add_le_add
      (Nat.mul_le_mul_right (x + p * y) (coeffP_mono le))
      (Nat.mul_le_mul tail bound)

def markedDebitS2 (seedMass seedMassY seedCredit e : ℕ) : ℕ :=
  if e = 0 then 0 else
    (coeffP e * p - seedCredit) * seedMassY + coeffP e * seedMass + (max 3 e - 1) * e

theorem marked_debit_s2_bound {total paid fee ordCredit seedCredit seedMass seedMassY e v vy : ℕ}
    (hCov : total ≤ paid + priceS2 e v vy)
    (hBill : paid + ordCredit * e + seedCredit * v ≤ fee)
    (hvy_le_v : vy ≤ v) (hv : v ≤ seedMass) (hvy : vy ≤ seedMassY) :
    total + ordCredit * e ≤ fee + markedDebitS2 seedMass seedMassY seedCredit e := by
  by_cases he : e = 0
  · simp only [he, priceS2, priceS2Axis, markedDebitS2, ite_true, Nat.mul_zero, add_zero] at hCov hBill ⊢
    omega
  · rw [priceS2, priceS2Axis, ite_eq_right_iff.mpr (fun h => (he h).elim)] at hCov
    rw [markedDebitS2, if_neg he]
    zify at hCov hBill hvy_le_v hv hvy ⊢
    have hp : (p : ℤ) = 2130706433 := rfl
    by_cases hge : seedCredit ≤ coeffP e * p
    · have hsub : (((coeffP e * p - seedCredit : ℕ) : ℤ)) = (coeffP e : ℤ) * (p : ℤ) - (seedCredit : ℤ) := by
        rw [Nat.cast_sub hge, Nat.cast_mul]
      rw [hsub]
      have hgeZ : (seedCredit : ℤ) ≤ (coeffP e : ℤ) * (p : ℤ) := by exact_mod_cast hge
      have h1 : ((coeffP e : ℤ) * (p : ℤ) - (seedCredit : ℤ)) * (vy : ℤ) ≤
          ((coeffP e : ℤ) * (p : ℤ) - (seedCredit : ℤ)) * (seedMassY : ℤ) :=
        mul_le_mul_of_nonneg_left hvy (sub_nonneg.mpr hgeZ)
      have h2 : (seedCredit : ℤ) * vy ≤ (seedCredit : ℤ) * v :=
        mul_le_mul_of_nonneg_left hvy_le_v (by positivity)
      have h3 : (coeffP e : ℤ) * v ≤ (coeffP e : ℤ) * seedMass :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      rw [hp] at h1 ⊢
      linarith
    · have hlt : coeffP e * p < seedCredit := Nat.lt_of_not_ge hge
      have hzero : coeffP e * p - seedCredit = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
      rw [hzero]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      have h1 : (coeffP e : ℤ) * p * vy ≤ (seedCredit : ℤ) * v := by
        calc
          (coeffP e : ℤ) * p * vy ≤ (coeffP e : ℤ) * p * v :=
            mul_le_mul_of_nonneg_left hvy_le_v (by positivity)
          _ ≤ (seedCredit : ℤ) * v :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hlt) (by positivity)
      have h2 : (coeffP e : ℤ) * v ≤ (coeffP e : ℤ) * seedMass :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      rw [hp] at h1
      linarith

end OwnedCountS2

/-! ## Section 4: Sound Ordinary Ledger & Vertex-Cut Surface Bound -/
section OrdinaryLedgerS2

def rawCoeffP (off : ℕ) : ℕ := coeffP off

def dueS2_zero_seed (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree maxOn : ℕ)
    (whole : Bool) (fixed y : ℤ) : ℤ :=
  let offCp : ℤ := (rawCoeffP off : ℤ)
  let offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  let ord : ℤ := if whole then 0 else m.ordinateCredit
  let full : ℤ := if whole then (m.ordinateCredit : ℤ) * minDegree else 0
  (m.fee : ℤ) + 2 * (gradeCap : ℤ) ^ 2 + offNet * mWidY + offCp * m.seedMass + fixed - full +
    (y - ord) * (if 0 ≤ y - ord then (maxOn : ℤ) else ((minDegree - off : ℕ) : ℤ))

def dueS2_marked (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree _maxOn maxSeed onCap : ℕ)
    (fixed : ℤ) : ℤ :=
  let offCp : ℤ := (rawCoeffP off : ℤ)
  let offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  let onCp : ℤ := (rawCoeffP onCap : ℤ)
  let onSeed : ℤ := onCp * (p : ℤ)
  let cSeedEff : ℤ := (min maxSeed mWidY : ℕ)
  let full : ℤ := (m.ordinateCredit : ℤ) * minDegree
  (m.fee : ℤ) + 2 * (gradeCap : ℤ) ^ 2 + offNet * mWidY + offCp * m.seedMass +
    onCp * maxSeed + max 0 (onSeed - m.seedCredit - offNet) * cSeedEff + fixed - full

def dueS2_surface (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree maxOn maxSeed : ℕ)
    (fixed y seed : ℤ) : ℤ :=
  let offCp : ℤ := (rawCoeffP off : ℤ)
  let offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  let p1 : ℤ := offNet * mWidY + offCp * m.seedMass + max 0 (seed - m.seedCredit) * maxSeed
  let p2 : ℤ := offNet * m.seedMass + max 0 (seed - m.seedCredit - offNet) * maxSeed
  (m.fee : ℤ) + 2 * (gradeCap : ℤ) ^ 2 + min p1 p2 + fixed +
    (y - m.ordinateCredit) *
      (if 0 ≤ y - m.ordinateCredit then (maxOn : ℤ) else ((minDegree - off : ℕ) : ℤ))

/-- Tighter vertex-cut surface due over `{0 <= off0 <= M, 0 <= off1 <= M,
0 <= onSeed <= min maxSeed (2 * M), off1 + onSeed <= 2 * M}` where `M = mWidY`. -/
def dueS2_surface_vc (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree maxOn maxSeed : ℕ)
    (fixed y seed : ℤ) : ℤ :=
  let offCp : ℤ := (rawCoeffP off : ℤ)
  let offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  let sDiff : ℤ := max 0 (seed - m.seedCredit)
  let cCap : ℕ := min maxSeed (2 * mWidY)
  let csLo : ℤ := (min cCap mWidY : ℕ)
  let csHi : ℤ := ((cCap - mWidY : ℕ) : ℤ)
  let pVc : ℤ := offCp * mWidY + offNet * mWidY + sDiff * csLo + max 0 (sDiff - offNet) * csHi
  let p2 : ℤ := offNet * m.seedMass + max 0 (seed - m.seedCredit - offNet) * maxSeed
  (m.fee : ℤ) + 2 * (gradeCap : ℤ) ^ 2 + min pVc p2 + fixed +
    (y - m.ordinateCredit) *
      (if 0 ≤ y - m.ordinateCredit then (maxOn : ℤ) else ((minDegree - off : ℕ) : ℤ))

private theorem choose_deg_aux (c : ℤ) {d lo hi : ℕ} (hlo : lo ≤ d) (hhi : d ≤ hi) :
    c * (d : ℤ) ≤ c * (if 0 ≤ c then (hi : ℤ) else (lo : ℤ)) := by
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) h
  · exact mul_le_mul_of_nonpos_left (by exact_mod_cast hlo) (le_of_not_ge h)

private theorem off_s2_net_le (offCp seedCredit : ℤ) {offSeed offAxis0 offAxis1 : ℕ}
    (hSC : 0 ≤ seedCredit) (hax_le : offAxis1 ≤ offSeed) :
    offCp * ((offAxis0 : ℤ) + (p : ℤ) * offAxis1) - seedCredit * offSeed ≤
      max 0 (offCp * (p : ℤ) - seedCredit) * offAxis1 + offCp * offAxis0 := by
  have h1 : seedCredit * (offAxis1 : ℤ) ≤ seedCredit * (offSeed : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hax_le) hSC
  have h2 : (offCp * (p : ℤ) - seedCredit) * (offAxis1 : ℤ) ≤
      max 0 (offCp * (p : ℤ) - seedCredit) * (offAxis1 : ℤ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

theorem counts_s2_zero_seed (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree maxOn : ℕ)
    (whole : Bool) (fixed y : ℤ)
    {total paid onMarks offMarks onDegree offDegree onSeed offSeed offAxis1 : ℕ}
    (hCov : total ≤ paid + (onMarks + offMarks))
    (hBill : paid + m.ordinateCredit * (onDegree + offDegree) +
      m.seedCredit * (onSeed + offSeed) ≤ m.fee)
    (hOff : offDegree ≤ off) (hLarge : minDegree ≤ onDegree + offDegree)
    (hYCap : onDegree ≤ maxOn) (hSeed : onSeed + offSeed ≤ m.seedMass)
    (hOffAxLe : offAxis1 ≤ offSeed) (hOffAxCap : offAxis1 ≤ mWidY)
    (hOnFee : (onMarks : ℤ) ≤ (gradeCap : ℤ) ^ 2 + fixed + y * onDegree)
    (hOffFee : (offMarks : ℤ) ≤
      (rawCoeffP off : ℤ) * ((offSeed : ℤ) + (p : ℤ) * offAxis1) + (gradeCap : ℤ) ^ 2) :
    (total : ℤ) ≤ dueS2_zero_seed m mWidY gradeCap off minDegree maxOn whole fixed y := by
  unfold dueS2_zero_seed
  dsimp only
  set offCp : ℤ := (rawCoeffP off : ℤ)
  set offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  set ord : ℤ := if whole then 0 else m.ordinateCredit
  set full : ℤ := if whole then (m.ordinateCredit : ℤ) * minDegree else 0
  have hBillZ : (paid : ℤ) + m.ordinateCredit * ((onDegree : ℤ) + offDegree) +
      m.seedCredit * ((onSeed : ℤ) + offSeed) ≤ m.fee := by exact_mod_cast hBill
  have hPaidOrd : (paid : ℤ) + ord * (onDegree : ℤ) + full +
      m.seedCredit * (offSeed : ℤ) ≤ m.fee := by
    have hOnS : (0 : ℤ) ≤ m.seedCredit * (onSeed : ℤ) := by positivity
    cases whole with
    | false =>
      have hOffD : (0 : ℤ) ≤ m.ordinateCredit * (offDegree : ℤ) := by positivity
      simp only [ord, full, Bool.false_eq_true, ↓reduceIte, add_zero] at *
      linarith
    | true =>
      have hMin : (m.ordinateCredit : ℤ) * minDegree ≤
          m.ordinateCredit * ((onDegree : ℤ) + offDegree) := by
        exact_mod_cast Nat.mul_le_mul_left m.ordinateCredit hLarge
      simp only [ord, full, ↓reduceIte, zero_mul, add_zero] at *
      linarith
  have hOffNet := off_s2_net_le offCp m.seedCredit (offAxis0 := offSeed) (by positivity) hOffAxLe
  have hAxM : offNet * (offAxis1 : ℤ) ≤ offNet * (mWidY : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hOffAxCap) (le_max_left _ _)
  have hSeedM : offCp * (offSeed : ℤ) ≤ offCp * (m.seedMass : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_add_left offSeed onSeed).trans hSeed)
      (by positivity)
  have hLow : minDegree - off ≤ onDegree := by omega
  have hDeg := choose_deg_aux (y - ord) hLow hYCap
  have hCovZ : (total : ℤ) ≤ paid + ((onMarks : ℤ) + offMarks) := by exact_mod_cast hCov
  linarith

theorem counts_s2_marked (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree maxOn maxSeed onCap : ℕ)
    (fixed : ℤ)
    {total paid onMarks offMarks onDegree offDegree onSeed offSeed onAxis1 offAxis1 : ℕ}
    (hCov : total ≤ paid + (onMarks + offMarks))
    (hBill : paid + m.ordinateCredit * (onDegree + offDegree) +
      m.seedCredit * (onSeed + offSeed) ≤ m.fee)
    (hLarge : minDegree ≤ onDegree + offDegree)
    (hOnSeedCap : onSeed ≤ maxSeed) (hSeed : onSeed + offSeed ≤ m.seedMass)
    (hOnAxLe : onAxis1 ≤ onSeed) (hOffAxLe : offAxis1 ≤ offSeed)
    (hAxSum : onAxis1 + offAxis1 ≤ mWidY)
    (hOnFee : (onMarks : ℤ) ≤
      (gradeCap : ℤ) ^ 2 + fixed + (rawCoeffP onCap : ℤ) * ((onSeed : ℤ) + (p : ℤ) * onAxis1))
    (hOffFee : (offMarks : ℤ) ≤
      (rawCoeffP off : ℤ) * ((offSeed : ℤ) + (p : ℤ) * offAxis1) + (gradeCap : ℤ) ^ 2) :
    (total : ℤ) ≤ dueS2_marked m mWidY gradeCap off minDegree maxOn maxSeed onCap fixed := by
  unfold dueS2_marked
  dsimp only
  set offCp : ℤ := (rawCoeffP off : ℤ)
  set offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  set onCp : ℤ := (rawCoeffP onCap : ℤ)
  set onSeedR : ℤ := onCp * (p : ℤ)
  have hBillZ : (paid : ℤ) + m.ordinateCredit * ((onDegree : ℤ) + offDegree) +
      m.seedCredit * ((onSeed : ℤ) + offSeed) ≤ m.fee := by exact_mod_cast hBill
  have hMin : (m.ordinateCredit : ℤ) * minDegree ≤
      m.ordinateCredit * ((onDegree : ℤ) + offDegree) := by
    exact_mod_cast Nat.mul_le_mul_left m.ordinateCredit hLarge
  have hOffNet := off_s2_net_le offCp m.seedCredit (offAxis0 := offSeed) (by positivity) hOffAxLe
  have hOnSC : (m.seedCredit : ℤ) * onAxis1 ≤ (m.seedCredit : ℤ) * onSeed :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hOnAxLe) (by positivity)
  have hOnAxBound : onAxis1 ≤ min maxSeed mWidY :=
    le_min (hOnAxLe.trans hOnSeedCap) ((Nat.le_add_right onAxis1 offAxis1).trans hAxSum)
  have hOnExcess : (onSeedR - m.seedCredit - offNet) * (onAxis1 : ℤ) ≤
      max 0 (onSeedR - m.seedCredit - offNet) * ((min maxSeed mWidY : ℕ) : ℤ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hOnAxBound) (le_max_left _ _))
  have hAxM : offNet * ((onAxis1 : ℤ) + offAxis1) ≤ offNet * (mWidY : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hAxSum) (le_max_left _ _)
  have hOffSM : offCp * (offSeed : ℤ) ≤ offCp * (m.seedMass : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_add_left offSeed onSeed).trans hSeed)
      (by positivity)
  have hOnSM : onCp * (onSeed : ℤ) ≤ onCp * (maxSeed : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hOnSeedCap) (by positivity)
  have hCovZ : (total : ℤ) ≤ paid + ((onMarks : ℤ) + offMarks) := by exact_mod_cast hCov
  linarith

theorem counts_s2_surface (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree maxOn maxSeed : ℕ)
    (fixed y seed : ℤ)
    {total paid onMarks offMarks onDegree offDegree onSeed offSeed offAxis1 : ℕ}
    (hCov : total ≤ paid + (onMarks + offMarks))
    (hBill : paid + m.ordinateCredit * (onDegree + offDegree) +
      m.seedCredit * (onSeed + offSeed) ≤ m.fee)
    (hOff : offDegree ≤ off) (hLarge : minDegree ≤ onDegree + offDegree)
    (hYCap : onDegree ≤ maxOn) (hOnSeedCap : onSeed ≤ maxSeed)
    (hSeed : onSeed + offSeed ≤ m.seedMass)
    (hOffAxLe : offAxis1 ≤ offSeed) (hOffAxCap : offAxis1 ≤ mWidY)
    (hOnFee : (onMarks : ℤ) ≤ (gradeCap : ℤ) ^ 2 + fixed + y * onDegree + seed * onSeed)
    (hOffFeeS2 : (offMarks : ℤ) ≤
      (rawCoeffP off : ℤ) * ((offSeed : ℤ) + (p : ℤ) * offAxis1) + (gradeCap : ℤ) ^ 2)
    (hOffFeeStd : (offMarks : ℤ) ≤
      (rawCoeffP off : ℤ) * (p : ℤ) * offSeed + (gradeCap : ℤ) ^ 2) :
    (total : ℤ) ≤ dueS2_surface m mWidY gradeCap off minDegree maxOn maxSeed fixed y seed := by
  unfold dueS2_surface
  dsimp only
  set offCp : ℤ := (rawCoeffP off : ℤ)
  set offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  have hBillZ : (paid : ℤ) + m.ordinateCredit * ((onDegree : ℤ) + offDegree) +
      m.seedCredit * ((onSeed : ℤ) + offSeed) ≤ m.fee := by exact_mod_cast hBill
  have hOffD : (0 : ℤ) ≤ m.ordinateCredit * (offDegree : ℤ) := by positivity
  have hLow : minDegree - off ≤ onDegree := by omega
  have hDeg := choose_deg_aux (y - m.ordinateCredit) hLow hYCap
  have hCovZ : (total : ℤ) ≤ paid + ((onMarks : ℤ) + offMarks) := by exact_mod_cast hCov
  suffices hMin :
      (offMarks : ℤ) - (gradeCap : ℤ) ^ 2 + seed * (onSeed : ℤ) -
          m.seedCredit * ((onSeed : ℤ) + offSeed) ≤
        min (offNet * mWidY + offCp * m.seedMass + max 0 (seed - m.seedCredit) * maxSeed)
            (offNet * m.seedMass + max 0 (seed - m.seedCredit - offNet) * maxSeed) by
    linarith
  apply le_min
  · have hOffNet := off_s2_net_le offCp m.seedCredit (offAxis0 := offSeed) (by positivity) hOffAxLe
    have hAxM : offNet * (offAxis1 : ℤ) ≤ offNet * (mWidY : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hOffAxCap) (le_max_left _ _)
    have hOffSM : offCp * (offSeed : ℤ) ≤ offCp * (m.seedMass : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_add_left offSeed onSeed).trans hSeed)
        (by positivity)
    have hOnEx : (seed - m.seedCredit) * (onSeed : ℤ) ≤
        max 0 (seed - m.seedCredit) * (maxSeed : ℤ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hOnSeedCap) (le_max_left _ _))
    linarith
  · have h1 : (offCp * (p : ℤ) - m.seedCredit) * (offSeed : ℤ) ≤ offNet * (offSeed : ℤ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h2 : offNet * ((onSeed : ℤ) + offSeed) ≤ offNet * (m.seedMass : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hSeed) (le_max_left _ _)
    have h3 : (seed - m.seedCredit - offNet) * (onSeed : ℤ) ≤
        max 0 (seed - m.seedCredit - offNet) * (maxSeed : ℤ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hOnSeedCap) (le_max_left _ _))
    linarith

/-- Exact vertex-cut linear-program inequality on
`{0 <= x <= M, 0 <= y <= C, x + y <= 2 * M}` for nonneg weights `a, b`. -/
theorem vertex_cut_lp {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {M C x y : ℕ}
    (hx : x ≤ M) (hy : y ≤ C) (hsum : x + y ≤ 2 * M) :
    a * (x : ℤ) + b * (y : ℤ) ≤
      a * (M : ℤ) + b * ((min C M : ℕ) : ℤ) + max 0 (b - a) * (((C - M : ℕ) : ℤ)) := by
  by_cases hyM : y ≤ M
  · have h1 : a * (x : ℤ) ≤ a * (M : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hx) ha
    have h2 : b * (y : ℤ) ≤ b * ((min C M : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast le_min hy hyM) hb
    have h3 : (0 : ℤ) ≤ max 0 (b - a) * (((C - M : ℕ) : ℤ)) :=
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
    linarith
  · have hMlt : M < y := Nat.lt_of_not_ge hyM
    have hMC : M ≤ C := (Nat.le_of_lt hMlt).trans hy
    have hmin : min C M = M := min_eq_right hMC
    have hsubC : (((C - M : ℕ) : ℤ)) = (C : ℤ) - (M : ℤ) := Nat.cast_sub hMC
    have hsubY : (y : ℤ) - (M : ℤ) ≤ (C : ℤ) - (M : ℤ) := by
      have : (y : ℤ) ≤ (C : ℤ) := by exact_mod_cast hy
      linarith
    have hYnonneg : (0 : ℤ) ≤ (y : ℤ) - (M : ℤ) := by
      have : (M : ℤ) ≤ (y : ℤ) := by exact_mod_cast Nat.le_of_lt hMlt
      linarith
    have hx2 : (x : ℤ) ≤ 2 * (M : ℤ) - (y : ℤ) := by
      have : (x : ℤ) + (y : ℤ) ≤ 2 * (M : ℤ) := by exact_mod_cast hsum
      linarith
    have hax : a * (x : ℤ) ≤ a * (2 * (M : ℤ) - (y : ℤ)) := mul_le_mul_of_nonneg_left hx2 ha
    have hba : (b - a) * ((y : ℤ) - (M : ℤ)) ≤ max 0 (b - a) * ((C : ℤ) - (M : ℤ)) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hYnonneg).trans
        (mul_le_mul_of_nonneg_left hsubY (le_max_left _ _))
    rw [hmin, hsubC]
    linarith

/-- Soundness Theorem 4 (`counts_s2_surface_vc`): exact vertex-cut `.surface` bound using
two-axis bounds `offAxis0 <= mWidY`, `offAxis1 <= mWidY`, `m.seedMass <= 2 * mWidY`. -/
theorem counts_s2_surface_vc (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree maxOn maxSeed : ℕ)
    (fixed y seed : ℤ)
    {total paid onMarks offMarks onDegree offDegree onSeed offSeed offAxis0 offAxis1 : ℕ}
    (hCov : total ≤ paid + (onMarks + offMarks))
    (hBill : paid + m.ordinateCredit * (onDegree + offDegree) +
      m.seedCredit * (onSeed + offSeed) ≤ m.fee)
    (hOff : offDegree ≤ off) (hLarge : minDegree ≤ onDegree + offDegree)
    (hYCap : onDegree ≤ maxOn) (hOnSeedCap : onSeed ≤ maxSeed)
    (hSeed : onSeed + offSeed ≤ m.seedMass) (hMass2 : m.seedMass ≤ 2 * mWidY)
    (hOffAxLe : offAxis1 ≤ offSeed)
    (hOffAx0Cap : offAxis0 ≤ mWidY) (hOffAx1Cap : offAxis1 ≤ mWidY)
    (hOnFee : (onMarks : ℤ) ≤ (gradeCap : ℤ) ^ 2 + fixed + y * onDegree + seed * onSeed)
    (hOffFeeS2 : (offMarks : ℤ) ≤
      (rawCoeffP off : ℤ) * ((offAxis0 : ℤ) + (p : ℤ) * offAxis1) + (gradeCap : ℤ) ^ 2)
    (hOffFeeStd : (offMarks : ℤ) ≤
      (rawCoeffP off : ℤ) * (p : ℤ) * offSeed + (gradeCap : ℤ) ^ 2) :
    (total : ℤ) ≤ dueS2_surface_vc m mWidY gradeCap off minDegree maxOn maxSeed fixed y seed := by
  unfold dueS2_surface_vc
  dsimp only
  set offCp : ℤ := (rawCoeffP off : ℤ)
  set offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  set sDiff : ℤ := max 0 (seed - m.seedCredit)
  set cCap : ℕ := min maxSeed (2 * mWidY)
  have hBillZ : (paid : ℤ) + m.ordinateCredit * ((onDegree : ℤ) + offDegree) +
      m.seedCredit * ((onSeed : ℤ) + offSeed) ≤ m.fee := by exact_mod_cast hBill
  have hOffD : (0 : ℤ) ≤ m.ordinateCredit * (offDegree : ℤ) := by positivity
  have hLow : minDegree - off ≤ onDegree := by omega
  have hDeg := choose_deg_aux (y - m.ordinateCredit) hLow hYCap
  have hCovZ : (total : ℤ) ≤ paid + ((onMarks : ℤ) + offMarks) := by exact_mod_cast hCov
  suffices hMin :
      (offMarks : ℤ) - (gradeCap : ℤ) ^ 2 + seed * (onSeed : ℤ) -
          m.seedCredit * ((onSeed : ℤ) + offSeed) ≤
        min (offCp * mWidY + offNet * mWidY + sDiff * ((min cCap mWidY : ℕ) : ℤ) +
              max 0 (sDiff - offNet) * (((cCap - mWidY : ℕ) : ℤ)))
            (offNet * m.seedMass + max 0 (seed - m.seedCredit - offNet) * maxSeed) by
    linarith
  apply le_min
  · have hOffNet := off_s2_net_le offCp m.seedCredit (offAxis0 := offAxis0) (by positivity) hOffAxLe
    have hAx0 : offCp * (offAxis0 : ℤ) ≤ offCp * (mWidY : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hOffAx0Cap) (by positivity)
    have hOnS : (seed - m.seedCredit) * (onSeed : ℤ) ≤ sDiff * (onSeed : ℤ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hOnC : onSeed ≤ cCap := le_min hOnSeedCap ((Nat.le_add_right onSeed offSeed).trans (hSeed.trans hMass2))
    have hSum2 : offAxis1 + onSeed ≤ 2 * mWidY := by omega
    have hLP := vertex_cut_lp (a := offNet) (b := sDiff)
      (le_max_left 0 _) (le_max_left 0 _) hOffAx1Cap hOnC hSum2
    linarith
  · have h1 : (offCp * (p : ℤ) - m.seedCredit) * (offSeed : ℤ) ≤ offNet * (offSeed : ℤ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h2 : offNet * ((onSeed : ℤ) + offSeed) ≤ offNet * (m.seedMass : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hSeed) (le_max_left _ _)
    have h3 : (seed - m.seedCredit - offNet) * (onSeed : ℤ) ≤
        max 0 (seed - m.seedCredit - offNet) * (maxSeed : ℤ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hOnSeedCap) (le_max_left _ _))
    linarith

end OrdinaryLedgerS2

end Koala6978.ShaveS2Core
