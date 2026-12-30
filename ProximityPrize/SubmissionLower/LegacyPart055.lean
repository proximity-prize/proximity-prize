import ProximityPrize.SubmissionLower.LegacyPart054

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart055
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace CastelnuovoContract7000
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open SmoothAdjunction7000 P2CechSerre7000 SurfaceAsympRR7000 CastelnuovoLocal7000
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
section ContractedData
structure ContractedPtData (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    (S' : ProjModel C K) (H' : S.Div) where
  hE_smooth : SmoothAdjunction7000.IsSmoothCurve S E
  hnum : 2 ≤ S'.numCoords
  hcoords_mem : ∀ i, S'.coords i ∈ divSpace S H'
  h0_ordE : S.ordVal E (S'.coords 0) = -H' E
  h1_ordE : S.ordVal E (S'.coords 1) = -H' E + 1
  h2_ordE : S.ordVal E (S'.coords 2) = -H' E + 1
  h_i_ordE : ∀ i : Fin (S'.numCoords + 1), i ≠ 0 → -H' E + 1 ≤ S.ordVal E (S'.coords i)
  h_no_common : ∀ P : S.toProjModel.ClosedPt,
    IsUnit (⟨S'.coords 0 / localDivEq S P H', div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 0)⟩ : P.1) ∨
    IsUnit (⟨S'.coords 1 / localDivEq S P H', div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 1)⟩ : P.1) ∨
    IsUnit (⟨S'.coords 2 / localDivEq S P H', div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 2)⟩ : P.1)
  h_s0_E : ∀ P : S.toProjModel.ClosedPt, P.onDiv E →
    IsUnit (⟨S'.coords 0 / localDivEq S P H', div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 0)⟩ : P.1)
  P_u : S.toProjModel.ClosedPt
  P_v : S.toProjModel.ClosedPt
  hPuE : P_u.onDiv E
  hPvE : P_v.onDiv E
  hPuv : P_u ≠ P_v
  h_s1_mem : ∀ P : S.toProjModel.ClosedPt, P.onDiv E →
    S'.coords 1 / (localDivEq S P H' * (localEq S P E).1) ∈ P.1
  h_s2_mem : ∀ P : S.toProjModel.ClosedPt, P.onDiv E →
    S'.coords 2 / (localDivEq S P H' * (localEq S P E).1) ∈ P.1
  h_s1_E : ∀ P : S.toProjModel.ClosedPt, (hPE : P.onDiv E) → P ≠ P_u →
    IsUnit (⟨S'.coords 1 / (localDivEq S P H' * (localEq S P E).1), h_s1_mem P hPE⟩ : P.1)
  h_s1_Pu : LocalSurface2D7000.localInterLength P_u.1
    ⟨S'.coords 1 / (localDivEq S P_u H' * (localEq S P_u E).1), h_s1_mem P_u hPuE⟩ (localEq S P_u E) = 1
  h_s2_Pv : LocalSurface2D7000.localInterLength P_v.1
    ⟨S'.coords 2 / (localDivEq S P_v H' * (localEq S P_v E).1), h_s2_mem P_v hPvE⟩ (localEq S P_v E) = 1
  h_s2_Pu : IsUnit (⟨S'.coords 2 / (localDivEq S P_u H' * (localEq S P_u E).1), h_s2_mem P_u hPuE⟩ : P_u.1)
  h_bpf_off_E : ∀ P : S.toProjModel.ClosedPt, ¬ P.onDiv E →
    ∃ α : Fin (S'.numCoords + 1), α ≠ 0 ∧
      IsUnit (⟨S'.coords α / localDivEq S P H', div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem α)⟩ : P.1)
namespace ContractedPtData
variable {S : SmoothProjSurface C K} {E : S.toProjModel.PrimeDiv}
variable {S' : ProjModel C K} {H' : S.Div}
def u (_D : ContractedPtData S E S' H') : K := S'.coords 1 / S'.coords 0
def v (_D : ContractedPtData S E S' H') : K := S'.coords 2 / S'.coords 0
def t (D : ContractedPtData S E S' H') : K := D.v / D.u
lemma u_ne_zero (D : ContractedPtData S E S' H') : D.u ≠ 0 :=
  div_ne_zero (S'.coords_ne_zero 1) (S'.coords_ne_zero 0)
lemma v_ne_zero (D : ContractedPtData S E S' H') : D.v ≠ 0 :=
  div_ne_zero (S'.coords_ne_zero 2) (S'.coords_ne_zero 0)
lemma t_eq_s2_div_s1 (D : ContractedPtData S E S' H') : D.t = S'.coords 2 / S'.coords 1 := by
  unfold t v u; field_simp [S'.coords_ne_zero 0, S'.coords_ne_zero 1]
lemma ordVal_u (D : ContractedPtData S E S' H') : S.ordVal E D.u = 1 := by
  unfold u
  rw [SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero 1) (S'.coords_ne_zero 0),
    D.h1_ordE, D.h0_ordE]; omega
lemma ordVal_v (D : ContractedPtData S E S' H') : S.ordVal E D.v = 1 := by
  unfold v
  rw [SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero 2) (S'.coords_ne_zero 0),
    D.h2_ordE, D.h0_ordE]; omega
lemma ordVal_t (D : ContractedPtData S E S' H') : S.ordVal E D.t = 0 := by
  unfold t
  rw [SurfaceCanonical7000.ordVal_div S E D.v_ne_zero D.u_ne_zero, D.ordVal_v, D.ordVal_u]; omega
lemma t_mem_E (D : ContractedPtData S E S' H') : D.t ∈ E.1 := by
  have ht0 : D.t ≠ 0 := div_ne_zero D.v_ne_zero D.u_ne_zero
  exact (ordVal_nonneg_iff S E ht0).mp (by rw [D.ordVal_t])
lemma u_mem_E (D : ContractedPtData S E S' H') : D.u ∈ E.1 :=
  (ordVal_nonneg_iff S E D.u_ne_zero).mp (by rw [D.ordVal_u]; omega)
lemma v_mem_E (D : ContractedPtData S E S' H') : D.v ∈ E.1 :=
  (ordVal_nonneg_iff S E D.v_ne_zero).mp (by rw [D.ordVal_v]; omega)
lemma t_mem_closedPt (D : ContractedPtData S E S' H') {P : S.toProjModel.ClosedPt}
    (hPE : P.onDiv E) (hne : P ≠ D.P_u) : D.t ∈ P.1 := by
  have hu1 := D.h_s1_E P hPE hne
  obtain ⟨w, hw⟩ := hu1
  have hden0 : S'.coords 1 / (localDivEq S P H' * (localEq S P E).1) ≠ 0 :=
    div_ne_zero (S'.coords_ne_zero 1) (mul_ne_zero (localDivEq_ne_zero S P H') (localEq_val_ne_zero S P E))
  have hwinv : (w⁻¹ : P.1ˣ).1.1 = (S'.coords 1 / (localDivEq S P H' * (localEq S P E).1))⁻¹ := by
    have h1 := congr_arg Subtype.val w.mul_inv
    have h2 : w.1.1 = S'.coords 1 / (localDivEq S P H' * (localEq S P E).1) := congr_arg Subtype.val hw
    apply mul_left_cancel₀ hden0; rw [mul_inv_cancel₀ hden0, ← h2]; exact h1
  have hteq : D.t = (S'.coords 2 / (localDivEq S P H' * (localEq S P E).1)) * (w⁻¹ : P.1ˣ).1.1 := by
    rw [hwinv, D.t_eq_s2_div_s1]
    field_simp [localDivEq_ne_zero S P H', localEq_val_ne_zero S P E, S'.coords_ne_zero 1]
  rw [hteq]
  exact P.1.mul_mem (D.h_s2_mem P hPE) (w⁻¹ : P.1ˣ).1.2
private lemma coprime_localEq_of_ordVal_zero (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    {P : S.toProjModel.ClosedPt} (hPE : P.onDiv E)
    {a : P.1} (ha0 : a ≠ 0) (ha_ordE : S.ordVal E a.1 = 0) :
    ∀ (p : Ideal P.1) [p.IsPrime], p.height = 1 → ¬ (a ∈ p ∧ localEq S P E ∈ p) := by
  intro p hp hht ⟨hap, heP⟩
  have hq := primeDiv_comap_height_one S P E hPE
  have hq_span := localEq_span_of_onDiv S P E hPE
  have hpr : (Ideal.span ({localEq S P E} : Set P.1)).IsPrime := hq_span ▸ hq.1
  have hne_bot : Ideal.span ({localEq S P E} : Set P.1) ≠ ⊥ := hq_span ▸ hq.2.1
  have hspan_lt_max : Ideal.span ({localEq S P E} : Set P.1) < maximalIdeal P.1 :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpr.ne_top) (hq_span ▸ hq.2.2.1)
  have hle : Ideal.span ({localEq S P E} : Set P.1) ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr heP
  have hp_lt_max : p < maximalIdeal P.1 :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ((IsSmoothLocal2D.height_eq_one_iff p).mp hht).2
  have hEq_p : p = Ideal.span ({localEq S P E} : Set P.1) :=
    (IsSmoothLocal2D.eq_of_prime_lt_prime hne_bot hp_lt_max hle).symm
  rw [hEq_p] at hap
  obtain ⟨q, hq_eq⟩ := Ideal.mem_span_singleton.mp hap
  have hq0 : q.1 ≠ 0 := fun h0 => ha0 (by
    have hq_zero : q = 0 := Subtype.ext h0
    rw [hq_zero, mul_zero] at hq_eq; exact hq_eq)
  have hval : a.1 = (localEq S P E).1 * q.1 := congr_arg Subtype.val hq_eq
  rw [hval, ordVal_mul S E (localEq_val_ne_zero S P E) hq0, ordVal_localEq_self S P E hPE] at ha_ordE
  have hq_nn : 0 ≤ S.ordVal E q.1 := (ordVal_nonneg_iff S E hq0).mpr (hPE q.2)
  omega
lemma tInv_mem_Pu_and_len_one (D : ContractedPtData S E S' H') :
    ∃ hmem : D.t⁻¹ ∈ D.P_u.1,
      LocalSurface2D7000.localInterLength D.P_u.1 ⟨D.t⁻¹, hmem⟩ (localEq S D.P_u E) = 1 := by
  have hu2 := D.h_s2_Pu
  obtain ⟨w, hw⟩ := hu2
  have hden0 : S'.coords 2 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1) ≠ 0 :=
    div_ne_zero (S'.coords_ne_zero 2) (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (localEq_val_ne_zero S D.P_u E))
  have hwinv : (w⁻¹ : D.P_u.1ˣ).1.1 = (S'.coords 2 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1))⁻¹ := by
    have h1 := congr_arg Subtype.val w.mul_inv
    have h2 : w.1.1 = S'.coords 2 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1) := congr_arg Subtype.val hw
    apply mul_left_cancel₀ hden0; rw [mul_inv_cancel₀ hden0, ← h2]; exact h1
  have hteq : D.t⁻¹ = (S'.coords 1 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1)) * (w⁻¹ : D.P_u.1ˣ).1.1 := by
    rw [hwinv, D.t_eq_s2_div_s1, inv_div]
    field_simp [localDivEq_ne_zero S D.P_u H', localEq_val_ne_zero S D.P_u E, S'.coords_ne_zero 2]
  have hmem : D.t⁻¹ ∈ D.P_u.1 := hteq ▸ D.P_u.1.mul_mem (D.h_s1_mem D.P_u D.hPuE) (w⁻¹ : D.P_u.1ˣ).1.2
  refine ⟨hmem, ?_⟩
  let f1 : D.P_u.1 := ⟨S'.coords 1 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1), D.h_s1_mem D.P_u D.hPuE⟩
  have hprod : (⟨D.t⁻¹, hmem⟩ : D.P_u.1) = f1 * (w⁻¹ : D.P_u.1ˣ).1 := Subtype.ext hteq
  rw [hprod]
  have hf1_ne0 : f1 ≠ 0 := fun h0 => by
    have : S'.coords 1 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1) = 0 := congr_arg Subtype.val h0
    exact div_ne_zero (S'.coords_ne_zero 1)
      (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (localEq_val_ne_zero S D.P_u E)) this
  have hord_f1 : S.ordVal E f1.1 = 0 := by
    change S.ordVal E (S'.coords 1 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1)) = 0
    rw [SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero 1)
      (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (localEq_val_ne_zero S D.P_u E)),
      ordVal_mul S E (localDivEq_ne_zero S D.P_u H') (localEq_val_ne_zero S D.P_u E),
      ordVal_localDivEq S D.P_u H' E D.hPuE, ordVal_localEq_self S D.P_u E D.hPuE, D.h1_ordE]; omega
  have hcop_f1 := coprime_localEq_of_ordVal_zero S E D.hPuE hf1_ne0 hord_f1
  have hcop_w : ∀ (p : Ideal D.P_u.1) [p.IsPrime], p.height = 1 → ¬ ((w⁻¹ : D.P_u.1ˣ).1 ∈ p ∧ localEq S D.P_u E ∈ p) :=
    fun p hp _ ⟨hwm, _⟩ => hp.ne_top (Ideal.eq_top_of_isUnit_mem p hwm (w⁻¹ : D.P_u.1ˣ).isUnit)
  rw [LocalSurface2D7000.localInterLength_mul_left hf1_ne0 (w⁻¹ : D.P_u.1ˣ).ne_zero (localEq_ne_zero S D.P_u E)
    hcop_f1 hcop_w, LocalSurface2D7000.localInterLength_unit_left D.P_u.1 (w⁻¹ : D.P_u.1ˣ).isUnit, add_zero]
  exact D.h_s1_Pu
omit [IsAlgClosed C] in
private lemma place_ord_pow {L : Type*} [Field L] [Algebra C L]
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L] [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    (v : CurveRR7000.Place C L) {x : L} (hx : x ≠ 0) (m : ℕ) :
    CurveRR7000.Place.ord C L v (x ^ m) = (m : ℤ) * CurveRR7000.Place.ord C L v x := by
  induction m with
  | zero => simp [CurveRR7000.Place.ord_one]
  | succ m ih =>
    rw [pow_succ, CurveRR7000.Place.ord_mul C L v (pow_ne_zero m hx) hx, ih]
    push_cast; ring
private lemma rrSpace_v0_span_powers {L : Type*} [Field L] [Algebra C L]
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L] [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    [CurveRR7000.IsConstantField C L]
    (v0 : CurveRR7000.Place C L) (tRes : L) (htRes_ne0 : tRes ≠ 0)
    (hord_v0 : CurveRR7000.Place.ord C L v0 tRes = -1)
    (hord_nn : ∀ v, v ≠ v0 → 0 ≤ CurveRR7000.Place.ord C L v tRes)
    (n : ℕ) (f : L) (hf : f ∈ CurveRR7000.rrSpace C L (Finsupp.single v0 (n : ℤ))) :
    ∃ p : C[X], f = Polynomial.aeval tRes p := by
  let Dn : CurveRR7000.Divisor C L := Finsupp.single v0 (n : ℤ)
  have hDn_nn : (0 : CurveRR7000.Divisor C L) ≤ Dn := by
    intro v; dsimp only [Dn]; by_cases hv : v = v0
    · subst hv; simp
    · rw [Finsupp.single_eq_of_ne hv]; rfl
  have hspec_le : CurveRR7000.speciality C L Dn ≤ CurveRR7000.genus C L := by
    have hle : CurveRR7000.Adele.sumDiag C L 0 ≤ CurveRR7000.Adele.sumDiag C L Dn :=
      sup_le_sup_right (CurveRR7000.Adele.ofDiv_mono C L hDn_nn) _
    exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)
  have hrr_le : CurveRR7000.rrDim C L Dn ≤ n + 1 := by
    have hrr := CurveRR7000.riemannRoch_weak C L Dn
    have hdeg : CurveRR7000.Divisor.deg C L Dn = (n : ℤ) := by
      rw [CurveRR7000.Divisor.deg_single, CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L, Nat.cast_one, mul_one]
    rw [hdeg] at hrr
    omega
  have hval_t0 : CurveRR7000.Place.val C L v0 tRes = WithZero.exp (1 : ℤ) := by
    have := CurveRR7000.Place.val_eq_exp_neg_ord C L v0 htRes_ne0
    rw [hord_v0] at this; simpa using this
  have hpow_mem : ∀ k : Fin (n + 1), tRes ^ k.1 ∈ CurveRR7000.rrSpace C L Dn := fun k v => by
    rw [map_pow]
    by_cases hv : v = v0
    · subst hv
      rw [hval_t0, ← WithZero.exp_nsmul]
      dsimp only [Dn]; rw [Finsupp.single_eq_same]
      exact WithZero.exp_le_exp.mpr (by simp; omega)
    · have hval_le1 : CurveRR7000.Place.val C L v tRes ≤ 1 := by
        rw [CurveRR7000.Place.val_eq_exp_neg_ord C L v htRes_ne0]
        exact WithZero.exp_le_exp.mpr (by have := hord_nn v hv; omega)
      calc (CurveRR7000.Place.val C L v tRes) ^ k.1 ≤ 1 ^ k.1 := pow_le_pow_left' hval_le1 k.1
        _ = 1 := one_pow k.1
        _ = WithZero.exp (Dn v) := by
          dsimp only [Dn]; rw [Finsupp.single_eq_of_ne hv]; rfl
  let φ : (Fin (n + 1) → C) →ₗ[C] CurveRR7000.rrSpace C L Dn :=
    { toFun := fun c => ⟨∑ k : Fin (n + 1), algebraMap C L (c k) * tRes ^ k.1,
        Submodule.sum_mem _ fun k _ => by
          rw [← Algebra.smul_def]; exact Submodule.smul_mem _ (c k) (hpow_mem k)⟩
      map_add' := fun a b => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun r a => Subtype.ext (by simp [Algebra.smul_def, Finset.mul_sum, mul_assoc]) }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc0
    by_contra hc_ne0
    let S_nz := Finset.univ.filter (fun k : Fin (n + 1) => c k ≠ 0)
    have hSnz_ne : S_nz.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hc_ne0; ext k
      have : k ∉ S_nz := hemp ▸ Finset.notMem_empty k
      simpa [S_nz] using this
    let kmax := S_nz.max' hSnz_ne
    have hkmax_ne0 : c kmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hSnz_ne)).2
    have hsum0 : ∑ k : Fin (n + 1), algebraMap C L (c k) * tRes ^ k.1 = 0 := congr_arg Subtype.val hc0
    have hlead : algebraMap C L (c kmax) * tRes ^ kmax.1 =
        -(∑ k ∈ Finset.univ.erase kmax, algebraMap C L (c k) * tRes ^ k.1) :=
      eq_neg_of_add_eq_zero_left (by
        rw [Finset.add_sum_erase Finset.univ (fun k : Fin (n + 1) => algebraMap C L (c k) * tRes ^ k.1) (Finset.mem_univ kmax)]
        exact hsum0)
    have hval_lhs : CurveRR7000.Place.val C L v0 (algebraMap C L (c kmax) * tRes ^ kmax.1) =
        WithZero.exp (kmax.1 : ℤ) := by
      rw [map_mul, map_pow, CurveRR7000.Place.val_algebraMap_F C L v0 hkmax_ne0, one_mul,
        hval_t0, ← WithZero.exp_nsmul]; simp
    have hval_rhs : CurveRR7000.Place.val C L v0
        (-(∑ k ∈ Finset.univ.erase kmax, algebraMap C L (c k) * tRes ^ k.1)) <
        WithZero.exp (kmax.1 : ℤ) := by
      rw [Valuation.map_neg]
      have hlt_all : ∀ k ∈ Finset.univ.erase kmax,
          CurveRR7000.Place.val C L v0 (algebraMap C L (c k) * tRes ^ k.1) < WithZero.exp (kmax.1 : ℤ) := by
        intro k hk
        by_cases hck : c k = 0
        · rw [hck, map_zero, zero_mul, map_zero]; exact WithZero.zero_lt_coe _
        · have hk_lt : k < kmax := lt_of_le_of_ne
            (Finset.le_max' S_nz k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩))
            (Finset.mem_erase.mp hk).1
          rw [map_mul, map_pow, CurveRR7000.Place.val_algebraMap_F C L v0 hck, one_mul,
            hval_t0, ← WithZero.exp_nsmul]
          exact WithZero.exp_lt_exp.mpr (by simp; exact hk_lt)
      have hsum_lt : ∀ (T : Finset (Fin (n + 1))),
          (∀ k ∈ T, CurveRR7000.Place.val C L v0 (algebraMap C L (c k) * tRes ^ k.1) < WithZero.exp (kmax.1 : ℤ)) →
          CurveRR7000.Place.val C L v0 (∑ k ∈ T, algebraMap C L (c k) * tRes ^ k.1) < WithZero.exp (kmax.1 : ℤ) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | insert k T hkT ih =>
          rw [Finset.sum_insert hkT]
          exact lt_of_le_of_lt (Valuation.map_add _ _ _)
            (max_lt (hT k (Finset.mem_insert_self _ _))
              (ih fun k' hk' => hT k' (Finset.mem_insert_of_mem hk')))
      exact hsum_lt _ hlt_all
    rw [hlead] at hval_lhs
    exact (ne_of_lt hval_rhs) hval_lhs
  have hφ_surj : Function.Surjective φ := by
    have hdim_eq : Module.finrank C (Fin (n + 1) → C) = Module.finrank C (CurveRR7000.rrSpace C L Dn) := by
      have hle1 : Module.finrank C (Fin (n + 1) → C) ≤ Module.finrank C (CurveRR7000.rrSpace C L Dn) :=
        LinearMap.finrank_le_finrank_of_injective hφ_inj
      rw [Module.finrank_fin_fun] at hle1 ⊢
      exact le_antisymm hle1 hrr_le
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hφ_inj
  obtain ⟨c, hc⟩ := hφ_surj ⟨f, hf⟩
  refine ⟨∑ k : Fin (n + 1), Polynomial.monomial k.1 (c k), ?_⟩
  rw [map_sum]
  have hval : ∑ k : Fin (n + 1), algebraMap C L (c k) * tRes ^ k.1 = f := congr_arg Subtype.val hc
  rw [← hval]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.aeval_monomial]
private lemma exists_poly_rat_of_simple_pole {L : Type*} [Field L] [Algebra C L]
    [Algebra (RatFunc C) L] [IsScalarTower C (RatFunc C) L]
    [Algebra C[X] L] [IsScalarTower C[X] (RatFunc C) L] [IsScalarTower C C[X] L]
    [Algebra (CurveRR7000.InftyRing C) L] [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
    [IsScalarTower C (CurveRR7000.InftyRing C) L]
    [FiniteDimensional (RatFunc C) L] [Algebra.IsSeparable (RatFunc C) L]
    [CurveRR7000.IsConstantField C L]
    (v0 : CurveRR7000.Place C L) (tRes : L) (htRes_ne0 : tRes ≠ 0)
    (ht_nc : tRes ∉ Set.range (algebraMap C L))
    (hord_v0 : CurveRR7000.Place.ord C L v0 tRes = -1)
    (hord_ne_v0 : ∀ v : CurveRR7000.Place C L, v ≠ v0 →
      0 ≤ CurveRR7000.Place.ord C L v tRes ∧
      ∃ c : C, 1 ≤ CurveRR7000.Place.ord C L v (tRes - algebraMap C L c))
    (y : L) :
    ∃ p q : C[X], Polynomial.aeval tRes q ≠ 0 ∧ y = Polynomial.aeval tRes p / Polynomial.aeval tRes q := by
  by_cases hy0 : y = 0
  · exact ⟨0, 1, by simp, by simp [hy0]⟩
  let Sp := (CurveRR7000.principalDiv C L y).support.filter (fun v => v ≠ v0 ∧ CurveRR7000.Place.ord C L v y < 0)
  choose cv hcv using fun v : {v : CurveRR7000.Place C L // v ≠ v0} => (hord_ne_v0 v.1 v.2).2
  let q : C[X] := ∏ v ∈ Sp.attach,
    (Polynomial.X - Polynomial.C (cv ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩)) ^
      (-CurveRR7000.Place.ord C L v.1 y).toNat
  let qL : L := Polynomial.aeval tRes q
  have hqL_eq : qL = ∏ v ∈ Sp.attach,
      (tRes - algebraMap C L (cv ⟨v.1, (Finset.mem_filter.mp v.2).2.1⟩)) ^
        (-CurveRR7000.Place.ord C L v.1 y).toNat := by
    dsimp only [qL, q]; rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => by simp
  have hqL_ne0 : qL ≠ 0 := by
    rw [hqL_eq]
    exact Finset.prod_ne_zero_iff.mpr fun v _ =>
      pow_ne_zero _ (fun h0 => ht_nc ⟨_, (sub_eq_zero.mp h0).symm⟩)
  let n : ℕ := (-CurveRR7000.Place.ord C L v0 (qL * y)).toNat
  have hqy_mem : qL * y ∈ CurveRR7000.rrSpace C L (Finsupp.single v0 (n : ℤ)) := by
    intro v
    have hqy0 : qL * y ≠ 0 := mul_ne_zero hqL_ne0 hy0
    rw [CurveRR7000.Place.val_eq_exp_neg_ord C L v hqy0]
    refine WithZero.exp_le_exp.mpr ?_
    by_cases hv0 : v = v0
    · subst hv0; rw [Finsupp.single_eq_same]; dsimp only [n]; omega
    · rw [Finsupp.single_eq_of_ne hv0, neg_le, neg_zero, CurveRR7000.Place.ord_mul C L v hqL_ne0 hy0]
      have hord_fac_nn : ∀ w : {x // x ∈ Sp},
          0 ≤ CurveRR7000.Place.ord C L v
            ((tRes - algebraMap C L (cv ⟨w.1, (Finset.mem_filter.mp w.2).2.1⟩)) ^
              (-CurveRR7000.Place.ord C L w.1 y).toNat) := fun w => by
        have hne_w : tRes - algebraMap C L (cv ⟨w.1, (Finset.mem_filter.mp w.2).2.1⟩) ≠ 0 :=
          fun h0 => ht_nc ⟨_, (sub_eq_zero.mp h0).symm⟩
        rw [place_ord_pow v hne_w]
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        have hval_le : CurveRR7000.Place.val C L v
            (tRes - algebraMap C L (cv ⟨w.1, (Finset.mem_filter.mp w.2).2.1⟩)) ≤ 1 := by
          refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
          · rw [CurveRR7000.Place.val_eq_exp_neg_ord C L v htRes_ne0]
            exact WithZero.exp_le_exp.mpr (by have := (hord_ne_v0 v hv0).1; omega)
          · by_cases hcw : cv ⟨w.1, (Finset.mem_filter.mp w.2).2.1⟩ = 0
            · simp [hcw]
            · rw [CurveRR7000.Place.val_algebraMap_F C L v hcw]
        rw [CurveRR7000.Place.val_eq_exp_neg_ord C L v hne_w] at hval_le
        have := WithZero.exp_le_exp.mp hval_le; omega
      have hord_qL : CurveRR7000.Place.ord C L v qL =
          ∑ w ∈ Sp.attach, CurveRR7000.Place.ord C L v
            ((tRes - algebraMap C L (cv ⟨w.1, (Finset.mem_filter.mp w.2).2.1⟩)) ^
              (-CurveRR7000.Place.ord C L w.1 y).toNat) := by
        rw [hqL_eq]
        have hprod : ∀ (T : Finset {x // x ∈ Sp}) (g : {x // x ∈ Sp} → L),
            (∀ w ∈ T, g w ≠ 0) →
            CurveRR7000.Place.ord C L v (∏ w ∈ T, g w) = ∑ w ∈ T, CurveRR7000.Place.ord C L v (g w) := by
          intro T g hg
          induction T using Finset.induction_on with
          | empty => simp [CurveRR7000.Place.ord_one]
          | insert w T hwT ih =>
            rw [Finset.prod_insert hwT, Finset.sum_insert hwT,
              CurveRR7000.Place.ord_mul C L v (hg w (Finset.mem_insert_self _ _))
                (Finset.prod_ne_zero_iff.mpr fun w' hw' => hg w' (Finset.mem_insert_of_mem hw')),
              ih fun w' hw' => hg w' (Finset.mem_insert_of_mem hw')]
        exact hprod Sp.attach _ fun w _ =>
          pow_ne_zero _ (fun h0 => ht_nc ⟨_, (sub_eq_zero.mp h0).symm⟩)
      rw [hord_qL]
      by_cases hneg : CurveRR7000.Place.ord C L v y < 0
      · have hv_mem : v ∈ Sp := Finset.mem_filter.mpr
          ⟨Finsupp.mem_support_iff.mpr (by rw [CurveRR7000.principalDiv_apply C L hy0 v]; omega), hv0, hneg⟩
        let gTerm : {x // x ∈ Sp} → ℤ := fun w =>
          CurveRR7000.Place.ord C L v
            ((tRes - algebraMap C L (cv ⟨w.1, (Finset.mem_filter.mp w.2).2.1⟩)) ^
              (-CurveRR7000.Place.ord C L w.1 y).toNat)
        have hterm_ge : -CurveRR7000.Place.ord C L v y ≤ gTerm ⟨v, hv_mem⟩ := by
          dsimp only [gTerm]
          have hne_w : tRes - algebraMap C L (cv ⟨v, hv0⟩) ≠ 0 :=
            fun h0 => ht_nc ⟨_, (sub_eq_zero.mp h0).symm⟩
          rw [place_ord_pow v hne_w]
          have hge1 := hcv ⟨v, hv0⟩
          have htoNat : ((-CurveRR7000.Place.ord C L v y).toNat : ℤ) = -CurveRR7000.Place.ord C L v y :=
            Int.toNat_of_nonneg (by omega)
          rw [htoNat]; nlinarith
        have hsum_ge : gTerm ⟨v, hv_mem⟩ ≤ ∑ w ∈ Sp.attach, gTerm w :=
          Finset.single_le_sum (fun w _ => hord_fac_nn w) (Finset.mem_attach Sp ⟨v, hv_mem⟩)
        change 0 ≤ (∑ w ∈ Sp.attach, gTerm w) + CurveRR7000.Place.ord C L v y
        omega
      · have hsum_nn : 0 ≤ ∑ w ∈ Sp.attach, CurveRR7000.Place.ord C L v
            ((tRes - algebraMap C L (cv ⟨w.1, (Finset.mem_filter.mp w.2).2.1⟩)) ^
              (-CurveRR7000.Place.ord C L w.1 y).toNat) :=
          Finset.sum_nonneg fun w _ => hord_fac_nn w
        omega
  obtain ⟨p, hp⟩ := rrSpace_v0_span_powers v0 tRes htRes_ne0 hord_v0 (fun v hv => (hord_ne_v0 v hv).1) n (qL * y) hqy_mem
  exact ⟨p, q, hqL_ne0, eq_div_of_mul_eq hqL_ne0 (by rw [mul_comm, hp])⟩
theorem residueField_E_eq_Kt (D : ContractedPtData S E S' H') :
    let Kt : IntermediateField C K := IntermediateField.adjoin C ({D.t} : Set K)
    (IsLocalRing.residue E.1 ⟨D.t, D.t_mem_E⟩ ∉ Set.range (algebraMap C (IsLocalRing.ResidueField E.1))) ∧
    (∀ z : E.1, ∃ (c : Kt) (hc : c.1 ∈ E.1), z - ⟨c.1, hc⟩ ∈ Ideal.span ({⟨D.u, D.u_mem_E⟩} : Set E.1)) := by
  intro Kt
  let L := IsLocalRing.ResidueField E.1
  let tRes : L := IsLocalRing.residue E.1 ⟨D.t, D.t_mem_E⟩
  obtain ⟨ψ, hfinL, hsepL⟩ := SmoothAdjunction7000.exists_separating_curve_basis S E
  let : Algebra (RatFunc C) L := ψ.toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = ψ (algebraMap C (RatFunc C) c); exact (ψ.commutes c).symm
  let : Algebra C[X] L := ((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  have : IsScalarTower C[X] (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C C[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = ψ (algebraMap C[X] (RatFunc C) (Polynomial.C c))
    exact (ψ.commutes c).symm
  let : Algebra (CurveRR7000.InftyRing C) L :=
    ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
  have : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C (CurveRR7000.InftyRing C) L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = ψ (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
    exact (ψ.commutes c).symm
  have : FiniteDimensional (RatFunc C) L := hfinL
  have : Algebra.IsSeparable (RatFunc C) L := hsepL
  have : CurveRR7000.IsConstantField C L := CurveRR7000.IsConstantField.of_isAlgClosed C L
  obtain ⟨e, _, he_len⟩ := SmoothAdjunction7000.smooth_place_bijection S E D.hE_smooth
  let v0 : CurveRR7000.Place C L := e ⟨D.P_u, D.hPuE⟩
  have htRes_ne0 : tRes ≠ 0 := fun h0 => by
    have hpos : 0 < S.ordVal E D.t :=
      (dvrOrd_pos_iff E.1 (div_ne_zero D.v_ne_zero D.u_ne_zero)).mpr
        ⟨D.t_mem_E, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
    rw [D.ordVal_t] at hpos; omega
  have hord_v0 : CurveRR7000.Place.ord C L v0 tRes = -1 := by
    obtain ⟨htInv_mem, hlen1⟩ := D.tInv_mem_Pu_and_len_one
    have htInv_ne0 : (⟨D.t⁻¹, htInv_mem⟩ : D.P_u.1) ≠ 0 :=
      fun h0 => inv_ne_zero (div_ne_zero D.v_ne_zero D.u_ne_zero) (congr_arg Subtype.val h0)
    have htInv_ordE : S.ordVal E D.t⁻¹ = 0 := by rw [ordVal_inv S E D.t, D.ordVal_t, neg_zero]
    have hord_inv := he_len ⟨D.P_u, D.hPuE⟩ ⟨D.t⁻¹, htInv_mem⟩ htInv_ne0 htInv_ordE
    rw [hlen1] at hord_inv
    have hres_inv : IsLocalRing.residue E.1 ⟨D.t⁻¹, D.hPuE htInv_mem⟩ = tRes⁻¹ := by
      apply mul_left_cancel₀ htRes_ne0
      rw [mul_inv_cancel₀ htRes_ne0, ← map_mul]
      have h1 : (⟨D.t, D.t_mem_E⟩ : E.1) * ⟨D.t⁻¹, D.hPuE htInv_mem⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ (div_ne_zero D.v_ne_zero D.u_ne_zero))
      rw [h1, map_one]
    rw [hres_inv, CurveRR7000.Place.ord_inv C L v0 htRes_ne0] at hord_inv
    omega
  have ht_nc : tRes ∉ Set.range (algebraMap C L) := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 => htRes_ne0 (by rw [← hc, h0, map_zero])
    have hval1 : CurveRR7000.Place.val C L v0 tRes = 1 := by
      rw [← hc]; exact CurveRR7000.Place.val_algebraMap_F C L v0 hc0
    have hval_exp := CurveRR7000.Place.val_eq_exp_neg_ord C L v0 htRes_ne0
    rw [hval1, hord_v0] at hval_exp
    have : (0 : ℤ) = -(-1 : ℤ) := WithZero.exp_injective (by simpa using hval_exp)
    omega
  have hord_ne_v0 : ∀ v : CurveRR7000.Place C L, v ≠ v0 →
      0 ≤ CurveRR7000.Place.ord C L v tRes ∧
      ∃ c : C, 1 ≤ CurveRR7000.Place.ord C L v (tRes - algebraMap C L c) := by
    intro v hne
    let P := e.symm v
    have hPv : e P = v := e.apply_symm_apply v
    have hPne : P.1 ≠ D.P_u := fun hEq => hne (by rw [← hPv]; exact congr_arg e (Subtype.ext hEq))
    have htP : D.t ∈ P.1.1 := D.t_mem_closedPt P.2 hPne
    have hord_nn : 0 ≤ CurveRR7000.Place.ord C L v tRes := by
      rw [← hPv, ← he_len P ⟨D.t, htP⟩ (fun h0 => (div_ne_zero D.v_ne_zero D.u_ne_zero) (congr_arg Subtype.val h0)) D.ordVal_t]
      exact Nat.cast_nonneg _
    let c : C := P.1.ev ⟨D.t, htP⟩
    refine ⟨hord_nn, c, ?_⟩
    have hsub_mP : (⟨D.t, htP⟩ : P.1.1) - algebraMap C P.1.1 c ∈ maximalIdeal P.1.1 :=
      P.1.sub_ev_mem_maximalIdeal ⟨D.t, htP⟩
    have hsub_ne0 : D.t - algebraMap C K c ≠ 0 := fun h0 => ht_nc ⟨c, by
      have h1 : (⟨D.t, D.t_mem_E⟩ : E.1) = algebraMap C E.1 c := Subtype.ext (sub_eq_zero.mp h0)
      change algebraMap C L c = IsLocalRing.residue E.1 ⟨D.t, D.t_mem_E⟩
      rw [h1]; rfl⟩
    have hsub_ordE : S.ordVal E (D.t - algebraMap C K c) = 0 := by
      have hnn : 0 ≤ S.ordVal E (D.t - algebraMap C K c) :=
        (ordVal_nonneg_iff S E hsub_ne0).mpr (E.1.sub_mem D.t_mem_E (E.1.algebraMap_mem c))
      by_contra hne0
      have hpos : 0 < S.ordVal E (D.t - algebraMap C K c) := by omega
      have hres0 : IsLocalRing.residue E.1 ⟨D.t - algebraMap C K c, E.1.sub_mem D.t_mem_E (E.1.algebraMap_mem c)⟩ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ((dvrOrd_pos_iff E.1 hsub_ne0).mp hpos).2
      have heq : IsLocalRing.residue E.1 ⟨D.t - algebraMap C K c, E.1.sub_mem D.t_mem_E (E.1.algebraMap_mem c)⟩ =
          tRes - algebraMap C L c := by
        have h2 : (⟨D.t - algebraMap C K c, E.1.sub_mem D.t_mem_E (E.1.algebraMap_mem c)⟩ : E.1) =
            ⟨D.t, D.t_mem_E⟩ - algebraMap C E.1 c := rfl
        rw [h2, map_sub]; rfl
      rw [heq] at hres0
      exact ht_nc ⟨c, (sub_eq_zero.mp hres0).symm⟩
    have hlen_pos : 1 ≤ LocalSurface2D7000.localInterLength P.1.1
        (⟨D.t, htP⟩ - algebraMap C P.1.1 c) (localEq S P.1 E) := by
      by_contra hlt
      have hlen0 : LocalSurface2D7000.localInterLength P.1.1
          (⟨D.t, htP⟩ - algebraMap C P.1.1 c) (localEq S P.1 E) = 0 := by omega
      let I : Ideal P.1.1 := Ideal.span ({(⟨D.t, htP⟩ : P.1.1) - algebraMap C P.1.1 c, localEq S P.1 E} : Set P.1.1)
      have hI_le : I ≤ maximalIdeal P.1.1 := by
        rw [Ideal.span_le]; rintro x (rfl | rfl)
        · exact hsub_mP
        · exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu => by
            have hord := ordVal_localEq_self S P.1 E P.2
            have hinv_E : ((localEq S P.1 E).1)⁻¹ ∈ E.1 := by
              obtain ⟨w, hw⟩ := hu
              have h1 := congr_arg Subtype.val w.mul_inv
              have h2 : w.1.1 = (localEq S P.1 E).1 := congr_arg Subtype.val hw
              have heq : ((localEq S P.1 E).1)⁻¹ = (w⁻¹ : P.1.1ˣ).1.1 := by
                apply mul_left_cancel₀ (localEq_val_ne_zero S P.1 E)
                rw [mul_inv_cancel₀ (localEq_val_ne_zero S P.1 E), ← h2]; exact h1.symm
              rw [heq]; exact P.2 (w⁻¹ : P.1.1ˣ).1.2
            have hord_neg : 0 ≤ S.ordVal E ((localEq S P.1 E).1)⁻¹ :=
              (ordVal_nonneg_iff S E (inv_ne_zero (localEq_val_ne_zero S P.1 E))).mpr hinv_E
            rw [ordVal_inv S E (localEq S P.1 E).1, hord] at hord_neg; omega
      have hnt : Nontrivial (P.1.1 ⧸ I) :=
        Ideal.Quotient.nontrivial_iff.mpr fun htop =>
          (maximalIdeal.isMaximal P.1.1).ne_top (top_le_iff.mp (htop ▸ hI_le))
      have hpos_len : 0 < Module.length P.1.1 (P.1.1 ⧸ I) := Module.length_pos_iff.mpr hnt
      have hfin : Module.length P.1.1 (P.1.1 ⧸ I) ≠ ⊤ :=
        LocalSurface2D7000.length_quotient_span_pair_ne_top
          (fun h0 => hsub_ne0 (congr_arg Subtype.val h0))
          (coprime_localEq_of_ordVal_zero S E P.2 (fun h0 => hsub_ne0 (congr_arg Subtype.val h0)) hsub_ordE)
      have : (Module.length P.1.1 (P.1.1 ⧸ I)).toNat ≠ 0 := fun h0 =>
        (ne_of_gt hpos_len) ((ENat.toNat_eq_zero.mp h0).resolve_right hfin)
      exact this hlen0
    have hord_eq := he_len P (⟨D.t, htP⟩ - algebraMap C P.1.1 c)
      (fun h0 => hsub_ne0 (congr_arg Subtype.val h0)) hsub_ordE
    have hres_sub : IsLocalRing.residue E.1
        ⟨((⟨D.t, htP⟩ : P.1.1) - algebraMap C P.1.1 c).1,
          P.2 ((⟨D.t, htP⟩ : P.1.1) - algebraMap C P.1.1 c).2⟩ =
        tRes - algebraMap C L c := by
      have h1 : (⟨((⟨D.t, htP⟩ : P.1.1) - algebraMap C P.1.1 c).1,
          P.2 ((⟨D.t, htP⟩ : P.1.1) - algebraMap C P.1.1 c).2⟩ : E.1) =
          ⟨D.t, D.t_mem_E⟩ - algebraMap C E.1 c := rfl
      rw [h1, map_sub]; rfl
    rw [hPv, hres_sub] at hord_eq
    have hle_int : (1 : ℤ) ≤ (LocalSurface2D7000.localInterLength P.1.1
        (⟨D.t, htP⟩ - algebraMap C P.1.1 c) (localEq S P.1 E) : ℤ) := by exact_mod_cast hlen_pos
    change (LocalSurface2D7000.localInterLength P.1.1
        (⟨D.t, htP⟩ - algebraMap C P.1.1 c) (localEq S P.1 E) : ℤ) =
        CurveRR7000.Place.ord C L v (tRes - algebraMap C L c) at hord_eq
    omega
  refine ⟨ht_nc, fun z => ?_⟩
  let y : L := IsLocalRing.residue E.1 z
  obtain ⟨p, q, hqL_ne0, hy_eq⟩ :=
    exists_poly_rat_of_simple_pole v0 tRes htRes_ne0 ht_nc hord_v0 hord_ne_v0 y
  have hpoly_Kt : ∀ g : C[X], Polynomial.aeval D.t g ∈ Kt := fun g => by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact Kt.add_mem ha hb
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact Kt.mul_mem (Kt.algebraMap_mem c) (pow_mem (IntermediateField.subset_adjoin C ({D.t} : Set K) rfl) k)
  have hpoly_E : ∀ g : C[X], Polynomial.aeval D.t g ∈ E.1 := fun g => by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact E.1.add_mem ha hb
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact E.1.mul_mem (E.1.algebraMap_mem c) (E.1.pow_mem D.t_mem_E k)
  have hpoly_res : ∀ g : C[X],
      IsLocalRing.residue E.1 ⟨Polynomial.aeval D.t g, hpoly_E g⟩ = Polynomial.aeval tRes g := fun g => by
    induction g using Polynomial.induction_on' with
    | add a b ha hb =>
      have h1 : (⟨Polynomial.aeval D.t (a + b), hpoly_E (a + b)⟩ : E.1) =
          ⟨Polynomial.aeval D.t a, hpoly_E a⟩ + ⟨Polynomial.aeval D.t b, hpoly_E b⟩ := Subtype.ext (map_add _ a b)
      rw [h1, map_add, map_add, ha, hb]
    | monomial k c =>
      have h1 : (⟨Polynomial.aeval D.t (Polynomial.monomial k c), hpoly_E (Polynomial.monomial k c)⟩ : E.1) =
          algebraMap C E.1 c * ⟨D.t, D.t_mem_E⟩ ^ k := Subtype.ext (by
        change Polynomial.aeval D.t (Polynomial.monomial k c) = algebraMap C K c * D.t ^ k
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X])
      rw [h1, map_mul, map_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]; rfl
  have hqK_unitE : IsUnit (⟨Polynomial.aeval D.t q, hpoly_E q⟩ : E.1) :=
    IsLocalRing.notMem_maximalIdeal.mp fun hm => hqL_ne0 (hpoly_res q ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have hqK_ne0 : Polynomial.aeval D.t q ≠ 0 := fun h0 =>
    not_isUnit_zero (Subtype.ext (show (⟨Polynomial.aeval D.t q, hpoly_E q⟩ : E.1).1 = (0 : E.1).1 from h0) ▸ hqK_unitE)
  obtain ⟨w, hw⟩ := hqK_unitE
  have hwinv : (w⁻¹ : E.1ˣ).1.1 = (Polynomial.aeval D.t q)⁻¹ := by
    have h1 := congr_arg Subtype.val w.mul_inv
    have h2 : w.1.1 = Polynomial.aeval D.t q := congr_arg Subtype.val hw
    apply mul_left_cancel₀ hqK_ne0; rw [mul_inv_cancel₀ hqK_ne0, ← h2]; exact h1
  have hdiv_memE : Polynomial.aeval D.t p / Polynomial.aeval D.t q ∈ E.1 := by
    rw [div_eq_mul_inv, ← hwinv]; exact E.1.mul_mem (hpoly_E p) (w⁻¹ : E.1ˣ).1.2
  have hres_c : IsLocalRing.residue E.1 ⟨Polynomial.aeval D.t p / Polynomial.aeval D.t q, hdiv_memE⟩ = y := by
    apply mul_left_cancel₀ hqL_ne0
    rw [← hpoly_res q, ← map_mul]
    have hmul : (⟨Polynomial.aeval D.t q, hpoly_E q⟩ : E.1) *
        ⟨Polynomial.aeval D.t p / Polynomial.aeval D.t q, hdiv_memE⟩ =
        ⟨Polynomial.aeval D.t p, hpoly_E p⟩ := Subtype.ext (mul_div_cancel₀ _ hqK_ne0)
    rw [hmul, hpoly_res p, hpoly_res q, hy_eq, mul_div_cancel₀ _ hqL_ne0]
  refine ⟨⟨Polynomial.aeval D.t p / Polynomial.aeval D.t q, Kt.div_mem (hpoly_Kt p) (hpoly_Kt q)⟩, hdiv_memE, ?_⟩
  have hsub_mE : z - ⟨Polynomial.aeval D.t p / Polynomial.aeval D.t q, hdiv_memE⟩ ∈ maximalIdeal E.1 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue E.1 (z - ⟨Polynomial.aeval D.t p / Polynomial.aeval D.t q, hdiv_memE⟩) = 0
    rw [map_sub, hres_c, sub_self]

  have hmax_E : maximalIdeal E.1 = Ideal.span ({⟨D.u, D.u_mem_E⟩} : Set E.1) := by
    have hu_ne : (⟨D.u, D.u_mem_E⟩ : E.1) ≠ 0 := fun h0 => D.u_ne_zero (congr_arg Subtype.val h0)
    have hu_nat : dvrOrdNat (⟨D.u, D.u_mem_E⟩ : E.1) = 1 := by
      have h1 : dvrOrd E.1 D.u = (dvrOrdNat (⟨D.u, D.u_mem_E⟩ : E.1) : ℤ) := dvrOrd_of_mem E.1 hu_ne
      have h2 : dvrOrd E.1 D.u = 1 := D.ordVal_u
      omega
    obtain ⟨wu, hwu⟩ := dvrOrdNat_spec hu_ne
    rw [hu_nat, pow_one] at hwu
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_span_singleton]
      by_cases hx0 : x = 0
      · subst hx0; exact dvd_zero _
      · let m := dvrOrdNat x
        have hx_pos : 0 < m := (dvrOrdNat_pos_iff_mem_maximalIdeal hx0).mpr hx
        obtain ⟨wx, hwx⟩ := dvrOrdNat_spec hx0
        change x = (wx : E.1) * (IsDiscreteValuationRing.exists_irreducible E.1).choose ^ m at hwx
        refine ⟨(wx : E.1) * (wu⁻¹ : E.1ˣ).1 *
          (IsDiscreteValuationRing.exists_irreducible E.1).choose ^ (m - 1), ?_⟩
        rw [hwx, hwu]
        have hpow : (IsDiscreteValuationRing.exists_irreducible E.1).choose ^ m =
            (IsDiscreteValuationRing.exists_irreducible E.1).choose *
              (IsDiscreteValuationRing.exists_irreducible E.1).choose ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 from by omega, pow_succ]
          ring
        rw [hpow]
        calc (wx : E.1) * ((IsDiscreteValuationRing.exists_irreducible E.1).choose *
              (IsDiscreteValuationRing.exists_irreducible E.1).choose ^ (m - 1))
            = (wx : E.1) * (1 * (IsDiscreteValuationRing.exists_irreducible E.1).choose) *
              (IsDiscreteValuationRing.exists_irreducible E.1).choose ^ (m - 1) := by ring
          _ = (wx : E.1) * (((wu : E.1) * (wu⁻¹ : E.1ˣ).1) *
              (IsDiscreteValuationRing.exists_irreducible E.1).choose) *
              (IsDiscreteValuationRing.exists_irreducible E.1).choose ^ (m - 1) := by
              rw [Units.mul_inv]
          _ = (wu : E.1) * (IsDiscreteValuationRing.exists_irreducible E.1).choose *
              ((wx : E.1) * (wu⁻¹ : E.1ˣ).1 *
                (IsDiscreteValuationRing.exists_irreducible E.1).choose ^ (m - 1)) := by ring
    · rw [Ideal.span_singleton_le_iff_mem]
      exact (dvrOrdNat_pos_iff_mem_maximalIdeal hu_ne).mp (by omega)
  exact hmax_E ▸ hsub_mE
end ContractedPtData
end ContractedData
section BlowupNorm
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
omit [IsAlgClosed C] in
lemma eq_of_dvr_le_dvr_local {V₁ V₂ : Subalgebra C K}
    [IsDiscreteValuationRing V₁] [IsFractionRing V₁ K]
    [IsDiscreteValuationRing V₂] [IsFractionRing V₂ K]
    (hdom : ProjModel.IsDominatedBy V₁ V₂) : V₁ = V₂ := by
  apply le_antisymm hdom.1
  intro x hx2
  by_contra hx1
  have hx0 : x ≠ 0 := fun h0 => hx1 (h0 ▸ V₁.zero_mem)
  have hord_neg : dvrOrd V₁ x < 0 := by
    by_contra hge
    exact hx1 ((dvrOrd_nonneg_iff V₁ hx0).mp (not_lt.mp hge))
  have hinv_pos : 0 < dvrOrd V₁ x⁻¹ := by rw [dvrOrd_inv V₁ x]; omega
  have hinv_m1 := (dvrOrd_pos_iff V₁ (inv_ne_zero hx0)).mp hinv_pos
  have hinv_m2 : (⟨x⁻¹, hdom.1 hinv_m1.1⟩ : V₂) ∈ maximalIdeal V₂ :=
    hdom.2 ⟨x⁻¹, hinv_m1.1⟩ hinv_m1.2
  have h1_m2 : (1 : V₂) ∈ maximalIdeal V₂ := by
    have hprod : (1 : V₂) = ⟨x, hx2⟩ * ⟨x⁻¹, hdom.1 hinv_m1.1⟩ :=
      Subtype.ext (mul_inv_cancel₀ hx0).symm
    rw [hprod]
    exact (maximalIdeal V₂).mul_mem_left _ hinv_m2
  exact (maximalIdeal.isMaximal V₂).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m2 isUnit_one)
structure BlowupNormContext (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    (S' : ProjModel C K) (H' : S.Div) (D : ContractedPtData S E S' H') where
  R0 : Subalgebra C K
  hR0 : R0 = S'.affineChart 0
  A0 : Subalgebra C K
  hA0 : A0 = Algebra.adjoin C ({D.u, D.v} : Set K)
  hA0_le_R0 : A0 ≤ R0
  hind : AlgebraicIndependent C ![D.u, D.v]
  m0 : Ideal A0
  hm0_eq : m0 = Ideal.span ({⟨D.u, hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩,
    ⟨D.v, hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩} : Set A0)
  hm0_max : m0.IsMaximal
  Aloc : Subalgebra C K
  hAloc : Aloc = @locSubalgebra C K _ _ _ A0 m0 hm0_max.isPrime
  hAloc_smooth : IsSmoothLocal2D Aloc
  bd : BlowupDVRData S E D.u D.v Aloc
  hFin_K0 : FiniteDimensional bd.K0 K
  hSep_K0 : Algebra.IsSeparable bd.K0 K
  hR0_le_E : R0 ≤ E.1
  qE : Ideal R0
  hqE_eq : qE = (maximalIdeal E.1).comap (Subalgebra.inclusion hR0_le_E).toRingHom
  hqE_max : qE.IsMaximal
  O_QE : Subalgebra C K
  hOQE : O_QE = @locSubalgebra C K _ _ _ R0 qE hqE_max.isPrime
  hAloc_le_OQE : Aloc ≤ O_QE
  hOQE_le_E : O_QE ≤ E.1
  R_norm : Subalgebra C K
  hRnorm_iff : ∀ x : K, x ∈ R_norm ↔ IsIntegral Aloc x
  hAloc_le_Rnorm : Aloc ≤ R_norm
  hR0_le_Rnorm : R0 ≤ R_norm
  hRnorm_le_E : R_norm ≤ E.1
  hRnorm_noeth : IsNoetherianRing R_norm
  hRnorm_ic : IsIntegrallyClosed R_norm
  r : ℕ
  b : Fin r → R_norm
  hb_span : ∀ x : R_norm, ∃ c : Fin r → Aloc, x.1 = ∑ i, (c i).1 * (b i).1
  hb_linIndep : ∀ c : Fin r → bd.K0, (∑ i, (c i).1 * (b i).1 = 0) → ∀ i, c i = 0
  hb_spanK : ∀ x : K, ∃ c : Fin r → bd.K0, x = ∑ i, (c i).1 * (b i).1
  M1 : Ideal R_norm
  hM1_eq : M1 = (maximalIdeal E.1).comap (Subalgebra.inclusion hRnorm_le_E).toRingHom
  hM1_max : M1.IsMaximal
  R1 : Subalgebra C K
  hR1 : R1 = @locSubalgebra C K _ _ _ R_norm M1 hM1_max.isPrime
  hOQE_le_R1 : O_QE ≤ R1
  hR1_le_E : R1 ≤ E.1
  C0 : Subalgebra C K
  hC0_iff : ∀ x : K, x ∈ C0 ↔ ∃ c : Fin r → bd.V0, x = ∑ i, (c i).1 * (b i).1
  hV0_le_C0 : bd.V0 ≤ C0
  hRnorm_le_C0 : R_norm ≤ C0
  hC0_le_E : C0 ≤ E.1
  B0 : Subalgebra C K
  hB0_iff : ∀ x : K, x ∈ B0 ↔ IsIntegral bd.V0 x
  hV0_le_B0 : bd.V0 ≤ B0
  hC0_le_B0 : C0 ≤ B0
  hB0_le_E : B0 ≤ E.1
  hB0_ded : IsDedekindDomain B0
  hB0_fin_gen : ∃ (S_gen : Finset B0), ∀ x : B0, ∃ c : S_gen → bd.V0, x.1 = ∑ g : S_gen, (c g).1 * g.1.1
  wE : Ideal B0
  hwE_eq : wE = (maximalIdeal E.1).comap (Subalgebra.inclusion hB0_le_E).toRingHom
  hwE_ne_bot : wE ≠ ⊥
  hwE_max : wE.IsMaximal
  N1 : Ideal C0
  hN1_eq : N1 = (maximalIdeal E.1).comap (Subalgebra.inclusion hC0_le_E).toRingHom
  hN1_max : N1.IsMaximal
  C01 : Subalgebra C K
  hC01 : C01 = @locSubalgebra C K _ _ _ C0 N1 hN1_max.isPrime
  hC01_le_E : C01 ≤ E.1
private lemma mkBlowupNorm_finSep
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
    {S : SmoothProjSurface C K} {E : S.toProjModel.PrimeDiv}
    {S' : ProjModel C K} {H' : S.Div} (D : ContractedPtData S E S' H') :
    let K0 : IntermediateField C K := IntermediateField.adjoin C ({D.u, D.v} : Set K)
    FiniteDimensional K0 K ∧ Algebra.IsSeparable K0 K := by
  intro K0
  let R0 : Subalgebra C K := S'.affineChart 0
  let A0 : Subalgebra C K := Algebra.adjoin C ({D.u, D.v} : Set K)
  have hR0_int : ∀ x ∈ R0, IsIntegral A0 x :=
    integral_chart0_of_empty_triple_inter S S' H' D.hcoords_mem D.h_no_common
  have hFin_K0 : FiniteDimensional K0 K := by
    let gen : Fin (S'.numCoords + 1) → K := fun i => S'.coords i / S'.coords 0
    have hK_eq : IntermediateField.adjoin K0 (Set.range gen) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hfrac_R0 : IsFractionRing R0 K := S'.affineChart_isFractionRing 0
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R0) x
      have hb0 : b.1.1 ≠ 0 := Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero b.2)
      have hx_eq : x = a.1 / b.1.1 := eq_div_of_mul_eq hb0 hab
      have hR0_le : R0.toSubring ≤ (IntermediateField.adjoin K0 (Set.range gen)).toSubring := by
        intro y hy
        refine Algebra.adjoin_induction ?_ (fun c => IntermediateField.algebraMap_mem _ (algebraMap C K0 c))
          (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun _ _ _ _ h1 h2 => mul_mem h1 h2) hy
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin K0 (Set.range gen) ⟨i, rfl⟩
      rw [hx_eq]
      exact IntermediateField.div_mem _ (hR0_le a.2) (hR0_le b.1.2)
    have hA0_le_K0 : A0.toSubring ≤ K0.toSubring := fun y hy => by
      refine Algebra.adjoin_induction ?_ (fun c => K0.algebraMap_mem c)
        (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun _ _ _ _ h1 h2 => mul_mem h1 h2) hy
      rintro z (rfl | hz)
      · exact IntermediateField.subset_adjoin C _ (Set.mem_insert D.u {D.v})
      · rw [Set.mem_singleton_iff.mp hz]
        exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))
    have halg : ∀ y ∈ Set.range gen, IsIntegral K0 y := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, hp_mon, hp_ev⟩ := hR0_int (gen i) (S'.ratio_mem_affineChart i 0)
      refine ⟨p.map (Subring.inclusion hA0_le_K0), hp_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map]; exact hp_ev
    have : Finite (Set.range gen) := (Set.finite_range gen).to_subtype
    have hfd_adj : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range gen)) :=
      IntermediateField.finiteDimensional_adjoin (K := K0) (L := K) halg
    exact Module.Finite.equiv ((IntermediateField.equivOfEq hK_eq).trans IntermediateField.topEquiv).toLinearEquiv
  have hSep_K0 : Algebra.IsSeparable K0 K := by
    have hu1_Pv := D.h_s1_E D.P_v D.hPvE D.hPuv.symm
    have hu0_Pv := D.h_s0_E D.P_v D.hPvE
    obtain ⟨w1, hw1⟩ := hu1_Pv
    obtain ⟨w0, hw0⟩ := hu0_Pv
    have hs0_ne0 : S'.coords 0 / localDivEq S D.P_v H' ≠ 0 :=
      div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S D.P_v H')
    have hw0_inv : (w0⁻¹ : D.P_v.1ˣ).1.1 = (S'.coords 0 / localDivEq S D.P_v H')⁻¹ := by
      have h1 := congr_arg Subtype.val w0.mul_inv
      have h2 : w0.1.1 = S'.coords 0 / localDivEq S D.P_v H' := congr_arg Subtype.val hw0
      apply mul_left_cancel₀ hs0_ne0; rw [mul_inv_cancel₀ hs0_ne0, ← h2]; exact h1
    have hu_eq_Pv : D.u = (w1 : D.P_v.1).1 * (w0⁻¹ : D.P_v.1ˣ).1.1 * (localEq S D.P_v E).1 := by
      have hw1v : (w1 : D.P_v.1).1 = S'.coords 1 / (localDivEq S D.P_v H' * (localEq S D.P_v E).1) :=
        congr_arg Subtype.val hw1
      rw [hw1v, hw0_inv]; unfold ContractedPtData.u
      field_simp [localDivEq_ne_zero S D.P_v H', localEq_val_ne_zero S D.P_v E, S'.coords_ne_zero 0]
    have hu_mem_Pv : D.u ∈ D.P_v.1 :=
      hu_eq_Pv ▸ D.P_v.1.mul_mem (D.P_v.1.mul_mem (w1 : D.P_v.1).2 (w0⁻¹ : D.P_v.1ˣ).1.2) (localEq S D.P_v E).2
    have hu_span_Pv : Ideal.span ({⟨D.u, hu_mem_Pv⟩} : Set D.P_v.1) = Ideal.span ({localEq S D.P_v E} : Set D.P_v.1) := by
      have hprod : (⟨D.u, hu_mem_Pv⟩ : D.P_v.1) = ((w1 * w0⁻¹ : D.P_v.1ˣ) : D.P_v.1) * localEq S D.P_v E :=
        Subtype.ext hu_eq_Pv
      rw [hprod]
      exact Ideal.span_singleton_mul_left_unit (w1 * w0⁻¹).isUnit _
    have ht_mem_Pv : D.v / D.u ∈ D.P_v.1 := D.t_mem_closedPt D.hPvE D.hPuv.symm
    have hlen1_Pv : LocalSurface2D7000.localInterLength D.P_v.1 ⟨D.v / D.u, ht_mem_Pv⟩ (localEq S D.P_v E) = 1 := by
      have hs1_ne0 : S'.coords 1 / (localDivEq S D.P_v H' * (localEq S D.P_v E).1) ≠ 0 :=
        div_ne_zero (S'.coords_ne_zero 1) (mul_ne_zero (localDivEq_ne_zero S D.P_v H') (localEq_val_ne_zero S D.P_v E))
      have hw1_inv : (w1⁻¹ : D.P_v.1ˣ).1.1 = (S'.coords 1 / (localDivEq S D.P_v H' * (localEq S D.P_v E).1))⁻¹ := by
        have h1 := congr_arg Subtype.val w1.mul_inv
        have h2 : w1.1.1 = S'.coords 1 / (localDivEq S D.P_v H' * (localEq S D.P_v E).1) := congr_arg Subtype.val hw1
        apply mul_left_cancel₀ hs1_ne0; rw [mul_inv_cancel₀ hs1_ne0, ← h2]; exact h1
      let f2 : D.P_v.1 := ⟨S'.coords 2 / (localDivEq S D.P_v H' * (localEq S D.P_v E).1), D.h_s2_mem D.P_v D.hPvE⟩
      have ht_eq : (⟨D.v / D.u, ht_mem_Pv⟩ : D.P_v.1) = f2 * (w1⁻¹ : D.P_v.1ˣ).1 := Subtype.ext (by
        change D.v / D.u = (S'.coords 2 / (localDivEq S D.P_v H' * (localEq S D.P_v E).1)) * (w1⁻¹ : D.P_v.1ˣ).1.1
        rw [hw1_inv]; unfold ContractedPtData.v ContractedPtData.u
        field_simp [localDivEq_ne_zero S D.P_v H', localEq_val_ne_zero S D.P_v E, S'.coords_ne_zero 0, S'.coords_ne_zero 1])
      rw [ht_eq]
      have hf2_ne0 : f2 ≠ 0 := fun h0 =>
        div_ne_zero (S'.coords_ne_zero 2)
          (mul_ne_zero (localDivEq_ne_zero S D.P_v H') (localEq_val_ne_zero S D.P_v E))
          (congr_arg Subtype.val h0)
      have hf2_ord : S.ordVal E f2.1 = 0 := by
        change S.ordVal E (S'.coords 2 / (localDivEq S D.P_v H' * (localEq S D.P_v E).1)) = 0
        rw [SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero 2)
          (mul_ne_zero (localDivEq_ne_zero S D.P_v H') (localEq_val_ne_zero S D.P_v E)),
          ordVal_mul S E (localDivEq_ne_zero S D.P_v H') (localEq_val_ne_zero S D.P_v E),
          ordVal_localDivEq S D.P_v H' E D.hPvE, ordVal_localEq_self S D.P_v E D.hPvE, D.h2_ordE]; omega
      have hcop_f2 := ContractedPtData.coprime_localEq_of_ordVal_zero S E D.hPvE hf2_ne0 hf2_ord
      have hcop_w1 : ∀ (p : Ideal D.P_v.1) [p.IsPrime], p.height = 1 →
          ¬ ((w1⁻¹ : D.P_v.1ˣ).1 ∈ p ∧ localEq S D.P_v E ∈ p) :=
        fun p hp _ ⟨hm, _⟩ => hp.ne_top (Ideal.eq_top_of_isUnit_mem p hm (w1⁻¹ : D.P_v.1ˣ).isUnit)
      rw [LocalSurface2D7000.localInterLength_mul_left hf2_ne0 (w1⁻¹ : D.P_v.1ˣ).ne_zero (localEq_ne_zero S D.P_v E)
        hcop_f2 hcop_w1, LocalSurface2D7000.localInterLength_unit_left D.P_v.1 (w1⁻¹ : D.P_v.1ˣ).isUnit, add_zero]
      exact D.h_s2_Pv
    have hjac : SurfaceCanonical7000.jac (C := C) D.u D.v ≠ 0 :=
      jac_uv_ne_zero_of_simple_zero S E D.u_ne_zero hu_mem_Pv ht_mem_Pv hu_span_Pv hlen1_Pv
    have huK0 : D.u ∈ K0 := IntermediateField.subset_adjoin C _ (Set.mem_insert D.u {D.v})
    have hvK0 : D.v ∈ K0 := IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))
    exact isSeparable_of_jac_ne_zero hjac K0 huK0 hvK0
  exact ⟨hFin_K0, hSep_K0⟩
omit [IsAlgClosed C] in
private lemma mkBlowupNorm_basis
    {u v : K} {A0 Aloc : Subalgebra C K} {m0 : Ideal A0} [m0.IsPrime]
    (hA0 : A0 = Algebra.adjoin C ({u, v} : Set K))
    (hAloc : Aloc = locSubalgebra A0 m0)
    (hAloc_smooth : IsSmoothLocal2D Aloc)
    (K0 : IntermediateField C K) (hK0 : K0 = IntermediateField.adjoin C ({u, v} : Set K))
    (hAloc_le_K0 : Aloc.toSubring ≤ K0.toSubring)
    [FiniteDimensional K0 K] [Algebra.IsSeparable K0 K] :
    let R_norm : Subalgebra C K := (integralClosure Aloc K).restrictScalars C
    IsNoetherianRing R_norm ∧ IsIntegrallyClosed R_norm ∧
      ∃ (r : ℕ) (b : Fin r → R_norm),
        (∀ x : R_norm, ∃ c : Fin r → Aloc, x.1 = ∑ i, (c i).1 * (b i).1) ∧
        (∀ c : Fin r → K0, (∑ i, (c i).1 * (b i).1 = 0) → ∀ i, c i = 0) ∧
        (∀ x : K, ∃ c : Fin r → K0, x = ∑ i, (c i).1 * (b i).1) := by
  intro R_norm
  let : Algebra Aloc K0 := (Subring.inclusion hAloc_le_K0).toAlgebra
  have : IsScalarTower Aloc K0 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsFractionRing Aloc K0 := by
    refine ⟨fun ⟨s, hs⟩ => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero hs
        (Subtype.ext (show s.1 = 0 from Subtype.ext_iff.mp h0))),
      fun x => ?_, fun {a b} hab => ⟨1, by
        simp only [OneMemClass.coe_one, one_mul]
        exact Subtype.ext (congr_arg (fun z : K0 => z.1) hab)⟩⟩
    let F_frac : IntermediateField C K :=
      { carrier := {y : K | ∃ p q : Aloc, q ≠ 0 ∧ y = p.1 / q.1}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
          refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
          rw [div_add_div _ _ (Subtype.coe_ne_coe.mpr hq1) (Subtype.coe_ne_coe.mpr hq2)]; ring
        mul_mem' := by
          rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
          exact ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, by simp only [Subalgebra.coe_mul]; ring⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩
          by_cases hp : p = 0
          · rw [hp]; exact ⟨0, 1, one_ne_zero, by simp⟩
          · exact ⟨q, p, hp, by rw [inv_div]⟩
        algebraMap_mem' := fun c => ⟨algebraMap C Aloc c, 1, one_ne_zero, by simp⟩ }
    have hK0_le : K0 ≤ F_frac := by
      rw [hK0]; refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro y (hy | hy)
      · rw [hy]; exact ⟨⟨u, hAloc ▸ le_locSubalgebra A0 m0 (hA0 ▸ Algebra.subset_adjoin (Set.mem_insert u {v}))⟩, 1, one_ne_zero, by simp⟩
      · rw [Set.mem_singleton_iff.mp hy]
        exact ⟨⟨v, hAloc ▸ le_locSubalgebra A0 m0 (hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v)))⟩,
          1, one_ne_zero, by simp⟩
    obtain ⟨p, q, hq0, hxpq⟩ := hK0_le x.2
    refine ⟨⟨p, ⟨q, mem_nonZeroDivisors_of_ne_zero hq0⟩⟩, Subtype.ext ?_⟩
    change x.1 * q.1 = p.1
    rw [hxpq, div_mul_cancel₀ _ (Subtype.coe_ne_coe.mpr hq0)]
  have : UniqueFactorizationMonoid Aloc := IsSmoothLocal2D.ufd_of_smoothLocal2D
  have : IsIntegrallyClosed Aloc := inferInstance
  let R_norm_A : Subalgebra Aloc K := integralClosure Aloc K
  have hRnorm_fin : Module.Finite Aloc R_norm_A := IsIntegralClosure.finite Aloc K0 K R_norm_A
  have hRnorm_ic_A : IsIntegrallyClosed R_norm_A := integralClosure.isIntegrallyClosedOfFiniteExtension K0
  have hRnorm_tf_A : Module.IsTorsionFree Aloc R_norm_A := IsIntegralClosure.isTorsionFree Aloc K
  have hRnorm_free_A : Module.Free Aloc R_norm_A :=
    IsSmoothLocal2D.free_of_finite_normal_over_smoothLocal2D
  have hRnorm_noeth_A : IsNoetherianRing R_norm_A :=
    isNoetherian_of_tower Aloc (inferInstance : IsNoetherian Aloc R_norm_A)
  let ι := Module.Free.ChooseBasisIndex Aloc R_norm_A
  let : Fintype ι := Fintype.ofFinite ι
  let r : ℕ := Fintype.card ι
  let bas : Module.Basis (Fin r) Aloc R_norm_A :=
    (Module.Free.chooseBasis Aloc R_norm_A).reindex (Fintype.equivFin ι)
  let b : Fin r → R_norm := fun i => ⟨(bas i).1, (bas i).2⟩
  refine ⟨hRnorm_noeth_A, hRnorm_ic_A, r, b, ?_, ?_, ?_⟩
  · intro x
    let xA : R_norm_A := ⟨x.1, x.2⟩
    refine ⟨fun i => bas.repr xA i, ?_⟩
    have hval : (Subalgebra.val R_norm_A) xA = (Subalgebra.val R_norm_A) (∑ i : Fin r, bas.repr xA i • bas i) :=
      congr_arg (Subalgebra.val R_norm_A) (bas.sum_repr xA).symm
    rw [map_sum] at hval
    exact hval
  · intro c hsum
    choose pair hpair_spec using fun i => IsLocalization.surj (nonZeroDivisors Aloc) (c i)
    let num : Fin r → Aloc := fun i => (pair i).1
    let den : Fin r → nonZeroDivisors Aloc := fun i => (pair i).2
    let d : Aloc := ∏ i : Fin r, (den i).1
    have hd_ne0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
    let a : Fin r → Aloc := fun i => num i * ∏ j ∈ Finset.univ.erase i, (den j).1
    have ha_eq : ∀ i, d.1 * (c i).1 = (a i).1 := fun i => by
      have hi : (c i).1 * (den i).1.1 = (num i).1 := congr_arg Subtype.val (hpair_spec i)
      have hd_split : d = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
        (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
      rw [hd_split]; simp only [Subalgebra.coe_mul, a]
      calc ((den i).1.1 * (∏ j ∈ Finset.univ.erase i, (den j).1).1) * (c i).1
          = ((c i).1 * (den i).1.1) * (∏ j ∈ Finset.univ.erase i, (den j).1).1 := by ring
        _ = (num i).1 * (∏ j ∈ Finset.univ.erase i, (den j).1).1 := by rw [hi]
    have hsumA : ∑ i : Fin r, a i • bas i = 0 := by
      apply Subtype.ext
      change (Subalgebra.val R_norm_A) (∑ i : Fin r, a i • bas i) = 0
      rw [map_sum]
      calc ∑ i : Fin r, (a i).1 * (b i).1
          = ∑ i : Fin r, d.1 * ((c i).1 * (b i).1) :=
            Finset.sum_congr rfl fun i _ => by rw [← ha_eq i, mul_assoc]
        _ = d.1 * ∑ i : Fin r, (c i).1 * (b i).1 := (Finset.mul_sum ..).symm
        _ = 0 := by rw [hsum, mul_zero]
    have ha0 : ∀ i, a i = 0 := Fintype.linearIndependent_iff.mp bas.linearIndependent a hsumA
    intro i; apply Subtype.ext
    have h1 := ha_eq i
    rw [ha0 i] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Subtype.coe_ne_coe.mpr hd_ne0)
  · intro x
    have hint_K0 : IsIntegral K0 x := Algebra.IsIntegral.isIntegral x
    obtain ⟨d, hd_int⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors Aloc) x hint_K0
    have hd0 : d.1.1 ≠ 0 := Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero d.2)
    let xA : R_norm_A := ⟨d.1.1 * x, hd_int⟩
    have ha : d.1.1 * x = ∑ i : Fin r, (bas.repr xA i).1 * (b i).1 := by
      have hval : (Subalgebra.val R_norm_A) xA = (Subalgebra.val R_norm_A) (∑ i : Fin r, bas.repr xA i • bas i) :=
        congr_arg (Subalgebra.val R_norm_A) (bas.sum_repr xA).symm
      rw [map_sum] at hval
      exact hval
    refine ⟨fun i => ⟨(bas.repr xA i).1 / d.1.1, K0.div_mem (hAloc_le_K0 (bas.repr xA i).2) (hAloc_le_K0 d.1.2)⟩, ?_⟩
    apply mul_left_cancel₀ hd0
    rw [Finset.mul_sum]; convert ha using 2 with i _
    field_simp [hd0]
omit [IsAlgClosed C] in
private lemma mkBlowupNorm_B0
    {V0 : Subalgebra C K} [IsDiscreteValuationRing V0]
    (K0 : IntermediateField C K) (hV0_le_K0 : V0.toSubring ≤ K0.toSubring)
    (hfrac : ∀ x : K0, ∃ p q : V0, q ≠ 0 ∧ x.1 = p.1 / q.1)
    [FiniteDimensional K0 K] [Algebra.IsSeparable K0 K] :
    let B0 : Subalgebra C K := (integralClosure V0 K).restrictScalars C
    IsDedekindDomain B0 ∧
      ∃ (S_gen : Finset B0), ∀ x : B0, ∃ c : S_gen → V0, x.1 = ∑ g : S_gen, (c g).1 * g.1.1 := by
  let : Algebra V0 K0 := (Subring.inclusion hV0_le_K0).toAlgebra
  have : IsScalarTower V0 K0 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsFractionRing V0 K0 := by
    refine ⟨fun ⟨s, hs⟩ => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero hs
        (Subtype.ext (show s.1 = 0 from Subtype.ext_iff.mp h0))),
      fun x => ?_, fun {a b} hab => ⟨1, by
        simp only [OneMemClass.coe_one, one_mul]
        exact Subtype.ext (congr_arg (fun z : K0 => z.1) hab)⟩⟩
    obtain ⟨p, q, hq0, hx⟩ := hfrac x
    refine ⟨⟨p, ⟨q, mem_nonZeroDivisors_of_ne_zero hq0⟩⟩, Subtype.ext ?_⟩
    change x.1 * q.1 = p.1
    rw [hx, div_mul_cancel₀ _ (Subtype.coe_ne_coe.mpr hq0)]
  let B0_V : Subalgebra V0 K := integralClosure V0 K
  have hB0_ded_V : IsDedekindDomain B0_V := IsIntegralClosure.isDedekindDomain V0 K0 K B0_V
  have hB0_fin_V : Module.Finite V0 B0_V := IsIntegralClosure.finite V0 K0 K B0_V
  let B0 : Subalgebra C K := B0_V.restrictScalars C
  obtain ⟨S_gen, hS_gen⟩ := Module.Finite.fg_top (R := V0) (M := B0_V)
  let emb : B0_V ↪ B0 := ⟨fun g => ⟨g.1, g.2⟩, fun _ _ h => Subtype.ext (congr_arg Subtype.val h)⟩
  refine ⟨hB0_ded_V, S_gen.map emb, fun x => ?_⟩
  have hx_mem : (⟨x.1, x.2⟩ : B0_V) ∈ Submodule.span V0 (S_gen : Set B0_V) := by rw [hS_gen]; trivial
  rw [Submodule.mem_span_finset] at hx_mem
  obtain ⟨f, _, hsum⟩ := hx_mem
  refine ⟨fun g => f ⟨g.1.1, g.1.2⟩, ?_⟩
  have hval := congr_arg (Subalgebra.val B0_V) hsum.symm
  rw [map_sum] at hval
  change (Subalgebra.val B0_V) ⟨x.1, x.2⟩ = _
  rw [hval, Finset.sum_coe_sort (S_gen.map emb) (fun g : B0 => (f ⟨g.1, g.2⟩).1 * g.1),
    Finset.sum_map]
  rfl
omit [IsAlgClosed C] in
private def mkBlowupNorm_C0
    {Aloc V0 R_norm : Subalgebra C K} (hAloc_le : Aloc ≤ V0)
    {r : ℕ} (b : Fin r → R_norm)
    (hb_span : ∀ x : R_norm, ∃ c : Fin r → Aloc, x.1 = ∑ i, (c i).1 * (b i).1) :
    Subalgebra C K where
  carrier := {x : K | ∃ c : Fin r → V0, x = ∑ i, (c i).1 * (b i).1}
  zero_mem' := ⟨0, by simp⟩
  one_mem' :=
    let hc1_ex := hb_span (1 : R_norm)
    ⟨fun i => ⟨(hc1_ex.choose i).1, hAloc_le (hc1_ex.choose i).2⟩, hc1_ex.choose_spec⟩
  add_mem' := by
    rintro _ _ ⟨ca, rfl⟩ ⟨cb, rfl⟩
    exact ⟨ca + cb, by simp [add_mul, Finset.sum_add_distrib]⟩
  mul_mem' := by
    rintro _ _ ⟨ca, rfl⟩ ⟨cb, rfl⟩
    choose m hm using fun i j : Fin r => hb_span (b i * b j)
    refine ⟨fun k => ∑ i : Fin r, ∑ j : Fin r, ca i * cb j * ⟨(m i j k).1, hAloc_le (m i j k).2⟩, ?_⟩
    calc (∑ i, (ca i).1 * (b i).1) * (∑ j, (cb j).1 * (b j).1)
        = ∑ i, ∑ j, (ca i).1 * (cb j).1 * ((b i).1 * (b j).1) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, ∑ k, (ca i).1 * (cb j).1 * (m i j k).1 * (b k).1 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [show (b i).1 * (b j).1 = (b i * b j).1 from rfl, hm i j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, (∑ i, ∑ j, (ca i).1 * (cb j).1 * (m i j k).1) * (b k).1 := by
          conv_lhs => enter [2, i]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; dsimp only; symm
          change (Subalgebra.val V0) (∑ i, _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => rfl
  algebraMap_mem' := fun a =>
    let hc1_ex := hb_span (1 : R_norm)
    ⟨fun i => algebraMap C V0 a * ⟨(hc1_ex.choose i).1, hAloc_le (hc1_ex.choose i).2⟩, by
      simp only [Subalgebra.coe_mul, mul_assoc]
      rw [← Finset.mul_sum]
      change algebraMap C K a = algebraMap C K a * ∑ i, (hc1_ex.choose i).1 * (b i).1
      rw [← hc1_ex.choose_spec, OneMemClass.coe_one, mul_one]⟩
def mkBlowupNormContext
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
    {S : SmoothProjSurface C K} {E : S.toProjModel.PrimeDiv}
    {S' : ProjModel C K} {H' : S.Div} (D : ContractedPtData S E S' H') :
    BlowupNormContext S E S' H' D := by
  let R0 : Subalgebra C K := S'.affineChart 0
  let A0 : Subalgebra C K := Algebra.adjoin C ({D.u, D.v} : Set K)
  have hA0_le_R0 : A0 ≤ R0 := Algebra.adjoin_le (by
    rintro x (rfl | hx)
    · exact S'.ratio_mem_affineChart 1 0
    · rw [Set.mem_singleton_iff.mp hx]; exact S'.ratio_mem_affineChart 2 0)
  have hresE := D.residueField_E_eq_Kt
  have hind : AlgebraicIndependent C ![D.u, D.v] :=
    algIndep_uv_of_blowup_dvr S E D.u_ne_zero D.v_ne_zero D.ordVal_u D.ordVal_v hresE.1
  let uA : A0 := ⟨D.u, Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩
  let vA : A0 := ⟨D.v, Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩
  let m0 : Ideal A0 := Ideal.span ({uA, vA} : Set A0)
  have hsm := isSmoothLocal2D_locSubalgebra_uv hind
  have hm0_max : m0.IsMaximal := hsm.choose
  have : m0.IsPrime := hm0_max.isPrime
  have hAloc_smooth : IsSmoothLocal2D (locSubalgebra A0 m0) := hsm.choose_spec.1
  let Aloc : Subalgebra C K := locSubalgebra A0 m0
  let bd : BlowupDVRData S E D.u D.v Aloc :=
    mkBlowupDVRData S E D.u_ne_zero D.v_ne_zero D.ordVal_u D.ordVal_v hresE.1 hind hm0_max
  have hR0_int : ∀ x ∈ R0, IsIntegral A0 x :=
    integral_chart0_of_empty_triple_inter S S' H' D.hcoords_mem D.h_no_common
  have hFS := mkBlowupNorm_finSep D
  have hFin_K0 : FiniteDimensional bd.K0 K := by rw [bd.hK0]; exact hFS.1
  have hSep_K0 : Algebra.IsSeparable bd.K0 K := by rw [bd.hK0]; exact hFS.2

  have hR0_le_E : R0 ≤ E.1 := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    have hord : 0 ≤ S.ordVal E (S'.coords i / S'.coords 0) := by
      rw [SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero i) (S'.coords_ne_zero 0), D.h0_ordE]
      by_cases hi0 : i = 0
      · subst hi0; rw [D.h0_ordE]; omega
      · have := D.h_i_ordE i hi0; omega
    exact (ordVal_nonneg_iff S E (div_ne_zero (S'.coords_ne_zero i) (S'.coords_ne_zero 0))).mp hord)
  let qE : Ideal R0 := (maximalIdeal E.1).comap (Subalgebra.inclusion hR0_le_E).toRingHom
  have hqE_max : qE.IsMaximal := by
    have hratio_qE : ∀ i : Fin (S'.numCoords + 1), i ≠ 0 →
        (⟨S'.coords i / S'.coords 0, S'.ratio_mem_affineChart i 0⟩ : R0) ∈ qE := fun i hi0 => by
      have hpos : 0 < S.ordVal E (S'.coords i / S'.coords 0) := by
        rw [SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero i) (S'.coords_ne_zero 0), D.h0_ordE]
        have := D.h_i_ordE i hi0; omega
      exact ((dvrOrd_pos_iff E.1 (div_ne_zero (S'.coords_ne_zero i) (S'.coords_ne_zero 0))).mp hpos).2
    have hsplit : ∀ y : K, (hy : y ∈ R0) → ∃ c : C, (⟨y, hy⟩ : R0) - algebraMap C R0 c ∈ qE := by
      intro y hy
      refine Algebra.adjoin_induction ?_ (fun c => ⟨c, by
          have : (⟨algebraMap C K c, R0.algebraMap_mem c⟩ : R0) - algebraMap C R0 c = 0 := Subtype.ext (by simp)
          rw [this]; exact qE.zero_mem⟩)
        (fun a b haR hbR ⟨ca, ha⟩ ⟨cb, hb⟩ => ⟨ca + cb, by
          have hEq : (⟨a + b, R0.add_mem haR hbR⟩ : R0) - algebraMap C R0 (ca + cb) =
              (⟨a, haR⟩ - algebraMap C R0 ca) + (⟨b, hbR⟩ - algebraMap C R0 cb) :=
            Subtype.ext (by simp [map_add]; ring)
          rw [hEq]; exact qE.add_mem ha hb⟩)
        (fun a b haR hbR ⟨ca, ha⟩ ⟨cb, hb⟩ => ⟨ca * cb, by
          have hEq : (⟨a * b, R0.mul_mem haR hbR⟩ : R0) - algebraMap C R0 (ca * cb) =
              ⟨a, haR⟩ * (⟨b, hbR⟩ - algebraMap C R0 cb) +
                (⟨a, haR⟩ - algebraMap C R0 ca) * algebraMap C R0 cb :=
            Subtype.ext (by simp [map_mul]; ring)
          rw [hEq]; exact qE.add_mem (qE.mul_mem_left _ hb) (qE.mul_mem_right _ ha)⟩) hy
      rintro _ ⟨i, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0; refine ⟨1, ?_⟩
        have h1 : (⟨S'.coords 0 / S'.coords 0, S'.ratio_mem_affineChart 0 0⟩ : R0) - algebraMap C R0 1 = 0 :=
          Subtype.ext (by simp [div_self (S'.coords_ne_zero 0)])
        rw [h1]; exact qE.zero_mem
      · refine ⟨0, ?_⟩; simpa using hratio_qE i hi0
    have hqE_ne_top : qE ≠ ⊤ := (Ideal.IsPrime.comap _).ne_top
    have : Nontrivial (R0 ⧸ qE) := Ideal.Quotient.nontrivial_iff.mpr hqE_ne_top
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine ⟨exists_pair_ne _, mul_comm, fun {a} ha0 => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c, hc⟩ := hsplit x.1 x.2
    have hc0 : c ≠ 0 := fun h0 => ha0 (Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [h0] using hc))
    refine ⟨Ideal.Quotient.mk qE (algebraMap C R0 c⁻¹), ?_⟩
    rw [← map_mul, show (1 : R0 ⧸ qE) = Ideal.Quotient.mk qE 1 from rfl, Ideal.Quotient.eq]
    have hdiff : x * algebraMap C R0 c⁻¹ - 1 = (x - algebraMap C R0 c) * algebraMap C R0 c⁻¹ := by
      rw [sub_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one]
    rw [hdiff]; exact qE.mul_mem_right _ hc
  have : qE.IsPrime := hqE_max.isPrime
  let O_QE : Subalgebra C K := locSubalgebra R0 qE
  have hm0_le_qE : m0 ≤ qE.comap (Subalgebra.inclusion hA0_le_R0).toRingHom := by
    rw [Ideal.span_le]; rintro y (rfl | rfl)
    · exact ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw [show dvrOrd E.1 D.u = 1 from D.ordVal_u]; omega)).2
    · exact ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw [show dvrOrd E.1 D.v = 1 from D.ordVal_v]; omega)).2
  have hm0_eq_qE : m0 = qE.comap (Subalgebra.inclusion hA0_le_R0).toRingHom :=
    hm0_max.eq_of_le (Ideal.IsPrime.comap _).ne_top hm0_le_qE
  have hAloc_le_OQE : Aloc ≤ O_QE := by
    rintro x ⟨a, s, hs, rfl⟩
    exact ⟨⟨a.1, hA0_le_R0 a.2⟩, ⟨s.1, hA0_le_R0 s.2⟩, fun hs_qE => hs (hm0_eq_qE.symm ▸ hs_qE), rfl⟩
  have hOQE_le_E : O_QE ≤ E.1 := by
    rintro x ⟨a, s, hs, rfl⟩
    have hs_unit : IsUnit (⟨s.1, hR0_le_E s.2⟩ : E.1) := IsLocalRing.notMem_maximalIdeal.mp hs
    have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero (Subtype.ext (show (⟨s.1, hR0_le_E s.2⟩ : E.1).1 = (0 : E.1).1 from h0) ▸ hs_unit)
    obtain ⟨w, hw⟩ := hs_unit
    have hwinv : (w⁻¹ : E.1ˣ).1.1 = s.1⁻¹ := by
      have h1 := congr_arg Subtype.val w.mul_inv
      have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
    rw [div_eq_mul_inv, ← hwinv]
    exact E.1.mul_mem (hR0_le_E a.2) (w⁻¹ : E.1ˣ).1.2

  let R_norm : Subalgebra C K := (integralClosure Aloc K).restrictScalars C
  have hAloc_le_K0 : Aloc.toSubring ≤ bd.K0.toSubring := fun x hx => bd.hV0_le_K0 (bd.hAloc_le hx)
  have hbas := mkBlowupNorm_basis (u := D.u) (v := D.v) rfl rfl hAloc_smooth bd.K0 bd.hK0 hAloc_le_K0
  have hRnorm_noeth : IsNoetherianRing R_norm := hbas.1
  have hRnorm_ic : IsIntegrallyClosed R_norm := hbas.2.1
  let r : ℕ := hbas.2.2.choose
  let b : Fin r → R_norm := hbas.2.2.choose_spec.choose
  have hb_span : ∀ x : R_norm, ∃ c : Fin r → Aloc, x.1 = ∑ i, (c i).1 * (b i).1 :=
    hbas.2.2.choose_spec.choose_spec.1
  have hb_linIndep : ∀ c : Fin r → bd.K0, (∑ i, (c i).1 * (b i).1 = 0) → ∀ i, c i = 0 :=
    hbas.2.2.choose_spec.choose_spec.2.1
  have hb_spanK : ∀ x : K, ∃ c : Fin r → bd.K0, x = ∑ i, (c i).1 * (b i).1 :=
    hbas.2.2.choose_spec.choose_spec.2.2
  have hRnorm_iff : ∀ x : K, x ∈ R_norm ↔ IsIntegral Aloc x := fun _ => Iff.rfl
  have hAloc_le_Rnorm : Aloc ≤ R_norm := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : Aloc))
  have hR0_le_Rnorm : R0 ≤ R_norm := fun x hx => by
    obtain ⟨p, hp_mon, hp_ev⟩ := hR0_int x hx
    refine ⟨p.map (Subalgebra.inclusion (le_locSubalgebra A0 m0)).toRingHom, hp_mon.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hp_ev
  have hRnorm_le_E : R_norm ≤ E.1 := fun x hx => by
    have hE_ic : IsIntegrallyClosed E.1 := inferInstance
    obtain ⟨p, hp_mon, hp_ev⟩ := hx
    have hintE : IsIntegral E.1 x :=
      ⟨p.map (Subalgebra.inclusion (le_trans bd.hAloc_le bd.hV0_le_E)).toRingHom, hp_mon.map _, by
        rw [Polynomial.eval₂_map]; exact hp_ev⟩
    exact (IsIntegrallyClosed.isIntegral_iff.mp hintE).elim fun y hy => hy ▸ y.2

  let M1 : Ideal R_norm := (maximalIdeal E.1).comap (Subalgebra.inclusion hRnorm_le_E).toRingHom
  have hM1_prime : M1.IsPrime := Ideal.IsPrime.comap _
  have hM1_max : M1.IsMaximal := by
    have hf_int : (Subalgebra.inclusion hAloc_le_Rnorm).toRingHom.IsIntegral := fun x => by
      obtain ⟨p, hp_mon, hp_ev⟩ := x.2
      refine ⟨p, hp_mon, Subtype.ext ?_⟩
      change (Subalgebra.val R_norm).toRingHom (Polynomial.eval₂ (Subalgebra.inclusion hAloc_le_Rnorm).toRingHom x p) = 0
      rw [Polynomial.hom_eval₂]; exact hp_ev
    have hM1_over_mAloc : M1.comap (Subalgebra.inclusion hAloc_le_Rnorm).toRingHom = maximalIdeal Aloc := by
      apply le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)
      intro x hx
      obtain ⟨a, s, hs, hxs⟩ := x.2
      have ha_m0 : a ∈ m0 := by
        by_contra ha_not
        exact (IsLocalRing.mem_maximalIdeal x).mp hx
          (isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, ⟨s, a, ha_not, rfl⟩⟩, Subtype.ext (by
            have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by rw [show a = 0 from Subtype.ext h0]; exact m0.zero_mem)
            have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m0.zero_mem)
            change x.1 * (s.1 / a.1) = 1; rw [hxs]; field_simp [ha0, hs0])⟩)
      have ha_mE : (⟨a.1, hR0_le_E (hA0_le_R0 a.2)⟩ : E.1) ∈ maximalIdeal E.1 := hm0_le_qE ha_m0
      have hs_unitE : IsUnit (⟨s.1, hR0_le_E (hA0_le_R0 s.2)⟩ : E.1) :=
        IsLocalRing.notMem_maximalIdeal.mp fun hm => hs (hm0_eq_qE.symm ▸ hm)
      have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero (Subtype.ext (show (⟨s.1, hR0_le_E (hA0_le_R0 s.2)⟩ : E.1).1 = (0 : E.1).1 from h0) ▸ hs_unitE)
      obtain ⟨w, hw⟩ := hs_unitE
      have hwinv : (w⁻¹ : E.1ˣ).1.1 = s.1⁻¹ := by
        have h1 := congr_arg Subtype.val w.mul_inv
        have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
        apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
      change (⟨x.1, hRnorm_le_E (hAloc_le_Rnorm x.2)⟩ : E.1) ∈ maximalIdeal E.1
      have hprod : (⟨x.1, hRnorm_le_E (hAloc_le_Rnorm x.2)⟩ : E.1) =
          ⟨a.1, hR0_le_E (hA0_le_R0 a.2)⟩ * (w⁻¹ : E.1ˣ).1 := Subtype.ext (by
        change x.1 = a.1 * (w⁻¹ : E.1ˣ).1.1; rw [hxs, hwinv, div_eq_mul_inv])
      rw [hprod]; exact (maximalIdeal E.1).mul_mem_right _ ha_mE
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hf_int M1
      (hM1_over_mAloc ▸ maximalIdeal.isMaximal Aloc)
  let R1 : Subalgebra C K := locSubalgebra R_norm M1
  have hOQE_le_R1 : O_QE ≤ R1 := by
    rintro x ⟨a, s, hs, rfl⟩
    exact ⟨⟨a.1, hR0_le_Rnorm a.2⟩, ⟨s.1, hR0_le_Rnorm s.2⟩, fun hm => hs hm, rfl⟩
  have hR1_le_E : R1 ≤ E.1 := by
    rintro x ⟨a, s, hs, rfl⟩
    have hs_unit : IsUnit (⟨s.1, hRnorm_le_E s.2⟩ : E.1) := IsLocalRing.notMem_maximalIdeal.mp hs
    have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero (Subtype.ext (show (⟨s.1, hRnorm_le_E s.2⟩ : E.1).1 = (0 : E.1).1 from h0) ▸ hs_unit)
    obtain ⟨w, hw⟩ := hs_unit
    have hwinv : (w⁻¹ : E.1ˣ).1.1 = s.1⁻¹ := by
      have h1 := congr_arg Subtype.val w.mul_inv
      have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
    rw [div_eq_mul_inv, ← hwinv]
    exact E.1.mul_mem (hRnorm_le_E a.2) (w⁻¹ : E.1ˣ).1.2

  have hc1_ex := hb_span (1 : R_norm)
  let c1 : Fin r → Aloc := hc1_ex.choose
  have hc1 : (1 : K) = ∑ i, (c1 i).1 * (b i).1 := hc1_ex.choose_spec
  let C0 : Subalgebra C K := mkBlowupNorm_C0 bd.hAloc_le b hb_span
  have hV0_le_C0 : bd.V0 ≤ C0 := fun x hx =>
    ⟨fun i => ⟨x, hx⟩ * ⟨(c1 i).1, bd.hAloc_le (c1 i).2⟩, by
      simp only [Subalgebra.coe_mul, mul_assoc, ← Finset.mul_sum]
      rw [← hc1]; simp⟩
  have hRnorm_le_C0 : R_norm ≤ C0 := fun x hx => by
    obtain ⟨c, hc⟩ := hb_span ⟨x, hx⟩
    exact ⟨fun i => ⟨(c i).1, bd.hAloc_le (c i).2⟩, hc⟩
  have hC0_le_E : C0 ≤ E.1 := by
    rintro x ⟨c, rfl⟩
    exact E.1.sum_mem fun i _ => E.1.mul_mem (bd.hV0_le_E (c i).2) (hRnorm_le_E (b i).2)
  have : IsDiscreteValuationRing bd.V0 := bd.hDVR
  let B0 : Subalgebra C K := (integralClosure bd.V0 K).restrictScalars C
  have hB0_pair := mkBlowupNorm_B0 bd.K0 bd.hV0_le_K0 bd.hfrac
  have hB0_ded_V : IsDedekindDomain B0 := hB0_pair.1
  have hB0_fin_gen : ∃ (S_gen : Finset B0), ∀ x : B0, ∃ c : S_gen → bd.V0, x.1 = ∑ g : S_gen, (c g).1 * g.1.1 :=
    hB0_pair.2
  have hV0_le_B0 : bd.V0 ≤ B0 := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : bd.V0))
  have hC0_le_B0 : C0 ≤ B0 := by
    rintro x ⟨c, rfl⟩
    refine B0.sum_mem fun i _ => B0.mul_mem (hV0_le_B0 (c i).2) ?_
    obtain ⟨p, hp_mon, hp_ev⟩ := (b i).2
    exact ⟨p.map (Subalgebra.inclusion bd.hAloc_le).toRingHom, hp_mon.map _, by
      rw [Polynomial.eval₂_map]; exact hp_ev⟩
  have hB0_le_E : B0 ≤ E.1 := fun x hx => by
    have hE_ic : IsIntegrallyClosed E.1 := inferInstance
    obtain ⟨p, hp_mon, hp_ev⟩ := hx
    have hintE : IsIntegral E.1 x :=
      ⟨p.map (Subalgebra.inclusion bd.hV0_le_E).toRingHom, hp_mon.map _, by
        rw [Polynomial.eval₂_map]; exact hp_ev⟩
    exact (IsIntegrallyClosed.isIntegral_iff.mp hintE).elim fun y hy => hy ▸ y.2
  let wE : Ideal B0 := (maximalIdeal E.1).comap (Subalgebra.inclusion hB0_le_E).toRingHom
  have hwE_prime : wE.IsPrime := Ideal.IsPrime.comap _
  have hwE_ne_bot : wE ≠ ⊥ := fun hbot => by
    have hu_wE : (⟨D.u, hV0_le_B0 bd.hu_mem⟩ : B0) ∈ wE :=
      ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw [show dvrOrd E.1 D.u = 1 from D.ordVal_u]; omega)).2
    rw [hbot, Ideal.mem_bot] at hu_wE
    exact D.u_ne_zero (congr_arg Subtype.val hu_wE)
  have : IsDedekindDomain B0 := hB0_ded_V
  have hwE_max : wE.IsMaximal := hwE_prime.isMaximal hwE_ne_bot
  let N1 : Ideal C0 := (maximalIdeal E.1).comap (Subalgebra.inclusion hC0_le_E).toRingHom
  have hN1_max : N1.IsMaximal := by
    have hf_int : (Subalgebra.inclusion hC0_le_B0).toRingHom.IsIntegral := fun x => by
      obtain ⟨p, hp_mon, hp_ev⟩ := x.2
      refine ⟨p.map (Subalgebra.inclusion hV0_le_C0).toRingHom, hp_mon.map _, Subtype.ext ?_⟩
      change (Subalgebra.val B0).toRingHom (Polynomial.eval₂ (Subalgebra.inclusion hC0_le_B0).toRingHom x
        (p.map (Subalgebra.inclusion hV0_le_C0).toRingHom)) = 0
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]; exact hp_ev
    have hN1_eq_comap : N1 = wE.comap (Subalgebra.inclusion hC0_le_B0).toRingHom := by ext x; rfl
    rw [hN1_eq_comap]
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hf_int wE
  have : N1.IsPrime := hN1_max.isPrime
  let C01 : Subalgebra C K := locSubalgebra C0 N1
  have hC01_le_E : C01 ≤ E.1 := by
    rintro x ⟨a, s, hs, rfl⟩
    have hs_unit : IsUnit (⟨s.1, hC0_le_E s.2⟩ : E.1) := IsLocalRing.notMem_maximalIdeal.mp hs
    have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero (Subtype.ext (show (⟨s.1, hC0_le_E s.2⟩ : E.1).1 = (0 : E.1).1 from h0) ▸ hs_unit)
    obtain ⟨w, hw⟩ := hs_unit
    have hwinv : (w⁻¹ : E.1ˣ).1.1 = s.1⁻¹ := by
      have h1 := congr_arg Subtype.val w.mul_inv
      have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
    rw [div_eq_mul_inv, ← hwinv]
    exact E.1.mul_mem (hC0_le_E a.2) (w⁻¹ : E.1ˣ).1.2
  exact
    { R0 := R0, hR0 := rfl, A0 := A0, hA0 := rfl, hA0_le_R0 := hA0_le_R0, hind := hind,
      m0 := m0, hm0_eq := rfl, hm0_max := hm0_max, Aloc := Aloc, hAloc := rfl,
      hAloc_smooth := hAloc_smooth, bd := bd, hFin_K0 := hFin_K0, hSep_K0 := hSep_K0,
      hR0_le_E := hR0_le_E, qE := qE, hqE_eq := rfl, hqE_max := hqE_max,
      O_QE := O_QE, hOQE := rfl, hAloc_le_OQE := hAloc_le_OQE, hOQE_le_E := hOQE_le_E,
      R_norm := R_norm, hRnorm_iff := hRnorm_iff, hAloc_le_Rnorm := hAloc_le_Rnorm,
      hR0_le_Rnorm := hR0_le_Rnorm, hRnorm_le_E := hRnorm_le_E,
      hRnorm_noeth := hRnorm_noeth, hRnorm_ic := hRnorm_ic,
      r := r, b := b, hb_span := hb_span, hb_linIndep := hb_linIndep, hb_spanK := hb_spanK,
      M1 := M1, hM1_eq := rfl, hM1_max := hM1_max, R1 := R1, hR1 := rfl,
      hOQE_le_R1 := hOQE_le_R1, hR1_le_E := hR1_le_E,
      C0 := C0, hC0_iff := fun _ => Iff.rfl, hV0_le_C0 := hV0_le_C0,
      hRnorm_le_C0 := hRnorm_le_C0, hC0_le_E := hC0_le_E,
      B0 := B0, hB0_iff := fun _ => Iff.rfl, hV0_le_B0 := hV0_le_B0,
      hC0_le_B0 := hC0_le_B0, hB0_le_E := hB0_le_E,
      hB0_ded := hB0_ded_V, hB0_fin_gen := hB0_fin_gen,
      wE := wE, hwE_eq := rfl, hwE_ne_bot := hwE_ne_bot, hwE_max := hwE_max,
      N1 := N1, hN1_eq := rfl, hN1_max := hN1_max,
      C01 := C01, hC01 := rfl, hC01_le_E := hC01_le_E }
namespace BlowupNormContext
variable {S : SmoothProjSurface C K} {E : S.toProjModel.PrimeDiv}
variable {S' : ProjModel C K} {H' : S.Div} {D : ContractedPtData S E S' H'}
lemma hR0_le_B0 (ctx : BlowupNormContext S E S' H' D) : ctx.R0 ≤ ctx.B0 :=
  le_trans ctx.hR0_le_Rnorm (le_trans ctx.hRnorm_le_C0 ctx.hC0_le_B0)
lemma u_mem_A0 (ctx : BlowupNormContext S E S' H' D) : D.u ∈ ctx.A0 :=
  ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v})
lemma v_mem_A0 (ctx : BlowupNormContext S E S' H' D) : D.v ∈ ctx.A0 :=
  ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))
lemma u_mem_Aloc (ctx : BlowupNormContext S E S' H' D) : D.u ∈ ctx.Aloc := by
  have : ctx.m0.IsPrime := ctx.hm0_max.isPrime
  rw [ctx.hAloc]; exact le_locSubalgebra ctx.A0 ctx.m0 ctx.u_mem_A0
lemma v_mem_Aloc (ctx : BlowupNormContext S E S' H' D) : D.v ∈ ctx.Aloc := by
  have : ctx.m0.IsPrime := ctx.hm0_max.isPrime
  rw [ctx.hAloc]; exact le_locSubalgebra ctx.A0 ctx.m0 ctx.v_mem_A0
lemma u_mem_Rnorm (ctx : BlowupNormContext S E S' H' D) : D.u ∈ ctx.R_norm :=
  ctx.hAloc_le_Rnorm ctx.u_mem_Aloc
lemma v_mem_Rnorm (ctx : BlowupNormContext S E S' H' D) : D.v ∈ ctx.R_norm :=
  ctx.hAloc_le_Rnorm ctx.v_mem_Aloc
lemma u_mem_R1 (ctx : BlowupNormContext S E S' H' D) : D.u ∈ ctx.R1 :=
  ctx.hOQE_le_R1 (ctx.hAloc_le_OQE ctx.u_mem_Aloc)
lemma v_mem_R1 (ctx : BlowupNormContext S E S' H' D) : D.v ∈ ctx.R1 :=
  ctx.hOQE_le_R1 (ctx.hAloc_le_OQE ctx.v_mem_Aloc)
lemma hR1_isLocalRing (ctx : BlowupNormContext S E S' H' D) : IsLocalRing ctx.R1 := by
  have : ctx.M1.IsPrime := ctx.hM1_max.isPrime
  rw [ctx.hR1]; exact locSubalgebra_isLocalRing ctx.R_norm ctx.M1
lemma hB0_isFrac (ctx : BlowupNormContext S E S' H' D) : IsFractionRing ctx.B0 K := by
  refine ⟨fun ⟨s, hs⟩ => isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hs)),
    fun x => ?_, fun {a b} hab => ⟨1, by simpa using Subtype.ext hab⟩⟩
  have hfrac_R0 : IsFractionRing ctx.R0 K := ctx.hR0 ▸ S'.affineChart_isFractionRing 0
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors ctx.R0) x
  refine ⟨⟨⟨a.1, ctx.hR0_le_B0 a.2⟩,
    ⟨⟨s.1.1, ctx.hR0_le_B0 s.1.2⟩, mem_nonZeroDivisors_of_ne_zero
      (fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext (show s.1.1 = 0 from Subtype.ext_iff.mp h0)))⟩⟩, has⟩
theorem unique_B0_ext_eq_E (ctx : BlowupNormContext S E S' H' D)
    (w : Ideal ctx.B0) [hw_prime : w.IsPrime] (hw_ne_bot : w ≠ ⊥)
    (hqE_le : ctx.qE ≤ w.comap (Subalgebra.inclusion ctx.hR0_le_B0).toRingHom) :
    w = ctx.wE := by
  have : IsDedekindDomain ctx.B0 := ctx.hB0_ded
  let W : Subalgebra C K := locSubalgebra ctx.B0 w
  have hB0_le_W : ctx.B0 ≤ W := le_locSubalgebra ctx.B0 w
  let : Algebra ctx.B0 W := (Subalgebra.inclusion hB0_le_W).toRingHom.toAlgebra
  have : IsLocalization.AtPrime W w := locSubalgebra_isLocalization ctx.B0 w
  have : IsLocalRing W := locSubalgebra_isLocalRing ctx.B0 w
  have : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ctx.B0 hw_ne_bot W
  have : IsFractionRing ctx.B0 K := ctx.hB0_isFrac
  have : IsFractionRing W K := by
    refine ⟨fun ⟨s, hs⟩ => isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hs)),
      fun x => ?_, fun {a b} hab => ⟨1, by simpa using Subtype.ext hab⟩⟩
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors ctx.B0) x
    refine ⟨⟨⟨a.1, hB0_le_W a.2⟩,
      ⟨⟨s.1.1, hB0_le_W s.1.2⟩, mem_nonZeroDivisors_of_ne_zero
        (fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext (show s.1.1 = 0 from Subtype.ext_iff.mp h0)))⟩⟩, has⟩
  have hV0_le_W : ctx.bd.V0 ≤ W := le_trans ctx.hV0_le_B0 hB0_le_W
  have hKt_le_W : ctx.bd.Kt.toSubalgebra ≤ W := le_trans ctx.bd.hKt_le_V0 hV0_le_W
  have hR0_le_W : ctx.R0 ≤ W := le_trans ctx.hR0_le_B0 hB0_le_W

  have hratio_mW : ∀ α : Fin (S'.numCoords + 1), α ≠ 0 →
      (⟨S'.coords α / S'.coords 0, hR0_le_W (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩ : W) ∈ maximalIdeal W := by
    intro α hα0
    have hpos : 0 < S.ordVal E (S'.coords α / S'.coords 0) := by
      rw [SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero α) (S'.coords_ne_zero 0), D.h0_ordE]
      have := D.h_i_ordE α hα0; omega
    have hmem_qE : (⟨S'.coords α / S'.coords 0, ctx.hR0 ▸ S'.ratio_mem_affineChart α 0⟩ : ctx.R0) ∈ ctx.qE :=
      ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 (div_ne_zero (S'.coords_ne_zero α) (S'.coords_ne_zero 0))).mp hpos).2
    have hmem_w : (⟨S'.coords α / S'.coords 0, ctx.hR0_le_B0 (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩ : ctx.B0) ∈ w :=
      hqE_le hmem_qE
    have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := W) w
    rw [← hmap]
    exact Ideal.mem_map_of_mem (algebraMap ctx.B0 W) hmem_w

  have hno_off_E : ∀ P : S.toProjModel.ClosedPt, ¬ P.onDiv E → ¬ (P.1 ≤ W) := by
    intro P hnotE hPW
    obtain ⟨α, hα0, huα⟩ := D.h_bpf_off_E P hnotE
    obtain ⟨uα, huα_eq⟩ := huα
    have hsα_ne0 : S'.coords α / localDivEq S P H' ≠ 0 :=
      div_ne_zero (S'.coords_ne_zero α) (localDivEq_ne_zero S P H')
    have huα_inv : (uα⁻¹ : P.1ˣ).1.1 = (S'.coords α / localDivEq S P H')⁻¹ := by
      have h1 := congr_arg Subtype.val uα.mul_inv
      have h2 : uα.1.1 = S'.coords α / localDivEq S P H' := congr_arg Subtype.val huα_eq
      apply mul_left_cancel₀ hsα_ne0; rw [mul_inv_cancel₀ hsα_ne0, ← h2]; exact h1
    have hinv_memP : S'.coords 0 / S'.coords α ∈ P.1 := by
      have heq : S'.coords 0 / S'.coords α = (S'.coords 0 / localDivEq S P H') * (uα⁻¹ : P.1ˣ).1.1 := by
        rw [huα_inv]; field_simp [localDivEq_ne_zero S P H', S'.coords_ne_zero α]
      rw [heq]
      exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem 0)) (uα⁻¹ : P.1ˣ).1.2
    have h1_mW : (1 : W) ∈ maximalIdeal W := by
      have hprod : (1 : W) =
          ⟨S'.coords α / S'.coords 0, hR0_le_W (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩ *
          ⟨S'.coords 0 / S'.coords α, hPW hinv_memP⟩ := Subtype.ext (by
        change (1 : K) = (S'.coords α / S'.coords 0) * (S'.coords 0 / S'.coords α)
        field_simp [S'.coords_ne_zero α, S'.coords_ne_zero 0])
      rw [hprod]
      exact (maximalIdeal W).mul_mem_right _ (hratio_mW α hα0)
    exact (maximalIdeal.isMaximal W).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mW isUnit_one)

  have hW_eq_E : W = E.1 := by
    rcases S.toProjModel.exists_unique_center_of_dvr W with ⟨P, hdomP⟩ | ⟨D', hdomD⟩
    · by_cases hPE : P.onDiv E
      · by_cases hPu : P = D.P_u
        · subst hPu
          obtain ⟨htInv_mem, hlen1⟩ := D.tInv_mem_Pu_and_len_one
          have htInv_mPu : (⟨D.t⁻¹, htInv_mem⟩ : D.P_u.1) ∈ maximalIdeal D.P_u.1 := by
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
            intro hu
            rw [LocalSurface2D7000.localInterLength_unit_left D.P_u.1 hu] at hlen1
            omega
          have htInv_mW : (⟨D.t⁻¹, hdomP.1 htInv_mem⟩ : W) ∈ maximalIdeal W :=
            hdomP.2 ⟨D.t⁻¹, htInv_mem⟩ htInv_mPu
          have ht_W : D.t ∈ W := hKt_le_W (ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl)
          have h1_mW : (1 : W) ∈ maximalIdeal W := by
            have hprod : (1 : W) = ⟨D.t⁻¹, hdomP.1 htInv_mem⟩ * ⟨D.t, ht_W⟩ :=
              Subtype.ext (inv_mul_cancel₀ (div_ne_zero D.v_ne_zero D.u_ne_zero)).symm
            rw [hprod]; exact (maximalIdeal W).mul_mem_right _ htInv_mW
          exact absurd (Ideal.eq_top_of_isUnit_mem _ h1_mW isUnit_one) (maximalIdeal.isMaximal W).ne_top
        · have htP : D.t ∈ P.1 := D.t_mem_closedPt hPE hPu
          let c : C := P.ev ⟨D.t, htP⟩
          have hsub_mP : (⟨D.t, htP⟩ : P.1) - algebraMap C P.1 c ∈ maximalIdeal P.1 :=
            P.sub_ev_mem_maximalIdeal ⟨D.t, htP⟩
          have hsub_mW : (⟨D.t - algebraMap C K c, hdomP.1 ((⟨D.t, htP⟩ : P.1) - algebraMap C P.1 c).2⟩ : W) ∈
              maximalIdeal W :=
            hdomP.2 _ hsub_mP
          have hsub_ne0 : D.t - algebraMap C K c ≠ 0 := fun h0 => D.residueField_E_eq_Kt.1 ⟨c, by
            have h1 : (⟨D.t, D.t_mem_E⟩ : E.1) = algebraMap C E.1 c := Subtype.ext (sub_eq_zero.mp h0)
            change algebraMap C _ c = IsLocalRing.residue E.1 ⟨D.t, D.t_mem_E⟩
            rw [h1]; rfl⟩
          have hinv_W : (D.t - algebraMap C K c)⁻¹ ∈ W :=
            hKt_le_W (ctx.bd.Kt.inv_mem (ctx.bd.Kt.sub_mem
              (ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl) (ctx.bd.Kt.algebraMap_mem c)))
          have h1_mW : (1 : W) ∈ maximalIdeal W := by
            have hprod : (1 : W) =
                ⟨D.t - algebraMap C K c, hdomP.1 ((⟨D.t, htP⟩ : P.1) - algebraMap C P.1 c).2⟩ *
                ⟨(D.t - algebraMap C K c)⁻¹, hinv_W⟩ := Subtype.ext (mul_inv_cancel₀ hsub_ne0).symm
            rw [hprod]; exact (maximalIdeal W).mul_mem_right _ hsub_mW
          exact absurd (Ideal.eq_top_of_isUnit_mem _ h1_mW isUnit_one) (maximalIdeal.isMaximal W).ne_top
      · exact absurd hdomP.1 (hno_off_E P hPE)
    · have hW_eq_D' : W = D'.1 := (eq_of_dvr_le_dvr_local hdomD).symm
      by_cases hDE : D' = E
      · exact hW_eq_D'.trans (congr_arg Subtype.val hDE)
      · obtain ⟨P, hPD', hnotE⟩ := exists_closedPt_onDiv_not_onDiv S hDE
        exact absurd (hW_eq_D' ▸ hPD') (hno_off_E P hnotE)

  ext x
  have h1 : x ∈ w ↔ (⟨x.1, hB0_le_W x.2⟩ : W) ∈ maximalIdeal W := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hxw hu
      obtain ⟨uW, huW⟩ := hu
      obtain ⟨a, s, hs_not, hinv_eq⟩ := (uW⁻¹ : Wˣ).1.2
      have hmul : uW.1.1 * (uW⁻¹ : Wˣ).1.1 = 1 := congr_arg Subtype.val uW.mul_inv
      have hv : uW.1.1 = x.1 := congr_arg Subtype.val huW
      have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by rw [show s = 0 from Subtype.ext h0]; exact w.zero_mem)
      have hs_eq : s = x * a := Subtype.ext (by
        change s.1 = x.1 * a.1
        rw [hv, hinv_eq] at hmul
        have := congr_arg (· * s.1) hmul
        field_simp [hs0] at this; linear_combination -this)
      exact hs_not (hs_eq ▸ w.mul_mem_right a hxw)
    · intro hnu
      by_contra hx_not
      apply hnu
      have hx0 : x.1 ≠ 0 := fun h0 => hx_not (by rw [show x = 0 from Subtype.ext h0]; exact w.zero_mem)
      exact isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, ⟨1, x, hx_not, by simp [one_div]⟩⟩,
        Subtype.ext (mul_inv_cancel₀ hx0)⟩
  rw [h1, ctx.hwE_eq]
  change (⟨x.1, hB0_le_W x.2⟩ : W) ∈ maximalIdeal W ↔ (⟨x.1, ctx.hB0_le_E x.2⟩ : E.1) ∈ maximalIdeal E.1
  constructor <;> intro hm
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm ⊢
    intro hu; apply hm
    obtain ⟨uE, huE⟩ := hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨(uE⁻¹ : E.1ˣ).1.1, hW_eq_E.symm ▸ (uE⁻¹ : E.1ˣ).1.2⟩, Subtype.ext ?_⟩
    have hmul : uE.1.1 * (uE⁻¹ : E.1ˣ).1.1 = 1 := congr_arg Subtype.val uE.mul_inv
    have hv : uE.1.1 = x.1 := congr_arg Subtype.val huE
    change x.1 * (uE⁻¹ : E.1ˣ).1.1 = 1
    rw [← hv]; exact hmul
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm ⊢
    intro hu; apply hm
    obtain ⟨uW, huW⟩ := hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨(uW⁻¹ : Wˣ).1.1, hW_eq_E ▸ (uW⁻¹ : Wˣ).1.2⟩, Subtype.ext ?_⟩
    have hmul : uW.1.1 * (uW⁻¹ : Wˣ).1.1 = 1 := congr_arg Subtype.val uW.mul_inv
    have hv : uW.1.1 = x.1 := congr_arg Subtype.val huW
    change x.1 * (uW⁻¹ : Wˣ).1.1 = 1
    rw [← hv]; exact hmul
theorem C01_eq_E (ctx : BlowupNormContext S E S' H' D) : ctx.C01 = E.1 := by
  have : IsDedekindDomain ctx.B0 := ctx.hB0_ded
  have : ctx.wE.IsPrime := ctx.hwE_max.isPrime
  have : ctx.N1.IsPrime := ctx.hN1_max.isPrime
  have : IsFractionRing ctx.B0 K := ctx.hB0_isFrac

  have hE_eq_locB0 : E.1 = locSubalgebra ctx.B0 ctx.wE := by
    let W0 : Subalgebra C K := locSubalgebra ctx.B0 ctx.wE
    have hB0_le_W0 : ctx.B0 ≤ W0 := le_locSubalgebra ctx.B0 ctx.wE
    let : Algebra ctx.B0 W0 := (Subalgebra.inclusion hB0_le_W0).toRingHom.toAlgebra
    have : IsLocalization.AtPrime W0 ctx.wE := locSubalgebra_isLocalization ctx.B0 ctx.wE
    have : IsLocalRing W0 := locSubalgebra_isLocalRing ctx.B0 ctx.wE
    have : IsDiscreteValuationRing W0 :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ctx.B0 ctx.hwE_ne_bot W0
    have : IsFractionRing W0 K := by
      refine ⟨fun ⟨s, hs⟩ => isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hs)),
        fun x => ?_, fun {a b} hab => ⟨1, by simpa using Subtype.ext hab⟩⟩
      obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors ctx.B0) x
      refine ⟨⟨⟨a.1, hB0_le_W0 a.2⟩,
        ⟨⟨s.1.1, hB0_le_W0 s.1.2⟩, mem_nonZeroDivisors_of_ne_zero
          (fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext (show s.1.1 = 0 from Subtype.ext_iff.mp h0)))⟩⟩, has⟩
    have hW0_le_E : W0 ≤ E.1 := by
      rintro x ⟨a, s, hs, rfl⟩
      have hs_notmE : (⟨s.1, ctx.hB0_le_E s.2⟩ : E.1) ∉ maximalIdeal E.1 := by
        intro hm; exact hs (by rw [ctx.hwE_eq]; exact hm)
      have hs_unit : IsUnit (⟨s.1, ctx.hB0_le_E s.2⟩ : E.1) :=
        IsLocalRing.notMem_maximalIdeal.mp hs_notmE
      have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero (Subtype.ext (show (⟨s.1, ctx.hB0_le_E s.2⟩ : E.1).1 = (0 : E.1).1 from h0) ▸ hs_unit)
      obtain ⟨w, hw⟩ := hs_unit
      have hwinv : (w⁻¹ : E.1ˣ).1.1 = s.1⁻¹ := by
        have h1 := congr_arg Subtype.val w.mul_inv
        have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
        apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
      rw [div_eq_mul_inv, ← hwinv]
      exact E.1.mul_mem (ctx.hB0_le_E a.2) (w⁻¹ : E.1ˣ).1.2
    have hdom : ProjModel.IsDominatedBy W0 E.1 := ⟨hW0_le_E, fun x hm0 => by
      obtain ⟨a, s, hs, hxs⟩ := x.2
      have ha_wE : a ∈ ctx.wE := by
        by_contra ha_not
        exact (IsLocalRing.mem_maximalIdeal x).mp hm0 (isUnit_iff_exists_inv.mpr
          ⟨⟨s.1 / a.1, ⟨s, a, ha_not, rfl⟩⟩, Subtype.ext (by
            have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by rw [show a = 0 from Subtype.ext h0]; exact ctx.wE.zero_mem)
            have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact ctx.wE.zero_mem)
            change x.1 * (s.1 / a.1) = 1; rw [hxs]; field_simp [ha0, hs0])⟩)
      have ha_mE : (⟨a.1, ctx.hB0_le_E a.2⟩ : E.1) ∈ maximalIdeal E.1 := by
        rw [ctx.hwE_eq] at ha_wE; exact ha_wE
      have hs_uE : IsUnit (⟨s.1, ctx.hB0_le_E s.2⟩ : E.1) :=
        IsLocalRing.notMem_maximalIdeal.mp fun hm => hs (by rw [ctx.hwE_eq]; exact hm)
      have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero (Subtype.ext (show (⟨s.1, ctx.hB0_le_E s.2⟩ : E.1).1 = (0 : E.1).1 from h0) ▸ hs_uE)
      obtain ⟨w, hw⟩ := hs_uE
      have hwinv : (w⁻¹ : E.1ˣ).1.1 = s.1⁻¹ := by
        have h1 := congr_arg Subtype.val w.mul_inv
        have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
        apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
      have hprod : (⟨x.1, hW0_le_E x.2⟩ : E.1) = ⟨a.1, ctx.hB0_le_E a.2⟩ * (w⁻¹ : E.1ˣ).1 :=
        Subtype.ext (by change x.1 = a.1 * (w⁻¹ : E.1ˣ).1.1; rw [hxs, hwinv, div_eq_mul_inv])
      rw [hprod]; exact (maximalIdeal E.1).mul_mem_right _ ha_mE⟩
    exact (eq_of_dvr_le_dvr_local hdom).symm

  let B01 : Subalgebra C K :=
    { carrier := {x : K | ∃ (a : ctx.B0) (s : ctx.C0), s ∉ ctx.N1 ∧ x = a.1 / s.1}
      zero_mem' := ⟨0, 1, fun h1 => ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by simp⟩
      one_mem' := ⟨1, 1, fun h1 => ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by simp⟩
      add_mem' := by
        rintro _ _ ⟨a1, s1, hs1, rfl⟩ ⟨a2, s2, hs2, rfl⟩
        have hs10 : s1.1 ≠ 0 := fun h0 => hs1 (by rw [show s1 = 0 from Subtype.ext h0]; exact ctx.N1.zero_mem)
        have hs20 : s2.1 ≠ 0 := fun h0 => hs2 (by rw [show s2 = 0 from Subtype.ext h0]; exact ctx.N1.zero_mem)
        refine ⟨a1 * ⟨s2.1, ctx.hC0_le_B0 s2.2⟩ + a2 * ⟨s1.1, ctx.hC0_le_B0 s1.2⟩,
          s1 * s2, ctx.hN1_max.isPrime.mul_notMem hs1 hs2, ?_⟩
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul]; field_simp [hs10, hs20]
      mul_mem' := by
        rintro _ _ ⟨a1, s1, hs1, rfl⟩ ⟨a2, s2, hs2, rfl⟩
        exact ⟨a1 * a2, s1 * s2, ctx.hN1_max.isPrime.mul_notMem hs1 hs2, by simp only [Subalgebra.coe_mul]; ring⟩
      algebraMap_mem' := fun c => ⟨algebraMap C ctx.B0 c, 1,
        fun h1 => ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by simp⟩ }
  have hB0_le_B01 : ctx.B0 ≤ B01 := fun a ha =>
    ⟨⟨a, ha⟩, 1, fun h1 => ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by simp⟩
  have hB01_eq_E : ∀ z : E.1, z.1 ∈ B01 := by
    intro z
    have hz : z.1 ∈ locSubalgebra ctx.B0 ctx.wE := hE_eq_locB0 ▸ z.2
    obtain ⟨a, b, hb_not, hzab⟩ := hz
    have hb_unit : IsUnit (⟨b.1, hB0_le_B01 b.2⟩ : B01) := by
      by_contra hnu
      have hspan_ne_top : Ideal.span ({(⟨b.1, hB0_le_B01 b.2⟩ : B01)} : Set B01) ≠ ⊤ := fun htop =>
        hnu (Ideal.span_singleton_eq_top.mp htop)
      obtain ⟨W_max, hW_max, hle_W⟩ := Ideal.exists_le_maximal _ hspan_ne_top
      have hb_W : (⟨b.1, hB0_le_B01 b.2⟩ : B01) ∈ W_max := hle_W (Ideal.subset_span rfl)
      let w : Ideal ctx.B0 := W_max.comap (Subalgebra.inclusion hB0_le_B01).toRingHom
      have hw_prime : w.IsPrime := Ideal.IsPrime.comap _
      have hw_ne_bot : w ≠ ⊥ := fun hbot => by
        have hb_w : b ∈ w := hb_W
        rw [hbot, Ideal.mem_bot] at hb_w
        exact hb_not (hb_w ▸ ctx.wE.zero_mem)
      have : w.IsMaximal := hw_prime.isMaximal hw_ne_bot
      have hf_int : (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom.IsIntegral := fun x => by
        obtain ⟨p, hp_mon, hp_ev⟩ := (ctx.hB0_iff x.1).mp x.2
        refine ⟨p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom, hp_mon.map _, Subtype.ext ?_⟩
        change (Subalgebra.val ctx.B0).toRingHom
          (Polynomial.eval₂ (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom x
            (p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom)) = 0
        rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]; exact hp_ev
      let pC0 : Ideal ctx.C0 := w.comap (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom
      have hpC0_max : pC0.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hf_int w
      have hpC0_le_N1 : pC0 ≤ ctx.N1 := by
        intro s hs_pC0
        by_contra hs_notN1
        have hs_unit_B01 : IsUnit (⟨s.1, hB0_le_B01 (ctx.hC0_le_B0 s.2)⟩ : B01) :=
          isUnit_iff_exists_inv.mpr ⟨⟨s.1⁻¹, ⟨1, s, hs_notN1, by simp [one_div]⟩⟩, Subtype.ext (by
            have hs0 : s.1 ≠ 0 := fun h0 => hs_notN1 (by rw [show s = 0 from Subtype.ext h0]; exact ctx.N1.zero_mem)
            exact mul_inv_cancel₀ hs0)⟩
        exact hW_max.ne_top (Ideal.eq_top_of_isUnit_mem W_max hs_pC0 hs_unit_B01)
      have hpC0_eq_N1 : pC0 = ctx.N1 := hpC0_max.eq_of_le ctx.hN1_max.ne_top hpC0_le_N1
      have hqE_le_w : ctx.qE ≤ w.comap (Subalgebra.inclusion ctx.hR0_le_B0).toRingHom := by
        intro y hy
        have hy_mE : (⟨y.1, ctx.hR0_le_E y.2⟩ : E.1) ∈ maximalIdeal E.1 := by
          rw [ctx.hqE_eq] at hy; exact hy
        have hy_N1 : (⟨y.1, ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm y.2)⟩ : ctx.C0) ∈ ctx.N1 := by
          rw [ctx.hN1_eq]; exact hy_mE
        have hy_pC0 : (⟨y.1, ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm y.2)⟩ : ctx.C0) ∈ pC0 :=
          hpC0_eq_N1.symm ▸ hy_N1
        exact hy_pC0
      have hw_eq := ctx.unique_B0_ext_eq_E w hw_ne_bot hqE_le_w
      exact hb_not (hw_eq ▸ hb_W)
    have hb0 : b.1 ≠ 0 := fun h0 => not_isUnit_zero (Subtype.ext (show (⟨b.1, hB0_le_B01 b.2⟩ : B01).1 = (0 : B01).1 from h0) ▸ hb_unit)
    obtain ⟨uB, huB⟩ := hb_unit
    have huB_inv : (uB⁻¹ : B01ˣ).1.1 = b.1⁻¹ := by
      have h1 := congr_arg Subtype.val uB.mul_inv
      have h2 : uB.1.1 = b.1 := congr_arg Subtype.val huB
      apply mul_left_cancel₀ hb0; rw [mul_inv_cancel₀ hb0, ← h2]; exact h1
    rw [hzab, div_eq_mul_inv, ← huB_inv]
    exact B01.mul_mem (hB0_le_B01 a.2) (uB⁻¹ : B01ˣ).1.2

  have hex_k : ∃ k : ℕ, ∀ x : E.1, D.u ^ k * x.1 ∈ ctx.C01 := by
    obtain ⟨S_gen, hS_gen⟩ := ctx.hB0_fin_gen

    have hclear_K0 : ∀ y : ctx.bd.K0, ∃ m : ℕ, D.u ^ m * y.1 ∈ ctx.bd.V0 := by
      intro y
      by_cases hy0 : y.1 = 0
      · exact ⟨0, by rw [hy0, mul_zero]; exact ctx.bd.V0.zero_mem⟩
      · have : IsDiscreteValuationRing ctx.bd.V0 := ctx.bd.hDVR

        obtain ⟨p, q, hq0, hy⟩ := ctx.bd.hfrac y
        have hu_V0_ne0 : (⟨D.u, ctx.bd.hu_mem⟩ : ctx.bd.V0) ≠ 0 :=
          fun h0 => D.u_ne_zero (congr_arg Subtype.val h0)
        have hu_irr : Irreducible (⟨D.u, ctx.bd.hu_mem⟩ : ctx.bd.V0) :=
          (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ctx.bd.hmax_eq
        obtain ⟨m, uq, hq_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq0 hu_irr
        refine ⟨m, ?_⟩
        have hq_val : q.1 = (uq : ctx.bd.V0).1 * D.u ^ m := by
          have := congr_arg Subtype.val hq_eq
          simpa [Subalgebra.coe_mul, Subalgebra.coe_pow] using this
        have hmul : D.u ^ m * y.1 = p.1 * (uq⁻¹ : ctx.bd.V0ˣ).1.1 := by
          have huq0 : (uq : ctx.bd.V0).1 ≠ 0 := Subtype.coe_ne_coe.mpr uq.ne_zero
          have hinv : (uq⁻¹ : ctx.bd.V0ˣ).1.1 = ((uq : ctx.bd.V0).1)⁻¹ := by
            have h1 := congr_arg Subtype.val uq.mul_inv
            apply mul_left_cancel₀ huq0; rw [mul_inv_cancel₀ huq0]; exact h1
          rw [hy, hq_val, hinv]; field_simp [pow_ne_zero m D.u_ne_zero, huq0]
        rw [hmul]
        exact ctx.bd.V0.mul_mem p.2 (uq⁻¹ : ctx.bd.V0ˣ).1.2
    have hclear_gen : ∀ g : S_gen, ∃ m : ℕ, D.u ^ m * g.1.1 ∈ ctx.C0 := by
      intro g
      obtain ⟨c, hc⟩ := ctx.hb_spanK g.1.1
      choose mi hmi using fun i => hclear_K0 (c i)
      let m := Finset.univ.sup mi
      refine ⟨m, (ctx.hC0_iff _).mpr ⟨fun i =>
        ⟨D.u ^ (m - mi i), ctx.bd.V0.pow_mem ctx.bd.hu_mem _⟩ * ⟨D.u ^ mi i * (c i).1, hmi i⟩, ?_⟩⟩
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : mi i ≤ m := Finset.le_sup (f := mi) (Finset.mem_univ i)
      simp only [Subalgebra.coe_mul]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    choose mg hmg using hclear_gen
    let k := Finset.univ.sup mg
    have hB0_clear : ∀ a : ctx.B0, D.u ^ k * a.1 ∈ ctx.C0 := by
      intro a
      obtain ⟨c, hc⟩ := hS_gen a
      rw [hc, Finset.mul_sum]
      refine ctx.C0.sum_mem fun g _ => ?_
      have hle : mg g ≤ k := Finset.le_sup (f := mg) (Finset.mem_univ g)
      have h1 : D.u ^ k * ((c g).1 * g.1.1) = (c g).1 * (D.u ^ (k - mg g) * (D.u ^ mg g * g.1.1)) := by
        rw [← mul_assoc (D.u ^ (k - mg g)), ← pow_add, Nat.sub_add_cancel hle]; ring
      rw [h1]
      exact ctx.C0.mul_mem (ctx.hV0_le_C0 (c g).2)
        (ctx.C0.mul_mem (ctx.C0.pow_mem (ctx.hV0_le_C0 ctx.bd.hu_mem) _) (hmg g))
    refine ⟨k, fun x => ?_⟩
    obtain ⟨a, s, hs, hxs⟩ := hB01_eq_E x
    rw [ctx.hC01]
    refine ⟨⟨D.u ^ k * a.1, hB0_clear a⟩, s, hs, ?_⟩
    rw [hxs, mul_div_assoc]

  obtain ⟨k, hk⟩ := hex_k
  have hdesc : ∀ j : ℕ, (∀ x : E.1, D.u ^ j * x.1 ∈ ctx.C01) →
      ∀ x : E.1, x.1 ∈ ctx.C01 := by
    intro j
    induction j with
    | zero => intro h0 x; simpa using h0 x
    | succ j ih =>
      intro hsucc
      apply ih
      intro x
      obtain ⟨c, hcE, hsub⟩ := D.residueField_E_eq_Kt.2 x
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hsub
      have hx_eq : x.1 = c.1 + D.u * y.1 := by
        have hval := congr_arg Subtype.val hy
        change x.1 - c.1 = D.u * y.1 at hval
        linear_combination hval
      have hmul : D.u ^ j * x.1 = D.u ^ j * c.1 + D.u ^ (j + 1) * y.1 := by
        rw [hx_eq, mul_add, pow_succ]; ring
      rw [hmul]
      have hu_C01 : D.u ∈ ctx.C01 := ctx.hC01 ▸ le_locSubalgebra ctx.C0 ctx.N1 (ctx.hV0_le_C0 ctx.bd.hu_mem)
      have hc_C01 : c.1 ∈ ctx.C01 :=
        ctx.hC01 ▸ le_locSubalgebra ctx.C0 ctx.N1 (ctx.hV0_le_C0 (ctx.bd.hKt_le_V0 (ctx.bd.hKt.symm ▸ c.2)))
      exact ctx.C01.add_mem (ctx.C01.mul_mem (ctx.C01.pow_mem hu_C01 j) hc_C01) (hsucc y)
  exact le_antisymm ctx.hC01_le_E (fun x hx => hdesc k hk ⟨x, hx⟩)
theorem res_mod_max_eq_C (ctx : BlowupNormContext S E S' H' D)
    (M : Ideal ctx.R_norm) [hM_max : M.IsMaximal]
    (huM : (⟨D.u, ctx.u_mem_Rnorm⟩ : ctx.R_norm) ∈ M)
    (hvM : (⟨D.v, ctx.v_mem_Rnorm⟩ : ctx.R_norm) ∈ M) :
    ∀ z : ctx.R_norm, ∃ c : C, z - algebraMap C ctx.R_norm c ∈ M := by
  have : ctx.m0.IsPrime := ctx.hm0_max.isPrime
  have hlocA : IsLocalRing ctx.Aloc := by rw [ctx.hAloc]; exact locSubalgebra_isLocalRing ctx.A0 ctx.m0
  have : Field (ctx.R_norm ⧸ M) := Ideal.Quotient.field M

  have hAloc_ev : ∀ r : ctx.Aloc, ∃ c : C, r - algebraMap C ctx.Aloc c ∈ maximalIdeal ctx.Aloc := by
    obtain ⟨hm0', _, _, hev', _⟩ := isSmoothLocal2D_locSubalgebra_uv ctx.hind
    have : (Ideal.span ({(⟨D.u, Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩ : Algebra.adjoin C ({D.u, D.v} : Set K)),
      ⟨D.v, Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩} : Set (Algebra.adjoin C ({D.u, D.v} : Set K)))).IsPrime := hm0'.isPrime
    let Aloc' := locSubalgebra (Algebra.adjoin C ({D.u, D.v} : Set K))
      (Ideal.span ({⟨D.u, Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩,
        ⟨D.v, Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩} : Set (Algebra.adjoin C ({D.u, D.v} : Set K))))
    have hEq_Aloc : ctx.Aloc = Aloc' := by
      rw [ctx.hAloc]
      ext x
      constructor
      · rintro ⟨a, s, hs, rfl⟩
        refine ⟨⟨a.1, ctx.hA0 ▸ a.2⟩, ⟨s.1, ctx.hA0 ▸ s.2⟩, fun hm => hs ?_, rfl⟩
        rw [Ideal.mem_span_pair] at hm
        rw [ctx.hm0_eq, Ideal.mem_span_pair]
        obtain ⟨p, q, hpq⟩ := hm
        have hval : p.1 * D.u + q.1 * D.v = s.1 := congr_arg Subtype.val hpq
        exact ⟨⟨p.1, ctx.hA0.symm ▸ p.2⟩, ⟨q.1, ctx.hA0.symm ▸ q.2⟩, Subtype.ext hval⟩
      · rintro ⟨a, s, hs, rfl⟩
        refine ⟨⟨a.1, ctx.hA0.symm ▸ a.2⟩, ⟨s.1, ctx.hA0.symm ▸ s.2⟩, fun hm => hs ?_, rfl⟩
        rw [ctx.hm0_eq, Ideal.mem_span_pair] at hm
        rw [Ideal.mem_span_pair]
        obtain ⟨p, q, hpq⟩ := hm
        have hval := congr_arg Subtype.val hpq
        exact ⟨⟨p.1, ctx.hA0 ▸ p.2⟩, ⟨q.1, ctx.hA0 ▸ q.2⟩, Subtype.ext hval⟩
    intro r
    let eA : ctx.Aloc ≃ₐ[C] Aloc' := Subalgebra.equivOfEq _ _ hEq_Aloc
    obtain ⟨c, hc⟩ := hev' (eA r)
    refine ⟨c, ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hc ⊢
    intro hu
    apply hc
    have hmap : eA (r - algebraMap C ctx.Aloc c) = eA r - algebraMap C Aloc' c := by
      rw [map_sub, AlgEquiv.commutes]
    rw [← hmap]; exact hu.map eA.toRingHom

  have hm0_le_M : ∀ a : ctx.A0, a ∈ ctx.m0 →
      (⟨a.1, ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 a.2)⟩ : ctx.R_norm) ∈ M := by
    intro a ha
    rw [ctx.hm0_eq, Ideal.mem_span_pair] at ha
    obtain ⟨p0, q0, hpq0⟩ := ha
    have heq : (⟨a.1, ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 a.2)⟩ : ctx.R_norm) =
        ⟨p0.1, ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 p0.2)⟩ * ⟨D.u, ctx.u_mem_Rnorm⟩ +
        ⟨q0.1, ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 q0.2)⟩ * ⟨D.v, ctx.v_mem_Rnorm⟩ :=
      Subtype.ext (congr_arg Subtype.val hpq0).symm
    rw [heq]; exact M.add_mem (M.mul_mem_left _ huM) (M.mul_mem_left _ hvM)
  have hmAloc_le_M : ∀ r : ctx.Aloc, r ∈ maximalIdeal ctx.Aloc →
      (⟨r.1, ctx.hAloc_le_Rnorm r.2⟩ : ctx.R_norm) ∈ M := by
    intro r hr
    obtain ⟨ra, rs, hrs_not, hr_eq⟩ := show r.1 ∈ locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ r.2
    have hra_m0 : ra ∈ ctx.m0 := by
      by_contra hra_not
      exact (IsLocalRing.mem_maximalIdeal r).mp hr (isUnit_iff_exists_inv.mpr
        ⟨⟨rs.1 / ra.1, ctx.hAloc ▸ ⟨rs, ra, hra_not, rfl⟩⟩, Subtype.ext (by
          have hra0 : ra.1 ≠ 0 := fun h0 => hra_not (by rw [show ra = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
          have hrs0 : rs.1 ≠ 0 := fun h0 => hrs_not (by rw [show rs = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
          change r.1 * (rs.1 / ra.1) = 1; rw [hr_eq]; field_simp [hra0, hrs0])⟩)
    have hprod : (⟨r.1, ctx.hAloc_le_Rnorm r.2⟩ : ctx.R_norm) =
        ⟨ra.1, ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 ra.2)⟩ *
        ⟨rs.1⁻¹, ctx.hAloc_le_Rnorm (ctx.hAloc ▸ ⟨1, rs, hrs_not, by simp [one_div]⟩)⟩ := Subtype.ext (by
      change r.1 = ra.1 * rs.1⁻¹; rw [hr_eq, div_eq_mul_inv])
    rw [hprod]; exact M.mul_mem_right _ (hm0_le_M ra hra_m0)
  choose evC hevC using hAloc_ev
  intro z
  obtain ⟨p, hp_mon, hp_ev⟩ := (ctx.hRnorm_iff z.1).mp z.2
  let pC : C[X] := ∑ j ∈ p.support, Polynomial.monomial j (evC (p.coeff j))
  have hpC_ne0 : pC ≠ 0 := by
    intro h0
    have hlead : pC.coeff p.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
    have hlead_eq : pC.coeff p.natDegree = evC p.leadingCoeff := by
      dsimp only [pC]
      change (Polynomial.lcoeff C p.natDegree) (∑ j ∈ p.support, Polynomial.monomial j (evC (p.coeff j))) = _
      rw [map_sum]
      have h1 : ∀ j ∈ p.support, (Polynomial.lcoeff C p.natDegree) (Polynomial.monomial j (evC (p.coeff j))) =
          if j = p.natDegree then evC (p.coeff j) else 0 := fun j _ => by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' p.support p.natDegree,
        ite_eq_left (Polynomial.mem_support_iff.mpr (by rw [← Polynomial.leadingCoeff, hp_mon.leadingCoeff]; exact one_ne_zero))]
      rfl
    rw [hlead_eq, hp_mon.leadingCoeff] at hlead
    have hm := hevC (1 : ctx.Aloc)
    rw [hlead, map_zero, sub_zero] at hm
    exact (maximalIdeal.isMaximal ctx.Aloc).ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
  have hpC_ev : Polynomial.aeval (Ideal.Quotient.mk M z) pC = 0 := by
    have hsum_zero : ∑ j ∈ p.support, (⟨(p.coeff j).1, ctx.hAloc_le_Rnorm (p.coeff j).2⟩ : ctx.R_norm) * z ^ j = 0 := by
      apply Subtype.ext
      change (Subalgebra.val ctx.R_norm) (∑ j ∈ p.support, _) = 0
      rw [map_sum]
      have h1 : Polynomial.eval₂ (Subalgebra.val ctx.Aloc) z.1 p = 0 := hp_ev
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h1
      exact h1
    rw [← map_zero (Ideal.Quotient.mk M), ← hsum_zero, map_sum, map_sum (Ideal.Quotient.mk M)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1; symm
    change Ideal.Quotient.mk M _ = Ideal.Quotient.mk M (algebraMap C ctx.R_norm (evC (p.coeff j)))
    rw [Ideal.Quotient.eq]
    exact hmAloc_le_M _ (hevC (p.coeff j))
  have hint_z : IsIntegral C (Ideal.Quotient.mk M z) :=
    isAlgebraic_iff_isIntegral.mp ⟨pC, hpC_ne0, hpC_ev⟩
  have hdeg : (minpoly C (Ideal.Quotient.mk M z)).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint_z)
  have hndeg : (minpoly C (Ideal.Quotient.mk M z)).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hmon := minpoly.monic hint_z
  have hlin : minpoly C (Ideal.Quotient.mk M z) =
      Polynomial.X + Polynomial.C ((minpoly C (Ideal.Quotient.mk M z)).coeff 0) := by
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hndeg)
    have hlc : (minpoly C (Ideal.Quotient.mk M z)).coeff 1 = 1 := by
      rw [← hndeg]; exact hmon.leadingCoeff
    rw [hlc, map_one, one_mul] at h1
    exact h1
  refine ⟨-(minpoly C (Ideal.Quotient.mk M z)).coeff 0, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  have haev := minpoly.aeval C (Ideal.Quotient.mk M z)
  rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
  rw [map_sub, map_neg, map_neg, sub_neg_eq_add]
  exact haev
theorem coeff_mem_uv_of_eval_t_eq_zero (ctx : BlowupNormContext S E S' H' D)
    (H : Polynomial ctx.R_norm) (hH0 : ∑ j ∈ H.support, (H.coeff j).1 * D.t ^ j = 0) :
    let uR : ctx.R_norm := ⟨D.u, ctx.u_mem_Rnorm⟩
    let vR : ctx.R_norm := ⟨D.v, ctx.v_mem_Rnorm⟩
    ∀ k : ℕ, H.coeff k ∈ Ideal.span ({uR, vR} : Set ctx.R_norm) := by
  intro uR vR k
  by_cases hk_supp : k ∈ H.support
  swap
  · rw [Polynomial.notMem_support_iff.mp hk_supp]; exact Ideal.zero_mem _
  choose c hc using fun j : ℕ => ctx.hb_span (H.coeff j)
  let N := H.natDegree
  have ht_K0 : D.t ∈ ctx.bd.K0 :=
    ctx.bd.hV0_le_K0 (ctx.bd.hKt_le_V0 (ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl))
  have hsum_i : ∀ i : Fin ctx.r, ∑ j ∈ H.support, (c j i).1 * D.t ^ j = 0 := by
    have hcomb : ∑ i : Fin ctx.r,
        (⟨∑ j ∈ H.support, (c j i).1 * D.t ^ j,
          ctx.bd.K0.sum_mem fun j _ => ctx.bd.K0.mul_mem
            (ctx.bd.hV0_le_K0 (ctx.bd.hAloc_le (c j i).2))
            (pow_mem ht_K0 j)⟩ : ctx.bd.K0).1 * (ctx.b i).1 = 0 := by
      calc ∑ i : Fin ctx.r, (∑ j ∈ H.support, (c j i).1 * D.t ^ j) * (ctx.b i).1
          = ∑ i : Fin ctx.r, ∑ j ∈ H.support, ((c j i).1 * (ctx.b i).1) * D.t ^ j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j ∈ H.support, (∑ i : Fin ctx.r, (c j i).1 * (ctx.b i).1) * D.t ^ j := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
        _ = ∑ j ∈ H.support, (H.coeff j).1 * D.t ^ j :=
            Finset.sum_congr rfl fun j _ => by rw [← hc j]
        _ = 0 := hH0
    intro i
    exact congr_arg Subtype.val (ctx.hb_linIndep _ hcomb i)
  have hcki_mem : ∀ i : Fin ctx.r,
      ∃ (a b : ctx.Aloc), (c k i).1 = a.1 * D.u + b.1 * D.v := by
    intro i
    have : ctx.m0.IsPrime := ctx.hm0_max.isPrime
    choose num den hden_not hcj_eq using fun j : ℕ => show (c j i).1 ∈ locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ (c j i).2
    let q0 : ctx.A0 := ∏ j ∈ H.support, den j
    have hq0_not : q0 ∉ ctx.m0 := by
      have hprod : ∀ (T : Finset ℕ), (∀ j ∈ T, den j ∉ ctx.m0) → (∏ j ∈ T, den j) ∉ ctx.m0 := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp; exact fun h1 => ctx.hm0_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        | insert j T hjT ih =>
          rw [Finset.prod_insert hjT]
          exact ctx.hm0_max.isPrime.mul_notMem (hT j (Finset.mem_insert_self _ _))
            (ih fun j' hj' => hT j' (Finset.mem_insert_of_mem hj'))
      exact hprod H.support fun j _ => hden_not j
    let fA : ℕ → ctx.A0 := fun j => num j * ∏ j' ∈ H.support.erase j, den j'
    have hfA_eq : ∀ j ∈ H.support, q0.1 * (c j i).1 = (fA j).1 := fun j hj => by
      have hq_split : q0 = den j * ∏ j' ∈ H.support.erase j, den j' :=
        (Finset.mul_prod_erase H.support den hj).symm
      have hden0 : (den j).1 ≠ 0 := fun h0 => hden_not j (by rw [show den j = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
      rw [hq_split, hcj_eq j]; simp only [Subalgebra.coe_mul, fA]; field_simp [hden0]
    have hrange : (MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K)).range = ctx.A0 := by
      rw [ctx.hA0, MvPolynomial.aeval_range]; congr 1; ext y; simp [or_comm]
    let ePoly : MvPolynomial (Fin 2) C ≃ₐ[C] ctx.A0 :=
      (AlgEquiv.ofInjective (MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K))
        (algebraicIndependent_iff_injective_aeval.mp ctx.hind)).trans (Subalgebra.equivOfEq _ _ hrange)
    let F : ℕ → MvPolynomial (Fin 2) C := fun j => ePoly.symm (fA j)
    have hF_ev : ∀ j, MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K) (F j) = (fA j).1 := fun j =>
      congr_arg Subtype.val (ePoly.apply_symm_apply (fA j))
    let G : MvPolynomial (Fin 2) C :=
      ∑ j ∈ H.support, F j * (MvPolynomial.X (0 : Fin 2) ^ (N - j) * MvPolynomial.X (1 : Fin 2) ^ j)
    have hG_ev : MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K) G = 0 := by
      dsimp only [G]; rw [map_sum]
      calc ∑ j ∈ H.support, MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K)
              (F j * (MvPolynomial.X (0 : Fin 2) ^ (N - j) * MvPolynomial.X (1 : Fin 2) ^ j))
          = ∑ j ∈ H.support, (fA j).1 * (D.u ^ (N - j) * D.v ^ j) := by
            refine Finset.sum_congr rfl fun j _ => by simp [hF_ev j]
        _ = ∑ j ∈ H.support, q0.1 * D.u ^ N * ((c j i).1 * D.t ^ j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjle : j ≤ N := Polynomial.le_natDegree_of_mem_supp j hj
            rw [← hfA_eq j hj]; unfold ContractedPtData.t
            rw [div_pow]
            have hpow : D.u ^ N = D.u ^ (N - j) * D.u ^ j := by rw [← pow_add, Nat.sub_add_cancel hjle]
            rw [hpow]; field_simp [pow_ne_zero j D.u_ne_zero]
        _ = q0.1 * D.u ^ N * ∑ j ∈ H.support, (c j i).1 * D.t ^ j := (Finset.mul_sum ..).symm
        _ = 0 := by rw [hsum_i i, mul_zero]
    have hG0 : G = 0 := (algebraicIndependent_iff.mp ctx.hind) G hG_ev
    let degk : Fin 2 →₀ ℕ := Finsupp.single 0 (N - k) + Finsupp.single 1 k
    have hcoeff_degk : G.coeff degk = (F k).coeff 0 := by
      dsimp only [G]; rw [MvPolynomial.coeff_sum]
      have hterm : ∀ j ∈ H.support,
          (F j * (MvPolynomial.X (0 : Fin 2) ^ (N - j) * MvPolynomial.X (1 : Fin 2) ^ j)).coeff degk =
            if j = k then (F k).coeff 0 else 0 := by
        intro j hj
        have hmon : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) C) ^ (N - j) *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) C) ^ j =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (N - j) + Finsupp.single (1 : Fin 2) j) (1 : C) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, MvPolynomial.coeff_mul_monomial']
        split_ifs with hle hjk hjk'
        · subst hjk
          have hsub0 : degk - (Finsupp.single (0 : Fin 2) (N - j) + Finsupp.single (1 : Fin 2) j) = 0 := tsub_self _
          rw [hsub0, mul_one]
        · have h0 := hle 0; simp [degk] at h0
          have h1 := hle 1; simp [degk] at h1
          have hjle : j ≤ N := Polynomial.le_natDegree_of_mem_supp j hj
          have hkle : k ≤ N := Polynomial.le_natDegree_of_mem_supp k hk_supp
          exact absurd (by omega : j = k) hjk
        · subst hjk'; exact absurd le_rfl hle
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' H.support k, ite_eq_left hk_supp]
    have hFk_c0 : (F k).coeff 0 = 0 := by rw [← hcoeff_degk, hG0]; simp
    have hfAk_m0 : fA k ∈ ctx.m0 := by
      have hsumF : F k = ∑ d ∈ (F k).support, MvPolynomial.monomial d ((F k).coeff d) := MvPolynomial.as_sum (F k)
      have hfA_eq_sum : fA k = ePoly (F k) := (ePoly.apply_symm_apply (fA k)).symm
      rw [hfA_eq_sum, hsumF, map_sum]
      refine Ideal.sum_mem _ fun d hd => ?_
      have hd0 : d ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.mp hd (h0 ▸ hFk_c0)
      have hex : ∃ idx : Fin 2, 1 ≤ d idx := by
        by_contra hall; push Not at hall
        exact hd0 (Finsupp.ext fun idx => by have := hall idx; simp at this ⊢; omega)
      obtain ⟨idx, hidx⟩ := hex
      have hd_split : MvPolynomial.monomial d ((F k).coeff d) =
          MvPolynomial.X idx * MvPolynomial.monomial (d - Finsupp.single idx 1) ((F k).coeff d) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congr_arg (fun e => MvPolynomial.monomial e ((F k).coeff d)) (Finsupp.ext fun j => ?_)
        by_cases hj : j = idx
        · subst hj; simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
      rw [hd_split, map_mul]
      refine Ideal.mul_mem_right _ _ ?_
      rw [ctx.hm0_eq]
      fin_cases idx
      · change ePoly (MvPolynomial.X (0 : Fin 2)) ∈ _
        have hX0 : ePoly (MvPolynomial.X (0 : Fin 2)) = ⟨D.u, ctx.u_mem_A0⟩ := Subtype.ext (by simp [ePoly])
        rw [hX0]; exact Ideal.subset_span (Set.mem_insert _ _)
      · change ePoly (MvPolynomial.X (1 : Fin 2)) ∈ _
        have hX1 : ePoly (MvPolynomial.X (1 : Fin 2)) = ⟨D.v, ctx.v_mem_A0⟩ := Subtype.ext (by simp [ePoly])
        rw [hX1]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [ctx.hm0_eq, Ideal.mem_span_pair] at hfAk_m0
    obtain ⟨pA, qA, hpq⟩ := hfAk_m0
    have hq0_ne0 : q0.1 ≠ 0 := fun h0 => hq0_not (by rw [show q0 = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
    refine ⟨⟨pA.1 / q0.1, ctx.hAloc ▸ ⟨pA, q0, hq0_not, rfl⟩⟩,
      ⟨qA.1 / q0.1, ctx.hAloc ▸ ⟨qA, q0, hq0_not, rfl⟩⟩, ?_⟩
    have hval := congr_arg Subtype.val hpq
    change pA.1 * D.u + qA.1 * D.v = (fA k).1 at hval
    have h1 := hfA_eq k hk_supp
    apply mul_left_cancel₀ hq0_ne0
    rw [h1, ← hval]; field_simp [hq0_ne0]
  choose aA bA habA using hcki_mem
  rw [Ideal.mem_span_pair]
  refine ⟨∑ i : Fin ctx.r, ⟨(aA i).1, ctx.hAloc_le_Rnorm (aA i).2⟩ * ctx.b i,
    ∑ i : Fin ctx.r, ⟨(bA i).1, ctx.hAloc_le_Rnorm (bA i).2⟩ * ctx.b i, Subtype.ext ?_⟩
  change ((Subalgebra.val ctx.R_norm) (∑ i : Fin ctx.r, _)) * D.u +
    ((Subalgebra.val ctx.R_norm) (∑ i : Fin ctx.r, _)) * D.v = (H.coeff k).1
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, hc k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [habA i]
  change ((aA i).1 * (ctx.b i).1) * D.u + ((bA i).1 * (ctx.b i).1) * D.v =
    ((aA i).1 * D.u + (bA i).1 * D.v) * (ctx.b i).1
  ring
private lemma aeval_u_unit_of_coeff_zero_ne_zero (ctx : BlowupNormContext S E S' H' D)
    (g : Polynomial ctx.bd.Kt) (hg0 : g.coeff 0 ≠ 0) :
    ∃ hgV : Polynomial.aeval D.u g ∈ ctx.bd.V0,
      IsUnit (⟨Polynomial.aeval D.u g, hgV⟩ : ctx.bd.V0) := by
  have hpoly_V0 : ∀ p : Polynomial ctx.bd.Kt, Polynomial.aeval D.u p ∈ ctx.bd.V0 := fun p => by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact ctx.bd.V0.add_mem ha hb
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact ctx.bd.V0.mul_mem (ctx.bd.hKt_le_V0 c.2) (ctx.bd.V0.pow_mem ctx.bd.hu_mem k)
  refine ⟨hpoly_V0 g, ?_⟩
  have : IsDiscreteValuationRing ctx.bd.V0 := ctx.bd.hDVR
  rw [← IsLocalRing.notMem_maximalIdeal]; intro hm
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr (show (g - Polynomial.C (g.coeff 0)).coeff 0 = 0 by simp)
  have hsplit : g = Polynomial.C (g.coeff 0) + Polynomial.X * q := by linear_combination hq
  have hu_mV0 : (⟨D.u, ctx.bd.hu_mem⟩ : ctx.bd.V0) ∈ maximalIdeal ctx.bd.V0 :=
    ctx.bd.hmax_eq ▸ Ideal.subset_span rfl
  have hc_m : (⟨(g.coeff 0).1, ctx.bd.hKt_le_V0 (g.coeff 0).2⟩ : ctx.bd.V0) ∈ maximalIdeal ctx.bd.V0 := by
    have heq : (⟨(g.coeff 0).1, ctx.bd.hKt_le_V0 (g.coeff 0).2⟩ : ctx.bd.V0) =
        ⟨Polynomial.aeval D.u g, hpoly_V0 g⟩ - ⟨D.u, ctx.bd.hu_mem⟩ * ⟨Polynomial.aeval D.u q, hpoly_V0 q⟩ := by
      apply Subtype.ext
      have h1 := congr_arg (Polynomial.aeval D.u) hsplit
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1
      change (g.coeff 0).1 = Polynomial.aeval D.u g - D.u * Polynomial.aeval D.u q
      change Polynomial.aeval D.u g = (g.coeff 0).1 + D.u * Polynomial.aeval D.u q at h1
      linear_combination -h1
    rw [heq]; exact (maximalIdeal ctx.bd.V0).sub_mem hm ((maximalIdeal ctx.bd.V0).mul_mem_right _ hu_mV0)
  have hc_u : IsUnit (⟨(g.coeff 0).1, ctx.bd.hKt_le_V0 (g.coeff 0).2⟩ : ctx.bd.V0) :=
    isUnit_iff_exists_inv.mpr ⟨⟨((g.coeff 0)⁻¹).1, ctx.bd.hKt_le_V0 ((g.coeff 0)⁻¹).2⟩,
      Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hg0))⟩
  exact (IsLocalRing.notMem_maximalIdeal.mpr hc_u) hc_m
private lemma exists_Kt_frac (ctx : BlowupNormContext S E S' H' D) (z : ctx.bd.Kt) :
    ∃ p q : C[X], Polynomial.aeval D.t q ≠ 0 ∧
      z.1 = Polynomial.aeval D.t p / Polynomial.aeval D.t q := by
  let F_t : IntermediateField C K :=
    { carrier := {y : K | ∃ p q : C[X], Polynomial.aeval D.t q ≠ 0 ∧
        y = Polynomial.aeval D.t p / Polynomial.aeval D.t q}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, by rw [map_mul]; exact mul_ne_zero hq1 hq2, ?_⟩
        simp only [map_add, map_mul]; field_simp [hq1, hq2]
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        exact ⟨p1 * p2, q1 * q2, by rw [map_mul]; exact mul_ne_zero hq1 hq2, by simp only [map_mul]; ring⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : Polynomial.aeval D.t p = 0
        · rw [hp, zero_div, inv_zero]; exact ⟨0, 1, by simp, by simp⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, by simp, by simp⟩ }
  have hKt_le : ctx.bd.Kt ≤ F_t := by
    rw [ctx.bd.hKt]; refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro y hy; rw [Set.mem_singleton_iff.mp hy]
    exact ⟨Polynomial.X, 1, by simp, by simp [ContractedPtData.t]⟩
  exact hKt_le z.2
private lemma clear_C0_pair_to_Rnorm_poly (ctx : BlowupNormContext S E S' H' D) (sC aC : ctx.C0) :
    ∃ (d : ctx.bd.V0) (_ : IsUnit d) (S_poly A_poly : Polynomial ctx.R_norm),
      Polynomial.aeval D.t (S_poly.map (Subalgebra.val ctx.R_norm).toRingHom) = d.1 * sC.1 ∧
      Polynomial.aeval D.t (A_poly.map (Subalgebra.val ctx.R_norm).toRingHom) = d.1 * aC.1 := by
  let uR : ctx.R_norm := ⟨D.u, ctx.u_mem_Rnorm⟩
  obtain ⟨cs, hcs⟩ := (ctx.hC0_iff sC.1).mp sC.2
  obtain ⟨ca, hca⟩ := (ctx.hC0_iff aC.1).mp aC.2
  choose fs gs hgs0 hcs_eq using fun i => ctx.bd.hdenom_Kt (cs i)
  choose fa ga hga0 hca_eq using fun i => ctx.bd.hdenom_Kt (ca i)
  have hcoeff0_prod : ∀ (T : Finset (Fin ctx.r)) (g : Fin ctx.r → Polynomial ctx.bd.Kt),
      (∏ i ∈ T, g i).coeff 0 = ∏ i ∈ T, (g i).coeff 0 := by
    intro T g
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hiT ih => rw [Finset.prod_insert hiT, Finset.prod_insert hiT, Polynomial.mul_coeff_zero, ih]
  let Du_poly : Polynomial ctx.bd.Kt := (∏ i : Fin ctx.r, gs i) * (∏ i : Fin ctx.r, ga i)
  have hDu0 : Du_poly.coeff 0 ≠ 0 := by
    dsimp only [Du_poly]
    rw [Polynomial.mul_coeff_zero, hcoeff0_prod Finset.univ gs, hcoeff0_prod Finset.univ ga]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hgs0 i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hga0 i)
  obtain ⟨hDu_memV0, hDu_unitV0⟩ := ctx.aeval_u_unit_of_coeff_zero_ne_zero Du_poly hDu0
  let ps : Fin ctx.r → Polynomial ctx.bd.Kt :=
    fun i => fs i * (∏ j ∈ Finset.univ.erase i, gs j) * (∏ j : Fin ctx.r, ga j)
  let pa : Fin ctx.r → Polynomial ctx.bd.Kt :=
    fun i => fa i * (∏ j ∈ Finset.univ.erase i, ga j) * (∏ j : Fin ctx.r, gs j)
  have hps_eq : ∀ i, Polynomial.aeval D.u Du_poly * (cs i).1 = Polynomial.aeval D.u (ps i) := fun i => by
    obtain ⟨hgV, hgi_u⟩ := ctx.aeval_u_unit_of_coeff_zero_ne_zero (gs i) (hgs0 i)
    have hgs_ne0 : Polynomial.aeval D.u (gs i) ≠ 0 := fun h0 =>
      not_isUnit_zero (Subtype.ext (show (⟨Polynomial.aeval D.u (gs i), hgV⟩ : ctx.bd.V0).1 = (0 : ctx.bd.V0).1 from h0) ▸ hgi_u)
    have hDu_split : Du_poly = gs i * ((∏ j ∈ Finset.univ.erase i, gs j) * (∏ j : Fin ctx.r, ga j)) := by
      dsimp only [Du_poly]; rw [← mul_assoc, Finset.mul_prod_erase Finset.univ gs (Finset.mem_univ i)]
    rw [hDu_split, hcs_eq i]; simp only [ps, map_mul]; field_simp [hgs_ne0]
  have hpa_eq : ∀ i, Polynomial.aeval D.u Du_poly * (ca i).1 = Polynomial.aeval D.u (pa i) := fun i => by
    obtain ⟨hgV, hgi_u⟩ := ctx.aeval_u_unit_of_coeff_zero_ne_zero (ga i) (hga0 i)
    have hga_ne0 : Polynomial.aeval D.u (ga i) ≠ 0 := fun h0 =>
      not_isUnit_zero (Subtype.ext (show (⟨Polynomial.aeval D.u (ga i), hgV⟩ : ctx.bd.V0).1 = (0 : ctx.bd.V0).1 from h0) ▸ hgi_u)
    have hDu_split : Du_poly = ga i * ((∏ j ∈ Finset.univ.erase i, ga j) * (∏ j : Fin ctx.r, gs j)) := by
      dsimp only [Du_poly]; rw [mul_comm, ← mul_assoc, Finset.mul_prod_erase Finset.univ ga (Finset.mem_univ i)]
    rw [hDu_split, hca_eq i]; simp only [pa, map_mul]; field_simp [hga_ne0]
  let Mdeg : ℕ := max (Finset.univ.sup fun i => (ps i).natDegree) (Finset.univ.sup fun i => (pa i).natDegree) + 1
  choose ns ds hds_ne0 hps_frac using fun (p : Fin ctx.r × Fin Mdeg) => ctx.exists_Kt_frac ((ps p.1).coeff p.2.1)
  choose na da hda_ne0 hpa_frac using fun (p : Fin ctx.r × Fin Mdeg) => ctx.exists_Kt_frac ((pa p.1).coeff p.2.1)
  let Qpoly : C[X] := (∏ p : Fin ctx.r × Fin Mdeg, ds p) * (∏ p : Fin ctx.r × Fin Mdeg, da p)
  have hQt_ne0 : Polynomial.aeval D.t Qpoly ≠ 0 := by
    dsimp only [Qpoly]; rw [map_mul, map_prod, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ => hds_ne0 p)
      (Finset.prod_ne_zero_iff.mpr fun p _ => hda_ne0 p)
  have ht_Kt : D.t ∈ ctx.bd.Kt := ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl
  have hQt_Kt : Polynomial.aeval D.t Qpoly ∈ ctx.bd.Kt := by
    induction Qpoly using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => rw [map_add]; exact ctx.bd.Kt.add_mem h1 h2
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact ctx.bd.Kt.mul_mem (ctx.bd.Kt.algebraMap_mem c) (pow_mem ht_Kt k)
  let Qs : Fin ctx.r × Fin Mdeg → C[X] := fun p =>
    ns p * (∏ q ∈ Finset.univ.erase p, ds q) * (∏ q : Fin ctx.r × Fin Mdeg, da q)
  let Qa : Fin ctx.r × Fin Mdeg → C[X] := fun p =>
    na p * (∏ q ∈ Finset.univ.erase p, da q) * (∏ q : Fin ctx.r × Fin Mdeg, ds q)
  have hQs_ev : ∀ p : Fin ctx.r × Fin Mdeg,
      Polynomial.aeval D.t (Qs p) = Polynomial.aeval D.t Qpoly * ((ps p.1).coeff p.2.1).1 := fun p => by
    have hQ_split : Qpoly = ds p * ((∏ q ∈ Finset.univ.erase p, ds q) * (∏ q : Fin ctx.r × Fin Mdeg, da q)) := by
      dsimp only [Qpoly]; rw [← mul_assoc, Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ p)]
    rw [hQ_split, hps_frac p]; simp only [Qs, map_mul]; field_simp [hds_ne0 p]
  have hQa_ev : ∀ p : Fin ctx.r × Fin Mdeg,
      Polynomial.aeval D.t (Qa p) = Polynomial.aeval D.t Qpoly * ((pa p.1).coeff p.2.1).1 := fun p => by
    have hQ_split : Qpoly = da p * ((∏ q ∈ Finset.univ.erase p, da q) * (∏ q : Fin ctx.r × Fin Mdeg, ds q)) := by
      dsimp only [Qpoly]; rw [mul_comm, ← mul_assoc, Finset.mul_prod_erase Finset.univ da (Finset.mem_univ p)]
    rw [hQ_split, hpa_frac p]; simp only [Qa, map_mul]; field_simp [hda_ne0 p]
  let liftPoly : C[X] → Polynomial ctx.R_norm := Polynomial.map (algebraMap C ctx.R_norm)
  let S_poly : Polynomial ctx.R_norm :=
    ∑ p : Fin ctx.r × Fin Mdeg, liftPoly (Qs p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)
  let A_poly : Polynomial ctx.R_norm :=
    ∑ p : Fin ctx.r × Fin Mdeg, liftPoly (Qa p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)
  have hQt_unitV0 : IsUnit (⟨Polynomial.aeval D.t Qpoly, ctx.bd.hKt_le_V0 hQt_Kt⟩ : ctx.bd.V0) :=
    isUnit_iff_exists_inv.mpr ⟨⟨(Polynomial.aeval D.t Qpoly)⁻¹, ctx.bd.hKt_le_V0 (ctx.bd.Kt.inv_mem hQt_Kt)⟩,
      Subtype.ext (mul_inv_cancel₀ hQt_ne0)⟩
  let d : ctx.bd.V0 := ⟨Polynomial.aeval D.t Qpoly, ctx.bd.hKt_le_V0 hQt_Kt⟩ * ⟨Polynomial.aeval D.u Du_poly, hDu_memV0⟩
  refine ⟨d, hQt_unitV0.mul hDu_unitV0, S_poly, A_poly, ?_, ?_⟩
  · dsimp only [S_poly, d]; rw [Polynomial.map_sum, map_sum, hcs, Subalgebra.coe_mul, Finset.mul_sum]
    calc ∑ p : Fin ctx.r × Fin Mdeg,
          Polynomial.aeval D.t ((liftPoly (Qs p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)).map (Subalgebra.val ctx.R_norm).toRingHom)
        = ∑ i : Fin ctx.r, ∑ m : Fin Mdeg,
          (Polynomial.aeval D.t Qpoly * ((ps i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C, ← hQs_ev (i, m)]
          congr 1
          dsimp only [liftPoly]; rw [Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      _ = ∑ i : Fin ctx.r, Polynomial.aeval D.t Qpoly * (Polynomial.aeval D.u (ps i)) * (ctx.b i).1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdeg_lt : (ps i).natDegree < Mdeg := by
            dsimp only [Mdeg]
            exact Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := fun j => (ps j).natDegree) (Finset.mem_univ i)) (le_max_left _ _))
          rw [Polynomial.aeval_eq_sum_range' hdeg_lt, ← Fin.sum_univ_eq_sum_range,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by
            simp only [Algebra.smul_def]
            change (Polynomial.aeval D.t Qpoly * ((ps i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) =
              Polynomial.aeval D.t Qpoly * (((ps i).coeff m.1).1 * D.u ^ m.1) * (ctx.b i).1
            ring
      _ = ∑ i : Fin ctx.r, Polynomial.aeval D.t Qpoly * Polynomial.aeval D.u Du_poly * ((cs i).1 * (ctx.b i).1) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← hps_eq i]; ring
  · dsimp only [A_poly, d]; rw [Polynomial.map_sum, map_sum, hca, Subalgebra.coe_mul, Finset.mul_sum]
    calc ∑ p : Fin ctx.r × Fin Mdeg,
          Polynomial.aeval D.t ((liftPoly (Qa p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)).map (Subalgebra.val ctx.R_norm).toRingHom)
        = ∑ i : Fin ctx.r, ∑ m : Fin Mdeg,
          (Polynomial.aeval D.t Qpoly * ((pa i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C, ← hQa_ev (i, m)]
          congr 1
          dsimp only [liftPoly]; rw [Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      _ = ∑ i : Fin ctx.r, Polynomial.aeval D.t Qpoly * (Polynomial.aeval D.u (pa i)) * (ctx.b i).1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdeg_lt : (pa i).natDegree < Mdeg := by
            dsimp only [Mdeg]
            exact Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := fun j => (pa j).natDegree) (Finset.mem_univ i)) (le_max_right _ _))
          rw [Polynomial.aeval_eq_sum_range' hdeg_lt, ← Fin.sum_univ_eq_sum_range,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by
            simp only [Algebra.smul_def]
            change (Polynomial.aeval D.t Qpoly * ((pa i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) =
              Polynomial.aeval D.t Qpoly * (((pa i).coeff m.1).1 * D.u ^ m.1) * (ctx.b i).1
            ring
      _ = ∑ i : Fin ctx.r, Polynomial.aeval D.t Qpoly * Polynomial.aeval D.u Du_poly * ((ca i).1 * (ctx.b i).1) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← hpa_eq i]; ring
private lemma M1_mem_span_uv_R1 (ctx : BlowupNormContext S E S' H' D) (x : ctx.R_norm) (hx_M1 : x ∈ ctx.M1) :
    let u1 : ctx.R1 := ⟨D.u, ctx.u_mem_R1⟩
    let v1 : ctx.R1 := ⟨D.v, ctx.v_mem_R1⟩
    have : ctx.M1.IsPrime := ctx.hM1_max.isPrime
    (⟨x.1, ctx.hR1 ▸ le_locSubalgebra ctx.R_norm ctx.M1 x.2⟩ : ctx.R1) ∈ Ideal.span ({u1, v1} : Set ctx.R1) := by
  intro u1 v1 hM1p
  have : ctx.N1.IsPrime := ctx.hN1_max.isPrime
  have hC01_E : ctx.C01 = E.1 := ctx.C01_eq_E
  let uR : ctx.R_norm := ⟨D.u, ctx.u_mem_Rnorm⟩
  let vR : ctx.R_norm := ⟨D.v, ctx.v_mem_Rnorm⟩
  have hx_mE : (⟨x.1, ctx.hRnorm_le_E x.2⟩ : E.1) ∈ maximalIdeal E.1 := by
    rw [ctx.hM1_eq] at hx_M1; exact hx_M1
  have hdiv_memE : x.1 / D.u ∈ E.1 := by
    by_cases hx0 : x.1 = 0
    · rw [hx0, zero_div]; exact E.1.zero_mem
    · have hpos : 0 < dvrOrd E.1 x.1 := (dvrOrd_pos_iff E.1 hx0).mpr ⟨ctx.hRnorm_le_E x.2, hx_mE⟩
      have hnn : 0 ≤ dvrOrd E.1 (x.1 / D.u) := by
        rw [dvrOrd_div E.1 hx0 D.u_ne_zero, show dvrOrd E.1 D.u = 1 from D.ordVal_u]; omega
      exact (dvrOrd_nonneg_iff E.1 (div_ne_zero hx0 D.u_ne_zero)).mp hnn
  have hdiv_C01 : x.1 / D.u ∈ locSubalgebra ctx.C0 ctx.N1 := ctx.hC01 ▸ (hC01_E ▸ hdiv_memE)
  obtain ⟨aC, sC, hsC_not, hx_eq_as⟩ := hdiv_C01
  have hsC0 : sC.1 ≠ 0 := fun h0 => hsC_not (by rw [show sC = 0 from Subtype.ext h0]; exact ctx.N1.zero_mem)
  have hrel0 : sC.1 * x.1 = D.u * aC.1 := by
    have h1 := congr_arg (· * (D.u * sC.1)) hx_eq_as
    field_simp [D.u_ne_zero, hsC0] at h1
    linear_combination h1
  obtain ⟨d, hd_unit, S_poly, A_poly, hS_eval, hA_eval⟩ := ctx.clear_C0_pair_to_Rnorm_poly sC aC
  have heval_sum : ∀ P : Polynomial ctx.R_norm,
      ∑ j ∈ P.support, (P.coeff j).1 * D.t ^ j = Polynomial.aeval D.t (P.map (Subalgebra.val ctx.R_norm).toRingHom) := fun P => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    rfl
  let H : Polynomial ctx.R_norm := S_poly * Polynomial.C x - Polynomial.C uR * A_poly
  have hH0 : ∑ j ∈ H.support, (H.coeff j).1 * D.t ^ j = 0 := by
    rw [heval_sum H]
    dsimp only [H]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      map_sub, map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, hS_eval, hA_eval]
    change (d.1 * sC.1) * x.1 - D.u * (d.1 * aC.1) = 0
    linear_combination d.1 * hrel0
  have hH_coeff := ctx.coeff_mem_uv_of_eval_t_eq_zero H hH0
  have ht_Kt : D.t ∈ ctx.bd.Kt := ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl
  have hex_j0 : ∃ j0 : ℕ, S_poly.coeff j0 ∉ ctx.M1 := by
    by_contra hall; push Not at hall
    have hS_in_N1 : (⟨d.1 * sC.1, ctx.C0.mul_mem (ctx.hV0_le_C0 d.2) sC.2⟩ : ctx.C0) ∈ ctx.N1 := by
      have hval_eq : (⟨d.1 * sC.1, ctx.C0.mul_mem (ctx.hV0_le_C0 d.2) sC.2⟩ : ctx.C0) =
          ∑ j ∈ S_poly.support, ⟨(S_poly.coeff j).1, ctx.hRnorm_le_C0 (S_poly.coeff j).2⟩ *
            ⟨D.t, ctx.hV0_le_C0 (ctx.bd.hKt_le_V0 ht_Kt)⟩ ^ j := by
        apply Subtype.ext
        change d.1 * sC.1 = (Subalgebra.val ctx.C0) (∑ j ∈ S_poly.support, _)
        rw [← hS_eval, ← heval_sum S_poly, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hval_eq]
      refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
      have hj := hall j
      rw [ctx.hM1_eq] at hj
      rw [ctx.hN1_eq]; exact hj
    have hd_notN1 : (⟨d.1, ctx.hV0_le_C0 d.2⟩ : ctx.C0) ∉ ctx.N1 := by
      intro hmem
      obtain ⟨uV, huV⟩ := hd_unit
      have hunit : IsUnit (⟨d.1, ctx.hV0_le_C0 d.2⟩ : ctx.C0) :=
        isUnit_iff_exists_inv.mpr ⟨⟨(uV⁻¹ : ctx.bd.V0ˣ).1.1, ctx.hV0_le_C0 (uV⁻¹ : ctx.bd.V0ˣ).1.2⟩,
          Subtype.ext (by
            have h1 := congr_arg Subtype.val uV.mul_inv
            have h2 : uV.1.1 = d.1 := congr_arg Subtype.val huV
            change d.1 * (uV⁻¹ : ctx.bd.V0ˣ).1.1 = 1
            rw [← h2]; exact h1)⟩
      exact ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
    exact ctx.hN1_max.isPrime.mul_notMem hd_notN1 hsC_not hS_in_N1
  obtain ⟨j0, hj0_not⟩ := hex_j0
  have hcoeff_j0 : S_poly.coeff j0 * x - uR * A_poly.coeff j0 ∈ Ideal.span ({uR, vR} : Set ctx.R_norm) := by
    have h1 := hH_coeff j0
    dsimp only [H] at h1
    simpa [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul] using h1
  have hsx_mem : S_poly.coeff j0 * x ∈ Ideal.span ({uR, vR} : Set ctx.R_norm) := by
    have hadd := Ideal.add_mem _ hcoeff_j0
      (Ideal.mul_mem_right (A_poly.coeff j0) _ (Ideal.subset_span (Set.mem_insert uR {vR})))
    simpa using hadd
  rw [Ideal.mem_span_pair] at hsx_mem
  obtain ⟨p1, q1, hpq1⟩ := hsx_mem
  rw [Ideal.mem_span_pair]
  have hs0 : (S_poly.coeff j0).1 ≠ 0 := fun h0 =>
    hj0_not (by rw [show S_poly.coeff j0 = 0 from Subtype.ext h0]; exact ctx.M1.zero_mem)
  refine ⟨⟨p1.1 / (S_poly.coeff j0).1, ctx.hR1 ▸ ⟨p1, S_poly.coeff j0, hj0_not, rfl⟩⟩,
    ⟨q1.1 / (S_poly.coeff j0).1, ctx.hR1 ▸ ⟨q1, S_poly.coeff j0, hj0_not, rfl⟩⟩, Subtype.ext ?_⟩
  have hval := congr_arg Subtype.val hpq1
  change p1.1 * D.u + q1.1 * D.v = (S_poly.coeff j0).1 * x.1 at hval
  change (p1.1 / (S_poly.coeff j0).1) * D.u + (q1.1 / (S_poly.coeff j0).1) * D.v = x.1
  apply mul_left_cancel₀ hs0
  rw [← hval]; field_simp [hs0]
theorem R1_maximalIdeal_eq_span_uv (ctx : BlowupNormContext S E S' H' D) :
    let u1 : ctx.R1 := ⟨D.u, ctx.u_mem_R1⟩
    let v1 : ctx.R1 := ⟨D.v, ctx.v_mem_R1⟩
    have : IsLocalRing ctx.R1 := ctx.hR1_isLocalRing
    maximalIdeal ctx.R1 = Ideal.span ({u1, v1} : Set ctx.R1) ∧
      ∀ x : ctx.R1, ∃ c : C, x - algebraMap C ctx.R1 c ∈ Ideal.span ({u1, v1} : Set ctx.R1) := by
  intro u1 v1 hlocR1
  have : ctx.M1.IsPrime := ctx.hM1_max.isPrime
  have : ctx.M1.IsMaximal := ctx.hM1_max
  let uR : ctx.R_norm := ⟨D.u, ctx.u_mem_Rnorm⟩
  let vR : ctx.R_norm := ⟨D.v, ctx.v_mem_Rnorm⟩
  have huv_le_max : Ideal.span ({u1, v1} : Set ctx.R1) ≤ maximalIdeal ctx.R1 := by
    rw [Ideal.span_le]; rintro y (rfl | rfl)
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hinvE : D.u⁻¹ ∈ E.1 := by
        obtain ⟨w, hw⟩ := hu
        have h1 := congr_arg Subtype.val w.mul_inv
        have h2 : w.1.1 = D.u := congr_arg Subtype.val hw
        have hwinv : (w⁻¹ : ctx.R1ˣ).1.1 = D.u⁻¹ := by
          apply mul_left_cancel₀ D.u_ne_zero; rw [mul_inv_cancel₀ D.u_ne_zero, ← h2]; exact h1
        rw [← hwinv]; exact ctx.hR1_le_E (w⁻¹ : ctx.R1ˣ).1.2
      have h1 : 0 ≤ dvrOrd E.1 D.u⁻¹ := (dvrOrd_nonneg_iff E.1 (inv_ne_zero D.u_ne_zero)).mpr hinvE
      rw [dvrOrd_inv E.1 D.u, show dvrOrd E.1 D.u = 1 from D.ordVal_u] at h1; omega
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hinvE : D.v⁻¹ ∈ E.1 := by
        obtain ⟨w, hw⟩ := hu
        have h1 := congr_arg Subtype.val w.mul_inv
        have h2 : w.1.1 = D.v := congr_arg Subtype.val hw
        have hwinv : (w⁻¹ : ctx.R1ˣ).1.1 = D.v⁻¹ := by
          apply mul_left_cancel₀ D.v_ne_zero; rw [mul_inv_cancel₀ D.v_ne_zero, ← h2]; exact h1
        rw [← hwinv]; exact ctx.hR1_le_E (w⁻¹ : ctx.R1ˣ).1.2
      have h1 : 0 ≤ dvrOrd E.1 D.v⁻¹ := (dvrOrd_nonneg_iff E.1 (inv_ne_zero D.v_ne_zero)).mpr hinvE
      rw [dvrOrd_inv E.1 D.v, show dvrOrd E.1 D.v = 1 from D.ordVal_v] at h1; omega
  have hmax_eq : maximalIdeal ctx.R1 = Ideal.span ({u1, v1} : Set ctx.R1) := by
    apply le_antisymm _ huv_le_max
    intro y hy
    have hy' : y.1 ∈ locSubalgebra ctx.R_norm ctx.M1 := ctx.hR1 ▸ y.2
    obtain ⟨a, s, hs_not, hy_eq⟩ := hy'
    have ha_M1 : a ∈ ctx.M1 := by
      by_contra ha_not
      have hy_unit : IsUnit y := isUnit_iff_exists_inv.mpr
        ⟨⟨s.1 / a.1, ctx.hR1 ▸ ⟨s, a, ha_not, rfl⟩⟩, Subtype.ext (by
          have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by rw [show a = 0 from Subtype.ext h0]; exact ctx.M1.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by rw [show s = 0 from Subtype.ext h0]; exact ctx.M1.zero_mem)
          change y.1 * (s.1 / a.1) = 1; rw [hy_eq]; field_simp [ha0, hs0])⟩
      exact (IsLocalRing.mem_maximalIdeal y).mp hy hy_unit
    have ha_uv := ctx.M1_mem_span_uv_R1 a ha_M1
    have hs_inv : (⟨s.1⁻¹, ctx.hR1 ▸ ⟨1, s, hs_not, by simp [one_div]⟩⟩ : ctx.R1) *
        ⟨a.1, ctx.hR1 ▸ le_locSubalgebra ctx.R_norm ctx.M1 a.2⟩ = y := Subtype.ext (by
      change s.1⁻¹ * a.1 = y.1; rw [hy_eq, div_eq_inv_mul])
    rw [← hs_inv]
    exact Ideal.mul_mem_left _ _ ha_uv
  refine ⟨hmax_eq, fun y => ?_⟩
  have huM1 : uR ∈ ctx.M1 := by
    rw [ctx.hM1_eq]
    exact ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw [show dvrOrd E.1 D.u = 1 from D.ordVal_u]; omega)).2
  have hvM1 : vR ∈ ctx.M1 := by
    rw [ctx.hM1_eq]
    exact ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw [show dvrOrd E.1 D.v = 1 from D.ordVal_v]; omega)).2
  have hy_mem : y.1 ∈ locSubalgebra ctx.R_norm ctx.M1 := ctx.hR1 ▸ y.2
  obtain ⟨a, s, hs_not, hy_eq⟩ := hy_mem
  obtain ⟨ca, hca⟩ := ctx.res_mod_max_eq_C ctx.M1 huM1 hvM1 a
  obtain ⟨cs, hcs⟩ := ctx.res_mod_max_eq_C ctx.M1 huM1 hvM1 s
  have hcs0 : cs ≠ 0 := fun h0 => hs_not (by simpa [h0] using hcs)
  refine ⟨ca / cs, ?_⟩
  have hnum_M1 : a - algebraMap C ctx.R_norm (ca / cs) * s ∈ ctx.M1 := by
    have heq : a - algebraMap C ctx.R_norm (ca / cs) * s =
        (a - algebraMap C ctx.R_norm ca) - algebraMap C ctx.R_norm (ca / cs) * (s - algebraMap C ctx.R_norm cs) := by
      rw [mul_sub, ← map_mul, div_mul_cancel₀ _ hcs0]; ring
    rw [heq]; exact ctx.M1.sub_mem hca (ctx.M1.mul_mem_left _ hcs)
  have hsub_eq : y - algebraMap C ctx.R1 (ca / cs) =
      ⟨s.1⁻¹, ctx.hR1 ▸ ⟨1, s, hs_not, by simp [one_div]⟩⟩ *
      ⟨(a - algebraMap C ctx.R_norm (ca / cs) * s).1,
        ctx.hR1 ▸ le_locSubalgebra ctx.R_norm ctx.M1 (a - algebraMap C ctx.R_norm (ca / cs) * s).2⟩ := Subtype.ext (by
    have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by rw [show s = 0 from Subtype.ext h0]; exact ctx.M1.zero_mem)
    change y.1 - algebraMap C K (ca / cs) = s.1⁻¹ * (a.1 - algebraMap C K (ca / cs) * s.1)
    rw [hy_eq]; field_simp [hs0])
  rw [hsub_eq]
  exact Ideal.mul_mem_left _ _ (ctx.M1_mem_span_uv_R1 _ hnum_M1)
end BlowupNormContext
end BlowupNorm
end
end CastelnuovoContract7000
end
end UnitLegacyPart055

section UnitLegacyPart056
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace CastelnuovoSmooth7000
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open SurfaceCanonical7000 SurfaceAsympRR7000 CastelnuovoLocal7000 CastelnuovoContract7000
section SmoothContractedPt
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable {S : SmoothProjSurface C K} {E : S.toProjModel.PrimeDiv}
variable {S' : ProjModel C K} {H' : S.Div} {D : ContractedPtData S E S' H'}
private lemma exists_hom_Rnorm_to_C (ctx : BlowupNormContext S E S' H' D)
    (M' : Ideal ctx.R_norm) [hM'_max : M'.IsMaximal]
    (huM' : (⟨D.u, ctx.u_mem_Rnorm⟩ : ctx.R_norm) ∈ M')
    (hvM' : (⟨D.v, ctx.v_mem_Rnorm⟩ : ctx.R_norm) ∈ M') :
    ∃ φ : ctx.R_norm →+* C,
      (∀ z : ctx.R_norm, z - algebraMap C ctx.R_norm (φ z) ∈ M') ∧
      (∀ c : C, φ (algebraMap C ctx.R_norm c) = c) ∧
      RingHom.ker φ = M' := by
  choose φ hφ using ctx.res_mod_max_eq_C M' huM' hvM'
  have hscalar_zero : ∀ c : C, algebraMap C ctx.R_norm c ∈ M' → c = 0 := by
    intro c hc
    by_contra hc0
    exact hM'_max.ne_top (Ideal.eq_top_of_isUnit_mem M' hc ((IsUnit.mk0 c hc0).map (algebraMap C ctx.R_norm)))
  have huniq : ∀ (z : ctx.R_norm) (c : C), z - algebraMap C ctx.R_norm c ∈ M' → φ z = c := by
    intro z c hc
    have hdiff : algebraMap C ctx.R_norm (φ z - c) ∈ M' := by
      rw [map_sub]
      have heq : algebraMap C ctx.R_norm (φ z) - algebraMap C ctx.R_norm c =
          (z - algebraMap C ctx.R_norm c) - (z - algebraMap C ctx.R_norm (φ z)) := by ring
      rw [heq]; exact M'.sub_mem hc (hφ z)
    exact sub_eq_zero.mp (hscalar_zero _ hdiff)
  let φ_hom : ctx.R_norm →+* C :=
    { toFun := φ
      map_one' := huniq 1 1 (by rw [map_one, sub_self]; exact M'.zero_mem)
      map_mul' := fun x y => by
        apply huniq (x * y) (φ x * φ y)
        have heq : x * y - algebraMap C ctx.R_norm (φ x * φ y) =
            (x - algebraMap C ctx.R_norm (φ x)) * y +
            algebraMap C ctx.R_norm (φ x) * (y - algebraMap C ctx.R_norm (φ y)) := by
          rw [map_mul]; ring
        rw [heq]; exact M'.add_mem (M'.mul_mem_right _ (hφ x)) (M'.mul_mem_left _ (hφ y))
      map_zero' := huniq 0 0 (by rw [map_zero, sub_self]; exact M'.zero_mem)
      map_add' := fun x y => by
        apply huniq (x + y) (φ x + φ y)
        have heq : x + y - algebraMap C ctx.R_norm (φ x + φ y) =
            (x - algebraMap C ctx.R_norm (φ x)) + (y - algebraMap C ctx.R_norm (φ y)) := by
          rw [map_add]; ring
        rw [heq]; exact M'.add_mem (hφ x) (hφ y) }
  refine ⟨φ_hom, hφ, fun c => huniq _ c (by rw [sub_self]; exact M'.zero_mem), ?_⟩
  ext z
  simp only [RingHom.mem_ker]
  constructor
  · intro hz; change φ z = 0 at hz; simpa [hz] using hφ z
  · intro hz; exact huniq z 0 (by simpa using hz)
private lemma exists_hom_V0_to_Kt_compat (ctx : BlowupNormContext S E S' H' D)
    (M' : Ideal ctx.R_norm) [hM'_max : M'.IsMaximal]
    (φ : ctx.R_norm →+* C) (hφ_ker : RingHom.ker φ = M')
    (hφ_alg : ∀ c : C, φ (algebraMap C ctx.R_norm c) = c) :
    ∃ ψ : ctx.bd.V0 →+* ctx.bd.Kt,
      (∀ c : ctx.bd.Kt, ψ ⟨c.1, ctx.bd.hKt_le_V0 c.2⟩ = c) ∧
      (∀ a : ctx.Aloc,
        ψ ⟨a.1, ctx.bd.hAloc_le a.2⟩ = algebraMap C ctx.bd.Kt (φ ⟨a.1, ctx.hAloc_le_Rnorm a.2⟩)) := by
  have : IsDiscreteValuationRing ctx.bd.V0 := ctx.bd.hDVR
  have : ctx.m0.IsPrime := ctx.hm0_max.isPrime
  have : IsLocalRing ctx.Aloc := ctx.hAloc ▸ locSubalgebra_isLocalRing ctx.A0 ctx.m0
  let mV0 : Ideal ctx.bd.V0 := maximalIdeal ctx.bd.V0
  have hmV0_eq : mV0 = Ideal.span ({⟨D.u, ctx.bd.hu_mem⟩} : Set ctx.bd.V0) := ctx.bd.hmax_eq
  choose ψ hψ using ctx.bd.hres_Kt
  have hKt_zero : ∀ c : ctx.bd.Kt, (⟨c.1, ctx.bd.hKt_le_V0 c.2⟩ : ctx.bd.V0) ∈ mV0 → c = 0 := by
    intro c hc
    by_contra hc0
    have hu : IsUnit (⟨c.1, ctx.bd.hKt_le_V0 c.2⟩ : ctx.bd.V0) :=
      isUnit_iff_exists_inv.mpr ⟨⟨(c⁻¹).1, ctx.bd.hKt_le_V0 (c⁻¹).2⟩,
        Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hc0))⟩
    exact (maximalIdeal.isMaximal ctx.bd.V0).ne_top (Ideal.eq_top_of_isUnit_mem mV0 hc hu)
  have huniq : ∀ (a : ctx.bd.V0) (c : ctx.bd.Kt),
      a - ⟨c.1, ctx.bd.hKt_le_V0 c.2⟩ ∈ mV0 → ψ a = c := by
    intro a c hc
    have hdiff : (⟨(ψ a - c).1, ctx.bd.hKt_le_V0 (ψ a - c).2⟩ : ctx.bd.V0) ∈ mV0 := by
      have heq : (⟨(ψ a - c).1, ctx.bd.hKt_le_V0 (ψ a - c).2⟩ : ctx.bd.V0) =
          (a - ⟨c.1, ctx.bd.hKt_le_V0 c.2⟩) - (a - ⟨(ψ a).1, ctx.bd.hKt_le_V0 (ψ a).2⟩) := by
        apply Subtype.ext; change (ψ a).1 - c.1 = (a.1 - c.1) - (a.1 - (ψ a).1); ring
      rw [heq]; exact mV0.sub_mem hc (hmV0_eq.symm ▸ hψ a)
    exact sub_eq_zero.mp (hKt_zero _ hdiff)
  let ψ_hom : ctx.bd.V0 →+* ctx.bd.Kt :=
    { toFun := ψ
      map_one' := huniq 1 1 (by
        have h : (1 : ctx.bd.V0) - ⟨(1 : ctx.bd.Kt).1, ctx.bd.hKt_le_V0 (1 : ctx.bd.Kt).2⟩ = 0 :=
          Subtype.ext (sub_self 1)
        rw [h]; exact mV0.zero_mem)
      map_mul' := fun x y => by
        apply huniq (x * y) (ψ x * ψ y)
        have heq : x * y - ⟨(ψ x * ψ y).1, ctx.bd.hKt_le_V0 (ψ x * ψ y).2⟩ =
            (x - ⟨(ψ x).1, ctx.bd.hKt_le_V0 (ψ x).2⟩) * y +
            ⟨(ψ x).1, ctx.bd.hKt_le_V0 (ψ x).2⟩ * (y - ⟨(ψ y).1, ctx.bd.hKt_le_V0 (ψ y).2⟩) := by
          apply Subtype.ext
          change x.1 * y.1 - (ψ x).1 * (ψ y).1 = (x.1 - (ψ x).1) * y.1 + (ψ x).1 * (y.1 - (ψ y).1)
          ring
        rw [heq]
        exact mV0.add_mem (mV0.mul_mem_right _ (hmV0_eq.symm ▸ hψ x))
          (mV0.mul_mem_left _ (hmV0_eq.symm ▸ hψ y))
      map_zero' := huniq 0 0 (by
        have h : (0 : ctx.bd.V0) - ⟨(0 : ctx.bd.Kt).1, ctx.bd.hKt_le_V0 (0 : ctx.bd.Kt).2⟩ = 0 :=
          Subtype.ext (sub_self 0)
        rw [h]; exact mV0.zero_mem)
      map_add' := fun x y => by
        apply huniq (x + y) (ψ x + ψ y)
        have heq : x + y - ⟨(ψ x + ψ y).1, ctx.bd.hKt_le_V0 (ψ x + ψ y).2⟩ =
            (x - ⟨(ψ x).1, ctx.bd.hKt_le_V0 (ψ x).2⟩) + (y - ⟨(ψ y).1, ctx.bd.hKt_le_V0 (ψ y).2⟩) := by
          apply Subtype.ext
          change x.1 + y.1 - ((ψ x).1 + (ψ y).1) = (x.1 - (ψ x).1) + (y.1 - (ψ y).1)
          ring
        rw [heq]
        exact mV0.add_mem (hmV0_eq.symm ▸ hψ x) (hmV0_eq.symm ▸ hψ y) }
  have huV0_mem : (⟨D.u, ctx.bd.hu_mem⟩ : ctx.bd.V0) ∈ mV0 := hmV0_eq.symm ▸ Ideal.subset_span rfl
  have hvV0_mem : (⟨D.v, ctx.bd.hAloc_le ctx.v_mem_Aloc⟩ : ctx.bd.V0) ∈ mV0 := by
    have ht_Kt : D.t ∈ ctx.bd.Kt := ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl
    have hveq : (⟨D.v, ctx.bd.hAloc_le ctx.v_mem_Aloc⟩ : ctx.bd.V0) =
        ⟨D.t, ctx.bd.hKt_le_V0 ht_Kt⟩ * ⟨D.u, ctx.bd.hu_mem⟩ :=
      Subtype.ext (div_mul_cancel₀ D.v D.u_ne_zero).symm
    rw [hveq]; exact mV0.mul_mem_left _ huV0_mem
  have hm0_le_mV0 : ∀ r : ctx.A0, r ∈ ctx.m0 →
      (⟨r.1, ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 r.2)⟩ : ctx.bd.V0) ∈ mV0 := by
    intro r hr
    rw [ctx.hm0_eq, Ideal.mem_span_pair] at hr
    obtain ⟨p0, q0, hpq0⟩ := hr
    have heq : (⟨r.1, ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 r.2)⟩ : ctx.bd.V0) =
        ⟨p0.1, ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 p0.2)⟩ * ⟨D.u, ctx.bd.hu_mem⟩ +
        ⟨q0.1, ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 q0.2)⟩ *
          ⟨D.v, ctx.bd.hAloc_le ctx.v_mem_Aloc⟩ :=
      Subtype.ext (congr_arg Subtype.val hpq0).symm
    rw [heq]; exact mV0.add_mem (mV0.mul_mem_left _ huV0_mem) (mV0.mul_mem_left _ hvV0_mem)
  have hmAloc_le_mV0 : ∀ a : ctx.Aloc, a ∈ maximalIdeal ctx.Aloc →
      (⟨a.1, ctx.bd.hAloc_le a.2⟩ : ctx.bd.V0) ∈ mV0 := by
    intro a ha
    obtain ⟨r, s, hs_not, ha_eq⟩ := show a.1 ∈ locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ a.2
    have hr_m0 : r ∈ ctx.m0 := by
      by_contra hr_not
      exact (IsLocalRing.mem_maximalIdeal a).mp ha (isUnit_iff_exists_inv.mpr
        ⟨⟨s.1 / r.1, ctx.hAloc ▸ ⟨s, r, hr_not, rfl⟩⟩, Subtype.ext (by
          have hr0 : r.1 ≠ 0 := fun h0 => hr_not (by rw [show r = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by rw [show s = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
          change a.1 * (s.1 / r.1) = 1; rw [ha_eq]; field_simp [hr0, hs0])⟩)
    have hprod : (⟨a.1, ctx.bd.hAloc_le a.2⟩ : ctx.bd.V0) =
        ⟨r.1, ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 r.2)⟩ *
        ⟨s.1⁻¹, ctx.bd.hAloc_le (ctx.hAloc ▸ ⟨1, s, hs_not, by simp [one_div]⟩)⟩ := Subtype.ext (by
      change a.1 = r.1 * s.1⁻¹; rw [ha_eq, div_eq_mul_inv])
    rw [hprod]; exact mV0.mul_mem_right _ (hm0_le_mV0 r hr_m0)
  refine ⟨ψ_hom, fun c => huniq _ c (by
    have h : (⟨c.1, ctx.bd.hKt_le_V0 c.2⟩ : ctx.bd.V0) - ⟨c.1, ctx.bd.hKt_le_V0 c.2⟩ = 0 := sub_self _
    rw [h]; exact mV0.zero_mem), fun a => ?_⟩
  let c : C := φ ⟨a.1, ctx.hAloc_le_Rnorm a.2⟩
  have hsub_M' : (⟨a.1, ctx.hAloc_le_Rnorm a.2⟩ : ctx.R_norm) - algebraMap C ctx.R_norm c ∈ M' := by
    rw [← hφ_ker, RingHom.mem_ker, map_sub, hφ_alg c, sub_self]
  have hsub_mAloc : a - algebraMap C ctx.Aloc c ∈ maximalIdeal ctx.Aloc := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have huR : IsUnit ((Subalgebra.inclusion ctx.hAloc_le_Rnorm) (a - algebraMap C ctx.Aloc c)) :=
      hu.map (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom
    have heq : (Subalgebra.inclusion ctx.hAloc_le_Rnorm) (a - algebraMap C ctx.Aloc c) =
        ⟨a.1, ctx.hAloc_le_Rnorm a.2⟩ - algebraMap C ctx.R_norm c := Subtype.ext rfl
    rw [heq] at huR
    exact hM'_max.ne_top (Ideal.eq_top_of_isUnit_mem M' hsub_M' huR)
  exact huniq ⟨a.1, ctx.bd.hAloc_le a.2⟩ (algebraMap C ctx.bd.Kt c) (hmAloc_le_mV0 _ hsub_mAloc)
theorem unique_maximal_Rnorm_over_qE (ctx : BlowupNormContext S E S' H' D)
    (M' : Ideal ctx.R_norm) [hM'_max : M'.IsMaximal]
    (hqE_le : ctx.qE ≤ M'.comap (Subalgebra.inclusion ctx.hR0_le_Rnorm).toRingHom) :
    M' = ctx.M1 := by
  have huR_M' : (⟨D.u, ctx.u_mem_Rnorm⟩ : ctx.R_norm) ∈ M' := by
    have hu_qE : (⟨D.u, ctx.hA0_le_R0 (ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v}))⟩ : ctx.R0) ∈ ctx.qE :=
      ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw [show dvrOrd E.1 D.u = 1 from D.ordVal_u]; omega)).2
    exact hqE_le hu_qE
  have hvR_M' : (⟨D.v, ctx.v_mem_Rnorm⟩ : ctx.R_norm) ∈ M' := by
    have hv_qE : (⟨D.v, ctx.hA0_le_R0 (ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v)))⟩ : ctx.R0) ∈ ctx.qE :=
      ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw [show dvrOrd E.1 D.v = 1 from D.ordVal_v]; omega)).2
    exact hqE_le hv_qE
  obtain ⟨φ, _, hφ_alg, hφ_ker⟩ := exists_hom_Rnorm_to_C ctx M' huR_M' hvR_M'
  obtain ⟨ψ, _, hψ_Aloc⟩ := exists_hom_V0_to_Kt_compat ctx M' φ hφ_ker hφ_alg

  have hcoord_uniq : ∀ (c₁ c₂ : Fin ctx.r → ctx.bd.V0),
      (∑ i, (c₁ i).1 * (ctx.b i).1 = ∑ i, (c₂ i).1 * (ctx.b i).1) → ∀ i, c₁ i = c₂ i := by
    intro c₁ c₂ heq i
    have hzero : ∑ j, ((⟨(c₁ j).1 - (c₂ j).1, ctx.bd.K0.sub_mem (ctx.bd.hV0_le_K0 (c₁ j).2)
        (ctx.bd.hV0_le_K0 (c₂ j).2)⟩ : ctx.bd.K0).1) * (ctx.b j).1 = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, heq, sub_self]
    have hi := ctx.hb_linIndep _ hzero i
    exact Subtype.ext (sub_eq_zero.mp (congr_arg Subtype.val hi))
  let coordC0 : ctx.C0 → Fin ctx.r → ctx.bd.V0 := fun x => ((ctx.hC0_iff x.1).mp x.2).choose
  have hcoordC0 : ∀ x : ctx.C0, x.1 = ∑ i, (coordC0 x i).1 * (ctx.b i).1 :=
    fun x => ((ctx.hC0_iff x.1).mp x.2).choose_spec
  let eval_fn : ctx.C0 → ctx.bd.Kt :=
    fun x => ∑ i, ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))
  have heval_eq : ∀ (x : ctx.C0) (c : Fin ctx.r → ctx.bd.V0),
      x.1 = ∑ i, (c i).1 * (ctx.b i).1 →
      eval_fn x = ∑ i, ψ (c i) * algebraMap C ctx.bd.Kt (φ (ctx.b i)) := by
    intro x c hc
    dsimp only [eval_fn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord_uniq (coordC0 x) c ((hcoordC0 x).symm.trans hc) i]
  have heval_Rnorm : ∀ x : ctx.R_norm,
      eval_fn ⟨x.1, ctx.hRnorm_le_C0 x.2⟩ = algebraMap C ctx.bd.Kt (φ x) := by
    intro x
    obtain ⟨c, hc⟩ := ctx.hb_span x
    rw [heval_eq ⟨x.1, ctx.hRnorm_le_C0 x.2⟩ (fun i => ⟨(c i).1, ctx.bd.hAloc_le (c i).2⟩) hc]
    have hx_sum : x = ∑ i, ⟨(c i).1, ctx.hAloc_le_Rnorm (c i).2⟩ * ctx.b i := by
      apply Subtype.ext; change x.1 = (Subalgebra.val ctx.R_norm) (∑ i, _)
      rw [map_sum]; exact hc
    rw [hx_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hψ_Aloc (c i), map_mul, map_mul]
  let phiC0 : ctx.C0 →+* ctx.bd.Kt :=
    { toFun := eval_fn
      map_one' := by
        have h1 := heval_Rnorm (1 : ctx.R_norm)
        simpa [map_one] using h1
      map_zero' := by
        rw [heval_eq 0 0 (by simp)]
        simp
      map_add' := fun x y => by
        rw [heval_eq (x + y) (coordC0 x + coordC0 y) (by
          change x.1 + y.1 = ∑ i, ((coordC0 x i).1 + (coordC0 y i).1) * (ctx.b i).1
          rw [hcoordC0 x, hcoordC0 y, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring)]
        dsimp only [eval_fn]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add, add_mul]
      map_mul' := fun x y => by
        choose m hm using fun i j : Fin ctx.r => ctx.hb_span (ctx.b i * ctx.b j)
        have hmul_c : (x * y).1 = ∑ k,
            (∑ i, ∑ j, coordC0 x i * coordC0 y j * ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ : ctx.bd.V0).1 *
              (ctx.b k).1 := by
          change x.1 * y.1 = _
          rw [hcoordC0 x, hcoordC0 y]
          calc (∑ i, (coordC0 x i).1 * (ctx.b i).1) * (∑ j, (coordC0 y j).1 * (ctx.b j).1)
              = ∑ i, ∑ j, (coordC0 x i).1 * (coordC0 y j).1 * (ctx.b i * ctx.b j).1 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
                  change (coordC0 x i).1 * (ctx.b i).1 * ((coordC0 y j).1 * (ctx.b j).1) =
                    (coordC0 x i).1 * (coordC0 y j).1 * ((ctx.b i).1 * (ctx.b j).1); ring
            _ = ∑ i, ∑ j, ∑ k, (coordC0 x i).1 * (coordC0 y j).1 * (m i j k).1 * (ctx.b k).1 := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hm i j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ k, (∑ i, ∑ j, (coordC0 x i).1 * (coordC0 y j).1 * (m i j k).1) * (ctx.b k).1 := by
                conv_lhs => enter [2, i]; rw [Finset.sum_comm]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
            _ = _ := by
                refine Finset.sum_congr rfl fun k _ => ?_
                congr 1; symm
                change (Subalgebra.val ctx.bd.V0) (∑ i, _) = _
                rw [map_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_sum]; rfl
        rw [heval_eq (x * y) _ hmul_c]
        have hm_phi : ∀ i j : Fin ctx.r,
            algebraMap C ctx.bd.Kt (φ (ctx.b i)) * algebraMap C ctx.bd.Kt (φ (ctx.b j)) =
            ∑ k, ψ ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k)) := by
          intro i j
          have hb_eq : ctx.b i * ctx.b j = ∑ k, ⟨(m i j k).1, ctx.hAloc_le_Rnorm (m i j k).2⟩ * ctx.b k := by
            apply Subtype.ext; change (ctx.b i * ctx.b j).1 = (Subalgebra.val ctx.R_norm) (∑ k, _)
            rw [map_sum]; exact hm i j
          rw [← map_mul, ← map_mul, hb_eq, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hψ_Aloc (m i j k), map_mul, map_mul]
        dsimp only [eval_fn]
        calc ∑ k, ψ (∑ i, ∑ j, coordC0 x i * coordC0 y j * ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩) *
              algebraMap C ctx.bd.Kt (φ (ctx.b k))
            = ∑ k, ∑ i, ∑ j, ψ (coordC0 x i) * ψ (coordC0 y j) *
                ψ ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by simp only [map_mul]
          _ = ∑ i, ∑ j, ψ (coordC0 x i) * ψ (coordC0 y j) *
                (∑ k, ψ ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ i, ∑ j, (ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))) *
                (ψ (coordC0 y j) * algebraMap C ctx.bd.Kt (φ (ctx.b j))) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← hm_phi i j]; ring
          _ = (∑ i, ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))) *
              (∑ j, ψ (coordC0 y j) * algebraMap C ctx.bd.Kt (φ (ctx.b j))) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum] }

  let N' : Ideal ctx.C0 := RingHom.ker phiC0
  have hN'_prime : N'.IsPrime := RingHom.ker_isPrime phiC0
  have hN'_inter : N'.comap (Subalgebra.inclusion ctx.hRnorm_le_C0).toRingHom = M' := by
    ext x
    change phiC0 ⟨x.1, ctx.hRnorm_le_C0 x.2⟩ = 0 ↔ x ∈ M'
    change eval_fn ⟨x.1, ctx.hRnorm_le_C0 x.2⟩ = 0 ↔ x ∈ M'
    rw [heval_Rnorm x, map_eq_zero_iff _ (algebraMap C ctx.bd.Kt).injective, ← hφ_ker]
    rfl
  let : Algebra ctx.C0 ctx.B0 := (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom.toAlgebra
  have hC0_B0_int : Algebra.IsIntegral ctx.C0 ctx.B0 := Algebra.isIntegral_def.mpr fun x => by
    obtain ⟨p, hp_mon, hp_ev⟩ := (ctx.hB0_iff x.1).mp x.2
    refine ⟨p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom, hp_mon.map _, Subtype.ext ?_⟩
    change (Subalgebra.val ctx.B0).toRingHom
      (Polynomial.eval₂ (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom x
        (p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom)) = 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]; exact hp_ev
  have hbot_le : (⊥ : Ideal ctx.B0).under ctx.C0 ≤ N' := by
    intro x hx
    have hx0 : (⟨x.1, ctx.hC0_le_B0 x.2⟩ : ctx.B0) = 0 := Ideal.mem_bot.mp hx
    have hx0' : x = 0 := Subtype.ext (congr_arg (fun z : ctx.B0 => z.1) hx0)
    rw [hx0']; exact N'.zero_mem
  obtain ⟨w', _, hw'_prime, hw'_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral N' (⊥ : Ideal ctx.B0) hbot_le
  have hw'_ne_bot : w' ≠ ⊥ := by
    intro hbot
    have hu_N' : (⟨D.u, ctx.hRnorm_le_C0 ctx.u_mem_Rnorm⟩ : ctx.C0) ∈ N' := by
      have : (⟨D.u, ctx.u_mem_Rnorm⟩ : ctx.R_norm) ∈ N'.comap (Subalgebra.inclusion ctx.hRnorm_le_C0).toRingHom :=
        hN'_inter.symm ▸ huR_M'
      exact this
    have hu_w' : (⟨D.u, ctx.hC0_le_B0 (ctx.hRnorm_le_C0 ctx.u_mem_Rnorm)⟩ : ctx.B0) ∈ w' := by
      have : (⟨D.u, ctx.hRnorm_le_C0 ctx.u_mem_Rnorm⟩ : ctx.C0) ∈ w'.under ctx.C0 := hw'_over.symm ▸ hu_N'
      exact this
    rw [hbot, Ideal.mem_bot] at hu_w'
    exact D.u_ne_zero (congr_arg Subtype.val hu_w')
  have hqE_le_w' : ctx.qE ≤ w'.comap (Subalgebra.inclusion ctx.hR0_le_B0).toRingHom := by
    intro x hx
    have hxM' : (⟨x.1, ctx.hR0_le_Rnorm x.2⟩ : ctx.R_norm) ∈ M' := hqE_le hx
    have hxN' : (⟨x.1, ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm x.2)⟩ : ctx.C0) ∈ N' := by
      rw [← hN'_inter] at hxM'; exact hxM'
    have hx_under : (⟨x.1, ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm x.2)⟩ : ctx.C0) ∈ w'.under ctx.C0 :=
      hw'_over.symm ▸ hxN'
    exact hx_under
  have hw'_eq_wE : w' = ctx.wE := ctx.unique_B0_ext_eq_E w' hw'_ne_bot hqE_le_w'
  ext x
  have h1 : x ∈ M' ↔ (⟨x.1, ctx.hRnorm_le_C0 x.2⟩ : ctx.C0) ∈ N' := by
    rw [← hN'_inter]; rfl
  have h2 : (⟨x.1, ctx.hRnorm_le_C0 x.2⟩ : ctx.C0) ∈ N' ↔
      (⟨x.1, ctx.hC0_le_B0 (ctx.hRnorm_le_C0 x.2)⟩ : ctx.B0) ∈ w' := by
    rw [← hw'_over]; rfl
  rw [h1, h2, hw'_eq_wE, ctx.hwE_eq, ctx.hM1_eq]
  rfl
theorem O_QE_eq_R1 (ctx : BlowupNormContext S E S' H' D) : ctx.O_QE = ctx.R1 := by
  have : ctx.qE.IsPrime := ctx.hqE_max.isPrime
  have : ctx.M1.IsPrime := ctx.hM1_max.isPrime
  have : ctx.m0.IsPrime := ctx.hm0_max.isPrime
  have hlocOQE : IsLocalRing ctx.O_QE := ctx.hOQE ▸ locSubalgebra_isLocalRing ctx.R0 ctx.qE
  have hlocR1 : IsLocalRing ctx.R1 := ctx.hR1_isLocalRing
  have hlocAloc : IsLocalRing ctx.Aloc := ctx.hAloc ▸ locSubalgebra_isLocalRing ctx.A0 ctx.m0

  let S_loc : Subalgebra C K :=
    { carrier := {x : K | ∃ (a : ctx.R_norm) (t : ctx.R0), t ∉ ctx.qE ∧ x = a.1 / t.1}
      zero_mem' := ⟨0, 1, fun h1 => ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by simp⟩
      one_mem' := ⟨1, 1, fun h1 => ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by simp⟩
      add_mem' := by
        rintro _ _ ⟨a1, t1, ht1, rfl⟩ ⟨a2, t2, ht2, rfl⟩
        have ht10 : t1.1 ≠ 0 := fun h0 => ht1 (by rw [show t1 = 0 from Subtype.ext h0]; exact ctx.qE.zero_mem)
        have ht20 : t2.1 ≠ 0 := fun h0 => ht2 (by rw [show t2 = 0 from Subtype.ext h0]; exact ctx.qE.zero_mem)
        refine ⟨a1 * ⟨t2.1, ctx.hR0_le_Rnorm t2.2⟩ + a2 * ⟨t1.1, ctx.hR0_le_Rnorm t1.2⟩,
          t1 * t2, ctx.hqE_max.isPrime.mul_notMem ht1 ht2, ?_⟩
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul]; field_simp [ht10, ht20]
      mul_mem' := by
        rintro _ _ ⟨a1, t1, ht1, rfl⟩ ⟨a2, t2, ht2, rfl⟩
        exact ⟨a1 * a2, t1 * t2, ctx.hqE_max.isPrime.mul_notMem ht1 ht2, by simp only [Subalgebra.coe_mul]; ring⟩
      algebraMap_mem' := fun c => ⟨algebraMap C ctx.R_norm c, 1,
        fun h1 => ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by simp⟩ }
  have hOQE_le_Sloc : ctx.O_QE ≤ S_loc := by
    rintro x hx
    obtain ⟨a, t, ht, rfl⟩ := show x ∈ locSubalgebra ctx.R0 ctx.qE from ctx.hOQE ▸ hx
    exact ⟨⟨a.1, ctx.hR0_le_Rnorm a.2⟩, t, ht, rfl⟩
  have hRnorm_le_Sloc : ctx.R_norm ≤ S_loc := fun x hx =>
    ⟨⟨x, hx⟩, 1, fun h1 => ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by simp⟩
  have hSloc_le_R1 : S_loc ≤ ctx.R1 := by
    rintro x ⟨a, t, ht, rfl⟩
    have ht_notM1 : (⟨t.1, ctx.hR0_le_Rnorm t.2⟩ : ctx.R_norm) ∉ ctx.M1 := fun hm =>
      ht (by rw [ctx.hqE_eq]; rw [ctx.hM1_eq] at hm; exact hm)
    exact ctx.hR1 ▸ ⟨a, ⟨t.1, ctx.hR0_le_Rnorm t.2⟩, ht_notM1, rfl⟩
  let : Algebra ctx.O_QE S_loc := (Subalgebra.inclusion hOQE_le_Sloc).toRingHom.toAlgebra
  have hSloc_span : ∀ x : S_loc, ∃ c : Fin ctx.r → ctx.O_QE,
      x = ∑ i, c i • (⟨(ctx.b i).1, hRnorm_le_Sloc (ctx.b i).2⟩ : S_loc) := by
    rintro ⟨x, a, t, ht, rfl⟩
    obtain ⟨ca, hca⟩ := ctx.hb_span a
    refine ⟨fun i => ⟨(ca i).1 / t.1, by
      rw [div_eq_mul_inv]
      exact ctx.O_QE.mul_mem (ctx.hAloc_le_OQE (ca i).2)
        (show t.1⁻¹ ∈ ctx.O_QE from ctx.hOQE ▸ ⟨1, t, ht, by simp [one_div]⟩)⟩, ?_⟩
    apply Subtype.ext
    change a.1 / t.1 = (Subalgebra.val S_loc) (∑ i, _)
    rw [map_sum, hca, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by
      change (ca i).1 * (ctx.b i).1 * t.1⁻¹ = ((ca i).1 / t.1) * (ctx.b i).1; ring
  have hSloc_fin : Module.Finite ctx.O_QE S_loc :=
    ⟨⟨Finset.univ.image (fun i : Fin ctx.r =>
      (⟨(ctx.b i).1, hRnorm_le_Sloc (ctx.b i).2⟩ : S_loc)), by
        rw [eq_top_iff]; intro x _
        obtain ⟨c, rfl⟩ := hSloc_span x
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩⟩
  have hSloc_int_OQE : (Subalgebra.inclusion hOQE_le_Sloc).toRingHom.IsIntegral :=
    fun x => Algebra.IsIntegral.isIntegral (R := ctx.O_QE) x
  have hR1_le_Sloc : ctx.R1 ≤ S_loc := by
    intro x hx
    obtain ⟨a, s, hs_notM1, rfl⟩ := show x ∈ locSubalgebra ctx.R_norm ctx.M1 from ctx.hR1 ▸ hx
    have hs_unit : IsUnit (⟨s.1, hRnorm_le_Sloc s.2⟩ : S_loc) := by
      by_contra hnu
      have hne_top : Ideal.span ({(⟨s.1, hRnorm_le_Sloc s.2⟩ : S_loc)} : Set S_loc) ≠ ⊤ :=
        fun htop => hnu (Ideal.span_singleton_eq_top.mp htop)
      obtain ⟨Q, hQ_max, hle_Q⟩ := Ideal.exists_le_maximal _ hne_top
      have hs_Q : (⟨s.1, hRnorm_le_Sloc s.2⟩ : S_loc) ∈ Q := hle_Q (Ideal.subset_span rfl)
      let M' : Ideal ctx.R_norm := Q.comap (Subalgebra.inclusion hRnorm_le_Sloc).toRingHom
      have hM'_prime : M'.IsPrime := Ideal.IsPrime.comap _
      have hQ_OQE_max : (Q.comap (Subalgebra.inclusion hOQE_le_Sloc).toRingHom).IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hSloc_int_OQE Q
      have hQ_OQE_eq : Q.comap (Subalgebra.inclusion hOQE_le_Sloc).toRingHom = maximalIdeal ctx.O_QE :=
        IsLocalRing.eq_maximalIdeal hQ_OQE_max
      have hM'_Aloc : M'.comap (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom = maximalIdeal ctx.Aloc := by
        apply le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)
        intro r hr
        have hr_mOQE : (⟨r.1, ctx.hAloc_le_OQE r.2⟩ : ctx.O_QE) ∈ maximalIdeal ctx.O_QE := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          have hinvE : r.1⁻¹ ∈ E.1 := by
            have hr0 : r.1 ≠ 0 := fun h0 => not_isUnit_zero (Subtype.ext (show (⟨r.1, ctx.hAloc_le_OQE r.2⟩ : ctx.O_QE).1 = (0 : ctx.O_QE).1 from h0) ▸ hu)
            obtain ⟨w, hw⟩ := hu
            have h1 := congr_arg Subtype.val w.mul_inv
            have h2 : w.1.1 = r.1 := congr_arg Subtype.val hw
            have hwinv : (w⁻¹ : ctx.O_QEˣ).1.1 = r.1⁻¹ := by
              apply mul_left_cancel₀ hr0; rw [mul_inv_cancel₀ hr0, ← h2]; exact h1
            rw [← hwinv]; exact ctx.hOQE_le_E (w⁻¹ : ctx.O_QEˣ).1.2
          have hr_mE : (⟨r.1, ctx.hOQE_le_E (ctx.hAloc_le_OQE r.2)⟩ : E.1) ∈ maximalIdeal E.1 := by
            obtain ⟨ra, rs, hrs_not, hr_eq⟩ := show r.1 ∈ locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ r.2
            have hra_m0 : ra ∈ ctx.m0 := by
              by_contra hra_not
              exact (IsLocalRing.mem_maximalIdeal r).mp hr (isUnit_iff_exists_inv.mpr
                ⟨⟨rs.1 / ra.1, ctx.hAloc ▸ ⟨rs, ra, hra_not, rfl⟩⟩, Subtype.ext (by
                  have hra0 : ra.1 ≠ 0 := fun h0 => hra_not (by rw [show ra = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
                  have hrs0 : rs.1 ≠ 0 := fun h0 => hrs_not (by rw [show rs = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
                  change r.1 * (rs.1 / ra.1) = 1; rw [hr_eq]; field_simp [hra0, hrs0])⟩)
            have hra_mE : (⟨ra.1, ctx.hR0_le_E (ctx.hA0_le_R0 ra.2)⟩ : E.1) ∈ maximalIdeal E.1 := by
              rw [ctx.hm0_eq, Ideal.mem_span_pair] at hra_m0
              obtain ⟨p0, q0, hpq0⟩ := hra_m0
              have hu_mE : (⟨D.u, D.u_mem_E⟩ : E.1) ∈ maximalIdeal E.1 :=
                ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw [show dvrOrd E.1 D.u = 1 from D.ordVal_u]; omega)).2
              have hv_mE : (⟨D.v, D.v_mem_E⟩ : E.1) ∈ maximalIdeal E.1 :=
                ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw [show dvrOrd E.1 D.v = 1 from D.ordVal_v]; omega)).2
              have heq : (⟨ra.1, ctx.hR0_le_E (ctx.hA0_le_R0 ra.2)⟩ : E.1) =
                  ⟨p0.1, ctx.hR0_le_E (ctx.hA0_le_R0 p0.2)⟩ * ⟨D.u, D.u_mem_E⟩ +
                  ⟨q0.1, ctx.hR0_le_E (ctx.hA0_le_R0 q0.2)⟩ * ⟨D.v, D.v_mem_E⟩ :=
                Subtype.ext (congr_arg Subtype.val hpq0).symm
              rw [heq]; exact (maximalIdeal E.1).add_mem ((maximalIdeal E.1).mul_mem_left _ hu_mE)
                ((maximalIdeal E.1).mul_mem_left _ hv_mE)
            have hrs_inv : rs.1⁻¹ ∈ E.1 := ctx.hOQE_le_E (ctx.hAloc_le_OQE (ctx.hAloc ▸ ⟨1, rs, hrs_not, by simp [one_div]⟩))
            have hprod : (⟨r.1, ctx.hOQE_le_E (ctx.hAloc_le_OQE r.2)⟩ : E.1) =
                ⟨ra.1, ctx.hR0_le_E (ctx.hA0_le_R0 ra.2)⟩ * ⟨rs.1⁻¹, hrs_inv⟩ :=
              Subtype.ext (by change r.1 = ra.1 * rs.1⁻¹; rw [hr_eq, div_eq_mul_inv])
            rw [hprod]; exact (maximalIdeal E.1).mul_mem_right _ hra_mE
          have hr0 : r.1 ≠ 0 := fun h0 => not_isUnit_zero (Subtype.ext (show (⟨r.1, ctx.hAloc_le_OQE r.2⟩ : ctx.O_QE).1 = (0 : ctx.O_QE).1 from h0) ▸ hu)
          have h1_mE : (1 : E.1) ∈ maximalIdeal E.1 := by
            have hprod : (1 : E.1) = ⟨r.1, ctx.hOQE_le_E (ctx.hAloc_le_OQE r.2)⟩ * ⟨r.1⁻¹, hinvE⟩ :=
              Subtype.ext (mul_inv_cancel₀ hr0).symm
            rw [hprod]; exact (maximalIdeal E.1).mul_mem_right _ hr_mE
          exact (maximalIdeal.isMaximal E.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mE isUnit_one)
        rw [← hQ_OQE_eq] at hr_mOQE; exact hr_mOQE
      have hAloc_Rnorm_int : (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom.IsIntegral := fun y => by
        obtain ⟨p, hp_mon, hp_ev⟩ := (ctx.hRnorm_iff y.1).mp y.2
        refine ⟨p, hp_mon, Subtype.ext ?_⟩
        change (Subalgebra.val ctx.R_norm).toRingHom
          (Polynomial.eval₂ (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom y p) = 0
        rw [Polynomial.hom_eval₂]; exact hp_ev
      have hM'_max : M'.IsMaximal :=
        Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hAloc_Rnorm_int M'
          (hM'_Aloc ▸ maximalIdeal.isMaximal ctx.Aloc)
      have hqE_le_M' : ctx.qE ≤ M'.comap (Subalgebra.inclusion ctx.hR0_le_Rnorm).toRingHom := by
        intro r hr
        have hr_mOQE : (⟨r.1, ctx.hOQE ▸ le_locSubalgebra ctx.R0 ctx.qE r.2⟩ : ctx.O_QE) ∈ maximalIdeal ctx.O_QE := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          have hu' : IsUnit (⟨r.1, le_locSubalgebra ctx.R0 ctx.qE r.2⟩ : locSubalgebra ctx.R0 ctx.qE) :=
            hu.map (Subalgebra.equivOfEq _ _ ctx.hOQE).toRingHom
          exact (mem_prime_iff_not_isUnit_locSubalgebra ctx.R0 ctx.qE r).mp hr hu'
        rw [← hQ_OQE_eq] at hr_mOQE; exact hr_mOQE
      have hM'_eq : M' = ctx.M1 := unique_maximal_Rnorm_over_qE ctx M' hqE_le_M'
      exact hs_notM1 (hM'_eq ▸ hs_Q)
    have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero
      (Subtype.ext (show (⟨s.1, hRnorm_le_Sloc s.2⟩ : S_loc).1 = (0 : S_loc).1 from h0) ▸ hs_unit)
    obtain ⟨w, hw⟩ := hs_unit
    have hwinv : (w⁻¹ : S_locˣ).1.1 = s.1⁻¹ := by
      have h1 := congr_arg Subtype.val w.mul_inv
      have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
    rw [div_eq_mul_inv, ← hwinv]
    exact S_loc.mul_mem (hRnorm_le_Sloc a.2) (w⁻¹ : S_locˣ).1.2
  have hSloc_eq_R1 : S_loc = ctx.R1 := le_antisymm hSloc_le_R1 hR1_le_Sloc

  let : Algebra ctx.O_QE ctx.R1 := (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom.toAlgebra
  have hR1_fg : (⊤ : Submodule ctx.O_QE ctx.R1).FG := by
    refine ⟨Finset.univ.image (fun i : Fin ctx.r => (⟨(ctx.b i).1, hSloc_le_R1 (hRnorm_le_Sloc (ctx.b i).2)⟩ : ctx.R1)), ?_⟩
    rw [eq_top_iff]; intro x _
    obtain ⟨c, hc⟩ := hSloc_span ⟨x.1, hSloc_eq_R1.symm ▸ x.2⟩
    have hx_eq : x = ∑ i, c i • (⟨(ctx.b i).1, hSloc_le_R1 (hRnorm_le_Sloc (ctx.b i).2)⟩ : ctx.R1) := by
      apply Subtype.ext
      have h1 := congr_arg (Subalgebra.val S_loc) hc
      change x.1 = (Subalgebra.val ctx.R1) (∑ i, _)
      rw [map_sum] at h1 ⊢
      exact h1.trans (Finset.sum_congr rfl fun i _ => rfl)
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let N : Submodule ctx.O_QE ctx.R1 := Submodule.span ctx.O_QE {(1 : ctx.R1)}
  have htop_le : (⊤ : Submodule ctx.O_QE ctx.R1) ≤ N ⊔ (maximalIdeal ctx.O_QE) • (⊤ : Submodule ctx.O_QE ctx.R1) := by
    intro x _
    obtain ⟨_, hres⟩ := ctx.R1_maximalIdeal_eq_span_uv
    obtain ⟨c, hc⟩ := hres x
    rw [Ideal.mem_span_pair] at hc
    obtain ⟨p, q, hpq⟩ := hc
    have hu_mOQE : (⟨D.u, ctx.hAloc_le_OQE ctx.u_mem_Aloc⟩ : ctx.O_QE) ∈ maximalIdeal ctx.O_QE := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have huR1 : IsUnit (⟨D.u, ctx.u_mem_R1⟩ : ctx.R1) := hu.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom
      have hu_mR1 : (⟨D.u, ctx.u_mem_R1⟩ : ctx.R1) ∈ maximalIdeal ctx.R1 := by
        rw [ctx.R1_maximalIdeal_eq_span_uv.1]; exact Ideal.subset_span (Set.mem_insert _ _)
      exact (IsLocalRing.mem_maximalIdeal _).mp hu_mR1 huR1
    have hv_mOQE : (⟨D.v, ctx.hAloc_le_OQE ctx.v_mem_Aloc⟩ : ctx.O_QE) ∈ maximalIdeal ctx.O_QE := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hv
      have hvR1 : IsUnit (⟨D.v, ctx.v_mem_R1⟩ : ctx.R1) := hv.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom
      have hv_mR1 : (⟨D.v, ctx.v_mem_R1⟩ : ctx.R1) ∈ maximalIdeal ctx.R1 := by
        rw [ctx.R1_maximalIdeal_eq_span_uv.1]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      exact (IsLocalRing.mem_maximalIdeal _).mp hv_mR1 hvR1
    have hx_eq : x = (algebraMap C ctx.O_QE c • (1 : ctx.R1)) +
        ((⟨D.u, ctx.hAloc_le_OQE ctx.u_mem_Aloc⟩ : ctx.O_QE) • p +
         (⟨D.v, ctx.hAloc_le_OQE ctx.v_mem_Aloc⟩ : ctx.O_QE) • q) := by
      apply Subtype.ext
      have h1 : p.1 * D.u + q.1 * D.v = x.1 - algebraMap C K c := congr_arg Subtype.val hpq
      change x.1 = algebraMap C K c * 1 + (D.u * p.1 + D.v * q.1)
      linear_combination -h1
    rw [hx_eq]
    refine Submodule.add_mem_sup
      (Submodule.smul_mem N _ (Submodule.subset_span rfl))
      (Submodule.add_mem _ (Submodule.smul_mem_smul hu_mOQE Submodule.mem_top)
        (Submodule.smul_mem_smul hv_mOQE Submodule.mem_top))
  have hIjac : maximalIdeal ctx.O_QE ≤ Ring.jacobson ctx.O_QE :=
    (IsLocalRing.ringJacobson_eq_maximalIdeal (R := ctx.O_QE)).ge
  have htop_le_N : (⊤ : Submodule ctx.O_QE ctx.R1) ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson hR1_fg hIjac htop_le
  apply le_antisymm ctx.hOQE_le_R1
  intro x hx
  have hxN : (⟨x, hx⟩ : ctx.R1) ∈ N := htop_le_N Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hxN
  obtain ⟨r, hr⟩ := hxN
  have hval : r.1 = x := by
    have h1 : (r • (1 : ctx.R1)).1 = x := congr_arg Subtype.val hr
    change r.1 * 1 = x at h1
    simpa using h1
  exact hval ▸ r.2
lemma O_QE_le_closedPt_on_E (ctx : BlowupNormContext S E S' H' D)
    {P : S.toProjModel.ClosedPt} (hPE : P.onDiv E) :
    ctx.O_QE ≤ P.1 := by
  have : ctx.qE.IsPrime := ctx.hqE_max.isPrime
  have hR0_le_P : ctx.R0 ≤ P.1 := by
    rw [ctx.hR0]; change Algebra.adjoin C _ ≤ P.1; rw [Algebra.adjoin_le_iff]
    rintro _ ⟨α, rfl⟩
    obtain ⟨u0, hu0⟩ := D.h_s0_E P hPE
    have hs0_ne0 : S'.coords 0 / localDivEq S P H' ≠ 0 :=
      div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S P H')
    have hu0_inv : (u0⁻¹ : P.1ˣ).1.1 = (S'.coords 0 / localDivEq S P H')⁻¹ := by
      have h1 := congr_arg Subtype.val u0.mul_inv
      have h2 : u0.1.1 = S'.coords 0 / localDivEq S P H' := congr_arg Subtype.val hu0
      apply mul_left_cancel₀ hs0_ne0; rw [mul_inv_cancel₀ hs0_ne0, ← h2]; exact h1
    have heq : S'.coords α / S'.coords 0 = (S'.coords α / localDivEq S P H') * (u0⁻¹ : P.1ˣ).1.1 := by
      rw [hu0_inv]; field_simp [localDivEq_ne_zero S P H', S'.coords_ne_zero 0]
    dsimp only; rw [heq]
    exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem α)) (u0⁻¹ : P.1ˣ).1.2
  have hmP_qE : (maximalIdeal P.1).comap (Subalgebra.inclusion hR0_le_P).toRingHom = ctx.qE := by
    have hle : ctx.qE ≤ (maximalIdeal P.1).comap (Subalgebra.inclusion hR0_le_P).toRingHom := by
      intro x hx
      rw [ctx.hqE_eq] at hx
      change (⟨x.1, hR0_le_P x.2⟩ : P.1) ∈ maximalIdeal P.1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have huE : IsUnit (⟨x.1, ctx.hR0_le_E x.2⟩ : E.1) := hu.map (Subalgebra.inclusion hPE).toRingHom
      exact (IsLocalRing.mem_maximalIdeal _).mp hx huE
    exact (ctx.hqE_max.eq_of_le (Ideal.IsPrime.comap _).ne_top hle).symm
  rw [ctx.hOQE]
  rintro x ⟨a, s, hs_not, rfl⟩
  have hs_unitP : IsUnit (⟨s.1, hR0_le_P s.2⟩ : P.1) :=
    IsLocalRing.notMem_maximalIdeal.mp fun hm => hs_not (hmP_qE ▸ hm)
  have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero
    (Subtype.ext (show (⟨s.1, hR0_le_P s.2⟩ : P.1).1 = (0 : P.1).1 from h0) ▸ hs_unitP)
  obtain ⟨w, hw⟩ := hs_unitP
  have hwinv : (w⁻¹ : P.1ˣ).1.1 = s.1⁻¹ := by
    have h1 := congr_arg Subtype.val w.mul_inv
    have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
    apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
  rw [div_eq_mul_inv, ← hwinv]
  exact P.1.mul_mem (hR0_le_P a.2) (w⁻¹ : P.1ˣ).1.2
theorem exists_primeDiv_u_simple (_ctx : BlowupNormContext S E S' H' D) :
    ∃ C_u : S.toProjModel.PrimeDiv,
      C_u ≠ E ∧ D.P_u.onDiv C_u ∧
      S.ordVal C_u D.u = 1 ∧ S.ordVal C_u D.v = 0 ∧
      ∀ D' : S.toProjModel.PrimeDiv, D' ≠ E → D' ≠ C_u →
        (∃ P : S.toProjModel.ClosedPt, P.onDiv D' ∧ P.onDiv E) →
        S.ordVal D' D.u = 0 := by

  have ha_rel : ∀ (P : S.toProjModel.ClosedPt) (hPE : P.onDiv E),
      let a_P : P.1 := ⟨S'.coords 1 / (localDivEq S P H' * (localEq S P E).1), D.h_s1_mem P hPE⟩
      a_P ≠ 0 ∧ S.ordVal E a_P.1 = 0 ∧
        ∀ D' : S.toProjModel.PrimeDiv, D' ≠ E → P.onDiv D' → S.ordVal D' D.u = S.ordVal D' a_P.1 := by
    intro P hPE a_P
    have ha0 : a_P ≠ 0 := fun h0 =>
      div_ne_zero (S'.coords_ne_zero 1)
        (mul_ne_zero (localDivEq_ne_zero S P H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)))
        (congr_arg Subtype.val h0)
    have hord_aE : S.ordVal E a_P.1 = 0 := by
      have h1 := D.h1_ordE
      have hlocH := ordVal_localDivEq S P H' E hPE
      have hlocE := ordVal_localEq_self S P E hPE
      change S.ordVal E (S'.coords 1 / (localDivEq S P H' * (localEq S P E).1)) = 0
      rw [ordVal_div S E (S'.coords_ne_zero 1)
        (mul_ne_zero (localDivEq_ne_zero S P H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E))),
        ordVal_mul S E (localDivEq_ne_zero S P H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)),
        hlocH, hlocE, h1]; omega
    refine ⟨ha0, hord_aE, fun D' hD'E hPD' => ?_⟩
    obtain ⟨u0, hu0⟩ := D.h_s0_E P hPE
    have hu0_ord : S.ordVal D' (S'.coords 0 / localDivEq S P H') = 0 := by
      have huD : IsUnit (⟨u0.1.1, hPD' u0.1.2⟩ : D'.1) := u0.isUnit.map (Subalgebra.inclusion hPD').toRingHom
      have hval : S'.coords 0 / localDivEq S P H' = u0.1.1 := (congr_arg Subtype.val hu0).symm
      rw [hval]
      exact (dvrOrd_eq_zero_iff_unit D'.1 (Subtype.coe_ne_coe.mpr u0.ne_zero)).mpr ⟨hPD' u0.1.2, huD⟩
    have hlocE_ord : S.ordVal D' (localEq S P E).1 = 0 := ordVal_localEq_ne S P hPD' hD'E.symm
    have hdu_eq : D.u = a_P.1 * (localEq S P E).1 / (S'.coords 0 / localDivEq S P H') := by
      change S'.coords 1 / S'.coords 0 =
        (S'.coords 1 / (localDivEq S P H' * (localEq S P E).1)) * (localEq S P E).1 /
          (S'.coords 0 / localDivEq S P H')
      field_simp [S'.coords_ne_zero 0, localDivEq_ne_zero S P H', localEq_val_ne_zero S P E]
    rw [hdu_eq, ordVal_div S D'
      (mul_ne_zero (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)))
      (div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S P H')),
      ordVal_mul S D' (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)),
      hlocE_ord, hu0_ord, add_zero, sub_zero]

  let aPu : D.P_u.1 := ⟨S'.coords 1 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1), D.h_s1_mem D.P_u D.hPuE⟩
  obtain ⟨haPu0, haPu_ordE, haPu_D⟩ := ha_rel D.P_u D.hPuE
  let T : Finset S.toProjModel.PrimeDiv :=
    ((S.principalDiv_finite_support (Subtype.coe_ne_coe.mpr haPu0)).toFinset).filter fun D' => D.P_u.onDiv D'
  have hsum1 : ∑ D' ∈ T, S.ordVal D' aPu.1 * (localInter S D.P_u D' E : ℤ) = 1 := by
    have h1 := SurfaceInter7000.localInterLength_eq_sum_ordVal S D.P_u E D.hPuE haPu0 haPu_ordE T
      (fun D' hPD' hord => Finset.mem_filter.mpr
        ⟨(S.principalDiv_finite_support (Subtype.coe_ne_coe.mpr haPu0)).mem_toFinset.mpr hord, hPD'⟩)
    rw [D.h_s1_Pu] at h1
    exact h1.symm
  have hterm_nn : ∀ D' ∈ T, 0 ≤ S.ordVal D' aPu.1 * (localInter S D.P_u D' E : ℤ) := fun D' hD' => by
    have hPD' : D.P_u.onDiv D' := (Finset.mem_filter.mp hD').2
    have hord_nn : 0 ≤ S.ordVal D' aPu.1 :=
      (dvrOrd_nonneg_iff D'.1 (Subtype.coe_ne_coe.mpr haPu0)).mpr (hPD' aPu.2)
    exact mul_nonneg hord_nn (Nat.cast_nonneg _)
  have hex_pos : ∃ C_u ∈ T, 0 < S.ordVal C_u aPu.1 * (localInter S D.P_u C_u E : ℤ) := by
    by_contra hall; push Not at hall
    have h0 : ∑ D' ∈ T, S.ordVal D' aPu.1 * (localInter S D.P_u D' E : ℤ) = 0 :=
      Finset.sum_eq_zero fun D' hD' => le_antisymm (hall D' hD') (hterm_nn D' hD')
    omega
  obtain ⟨C_u, hCu_T, hCu_pos⟩ := hex_pos
  have hCu_Pu : D.P_u.onDiv C_u := (Finset.mem_filter.mp hCu_T).2
  have hCu_ne_E : C_u ≠ E := fun hEq => by
    rw [hEq, haPu_ordE, zero_mul] at hCu_pos; omega
  have hCu_term_le1 : S.ordVal C_u aPu.1 * (localInter S D.P_u C_u E : ℤ) ≤ 1 := by
    rw [← hsum1]
    exact Finset.single_le_sum hterm_nn hCu_T
  have hCu_term_eq1 : S.ordVal C_u aPu.1 * (localInter S D.P_u C_u E : ℤ) = 1 := by omega
  have hCu_ord_pos : 0 < S.ordVal C_u aPu.1 := by
    have h1 : 0 ≤ S.ordVal C_u aPu.1 :=
      (dvrOrd_nonneg_iff C_u.1 (Subtype.coe_ne_coe.mpr haPu0)).mpr (hCu_Pu aPu.2)
    by_contra hle; have h0 : S.ordVal C_u aPu.1 = 0 := by omega
    rw [h0, zero_mul] at hCu_term_eq1; omega
  have hCu_inter_pos : 0 < localInter S D.P_u C_u E :=
    (localInter_pos_iff S D.P_u hCu_ne_E).mpr ⟨hCu_Pu, D.hPuE⟩
  have hCu_ord_a : S.ordVal C_u aPu.1 = 1 := by nlinarith
  have hCu_ord_u : S.ordVal C_u D.u = 1 := by rw [haPu_D C_u hCu_ne_E hCu_Pu, hCu_ord_a]

  have hCu_ord_v : S.ordVal C_u D.v = 0 := by
    have hunit2 := D.h_s2_Pu
    have hunit0 := D.h_s0_E D.P_u D.hPuE
    obtain ⟨w2, hw2⟩ := hunit2
    obtain ⟨w0, hw0⟩ := hunit0
    have hw2_ord : S.ordVal C_u (S'.coords 2 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1)) = 0 := by
      have huD : IsUnit (⟨w2.1.1, hCu_Pu w2.1.2⟩ : C_u.1) := w2.isUnit.map (Subalgebra.inclusion hCu_Pu).toRingHom
      have hval : S'.coords 2 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1) = w2.1.1 :=
        (congr_arg Subtype.val hw2).symm
      rw [hval]
      exact (dvrOrd_eq_zero_iff_unit C_u.1 (Subtype.coe_ne_coe.mpr w2.ne_zero)).mpr ⟨hCu_Pu w2.1.2, huD⟩
    have hw0_ord : S.ordVal C_u (S'.coords 0 / localDivEq S D.P_u H') = 0 := by
      have huD : IsUnit (⟨w0.1.1, hCu_Pu w0.1.2⟩ : C_u.1) := w0.isUnit.map (Subalgebra.inclusion hCu_Pu).toRingHom
      have hval : S'.coords 0 / localDivEq S D.P_u H' = w0.1.1 := (congr_arg Subtype.val hw0).symm
      rw [hval]
      exact (dvrOrd_eq_zero_iff_unit C_u.1 (Subtype.coe_ne_coe.mpr w0.ne_zero)).mpr ⟨hCu_Pu w0.1.2, huD⟩
    have hlocE_ord : S.ordVal C_u (localEq S D.P_u E).1 = 0 := ordVal_localEq_ne S D.P_u hCu_Pu hCu_ne_E.symm
    have hdv_eq : D.v = (S'.coords 2 / (localDivEq S D.P_u H' * (localEq S D.P_u E).1)) *
        (localEq S D.P_u E).1 / (S'.coords 0 / localDivEq S D.P_u H') := by
      change S'.coords 2 / S'.coords 0 = _
      field_simp [S'.coords_ne_zero 0, localDivEq_ne_zero S D.P_u H',
        localEq_val_ne_zero S D.P_u E]
    rw [hdv_eq, ordVal_div S C_u
      (mul_ne_zero (div_ne_zero (S'.coords_ne_zero 2)
          (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E))))
        (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E)))
      (div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S D.P_u H')),
      ordVal_mul S C_u (div_ne_zero (S'.coords_ne_zero 2)
          (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E))))
        (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E)),
      hw2_ord, hlocE_ord, hw0_ord, add_zero, sub_zero]
  refine ⟨C_u, hCu_ne_E, hCu_Pu, hCu_ord_u, hCu_ord_v, fun D' hD'E hD'Cu ⟨P, hPD', hPE⟩ => ?_⟩
  by_cases hPu : P = D.P_u
  · subst hPu
    rw [haPu_D D' hD'E hPD']
    by_cases hD'T : D' ∈ T
    · have hsum_rest : S.ordVal D' aPu.1 * (localInter S D.P_u D' E : ℤ) +
          S.ordVal C_u aPu.1 * (localInter S D.P_u C_u E : ℤ) ≤ 1 := by
        rw [← hsum1]
        have hpair : ({D', C_u} : Finset S.toProjModel.PrimeDiv) ⊆ T := by
          intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
          · exact hD'T
          · rw [Finset.mem_singleton.mp hX]; exact hCu_T
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun X hXT _ => hterm_nn X hXT)
        rw [Finset.sum_pair hD'Cu] at hle; exact hle
      have hD'_nn : 0 ≤ S.ordVal D' aPu.1 * (localInter S D.P_u D' E : ℤ) := hterm_nn D' hD'T
      have hD'_zero : S.ordVal D' aPu.1 * (localInter S D.P_u D' E : ℤ) = 0 := by omega
      have hposI : (0 : ℤ) < (localInter S D.P_u D' E : ℤ) :=
        Nat.cast_pos.mpr ((localInter_pos_iff S D.P_u hD'E).mpr ⟨hPD', D.hPuE⟩)
      exact (mul_eq_zero.mp hD'_zero).resolve_right (ne_of_gt hposI)
    · by_contra hne0
      exact hD'T (Finset.mem_filter.mpr ⟨(S.principalDiv_finite_support (Subtype.coe_ne_coe.mpr haPu0)).mem_toFinset.mpr hne0, hPD'⟩)
  · obtain ⟨haP0, _, haP_D⟩ := ha_rel P hPE
    rw [haP_D D' hD'E hPD']
    obtain ⟨w, hw⟩ := D.h_s1_E P hPE hPu
    have huD : IsUnit (⟨w.1.1, hPD' w.1.2⟩ : D'.1) := w.isUnit.map (Subalgebra.inclusion hPD').toRingHom
    have hval : S'.coords 1 / (localDivEq S P H' * (localEq S P E).1) = w.1.1 :=
      (congr_arg Subtype.val hw).symm
    change S.ordVal D' (S'.coords 1 / (localDivEq S P H' * (localEq S P E).1)) = 0
    rw [hval]
    exact (dvrOrd_eq_zero_iff_unit D'.1 (Subtype.coe_ne_coe.mpr w.ne_zero)).mpr ⟨hPD' w.1.2, huD⟩
lemma height_one_lt_maximalIdeal_R1 (ctx : BlowupNormContext S E S' H' D)
    (p : Ideal ctx.R1) [hp_prime : p.IsPrime] (hp_ht : p.height = 1) :
    have : IsLocalRing ctx.R1 := ctx.hR1_isLocalRing
    p < maximalIdeal ctx.R1 := by
  intro hlocR1
  obtain ⟨C_u, _, hPu_Cu, hord_u, hord_v, _⟩ := exists_primeDiv_u_simple ctx
  have hR1_le_Cu : ctx.R1 ≤ C_u.1 :=
    le_trans (le_trans (O_QE_eq_R1 ctx).symm.le (O_QE_le_closedPt_on_E ctx D.hPuE)) hPu_Cu
  let p_u : Ideal ctx.R1 := (maximalIdeal C_u.1).comap (Subalgebra.inclusion hR1_le_Cu).toRingHom
  have hpu_prime : p_u.IsPrime := Ideal.IsPrime.comap _
  have hpu_ne_bot : p_u ≠ ⊥ := fun hbot => by
    have hu_pu : (⟨D.u, ctx.u_mem_R1⟩ : ctx.R1) ∈ p_u :=
      ((dvrOrd_pos_iff C_u.1 D.u_ne_zero).mp (by rw [show dvrOrd C_u.1 D.u = 1 from hord_u]; omega)).2
    rw [hbot, Ideal.mem_bot] at hu_pu
    exact D.u_ne_zero (congr_arg Subtype.val hu_pu)
  have hv_not_pu : (⟨D.v, ctx.v_mem_R1⟩ : ctx.R1) ∉ p_u := by
    intro hv_pu
    have hpos : 0 < dvrOrd C_u.1 D.v :=
      (dvrOrd_pos_iff C_u.1 D.v_ne_zero).mpr ⟨hR1_le_Cu ctx.v_mem_R1, hv_pu⟩
    change 0 < S.ordVal C_u D.v at hpos; omega
  have hv_max : (⟨D.v, ctx.v_mem_R1⟩ : ctx.R1) ∈ maximalIdeal ctx.R1 := by
    rw [ctx.R1_maximalIdeal_eq_span_uv.1]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hpu_lt_max : p_u < maximalIdeal ctx.R1 :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpu_prime.ne_top) fun hEq => hv_not_pu (hEq ▸ hv_max)
  have hmax_ht_ge2 : (2 : ℕ∞) ≤ (maximalIdeal ctx.R1).height := by
    have hbot_lt : (⊥ : Ideal ctx.R1) < p_u := bot_lt_iff_ne_bot.mpr hpu_ne_bot
    have h1 : (1 : ℕ∞) ≤ p_u.height := by
      have h0 := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
      exact le_trans (by simp) h0
    exact le_trans (add_le_add h1 (le_refl (1 : ℕ∞))) (Ideal.height_add_one_le_of_lt_of_isPrime hpu_lt_max)
  refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp_prime.ne_top) fun hEq => ?_
  rw [hEq] at hp_ht
  rw [hp_ht] at hmax_ht_ge2
  exact absurd hmax_ht_ge2 (by decide)
private lemma hR1_isIntegrallyClosed (ctx : BlowupNormContext S E S' H' D) :
    IsIntegrallyClosed ctx.R1 := by
  have : ctx.M1.IsPrime := ctx.hM1_max.isPrime
  have : IsIntegrallyClosed ctx.R_norm := ctx.hRnorm_ic
  let L1 : Subalgebra C K := locSubalgebra ctx.R_norm ctx.M1
  let : Algebra ctx.R_norm L1 := (Subalgebra.inclusion (le_locSubalgebra ctx.R_norm ctx.M1)).toRingHom.toAlgebra
  have : IsLocalization.AtPrime L1 ctx.M1 := locSubalgebra_isLocalization ctx.R_norm ctx.M1
  have hL1_ic : IsIntegrallyClosed L1 :=
    isIntegrallyClosed_of_isLocalization (R := ctx.R_norm) (S := L1)
      ctx.M1.primeCompl ctx.M1.primeCompl_le_nonZeroDivisors
  exact ctx.hR1.symm ▸ hL1_ic
private lemma locSubalgebra_R1_height_one_isDVR (ctx : BlowupNormContext S E S' H' D)
    (p : Ideal ctx.R1) [hp_prime : p.IsPrime] (hp_ht : p.height = 1) :
    IsDiscreteValuationRing (locSubalgebra ctx.R1 p) ∧
      IsFractionRing (locSubalgebra ctx.R1 p) K := by
  have : ctx.M1.IsPrime := ctx.hM1_max.isPrime
  have : IsNoetherianRing ctx.R_norm := ctx.hRnorm_noeth
  have hR1_noeth : IsNoetherianRing ctx.R1 := ctx.hR1 ▸ locSubalgebra_isNoetherianRing ctx.R_norm ctx.M1
  have hR1_ic : IsIntegrallyClosed ctx.R1 := hR1_isIntegrallyClosed ctx
  have hR1_frac : IsFractionRing ctx.R1 K := by
    have : IsFractionRing ctx.R0 K := ctx.hR0 ▸ S'.affineChart_isFractionRing 0
    have : ctx.qE.IsPrime := ctx.hqE_max.isPrime
    have : IsFractionRing ctx.O_QE K := ctx.hOQE ▸ locSubalgebra_isFractionRing ctx.R0 ctx.qE
    exact (O_QE_eq_R1 ctx) ▸ this
  let O_p : Subalgebra C K := locSubalgebra ctx.R1 p
  have hOp_local : IsLocalRing O_p := locSubalgebra_isLocalRing ctx.R1 p
  have hOp_noeth : IsNoetherianRing O_p := locSubalgebra_isNoetherianRing ctx.R1 p
  have hOp_frac : IsFractionRing O_p K := locSubalgebra_isFractionRing ctx.R1 p
  let : Algebra ctx.R1 O_p := (Subalgebra.inclusion (le_locSubalgebra ctx.R1 p)).toRingHom.toAlgebra
  have hOp_isLoc : IsLocalization.AtPrime O_p p := locSubalgebra_isLocalization ctx.R1 p
  have hOp_ic : IsIntegrallyClosed O_p :=
    isIntegrallyClosed_of_isLocalization (R := ctx.R1) (S := O_p) p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hp_ne_bot : p ≠ ⊥ := fun hbot => by
    rw [hbot, Ideal.height_eq_zero_iff.mpr ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ => bot_le⟩] at hp_ht
    exact zero_ne_one hp_ht
  have hmax_ne_bot : maximalIdeal O_p ≠ ⊥ := fun hbot => by
    obtain ⟨a, ha_p, ha0⟩ : ∃ a ∈ p, a ≠ 0 := by
      by_contra h; push Not at h
      exact hp_ne_bot (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (h x hx))
    have ha_max : (⟨a.1, le_locSubalgebra ctx.R1 p a.2⟩ : O_p) ∈ maximalIdeal O_p := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact (mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p a).mp ha_p
    rw [hbot, Ideal.mem_bot] at ha_max
    exact ha0 (Subtype.ext (congr_arg (fun z : O_p => z.1) ha_max))
  have hnot_field : ¬ IsField O_p := fun hf =>
    hmax_ne_bot (IsLocalRing.isField_iff_maximalIdeal_eq.mp hf)
  have huniq_prime : ∃! q : Ideal O_p, q ≠ ⊥ ∧ q.IsPrime := by
    refine ⟨maximalIdeal O_p, ⟨hmax_ne_bot, (maximalIdeal.isMaximal O_p).isPrime⟩, ?_⟩
    rintro q ⟨hq_ne_bot, hq_prime⟩
    let q' : Ideal ctx.R1 := q.comap (Subalgebra.inclusion (le_locSubalgebra ctx.R1 p)).toRingHom
    have hq'_prime : q'.IsPrime := Ideal.IsPrime.comap _
    have hq'_le_p : q' ≤ p := fun x hx => by
      by_contra hx_not
      have hu : IsUnit (⟨x.1, le_locSubalgebra ctx.R1 p x.2⟩ : O_p) :=
        not_not.mp ((mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p x).not.mp hx_not)
      exact hq_prime.ne_top (Ideal.eq_top_of_isUnit_mem q hx hu)
    have hq'_ne_bot : q' ≠ ⊥ := fun hbot => by
      obtain ⟨y, hy_q, hy0⟩ : ∃ y ∈ q, y ≠ 0 := by
        by_contra h; push Not at h
        exact hq_ne_bot (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (h x hx))
      obtain ⟨a, s, hs, hy_eq⟩ := y.2
      have ha_q' : a ∈ q' := by
        have hprod : (⟨a.1, le_locSubalgebra ctx.R1 p a.2⟩ : O_p) =
            y * ⟨s.1, le_locSubalgebra ctx.R1 p s.2⟩ := Subtype.ext (by
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact p.zero_mem)
          change a.1 = y.1 * s.1; rw [hy_eq, div_mul_cancel₀ _ hs0])
        change (⟨a.1, le_locSubalgebra ctx.R1 p a.2⟩ : O_p) ∈ q
        rw [hprod]; exact q.mul_mem_right _ hy_q
      rw [hbot, Ideal.mem_bot] at ha_q'
      exact hy0 (Subtype.ext (by change y.1 = 0; rw [hy_eq, show a.1 = 0 from congr_arg Subtype.val ha_q', zero_div]))
    have hq'_eq_p : q' = p := by
      by_contra hne
      have hlt : q' < p := lt_of_le_of_ne hq'_le_p hne
      have hbot_lt : (⊥ : Ideal ctx.R1) < q' := bot_lt_iff_ne_bot.mpr hq'_ne_bot
      have h1 : (1 : ℕ∞) ≤ q'.height := le_trans (by simp) (Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt)
      have h2 : (2 : ℕ∞) ≤ p.height := le_trans (add_le_add h1 (le_refl (1 : ℕ∞))) (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
      rw [hp_ht] at h2; exact absurd h2 (by decide)
    apply le_antisymm (IsLocalRing.le_maximalIdeal hq_prime.ne_top)
    intro y hy
    obtain ⟨a, s, ha_p, hs_not, hy_eq⟩ := (mem_maximalIdeal_locSubalgebra_iff ctx.R1 p y).mp hy
    have ha_q : (⟨a.1, le_locSubalgebra ctx.R1 p a.2⟩ : O_p) ∈ q := by
      change a ∈ q'; rw [hq'_eq_p]; exact ha_p
    have hs_inv : (⟨s.1⁻¹, ⟨1, s, hs_not, by simp [one_div]⟩⟩ : O_p) *
        ⟨a.1, le_locSubalgebra ctx.R1 p a.2⟩ = y := Subtype.ext (by
      change s.1⁻¹ * a.1 = y.1; rw [hy_eq, div_eq_inv_mul])
    rw [← hs_inv]; exact q.mul_mem_left _ ha_q
  exact ⟨((IsDiscreteValuationRing.TFAE O_p hnot_field).out 4 1).mp
    (show IsIntegrallyClosed O_p ∧ ∃! q : Ideal O_p, q ≠ ⊥ ∧ q.IsPrime from ⟨hOp_ic, huniq_prime⟩), hOp_frac⟩
theorem height_one_prime_of_R1_is_primeDiv_meeting_E (ctx : BlowupNormContext S E S' H' D)
    (p : Ideal ctx.R1) [hp_prime : p.IsPrime] (hp_ht : p.height = 1) :
    ∃ D_p : S.toProjModel.PrimeDiv,
      D_p ≠ E ∧
      locSubalgebra ctx.R1 p = D_p.1 ∧
      ∃ P : S.toProjModel.ClosedPt, P.onDiv D_p ∧ P.onDiv E := by
  have : ctx.qE.IsPrime := ctx.hqE_max.isPrime
  have hlocR1 : IsLocalRing ctx.R1 := ctx.hR1_isLocalRing
  have hlocOQE : IsLocalRing ctx.O_QE := ctx.hOQE ▸ locSubalgebra_isLocalRing ctx.R0 ctx.qE
  have hp_lt_max : p < maximalIdeal ctx.R1 := height_one_lt_maximalIdeal_R1 ctx p hp_ht
  let O_p : Subalgebra C K := locSubalgebra ctx.R1 p
  have hOp_local : IsLocalRing O_p := locSubalgebra_isLocalRing ctx.R1 p
  obtain ⟨hOp_dvr, hOp_frac⟩ := locSubalgebra_R1_height_one_isDVR ctx p hp_ht
  have hR0_le_OQE : ctx.R0 ≤ ctx.O_QE := ctx.hOQE ▸ le_locSubalgebra ctx.R0 ctx.qE
  have hR0_le_R1 : ctx.R0 ≤ ctx.R1 := le_trans hR0_le_OQE ctx.hOQE_le_R1
  have hR0_le_Op : ctx.R0 ≤ O_p := le_trans hR0_le_R1 (le_locSubalgebra ctx.R1 p)

  let p0 : Ideal ctx.R0 := (maximalIdeal O_p).comap (Subalgebra.inclusion hR0_le_Op).toRingHom
  have hp0_prime : p0.IsPrime := Ideal.IsPrime.comap _
  have hp0_not_max : ¬ p0.IsMaximal := by
    have hp0_le_qE : p0 ≤ ctx.qE := by
      intro x hx
      have hx_p : (⟨x.1, hR0_le_R1 x.2⟩ : ctx.R1) ∈ p :=
        (mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p _).mpr ((IsLocalRing.mem_maximalIdeal _).mp hx)
      have hx_mR1 : (⟨x.1, hR0_le_R1 x.2⟩ : ctx.R1) ∈ maximalIdeal ctx.R1 := hp_lt_max.le hx_p
      have hx_mOQE : (⟨x.1, hR0_le_OQE x.2⟩ : ctx.O_QE) ∈ maximalIdeal ctx.O_QE := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (IsLocalRing.mem_maximalIdeal _).mp hx_mR1 (hu.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom)
      exact (mem_prime_iff_not_isUnit_locSubalgebra ctx.R0 ctx.qE x).mpr
        (fun hu => (IsLocalRing.mem_maximalIdeal _).mp hx_mOQE
          (hu.map (Subalgebra.equivOfEq _ _ ctx.hOQE.symm).toRingHom))
    intro hmax
    have hp0_eq_qE : p0 = ctx.qE := hmax.eq_of_le ctx.hqE_max.ne_top hp0_le_qE

    apply hp_lt_max.not_ge
    intro y hy
    have hyOQE : y.1 ∈ locSubalgebra ctx.R0 ctx.qE := ctx.hOQE ▸ ((O_QE_eq_R1 ctx).symm ▸ y.2)
    obtain ⟨a, s, hs_not, hy_eq⟩ := hyOQE
    have ha_qE : a ∈ ctx.qE := by
      by_contra ha_not
      have hy_unit : IsUnit y := isUnit_iff_exists_inv.mpr
        ⟨⟨s.1 / a.1, (O_QE_eq_R1 ctx) ▸ (ctx.hOQE ▸ ⟨s, a, ha_not, rfl⟩)⟩, Subtype.ext (by
          have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by rw [show a = 0 from Subtype.ext h0]; exact ctx.qE.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by rw [show s = 0 from Subtype.ext h0]; exact ctx.qE.zero_mem)
          change y.1 * (s.1 / a.1) = 1; rw [hy_eq]; field_simp [ha0, hs0])⟩
      exact (IsLocalRing.mem_maximalIdeal y).mp hy hy_unit
    have ha_p : (⟨a.1, hR0_le_R1 a.2⟩ : ctx.R1) ∈ p := by
      have ha_p0 : a ∈ p0 := hp0_eq_qE.symm ▸ ha_qE
      exact (mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p _).mpr ((IsLocalRing.mem_maximalIdeal _).mp ha_p0)
    have hprod : y = ⟨s.1⁻¹, (O_QE_eq_R1 ctx) ▸ (ctx.hOQE ▸ ⟨1, s, hs_not, by simp [one_div]⟩)⟩ *
        ⟨a.1, hR0_le_R1 a.2⟩ := Subtype.ext (by change y.1 = s.1⁻¹ * a.1; rw [hy_eq, div_eq_inv_mul])
    rw [hprod]; exact p.mul_mem_left _ ha_p

  have hDp_ex : ∃ D_p : S.toProjModel.PrimeDiv, O_p = D_p.1 := by
    rcases S.toProjModel.exists_unique_center_of_dvr O_p with ⟨P, hdomP⟩ | ⟨D_p, hdomD⟩
    · exfalso

      have hchart_ex : ∃ α : Fin (S'.numCoords + 1), S'.affineChart α ≤ P.1 := by
        by_cases hPE : P.onDiv E
        · exact ⟨0, ctx.hR0 ▸ le_trans hR0_le_OQE (O_QE_le_closedPt_on_E ctx hPE)⟩
        · obtain ⟨α, _, huα⟩ := D.h_bpf_off_E P hPE
          obtain ⟨uα, huα_eq⟩ := huα
          refine ⟨α, ?_⟩
          change Algebra.adjoin C _ ≤ P.1; rw [Algebra.adjoin_le_iff]
          rintro _ ⟨β, rfl⟩
          have hsα0 : S'.coords α / localDivEq S P H' ≠ 0 :=
            div_ne_zero (S'.coords_ne_zero α) (localDivEq_ne_zero S P H')
          have huα_inv : (uα⁻¹ : P.1ˣ).1.1 = (S'.coords α / localDivEq S P H')⁻¹ := by
            have h1 := congr_arg Subtype.val uα.mul_inv
            have h2 : uα.1.1 = S'.coords α / localDivEq S P H' := congr_arg Subtype.val huα_eq
            apply mul_left_cancel₀ hsα0; rw [mul_inv_cancel₀ hsα0, ← h2]; exact h1
          have heq : S'.coords β / S'.coords α = (S'.coords β / localDivEq S P H') * (uα⁻¹ : P.1ˣ).1.1 := by
            rw [huα_inv]; field_simp [localDivEq_ne_zero S P H', S'.coords_ne_zero α]
          dsimp only; rw [heq]
          exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem β)) (uα⁻¹ : P.1ˣ).1.2
      obtain ⟨α, hAα_le_P⟩ := hchart_ex
      have hAα_le_Op : S'.affineChart α ≤ O_p := le_trans hAα_le_P hdomP.1

      let mPα : Ideal (S'.affineChart α) := (maximalIdeal P.1).comap (Subalgebra.inclusion hAα_le_P).toRingHom
      have hmPα_max : mPα.IsMaximal := by
        let evα : S'.affineChart α →+* C := P.ev.toRingHom.comp (Subalgebra.inclusion hAα_le_P).toRingHom
        have hker : RingHom.ker evα = mPα := by
          ext x; exact P.ev_eq_zero_iff ⟨x.1, hAα_le_P x.2⟩
        have hsurj : Function.Surjective evα := fun c => ⟨algebraMap C _ c, by
          change P.ev (algebraMap C P.1 c) = c; exact P.ev_algebraMap c⟩
        rw [← hker]; exact RingHom.ker_isMaximal_of_surjective evα hsurj
      let pα : Ideal (S'.affineChart α) := (maximalIdeal O_p).comap (Subalgebra.inclusion hAα_le_Op).toRingHom
      have hpα_prime : pα.IsPrime := Ideal.IsPrime.comap _
      have hpα_eq_mPα : pα = mPα :=
        (hmPα_max.eq_of_le hpα_prime.ne_top fun x hx => hdomP.2 ⟨x.1, hAα_le_P x.2⟩ hx).symm
      have hpα_max : pα.IsMaximal := hpα_eq_mPα ▸ hmPα_max

      have hA0_le_Op : S'.affineChart 0 ≤ O_p := ctx.hR0 ▸ hR0_le_Op
      let p0' : Ideal (S'.affineChart 0) := (maximalIdeal O_p).comap (Subalgebra.inclusion hA0_le_Op).toRingHom
      have hp0'_prime : p0'.IsPrime := Ideal.IsPrime.comap _
      have hnot_p0' : (⟨S'.coords α / S'.coords 0, S'.ratio_mem_affineChart α 0⟩ : S'.affineChart 0) ∉ p0' := by
        intro hmem
        have h1_mOp : (1 : O_p) ∈ maximalIdeal O_p := by
          have hprod : (1 : O_p) =
              ⟨S'.coords α / S'.coords 0, hA0_le_Op (S'.ratio_mem_affineChart α 0)⟩ *
              ⟨S'.coords 0 / S'.coords α, hAα_le_Op (S'.ratio_mem_affineChart 0 α)⟩ := Subtype.ext (by
            change (1 : K) = (S'.coords α / S'.coords 0) * (S'.coords 0 / S'.coords α)
            field_simp [S'.coords_ne_zero α, S'.coords_ne_zero 0])
          rw [hprod]; exact (maximalIdeal O_p).mul_mem_right _ hmem
        exact (maximalIdeal.isMaximal O_p).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mOp isUnit_one)
      obtain ⟨hle', _, heq_loc⟩ := S'.locSubalgebra_affineChart_eq_of_mem 0 α p0' hnot_p0'

      have hp0'_loc_le_Op : locSubalgebra (S'.affineChart 0) p0' ≤ O_p := by
        rintro x ⟨a, s, hs, rfl⟩
        have hs_u : IsUnit (⟨s.1, hA0_le_Op s.2⟩ : O_p) := IsLocalRing.notMem_maximalIdeal.mp hs
        have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero
          (Subtype.ext (show (⟨s.1, hA0_le_Op s.2⟩ : O_p).1 = (0 : O_p).1 from h0) ▸ hs_u)
        obtain ⟨w, hw⟩ := hs_u
        have hwinv : (w⁻¹ : O_pˣ).1.1 = s.1⁻¹ := by
          have h1 := congr_arg Subtype.val w.mul_inv
          have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
        rw [div_eq_mul_inv, ← hwinv]
        exact O_p.mul_mem (hA0_le_Op a.2) (w⁻¹ : O_pˣ).1.2
      have : IsLocalRing (locSubalgebra (S'.affineChart 0) p0') := locSubalgebra_isLocalRing _ p0'
      have : IsLocalRing (locSubalgebra (S'.affineChart α) pα) := locSubalgebra_isLocalRing _ pα
      have hdom0 : ProjModel.IsDominatedBy (locSubalgebra (S'.affineChart 0) p0') O_p := by
        refine ⟨hp0'_loc_le_Op, fun x hx => ?_⟩
        obtain ⟨a, s, ha, hs, hx_eq⟩ := (mem_maximalIdeal_locSubalgebra_iff _ p0' x).mp hx
        have hs_u : IsUnit (⟨s.1, hA0_le_Op s.2⟩ : O_p) := IsLocalRing.notMem_maximalIdeal.mp hs
        have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero
          (Subtype.ext (show (⟨s.1, hA0_le_Op s.2⟩ : O_p).1 = (0 : O_p).1 from h0) ▸ hs_u)
        obtain ⟨w, hw⟩ := hs_u
        have hwinv : (w⁻¹ : O_pˣ).1.1 = s.1⁻¹ := by
          have h1 := congr_arg Subtype.val w.mul_inv
          have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
        have hprod : (⟨x.1, hp0'_loc_le_Op x.2⟩ : O_p) = ⟨a.1, hA0_le_Op a.2⟩ * (w⁻¹ : O_pˣ).1 :=
          Subtype.ext (by change x.1 = a.1 * (w⁻¹ : O_pˣ).1.1; rw [hx_eq, hwinv, div_eq_mul_inv])
        rw [hprod]; exact (maximalIdeal O_p).mul_mem_right _ ha
      have hdomα : ProjModel.IsDominatedBy (locSubalgebra (S'.affineChart α) pα) O_p := by
        have hleα : locSubalgebra (S'.affineChart α) pα ≤ O_p := by
          rintro x ⟨a, s, hs, rfl⟩
          have hs_u : IsUnit (⟨s.1, hAα_le_Op s.2⟩ : O_p) := IsLocalRing.notMem_maximalIdeal.mp hs
          have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero
            (Subtype.ext (show (⟨s.1, hAα_le_Op s.2⟩ : O_p).1 = (0 : O_p).1 from h0) ▸ hs_u)
          obtain ⟨w, hw⟩ := hs_u
          have hwinv : (w⁻¹ : O_pˣ).1.1 = s.1⁻¹ := by
            have h1 := congr_arg Subtype.val w.mul_inv
            have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
            apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
          rw [div_eq_mul_inv, ← hwinv]
          exact O_p.mul_mem (hAα_le_Op a.2) (w⁻¹ : O_pˣ).1.2
        refine ⟨hleα, fun x hx => ?_⟩
        obtain ⟨a, s, ha, hs, hx_eq⟩ := (mem_maximalIdeal_locSubalgebra_iff _ pα x).mp hx
        have hs_u : IsUnit (⟨s.1, hAα_le_Op s.2⟩ : O_p) := IsLocalRing.notMem_maximalIdeal.mp hs
        have hs0 : s.1 ≠ 0 := fun h0 => not_isUnit_zero
          (Subtype.ext (show (⟨s.1, hAα_le_Op s.2⟩ : O_p).1 = (0 : O_p).1 from h0) ▸ hs_u)
        obtain ⟨w, hw⟩ := hs_u
        have hwinv : (w⁻¹ : O_pˣ).1.1 = s.1⁻¹ := by
          have h1 := congr_arg Subtype.val w.mul_inv
          have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
        have hprod : (⟨x.1, hleα x.2⟩ : O_p) = ⟨a.1, hAα_le_Op a.2⟩ * (w⁻¹ : O_pˣ).1 :=
          Subtype.ext (by change x.1 = a.1 * (w⁻¹ : O_pˣ).1.1; rw [hx_eq, hwinv, div_eq_mul_inv])
        rw [hprod]; exact (maximalIdeal O_p).mul_mem_right _ ha
      have hloc_eq : locSubalgebra (S'.affineChart 0) p0' = locSubalgebra (S'.affineChart α) pα :=
        S'.center_unique_of_dominated O_p 0 α p0' pα hdom0 hdomα
      have : Algebra.FiniteType C (S'.affineChart 0) := S'.affineChart_finiteType 0
      have : Algebra.FiniteType C (S'.affineChart α) := S'.affineChart_finiteType α
      have hsurjα := (ProjModel.isMaximal_iff_residueField_surjective (S'.affineChart α) pα).mp hpα_max
      have hp0'_max : p0'.IsMaximal := by
        rw [ProjModel.isMaximal_iff_residueField_surjective (S'.affineChart 0) p0']
        let eO := Subalgebra.equivOfEq _ _ hloc_eq
        let eRes := IsLocalRing.ResidueField.mapEquiv eO.toRingEquiv
        intro y
        obtain ⟨c, hc⟩ := hsurjα (eRes y)
        refine ⟨c, eRes.injective ?_⟩
        rw [← hc]
        exact residueField_mapEquiv_algebraMap eO c
      have hp0_max : p0.IsMaximal := by
        let eR0 := Subalgebra.equivOfEq _ _ ctx.hR0
        have heq_p : p0 = p0'.comap eR0.toRingHom := by ext x; rfl
        rw [heq_p]
        exact Ideal.comap_isMaximal_of_surjective eR0.toRingHom eR0.surjective
      exact hp0_not_max hp0_max
    · exact ⟨D_p, (eq_of_dvr_le_dvr_local hdomD).symm⟩
  obtain ⟨D_p, hOp_eq_Dp⟩ := hDp_ex

  have hDp_ne_E : D_p ≠ E := by
    intro hEq
    have hOp_eq_E : O_p = E.1 := hOp_eq_Dp.trans (congr_arg Subtype.val hEq)
    apply hp_lt_max.not_ge
    intro y hy
    have hy_mE : (⟨y.1, ctx.hR1_le_E y.2⟩ : E.1) ∈ maximalIdeal E.1 := by
      have hy_uv : y ∈ Ideal.span ({⟨D.u, ctx.u_mem_R1⟩, ⟨D.v, ctx.v_mem_R1⟩} : Set ctx.R1) :=
        ctx.R1_maximalIdeal_eq_span_uv.1 ▸ hy
      rw [Ideal.mem_span_pair] at hy_uv
      obtain ⟨a, b, hab⟩ := hy_uv
      have hu_mE : (⟨D.u, D.u_mem_E⟩ : E.1) ∈ maximalIdeal E.1 :=
        ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw [show dvrOrd E.1 D.u = 1 from D.ordVal_u]; omega)).2
      have hv_mE : (⟨D.v, D.v_mem_E⟩ : E.1) ∈ maximalIdeal E.1 :=
        ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw [show dvrOrd E.1 D.v = 1 from D.ordVal_v]; omega)).2
      have heq : (⟨y.1, ctx.hR1_le_E y.2⟩ : E.1) =
          ⟨a.1, ctx.hR1_le_E a.2⟩ * ⟨D.u, D.u_mem_E⟩ + ⟨b.1, ctx.hR1_le_E b.2⟩ * ⟨D.v, D.v_mem_E⟩ :=
        Subtype.ext (congr_arg Subtype.val hab).symm
      rw [heq]; exact (maximalIdeal E.1).add_mem ((maximalIdeal E.1).mul_mem_left _ hu_mE)
        ((maximalIdeal E.1).mul_mem_left _ hv_mE)
    exact (mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p y).mpr fun hu =>
      (IsLocalRing.mem_maximalIdeal _).mp hy_mE (hu.map (Subalgebra.equivOfEq _ _ hOp_eq_E).toRingHom)

  have hOQE_le_Dp : ctx.O_QE ≤ D_p.1 :=
    hOp_eq_Dp ▸ le_trans ctx.hOQE_le_R1 (le_locSubalgebra ctx.R1 p)
  let f : ctx.O_QE →+* ResidueField D_p.1 :=
    (IsLocalRing.residue D_p.1).comp (Subalgebra.inclusion hOQE_le_Dp).toRingHom
  obtain ⟨V_L, hV_L, hloc_L⟩ := IsLocalRing.exists_factor_valuationRing f

  let W_sub : Subring K :=
    { carrier := {x : K | ∃ hx : x ∈ D_p.1, IsLocalRing.residue D_p.1 ⟨x, hx⟩ ∈ V_L}
      zero_mem' := ⟨D_p.1.zero_mem, by
        rw [show (⟨0, D_p.1.zero_mem⟩ : D_p.1) = 0 from rfl, map_zero]; exact V_L.zero_mem⟩
      one_mem' := ⟨D_p.1.one_mem, by
        rw [show (⟨1, D_p.1.one_mem⟩ : D_p.1) = 1 from rfl, map_one]; exact V_L.one_mem⟩
      add_mem' := fun ⟨hx, hrx⟩ ⟨hy, hry⟩ =>
        ⟨D_p.1.add_mem hx hy, by
          rw [show (⟨_, D_p.1.add_mem hx hy⟩ : D_p.1) = ⟨_, hx⟩ + ⟨_, hy⟩ from rfl, map_add]
          exact V_L.add_mem _ _ hrx hry⟩
      neg_mem' := fun ⟨hx, hrx⟩ =>
        ⟨D_p.1.neg_mem hx, by
          rw [show (⟨_, D_p.1.neg_mem hx⟩ : D_p.1) = -⟨_, hx⟩ from rfl, map_neg]
          exact V_L.neg_mem _ hrx⟩
      mul_mem' := fun ⟨hx, hrx⟩ ⟨hy, hry⟩ =>
        ⟨D_p.1.mul_mem hx hy, by
          rw [show (⟨_, D_p.1.mul_mem hx hy⟩ : D_p.1) = ⟨_, hx⟩ * ⟨_, hy⟩ from rfl, map_mul]
          exact V_L.mul_mem _ _ hrx hry⟩ }
  let W_comp : ValuationSubring K := ValuationSubring.ofSubring W_sub fun x => by
    by_cases hx : x = 0
    · left; rw [hx]; exact W_sub.zero_mem
    · by_cases hxD : x ∈ D_p.1
      · by_cases hxm : (⟨x, hxD⟩ : D_p.1) ∈ maximalIdeal D_p.1
        · left; refine ⟨hxD, ?_⟩
          rw [(IsLocalRing.residue_eq_zero_iff _).mpr hxm]; exact V_L.zero_mem
        · have hx_u : IsUnit (⟨x, hxD⟩ : D_p.1) := IsLocalRing.notMem_maximalIdeal.mp hxm
          obtain ⟨w, hw⟩ := hx_u
          have hwinv : (w⁻¹ : D_p.1ˣ).1.1 = x⁻¹ := by
            have h1 := congr_arg Subtype.val w.mul_inv
            have h2 : w.1.1 = x := congr_arg Subtype.val hw
            apply mul_left_cancel₀ hx; rw [mul_inv_cancel₀ hx, ← h2]; exact h1
          have hxinvD : x⁻¹ ∈ D_p.1 := hwinv ▸ (w⁻¹ : D_p.1ˣ).1.2
          rcases V_L.mem_or_inv_mem (IsLocalRing.residue D_p.1 ⟨x, hxD⟩) with h1 | h2
          · left; exact ⟨hxD, h1⟩
          · right; refine ⟨hxinvD, ?_⟩
            have hres_inv : IsLocalRing.residue D_p.1 ⟨x⁻¹, hxinvD⟩ =
                (IsLocalRing.residue D_p.1 ⟨x, hxD⟩)⁻¹ := by
              have hne : IsLocalRing.residue D_p.1 ⟨x, hxD⟩ ≠ 0 := by
                rw [ne_eq, IsLocalRing.residue_eq_zero_iff]; exact hxm
              apply mul_left_cancel₀ hne
              rw [← map_mul, mul_inv_cancel₀ hne]
              have hprod : (⟨x, hxD⟩ : D_p.1) * ⟨x⁻¹, hxinvD⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx)
              rw [hprod, map_one]
            rw [hres_inv]; exact h2
      · right
        have hlt0 : dvrOrd D_p.1 x < 0 := by
          by_contra hge; exact hxD ((dvrOrd_nonneg_iff D_p.1 hx).mp (by omega))
        have hpos : 0 < dvrOrd D_p.1 x⁻¹ := by rw [dvrOrd_inv]; omega
        obtain ⟨hxinvD, hxinv_m⟩ := (dvrOrd_pos_iff D_p.1 (inv_ne_zero hx)).mp hpos
        exact ⟨hxinvD, by rw [(IsLocalRing.residue_eq_zero_iff _).mpr hxinv_m]; exact V_L.zero_mem⟩
  have hC_W : ∀ c : C, algebraMap C K c ∈ W_comp := fun c =>
    ⟨D_p.1.algebraMap_mem c, hV_L (algebraMap C ctx.O_QE c)⟩
  have hW_le_Dp : ∀ x : K, x ∈ W_comp → x ∈ D_p.1 := fun _ hx => hx.1

  have hW_ne_Dp : ¬ (∀ x : K, x ∈ D_p.1 → x ∈ W_comp) := by
    intro hall
    obtain ⟨z, hz_max, hz_notp⟩ : ∃ z : ctx.R1, z ∈ maximalIdeal ctx.R1 ∧ z ∉ p := by
      by_contra h; push Not at h
      exact hp_lt_max.not_ge fun z hz => by
        by_contra hz_not; exact hz_not (h z hz)
    have hz_OQE : z.1 ∈ ctx.O_QE := (O_QE_eq_R1 ctx).symm ▸ z.2
    have hz_mOQE : (⟨z.1, hz_OQE⟩ : ctx.O_QE) ∈ maximalIdeal ctx.O_QE := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (IsLocalRing.mem_maximalIdeal z).mp hz_max (hu.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom)
    have hfz_mVL : (⟨f ⟨z.1, hz_OQE⟩, hV_L ⟨z.1, hz_OQE⟩⟩ : V_L) ∈ maximalIdeal V_L :=
      (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        (IsLocalRing.mem_maximalIdeal _).mp hz_mOQE (hloc_L.map_nonunit _ hu)
    have hz_uDp : IsUnit (⟨z.1, hOQE_le_Dp hz_OQE⟩ : D_p.1) := by
      have hz_uOp : IsUnit (⟨z.1, le_locSubalgebra ctx.R1 p z.2⟩ : O_p) :=
        not_not.mp ((mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p z).not.mp hz_notp)
      exact hz_uOp.map (Subalgebra.equivOfEq _ _ hOp_eq_Dp).toRingHom
    have hfz_ne0 : f ⟨z.1, hz_OQE⟩ ≠ 0 := by
      change IsLocalRing.residue D_p.1 ⟨z.1, hOQE_le_Dp hz_OQE⟩ ≠ 0
      rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
      exact IsLocalRing.notMem_maximalIdeal.mpr hz_uDp
    have hz0 : z.1 ≠ 0 := fun h0 => hz_notp (by rw [show z = 0 from Subtype.ext h0]; exact p.zero_mem)
    obtain ⟨w, hw⟩ := hz_uDp
    have hwinv : (w⁻¹ : D_p.1ˣ).1.1 = z.1⁻¹ := by
      have h1 := congr_arg Subtype.val w.mul_inv
      have h2 : w.1.1 = z.1 := congr_arg Subtype.val hw
      apply mul_left_cancel₀ hz0; rw [mul_inv_cancel₀ hz0, ← h2]; exact h1
    have hzinv_Dp : z.1⁻¹ ∈ D_p.1 := hwinv ▸ (w⁻¹ : D_p.1ˣ).1.2
    have hzinv_VL : IsLocalRing.residue D_p.1 ⟨z.1⁻¹, hzinv_Dp⟩ ∈ V_L := (hall z.1⁻¹ hzinv_Dp).2
    have hprod_VL : (⟨f ⟨z.1, hz_OQE⟩, hV_L ⟨z.1, hz_OQE⟩⟩ : V_L) *
        ⟨IsLocalRing.residue D_p.1 ⟨z.1⁻¹, hzinv_Dp⟩, hzinv_VL⟩ = 1 := by
      apply Subtype.ext
      change IsLocalRing.residue D_p.1 ⟨z.1, hOQE_le_Dp hz_OQE⟩ *
        IsLocalRing.residue D_p.1 ⟨z.1⁻¹, hzinv_Dp⟩ = 1
      rw [← map_mul, show (⟨z.1, hOQE_le_Dp hz_OQE⟩ : D_p.1) * ⟨z.1⁻¹, hzinv_Dp⟩ = 1 from
        Subtype.ext (mul_inv_cancel₀ hz0), map_one]
    exact (IsLocalRing.mem_maximalIdeal _).mp hfz_mVL (isUnit_iff_exists_inv.mpr ⟨_, hprod_VL⟩)
  have hW_ne_top : W_comp ≠ ⊤ := fun htop =>
    hW_ne_Dp fun x _ => htop ▸ ValuationSubring.mem_top x

  obtain ⟨j, q, hq_prime, hdomW, hq_ne_bot_fn, _⟩ :=
    S.toProjModel.exists_unique_center_of_valuationSubring W_comp hC_W
  have hq_ne_bot : q ≠ ⊥ := hq_ne_bot_fn hW_ne_top
  have hq_max : q.IsMaximal := by
    by_contra hnot_max
    let D' : S.toProjModel.PrimeDiv := ⟨locSubalgebra (S.affineChart j) q, j, q, hq_prime, hq_ne_bot, hnot_max, rfl⟩
    have : IsDiscreteValuationRing D'.1 := SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S D'
    have : IsLocalRing D'.1 := inferInstance
    have : IsFractionRing D'.1 K := ProjModel.PrimeDiv.instIsFractionRing D'
    have hD'_le_Dp : D'.1 ≤ D_p.1 := fun x hx => hW_le_Dp x (hdomW.1 hx)

    have hD'_eq_Dp : D'.1 = D_p.1 := by
      have hdom' : ProjModel.IsDominatedBy D'.1 D_p.1 := by
        refine ⟨hD'_le_Dp, fun x hx => ?_⟩
        by_contra hnot_m
        have hx_u : IsUnit (⟨x.1, hD'_le_Dp x.2⟩ : D_p.1) := IsLocalRing.notMem_maximalIdeal.mp hnot_m

        have hx0 : x.1 ≠ 0 := fun h0 => not_isUnit_zero
          (Subtype.ext (show (⟨x.1, hD'_le_Dp x.2⟩ : D_p.1).1 = (0 : D_p.1).1 from h0) ▸ hx_u)
        obtain ⟨w, hw⟩ := hx_u
        have hwinv : (w⁻¹ : D_p.1ˣ).1.1 = x.1⁻¹ := by
          have h1 := congr_arg Subtype.val w.mul_inv
          have h2 : w.1.1 = x.1 := congr_arg Subtype.val hw
          apply mul_left_cancel₀ hx0; rw [mul_inv_cancel₀ hx0, ← h2]; exact h1
        have hxinv_Dp : x.1⁻¹ ∈ D_p.1 := hwinv ▸ (w⁻¹ : D_p.1ˣ).1.2
        have hx_pos : 0 < dvrOrd D'.1 x.1 := (dvrOrd_pos_iff D'.1 hx0).mpr ⟨x.2, hx⟩

        obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D_p.1
        have hϖ0 : ϖ.1 ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
        let n : ℕ := (-dvrOrd D'.1 ϖ.1⁻¹).toNat
        have hmul_D' : x.1 ^ n * ϖ.1⁻¹ ∈ D'.1 := by
          have hord_nn : 0 ≤ dvrOrd D'.1 (x.1 ^ n * ϖ.1⁻¹) := by
            rw [dvrOrd_mul D'.1 (pow_ne_zero n hx0) (inv_ne_zero hϖ0)]
            have hpow : dvrOrd D'.1 (x.1 ^ n) = (n : ℤ) * dvrOrd D'.1 x.1 := by
              induction n with
              | zero => simp [dvrOrd_one]
              | succ k ih => rw [pow_succ, dvrOrd_mul D'.1 (pow_ne_zero k hx0) hx0, ih]; push_cast; ring
            have hn_ge : -dvrOrd D'.1 ϖ.1⁻¹ ≤ (n : ℤ) := Int.self_le_toNat _
            have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
            rw [hpow]; nlinarith
          exact (dvrOrd_nonneg_iff D'.1 (mul_ne_zero (pow_ne_zero n hx0) (inv_ne_zero hϖ0))).mp hord_nn
        have hϖinv_Dp : ϖ.1⁻¹ ∈ D_p.1 := by
          have heq : ϖ.1⁻¹ = (x.1⁻¹) ^ n * (x.1 ^ n * ϖ.1⁻¹) := by
            rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hx0), one_mul]
          rw [heq]; exact D_p.1.mul_mem (D_p.1.pow_mem hxinv_Dp n) (hD'_le_Dp hmul_D')
        exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹, hϖinv_Dp⟩, Subtype.ext (mul_inv_cancel₀ hϖ0)⟩)
      exact eq_of_dvr_le_dvr_local hdom'
    exact hW_ne_Dp fun x hx => hdomW.1 (show x ∈ D'.1 from hD'_eq_Dp.symm ▸ hx)
  let P : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart j) q, j, q, hq_max, rfl⟩
  have hPDp : P.onDiv D_p := fun x hx => hW_le_Dp x (hdomW.1 hx)

  have hPE : P.onDiv E := by
    by_contra hnotE
    obtain ⟨α, hα0, huα⟩ := D.h_bpf_off_E P hnotE
    obtain ⟨uα, huα_eq⟩ := huα
    have hsα0 : S'.coords α / localDivEq S P H' ≠ 0 :=
      div_ne_zero (S'.coords_ne_zero α) (localDivEq_ne_zero S P H')
    have huα_inv : (uα⁻¹ : P.1ˣ).1.1 = (S'.coords α / localDivEq S P H')⁻¹ := by
      have h1 := congr_arg Subtype.val uα.mul_inv
      have h2 : uα.1.1 = S'.coords α / localDivEq S P H' := congr_arg Subtype.val huα_eq
      apply mul_left_cancel₀ hsα0; rw [mul_inv_cancel₀ hsα0, ← h2]; exact h1
    have hinv_P : S'.coords 0 / S'.coords α ∈ P.1 := by
      have heq : S'.coords 0 / S'.coords α = (S'.coords 0 / localDivEq S P H') * (uα⁻¹ : P.1ˣ).1.1 := by
        rw [huα_inv]; field_simp [localDivEq_ne_zero S P H', S'.coords_ne_zero α]
      rw [heq]
      exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem 0)) (uα⁻¹ : P.1ˣ).1.2
    have hinv_W : S'.coords 0 / S'.coords α ∈ W_comp := hdomW.1 hinv_P

    have hratio_qE : (⟨S'.coords α / S'.coords 0, ctx.hR0 ▸ S'.ratio_mem_affineChart α 0⟩ : ctx.R0) ∈ ctx.qE := by
      have hpos : 0 < S.ordVal E (S'.coords α / S'.coords 0) := by
        rw [ordVal_div S E (S'.coords_ne_zero α) (S'.coords_ne_zero 0), D.h0_ordE]
        have := D.h_i_ordE α hα0; omega
      exact ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 (div_ne_zero (S'.coords_ne_zero α) (S'.coords_ne_zero 0))).mp hpos).2
    have hratio_mOQE : (⟨S'.coords α / S'.coords 0,
        hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩ : ctx.O_QE) ∈ maximalIdeal ctx.O_QE := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_prime_iff_not_isUnit_locSubalgebra ctx.R0 ctx.qE _).mp hratio_qE
        (hu.map (Subalgebra.equivOfEq _ _ ctx.hOQE).toRingHom)
    have hratio_mVL : (⟨f ⟨S'.coords α / S'.coords 0, hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩,
        hV_L _⟩ : V_L) ∈ maximalIdeal V_L :=
      (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        (IsLocalRing.mem_maximalIdeal _).mp hratio_mOQE (hloc_L.map_nonunit _ hu)
    have hprod_VL : (⟨f ⟨S'.coords α / S'.coords 0, hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩,
        hV_L _⟩ : V_L) * ⟨IsLocalRing.residue D_p.1 ⟨S'.coords 0 / S'.coords α, hinv_W.1⟩, hinv_W.2⟩ = 1 := by
      apply Subtype.ext
      change IsLocalRing.residue D_p.1 ⟨S'.coords α / S'.coords 0, _⟩ *
        IsLocalRing.residue D_p.1 ⟨S'.coords 0 / S'.coords α, hinv_W.1⟩ = 1
      rw [← map_mul]
      have h1 : (⟨S'.coords α / S'.coords 0, hOQE_le_Dp (hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0))⟩ : D_p.1) *
          ⟨S'.coords 0 / S'.coords α, hinv_W.1⟩ = 1 := Subtype.ext (by
        change (S'.coords α / S'.coords 0) * (S'.coords 0 / S'.coords α) = 1
        field_simp [S'.coords_ne_zero α, S'.coords_ne_zero 0])
      rw [h1, map_one]
    exact (IsLocalRing.mem_maximalIdeal _).mp hratio_mVL (isUnit_iff_exists_inv.mpr ⟨_, hprod_VL⟩)
  exact ⟨D_p, hDp_ne_E, hOp_eq_Dp, P, hPDp, hPE⟩
theorem isSmoothLocal2D_contracted_pt (ctx : BlowupNormContext S E S' H' D) :
    IsSmoothLocal2D ctx.O_QE := by
  have hOQE_eq : ctx.O_QE = ctx.R1 := O_QE_eq_R1 ctx
  suffices hR1_sm : IsSmoothLocal2D ctx.R1 from
    IsSmoothLocal2D.of_ringEquiv (Subalgebra.equivOfEq _ _ hOQE_eq.symm).toRingEquiv
  have : ctx.M1.IsPrime := ctx.hM1_max.isPrime
  have : IsNoetherianRing ctx.R_norm := ctx.hRnorm_noeth
  have : IsIntegrallyClosed ctx.R_norm := ctx.hRnorm_ic
  have hR1_local : IsLocalRing ctx.R1 := ctx.hR1_isLocalRing
  have hR1_noeth : IsNoetherianRing ctx.R1 := ctx.hR1 ▸ locSubalgebra_isNoetherianRing ctx.R_norm ctx.M1
  have hR1_ic : IsIntegrallyClosed ctx.R1 := hR1_isIntegrallyClosed ctx
  obtain ⟨C_u, hCu_ne_E, hPu_Cu, hord_u, hord_v, hord_other⟩ := exists_primeDiv_u_simple ctx
  have hR1_le_Cu : ctx.R1 ≤ C_u.1 :=
    le_trans (le_trans hOQE_eq.symm.le (O_QE_le_closedPt_on_E ctx D.hPuE)) hPu_Cu
  let u1 : ctx.R1 := ⟨D.u, ctx.u_mem_R1⟩
  let v1 : ctx.R1 := ⟨D.v, ctx.v_mem_R1⟩
  have hu1_ne0 : u1 ≠ 0 := fun h0 => D.u_ne_zero (congr_arg Subtype.val h0)
  let p_u : Ideal ctx.R1 := (maximalIdeal C_u.1).comap (Subalgebra.inclusion hR1_le_Cu).toRingHom
  have hpu_prime : p_u.IsPrime := Ideal.IsPrime.comap _

  have hspan_u_eq : Ideal.span ({u1} : Set ctx.R1) = p_u := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      exact ((dvrOrd_pos_iff C_u.1 D.u_ne_zero).mp (by rw [show dvrOrd C_u.1 D.u = 1 from hord_u]; omega)).2
    · intro x hx_pu
      refine LocalSurface2D7000.mem_span_of_mem_localization_height_one hu1_ne0 ?_
      intro p hp_prime hp_ht
      obtain ⟨D_p, hDp_ne_E, hOp_eq_Dp, P, hPDp, hPE⟩ :=
        height_one_prime_of_R1_is_primeDiv_meeting_E ctx p hp_ht
      have hdiv_Dp : x.1 / D.u ∈ D_p.1 := by
        by_cases hx0 : x.1 = 0
        · rw [hx0, zero_div]; exact D_p.1.zero_mem
        · refine (dvrOrd_nonneg_iff D_p.1 (div_ne_zero hx0 D.u_ne_zero)).mp ?_
          rw [dvrOrd_div D_p.1 hx0 D.u_ne_zero]
          by_cases hEq : D_p = C_u
          · rw [hEq]
            have hx_pos : 0 < dvrOrd C_u.1 x.1 := (dvrOrd_pos_iff C_u.1 hx0).mpr ⟨hR1_le_Cu x.2, hx_pu⟩
            rw [show dvrOrd C_u.1 D.u = 1 from hord_u]; omega
          · have hu_zero : dvrOrd D_p.1 D.u = 0 := hord_other D_p hDp_ne_E hEq ⟨P, hPDp, hPE⟩
            have hx_nn : 0 ≤ dvrOrd D_p.1 x.1 :=
              (dvrOrd_nonneg_iff D_p.1 hx0).mpr (hOp_eq_Dp ▸ le_locSubalgebra ctx.R1 p x.2)
            omega
      obtain ⟨a, s, hs_not, hdiv_eq⟩ := show x.1 / D.u ∈ locSubalgebra ctx.R1 p from hOp_eq_Dp.symm ▸ hdiv_Dp
      refine ⟨s, hs_not, Ideal.mem_span_singleton.mpr ⟨a, Subtype.ext ?_⟩⟩
      have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by rw [show s = 0 from Subtype.ext h0]; exact p.zero_mem)
      change s.1 * x.1 = D.u * a.1
      have h1 := congr_arg (· * (D.u * s.1)) hdiv_eq
      field_simp [D.u_ne_zero, hs0] at h1
      linear_combination h1
  have hspan_u_prime : (Ideal.span ({u1} : Set ctx.R1)).IsPrime := hspan_u_eq ▸ hpu_prime
  let Q := ctx.R1 ⧸ Ideal.span ({u1} : Set ctx.R1)
  have hQ_dom : IsDomain Q := (Ideal.Quotient.isDomain_iff_prime _).mpr hspan_u_prime
  have hQ_noeth : IsNoetherianRing Q := isNoetherianRing_of_surjective ctx.R1 Q _ Ideal.Quotient.mk_surjective
  have hQ_local : IsLocalRing Q := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hv_not_u : v1 ∉ Ideal.span ({u1} : Set ctx.R1) := by
    rw [hspan_u_eq]
    intro hv_pu
    have hpos : 0 < dvrOrd C_u.1 D.v := (dvrOrd_pos_iff C_u.1 D.v_ne_zero).mpr ⟨hR1_le_Cu ctx.v_mem_R1, hv_pu⟩
    change 0 < S.ordVal C_u D.v at hpos; omega
  have hmaxQ : maximalIdeal Q = Ideal.span ({Ideal.Quotient.mk (Ideal.span ({u1} : Set ctx.R1)) v1} : Set Q) := by
    have h1 := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span ({u1} : Set ctx.R1)))
      Ideal.Quotient.mk_surjective
    rw [← h1, ctx.R1_maximalIdeal_eq_span_uv.1, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨y, hy | hy, rfl⟩
      · rw [hy]; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton u1))]; exact Ideal.zero_mem _
      · rw [Set.mem_singleton_iff.mp hy]; exact Ideal.subset_span rfl
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨v1, Set.mem_insert_of_mem u1 rfl, rfl⟩
  have hQ_not_field : ¬ IsField Q := fun hf => by
    have hbot : maximalIdeal Q = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
    have hv_zero : Ideal.Quotient.mk (Ideal.span ({u1} : Set ctx.R1)) v1 = 0 := by
      rw [← Ideal.mem_bot, ← hbot, hmaxQ]; exact Ideal.subset_span rfl
    exact hv_not_u (Ideal.Quotient.eq_zero_iff_mem.mp hv_zero)
  have hQ_dvr : IsDiscreteValuationRing Q :=
    ((IsDiscreteValuationRing.TFAE Q hQ_not_field).out 5 1).mp (show (maximalIdeal Q).IsPrincipal from ⟨⟨_, hmaxQ⟩⟩)
  exact ⟨⟨u1, v1, hu1_ne0, ctx.R1_maximalIdeal_eq_span_uv.1, hQ_dom, hQ_dvr⟩⟩
theorem mem_contracted_pt_of_poleDiv_inter_zero (ctx : BlowupNormContext S E S' H' D)
    {f : K}
    (hf : ∀ D' : S.toProjModel.PrimeDiv, D' ≠ E →
      (∃ P : S.toProjModel.ClosedPt, P.onDiv D' ∧ P.onDiv E) → 0 ≤ S.ordVal D' f) :
    f ∈ ctx.O_QE := by
  rw [O_QE_eq_R1 ctx]
  have : ctx.M1.IsPrime := ctx.hM1_max.isPrime
  have : ctx.qE.IsPrime := ctx.hqE_max.isPrime
  have : IsNoetherianRing ctx.R_norm := ctx.hRnorm_noeth
  have hR1_noeth : IsNoetherianRing ctx.R1 := ctx.hR1 ▸ locSubalgebra_isNoetherianRing ctx.R_norm ctx.M1
  have hR1_ic : IsIntegrallyClosed ctx.R1 := hR1_isIntegrallyClosed ctx
  have hR1_frac : IsFractionRing ctx.R1 K := by
    have : IsFractionRing ctx.R0 K := ctx.hR0 ▸ S'.affineChart_isFractionRing 0
    have : IsFractionRing ctx.O_QE K := ctx.hOQE ▸ locSubalgebra_isFractionRing ctx.R0 ctx.qE
    exact (O_QE_eq_R1 ctx) ▸ this
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors ctx.R1) f
  have hy0 : y.1 ≠ 0 := nonZeroDivisors.ne_zero y.2
  have hy10 : y.1.1 ≠ 0 := Subtype.coe_ne_coe.mpr hy0
  have hf_eq : f = x.1 / y.1.1 := eq_div_of_mul_eq hy10 hxy
  have hx_dvd : x ∈ Ideal.span ({y.1} : Set ctx.R1) := by
    refine LocalSurface2D7000.mem_span_of_mem_localization_height_one hy0 ?_
    intro p hp_prime hp_ht
    obtain ⟨D_p, hDp_ne_E, hOp_eq_Dp, P, hPDp, hPE⟩ :=
      height_one_prime_of_R1_is_primeDiv_meeting_E ctx p hp_ht
    have hf_Dp : f ∈ D_p.1 := by
      by_cases hf0 : f = 0
      · rw [hf0]; exact D_p.1.zero_mem
      · exact (dvrOrd_nonneg_iff D_p.1 hf0).mp (hf D_p hDp_ne_E ⟨P, hPDp, hPE⟩)
    obtain ⟨a, s, hs_not, hfas⟩ := show f ∈ locSubalgebra ctx.R1 p from hOp_eq_Dp.symm ▸ hf_Dp
    refine ⟨s, hs_not, Ideal.mem_span_singleton.mpr ⟨a, Subtype.ext ?_⟩⟩
    have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by rw [show s = 0 from Subtype.ext h0]; exact p.zero_mem)
    change s.1 * x.1 = y.1.1 * a.1
    rw [hf_eq] at hfas
    have h1 := congr_arg (· * (y.1.1 * s.1)) hfas
    field_simp [hy10, hs0] at h1
    linear_combination h1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hx_dvd
  have hfq : f = q.1 := by
    rw [hf_eq, show x.1 = y.1.1 * q.1 from congr_arg Subtype.val hq, mul_div_cancel_left₀ _ hy10]
  exact hfq ▸ q.2
end SmoothContractedPt
end
end CastelnuovoSmooth7000
end
end UnitLegacyPart056
