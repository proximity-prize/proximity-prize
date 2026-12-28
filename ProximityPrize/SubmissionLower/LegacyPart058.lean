import ProximityPrize.SubmissionLower.LegacyPart047
import ProximityPrize.SubmissionLower.LegacyPart051
import Mathlib.RingTheory.Localization.Away.Basic

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart058
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace BranchContactCore7000
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing IsDedekindDomain
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000
open SurfaceInter7000 SurfaceCanonical7000 SmoothAdjunction7000 EmbeddedSNC7000
open CurveFiberDeg7000 TameJung7000 ProjNoetherP27000 P2CechHodge7000
variable {C K : Type*} [Field C] [Field K] [Algebra C K]
lemma div_finset_sum_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
lemma linear_combo_notMem_sq {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R))
    {a b : R} (hab : a ∉ maximalIdeal R ∨ b ∉ maximalIdeal R) :
    a * u + b * v ∉ maximalIdeal R ^ 2 := by
  intro hmem
  have hsum : (∑ k : Fin 2, (if k.1 = 0 then a else b) * u ^ (1 - k.1) * v ^ k.1) ∈ maximalIdeal R ^ 2 := by
    convert hmem using 1; simp [Fin.sum_univ_two]
  have hcoeff := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 (fun k => if k.1 = 0 then a else b) hsum
  rcases hab with ha | hb
  · exact ha (by simpa using hcoeff ⟨0, by omega⟩)
  · exact hb (by simpa using hcoeff ⟨1, by omega⟩)
lemma param_left_multAt_one {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R)) :
    u ≠ 0 ∧ multAt R u = 1 := by
  have h1_not_m : (1 : R) ∉ maximalIdeal R := fun h1 =>
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hu_not2 : u ∉ maximalIdeal R ^ 2 := by
    have h := linear_combo_notMem_sq hmax (a := 1) (b := 0) (Or.inl h1_not_m)
    simpa using h
  have hu0 : u ≠ 0 := fun h0 => hu_not2 (h0 ▸ zero_mem _)
  have h1 : 1 ≤ multAt R u := (multAt_pos_iff_mem_maximalIdeal hu0).mpr
    (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
  have h2 : multAt R u ≤ 1 := by
    by_contra hgt
    exact hu_not2 ((Ideal.pow_le_pow_right (by omega : 2 ≤ multAt R u)) (mem_pow_multAt hu0))
  exact ⟨hu0, by omega⟩
lemma ideal_isMaximal_of_isSimpleModule_quot {R : Type*} [CommRing R] {I : Ideal R}
    (h : IsSimpleModule R (R ⧸ I)) : I.IsMaximal := by
  have hne : (⊥ : Submodule R (R ⧸ I)) ≠ ⊤ := bot_ne_top
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 => hne (eq_top_iff.mpr fun q _ => ?_), fun J x hIJ hxI hxJ => ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr : r ∈ I := by rw [← mul_one r]; exact I.mul_mem_left r h1
    exact (Submodule.mem_bot R).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  · let Q : Submodule R (R ⧸ I) := Submodule.map I.mkQ J
    rcases h.eq_bot_or_eq_top Q with hbot | htop
    · exfalso
      have h0 : I.mkQ x = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_map_of_mem hxJ)
      exact hxI ((Submodule.Quotient.mk_eq_zero I).mp h0)
    · have hmem : I.mkQ 1 ∈ Q := htop ▸ Submodule.mem_top
      obtain ⟨j, hjJ, hjeq⟩ := Submodule.mem_map.mp hmem
      have hsub : 1 - j ∈ I := (Submodule.Quotient.mk_eq_zero I).mp (by
        change I.mkQ (1 - j) = 0; rw [map_sub, hjeq, sub_self])
      have hEq : (1 : R) = (1 - j) + j := by ring
      rw [hEq]; exact J.add_mem (hIJ hsub) hjJ
lemma inv_mem_of_notMem_maximalIdeal_pt {P : Subalgebra C K} [IsLocalRing P]
    {x : P} (hnot : x ∉ maximalIdeal P) : x.1⁻¹ ∈ P := by
  have hu : IsUnit x := by by_contra hnu; exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain ⟨u, hu'⟩ := hu
  have h1 : x.1 * (u⁻¹ : Pˣ).1.1 = 1 :=
    congr_arg Subtype.val (show x * (u⁻¹ : Pˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
  have hx0 : x.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have h2 : x.1⁻¹ = (u⁻¹ : Pˣ).1.1 := by apply mul_left_cancel₀ hx0; rw [mul_inv_cancel₀ hx0, h1]
  exact h2 ▸ (u⁻¹ : Pˣ).1.2
abbrev Xk (C K : Type*) [Field C] [Field K] [Algebra (K0Field C) K] : K :=
  algebraMap (K0Field C) K (K0Field.X0 C)
abbrev zk (C K : Type*) [Field C] [Field K] [Algebra (K0Field C) K] : K :=
  algebraMap (K0Field C) K (K0Field.z0 C)
omit [Algebra C K] in
lemma Xk_ne_zero [Algebra (K0Field C) K] : Xk C K ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)
omit [Algebra C K] in
lemma zk_ne_zero [Algebra (K0Field C) K] : zk C K ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)
lemma Xk_notMem_range [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] :
    Xk C K ∉ Set.range (algebraMap C K) := by
  rintro ⟨c, hc⟩
  have h1 : K0Field.X0 C = algebraMap C (K0Field C) c := by
    apply (algebraMap (K0Field C) K).injective
    rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]; exact hc.symm
  have hder := congr_arg (derX0 C) h1
  rw [derX0_X0, Derivation.map_algebraMap] at hder
  exact one_ne_zero hder
lemma zk_notMem_range [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] :
    zk C K ∉ Set.range (algebraMap C K) := by
  rintro ⟨c, hc⟩
  have h1 : K0Field.z0 C = algebraMap C (K0Field C) c := by
    apply (algebraMap (K0Field C) K).injective
    rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]; exact hc.symm
  have hder := congr_arg (derZ0 C) h1
  rw [derZ0_z0, Derivation.map_algebraMap] at hder
  exact one_ne_zero hder
lemma Xk_sub_const_ne_zero [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] (c : C) :
    Xk C K - algebraMap C K c ≠ 0 :=
  fun h => Xk_notMem_range ⟨c, (sub_eq_zero.mp h).symm⟩
lemma zk_sub_const_ne_zero [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] (c : C) :
    zk C K - algebraMap C K c ≠ 0 :=
  fun h => zk_notMem_range ⟨c, (sub_eq_zero.mp h).symm⟩
variable [IsAlgClosed C]
omit [IsAlgClosed C] in
lemma div_nonneg_apply {S : SmoothProjSurface C K} {D : S.Div} (h : 0 ≤ D)
    (W : S.toProjModel.PrimeDiv) : 0 ≤ D W := by
  simpa using h W
lemma coprime_localEq_of_ordVal_zero (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    {P : S.toProjModel.ClosedPt} (hPE : P.onDiv E)
    {a : P.1} (ha0 : a ≠ 0) (ha_ordE : S.ordVal E a.1 = 0) :
    ∀ (p : Ideal P.1) [p.IsPrime], p.height = 1 → ¬ (a ∈ p ∧ localEq S P E ∈ p) := by
  intro p hp hht ⟨hap, heP⟩
  have hq := primeDiv_comap_height_one S P E hPE
  have hq_span := localEq_span_of_onDiv S P E hPE
  have hpr : (Ideal.span ({localEq S P E} : Set P.1)).IsPrime := hq_span ▸ hq.1
  have hne_bot : Ideal.span ({localEq S P E} : Set P.1) ≠ ⊥ := hq_span ▸ hq.2.1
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
  have hq_nn : 0 ≤ S.ordVal E q.1 := (dvrOrd_nonneg_iff E.1 hq0).mpr (hPE q.2)
  omega
section RatLiftGraphs
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
def IsRatLiftGraph (S : SmoothProjSurface C K) (z_i : C) (C_i : S.toProjModel.PrimeDiv) : Prop :=
  0 < S.ordVal C_i (zk C K - algebraMap C K z_i) ∧
    inter S (poleDivX S) (Finsupp.single C_i 1) = 1
def IsUnramifiedShift (S : SmoothProjSurface C K) (z_i : C) : Prop :=
  ∀ W : S.toProjModel.PrimeDiv,
    0 < S.ordVal W (zk C K - algebraMap C K z_i) →
    0 < inter S (poleDivX S) (Finsupp.single W 1) →
    differentDiv S W = 0
lemma isUnramifiedShift_differentDiv_zero {S : SmoothProjSurface C K} {z_i : C}
    {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) (hunr : IsUnramifiedShift S z_i) :
    differentDiv S C_i = 0 :=
  hunr C_i hG.1 (by rw [hG.2]; omega)
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma ratLiftGraph_inter_B_eq_zero {S : SmoothProjSurface C K}
    (hnoZ : NoBasePt S (zk C K)) {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) :
    inter S (poleDivZ S) (Finsupp.single C_i 1) = 0 := by
  rw [← poleDiv_z0_eq S]
  exact inter_poleDiv_single_vertical_eq_zero S (zk_notMem_range (C := C) (K := K)) hnoZ
    (Or.inr ⟨z_i, hG.1⟩)
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma disjoint_of_distinct_fiber {S : SmoothProjSurface C K} {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K)) (hno : NoBasePt S f)
    {D₁ D₂ : S.toProjModel.PrimeDiv} {c₁ c₂ : C} (hne_c : c₁ ≠ c₂)
    (h₁ : 0 < S.ordVal D₁ (f - algebraMap C K c₁))
    (h₂ : 0 < S.ordVal D₂ (f - algebraMap C K c₂)) :
    D₁ ≠ D₂ ∧ (∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂)) ∧
      inter S (Finsupp.single D₁ 1) (Finsupp.single D₂ 1) = 0 := by
  have hfc : ∀ c : C, f - algebraMap C K c ≠ 0 := fun c h => hf_nc ⟨c, (sub_eq_zero.mp h).symm⟩
  have hf0 : f ≠ 0 := fun h => hf_nc ⟨0, by rw [map_zero, h]⟩
  have hne : D₁ ≠ D₂ := by
    rintro rfl
    obtain ⟨h1_in, h1_m⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₁)).mp h₁
    obtain ⟨h2_in, h2_m⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₂)).mp h₂
    have hdiff_m : (⟨algebraMap C K (c₂ - c₁), D₁.1.algebraMap_mem _⟩ : D₁.1) ∈ maximalIdeal D₁.1 := by
      have heq : (⟨algebraMap C K (c₂ - c₁), D₁.1.algebraMap_mem _⟩ : D₁.1) =
          ⟨f - algebraMap C K c₁, h1_in⟩ - ⟨f - algebraMap C K c₂, h2_in⟩ :=
        Subtype.ext (by change algebraMap C K (c₂ - c₁) = (f - algebraMap C K c₁) - (f - algebraMap C K c₂)
                        rw [map_sub]; ring)
      rw [heq]; exact (maximalIdeal D₁.1).sub_mem h1_m h2_m
    have hu : IsUnit (⟨algebraMap C K (c₂ - c₁), D₁.1.algebraMap_mem _⟩ : D₁.1) :=
      isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (c₂ - c₁)⁻¹, D₁.1.algebraMap_mem _⟩,
        Subtype.ext (by change algebraMap C K (c₂ - c₁) * algebraMap C K (c₂ - c₁)⁻¹ = 1
                        rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne_c.symm), map_one])⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hdiff_m hu
  have hdisj : ∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂) := by
    intro P ⟨hP1, hP2⟩
    have hcontra_fP : f ∈ P.1 → False := fun hfP => by
      have hf1_P : (⟨f - algebraMap C K c₁, P.1.sub_mem hfP (P.1.algebraMap_mem c₁)⟩ : P.1) ∈ maximalIdeal P.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D₁.1 (hfc c₁)).mp h₁
        exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP1).toRingHom)
      have hf2_P : (⟨f - algebraMap C K c₂, P.1.sub_mem hfP (P.1.algebraMap_mem c₂)⟩ : P.1) ∈ maximalIdeal P.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D₂.1 (hfc c₂)).mp h₂
        exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP2).toRingHom)
      have hdiff_m : (⟨algebraMap C K (c₂ - c₁), P.1.algebraMap_mem _⟩ : P.1) ∈ maximalIdeal P.1 := by
        have heq : (⟨algebraMap C K (c₂ - c₁), P.1.algebraMap_mem _⟩ : P.1) =
            ⟨f - algebraMap C K c₁, P.1.sub_mem hfP (P.1.algebraMap_mem c₁)⟩ -
            ⟨f - algebraMap C K c₂, P.1.sub_mem hfP (P.1.algebraMap_mem c₂)⟩ :=
          Subtype.ext (by change algebraMap C K (c₂ - c₁) = (f - algebraMap C K c₁) - (f - algebraMap C K c₂)
                          rw [map_sub]; ring)
        rw [heq]; exact (maximalIdeal P.1).sub_mem hf1_P hf2_P
      have hu : IsUnit (⟨algebraMap C K (c₂ - c₁), P.1.algebraMap_mem _⟩ : P.1) :=
        isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K (c₂ - c₁)⁻¹, P.1.algebraMap_mem _⟩,
          Subtype.ext (by change algebraMap C K (c₂ - c₁) * algebraMap C K (c₂ - c₁)⁻¹ = 1
                          rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne_c.symm), map_one])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hdiff_m hu
    rcases hno P with hfP | hfinvP
    · exact hcontra_fP hfP
    · have hfinv_m : (⟨f⁻¹, hfinvP⟩ : P.1) ∈ maximalIdeal P.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt (x := (⟨f⁻¹, hfinvP⟩ : P.1)) hnot
        rw [inv_inv] at h; exact hcontra_fP h
      let w : P.1 := ⟨1 - algebraMap C K c₁ * f⁻¹, P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP)⟩
      have hw_not_m : w ∉ maximalIdeal P.1 := by
        intro hwm
        have hcf : (⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ : P.1) ∈ maximalIdeal P.1 :=
          (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 c₁) hfinv_m
        have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
          have heq : (1 : P.1) = w + ⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ :=
            Subtype.ext (by change (1 : K) = (1 - algebraMap C K c₁ * f⁻¹) + algebraMap C K c₁ * f⁻¹; ring)
          rw [heq]; exact (maximalIdeal P.1).add_mem hwm hcf
        exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hwinv : w.1⁻¹ ∈ P.1 := inv_mem_of_notMem_maximalIdeal_pt hw_not_m
      have hsub_inv_P : (f - algebraMap C K c₁)⁻¹ ∈ P.1 := by
        have heq : (f - algebraMap C K c₁)⁻¹ = f⁻¹ * w.1⁻¹ := by
          change (f - algebraMap C K c₁)⁻¹ = f⁻¹ * (1 - algebraMap C K c₁ * f⁻¹)⁻¹
          have h1 : f - algebraMap C K c₁ = f * (1 - algebraMap C K c₁ * f⁻¹) := by
            rw [mul_sub, mul_one, ← mul_assoc, mul_comm f, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
          rw [h1, mul_inv, mul_comm]
        rw [heq]; exact P.1.mul_mem hfinvP hwinv
      have hnn : 0 ≤ S.ordVal D₁ (f - algebraMap C K c₁)⁻¹ :=
        (dvrOrd_nonneg_iff D₁.1 (inv_ne_zero (hfc c₁))).mpr (hP1 hsub_inv_P)
      rw [ordVal_inv S D₁ (hfc c₁)] at hnn; omega
  refine ⟨hne, hdisj, ?_⟩
  rw [inter_single_single S D₁ D₂, one_mul, one_mul, primeInter_of_ne S hne]
  suffices primeInterDistinct S D₁ D₂ = 0 by rw [this]; rfl
  rw [primeInterDistinct_eq_sum_of_subset S hne ∅ (fun P h1 h2 => (hdisj P ⟨h1, h2⟩).elim)]
  simp
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma disjoint_of_fin_and_inf_fiber {S : SmoothProjSurface C K} {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K)) (hno : NoBasePt S f)
    {D₁ D₂ : S.toProjModel.PrimeDiv} {c₁ : C}
    (h₁ : 0 < S.ordVal D₁ (f - algebraMap C K c₁))
    (h₂ : S.ordVal D₂ f < 0) :
    D₁ ≠ D₂ ∧ (∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂)) ∧
      inter S (Finsupp.single D₁ 1) (Finsupp.single D₂ 1) = 0 := by
  have hf0 : f ≠ 0 := fun h => hf_nc ⟨0, by rw [map_zero, h]⟩
  have hfc : f - algebraMap C K c₁ ≠ 0 := fun h => hf_nc ⟨c₁, (sub_eq_zero.mp h).symm⟩
  have hne : D₁ ≠ D₂ := by
    rintro rfl
    have h1_in : f - algebraMap C K c₁ ∈ D₁.1 := ((dvrOrd_pos_iff D₁.1 hfc).mp h₁).1
    have hf_in : f ∈ D₁.1 := by
      have : f = (f - algebraMap C K c₁) + algebraMap C K c₁ := by ring
      rw [this]; exact D₁.1.add_mem h1_in (D₁.1.algebraMap_mem c₁)
    have hnn : 0 ≤ S.ordVal D₁ f := (dvrOrd_nonneg_iff D₁.1 hf0).mpr hf_in
    omega
  have hdisj : ∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv D₁ ∧ P.onDiv D₂) := by
    intro P ⟨hP1, hP2⟩
    rcases hno P with hfP | hfinvP
    · have hnn : 0 ≤ S.ordVal D₂ f := (dvrOrd_nonneg_iff D₂.1 hf0).mpr (hP2 hfP)
      omega
    · have hfinv_m : (⟨f⁻¹, hfinvP⟩ : P.1) ∈ maximalIdeal P.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        have hpos : 0 < S.ordVal D₂ f⁻¹ := by rw [ordVal_inv S D₂ hf0]; omega
        obtain ⟨_, hmD⟩ := (dvrOrd_pos_iff D₂.1 (inv_ne_zero hf0)).mp hpos
        exact (IsLocalRing.mem_maximalIdeal _).mp hmD (hu.map (Subalgebra.inclusion hP2).toRingHom)
      let w : P.1 := ⟨1 - algebraMap C K c₁ * f⁻¹, P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP)⟩
      have hw_not_m : w ∉ maximalIdeal P.1 := by
        intro hwm
        have hcf : (⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ : P.1) ∈ maximalIdeal P.1 :=
          (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 c₁) hfinv_m
        have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
          have heq : (1 : P.1) = w + ⟨algebraMap C K c₁ * f⁻¹, P.1.mul_mem (P.1.algebraMap_mem c₁) hfinvP⟩ :=
            Subtype.ext (by change (1 : K) = (1 - algebraMap C K c₁ * f⁻¹) + algebraMap C K c₁ * f⁻¹; ring)
          rw [heq]; exact (maximalIdeal P.1).add_mem hwm hcf
        exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hwinv : w.1⁻¹ ∈ P.1 := inv_mem_of_notMem_maximalIdeal_pt hw_not_m
      have hsub_inv_P : (f - algebraMap C K c₁)⁻¹ ∈ P.1 := by
        have heq : (f - algebraMap C K c₁)⁻¹ = f⁻¹ * w.1⁻¹ := by
          change (f - algebraMap C K c₁)⁻¹ = f⁻¹ * (1 - algebraMap C K c₁ * f⁻¹)⁻¹
          have h1 : f - algebraMap C K c₁ = f * (1 - algebraMap C K c₁ * f⁻¹) := by
            rw [mul_sub, mul_one, ← mul_assoc, mul_comm f, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
          rw [h1, mul_inv, mul_comm]
        rw [heq]; exact P.1.mul_mem hfinvP hwinv
      have hnn : 0 ≤ S.ordVal D₁ (f - algebraMap C K c₁)⁻¹ :=
        (dvrOrd_nonneg_iff D₁.1 (inv_ne_zero hfc)).mpr (hP1 hsub_inv_P)
      rw [ordVal_inv S D₁ hfc] at hnn; omega
  refine ⟨hne, hdisj, ?_⟩
  rw [inter_single_single S D₁ D₂, one_mul, one_mul, primeInter_of_ne S hne]
  suffices primeInterDistinct S D₁ D₂ = 0 by rw [this]; rfl
  rw [primeInterDistinct_eq_sum_of_subset S hne ∅ (fun P h1 h2 => (hdisj P ⟨h1, h2⟩).elim)]
  simp
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma ratLiftGraph_disjoint {S : SmoothProjSurface C K}
    (hnoZ : NoBasePt S (zk C K)) {z₁ z₂ : C} (hne : z₁ ≠ z₂)
    {C₁ C₂ : S.toProjModel.PrimeDiv}
    (h₁ : IsRatLiftGraph S z₁ C₁) (h₂ : IsRatLiftGraph S z₂ C₂) :
    C₁ ≠ C₂ ∧ (∀ P : S.toProjModel.ClosedPt, ¬ (P.onDiv C₁ ∧ P.onDiv C₂)) ∧
      inter S (Finsupp.single C₁ 1) (Finsupp.single C₂ 1) = 0 :=
  disjoint_of_distinct_fiber (zk_notMem_range (C := C) (K := K)) hnoZ hne h₁.1 h₂.1
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma vertical_iff_inter_poleDiv_eq_zero (S : SmoothProjSurface C K) {f : K}
    (hf_nc : f ∉ Set.range (algebraMap C K)) (hno : NoBasePt S f)
    (D : S.toProjModel.PrimeDiv) :
    (S.ordVal D f < 0 ∨ ∃ c₀ : C, 0 < S.ordVal D (f - algebraMap C K c₀)) ↔
      inter S (poleDiv S f) (Finsupp.single D 1) = 0 := by
  have hf0 : f ≠ 0 := fun h => hf_nc ⟨0, by rw [map_zero, h]⟩
  have hfc : ∀ c : C, f - algebraMap C K c ≠ 0 := fun c h => hf_nc ⟨c, (sub_eq_zero.mp h).symm⟩
  constructor
  · exact inter_poleDiv_single_vertical_eq_zero S hf_nc hno
  · intro hinter0
    by_contra hnot
    push Not at hnot
    obtain ⟨hge0, hle0⟩ := hnot
    have hfD0 : S.ordVal D f = 0 := by
      have hle := hle0 0; rw [map_zero, sub_zero] at hle; omega
    have hhoriz : ∀ c : C, S.ordVal D (f - algebraMap C K c) = 0 := fun c => by
      have hf_in : f ∈ D.1 := (dvrOrd_nonneg_iff D.1 hf0).mp (by unfold SmoothProjSurface.ordVal at hfD0; omega)
      have hge : 0 ≤ S.ordVal D (f - algebraMap C K c) :=
        (dvrOrd_nonneg_iff D.1 (hfc c)).mpr (D.1.sub_mem hf_in (D.1.algebraMap_mem c))
      have hle := hle0 c; omega
    obtain ⟨hfbar_nc, hfin, hEq⟩ := inter_poleDiv_single_horiz_eq_finrank S hf_nc hno hfD0 hhoriz
    have : FiniteDimensional (RatFunc C) (LxOf hfbar_nc) := hfin
    have hpos : 0 < Module.finrank (RatFunc C) (LxOf hfbar_nc) := Module.finrank_pos
    omega
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
theorem ratLiftGraph_local_x_param {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) (P : S.toProjModel.ClosedPt) (hPC : P.onDiv C_i) :
    ∃ (x : P.1),
      ((∃ x₀ : C, x.1 = Xk C K - algebraMap C K x₀) ∨ x.1 = (Xk C K)⁻¹) ∧
      maximalIdeal P.1 = Ideal.span ({localEq S P C_i, x} : Set P.1) := by
  have hX0_ne : Xk C K ≠ 0 := Xk_ne_zero
  have hX_nc : Xk C K ∉ Set.range (algebraMap C K) := Xk_notMem_range
  have hC_horiz : S.ordVal C_i (Xk C K) = 0 ∧ ∀ c : C, S.ordVal C_i (Xk C K - algebraMap C K c) = 0 := by
    have hnv : ¬ (S.ordVal C_i (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S.ordVal C_i (Xk C K - algebraMap C K c₀)) := by
      rw [vertical_iff_inter_poleDiv_eq_zero S hX_nc hnoX C_i, poleDiv_X0_eq S, hG.2]; omega
    push Not at hnv
    have h0 : S.ordVal C_i (Xk C K) = 0 := by have := hnv.2 0; rw [map_zero, sub_zero] at this; omega
    refine ⟨h0, fun c => ?_⟩
    have hin : Xk C K ∈ C_i.1 := (dvrOrd_nonneg_iff C_i.1 hX0_ne).mp (by unfold SmoothProjSurface.ordVal at h0; omega)
    have hge : 0 ≤ S.ordVal C_i (Xk C K - algebraMap C K c) :=
      (dvrOrd_nonneg_iff C_i.1 (Xk_sub_const_ne_zero c)).mpr (C_i.1.sub_mem hin (C_i.1.algebraMap_mem c))
    have := hnv.2 c; omega
  have hfinish : ∀ (x : P.1), x ∈ maximalIdeal P.1 → x ≠ 0 → S.ordVal C_i x.1 = 0 →
      inter S (zeroDiv S x.1) (Finsupp.single C_i 1) = 1 →
      maximalIdeal P.1 = Ideal.span ({localEq S P C_i, x} : Set P.1) := by
    intro x hxm hx0 hx_ord hinter1
    have hx1 : x.1 ≠ 0 := fun h => hx0 (Subtype.ext h)
    let T : Finset S.toProjModel.PrimeDiv := (zeroDiv S x.1).support
    have hT : ∀ D : S.toProjModel.PrimeDiv, P.onDiv D → S.ordVal D x.1 ≠ 0 → D ∈ T := fun D hPD hne => by
      have hnn : 0 ≤ S.ordVal D x.1 := (dvrOrd_nonneg_iff D.1 hx1).mpr (hPD x.2)
      exact Finsupp.mem_support_iff.mpr (by rw [zeroDiv_apply]; omega)
    have hlen_sum := localInterLength_eq_sum_ordVal S P C_i hPC hx0 hx_ord T hT
    have hsum_le : ∑ D ∈ T, S.ordVal D x.1 * (localInter S P D C_i : ℤ) ≤
        inter S (zeroDiv S x.1) (Finsupp.single C_i 1) := by
      rw [inter_single_one_right, Finsupp.sum]
      refine Finset.sum_le_sum fun D hD => ?_
      have hD_pos : 0 < S.ordVal D x.1 := by
        have := Finsupp.mem_support_iff.mp hD; rw [zeroDiv_apply] at this; omega
      have hDC : D ≠ C_i := fun hEq => by subst hEq; omega
      have hzd : zeroDiv S x.1 D = S.ordVal D x.1 := by rw [zeroDiv_apply]; omega
      rw [hzd, primeInter_of_ne S hDC]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hD_pos)
      by_cases hPD : P.onDiv D
      · exact_mod_cast (by
          unfold primeInterDistinct; rw [dite_eq_right hDC]
          exact Finset.single_le_sum (f := fun Q => localInter S Q D C_i) (fun _ _ => Nat.zero_le _)
            ((finite_common_closedPt S hDC).mem_toFinset.mpr ⟨hPD, hPC⟩) : localInter S P D C_i ≤ primeInterDistinct S D C_i)
      · rw [localInter_eq_zero_of_not_onDiv_left S P hPD C_i]; exact Nat.cast_nonneg _
    have hlen_le1 : LocalSurface2D7000.localInterLength P.1 x (localEq S P C_i) ≤ 1 := by omega
    have hcop : ∀ (p : Ideal P.1) [p.IsPrime], p.height = 1 → ¬ (x ∈ p ∧ localEq S P C_i ∈ p) :=
      coprime_localEq_of_ordVal_zero S C_i hPC hx0 hx_ord
    have hI_le : Ideal.span ({x, localEq S P C_i} : Set P.1) ≤ maximalIdeal P.1 := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hxm, IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C_i hPC ▸ (primeDiv_comap_height_one S P C_i hPC).1).ne_top
        (Ideal.subset_span rfl)⟩
    have hI_ne_top : Ideal.span ({x, localEq S P C_i} : Set P.1) ≠ ⊤ := fun htop =>
      (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
    have hlen_ne : Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) ≠ ⊤ :=
      LocalSurface2D7000.length_quotient_span_pair_ne_top hx0 hcop
    have hlen_pos : 0 < LocalSurface2D7000.localInterLength P.1 x (localEq S P C_i) := by
      unfold LocalSurface2D7000.localInterLength
      have hnt : Nontrivial (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) :=
        Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
      have hne0 : Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) ≠ 0 :=
        ne_of_gt (Module.length_pos_iff.mpr hnt)
      have : (Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1))).toNat ≠ 0 :=
        fun h0 => hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
      omega
    have hlen1 : Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) = 1 := by
      unfold LocalSurface2D7000.localInterLength at hlen_le1 hlen_pos
      have htoNat : (Module.length P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1))).toNat = 1 := by omega
      rw [← ENat.natCast_toNat hlen_ne, htoNat]; rfl
    have hsimple : IsSimpleModule P.1 (P.1 ⧸ Ideal.span ({x, localEq S P C_i} : Set P.1)) :=
      Module.length_eq_one_iff.mp hlen1
    have hI_max : (Ideal.span ({x, localEq S P C_i} : Set P.1)).IsMaximal :=
      ideal_isMaximal_of_isSimpleModule_quot hsimple
    rw [Set.pair_comm]
    exact (IsLocalRing.eq_maximalIdeal hI_max).symm
  have hfin_X : Xk C K ∈ P.1 → ∃ (x : P.1),
      ((∃ x₀ : C, x.1 = Xk C K - algebraMap C K x₀) ∨ x.1 = (Xk C K)⁻¹) ∧
      maximalIdeal P.1 = Ideal.span ({localEq S P C_i, x} : Set P.1) := fun hXP => by
    let x₀ : C := P.ev ⟨Xk C K, hXP⟩
    let x : P.1 := ⟨Xk C K - algebraMap C K x₀, P.1.sub_mem hXP (P.1.algebraMap_mem x₀)⟩
    have hxm : x ∈ maximalIdeal P.1 := by
      rw [← ProjModel.ClosedPt.ev_eq_zero_iff P]
      change P.ev (⟨Xk C K, hXP⟩ - algebraMap C P.1 x₀) = 0
      rw [map_sub, P.ev.commutes]; exact sub_self _
    have hx0 : x ≠ 0 := fun h => Xk_sub_const_ne_zero x₀ (congr_arg Subtype.val h)
    have hlin : zeroDiv S x.1 = poleDivX S + S.principalDiv x.1 := by
      have h1 := principalDiv_eq_zeroDiv_sub_poleDiv S (Xk_sub_const_ne_zero x₀)
      have h2 : poleDiv S x.1 = poleDivX S := by
        change poleDiv S (Xk C K - algebraMap C K x₀) = poleDivX S
        rw [poleDiv_sub_const S x₀ (Xk_sub_const_ne_zero x₀), poleDiv_X0_eq S]
      change zeroDiv S (Xk C K - algebraMap C K x₀) = poleDivX S + S.principalDiv (Xk C K - algebraMap C K x₀)
      rw [← h2, h1]; abel
    have hinter1 : inter S (zeroDiv S x.1) (Finsupp.single C_i 1) = 1 := by
      rw [hlin, map_add, LinearMap.add_apply, hG.2, inter_principalDiv_left S x.1, add_zero]
    exact ⟨x, Or.inl ⟨x₀, rfl⟩, hfinish x hxm hx0 (hC_horiz.2 x₀) hinter1⟩
  rcases hnoX P with hXP | hXinvP
  · exact hfin_X hXP
  · by_cases hXinv_m : (⟨(Xk C K)⁻¹, hXinvP⟩ : P.1) ∈ maximalIdeal P.1
    · let x : P.1 := ⟨(Xk C K)⁻¹, hXinvP⟩
      have hx0 : x ≠ 0 := fun h => inv_ne_zero hX0_ne (congr_arg Subtype.val h)
      have hx_ord : S.ordVal C_i x.1 = 0 := by
        change S.ordVal C_i (Xk C K)⁻¹ = 0; rw [ordVal_inv S C_i hX0_ne, hC_horiz.1, neg_zero]
      have hzd_eq : zeroDiv S x.1 = poleDivX S := by
        ext D; rw [zeroDiv_apply, poleDivX_apply, ordVal_inv S D hX0_ne]
      have hinter1 : inter S (zeroDiv S x.1) (Finsupp.single C_i 1) = 1 := by rw [hzd_eq]; exact hG.2
      exact ⟨x, Or.inr rfl, hfinish x hXinv_m hx0 hx_ord hinter1⟩
    · have hXP : Xk C K ∈ P.1 := by
        have h := inv_mem_of_notMem_maximalIdeal_pt (x := (⟨(Xk C K)⁻¹, hXinvP⟩ : P.1)) hXinv_m
        rwa [inv_inv] at h
      exact hfin_X hXP
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma ratLiftGraph_isSmoothCurve {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) :
    IsSmoothCurve S C_i := fun P hPC => by
  obtain ⟨x, _, hmax⟩ := ratLiftGraph_local_x_param hnoX hG P hPC
  exact (param_left_multAt_one hmax).2
theorem ratLiftGraph_adjunction {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    {z_i : C} {C_i : S.toProjModel.PrimeDiv} (hG : IsRatLiftGraph S z_i C_i) :
    inter S (canonicalDiv S + Finsupp.single C_i 1) (Finsupp.single C_i 1) = -2 ∧
      inter S (differentDiv S) (Finsupp.single C_i 1) =
        - inter S (Finsupp.single C_i 1) (Finsupp.single C_i 1) := by
  have hsm : IsSmoothCurve S C_i := ratLiftGraph_isSmoothCurve hnoX hG
  have hX0_ne : Xk C K ≠ 0 := Xk_ne_zero
  have hX_nc : Xk C K ∉ Set.range (algebraMap C K) := Xk_notMem_range
  have hC_horiz : S.ordVal C_i (Xk C K) = 0 ∧ ∀ c : C, S.ordVal C_i (Xk C K - algebraMap C K c) = 0 := by
    have hnv : ¬ (S.ordVal C_i (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S.ordVal C_i (Xk C K - algebraMap C K c₀)) := by
      rw [vertical_iff_inter_poleDiv_eq_zero S hX_nc hnoX C_i, poleDiv_X0_eq S, hG.2]; omega
    push Not at hnv
    have h0 : S.ordVal C_i (Xk C K) = 0 := by have := hnv.2 0; rw [map_zero, sub_zero] at this; omega
    refine ⟨h0, fun c => ?_⟩
    have hin : Xk C K ∈ C_i.1 := (dvrOrd_nonneg_iff C_i.1 hX0_ne).mp (by unfold SmoothProjSurface.ordVal at h0; omega)
    have hge : 0 ≤ S.ordVal C_i (Xk C K - algebraMap C K c) :=
      (dvrOrd_nonneg_iff C_i.1 (Xk_sub_const_ne_zero c)).mpr (C_i.1.sub_mem hin (C_i.1.algebraMap_mem c))
    have := hnv.2 c; omega
  obtain ⟨hxbar_nc, hfin_x, hdeg_x⟩ := inter_poleDiv_single_horiz_eq_finrank S hX_nc hnoX hC_horiz.1 hC_horiz.2
  rw [poleDiv_X0_eq S, hG.2] at hdeg_x
  have hfinrank1 : Module.finrank (RatFunc C) (LxOf hxbar_nc) = 1 := by omega
  let L := IsLocalRing.ResidueField C_i.1
  let e_rat : RatFunc C ≃ₐ[C] L := by
    have hbij : Function.Bijective (ratFuncHomOfTrans hxbar_nc) := by
      refine ⟨(ratFuncHomOfTrans hxbar_nc).injective, ?_⟩
      intro y
      let f : RatFunc C →ₗ[RatFunc C] LxOf hxbar_nc := Algebra.linearMap (RatFunc C) (LxOf hxbar_nc)
      have htop : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [LinearMap.finrank_range_of_inj (algebraMap (RatFunc C) (LxOf hxbar_nc)).injective,
          Module.finrank_self, hfinrank1])
      obtain ⟨r, hr⟩ := (htop ▸ Submodule.mem_top : (show LxOf hxbar_nc from y) ∈ LinearMap.range f)
      exact ⟨r, hr⟩
    exact AlgEquiv.ofBijective (ratFuncHomOfTrans hxbar_nc) hbij
  let : Algebra (RatFunc C) L := e_rat.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower C (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun c => (e_rat.commutes c).symm
  let : Algebra C[X] L := ((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  have : IsScalarTower C[X] (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C C[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c = algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
    rw [← IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  let : Algebra (CurveRR7000.InftyRing C) L :=
    ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
  have : IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C (CurveRR7000.InftyRing C) L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C L c =
      algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C)
        (algebraMap C (CurveRR7000.InftyRing C) c))
    rw [← IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
      ← IsScalarTower.algebraMap_apply C (RatFunc C) L]
  have : FiniteDimensional (RatFunc C) L := hfin_x
  have : Algebra.IsSeparable (RatFunc C) L := by
    refine ⟨fun y => ?_⟩
    obtain ⟨r, rfl⟩ := e_rat.surjective y
    show (minpoly (RatFunc C) (algebraMap (RatFunc C) L r)).Separable
    rw [minpoly.eq_X_sub_C]; exact Polynomial.separable_X_sub_C
  have hfin1_L : Module.finrank (RatFunc C) L = 1 := hfinrank1
  have htame1 : ringChar C = 0 ∨ Module.finrank (RatFunc C) L < ringChar C := by
    rw [hfin1_L]
    rcases CharP.char_is_prime_or_zero C (ringChar C) with hp | h0
    · exact Or.inr hp.one_lt
    · exact Or.inl h0
  have hram1 : ∀ v : CurveRR7000.Place C L, CurveRR7000.Place.ramificationIdx C L v = 1 := fun v => by
    have hpos : 0 < CurveRR7000.Place.ramificationIdx C L v := CurveRR7000.Place.ramificationIdx_pos C L v
    have hle : CurveRR7000.Place.ramificationIdx C L v ≤ 1 := by
      cases v with
      | inl w =>
        have hunder_ne : w.asIdeal.under C[X] ≠ ⊥ := by
          intro hbot
          have : Algebra.IsIntegral C[X] (CurveRR7000.O_fin C L) := IsIntegralClosure.isIntegral_algebra C[X] L
          exact w.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
        let p : HeightOneSpectrum C[X] := ⟨w.asIdeal.under C[X], inferInstance, hunder_ne⟩
        have : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
        let : Fintype (p.asIdeal.primesOver (CurveRR7000.O_fin C L)) := Fintype.ofFinite _
        have hsum := Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (CurveRR7000.O_fin C L)
        rw [CurveRR7000.finrank_O_fin C L, hfin1_L] at hsum
        have h1 : w.asIdeal.ramificationIdx C[X] * w.asIdeal.inertiaDeg C[X] ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun Q : p.asIdeal.primesOver (CurveRR7000.O_fin C L) =>
              Q.1.ramificationIdx C[X] * Q.1.inertiaDeg C[X]) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ ⟨w.asIdeal, w.isPrime, inferInstance⟩)
        have hfp : 0 < w.asIdeal.inertiaDeg C[X] := Ideal.inertiaDeg_pos w.asIdeal C[X]
        exact Nat.le_of_mul_le_mul_right (h1.trans (Nat.le_mul_of_pos_right 1 hfp)) hfp
      | inr w =>
        have := CurveRR7000.inftyPlace_liesOver C L w
        let : Fintype ((CurveRR7000.inftyMaxIdeal C).asIdeal.primesOver (CurveRR7000.O_inf C L)) := Fintype.ofFinite _
        have hsum := Ideal.sum_ramification_inertia_eq_finrank (CurveRR7000.inftyMaxIdeal C).asIdeal (CurveRR7000.O_inf C L)
        rw [CurveRR7000.finrank_O_inf C L, hfin1_L] at hsum
        have h1 : w.asIdeal.ramificationIdx (CurveRR7000.InftyRing C) *
            w.asIdeal.inertiaDeg (CurveRR7000.InftyRing C) ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun Q : (CurveRR7000.inftyMaxIdeal C).asIdeal.primesOver (CurveRR7000.O_inf C L) =>
              Q.1.ramificationIdx (CurveRR7000.InftyRing C) * Q.1.inertiaDeg (CurveRR7000.InftyRing C))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨w.asIdeal, w.isPrime, inferInstance⟩)
        have hfp : 0 < w.asIdeal.inertiaDeg (CurveRR7000.InftyRing C) :=
          Ideal.inertiaDeg_pos w.asIdeal (CurveRR7000.InftyRing C)
        exact Nat.le_of_mul_le_mul_right (h1.trans (Nat.le_mul_of_pos_right 1 hfp)) hfp
    omega
  have hg0 : CurveRR7000.genus C L = 0 := by
    have hrh := CurveRR7000.tame_riemannHurwitz_isAlgClosed C L htame1
    rw [hfin1_L] at hrh
    have hsum0 : (CurveRR7000.diffDiv C L).support.sum
        (fun P => ((CurveRR7000.Place.ramificationIdx C L P : ℤ) - 1)) = 0 :=
      Finset.sum_eq_zero fun P _ => by rw [hram1 P]; norm_num
    rw [hsum0] at hrh
    omega
  have hadj := smooth_adjunction_eq_two_genus_sub_two S C_i hsm
  rw [hg0] at hadj
  have hKC : inter S (canonicalDiv S + Finsupp.single C_i 1) (Finsupp.single C_i 1) = -2 := by
    simpa using hadj
  have hBC : inter S (poleDivZ S) (Finsupp.single C_i 1) = 0 := ratLiftGraph_inter_B_eq_zero hnoZ hG
  have hRC : inter S (differentDiv S) (Finsupp.single C_i 1) =
      - inter S (Finsupp.single C_i 1) (Finsupp.single C_i 1) := by
    unfold differentDiv
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hG.2, hBC]
    simp only [map_add, LinearMap.add_apply] at hKC
    linarith
  exact ⟨hKC, hRC⟩
theorem ratLiftGraph_ell_pos_of_G_pos {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : inter S (poleDivX S) (poleDivZ S) = (Module.finrank (K0Field C) K : ℤ))
    (hnef : ∀ D : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single D 1))
    (hGpos : 0 < inter S (differentDiv S) (poleDivZ S))
    {z_i : C} {C_i : S.toProjModel.PrimeDiv} (hG : IsRatLiftGraph S z_i C_i) :
    1 ≤ inter S (differentDiv S) (Finsupp.single C_i 1) := by
  have hnn : 0 ≤ inter S (differentDiv S) (Finsupp.single C_i 1) := hnef C_i
  by_contra hlt
  have hRC0 : inter S (differentDiv S) (Finsupp.single C_i 1) = 0 := by omega
  have hC2 : inter S (Finsupp.single C_i 1) (Finsupp.single C_i 1) = 0 := by
    have h := (ratLiftGraph_adjunction hnoX hnoZ hG).2; omega
  have hBC : inter S (poleDivZ S) (Finsupp.single C_i 1) = 0 := ratLiftGraph_inter_B_eq_zero hnoZ hG
  let d : ℤ := (Module.finrank (K0Field C) K : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr Module.finrank_pos
  have hAB_pos : 0 < inter S (poleDivX S) (poleDivZ S) := by rw [hAB]; exact hd_pos
  have hBA : inter S (poleDivZ S) (poleDivX S) = d := by rw [inter_comm, hAB]
  let v : S.Div := d • Finsupp.single C_i 1 - poleDivZ S
  let Rperp : S.Div := d • differentDiv S - (inter S (differentDiv S) (poleDivZ S)) • poleDivX S -
      (inter S (differentDiv S) (poleDivX S)) • poleDivZ S
  have hvA : inter S v (poleDivX S) = 0 := by
    dsimp only [v]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm S (Finsupp.single C_i 1) (poleDivX S), hG.2, hBA]; ring
  have hvB : inter S v (poleDivZ S) = 0 := by
    dsimp only [v]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm S (Finsupp.single C_i 1) (poleDivZ S), hBC, hBB]; ring
  have hv2 : inter S v v = 0 := by
    dsimp only [v]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm S (Finsupp.single C_i 1) (poleDivZ S), hC2, hBC, hBB]; ring
  have hRA : inter S Rperp (poleDivX S) = 0 := by
    dsimp only [Rperp]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hAA, hBA]; ring
  have hRB : inter S Rperp (poleDivZ S) = 0 := by
    dsimp only [Rperp]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hAB, hBB]; ring
  have hvR : inter S v Rperp = - d * inter S (differentDiv S) (poleDivZ S) := by
    dsimp only [v, Rperp]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm S (Finsupp.single C_i 1) (differentDiv S), hRC0,
      inter_comm S (Finsupp.single C_i 1) (poleDivX S), hG.2,
      inter_comm S (Finsupp.single C_i 1) (poleDivZ S), hBC,
      inter_comm S (poleDivZ S) (differentDiv S), hBA, hBB]
    ring
  have hvR_neg : inter S v Rperp < 0 := by nlinarith
  let t : ℤ := - (|inter S Rperp Rperp| + 1)
  let W : S.Div := t • v + Rperp
  have hWA : inter S W (poleDivX S) = 0 := by
    dsimp only [W]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, hvA, hRA]; ring
  have hWB : inter S W (poleDivZ S) = 0 := by
    dsimp only [W]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, hvB, hRB]; ring
  have hW2_le : inter S W W ≤ 0 :=
    inter_self_nonpos_of_perp_AB S (poleDivX S) (poleDivZ S) W hAA hBB hAB_pos hWA hWB
  have hW2_eq : inter S W W = 2 * t * inter S v Rperp + inter S Rperp Rperp := by
    dsimp only [W]
    simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      hv2, inter_comm S Rperp v]; ring
  have hpos_W2 : 0 < inter S W W := by
    rw [hW2_eq]
    have h1 : -|inter S Rperp Rperp| ≤ inter S Rperp Rperp := neg_abs_le _
    dsimp only [t]; nlinarith [abs_nonneg (inter S Rperp Rperp)]
  linarith
theorem ratLiftGraph_unramified_local_eq {S : SmoothProjSurface C K}
    (hnoZ : NoBasePt S (zk C K))
    {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) (hRC0 : differentDiv S C_i = 0)
    (P : S.toProjModel.ClosedPt) (hPC : P.onDiv C_i)
    {x : P.1} (hx_form : (∃ x₀ : C, x.1 = Xk C K - algebraMap C K x₀) ∨ x.1 = (Xk C K)⁻¹)
    (hmax : maximalIdeal P.1 = Ideal.span ({localEq S P C_i, x} : Set P.1)) :
    let u := localEq S P C_i
    S.ordVal C_i (zk C K - algebraMap C K z_i) = 1 ∧
    derZ C K u.1 ≠ 0 ∧
    (derZ C K u.1)⁻¹ ∈ P.1 ∧
    (∀ W : S.toProjModel.PrimeDiv, P.onDiv W → S.ordVal W (derZ C K u.1)⁻¹ = differentDiv S W) ∧
    ∃ g : P.1,
      zk C K - algebraMap C K z_i = u.1 * g.1 ∧
      derZ C K g.1 / derZ C K u.1 ∈ P.1 ∧
      (derZ C K u.1)⁻¹ = g.1 + u.1 * (derZ C K g.1 / derZ C K u.1) ∧
      (LocalSurface2D7000.localInterLength P.1 g u : ℤ) ≤
        inter S (differentDiv S) (Finsupp.single C_i 1) := by
  dsimp only
  set u : P.1 := localEq S P C_i
  have hu0 : u.1 ≠ 0 := fun h => localEq_ne_zero S P C_i (Subtype.ext h)
  have hjac_spec := jac_params_ne_zero_and_div_mem S P hmax
  have hjac_ne0 : jac (C := C) u.1 x.1 ≠ 0 := hjac_spec.1
  have hderZ_x : derZ C K x.1 = 0 := by
    rcases hx_form with ⟨x₀, hxEq⟩ | hxEq
    · rw [hxEq, map_sub, derZ_X0, Derivation.map_algebraMap, sub_self]
    · rw [hxEq, Derivation.leibniz_inv, derZ_X0, smul_zero]
  have hderX_x : (∃ x₀ : C, x.1 = Xk C K - algebraMap C K x₀ ∧ derX C K x.1 = 1) ∨
      (x.1 = (Xk C K)⁻¹ ∧ derX C K x.1 = - x.1 ^ 2) := by
    rcases hx_form with ⟨x₀, hxEq⟩ | hxEq
    · left; refine ⟨x₀, hxEq, ?_⟩
      rw [hxEq, map_sub, derX_X0, Derivation.map_algebraMap, sub_zero]
    · right; refine ⟨hxEq, ?_⟩
      rw [hxEq, Derivation.leibniz_inv, derX_X0, smul_eq_mul, mul_one]
  have hjac_eq : jac (C := C) u.1 x.1 = - derZ C K u.1 * derX C K x.1 := by
    unfold jac; rw [hderZ_x]; ring
  have hderZ_u_ne0 : derZ C K u.1 ≠ 0 := fun h0 => by rw [h0, neg_zero, zero_mul] at hjac_eq; exact hjac_ne0 hjac_eq
  have hderX_x_ne0 : derX C K x.1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hjac_eq; exact hjac_ne0 hjac_eq
  have hDu_mem : ∀ h : P.1, derZ C K h.1 / derZ C K u.1 ∈ P.1 := fun h => by
    have heq : derZ C K h.1 / derZ C K u.1 = jac (C := C) h.1 x.1 / jac (C := C) u.1 x.1 := by
      have hjh : jac (C := C) h.1 x.1 = - derZ C K h.1 * derX C K x.1 := by unfold jac; rw [hderZ_x]; ring
      rw [hjh, hjac_eq]; field_simp [hderZ_u_ne0, hderX_x_ne0]
    rw [heq]; exact hjac_spec.2 h x

  have hzk_P : zk C K ∈ P.1 := by
    rcases hnoZ P with hzP | hzinvP
    · exact hzP
    · by_cases hzm : (⟨(zk C K)⁻¹, hzinvP⟩ : P.1) ∈ maximalIdeal P.1
      · exfalso
        let w : P.1 := ⟨1 - algebraMap C K z_i * (zk C K)⁻¹,
          P.1.sub_mem P.1.one_mem (P.1.mul_mem (P.1.algebraMap_mem z_i) hzinvP)⟩
        have hw_not_m : w ∉ maximalIdeal P.1 := fun hwm => by
          have hcf : (⟨algebraMap C K z_i * (zk C K)⁻¹, P.1.mul_mem (P.1.algebraMap_mem z_i) hzinvP⟩ : P.1) ∈ maximalIdeal P.1 :=
            (maximalIdeal P.1).mul_mem_left (algebraMap C P.1 z_i) hzm
          have h1m : (1 : P.1) ∈ maximalIdeal P.1 := by
            have heq : (1 : P.1) = w + ⟨algebraMap C K z_i * (zk C K)⁻¹, P.1.mul_mem (P.1.algebraMap_mem z_i) hzinvP⟩ :=
              Subtype.ext (by change (1 : K) = (1 - algebraMap C K z_i * (zk C K)⁻¹) + algebraMap C K z_i * (zk C K)⁻¹; ring)
            rw [heq]; exact (maximalIdeal P.1).add_mem hwm hcf
          exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
        have hwinv : w.1⁻¹ ∈ P.1 := inv_mem_of_notMem_maximalIdeal_pt hw_not_m
        have hsub_inv : (zk C K - algebraMap C K z_i)⁻¹ ∈ P.1 := by
          have heq : (zk C K - algebraMap C K z_i)⁻¹ = (zk C K)⁻¹ * w.1⁻¹ := by
            change (zk C K - algebraMap C K z_i)⁻¹ = (zk C K)⁻¹ * (1 - algebraMap C K z_i * (zk C K)⁻¹)⁻¹
            have h1 : zk C K - algebraMap C K z_i = zk C K * (1 - algebraMap C K z_i * (zk C K)⁻¹) := by
              rw [mul_sub, mul_one, ← mul_assoc, mul_comm (zk C K), mul_assoc, mul_inv_cancel₀ zk_ne_zero, mul_one]
            rw [h1, mul_inv, mul_comm]
          rw [heq]; exact P.1.mul_mem hzinvP hwinv
        have hnn : 0 ≤ S.ordVal C_i (zk C K - algebraMap C K z_i)⁻¹ :=
          (dvrOrd_nonneg_iff C_i.1 (inv_ne_zero (zk_sub_const_ne_zero z_i))).mpr (hPC hsub_inv)
        rw [ordVal_inv S C_i (zk_sub_const_ne_zero z_i)] at hnn; have := hG.1; omega
      · have h := inv_mem_of_notMem_maximalIdeal_pt (x := (⟨(zk C K)⁻¹, hzinvP⟩ : P.1)) hzm
        rwa [inv_inv] at h

  let zsub : P.1 := ⟨zk C K - algebraMap C K z_i, P.1.sub_mem hzk_P (P.1.algebraMap_mem z_i)⟩
  have hderZ_zsub : derZ C K zsub.1 = 1 := by
    change derZ C K (zk C K - algebraMap C K z_i) = 1
    rw [map_sub, derZ_z0, Derivation.map_algebraMap, sub_zero]
  have hinv_mem : (derZ C K u.1)⁻¹ ∈ P.1 := by
    have h := hDu_mem zsub
    rw [hderZ_zsub, one_div] at h; exact h

  have hord_R : ∀ W : S.toProjModel.PrimeDiv, P.onDiv W → S.ordVal W (derZ C K u.1)⁻¹ = differentDiv S W := by
    intro W hPW
    rw [differentDiv_apply, canonicalDiv_eq_neg_ordVal_jac S hPW hmax, hjac_eq,
      ordVal_mul S W (neg_ne_zero.mpr hderZ_u_ne0) hderX_x_ne0, ordVal_neg,
      ordVal_inv S W hderZ_u_ne0]
    have hB0 : poleDivZ S W = 0 := by
      rw [poleDivZ_apply]
      have hnn : 0 ≤ S.ordVal W (algebraMap (K0Field C) K (K0Field.z0 C)) :=
        (dvrOrd_nonneg_iff W.1 zk_ne_zero).mpr (hPW hzk_P)
      omega
    rcases hderX_x with ⟨x₀, hxEq, hd1⟩ | ⟨hxEq, hdx2⟩
    · have hXP : Xk C K ∈ P.1 := by
        have : Xk C K = x.1 + algebraMap C K x₀ := by rw [hxEq]; ring
        rw [this]; exact P.1.add_mem x.2 (P.1.algebraMap_mem x₀)
      have hA0 : poleDivX S W = 0 := by
        rw [poleDivX_apply]
        have hnn : 0 ≤ S.ordVal W (algebraMap (K0Field C) K (K0Field.X0 C)) :=
          (dvrOrd_nonneg_iff W.1 Xk_ne_zero).mpr (hPW hXP)
        omega
      rw [hd1, ordVal_one, hA0, hB0]; ring
    · have hx_ne0 : x.1 ≠ 0 := by rw [hxEq]; exact inv_ne_zero Xk_ne_zero
      have hA_eq : poleDivX S W = S.ordVal W x.1 := by
        rw [poleDivX_apply, hxEq, ordVal_inv S W Xk_ne_zero]
        have hnn : 0 ≤ S.ordVal W (Xk C K)⁻¹ := (dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hPW (hxEq ▸ x.2))
        rw [ordVal_inv S W Xk_ne_zero] at hnn
        change max 0 (-S.ordVal W (Xk C K)) = -S.ordVal W (Xk C K)
        omega
      rw [hdx2, ordVal_neg, ordVal_pow S W hx_ne0 2, hA_eq, hB0]; ring

  have hzsub_div : zsub ∈ Ideal.span ({u} : Set P.1) := by
    rw [← localEq_span_of_onDiv S P C_i hPC]
    exact ((dvrOrd_pos_iff C_i.1 (zk_sub_const_ne_zero z_i)).mp hG.1).2
  obtain ⟨g, hg_eq⟩ := Ideal.mem_span_singleton.mp hzsub_div
  have hg_val : zk C K - algebraMap C K z_i = u.1 * g.1 := congr_arg Subtype.val hg_eq
  have hDu_eq : (derZ C K u.1)⁻¹ = g.1 + u.1 * (derZ C K g.1 / derZ C K u.1) := by
    have h1 := congr_arg (derZ C K) hg_val
    rw [show derZ C K (zk C K - algebraMap C K z_i) = 1 from hderZ_zsub,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    field_simp [hderZ_u_ne0]
    linear_combination h1

  have hg_ord0 : S.ordVal C_i g.1 = 0 := by
    have hR_C : S.ordVal C_i (derZ C K u.1)⁻¹ = 0 := by rw [hord_R C_i hPC, hRC0]
    have hg0 : g.1 ≠ 0 := fun h0 => zk_sub_const_ne_zero z_i (by rw [hg_val, h0, mul_zero])
    have hnn : 0 ≤ S.ordVal C_i g.1 := (dvrOrd_nonneg_iff C_i.1 hg0).mpr (hPC g.2)
    by_contra hne0
    have hpos : 0 < S.ordVal C_i g.1 := by omega
    have hg_m : (⟨g.1, hPC g.2⟩ : C_i.1) ∈ maximalIdeal C_i.1 := ((dvrOrd_pos_iff C_i.1 hg0).mp hpos).2
    have hu_m : (⟨u.1, hPC u.2⟩ : C_i.1) ∈ maximalIdeal C_i.1 :=
      ((dvrOrd_pos_iff C_i.1 hu0).mp (by change 0 < S.ordVal C_i (localEq S P C_i).1; rw [ordVal_localEq_self S P C_i hPC]; omega)).2
    have hinv_m : (⟨(derZ C K u.1)⁻¹, hPC hinv_mem⟩ : C_i.1) ∈ maximalIdeal C_i.1 := by
      have heq : (⟨(derZ C K u.1)⁻¹, hPC hinv_mem⟩ : C_i.1) =
          ⟨g.1, hPC g.2⟩ + ⟨u.1, hPC u.2⟩ * ⟨derZ C K g.1 / derZ C K u.1, hPC (hDu_mem g)⟩ :=
        Subtype.ext hDu_eq
      rw [heq]
      exact (maximalIdeal C_i.1).add_mem hg_m ((maximalIdeal C_i.1).mul_mem_right _ hu_m)
    have hpos_inv : 0 < S.ordVal C_i (derZ C K u.1)⁻¹ :=
      (dvrOrd_pos_iff C_i.1 (inv_ne_zero hderZ_u_ne0)).mpr ⟨hPC hinv_mem, hinv_m⟩
    omega
  have hord_zsub : S.ordVal C_i (zk C K - algebraMap C K z_i) = 1 := by
    have hg0 : g.1 ≠ 0 := fun h0 => zk_sub_const_ne_zero z_i (by rw [hg_val, h0, mul_zero])
    rw [hg_val, ordVal_mul S C_i hu0 hg0, ordVal_localEq_self S P C_i hPC, hg_ord0, add_zero]

  have hlen_le : (LocalSurface2D7000.localInterLength P.1 g u : ℤ) ≤
      inter S (differentDiv S) (Finsupp.single C_i 1) := by
    let rP : P.1 := ⟨(derZ C K u.1)⁻¹, hinv_mem⟩
    have hrP_span : Ideal.span ({g, u} : Set P.1) = Ideal.span ({rP, u} : Set P.1) := by
      let q : P.1 := ⟨derZ C K g.1 / derZ C K u.1, hDu_mem g⟩
      have hrP_eq : rP = g + u * q := Subtype.ext hDu_eq
      apply le_antisymm
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
        have hg' : g = rP - q * u := by rw [hrP_eq]; ring
        rw [SetLike.mem_coe, hg']
        exact (Ideal.span ({rP, u} : Set P.1)).sub_mem (Ideal.subset_span (Set.mem_insert _ _))
          ((Ideal.span ({rP, u} : Set P.1)).mul_mem_left q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
        rw [SetLike.mem_coe, hrP_eq]
        exact (Ideal.span ({g, u} : Set P.1)).add_mem (Ideal.subset_span (Set.mem_insert _ _))
          ((Ideal.span ({g, u} : Set P.1)).mul_mem_right q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hlen_eq : LocalSurface2D7000.localInterLength P.1 g u =
        LocalSurface2D7000.localInterLength P.1 rP u := by
      unfold LocalSurface2D7000.localInterLength; rw [hrP_span]
    rw [hlen_eq]
    have hrP_ne0 : rP ≠ 0 := fun h => inv_ne_zero hderZ_u_ne0 (congr_arg Subtype.val h)
    have hrP_ord0 : S.ordVal C_i rP.1 = 0 := by rw [hord_R C_i hPC, hRC0]
    let T : Finset S.toProjModel.PrimeDiv := (differentDiv S).support
    have hT : ∀ W : S.toProjModel.PrimeDiv, P.onDiv W → S.ordVal W rP.1 ≠ 0 → W ∈ T := fun W hPW hne =>
      Finsupp.mem_support_iff.mpr (by rwa [← hord_R W hPW])
    rw [localInterLength_eq_sum_ordVal S P C_i hPC hrP_ne0 hrP_ord0 T hT, inter_single_one_right, Finsupp.sum]
    refine Finset.sum_le_sum fun W hW => ?_
    have hW_ne : W ≠ C_i := fun hEq => (Finsupp.mem_support_iff.mp hW) (hEq ▸ hRC0)
    have hRW_nn : 0 ≤ differentDiv S W := differentDiv_nonneg S W
    by_cases hPW : P.onDiv W
    · rw [hord_R W hPW, primeInter_of_ne S hW_ne]
      refine mul_le_mul_of_nonneg_left ?_ hRW_nn
      exact_mod_cast (by
        unfold primeInterDistinct; rw [dite_eq_right hW_ne]
        exact Finset.single_le_sum (f := fun Q => localInter S Q W C_i) (fun _ _ => Nat.zero_le _)
          ((finite_common_closedPt S hW_ne).mem_toFinset.mpr ⟨hPW, hPC⟩) :
          localInter S P W C_i ≤ primeInterDistinct S W C_i)
    · rw [localInter_eq_zero_of_not_onDiv_left S P hPW C_i, Nat.cast_zero, mul_zero]
      exact mul_nonneg hRW_nn (primeInter_nonneg_of_ne S hW_ne)
  exact ⟨hord_zsub, hderZ_u_ne0, hinv_mem, hord_R, g, hg_val, hDu_mem g, hDu_eq, hlen_le⟩
end RatLiftGraphs
section VerticalContact
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
def horizDifferent (S : SmoothProjSurface C K) : S.Div :=
  (differentDiv S).filter fun D => 0 < inter S (poleDivZ S) (Finsupp.single D 1)
def vertDifferent (S : SmoothProjSurface C K) : S.Div :=
  (differentDiv S).filter fun D => ¬ (0 < inter S (poleDivZ S) (Finsupp.single D 1))
def redHorizDifferent (S : SmoothProjSurface C K) : S.Div :=
  ∑ D_j ∈ (horizDifferent S).support, Finsupp.single D_j 1
lemma horizDifferent_apply (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    horizDifferent S D = if 0 < inter S (poleDivZ S) (Finsupp.single D 1) then differentDiv S D else 0 :=
  Finsupp.filter_apply _ _ _
lemma vertDifferent_apply (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    vertDifferent S D = if ¬ (0 < inter S (poleDivZ S) (Finsupp.single D 1)) then differentDiv S D else 0 :=
  Finsupp.filter_apply _ _ _
lemma redHorizDifferent_apply (S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    redHorizDifferent S D = if D ∈ (horizDifferent S).support then 1 else 0 := by
  unfold redHorizDifferent
  rw [div_finset_sum_apply]
  by_cases hD : D ∈ (horizDifferent S).support
  · rw [ite_eq_left hD, Finset.sum_eq_single D]
    · simp
    · intro D' _ hne; exact Finsupp.single_eq_of_ne hne.symm
    · intro hnot; exact absurd hD hnot
  · rw [ite_eq_right hD, Finset.sum_eq_zero]
    intro D' hD'
    have hne : D ≠ D' := fun hEq => hD (hEq.symm ▸ hD')
    exact Finsupp.single_eq_of_ne hne
lemma differentDiv_eq_horiz_add_vert (S : SmoothProjSurface C K) :
    differentDiv S = horizDifferent S + vertDifferent S := by
  ext D; rw [Finsupp.add_apply, horizDifferent_apply, vertDifferent_apply]
  split_ifs <;> simp
lemma horizDifferent_nonneg (S : SmoothProjSurface C K) : 0 ≤ horizDifferent S := fun D => by
  rw [Finsupp.zero_apply, horizDifferent_apply]
  by_cases h : 0 < inter S (poleDivZ S) (Finsupp.single D 1)
  · rw [ite_eq_left h]; exact div_nonneg_apply (differentDiv_nonneg S) D
  · rw [ite_eq_right h]
lemma vertDifferent_nonneg (S : SmoothProjSurface C K) : 0 ≤ vertDifferent S := fun D => by
  rw [Finsupp.zero_apply, vertDifferent_apply]
  by_cases h : ¬ (0 < inter S (poleDivZ S) (Finsupp.single D 1))
  · rw [ite_eq_left h]; exact div_nonneg_apply (differentDiv_nonneg S) D
  · rw [ite_eq_right h]
lemma redHorizDifferent_nonneg (S : SmoothProjSurface C K) : 0 ≤ redHorizDifferent S := fun D => by
  rw [Finsupp.zero_apply, redHorizDifferent_apply]; split_ifs <;> omega
lemma redHorizDifferent_le_horizDifferent (S : SmoothProjSurface C K) :
    redHorizDifferent S ≤ horizDifferent S := fun D => by
  rw [redHorizDifferent_apply]
  split_ifs with hD
  · have hne : horizDifferent S D ≠ 0 := Finsupp.mem_support_iff.mp hD
    have hnn : 0 ≤ horizDifferent S D := horizDifferent_nonneg S D
    omega
  · exact horizDifferent_nonneg S D
lemma redHorizDifferent_support (S : SmoothProjSurface C K) :
    (redHorizDifferent S).support = (horizDifferent S).support := by
  ext D; rw [Finsupp.mem_support_iff, redHorizDifferent_apply]; split_ifs with hD <;> simp [hD]
theorem ramified_shifts_card_le_Hv {S : SmoothProjSurface C K}
    (_hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    {ι : Type*} (I : Finset ι) (z : ι → C) (hz_inj : Set.InjOn z I) :
    ((I.filter fun i => ¬ IsUnramifiedShift S (z i)).card : ℤ) ≤
      inter S (vertDifferent S) (poleDivX S) := by
  let I_ram := I.filter fun i => ¬ IsUnramifiedShift S (z i)
  have hex_W : ∀ i ∈ I_ram, ∃ W : S.toProjModel.PrimeDiv,
      0 < S.ordVal W (zk C K - algebraMap C K (z i)) ∧
      0 < inter S (poleDivX S) (Finsupp.single W 1) ∧
      differentDiv S W ≠ 0 := fun i hi => by
    have hnr := (Finset.mem_filter.mp hi).2
    unfold IsUnramifiedShift at hnr; push Not at hnr; exact hnr
  let W_of : {i // i ∈ I_ram} → S.toProjModel.PrimeDiv := fun i => (hex_W i.1 i.2).choose
  have hW_spec : ∀ i : {i // i ∈ I_ram},
      0 < S.ordVal (W_of i) (zk C K - algebraMap C K (z i.1)) ∧
      0 < inter S (poleDivX S) (Finsupp.single (W_of i) 1) ∧
      differentDiv S (W_of i) ≠ 0 := fun i => (hex_W i.1 i.2).choose_spec
  have hW_inj : Function.Injective W_of := fun i j hEq => by
    apply Subtype.ext
    by_contra hne
    have hz_ne : z i.1 ≠ z j.1 := fun h => hne (hz_inj (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp j.2).1 h)
    have hdisj := disjoint_of_distinct_fiber (zk_notMem_range (C := C) (K := K)) hnoZ hz_ne
      (hW_spec i).1 (hW_spec j).1
    exact hdisj.1 hEq
  have hW_vert : ∀ i : {i // i ∈ I_ram}, W_of i ∈ (vertDifferent S).support := fun i => by
    rw [Finsupp.mem_support_iff, vertDifferent_apply]
    have hB0 : inter S (poleDivZ S) (Finsupp.single (W_of i) 1) = 0 := by
      rw [← poleDiv_z0_eq S]
      exact inter_poleDiv_single_vertical_eq_zero S (zk_notMem_range (C := C) (K := K)) hnoZ
        (Or.inr ⟨z i.1, (hW_spec i).1⟩)
    rw [ite_eq_left (by omega)]; exact (hW_spec i).2.2

  have hexp : inter S (vertDifferent S) (poleDivX S) =
      ∑ W ∈ (vertDifferent S).support, vertDifferent S W * inter S (poleDivX S) (Finsupp.single W 1) := by
    rw [inter_comm]
    conv_lhs => arg 2; rw [← Finsupp.sum_single (vertDifferent S)]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [show Finsupp.single W (vertDifferent S W) = vertDifferent S W • Finsupp.single W 1 from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
  rw [hexp]
  have hsub : I_ram.attach.image W_of ⊆ (vertDifferent S).support := by
    intro W hW; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact hW_vert i
  have hterm_nn : ∀ W ∈ (vertDifferent S).support,
      0 ≤ vertDifferent S W * inter S (poleDivX S) (Finsupp.single W 1) := fun W _ => by
    refine mul_nonneg (div_nonneg_apply (vertDifferent_nonneg S) W) ?_
    rw [← poleDiv_X0_eq S]
    exact inter_poleDiv_single_nonneg S (Xk_notMem_range (C := C) (K := K)) W
  calc (I_ram.card : ℤ) = (I_ram.attach.card : ℤ) := by rw [Finset.card_attach]
    _ = ((I_ram.attach.image W_of).card : ℤ) := by rw [Finset.card_image_of_injective _ hW_inj]
    _ = ∑ _W ∈ I_ram.attach.image W_of, (1 : ℤ) := by simp
    _ ≤ ∑ W ∈ I_ram.attach.image W_of, vertDifferent S W * inter S (poleDivX S) (Finsupp.single W 1) := by
          refine Finset.sum_le_sum fun W hW => ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
          have h1 : 1 ≤ vertDifferent S (W_of i) := by
            have hne := Finsupp.mem_support_iff.mp (hW_vert i)
            have hnn := div_nonneg_apply (vertDifferent_nonneg S) (W_of i); omega
          have h2 : 1 ≤ inter S (poleDivX S) (Finsupp.single (W_of i) 1) := by have := (hW_spec i).2.1; omega
          exact one_le_mul_of_one_le_of_one_le h1 h2
    _ ≤ ∑ W ∈ (vertDifferent S).support, vertDifferent S W * inter S (poleDivX S) (Finsupp.single W 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun W hW _ => hterm_nn W hW
omit [Algebra.IsSeparable (K0Field C) K] in
theorem inter_self_neg_of_perp_AB_of_effective_ne_zero {S : SmoothProjSurface C K}
    {A B Z : S.Div} (hAA : inter S A A = 0) (hBB : inter S B B = 0) (hAB : 0 < inter S A B)
    (hZ_eff : 0 ≤ Z) (hZ_ne : Z ≠ 0) (hZA : inter S Z A = 0) (hZB : inter S Z B = 0) :
    inter S Z Z < 0 := by
  have hle : inter S Z Z ≤ 0 := inter_self_nonpos_of_perp_AB S A B Z hAA hBB hAB hZA hZB
  by_contra hnot
  have hZ2 : inter S Z Z = 0 := by omega
  obtain ⟨π, _⟩ := exists_p2Projection S ∅
  let H₀ : S.Div := π.hyperplaneDiv 0
  have hZH_ne : inter S Z H₀ ≠ 0 := fun h0 =>
    hZ_ne (effective_eq_zero_of_inter_hyperplane_zero π (fun D => hZ_eff D) h0)
  let d : ℤ := inter S A B
  have hBA : inter S B A = d := inter_comm S B A
  let W : S.Div := d • H₀ - (inter S H₀ B) • A - (inter S H₀ A) • B
  have hWA : inter S W A = 0 := by
    dsimp only [W, d]; simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hAA, hBA]; ring
  have hWB : inter S W B = 0 := by
    dsimp only [W, d]; simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hBB]
    change d * inter S H₀ B - inter S H₀ B * d - inter S H₀ A * 0 = 0; ring
  have hZW : inter S Z W = d * inter S Z H₀ := by
    dsimp only [W]; simp only [map_sub, map_zsmul, smul_eq_mul, hZA, hZB]; ring
  have hZW_ne : inter S Z W ≠ 0 := by rw [hZW]; exact mul_ne_zero (ne_of_gt hAB) hZH_ne
  let t : ℤ := (inter S Z W) * (|inter S W W| + 1)
  let U : S.Div := t • Z + W
  have hUA : inter S U A = 0 := by
    dsimp only [U]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, hZA, hWA]; ring
  have hUB : inter S U B = 0 := by
    dsimp only [U]; simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, hZB, hWB]; ring
  have hU2_le : inter S U U ≤ 0 := inter_self_nonpos_of_perp_AB S A B U hAA hBB hAB hUA hUB
  have hU2_eq : inter S U U = 2 * (inter S Z W) ^ 2 * (|inter S W W| + 1) + inter S W W := by
    dsimp only [U, t]
    simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      hZ2, inter_comm S W Z]; ring
  have hZW2_pos : 1 ≤ (inter S Z W) ^ 2 := by
    have : 0 < (inter S Z W) ^ 2 := sq_pos_of_ne_zero hZW_ne; omega
  have hU2_pos : 0 < inter S U U := by
    rw [hU2_eq]
    have h1 : -|inter S W W| ≤ inter S W W := neg_abs_le _
    nlinarith [abs_nonneg (inter S W W)]
  linarith
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma inter_nonneg_of_effective_disjoint {S : SmoothProjSurface C K} {E₁ E₂ : S.Div}
    (h1 : 0 ≤ E₁) (h2 : 0 ≤ E₂) (hdisj : Disjoint E₁.support E₂.support) :
    0 ≤ inter S E₁ E₂ := by
  have hexp : inter S E₁ E₂ = ∑ D₁ ∈ E₁.support, ∑ D₂ ∈ E₂.support, E₁ D₁ * E₂ D₂ * primeInter S D₁ D₂ := by
    have hstep1 : inter S E₁ E₂ = ∑ D₁ ∈ E₁.support, inter S (Finsupp.single D₁ (E₁ D₁)) E₂ := by
      rw [inter_comm]
      conv_lhs => arg 2; rw [← Finsupp.sum_single E₁]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun D₁ _ => inter_comm S E₂ _
    rw [hstep1]
    refine Finset.sum_congr rfl fun D₁ _ => ?_
    conv_lhs => arg 2; rw [← Finsupp.sum_single E₂]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D₂ _ => ?_
    rw [inter_single_single S D₁ D₂]
  rw [hexp]
  refine Finset.sum_nonneg fun D₁ hD₁ => Finset.sum_nonneg fun D₂ hD₂ => ?_
  have hne : D₁ ≠ D₂ := fun hEq => Finset.disjoint_left.mp hdisj hD₁ (hEq ▸ hD₂)
  exact mul_nonneg (mul_nonneg (div_nonneg_apply h1 D₁) (div_nonneg_apply h2 D₂)) (primeInter_nonneg_of_ne S hne)
private lemma vert_block_inter_le_D_inter {S : SmoothProjSurface C K}
    (_hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hnef : ∀ D : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single D 1))
    {z_i : C} {C_i : S.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S z_i C_i) (_hunr : IsUnramifiedShift S z_i)
    {F : S.Div} (hF_eff : 0 ≤ F)
    (hF_lin : ∀ D : S.toProjModel.PrimeDiv, inter S F (Finsupp.single D 1) = inter S (poleDivX S) (Finsupp.single D 1))
    (hF_vert : ∀ V ∈ F.support, inter S (poleDivX S) (Finsupp.single V 1) = 0)
    (S₀ : Finset S.toProjModel.PrimeDiv)
    (hS₀_sub : S₀ ⊆ F.support)
    (hS₀_z : ∀ V ∈ S₀, 0 < S.ordVal V (zk C K - algebraMap C K z_i))
    (hS₀_E_disj : ∀ V ∈ (vertDifferent S).support, V ∉ S₀ → ∀ W ∈ S₀,
      inter S (Finsupp.single V 1) (Finsupp.single W 1) = 0) :
    let E₀ : S.Div := (vertDifferent S).filter (· ∈ S₀)
    inter S E₀ (Finsupp.single C_i 1) ≤ inter S (redHorizDifferent S) E₀ := by
  dsimp only
  let E₀ : S.Div := (vertDifferent S).filter (· ∈ S₀)
  have hE₀_eff : 0 ≤ E₀ := fun V => by
    rw [Finsupp.zero_apply, Finsupp.filter_apply]; split_ifs
    · exact vertDifferent_nonneg S V
    · exact le_rfl
  have hE₀_sub : E₀.support ⊆ S₀ := fun V hV => by
    have hne := Finsupp.mem_support_iff.mp hV
    rw [Finsupp.filter_apply] at hne; by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
  have hS₀_B0 : ∀ V ∈ S₀, inter S (poleDivZ S) (Finsupp.single V 1) = 0 := fun V hV => by
    rw [← poleDiv_z0_eq S]
    exact inter_poleDiv_single_vertical_eq_zero S (zk_notMem_range (C := C) (K := K)) hnoZ
      (Or.inr ⟨z_i, hS₀_z V hV⟩)
  have hS₀_A0 : ∀ V ∈ S₀, inter S (poleDivX S) (Finsupp.single V 1) = 0 := fun V hV =>
    hF_vert V (hS₀_sub hV)
  have hC_not_F : C_i ∉ F.support := fun hmem => by
    have := hF_vert C_i hmem; rw [hG.2] at this; omega
  have hC_not_S₀ : C_i ∉ S₀ := fun hmem => hC_not_F (hS₀_sub hmem)
  have hD_disj_S₀ : Disjoint (redHorizDifferent S).support S₀ := by
    rw [Finset.disjoint_left]
    intro D hD hS
    rw [redHorizDifferent_support, Finsupp.mem_support_iff, horizDifferent_apply] at hD
    have hB0 := hS₀_B0 D hS
    rw [ite_eq_right (by omega)] at hD; exact hD rfl
  have hD_E₀_nn : 0 ≤ inter S (redHorizDifferent S) E₀ :=
    inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S) hE₀_eff
      (Finset.disjoint_of_subset_right hE₀_sub hD_disj_S₀)

  have hFC_eq : inter S F (Finsupp.single C_i 1) = 1 := by rw [hF_lin C_i, hG.2]
  have hsum_F : ∑ V ∈ F.support, F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) = 1 := by
    calc ∑ V ∈ F.support, F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1)
        = ∑ V ∈ F.support, F V * primeInter S V C_i := by
            refine Finset.sum_congr rfl fun V _ => ?_
            rw [inter_single_single S V C_i, one_mul, one_mul]
      _ = inter S F (Finsupp.single C_i 1) := by rw [inter_single_one_right, Finsupp.sum]
      _ = 1 := hFC_eq
  have hF_term_nn : ∀ V ∈ F.support, 0 ≤ F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) := fun V hV => by
    have hne : V ≠ C_i := fun hEq => hC_not_F (hEq ▸ hV)
    rw [inter_single_single S V C_i, one_mul, one_mul]
    exact mul_nonneg (div_nonneg_apply hF_eff V) (primeInter_nonneg_of_ne S hne)
  have hsum_S₀_le : ∑ V ∈ S₀, F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS₀_sub fun V hV _ => hF_term_nn V hV) (le_of_eq hsum_F)

  by_cases hexV : ∃ V₀ ∈ S₀, 0 < inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1)
  · obtain ⟨V₀, hV₀_S₀, hV₀_pos⟩ := hexV
    have hFV₀_ge1 : 1 ≤ F V₀ := by
      have hne := Finsupp.mem_support_iff.mp (hS₀_sub hV₀_S₀)
      have hnn := div_nonneg_apply hF_eff V₀; omega
    have hterm_V₀_ge1 : 1 ≤ F V₀ * inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) :=
      one_le_mul_of_one_le_of_one_le hFV₀_ge1 hV₀_pos
    have hterm_V₀_le1 : F V₀ * inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) ≤ 1 :=
      le_trans (Finset.single_le_sum (fun V hV => hF_term_nn V (hS₀_sub hV)) hV₀_S₀) hsum_S₀_le
    have hFV₀_eq1 : F V₀ = 1 := by nlinarith
    have hV₀C_eq1 : inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) = 1 := by nlinarith
    have hother_zero : ∀ V ∈ S₀, V ≠ V₀ → inter S (Finsupp.single V 1) (Finsupp.single C_i 1) = 0 := by
      intro V hV hneV
      have hFV_pos : 1 ≤ F V := by
        have hne := Finsupp.mem_support_iff.mp (hS₀_sub hV)
        have hnn := div_nonneg_apply hF_eff V; omega
      have hV_nn : 0 ≤ inter S (Finsupp.single V 1) (Finsupp.single C_i 1) := by
        rw [inter_single_single S V C_i, one_mul, one_mul]
        exact primeInter_nonneg_of_ne S (fun hEq => hC_not_S₀ (hEq ▸ hV))
      have hpair_le : F V₀ * inter S (Finsupp.single V₀ 1) (Finsupp.single C_i 1) +
          F V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) ≤ 1 := by
        have hsub2 : ({V₀, V} : Finset S.toProjModel.PrimeDiv) ⊆ S₀ := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hV₀_S₀
          · exact (Finset.mem_singleton.mp hx') ▸ hV
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun x hx _ => hF_term_nn x (hS₀_sub hx))
        rw [Finset.sum_pair hneV.symm] at hsum2
        exact le_trans hsum2 hsum_S₀_le
      nlinarith
    have hE₀C_eq : inter S E₀ (Finsupp.single C_i 1) = vertDifferent S V₀ := by
      have hexp : inter S E₀ (Finsupp.single C_i 1) =
          ∑ V ∈ S₀, E₀ V * inter S (Finsupp.single V 1) (Finsupp.single C_i 1) := by
        rw [inter_single_one_right, Finsupp.sum, ← Finset.sum_subset hE₀_sub (fun V _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
        refine Finset.sum_congr rfl fun V _ => by rw [inter_single_single S V C_i, one_mul, one_mul]
      rw [hexp, Finset.sum_eq_single V₀]
      · rw [hV₀C_eq1, mul_one, Finsupp.filter_apply, ite_eq_left hV₀_S₀]
      · intro V hV hneV; rw [hother_zero V hV hneV, mul_zero]
      · intro hnot; exact absurd hV₀_S₀ hnot
    rw [hE₀C_eq]
    by_cases hEV₀_zero : vertDifferent S V₀ = 0
    · rw [hEV₀_zero]; exact hD_E₀_nn
    · have hEV₀_pos : 1 ≤ vertDifferent S V₀ := by have := div_nonneg_apply (vertDifferent_nonneg S) V₀; omega

      let r : S.toProjModel.PrimeDiv → ℚ := fun V => (vertDifferent S V : ℚ) / (F V : ℚ)
      obtain ⟨V_max, hVm_S₀, hVm_max⟩ := Finset.exists_max_image S₀ r ⟨V₀, hV₀_S₀⟩
      let p : ℤ := vertDifferent S V_max
      let q : ℤ := F V_max
      have hq_pos : 1 ≤ q := by
        have hne := Finsupp.mem_support_iff.mp (hS₀_sub hVm_S₀)
        have hnn := div_nonneg_apply hF_eff V_max; omega
      have hle_all : ∀ V ∈ S₀, q * vertDifferent S V ≤ p * F V := fun V hV => by
        have hFV_pos : (0 : ℚ) < (F V : ℚ) := by
          have hne := Finsupp.mem_support_iff.mp (hS₀_sub hV)
          have hnn := div_nonneg_apply hF_eff V
          exact_mod_cast (show (0 : ℤ) < F V by omega)
        have hq_pos_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
        have hratio := hVm_max V hV
        dsimp only [r] at hratio
        rw [div_le_div_iff₀ hFV_pos hq_pos_q] at hratio
        have hqZ : (q : ℚ) * (vertDifferent S V : ℚ) ≤ (p : ℚ) * (F V : ℚ) := by
          dsimp only [p, q]; linarith
        exact_mod_cast hqZ
      have hp_pos : 1 ≤ p := by
        have h0 := hle_all V₀ hV₀_S₀; rw [hFV₀_eq1, mul_one] at h0; nlinarith
      let T : Finset S.toProjModel.PrimeDiv := S₀.filter fun V => q * vertDifferent S V = p * F V
      have hVm_T : V_max ∈ T := Finset.mem_filter.mpr ⟨hVm_S₀, by dsimp only [p, q]; ring⟩

      have hex_W : ∃ W ∈ T, 1 ≤ inter S (redHorizDifferent S) (Finsupp.single W 1) := by
        by_contra hnone; push Not at hnone
        have hDW0 : ∀ W ∈ T, inter S (redHorizDifferent S) (Finsupp.single W 1) = 0 := fun W hW => by
          have hle := hnone W hW
          have hnn : 0 ≤ inter S (redHorizDifferent S) (Finsupp.single W 1) :=
            inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S)
              (Finsupp.single_nonneg.mpr (by omega))
              (Finset.disjoint_of_subset_right Finsupp.support_single_subset
                (Finset.disjoint_singleton_right.mpr
                  (Finset.disjoint_right.mp hD_disj_S₀ (Finset.mem_filter.mp hW).1)))
          omega
        have hRhW0 : ∀ W ∈ T, inter S (horizDifferent S) (Finsupp.single W 1) = 0 := fun W hW => by
          have hD0 := hDW0 W hW
          rw [inter_single_one_right, Finsupp.sum] at hD0 ⊢
          have hterm_nn : ∀ D' ∈ (horizDifferent S).support, 0 ≤ primeInter S D' W := fun D' hD' =>
            primeInter_nonneg_of_ne S (fun hEq => by
              subst hEq
              exact Finset.disjoint_left.mp hD_disj_S₀ (redHorizDifferent_support S ▸ hD')
                (Finset.mem_filter.mp hW).1)
          rw [redHorizDifferent_support] at hD0
          refine Finset.sum_eq_zero fun D' hD' => ?_
          have h1 : redHorizDifferent S D' * primeInter S D' W = 0 := by
            have hle_sum : redHorizDifferent S D' * primeInter S D' W ≤
                ∑ x ∈ (horizDifferent S).support, redHorizDifferent S x * primeInter S x W :=
              Finset.single_le_sum (fun x hx => mul_nonneg (div_nonneg_apply (redHorizDifferent_nonneg S) x) (hterm_nn x hx)) hD'
            have hge0 := mul_nonneg (div_nonneg_apply (redHorizDifferent_nonneg S) D') (hterm_nn D' hD')
            omega
          rw [redHorizDifferent_apply, ite_eq_left hD', one_mul] at h1
          rw [h1, mul_zero]
        let Z : S.Div := ∑ W ∈ T, F W • Finsupp.single W 1
        let K₀ : S.Div := ∑ V ∈ S₀, F V • Finsupp.single V 1
        let K' : S.Div := ∑ V ∈ S₀.filter (fun V => V ∉ T), F V • Finsupp.single V 1
        let H₀ : S.Div := F - K₀
        have hZ_apply : ∀ V, Z V = if V ∈ T then F V else 0 := fun V => by
          dsimp only [Z]; rw [div_finset_sum_apply]
          by_cases hV : V ∈ T
          · rw [ite_eq_left hV, Finset.sum_eq_single V]
            · simp
            · intro W _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
            · intro hnot; exact absurd hV hnot
          · rw [ite_eq_right hV, Finset.sum_eq_zero]
            intro W hW
            have hne : V ≠ W := fun h => hV (h.symm ▸ hW)
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        have hK₀_apply : ∀ V, K₀ V = if V ∈ S₀ then F V else 0 := fun V => by
          dsimp only [K₀]; rw [div_finset_sum_apply]
          by_cases hV : V ∈ S₀
          · rw [ite_eq_left hV, Finset.sum_eq_single V]
            · simp
            · intro W _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
            · intro hnot; exact absurd hV hnot
          · rw [ite_eq_right hV, Finset.sum_eq_zero]
            intro W hW
            have hne : V ≠ W := fun h => hV (h.symm ▸ hW)
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        have hK'_apply : ∀ V, K' V = if V ∈ S₀ ∧ V ∉ T then F V else 0 := fun V => by
          dsimp only [K']; rw [div_finset_sum_apply]
          by_cases hV : V ∈ S₀ ∧ V ∉ T
          · rw [ite_eq_left hV, Finset.sum_eq_single V]
            · simp
            · intro W _ hne; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
            · intro hnot; exact absurd (Finset.mem_filter.mpr hV) hnot
          · rw [ite_eq_right hV, Finset.sum_eq_zero]
            intro W hW
            have hne : V ≠ W := fun h => hV (Finset.mem_filter.mp (h.symm ▸ hW))
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        have hK₀_eq : K₀ = Z + K' := by
          ext V; rw [Finsupp.add_apply, hK₀_apply, hZ_apply, hK'_apply]
          by_cases hVS : V ∈ S₀ <;> by_cases hVT : V ∈ T
          · simp [hVS, hVT]
          · simp [hVS, hVT]
          · exfalso; exact hVS (Finset.mem_filter.mp hVT).1
          · simp [hVS, hVT]
        have hZ_eff : 0 ≤ Z := fun V => by rw [Finsupp.zero_apply, hZ_apply]; split_ifs; exact div_nonneg_apply hF_eff V; exact le_rfl
        have hZ_ne : Z ≠ 0 := fun h0 => by
          have h1 : Z V_max = 0 := by rw [h0]; rfl
          rw [hZ_apply, ite_eq_left hVm_T] at h1; omega
        have hZA : inter S Z (poleDivX S) = 0 := by
          rw [inter_comm]; dsimp only [Z]; rw [map_sum]
          refine Finset.sum_eq_zero fun W hW => ?_
          rw [map_zsmul, hS₀_A0 W (Finset.mem_filter.mp hW).1, smul_zero]
        have hZB : inter S Z (poleDivZ S) = 0 := by
          rw [inter_comm]; dsimp only [Z]; rw [map_sum]
          refine Finset.sum_eq_zero fun W hW => ?_
          rw [map_zsmul, hS₀_B0 W (Finset.mem_filter.mp hW).1, smul_zero]
        have hZ2_neg : inter S Z Z < 0 :=
          inter_self_neg_of_perp_AB_of_effective_ne_zero hAA hBB hAB hZ_eff hZ_ne hZA hZB

        let Δ : S.Div := p • K₀ - q • E₀
        have hΔ_apply : ∀ V, Δ V = if V ∈ S₀ then p * F V - q * vertDifferent S V else 0 := fun V => by
          dsimp only [Δ, E₀]
          rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, hK₀_apply, Finsupp.filter_apply]
          split_ifs <;> simp
        have hΔ_eff : 0 ≤ Δ := fun V => by
          rw [Finsupp.zero_apply, hΔ_apply]; split_ifs with hV
          · have := hle_all V hV; omega
          · exact le_rfl
        have hΔ_disj_Z : Disjoint Δ.support Z.support := by
          rw [Finset.disjoint_left]; intro V hVΔ hVZ
          have hVT : V ∈ T := by
            have hne := Finsupp.mem_support_iff.mp hVZ
            rw [hZ_apply] at hne; by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
          have hne := Finsupp.mem_support_iff.mp hVΔ
          rw [hΔ_apply, ite_eq_left (Finset.mem_filter.mp hVT).1] at hne
          have heq := (Finset.mem_filter.mp hVT).2; omega
        have hΔZ_nn : 0 ≤ inter S Δ Z := inter_nonneg_of_effective_disjoint hΔ_eff hZ_eff hΔ_disj_Z
        have hH₀_eff : 0 ≤ H₀ := fun V => by
          dsimp only [H₀]; rw [Finsupp.zero_apply, Finsupp.sub_apply, hK₀_apply]
          split_ifs; exact le_of_eq (sub_self _).symm; rw [sub_zero]; exact div_nonneg_apply hF_eff V
        have hH₀_disj_Z : Disjoint H₀.support Z.support := by
          rw [Finset.disjoint_left]; intro V hVH hVZ
          have hVT : V ∈ T := by
            have hne := Finsupp.mem_support_iff.mp hVZ
            rw [hZ_apply] at hne; by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
          have hne := Finsupp.mem_support_iff.mp hVH
          dsimp only [H₀] at hne
          rw [Finsupp.sub_apply, hK₀_apply, ite_eq_left (Finset.mem_filter.mp hVT).1, sub_self] at hne
          exact hne rfl
        have hK₀Z_le : inter S K₀ Z ≤ 0 := by
          have hFZ : inter S F Z = 0 := by
            dsimp only [Z]; rw [map_sum]
            refine Finset.sum_eq_zero fun W hW => ?_
            rw [map_zsmul, hF_lin W, hS₀_A0 W (Finset.mem_filter.mp hW).1, smul_zero]
          have hH₀Z_nn : 0 ≤ inter S H₀ Z := inter_nonneg_of_effective_disjoint hH₀_eff hZ_eff hH₀_disj_Z
          have hsplit : F = H₀ + K₀ := by dsimp only [H₀]; abel
          rw [hsplit, map_add, LinearMap.add_apply] at hFZ
          linarith

        have hE₀W_nn : ∀ W ∈ T, 0 ≤ inter S E₀ (Finsupp.single W 1) := fun W hW => by
          have hEW_eq : inter S (vertDifferent S) (Finsupp.single W 1) = inter S E₀ (Finsupp.single W 1) := by
            have hdiff_eq : vertDifferent S = E₀ + (vertDifferent S).filter (fun V => V ∉ S₀) := by
              ext V; dsimp only [E₀]; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
              split_ifs <;> simp
            rw [hdiff_eq, map_add, LinearMap.add_apply]
            have hrest0 : inter S ((vertDifferent S).filter (fun V => V ∉ S₀)) (Finsupp.single W 1) = 0 := by
              rw [inter_single_one_right, Finsupp.sum]
              refine Finset.sum_eq_zero fun V hV => ?_
              have hV_ne0 := Finsupp.mem_support_iff.mp hV
              rw [Finsupp.filter_apply] at hV_ne0
              have hV_notS : V ∉ S₀ := by by_contra h; rw [ite_eq_right (not_not.mpr h)] at hV_ne0; exact hV_ne0 rfl
              have hV_supp : V ∈ (vertDifferent S).support := by
                rw [Finsupp.mem_support_iff]; rwa [ite_eq_left hV_notS] at hV_ne0
              have h0 := hS₀_E_disj V hV_supp hV_notS W (Finset.mem_filter.mp hW).1
              rw [inter_single_single S V W, one_mul, one_mul] at h0
              rw [h0, mul_zero]
            rw [hrest0, add_zero]
          rw [← hEW_eq]
          have hR_split := differentDiv_eq_horiz_add_vert S
          have hRW_nn : 0 ≤ inter S (differentDiv S) (Finsupp.single W 1) := hnef W
          rw [hR_split, map_add, LinearMap.add_apply, hRhW0 W hW, zero_add] at hRW_nn
          exact hRW_nn
        have hE₀Z_nn : 0 ≤ inter S E₀ Z := by
          dsimp only [Z]; rw [map_sum]
          refine Finset.sum_nonneg fun W hW => ?_
          rw [map_zsmul, smul_eq_mul]; exact mul_nonneg (div_nonneg_apply hF_eff W) (hE₀W_nn W hW)
        have hΔZ_eq : inter S Δ Z = p * inter S K₀ Z - q * inter S E₀ Z := by
          dsimp only [Δ]; simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
        have hK₀Z_zero : inter S K₀ Z = 0 := by nlinarith
        have hΔZ_zero : inter S Δ Z = 0 := by nlinarith

        have hK'Z_zero : inter S K' Z = 0 := by
          have hVZ_zero : ∀ V ∈ S₀.filter (fun V => V ∉ T), inter S (Finsupp.single V 1) Z = 0 := fun V hV => by
            obtain ⟨hVS, hVT⟩ := Finset.mem_filter.mp hV
            have hΔV_pos : 1 ≤ Δ V := by
              rw [hΔ_apply, ite_eq_left hVS]
              have hle := hle_all V hVS
              have hne : q * vertDifferent S V ≠ p * F V := fun heq => hVT (Finset.mem_filter.mpr ⟨hVS, heq⟩)
              omega
            have hVZ_nn : 0 ≤ inter S (Finsupp.single V 1) Z :=
              inter_nonneg_of_effective_disjoint (Finsupp.single_nonneg.mpr (by omega)) hZ_eff
                (Finset.disjoint_of_subset_left Finsupp.support_single_subset
                  (Finset.disjoint_singleton_left.mpr fun hVZ => by
                    have hne := Finsupp.mem_support_iff.mp hVZ
                    rw [hZ_apply, ite_eq_right hVT] at hne; exact hne rfl))
            have hexpΔ : inter S Δ Z = ∑ U ∈ Δ.support, Δ U * inter S (Finsupp.single U 1) Z := by
              rw [inter_comm]
              conv_lhs => arg 2; rw [← Finsupp.sum_single Δ]
              rw [Finsupp.sum, map_sum]
              refine Finset.sum_congr rfl fun U _ => ?_
              rw [show Finsupp.single U (Δ U) = Δ U • Finsupp.single U 1 from by
                rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul, inter_comm]
            have hV_mem : V ∈ Δ.support := Finsupp.mem_support_iff.mpr (by omega)
            have hterm_le : Δ V * inter S (Finsupp.single V 1) Z ≤ inter S Δ Z := by
              rw [hexpΔ]
              refine Finset.single_le_sum (fun U hU => mul_nonneg (div_nonneg_apply hΔ_eff U) ?_) hV_mem
              exact inter_nonneg_of_effective_disjoint (Finsupp.single_nonneg.mpr (by omega)) hZ_eff
                (Finset.disjoint_of_subset_left Finsupp.support_single_subset
                  (Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hΔ_disj_Z hU)))
            nlinarith
          rw [inter_comm]; dsimp only [K']; rw [map_sum]
          refine Finset.sum_eq_zero fun V hV => ?_
          rw [map_zsmul, inter_comm, hVZ_zero V hV, smul_zero]
        have hZ2_zero : inter S Z Z = 0 := by
          have h1 : inter S K₀ Z = inter S Z Z + inter S K' Z := by
            rw [hK₀_eq, map_add, LinearMap.add_apply]
          linarith
        linarith
      obtain ⟨W, hWT, hDW_pos⟩ := hex_W
      have hWS₀ : W ∈ S₀ := (Finset.mem_filter.mp hWT).1
      have hW_eq : q * vertDifferent S W = p * F W := (Finset.mem_filter.mp hWT).2
      have hFW_pos : 1 ≤ F W := by
        have hne := Finsupp.mem_support_iff.mp (hS₀_sub hWS₀)
        have hnn := div_nonneg_apply hF_eff W; omega
      have hEV₀_le_EW : vertDifferent S V₀ ≤ vertDifferent S W := by
        have h0 := hle_all V₀ hV₀_S₀
        rw [hFV₀_eq1, mul_one] at h0
        nlinarith

      have hexpD : inter S (redHorizDifferent S) E₀ =
          ∑ V ∈ S₀, E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1) := by
        calc inter S (redHorizDifferent S) E₀
            = ∑ V ∈ E₀.support, inter S (redHorizDifferent S) (Finsupp.single V (E₀ V)) := by
                conv_lhs => arg 2; rw [← Finsupp.sum_single E₀]
                rw [Finsupp.sum, map_sum]
          _ = ∑ V ∈ E₀.support, E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1) := by
                refine Finset.sum_congr rfl fun V _ => ?_
                rw [show Finsupp.single V (E₀ V) = E₀ V • Finsupp.single V 1 from by
                  rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
          _ = ∑ V ∈ S₀, E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1) :=
                Finset.sum_subset hE₀_sub fun V _ hnot => by
                  rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
      rw [hexpD]
      have hterm_le := Finset.single_le_sum (f := fun V => E₀ V * inter S (redHorizDifferent S) (Finsupp.single V 1))
        (fun V hV => mul_nonneg (div_nonneg_apply hE₀_eff V) (inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S)
          (Finsupp.single_nonneg.mpr (by omega))
          (Finset.disjoint_of_subset_right Finsupp.support_single_subset
            (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hD_disj_S₀ hV))))) hWS₀
      have hE₀W_eq : E₀ W = vertDifferent S W := by rw [Finsupp.filter_apply, ite_eq_left hWS₀]
      rw [hE₀W_eq] at hterm_le
      have hEW_nn : 0 ≤ vertDifferent S W := div_nonneg_apply (vertDifferent_nonneg S) W
      nlinarith
  · push Not at hexV
    have hE₀C0 : inter S E₀ (Finsupp.single C_i 1) = 0 := by
      rw [inter_single_one_right, Finsupp.sum]
      refine Finset.sum_eq_zero fun V hV => ?_
      have hVS := hE₀_sub hV
      have hle := hexV V hVS
      have hne : V ≠ C_i := fun hEq => hC_not_S₀ (hEq ▸ hVS)
      have hnn := primeInter_nonneg_of_ne S hne
      rw [inter_single_single S V C_i, one_mul, one_mul] at hle
      have h0 : primeInter S V C_i = 0 := by omega
      rw [h0, mul_zero]
    rw [hE₀C0]; exact hD_E₀_nn
theorem sum_vertDifferent_inter_ratLiftGraph_le {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hnef : ∀ D : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single D 1))
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hunr : ∀ i ∈ I, IsUnramifiedShift S (z i)) :
    ∑ i ∈ I, inter S (vertDifferent S) (Finsupp.single (C_i i) 1) ≤
      inter S (redHorizDifferent S) (vertDifferent S) := by

  let inFibZ : ι → S.toProjModel.PrimeDiv → Prop := fun i V => 0 < S.ordVal V (zk C K - algebraMap C K (z i))
  let E_i : ι → S.Div := fun i => (vertDifferent S).filter (inFibZ i)

  have hEC_eq : ∀ i ∈ I, inter S (vertDifferent S) (Finsupp.single (C_i i) 1) =
      inter S (E_i i) (Finsupp.single (C_i i) 1) := fun i hi => by
    have hsplit : vertDifferent S = E_i i + (vertDifferent S).filter (fun V => ¬ inFibZ i V) := by
      ext V; dsimp only [E_i]; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
      split_ifs <;> simp
    rw [hsplit, map_add, LinearMap.add_apply]
    suffices inter S ((vertDifferent S).filter (fun V => ¬ inFibZ i V)) (Finsupp.single (C_i i) 1) = 0 by
      rw [this, add_zero]
    rw [inter_single_one_right, Finsupp.sum]
    refine Finset.sum_eq_zero fun V hV => ?_
    have hne0 := Finsupp.mem_support_iff.mp hV
    rw [Finsupp.filter_apply] at hne0
    have hnotZ : ¬ inFibZ i V := by by_contra h; rw [ite_eq_right (not_not.mpr h)] at hne0; exact hne0 rfl
    have hV_E : V ∈ (vertDifferent S).support := by rw [Finsupp.mem_support_iff]; rwa [ite_eq_left hnotZ] at hne0
    have hB0 : inter S (poleDivZ S) (Finsupp.single V 1) = 0 := by
      have hneE := Finsupp.mem_support_iff.mp hV_E; rw [vertDifferent_apply] at hneE
      have hle : ¬ (0 < inter S (poleDivZ S) (Finsupp.single V 1)) := by
        by_contra h; rw [ite_eq_right (not_not.mpr h)] at hneE; exact hneE rfl
      have hnn : 0 ≤ inter S (poleDivZ S) (Finsupp.single V 1) := by
        rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S (zk_notMem_range (C := C) (K := K)) V
      omega
    have hvert := (vertical_iff_inter_poleDiv_eq_zero S (zk_notMem_range (C := C) (K := K)) hnoZ V).mpr
      (by rwa [poleDiv_z0_eq S])
    rcases hvert with hneg | ⟨c₀, hpos⟩
    · have h0 := (disjoint_of_fin_and_inf_fiber (zk_notMem_range (C := C) (K := K)) hnoZ (hG i hi).1 hneg).2.2
      rw [inter_comm, inter_single_single S V (C_i i), one_mul, one_mul] at h0
      rw [h0, mul_zero]
    · have hc_ne : c₀ ≠ z i := fun hEq => hnotZ (show 0 < S.ordVal V (zk C K - algebraMap C K (z i)) by rwa [← hEq])
      have h0 := (disjoint_of_distinct_fiber (zk_notMem_range (C := C) (K := K)) hnoZ hc_ne hpos (hG i hi).1).2.2
      rw [inter_single_single S V (C_i i), one_mul, one_mul] at h0
      rw [h0, mul_zero]

  have hEi_le : ∀ i ∈ I, inter S (E_i i) (Finsupp.single (C_i i) 1) ≤ inter S (redHorizDifferent S) (E_i i) := by
    intro i hi

    have hV_A0 : ∀ V ∈ (E_i i).support, inter S (poleDivX S) (Finsupp.single V 1) = 0 := fun V hV => by
      have hne := Finsupp.mem_support_iff.mp hV
      dsimp only [E_i] at hne; rw [Finsupp.filter_apply] at hne
      have hZ : inFibZ i V := by by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
      rw [ite_eq_left hZ, vertDifferent_apply] at hne
      have hRne : differentDiv S V ≠ 0 := by
        by_cases hB : ¬ (0 < inter S (poleDivZ S) (Finsupp.single V 1))
        · rwa [ite_eq_left hB] at hne
        · rw [ite_eq_right hB] at hne; exact (hne rfl).elim
      have hnn : 0 ≤ inter S (poleDivX S) (Finsupp.single V 1) := by
        rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S (Xk_notMem_range (C := C) (K := K)) V
      by_contra hne0
      exact hRne (hunr i hi V hZ (by omega))
    have hV_xfib : ∀ V ∈ (E_i i).support, S.ordVal V (Xk C K) < 0 ∨ ∃ x₀ : C, 0 < S.ordVal V (Xk C K - algebraMap C K x₀) :=
      fun V hV => (vertical_iff_inter_poleDiv_eq_zero S (Xk_notMem_range (C := C) (K := K)) hnoX V).mpr
        (by rw [poleDiv_X0_eq S]; exact hV_A0 V hV)

    let xLabel : S.toProjModel.PrimeDiv → Option C := fun V =>
      if h : ∃ x₀ : C, 0 < S.ordVal V (Xk C K - algebraMap C K x₀) then some h.choose else none
    let L_x : Finset (Option C) := (E_i i).support.image xLabel
    have hEi_part : E_i i = ∑ lbl ∈ L_x, (vertDifferent S).filter (fun V => inFibZ i V ∧ xLabel V = lbl) := by
      ext V; rw [div_finset_sum_apply]
      by_cases hV : V ∈ (E_i i).support
      · have hlbl : xLabel V ∈ L_x := Finset.mem_image_of_mem xLabel hV
        rw [Finset.sum_eq_single (xLabel V)]
        · have hZ : inFibZ i V := by
            have hne := Finsupp.mem_support_iff.mp hV
            dsimp only [E_i] at hne; rw [Finsupp.filter_apply] at hne
            by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
          dsimp only [E_i]; rw [Finsupp.filter_apply, Finsupp.filter_apply, ite_eq_left hZ, ite_eq_left ⟨hZ, rfl⟩]
        · intro lbl _ hne; rw [Finsupp.filter_apply, ite_eq_right (fun h => hne h.2.symm)]
        · intro hnot; exact absurd hlbl hnot
      · have h0 : E_i i V = 0 := Finsupp.notMem_support_iff.mp hV
        rw [h0, Finset.sum_eq_zero]
        intro lbl _
        rw [Finsupp.filter_apply]; split_ifs with hcond
        · dsimp only [E_i] at h0; rw [Finsupp.filter_apply, ite_eq_left hcond.1] at h0; exact h0
        · rfl
    rw [hEi_part, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_le_sum fun lbl hlbl => ?_

    cases lbl with
    | none =>
      let F := poleDivX S
      let S₀ := F.support.filter (inFibZ i)
      have hfilt_eq : (vertDifferent S).filter (fun V => inFibZ i V ∧ xLabel V = none) =
          (vertDifferent S).filter (· ∈ S₀) := by
        ext V; rw [Finsupp.filter_apply, Finsupp.filter_apply]
        by_cases hE0 : vertDifferent S V = 0
        · split_ifs <;> simp [hE0]
        · have hiff : (inFibZ i V ∧ xLabel V = none) ↔ V ∈ S₀ := by
            constructor
            · rintro ⟨hZ, hnone⟩
              have hVEi : V ∈ (E_i i).support := Finsupp.mem_support_iff.mpr (by
                dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_left hZ]; exact hE0)
              have hneg : S.ordVal V (Xk C K) < 0 := by
                rcases hV_xfib V hVEi with hneg | hex
                · exact hneg
                · exfalso; dsimp only [xLabel] at hnone; rw [dite_eq_left hex] at hnone; simp at hnone
              exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
                rw [poleDivX_apply]; change max 0 (-S.ordVal V (Xk C K)) ≠ 0; omega), hZ⟩
            · intro hVS
              obtain ⟨hVF, hZ⟩ := Finset.mem_filter.mp hVS
              have hneg : S.ordVal V (Xk C K) < 0 := by
                have hne := Finsupp.mem_support_iff.mp hVF
                rw [poleDivX_apply] at hne; change max 0 (-S.ordVal V (Xk C K)) ≠ 0 at hne; omega
              refine ⟨hZ, ?_⟩
              dsimp only [xLabel]; rw [dite_eq_right]
              rintro ⟨x₀, hpos⟩
              exact (disjoint_of_fin_and_inf_fiber (Xk_notMem_range (C := C) (K := K)) hnoX hpos hneg).1 rfl
          by_cases h : V ∈ S₀
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      rw [hfilt_eq]
      refine vert_block_inter_le_D_inter hnoX hnoZ hAA hBB hAB hnef (hG i hi) (hunr i hi)
        (poleDivX_nonneg S) (fun _ => rfl)
        (fun V hV => by
          have hneg : S.ordVal V (Xk C K) < 0 := by
            have hne := Finsupp.mem_support_iff.mp hV
            rw [poleDivX_apply] at hne; change max 0 (-S.ordVal V (Xk C K)) ≠ 0 at hne; omega
          rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_vertical_eq_zero S Xk_notMem_range hnoX (Or.inl hneg))
        S₀ (Finset.filter_subset _ _) (fun V hV => (Finset.mem_filter.mp hV).2) ?_
      intro V hVE hVnotS₀ W hWS₀
      have hWZ : 0 < S.ordVal W (zk C K - algebraMap C K (z i)) := (Finset.mem_filter.mp hWS₀).2
      have hWX : S.ordVal W (Xk C K) < 0 := by
        have hne := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hWS₀).1
        rw [poleDivX_apply] at hne; change max 0 (-S.ordVal W (Xk C K)) ≠ 0 at hne; omega
      by_cases hVZ : inFibZ i V
      ·
        have hVA0 : inter S (poleDivX S) (Finsupp.single V 1) = 0 := by
          have hVEi : V ∈ (E_i i).support := Finsupp.mem_support_iff.mpr (by
            dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_left hVZ]; exact Finsupp.mem_support_iff.mp hVE)
          exact hV_A0 V hVEi
        rcases (vertical_iff_inter_poleDiv_eq_zero S Xk_notMem_range hnoX V).mpr
            (by rw [poleDiv_X0_eq S]; exact hVA0) with hVneg | ⟨x₀, hVpos⟩
        · exfalso; exact hVnotS₀ (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
            rw [poleDivX_apply]; change max 0 (-S.ordVal V (Xk C K)) ≠ 0; omega), hVZ⟩)
        · exact (disjoint_of_fin_and_inf_fiber Xk_notMem_range hnoX hVpos hWX).2.2
      · have hVB0 : inter S (poleDivZ S) (Finsupp.single V 1) = 0 := by
          have hneE := Finsupp.mem_support_iff.mp hVE; rw [vertDifferent_apply] at hneE
          have hle : ¬ (0 < inter S (poleDivZ S) (Finsupp.single V 1)) := by
            by_contra h; rw [ite_eq_right (not_not.mpr h)] at hneE; exact hneE rfl
          have hnn : 0 ≤ inter S (poleDivZ S) (Finsupp.single V 1) := by
            rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S zk_notMem_range V
          omega
        rcases (vertical_iff_inter_poleDiv_eq_zero S zk_notMem_range hnoZ V).mpr
            (by rw [poleDiv_z0_eq S]; exact hVB0) with hVneg | ⟨c₀, hVpos⟩
        · rw [inter_comm]; exact (disjoint_of_fin_and_inf_fiber zk_notMem_range hnoZ hWZ hVneg).2.2
        · have hc_ne : c₀ ≠ z i := fun hEq => hVZ (show 0 < S.ordVal V (zk C K - algebraMap C K (z i)) by rwa [← hEq])
          exact (disjoint_of_distinct_fiber zk_notMem_range hnoZ hc_ne hVpos hWZ).2.2
    | some x₀ =>
      let F := zeroDiv S (Xk C K - algebraMap C K x₀)
      let S₀ := F.support.filter (inFibZ i)
      have hfilt_eq : (vertDifferent S).filter (fun V => inFibZ i V ∧ xLabel V = some x₀) =
          (vertDifferent S).filter (· ∈ S₀) := by
        ext V; rw [Finsupp.filter_apply, Finsupp.filter_apply]
        by_cases hE0 : vertDifferent S V = 0
        · split_ifs <;> simp [hE0]
        · have hiff : (inFibZ i V ∧ xLabel V = some x₀) ↔ V ∈ S₀ := by
            constructor
            · rintro ⟨hZ, hsome⟩
              dsimp only [xLabel] at hsome
              by_cases hex : ∃ x₁ : C, 0 < S.ordVal V (Xk C K - algebraMap C K x₁)
              · rw [dite_eq_left hex] at hsome
                have hxEq : hex.choose = x₀ := Option.some.inj hsome
                have hpos : 0 < S.ordVal V (Xk C K - algebraMap C K x₀) := hxEq ▸ hex.choose_spec
                exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [zeroDiv_apply]; omega), hZ⟩
              · rw [dite_eq_right hex] at hsome; simp at hsome
            · intro hVS
              obtain ⟨hVF, hZ⟩ := Finset.mem_filter.mp hVS
              have hpos : 0 < S.ordVal V (Xk C K - algebraMap C K x₀) := by
                have hne := Finsupp.mem_support_iff.mp hVF; rw [zeroDiv_apply] at hne; omega
              refine ⟨hZ, ?_⟩
              have hex : ∃ x₁ : C, 0 < S.ordVal V (Xk C K - algebraMap C K x₁) := ⟨x₀, hpos⟩
              dsimp only [xLabel]; rw [dite_eq_left hex]
              congr 1
              by_contra hne_x
              exact (disjoint_of_distinct_fiber Xk_notMem_range hnoX hne_x hex.choose_spec hpos).1 rfl
          by_cases h : V ∈ S₀
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      rw [hfilt_eq]
      have hF_lin : ∀ D : S.toProjModel.PrimeDiv, inter S F (Finsupp.single D 1) =
          inter S (poleDivX S) (Finsupp.single D 1) := fun D => by
        have h1 := principalDiv_eq_zeroDiv_sub_poleDiv S (Xk_sub_const_ne_zero x₀)
        have h2 : poleDiv S (Xk C K - algebraMap C K x₀) = poleDivX S := by
          rw [poleDiv_sub_const S x₀ (Xk_sub_const_ne_zero x₀), poleDiv_X0_eq S]
        have hFeq : F = poleDivX S + S.principalDiv (Xk C K - algebraMap C K x₀) := by
          dsimp only [F]; rw [← h2, h1]; abel
        rw [hFeq, map_add, LinearMap.add_apply, inter_principalDiv_left, add_zero]
      refine vert_block_inter_le_D_inter hnoX hnoZ hAA hBB hAB hnef (hG i hi) (hunr i hi)
        (zeroDiv_nonneg S _) hF_lin
        (fun V hV => by
          have hpos : 0 < S.ordVal V (Xk C K - algebraMap C K x₀) := by
            have hne := Finsupp.mem_support_iff.mp hV; rw [zeroDiv_apply] at hne; omega
          rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_vertical_eq_zero S Xk_notMem_range hnoX (Or.inr ⟨x₀, hpos⟩))
        S₀ (Finset.filter_subset _ _) (fun V hV => (Finset.mem_filter.mp hV).2) ?_
      intro V hVE hVnotS₀ W hWS₀
      have hWZ : 0 < S.ordVal W (zk C K - algebraMap C K (z i)) := (Finset.mem_filter.mp hWS₀).2
      have hWX : 0 < S.ordVal W (Xk C K - algebraMap C K x₀) := by
        have hne := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hWS₀).1; rw [zeroDiv_apply] at hne; omega
      by_cases hVZ : inFibZ i V
      · have hVA0 : inter S (poleDivX S) (Finsupp.single V 1) = 0 := by
          have hVEi : V ∈ (E_i i).support := Finsupp.mem_support_iff.mpr (by
            dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_left hVZ]; exact Finsupp.mem_support_iff.mp hVE)
          exact hV_A0 V hVEi
        rcases (vertical_iff_inter_poleDiv_eq_zero S Xk_notMem_range hnoX V).mpr
            (by rw [poleDiv_X0_eq S]; exact hVA0) with hVneg | ⟨x₁, hVpos⟩
        · rw [inter_comm]; exact (disjoint_of_fin_and_inf_fiber Xk_notMem_range hnoX hWX hVneg).2.2
        · have hx_ne : x₁ ≠ x₀ := fun hEq => hVnotS₀ (Finset.mem_filter.mpr
            ⟨Finsupp.mem_support_iff.mpr (by rw [zeroDiv_apply]; rw [← hEq]; omega), hVZ⟩)
          exact (disjoint_of_distinct_fiber Xk_notMem_range hnoX hx_ne hVpos hWX).2.2
      · have hVB0 : inter S (poleDivZ S) (Finsupp.single V 1) = 0 := by
          have hneE := Finsupp.mem_support_iff.mp hVE; rw [vertDifferent_apply] at hneE
          have hle : ¬ (0 < inter S (poleDivZ S) (Finsupp.single V 1)) := by
            by_contra h; rw [ite_eq_right (not_not.mpr h)] at hneE; exact hneE rfl
          have hnn : 0 ≤ inter S (poleDivZ S) (Finsupp.single V 1) := by
            rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S zk_notMem_range V
          omega
        rcases (vertical_iff_inter_poleDiv_eq_zero S zk_notMem_range hnoZ V).mpr
            (by rw [poleDiv_z0_eq S]; exact hVB0) with hVneg | ⟨c₀, hVpos⟩
        · rw [inter_comm]; exact (disjoint_of_fin_and_inf_fiber zk_notMem_range hnoZ hWZ hVneg).2.2
        · have hc_ne : c₀ ≠ z i := fun hEq => hVZ (show 0 < S.ordVal V (zk C K - algebraMap C K (z i)) by rwa [← hEq])
          exact (disjoint_of_distinct_fiber zk_notMem_range hnoZ hc_ne hVpos hWZ).2.2

  calc ∑ i ∈ I, inter S (vertDifferent S) (Finsupp.single (C_i i) 1)
      = ∑ i ∈ I, inter S (E_i i) (Finsupp.single (C_i i) 1) := Finset.sum_congr rfl hEC_eq
    _ ≤ ∑ i ∈ I, inter S (redHorizDifferent S) (E_i i) := Finset.sum_le_sum hEi_le
    _ = inter S (redHorizDifferent S) (∑ i ∈ I, E_i i) := (map_sum _ _ _).symm
    _ ≤ inter S (redHorizDifferent S) (vertDifferent S) := by
        have hle_div : ∑ i ∈ I, E_i i ≤ vertDifferent S := fun V => by
          rw [div_finset_sum_apply]
          by_cases hex : ∃ i ∈ I, inFibZ i V
          · obtain ⟨i₀, hi₀, hZ₀⟩ := hex
            rw [Finset.sum_eq_single i₀]
            · dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_left hZ₀]
            · intro j hj hne
              have hz_ne : z j ≠ z i₀ := fun h => hne (hz_inj hj hi₀ h)
              dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_right]
              intro hZj
              exact (disjoint_of_distinct_fiber zk_notMem_range hnoZ hz_ne hZj hZ₀).1 rfl
            · intro hnot; exact absurd hi₀ hnot
          · push Not at hex
            rw [Finset.sum_eq_zero (fun j hj => by dsimp only [E_i]; rw [Finsupp.filter_apply, ite_eq_right (hex j hj)])]
            exact div_nonneg_apply (vertDifferent_nonneg S) V
        have hrem_nn : 0 ≤ vertDifferent S - ∑ i ∈ I, E_i i := fun V => by
          rw [Finsupp.zero_apply, Finsupp.sub_apply]; have := hle_div V; omega
        have hdisj : Disjoint (redHorizDifferent S).support (vertDifferent S - ∑ i ∈ I, E_i i).support := by
          rw [Finset.disjoint_left]; intro D hD hV
          rw [redHorizDifferent_support, Finsupp.mem_support_iff, horizDifferent_apply] at hD
          have hDpos : 0 < inter S (poleDivZ S) (Finsupp.single D 1) := by
            by_contra h; rw [ite_eq_right h] at hD; exact hD rfl
          have hED0 : vertDifferent S D = 0 := by rw [vertDifferent_apply, ite_eq_right (not_not.mpr hDpos)]
          have hsum0 : (∑ i ∈ I, E_i i) D = 0 := by
            rw [div_finset_sum_apply]; refine Finset.sum_eq_zero fun i _ => ?_
            dsimp only [E_i]; rw [Finsupp.filter_apply, hED0]; split_ifs <;> rfl
          have hne := Finsupp.mem_support_iff.mp hV
          rw [Finsupp.sub_apply, hED0, hsum0, sub_zero] at hne; exact hne rfl
        have hpos := inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S) hrem_nn hdisj
        rw [map_sub] at hpos; linarith
end VerticalContact
end
end BranchContactCore7000
end
end UnitLegacyPart058

section UnitLegacyPart060
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace InsepFiber7000
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing IsDedekindDomain
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000
open SurfaceInter7000 SurfaceCanonical7000 SmoothAdjunction7000
open CurveFiberDeg7000 TameJung7000 BranchContactCore7000
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
private def ev2Hom {C L : Type*} [Field C] [Field L] [Algebra C L] (u v : L) : C[X][X] →ₐ[C] L :=
  { Polynomial.eval₂RingHom (Polynomial.aeval (R := C) u).toRingHom v with
    commutes' := fun c => by
      change Polynomial.eval₂ (Polynomial.aeval (R := C) u).toRingHom v (Polynomial.C (Polynomial.C c)) =
        algebraMap C L c
      rw [Polynomial.eval₂_C]
      exact (Polynomial.aeval (R := C) u).commutes c }
private lemma ev2Hom_C {C L : Type*} [Field C] [Field L] [Algebra C L] (u v : L) (g : C[X]) :
    ev2Hom (C := C) u v (Polynomial.C g) = Polynomial.aeval (R := C) u g :=
  Polynomial.eval₂_C _ _
private lemma ev2Hom_X {C L : Type*} [Field C] [Field L] [Algebra C L] (u v : L) :
    ev2Hom (C := C) u v Polynomial.X = v :=
  Polynomial.eval₂_X _ _
private lemma aeval_mem_adjoin_pair {C L : Type*} [Field C] [Field L] [Algebra C L]
    {u : L} {M : IntermediateField C L} (hu : u ∈ M) (g : C[X]) :
    Polynomial.aeval (R := C) u g ∈ M := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ => rw [map_add]; exact M.add_mem h₁ h₂
  | monomial m c =>
    rw [Polynomial.aeval_monomial]
    exact M.mul_mem (M.algebraMap_mem c) (pow_mem hu m)
private lemma ev2Hom_mem_adjoin {C L : Type*} [Field C] [Field L] [Algebra C L]
    {u v : L} {M : IntermediateField C L} (hu : u ∈ M) (hv : v ∈ M) (F : C[X][X]) :
    ev2Hom (C := C) u v F ∈ M := by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ => rw [map_add]; exact M.add_mem h₁ h₂
  | monomial n g =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ev2Hom_C, ev2Hom_X]
    exact M.mul_mem (aeval_mem_adjoin_pair hu g) (pow_mem hv n)
private lemma X_horiz_of_pth_root_zbar {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    {D_j : S.toProjModel.PrimeDiv}
    (hDj_z0 : S.ordVal D_j (zk C K) = 0)
    (hDj_zhoriz : ∀ c : C, S.ordVal D_j (zk C K - algebraMap C K c) = 0)
    {p : ℕ} (hp : p.Prime) (hd_lt_p : Module.finrank (K0Field C) K < p)
    (y_z : IsLocalRing.ResidueField D_j.1)
    (hy_z : y_z ^ p = IsLocalRing.residue D_j.1
      ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩) :
    S.ordVal D_j (Xk C K) = 0 ∧ ∀ c : C, S.ordVal D_j (Xk C K - algebraMap C K c) = 0 := by
  let L := IsLocalRing.ResidueField D_j.1
  let zbar : L := IsLocalRing.residue D_j.1
    ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩
  have hzbar_nc : zbar ∉ Set.range (algebraMap C L) := by
    rintro ⟨c, hc⟩
    have hsub_m : (⟨zk C K - algebraMap C K c, D_j.1.sub_mem
        ((dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega))
        (D_j.1.algebraMap_mem c)⟩ : D_j.1) ∈ maximalIdeal D_j.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; change zbar - algebraMap C L c = 0; rw [hc, sub_self]
    have hpos : 0 < S.ordVal D_j (zk C K - algebraMap C K c) :=
      (dvrOrd_pos_iff D_j.1 (zk_sub_const_ne_zero c)).mpr ⟨_, hsub_m⟩
    have := hDj_zhoriz c; omega
  have hAD_pos : 0 < inter S (poleDivX S) (Finsupp.single D_j 1) := by
    have hAD_nn : 0 ≤ inter S (poleDivX S) (Finsupp.single D_j 1) := by
      rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range D_j
    by_contra hle
    have hAD0 : inter S (poleDivX S) (Finsupp.single D_j 1) = 0 := by omega
    have hBD_le_d : inter S (poleDivZ S) (Finsupp.single D_j 1) ≤ (Module.finrank (K0Field C) K : ℤ) := by
      have hAB : inter S (poleDivX S) (poleDivZ S) = (Module.finrank (K0Field C) K : ℤ) :=
        TameJung7000.inter_poleDivX_poleDivZ S hnoX
      have hpoleZ_eff : ∀ E : S.toProjModel.PrimeDiv →₀ ℤ, 0 ≤ E → 0 ≤ inter S (poleDivZ S) E := fun E hE => by
        conv_rhs => rw [← Finsupp.sum_single E]
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_nonneg fun W _ => ?_
        rw [show Finsupp.single W (E W) = E W • Finsupp.single W 1 from by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
        exact mul_nonneg (div_nonneg_apply hE W)
          (by rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range W)
      rcases (vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.Xk_notMem_range hnoX D_j).mpr
          (by rw [poleDiv_X0_eq S]; exact hAD0) with hneg | ⟨x₀, hpos⟩
      · have hDj_le : Finsupp.single D_j 1 ≤ poleDivX S := fun W => by
          by_cases hW : W = D_j
          · subst hW; rw [Finsupp.single_eq_same, poleDivX_apply]; change 1 ≤ max 0 (-S.ordVal W (Xk C K)); omega
          · rw [Finsupp.single_eq_of_ne hW]; exact div_nonneg_apply (poleDivX_nonneg S) W
        have hrem_nn : 0 ≤ poleDivX S - Finsupp.single D_j 1 := fun W => by
          rw [Finsupp.zero_apply, Finsupp.sub_apply]; have := hDj_le W; omega
        have hrem_B := hpoleZ_eff _ hrem_nn
        rw [map_sub, inter_comm S (poleDivZ S) (poleDivX S), hAB] at hrem_B; linarith
      · let F := zeroDiv S (Xk C K - algebraMap C K x₀)
        have hFeq : F = poleDivX S + S.principalDiv (Xk C K - algebraMap C K x₀) := by
          have h1 := principalDiv_eq_zeroDiv_sub_poleDiv S (Xk_sub_const_ne_zero x₀)
          have h2 : poleDiv S (Xk C K - algebraMap C K x₀) = poleDivX S := by
            rw [poleDiv_sub_const S x₀ (Xk_sub_const_ne_zero x₀), poleDiv_X0_eq S]
          dsimp only [F]; rw [← h2, h1]; abel
        have hFB : inter S (poleDivZ S) F = (Module.finrank (K0Field C) K : ℤ) := by
          rw [hFeq, map_add, inter_comm S (poleDivZ S) (poleDivX S), hAB, inter_principalDiv_right, add_zero]
        have hDj_le : Finsupp.single D_j 1 ≤ F := fun W => by
          by_cases hW : W = D_j
          · subst hW; rw [Finsupp.single_eq_same, zeroDiv_apply]; omega
          · rw [Finsupp.single_eq_of_ne hW]; exact div_nonneg_apply (zeroDiv_nonneg S _) W
        have hrem_nn : 0 ≤ F - Finsupp.single D_j 1 := fun W => by
          rw [Finsupp.zero_apply, Finsupp.sub_apply]; have := hDj_le W; omega
        have hrem_B := hpoleZ_eff _ hrem_nn
        rw [map_sub, hFB] at hrem_B; linarith
    have hy_nc : y_z ∉ Set.range (algebraMap C L) := by
      rintro ⟨c, hc⟩; exact hzbar_nc ⟨c ^ p, by rw [map_pow, hc, hy_z]⟩
    obtain ⟨hzbar_nc', hfin_z, hBD_eq⟩ :=
      inter_poleDiv_single_horiz_eq_finrank S BranchContactCore7000.zk_notMem_range hnoZ hDj_z0 hDj_zhoriz
    rw [poleDiv_z0_eq S] at hBD_eq
    have hp_le : p ≤ Module.finrank (RatFunc C) (LxOf hzbar_nc') := by
      let yL : LxOf hzbar_nc' := y_z
      have hli : LinearIndependent (RatFunc C) (fun i : Fin p => yL ^ (i : ℕ)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hclear : ∀ i : Fin p, ∃ a b : C[X], b ≠ 0 ∧
            c i = algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b := fun i => by
          obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := C[X]) (c i)
          exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩
        choose ca cb hcb hcab using hclear
        let D0 : C[X] := ∏ i : Fin p, cb i
        have hD0_ne : D0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hcb i
        let q : Fin p → C[X] := fun i => ca i * ∏ j ∈ Finset.univ.erase i, cb j
        have hq_eq : ∀ i : Fin p, algebraMap C[X] (RatFunc C) D0 * c i = algebraMap C[X] (RatFunc C) (q i) := fun i => by
          dsimp only [D0, q]
          rw [← Finset.mul_prod_erase Finset.univ cb (Finset.mem_univ i), hcab i, map_mul, map_mul]
          have hcbR : algebraMap C[X] (RatFunc C) (cb i) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
          field_simp [hcbR]
        let P : C[X] := ∑ i : Fin p, (q i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)
        have hP_ev : Polynomial.aeval (R := C) y_z P = 0 := by
          dsimp only [P]; rw [map_sum]
          let r0 : RatFunc C := algebraMap C[X] (RatFunc C) D0
          have hmul0 : ∑ i : Fin p, r0 • (c i • yL ^ (i : ℕ)) = 0 := by
            rw [← Finset.smul_sum, hc, smul_zero]
          have hterm : ∀ i : Fin p,
              (Polynomial.aeval (R := C) y_z ((q i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)) : LxOf hzbar_nc') =
              r0 • (c i • yL ^ (i : ℕ)) := fun i => by
            rw [smul_smul, hq_eq i]
            change Polynomial.aeval (R := C) y_z ((q i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)) =
              ratFuncHomOfTrans hzbar_nc' (algebraMap C[X] (RatFunc C) (q i)) * y_z ^ (i : ℕ)
            rw [map_mul, Polynomial.aeval_comp, map_pow, map_pow, Polynomial.aeval_X, hy_z,
              ratFuncHomOfTrans_algebraMap_poly]
          change (∑ i : Fin p,
            (Polynomial.aeval (R := C) y_z ((q i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)) : LxOf hzbar_nc')) = 0
          simp_rw [hterm]; exact hmul0
        have hP0 : P = 0 := aeval_injective_of_notMem_range hy_nc (by rwa [map_zero])
        have hcomp_coeff : ∀ (g : C[X]) (k : ℕ),
            (g.comp (Polynomial.X ^ p)).coeff k = if p ∣ k then g.coeff (k / p) else 0 := fun g => by
          induction g using Polynomial.induction_on' with
          | add g₁ g₂ h₁ h₂ =>
            intro k; rw [Polynomial.add_comp, Polynomial.coeff_add, h₁ k, h₂ k, Polynomial.coeff_add]
            split_ifs <;> simp
          | monomial m c =>
            intro k
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
              Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
              Polynomial.coeff_monomial, Polynomial.coeff_monomial]
            by_cases hdvd : p ∣ k
            · simp only [hdvd, ↓reduceIte]
              obtain ⟨q₀, rfl⟩ := hdvd
              rw [Nat.mul_div_cancel_left q₀ hp.pos]
              by_cases hmq : m = q₀
              · subst hmq; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
              · rw [Finsupp.single_eq_of_ne (fun h => hmq (Nat.eq_of_mul_eq_mul_left hp.pos h.symm)),
                  Finsupp.single_eq_of_ne (Ne.symm hmq)]
            · simp only [hdvd, ↓reduceIte]
              exact Finsupp.single_eq_of_ne (fun h => hdvd ⟨m, h⟩)
        intro i
        have hqi0 : q i = 0 := by
          ext m
          have hcoeff := congr_arg (fun f : C[X] => f.coeff (p * m + (i : ℕ))) hP0
          rw [Polynomial.coeff_zero] at hcoeff
          dsimp only [P] at hcoeff
          rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
          simp_rw [Polynomial.lcoeff_apply] at hcoeff
          rw [Finset.sum_eq_single i] at hcoeff
          · rw [Polynomial.coeff_mul_X_pow, hcomp_coeff,
              Nat.mul_div_cancel_left m hp.pos] at hcoeff
            simpa [dvd_mul_right p m] using hcoeff
          · intro j _ hji
            rw [Polynomial.coeff_mul_X_pow']
            split_ifs with hle'
            · rw [hcomp_coeff]
              have hndvd : ¬ p ∣ (p * m + (i : ℕ) - (j : ℕ)) := by
                intro ⟨k, hk⟩
                have hi_lt : (i : ℕ) < p := i.2
                have hj_lt : (j : ℕ) < p := j.2
                have hne_val : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
                have h1 : p * m + (i : ℕ) = p * k + (j : ℕ) := by omega
                have h2 := congr_arg (· % p) h1
                simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at h2
                exact hne_val h2
              simp only [hndvd, ↓reduceIte]
            · rfl
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        have hD0c : algebraMap C[X] (RatFunc C) D0 * c i = 0 := by rw [hq_eq i, hqi0, map_zero]
        have hD0R : algebraMap C[X] (RatFunc C) D0 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0_ne
        exact (mul_eq_zero.mp hD0c).resolve_left hD0R
      simpa using hli.fintype_card_le_finrank
    omega
  have hnv : ¬ (S.ordVal D_j (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S.ordVal D_j (Xk C K - algebraMap C K c₀)) := by
    rw [vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.Xk_notMem_range hnoX D_j, poleDiv_X0_eq S]; omega
  push Not at hnv
  have h0 : S.ordVal D_j (Xk C K) = 0 := by have := hnv.2 0; rw [map_zero, sub_zero] at this; omega
  refine ⟨h0, fun c => ?_⟩
  have hin : Xk C K ∈ D_j.1 := (dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at h0; omega)
  have hge : 0 ≤ S.ordVal D_j (Xk C K - algebraMap C K c) :=
    (dvrOrd_nonneg_iff D_j.1 (Xk_sub_const_ne_zero c)).mpr (D_j.1.sub_mem hin (D_j.1.algebraMap_mem c))
  have := hnv.2 c; omega
private lemma clear_denominators_ratFuncPoly {C : Type*} [Field C] (P : Polynomial (RatFunc C)) :
    ∃ (d : C[X]) (F : C[X][X]), d ≠ 0 ∧
      F.map (algebraMap C[X] (RatFunc C)) = Polynomial.C (algebraMap C[X] (RatFunc C) d) * P := by
  have hclear : ∀ i : ℕ, ∃ a b : C[X], b ≠ 0 ∧
      P.coeff i = algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b := fun i => by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := C[X]) (P.coeff i)
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩
  choose ca cb hcb hcab using hclear
  refine ⟨∏ i ∈ Finset.range (P.natDegree + 1), cb i,
    ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial i (ca i * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, cb j),
    Finset.prod_ne_zero_iff.mpr fun i _ => hcb i, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  by_cases hi : i ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single i]
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, hcab i, map_mul,
        ← Finset.mul_prod_erase _ cb hi, map_mul]
      have hcbR : algebraMap C[X] (RatFunc C) (cb i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
      field_simp [hcbR]
    · intro j _ hji; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hji.symm]
    · intro hnot; exact absurd hi hnot
  · have hgt : P.natDegree < i := by simp only [Finset.mem_range] at hi; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, Finset.sum_eq_zero, map_zero]
    intro j hj
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by simp only [Finset.mem_range] at hj; omega)]
private lemma exists_irred_generator_ker_ev2 {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {Xbar zbar : L} (hXbar_nc : Xbar ∉ Set.range (algebraMap C L))
    (hfin_X : FiniteDimensional (RatFunc C) (LxOf hXbar_nc)) :
    ∃ f₀ : C[X][X], Irreducible f₀ ∧ ev2Hom (C := C) Xbar zbar f₀ = 0 ∧
      ∀ F : C[X][X], ev2Hom (C := C) Xbar zbar F = 0 ↔ f₀ ∣ F := by
  have := hfin_X
  let zL : LxOf hXbar_nc := zbar
  have hz_int : IsIntegral (RatFunc C) zL := Algebra.IsIntegral.isIntegral zL
  obtain ⟨Pz, hPz_def⟩ : ∃ Pz : Polynomial (RatFunc C), Pz = minpoly (RatFunc C) zL := ⟨_, rfl⟩
  have hPz_irr : Irreducible Pz := hPz_def ▸ minpoly.irreducible hz_int
  have hPz_ne0 : Pz ≠ 0 := hPz_irr.ne_zero
  have hker_toRat : ∀ F : C[X][X], ev2Hom (C := C) Xbar zbar F = 0 ↔
      Pz ∣ F.map (algebraMap C[X] (RatFunc C)) := fun F => by
    have hev_eq : (Polynomial.aeval (R := RatFunc C) zL (F.map (algebraMap C[X] (RatFunc C))) : L) =
        ev2Hom (C := C) Xbar zbar F := by
      induction F using Polynomial.induction_on' with
      | add F₁ F₂ h₁ h₂ =>
        rw [Polynomial.map_add, map_add, map_add]
        exact congr_arg₂ (· + ·) h₁ h₂
      | monomial n g =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, ev2Hom_C, ev2Hom_X]
        change ratFuncHomOfTrans hXbar_nc (algebraMap C[X] (RatFunc C) g) * zbar ^ n = _
        rw [ratFuncHomOfTrans_algebraMap_poly]
    constructor
    · intro hF0; rw [hPz_def]; exact minpoly.dvd (RatFunc C) zL (hev_eq.trans hF0)
    · rintro ⟨G, hG⟩
      rw [← hev_eq, hG, hPz_def, map_mul, minpoly.aeval, zero_mul]; rfl
  obtain ⟨D0, F0, hD0_ne, hF0_rat⟩ := clear_denominators_ratFuncPoly Pz
  have hF0_ne0 : F0 ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hF0_rat
    have hD0R : Polynomial.C (algebraMap C[X] (RatFunc C) D0) ≠ 0 :=
      Polynomial.C_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0_ne)
    exact hPz_ne0 ((mul_eq_zero.mp hF0_rat.symm).resolve_left hD0R)
  obtain ⟨f₀, hf₀_def⟩ : ∃ f₀ : C[X][X], f₀ = F0.primPart := ⟨_, rfl⟩
  have hf₀_prim : f₀.IsPrimitive := hf₀_def ▸ Polynomial.isPrimitive_primPart F0
  have hF0_eq : Polynomial.C F0.content * f₀ = F0 := hf₀_def ▸ F0.eq_C_content_mul_primPart.symm
  have hcont_ne0 : F0.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hF0_ne0
  obtain ⟨cRat, hcRat_def⟩ : ∃ cRat : Polynomial (RatFunc C),
      cRat = Polynomial.C (algebraMap C[X] (RatFunc C) D0 / algebraMap C[X] (RatFunc C) F0.content) := ⟨_, rfl⟩
  have hf₀_rat : f₀.map (algebraMap C[X] (RatFunc C)) = cRat * Pz := by
    have h1 := congr_arg (Polynomial.map (algebraMap C[X] (RatFunc C))) hF0_eq
    rw [Polynomial.map_mul, Polynomial.map_C, hF0_rat] at h1
    have hcR : algebraMap C[X] (RatFunc C) F0.content ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hcont_ne0
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcR)
    rw [h1, ← mul_assoc, hcRat_def, ← map_mul, mul_div_cancel₀ _ hcR]
  have hunit_c : IsUnit cRat := by
    rw [hcRat_def]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (div_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0_ne)
      ((map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hcont_ne0)))
  have hass : Associated Pz (f₀.map (algebraMap C[X] (RatFunc C))) :=
    ⟨hunit_c.unit, by rw [hf₀_rat]; exact mul_comm Pz cRat⟩
  have hf₀_irr_rat : Irreducible (f₀.map (algebraMap C[X] (RatFunc C))) := hass.irreducible_iff.mp hPz_irr
  have hf₀_irr : Irreducible f₀ :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hf₀_prim).mpr hf₀_irr_rat
  have hf₀_q : ev2Hom (C := C) Xbar zbar f₀ = 0 := (hker_toRat f₀).mpr (by rw [hf₀_rat]; exact dvd_mul_left Pz _)
  refine ⟨f₀, hf₀_irr, hf₀_q, fun F => ?_⟩
  rw [hker_toRat F]
  constructor
  · intro hPz_dvd
    obtain ⟨Q, hQ⟩ := hass.dvd_iff_dvd_left.mp hPz_dvd
    obtain ⟨dQ, G, hdQ_ne, hG_rat⟩ := clear_denominators_ratFuncPoly Q
    have hmul_eq : Polynomial.C dQ * F = f₀ * G := by
      apply Polynomial.map_injective (algebraMap C[X] (RatFunc C)) (IsFractionRing.injective C[X] (RatFunc C))
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hG_rat, hQ]; ring
    have hdQ_dvd_Gcont : dQ ∣ G.content := by
      have hcont_eq := congr_arg Polynomial.content hmul_eq
      rw [Polynomial.content_C_mul, Polynomial.content_mul, hf₀_prim.content_eq_one, one_mul] at hcont_eq
      exact normalize_dvd_iff.mp ⟨F.content, hcont_eq.symm⟩
    have hdQ_dvd_G : Polynomial.C dQ ∣ G := by
      rw [G.eq_C_content_mul_primPart]
      exact dvd_mul_of_dvd_left (map_dvd Polynomial.C hdQ_dvd_Gcont) _
    obtain ⟨G', hG'⟩ := hdQ_dvd_G
    rw [hG', mul_left_comm] at hmul_eq
    exact ⟨G', mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hdQ_ne) hmul_eq⟩
  · rintro ⟨G, rfl⟩
    exact ⟨cRat * G.map (algebraMap C[X] (RatFunc C)), by rw [Polynomial.map_mul, hf₀_rat]; ring⟩
private lemma finite_and_separable_adjoin_pair {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {u v : L} {M : IntermediateField C L}
    (hM_eq : M = IntermediateField.adjoin C ({u, v} : Set L))
    (hu_nc : u ∉ Set.range (algebraMap C L))
    (hfin_u : FiniteDimensional (RatFunc C) (LxOf hu_nc))
    (f : C[X][X])
    (hf0 : ev2Hom (C := C) u v f = 0)
    (hfder : ev2Hom (C := C) u v f.derivative ≠ 0) :
    let hu_M : u ∈ M := by rw [hM_eq]; exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
    let w : M := ⟨u, hu_M⟩
    let hw_nc : w ∉ Set.range (algebraMap C M) := fun ⟨c, hc⟩ => hu_nc ⟨c, congr_arg Subtype.val hc⟩
    FiniteDimensional (RatFunc C) (LxOf hw_nc) ∧ Algebra.IsSeparable (RatFunc C) (LxOf hw_nc) := by
  have hu_M : u ∈ M := by rw [hM_eq]; exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hv_M : v ∈ M := by rw [hM_eq]; exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
  let w : M := ⟨u, hu_M⟩
  have hw_nc : w ∉ Set.range (algebraMap C M) := fun ⟨c, hc⟩ => hu_nc ⟨c, congr_arg Subtype.val hc⟩
  have hcomp : M.val.comp (ratFuncHomOfTrans hw_nc) = ratFuncHomOfTrans hu_nc := by
    ext q
    obtain ⟨a, b, _, hq⟩ := IsFractionRing.div_surjective (A := C[X]) q
    rw [← hq, map_div₀, map_div₀]
    congr 1 <;>
    · change M.val (ratFuncHomOfTrans hw_nc (algebraMap C[X] (RatFunc C) _)) = _
      rw [ratFuncHomOfTrans_algebraMap_poly, ratFuncHomOfTrans_algebraMap_poly]
      exact (Polynomial.aeval_algHom_apply M.val w _).symm
  have := hfin_u
  have hfinW : FiniteDimensional (RatFunc C) (LxOf hw_nc) := by
    let emb : LxOf hw_nc →ₗ[RatFunc C] LxOf hu_nc :=
      { toFun := fun x => M.val x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          let xM : M := x
          have hxM : M.val (ratFuncHomOfTrans hw_nc r * xM) =
              ratFuncHomOfTrans hu_nc r * M.val xM := by
            have hr := AlgHom.congr_fun hcomp r
            dsimp only [AlgHom.comp_apply] at hr
            rw [map_mul, hr]
          exact hxM }
    exact Module.Finite.of_injective emb (fun _ _ h => Subtype.ext h)
  let vL : LxOf hw_nc := ⟨v, hv_M⟩
  let embM : LxOf hw_nc →ₐ[C] L := M.val
  have hev_F : ∀ F : C[X][X],
      embM (Polynomial.aeval (R := RatFunc C) vL (F.map (algebraMap C[X] (RatFunc C)))) =
        ev2Hom (C := C) u v F := fun F => by
    induction F using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [Polynomial.map_add, map_add, map_add, map_add]
      exact congr_arg₂ (· + ·) ha hb
    | monomial n g =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, ev2Hom_C, ev2Hom_X]
      dsimp only [embM]
      change M.val (ratFuncHomOfTrans hw_nc (algebraMap C[X] (RatFunc C) g)) * v ^ n = _
      have h2 := AlgHom.congr_fun hcomp (algebraMap C[X] (RatFunc C) g)
      change M.val (ratFuncHomOfTrans hw_nc (algebraMap C[X] (RatFunc C) g)) =
        ratFuncHomOfTrans hu_nc (algebraMap C[X] (RatFunc C) g) at h2
      rw [h2, ratFuncHomOfTrans_algebraMap_poly]
  have hv_sep : (minpoly (RatFunc C) vL).Separable := by
    have h1 : Polynomial.aeval (R := RatFunc C) vL (f.map (algebraMap C[X] (RatFunc C))) = 0 := by
      apply Subtype.ext; exact (hev_F f).trans hf0
    have hdvd_f := minpoly.dvd (RatFunc C) vL h1
    have hder_ne0 : Polynomial.aeval (R := RatFunc C) vL (f.map (algebraMap C[X] (RatFunc C))).derivative ≠ 0 := by
      intro h0; apply hfder
      rw [Polynomial.derivative_map] at h0
      rw [← hev_F f.derivative, h0, map_zero]
    have hirr_m := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := RatFunc C) vL)
    have hmd_ne0 : (minpoly (RatFunc C) vL).derivative ≠ 0 := by
      intro h0
      obtain ⟨Q, hQ⟩ := hdvd_f
      have hder := congr_arg Polynomial.derivative hQ
      rw [Polynomial.derivative_mul, h0, zero_mul, zero_add] at hder
      have hev := congr_arg (Polynomial.aeval (R := RatFunc C) vL) hder
      rw [map_mul, minpoly.aeval, zero_mul] at hev
      exact hder_ne0 hev
    exact (Polynomial.separable_iff_derivative_ne_zero hirr_m).mpr hmd_ne0
  have htop : IntermediateField.adjoin (RatFunc C) ({vL} : Set (LxOf hw_nc)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    let S_ad : IntermediateField C (LxOf hw_nc) :=
      (IntermediateField.adjoin (RatFunc C) ({vL} : Set (LxOf hw_nc))).restrictScalars C
    have hM_le : M ≤ S_ad.map embM :=
      calc M = IntermediateField.adjoin C ({u, v} : Set L) := hM_eq
        _ ≤ S_ad.map embM := IntermediateField.adjoin_le_iff.mpr (by
          rintro y (rfl | rfl)
          · let wL : LxOf hw_nc := w
            refine ⟨wL, ?_, rfl⟩
            have hw_eq : wL = algebraMap (RatFunc C) (LxOf hw_nc) RatFunc.X :=
              (ratFuncHomOfTrans_X hw_nc).symm
            change wL ∈ IntermediateField.adjoin (RatFunc C) _
            rw [hw_eq]; exact IntermediateField.algebraMap_mem _ _
          · exact ⟨vL, IntermediateField.subset_adjoin _ _ rfl, rfl⟩)
    obtain ⟨y, hy, hyEq⟩ := hM_le (x : M).2
    have hxy : x = y := Subtype.ext hyEq.symm
    rwa [hxy]
  have hsep_ad : Algebra.IsSeparable (RatFunc C)
      (IntermediateField.adjoin (RatFunc C) ({vL} : Set (LxOf hw_nc))) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc C) (LxOf hw_nc)).mpr hv_sep
  let eTop := IntermediateField.equivOfEq htop |>.trans IntermediateField.topEquiv
  exact ⟨hfinW, Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl (RatFunc C)) eTop.toRingEquiv (by ext r; rfl)⟩
private lemma not_both_pth_roots_mem_adjoin {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {p : ℕ} (hp : p.Prime) [CharP C p]
    {Xbar zbar y_x y_z : L}
    (hy_x : y_x ^ p = Xbar) (hy_z : y_z ^ p = zbar)
    (hXbar_nc : Xbar ∉ Set.range (algebraMap C L)) (hzbar_nc : zbar ∉ Set.range (algebraMap C L))
    (hfin_X : FiniteDimensional (RatFunc C) (LxOf hXbar_nc))
    (hfin_Z : FiniteDimensional (RatFunc C) (LxOf hzbar_nc))
    {f₀ : C[X][X]} (hf₀_irr : Irreducible f₀)
    (hf₀_q : ev2Hom (C := C) Xbar zbar f₀ = 0)
    (hq_iff : ∀ F : C[X][X], ev2Hom (C := C) Xbar zbar F = 0 ↔ f₀ ∣ F) :
    let M : IntermediateField C L := IntermediateField.adjoin C ({Xbar, zbar} : Set L)
    y_x ∉ M ∨ y_z ∉ M := by
  dsimp only
  let M : IntermediateField C L := IntermediateField.adjoin C ({Xbar, zbar} : Set L)
  by_contra hboth; push Not at hboth
  obtain ⟨hyx_M, hyz_M⟩ := hboth
  have hM_pth : ∀ w : M, ∃ r : M, r ^ p = w := by
    have : Fact p.Prime := ⟨hp⟩
    let S_p : IntermediateField C L :=
      { carrier := { w : L | ∃ r : M, (r : L) ^ p = w }
        mul_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ * r₂, by push_cast; rw [mul_pow]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by
          rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
          have : CharP L p := charP_of_injective_algebraMap (algebraMap C L).injective p
          exact ⟨r₁ + r₂, by push_cast; rw [add_pow_char]⟩
        zero_mem' := ⟨0, by simp [hp.ne_zero]⟩
        inv_mem' := by rintro _ ⟨r, rfl⟩; exact ⟨r⁻¹, by push_cast; rw [inv_pow]⟩
        algebraMap_mem' := fun c => by
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C c) (by
            rw [Polynomial.degree_X_pow_sub_C hp.pos]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
          rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            sub_eq_zero] at hr
          exact ⟨algebraMap C M r, by change (algebraMap C L r) ^ p = _; rw [← map_pow, hr]⟩ }
    have hM_le : M ≤ S_p := IntermediateField.adjoin_le_iff.mpr (by
      rintro x (rfl | rfl)
      · exact ⟨⟨y_x, hyx_M⟩, hy_x⟩
      · exact ⟨⟨y_z, hyz_M⟩, hy_z⟩)
    intro w; obtain ⟨r, hr⟩ := hM_le w.2; exact ⟨r, Subtype.ext hr⟩
  have hder_ne : f₀.derivative ≠ 0 ∨ polyCoeffDer (polyDerivDer (C := C) (A := C)) f₀ ≠ 0 := by
    by_contra hboth0; push Not at hboth0
    obtain ⟨hdz, hdx⟩ := hboth0
    have hdvd_ij : ∀ i j : ℕ, (f₀.coeff i).coeff j ≠ 0 → p ∣ i ∧ p ∣ j := fun i j hne => by
      constructor
      · have hi := congr_arg (fun g : C[X][X] => (g.coeff (i - 1)).coeff j) hdz
        rw [Polynomial.coeff_zero, Polynomial.coeff_zero] at hi
        by_cases hi0 : i = 0
        · rw [hi0]; exact dvd_zero p
        · rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ i),
            show ((i - 1 : ℕ) : C[X]) + 1 = (i : C[X]) from by
              rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ i)],
            Polynomial.coeff_mul_natCast] at hi
          exact (CharP.cast_eq_zero_iff C p i).mp ((mul_eq_zero.mp hi).resolve_left hne)
      · have hj := congr_arg (fun g : C[X][X] => (g.coeff i).coeff (j - 1)) hdx
        rw [Polynomial.coeff_zero, Polynomial.coeff_zero, coeff_polyCoeffDer] at hj
        by_cases hj0 : j = 0
        · rw [hj0]; exact dvd_zero p
        · change ((f₀.coeff i).derivative).coeff (j - 1) = 0 at hj
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ j),
            show ((j - 1 : ℕ) : C) + 1 = (j : C) from by
              rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ j)]] at hj
          exact (CharP.cast_eq_zero_iff C p j).mp ((mul_eq_zero.mp hj).resolve_left hne)
    have hroot : ∀ c : C, ∃ r : C, r ^ p = c := fun c => by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C c) (by
        rw [Polynomial.degree_X_pow_sub_C hp.pos]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hr
      exact ⟨r, hr⟩
    let g : C[X][X] := ∑ i ∈ f₀.support, Polynomial.monomial (i / p)
      (∑ j ∈ (f₀.coeff i).support, Polynomial.monomial (j / p) (hroot ((f₀.coeff i).coeff j)).choose)
    have hg_pow : g ^ p = f₀ := by
      have : CharP C[X] p := charP_of_injective_ringHom Polynomial.C_injective p
      have : CharP C[X][X] p := charP_of_injective_ringHom Polynomial.C_injective p
      have : Fact p.Prime := ⟨hp⟩
      dsimp only [g]
      rw [← frobenius_def, map_sum]; simp_rw [frobenius_def]
      conv_rhs => rw [Polynomial.as_sum_support f₀]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.monomial_pow, ← frobenius_def, map_sum]; simp_rw [frobenius_def]
      have hi_dvd : p ∣ i := by
        obtain ⟨j, hj⟩ : ∃ j, (f₀.coeff i).coeff j ≠ 0 := by
          by_contra h; push Not at h
          exact (Polynomial.mem_support_iff.mp hi) (by ext j; rw [Polynomial.coeff_zero]; exact h j)
        exact (hdvd_ij i j hj).1
      rw [Nat.div_mul_cancel hi_dvd]
      congr 1
      conv_rhs => rw [Polynomial.as_sum_support (f₀.coeff i)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Polynomial.monomial_pow, (hroot ((f₀.coeff i).coeff j)).choose_spec,
        Nat.div_mul_cancel (hdvd_ij i j (Polynomial.mem_support_iff.mp hj)).2]
    have hnu_g : ¬ IsUnit g := fun hu => hf₀_irr.not_isUnit (hg_pow ▸ hu.pow p)
    have hfactor : f₀ = g * g ^ (p - 1) := by
      rw [← hg_pow, ← pow_succ', show p - 1 + 1 = p by have := hp.pos; omega]
    rcases hf₀_irr.isUnit_or_isUnit hfactor with h1 | h2
    · exact hnu_g h1
    · have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
      exact hnu_g ((isUnit_pow_iff hp1).mp h2)
  have hcontra_sep : ∀ (w : M) (hw_nc : w ∉ Set.range (algebraMap C M)),
      FiniteDimensional (RatFunc C) (LxOf hw_nc) → Algebra.IsSeparable (RatFunc C) (LxOf hw_nc) → False := by
    intro w hw_nc hfinW hsepW
    let : Algebra (RatFunc C) (LxOf hw_nc) := inferInstance
    let DW : Derivation C (LxOf hw_nc) (LxOf hw_nc) := extDerivation (L := LxOf hw_nc) (derRatFuncX C)
    obtain ⟨r, hr⟩ := hM_pth w
    let wL : LxOf hw_nc := w
    let rL : LxOf hw_nc := r
    have h1 : DW wL = 1 := by
      have hw_eq : wL = algebraMap (RatFunc C) (LxOf hw_nc) RatFunc.X :=
        (ratFuncHomOfTrans_X hw_nc).symm
      calc DW wL
          = DW (algebraMap (RatFunc C) (LxOf hw_nc) RatFunc.X) := congr_arg DW hw_eq
        _ = 1 := by dsimp only [DW]; rw [extDerivation_algebraMap, derRatFuncX_X, map_one]
    have h0 : DW wL = 0 := by
      have hr' : rL ^ p = wL := hr
      have : CharP (LxOf hw_nc) p := charP_of_injective_algebraMap (algebraMap C M).injective p
      calc DW wL
          = DW (rL ^ p) := congr_arg DW hr'.symm
        _ = 0 := by rw [DW.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    exact one_ne_zero (h1.symm.trans h0)
  rcases hder_ne with hdz | hdx
  · have hf₀_deg : 0 < f₀.natDegree := by
      by_contra h0; push Not at h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero (p := f₀) (by omega), Polynomial.derivative_C] at hdz
      exact hdz rfl
    have hndvd : ¬ f₀ ∣ f₀.derivative := fun hd => by
      have hle := Polynomial.natDegree_le_of_dvd hd hdz
      have hlt := Polynomial.natDegree_derivative_lt (ne_of_gt hf₀_deg)
      omega
    have hev_dz : ev2Hom (C := C) Xbar zbar f₀.derivative ≠ 0 := fun h0 => hndvd ((hq_iff _).mp h0)
    obtain ⟨hfinW, hsepW⟩ := finite_and_separable_adjoin_pair rfl hXbar_nc hfin_X f₀ hf₀_q hev_dz
    exact hcontra_sep _ _ hfinW hsepW
  · let f₁ : C[X][X] := swapPoly2 C f₀
    have hf₁_der_ne0 : f₁.derivative ≠ 0 := by
      have hswap_der : ∀ F : C[X][X],
          (swapPoly2 C F).derivative = swapPoly2 C (polyCoeffDer (polyDerivDer (C := C) (A := C)) F) := by
        intro F
        induction F using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | monomial n g =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, swapPoly2_X]
          have hC_der : (swapPoly2 C (Polynomial.C g)).derivative = swapPoly2 C (Polynomial.C g.derivative) := by
            induction g using Polynomial.induction_on' with
            | add a b ha hb =>
              rw [Polynomial.C_add, map_add, Polynomial.derivative_add, Polynomial.derivative_add,
                Polynomial.C_add, map_add, ha, hb]
            | monomial m c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow,
                swapPoly2_C_X, Polynomial.derivative_mul, Polynomial.derivative_pow]
              have hcc : swapPoly2 C (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) :=
                (swapPoly2 C).commutes c
              rw [hcc, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
                Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
                Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
                Polynomial.C_mul, Polynomial.C_mul, map_natCast, Polynomial.C_pow,
                map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_pow, hcc, swapPoly2_C_X]
          rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_C,
            mul_zero, mul_zero, add_zero, hC_der]
          have hpd_mon : polyCoeffDer (polyDerivDer (C := C) (A := C)) (Polynomial.C g * Polynomial.X ^ n) =
              Polynomial.C g.derivative * Polynomial.X ^ n := by
            rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
            refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
            change (polyCoeffDer (polyDerivDer (C := C) (A := C)) (Polynomial.monomial n g)).coeff k =
              (Polynomial.monomial n g.derivative).coeff k
            rw [coeff_polyCoeffDer, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
            by_cases hk : n = k
            · subst hk; simp [polyDerivDer]
            · simp [hk, map_zero]
          rw [hpd_mon, map_mul, map_pow, swapPoly2_X]
      rw [hswap_der]; intro h0; exact hdx ((swapPoly2 C).injective (h0.trans (map_zero _).symm))
    have hev2_swap : ∀ F : C[X][X], ev2Hom (C := C) zbar Xbar F = ev2Hom (C := C) Xbar zbar (swapPoly2 C F) := fun F => by
      induction F using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial n g =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
          ev2Hom_C, ev2Hom_X, swapPoly2_X, ev2Hom_C, Polynomial.aeval_X]
        congr 1
        induction g using Polynomial.induction_on' with
        | add g₁ g₂ h₁ h₂ => rw [Polynomial.C_add, map_add, map_add, map_add, h₁, h₂]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
            map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            swapPoly2_C_X, ev2Hom_X]
          have hcc : swapPoly2 C (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) :=
            (swapPoly2 C).commutes c
          rw [hcc]; congr 1; exact ((ev2Hom (C := C) Xbar zbar).commutes c).symm
    have hker'_iff : ∀ F : C[X][X], ev2Hom (C := C) zbar Xbar F = 0 ↔ f₁ ∣ F := fun F => by
      rw [hev2_swap F, hq_iff (swapPoly2 C F)]
      constructor
      · rintro ⟨G, hG⟩; exact ⟨swapPoly2 C G, by
          have := congr_arg (swapPoly2 C) hG; rw [swapPoly2_swapPoly2, map_mul] at this; exact this⟩
      · rintro ⟨G, hG⟩; exact ⟨swapPoly2 C G, by
          have := congr_arg (swapPoly2 C) hG; rw [map_mul, swapPoly2_swapPoly2] at this; exact this⟩
    have hf₁_deg : 0 < f₁.natDegree := by
      by_contra h0; push Not at h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero (p := f₁) (by omega), Polynomial.derivative_C] at hf₁_der_ne0
      exact hf₁_der_ne0 rfl
    have hndvd : ¬ f₁ ∣ f₁.derivative := fun hd => by
      have hle := Polynomial.natDegree_le_of_dvd hd hf₁_der_ne0
      have hlt := Polynomial.natDegree_derivative_lt (ne_of_gt hf₁_deg)
      omega
    have hev'_dz : ev2Hom (C := C) zbar Xbar f₁.derivative ≠ 0 := fun h0 => hndvd ((hker'_iff _).mp h0)
    have hM_swap : M = IntermediateField.adjoin C ({zbar, Xbar} : Set L) := by
      dsimp only [M]; rw [Set.pair_comm]
    obtain ⟨hfinW, hsepW⟩ :=
      finite_and_separable_adjoin_pair hM_swap hzbar_nc hfin_Z f₁ ((hker'_iff f₁).mpr dvd_rfl) hev'_dz
    exact hcontra_sep _ _ hfinW hsepW
private lemma finiteDimensional_over_adjoin {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {u : L} {M : IntermediateField C L} (hu_M : u ∈ M)
    (hu_nc : u ∉ Set.range (algebraMap C L))
    (hfin_u : FiniteDimensional (RatFunc C) (LxOf hu_nc)) :
    FiniteDimensional M L := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RatFunc C) (M := LxOf hu_nc)
  let sL : Finset L := s
  let toL : LxOf hu_nc → L := id
  refine Module.Finite.of_fg_top ⟨sL, eq_top_iff.mpr fun w _ => ?_⟩
  let wL : LxOf hu_nc := w
  have hw : wL ∈ Submodule.span (RatFunc C) (s : Set (LxOf hu_nc)) := hs ▸ trivial
  refine Submodule.span_induction (p := fun z _ => toL z ∈ Submodule.span M (sL : Set L))
    (fun x hx => Submodule.subset_span hx) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun r x _ hx => ?_) hw
  have hr_M : ratFuncHomOfTrans hu_nc r ∈ M := by
    obtain ⟨a, b, _, hr_eq⟩ := IsFractionRing.div_surjective (A := C[X]) r
    rw [← hr_eq, map_div₀, ratFuncHomOfTrans_algebraMap_poly, ratFuncHomOfTrans_algebraMap_poly]
    exact M.div_mem (aeval_mem_adjoin_pair hu_M a) (aeval_mem_adjoin_pair hu_M b)
  exact Submodule.smul_mem _ ⟨ratFuncHomOfTrans hu_nc r, hr_M⟩ hx
private lemma p_le_finrank_of_pth_root_notMem {C L : Type*} [Field C] [Field L] [Algebra C L]
    {p : ℕ} (hp : p.Prime) [CharP C p]
    {M : IntermediateField C L} [FiniteDimensional M L]
    {y : L} (hy_notM : y ∉ M) (hyp_M : y ^ p ∈ M) :
    p ≤ Module.finrank M L := by
  have hInt : IsIntegral M y := ⟨Polynomial.X ^ p - Polynomial.C ⟨y ^ p, hyp_M⟩,
    Polynomial.monic_X_pow_sub_C _ hp.ne_zero, by simp⟩
  have hdvd : minpoly M y ∣ Polynomial.X ^ p - Polynomial.C ⟨y ^ p, hyp_M⟩ := minpoly.dvd M y (by simp)
  have hnatdeg : (minpoly M y).natDegree = p := by
    have hle_p : (minpoly M y).natDegree ≤ p := by
      have h := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_pow_sub_C_ne_zero hp.pos _)
      rwa [Polynomial.natDegree_X_pow_sub_C] at h
    have hpos_deg : 0 < (minpoly M y).natDegree := minpoly.natDegree_pos hInt
    by_contra hne_p
    have hlt_p : (minpoly M y).natDegree < p := by omega
    have hmap_dvd : (minpoly M y).map (algebraMap M L) ∣ (Polynomial.X - Polynomial.C y) ^ p := by
      have h1 := Polynomial.map_dvd (algebraMap M L) hdvd
      have : CharP L p := charP_of_injective_algebraMap (algebraMap C L).injective p
      have : CharP L[X] p := charP_of_injective_ringHom Polynomial.C_injective p
      have : Fact p.Prime := ⟨hp⟩
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at h1
      have hpow : (Polynomial.X - Polynomial.C y : L[X]) ^ p = Polynomial.X ^ p - Polynomial.C (y ^ p) := by
        rw [sub_pow_char, Polynomial.C_pow]
      change Polynomial.map (algebraMap (↥M) L) (minpoly (↥M) y) ∣ Polynomial.X ^ p - Polynomial.C (y ^ p) at h1
      rwa [← hpow] at h1
    obtain ⟨k, _, hass⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C y).prime p).mp hmap_dvd
    have hmon1 : ((minpoly M y).map (algebraMap M L)).Monic := (minpoly.monic hInt).map _
    have hmon2 : ((Polynomial.X - Polynomial.C y : L[X]) ^ k).Monic := (Polynomial.monic_X_sub_C y).pow k
    have hmap_eq : (minpoly M y).map (algebraMap M L) = (Polynomial.X - Polynomial.C y) ^ k :=
      Polynomial.eq_of_monic_of_associated hmon1 hmon2 hass
    have hk_eq : k = (minpoly M y).natDegree := by
      have h1 := congr_arg Polynomial.natDegree hmap_eq
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap M L).injective,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
      exact h1.symm
    have hk_pos : 1 ≤ k := by omega
    have hk_lt : k < p := by omega
    have hcoeff_eq := congr_arg (fun f : L[X] => f.coeff (k - 1)) hmap_eq
    rw [Polynomial.coeff_map] at hcoeff_eq
    have hbinom : ((Polynomial.X - Polynomial.C y : L[X]) ^ k).coeff (k - 1) = - ((k : L) * y) := by
      rw [sub_eq_add_neg, add_pow, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single (k - 1)]
      · rw [Nat.sub_sub_self hk_pos, pow_one, ← Polynomial.C_neg,
          show Polynomial.X ^ (k - 1) * Polynomial.C (-y) * (k.choose (k - 1) : L[X]) =
            Polynomial.C (-y * (k.choose (k - 1) : L)) * Polynomial.X ^ (k - 1) from by
              rw [Polynomial.C_mul, Polynomial.C_neg, map_natCast]; ring,
          Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
          Nat.choose_symm_of_eq_add (Nat.sub_add_cancel hk_pos).symm, Nat.choose_one_right]; ring
      · intro j _ hne
        rw [← Polynomial.C_neg, ← Polynomial.C_pow,
          show Polynomial.X ^ j * Polynomial.C ((-y) ^ (k - j)) * (k.choose j : L[X]) =
            Polynomial.C (((-y) ^ (k - j)) * (k.choose j : L)) * Polynomial.X ^ j from by
              rw [Polynomial.C_mul, map_natCast]; ring,
          Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hbinom] at hcoeff_eq
    have hk_ne0 : (k : C) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff C p k]; exact Nat.not_dvd_of_pos_of_lt (by omega) hk_lt
    have hy_eq : y = algebraMap C L (-(k : C)⁻¹) * algebraMap M L ((minpoly M y).coeff (k - 1)) := by
      rw [hcoeff_eq, map_neg, map_inv₀, map_natCast]
      have hkL : (k : L) ≠ 0 := by
        rw [show (k : L) = algebraMap C L (k : C) by simp]
        exact (map_ne_zero_iff _ (algebraMap C L).injective).mpr hk_ne0
      field_simp [hkL]
    exact hy_notM (hy_eq ▸ M.mul_mem (M.algebraMap_mem _) ((minpoly M y).coeff (k - 1)).2)
  have hli : LinearIndependent M (fun i : Fin p => y ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let hpb := Algebra.adjoin.powerBasis' hInt
    have hdim : hpb.dim = p := by dsimp only [hpb]; rw [Algebra.adjoin.powerBasis'_dim, hnatdeg]
    have hli' := hpb.basis.linearIndependent
    have hc' : ∑ j : Fin hpb.dim, c (Fin.cast hdim j) • hpb.basis j = 0 := by
      apply Subtype.ext
      change (Subalgebra.val _) (∑ j : Fin hpb.dim, c (Fin.cast hdim j) • hpb.basis j) = 0
      rw [map_sum]
      have hterm : ∀ j : Fin hpb.dim,
          (Subalgebra.val _) (c (Fin.cast hdim j) • hpb.basis j) =
            c (Fin.cast hdim j) • y ^ (j : ℕ) := fun j => by
        change ((c (Fin.cast hdim j) • hpb.basis j : Algebra.adjoin M ({y} : Set L)) : L) = _
        rw [Subalgebra.coe_smul, hpb.basis_eq_pow, Subalgebra.coe_pow]
        dsimp only [hpb]; rw [Algebra.adjoin.powerBasis'_gen]
      simp_rw [hterm]
      convert hc using 1
      refine Fintype.sum_equiv (Fin.castOrderIso hdim).toEquiv _ _ fun j => ?_
      simp
    have h0 := Fintype.linearIndependent_iff.mp hli' _ hc'
    intro i; simpa using h0 (Fin.cast hdim.symm i)
  simpa using hli.fintype_card_le_finrank
omit [IsAlgClosed C] [Algebra.IsSeparable (K0Field C) K] in
private lemma finrank_adjoin_le_finrank_K0 {S : SmoothProjSurface C K}
    {D_j : S.toProjModel.PrimeDiv}
    (hX_in : Xk C K ∈ D_j.1) (hz_in : zk C K ∈ D_j.1)
    {f₀ : C[X][X]} (hf₀_irr : Irreducible f₀)
    (hf₀_q : ev2Hom (C := C) (IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩)
      (IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩) f₀ = 0)
    (hq_iff : ∀ F : C[X][X], ev2Hom (C := C) (IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩)
      (IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩) F = 0 ↔ f₀ ∣ F)
    (hfin_ML : FiniteDimensional
      (IntermediateField.adjoin C ({IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩,
        IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩} : Set (IsLocalRing.ResidueField D_j.1)))
      (IsLocalRing.ResidueField D_j.1)) :
    Module.finrank
      (IntermediateField.adjoin C ({IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩,
        IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩} : Set (IsLocalRing.ResidueField D_j.1)))
      (IsLocalRing.ResidueField D_j.1) ≤ Module.finrank (K0Field C) K := by
  let L := IsLocalRing.ResidueField D_j.1
  let Xbar : L := IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩
  let zbar : L := IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩
  let M : IntermediateField C L := IntermediateField.adjoin C ({Xbar, zbar} : Set L)
  have hX_M : Xbar ∈ M := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hz_M : zbar ∈ M := IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
  let A0 := (P1xP1Model C).affineChart (0 : Fin 4)
  have : IsFractionRing A0 (K0Field C) := (P1xP1Model C).affineChart_isFractionRing (0 : Fin 4)
  let e0 := P1xP1_chartEquiv C (0 : Fin 4)
  have hF_in : ∀ G : C[X][X], algebraMap (K0Field C) K (e0 G).1 ∈ D_j.1 := fun G => by
    induction G using Polynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ => rw [map_add, Subalgebra.coe_add, map_add]; exact D_j.1.add_mem h₁ h₂
    | monomial n g =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
      dsimp only [e0]; rw [P1xP1_chartEquiv_zero_X, map_mul, map_pow]
      have hg_in : algebraMap (K0Field C) K (e0 (Polynomial.C g)).1 ∈ D_j.1 := by
        induction g using Polynomial.induction_on' with
        | add g₁ g₂ h₁ h₂ => rw [Polynomial.C_add, map_add, Subalgebra.coe_add, map_add]; exact D_j.1.add_mem h₁ h₂
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow,
            Subalgebra.coe_mul, Subalgebra.coe_pow]
          dsimp only [e0]; rw [P1xP1_chartEquiv_zero_C_X, map_mul, map_pow]
          have hcc : algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (Polynomial.C (Polynomial.C c))).1 = algebraMap C K c := by
            change algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (algebraMap C _ c)).1 = _
            rw [(P1xP1_chartEquiv C 0).commutes]
            change algebraMap (K0Field C) K (algebraMap C (K0Field C) c) = algebraMap C K c
            rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]
          rw [hcc]; exact D_j.1.mul_mem (D_j.1.algebraMap_mem c) (pow_mem hX_in m)
      exact D_j.1.mul_mem hg_in (pow_mem hz_in n)
  have he0_res_C : ∀ g : C[X],
      IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g)).1, hF_in (Polynomial.C g)⟩ =
        Polynomial.aeval (R := C) Xbar g := fun g => by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      have hadd : (⟨algebraMap (K0Field C) K (e0 (Polynomial.C (g₁ + g₂))).1, hF_in _⟩ : D_j.1) =
          ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g₁)).1, hF_in _⟩ +
          ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g₂)).1, hF_in _⟩ := by
        apply Subtype.ext; dsimp only
        rw [Polynomial.C_add, map_add, Subalgebra.coe_add, map_add]; rfl
      rw [hadd, map_add, map_add, h₁, h₂]
    | monomial m c =>
      have hm2 : (⟨algebraMap (K0Field C) K (e0 (Polynomial.C (Polynomial.monomial m c))).1, hF_in _⟩ : D_j.1) =
          algebraMap C D_j.1 c * ⟨Xk C K, hX_in⟩ ^ m := by
        apply Subtype.ext; dsimp only
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow,
          Subalgebra.coe_mul, Subalgebra.coe_pow]
        dsimp only [e0]; rw [P1xP1_chartEquiv_zero_C_X, map_mul, map_pow]
        have hcc : algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (Polynomial.C (Polynomial.C c))).1 = algebraMap C K c := by
          change algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (algebraMap C _ c)).1 = _
          rw [(P1xP1_chartEquiv C 0).commutes]
          change algebraMap (K0Field C) K (algebraMap C (K0Field C) c) = algebraMap C K c
          rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]
        rw [hcc]; rfl
      rw [hm2, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have he0_res : ∀ F : C[X][X],
      IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K (e0 F).1, hF_in F⟩ =
        ev2Hom (C := C) Xbar zbar F := fun F => by
    induction F using Polynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ =>
      have hadd : (⟨algebraMap (K0Field C) K (e0 (G₁ + G₂)).1, hF_in (G₁ + G₂)⟩ : D_j.1) =
          ⟨algebraMap (K0Field C) K (e0 G₁).1, hF_in G₁⟩ +
          ⟨algebraMap (K0Field C) K (e0 G₂).1, hF_in G₂⟩ := by
        apply Subtype.ext; dsimp only; rw [map_add, Subalgebra.coe_add, map_add]; rfl
      rw [hadd, map_add, map_add, h₁, h₂]
    | monomial n g =>
      have hmul : (⟨algebraMap (K0Field C) K (e0 (Polynomial.monomial n g)).1, hF_in _⟩ : D_j.1) =
          ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g)).1, hF_in _⟩ * ⟨zk C K, hz_in⟩ ^ n := by
        apply Subtype.ext; dsimp only
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
        dsimp only [e0]; rw [P1xP1_chartEquiv_zero_X, map_mul, map_pow]; rfl
      rw [hmul, map_mul, map_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ev2Hom_C, ev2Hom_X,
        he0_res_C g]
  have hex_fac : ∀ H : C[X][X], H ≠ 0 → ∃ (m : ℕ) (H₁ : C[X][X]), H = f₀ ^ m * H₁ ∧ ¬ f₀ ∣ H₁ := fun H hH0 => by
    set m := (UniqueFactorizationMonoid.normalizedFactors H).count (normalize f₀)
    have hf₀_p : Prime f₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf₀_irr
    have hdvd_m : f₀ ^ m ∣ H := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero m hf₀_p.ne_zero) hH0,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hf₀_irr,
        Multiset.nsmul_singleton, Multiset.le_iff_count]
      intro x
      by_cases hx : x = normalize f₀
      · subst hx; simp [m]
      · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hx)]; exact Nat.zero_le _
    obtain ⟨H₁, hH₁⟩ := hdvd_m
    refine ⟨m, H₁, hH₁, fun hd => ?_⟩
    obtain ⟨H₂, rfl⟩ := hd
    have hdvd_succ : f₀ ^ (m + 1) ∣ H := ⟨H₂, by rw [hH₁, pow_succ]; ring⟩
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero (m + 1) hf₀_p.ne_zero) hH0).mp hdvd_succ
    have hc := Multiset.count_le_of_le (normalize f₀) hle
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hf₀_irr,
      Multiset.nsmul_singleton, Multiset.count_replicate_self] at hc
    omega
  have hK0_res_M : ∀ (r : K0Field C) (hr : algebraMap (K0Field C) K r ∈ D_j.1),
      IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K r, hr⟩ ∈ M := by
    intro r hr
    obtain ⟨⟨aA, sA⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors A0) r
    obtain ⟨F, rfl⟩ := e0.surjective aA
    obtain ⟨G, hGs⟩ := e0.surjective sA.1
    have hG0 : G ≠ 0 := fun h0 => nonZeroDivisors.ne_zero sA.2 (by rw [← hGs, h0, map_zero])
    by_cases hF0 : F = 0
    · have hr0 : r = 0 := by
        have hs0 : (sA : A0).1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero sA.2 (Subtype.ext h0)
        have h1 : r * (sA : A0).1 = 0 := by
          change r * (sA : A0).1 = (e0 F).1 at hrs
          rw [hrs, hF0, map_zero]; rfl
        exact (mul_eq_zero.mp h1).resolve_right hs0
      have hzero : (⟨algebraMap (K0Field C) K r, hr⟩ : D_j.1) = 0 := by
        apply Subtype.ext; dsimp only; rw [hr0, map_zero]; rfl
      rw [hzero, map_zero]; exact M.zero_mem
    · obtain ⟨mF, F₁, hF_eq, hF₁_ndvd⟩ := hex_fac F hF0
      obtain ⟨mG, G₁, hG_eq, hG₁_ndvd⟩ := hex_fac G hG0
      have hF₁_ev : ev2Hom (C := C) Xbar zbar F₁ ≠ 0 := fun h0 => hF₁_ndvd ((hq_iff F₁).mp h0)
      have hG₁_ev : ev2Hom (C := C) Xbar zbar G₁ ≠ 0 := fun h0 => hG₁_ndvd ((hq_iff G₁).mp h0)
      have hord0_of_ev : ∀ H : C[X][X], ev2Hom (C := C) Xbar zbar H ≠ 0 →
          algebraMap (K0Field C) K (e0 H).1 ≠ 0 ∧ S.ordVal D_j (algebraMap (K0Field C) K (e0 H).1) = 0 := fun H hH => by
        have hne : algebraMap (K0Field C) K (e0 H).1 ≠ 0 := fun h0 => hH (by
          rw [← he0_res H, show (⟨algebraMap (K0Field C) K (e0 H).1, hF_in H⟩ : D_j.1) = 0 from Subtype.ext h0, map_zero])
        refine ⟨hne, ?_⟩
        have hnn : 0 ≤ S.ordVal D_j (algebraMap (K0Field C) K (e0 H).1) :=
          (dvrOrd_nonneg_iff D_j.1 hne).mpr (hF_in H)
        by_contra hne0
        have hpos : 0 < S.ordVal D_j (algebraMap (K0Field C) K (e0 H).1) := by omega
        have hm := ((dvrOrd_pos_iff D_j.1 hne).mp hpos).2
        exact hH ((he0_res H).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
      obtain ⟨hF₁K_ne0, hF₁_ord0⟩ := hord0_of_ev F₁ hF₁_ev
      obtain ⟨hG₁K_ne0, hG₁_ord0⟩ := hord0_of_ev G₁ hG₁_ev
      have hf₀K_ne0 : algebraMap (K0Field C) K (e0 f₀).1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (fun h0 =>
          hf₀_irr.ne_zero (e0.injective (Subtype.ext h0)))
      have hf₀_ord_pos : 0 < S.ordVal D_j (algebraMap (K0Field C) K (e0 f₀).1) :=
        (dvrOrd_pos_iff D_j.1 hf₀K_ne0).mpr ⟨hF_in f₀,
          Ideal.Quotient.eq_zero_iff_mem.mp ((he0_res f₀).trans hf₀_q)⟩
      have hGK_ne0 : algebraMap (K0Field C) K (e0 G).1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (fun h0 =>
          hG0 (e0.injective (Subtype.ext h0)))
      have hFK_ne0 : algebraMap (K0Field C) K (e0 F).1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (fun h0 =>
          hF0 (e0.injective (Subtype.ext h0)))
      have hr_eq : algebraMap (K0Field C) K r =
          algebraMap (K0Field C) K (e0 F).1 / algebraMap (K0Field C) K (e0 G).1 := by
        have h1 := congr_arg (algebraMap (K0Field C) K) hrs
        rw [map_mul, ← hGs] at h1
        exact eq_div_of_mul_eq hGK_ne0 h1
      have hr_ord_nn : 0 ≤ S.ordVal D_j (algebraMap (K0Field C) K r) :=
        (dvrOrd_nonneg_iff D_j.1 (by rw [hr_eq]; exact div_ne_zero hFK_ne0 hGK_ne0)).mpr hr
      have hord_F : S.ordVal D_j (algebraMap (K0Field C) K (e0 F).1) =
          (mF : ℤ) * S.ordVal D_j (algebraMap (K0Field C) K (e0 f₀).1) := by
        rw [hF_eq, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow,
          ordVal_mul S D_j (pow_ne_zero _ hf₀K_ne0) hF₁K_ne0, ordVal_pow S D_j hf₀K_ne0, hF₁_ord0, add_zero]
      have hord_G : S.ordVal D_j (algebraMap (K0Field C) K (e0 G).1) =
          (mG : ℤ) * S.ordVal D_j (algebraMap (K0Field C) K (e0 f₀).1) := by
        rw [hG_eq, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow,
          ordVal_mul S D_j (pow_ne_zero _ hf₀K_ne0) hG₁K_ne0, ordVal_pow S D_j hf₀K_ne0, hG₁_ord0, add_zero]
      rw [hr_eq, ordVal_div S D_j hFK_ne0 hGK_ne0, hord_F, hord_G] at hr_ord_nn
      have hm_le : mG ≤ mF := by nlinarith
      have hmul_D : (⟨algebraMap (K0Field C) K r, hr⟩ : D_j.1) * ⟨algebraMap (K0Field C) K (e0 G₁).1, hF_in _⟩ =
          ⟨algebraMap (K0Field C) K (e0 f₀).1, hF_in _⟩ ^ (mF - mG) *
            ⟨algebraMap (K0Field C) K (e0 F₁).1, hF_in _⟩ := by
        apply Subtype.ext; push_cast
        rw [hr_eq, hF_eq, hG_eq, map_mul, map_pow, map_mul, map_pow,
          Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
          map_mul, map_pow, map_mul, map_pow]
        have hpow_sp : (algebraMap (K0Field C) K (e0 f₀).1) ^ mF =
            (algebraMap (K0Field C) K (e0 f₀).1) ^ (mF - mG) * (algebraMap (K0Field C) K (e0 f₀).1) ^ mG := by
          rw [← pow_add, Nat.sub_add_cancel hm_le]
        rw [hpow_sp]; field_simp [pow_ne_zero mG hf₀K_ne0, hG₁K_ne0]
      have hres_mul := congr_arg (IsLocalRing.residue D_j.1) hmul_D
      rw [map_mul, map_mul, map_pow, he0_res G₁, he0_res f₀, he0_res F₁] at hres_mul
      have hres_eq : IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K r, hr⟩ =
          (ev2Hom (C := C) Xbar zbar f₀) ^ (mF - mG) * ev2Hom (C := C) Xbar zbar F₁ /
            ev2Hom (C := C) Xbar zbar G₁ := eq_div_of_mul_eq hG₁_ev hres_mul
      rw [hres_eq]
      exact M.div_mem (M.mul_mem (pow_mem (ev2Hom_mem_adjoin hX_M hz_M f₀) _)
        (ev2Hom_mem_adjoin hX_M hz_M F₁)) (ev2Hom_mem_adjoin hX_M hz_M G₁)
  let bM := Module.finBasis M L
  choose e he using fun i => IsLocalRing.residue_surjective (bM i)
  have hli_K0 : LinearIndependent (K0Field C) (fun i => (e i).1) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne_all
    push Not at hne_all
    let S_nz : Finset (Fin (Module.finrank M L)) := Finset.univ.filter fun i => a i ≠ 0
    have hSnz_ne : S_nz.Nonempty := by
      obtain ⟨i, hi⟩ := hne_all; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
      Finset.exists_min_image S_nz (fun i => S.ordVal D_j (algebraMap (K0Field C) K (a i))) hSnz_ne
    have ha0 : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have ha0K : algebraMap (K0Field C) K (a i₀) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr ha0
    have hb_in : ∀ i, algebraMap (K0Field C) K (a i / a i₀) ∈ D_j.1 := fun i => by
      by_cases hai : a i = 0
      · rw [hai, zero_div, map_zero]; exact D_j.1.zero_mem
      · have hne_div : algebraMap (K0Field C) K (a i / a i₀) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (div_ne_zero hai ha0)
        rw [← dvrOrd_nonneg_iff D_j.1 hne_div]
        change 0 ≤ S.ordVal D_j (algebraMap (K0Field C) K (a i / a i₀))
        rw [map_div₀, ordVal_div S D_j ((map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr hai) ha0K]
        have hle := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩)
        omega
    have hsum_div : ∑ i : Fin (Module.finrank M L),
        (⟨algebraMap (K0Field C) K (a i / a i₀), hb_in i⟩ : D_j.1) * e i = 0 := by
      apply Subtype.ext; push_cast
      have h1 : ∑ i, algebraMap (K0Field C) K (a i / a i₀) * (e i).1 =
          (algebraMap (K0Field C) K (a i₀))⁻¹ * ∑ i, a i • (e i).1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_div₀]; field_simp [ha0K]
      rw [h1, ha, mul_zero]
    have hsum_res := congr_arg (IsLocalRing.residue D_j.1) hsum_div
    rw [map_sum, map_zero] at hsum_res
    let cM : Fin (Module.finrank M L) → M := fun i =>
      ⟨IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K (a i / a i₀), hb_in i⟩, hK0_res_M _ (hb_in i)⟩
    have hcM_eq : ∑ i, cM i • bM i = 0 := by
      rw [← hsum_res]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, he i]; rfl
    have hcM0 := Fintype.linearIndependent_iff.mp bM.linearIndependent cM hcM_eq i₀
    have hcM_one : (cM i₀ : L) = 1 := by
      dsimp only [cM]
      have h1 : (⟨algebraMap (K0Field C) K (a i₀ / a i₀), hb_in i₀⟩ : D_j.1) = 1 := by
        apply Subtype.ext; dsimp only; rw [div_self ha0, map_one]; rfl
      rw [h1, map_one]
    exact one_ne_zero (hcM_one.symm.trans (congr_arg Subtype.val hcM0))
  simpa using hli_K0.fintype_card_le_finrank
theorem inseparable_implies_X_separable {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    {D_j : S.toProjModel.PrimeDiv}
    (hDj_z0 : S.ordVal D_j (zk C K) = 0)
    (hDj_zhoriz : ∀ c : C, S.ordVal D_j (zk C K - algebraMap C K c) = 0)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    (hDz0 : extDerivation (L := IsLocalRing.ResidueField D_j.1) (derRatFuncX C)
      (IsLocalRing.residue D_j.1 ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩) = 0) :
    let L := IsLocalRing.ResidueField D_j.1
    let zbar : L := IsLocalRing.residue D_j.1 ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩
    (∃ (p : ℕ) (_ : p.Prime) (_ : CharP C p) (y : L), y ^ p = zbar) ∧
    (S.ordVal D_j (Xk C K) = 0 ∧ ∀ c : C, S.ordVal D_j (Xk C K - algebraMap C K c) = 0) ∧
    (∀ hX_in : Xk C K ∈ D_j.1,
      extDerivation (L := L) (derRatFuncX C) (IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩) ≠ 0) := by
  dsimp only
  let L := IsLocalRing.ResidueField D_j.1
  have hz_in : zk C K ∈ D_j.1 :=
    (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)
  let zbar : L := IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩
  have hzbar_nc : zbar ∉ Set.range (algebraMap C L) := by
    rintro ⟨c, hc⟩
    have hsub_m : (⟨zk C K - algebraMap C K c, D_j.1.sub_mem hz_in (D_j.1.algebraMap_mem c)⟩ : D_j.1) ∈
        maximalIdeal D_j.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; change zbar - algebraMap C L c = 0; rw [hc, sub_self]
    have hpos : 0 < S.ordVal D_j (zk C K - algebraMap C K c) :=
      (dvrOrd_pos_iff D_j.1 (zk_sub_const_ne_zero c)).mpr ⟨_, hsub_m⟩
    have := hDj_zhoriz c; omega
  obtain ⟨p, hp, hCharP, y_z, hy_z⟩ := exists_pth_root_of_der_eq_zero (C := C) (L := L) hzbar_nc hDz0
  have hringChar : ringChar C = p := ringChar.eq C p
  have hd_lt_p : Module.finrank (K0Field C) K < p := by
    rcases htame with h0 | hlt
    · rw [hringChar] at h0; exact absurd h0 hp.ne_zero
    · rwa [hringChar] at hlt
  have hX_horiz := X_horiz_of_pth_root_zbar hnoX hnoZ hDj_z0 hDj_zhoriz hp hd_lt_p y_z hy_z
  refine ⟨⟨p, hp, hCharP, y_z, hy_z⟩, hX_horiz, ?_⟩
  intro hX_in hDx0
  let Xbar : L := IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩
  have hXbar_nc : Xbar ∉ Set.range (algebraMap C L) := by
    rintro ⟨c, hc⟩
    have hsub_m : (⟨Xk C K - algebraMap C K c, D_j.1.sub_mem hX_in (D_j.1.algebraMap_mem c)⟩ : D_j.1) ∈
        maximalIdeal D_j.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; change Xbar - algebraMap C L c = 0; rw [hc, sub_self]
    have hpos : 0 < S.ordVal D_j (Xk C K - algebraMap C K c) :=
      (dvrOrd_pos_iff D_j.1 (Xk_sub_const_ne_zero c)).mpr ⟨_, hsub_m⟩
    have := hX_horiz.2 c; omega
  obtain ⟨p', _, hCharP', y_x, hy_x⟩ := exists_pth_root_of_der_eq_zero (C := C) (L := L) hXbar_nc hDx0
  have hp_eq : p' = p := CharP.eq C hCharP' hCharP
  subst p'
  have hfin_X : FiniteDimensional (RatFunc C) (LxOf hXbar_nc) :=
    (inter_poleDiv_single_horiz_eq_finrank S BranchContactCore7000.Xk_notMem_range hnoX hX_horiz.1 hX_horiz.2).choose_spec.1
  have hfin_Z : FiniteDimensional (RatFunc C) (LxOf hzbar_nc) :=
    (inter_poleDiv_single_horiz_eq_finrank S BranchContactCore7000.zk_notMem_range hnoZ hDj_z0 hDj_zhoriz).choose_spec.1
  obtain ⟨f₀, hf₀_irr, hf₀_q, hq_iff⟩ := exists_irred_generator_ker_ev2 hXbar_nc hfin_X
  have hnot_both := not_both_pth_roots_mem_adjoin hp hy_x hy_z hXbar_nc hzbar_nc hfin_X hfin_Z hf₀_irr hf₀_q hq_iff
  let M : IntermediateField C L := IntermediateField.adjoin C ({Xbar, zbar} : Set L)
  have hX_M : Xbar ∈ M := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hz_M : zbar ∈ M := IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
  have hfin_ML : FiniteDimensional M L := finiteDimensional_over_adjoin hX_M hXbar_nc hfin_X
  have hp_le_LM : p ≤ Module.finrank M L := by
    rcases hnot_both with hyx | hyz
    · exact p_le_finrank_of_pth_root_notMem hp hyx (by rw [hy_x]; exact hX_M)
    · exact p_le_finrank_of_pth_root_notMem hp hyz (by rw [hy_z]; exact hz_M)
  have hLM_le_d : Module.finrank M L ≤ Module.finrank (K0Field C) K :=
    finrank_adjoin_le_finrank_K0 hX_in hz_in hf₀_irr hf₀_q hq_iff hfin_ML
  omega
end
end InsepFiber7000
end
end UnitLegacyPart060

section UnitLegacyPart063
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace MobileSystem7000
open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 BranchContactCore7000
open LocalSurface2D7000 IsLocalRing
open scoped BigOperators Classical Polynomial
noncomputable section
section SubspaceAvoidance
lemma exists_notMem_finset_subspaces_of_infinite
    {C V : Type*} [Field C] [Infinite C] [AddCommGroup V] [Module C V]
    {ι : Type*} (s : Finset ι) (U : ι → Submodule C V)
    (hproper : ∀ i ∈ s, U i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ U i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi => hproper i (Finset.mem_insert_of_mem hi))
    have hUa : U a ≠ ⊤ := hproper a (Finset.mem_insert_self a s)
    obtain ⟨y, hy⟩ : ∃ y : V, y ∉ U a := by
      by_contra hall; push Not at hall
      exact hUa (eq_top_iff.mpr fun v _ => hall v)
    let bad : ι → Set C := fun i => {t : C | x + t • y ∈ U i}
    have hsub : ∀ i ∈ insert a s, (bad i).Subsingleton := by
      intro i hi t₁ ht₁ t₂ ht₂
      by_contra hne
      have hdiff : (t₁ - t₂) • y ∈ U i := by
        have heq : (t₁ - t₂) • y = (x + t₁ • y) - (x + t₂ • y) := by
          rw [sub_smul]; abel
        rw [heq]; exact (U i).sub_mem ht₁ ht₂
      have hy_in : y ∈ U i := by
        have h1 : (t₁ - t₂)⁻¹ • ((t₁ - t₂) • y) ∈ U i := (U i).smul_mem _ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h1
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hy hy_in
      · have hx_in : x ∈ U i := by
          have heq : x = (x + t₁ • y) - t₁ • y := by abel
          rw [heq]; exact (U i).sub_mem ht₁ ((U i).smul_mem t₁ hy_in)
        exact hx i his hx_in
    have hfin : (⋃ i ∈ (↑(insert a s) : Set ι), bad i).Finite :=
      (insert a s).finite_toSet.biUnion fun i hi => (hsub i hi).finite
    have hinf : (Set.univ \ ⋃ i ∈ (↑(insert a s) : Set ι), bad i).Infinite :=
      Set.infinite_univ.sdiff hfin
    obtain ⟨t, -, ht⟩ := hinf.nonempty
    refine ⟨x + t • y, fun i hi hmem => ht ?_⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr hi) hmem
end SubspaceAvoidance
section MobileLinearSystem
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
def poleDivMobile (S : SmoothProjSurface C K) (S_fin : Finset K) (hne : S_fin.Nonempty) : S.Div :=
  Finsupp.onFinset (S_fin.biUnion fun m => (S.principalDiv m).support)
    (fun W => S_fin.sup' hne fun m => max 0 (-S.ordVal W m))
    (fun W hW => by
      by_contra hnot
      apply hW
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro m hm
        have hm_not : W ∉ (S.principalDiv m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : S.principalDiv m W = 0 := Finsupp.notMem_support_iff.mp hm_not
        by_cases hm0 : m = 0
        · subst hm0
          have : S.ordVal W 0 = 0 := by
            unfold SmoothProjSurface.ordVal SurfaceAtlas7000.dvrOrd; simp
          rw [this, neg_zero, max_self]
        · rw [S.principalDiv_apply hm0] at h0
          rw [h0, neg_zero, max_self]
      · obtain ⟨m, hm⟩ := hne
        exact le_trans (le_max_left 0 _) (Finset.le_sup' (fun m => max 0 (-S.ordVal W m)) hm))
lemma poleDivMobile_apply (S : SmoothProjSurface C K) (S_fin : Finset K) (hne : S_fin.Nonempty)
    (W : S.toProjModel.PrimeDiv) :
    poleDivMobile S S_fin hne W = S_fin.sup' hne fun m => max 0 (-S.ordVal W m) := rfl
def IsMobileSystem (S : SmoothProjSurface C K) (S_fin : Finset K) (Dm : S.Div) : Prop :=
  (1 : K) ∈ S_fin ∧
  (∀ m ∈ S_fin, m ≠ 0 ∧ 0 ≤ Dm + S.principalDiv m) ∧
  (∀ W : S.toProjModel.PrimeDiv, ∃ m ∈ S_fin, (Dm + S.principalDiv m) W = 0)
lemma IsMobileSystem.nonneg {S : SmoothProjSurface C K} {S_fin : Finset K} {Dm : S.Div}
    (h : IsMobileSystem S S_fin Dm) : 0 ≤ Dm := by
  have h1 := (h.2.1 1 h.1).2
  have hp1 : S.principalDiv 1 = 0 := by
    ext W; rw [S.principalDiv_apply one_ne_zero, Finsupp.zero_apply]
    exact SurfaceAtlas7000.dvrOrd_one W.1
  rwa [hp1, add_zero] at h1
lemma poleDivMobile_isMobile (S : SmoothProjSurface C K) (S_fin : Finset K)
    (h1 : (1 : K) ∈ S_fin) (h0 : ∀ m ∈ S_fin, m ≠ 0) :
    IsMobileSystem S S_fin (poleDivMobile S S_fin ⟨1, h1⟩) := by
  have hne : S_fin.Nonempty := ⟨1, h1⟩
  refine ⟨h1, fun m hm => ⟨h0 m hm, fun W => ?_⟩, fun W => ?_⟩
  · change (0 : ℤ) ≤ poleDivMobile S S_fin hne W + S.principalDiv m W
    rw [poleDivMobile_apply, S.principalDiv_apply (h0 m hm)]
    have hle : max 0 (-S.ordVal W m) ≤ S_fin.sup' hne fun x => max 0 (-S.ordVal W x) :=
      Finset.le_sup' (fun x => max 0 (-S.ordVal W x)) hm
    have := le_max_right (0 : ℤ) (-S.ordVal W m)
    omega
  · obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup' hne (fun x => max 0 (-S.ordVal W x))
    by_cases hpos : 0 ≤ -S.ordVal W m
    · refine ⟨m, hm, ?_⟩
      rw [Finsupp.add_apply, poleDivMobile_apply S S_fin ⟨1, h1⟩ W, S.principalDiv_apply (h0 m hm), hsup,
        max_eq_right hpos]; ring
    · refine ⟨1, h1, ?_⟩
      rw [Finsupp.add_apply, poleDivMobile_apply S S_fin ⟨1, h1⟩ W, S.principalDiv_apply one_ne_zero,
        show S.ordVal W 1 = 0 from SurfaceAtlas7000.dvrOrd_one W.1, add_zero, hsup,
        max_eq_left (by omega)]
theorem isMobileSystem_self_inter_nonneg (S : SmoothProjSurface C K)
    {S_fin : Finset K} {Dm : S.Div} (hmob : IsMobileSystem S S_fin Dm) :
    0 ≤ inter S Dm Dm := by
  have hD_nn : 0 ≤ Dm := hmob.nonneg

  let ψ : (S_fin → C) →ₗ[C] K :=
    { toFun := fun c => ∑ m : S_fin, algebraMap C K (c m) * m.1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum, mul_assoc] }
  have hker_ψ : LinearMap.ker ψ ≠ ⊤ := by
    intro htop
    let c₀ : S_fin → C := Pi.single ⟨1, hmob.1⟩ 1
    have hmem : c₀ ∈ LinearMap.ker ψ := htop.symm ▸ Submodule.mem_top
    have hval : ψ c₀ = 1 := by
      dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, c₀]
      rw [Finset.sum_eq_single ⟨1, hmob.1⟩]
      · simp [Pi.single_eq_same]
      · intro b _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [LinearMap.mem_ker, hval] at hmem
    exact one_ne_zero hmem

  let mW : S.toProjModel.PrimeDiv → K := fun W => (hmob.2.2 W).choose
  have hmW_mem : ∀ W, mW W ∈ S_fin := fun W => (hmob.2.2 W).choose_spec.1
  have hmW_ne0 : ∀ W, mW W ≠ 0 := fun W => (hmob.2.1 (mW W) (hmW_mem W)).1
  have hmW_ord : ∀ W, Dm W + S.ordVal W (mW W) = 0 := fun W => by
    have h := (hmob.2.2 W).choose_spec.2
    rwa [Finsupp.add_apply, S.principalDiv_apply (hmW_ne0 W)] at h
  have hratio_mem : ∀ (W : S.toProjModel.PrimeDiv) (m : S_fin), m.1 / mW W ∈ W.1 := fun W m => by
    have hm_ne0 : m.1 ≠ 0 := (hmob.2.1 m.1 m.2).1
    have hnn : 0 ≤ Dm W + S.ordVal W m.1 := by
      have h := div_nonneg_apply (hmob.2.1 m.1 m.2).2 W
      rwa [Finsupp.add_apply, S.principalDiv_apply hm_ne0] at h
    have hord_div : 0 ≤ S.ordVal W (m.1 / mW W) := by
      have hsub : S.ordVal W (m.1 / mW W) = S.ordVal W m.1 - S.ordVal W (mW W) := by
        unfold SmoothProjSurface.ordVal
        rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul W.1 hm_ne0 (inv_ne_zero (hmW_ne0 W)),
          SurfaceAtlas7000.dvrOrd_inv W.1 (mW W)]; ring
      have := hmW_ord W; omega
    exact (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (div_ne_zero hm_ne0 (hmW_ne0 W))).mp hord_div

  let φ : ∀ W : S.toProjModel.PrimeDiv, (S_fin → C) →ₗ[C] IsLocalRing.ResidueField W.1 := fun W =>
    { toFun := fun c => ∑ m : S_fin,
        algebraMap C (IsLocalRing.ResidueField W.1) (c m) *
          IsLocalRing.residue W.1 ⟨m.1 / mW W, hratio_mem W m⟩
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum, mul_assoc] }
  have hker_φ : ∀ W, LinearMap.ker (φ W) ≠ ⊤ := fun W htop => by
    let cW : S_fin → C := Pi.single ⟨mW W, hmW_mem W⟩ 1
    have hmem : cW ∈ LinearMap.ker (φ W) := by rw [htop]; trivial
    have hval : φ W cW = 1 := by
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, cW]
      rw [Finset.sum_eq_single ⟨mW W, hmW_mem W⟩]
      · simp only [Pi.single_eq_same, map_one, one_mul]
        have heq : (⟨mW W / mW W, hratio_mem W ⟨mW W, hmW_mem W⟩⟩ : W.1) = 1 :=
          Subtype.ext (div_self (hmW_ne0 W))
        rw [heq, map_one]
      · intro b _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [LinearMap.mem_ker, hval] at hmem
    exact one_ne_zero hmem

  let idxSet : Finset (Option S.toProjModel.PrimeDiv) := insert none (Dm.support.image some)
  let U : Option S.toProjModel.PrimeDiv → Submodule C (S_fin → C) := fun o =>
    match o with
    | none => LinearMap.ker ψ
    | some W => LinearMap.ker (φ W)
  have hprop : ∀ o ∈ idxSet, U o ≠ ⊤ := fun o _ => by
    cases o with
    | none => exact hker_ψ
    | some W => exact hker_φ W
  obtain ⟨c, hc⟩ := exists_notMem_finset_subspaces_of_infinite idxSet U hprop
  let f : K := ψ c
  have hf0 : f ≠ 0 := fun h0 => hc none (Finset.mem_insert_self _ _) (by
    change ψ c = 0; exact h0)
  have hfmW_mem : ∀ W : S.toProjModel.PrimeDiv, f / mW W ∈ W.1 := fun W => by
    have heq : f / mW W = ∑ m : S_fin, algebraMap C K (c m) * (m.1 / mW W) := by
      dsimp only [f, ψ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by rw [mul_assoc, ← div_eq_mul_inv]
    rw [heq]
    exact W.1.sum_mem fun m _ => W.1.mul_mem (W.1.algebraMap_mem (c m)) (hratio_mem W m)
  have hD'_nn : 0 ≤ Dm + S.principalDiv f := fun W => by
    change (0 : ℤ) ≤ Dm W + S.principalDiv f W
    rw [S.principalDiv_apply hf0]
    have hord_nn : 0 ≤ S.ordVal W (f / mW W) :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (div_ne_zero hf0 (hmW_ne0 W))).mpr (hfmW_mem W)
    have hsub : S.ordVal W (f / mW W) = S.ordVal W f - S.ordVal W (mW W) := by
      unfold SmoothProjSurface.ordVal
      rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul W.1 hf0 (inv_ne_zero (hmW_ne0 W)),
        SurfaceAtlas7000.dvrOrd_inv W.1 (mW W)]; ring
    have := hmW_ord W; omega
  have hdisj : ∀ W ∈ Dm.support, (Dm + S.principalDiv f) W = 0 := fun W hW => by
    have hφ_ne0 : φ W c ≠ 0 := fun h0 =>
      hc (some W) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hW)) (by
        change φ W c = 0; exact h0)
    have hres_eq : IsLocalRing.residue W.1 ⟨f / mW W, hfmW_mem W⟩ = φ W c := by
      have heq : (⟨f / mW W, hfmW_mem W⟩ : W.1) =
          ∑ m : S_fin, algebraMap C W.1 (c m) * ⟨m.1 / mW W, hratio_mem W m⟩ := by
        apply Subtype.ext
        change f / mW W = W.1.val (∑ m : S_fin, algebraMap C W.1 (c m) * ⟨m.1 / mW W, hratio_mem W m⟩)
        rw [map_sum]
        dsimp only [f, ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by
          change algebraMap C K (c m) * m.1 * (mW W)⁻¹ = algebraMap C K (c m) * (m.1 / mW W)
          rw [mul_assoc, ← div_eq_mul_inv]
      rw [heq, map_sum]
      refine Finset.sum_congr rfl fun m _ => by
        rw [map_mul]; rfl
    have hnot_m : (⟨f / mW W, hfmW_mem W⟩ : W.1) ∉ maximalIdeal W.1 := fun hm =>
      hφ_ne0 (by rw [← hres_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
    have hord0 : S.ordVal W (f / mW W) = 0 := by
      have hnn : 0 ≤ S.ordVal W (f / mW W) :=
        (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (div_ne_zero hf0 (hmW_ne0 W))).mpr (hfmW_mem W)
      by_contra hne0
      have hpos : 0 < S.ordVal W (f / mW W) := by omega
      exact hnot_m ((SurfaceAtlas7000.dvrOrd_pos_iff W.1 (div_ne_zero hf0 (hmW_ne0 W))).mp hpos).2
    have hsub : S.ordVal W (f / mW W) = S.ordVal W f - S.ordVal W (mW W) := by
      unfold SmoothProjSurface.ordVal
      rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul W.1 hf0 (inv_ne_zero (hmW_ne0 W)),
        SurfaceAtlas7000.dvrOrd_inv W.1 (mW W)]; ring
    rw [Finsupp.add_apply, S.principalDiv_apply hf0]
    have := hmW_ord W; omega
  have heq : inter S Dm Dm = inter S Dm (Dm + S.principalDiv f) := by
    rw [map_add, inter_principalDiv_right S Dm f, add_zero]
  rw [heq]
  exact inter_nonneg_of_effective_disjoint hD_nn hD'_nn (Finset.disjoint_left.mpr fun W hW1 hW2 =>
    (Finsupp.mem_support_iff.mp hW2) (hdisj W hW1))
end MobileLinearSystem
section BasepointResolution
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
def divMultAt (S : SmoothProjSurface C K) (Q : S.toProjModel.ClosedPt) (E : S.Div) : ℕ :=
  ∑ W ∈ E.support, (E W).toNat * multAt Q.1 (localEq S Q W)
lemma pullbackDiv_excDiv_apply (S : SmoothProjSurface C K) (Q : S.toProjModel.ClosedPt)
    {E : S.Div} (hE : 0 ≤ E) :
    pullbackDiv (blowupPoint S Q) S E (excDiv S Q) = (divMultAt S Q E : ℤ) := by
  let S' := blowupPoint S Q
  conv_lhs => rw [← Finsupp.sum_single E]
  rw [Finsupp.sum, map_sum, div_finset_sum_apply]
  unfold divMultAt; rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  have hEW_nn : 0 ≤ E W := div_nonneg_apply hE W
  rw [show Finsupp.single W (E W) = (E W) • Finsupp.single W 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, blowupPoint_pullback_prime S Q W, Finsupp.smul_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S Q W).symm, zero_add,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one,
    Nat.cast_mul, Int.toNat_of_nonneg hEW_nn]
lemma divMultAt_eq_zero_iff (S : SmoothProjSurface C K) (Q : S.toProjModel.ClosedPt)
    {E : S.Div} (hE : 0 ≤ E) :
    divMultAt S Q E = 0 ↔ ∀ W : S.toProjModel.PrimeDiv, Q.onDiv W → E W = 0 := by
  unfold divMultAt
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h W hQW
    by_contra hne0
    have hW_supp : W ∈ E.support := Finsupp.mem_support_iff.mpr hne0
    have hEW_pos : 0 < (E W).toNat := by
      have hnn := div_nonneg_apply hE W; omega
    have hloc_m : localEq S Q W ∈ maximalIdeal Q.1 :=
      IsLocalRing.le_maximalIdeal
        (localEq_span_of_onDiv S Q W hQW ▸ (primeDiv_comap_height_one S Q W hQW).1).ne_top
        (Ideal.subset_span rfl)
    have hm_pos : 0 < multAt Q.1 (localEq S Q W) :=
      (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S Q W)).mpr hloc_m
    have h0 := h W hW_supp
    have := Nat.mul_pos hEW_pos hm_pos
    omega
  · intro h W hW
    by_cases hQW : Q.onDiv W
    · exact absurd (h W hQW) (Finsupp.mem_support_iff.mp hW)
    · rw [localEq_of_not_onDiv S Q W hQW,
        (multAt_eq_zero_iff_isUnit (one_ne_zero)).mpr isUnit_one, mul_zero]
def IsBasePtFree (S : SmoothProjSurface C K) (S_fin : Finset K) (Dm : S.Div) : Prop :=
  ∀ Q : S.toProjModel.ClosedPt, ∃ m ∈ S_fin, divMultAt S Q (Dm + S.principalDiv m) = 0
lemma pullbackDiv_strictTransform_apply (S : SmoothProjSurface C K) (Q : S.toProjModel.ClosedPt)
    (E : S.Div) (W : S.toProjModel.PrimeDiv) :
    pullbackDiv (blowupPoint S Q) S E
      (strictTransform (blowupPoint S Q) S (blowupPoint_dominates S Q) W) = E W := by
  let S' := blowupPoint S Q
  let hdom := blowupPoint_dominates S Q
  let stW := strictTransform S' S hdom W
  conv_lhs => rw [← Finsupp.sum_single E]
  rw [Finsupp.sum, map_sum, div_finset_sum_apply]
  have hterm : ∀ U ∈ E.support,
      pullbackDiv S' S (Finsupp.single U (E U)) stW = if U = W then E W else 0 := fun U _ => by
    rw [show Finsupp.single U (E U) = (E U) • Finsupp.single U 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_smul, blowupPoint_pullback_prime S Q U, Finsupp.smul_apply, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S Q W),
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    by_cases hUW : U = W
    · subst hUW; rw [ite_eq_left rfl, Finsupp.single_eq_same, mul_one]
    · rw [ite_eq_right hUW,
        Finsupp.single_eq_of_ne (fun h => hUW (strictTransform_injective S' S hdom h.symm)),
        mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hW
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hW).symm
lemma mobile_blowup_step (S : SmoothProjSurface C K) (S_fin : Finset K) (Dm : S.Div)
    (hmob : IsMobileSystem S S_fin Dm)
    (Q : S.toProjModel.ClosedPt)
    (hbase : ∀ m ∈ S_fin, 1 ≤ divMultAt S Q (Dm + S.principalDiv m)) :
    let S' := blowupPoint S Q
    let hdom := blowupPoint_dominates S Q
    let bQ : ℕ := S_fin.inf' ⟨1, hmob.1⟩ fun m => divMultAt S Q (Dm + S.principalDiv m)
    let Dm' : S'.Div := pullbackDiv S' S Dm - (bQ : ℤ) • Finsupp.single (excDiv S Q) 1
    1 ≤ bQ ∧
    IsMobileSystem S' S_fin Dm' ∧
    inter S' Dm' Dm' = inter S Dm Dm - (bQ : ℤ) ^ 2 ∧
    (∀ C₀ : S.toProjModel.PrimeDiv,
      inter S Dm (Finsupp.single C₀ 1) =
        inter S' Dm' (Finsupp.single (strictTransform S' S hdom C₀) 1) +
        (bQ : ℤ) * (multAt Q.1 (localEq S Q C₀) : ℤ)) := by
  dsimp only
  let S' := blowupPoint S Q
  let hdom := blowupPoint_dominates S Q
  let E := excDiv S Q
  let hne : S_fin.Nonempty := ⟨1, hmob.1⟩
  let bQ : ℕ := S_fin.inf' hne fun m => divMultAt S Q (Dm + S.principalDiv m)
  let Dm' : S'.Div := pullbackDiv S' S Dm - (bQ : ℤ) • Finsupp.single E 1
  have hbQ_ge1 : 1 ≤ bQ := (Finset.le_inf'_iff hne _).mpr hbase
  obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ :=
    Finset.exists_mem_eq_inf' hne fun m => divMultAt S Q (Dm + S.principalDiv m)
  have hmob' : IsMobileSystem S' S_fin Dm' := by
    refine ⟨hmob.1, fun m hm => ⟨(hmob.2.1 m hm).1, fun W' => ?_⟩, fun W' => ?_⟩
    · change (0 : ℤ) ≤ (Dm' + S'.principalDiv m) W'
      have hdiv_eq : Dm' + S'.principalDiv m =
          pullbackDiv S' S (Dm + S.principalDiv m) - (bQ : ℤ) • Finsupp.single E 1 := by
        dsimp only [Dm']
        rw [map_add, pullbackDiv_principalDiv S' S m]; abel
      rw [hdiv_eq, Finsupp.sub_apply, Finsupp.smul_apply]
      by_cases hWE : W' = E
      · subst hWE
        rw [Finsupp.single_eq_same, smul_eq_mul, mul_one,
          pullbackDiv_excDiv_apply S Q (hmob.2.1 m hm).2]
        have hle : bQ ≤ divMultAt S Q (Dm + S.principalDiv m) :=
          Finset.inf'_le (fun x => divMultAt S Q (Dm + S.principalDiv x)) hm
        omega
      · rw [Finsupp.single_eq_of_ne hWE, smul_eq_mul, mul_zero, sub_zero]
        obtain ⟨W, rfl⟩ := exists_strictTransform_preimage_of_ne_excDiv S Q hWE
        rw [pullbackDiv_strictTransform_apply S Q (Dm + S.principalDiv m) W]
        exact div_nonneg_apply (hmob.2.1 m hm).2 W
    · by_cases hWE : W' = E
      · subst hWE
        refine ⟨m₀, hm₀_mem, ?_⟩
        have hdiv_eq : Dm' + S'.principalDiv m₀ =
            pullbackDiv S' S (Dm + S.principalDiv m₀) - (bQ : ℤ) • Finsupp.single E 1 := by
          dsimp only [Dm']
          rw [map_add, pullbackDiv_principalDiv S' S m₀]; abel
        rw [hdiv_eq, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, pullbackDiv_excDiv_apply S Q (hmob.2.1 m₀ hm₀_mem).2, ← hm₀_eq,
          sub_self]
      · obtain ⟨W, rfl⟩ := exists_strictTransform_preimage_of_ne_excDiv S Q hWE
        obtain ⟨m, hm, hm0⟩ := hmob.2.2 W
        refine ⟨m, hm, ?_⟩
        have hdiv_eq : Dm' + S'.principalDiv m =
            pullbackDiv S' S (Dm + S.principalDiv m) - (bQ : ℤ) • Finsupp.single E 1 := by
          dsimp only [Dm']
          rw [map_add, pullbackDiv_principalDiv S' S m]; abel
        rw [hdiv_eq, Finsupp.sub_apply, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S Q W), smul_eq_mul, mul_zero,
          sub_zero, pullbackDiv_strictTransform_apply S Q (Dm + S.principalDiv m) W, hm0]
  have hself : inter S' Dm' Dm' = inter S Dm Dm - (bQ : ℤ) ^ 2 := by
    dsimp only [Dm', S', E]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_pullback S Q Dm Dm, inter_pullback_excDiv S Q Dm, inter_excDiv_self S Q]
    rw [inter_comm (blowupPoint S Q) (Finsupp.single (excDiv S Q) 1) (pullbackDiv (blowupPoint S Q) S Dm),
      inter_pullback_excDiv S Q Dm]
    ring
  have hcurve : ∀ C₀ : S.toProjModel.PrimeDiv,
      inter S Dm (Finsupp.single C₀ 1) =
        inter S' Dm' (Finsupp.single (strictTransform S' S hdom C₀) 1) +
        (bQ : ℤ) * (multAt Q.1 (localEq S Q C₀) : ℤ) := fun C₀ => by
    have h1 : inter S Dm (Finsupp.single C₀ 1) =
        inter S' (pullbackDiv S' S Dm) (pullbackDiv S' S (Finsupp.single C₀ 1)) :=
      (inter_pullback S Q Dm (Finsupp.single C₀ 1)).symm
    rw [h1, blowupPoint_pullback_prime S Q C₀, map_add, map_zsmul, smul_eq_mul,
      inter_pullback_excDiv S Q Dm, mul_zero, add_zero]
    have h2 : pullbackDiv S' S Dm = Dm' + (bQ : ℤ) • Finsupp.single E 1 := by
      dsimp only [Dm']; abel
    rw [h2, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_comm S' (Finsupp.single E 1), inter_strictTransform_excDiv S Q C₀]
  exact ⟨hbQ_ge1, hmob', hself, hcurve⟩
end BasepointResolution
section BasepointFreeCurveBound
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
  [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] in
lemma noBasePt_blowupPoint {S : SmoothProjSurface C K} {f : K}
    (hno : NoBasePt S f) (Q : S.toProjModel.ClosedPt) :
    NoBasePt (blowupPoint S Q) f := fun P' => by
  have hle := mapClosedPt_le (blowupPoint_dominates S Q) P'
  rcases hno (mapClosedPt (blowupPoint_dominates S Q) P') with hf | hfinv
  · exact Or.inl (hle hf)
  · exact Or.inr (hle hfinv)
omit [IsScalarTower C (K0Field C) K] in
lemma pullbackDiv_poleDivX_blowupPoint {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (Q : S.toProjModel.ClosedPt) :
    pullbackDiv (blowupPoint S Q) S (poleDivX S) = poleDivX (blowupPoint S Q) := by
  let S' := blowupPoint S Q
  let hdom := blowupPoint_dominates S Q
  let E := excDiv S Q
  ext W'
  by_cases hWE : W' = E
  · subst hWE
    rw [pullbackDiv_excDiv_apply S Q (by
      rw [← poleDiv_X0_eq S]; exact fun W => by rw [poleDiv_apply]; exact le_max_left 0 _)]
    rw [poleDivX_apply]
    rcases hnoX Q with hX | hXinv
    ·
      have hordE_nn : 0 ≤ S'.ordVal E (Xk C K) :=
        (SurfaceAtlas7000.dvrOrd_nonneg_iff E.1 Xk_ne_zero).mpr ((excDiv_dominates_P S Q).1 hX)
      dsimp only [S', E, Xk] at hordE_nn ⊢
      rw [max_eq_left (by omega)]
      have h0 : divMultAt S Q (poleDivX S) = 0 := by
        rw [divMultAt_eq_zero_iff S Q (by
          rw [← poleDiv_X0_eq S]; exact fun W => by rw [poleDiv_apply]; exact le_max_left 0 _)]
        intro W hQW
        rw [poleDivX_apply]
        have hordW_nn : 0 ≤ S.ordVal W (Xk C K) :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 Xk_ne_zero).mpr (hQW hX)
        dsimp only [Xk] at hordW_nn
        exact max_eq_left (by omega)
      rw [h0, Nat.cast_zero]
    ·
      let xinv : Q.1 := ⟨(Xk C K)⁻¹, hXinv⟩
      have hxinv0 : xinv ≠ 0 := fun h => inv_ne_zero Xk_ne_zero (congr_arg Subtype.val h)
      have hord_inv : S'.ordVal E xinv.1 = (multAt Q.1 xinv : ℤ) :=
        ordVal_excDiv_eq_multAt S Q hxinv0
      have hord_neg : -S'.ordVal E (Xk C K) = (multAt Q.1 xinv : ℤ) := by
        have h1 : S'.ordVal E xinv.1 = -S'.ordVal E (Xk C K) :=
          SurfaceAtlas7000.dvrOrd_inv E.1 (Xk C K)
        linarith
      dsimp only [S', E, Xk] at hord_neg ⊢
      rw [hord_neg, max_eq_right (Nat.cast_nonneg _)]

      obtain ⟨u, hu⟩ := eq_unit_mul_prod_localEq S Q hxinv0
      have hmult_eq : multAt Q.1 xinv = divMultAt S Q (poleDivX S) := by
        have hmult_prod : ∀ (s : Finset S.toProjModel.PrimeDiv) (f : S.toProjModel.PrimeDiv → ℕ),
            multAt Q.1 (∏ W ∈ s, localEq S Q W ^ f W) =
              ∑ W ∈ s, f W * multAt Q.1 (localEq S Q W) := by
          intro s f
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty, Finset.sum_empty,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one]
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha,
              multAt_mul S Q (pow_ne_zero _ (localEq_ne_zero S Q a))
                (Finset.prod_ne_zero_iff.mpr fun W _ => pow_ne_zero _ (localEq_ne_zero S Q W)),
              ih]
            congr 1
            induction (f a) with
            | zero =>
              rw [pow_zero, zero_mul, (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one]
            | succ k ihk =>
              rw [pow_succ, multAt_mul S Q (pow_ne_zero _ (localEq_ne_zero S Q a))
                (localEq_ne_zero S Q a), ihk]; ring
        have hu_ne : (u : Q.1) ≠ 0 := u.isUnit.ne_zero
        have hprod_ne : (∏ W ∈ ((S.principalDiv_finite_support
            (fun h0 => hxinv0 (Subtype.ext h0))).toFinset).filter (fun W => Q.onDiv W),
            localEq S Q W ^ (S.ordVal W xinv.1).toNat) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun W _ => pow_ne_zero _ (localEq_ne_zero S Q W)
        rw [hu, multAt_mul S Q hu_ne hprod_ne,
          (multAt_eq_zero_iff_isUnit hu_ne).mpr u.isUnit, zero_add, hmult_prod]
        unfold divMultAt
        refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
        · intro W hW hnot
          have hQW : Q.onDiv W := (Finset.mem_filter.mp hW).2
          have hne0 : S.ordVal W xinv.1 ≠ 0 :=
            (S.principalDiv_finite_support (fun h0 => hxinv0 (Subtype.ext h0))).mem_toFinset.mp
              (Finset.mem_filter.mp hW).1
          have hord_nn : 0 ≤ S.ordVal W xinv.1 :=
            (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinv)
          have hord_eq : S.ordVal W xinv.1 = -S.ordVal W (Xk C K) :=
            SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
          dsimp only [Xk] at hord_eq
          exfalso; apply hnot
          rw [Finsupp.mem_support_iff, poleDivX_apply]; omega
        · intro W hW hnot
          by_cases hQW : Q.onDiv W
          · exfalso; apply hnot
            refine Finset.mem_filter.mpr ⟨(S.principalDiv_finite_support
              (fun h0 => hxinv0 (Subtype.ext h0))).mem_toFinset.mpr ?_, hQW⟩
            change S.ordVal W xinv.1 ≠ 0
            have hord_eq : S.ordVal W xinv.1 = -S.ordVal W (Xk C K) :=
              SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
            have hne := Finsupp.mem_support_iff.mp hW
            rw [poleDivX_apply] at hne; dsimp only [Xk] at hord_eq; omega
          · rw [localEq_of_not_onDiv S Q W hQW,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one, mul_zero]
        · intro W hW1 _
          have hQW : Q.onDiv W := (Finset.mem_filter.mp hW1).2
          have hord_nn : 0 ≤ S.ordVal W xinv.1 :=
            (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinv)
          have hord_eq : S.ordVal W xinv.1 = -S.ordVal W (Xk C K) :=
            SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
          dsimp only [Xk] at hord_eq
          rw [poleDivX_apply, ← hord_eq, max_eq_right hord_nn]
      rw [hmult_eq]
  · obtain ⟨W, rfl⟩ := exists_strictTransform_preimage_of_ne_excDiv S Q hWE
    rw [pullbackDiv_strictTransform_apply S Q (poleDivX S) W, poleDivX_apply, poleDivX_apply,
      ordVal_congr_subalg (strictTransform_val S' S hdom W)]
omit [IsScalarTower C (K0Field C) K] in
lemma isRatLiftGraph_strictTransform_blowupPoint {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (Q : S.toProjModel.ClosedPt)
    {z_i : C} {C_i : S.toProjModel.PrimeDiv} (hG : IsRatLiftGraph S z_i C_i) :
    IsRatLiftGraph (blowupPoint S Q) z_i
      (strictTransform (blowupPoint S Q) S (blowupPoint_dominates S Q) C_i) := by
  let S' := blowupPoint S Q
  let hdom := blowupPoint_dominates S Q
  refine ⟨?_, ?_⟩
  · rw [ordVal_congr_subalg (strictTransform_val S' S hdom C_i)]; exact hG.1
  · rw [← pullbackDiv_poleDivX_blowupPoint hnoX Q]
    have h1 := inter_pullback S Q (poleDivX S) (Finsupp.single C_i 1)
    rw [blowupPoint_pullback_prime S Q C_i, map_add, map_zsmul, smul_eq_mul,
      inter_pullback_excDiv S Q (poleDivX S), mul_zero, add_zero] at h1
    rw [h1, hG.2]
lemma localInterLength_congr_mod {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {a b u : R} (h : a - b ∈ Ideal.span ({u} : Set R)) :
    localInterLength R a u = localInterLength R b u := by
  unfold localInterLength
  have hspan : Ideal.span ({a, u} : Set R) = Ideal.span ({b, u} : Set R) := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      have ha : a = b + (a - b) := by ring
      rw [ha]
      exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) h)
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      have hb : b = a - (a - b) := by ring
      rw [hb]
      exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) h)
  rw [hspan]
lemma localInterLength_pow_left {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {a u : R} (ha : a ≠ 0) (hu : u ≠ 0)
    (hcop : ∀ (q : Ideal R) [q.IsPrime], q.height = 1 → ¬ (a ∈ q ∧ u ∈ q)) (n : ℕ) :
    localInterLength R (a ^ n) u = n * localInterLength R a u := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    unfold localInterLength
    have htop : Ideal.span ({(1 : R), u} : Set R) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) isUnit_one
    rw [htop]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [Module.length_eq_zero_iff.mpr inferInstance]; rfl
  | succ k ih =>
    rw [pow_succ, localInterLength_mul_left (pow_ne_zero k ha) ha hu
      (fun q hqp hqh ⟨hpow, huq⟩ => hcop q hqh ⟨hqp.mem_of_pow_mem k hpow, huq⟩) hcop, ih]
    ring
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] in
lemma poly_aeval_mem_of_mem {R : Subalgebra C K} {x : K} (hx : x ∈ R) (p : C[X]) :
    Polynomial.aeval x p ∈ R := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact R.add_mem hf hg
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact R.mul_mem (R.algebraMap_mem c) (R.pow_mem hx n)
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] in
lemma poly_rev_mem_of_inv_mem {R : Subalgebra C K} {x : K} (hx0 : x ≠ 0)
    (hxinv : x⁻¹ ∈ R) (p : C[X]) (d : ℕ) (hdeg : p.natDegree ≤ d) :
    (x⁻¹) ^ d * Polynomial.aeval x p ∈ R := by
  have heq : (x⁻¹) ^ d * Polynomial.aeval x p =
      ∑ k ∈ Finset.range (d + 1), algebraMap C K (p.coeff k) * (x⁻¹) ^ (d - k) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Algebra.smul_def]
    calc (x⁻¹) ^ d * (algebraMap C K (p.coeff k) * x ^ k)
        = algebraMap C K (p.coeff k) * ((x⁻¹) ^ d * x ^ k) := by ring
      _ = algebraMap C K (p.coeff k) * (x⁻¹) ^ (d - k) := by
          congr 1
          have hd : d - k + k = d := Nat.sub_add_cancel hkd
          conv_lhs => rw [← hd, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
  rw [heq]
  exact R.sum_mem fun k _ => R.mul_mem (R.algebraMap_mem _) (R.pow_mem hxinv _)
end BasepointFreeCurveBound
section FiberDegreeBridge
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
  [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
def poleDivMobileCurve (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (S_fin : Finset L) (hne : S_fin.Nonempty) : CurveRR7000.Divisor F L :=
  Finsupp.onFinset (S_fin.biUnion fun m => (CurveRR7000.principalDiv F L m).support)
    (fun v => S_fin.sup' hne fun m => max 0 (-CurveRR7000.Place.ord F L v m))
    (fun v hv => by
      by_contra hnot
      apply hv
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro m hm
        have hm_not : v ∉ (CurveRR7000.principalDiv F L m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : CurveRR7000.principalDiv F L m v = 0 := Finsupp.notMem_support_iff.mp hm_not
        by_cases hm0 : m = 0
        · subst hm0
          have : CurveRR7000.Place.ord F L v 0 = 0 := by
            unfold CurveRR7000.Place.ord; simp
          rw [this, neg_zero, max_self]
        · rw [CurveRR7000.principalDiv_apply F L hm0] at h0
          rw [h0, neg_zero, max_self]
      · obtain ⟨m, hm⟩ := hne
        exact le_trans (le_max_left 0 _)
          (Finset.le_sup' (fun m => max 0 (-CurveRR7000.Place.ord F L v m)) hm))
lemma poleDivMobileCurve_apply (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (S_fin : Finset L) (hne : S_fin.Nonempty) (v : CurveRR7000.Place F L) :
    poleDivMobileCurve F L S_fin hne v =
      S_fin.sup' hne fun m => max 0 (-CurveRR7000.Place.ord F L v m) := rfl
end FiberDegreeBridge
end
end MobileSystem7000
end
end UnitLegacyPart063
