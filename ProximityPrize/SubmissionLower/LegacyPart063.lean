-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart057
import ProximityPrize.SubmissionLower.LegacyPart062

set_option Elab.async false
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
