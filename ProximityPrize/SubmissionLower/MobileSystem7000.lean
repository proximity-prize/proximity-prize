import Mathlib.FieldTheory.IsAlgClosed.Basic
import ProximityPrize.SubmissionLower.BranchContactCore7000
import ProximityPrize.SubmissionLower.TameJung7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Mobile Linear System Basepoint Resolution & Fiber Degree Bridge (`MobileSystem7000.lean`)

This module proves the mobile linear system basepoint-resolution inequality and fiber-degree bridge
used in Core Mode 0 (`Theorem 22.J`, Case 2 / large-different Hodge projection):

1. **Finite Subspace Avoidance (`exists_notMem_finset_subspaces_of_infinite`)**: over any infinite
   field `C`, a finite union of proper subspaces cannot cover a `C`-vector space.
2. **Mobile Linear Systems (`poleDivMobile`, `IsMobileSystem`, `isMobileSystem_self_inter_nonneg`)**:
   for any finite nonempty `S_fin ⊆ K \ {0}` with `1 ∈ S_fin`, the mobile pole divisor
   `D_S W = sup_{m ∈ S_fin} max 0 (-S.ordVal W m)` satisfies `0 ≤ D_S²` (and every blowup
   transform `Dm' = π^* Dm - b_Q E_Q` preserves `IsMobileSystem` and hence `0 ≤ Dm'²`).
3. **Constructive Basepoint Resolution (`resolve_basepoints_mobile_system`)**:
   blowing up basepoints of `(S_fin, Dm)` strictly decreases `Dm²` by `b_Q² ≥ 1` while dropping
   `∑ i ∈ I, Dm · C_i` by at most `b_Q ≤ b_Q²` across any pairwise-disjoint family of smooth
   rational lift graphs `C_i` (`i ∈ I`). On the resulting basepoint-free surface `S'`, if every
   `m ∈ S_fin` restricts on each `C_i` to a polynomial in `X` of degree `≤ lam`, then
   `Dm' · C_i' ≤ lam` for all `i ∈ I`, yielding `B_0 : ℕ` with `B_0 ≤ D_S²` and
   `∑ i ∈ I, D_S · C_i ≤ I.card * lam + B_0`.
4. **Fiber Degree Bridge (`poleDivMobile_inter_poleDivX`, `poleDivMobile_inter_poleDivZ`)**:
   connects `D_S · A` and `D_S · B` directly to the 1D curve pole divisor degrees on
   `FiberX C K` and `FiberZ C K`.
-/

namespace MobileSystem7000

open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 BranchContactCore7000
open LocalSurface2D7000 IsLocalRing
open scoped BigOperators Classical Polynomial

noncomputable section

section SubspaceAvoidance

/-- Over any infinite field `C`, a finite collection of proper `C`-subspaces of a `C`-vector space
`V` cannot cover `V`. -/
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

/-- Mobile pole divisor `D_S` of a finite nonempty set `S_fin ⊆ K` on a smooth projective surface `S`:
`D_S W = sup_{m ∈ S_fin} max 0 (-S.ordVal W m)`. -/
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

lemma poleDivMobile_nonneg (S : SmoothProjSurface C K) (S_fin : Finset K) (hne : S_fin.Nonempty) :
    0 ≤ poleDivMobile S S_fin hne := fun W => by
  have ⟨m, hm⟩ := hne
  change (0 : ℤ) ≤ S_fin.sup' hne fun m => max 0 (-S.ordVal W m)
  exact le_trans (le_max_left 0 _) (Finset.le_sup' (fun m => max 0 (-S.ordVal W m)) hm)

/-- A divisor `Dm` on `S` is a **mobile linear system** for `S_fin` (`1 ∈ S_fin`) if every
`m ∈ S_fin` is nonzero with `Dm + div(m) ≥ 0`, and at every prime divisor `W` some `m ∈ S_fin`
achieves `(Dm + div(m)) W = 0` (zero fixed component). -/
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

/-- Every mobile linear system `(S_fin, Dm)` on a smooth projective surface over an algebraically
closed field `C` has nonnegative self-intersection `0 ≤ Dm²`. -/
theorem isMobileSystem_self_inter_nonneg (S : SmoothProjSurface C K)
    {S_fin : Finset K} {Dm : S.Div} (hmob : IsMobileSystem S S_fin Dm) :
    0 ≤ inter S Dm Dm := by
  have hD_nn : 0 ≤ Dm := hmob.nonneg
  -- Map `ψ : (S_fin → C) →ₗ[C] K` sending `c ↦ ∑ m, c m • m`:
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
  -- For each `W : PrimeDiv`, choose `m_W ∈ S_fin` with `(Dm + div m_W) W = 0`:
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
  -- For each `W`, define `φ_W : (S_fin → C) →ₗ[C] ResidueField W.1` with proper kernel:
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
  -- Avoid `ker ψ` and all `ker (φ W)` for `W ∈ Dm.support` over infinite `C`:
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

/-- Multiplicity of an effective divisor `E` at a closed point `Q`:
`∑ W ∈ E.support, (E W).toNat * multAt Q.1 (localEq S Q W)`. -/
def divMultAt (S : SmoothProjSurface C K) (Q : S.toProjModel.ClosedPt) (E : S.Div) : ℕ :=
  ∑ W ∈ E.support, (E W).toNat * multAt Q.1 (localEq S Q W)

/-- The coefficient of `excDiv S Q` in `pullbackDiv (blowupPoint S Q) S E` equals `divMultAt S Q E`
for every effective divisor `E ≥ 0`. -/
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

/-- For an effective divisor `E ≥ 0`, `divMultAt S Q E = 0` iff no component of `E` passes through `Q`. -/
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

/-- A mobile linear system `(S_fin, Dm)` is **basepoint-free** if at every closed point `Q` on `S`,
some `m ∈ S_fin` has `divMultAt S Q (Dm + div m) = 0`. -/
def IsBasePtFree (S : SmoothProjSurface C K) (S_fin : Finset K) (Dm : S.Div) : Prop :=
  ∀ Q : S.toProjModel.ClosedPt, ∃ m ∈ S_fin, divMultAt S Q (Dm + S.principalDiv m) = 0

/-- At any strict transform `W' = strictTransform S' S hdom W` on a point blowup,
`pullbackDiv S' S E W' = E W`. -/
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

/-- One blowup step at a basepoint `Q` of a mobile linear system `(S_fin, Dm)`:
replaces `Dm` by `Dm' = π^* Dm - b_Q E_Q` (`b_Q ≥ 1`), preserves `IsMobileSystem`, drops `Dm²` by
`b_Q² ≥ 1`, and drops `∑ i ∈ I, Dm · C_i` by at most `b_Q` across any pairwise-disjoint family of
smooth curves `C_i`! -/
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
/-- On a point blowup `S' = blowupPoint S Q`, `NoBasePt S f` transfers to `NoBasePt S' f`
and `poleDivX S' = pullbackDiv S' S (poleDivX S)`. -/
lemma noBasePt_blowupPoint {S : SmoothProjSurface C K} {f : K}
    (hno : NoBasePt S f) (Q : S.toProjModel.ClosedPt) :
    NoBasePt (blowupPoint S Q) f := fun P' => by
  have hle := mapClosedPt_le (blowupPoint_dominates S Q) P'
  rcases hno (mapClosedPt (blowupPoint_dominates S Q) P') with hf | hfinv
  · exact Or.inl (hle hf)
  · exact Or.inr (hle hfinv)

omit [IsScalarTower C (K0Field C) K] in
/-- Pullback of `poleDivX S` under a point blowup equals `poleDivX (blowupPoint S Q)` whenever
`NoBasePt S (Xk C K)`! -/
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
    · -- `Xk ∈ Q.1`: no pole component passes through `Q`, and `Xk ∈ E.1`, so both sides are `0`!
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
    · -- `Xk⁻¹ ∈ Q.1`: `ordVal E (Xk⁻¹) = multAt Q.1 ⟨Xk⁻¹, hXinv⟩ = divMultAt S Q (poleDivX S)`!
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
      -- Factor `xinv` in `Q.1`: `xinv = u * ∏_{W : Q.onDiv W} localEq S Q W ^ (ordVal W xinv).toNat`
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
/-- `IsRatLiftGraph S z_i C_i` transfers to the strict transform `C_i'` on any point blowup `blowupPoint S Q`
whenever `NoBasePt S (Xk C K)`. -/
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

/-- Adding a multiple of `u` to `a` preserves `localInterLength R a u`. -/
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

/-- Power law for `localInterLength` in the left argument. -/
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
/-- Polynomial in `Xk` evaluates into `Q.1` whenever `Xk ∈ Q.1`. -/
lemma poly_aeval_mem_of_mem {R : Subalgebra C K} {x : K} (hx : x ∈ R) (p : C[X]) :
    Polynomial.aeval x p ∈ R := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact R.add_mem hf hg
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact R.mul_mem (R.algebraMap_mem c) (R.pow_mem hx n)

omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] in
/-- Reversed polynomial `(Xk⁻¹)^d * p(Xk)` lies in `Q.1` whenever `Xk⁻¹ ∈ Q.1` and `p.natDegree ≤ d`. -/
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

/-- **Basepoint-Free Polynomial Restriction Bound**:
On a smooth projective surface `S'` with `NoBasePt S' (Xk C K)`, if `(S_fin, Dm')` is a
basepoint-free mobile linear system and `C_i'` is a rational lift graph on which every `m ∈ S_fin`
lies in `C_i'.1` and restricts modulo `C_i'` to a polynomial in `X` of degree `≤ lam`, then
`inter S' Dm' (Finsupp.single C_i' 1) ≤ lam`! -/
theorem inter_mobile_ratLiftGraph_le_of_basePtFree {S' : SmoothProjSurface C K}
    (hnoX : NoBasePt S' (Xk C K))
    {S_fin : Finset K} {Dm' : S'.Div}
    (hmob : IsMobileSystem S' S_fin Dm')
    (hbpf : IsBasePtFree S' S_fin Dm')
    {z_i : C} {C_i' : S'.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S' z_i C_i')
    (lam : ℕ)
    (hpoly : ∀ m ∈ S_fin, ∃ (p : C[X]) (hmC : m ∈ C_i'.1) (hXC : Xk C K ∈ C_i'.1),
      p.natDegree ≤ lam ∧
      IsLocalRing.residue C_i'.1 ⟨m, hmC⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) p) :
    inter S' Dm' (Finsupp.single C_i' 1) ≤ (lam : ℤ) := by
  have hD_nn : 0 ≤ Dm' := hmob.nonneg
  -- Step 1: `Dm' C_i' = 0` (since some `m_* ∈ S_fin` has `Dm' C_i' + ordVal C_i' m_* = 0` and `m_* ∈ C_i'.1`)!
  have hDC_zero : Dm' C_i' = 0 := by
    obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := hmob.2.2 C_i'
    obtain ⟨_, hm₀_C, _, _, _⟩ := hpoly m₀ hm₀_mem
    have hm₀_ne0 : m₀ ≠ 0 := (hmob.2.1 m₀ hm₀_mem).1
    have hord_nn : 0 ≤ S'.ordVal C_i' m₀ :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hm₀_ne0).mpr hm₀_C
    rw [Finsupp.add_apply, S'.principalDiv_apply hm₀_ne0] at hm₀_eq
    have hnn := div_nonneg_apply hD_nn C_i'
    omega
  have hCi_not_supp : C_i' ∉ Dm'.support := Finsupp.notMem_support_iff.mpr hDC_zero
  -- Step 2: Expand `Dm' · C_i'` over closed points `Q ∈ pts` (`Q.onDiv C_i'` and `Q.onDiv W` for some `W ∈ Dm'.support`)!
  have hW_ne_C : ∀ W ∈ Dm'.support, W ≠ C_i' := fun W hW hEq => hCi_not_supp (hEq ▸ hW)
  let pts : Finset S'.toProjModel.ClosedPt :=
    Dm'.support.attach.biUnion fun W => (finite_common_closedPt S' (hW_ne_C W.1 W.2)).toFinset
  have hpts_onC : ∀ Q ∈ pts, Q.onDiv C_i' := fun Q hQ => by
    obtain ⟨W, _, hQW⟩ := Finset.mem_biUnion.mp hQ
    exact ((finite_common_closedPt S' (hW_ne_C W.1 W.2)).mem_toFinset.mp hQW).2
  let localCost : S'.toProjModel.ClosedPt → ℤ := fun Q =>
    ∑ W ∈ Dm'.support, Dm' W * (localInter S' Q W C_i' : ℤ)
  have hinter_eq : inter S' Dm' (Finsupp.single C_i' 1) = ∑ Q ∈ pts, localCost Q := by
    rw [inter_single_one_right, Finsupp.sum]
    have h1 : ∀ W ∈ Dm'.support,
        Dm' W * primeInter S' W C_i' = ∑ Q ∈ pts, Dm' W * (localInter S' Q W C_i' : ℤ) := fun W hW => by
      have hne := hW_ne_C W hW
      rw [primeInter_of_ne S' hne, ← Finset.mul_sum]
      congr 1
      have hsub : (finite_common_closedPt S' hne).toFinset ⊆ pts := fun Q hQ =>
        Finset.mem_biUnion.mpr ⟨⟨W, hW⟩, Finset.mem_attach _ _, hQ⟩
      rw [primeInterDistinct_eq_sum_of_subset S' hne pts (fun Q hQW hQC =>
        hsub ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  -- Step 3: For each `Q ∈ pts`, relate `localCost Q` to `localInterLength Q.1 m_Q⁻¹ (localEq S' Q C_i')`!
  have hcost_bound : ∀ Q ∈ pts,
      (Xk C K ∈ Q.1 → localCost Q = 0) ∧ (Xk C K ∉ Q.1 → localCost Q ≤ (lam : ℤ)) := fun Q hQ => by
    have hQC : Q.onDiv C_i' := hpts_onC Q hQ
    obtain ⟨mQ, hmQ_mem, hmQ_mult0⟩ := hbpf Q
    have hmQ_ne0 : mQ ≠ 0 := (hmob.2.1 mQ hmQ_mem).1
    have hmQ_zero : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → (Dm' + S'.principalDiv mQ) W = 0 :=
      (divMultAt_eq_zero_iff S' Q (hmob.2.1 mQ hmQ_mem).2).mp hmQ_mult0
    have hord_inv : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W mQ⁻¹ = Dm' W := fun W hQW => by
      have h0 := hmQ_zero W hQW
      rw [Finsupp.add_apply, S'.principalDiv_apply hmQ_ne0] at h0
      have hinv : S'.ordVal W mQ⁻¹ = -S'.ordVal W mQ := SurfaceAtlas7000.dvrOrd_inv W.1 mQ
      omega
    have hmQinv_in : mQ⁻¹ ∈ Q.1 := by
      obtain ⟨j, m, hm, hO⟩ := Q.2
      have : m.IsPrime := hm.isPrime
      have hAf : IsFractionRing (S'.toProjModel.affineChart j) K := S'.toProjModel.affineChart_isFractionRing j
      have hleA : S'.toProjModel.affineChart j ≤ Q.1 := hO.symm ▸ fun x hx => le_locSubalgebra _ m hx
      obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := S'.toProjModel.affineChart j) mQ⁻¹
      rw [← hrs]
      by_cases hr0 : r.1 = 0
      · change r.1 / s.1 ∈ Q.1; rw [hr0, zero_div]; exact Q.1.zero_mem
      · have hs0 : s.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
        have hsn : (⟨s.1, hleA s.2⟩ : Q.1) ≠ 0 := fun h0 => hs0 (congr_arg Subtype.val h0)
        refine div_mem_closedPt_of_ordVal_le S' Q (x := ⟨r.1, hleA r.2⟩) (y := ⟨s.1, hleA s.2⟩) hsn ?_
        intro W hQW
        have hnn : 0 ≤ S'.ordVal W mQ⁻¹ := by rw [hord_inv W hQW]; exact div_nonneg_apply hD_nn W
        rw [← hrs] at hnn
        change 0 ≤ S'.ordVal W (r.1 / s.1) at hnn
        unfold SmoothProjSurface.ordVal at hnn ⊢
        rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul W.1 hr0 (inv_ne_zero hs0),
          SurfaceAtlas7000.dvrOrd_inv W.1 s.1] at hnn
        dsimp only; omega
    let minv : Q.1 := ⟨mQ⁻¹, hmQinv_in⟩
    have hminv0 : minv ≠ 0 := fun h => inv_ne_zero hmQ_ne0 (congr_arg Subtype.val h)
    have hminv_ordC : S'.ordVal C_i' minv.1 = 0 := by rw [hord_inv C_i' hQC, hDC_zero]
    have hT : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W minv.1 ≠ 0 → W ∈ Dm'.support :=
      fun W hQW hne0 => Finsupp.mem_support_iff.mpr (by rw [← hord_inv W hQW]; exact hne0)
    have hlen_eq : (localInterLength Q.1 minv (localEq S' Q C_i') : ℤ) = localCost Q := by
      rw [localInterLength_eq_sum_ordVal S' Q C_i' hQC hminv0 hminv_ordC Dm'.support hT]
      refine Finset.sum_congr rfl fun W hW => ?_
      by_cases hQW : Q.onDiv W
      · rw [hord_inv W hQW]
      · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
    obtain ⟨p, hmQ_C, hXC, hp_deg, hp_res⟩ := hpoly mQ hmQ_mem
    have hres_mQ_ne0 : IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ ≠ 0 := fun h0 => by
      have hpos : 0 < S'.ordVal C_i' mQ :=
        (SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hmQ_ne0).mpr ⟨hmQ_C, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
      have hinv := hord_inv C_i' hQC
      have hinv2 : S'.ordVal C_i' mQ⁻¹ = -S'.ordVal C_i' mQ :=
        SurfaceAtlas7000.dvrOrd_inv C_i'.1 mQ
      omega
    have hres_aeval : ∀ q : C[X],
        IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) q, poly_aeval_mem_of_mem hXC q⟩ =
          Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add f g hf hg =>
        have h1 : (⟨Polynomial.aeval (Xk C K) (f + g), poly_aeval_mem_of_mem hXC (f + g)⟩ : C_i'.1) =
            ⟨Polynomial.aeval (Xk C K) f, poly_aeval_mem_of_mem hXC f⟩ +
            ⟨Polynomial.aeval (Xk C K) g, poly_aeval_mem_of_mem hXC g⟩ := Subtype.ext (map_add _ f g)
        rw [h1, map_add, map_add, hf, hg]
      | monomial n c =>
        have h1 : (⟨Polynomial.aeval (Xk C K) (Polynomial.monomial n c),
              poly_aeval_mem_of_mem hXC _⟩ : C_i'.1) =
            algebraMap C C_i'.1 c * ⟨Xk C K, hXC⟩ ^ n := Subtype.ext (by
              change Polynomial.aeval (Xk C K) (Polynomial.monomial n c) =
                algebraMap C K c * (Xk C K) ^ n
              rw [Polynomial.aeval_monomial])
        rw [h1, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
    have hres_p_eq : IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) p, poly_aeval_mem_of_mem hXC p⟩ =
        IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ := by
      rw [hres_aeval p, ← hp_res]
    constructor
    · -- Case A: `Xk ∈ Q.1` -> `minv` is a unit in `Q.1`, so `localCost Q = 0`!
      intro hXQ
      let pQ : Q.1 := ⟨Polynomial.aeval (Xk C K) p, poly_aeval_mem_of_mem hXQ p⟩
      let q : Q.1 := minv * pQ
      have hq_res : IsLocalRing.residue C_i'.1 ⟨q.1, hQC q.2⟩ = 1 := by
        have hmul_eq : (⟨q.1, hQC q.2⟩ : C_i'.1) * ⟨mQ, hmQ_C⟩ =
            ⟨Polynomial.aeval (Xk C K) p, poly_aeval_mem_of_mem hXC p⟩ :=
          Subtype.ext (by
            change (mQ⁻¹ * Polynomial.aeval (Xk C K) p) * mQ = Polynomial.aeval (Xk C K) p
            rw [mul_right_comm, inv_mul_cancel₀ hmQ_ne0, one_mul])
        have hmul_res := congr_arg (IsLocalRing.residue C_i'.1) hmul_eq
        rw [map_mul, hres_p_eq] at hmul_res
        exact mul_right_cancel₀ hres_mQ_ne0 (hmul_res.trans (one_mul _).symm)
      have hq_sub1_m : q - 1 ∈ maximalIdeal Q.1 := by
        have hmem_comap : q - 1 ∈ Ideal.comap (Subalgebra.inclusion hQC).toRingHom (maximalIdeal C_i'.1) := by
          rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
          have h1 : (Subalgebra.inclusion hQC).toRingHom (q - 1) = ⟨q.1, hQC q.2⟩ - 1 := Subtype.ext rfl
          rw [h1, map_sub, map_one]
          change IsLocalRing.residue C_i'.1 ⟨q.1, hQC q.2⟩ - 1 = 0
          rw [hq_res, sub_self]
        exact IsLocalRing.le_maximalIdeal (primeDiv_comap_height_one S' Q C_i' hQC).1.ne_top hmem_comap
      have hq_not_m : q ∉ maximalIdeal Q.1 := fun hqm => by
        have h1m : (1 : Q.1) ∈ maximalIdeal Q.1 := by
          have heq : (1 : Q.1) = q - (q - 1) := by ring
          rw [heq]; exact (maximalIdeal Q.1).sub_mem hqm hq_sub1_m
        exact (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hq_u : IsUnit q := by
        by_contra hnu; exact hq_not_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      have hminv_u : IsUnit minv := isUnit_of_mul_isUnit_left hq_u
      have htop : Ideal.span ({minv, localEq S' Q C_i'} : Set Q.1) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hminv_u
      have hlen0 : localInterLength Q.1 minv (localEq S' Q C_i') = 0 := by
        unfold localInterLength; rw [htop]
        have : Subsingleton (Q.1 ⧸ (⊤ : Ideal Q.1)) := Ideal.Quotient.subsingleton_iff.mpr rfl
        rw [Module.length_eq_zero_iff.mpr inferInstance]; rfl
      rw [← hlen_eq, hlen0, Nat.cast_zero]
    · -- Case B: `Xk ∉ Q.1` -> `Xk⁻¹` is a regular parameter complementary to `localEq S' Q C_i'`!
      intro hXnotQ
      obtain ⟨x, hx_form, hmax⟩ := ratLiftGraph_local_x_param hnoX hG Q hQC
      have hx_inv : x.1 = (Xk C K)⁻¹ := by
        rcases hx_form with ⟨x₀, hx₀⟩ | hinv
        · exfalso; apply hXnotQ
          have h1 : Xk C K = x.1 + algebraMap C K x₀ := by rw [hx₀]; ring
          rw [h1]; exact Q.1.add_mem x.2 (Q.1.algebraMap_mem x₀)
        · exact hinv
      have hx0 : x ≠ 0 := fun h => inv_ne_zero Xk_ne_zero (hx_inv ▸ congr_arg Subtype.val h)
      have hx_ordC : S'.ordVal C_i' x.1 = 0 := by
        have h1 : S'.ordVal C_i' (Xk C K) = 0 := by
          have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
            rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
              poleDiv_X0_eq S', hG.2]; omega
          push Not at hnv
          have h0 := hnv.2 0; rw [map_zero, sub_zero] at h0; omega
        unfold SmoothProjSurface.ordVal at h1 ⊢
        rw [hx_inv, SurfaceAtlas7000.dvrOrd_inv C_i'.1 (Xk C K), h1, neg_zero]
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := hx_inv ▸ x.2
      let d := p.natDegree
      let revQ : Q.1 := ⟨(Xk C K)⁻¹ ^ d * Polynomial.aeval (Xk C K) p,
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvQ p d le_rfl⟩
      have hrev_res : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ =
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d * IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ := by
        have heq : (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) =
            ⟨x.1, hQC x.2⟩ ^ d * ⟨Polynomial.aeval (Xk C K) p, poly_aeval_mem_of_mem hXC p⟩ :=
          Subtype.ext (by change (Xk C K)⁻¹ ^ d * Polynomial.aeval (Xk C K) p =
            x.1 ^ d * Polynomial.aeval (Xk C K) p; rw [hx_inv])
        rw [heq, map_mul, map_pow, hres_p_eq]
      have hrev_ordC : S'.ordVal C_i' revQ.1 = 0 := by
        have hx_res_ne0 : IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ≠ 0 := fun h0 => by
          have hpos : 0 < S'.ordVal C_i' x.1 :=
            (SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 (fun h => hx0 (Subtype.ext h))).mpr
              ⟨hQC x.2, Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
          omega
        have hne0 : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ ≠ 0 := by
          rw [hrev_res]; exact mul_ne_zero (pow_ne_zero d hx_res_ne0) hres_mQ_ne0
        have hrev_ne0 : revQ.1 ≠ 0 := fun h0 => hne0 (by
          rw [show (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) = 0 from Subtype.ext h0, map_zero])
        have hnn : 0 ≤ S'.ordVal C_i' revQ.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hrev_ne0).mpr (hQC revQ.2)
        by_contra hord; have hpos : 0 < S'.ordVal C_i' revQ.1 := by omega
        exact hne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hrev_ne0).mp hpos).2)
      have hrev0 : revQ ≠ 0 := fun h => by
        have h0 : revQ.1 = 0 := congr_arg Subtype.val h
        have hres0 : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ = 0 := by
          rw [show (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) = 0 from Subtype.ext h0, map_zero]
        rw [hrev_res] at hres0
        have hx_res_ne0 : IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ≠ 0 := fun hx0' => by
          have hpos : 0 < S'.ordVal C_i' x.1 :=
            (SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 (fun h' => hx0 (Subtype.ext h'))).mpr
              ⟨hQC x.2, Ideal.Quotient.eq_zero_iff_mem.mp hx0'⟩
          omega
        exact mul_ne_zero (pow_ne_zero d hx_res_ne0) hres_mQ_ne0 hres0
      -- `minv * revQ - x ^ d ∈ Ideal.span {localEq S' Q C_i'}`!
      have hdiff_in : minv * revQ - x ^ d ∈ Ideal.span ({localEq S' Q C_i'} : Set Q.1) := by
        rw [← localEq_span_of_onDiv S' Q C_i' hQC, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        have hres_mul : IsLocalRing.residue C_i'.1 ⟨(minv * revQ).1, hQC (minv * revQ).2⟩ =
            IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d := by
          have heq : (⟨(minv * revQ).1, hQC (minv * revQ).2⟩ : C_i'.1) * ⟨mQ, hmQ_C⟩ =
              ⟨revQ.1, hQC revQ.2⟩ := Subtype.ext (by
            change (mQ⁻¹ * revQ.1) * mQ = revQ.1
            rw [mul_right_comm, inv_mul_cancel₀ hmQ_ne0, one_mul])
          have hr := congr_arg (IsLocalRing.residue C_i'.1) heq
          rw [map_mul, hrev_res] at hr
          exact mul_right_cancel₀ hres_mQ_ne0 hr
        have h1 : (Subalgebra.inclusion hQC).toRingHom (minv * revQ - x ^ d) =
            ⟨(minv * revQ).1, hQC (minv * revQ).2⟩ - ⟨x.1, hQC x.2⟩ ^ d := Subtype.ext (by
              change (minv * revQ - x ^ d).1 = (minv * revQ).1 - x.1 ^ d
              simp)
        rw [h1, map_sub, map_pow]
        change IsLocalRing.residue C_i'.1 ⟨(minv * revQ).1, hQC (minv * revQ).2⟩ -
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d = 0
        rw [hres_mul, sub_self]
      have hcop_minv := coprime_localEq_of_ordVal_zero S' C_i' hQC hminv0 hminv_ordC
      have hcop_rev := coprime_localEq_of_ordVal_zero S' C_i' hQC hrev0 hrev_ordC
      have hcop_x := coprime_localEq_of_ordVal_zero S' C_i' hQC hx0 hx_ordC
      have hlen_x : localInterLength Q.1 x (localEq S' Q C_i') = 1 := by
        rw [localInterLength_comm]; exact localInterLength_params hmax
      have hle_d : localInterLength Q.1 minv (localEq S' Q C_i') ≤ d := by
        calc localInterLength Q.1 minv (localEq S' Q C_i')
            ≤ localInterLength Q.1 minv (localEq S' Q C_i') +
                localInterLength Q.1 revQ (localEq S' Q C_i') := Nat.le_add_right _ _
          _ = localInterLength Q.1 (minv * revQ) (localEq S' Q C_i') :=
                (localInterLength_mul_left hminv0 hrev0 (localEq_ne_zero S' Q C_i') hcop_minv hcop_rev).symm
          _ = localInterLength Q.1 (x ^ d) (localEq S' Q C_i') := localInterLength_congr_mod hdiff_in
          _ = d * localInterLength Q.1 x (localEq S' Q C_i') :=
                localInterLength_pow_left hx0 (localEq_ne_zero S' Q C_i') hcop_x d
          _ = d := by rw [hlen_x, mul_one]
      rw [← hlen_eq]
      exact_mod_cast le_trans hle_d hp_deg
  -- Step 4: At most ONE point `Q ∈ pts` satisfies `Xk ∉ Q.1` (since `A' · C_i' = 1`)!
  let infPts : Finset S'.toProjModel.ClosedPt := pts.filter fun Q => Xk C K ∉ Q.1
  have hinf_card_le : infPts.card ≤ 1 := by
    -- Every `Q ∈ infPts` contributes `≥ 1` to `A' · C_i' = 1`:
    have hA_ge : ∀ Q ∈ infPts, (1 : ℤ) ≤ ∑ W ∈ (poleDivX S').support,
        poleDivX S' W * (localInter S' Q W C_i' : ℤ) := fun Q hQ => by
      have hQ_pts : Q ∈ pts := (Finset.mem_filter.mp hQ).1
      have hQC : Q.onDiv C_i' := hpts_onC Q hQ_pts
      have hXnotQ : Xk C K ∉ Q.1 := (Finset.mem_filter.mp hQ).2
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := (hnoX Q).resolve_left hXnotQ
      let xinv : Q.1 := ⟨(Xk C K)⁻¹, hXinvQ⟩
      have hxinv0 : xinv ≠ 0 := fun h => inv_ne_zero Xk_ne_zero (congr_arg Subtype.val h)
      have hxinv_m : xinv ∈ maximalIdeal Q.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt hnot
        rw [show xinv.1⁻¹ = Xk C K from inv_inv _] at h
        exact hXnotQ h
      have hxinv_ordC : S'.ordVal C_i' xinv.1 = 0 := by
        have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
          rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
            poleDiv_X0_eq S', hG.2]; omega
        push Not at hnv
        have h0 := hnv.2 0; rw [map_zero, sub_zero] at h0
        have hordX : S'.ordVal C_i' (Xk C K) = 0 := by omega
        rw [show S'.ordVal C_i' xinv.1 = -S'.ordVal C_i' (Xk C K) from
          SurfaceAtlas7000.dvrOrd_inv C_i'.1 (Xk C K), hordX, neg_zero]
      have hT : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W xinv.1 ≠ 0 →
          W ∈ (poleDivX S').support := fun W hQW hne0 => by
        have hnn : 0 ≤ S'.ordVal W xinv.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinvQ)
        have hord : S'.ordVal W xinv.1 = -S'.ordVal W (Xk C K) :=
          SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
        dsimp only [Xk] at hord
        exact Finsupp.mem_support_iff.mpr (by rw [poleDivX_apply]; omega)
      have hlen_sum := localInterLength_eq_sum_ordVal S' Q C_i' hQC hxinv0 hxinv_ordC (poleDivX S').support hT
      have hsum_eq : ∑ W ∈ (poleDivX S').support, S'.ordVal W xinv.1 * (localInter S' Q W C_i' : ℤ) =
          ∑ W ∈ (poleDivX S').support, poleDivX S' W * (localInter S' Q W C_i' : ℤ) := by
        refine Finset.sum_congr rfl fun W hW => ?_
        by_cases hQW : Q.onDiv W
        · have hnn : 0 ≤ S'.ordVal W xinv.1 :=
            (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinvQ)
          have hord : S'.ordVal W xinv.1 = -S'.ordVal W (Xk C K) :=
            SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
          dsimp only [Xk] at hord
          rw [poleDivX_apply, ← hord, max_eq_right hnn]
        · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
      rw [← hsum_eq, ← hlen_sum]
      have hcop := coprime_localEq_of_ordVal_zero S' C_i' hQC hxinv0 hxinv_ordC
      have hI_le : Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1) ≤ maximalIdeal Q.1 := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hxinv_m, IsLocalRing.le_maximalIdeal
          (localEq_span_of_onDiv S' Q C_i' hQC ▸ (primeDiv_comap_height_one S' Q C_i' hQC).1).ne_top
          (Ideal.subset_span rfl)⟩
      have hne_top : Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1) ≠ ⊤ := fun htop =>
        (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne := LocalSurface2D7000.length_quotient_span_pair_ne_top hxinv0 hcop
      have hne0 : Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1)) ≠ 0 :=
        ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
      have htoNat : (Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1))).toNat ≠ 0 :=
        fun h0 => hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
      unfold localInterLength; omega
    have hAC_not_supp : C_i' ∉ (poleDivX S').support := by
      have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
        rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
          poleDiv_X0_eq S', hG.2]; omega
      push Not at hnv
      have h0 := hnv.2 0; rw [map_zero, sub_zero] at h0
      dsimp only [Xk] at hnv h0
      rw [Finsupp.notMem_support_iff, poleDivX_apply]; omega
    have hsum_le_1 : (infPts.card : ℤ) ≤ inter S' (poleDivX S') (Finsupp.single C_i' 1) := by
      calc (infPts.card : ℤ) = ∑ _ ∈ infPts, (1 : ℤ) := by simp
        _ ≤ ∑ Q ∈ infPts, ∑ W ∈ (poleDivX S').support,
              poleDivX S' W * (localInter S' Q W C_i' : ℤ) := Finset.sum_le_sum hA_ge
        _ = ∑ W ∈ (poleDivX S').support, poleDivX S' W *
              ∑ Q ∈ infPts, (localInter S' Q W C_i' : ℤ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ W ∈ (poleDivX S').support, poleDivX S' W * primeInter S' W C_i' := by
            refine Finset.sum_le_sum fun W hW => ?_
            have hW_nn : 0 ≤ poleDivX S' W := by rw [poleDivX_apply]; exact le_max_left 0 _
            have hne : W ≠ C_i' := fun hEq => hAC_not_supp (hEq ▸ hW)
            rw [primeInter_of_ne S' hne]
            refine mul_le_mul_of_nonneg_left ?_ hW_nn
            let comm := (finite_common_closedPt S' hne).toFinset
            rw [primeInterDistinct_eq_sum_of_subset S' hne (infPts ∪ comm)
              (fun Q hQW hQC => Finset.mem_union_right _
                ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun _ _ _ => Nat.cast_nonneg _)
        _ = inter S' (poleDivX S') (Finsupp.single C_i' 1) := by
            rw [inter_single_one_right, Finsupp.sum]
    rw [hG.2] at hsum_le_1; omega
  -- Step 5: Combine Steps 2, 3, 4!
  rw [hinter_eq]
  have hsplit : ∑ Q ∈ pts, localCost Q = ∑ Q ∈ infPts, localCost Q := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun Q hQ hnot => ?_
    have hXQ : Xk C K ∈ Q.1 := by
      by_contra hnotX; exact hnot (Finset.mem_filter.mpr ⟨hQ, hnotX⟩)
    exact (hcost_bound Q hQ).1 hXQ
  rw [hsplit]
  calc ∑ Q ∈ infPts, localCost Q
      ≤ ∑ _ ∈ infPts, (lam : ℤ) :=
        Finset.sum_le_sum fun Q hQ => (hcost_bound Q (Finset.mem_filter.mp hQ).1).2
          (Finset.mem_filter.mp hQ).2
    _ = (infPts.card : ℤ) * (lam : ℤ) := by simp
    _ ≤ 1 * (lam : ℤ) := mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg lam)
    _ = (lam : ℤ) := one_mul _

/-- **Constructive Mobile Basepoint Resolution & Shift-Graph Degree Bound**:
Given a smooth projective surface `S` (`NoBasePt S (Xk C K)` and `NoBasePt S (zk C K)`), a finite
set `S_fin ⊆ K` (`1 ∈ S_fin`, `∀ m ∈ S_fin, m ≠ 0`), and a finite family of distinct rational lift
graphs `(z i, C_i i)` (`i ∈ I`) on which every `m ∈ S_fin` lies in `(C_i i).1` and restricts to a
polynomial in `X` of degree `≤ lam`, there exists `B_0 : ℕ` such that:
1. `(B_0 : ℤ) ≤ inter S (poleDivMobile S S_fin ⟨1, h1⟩) (poleDivMobile S S_fin ⟨1, h1⟩)`, and
2. `∑ i ∈ I, inter S (poleDivMobile S S_fin ⟨1, h1⟩) (Finsupp.single (C_i i) 1) ≤ (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ)`. -/
theorem resolve_basepoints_mobile_system {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (S_fin : Finset K) (h1 : (1 : K) ∈ S_fin) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (lam : ℕ)
    (hpoly : ∀ i ∈ I, ∀ m ∈ S_fin, ∃ (p : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
      p.natDegree ≤ lam ∧
      IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
        Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) p) :
    let D_S := poleDivMobile S S_fin ⟨1, h1⟩
    ∃ B_0 : ℕ, (B_0 : ℤ) ≤ inter S D_S D_S ∧
      ∑ i ∈ I, inter S D_S (Finsupp.single (C_i i) 1) ≤ (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ) := by
  dsimp only
  -- Strong induction on `n = (inter S Dm Dm).toNat` for ANY mobile system `(S, Dm)`!
  have hind : ∀ (n : ℕ) (S_cur : SmoothProjSurface C K) (Dm : S_cur.Div)
      (C_cur : ι → S_cur.toProjModel.PrimeDiv),
      NoBasePt S_cur (Xk C K) →
      NoBasePt S_cur (zk C K) →
      IsMobileSystem S_cur S_fin Dm →
      (inter S_cur Dm Dm).toNat ≤ n →
      (∀ i ∈ I, IsRatLiftGraph S_cur (z i) (C_cur i)) →
      (∀ i ∈ I, ∀ m ∈ S_fin, ∃ (p : C[X]) (hmC : m ∈ (C_cur i).1) (hXC : Xk C K ∈ (C_cur i).1),
        p.natDegree ≤ lam ∧
        IsLocalRing.residue (C_cur i).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_cur i).1 ⟨Xk C K, hXC⟩) p) →
      ∃ B_0 : ℕ, (B_0 : ℤ) ≤ inter S_cur Dm Dm ∧
        ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1) ≤
          (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S_cur Dm C_cur hnoX_c hnoZ_c hmob_c hle_n hG_c hpoly_c
      have hself_nn : 0 ≤ inter S_cur Dm Dm := isMobileSystem_self_inter_nonneg S_cur hmob_c
      by_cases hbpf : IsBasePtFree S_cur S_fin Dm
      · refine ⟨0, by simpa using hself_nn, ?_⟩
        rw [Nat.cast_zero, add_zero]
        calc ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1)
            ≤ ∑ _ ∈ I, (lam : ℤ) := Finset.sum_le_sum fun i hi =>
              inter_mobile_ratLiftGraph_le_of_basePtFree hnoX_c hmob_c hbpf (hG_c i hi) lam (hpoly_c i hi)
          _ = (I.card : ℤ) * (lam : ℤ) := by simp
      · unfold IsBasePtFree at hbpf; push Not at hbpf
        obtain ⟨Q, hQ⟩ := hbpf
        have hbase : ∀ m ∈ S_fin, 1 ≤ divMultAt S_cur Q (Dm + S_cur.principalDiv m) := fun m hm => by
          have := hQ m hm; omega
        obtain ⟨hbQ_ge1, hmob', hself', hcurve⟩ := mobile_blowup_step S_cur S_fin Dm hmob_c Q hbase
        let S' := blowupPoint S_cur Q
        let hdom := blowupPoint_dominates S_cur Q
        let bQ : ℕ := S_fin.inf' ⟨1, hmob_c.1⟩ fun m => divMultAt S_cur Q (Dm + S_cur.principalDiv m)
        let Dm' : S'.Div := pullbackDiv S' S_cur Dm - (bQ : ℤ) • Finsupp.single (excDiv S_cur Q) 1
        let C_next : ι → S'.toProjModel.PrimeDiv := fun i => strictTransform S' S_cur hdom (C_cur i)
        have hself'_nn : 0 ≤ inter S' Dm' Dm' := isMobileSystem_self_inter_nonneg S' hmob'
        have hbQ_sq_ge : (1 : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
        have hlt_n : (inter S' Dm' Dm').toNat < n := by
          have hlt_z : inter S' Dm' Dm' < inter S_cur Dm Dm := by linarith
          omega
        have hnoX' : NoBasePt S' (Xk C K) := noBasePt_blowupPoint hnoX_c Q
        have hnoZ' : NoBasePt S' (zk C K) := noBasePt_blowupPoint hnoZ_c Q
        have hG' : ∀ i ∈ I, IsRatLiftGraph S' (z i) (C_next i) := fun i hi =>
          isRatLiftGraph_strictTransform_blowupPoint hnoX_c Q (hG_c i hi)
        have hpoly' : ∀ i ∈ I, ∀ m ∈ S_fin,
            ∃ (p : C[X]) (hmC : m ∈ (C_next i).1) (hXC : Xk C K ∈ (C_next i).1),
              p.natDegree ≤ lam ∧
              IsLocalRing.residue (C_next i).1 ⟨m, hmC⟩ =
                Polynomial.aeval (IsLocalRing.residue (C_next i).1 ⟨Xk C K, hXC⟩) p := fun i hi m hm => by
          obtain ⟨p, hmC, hXC, hdeg, hres⟩ := hpoly_c i hi m hm
          have hval : (C_next i).1 = (C_cur i).1 := strictTransform_val S' S_cur hdom (C_cur i)
          have htrans : ∀ (R₁ R₂ : Subalgebra C K) (hR : R₁ = R₂)
              [IsLocalRing R₁] [IsLocalRing R₂]
              (hm₂ : m ∈ R₂) (hX₂ : Xk C K ∈ R₂),
              IsLocalRing.residue R₂ ⟨m, hm₂⟩ =
                Polynomial.aeval (IsLocalRing.residue R₂ ⟨Xk C K, hX₂⟩) p →
              ∃ (hm₁ : m ∈ R₁) (hX₁ : Xk C K ∈ R₁),
                IsLocalRing.residue R₁ ⟨m, hm₁⟩ =
                  Polynomial.aeval (IsLocalRing.residue R₁ ⟨Xk C K, hX₁⟩) p := by
            rintro R₁ R₂ rfl _ _ hm₂ hX₂ hres₂
            exact ⟨hm₂, hX₂, hres₂⟩
          obtain ⟨hmC', hXC', hres'⟩ := htrans (C_next i).1 (C_cur i).1 hval hmC hXC hres
          exact ⟨p, hmC', hXC', hdeg, hres'⟩
        obtain ⟨B', hB'_le, hsum'⟩ := ih (inter S' Dm' Dm').toNat hlt_n S' Dm' C_next
          hnoX' hnoZ' hmob' le_rfl hG' hpoly'
        -- Across `i ∈ I`, at most ONE `C_cur i` passes through `Q`, and each `C_cur i` is smooth (`multAt ≤ 1`)!
        have hmult_le_one : ∀ i ∈ I, multAt Q.1 (localEq S_cur Q (C_cur i)) ≤ 1 := fun i hi => by
          by_cases hQC : Q.onDiv (C_cur i)
          · have hsm := ratLiftGraph_isSmoothCurve hnoX_c (hG_c i hi) Q hQC
            omega
          · rw [localEq_of_not_onDiv S_cur Q (C_cur i) hQC,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one]; omega
        have hsum_mult_le : ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) ≤ 1 := by
          let onQ := I.filter fun i => Q.onDiv (C_cur i)
          have hcard : onQ.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
            by_contra hne
            have hzi_ne : z i ≠ z j := fun h => hne (hz_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)
            exact (ratLiftGraph_disjoint hnoZ_c hzi_ne (hG_c i (Finset.mem_filter.mp hi).1)
              (hG_c j (Finset.mem_filter.mp hj).1)).2.1 Q
              ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
          have hfilt : ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) =
              ∑ i ∈ onQ, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
            have hnotQ : ¬ Q.onDiv (C_cur i) := fun hQ' => hnot (Finset.mem_filter.mpr ⟨hi, hQ'⟩)
            rw [localEq_of_not_onDiv S_cur Q (C_cur i) hnotQ,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one, Nat.cast_zero]
          rw [hfilt]
          calc ∑ i ∈ onQ, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ)
              ≤ ∑ _ ∈ onQ, (1 : ℤ) := Finset.sum_le_sum fun i hi => by
                exact_mod_cast hmult_le_one i (Finset.mem_filter.mp hi).1
            _ = (onQ.card : ℤ) := by simp
            _ ≤ 1 := by omega
        -- Set `B_0 := B' + bQ ^ 2`: `B_0 ≤ Dm'² + bQ² = Dm²` and `∑ Dm · C_i ≤ ∑ Dm' · C_next + bQ ≤ ... + B_0`!
        refine ⟨B' + bQ ^ 2, ?_, ?_⟩
        · push_cast; linarith
        · have hsum_step : ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1) =
              ∑ i ∈ I, inter S' Dm' (Finsupp.single (C_next i) 1) +
              (bQ : ℤ) * ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => hcurve (C_cur i)
          have hbQ_le_sq : (bQ : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
          have hmul_le : (bQ : ℤ) * ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) ≤ (bQ : ℤ) := by
            nlinarith
          push_cast; linarith
  let D_S := poleDivMobile S S_fin ⟨1, h1⟩
  exact hind (inter S D_S D_S).toNat S D_S C_i hnoX hnoZ
    (poleDivMobile_isMobile S S_fin h1 h0) le_rfl hG hpoly

end BasepointFreeCurveBound

section FiberDegreeBridge

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
  [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-- Mobile pole divisor of a finite nonempty set `S_fin ⊆ L` on a 1D algebraic function field `L / F`. -/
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

/-- **Exact `X`-Fiber Mobile Degree (`D_S · A = deg_{FiberX}(poleDivMobileCurve S_fin)`)**! -/
theorem poleDivMobile_inter_poleDivX (S : SmoothProjSurface C K)
    (hnoX : NoBasePt S (Xk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) :
    inter S (poleDivMobile S S_fin hne) (poleDivX S) =
      CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K)
        (poleDivMobileCurve (RatFunc C) (FiberX C K)
          (S_fin.image (toFX C K)) (hne.image (toFX C K))) := by
  refine TameJung7000.inter_div_poleDivX_eq_curve_deg S hnoX _ _ fun D hD => ?_
  rw [poleDivMobile_apply, poleDivMobileCurve_apply, Finset.sup'_image]
  refine Finset.sup'_congr hne rfl fun m _ => ?_
  rw [Function.comp_apply, horizPrimeDivEquivPlace_ord S hnoX ⟨D, hD⟩ m]

/-- **Exact `z`-Fiber Mobile Degree (`D_S · B = deg_{FiberZ}(poleDivMobileCurve S_fin)`)** via `SwapK`! -/
theorem poleDivMobile_inter_poleDivZ (S : SmoothProjSurface C K)
    (hnoZ : NoBasePt S (zk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) :
    let S_fin_sw : Finset (SwapK C K) := S_fin
    inter S (poleDivMobile S S_fin hne) (poleDivZ S) =
      CurveRR7000.Divisor.deg (RatFunc C) (FiberZ C K)
        (poleDivMobileCurve (RatFunc C) (FiberZ C K)
          (S_fin_sw.image (toFX C (SwapK C K))) (hne.image (toFX C (SwapK C K)))) := by
  dsimp only
  have hnoX_sw : NoBasePt (SwapK.toSwap S) (Xk C (SwapK C K)) := fun P => by
    change algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C) ∈ P.1 ∨
      (algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C))⁻¹ ∈ P.1
    rw [SwapK.algebraMap_X0 C K]
    exact hnoZ P
  have h := poleDivMobile_inter_poleDivX (C := C) (K := SwapK C K) (SwapK.toSwap S) hnoX_sw S_fin hne
  have hpx : poleDivX (SwapK.toSwap S) = poleDivZ S := SwapK.poleDivX_eq C K S
  rw [hpx] at h
  exact h

end FiberDegreeBridge

end

end MobileSystem7000
