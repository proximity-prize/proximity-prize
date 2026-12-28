import ProximityPrize.SubmissionLower.LegacyPart050
import Mathlib.RingTheory.Artinian.Module
import ProximityPrize.SubmissionLower.LegacyPart040

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart051
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace SurfaceAsympRR7000
noncomputable section
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceAtlas7000.ProjModel
open SurfaceBlowup7000 SurfaceInter7000 ProjNoetherP27000 P2CechCore7000 P2CechSerre7000
open scoped Classical
section CechHelpers
universe u v₁ v₂
variable {C : Type*} [Field C]
private def cokerRes {R S : Type*} [CommRing R] [CommRing S]
    {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module C M₁] [Module C M₂] [Module C N₁] [Module C N₂]
    [Module R M₁] [Module R M₂] [Module S N₁] [Module S N₂]
    [Algebra C R] [Algebra C S]
    [IsScalarTower C R M₁] [IsScalarTower C R M₂] [IsScalarTower C S N₁] [IsScalarTower C S N₂]
    (r₁ : M₁ →ₗ[C] N₁) (r₂ : M₂ →ₗ[C] N₂)
    (fM : M₁ →ₗ[R] M₂) (fN : N₁ →ₗ[S] N₂)
    (hcomm : ∀ x, fN (r₁ x) = r₂ (fM x)) :
    (M₂ ⧸ LinearMap.range fM) →ₗ[C] (N₂ ⧸ LinearMap.range fN) :=
  Submodule.liftQ ((LinearMap.range fM).restrictScalars C)
    (((LinearMap.range fN).mkQ.restrictScalars C).comp r₂) (by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      change Submodule.Quotient.mk (p := LinearMap.range fN) (r₂ (fM x)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨r₁ x, hcomm x⟩)
private lemma cokerRes_mk {R S : Type*} [CommRing R] [CommRing S]
    {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module C M₁] [Module C M₂] [Module C N₁] [Module C N₂]
    [Module R M₁] [Module R M₂] [Module S N₁] [Module S N₂]
    [Algebra C R] [Algebra C S]
    [IsScalarTower C R M₁] [IsScalarTower C R M₂] [IsScalarTower C S N₁] [IsScalarTower C S N₂]
    (r₁ : M₁ →ₗ[C] N₁) (r₂ : M₂ →ₗ[C] N₂)
    (fM : M₁ →ₗ[R] M₂) (fN : N₁ →ₗ[S] N₂)
    (hcomm : ∀ x, fN (r₁ x) = r₂ (fM x)) (y : M₂) :
    cokerRes r₁ r₂ fM fN hcomm (Submodule.Quotient.mk y) = Submodule.Quotient.mk (r₂ y) :=
  rfl
private lemma coker_awayLoc {R S : Type*} [CommRing R] [CommRing S]
    {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module C M₁] [Module C M₂] [Module C N₁] [Module C N₂]
    [Module R M₁] [Module R M₂] [Module S N₁] [Module S N₂]
    [Algebra C R] [Algebra C S]
    [IsScalarTower C R M₁] [IsScalarTower C R M₂] [IsScalarTower C S N₁] [IsScalarTower C S N₂]
    {i : R →+* S} {s : R}
    {r₁ : M₁ →ₗ[C] N₁} {r₂ : M₂ →ₗ[C] N₂}
    (h1 : IsAwayLoc i s r₁) (h2 : IsAwayLoc i s r₂)
    {fM : M₁ →ₗ[R] M₂} {fN : N₁ →ₗ[S] N₂}
    (hcomm : ∀ x, fN (r₁ x) = r₂ (fM x)) :
    IsAwayLoc i s (cokerRes r₁ r₂ fM fN hcomm) := by
  refine ⟨fun a q => ?_, fun q => ?_, fun q hq => ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change cokerRes r₁ r₂ fM fN hcomm (Submodule.Quotient.mk (a • y)) =
      Submodule.Quotient.mk (i a • r₂ y)
    rw [cokerRes_mk, h2.map_smul]
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨n, x, hx⟩ := h2.surj y
    refine ⟨n, Submodule.Quotient.mk x, ?_⟩
    rw [cokerRes_mk, hx]; rfl
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [cokerRes_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y₁, hy₁⟩ := hq
    obtain ⟨n₁, x₁, hx₁⟩ := h1.surj y₁
    have hker2 : r₂ (s ^ n₁ • x - fM x₁) = 0 := by
      rw [map_sub, h2.map_smul, map_pow, ← hy₁, ← hcomm, hx₁, map_smul, sub_self]
    obtain ⟨n₂, hn₂⟩ := h2.ker (s ^ n₁ • x - fM x₁) hker2
    refine ⟨n₂ + n₁, ?_⟩
    change Submodule.Quotient.mk (p := LinearMap.range fM) (s ^ (n₂ + n₁) • x) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨s ^ n₂ • x₁, ?_⟩
    rw [map_smul, pow_add, mul_smul]
    rw [smul_sub, sub_eq_zero] at hn₂
    exact hn₂.symm
def cokerCoh {C : Type u} [Field C] {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C}
    (φ : P2Coh.Hom F G) : P2Coh.{u, v₂} C where
  M0 := G.M0 ⧸ LinearMap.range φ.f0
  M1 := G.M1 ⧸ LinearMap.range φ.f1
  M2 := G.M2 ⧸ LinearMap.range φ.f2
  M01 := G.M01 ⧸ LinearMap.range φ.f01
  M02 := G.M02 ⧸ LinearMap.range φ.f02
  M12 := G.M12 ⧸ LinearMap.range φ.f12
  M012 := G.M012 ⧸ LinearMap.range φ.f012
  fin0 := Module.Finite.of_surjective (LinearMap.range φ.f0).mkQ (Submodule.mkQ_surjective _)
  fin1 := Module.Finite.of_surjective (LinearMap.range φ.f1).mkQ (Submodule.mkQ_surjective _)
  fin2 := Module.Finite.of_surjective (LinearMap.range φ.f2).mkQ (Submodule.mkQ_surjective _)
  r0_01 := cokerRes F.r0_01 G.r0_01 φ.f0 φ.f01 φ.comm0_01
  r1_01 := cokerRes F.r1_01 G.r1_01 φ.f1 φ.f01 φ.comm1_01
  r0_02 := cokerRes F.r0_02 G.r0_02 φ.f0 φ.f02 φ.comm0_02
  r2_02 := cokerRes F.r2_02 G.r2_02 φ.f2 φ.f02 φ.comm2_02
  r1_12 := cokerRes F.r1_12 G.r1_12 φ.f1 φ.f12 φ.comm1_12
  r2_12 := cokerRes F.r2_12 G.r2_12 φ.f2 φ.f12 φ.comm2_12
  r01_012 := cokerRes F.r01_012 G.r01_012 φ.f01 φ.f012 φ.comm01_012
  r02_012 := cokerRes F.r02_012 G.r02_012 φ.f02 φ.f012 φ.comm02_012
  r12_012 := cokerRes F.r12_012 G.r12_012 φ.f12 φ.f012 φ.comm12_012
  loc0_01 := coker_awayLoc F.loc0_01 G.loc0_01 φ.comm0_01
  loc1_01 := coker_awayLoc F.loc1_01 G.loc1_01 φ.comm1_01
  loc0_02 := coker_awayLoc F.loc0_02 G.loc0_02 φ.comm0_02
  loc2_02 := coker_awayLoc F.loc2_02 G.loc2_02 φ.comm2_02
  loc1_12 := coker_awayLoc F.loc1_12 G.loc1_12 φ.comm1_12
  loc2_12 := coker_awayLoc F.loc2_12 G.loc2_12 φ.comm2_12
  loc01_012 := coker_awayLoc F.loc01_012 G.loc01_012 φ.comm01_012
  loc02_012 := coker_awayLoc F.loc02_012 G.loc02_012 φ.comm02_012
  loc12_012 := coker_awayLoc F.loc12_012 G.loc12_012 φ.comm12_012
  comm0 := fun q => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg Submodule.Quotient.mk (G.comm0 y)
  comm1 := fun q => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg Submodule.Quotient.mk (G.comm1 y)
  comm2 := fun q => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg Submodule.Quotient.mk (G.comm2 y)
def cokerProj {C : Type u} [Field C] {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C}
    (φ : P2Coh.Hom F G) : P2Coh.Hom G (cokerCoh φ) where
  f0 := (LinearMap.range φ.f0).mkQ
  f1 := (LinearMap.range φ.f1).mkQ
  f2 := (LinearMap.range φ.f2).mkQ
  f01 := (LinearMap.range φ.f01).mkQ
  f02 := (LinearMap.range φ.f02).mkQ
  f12 := (LinearMap.range φ.f12).mkQ
  f012 := (LinearMap.range φ.f012).mkQ
  comm0_01 := fun _ => rfl
  comm1_01 := fun _ => rfl
  comm0_02 := fun _ => rfl
  comm2_02 := fun _ => rfl
  comm1_12 := fun _ => rfl
  comm2_12 := fun _ => rfl
  comm01_012 := fun _ => rfl
  comm02_012 := fun _ => rfl
  comm12_012 := fun _ => rfl
def sesOfInj {C : Type u} [Field C] {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C} (φ : P2Coh.Hom F G)
    (h0 : Function.Injective φ.f0) (h1 : Function.Injective φ.f1) (h2 : Function.Injective φ.f2)
    (h01 : Function.Injective φ.f01) (h02 : Function.Injective φ.f02) (h12 : Function.Injective φ.f12)
    (h012 : Function.Injective φ.f012) :
    P2Coh.SES F G (cokerCoh φ) where
  ι := φ
  π := cokerProj φ
  inj0 := h0
  inj1 := h1
  inj2 := h2
  inj01 := h01
  inj02 := h02
  inj12 := h12
  inj012 := h012
  surj0 := Submodule.mkQ_surjective _
  surj1 := Submodule.mkQ_surjective _
  surj2 := Submodule.mkQ_surjective _
  surj01 := Submodule.mkQ_surjective _
  surj02 := Submodule.mkQ_surjective _
  surj12 := Submodule.mkQ_surjective _
  surj012 := Submodule.mkQ_surjective _
  exact0 := fun _ => Submodule.Quotient.mk_eq_zero _
  exact1 := fun _ => Submodule.Quotient.mk_eq_zero _
  exact2 := fun _ => Submodule.Quotient.mk_eq_zero _
  exact01 := fun _ => Submodule.Quotient.mk_eq_zero _
  exact02 := fun _ => Submodule.Quotient.mk_eq_zero _
  exact12 := fun _ => Submodule.Quotient.mk_eq_zero _
  exact012 := fun _ => Submodule.Quotient.mk_eq_zero _
lemma chi_cokerCoh_of_inj {C : Type u} [Field C] {F : P2Coh.{u, v₁} C} {G : P2Coh.{u, v₂} C}
    (φ : P2Coh.Hom F G)
    (h0 : Function.Injective φ.f0) (h1 : Function.Injective φ.f1) (h2 : Function.Injective φ.f2)
    (h01 : Function.Injective φ.f01) (h02 : Function.Injective φ.f02) (h12 : Function.Injective φ.f12)
    (h012 : Function.Injective φ.f012) :
    P2Coh.chi G = P2Coh.chi F + P2Coh.chi (cokerCoh φ) :=
  P2CechCore7000.chi_add_of_ses (sesOfInj φ h0 h1 h2 h01 h02 h12 h012)
lemma chi_eq_alt_finrank (F : P2Coh C)
    [FiniteDimensional C F.M0] [FiniteDimensional C F.M1] [FiniteDimensional C F.M2]
    [FiniteDimensional C F.M01] [FiniteDimensional C F.M02] [FiniteDimensional C F.M12]
    [FiniteDimensional C F.M012] :
    P2Coh.chi F =
      ((Module.finrank C F.M0 : ℤ) + Module.finrank C F.M1 + Module.finrank C F.M2) -
      ((Module.finrank C F.M01 : ℤ) + Module.finrank C F.M02 + Module.finrank C F.M12) +
      (Module.finrank C F.M012 : ℤ) := by
  have : FiniteDimensional C F.C0 := inferInstanceAs (FiniteDimensional C (F.M0 × F.M1 × F.M2))
  have : FiniteDimensional C F.C1 := inferInstanceAs (FiniteDimensional C (F.M01 × F.M02 × F.M12))
  have : FiniteDimensional C F.C2 := inferInstanceAs (FiniteDimensional C F.M012)
  have hC0 : Module.finrank C F.C0 =
      Module.finrank C F.M0 + Module.finrank C F.M1 + Module.finrank C F.M2 := by
    change Module.finrank C (F.M0 × F.M1 × F.M2) = _
    rw [Module.finrank_prod, Module.finrank_prod]; omega
  have hC1 : Module.finrank C F.C1 =
      Module.finrank C F.M01 + Module.finrank C F.M02 + Module.finrank C F.M12 := by
    change Module.finrank C (F.M01 × F.M02 × F.M12) = _
    rw [Module.finrank_prod, Module.finrank_prod]; omega
  have hC2 : Module.finrank C F.C2 = Module.finrank C F.M012 := rfl
  have hrk0 : Module.finrank C (LinearMap.range F.d0) + Module.finrank C F.H0 = Module.finrank C F.C0 :=
    LinearMap.finrank_range_add_finrank_ker F.d0
  have hrk1 : Module.finrank C (LinearMap.range F.d1) + Module.finrank C (LinearMap.ker F.d1) = Module.finrank C F.C1 :=
    LinearMap.finrank_range_add_finrank_ker F.d1
  have hH1 : Module.finrank C F.H1 + Module.finrank C (LinearMap.range F.d0) = Module.finrank C (LinearMap.ker F.d1) := by
    have hq := Submodule.finrank_quotient_add_finrank ((LinearMap.range F.d0).comap (LinearMap.ker F.d1).subtype)
    have hle : LinearMap.range F.d0 ≤ LinearMap.ker F.d1 := by
      rintro _ ⟨x, rfl⟩; exact LinearMap.mem_ker.mpr (F.d1_d0 x)
    have heq_rg : Module.finrank C ((LinearMap.range F.d0).comap (LinearMap.ker F.d1).subtype) =
        Module.finrank C (LinearMap.range F.d0) := by
      refine LinearEquiv.finrank_eq
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq_rg] at hq
    exact hq
  have hH2 : Module.finrank C F.H2 + Module.finrank C (LinearMap.range F.d1) = Module.finrank C F.C2 :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range F.d1)
  unfold P2Coh.chi
  omega
private lemma isAwayLoc_pi_equiv {A B : Type*} [CommRing A] [CommRing B]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module C M] [Module C N]
    [Module A M] [Module B N] [Algebra C A] [Algebra C B]
    [IsScalarTower C A M] [IsScalarTower C B N]
    {i : A →+* B} {s : A} (hs_unit : IsUnit (i s)) {r : M →ₗ[C] N} (hloc : IsAwayLoc i s r)
    {Z : Type*} [Fintype Z] (L : Z → Type*) [∀ p, AddCommGroup (L p)] [∀ p, Module C (L p)]
    (e : M ≃ₗ[C] (p : Z) → L p)
    (f : ∀ p : Z, L p →ₗ[C] L p) (he_s : ∀ (x : M) (p : Z), e (s • x) p = f p (e x p))
    (keep : Z → Prop) [DecidablePred keep]
    (hbij : ∀ p, keep p → Function.Bijective (f p))
    (hnil : ∀ p, ¬ keep p → ∃ k : ℕ, ∀ v : L p, ((f p) ^ k) v = 0) :
    ∃ eN : N ≃ₗ[C] (p : {p : Z // keep p}) → L p.1,
      (∀ (x : M) (p : {p : Z // keep p}), eN (r x) p = e x p.1) ∧
      (∀ (n : ℕ) (y : N) (p : {p : Z // keep p}), eN ((i s) ^ n • y) p = ((f p.1) ^ n) (eN y p)) := by
  classical
  have he_spow : ∀ (k : ℕ) (x : M) (p : Z), e (s ^ k • x) p = ((f p) ^ k) (e x p) := by
    intro k; induction k with
    | zero => intro x p; simp
    | succ k ih =>
      intro x p
      rw [pow_succ', mul_smul, he_s, ih, pow_succ', mul_apply_eq_comp]
  let fEquiv (p : {p : Z // keep p}) : L p.1 ≃ₗ[C] L p.1 := LinearEquiv.ofBijective (f p.1) (hbij p.1 p.2)
  have hf_pow_equiv : ∀ (p : {p : Z // keep p}) (n : ℕ) (v : L p.1),
      ((f p.1) ^ n) (((fEquiv p).symm.toLinearMap ^ n) v) = v := fun p n => by
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
      exact (fEquiv p).apply_symm_apply v
  have hf_pow_inj : ∀ (p : {p : Z // keep p}) (n : ℕ), Function.Injective ((f p.1) ^ n) := fun p n => by
    induction n with
    | zero => intro _ _ h; simpa using h
    | succ n ih =>
      intro v₁ v₂ h
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at h
      exact ih ((hbij p.1 p.2).1 h)
  let toFun (y : N) (p : {p : Z // keep p}) : L p.1 :=
    let n := (hloc.surj y).choose
    let x := (hloc.surj y).choose_spec.choose
    ((fEquiv p).symm.toLinearMap ^ n) (e x p.1)
  have htoFun_eq : ∀ (y : N) (n : ℕ) (x : M), r x = (i s) ^ n • y →
      ∀ p : {p : Z // keep p}, toFun y p = ((fEquiv p).symm.toLinearMap ^ n) (e x p.1) := by
    intro y n x hx p
    let n₀ := (hloc.surj y).choose
    let x₀ := (hloc.surj y).choose_spec.choose
    have hx₀ : r x₀ = (i s) ^ n₀ • y := (hloc.surj y).choose_spec.choose_spec
    have hker : r (s ^ n • x₀ - s ^ n₀ • x) = 0 := by
      rw [map_sub, hloc.map_smul, hloc.map_smul, map_pow, map_pow, hx₀, hx, smul_smul, smul_smul,
        mul_comm ((i s) ^ n), sub_self]
    obtain ⟨k, hk⟩ := hloc.ker _ hker
    have hk_eq : s ^ (k + n) • x₀ = s ^ (k + n₀) • x := by
      rw [smul_sub, sub_eq_zero, smul_smul, smul_smul, ← pow_add, ← pow_add] at hk; exact hk
    have hval := congr_arg (fun m : M => e m p.1) hk_eq
    rw [he_spow, he_spow] at hval
    apply hf_pow_inj p (k + n + n₀)
    have h1 : ((f p.1) ^ (k + n + n₀)) (toFun y p) = ((f p.1) ^ (k + n)) (e x₀ p.1) := by
      rw [pow_add, mul_apply_eq_comp]; exact congr_arg _ (hf_pow_equiv p n₀ (e x₀ p.1))
    have h2 : ((f p.1) ^ (k + n + n₀)) (((fEquiv p).symm.toLinearMap ^ n) (e x p.1)) =
        ((f p.1) ^ (k + n₀)) (e x p.1) := by
      rw [show k + n + n₀ = (k + n₀) + n by omega, pow_add, mul_apply_eq_comp]
      exact congr_arg _ (hf_pow_equiv p n (e x p.1))
    rw [h1, h2, hval]
  let φ : N →ₗ[C] (p : {p : Z // keep p}) → L p.1 :=
    { toFun := toFun
      map_add' := fun y₁ y₂ => funext fun p => by
        obtain ⟨n₁, x₁, hx₁⟩ := hloc.surj y₁
        obtain ⟨n₂, x₂, hx₂⟩ := hloc.surj y₂
        have h12 : r (s ^ n₂ • x₁ + s ^ n₁ • x₂) = (i s) ^ (n₁ + n₂) • (y₁ + y₂) := by
          rw [map_add, hloc.map_smul, hloc.map_smul, map_pow, map_pow, hx₁, hx₂, smul_smul, smul_smul,
            ← pow_add, ← pow_add, add_comm n₂ n₁, ← smul_add]
        change toFun (y₁ + y₂) p = toFun y₁ p + toFun y₂ p
        rw [htoFun_eq (y₁ + y₂) (n₁ + n₂) _ h12 p, htoFun_eq y₁ n₁ x₁ hx₁ p, htoFun_eq y₂ n₂ x₂ hx₂ p]
        apply hf_pow_inj p (n₁ + n₂)
        rw [hf_pow_equiv, map_add, map_add, Pi.add_apply, he_spow, he_spow]
        have ha : ((f p.1) ^ (n₁ + n₂)) (((fEquiv p).symm.toLinearMap ^ n₁) (e x₁ p.1)) =
            ((f p.1) ^ n₂) (e x₁ p.1) := by
          rw [add_comm n₁ n₂, pow_add, mul_apply_eq_comp]; exact congr_arg _ (hf_pow_equiv p n₁ _)
        have hb : ((f p.1) ^ (n₁ + n₂)) (((fEquiv p).symm.toLinearMap ^ n₂) (e x₂ p.1)) =
            ((f p.1) ^ n₁) (e x₂ p.1) := by
          rw [pow_add, mul_apply_eq_comp]; exact congr_arg _ (hf_pow_equiv p n₂ _)
        rw [ha, hb]
      map_smul' := fun c y => funext fun p => by
        obtain ⟨n, x, hx⟩ := hloc.surj y
        have hcx : r (c • x) = (i s) ^ n • (c • y) := by
          rw [map_smul, hx, smul_comm]
        change toFun (c • y) p = c • toFun y p
        rw [htoFun_eq (c • y) n (c • x) hcx p, htoFun_eq y n x hx p, map_smul, Pi.smul_apply, map_smul] }
  have hφ_r : ∀ (x : M) (p : {p : Z // keep p}), φ (r x) p = e x p.1 := fun x p => by
    have h0 : r x = (i s) ^ 0 • r x := by simp
    change toFun (r x) p = _
    rw [htoFun_eq (r x) 0 x h0 p]; simp
  have hφ_surj : Function.Surjective φ := fun v => by
    let vFull : (p : Z) → L p := fun p => if h : keep p then v ⟨p, h⟩ else 0
    refine ⟨r (e.symm vFull), funext fun p => ?_⟩
    rw [hφ_r, e.apply_symm_apply]
    simp [vFull, p.2]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨n, x, hx⟩ := hloc.surj y
    have hzero_keep : ∀ p : Z, keep p → e x p = 0 := fun p hp => by
      have h0 : toFun y ⟨p, hp⟩ = 0 := congr_fun hy ⟨p, hp⟩
      rw [htoFun_eq y n x hx ⟨p, hp⟩] at h0
      have h1 := congr_arg ((f p) ^ n) h0
      rw [hf_pow_equiv ⟨p, hp⟩ n (e x p), map_zero] at h1
      exact h1
    let K : ℕ := Finset.univ.sup fun p : Z => if h : keep p then 0 else (hnil p h).choose
    have he_sK : e (s ^ K • x) = 0 := funext fun p => by
      change e (s ^ K • x) p = 0
      rw [he_spow]
      by_cases hp : keep p
      · rw [hzero_keep p hp, map_zero]
      · let k := (hnil p hp).choose
        have hk_le : k ≤ K := by
          have h1 := Finset.le_sup (f := fun q : Z => if h : keep q then 0 else (hnil q h).choose) (Finset.mem_univ p)
          simpa [hp, k] using h1
        rw [show K = (K - k) + k by omega, pow_add, mul_apply_eq_comp, (hnil p hp).choose_spec, map_zero]
    have hsK_x : s ^ K • x = 0 := e.injective (he_sK.trans (map_zero e).symm)
    have hsKn_y : (i s) ^ (K + n) • y = 0 := by
      rw [pow_add, mul_smul, ← hx, ← map_pow, ← hloc.map_smul, hsK_x, map_zero]
    obtain ⟨u, hu⟩ := hs_unit
    have hu_pow : (u : B) ^ (K + n) • y = 0 := by rw [hu]; exact hsKn_y
    calc y = ((u⁻¹ : Bˣ) ^ (K + n) : B) • ((u : B) ^ (K + n) • y) := by
          rw [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]
      _ = 0 := by rw [hu_pow, smul_zero]
  have hφ_spow : ∀ (n : ℕ) (y : N) (p : {p : Z // keep p}), φ ((i s) ^ n • y) p = ((f p.1) ^ n) (φ y p) := by
    intro n y p
    obtain ⟨m, x, hx⟩ := hloc.surj y
    have h1 : r (s ^ n • x) = (i s) ^ m • ((i s) ^ n • y) := by
      rw [hloc.map_smul, map_pow, hx, smul_smul, smul_smul, mul_comm ((i s) ^ m)]
    change toFun ((i s) ^ n • y) p = ((f p.1) ^ n) (toFun y p)
    rw [htoFun_eq ((i s) ^ n • y) m (s ^ n • x) h1 p, htoFun_eq y m x hx p, he_spow]
    apply hf_pow_inj p m
    rw [hf_pow_equiv]
    have hcomm_pow : ∀ (a b : ℕ) (v : L p.1), ((f p.1) ^ a) (((f p.1) ^ b) v) = ((f p.1) ^ b) (((f p.1) ^ a) v) := fun a b v => by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]
    rw [hcomm_pow, hf_pow_equiv]
  exact ⟨LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, hφ_r, hφ_spow⟩
end CechHelpers
section LocalLengthProps
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
private lemma simple_closedPt_module_props {S : SmoothProjSurface C K} (P : S.toProjModel.ClosedPt)
    (N : Type*) [AddCommGroup N] [Module C N] [Module P.1 N] [IsScalarTower C P.1 N]
    [IsSimpleModule P.1 N] :
    FiniteDimensional C N ∧ Module.finrank C N = 1 ∧
      ∀ (w : P.1), w ∈ maximalIdeal P.1 → ∀ (y : N), w • y = 0 := by
  obtain ⟨m, hm_max, ⟨em⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule P.1 N)
  have hm_eq : m = maximalIdeal P.1 := IsLocalRing.eq_maximalIdeal hm_max
  subst hm_eq

  let eC : (P.1 ⧸ maximalIdeal P.1) ≃ₗ[C] C :=
    LinearEquiv.ofBijective
      (Submodule.liftQ ((maximalIdeal P.1).restrictScalars C) P.ev.toLinearMap (by
        intro x hx; rw [LinearMap.mem_ker]; exact (ClosedPt.ev_eq_zero_iff P x).mpr hx))
      ⟨by
        rw [injective_iff_map_eq_zero]; intro q hq
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((ClosedPt.ev_eq_zero_iff P x).mp hq),
       fun c => ⟨Submodule.Quotient.mk (algebraMap C P.1 c), ClosedPt.ev_algebraMap P c⟩⟩
  let eNC : N ≃ₗ[C] C := (em.restrictScalars C).trans eC
  have hfin : FiniteDimensional C N := Module.Finite.of_surjective eNC.symm.toLinearMap eNC.symm.surjective
  have hrk : Module.finrank C N = 1 := by rw [LinearEquiv.finrank_eq eNC, Module.finrank_self]
  refine ⟨hfin, hrk, fun w hw y => ?_⟩
  apply em.injective
  rw [map_smul, map_zero]
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (em y)
  rw [← hx]
  change Ideal.Quotient.mk (maximalIdeal P.1) (w * x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact (maximalIdeal P.1).mul_mem_right x hw
private lemma finite_length_closedPt_props {S : SmoothProjSurface C K} (P : S.toProjModel.ClosedPt) :
    ∀ (n : ℕ) (M : Type*) [AddCommGroup M] [Module C M] [Module P.1 M] [IsScalarTower C P.1 M],
      Module.length P.1 M = (n : ℕ∞) →
      FiniteDimensional C M ∧ Module.finrank C M = n ∧
        ∀ (w : Fin n → P.1), (∀ i, w i ∈ maximalIdeal P.1) → ∀ x : M, (∏ i, w i) • x = 0 := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ hlen
    have hsub : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa using hlen)
    exact ⟨Module.Finite.of_surjective (0 : (Fin 0 → C) →ₗ[C] M) (fun x => ⟨0, Subsingleton.elim _ _⟩),
      Module.finrank_zero_of_subsingleton, fun _ _ x => Subsingleton.elim _ _⟩
  | succ n ih =>
    intro M _ _ _ _ hlen
    have hne_top : Module.length P.1 M ≠ ⊤ := by rw [hlen]; exact ENat.natCast_ne_top _
    have hne0 : Module.length P.1 M ≠ 0 := by rw [hlen]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hnt : Nontrivial M := by
      by_contra h
      exact hne0 (Module.length_eq_zero_iff.mpr (not_nontrivial_iff_subsingleton.mp h))
    have hart : IsArtinian P.1 M := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hne_top)).2
    have hnonempty : {N : Submodule P.1 M | N ≠ ⊥}.Nonempty := ⟨⊤, top_ne_bot⟩
    obtain ⟨N, hN_ne, hN_min⟩ := IsArtinian.set_has_minimal _ hnonempty
    have hN_simple : IsSimpleModule P.1 N := by
      have hcov : (⊥ : Submodule P.1 M) ⋖ N :=
        ⟨bot_lt_iff_ne_bot.mpr hN_ne, fun K hK1 hK2 => hN_min K (ne_of_gt hK1) hK2⟩
      have : Nontrivial N := by
        obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN_ne
        exact ⟨⟨⟨x, hxN⟩, 0, fun h => hx0 (congr_arg Subtype.val h)⟩⟩
      rw [isSimpleModule_iff]
      refine IsSimpleOrder.mk fun K => ?_
      let K' : Submodule P.1 M := K.map N.subtype
      have hK'_le : K' ≤ N := by rintro _ ⟨y, _, rfl⟩; exact y.2
      by_cases hK'bot : K' = ⊥
      · left; rw [eq_bot_iff]; intro y hy
        have : (y : M) ∈ K' := ⟨y, hy, rfl⟩
        rw [hK'bot, Submodule.mem_bot] at this
        exact Subtype.ext this
      · right
        have hK'_eq : K' = N := by
          by_contra hneK; exact hN_min K' hK'bot (lt_of_le_of_ne hK'_le hneK)
        rw [eq_top_iff]; intro y _
        have : (y : M) ∈ K' := hK'_eq.symm ▸ y.2
        obtain ⟨z, hzK, hzy⟩ := this
        have : y = z := Subtype.ext hzy.symm
        rwa [this]
    have ⟨hfinN, hrkN, hannN⟩ := simple_closedPt_module_props P N
    have hlenN : Module.length P.1 N = 1 := Module.length_eq_one_iff.mpr hN_simple
    have hadd := Module.length_eq_add_of_exact N.subtype N.mkQ
      (Submodule.injective_subtype N) (Submodule.mkQ_surjective N)
      (LinearMap.exact_subtype_mkQ N)
    rw [hlen, hlenN] at hadd
    have hlenQ : Module.length P.1 (M ⧸ N) = (n : ℕ∞) := by
      have hne_topQ : Module.length P.1 (M ⧸ N) ≠ ⊤ := fun htop => by
        rw [htop, add_top] at hadd; exact ENat.natCast_ne_top _ hadd
      obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp hne_topQ
      rw [← hq] at hadd ⊢
      have hnat : n + 1 = 1 + q := by exact_mod_cast hadd
      exact_mod_cast (show q = n by omega)
    have ⟨hfinQ, hrkQ, hannQ⟩ := ih (M ⧸ N) hlenQ
    have hfinM : FiniteDimensional C M := by
      have h1 : Module.Finite C (N.restrictScalars C) := hfinN
      have h2 : Module.Finite C (M ⧸ N.restrictScalars C) := hfinQ
      exact Module.Finite.of_submodule_quotient (N.restrictScalars C)
    have hrkM : Module.finrank C M = n + 1 := by
      have hq := Submodule.finrank_quotient_add_finrank (N.restrictScalars C)
      have h1 : Module.finrank C (N.restrictScalars C) = 1 := hrkN
      have h2 : Module.finrank C (M ⧸ N.restrictScalars C) = n := hrkQ
      omega
    refine ⟨hfinM, hrkM, fun w hw x => ?_⟩
    rw [Fin.prod_univ_succ, mul_smul]
    have htail_mem : (∏ i : Fin n, w i.succ) • x ∈ N := by
      have hq0 := hannQ (fun i => w i.succ) (fun i => hw i.succ) (Submodule.Quotient.mk x)
      exact (Submodule.Quotient.mk_eq_zero N).mp hq0
    have h0 := hannN (w 0) (hw 0) ⟨(∏ i : Fin n, w i.succ) • x, htail_mem⟩
    exact congr_arg Subtype.val h0
private abbrev LocalQuot (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    (D₁ D₂ : S.toProjModel.PrimeDiv) :=
  P.1 ⧸ Ideal.span ({localEq S P D₁, localEq S P D₂} : Set P.1)
private lemma localQuot_props (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {D₁ D₂ : S.toProjModel.PrimeDiv} (hne : D₁ ≠ D₂) :
    FiniteDimensional C (LocalQuot S P D₁ D₂) ∧
      Module.finrank C (LocalQuot S P D₁ D₂) = localInter S P D₁ D₂ ∧
      ∀ (w : P.1), w ∈ maximalIdeal P.1 →
        w ^ (localInter S P D₁ D₂) ∈ Ideal.span ({localEq S P D₁, localEq S P D₂} : Set P.1) := by
  have : IsSmoothLocal2D P.1 := S.smooth_at P
  have hne_top : Module.length P.1 (LocalQuot S P D₁ D₂) ≠ ⊤ :=
    LocalSurface2D7000.length_quotient_span_pair_ne_top (localEq_ne_zero S P D₁)
      (localEq_coprime_of_ne S P hne)
  have hlen : Module.length P.1 (LocalQuot S P D₁ D₂) = (localInter S P D₁ D₂ : ℕ∞) := by
    unfold localInter LocalSurface2D7000.localInterLength
    exact (ENat.natCast_toNat hne_top).symm
  obtain ⟨hfin, hrk, hann⟩ := finite_length_closedPt_props P (localInter S P D₁ D₂) (LocalQuot S P D₁ D₂) hlen
  refine ⟨hfin, hrk, fun w hw => ?_⟩
  have h0 := hann (fun _ => w) (fun _ => hw) (Submodule.Quotient.mk 1)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h0
  change Ideal.Quotient.mk _ (w ^ localInter S P D₁ D₂ * 1) = 0 at h0
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h0
  exact h0
lemma locSubalgebra_B_eq_closedPt {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (P : S.toProjModel.ClosedPt) (hBa : π.B a ≤ P.1) :
    let m_P : Ideal (π.B a) := (maximalIdeal P.1).comap (Subalgebra.inclusion hBa).toRingHom
    m_P.IsMaximal ∧ P.1 = locSubalgebra (π.B a) m_P := by
  intro m_P
  let φ : π.B a →+* C := P.ev.toRingHom.comp (Subalgebra.inclusion hBa).toRingHom
  have hφ_surj : Function.Surjective φ := fun c =>
    ⟨algebraMap C (π.B a) c, by
      change P.ev ⟨(algebraMap C (π.B a) c).1, hBa (algebraMap C (π.B a) c).2⟩ = c
      exact ClosedPt.ev_algebraMap P c⟩
  have hker : RingHom.ker φ = m_P := by
    ext x; exact ClosedPt.ev_eq_zero_iff P ⟨x.1, hBa x.2⟩
  have hm_max : m_P.IsMaximal := by
    rw [← hker]; exact RingHom.ker_isMaximal_of_surjective φ hφ_surj
  obtain ⟨P₀, hP₀⟩ := π.closedPt_of_maximal_B a m_P hm_max
  have hP₀_le : P₀.1 ≤ P.1 := by
    rw [hP₀]
    rintro x ⟨r, s, hs, rfl⟩
    have hs_u : IsUnit (⟨s.1, hBa s.2⟩ : P.1) := by
      by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u, hu⟩ := hs_u
    have hsinv : s.1⁻¹ ∈ P.1 := by
      have h1 : s.1 * (u⁻¹ : (P.1)ˣ).1.1 = 1 := by
        have := congr_arg Subtype.val u.mul_inv
        change u.1.1 * (u⁻¹ : (P.1)ˣ).1.1 = 1 at this
        have hu' : u.1.1 = s.1 := congr_arg Subtype.val hu
        rwa [← hu']
      rw [inv_eq_of_mul_eq_one_right h1]; exact (u⁻¹ : (P.1)ˣ).1.2
    rw [div_eq_mul_inv]; exact P.1.mul_mem (hBa r.2) hsinv
  have hdom : IsDominatedBy P₀.1 P.1 := ClosedPt.isDominatedBy_of_closedPt P₀ P hP₀_le
  obtain ⟨j₁, m₁, hm₁, hO₁⟩ := P₀.2
  obtain ⟨j₂, m₂, hm₂, hO₂⟩ := P.2
  have : m₁.IsPrime := hm₁.isPrime
  have : m₂.IsPrime := hm₂.isPrime
  have hdom₁ : letI := locSubalgebra_isLocalRing (S.affineChart j₁) m₁
      IsDominatedBy (locSubalgebra (S.affineChart j₁) m₁) P.1 := by
    let : IsLocalRing (locSubalgebra (S.affineChart j₁) m₁) := locSubalgebra_isLocalRing _ m₁
    refine ⟨hO₁ ▸ hP₀_le, fun x hx => ?_⟩
    have hx' : (⟨x.1, hO₁.symm ▸ x.2⟩ : P₀.1) ∈ maximalIdeal P₀.1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      intro hu; apply hx
      obtain ⟨u, hu'⟩ := hu
      exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : (P₀.1)ˣ).1.1, hO₁ ▸ (u⁻¹ : (P₀.1)ˣ).1.2⟩,
        Subtype.ext (by
          have h1 := congr_arg Subtype.val u.mul_inv
          change u.1.1 * (u⁻¹ : (P₀.1)ˣ).1.1 = 1 at h1
          have h2 : u.1.1 = x.1 := congr_arg Subtype.val hu'
          change x.1 * (u⁻¹ : (P₀.1)ˣ).1.1 = 1
          rw [← h2]; exact h1)⟩
    exact hdom.2 ⟨x.1, hO₁.symm ▸ x.2⟩ hx'
  have hdom₂ : letI := locSubalgebra_isLocalRing (S.affineChart j₂) m₂
      IsDominatedBy (locSubalgebra (S.affineChart j₂) m₂) P.1 := by
    let : IsLocalRing (locSubalgebra (S.affineChart j₂) m₂) := locSubalgebra_isLocalRing _ m₂
    refine ⟨hO₂ ▸ le_rfl, fun x hx => ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro hu; apply hx
    obtain ⟨u, hu'⟩ := hu
    exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : (P.1)ˣ).1.1, hO₂ ▸ (u⁻¹ : (P.1)ˣ).1.2⟩,
      Subtype.ext (by
        have h1 := congr_arg Subtype.val u.mul_inv
        change u.1.1 * (u⁻¹ : (P.1)ˣ).1.1 = 1 at h1
        have h2 : u.1.1 = x.1 := congr_arg Subtype.val hu'
        change x.1 * (u⁻¹ : (P.1)ˣ).1.1 = 1
        rw [← h2]; exact h1)⟩
  have heq := ProjModel.center_unique_of_dominated S.toProjModel P.1 j₁ j₂ m₁ m₂ hdom₁ hdom₂
  have hP_eq : P.1 = P₀.1 := by rw [hO₂, hO₁, heq]
  exact ⟨hm_max, hP_eq.trans hP₀⟩
omit [IsAlgClosed C] in
lemma ratio_y_isUnit_iff_B_le {S : SmoothProjSurface C K} (π : P2Projection S) (a b : Fin 3)
    (P : S.toProjModel.ClosedPt) (hBa : π.B a ≤ P.1) :
    IsUnit (⟨π.y b / π.y a, hBa (π.P_le_B a (π.ratio_y_mem_P a b))⟩ : P.1) ↔ π.B b ≤ P.1 := by
  constructor
  · intro hu
    obtain ⟨u, hu'⟩ := hu
    have hinv_mem : π.y a / π.y b ∈ P.1 := by
      have h1 : (π.y b / π.y a) * (u⁻¹ : (P.1)ˣ).1.1 = 1 := by
        have := congr_arg Subtype.val u.mul_inv
        change u.1.1 * (u⁻¹ : (P.1)ˣ).1.1 = 1 at this
        have h2 : u.1.1 = π.y b / π.y a := congr_arg Subtype.val hu'
        rwa [← h2]
      have heq : π.y a / π.y b = (u⁻¹ : (P.1)ˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))
        rw [h1]; field_simp [π.y_ne0 a, π.y_ne0 b]
      exact heq ▸ (u⁻¹ : (P.1)ˣ).1.2
    have hPb_le : π.P b ≤ P.1 := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨c, rfl⟩
      have heq : π.y c / π.y b = (π.y a / π.y b) * (π.y c / π.y a) := by
        field_simp [π.y_ne0 a, π.y_ne0 b]
      change π.y c / π.y b ∈ P.1
      rw [heq]; exact P.1.mul_mem hinv_mem (hBa (π.P_le_B a (π.ratio_y_mem_P a c)))

    have : IsSmoothLocal2D P.1 := S.smooth_at P
    have : UniqueFactorizationMonoid P.1 := LocalSurface2D7000.IsSmoothLocal2D.ufd_of_smoothLocal2D
    have : IsIntegrallyClosed P.1 := UniqueFactorizationMonoid.instIsIntegrallyClosed
    have : IsFractionRing P.1 K := by
      obtain ⟨j, m, hm, hO⟩ := P.2
      have : m.IsPrime := hm.isPrime
      have hAf : IsFractionRing (S.affineChart j) K := S.affineChart_isFractionRing j
      have hleA : S.affineChart j ≤ P.1 := hO.symm ▸ fun x hx => le_locSubalgebra _ m hx
      refine ⟨fun x => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero x.2 (Subtype.ext h0)),
        fun z => ?_, fun {x y} hxy => ⟨1, by
          change (1 : P.1) * x = (1 : P.1) * y; rw [one_mul, one_mul]; exact Subtype.ext hxy⟩⟩
      obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := S.affineChart j) z
      refine ⟨(⟨r.1, hleA r.2⟩, ⟨⟨s.1, hleA s.2⟩, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 =>
        nonZeroDivisors.ne_zero hs (Subtype.ext (congr_arg (fun w : P.1 => w.1) h0)))⟩), ?_⟩
      change (r.1 / s.1) * s.1 = r.1
      have hs0 : s.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
      exact div_mul_cancel₀ _ hs0
    intro x hxB
    let _ : Algebra (π.P b) (π.B b) := π.instAlgebraPB b
    have hfin : Module.Finite (π.P b) (π.B b) := π.B_finite_over_P b
    have hint_P : IsIntegral (π.P b) (⟨x, hxB⟩ : π.B b) := (Algebra.IsIntegral.of_finite (π.P b) (π.B b)).1 _
    obtain ⟨p, hp_mon, hp_ev⟩ := hint_P
    let incP : π.P b →+* P.1 := (Subalgebra.inclusion hPb_le).toRingHom
    have hint_O : IsIntegral P.1 x := by
      refine ⟨p.map incP, hp_mon.map incP, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap P.1 K).comp incP = algebraMap (π.P b) K := rfl
      rw [hcomp]
      have hval := congr_arg Subtype.val hp_ev
      have hmap : ∀ q : Polynomial (π.P b),
          (Polynomial.eval₂ (algebraMap (π.P b) (π.B b)) ⟨x, hxB⟩ q).1 =
            Polynomial.eval₂ (algebraMap (π.P b) K) x q := fun q => by
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp [Polynomial.eval₂_add, h₁, h₂]
        | monomial n c => simp only [Polynomial.eval₂_monomial]; rfl
      rw [hmap p] at hval; exact hval
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_O
    exact hy ▸ y.2
  · intro hBb
    refine isUnit_iff_exists_inv.mpr ⟨⟨π.y a / π.y b, hBb (π.P_le_B b (π.ratio_y_mem_P b a))⟩, Subtype.ext ?_⟩
    change (π.y b / π.y a) * (π.y a / π.y b) = 1
    field_simp [π.y_ne0 a, π.y_ne0 b]
lemma mem_closedPt_of_ordVal_nonneg (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {z : K} (hord : z = 0 ∨ ∀ D : S.toProjModel.PrimeDiv, P.onDiv D → 0 ≤ S.ordVal D z) :
    z ∈ P.1 := by
  rcases hord with rfl | hord
  · exact P.1.zero_mem
  · obtain ⟨j, m, hm, hO⟩ := P.2
    have : m.IsPrime := hm.isPrime
    have hAf : IsFractionRing (S.affineChart j) K := S.affineChart_isFractionRing j
    have hleA : S.affineChart j ≤ P.1 := hO.symm ▸ fun x hx => le_locSubalgebra _ m hx
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := S.affineChart j) z
    by_cases hr0 : r.1 = 0
    · change r.1 / s.1 ∈ P.1; rw [hr0, zero_div]; exact P.1.zero_mem
    · have hs0 : s.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
      have hsn : (⟨s.1, hleA s.2⟩ : P.1) ≠ 0 := fun h0 => hs0 (congr_arg Subtype.val h0)
      refine SurfaceBlowup7000.div_mem_closedPt_of_ordVal_le S P (x := ⟨r.1, hleA r.2⟩) (y := ⟨s.1, hleA s.2⟩) hsn ?_
      intro D hPD
      have h1 := hord D hPD
      change 0 ≤ S.ordVal D (r.1 / s.1) at h1
      rw [div_eq_mul_inv, ordVal_mul S D hr0 (inv_ne_zero hs0), ordVal_inv S D s.1] at h1
      change S.ordVal D s.1 ≤ S.ordVal D r.1; omega
end LocalLengthProps
section SkyscraperSheaf
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
def incDivHom {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) (C₀ : S.toProjModel.PrimeDiv) :
    P2Coh.Hom (OSheaf π (E - Finsupp.single C₀ (1 : ℤ))) (OSheaf π E) := by
  have hle : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E - Finsupp.single C₀ (1 : ℤ)) D ≤ S.ordVal D x) →
      (x = 0 ∨ ∀ D, U D → -E D ≤ S.ordVal D x) := fun hx =>
    hx.imp id fun h D hUD => by
      have h1 := h D hUD
      rw [Finsupp.sub_apply, Finsupp.single_apply] at h1
      split_ifs at h1 <;> omega
  refine
    { f0 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f1 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f2 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f01 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f02 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f12 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f012 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D h0 h1 h2 => by
                  have h' := h D h0 h1 h2
                  rw [Finsupp.sub_apply, Finsupp.single_apply] at h'
                  split_ifs at h' <;> omega⟩
                map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      comm0_01 := fun _ => rfl, comm1_01 := fun _ => rfl, comm0_02 := fun _ => rfl
      comm2_02 := fun _ => rfl, comm1_12 := fun _ => rfl, comm2_12 := fun _ => rfl
      comm01_012 := fun _ => rfl, comm02_012 := fun _ => rfl, comm12_012 := fun _ => rfl }
def QSheaf {S : SmoothProjSurface C K} (π : P2Projection S) (C₀ : S.toProjModel.PrimeDiv) (E : S.Div) :
    P2Coh C :=
  cokerCoh (incDivHom π E C₀)
lemma chi_QSheaf_eq {S : SmoothProjSurface C K} (π : P2Projection S) (C₀ : S.toProjModel.PrimeDiv) (E : S.Div) :
    P2Coh.chi (QSheaf π C₀ E) = P2Coh.chi (OSheaf π E) - P2Coh.chi (OSheaf π (E - Finsupp.single C₀ 1)) := by
  have h := chi_cokerCoh_of_inj (incDivHom π E C₀)
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π E).M0 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π E).M1 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π E).M2 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π E).M01 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π E).M02 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π E).M12 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (OSheaf π E).M012 => w.1) h))
  unfold QSheaf; omega
private def liftQuotMap {R : Type*} [CommRing R] {M₁ M₂ M₃ M₄ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄]
    [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄]
    (a : M₁ →ₗ[R] M₂) (b : M₃ →ₗ[R] M₄) (c : M₂ →ₗ[R] M₄)
    (hmap : ∀ x : M₁, ∃ y : M₃, c (a x) = b y) :
    (M₂ ⧸ LinearMap.range a) →ₗ[R] (M₄ ⧸ LinearMap.range b) :=
  Submodule.liftQ (LinearMap.range a) ((LinearMap.range b).mkQ.comp c) (by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨y, hy⟩ := hmap x; exact ⟨y, hy.symm⟩)
def incQHom {S : SmoothProjSurface C K} (π : P2Projection S) (C₀ D : S.toProjModel.PrimeDiv) (E : S.Div) :
    P2Coh.Hom (QSheaf π C₀ (E - Finsupp.single D (1 : ℤ))) (QSheaf π C₀ E) := by
  let j := incDivHom π E D
  have hmap_ord : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D', U D' → -(E - Finsupp.single D (1 : ℤ) - Finsupp.single C₀ (1 : ℤ)) D' ≤ S.ordVal D' x) →
      (x = 0 ∨ ∀ D', U D' → -(E - Finsupp.single C₀ (1 : ℤ)) D' ≤ S.ordVal D' x) := fun hx =>
    hx.imp id fun h D' hUD' => by
      have h1 := h D' hUD'
      rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply] at h1
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs at h1 ⊢ <;> omega
  refine
    { f0 := liftQuotMap (incDivHom π (E - Finsupp.single D 1) C₀).f0 (incDivHom π E C₀).f0 j.f0
        (fun x => ⟨(⟨x.1, hmap_ord x.2⟩ : (OSheaf π (E - Finsupp.single C₀ 1)).M0), rfl⟩)
      f1 := liftQuotMap (incDivHom π (E - Finsupp.single D 1) C₀).f1 (incDivHom π E C₀).f1 j.f1
        (fun x => ⟨(⟨x.1, hmap_ord x.2⟩ : (OSheaf π (E - Finsupp.single C₀ 1)).M1), rfl⟩)
      f2 := liftQuotMap (incDivHom π (E - Finsupp.single D 1) C₀).f2 (incDivHom π E C₀).f2 j.f2
        (fun x => ⟨(⟨x.1, hmap_ord x.2⟩ : (OSheaf π (E - Finsupp.single C₀ 1)).M2), rfl⟩)
      f01 := liftQuotMap (incDivHom π (E - Finsupp.single D 1) C₀).f01 (incDivHom π E C₀).f01 j.f01
        (fun x => ⟨(⟨x.1, hmap_ord x.2⟩ : (OSheaf π (E - Finsupp.single C₀ 1)).M01), rfl⟩)
      f02 := liftQuotMap (incDivHom π (E - Finsupp.single D 1) C₀).f02 (incDivHom π E C₀).f02 j.f02
        (fun x => ⟨(⟨x.1, hmap_ord x.2⟩ : (OSheaf π (E - Finsupp.single C₀ 1)).M02), rfl⟩)
      f12 := liftQuotMap (incDivHom π (E - Finsupp.single D 1) C₀).f12 (incDivHom π E C₀).f12 j.f12
        (fun x => ⟨(⟨x.1, hmap_ord x.2⟩ : (OSheaf π (E - Finsupp.single C₀ 1)).M12), rfl⟩)
      f012 := liftQuotMap (incDivHom π (E - Finsupp.single D 1) C₀).f012 (incDivHom π E C₀).f012 j.f012
        (fun x => ⟨(⟨x.1, x.2.imp id fun h D' h0 h1 h2 => by
          have h1' := h D' h0 h1 h2
          rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply] at h1'
          rw [Finsupp.sub_apply, Finsupp.single_apply]
          split_ifs at h1' ⊢ <;> omega⟩ : (OSheaf π (E - Finsupp.single C₀ 1)).M012), rfl⟩)
      comm0_01 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
      comm1_01 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
      comm0_02 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
      comm2_02 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
      comm1_12 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
      comm2_12 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
      comm01_012 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
      comm02_012 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
      comm12_012 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl }
def TSheaf {S : SmoothProjSurface C K} (π : P2Projection S) (C₀ D : S.toProjModel.PrimeDiv) (E : S.Div) :
    P2Coh C :=
  cokerCoh (incQHom π C₀ D E)
lemma chi_TSheaf_eq {S : SmoothProjSurface C K} (π : P2Projection S) {C₀ D : S.toProjModel.PrimeDiv}
    (hne : D ≠ C₀) (E : S.Div) :
    P2Coh.chi (TSheaf π C₀ D E) =
      P2Coh.chi (QSheaf π C₀ E) - P2Coh.chi (QSheaf π C₀ (E - Finsupp.single D 1)) := by
  have hcomb : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D', U D' → -(E - Finsupp.single D (1 : ℤ)) D' ≤ S.ordVal D' x) →
      (x = 0 ∨ ∀ D', U D' → -(E - Finsupp.single C₀ (1 : ℤ)) D' ≤ S.ordVal D' x) →
      (x = 0 ∨ ∀ D', U D' → -(E - Finsupp.single D (1 : ℤ) - Finsupp.single C₀ (1 : ℤ)) D' ≤ S.ordVal D' x) :=
    fun {_ x} h1 h2 => by
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right; intro D' hUD'
        have a1 := h1.resolve_left hx0 D' hUD'
        have a2 := h2.resolve_left hx0 D' hUD'
        rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
        rw [Finsupp.sub_apply, Finsupp.single_apply] at a1 a2
        by_cases hD' : D = D'
        · subst hD'; simp [hne.symm] at a1 a2 ⊢; omega
        · by_cases hC' : C₀ = D'
          · subst hC'; simp [hne] at a1 a2 ⊢; omega
          · simp [hD', hC'] at a1 ⊢; omega
  have h := chi_cokerCoh_of_inj (incQHom π C₀ D E)
    (by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk ((incDivHom π E D).f0 x) =
        (0 : (OSheaf π E).M0 ⧸ LinearMap.range (incDivHom π E C₀).f0) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨y, hy⟩ := hq
      have hxy : y.1 = x.1 := congr_arg Subtype.val hy
      change Submodule.Quotient.mk x =
        (0 : (OSheaf π (E - Finsupp.single D 1)).M0 ⧸ LinearMap.range (incDivHom π (E - Finsupp.single D 1) C₀).f0)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨x.1, hcomb x.2 (hxy ▸ y.2)⟩, rfl⟩)
    (by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk ((incDivHom π E D).f1 x) =
        (0 : (OSheaf π E).M1 ⧸ LinearMap.range (incDivHom π E C₀).f1) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨y, hy⟩ := hq
      have hxy : y.1 = x.1 := congr_arg Subtype.val hy
      change Submodule.Quotient.mk x =
        (0 : (OSheaf π (E - Finsupp.single D 1)).M1 ⧸ LinearMap.range (incDivHom π (E - Finsupp.single D 1) C₀).f1)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨x.1, hcomb x.2 (hxy ▸ y.2)⟩, rfl⟩)
    (by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk ((incDivHom π E D).f2 x) =
        (0 : (OSheaf π E).M2 ⧸ LinearMap.range (incDivHom π E C₀).f2) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨y, hy⟩ := hq
      have hxy : y.1 = x.1 := congr_arg Subtype.val hy
      change Submodule.Quotient.mk x =
        (0 : (OSheaf π (E - Finsupp.single D 1)).M2 ⧸ LinearMap.range (incDivHom π (E - Finsupp.single D 1) C₀).f2)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨x.1, hcomb x.2 (hxy ▸ y.2)⟩, rfl⟩)
    (by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk ((incDivHom π E D).f01 x) =
        (0 : (OSheaf π E).M01 ⧸ LinearMap.range (incDivHom π E C₀).f01) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨y, hy⟩ := hq
      have hxy : y.1 = x.1 := congr_arg Subtype.val hy
      change Submodule.Quotient.mk x =
        (0 : (OSheaf π (E - Finsupp.single D 1)).M01 ⧸ LinearMap.range (incDivHom π (E - Finsupp.single D 1) C₀).f01)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨x.1, hcomb x.2 (hxy ▸ y.2)⟩, rfl⟩)
    (by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk ((incDivHom π E D).f02 x) =
        (0 : (OSheaf π E).M02 ⧸ LinearMap.range (incDivHom π E C₀).f02) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨y, hy⟩ := hq
      have hxy : y.1 = x.1 := congr_arg Subtype.val hy
      change Submodule.Quotient.mk x =
        (0 : (OSheaf π (E - Finsupp.single D 1)).M02 ⧸ LinearMap.range (incDivHom π (E - Finsupp.single D 1) C₀).f02)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨x.1, hcomb x.2 (hxy ▸ y.2)⟩, rfl⟩)
    (by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk ((incDivHom π E D).f12 x) =
        (0 : (OSheaf π E).M12 ⧸ LinearMap.range (incDivHom π E C₀).f12) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨y, hy⟩ := hq
      have hxy : y.1 = x.1 := congr_arg Subtype.val hy
      change Submodule.Quotient.mk x =
        (0 : (OSheaf π (E - Finsupp.single D 1)).M12 ⧸ LinearMap.range (incDivHom π (E - Finsupp.single D 1) C₀).f12)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨x.1, hcomb x.2 (hxy ▸ y.2)⟩, rfl⟩)
    (by
      rw [injective_iff_map_eq_zero]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk ((incDivHom π E D).f012 x) =
        (0 : (OSheaf π E).M012 ⧸ LinearMap.range (incDivHom π E C₀).f012) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨y, hy⟩ := hq
      have hxy : y.1 = x.1 := congr_arg Subtype.val hy
      change Submodule.Quotient.mk x =
        (0 : (OSheaf π (E - Finsupp.single D 1)).M012 ⧸ LinearMap.range (incDivHom π (E - Finsupp.single D 1) C₀).f012)
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨x.1, ?_⟩, rfl⟩
      by_cases hx0 : x.1.val = 0
      · exact Or.inl hx0
      · right; intro D' h0 h1 h2
        have a1 := x.2.resolve_left hx0 D' h0 h1 h2
        have a2 := (hxy ▸ y.2).resolve_left hx0 D' h0 h1 h2
        rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
        rw [Finsupp.sub_apply, Finsupp.single_apply] at a1 a2
        by_cases hD' : D = D'
        · subst hD'; simp [hne.symm] at a1 a2 ⊢; omega
        · by_cases hC' : C₀ = D'
          · subst hC'; simp [hne] at a1 a2 ⊢; omega
          · simp [hD', hC'] at a1 ⊢; omega)
  unfold TSheaf; omega
def localDivEq (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt) (E : S.Div) : K :=
  ∏ D' ∈ E.support, (localEq S P D').1 ^ (-E D')
lemma localDivEq_ne_zero (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt) (E : S.Div) :
    localDivEq S P E ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun D' _ => zpow_ne_zero _ (localEq_val_ne_zero S P D')
lemma ordVal_localDivEq (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    (E : S.Div) (D' : S.toProjModel.PrimeDiv) (hPD' : P.onDiv D') :
    S.ordVal D' (localDivEq S P E) = -E D' := by
  have hprod : ∀ T : Finset S.toProjModel.PrimeDiv,
      S.ordVal D' (∏ D'' ∈ T, (localEq S P D'').1 ^ (-E D'')) =
        ∑ D'' ∈ T, (-E D'') * S.ordVal D' (localEq S P D'').1 := fun T => by
    induction T using Finset.induction_on with
    | empty => simp [ordVal_one]
    | insert D'' T hD'' ih =>
      rw [Finset.prod_insert hD'', Finset.sum_insert hD'']
      have h1 : (localEq S P D'').1 ^ (-E D'') ≠ 0 := zpow_ne_zero _ (localEq_val_ne_zero S P D'')
      have h2 : (∏ D₃ ∈ T, (localEq S P D₃).1 ^ (-E D₃)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun D₃ _ => zpow_ne_zero _ (localEq_val_ne_zero S P D₃)
      rw [ordVal_mul S D' h1 h2, ordVal_zpow S D' (localEq_val_ne_zero S P D''), ih]
  unfold localDivEq
  rw [hprod]
  by_cases hmem : D' ∈ E.support
  · rw [Finset.sum_eq_single D'
      (fun D'' _ hne => by rw [ordVal_localEq_ne S P hPD' hne, mul_zero])
      (fun h => absurd hmem h), ordVal_localEq_self S P D' hPD', mul_one]
  · rw [Finsupp.notMem_support_iff.mp hmem, neg_zero]
    refine Finset.sum_eq_zero fun D'' hD'' => ?_
    have hne : D'' ≠ D' := fun h => hmem (h ▸ hD'')
    rw [ordVal_localEq_ne S P hPD' hne, mul_zero]
lemma div_localDivEq_mem {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (P : S.toProjModel.ClosedPt) (hBa : π.B a ≤ P.1) (E : S.Div) {y : K}
    (hy : y = 0 ∨ ∀ D', π.B a ≤ D'.1 → -E D' ≤ S.ordVal D' y) :
    y / localDivEq S P E ∈ P.1 := by
  refine mem_closedPt_of_ordVal_nonneg S P ?_
  rcases hy with rfl | hy
  · left; rw [zero_div]
  · by_cases hy0 : y = 0
    · left; rw [hy0, zero_div]
    · right; intro D' hPD'
      have hBaD' : π.B a ≤ D'.1 := le_trans hBa hPD'
      rw [div_eq_mul_inv, ordVal_mul S D' hy0 (inv_ne_zero (localDivEq_ne_zero S P E)),
        ordVal_inv S D' (localDivEq S P E), ordVal_localDivEq S P E D' hPD']
      have h1 := hy D' hBaD'
      omega
private lemma div_localDivEq_mem_span {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (P : S.toProjModel.ClosedPt) (hBa : π.B a ≤ P.1) (E : S.Div) (D : S.toProjModel.PrimeDiv)
    (hPD : P.onDiv D) {y : K}
    (hy : y = 0 ∨ ∀ D', π.B a ≤ D'.1 → -(E - Finsupp.single D (1 : ℤ)) D' ≤ S.ordVal D' y)
    (hmem : y / localDivEq S P E ∈ P.1) :
    (⟨y / localDivEq S P E, hmem⟩ : P.1) ∈ Ideal.span ({localEq S P D} : Set P.1) := by
  rw [Ideal.mem_span_singleton]
  have hquot_mem : (y / localDivEq S P E) / (localEq S P D).1 ∈ P.1 := by
    refine mem_closedPt_of_ordVal_nonneg S P ?_
    rcases hy with rfl | hy
    · left; simp
    · by_cases hy0 : y = 0
      · left; simp [hy0]
      · right; intro D' hPD'
        have hBaD' : π.B a ≤ D'.1 := le_trans hBa hPD'
        have h1 := hy D' hBaD'
        rw [Finsupp.sub_apply, Finsupp.single_apply] at h1
        have hdiv0 : y / localDivEq S P E ≠ 0 := div_ne_zero hy0 (localDivEq_ne_zero S P E)
        rw [div_eq_mul_inv (y / _), ordVal_mul S D' hdiv0 (inv_ne_zero (localEq_val_ne_zero S P D)),
          ordVal_inv S D' (localEq S P D).1, div_eq_mul_inv y,
          ordVal_mul S D' hy0 (inv_ne_zero (localDivEq_ne_zero S P E)),
          ordVal_inv S D' (localDivEq S P E), ordVal_localDivEq S P E D' hPD']
        by_cases hEq : D = D'
        · subst hEq; simp only [↓reduceIte] at h1; rw [ordVal_localEq_self S P D hPD]; omega
        · simp only [hEq, ↓reduceIte] at h1; rw [ordVal_localEq_ne S P hPD' hEq]; omega
  refine ⟨⟨(y / localDivEq S P E) / (localEq S P D).1, hquot_mem⟩, Subtype.ext ?_⟩
  change y / localDivEq S P E = (localEq S P D).1 * ((y / localDivEq S P E) / (localEq S P D).1)
  exact (mul_div_cancel₀ _ (localEq_val_ne_zero S P D)).symm
def chartSectPred {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (E : S.Div) (x : K) : Prop :=
  x = 0 ∨ ∀ D', π.B a ≤ D'.1 → -E D' ≤ S.ordVal D' x
private abbrev chartZa {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) : Finset S.toProjModel.ClosedPt :=
  (SurfaceInter7000.finite_common_closedPt S hne).toFinset.filter fun P => π.B a ≤ P.1
private def chartEvalAt {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div) {x : K}
    (hx : chartSectPred π a E x) (P : chartZa π a hne) : LocalQuot S P.1 D C₀ :=
  Ideal.Quotient.mk (Ideal.span ({localEq S P.1 D, localEq S P.1 C₀} : Set P.1.1))
    ⟨x / localDivEq S P.1 E, div_localDivEq_mem π a P.1 (Finset.mem_filter.mp P.2).2 E hx⟩
omit [IsAlgClosed C] in
lemma chartSectPred_mul_B {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (E' : S.Div) (b : π.B a) {y : K} (hy : chartSectPred π a E' y) :
    chartSectPred π a E' (b.1 * y) := by
  by_cases hby0 : b.1 * y = 0
  · exact Or.inl hby0
  · right; intro D' hB
    have hb0 : b.1 ≠ 0 := left_ne_zero_of_mul hby0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hby0
    rw [ordVal_mul S D' hb0 hy0]
    have h1 : 0 ≤ S.ordVal D' b.1 := (ordVal_nonneg_iff S D' hb0).mpr (hB b.2)
    have h2 := hy.resolve_left hy0 D' hB; omega
omit [IsAlgClosed C] in
lemma chartSectPred_add {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (E' : S.Div) {x y : K} (hx : chartSectPred π a E' x) (hy : chartSectPred π a E' y) :
    chartSectPred π a E' (x + y) := by
  by_cases h0 : x + y = 0
  · exact Or.inl h0
  · right; intro D' hB
    by_cases hx0 : x = 0
    · rw [hx0, zero_add]; exact hy.resolve_left (by simpa [hx0] using h0) D' hB
    · by_cases hy0 : y = 0
      · rw [hy0, add_zero]; exact hx.resolve_left hx0 D' hB
      · exact le_trans (le_min (hx.resolve_left hx0 D' hB) (hy.resolve_left hy0 D' hB))
          (ordVal_add_ge_min S D' hx0 hy0 h0)
lemma exists_sep_pt_on_chart {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (P : S.toProjModel.ClosedPt) (hBa : π.B a ≤ P.1) (D' : S.toProjModel.PrimeDiv)
    (hBa' : π.B a ≤ D'.1) (hnot : ¬ P.onDiv D') :
    ∃ t : π.B a, (⟨t.1, hBa t.2⟩ : P.1) ∉ maximalIdeal P.1 ∧ 1 ≤ S.ordVal D' t.1 := by
  let m_P : Ideal (π.B a) := (maximalIdeal P.1).comap (Subalgebra.inclusion hBa).toRingHom
  let q_D' : Ideal (π.B a) := (maximalIdeal D'.1).comap (Subalgebra.inclusion hBa').toRingHom
  obtain ⟨_, hP_loc⟩ := locSubalgebra_B_eq_closedPt π a P hBa
  obtain ⟨_, _, hD'_loc⟩ := locSubalgebra_B_eq_primeDiv π a D' hBa'
  have hnot_le : ¬ q_D' ≤ m_P := fun hle => hnot (by
    change P.1 ≤ D'.1
    rw [hP_loc, hD'_loc]
    rintro z ⟨r, s, hs, rfl⟩
    exact ⟨r, s, fun hq => hs (hle hq), rfl⟩)
  have ⟨t, ht_in, ht_not⟩ : ∃ t : π.B a, t ∈ q_D' ∧ t ∉ m_P := by
    by_contra hall; push Not at hall; exact hnot_le hall
  have ht0 : t.1 ≠ 0 := fun h0 => ht_not (by rw [show t = 0 from Subtype.ext h0]; exact m_P.zero_mem)
  have hord_pos : 1 ≤ S.ordVal D' t.1 := by
    have hnn := (ordVal_nonneg_iff S D' ht0).mpr (hBa' t.2)
    have hne0 : S.ordVal D' t.1 ≠ 0 := fun h0 => by
      obtain ⟨_, hu⟩ := (ordVal_eq_zero_iff_unit S D' ht0).mp h0
      exact (IsLocalRing.mem_maximalIdeal _).mp ht_in hu
    omega
  exact ⟨t, ht_not, hord_pos⟩
lemma exists_clear_outside_pt {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    (P : S.toProjModel.ClosedPt) (hBa : π.B a ≤ P.1) (E' : S.Div) (y : K)
    (hy : y = 0 ∨ ∀ D', P.onDiv D' → -E' D' ≤ S.ordVal D' y) :
    ∃ u : π.B a, (⟨u.1, hBa u.2⟩ : P.1) ∉ maximalIdeal P.1 ∧
      chartSectPred π a E' (u.1 * y) := by
  by_cases hy0 : y = 0
  · refine ⟨1, ?_, Or.inl (by rw [hy0, mul_zero])⟩
    change (1 : P.1) ∉ maximalIdeal P.1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]; exact isUnit_one
  · let S_bad : Finset S.toProjModel.PrimeDiv :=
      ((S.principalDiv y).support ∪ E'.support).filter fun D' => π.B a ≤ D'.1 ∧ ¬ P.onDiv D'
    let t_of : S.toProjModel.PrimeDiv → π.B a := fun D' =>
      if h : π.B a ≤ D'.1 ∧ ¬ P.onDiv D' then (exists_sep_pt_on_chart π a P hBa D' h.1 h.2).choose else 1
    let m_P : Ideal (π.B a) := (maximalIdeal P.1).comap (Subalgebra.inclusion hBa).toRingHom
    have hm_prime : m_P.IsPrime := (locSubalgebra_B_eq_closedPt π a P hBa).1.isPrime
    have ht_not_m : ∀ D', t_of D' ∉ m_P := fun D' => by
      dsimp only [t_of]; split_ifs with h
      · exact (exists_sep_pt_on_chart π a P hBa D' h.1 h.2).choose_spec.1
      · exact hm_prime.one_notMem
    have ht_ne0 : ∀ D', (t_of D').1 ≠ 0 := fun D' h0 =>
      ht_not_m D' (by rw [show t_of D' = 0 from Subtype.ext h0]; exact m_P.zero_mem)
    let u : π.B a := ∏ D' ∈ S_bad, (t_of D') ^ (-E' D' - S.ordVal D' y).toNat
    have hu_not_m : u ∉ m_P := by
      have hpr : ∀ T : Finset S.toProjModel.PrimeDiv,
          (∏ D' ∈ T, (t_of D') ^ (-E' D' - S.ordVal D' y).toNat) ∉ m_P := fun T => by
        induction T using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact hm_prime.one_notMem
        | insert D' T hD' ih =>
          rw [Finset.prod_insert hD']
          exact fun hm => (hm_prime.mem_or_mem hm).elim
            (fun hp => ht_not_m D' (hm_prime.mem_of_pow_mem _ hp)) ih
      exact hpr S_bad
    have hu_val : u.1 = ∏ D' ∈ S_bad, (t_of D').1 ^ (-E' D' - S.ordVal D' y).toNat := by
      change (π.B a).val _ = _; rw [map_prod (π.B a).val]
      exact Finset.prod_congr rfl fun D' _ => map_pow (π.B a).val _ _
    have hu0 : u.1 ≠ 0 := fun h0 => hu_not_m (by rw [show u = 0 from Subtype.ext h0]; exact m_P.zero_mem)
    refine ⟨u, hu_not_m, Or.inr fun D' hBa' => ?_⟩
    rw [ordVal_mul S D' hu0 hy0]
    by_cases hPD' : P.onDiv D'
    · have h1 : 0 ≤ S.ordVal D' u.1 := (ordVal_nonneg_iff S D' hu0).mpr (hBa' u.2)
      have h2 := hy.resolve_left hy0 D' hPD'; omega
    · by_cases hmem : D' ∈ S_bad
      · have hprod_ord : ∀ T : Finset S.toProjModel.PrimeDiv,
            S.ordVal D' (∏ D'' ∈ T, (t_of D'').1 ^ (-E' D'' - S.ordVal D'' y).toNat) =
              ∑ D'' ∈ T, ((-E' D'' - S.ordVal D'' y).toNat : ℤ) * S.ordVal D' (t_of D'').1 := fun T => by
          induction T using Finset.induction_on with
          | empty => simp [ordVal_one]
          | insert D'' T hD'' ih =>
            rw [Finset.prod_insert hD'', Finset.sum_insert hD'']
            have h1 := pow_ne_zero (-E' D'' - S.ordVal D'' y).toNat (ht_ne0 D'')
            have h2 : (∏ D₃ ∈ T, (t_of D₃).1 ^ (-E' D₃ - S.ordVal D₃ y).toNat) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun D₃ _ => pow_ne_zero _ (ht_ne0 D₃)
            rw [ordVal_mul S D' h1 h2, ordVal_pow S D' (ht_ne0 D''), ih]
        have hnn : ∀ D'' ∈ S_bad, 0 ≤ ((-E' D'' - S.ordVal D'' y).toNat : ℤ) * S.ordVal D' (t_of D'').1 := fun D'' _ =>
          mul_nonneg (Nat.cast_nonneg _) ((ordVal_nonneg_iff S D' (ht_ne0 D'')).mpr (hBa' (t_of D'').2))
        have ht_pos : 1 ≤ S.ordVal D' (t_of D').1 := by
          dsimp only [t_of]; split_ifs with h
          · exact (exists_sep_pt_on_chart π a P hBa D' hBa' hPD').choose_spec.2
          · exact absurd ⟨hBa', hPD'⟩ h
        have hterm : -E' D' - S.ordVal D' y ≤ ((-E' D' - S.ordVal D' y).toNat : ℤ) * S.ordVal D' (t_of D').1 := by
          calc -E' D' - S.ordVal D' y ≤ ((-E' D' - S.ordVal D' y).toNat : ℤ) := Int.self_le_toNat _
            _ = ((-E' D' - S.ordVal D' y).toNat : ℤ) * 1 := (mul_one _).symm
            _ ≤ ((-E' D' - S.ordVal D' y).toNat : ℤ) * S.ordVal D' (t_of D').1 :=
              mul_le_mul_of_nonneg_left ht_pos (Nat.cast_nonneg _)
        have hge : -E' D' - S.ordVal D' y ≤ S.ordVal D' u.1 := by
          rw [hu_val, hprod_ord S_bad]; exact le_trans hterm (Finset.single_le_sum hnn hmem)
        omega
      · have hnot_in : D' ∉ (S.principalDiv y).support ∪ E'.support := fun hu_in =>
          hmem (Finset.mem_filter.mpr ⟨hu_in, hBa', hPD'⟩)
        have hord0 : S.ordVal D' y = 0 := by
          have h0 := Finsupp.notMem_support_iff.mp (fun h => hnot_in (Finset.mem_union_left _ h))
          rwa [S.principalDiv_apply hy0] at h0
        have hE0 : E' D' = 0 := Finsupp.notMem_support_iff.mp (fun h => hnot_in (Finset.mem_union_right _ h))
        have hunn : 0 ≤ S.ordVal D' u.1 := (ordVal_nonneg_iff S D' hu0).mpr (hBa' u.2)
        omega
private lemma chartEval_ker {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div) {x : K}
    (hx : chartSectPred π a E x)
    (h0 : ∀ P : chartZa π a hne, chartEvalAt π a hne E hx P = 0) :
    ∃ yD yC : K, chartSectPred π a (E - Finsupp.single D (1 : ℤ)) yD ∧
      chartSectPred π a (E - Finsupp.single C₀ (1 : ℤ)) yC ∧ x = yD + yC := by
  let I : Ideal (π.B a) :=
    { carrier := {b : π.B a | ∃ yD yC : K,
        chartSectPred π a (E - Finsupp.single D (1 : ℤ)) yD ∧
        chartSectPred π a (E - Finsupp.single C₀ (1 : ℤ)) yC ∧
        b.1 * x = yD + yC}
      add_mem' := by
        rintro b₁ b₂ ⟨yD₁, yC₁, hD₁, hC₁, h₁⟩ ⟨yD₂, yC₂, hD₂, hC₂, h₂⟩
        refine ⟨yD₁ + yD₂, yC₁ + yC₂, chartSectPred_add π a _ hD₁ hD₂,
          chartSectPred_add π a _ hC₁ hC₂, ?_⟩
        change (b₁.1 + b₂.1) * x = (yD₁ + yD₂) + (yC₁ + yC₂)
        rw [add_mul, h₁, h₂]; ring
      zero_mem' := ⟨0, 0, Or.inl rfl, Or.inl rfl, by simp⟩
      smul_mem' := by
        rintro r b ⟨yD, yC, hD, hC, h⟩
        refine ⟨r.1 * yD, r.1 * yC, chartSectPred_mul_B π a _ r hD,
          chartSectPred_mul_B π a _ r hC, ?_⟩
        change (r.1 * b.1) * x = r.1 * yD + r.1 * yC
        rw [mul_assoc, h, mul_add] }
  have hI_top : I = ⊤ := by
    by_contra hne_top
    obtain ⟨m, hm_max, hI_le⟩ := Ideal.exists_le_maximal I hne_top
    obtain ⟨P, hP_loc⟩ := π.closedPt_of_maximal_B a m hm_max
    have hBaP : π.B a ≤ P.1 := hP_loc.symm ▸ fun z hz => le_locSubalgebra _ m hz
    have hm_eq : m = (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom := by
      apply hm_max.eq_of_le (locSubalgebra_B_eq_closedPt π a P hBaP).1.ne_top
      intro z hz
      change (⟨z.1, hBaP z.2⟩ : P.1) ∈ maximalIdeal P.1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hnu := (mem_prime_iff_not_isUnit_locSubalgebra (π.B a) m z).mp hz
      apply hnu
      obtain ⟨u, hu'⟩ := hu
      exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : (P.1)ˣ).1.1, hP_loc ▸ (u⁻¹ : (P.1)ˣ).1.2⟩, Subtype.ext (by
        have h1 := congr_arg Subtype.val u.mul_inv
        change u.1.1 * (u⁻¹ : (P.1)ˣ).1.1 = 1 at h1
        have h2 : u.1.1 = z.1 := congr_arg Subtype.val hu'
        change z.1 * (u⁻¹ : (P.1)ˣ).1.1 = 1
        rw [← h2]; exact h1)⟩
    by_cases hPD : P.onDiv D
    · by_cases hPC : P.onDiv C₀
      · have hP_Za : P ∈ chartZa π a hne := Finset.mem_filter.mpr
          ⟨(SurfaceInter7000.finite_common_closedPt S hne).mem_toFinset.mpr ⟨hPD, hPC⟩, hBaP⟩
        have h0P : chartEvalAt π a hne E hx ⟨P, hP_Za⟩ = 0 := h0 ⟨P, hP_Za⟩
        unfold chartEvalAt at h0P
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at h0P
        obtain ⟨r₁, r₂, hr12⟩ := h0P
        let y₁ : K := r₁.1 * (localEq S P D).1 * localDivEq S P E
        let y₂ : K := r₂.1 * (localEq S P C₀).1 * localDivEq S P E
        have hx_split : x = y₁ + y₂ := by
          have hv := congr_arg Subtype.val hr12
          change r₁.1 * (localEq S P D).1 + r₂.1 * (localEq S P C₀).1 = x / localDivEq S P E at hv
          have hneL := localDivEq_ne_zero S P E
          calc x = (x / localDivEq S P E) * localDivEq S P E := (div_mul_cancel₀ _ hneL).symm
            _ = (r₁.1 * (localEq S P D).1 + r₂.1 * (localEq S P C₀).1) * localDivEq S P E := by rw [hv]
            _ = y₁ + y₂ := add_mul _ _ _
        have hy₁_P : y₁ = 0 ∨ ∀ D', P.onDiv D' → -(E - Finsupp.single D (1 : ℤ)) D' ≤ S.ordVal D' y₁ := by
          by_cases hy10 : y₁ = 0; · exact Or.inl hy10
          · right; intro D' hPD'
            have hr10 : r₁.1 ≠ 0 := fun h0 => hy10 (by simp [y₁, h0])
            have hord_r1 : 0 ≤ S.ordVal D' r₁.1 := (ordVal_nonneg_iff S D' hr10).mpr (hPD' r₁.2)
            rw [show y₁ = r₁.1 * ((localEq S P D).1 * localDivEq S P E) from by dsimp only [y₁]; ring,
              ordVal_mul S D' hr10 (mul_ne_zero (localEq_val_ne_zero S P D) (localDivEq_ne_zero S P E)),
              ordVal_mul S D' (localEq_val_ne_zero S P D) (localDivEq_ne_zero S P E),
              ordVal_localDivEq S P E D' hPD', Finsupp.sub_apply, Finsupp.single_apply]
            by_cases hEq : D = D'
            · subst hEq; simp only [↓reduceIte]; rw [ordVal_localEq_self S P D hPD']; omega
            · simp only [hEq, ↓reduceIte]; rw [ordVal_localEq_ne S P hPD' hEq]; omega
        have hy₂_P : y₂ = 0 ∨ ∀ D', P.onDiv D' → -(E - Finsupp.single C₀ (1 : ℤ)) D' ≤ S.ordVal D' y₂ := by
          by_cases hy20 : y₂ = 0; · exact Or.inl hy20
          · right; intro D' hPD'
            have hr20 : r₂.1 ≠ 0 := fun h0 => hy20 (by simp [y₂, h0])
            have hord_r2 : 0 ≤ S.ordVal D' r₂.1 := (ordVal_nonneg_iff S D' hr20).mpr (hPD' r₂.2)
            rw [show y₂ = r₂.1 * ((localEq S P C₀).1 * localDivEq S P E) from by dsimp only [y₂]; ring,
              ordVal_mul S D' hr20 (mul_ne_zero (localEq_val_ne_zero S P C₀) (localDivEq_ne_zero S P E)),
              ordVal_mul S D' (localEq_val_ne_zero S P C₀) (localDivEq_ne_zero S P E),
              ordVal_localDivEq S P E D' hPD', Finsupp.sub_apply, Finsupp.single_apply]
            by_cases hEq : C₀ = D'
            · subst hEq; simp only [↓reduceIte]; rw [ordVal_localEq_self S P C₀ hPD']; omega
            · simp only [hEq, ↓reduceIte]; rw [ordVal_localEq_ne S P hPD' hEq]; omega
        obtain ⟨u₁, hu₁_not, hu₁_mem⟩ := exists_clear_outside_pt π a P hBaP (E - Finsupp.single D 1) y₁ hy₁_P
        obtain ⟨u₂, hu₂_not, hu₂_mem⟩ := exists_clear_outside_pt π a P hBaP (E - Finsupp.single C₀ 1) y₂ hy₂_P
        have hu12_I : u₁ * u₂ ∈ I := by
          refine ⟨u₂.1 * (u₁.1 * y₁), u₁.1 * (u₂.1 * y₂),
            chartSectPred_mul_B π a _ u₂ hu₁_mem, chartSectPred_mul_B π a _ u₁ hu₂_mem, ?_⟩
          change (u₁.1 * u₂.1) * x = u₂.1 * (u₁.1 * y₁) + u₁.1 * (u₂.1 * y₂)
          rw [hx_split]; ring
        have hu12_m : u₁ * u₂ ∈ m := hI_le hu12_I
        rcases hm_max.isPrime.mem_or_mem hu12_m with h1 | h2
        · exact hu₁_not (show u₁ ∈ (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ h1)
        · exact hu₂_not (show u₂ ∈ (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ h2)
      · by_cases hBaC : π.B a ≤ C₀.1
        · obtain ⟨t, ht_not, ht_pos⟩ := exists_sep_pt_on_chart π a P hBaP C₀ hBaC hPC
          have ht_I : t ∈ I := by
            refine ⟨0, t.1 * x, Or.inl rfl, ?_, by simp⟩
            by_cases htx0 : t.1 * x = 0
            · exact Or.inl htx0
            · right; intro D' hBa'
              have ht0 : t.1 ≠ 0 := left_ne_zero_of_mul htx0
              have hx0 : x ≠ 0 := right_ne_zero_of_mul htx0
              rw [ordVal_mul S D' ht0 hx0, Finsupp.sub_apply, Finsupp.single_apply]
              have hx_ord := hx.resolve_left hx0 D' hBa'
              by_cases hEq : C₀ = D'
              · subst hEq; simp only [↓reduceIte]; omega
              · simp only [hEq, ↓reduceIte]
                have hnn := (ordVal_nonneg_iff S D' ht0).mpr (hBa' t.2); omega
          exact ht_not (show t ∈ (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ hI_le ht_I)
        · have h1_I : (1 : π.B a) ∈ I := by
            refine ⟨0, x, Or.inl rfl, hx.imp id fun h D' hBa' => ?_, by simp⟩
            have hneC : C₀ ≠ D' := fun hEq => hBaC (hEq ▸ hBa')
            rw [Finsupp.sub_apply, Finsupp.single_apply]; simp only [hneC, ↓reduceIte, sub_zero]
            exact h D' hBa'
          exact hm_max.isPrime.one_notMem (hI_le h1_I)
    · by_cases hBaD : π.B a ≤ D.1
      · obtain ⟨t, ht_not, ht_pos⟩ := exists_sep_pt_on_chart π a P hBaP D hBaD hPD
        have ht_I : t ∈ I := by
          refine ⟨t.1 * x, 0, ?_, Or.inl rfl, by simp⟩
          by_cases htx0 : t.1 * x = 0
          · exact Or.inl htx0
          · right; intro D' hBa'
            have ht0 : t.1 ≠ 0 := left_ne_zero_of_mul htx0
            have hx0 : x ≠ 0 := right_ne_zero_of_mul htx0
            rw [ordVal_mul S D' ht0 hx0, Finsupp.sub_apply, Finsupp.single_apply]
            have hx_ord := hx.resolve_left hx0 D' hBa'
            by_cases hEq : D = D'
            · subst hEq; simp only [↓reduceIte]; omega
            · simp only [hEq, ↓reduceIte]
              have hnn := (ordVal_nonneg_iff S D' ht0).mpr (hBa' t.2); omega
        exact ht_not (show t ∈ (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ hI_le ht_I)
      · have h1_I : (1 : π.B a) ∈ I := by
          refine ⟨x, 0, hx.imp id fun h D' hBa' => ?_, Or.inl rfl, by simp⟩
          have hneD : D ≠ D' := fun hEq => hBaD (hEq ▸ hBa')
          rw [Finsupp.sub_apply, Finsupp.single_apply]; simp only [hneD, ↓reduceIte, sub_zero]
          exact h D' hBa'
        exact hm_max.isPrime.one_notMem (hI_le h1_I)
  obtain ⟨yD, yC, hD, hC, h1⟩ := (Ideal.eq_top_iff_one I).mp hI_top
  rw [OneMemClass.coe_one, one_mul] at h1
  exact ⟨yD, yC, hD, hC, h1⟩
private lemma chartEval_surj {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div)
    (v : (P : chartZa π a hne) → LocalQuot S P.1 D C₀) :
    ∃ x : K, ∃ hx : chartSectPred π a E x, ∀ P : chartZa π a hne, chartEvalAt π a hne E hx P = v P := by
  let Za := chartZa π a hne
  have hZa_on : ∀ P : Za, P.1.onDiv D ∧ P.1.onDiv C₀ ∧ π.B a ≤ P.1.1 := fun P => by
    have h1 := Finset.mem_filter.mp P.2
    have h2 := (SurfaceInter7000.finite_common_closedPt S hne).mem_toFinset.mp h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  have hhit : ∀ (P₀ : Za), ∃ x : K, ∃ hx : chartSectPred π a E x,
      ∀ P : Za, chartEvalAt π a hne E hx P = if h : P = P₀ then h ▸ v P₀ else 0 := by
    intro P₀
    have hBa₀ : π.B a ≤ P₀.1.1 := (hZa_on P₀).2.2
    obtain ⟨hm₀_max, hP₀_loc⟩ := locSubalgebra_B_eq_closedPt π a P₀.1 hBa₀
    let m₀ : Ideal (π.B a) := (maximalIdeal P₀.1.1).comap (Subalgebra.inclusion hBa₀).toRingHom
    obtain ⟨a_loc, ha_loc⟩ := Ideal.Quotient.mk_surjective (v P₀)
    have ha_mem : a_loc.1 ∈ locSubalgebra (π.B a) m₀ := hP₀_loc ▸ a_loc.2
    obtain ⟨p, q, hq_not, ha_eq⟩ := ha_mem
    have hq0 : q.1 ≠ 0 := fun h0 => hq_not (by rw [show q = 0 from Subtype.ext h0]; exact m₀.zero_mem)
    have hz0_P₀ : p.1 * localDivEq S P₀.1 E = 0 ∨
        ∀ D', P₀.1.onDiv D' → -E D' ≤ S.ordVal D' (p.1 * localDivEq S P₀.1 E) := by
      by_cases h0 : p.1 * localDivEq S P₀.1 E = 0; · exact Or.inl h0
      · right; intro D' hPD'
        have hp0 : p.1 ≠ 0 := left_ne_zero_of_mul h0
        rw [ordVal_mul S D' hp0 (localDivEq_ne_zero S P₀.1 E), ordVal_localDivEq S P₀.1 E D' hPD']
        have hnn : 0 ≤ S.ordVal D' p.1 := (ordVal_nonneg_iff S D' hp0).mpr ((le_trans hBa₀ hPD') p.2)
        omega
    obtain ⟨u₁, hu₁_not, hu₁_mem⟩ := exists_clear_outside_pt π a P₀.1 hBa₀ E (p.1 * localDivEq S P₀.1 E) hz0_P₀
    have hsep_other : ∀ P : Za, P ≠ P₀ →
        ∃ s : π.B a, (⟨s.1, (hZa_on P).2.2 s.2⟩ : P.1.1) ∈ maximalIdeal P.1.1 ∧ s ∉ m₀ := fun P hneP => by
      obtain ⟨hmP_max, hP_loc⟩ := locSubalgebra_B_eq_closedPt π a P.1 (hZa_on P).2.2
      let mP : Ideal (π.B a) := (maximalIdeal P.1.1).comap (Subalgebra.inclusion (hZa_on P).2.2).toRingHom
      have hnot_le : ¬ mP ≤ m₀ := fun hle => hneP (Subtype.ext (Subtype.ext (by
        have heq_m : mP = m₀ := hmP_max.eq_of_le hm₀_max.ne_top hle
        rw [hP_loc, hP₀_loc]; ext z
        change (∃ r s : π.B a, s ∉ mP ∧ z = r.1 / s.1) ↔ (∃ r s : π.B a, s ∉ m₀ ∧ z = r.1 / s.1)
        rw [heq_m])))
      have ⟨s, hs1, hs2⟩ : ∃ s, s ∈ mP ∧ s ∉ m₀ := by
        by_contra hall; push Not at hall; exact hnot_le hall
      exact ⟨s, hs1, hs2⟩
    let s_of : Za → π.B a := fun P => if h : P ≠ P₀ then (hsep_other P h).choose else 1
    let u₂ : π.B a := ∏ P ∈ (Finset.univ : Finset Za).erase P₀, (s_of P) ^ (localInter S P.1 D C₀)
    have hu₂_not : u₂ ∉ m₀ := by
      have hpr : ∀ T : Finset Za, (∏ P ∈ T, (s_of P) ^ (localInter S P.1 D C₀)) ∉ m₀ := fun T => by
        induction T using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact hm₀_max.isPrime.one_notMem
        | insert P T hP ih =>
          rw [Finset.prod_insert hP]
          have hs_not : s_of P ∉ m₀ := by
            dsimp only [s_of]; split_ifs with h
            · exact (hsep_other P h).choose_spec.2
            · exact hm₀_max.isPrime.one_notMem
          exact fun hm => (hm₀_max.isPrime.mem_or_mem hm).elim
            (fun hp => hs_not (hm₀_max.isPrime.mem_of_pow_mem _ hp)) ih
      exact hpr _
    let v₀ : π.B a := q * u₁ * u₂
    have hv₀_not : v₀ ∉ m₀ := fun hm => by
      rcases hm₀_max.isPrime.mem_or_mem hm with hqu | hu2
      · rcases hm₀_max.isPrime.mem_or_mem hqu with hq | hu1
        · exact hq_not hq
        · exact hu₁_not hu1
      · exact hu₂_not hu2
    let c : C := P₀.1.ev ⟨v₀.1, hBa₀ v₀.2⟩
    have hc0 : c ≠ 0 := fun h0 => hv₀_not ((ClosedPt.ev_eq_zero_iff P₀.1 ⟨v₀.1, hBa₀ v₀.2⟩).mp h0)
    let w : π.B a := 1 - algebraMap C (π.B a) c⁻¹ * v₀
    have hw_m₀ : (⟨w.1, hBa₀ w.2⟩ : P₀.1.1) ∈ maximalIdeal P₀.1.1 := by
      rw [← ClosedPt.ev_eq_zero_iff]
      have hweq : (⟨w.1, hBa₀ w.2⟩ : P₀.1.1) = 1 - algebraMap C P₀.1.1 c⁻¹ * ⟨v₀.1, hBa₀ v₀.2⟩ :=
        Subtype.ext rfl
      rw [hweq, map_sub, map_one, map_mul, ClosedPt.ev_algebraMap, inv_mul_cancel₀ hc0, sub_self]
    let N₀ := localInter S P₀.1 D C₀
    let v' : π.B a := algebraMap C (π.B a) c⁻¹ * ∑ j ∈ Finset.range N₀, w ^ j
    have hv'v : v' * v₀ = 1 - w ^ N₀ := by
      have h1 : (∑ j ∈ Finset.range N₀, w ^ j) * (1 - w) = 1 - w ^ N₀ := by
        have := geom_sum_mul w N₀; linear_combination -this
      have h1w : 1 - w = algebraMap C (π.B a) c⁻¹ * v₀ := by dsimp only [w]; ring
      calc v' * v₀ = (∑ j ∈ Finset.range N₀, w ^ j) * (algebraMap C (π.B a) c⁻¹ * v₀) := by dsimp only [v']; ring
        _ = (∑ j ∈ Finset.range N₀, w ^ j) * (1 - w) := by rw [← h1w]
        _ = 1 - w ^ N₀ := h1
    let y : K := (v' * u₂).1 * (u₁.1 * (p.1 * localDivEq S P₀.1 E))
    have hy_mem : chartSectPred π a E y := chartSectPred_mul_B π a E (v' * u₂) hu₁_mem
    refine ⟨y, hy_mem, fun P => ?_⟩
    by_cases hEqP : P = P₀
    · subst hEqP; simp only [↓reduceDIte]; rw [← ha_loc]
      unfold chartEvalAt
      rw [Ideal.Quotient.eq]
      have hdiff : (⟨y / localDivEq S P.1 E, div_localDivEq_mem π a P.1 hBa₀ E hy_mem⟩ : P.1.1) - a_loc =
          -((⟨w.1, hBa₀ w.2⟩ : P.1.1) ^ N₀ * a_loc) := Subtype.ext (by
        have hv'v_val : v'.1 * (q.1 * u₁.1 * u₂.1) = 1 - w.1 ^ N₀ := congr_arg Subtype.val hv'v
        have hL0 := localDivEq_ne_zero S P.1 E
        change ((v'.1 * u₂.1) * (u₁.1 * (p.1 * localDivEq S P.1 E))) / localDivEq S P.1 E - a_loc.1 =
          -(w.1 ^ N₀ * a_loc.1)
        rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, div_self hL0, mul_one, ha_eq]
        have hmul : (v'.1 * u₂.1) * (u₁.1 * p.1) = (v'.1 * (q.1 * u₁.1 * u₂.1)) * (p.1 / q.1) := by
          field_simp [hq0]
        rw [hmul, hv'v_val]; ring)
      rw [hdiff]
      exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ ((localQuot_props S P.1 hne).2.2 ⟨w.1, hBa₀ w.2⟩ hw_m₀))
    · simp only [hEqP, ↓reduceDIte]
      unfold chartEvalAt
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hBaP := (hZa_on P).2.2
      have hz_mem : (v'.1 * (u₁.1 * (p.1 * localDivEq S P₀.1 E))) / localDivEq S P.1 E ∈ P.1.1 :=
        div_localDivEq_mem π a P.1 hBaP E (chartSectPred_mul_B π a E v' hu₁_mem)
      have hfac : (⟨y / localDivEq S P.1 E, div_localDivEq_mem π a P.1 hBaP E hy_mem⟩ : P.1.1) =
          ⟨u₂.1, hBaP u₂.2⟩ * ⟨(v'.1 * (u₁.1 * (p.1 * localDivEq S P₀.1 E))) / localDivEq S P.1 E, hz_mem⟩ :=
        Subtype.ext (by change ((v'.1 * u₂.1) * _) / _ = u₂.1 * ((v'.1 * _) / _); ring)
      rw [hfac]
      have hu₂_in : (⟨u₂.1, hBaP u₂.2⟩ : P.1.1) ∈ Ideal.span ({localEq S P.1 D, localEq S P.1 C₀} : Set P.1.1) := by
        have hmemP : P ∈ (Finset.univ : Finset Za).erase P₀ := Finset.mem_erase.mpr ⟨hEqP, Finset.mem_univ P⟩
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun Q : Za => (s_of Q) ^ (localInter S Q.1 D C₀)) hmemP
        have hval : (⟨u₂.1, hBaP u₂.2⟩ : P.1.1) =
            (⟨(s_of P).1, hBaP (s_of P).2⟩ : P.1.1) ^ (localInter S P.1 D C₀) * ⟨k.1, hBaP k.2⟩ :=
          Subtype.ext (by
            have := congr_arg Subtype.val hk
            dsimp only [u₂]
            simpa using this)
        rw [hval]
        have hs_mP : (⟨(s_of P).1, hBaP (s_of P).2⟩ : P.1.1) ∈ maximalIdeal P.1.1 := by
          dsimp only [s_of]; split_ifs with h
          · exact (hsep_other P h).choose_spec.1
          · exact absurd hEqP h
        exact Ideal.mul_mem_right _ _ ((localQuot_props S P.1 hne).2.2 _ hs_mP)
      exact Ideal.mul_mem_right _ _ hu₂_in
  have hsum : ∀ T : Finset Za, ∃ x : K, ∃ hx : chartSectPred π a E x,
      ∀ P : Za, chartEvalAt π a hne E hx P = if P ∈ T then v P else 0 := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨0, Or.inl rfl, fun P => ?_⟩
      simp only [Finset.notMem_empty, ↓reduceIte]
      unfold chartEvalAt
      rw [Ideal.Quotient.eq_zero_iff_mem]
      convert Ideal.zero_mem _ using 1; apply Subtype.ext; exact zero_div _
    | insert P₀ T hP₀ ih =>
      obtain ⟨x₀, hx₀, hev₀⟩ := hhit P₀
      obtain ⟨xT, hxT, hevT⟩ := ih
      have hadd := chartSectPred_add π a E hx₀ hxT
      refine ⟨x₀ + xT, hadd, fun P => ?_⟩
      have hev_add : chartEvalAt π a hne E hadd P =
          chartEvalAt π a hne E hx₀ P + chartEvalAt π a hne E hxT P := by
        unfold chartEvalAt
        rw [← map_add]; congr 1; apply Subtype.ext; exact add_div _ _ _
      rw [hev_add, hev₀ P, hevT P]
      by_cases hEq : P = P₀
      · subst hEq; simp [hP₀]
      · simp [Finset.mem_insert, hEq]
  obtain ⟨x, hx, hev⟩ := hsum Finset.univ
  exact ⟨x, hx, fun P => by simpa using hev P⟩
private lemma chartSkyscraperEquiv {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3)
    {R : Type*} [CommRing R] [Algebra C R] (toB : R →+* π.B a)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div)
    (M : S.Div → Type _) [∀ E', AddCommGroup (M E')] [∀ E', Module C (M E')]
    [∀ E', Module R (M E')] [∀ E', IsScalarTower C R (M E')]
    (toK : ∀ E', M E' → K)
    (hpred : ∀ E' (m : M E'), chartSectPred π a E' (toK E' m))
    (hofK : ∀ E' (x : K), chartSectPred π a E' x → ∃ m : M E', toK E' m = x)
    (hinjK : ∀ E', Function.Injective (toK E'))
    (hadd : ∀ E' (m₁ m₂ : M E'), toK E' (m₁ + m₂) = toK E' m₁ + toK E' m₂)
    (hneg : ∀ E' (m : M E'), toK E' (-m) = -(toK E' m))
    (hsub : ∀ E' (m₁ m₂ : M E'), toK E' (m₁ - m₂) = toK E' m₁ - toK E' m₂)
    (hsmulC : ∀ E' (c : C) (m : M E'), toK E' (c • m) = algebraMap C K c * toK E' m)
    (hsmulR : ∀ E' (r : R) (m : M E'), toK E' (r • m) = (toB r).1 * toK E' m)
    (incC : ∀ E', M (E' - Finsupp.single C₀ (1 : ℤ)) →ₗ[R] M E')
    (hincC : ∀ E' m, toK E' (incC E' m) = toK _ m)
    (incD : M (E - Finsupp.single D (1 : ℤ)) →ₗ[R] M E)
    (hincD : ∀ m, toK E (incD m) = toK _ m)
    (incQ : (M (E - Finsupp.single D (1 : ℤ)) ⧸ LinearMap.range (incC (E - Finsupp.single D (1 : ℤ)))) →ₗ[R]
      (M E ⧸ LinearMap.range (incC E)))
    (hincQ : ∀ m, incQ (Submodule.Quotient.mk m) = Submodule.Quotient.mk (incD m)) :
    ∃ e : ((M E ⧸ LinearMap.range (incC E)) ⧸ LinearMap.range incQ) ≃ₗ[C]
            (P : chartZa π a hne) → LocalQuot S P.1 D C₀,
      ∀ (r : R) (q : (M E ⧸ LinearMap.range (incC E)) ⧸ LinearMap.range incQ) (P : chartZa π a hne),
        e (r • q) P = (⟨(toB r).1, (Finset.mem_filter.mp P.2).2 (toB r).2⟩ : P.1.1) • e q P := by
  let Za := chartZa π a hne
  have hZa_on : ∀ P : Za, P.1.onDiv D ∧ P.1.onDiv C₀ ∧ π.B a ≤ P.1.1 := fun P => by
    have h1 := Finset.mem_filter.mp P.2
    have h2 := (SurfaceInter7000.finite_common_closedPt S hne).mem_toFinset.mp h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  let ev0 : M E →ₗ[C] (P : Za) → LocalQuot S P.1 D C₀ :=
    { toFun := fun m P => chartEvalAt π a hne E (hpred E m) P
      map_add' := fun x y => funext fun P => by
        unfold chartEvalAt
        rw [Pi.add_apply, ← map_add]; congr 1; apply Subtype.ext
        change toK E (x + y) / localDivEq S P.1 E = toK E x / localDivEq S P.1 E + toK E y / localDivEq S P.1 E
        rw [hadd, add_div]
      map_smul' := fun c x => funext fun P => by
        unfold chartEvalAt
        let I_P : Ideal P.1.1 := Ideal.span ({localEq S P.1 D, localEq S P.1 C₀} : Set P.1.1)
        let y_P : P.1.1 := ⟨toK E x / localDivEq S P.1 E, div_localDivEq_mem π a P.1 (hZa_on P).2.2 E (hpred E x)⟩
        change Ideal.Quotient.mk I_P _ = Ideal.Quotient.mk I_P (c • y_P)
        congr 1; apply Subtype.ext
        rw [Subalgebra.coe_smul, Algebra.smul_def]
        change toK E (c • x) / localDivEq S P.1 E = algebraMap C K c * (toK E x / localDivEq S P.1 E)
        rw [hsmulC, mul_div_assoc] }
  have hev0_smul : ∀ (r : R) (m : M E) (P : Za),
      ev0 (r • m) P = (⟨(toB r).1, (hZa_on P).2.2 (toB r).2⟩ : P.1.1) • ev0 m P := fun r m P => by
    change chartEvalAt π a hne E (hpred E (r • m)) P = _
    unfold chartEvalAt
    change Ideal.Quotient.mk (Ideal.span ({localEq S P.1 D, localEq S P.1 C₀} : Set P.1.1)) _ =
      Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
    rw [← map_mul]; congr 1; apply Subtype.ext
    change toK E (r • m) / localDivEq S P.1 E = (toB r).1 * (toK E m / localDivEq S P.1 E)
    rw [hsmulR, mul_div_assoc]
  have hev0_C : ∀ m : M (E - Finsupp.single C₀ 1), ev0 (incC E m) = 0 := fun m => funext fun P => by
    change chartEvalAt π a hne E (hpred E (incC E m)) P = 0
    unfold chartEvalAt
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hsp := div_localDivEq_mem_span π a P.1 (hZa_on P).2.2 E C₀ (hZa_on P).2.1
      (hincC E m ▸ hpred _ m) (div_localDivEq_mem π a P.1 (hZa_on P).2.2 E (hpred E (incC E m)))
    exact Ideal.span_mono (by simp) hsp
  have hev0_D : ∀ m : M (E - Finsupp.single D 1), ev0 (incD m) = 0 := fun m => funext fun P => by
    change chartEvalAt π a hne E (hpred E (incD m)) P = 0
    unfold chartEvalAt
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hsp := div_localDivEq_mem_span π a P.1 (hZa_on P).2.2 E D (hZa_on P).1
      (hincD m ▸ hpred _ m) (div_localDivEq_mem π a P.1 (hZa_on P).2.2 E (hpred E (incD m)))
    exact Ideal.span_mono (by simp) hsp
  let p₁ : Submodule R (M E) := LinearMap.range (incC E)
  let Q₁ := M E ⧸ p₁
  let p₂ : Submodule R Q₁ := LinearMap.range incQ
  let Q₂ := Q₁ ⧸ p₂
  let ev1Add : Q₁ →+ ((P : Za) → LocalQuot S P.1 D C₀) :=
    QuotientAddGroup.lift p₁.toAddSubgroup ev0.toAddMonoidHom (by
      rintro _ ⟨m, rfl⟩; exact hev0_C m)
  let ev1 : Q₁ →ₗ[C] (P : Za) → LocalQuot S P.1 D C₀ :=
    { toFun := ev1Add
      map_add' := ev1Add.map_add
      map_smul' := fun c q => by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective p₁ q
        change ev0 (c • m) = c • ev0 m; exact ev0.map_smul c m }
  let evAdd : Q₂ →+ ((P : Za) → LocalQuot S P.1 D C₀) :=
    QuotientAddGroup.lift p₂.toAddSubgroup ev1.toAddMonoidHom (by
      rintro _ ⟨q, rfl⟩
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (incC (E - Finsupp.single D 1))) q
      rw [hincQ]
      exact hev0_D m)
  let ev : Q₂ →ₗ[C] (P : Za) → LocalQuot S P.1 D C₀ :=
    { toFun := evAdd
      map_add' := evAdd.map_add
      map_smul' := fun c q => by
        obtain ⟨q1, rfl⟩ := Submodule.Quotient.mk_surjective p₂ q
        change ev1 (c • q1) = c • ev1 q1; exact ev1.map_smul c q1 }
  have hev_mk : ∀ m : M E, ev (p₂.mkQ (p₁.mkQ m)) = ev0 m := fun _ => rfl
  have hev_smul : ∀ (r : R) (q : Q₂) (P : Za),
      ev (r • q) P = (⟨(toB r).1, (hZa_on P).2.2 (toB r).2⟩ : P.1.1) • ev q P := fun r q P => by
    obtain ⟨q1, rfl⟩ := Submodule.Quotient.mk_surjective p₂ q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective p₁ q1
    exact hev0_smul r m P
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨q1, rfl⟩ := Submodule.Quotient.mk_surjective p₂ q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective p₁ q1
    change ev (p₂.mkQ (p₁.mkQ m)) = 0 at hq
    rw [hev_mk] at hq
    obtain ⟨yD, yC, hD, hC, hsplit⟩ := chartEval_ker π a hne E (hpred E m) (fun P => congr_fun hq P)
    obtain ⟨mD, hmD⟩ := hofK _ yD hD
    obtain ⟨mC, hmC⟩ := hofK _ yC hC
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨Submodule.Quotient.mk mD, ?_⟩
    rw [hincQ, Submodule.Quotient.eq]
    refine ⟨-mC, hinjK E ?_⟩
    rw [hincC, hneg, hsub, hincD, hmD, hmC, hsplit]; ring
  have hev_surj : Function.Surjective ev := by
    intro v
    obtain ⟨x, hx, hv⟩ := chartEval_surj π a hne E v
    obtain ⟨m, hm⟩ := hofK E x hx
    refine ⟨p₂.mkQ (p₁.mkQ m), funext fun P => ?_⟩
    rw [hev_mk, ← hv P]
    change chartEvalAt π a hne E (hpred E m) P = chartEvalAt π a hne E hx P
    unfold chartEvalAt
    congr 1; apply Subtype.ext
    change toK E m / localDivEq S P.1 E = x / localDivEq S P.1 E
    rw [hm]
  exact ⟨LinearEquiv.ofBijective ev ⟨hev_inj, hev_surj⟩, hev_smul⟩
private lemma TSheaf_chart0_equiv {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div) :
    ∃ e0 : (TSheaf π C₀ D E).M0 ≃ₗ[C] (P : chartZa π 0 hne) → LocalQuot S P.1 D C₀,
      ∀ (r : A0 C) (q : (TSheaf π C₀ D E).M0) (P : chartZa π 0 hne),
        e0 (r • q) P = (⟨laurEmbed π r.1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩ : P.1.1) • e0 q P := by
  let toB0 : A0 C →+* π.B 0 :=
    { toFun := fun r => ⟨laurEmbed π r.1, π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  exact chartSkyscraperEquiv π 0 toB0 hne E
    (fun E' => (OSheaf π E').M0) (fun _ m => m.1.val) (fun _ m => m.2)
    (fun _ x hx => ⟨⟨⟨x⟩, hx⟩, rfl⟩) (fun _ _ _ h => Subtype.ext (KOver.ext h))
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun E' => (incDivHom π E' C₀).f0) (fun _ _ => rfl)
    (incDivHom π E D).f0 (fun _ => rfl) (incQHom π C₀ D E).f0 (fun _ => rfl)
private lemma TSheaf_chart1_equiv {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div) :
    ∃ e1 : (TSheaf π C₀ D E).M1 ≃ₗ[C] (P : chartZa π 1 hne) → LocalQuot S P.1 D C₀,
      ∀ (r : A1 C) (q : (TSheaf π C₀ D E).M1) (P : chartZa π 1 hne),
        e1 (r • q) P = (⟨laurEmbed π r.1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 1 (laurEmbed_A1_le_P1 π r.2))⟩ : P.1.1) • e1 q P := by
  let toB1 : A1 C →+* π.B 1 :=
    { toFun := fun r => ⟨laurEmbed π r.1, π.P_le_B 1 (laurEmbed_A1_le_P1 π r.2)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  exact chartSkyscraperEquiv π 1 toB1 hne E
    (fun E' => (OSheaf π E').M1) (fun _ m => m.1.val) (fun _ m => m.2)
    (fun _ x hx => ⟨⟨⟨x⟩, hx⟩, rfl⟩) (fun _ _ _ h => Subtype.ext (KOver.ext h))
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun E' => (incDivHom π E' C₀).f1) (fun _ _ => rfl)
    (incDivHom π E D).f1 (fun _ => rfl) (incQHom π C₀ D E).f1 (fun _ => rfl)
private lemma TSheaf_chart2_equiv {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div) :
    ∃ e2 : (TSheaf π C₀ D E).M2 ≃ₗ[C] (P : chartZa π 2 hne) → LocalQuot S P.1 D C₀,
      ∀ (r : A2 C) (q : (TSheaf π C₀ D E).M2) (P : chartZa π 2 hne),
        e2 (r • q) P = (⟨laurEmbed π r.1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 2 (laurEmbed_A2_le_P2 π r.2))⟩ : P.1.1) • e2 q P := by
  let toB2 : A2 C →+* π.B 2 :=
    { toFun := fun r => ⟨laurEmbed π r.1, π.P_le_B 2 (laurEmbed_A2_le_P2 π r.2)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  exact chartSkyscraperEquiv π 2 toB2 hne E
    (fun E' => (OSheaf π E').M2) (fun _ m => m.1.val) (fun _ m => m.2)
    (fun _ x hx => ⟨⟨⟨x⟩, hx⟩, rfl⟩) (fun _ _ _ h => Subtype.ext (KOver.ext h))
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun E' => (incDivHom π E' C₀).f2) (fun _ _ => rfl)
    (incDivHom π E D).f2 (fun _ => rfl) (incQHom π C₀ D E).f2 (fun _ => rfl)
private def mulEndLocal {S : SmoothProjSurface C K} {C₀ D : S.toProjModel.PrimeDiv}
    (P : S.toProjModel.ClosedPt) (w : P.1) : LocalQuot S P D C₀ →ₗ[C] LocalQuot S P D C₀ where
  toFun q := w • q
  map_add' _ _ := smul_add _ _ _
  map_smul' c q := by change w • (c • q) = c • (w • q); rw [smul_comm]
private lemma mulEndLocal_pow {S : SmoothProjSurface C K} {C₀ D : S.toProjModel.PrimeDiv}
    (P : S.toProjModel.ClosedPt) (w : P.1) (k : ℕ) (q : LocalQuot S P D C₀) :
    ((mulEndLocal (C₀ := C₀) (D := D) P w) ^ k) q = (w ^ k) • q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_smul]; rfl
private lemma mulEndLocal_bij {S : SmoothProjSurface C K} {C₀ D : S.toProjModel.PrimeDiv}
    (P : S.toProjModel.ClosedPt) (w : P.1) (hu : IsUnit w) :
    Function.Bijective (mulEndLocal (C₀ := C₀) (D := D) P w) := by
  obtain ⟨u, rfl⟩ := hu
  refine ⟨fun x y h => ?_, fun y => ⟨(u⁻¹ : (P.1)ˣ).1 • y, ?_⟩⟩
  · calc x = (u⁻¹ : (P.1)ˣ).1 • ((u : P.1) • x) := by rw [smul_smul, Units.inv_mul, one_smul]
      _ = (u⁻¹ : (P.1)ˣ).1 • ((u : P.1) • y) := congr_arg _ h
      _ = y := by rw [smul_smul, Units.inv_mul, one_smul]
  · change (u : P.1) • ((u⁻¹ : (P.1)ˣ).1 • y) = y; rw [smul_smul, Units.mul_inv, one_smul]
private lemma mulEndLocal_nil {S : SmoothProjSurface C K} {C₀ D : S.toProjModel.PrimeDiv}
    (hne : D ≠ C₀) (P : S.toProjModel.ClosedPt) (w : P.1) (hnu : ¬ IsUnit w) :
    ∃ k : ℕ, ∀ q : LocalQuot S P D C₀, ((mulEndLocal (C₀ := C₀) (D := D) P w) ^ k) q = 0 := by
  refine ⟨localInter S P D C₀, fun q => ?_⟩
  rw [mulEndLocal_pow]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk _ (w ^ localInter S P D C₀ * x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right x _ ((localQuot_props S P hne).2.2 w ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
private lemma skyscraper_overlap_01 {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (F : P2Coh C)
    (e0 : F.M0 ≃ₗ[C] (P : chartZa π 0 hne) → LocalQuot S P.1 D C₀)
    (he0 : ∀ (r : A0 C) (q : F.M0) (P : chartZa π 0 hne),
      e0 (r • q) P = (⟨laurEmbed π r.1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩ : P.1.1) • e0 q P) :
    ∃ e01 : F.M01 ≃ₗ[C] (P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1}) → LocalQuot S P.1.1 D C₀,
      (∀ (x : F.M0) (P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1}), e01 (F.r0_01 x) P = e0 x P.1) ∧
      (∀ (n : ℕ) (y : F.M01) (P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1}),
        e01 (((inc0_01 (C := C)).toRingHom uA0) ^ n • y) P =
          ((mulEndLocal (C₀ := C₀) (D := D) P.1.1
            ⟨π.y 1 / π.y 0, (Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))⟩) ^ n) (e01 y P)) := by
  have huA0_val : laurEmbed π (uA0 (C := C)).1 = π.y 1 / π.y 0 := by
    change laurEmbed π (mon C 1 0) = π.y 1 / π.y 0; rw [laurEmbed_mon, zpow_one, zpow_zero, mul_one]; rfl
  exact isAwayLoc_pi_equiv (uUnit01 (C := C)).isUnit F.loc0_01
    (fun P : chartZa π 0 hne => LocalQuot S P.1 D C₀) e0
    (fun P => mulEndLocal P.1 ⟨π.y 1 / π.y 0, (Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))⟩)
    (fun x P => (he0 uA0 x P).trans (congr_arg (fun w : P.1.1 => w • e0 x P) (Subtype.ext huA0_val)))
    (fun P : chartZa π 0 hne => π.B 1 ≤ P.1.1)
    (fun P hP => mulEndLocal_bij P.1 _ ((ratio_y_isUnit_iff_B_le π 0 1 P.1 (Finset.mem_filter.mp P.2).2).mpr hP))
    (fun P hP => mulEndLocal_nil hne P.1 _ (fun hu => hP ((ratio_y_isUnit_iff_B_le π 0 1 P.1 (Finset.mem_filter.mp P.2).2).mp hu)))
private lemma skyscraper_overlap_012 {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (F : P2Coh C)
    (e0 : F.M0 ≃ₗ[C] (P : chartZa π 0 hne) → LocalQuot S P.1 D C₀)
    (he0 : ∀ (r : A0 C) (q : F.M0) (P : chartZa π 0 hne),
      e0 (r • q) P = (⟨laurEmbed π r.1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩ : P.1.1) • e0 q P)
    (e01 : F.M01 ≃ₗ[C] (P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1}) → LocalQuot S P.1.1 D C₀)
    (he01_r : ∀ (x : F.M0) (P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1}), e01 (F.r0_01 x) P = e0 x P.1)
    (he01_pow : ∀ (n : ℕ) (y : F.M01) (P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1}),
      e01 (((inc0_01 (C := C)).toRingHom uA0) ^ n • y) P =
        ((mulEndLocal (C₀ := C₀) (D := D) P.1.1
          ⟨π.y 1 / π.y 0, (Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))⟩) ^ n) (e01 y P)) :
    Nonempty (F.M012 ≃ₗ[C] (P : {P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1} // π.B 2 ≤ P.1.1.1}) → LocalQuot S P.1.1.1 D C₀) := by
  have hvA0_val : laurEmbed π (vA0 (C := C)).1 = π.y 2 / π.y 0 := by
    change laurEmbed π (mon C 0 1) = π.y 2 / π.y 0; rw [laurEmbed_mon, zpow_zero, zpow_one, one_mul]; rfl
  have h01_v : ∀ (y : F.M01) (P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1}),
      e01 ((vA01 (C := C)) • y) P =
        mulEndLocal P.1.1 ⟨π.y 2 / π.y 0, (Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))⟩ (e01 y P) := by
    intro y P
    obtain ⟨n, x, hx⟩ := F.loc0_01.surj y
    let uP : P.1.1.1 := ⟨π.y 1 / π.y 0, (Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))⟩
    let vP : P.1.1.1 := ⟨π.y 2 / π.y 0, (Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))⟩
    have huP : IsUnit uP := (ratio_y_isUnit_iff_B_le π 0 1 P.1.1 (Finset.mem_filter.mp P.1.2).2).mpr P.2
    have hinj_un : ∀ m : ℕ, Function.Injective ((mulEndLocal (C₀ := C₀) (D := D) P.1.1 uP) ^ m) := fun m => by
      induction m with
      | zero => intro _ _ h; simpa using h
      | succ k ih =>
        intro a b h; rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at h
        exact ih ((mulEndLocal_bij P.1.1 uP huP).1 h)
    apply hinj_un n
    have hr_vx : F.r0_01 ((vA0 (C := C)) • x) =
        ((inc0_01 (C := C)).toRingHom uA0) ^ n • ((vA01 (C := C)) • y) := by
      rw [F.loc0_01.map_smul, hx, smul_smul, smul_smul]
      congr 1; exact mul_comm _ _
    have hvP_eq : (⟨laurEmbed π (vA0 (C := C)).1,
        (Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π (vA0 (C := C)).2))⟩ : P.1.1.1) = vP :=
      Subtype.ext hvA0_val
    have hv_e0 : e0 ((vA0 (C := C)) • x) P.1 = vP • e0 x P.1 := by
      rw [he0 vA0 x P.1, hvP_eq]
    calc ((mulEndLocal (C₀ := C₀) (D := D) P.1.1 uP) ^ n) (e01 ((vA01 (C := C)) • y) P)
        = e01 (((inc0_01 (C := C)).toRingHom uA0) ^ n • ((vA01 (C := C)) • y)) P := (he01_pow n _ P).symm
      _ = e01 (F.r0_01 ((vA0 (C := C)) • x)) P := by rw [← hr_vx]
      _ = e0 ((vA0 (C := C)) • x) P.1 := he01_r _ P
      _ = vP • e0 x P.1 := hv_e0
      _ = vP • e01 (F.r0_01 x) P := by rw [he01_r x P]
      _ = vP • e01 (((inc0_01 (C := C)).toRingHom uA0) ^ n • y) P := by rw [hx]
      _ = vP • (((mulEndLocal (C₀ := C₀) (D := D) P.1.1 uP) ^ n) (e01 y P)) := by rw [he01_pow n y P]
      _ = vP • ((uP ^ n) • e01 y P) := by rw [mulEndLocal_pow (C₀ := C₀) (D := D) P.1.1 uP n (e01 y P)]
      _ = (uP ^ n) • (vP • e01 y P) := by rw [smul_smul, smul_smul, mul_comm]
      _ = ((mulEndLocal (C₀ := C₀) (D := D) P.1.1 uP) ^ n) (mulEndLocal P.1.1 vP (e01 y P)) :=
            (mulEndLocal_pow (C₀ := C₀) (D := D) P.1.1 uP n (vP • e01 y P)).symm
  obtain ⟨e012, _, _⟩ := isAwayLoc_pi_equiv (vUnit012 (C := C)).isUnit F.loc01_012
    (fun P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1} => LocalQuot S P.1.1 D C₀) e01
    (fun P => mulEndLocal P.1.1 ⟨π.y 2 / π.y 0, (Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))⟩)
    h01_v
    (fun P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1} => π.B 2 ≤ P.1.1.1)
    (fun P hP => mulEndLocal_bij P.1.1 _ ((ratio_y_isUnit_iff_B_le π 0 2 P.1.1 (Finset.mem_filter.mp P.1.2).2).mpr hP))
    (fun P hP => mulEndLocal_nil hne P.1.1 _ (fun hu => hP ((ratio_y_isUnit_iff_B_le π 0 2 P.1.1 (Finset.mem_filter.mp P.1.2).2).mp hu)))
  exact ⟨e012⟩
private lemma skyscraper_overlaps_02_12 {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (F : P2Coh C)
    (e0 : F.M0 ≃ₗ[C] (P : chartZa π 0 hne) → LocalQuot S P.1 D C₀)
    (he0 : ∀ (r : A0 C) (q : F.M0) (P : chartZa π 0 hne),
      e0 (r • q) P = (⟨laurEmbed π r.1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩ : P.1.1) • e0 q P)
    (e1 : F.M1 ≃ₗ[C] (P : chartZa π 1 hne) → LocalQuot S P.1 D C₀)
    (he1 : ∀ (r : A1 C) (q : F.M1) (P : chartZa π 1 hne),
      e1 (r • q) P = (⟨laurEmbed π r.1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 1 (laurEmbed_A1_le_P1 π r.2))⟩ : P.1.1) • e1 q P) :
    Nonempty (F.M02 ≃ₗ[C] (P : {P : chartZa π 0 hne // π.B 2 ≤ P.1.1}) → LocalQuot S P.1.1 D C₀) ∧
    Nonempty (F.M12 ≃ₗ[C] (P : {P : chartZa π 1 hne // π.B 2 ≤ P.1.1}) → LocalQuot S P.1.1 D C₀) := by
  have hvA0_val : laurEmbed π (vA0 (C := C)).1 = π.y 2 / π.y 0 := by
    change laurEmbed π (mon C 0 1) = π.y 2 / π.y 0; rw [laurEmbed_mon, zpow_zero, zpow_one, one_mul]; rfl
  have hvuA1_val : laurEmbed π (vuA1 (C := C)).1 = π.y 2 / π.y 1 := by
    change laurEmbed π (mon C (-1) 1) = π.y 2 / π.y 1; rw [laurEmbed_mon, zpow_neg_one, zpow_one]
    change (π.y 1 / π.y 0)⁻¹ * (π.y 2 / π.y 0) = π.y 2 / π.y 1; field_simp [π.y_ne0 0, π.y_ne0 1]
  obtain ⟨e02, _, _⟩ := isAwayLoc_pi_equiv (vUnit02 (C := C)).isUnit F.loc0_02
    (fun P : chartZa π 0 hne => LocalQuot S P.1 D C₀) e0
    (fun P => mulEndLocal P.1 ⟨π.y 2 / π.y 0, (Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))⟩)
    (fun x P => (he0 vA0 x P).trans (congr_arg (fun w : P.1.1 => w • e0 x P) (Subtype.ext hvA0_val)))
    (fun P : chartZa π 0 hne => π.B 2 ≤ P.1.1)
    (fun P hP => mulEndLocal_bij P.1 _ ((ratio_y_isUnit_iff_B_le π 0 2 P.1 (Finset.mem_filter.mp P.2).2).mpr hP))
    (fun P hP => mulEndLocal_nil hne P.1 _ (fun hu => hP ((ratio_y_isUnit_iff_B_le π 0 2 P.1 (Finset.mem_filter.mp P.2).2).mp hu)))
  obtain ⟨e12, _, _⟩ := isAwayLoc_pi_equiv (vuUnit12 (C := C)).isUnit F.loc1_12
    (fun P : chartZa π 1 hne => LocalQuot S P.1 D C₀) e1
    (fun P => mulEndLocal P.1 ⟨π.y 2 / π.y 1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 1 (π.ratio_y_mem_P 1 2))⟩)
    (fun x P => (he1 vuA1 x P).trans (congr_arg (fun w : P.1.1 => w • e1 x P) (Subtype.ext hvuA1_val)))
    (fun P : chartZa π 1 hne => π.B 2 ≤ P.1.1)
    (fun P hP => mulEndLocal_bij P.1 _ ((ratio_y_isUnit_iff_B_le π 1 2 P.1 (Finset.mem_filter.mp P.2).2).mpr hP))
    (fun P hP => mulEndLocal_nil hne P.1 _ (fun hu => hP ((ratio_y_isUnit_iff_B_le π 1 2 P.1 (Finset.mem_filter.mp P.2).2).mp hu)))
  exact ⟨⟨e02⟩, ⟨e12⟩⟩
private lemma finrank_pi_localQuot {S : SmoothProjSurface C K} {C₀ D : S.toProjModel.PrimeDiv}
    (hne : D ≠ C₀) {ι : Type*} [Fintype ι] (g : ι → S.toProjModel.ClosedPt) :
    Module.finrank C ((i : ι) → LocalQuot S (g i) D C₀) = ∑ i : ι, localInter S (g i) D C₀ := by
  have : ∀ i, Module.Free C (LocalQuot S (g i) D C₀) := fun _ => Module.Free.of_divisionRing C _
  have : ∀ i, FiniteDimensional C (LocalQuot S (g i) D C₀) := fun i => (localQuot_props S (g i) hne).1
  rw [Module.finrank_pi_fintype (R := C) (M := fun i => LocalQuot S (g i) D C₀)]
  exact Finset.sum_congr rfl fun i _ => (localQuot_props S (g i) hne).2.1
private lemma chi_of_skyscraper_charts {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (F : P2Coh C)
    (e0 : F.M0 ≃ₗ[C] (P : chartZa π 0 hne) → LocalQuot S P.1 D C₀)
    (he0 : ∀ (r : A0 C) (q : F.M0) (P : chartZa π 0 hne),
      e0 (r • q) P = (⟨laurEmbed π r.1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩ : P.1.1) • e0 q P)
    (e1 : F.M1 ≃ₗ[C] (P : chartZa π 1 hne) → LocalQuot S P.1 D C₀)
    (he1 : ∀ (r : A1 C) (q : F.M1) (P : chartZa π 1 hne),
      e1 (r • q) P = (⟨laurEmbed π r.1, (Finset.mem_filter.mp P.2).2 (π.P_le_B 1 (laurEmbed_A1_le_P1 π r.2))⟩ : P.1.1) • e1 q P)
    (e2 : F.M2 ≃ₗ[C] (P : chartZa π 2 hne) → LocalQuot S P.1 D C₀) :
    P2Coh.chi F = inter S (Finsupp.single D 1) (Finsupp.single C₀ 1) := by
  let Z : Finset S.toProjModel.ClosedPt := (SurfaceInter7000.finite_common_closedPt S hne).toFinset
  let Z012 := Z.filter fun P => π.B 0 ≤ P.1 ∧ π.B 1 ≤ P.1 ∧ π.B 2 ≤ P.1
  obtain ⟨e01, he01_r, he01_pow⟩ := skyscraper_overlap_01 π hne F e0 he0
  obtain ⟨e012⟩ := skyscraper_overlap_012 π hne F e0 he0 e01 he01_r he01_pow
  obtain ⟨⟨e02⟩, ⟨e12⟩⟩ := skyscraper_overlaps_02_12 π hne F e0 he0 e1 he1
  have hfin_loc : ∀ P : S.toProjModel.ClosedPt, FiniteDimensional C (LocalQuot S P D C₀) :=
    fun P => (localQuot_props S P hne).1
  have hfin0 : FiniteDimensional C F.M0 := Module.Finite.of_surjective e0.symm.toLinearMap e0.symm.surjective
  have hfin1 : FiniteDimensional C F.M1 := Module.Finite.of_surjective e1.symm.toLinearMap e1.symm.surjective
  have hfin2 : FiniteDimensional C F.M2 := Module.Finite.of_surjective e2.symm.toLinearMap e2.symm.surjective
  have hfin01 : FiniteDimensional C F.M01 := Module.Finite.of_surjective e01.symm.toLinearMap e01.symm.surjective
  have hfin02 : FiniteDimensional C F.M02 := Module.Finite.of_surjective e02.symm.toLinearMap e02.symm.surjective
  have hfin12 : FiniteDimensional C F.M12 := Module.Finite.of_surjective e12.symm.toLinearMap e12.symm.surjective
  have hfin012 : FiniteDimensional C F.M012 := Module.Finite.of_surjective e012.symm.toLinearMap e012.symm.surjective
  have hsum_filter : ∀ (p : S.toProjModel.ClosedPt → Prop) [DecidablePred p],
      (∑ P : Z.filter p, localInter S P.1 D C₀) =
        ∑ P ∈ Z, if p P then localInter S P D C₀ else 0 := fun p _ => by
    rw [Finset.univ_eq_attach, Finset.sum_attach (Z.filter p) (fun P => localInter S P D C₀),
      Finset.sum_filter]
  have hsum_sub : ∀ (p q : S.toProjModel.ClosedPt → Prop) [DecidablePred p] [DecidablePred q],
      (∑ P : {P : Z.filter p // q P.1}, localInter S P.1.1 D C₀) =
        ∑ P ∈ Z, if p P ∧ q P then localInter S P D C₀ else 0 := fun p q _ _ => by
    let eSub : {P : Z.filter p // q P.1} ≃ (Z.filter fun P => p P ∧ q P) :=
      { toFun := fun P => ⟨P.1.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp P.1.2).1,
          (Finset.mem_filter.mp P.1.2).2, P.2⟩⟩
        invFun := fun P => ⟨⟨P.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp P.2).1,
          (Finset.mem_filter.mp P.2).2.1⟩⟩, (Finset.mem_filter.mp P.2).2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv eSub (fun P => localInter S P.1.1 D C₀) (fun P => localInter S P.1 D C₀) (fun _ => rfl)]
    exact hsum_filter (fun P => p P ∧ q P)
  have hsum_sub3 :
      (∑ P : {P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1} // π.B 2 ≤ P.1.1.1}, localInter S P.1.1.1 D C₀) =
        ∑ P ∈ Z, if π.B 0 ≤ P.1 ∧ π.B 1 ≤ P.1 ∧ π.B 2 ≤ P.1 then localInter S P D C₀ else 0 := by
    let eSub3 : {P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1} // π.B 2 ≤ P.1.1.1} ≃ Z012 :=
      { toFun := fun P => ⟨P.1.1.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp P.1.1.2).1,
          (Finset.mem_filter.mp P.1.1.2).2, P.1.2, P.2⟩⟩
        invFun := fun P => ⟨⟨⟨P.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp P.2).1,
          (Finset.mem_filter.mp P.2).2.1⟩⟩, (Finset.mem_filter.mp P.2).2.2.1⟩, (Finset.mem_filter.mp P.2).2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv eSub3 (fun P => localInter S P.1.1.1 D C₀) (fun P => localInter S P.1 D C₀) (fun _ => rfl)]
    exact hsum_filter (fun P => π.B 0 ≤ P.1 ∧ π.B 1 ≤ P.1 ∧ π.B 2 ≤ P.1)
  have hrk0 : Module.finrank C F.M0 = ∑ P ∈ Z, if π.B 0 ≤ P.1 then localInter S P D C₀ else 0 :=
    (LinearEquiv.finrank_eq e0).trans ((finrank_pi_localQuot hne (fun P : chartZa π 0 hne => P.1)).trans (hsum_filter _))
  have hrk1 : Module.finrank C F.M1 = ∑ P ∈ Z, if π.B 1 ≤ P.1 then localInter S P D C₀ else 0 :=
    (LinearEquiv.finrank_eq e1).trans ((finrank_pi_localQuot hne (fun P : chartZa π 1 hne => P.1)).trans (hsum_filter _))
  have hrk2 : Module.finrank C F.M2 = ∑ P ∈ Z, if π.B 2 ≤ P.1 then localInter S P D C₀ else 0 :=
    (LinearEquiv.finrank_eq e2).trans ((finrank_pi_localQuot hne (fun P : chartZa π 2 hne => P.1)).trans (hsum_filter _))
  have hrk01 : Module.finrank C F.M01 = ∑ P ∈ Z, if π.B 0 ≤ P.1 ∧ π.B 1 ≤ P.1 then localInter S P D C₀ else 0 :=
    (LinearEquiv.finrank_eq e01).trans ((finrank_pi_localQuot hne (fun P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1} => P.1.1)).trans
      (hsum_sub (fun P => π.B 0 ≤ P.1) (fun P => π.B 1 ≤ P.1)))
  have hrk02 : Module.finrank C F.M02 = ∑ P ∈ Z, if π.B 0 ≤ P.1 ∧ π.B 2 ≤ P.1 then localInter S P D C₀ else 0 :=
    (LinearEquiv.finrank_eq e02).trans ((finrank_pi_localQuot hne (fun P : {P : chartZa π 0 hne // π.B 2 ≤ P.1.1} => P.1.1)).trans
      (hsum_sub (fun P => π.B 0 ≤ P.1) (fun P => π.B 2 ≤ P.1)))
  have hrk12 : Module.finrank C F.M12 = ∑ P ∈ Z, if π.B 1 ≤ P.1 ∧ π.B 2 ≤ P.1 then localInter S P D C₀ else 0 :=
    (LinearEquiv.finrank_eq e12).trans ((finrank_pi_localQuot hne (fun P : {P : chartZa π 1 hne // π.B 2 ≤ P.1.1} => P.1.1)).trans
      (hsum_sub (fun P => π.B 1 ≤ P.1) (fun P => π.B 2 ≤ P.1)))
  have hrk012 : Module.finrank C F.M012 =
      ∑ P ∈ Z, if π.B 0 ≤ P.1 ∧ π.B 1 ≤ P.1 ∧ π.B 2 ≤ P.1 then localInter S P D C₀ else 0 :=
    (LinearEquiv.finrank_eq e012).trans
      ((finrank_pi_localQuot hne (fun P : {P : {P : chartZa π 0 hne // π.B 1 ≤ P.1.1} // π.B 2 ≤ P.1.1.1} => P.1.1.1)).trans hsum_sub3)
  rw [chi_eq_alt_finrank F, hrk0, hrk1, hrk2, hrk01, hrk02, hrk12, hrk012]
  push_cast
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hsum_eq : (∑ P ∈ Z,
      (((if π.B 0 ≤ P.1 then (localInter S P D C₀ : ℤ) else 0) +
        (if π.B 1 ≤ P.1 then (localInter S P D C₀ : ℤ) else 0) +
        (if π.B 2 ≤ P.1 then (localInter S P D C₀ : ℤ) else 0)) -
       ((if π.B 0 ≤ P.1 ∧ π.B 1 ≤ P.1 then (localInter S P D C₀ : ℤ) else 0) +
        (if π.B 0 ≤ P.1 ∧ π.B 2 ≤ P.1 then (localInter S P D C₀ : ℤ) else 0) +
        (if π.B 1 ≤ P.1 ∧ π.B 2 ≤ P.1 then (localInter S P D C₀ : ℤ) else 0)) +
       (if π.B 0 ≤ P.1 ∧ π.B 1 ≤ P.1 ∧ π.B 2 ≤ P.1 then (localInter S P D C₀ : ℤ) else 0))) =
      ∑ P ∈ Z, (localInter S P D C₀ : ℤ) := by
    refine Finset.sum_congr rfl fun P _ => ?_
    obtain ⟨a, ha⟩ := π.cover_closedPt P
    by_cases h0 : π.B 0 ≤ P.1 <;> by_cases h1 : π.B 1 ≤ P.1 <;> by_cases h2 : π.B 2 ≤ P.1
    all_goals simp only [h0, h1, h2, and_self, and_false, false_and, ↓reduceIte]
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · exfalso; fin_cases a <;> first | exact h0 ha | exact h1 ha | exact h2 ha
  rw [hsum_eq, ← Nat.cast_sum]
  rw [inter_single_single, primeInter_of_ne S hne]
  simp only [one_mul]
  congr 1
  exact (primeInterDistinct_eq_sum_of_subset S hne Z fun P hPD hPC =>
    (SurfaceInter7000.finite_common_closedPt S hne).mem_toFinset.mpr ⟨hPD, hPC⟩).symm
theorem chi_TSheaf_eq_inter {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div) :
    P2Coh.chi (TSheaf π C₀ D E) = inter S (Finsupp.single D 1) (Finsupp.single C₀ 1) := by
  obtain ⟨e0, he0⟩ := TSheaf_chart0_equiv π hne E
  obtain ⟨e1, he1⟩ := TSheaf_chart1_equiv π hne E
  obtain ⟨e2, _⟩ := TSheaf_chart2_equiv π hne E
  exact chi_of_skyscraper_charts π hne (TSheaf π C₀ D E) e0 he0 e1 he1 e2
end SkyscraperSheaf
section BilinearRR
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
lemma chi_QSheaf_sub_ne {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div) :
    P2Coh.chi (QSheaf π C₀ E) - P2Coh.chi (QSheaf π C₀ (E - Finsupp.single D 1)) =
      inter S (Finsupp.single D 1) (Finsupp.single C₀ 1) := by
  rw [← chi_TSheaf_eq π hne E, chi_TSheaf_eq_inter π hne E]
lemma chi_QSheaf_add_single_ne {S : SmoothProjSurface C K} (π : P2Projection S)
    {C₀ D : S.toProjModel.PrimeDiv} (hne : D ≠ C₀) (E : S.Div) (k : ℤ) :
    P2Coh.chi (QSheaf π C₀ (E + Finsupp.single D k)) - P2Coh.chi (QSheaf π C₀ E) =
      inter S (Finsupp.single D k) (Finsupp.single C₀ 1) := by
  have hstep_pos : ∀ (n : ℕ) (E₀ : S.Div),
      P2Coh.chi (QSheaf π C₀ (E₀ + Finsupp.single D (n : ℤ))) - P2Coh.chi (QSheaf π C₀ E₀) =
        (n : ℤ) * inter S (Finsupp.single D 1) (Finsupp.single C₀ 1) := by
    intro n; induction n with
    | zero => intro E₀; simp
    | succ n ih =>
      intro E₀
      have h1 := chi_QSheaf_sub_ne π hne (E₀ + Finsupp.single D ((n + 1 : ℕ) : ℤ))
      have hsub : E₀ + Finsupp.single D ((n + 1 : ℕ) : ℤ) - Finsupp.single D 1 = E₀ + Finsupp.single D (n : ℤ) := by
        ext D'; simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> push_cast <;> omega
      rw [hsub] at h1
      have h2 := ih E₀
      push_cast at h1 ⊢; linarith
  have hsmul_single : Finsupp.single D k = k • Finsupp.single D (1 : ℤ) := by
    ext D'; simp [Finsupp.single_apply]
  conv_rhs => rw [hsmul_single, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  cases k with
  | ofNat n =>
    have h := hstep_pos n E
    simpa using h
  | negSucc n =>
    have h := hstep_pos (n + 1) (E + Finsupp.single D (Int.negSucc n))
    have heq : E + Finsupp.single D (Int.negSucc n) + Finsupp.single D ((n + 1 : ℕ) : ℤ) = E := by
      ext D'; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
    rw [heq] at h
    rw [Int.negSucc_eq] at h ⊢; push_cast at h ⊢; linarith
lemma chi_QSheaf_add_of_notMem {S : SmoothProjSurface C K} (π : P2Projection S)
    (C₀ : S.toProjModel.PrimeDiv) (E F : S.Div) (hnot : C₀ ∉ F.support) :
    P2Coh.chi (QSheaf π C₀ (E + F)) - P2Coh.chi (QSheaf π C₀ E) =
      inter S F (Finsupp.single C₀ 1) := by
  induction F using Finsupp.induction generalizing E with
  | zero => simp
  | single_add D k F hD hk ih =>
    have hnot_eq : (Finsupp.single D k + F) C₀ = 0 := Finsupp.notMem_support_iff.mp hnot
    have hne : D ≠ C₀ := fun hEq => by
      subst hEq
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hD, add_zero] at hnot_eq
      exact hk hnot_eq
    have hnotF : C₀ ∉ F.support := by
      rw [Finsupp.notMem_support_iff]
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, zero_add] at hnot_eq
      exact hnot_eq
    have h1 := chi_QSheaf_add_single_ne π hne (E + F) k
    have h2 := ih E hnotF
    have hadd : E + (Finsupp.single D k + F) = E + F + Finsupp.single D k := by abel
    rw [hadd, map_add, LinearMap.add_apply]
    linarith
lemma chi_QSheaf_sub_self {S : SmoothProjSurface C K} (π : P2Projection S)
    (C₀ : S.toProjModel.PrimeDiv) (E : S.Div) :
    P2Coh.chi (QSheaf π C₀ E) - P2Coh.chi (QSheaf π C₀ (E - Finsupp.single C₀ 1)) =
      inter S (Finsupp.single C₀ 1) (Finsupp.single C₀ 1) := by
  obtain ⟨g, hg0, hg_ord⟩ := SurfaceInter7000.exists_ordVal_eq_one S C₀
  let R : S.Div := S.principalDiv g - Finsupp.single C₀ 1
  have hC₀_not : C₀ ∉ R.support := by
    rw [Finsupp.notMem_support_iff, Finsupp.sub_apply, S.principalDiv_apply hg0, hg_ord, Finsupp.single_eq_same, sub_self]
  have hshift : P2Coh.chi (QSheaf π C₀ (E - Finsupp.single C₀ 1)) = P2Coh.chi (QSheaf π C₀ (E + R)) := by
    rw [chi_QSheaf_eq, chi_QSheaf_eq]
    have h1 : E - Finsupp.single C₀ 1 + S.principalDiv g = E + R := by dsimp only [R]; abel
    have h2 : E - Finsupp.single C₀ 1 - Finsupp.single C₀ 1 + S.principalDiv g = E + R - Finsupp.single C₀ 1 := by
      dsimp only [R]; abel
    rw [← chi_OSheaf_add_principalDiv π (E - Finsupp.single C₀ 1) hg0, h1,
      ← chi_OSheaf_add_principalDiv π (E - Finsupp.single C₀ 1 - Finsupp.single C₀ 1) hg0, h2]
  have hdisj := chi_QSheaf_add_of_notMem π C₀ E R hC₀_not
  have hR_inter : inter S R (Finsupp.single C₀ 1) = -inter S (Finsupp.single C₀ 1) (Finsupp.single C₀ 1) := by
    dsimp only [R]; rw [map_sub, LinearMap.sub_apply, SurfaceInter7000.inter_principalDiv_left, zero_sub]
  linarith
theorem chi_QSheaf_add {S : SmoothProjSurface C K} (π : P2Projection S)
    (C₀ : S.toProjModel.PrimeDiv) (E F : S.Div) :
    P2Coh.chi (QSheaf π C₀ (E + F)) - P2Coh.chi (QSheaf π C₀ E) =
      inter S F (Finsupp.single C₀ 1) := by
  have hsingle : ∀ (D : S.toProjModel.PrimeDiv) (k : ℤ) (E₀ : S.Div),
      P2Coh.chi (QSheaf π C₀ (E₀ + Finsupp.single D k)) - P2Coh.chi (QSheaf π C₀ E₀) =
        inter S (Finsupp.single D k) (Finsupp.single C₀ 1) := by
    intro D k E₀
    by_cases hne : D = C₀
    · subst hne
      have hstep_pos : ∀ (n : ℕ) (E₁ : S.Div),
          P2Coh.chi (QSheaf π D (E₁ + Finsupp.single D (n : ℤ))) - P2Coh.chi (QSheaf π D E₁) =
            (n : ℤ) * inter S (Finsupp.single D 1) (Finsupp.single D 1) := by
        intro n; induction n with
        | zero => intro E₁; simp
        | succ n ih =>
          intro E₁
          have h1 := chi_QSheaf_sub_self π D (E₁ + Finsupp.single D ((n + 1 : ℕ) : ℤ))
          have hsub : E₁ + Finsupp.single D ((n + 1 : ℕ) : ℤ) - Finsupp.single D 1 = E₁ + Finsupp.single D (n : ℤ) := by
            ext D'; simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> push_cast <;> omega
          rw [hsub] at h1
          have h2 := ih E₁
          push_cast at h1 ⊢; linarith
      have hsmul_single : Finsupp.single D k = k • Finsupp.single D (1 : ℤ) := by
        ext D'; simp [Finsupp.single_apply]
      conv_rhs => rw [hsmul_single, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
      cases k with
      | ofNat n => simpa using hstep_pos n E₀
      | negSucc n =>
        have h := hstep_pos (n + 1) (E₀ + Finsupp.single D (Int.negSucc n))
        have heq : E₀ + Finsupp.single D (Int.negSucc n) + Finsupp.single D ((n + 1 : ℕ) : ℤ) = E₀ := by
          ext D'; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
        rw [heq] at h; rw [Int.negSucc_eq] at h ⊢; push_cast at h ⊢; linarith
    · exact chi_QSheaf_add_single_ne π hne E₀ k
  induction F using Finsupp.induction generalizing E with
  | zero => simp
  | single_add D k F hD hk ih =>
    have h1 := hsingle D k (E + F)
    have h2 := ih E
    have hadd : E + (Finsupp.single D k + F) = E + F + Finsupp.single D k := by abel
    rw [hadd, map_add, LinearMap.add_apply]
    linarith
theorem chi_OSheaf_bilinear {S : SmoothProjSurface C K} (π : P2Projection S) (E D : S.Div) :
    P2Coh.chi (OSheaf π (E + D)) - P2Coh.chi (OSheaf π E) -
      P2Coh.chi (OSheaf π D) + P2Coh.chi (OSheaf π 0) = inter S E D := by
  have hsingle_step : ∀ (C₀ : S.toProjModel.PrimeDiv) (D₀ : S.Div),
      (P2Coh.chi (OSheaf π (E + (D₀ + Finsupp.single C₀ 1))) - P2Coh.chi (OSheaf π (E + D₀))) -
      (P2Coh.chi (OSheaf π (D₀ + Finsupp.single C₀ 1)) - P2Coh.chi (OSheaf π D₀)) =
        inter S E (Finsupp.single C₀ 1) := fun C₀ D₀ => by
    have h1 := chi_QSheaf_add π C₀ (D₀ + Finsupp.single C₀ 1) E
    have hEq1 : D₀ + Finsupp.single C₀ 1 + E = E + (D₀ + Finsupp.single C₀ 1) := by abel
    have hEq2 : E + (D₀ + Finsupp.single C₀ 1) - Finsupp.single C₀ 1 = E + D₀ := by abel
    have hEq3 : D₀ + Finsupp.single C₀ 1 - Finsupp.single C₀ 1 = D₀ := by abel
    rw [hEq1, chi_QSheaf_eq, chi_QSheaf_eq, hEq2, hEq3] at h1
    exact h1
  have hsingle_k : ∀ (C₀ : S.toProjModel.PrimeDiv) (k : ℤ) (D₀ : S.Div),
      (P2Coh.chi (OSheaf π (E + (D₀ + Finsupp.single C₀ k))) - P2Coh.chi (OSheaf π (E + D₀))) -
      (P2Coh.chi (OSheaf π (D₀ + Finsupp.single C₀ k)) - P2Coh.chi (OSheaf π D₀)) =
        inter S E (Finsupp.single C₀ k) := by
    intro C₀ k D₀
    have hpos : ∀ (n : ℕ) (D₁ : S.Div),
        (P2Coh.chi (OSheaf π (E + (D₁ + Finsupp.single C₀ (n : ℤ)))) - P2Coh.chi (OSheaf π (E + D₁))) -
        (P2Coh.chi (OSheaf π (D₁ + Finsupp.single C₀ (n : ℤ))) - P2Coh.chi (OSheaf π D₁)) =
          (n : ℤ) * inter S E (Finsupp.single C₀ 1) := by
      intro n; induction n with
      | zero => intro D₁; simp
      | succ n ih =>
        intro D₁
        have h1 := hsingle_step C₀ (D₁ + Finsupp.single C₀ (n : ℤ))
        have h2 := ih D₁
        have heq : D₁ + Finsupp.single C₀ (n : ℤ) + Finsupp.single C₀ 1 = D₁ + Finsupp.single C₀ ((n + 1 : ℕ) : ℤ) := by
          ext D'; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> push_cast <;> omega
        rw [heq] at h1; push_cast at h1 ⊢; linarith
    have hsmul_single : Finsupp.single C₀ k = k • Finsupp.single C₀ (1 : ℤ) := by
      ext D'; simp [Finsupp.single_apply]
    conv_rhs => rw [hsmul_single, map_zsmul, smul_eq_mul]
    cases k with
    | ofNat n => simpa using hpos n D₀
    | negSucc n =>
      have h := hpos (n + 1) (D₀ + Finsupp.single C₀ (Int.negSucc n))
      have heq : D₀ + Finsupp.single C₀ (Int.negSucc n) + Finsupp.single C₀ ((n + 1 : ℕ) : ℤ) = D₀ := by
        ext D'; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
      rw [heq] at h; rw [Int.negSucc_eq] at h ⊢; push_cast at h ⊢; linarith
  induction D using Finsupp.induction with
  | zero => simp
  | single_add C₀ k D₀ hC₀ hk ih =>
    have h1 := hsingle_k C₀ k D₀
    have hcomm : D₀ + Finsupp.single C₀ k = Finsupp.single C₀ k + D₀ := add_comm _ _
    rw [hcomm] at h1
    rw [map_add]; linarith
theorem chi_OSheaf_nsmul {S : SmoothProjSurface C K} (π : P2Projection S) (D : S.Div) (n : ℕ) :
    2 * P2Coh.chi (OSheaf π (n • D)) =
      inter S D D * (n : ℤ) ^ 2 +
        (2 * P2Coh.chi (OSheaf π D) - 2 * P2Coh.chi (OSheaf π 0) - inter S D D) * (n : ℤ) +
        2 * P2Coh.chi (OSheaf π 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbil := chi_OSheaf_bilinear π (n • D) D
    have hns : (n + 1) • D = n • D + D := succ_nsmul D n
    have hinter : inter S (n • D) D = (n : ℤ) * inter S D D := by
      rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    rw [← hns, hinter] at hbil
    push_cast
    linarith
theorem chi_OSheaf_neg_nsmul {S : SmoothProjSurface C K} (π : P2Projection S) (D : S.Div) (n : ℕ) :
    2 * P2Coh.chi (OSheaf π (n • (-D))) =
      inter S D D * (n : ℤ) ^ 2 +
        (2 * P2Coh.chi (OSheaf π (-D)) - 2 * P2Coh.chi (OSheaf π 0) - inter S D D) * (n : ℤ) +
        2 * P2Coh.chi (OSheaf π 0) := by
  have h := chi_OSheaf_nsmul π (-D) n
  have hneg : inter S (-D) (-D) = inter S D D := by simp
  rwa [hneg] at h
end BilinearRR
end
end SurfaceAsympRR7000
end
end UnitLegacyPart051

section UnitLegacyPart052
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace P2CechHodge7000
noncomputable section
open scoped BigOperators Classical
open SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000 ProjNoetherP27000 P2CechCore7000 P2CechSerre7000
open SurfaceAsympRR7000
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
lemma effective_inter_hyperplane_nonneg {S : SmoothProjSurface C K} (π : P2Projection S)
    {E : S.Div} (hE : ∀ D', 0 ≤ E D') :
    0 ≤ inter S E (π.hyperplaneDiv 0) := by
  have hexp : inter S E (π.hyperplaneDiv 0) =
      ∑ D' ∈ E.support, E D' * inter S (π.hyperplaneDiv 0) (Finsupp.single D' 1) := by
    rw [inter_comm]
    conv_lhs => arg 2; rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D' _ => ?_
    rw [show Finsupp.single D' (E D') = E D' • Finsupp.single D' (1 : ℤ) from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
  rw [hexp]
  exact Finset.sum_nonneg fun D' _ =>
    mul_nonneg (hE D') (le_of_lt (π.inter_hyperplaneDiv_primeDiv_pos D'))
lemma effective_eq_zero_of_inter_hyperplane_zero {S : SmoothProjSurface C K} (π : P2Projection S)
    {E : S.Div} (hE : ∀ D', 0 ≤ E D') (h0 : inter S E (π.hyperplaneDiv 0) = 0) :
    E = 0 := by
  ext D'
  by_contra hne
  have hne' : E D' ≠ 0 := by simpa using hne
  have hmem : D' ∈ E.support := Finsupp.mem_support_iff.mpr hne'
  have hpos_coeff : 1 ≤ E D' := by have := hE D'; omega
  have hpos_int : 1 ≤ inter S (π.hyperplaneDiv 0) (Finsupp.single D' 1) :=
    Int.add_one_le_iff.mpr (π.inter_hyperplaneDiv_primeDiv_pos D')
  have hexp : inter S E (π.hyperplaneDiv 0) =
      ∑ D'' ∈ E.support, E D'' * inter S (π.hyperplaneDiv 0) (Finsupp.single D'' 1) := by
    rw [inter_comm]
    conv_lhs => arg 2; rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D'' _ => ?_
    rw [show Finsupp.single D'' (E D'') = E D'' • Finsupp.single D'' (1 : ℤ) from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
  have hnonneg : ∀ D'' ∈ E.support,
      0 ≤ E D'' * inter S (π.hyperplaneDiv 0) (Finsupp.single D'' 1) := fun D'' _ =>
    mul_nonneg (hE D'') (le_of_lt (π.inter_hyperplaneDiv_primeDiv_pos D''))
  have hterm : 1 ≤ E D' * inter S (π.hyperplaneDiv 0) (Finsupp.single D' 1) :=
    one_le_mul_of_one_le_of_one_le hpos_coeff hpos_int
  have hsum := Finset.single_le_sum hnonneg hmem
  linarith
lemma finrank_H0_eq_zero_of_inter_hyperplane_zero {S : SmoothProjSurface C K} (π : P2Projection S)
    {D : S.Div} (hDH : inter S D (π.hyperplaneDiv 0) = 0) (hDD : inter S D D ≠ 0)
    {k : ℤ} (hk : k ≠ 0) :
    Module.finrank C (P2Coh.H0 (OSheaf π (k • D))) = 0 := by
  rw [finrank_H0_OSheaf π (k • D)]
  have hbot : divSpace S (k • D) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    by_contra hf0
    have hE_eff : ∀ D', 0 ≤ (k • D + S.principalDiv f) D' := fun D' => by
      have hord := (mem_divSpace_iff.mp hf).resolve_left hf0 D'
      rw [Finsupp.add_apply, S.principalDiv_apply hf0]
      omega
    have hE_int : inter S (k • D + S.principalDiv f) (π.hyperplaneDiv 0) = 0 := by
      rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
        hDH, mul_zero, zero_add, inter_principalDiv_left S f]
    have hE_zero : k • D + S.principalDiv f = 0 :=
      effective_eq_zero_of_inter_hyperplane_zero π hE_eff hE_int
    have hkD : k • D = -S.principalDiv f := eq_neg_of_add_eq_zero_left hE_zero
    have hsq : inter S (k • D) (k • D) = 0 := by
      rw [hkD, map_neg, inter_principalDiv_right S _ f, neg_zero]
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hsq
    have hk2 : k * k ≠ 0 := mul_ne_zero hk hk
    exact hDD (mul_left_cancel₀ hk2 (by linarith))
  rw [hbot, finrank_bot]
lemma finrank_divSpace_le_of_nonzero_section {S : SmoothProjSurface C K} (π : P2Projection S)
    {E₁ E₂ : S.Div} {g : K} (hg0 : g ≠ 0) (hg : g ∈ divSpace S E₁) :
    Module.finrank C (divSpace S E₂) ≤ Module.finrank C (divSpace S (E₁ + E₂)) := by
  have : FiniteDimensional C (divSpace S (E₁ + E₂)) := finiteDimensional_divSpace π (E₁ + E₂)
  let φ : divSpace S E₂ →ₗ[C] divSpace S (E₁ + E₂) :=
    { toFun := fun x => ⟨g * x.1, by
        by_cases hx0 : x.1 = 0
        · exact Or.inl (by rw [hx0, mul_zero])
        · right; intro D'
          rw [ordVal_mul S D' hg0 hx0, Finsupp.add_apply]
          have h1 := (mem_divSpace_iff.mp hg).resolve_left hg0 D'
          have h2 := (mem_divSpace_iff.mp x.2).resolve_left hx0 D'
          omega⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        change g * (c • x).1 = (c • (⟨g * x.1, _⟩ : divSpace S (E₁ + E₂))).1
        rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def]; ring) }
  have hφ_inj : Function.Injective φ := fun x y h =>
    Subtype.ext (mul_left_cancel₀ hg0 (congr_arg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective hφ_inj
theorem inter_self_nonpos_of_inter_hyperplane_zero {S : SmoothProjSurface C K} (π : P2Projection S)
    (D : S.Div) (hDH : inter S D (π.hyperplaneDiv 0) = 0) :
    inter S D D ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hDD_ne : inter S D D ≠ 0 := ne_of_gt hgt
  obtain ⟨M, hM⟩ := exists_dual_bound_H2 π
  let c₀ : ℤ := P2Coh.chi (OSheaf π 0)
  let c₁ : ℤ := P2Coh.chi (OSheaf π D) - c₀
  let c₂ : ℤ := P2Coh.chi (OSheaf π (-D)) - c₀
  let q : ℤ := inter S D D
  let B : ℕ := Module.finrank C (divSpace S (M + M))
  let A : ℕ := (|c₁| + |c₂| + |c₀| + q + (B : ℤ) + 2).toNat
  let n : ℕ := 2 * A + 3
  have hn_pos : (n : ℤ) ≠ 0 := by positivity
  have hA_ge : |c₁| + |c₂| + |c₀| + q + (B : ℤ) + 2 ≤ (A : ℤ) := Int.self_le_toNat _
  have hn_ge : 2 * |c₁| + 2 * |c₂| + 2 * |c₀| + 2 * q + 2 * (B : ℤ) + 7 ≤ (n : ℤ) := by
    have : (n : ℤ) = 2 * (A : ℤ) + 3 := by push_cast [n]; ring
    linarith
  have hc1_abs : -|c₁| ≤ c₁ ∧ c₁ ≤ |c₁| := ⟨neg_abs_le c₁, le_abs_self c₁⟩
  have hc2_abs : -|c₂| ≤ c₂ ∧ c₂ ≤ |c₂| := ⟨neg_abs_le c₂, le_abs_self c₂⟩
  have hc0_abs : -|c₀| ≤ c₀ ∧ c₀ ≤ |c₀| := ⟨neg_abs_le c₀, le_abs_self c₀⟩

  have hH0_pos : Module.finrank C (P2Coh.H0 (OSheaf π (n • D))) = 0 := by
    have hsmul : n • D = (n : ℤ) • D := (natCast_zsmul D n).symm
    rw [hsmul]
    exact finrank_H0_eq_zero_of_inter_hyperplane_zero π hDH hDD_ne hn_pos
  have hH0_neg : Module.finrank C (P2Coh.H0 (OSheaf π (n • (-D)))) = 0 := by
    have hsmul : n • (-D) = (-(n : ℤ)) • D := by rw [← natCast_zsmul, smul_neg, neg_smul]
    rw [hsmul]
    exact finrank_H0_eq_zero_of_inter_hyperplane_zero π hDH hDD_ne (neg_ne_zero.mpr hn_pos)

  have hrr_pos : 2 * P2Coh.chi (OSheaf π (n • D)) = q * (n : ℤ) ^ 2 + (2 * c₁ - q) * (n : ℤ) + 2 * c₀ := by
    have h := chi_OSheaf_nsmul π D n
    dsimp only [q, c₁, c₀]; linarith
  have hrr_neg : 2 * P2Coh.chi (OSheaf π (n • (-D))) = q * (n : ℤ) ^ 2 + (2 * c₂ - q) * (n : ℤ) + 2 * c₀ := by
    have h := chi_OSheaf_neg_nsmul π D n
    dsimp only [q, c₂, c₀]; linarith
  have hchi_pos_gt : 0 < P2Coh.chi (OSheaf π (n • D)) := by
    have h1 : 2 * |c₀| + 2 ≤ q * (n : ℤ) + 2 * c₁ - q := by
      have hqn : (n : ℤ) ≤ q * (n : ℤ) := by nlinarith
      linarith [abs_nonneg c₂, abs_nonneg c₁, abs_nonneg c₀, Nat.cast_nonneg (α := ℤ) B]
    have h2 : 0 < (n : ℤ) * (q * (n : ℤ) + 2 * c₁ - q) + 2 * c₀ := by nlinarith [abs_nonneg c₀]
    linarith
  have hchi_neg_gt : (B : ℤ) < P2Coh.chi (OSheaf π (n • (-D))) := by
    have h1 : 2 * |c₀| + 2 * (B : ℤ) + 2 ≤ q * (n : ℤ) + 2 * c₂ - q := by
      have hqn : (n : ℤ) ≤ q * (n : ℤ) := by nlinarith
      linarith [abs_nonneg c₂, abs_nonneg c₁, abs_nonneg c₀, Nat.cast_nonneg (α := ℤ) B]
    have h2 : 2 * (B : ℤ) < (n : ℤ) * (q * (n : ℤ) + 2 * c₂ - q) + 2 * c₀ := by
      nlinarith [abs_nonneg c₀, Nat.cast_nonneg (α := ℤ) B]
    linarith

  have hchi_le_dual : ∀ E : S.Div, Module.finrank C (P2Coh.H0 (OSheaf π E)) = 0 →
      P2Coh.chi (OSheaf π E) ≤ (Module.finrank C (divSpace S (M - E)) : ℤ) := fun E h0 => by
    have hd : (Module.finrank C (P2Coh.H2 (OSheaf π E)) : ℤ) ≤ (Module.finrank C (divSpace S (M - E)) : ℤ) :=
      Int.ofNat_le.mpr (hM E)
    unfold P2Coh.chi
    rw [h0]
    omega
  have hpos_dual : 0 < Module.finrank C (divSpace S (M - n • D)) := by
    have h1 := hchi_le_dual (n • D) hH0_pos
    omega
  have hneg_dual : B < Module.finrank C (divSpace S (M - n • (-D))) := by
    have h1 := hchi_le_dual (n • (-D)) hH0_neg
    omega

  have hne_bot : divSpace S (M - n • D) ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hpos_dual; exact Nat.lt_irrefl 0 hpos_dual
  obtain ⟨g, hg_mem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hle_B : Module.finrank C (divSpace S (M - n • (-D))) ≤ B := by
    have hsum_eq : (M - n • D) + (M - n • (-D)) = M + M := by
      rw [smul_neg, sub_neg_eq_add]; abel
    have hle := finrank_divSpace_le_of_nonzero_section π (E₁ := M - n • D) (E₂ := M - n • (-D)) hg0 hg_mem
    rwa [hsum_eq] at hle
  omega
theorem hodge_index
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (H D : S.Div)
    (hH : 0 < inter S H H) (hDH : inter S D H = 0) :
    inter S D D ≤ 0 := by
  obtain ⟨π, _⟩ := exists_p2Projection S ∅
  let H₀ : S.Div := π.hyperplaneDiv 0
  let a : ℤ := inter S D H₀
  let b : ℤ := inter S H H₀
  have hb_ne : b ≠ 0 := fun hb0 => by
    have hle := inter_self_nonpos_of_inter_hyperplane_zero π H hb0
    omega
  let E : S.Div := b • D - a • H
  have hEH₀ : inter S E H₀ = 0 := by
    dsimp only [E, a, b]
    rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply,
      map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hEE_le : inter S E E ≤ 0 := inter_self_nonpos_of_inter_hyperplane_zero π E hEH₀
  have hEE_eq : inter S E E = b * b * inter S D D + a * a * inter S H H := by
    have hHD : inter S H D = 0 := by rw [inter_comm]; exact hDH
    dsimp only [E]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hDH, hHD]
    ring
  have hb2_pos : 0 < b * b := mul_self_pos.mpr hb_ne
  have ha2H_nonneg : 0 ≤ a * a * inter S H H := mul_nonneg (mul_self_nonneg a) (le_of_lt hH)
  nlinarith
theorem inter_self_nonpos_of_perp_AB
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (A B D : S.Div)
    (hAA : inter S A A = 0) (hBB : inter S B B = 0) (hAB : 0 < inter S A B)
    (hDA : inter S D A = 0) (hDB : inter S D B = 0) :
    inter S D D ≤ 0 := by
  have hH : 0 < inter S (A + B) (A + B) := by
    have hBA : inter S B A = inter S A B := inter_comm S B A
    simp only [map_add, LinearMap.add_apply, hAA, hBB, hBA]
    linarith
  have hDH : inter S D (A + B) = 0 := by
    simp only [map_add, hDA, hDB, add_zero]
  exact hodge_index S (A + B) D hH hDH
theorem inter_self_le_two_mul_AB_div
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (A B D : S.Div)
    (hAA : inter S A A = 0) (hBB : inter S B B = 0) (hAB : 0 < inter S A B) :
    (inter S D D : ℚ) ≤ 2 * (inter S D A : ℚ) * (inter S D B : ℚ) / (inter S A B : ℚ) := by
  let d : ℤ := inter S A B
  let E : S.Div := d • D - (inter S D B) • A - (inter S D A) • B
  have hBA : inter S B A = d := inter_comm S B A
  have hAD : inter S A D = inter S D A := inter_comm S A D
  have hBD : inter S B D = inter S D B := inter_comm S B D
  have hEA : inter S E A = 0 := by
    dsimp only [E, d]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hAA, hBA]
    ring
  have hEB : inter S E B = 0 := by
    dsimp only [E, d]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hBB]
    change d * inter S D B - inter S D B * d - inter S D A * 0 = 0
    ring
  have hEE : inter S E E ≤ 0 := inter_self_nonpos_of_perp_AB S A B E hAA hBB hAB hEA hEB
  have hEE_eq : inter S E E = d * d * inter S D D - 2 * d * inter S D A * inter S D B := by
    dsimp only [E]
    simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      hAA, hBB, hBA, hAD, hBD]
    have hd : inter S A B = d := rfl
    rw [hd]; ring
  have hd_pos_q : (0 : ℚ) < (d : ℚ) := Int.cast_pos.mpr hAB
  have hq : (d : ℚ) * (d : ℚ) * (inter S D D : ℚ) -
      2 * (d : ℚ) * (inter S D A : ℚ) * (inter S D B : ℚ) ≤ 0 := by
    have : (inter S E E : ℚ) ≤ 0 := Int.cast_nonpos.mpr hEE
    rw [hEE_eq] at this; push_cast at this; exact this
  rw [le_div_iff₀ hd_pos_q]
  nlinarith
theorem hodge_perp_AB_form_nonpos
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (A B : S.Div)
    (hAA : inter S A A = 0) (hBB : inter S B B = 0) (hAB : 0 < inter S A B)
    {ι : Type*} [Fintype ι] (c : ι → ℚ) (D : ι → S.Div)
    (hA : ∑ i : ι, c i * (inter S (D i) A : ℚ) = 0)
    (hB : ∑ i : ι, c i * (inter S (D i) B : ℚ) = 0) :
    ∑ i : ι, ∑ j : ι, c i * c j * (inter S (D i) (D j) : ℚ) ≤ 0 := by
  let N : ℕ := ∏ i : ι, (c i).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => (c i).den_pos
  have hN_pos_q : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
  let n : ι → ℤ := fun i => (c i).num * ((N / (c i).den : ℕ) : ℤ)
  have hn_eq : ∀ i : ι, (n i : ℚ) = (N : ℚ) * c i := fun i => by
    have hdvd : (c i).den ∣ N := Finset.dvd_prod_of_mem (fun j : ι => (c j).den) (Finset.mem_univ i)
    have hdiv : ((N / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden0 : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
    calc (n i : ℚ) = ((c i).num : ℚ) * ((N / (c i).den : ℕ) : ℚ) := by push_cast [n]; rfl
      _ = ((c i).num : ℚ) / ((c i).den : ℚ) * (((N / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)) := by
            field_simp [hden0]
      _ = c i * (N : ℚ) := by rw [Rat.num_div_den, hdiv]
      _ = (N : ℚ) * c i := mul_comm _ _
  let E : S.Div := ∑ i : ι, n i • D i
  have hEA_q : (inter S E A : ℚ) = 0 := by
    dsimp only [E]
    rw [map_sum, LinearMap.sum_apply, Int.cast_sum]
    have hterm : ∀ i : ι, (inter S (n i • D i) A : ℚ) = (N : ℚ) * (c i * (inter S (D i) A : ℚ)) := fun i => by
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, hn_eq i]; ring
    simp_rw [hterm, ← Finset.mul_sum, hA, mul_zero]
  have hEB_q : (inter S E B : ℚ) = 0 := by
    dsimp only [E]
    rw [map_sum, LinearMap.sum_apply, Int.cast_sum]
    have hterm : ∀ i : ι, (inter S (n i • D i) B : ℚ) = (N : ℚ) * (c i * (inter S (D i) B : ℚ)) := fun i => by
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, hn_eq i]; ring
    simp_rw [hterm, ← Finset.mul_sum, hB, mul_zero]
  have hEA : inter S E A = 0 := Int.cast_eq_zero.mp hEA_q
  have hEB : inter S E B = 0 := Int.cast_eq_zero.mp hEB_q
  have hEE : inter S E E ≤ 0 := inter_self_nonpos_of_perp_AB S A B E hAA hBB hAB hEA hEB
  have hEE_q : (inter S E E : ℚ) =
      (N : ℚ) ^ 2 * ∑ i : ι, ∑ j : ι, c i * c j * (inter S (D i) (D j) : ℚ) := by
    have houter : inter S E E = ∑ i : ι, inter S (n i • D i) E := by
      have h1 : inter S (∑ i : ι, n i • D i) E = ∑ i : ι, inter S (n i • D i) E := by
        rw [map_sum (inter S), LinearMap.sum_apply]
      exact h1
    rw [houter, Int.cast_sum]
    have h1 : ∀ i : ι, (inter S (n i • D i) E : ℚ) =
        (N : ℚ) ^ 2 * ∑ j : ι, c i * c j * (inter S (D i) (D j) : ℚ) := fun i => by
      dsimp only [E]
      rw [map_zsmul, LinearMap.smul_apply, map_sum, smul_eq_mul, Int.cast_mul, Int.cast_sum, hn_eq i]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, smul_eq_mul, Int.cast_mul, hn_eq j]; ring
    simp_rw [h1, ← Finset.mul_sum]
  have hle : (N : ℚ) ^ 2 * ∑ i : ι, ∑ j : ι, c i * c j * (inter S (D i) (D j) : ℚ) ≤ 0 := by
    rw [← hEE_q]; exact Int.cast_nonpos.mpr hEE
  have hN2 : (0 : ℚ) < (N : ℚ) ^ 2 := sq_pos_of_pos hN_pos_q
  nlinarith
end
end P2CechHodge7000
end
end UnitLegacyPart052
