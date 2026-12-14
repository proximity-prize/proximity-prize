import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Snake68
set_option Elab.async false
section
set_option autoImplicit false
namespace K1_13_7_6_2_2
open LinearMap
section Euler
variable {R : Type*} [CommRing R]
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module R N] [Module R P]
def CutFinite (t : R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  Module.length R (ker (lsmul R M t)) < ⊤ ∧
    Module.length R (M ⧸ range (lsmul R M t)) < ⊤
noncomputable def cutEuler (t : R) (M : Type*) [AddCommGroup M] [Module R M] : ℤ :=
  ((Module.length R (M ⧸ range (lsmul R M t))).toNat : ℤ) -
    (Module.length R (ker (lsmul R M t))).toNat
theorem length_kernel_add_range (v : M →ₗ[R] N) :
    Module.length R M = Module.length R (ker v) + Module.length R (range v) := by
  refine Module.length_eq_add_of_exact (ker v).subtype v.rangeRestrict
    (Submodule.subtype_injective _) v.surjective_rangeRestrict ?_
  rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict]
theorem length_range_add_cokernel (v : M →ₗ[R] N) :
    Module.length R N = Module.length R (range v) + Module.length R (N ⧸ range v) :=
  Module.length_eq_add_of_exact (range v).subtype (range v).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
theorem cut_add (t : R) (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hM : CutFinite t M) (hP : CutFinite t P) :
    CutFinite t N ∧ cutEuler t N = cutEuler t M + cutEuler t P := by
  let a := lsmul R M t
  let b := lsmul R N t
  let c := lsmul R P t
  have hab : g.comp b = c.comp g := by ext x; simp [b, c]
  have hbc : f.comp a = b.comp f := by ext x; simp [a, b]
  let fK : ker a →ₗ[R] ker b := (f.comp (ker a).subtype).codRestrict _ (by
    intro x
    change t • f x.val = 0
    rw [← map_smul]
    exact (congrArg f x.property).trans (map_zero f))
  let gK : ker b →ₗ[R] ker c := (g.comp (ker b).subtype).codRestrict _ (by
    intro x
    change t • g x.val = 0
    rw [← map_smul]
    exact (congrArg g x.property).trans (map_zero g))
  let fC := Submodule.mapQ (range a) (range b) f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (DFunLike.congr_fun hbc x).symm⟩)
  let gC := Submodule.mapQ (range b) (range c) g (by
    rintro _ ⟨x, rfl⟩
    exact ⟨g x, (DFunLike.congr_fun hab x).symm⟩)
  let δ := SnakeLemma.δ' a b c f g hfg f g hfg hbc hab
    (ker c).subtype (LinearMap.exact_subtype_ker_map c) (range a).mkQ
    (LinearMap.exact_map_mkQ_range a) hg hf
  have hfK : Function.Injective fK := fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
  have hgC : Function.Surjective gC := by
    intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, rfl⟩ := hg x
    exact ⟨(range b).mkQ y, rfl⟩
  have hk : Function.Exact fK gK := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (hfg x.val).mp (congrArg Subtype.val hx)
      have hay : a y = 0 := hf (by
        simpa [hy, x.property] using DFunLike.congr_fun hbc y)
      exact ⟨⟨y, hay⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (hfg.apply_apply_eq_zero y.val)
  have hkδ : Function.Exact gK δ :=
    SnakeLemma.exact_δ'_right a b c f g hfg f g hfg hbc hab
      (ker b).subtype (LinearMap.exact_subtype_ker_map b)
      (ker c).subtype (LinearMap.exact_subtype_ker_map c)
      (range a).mkQ (LinearMap.exact_map_mkQ_range a) hg hf gK rfl
      (Submodule.subtype_injective _)
  have hδc : Function.Exact δ fC :=
    SnakeLemma.exact_δ'_left a b c f g hfg f g hfg hbc hab
      (ker c).subtype (LinearMap.exact_subtype_ker_map c)
      (range a).mkQ (LinearMap.exact_map_mkQ_range a)
      (range b).mkQ (LinearMap.exact_map_mkQ_range b) hg hf fC rfl
      (Submodule.mkQ_surjective _)
  have hc : Function.Exact fC gC := by
    apply (hfg.exact_mapQ_iff _ _).2
    rw [show range g = ⊤ from LinearMap.range_eq_top.mpr hg, top_inf_eq]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hg x
    exact ⟨b y, ⟨y, rfl⟩, DFunLike.congr_fun hab y⟩
  change Module.length R (ker a) < ⊤ ∧ Module.length R (M ⧸ range a) < ⊤ at hM
  change Module.length R (ker c) < ⊤ ∧ Module.length R (P ⧸ range c) < ⊤ at hP
  have l1 := length_kernel_add_range gK
  rw [hk.linearMap_ker_eq, ← (LinearEquiv.ofInjective fK hfK).length_eq] at l1
  have l2 := length_kernel_add_range δ
  rw [hkδ.linearMap_ker_eq] at l2
  have l3 := length_kernel_add_range fC
  rw [hδc.linearMap_ker_eq] at l3
  have l4 := length_kernel_add_range gC
  rw [hc.linearMap_ker_eq, LinearMap.range_eq_top.mpr hgC, Module.length_top] at l4
  have h2 := ENat.add_lt_top.mp (l2 ▸ hP.1)
  have h3 := ENat.add_lt_top.mp (l3 ▸ hM.2)
  refine ⟨⟨l1.symm ▸ ENat.add_lt_top.mpr ⟨hM.1, h2.1⟩,
      l4.symm ▸ ENat.add_lt_top.mpr ⟨h3.2, hP.2⟩⟩, ?_⟩
  have n1 := congrArg ENat.toNat l1
  have n2 := congrArg ENat.toNat l2
  have n3 := congrArg ENat.toNat l3
  have n4 := congrArg ENat.toNat l4
  rw [ENat.toNat_add hM.1.ne h2.1.ne] at n1
  rw [ENat.toNat_add h2.1.ne h2.2.ne] at n2
  rw [ENat.toNat_add h3.1.ne h3.2.ne] at n3
  rw [ENat.toNat_add h3.2.ne hP.2.ne] at n4
  unfold cutEuler
  change ((Module.length R (N ⧸ range b)).toNat : ℤ) - (Module.length R (ker b)).toNat =
    ((Module.length R (M ⧸ range a)).toNat : ℤ) - (Module.length R (ker a)).toNat +
      (((Module.length R (P ⧸ range c)).toNat : ℤ) - (Module.length R (ker c)).toNat)
  omega
theorem cut_congr (t : R) (e : M ≃ₗ[R] N) :
    (CutFinite t M ↔ CutFinite t N) ∧ cutEuler t M = cutEuler t N := by
  let a := lsmul R M t
  let b := lsmul R N t
  have hker : (ker a).map e.toLinearMap = ker b := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    constructor
    · rintro ⟨z, hz, ezy⟩
      have hx : a x = 0 := e.injective ezy ▸ hz
      show t • e x = 0
      rw [← map_smul, show t • x = 0 from hx, map_zero]
    · intro hx
      exact ⟨x, e.injective (by simpa [a, b] using hx), rfl⟩
  have hrange : (range a).map e.toLinearMap = range b := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp [a, b]⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective x
      exact ⟨a z, ⟨z, rfl⟩, by simp [a, b]⟩
  have lk := (e.ofSubmodules (ker a) (ker b) hker).length_eq
  have lc := (Submodule.Quotient.equiv (range a) (range b) e hrange).length_eq
  unfold CutFinite cutEuler
  rw [lk, lc]
  exact ⟨Iff.rfl, rfl⟩
theorem cut_of_finite_length (t : R) (h : Module.length R M < ⊤) :
    CutFinite t M ∧ cutEuler t M = 0 := by
  let a := lsmul R M t
  have lk := length_kernel_add_range a
  have lc := length_range_add_cokernel a
  have hk := ENat.add_lt_top.mp (lk ▸ h)
  have hc := ENat.add_lt_top.mp (lc ▸ h)
  refine ⟨⟨hk.1, hc.2⟩, ?_⟩
  have h₁ := congrArg ENat.toNat lk
  have h₂ := congrArg ENat.toNat lc
  rw [ENat.toNat_add hk.1.ne hk.2.ne] at h₁
  rw [ENat.toNat_add hc.1.ne hc.2.ne] at h₂
  unfold cutEuler
  change ((Module.length R (M ⧸ range a)).toNat : ℤ) - (Module.length R (ker a)).toNat = 0
  omega
end Euler
end K1_13_7_6_2_2
end
