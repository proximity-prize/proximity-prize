import ProximityPrize.SubmissionLower.Anchor25QLocal

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25Q

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet LocalTri localShear localTrunc
  coeff_localTrunc localOrdContact triOrdContact_finrank_eq localCenter)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank
  singleBlockPoleSpace singleSlice_pole_codim_le_of_simple)
open scoped Polynomial BigOperators

lemma jetMon3_zero' (a b c : ℕ) : jetMon3 a b c 0 = a := rfl
lemma jetMon3_one' (a b c : ℕ) : jetMon3 a b c 1 = b := rfl
lemma jetMon3_two' (a b c : ℕ) : jetMon3 a b c 2 = c := rfl

lemma free_and_finite_of_inj_pi {F V ι : Type*} [Field F] [Fintype ι]
    [AddCommMonoid V] [Module F V] (e : V →ₗ[F] (ι → F)) (he : Function.Injective e) :
    Module.Finite F V ∧ Module.Free F V := by
  let eqv : V ≃ₗ[F] LinearMap.range e := LinearEquiv.ofInjective e he
  exact ⟨Module.Finite.equiv eqv.symm, Module.Free.of_equiv eqv.symm⟩

lemma finrank_le_finrank_comap_add_sub {F U W : Type*} [Field F]
    [AddCommMonoid U] [Module F U] [Module.Finite F U]
    [AddCommMonoid W] [Module F W] [Module.Finite F W]
    (f : U →ₗ[F] W) (A : Submodule F W) :
    Module.finrank F U + Module.finrank F A ≤
      Module.finrank F (Submodule.comap f A) + Module.finrank F W := by
  obtain ⟨n, vU, hvU⟩ := Module.Finite.exists_fin (R := F) (M := U)
  obtain ⟨m, vW, hvW⟩ := Module.Finite.exists_fin (R := F) (M := W)
  let φ : (Fin n → F) →ₗ[F] U := Fintype.linearCombination F vU
  let ψ : (Fin m → F) →ₗ[F] W := Fintype.linearCombination F vW
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hvU]
  have hψ : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hvW]
  obtain ⟨C_U, hCU⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  obtain ⟨C_W, hCW⟩ := Submodule.exists_isCompl (LinearMap.ker ψ)
  have hφC : Function.Bijective (φ.domRestrict C_U) := by
    constructor
    · intro x y hxy
      have hsub : x.1 - y.1 ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, show x.1 - y.1 = x.1 + (-1 : F) • y.1 by ext i; simp; ring,
          map_add, map_smul, show φ x.1 = φ y.1 from hxy,
          show φ y.1 + (-1 : F) • φ y.1 = (1 + (-1 : F)) • φ y.1 by rw [add_smul, one_smul],
          add_neg_cancel, zero_smul]
      have hbot : x.1 - y.1 ∈ (LinearMap.ker φ ⊓ C_U : Submodule F (Fin n → F)) := ⟨hsub, C_U.sub_mem x.2 y.2⟩
      rw [hCU.inf_eq_bot] at hbot
      exact Subtype.ext (sub_eq_zero.mp hbot)
    · intro u
      obtain ⟨x, rfl⟩ := hφ u
      have hx : x ∈ (LinearMap.ker φ ⊔ C_U : Submodule F (Fin n → F)) := by rw [hCU.sup_eq_top]; trivial
      obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨c, hc⟩, ?_⟩
      change φ c = φ (k + c)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  have hψC : Function.Bijective (ψ.domRestrict C_W) := by
    constructor
    · intro x y hxy
      have hsub : x.1 - y.1 ∈ LinearMap.ker ψ := by
        rw [LinearMap.mem_ker, show x.1 - y.1 = x.1 + (-1 : F) • y.1 by ext i; simp; ring,
          map_add, map_smul, show ψ x.1 = ψ y.1 from hxy,
          show ψ y.1 + (-1 : F) • ψ y.1 = (1 + (-1 : F)) • ψ y.1 by rw [add_smul, one_smul],
          add_neg_cancel, zero_smul]
      have hbot : x.1 - y.1 ∈ (LinearMap.ker ψ ⊓ C_W : Submodule F (Fin m → F)) := ⟨hsub, C_W.sub_mem x.2 y.2⟩
      rw [hCW.inf_eq_bot] at hbot
      exact Subtype.ext (sub_eq_zero.mp hbot)
    · intro w
      obtain ⟨x, rfl⟩ := hψ w
      have hx : x ∈ (LinearMap.ker ψ ⊔ C_W : Submodule F (Fin m → F)) := by rw [hCW.sup_eq_top]; trivial
      obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨c, hc⟩, ?_⟩
      change ψ c = ψ (k + c)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  let eU : C_U ≃ₗ[F] U := LinearEquiv.ofBijective (φ.domRestrict C_U) hφC
  let eW : C_W ≃ₗ[F] W := LinearEquiv.ofBijective (ψ.domRestrict C_W) hψC
  let f' : C_U →ₗ[F] C_W := (eW.symm.toLinearMap.comp f).comp eU.toLinearMap
  let A' : Submodule F C_W := Submodule.comap eW.toLinearMap A
  let q : C_U →ₗ[F] (C_W ⧸ A') := A'.mkQ.comp f'
  have hker_eq : LinearMap.ker q = Submodule.comap eU.toLinearMap (Submodule.comap f A) := by
    ext x
    simp only [LinearMap.mem_ker, q, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, f', LinearEquiv.coe_toLinearMap, A',
      LinearEquiv.apply_symm_apply]
  have hker_dim : Module.finrank F (LinearMap.ker q) = Module.finrank F (Submodule.comap f A) := by
    rw [hker_eq]
    let eK : Submodule.comap eU.toLinearMap (Submodule.comap f A) ≃ₗ[F] Submodule.comap f A :=
      { toFun := fun x => ⟨eU x.1, x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add eU _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul eU _ _)
        invFun := fun y => ⟨eU.symm y.1, by simp [Submodule.mem_comap]⟩
        left_inv := fun x => Subtype.ext (eU.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eU.apply_symm_apply y.1) }
    exact LinearEquiv.finrank_eq eK
  have hA_dim : Module.finrank F A' = Module.finrank F A := by
    let eA : A' ≃ₗ[F] A :=
      { toFun := fun x => ⟨eW x.1, x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add eW _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul eW _ _)
        invFun := fun y => ⟨eW.symm y.1, by simp [A', Submodule.mem_comap]⟩
        left_inv := fun x => Subtype.ext (eW.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eW.apply_symm_apply y.1) }
    exact LinearEquiv.finrank_eq eA
  have hq_dim : Module.finrank F (C_W ⧸ A') + Module.finrank F A' = Module.finrank F C_W :=
    Submodule.finrank_quotient_add_finrank A'
  have hrk := LinearMap.finrank_range_add_finrank_ker q
  have hle : Module.finrank F (LinearMap.range q) ≤ Module.finrank F (C_W ⧸ A') :=
    Submodule.finrank_le _
  rw [LinearEquiv.finrank_eq eU] at hrk
  rw [LinearEquiv.finrank_eq eW, hA_dim] at hq_dim
  rw [hker_dim] at hrk
  omega

lemma multiset_prod_toFinset {α M : Type*} [DecidableEq α] [CommMonoid M]
    (s : Multiset α) (f : α → M) :
    (s.map f).prod = ∏ x ∈ s.toFinset, f x ^ s.count x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      rw [← Finset.mul_prod_erase s.toFinset (fun x => f x ^ s.count x) ha,
        ← Finset.mul_prod_erase s.toFinset (fun x => f x ^ (a ::ₘ s).count x) ha]
      rw [Multiset.count_cons_self, pow_succ' (f a), mul_assoc]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa using ha), zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [Multiset.count_cons_of_ne (show x ≠ a from fun h => ha (h ▸ hx))]

lemma grade2_le_of_algHom_homog1 {F : Type*} [Field F]
    (φ : LocalJet F →ₐ[Polynomial F] LocalJet F)
    (hφ : ∀ j : Fin 3, ∀ m ∈ (φ (MvPolynomial.X j)).support, grade2 m ≤ 1)
    {D : ℕ} {P : LocalJet F} (hP : ∀ m ∈ P.support, grade2 m ≤ D) :
    ∀ m ∈ (φ P).support, grade2 m ≤ D := by
  classical
  have hmul : ∀ {d₁ d₂ : ℕ} {A B : LocalJet F},
      (∀ m ∈ A.support, grade2 m ≤ d₁) → (∀ m ∈ B.support, grade2 m ≤ d₂) →
      ∀ m ∈ (A * B).support, grade2 m ≤ d₁ + d₂ := by
    intro d₁ d₂ A B hA hB m hm
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    have h1 := hA m1 hm1; have h2 := hB m2 hm2
    unfold grade2 at h1 h2 ⊢; simp only [Finsupp.add_apply]; omega
  have hpow : ∀ {d : ℕ} {A : LocalJet F} (k : ℕ),
      (∀ m ∈ A.support, grade2 m ≤ d) → ∀ m ∈ (A ^ k).support, grade2 m ≤ k * d := by
    intro d A k hA
    induction k with
    | zero =>
      intro m hm; rw [pow_zero] at hm
      have : m = 0 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)])
      subst this; simp [grade2]
    | succ k ih =>
      rw [pow_succ]; intro m hm
      have := hmul ih hA m hm
      calc grade2 m ≤ k * d + d := this
        _ = (k + 1) * d := by ring
  have hmon : ∀ (m0 : Fin 3 →₀ ℕ) (p : Polynomial F), grade2 m0 ≤ D →
      ∀ m ∈ (φ (MvPolynomial.monomial m0 p)).support, grade2 m ≤ D := by
    intro m0 p hm0 m hm
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow] at hm
    have hC : ∀ e ∈ (φ (MvPolynomial.C p)).support, grade2 e ≤ 0 := by
      intro e he
      rw [show φ (MvPolynomial.C p) = MvPolynomial.C p from φ.commutes p] at he
      have : e = 0 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
      subst this; simp [grade2]
    have h0 := hpow (m0 0) (hφ 0)
    have h1 := hpow (m0 1) (hφ 1)
    have h2 := hpow (m0 2) (hφ 2)
    have h01 := hmul h0 h1
    have h012 := hmul h01 h2
    have hall := hmul hC h012 m hm
    unfold grade2 at hm0; omega
  intro m hm
  rw [P.as_sum, map_sum] at hm
  obtain ⟨m0, hm0, hmem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact hmon m0 (P.coeff m0) (hP m0 hm0) m hmem

lemma range_localTrunc_free_finite (s D : ℕ) (S : Submodule L (LocalJet L))
    (hS : ∀ P ∈ S, ∀ m ∈ P.support, grade2 m ≤ D ∧ ∀ a ∈ (P.coeff m).support, a < s) :
    Module.Finite L S ∧ Module.Free L S := by
  let Idx := Fin (D + 1) × Fin (D + 1) × Fin (D + 1) × Fin s
  let ev : S →ₗ[L] (Idx → L) :=
    { toFun := fun P idx => (P.1.coeff (jetMon3 idx.1.1 idx.2.1.1 idx.2.2.1.1)).coeff idx.2.2.2.1
      map_add' := fun _ _ => by funext idx; simp
      map_smul' := fun _ _ => by funext idx; simp [smul_eq_mul] }
  have hinj : Function.Injective ev := by
    intro P Q hPQ
    apply Subtype.ext; apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro a
    by_cases hcond : grade2 m ≤ D ∧ a < s
    · have hm0 : m 0 ≤ D := by unfold grade2 at hcond; omega
      have hm1 : m 1 ≤ D := by unfold grade2 at hcond; omega
      have hm2 : m 2 ≤ D := by unfold grade2 at hcond; omega
      have hm_eq : jetMon3 (m 0) (m 1) (m 2) = m := by
        ext j; fin_cases j <;> dsimp only <;> simp [jetMon3]
      have h := congrFun hPQ ⟨⟨m 0, by omega⟩, ⟨m 1, by omega⟩, ⟨m 2, by omega⟩, ⟨a, hcond.2⟩⟩
      dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk] at h
      rwa [hm_eq] at h
    · have h0 (R : S) : (R.1.coeff m).coeff a = 0 := by
        by_contra hnz
        have ha : a ∈ (R.1.coeff m).support := Polynomial.mem_support_iff.mpr hnz
        have hm : m ∈ R.1.support := MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [h])
        have hbd := hS R.1 R.2 m hm
        exact hcond ⟨hbd.1, hbd.2 a ha⟩
      rw [h0 P, h0 Q]
  exact free_and_finite_of_inj_pi ev hinj

lemma localShear_grade2_le {D : ℕ} {P : LocalJet L} (hP : ∀ m ∈ P.support, grade2 m ≤ D) :
    ∀ m ∈ (localShear L P).support, grade2 m ≤ D := by
  refine grade2_le_of_algHom_homog1 (localShear L) (fun j => ?_) hP
  match j with
  | 0 =>
    intro m hm
    have hX0 : localShear L (MvPolynomial.X 0) =
        MvPolynomial.C Polynomial.X * MvPolynomial.X 1 - MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
        MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0 := by simp [localShear]
    rw [hX0] at hm
    have h1 := MvPolynomial.support_add hm
    rcases Finset.mem_union.mp h1 with h12 | h3
    · rw [sub_eq_add_neg] at h12
      rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1' | h2'
      · have : m = Finsupp.single 1 1 := by
          by_contra hne; exact MvPolynomial.mem_support_iff.mp h1' (by rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (Ne.symm hne), mul_zero])
        subst this; simp [grade2]
      · have h2'' : m ∈ (MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 : LocalJet L).support := by
          rw [MvPolynomial.mem_support_iff] at h2' ⊢; intro h0; apply h2'; rw [MvPolynomial.coeff_neg, h0, neg_zero]
        have : m = Finsupp.single 2 1 := by
          by_contra hne; exact MvPolynomial.mem_support_iff.mp h2'' (by rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (Ne.symm hne), mul_zero])
        subst this; simp [grade2]
    · have : m = Finsupp.single 0 1 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp h3 (by rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (Ne.symm hne), mul_zero])
      subst this; simp [grade2]
  | 1 =>
    intro m hm; rw [show localShear L (MvPolynomial.X 1) = MvPolynomial.X 1 by simp [localShear]] at hm
    have : m = Finsupp.single 1 1 := by
      by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
    subst this; simp [grade2]
  | 2 =>
    intro m hm; rw [show localShear L (MvPolynomial.X 2) = MvPolynomial.X 2 by simp [localShear]] at hm
    have : m = Finsupp.single 2 1 := by
      by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
    subst this; simp [grade2]

lemma fwdLocal1_grade2_le {D : ℕ} {P : LocalJet L} (hP : ∀ m ∈ P.support, grade2 m ≤ D) :
    ∀ m ∈ (fwdLocal L 1 0 P).support, grade2 m ≤ D := by
  refine grade2_le_of_algHom_homog1 (fwdLocal L 1 0) (fun j => ?_) hP
  match j with
  | 0 =>
    intro m hm
    rw [show fwdLocal L 1 0 (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X * MvPolynomial.X 0 by simp [fwdLocal]] at hm
    have : m = Finsupp.single 0 1 := by
      by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (Ne.symm hne), mul_zero])
    subst this; simp [grade2]
  | 1 =>
    intro m hm
    rw [show fwdLocal L 1 0 (MvPolynomial.X 1) = MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0 by simp [fwdLocal]] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · have : m = Finsupp.single 1 1 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp h1 (by rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (Ne.symm hne), mul_zero])
      subst this; simp [grade2]
    · have : m = Finsupp.single 0 1 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp h2 (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
      subst this; simp [grade2]
  | 2 =>
    intro m hm
    have h0 : hasse2 (0 : Polynomial L) = 0 := by simpa using hasse2_C (0 : L)
    rw [show fwdLocal L 1 0 (MvPolynomial.X 2) = MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1 by simp [fwdLocal, hasse2_X, h0]] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · have : m = Finsupp.single 2 1 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp h1 (by rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (Ne.symm hne), mul_zero])
      subst this; simp [grade2]
    · have : m = Finsupp.single 1 1 := by
        by_contra hne; exact MvPolynomial.mem_support_iff.mp h2 (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
      subst this; simp [grade2]

lemma finite_localTri (s D w u : ℕ) : Module.Finite L (LocalTri L s D w w u) := by
  let Idx := triSupportFinset D w w u × Fin s
  let ev : LocalTri L s D w w u →ₗ[L] (Idx → L) :=
    { toFun := fun P idx => (P.1.coeff idx.1.1).coeff idx.2.1
      map_add' := fun _ _ => by funext idx; simp
      map_smul' := fun _ _ => by funext idx; simp [MvPolynomial.coeff_smul, smul_eq_mul] }
  have hinj : Function.Injective ev := by
    intro P Q hPQ
    apply Subtype.ext; apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
    by_cases hcond : TriSupport D w w u e ∧ b < s
    · exact congrFun hPQ ⟨⟨e, mem_triSupportFinset.mpr hcond.1⟩, ⟨b, hcond.2⟩⟩
    · rw [P.2 e b hcond, Q.2 e b hcond]
  exact Module.Finite.of_injective ev hinj

lemma finite_submodule_singleSeedSlice (A L_cap D w u : ℕ)
    (S : Submodule L (SingleSeedSlice L 0 A L_cap D w w u)) : Module.Finite L S := by
  let Idx := triSupportFinset D w w u × Fin L_cap × Fin (A + 1)
  let ev : SingleSeedSlice L 0 A L_cap D w w u →ₗ[L] (Idx → L) :=
    { toFun := fun P idx => ((P.1.coeff idx.1.1).coeff idx.2.1.1).coeff (Finsupp.single 0 idx.2.2.1)
      map_add' := fun _ _ => by funext idx; simp
      map_smul' := fun _ _ => by funext idx; simp [MvPolynomial.coeff_smul, smul_eq_mul] }
  have hinj : Function.Injective ev := by
    intro P Q hPQ
    apply Subtype.ext; apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
    by_cases hcond : TriSupport D w w u m ∧ aX < L_cap ∧ sv 0 ≤ A ∧ sv 1 = 0
    · rcases hcond with ⟨hm, ha, hs0, hs1⟩
      have hsv : sv = Finsupp.single 0 (sv 0) := by
        ext j; match j with
        | 0 => exact (Finsupp.single_eq_same).symm
        | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [hsv]; exact congrFun hPQ ⟨⟨m, mem_triSupportFinset.mpr hm⟩, ⟨aX, ha⟩, ⟨sv 0, Nat.lt_succ_of_le hs0⟩⟩
    · have hP0 : ((P.1.coeff m).coeff aX).coeff sv = 0 := by
        by_contra hnz; have hm := P.2 m aX sv hnz
        exact hcond ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
      have hQ0 : ((Q.1.coeff m).coeff aX).coeff sv = 0 := by
        by_contra hnz; have hm := Q.2 m aX sv hnz
        exact hcond ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
      rw [hP0, hQ0]
  exact Module.Finite.of_injective (ev.comp S.subtype) (hinj.comp Subtype.val_injective)

lemma finite_submodule_triWeighted {D w u A k W : ℕ}
    (S : Submodule L Source2) (hS : S ≤ TriWeightedAmbient D w w u A 0 k W) : Module.Finite L S := by
  let Idx := triSupportFinset D w w u × Fin (W + w + u) × Fin (A + 1)
  let ev : S →ₗ[L] (Idx → L) :=
    { toFun := fun P idx => ((P.1.coeff idx.1.1).coeff idx.2.1.1).coeff (Finsupp.single 0 idx.2.2.1)
      map_add' := fun _ _ => by funext idx; simp
      map_smul' := fun _ _ => by funext idx; simp [MvPolynomial.coeff_smul, smul_eq_mul] }
  have hinj : Function.Injective ev := by
    intro P Q hPQ
    apply Subtype.ext; apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
    by_cases hcond : TriSupport D w w u m ∧ RectParam A 0 sv ∧ aX + grade2 m * k < W + jetOrder2 m
    · rcases hcond with ⟨hm, ⟨hs0, hs1⟩, ha⟩
      have ha_lt : aX < W + w + u := by
        unfold TriSupport at hm; unfold jetOrder2 at ha; omega
      have hsv : sv = Finsupp.single 0 (sv 0) := by
        ext j; match j with
        | 0 => exact (Finsupp.single_eq_same).symm
        | 1 => rw [Nat.le_zero.mp hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [hsv]; exact congrFun hPQ ⟨⟨m, mem_triSupportFinset.mpr hm⟩, ⟨aX, ha_lt⟩, ⟨sv 0, Nat.lt_succ_of_le hs0⟩⟩
    · have hP0 : ((P.1.coeff m).coeff aX).coeff sv = 0 := hS P.2 m aX sv hcond
      have hQ0 : ((Q.1.coeff m).coeff aX).coeff sv = 0 := hS Q.2 m aX sv hcond
      rw [hP0, hQ0]
  exact Module.Finite.of_injective ev hinj

/-! ### 1. General Algebraic Helpers (Domain Cancellation mod `X^k`, `z₀`-Slicing, `fwdToShear`) -/

/-- Over any integral domain `R`, if `X ∤ A` in `MvPolynomial σ (Polynomial R)` and `X^k ∣ A * B`,
then `X^k ∣ B`. -/
lemma X_pow_dvd_of_dvd_mul_of_not_dvd {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    {A B : MvPolynomial σ (Polynomial R)} {k : ℕ}
    (hnd : ¬ (MvPolynomial.C Polynomial.X : MvPolynomial σ (Polynomial R)) ∣ A)
    (hdvd : (MvPolynomial.C (Polynomial.X ^ k) : MvPolynomial σ (Polynomial R)) ∣ A * B) :
    (MvPolynomial.C (Polynomial.X ^ k) : MvPolynomial σ (Polynomial R)) ∣ B := by
  classical
  induction k generalizing B with
  | zero => rw [pow_zero, map_one]; exact one_dvd _
  | succ k ih =>
    have h1 : (MvPolynomial.C Polynomial.X : MvPolynomial σ (Polynomial R)) ∣ A * B := by
      refine dvd_trans ?_ hdvd
      rw [pow_succ, map_mul]; exact dvd_mul_left _ _
    let ev0 : MvPolynomial σ (Polynomial R) →+* MvPolynomial σ R :=
      MvPolynomial.map (Polynomial.evalRingHom 0)
    have hker_ev0 (P : MvPolynomial σ (Polynomial R)) :
        ev0 P = 0 ↔ (MvPolynomial.C Polynomial.X : MvPolynomial σ (Polynomial R)) ∣ P := by
      constructor
      · intro h0
        refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m /ₘ Polynomial.X), ?_⟩
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        by_cases hm : m ∈ P.support
        · rw [Finset.sum_eq_single m]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl]
            have hcoeff0 : (P.coeff m).eval 0 = 0 := by
              have hc := congrArg (fun q : MvPolynomial σ R => q.coeff m) h0
              simpa [ev0, MvPolynomial.coeff_map] using hc
            have hXdvd : Polynomial.X ∣ P.coeff m := by
              rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hcoeff0
            have hmod : P.coeff m %ₘ Polynomial.X = 0 :=
              (Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).mpr hXdvd
            have hdm := Polynomial.modByMonic_add_div (P.coeff m) Polynomial.X
            rw [hmod, zero_add] at hdm; exact hdm.symm
          · intro d _ hd; rw [MvPolynomial.coeff_monomial, if_neg hd]
          · intro h'; exact (h' hm).elim
        · rw [Finset.sum_eq_zero (fun d hd => by rw [MvPolynomial.coeff_monomial, if_neg (show d ≠ m from fun h => hm (h ▸ hd))]),
            mul_zero, MvPolynomial.notMem_support_iff.mp hm]
      · rintro ⟨Q, rfl⟩
        rw [map_mul]
        have hX0 : ev0 (MvPolynomial.C Polynomial.X) = 0 := by
          simp [ev0, MvPolynomial.map_C]
        rw [hX0, zero_mul]
    have hAB0 : ev0 A * ev0 B = 0 := by rw [← map_mul]; exact (hker_ev0 _).mpr h1
    have hA0 : ev0 A ≠ 0 := fun h => hnd ((hker_ev0 _).mp h)
    have hB0 : ev0 B = 0 := (mul_eq_zero.mp hAB0).resolve_left hA0
    obtain ⟨B1, hB1⟩ := (hker_ev0 B).mp hB0
    have hdvd1 : (MvPolynomial.C (Polynomial.X ^ k) : MvPolynomial σ (Polynomial R)) ∣ A * B1 := by
      obtain ⟨U, hU⟩ := hdvd
      rw [hB1, pow_succ, map_mul] at hU
      have heq : MvPolynomial.C Polynomial.X * (A * B1) =
          MvPolynomial.C Polynomial.X * (MvPolynomial.C (Polynomial.X ^ k) * U) := by
        linear_combination hU
      exact ⟨U, mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr Polynomial.X_ne_zero) heq⟩
    obtain ⟨Q, hQ⟩ := ih hdvd1
    refine ⟨Q, ?_⟩
    rw [hB1, hQ, pow_succ, map_mul]; ring

/-- Same cancellation for uniformizer `t = X - C α` over any integral domain `R`. -/
lemma t_pow_dvd_of_dvd_mul_of_not_dvd {R : Type*} [CommRing R] [IsDomain R] {σ : Type*} (α : R)
    {A B : MvPolynomial σ (Polynomial R)} {k : ℕ}
    (hnd : ¬ (MvPolynomial.C (Polynomial.X - Polynomial.C α) : MvPolynomial σ (Polynomial R)) ∣ A)
    (hdvd : (MvPolynomial.C ((Polynomial.X - Polynomial.C α) ^ k) : MvPolynomial σ (Polynomial R)) ∣ A * B) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C α) ^ k) : MvPolynomial σ (Polynomial R)) ∣ B := by
  let sh : MvPolynomial σ (Polynomial R) →+* MvPolynomial σ (Polynomial R) :=
    MvPolynomial.map (Polynomial.aeval (Polynomial.X + Polynomial.C α)).toRingHom
  let shInv : MvPolynomial σ (Polynomial R) →+* MvPolynomial σ (Polynomial R) :=
    MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C α)).toRingHom
  have hcomp1 : shInv.comp sh = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, sh, shInv, MvPolynomial.map_C]
      congr 1
      change Polynomial.aeval (Polynomial.X - Polynomial.C α) (Polynomial.aeval (Polynomial.X + Polynomial.C α) p) = p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [ha, hb]
      | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    · intro j; simp [sh, shInv]
  have hcomp2 : sh.comp shInv = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, sh, shInv, MvPolynomial.map_C]
      congr 1
      change Polynomial.aeval (Polynomial.X + Polynomial.C α) (Polynomial.aeval (Polynomial.X - Polynomial.C α) p) = p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [ha, hb]
      | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    · intro j; simp [sh, shInv]
  have hsh_t : sh (MvPolynomial.C (Polynomial.X - Polynomial.C α)) = MvPolynomial.C Polynomial.X := by
    simp [sh, MvPolynomial.map_C]
  have hsh_invX : shInv (MvPolynomial.C Polynomial.X) = MvPolynomial.C (Polynomial.X - Polynomial.C α) := by
    simp [shInv, MvPolynomial.map_C]
  have hnd' : ¬ (MvPolynomial.C Polynomial.X : MvPolynomial σ (Polynomial R)) ∣ sh A := by
    intro h
    apply hnd
    have h2 := map_dvd shInv h
    rw [hsh_invX, show shInv (sh A) = A from RingHom.congr_fun hcomp1 A] at h2
    exact h2
  have hdvd' : (MvPolynomial.C (Polynomial.X ^ k) : MvPolynomial σ (Polynomial R)) ∣ sh A * sh B := by
    have h2 := map_dvd sh hdvd
    rw [map_mul, map_pow MvPolynomial.C, map_pow sh, hsh_t, ← map_pow MvPolynomial.C] at h2
    exact h2
  have hB' := X_pow_dvd_of_dvd_mul_of_not_dvd hnd' hdvd'
  have hB := map_dvd shInv hB'
  rw [map_pow MvPolynomial.C, map_pow shInv, hsh_invX, ← map_pow MvPolynomial.C,
    show shInv (sh B) = B from RingHom.congr_fun hcomp1 B] at hB
  exact hB

/-- Invertible `Polynomial F`-algebra automorphism `fwdToShear` mapping `fwdLocal F 1 0` to `localShear F`. -/
def fwdToShear (F : Type) [Field F] : LocalJet F →ₐ[Polynomial F] LocalJet F :=
  MvPolynomial.aeval
    ![MvPolynomial.X 1 - MvPolynomial.C Polynomial.X * MvPolynomial.X 2 +
        MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 0,
      MvPolynomial.X 2 - MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
      MvPolynomial.X 0]

/-- Inverse `Polynomial F`-algebra automorphism `shearToFwd` of `fwdToShear`. -/
def shearToFwd (F : Type) [Field F] : LocalJet F →ₐ[Polynomial F] LocalJet F :=
  MvPolynomial.aeval
    ![MvPolynomial.X 2,
      MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
      MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2]

lemma shearToFwd_fwdToShear (F : Type) [Field F] (P : LocalJet F) :
    shearToFwd F (fwdToShear F P) = P := by
  have hhom : (shearToFwd F).comp (fwdToShear F) = AlgHom.id (Polynomial F) (LocalJet F) := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j
    · simp [fwdToShear, shearToFwd]; ring
    · simp [fwdToShear, shearToFwd]
    · simp [fwdToShear, shearToFwd]
  exact AlgHom.congr_fun hhom P

lemma fwdToShear_shearToFwd (F : Type) [Field F] (P : LocalJet F) :
    fwdToShear F (shearToFwd F P) = P := by
  have hhom : (fwdToShear F).comp (shearToFwd F) = AlgHom.id (Polynomial F) (LocalJet F) := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j
    · simp [fwdToShear, shearToFwd]
    · simp [fwdToShear, shearToFwd]; ring
    · simp [fwdToShear, shearToFwd]
  exact AlgHom.congr_fun hhom P

lemma fwdToShear_comp_fwdLocal (F : Type) [Field F] (P : LocalJet F) :
    fwdToShear F (fwdLocal F 1 0 P) = localShear F P := by
  have hhom : (fwdToShear F).comp (fwdLocal F 1 0) = localShear F := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j
    · simp [fwdToShear, fwdLocal, localShear]; ring
    · simp [fwdToShear, fwdLocal, localShear]; ring
    · have h0 : hasse2 (0 : Polynomial F) = 0 := by simpa using hasse2_C (0 : F)
      simp [fwdToShear, fwdLocal, localShear, hasse2_X, h0]
  exact AlgHom.congr_fun hhom P

/-- `localTrunc F s P = 0 ↔ MvPolynomial.C (X ^ s) ∣ P`. -/
lemma localTrunc_eq_zero_iff {F : Type} [Field F] (s : ℕ) (P : LocalJet F) :
    localTrunc F s P = 0 ↔ (MvPolynomial.C (Polynomial.X ^ s) : LocalJet F) ∣ P := by
  classical
  constructor
  · intro h0
    refine ⟨∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e /ₘ Polynomial.X ^ s), ?_⟩
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
        have hXdvd : Polynomial.X ^ s ∣ P.coeff e := by
          rw [Polynomial.X_pow_dvd_iff]; intro a ha
          have hc := congrArg (fun q : LocalJet F => (q.coeff e).coeff a) h0
          rw [coeff_localTrunc, if_pos ha, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hc
          exact hc
        have hmod : P.coeff e %ₘ Polynomial.X ^ s = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow s)).mpr hXdvd
        have hdm := Polynomial.modByMonic_add_div (P.coeff e) (Polynomial.X ^ s)
        rw [hmod, zero_add] at hdm; exact hdm.symm
      · intro d _ hd; simp [MvPolynomial.coeff_monomial, hd]
      · intro h'; exact (h' he).elim
    · rw [Finset.sum_eq_zero (fun d hd => by simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]),
        mul_zero, MvPolynomial.notMem_support_iff.mp he]
  · rintro ⟨Q, rfl⟩
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    rw [coeff_localTrunc, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
    split_ifs with ha
    · rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    · rfl

/-- Extract the `z₀^j, z₁^0` slice of `P : Source2` as a `LocalJet L`. -/
def z0Slice (j : ℕ) : Source2 →ₗ[L] LocalJet L where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e
    (∑ a ∈ (P.coeff e).support, Polynomial.monomial a (coeffAt2 P e a (Finsupp.single 0 j)))
  map_add' P Q := by
    classical
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    have hraw (R : Source2) :
        ((∑ d ∈ R.support, MvPolynomial.monomial d
          (∑ b ∈ (R.coeff d).support, Polynomial.monomial b (coeffAt2 R d b (Finsupp.single 0 j)))).coeff e).coeff a =
        coeffAt2 R e a (Finsupp.single 0 j) := by
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases he : e ∈ R.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (R.coeff e).support
          · rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero (fun b hb => by simp [Polynomial.coeff_monomial, show b ≠ a from fun h => ha (h ▸ hb)])]
            simp [coeffAt2, Polynomial.notMem_support_iff.mp ha]
        · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero (fun d hd => by simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)])]
        simp [coeffAt2, MvPolynomial.notMem_support_iff.mp he]
    rw [MvPolynomial.coeff_add, Polynomial.coeff_add, hraw, hraw, hraw, Koala6971.Order2.coeffAt2_add]
  map_smul' c P := by
    classical
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    have hraw (R : Source2) :
        ((∑ d ∈ R.support, MvPolynomial.monomial d
          (∑ b ∈ (R.coeff d).support, Polynomial.monomial b (coeffAt2 R d b (Finsupp.single 0 j)))).coeff e).coeff a =
        coeffAt2 R e a (Finsupp.single 0 j) := by
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases he : e ∈ R.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
          by_cases ha : a ∈ (R.coeff e).support
          · rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
            · intro h'; exact (h' ha).elim
          · rw [Finset.sum_eq_zero (fun b hb => by simp [Polynomial.coeff_monomial, show b ≠ a from fun h => ha (h ▸ hb)])]
            simp [coeffAt2, Polynomial.notMem_support_iff.mp ha]
        · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero (fun d hd => by simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)])]
        simp [coeffAt2, MvPolynomial.notMem_support_iff.mp he]
    rw [RingHom.id_apply, MvPolynomial.coeff_smul, Polynomial.coeff_smul, hraw (c • P), hraw P,
      Koala6971.Order2.coeffAt2_smul, smul_eq_mul]

lemma coeff_z0Slice (j : ℕ) (P : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    ((z0Slice j P).coeff e).coeff a = coeffAt2 P e a (Finsupp.single 0 j) := by
  classical
  change ((∑ d ∈ P.support, MvPolynomial.monomial d
    (∑ b ∈ (P.coeff d).support, Polynomial.monomial b (coeffAt2 P d b (Finsupp.single 0 j)))).coeff e).coeff a = _
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff]
      by_cases ha : a ∈ (P.coeff e).support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Polynomial.coeff_monomial, hba]
        · intro h'; exact (h' ha).elim
      · rw [Finset.sum_eq_zero (fun b hb => by simp [Polynomial.coeff_monomial, show b ≠ a from fun h => ha (h ▸ hb)])]
        simp [coeffAt2, Polynomial.notMem_support_iff.mp ha]
    · intro d _ hde; simp [MvPolynomial.coeff_monomial, hde]
    · intro h'; exact (h' he).elim
  · rw [Finset.sum_eq_zero (fun d hd => by simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)])]
    simp [coeffAt2, MvPolynomial.notMem_support_iff.mp he]

/-- Embed `LocalJet L →+* Source2` (constant in `z₀, z₁`). -/
def localJetToSource : LocalJet L →+* Source2 :=
  MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := L) (σ := Fin 2)))

lemma coeffAt2_localJetToSource (P : LocalJet L) (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) :
    coeffAt2 (localJetToSource P) e a s = if s = 0 then (P.coeff e).coeff a else 0 := by
  simp only [coeffAt2, localJetToSource, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, MvPolynomial.coeff_C]
  by_cases hs : s = 0 <;> simp [hs, eq_comm]

lemma source_eq_sum_z0Slice {A : ℕ} {P : Source2}
    (h1 : IsOnePole P) (hdeg : ∀ e a s, coeffAt2 P e a s ≠ 0 → s 0 ≤ A) :
    P = ∑ j : Fin (A + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ j.1)) * localJetToSource (z0Slice j.1 P) := by
  apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
  change coeffAt2 P e a s = _
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  by_cases hs1 : s 1 = 0
  · by_cases hs0 : s 0 ≤ A
    · rw [Finset.sum_eq_single ⟨s 0, by omega⟩]
      · rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial_mul']
        have hle : Finsupp.single (0 : Fin 2) (s 0) ≤ s := by
          intro j; fin_cases j <;> simp
        rw [if_pos hle, one_mul]
        have hsub : s - Finsupp.single (0 : Fin 2) (s 0) = 0 := by
          ext j; fin_cases j <;> simp [hs1]
        change coeffAt2 P e a s = coeffAt2 (localJetToSource (z0Slice (s 0) P)) e a (s - Finsupp.single 0 (s 0))
        rw [coeffAt2_localJetToSource, if_pos hsub, coeff_z0Slice]
        congr 1; ext j; fin_cases j <;> simp [hs1]
      · intro k _ hne
        rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · rw [one_mul]
          change coeffAt2 (localJetToSource (z0Slice k.1 P)) e a (s - Finsupp.single 0 k.1) = 0
          rw [coeffAt2_localJetToSource, if_neg]
          intro hsub
          apply hne; apply Fin.ext
          have h0 := congrArg (fun f : Exponent => f 0) hsub
          have hle0 := hle 0; simp at h0 hle0; dsimp only; omega
        · rfl
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · have hP0 : coeffAt2 P e a s = 0 := by
        by_contra hnz; exact hs0 (hdeg e a s hnz)
      rw [hP0, eq_comm]
      apply Finset.sum_eq_zero; intro k _
      rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial_mul']
      split_ifs with hle
      · rw [one_mul]
        change coeffAt2 (localJetToSource (z0Slice k.1 P)) e a (s - Finsupp.single 0 k.1) = 0
        rw [coeffAt2_localJetToSource, if_neg]
        intro hsub
        have h0 := congrArg (fun f : Exponent => f 0) hsub
        have hle0 := hle 0; simp at h0 hle0; omega
      · rfl
  · have hP0 : coeffAt2 P e a s = 0 := by by_contra hnz; exact hs1 (h1 e a s hnz)
    rw [hP0, eq_comm]
    apply Finset.sum_eq_zero; intro k _
    rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul]
      change coeffAt2 (localJetToSource (z0Slice k.1 P)) e a (s - Finsupp.single 0 k.1) = 0
      rw [coeffAt2_localJetToSource, if_neg]
      intro hsub
      have h1' := congrArg (fun f : Exponent => f 1) hsub
      simp at h1'; exact hs1 h1'
    · rfl

/-- `localCenter α w` preserves `TriSupport D w_cap w_cap u`! -/
lemma localCenter_preserves_triSupport {F : Type*} [Field F] (α w : F) {D w_cap u : ℕ}
    {P : LocalJet F} (hP : ∀ e ∈ P.support, TriSupport D w_cap w_cap u e) :
    ∀ e ∈ (localCenter α w P).support, TriSupport D w_cap w_cap u e := by
  classical
  have hmon (m : Fin 3 →₀ ℕ) (p : Polynomial F) (hm : TriSupport D w_cap w_cap u m) :
      ∀ e ∈ (localCenter α w (MvPolynomial.monomial m p)).support, TriSupport D w_cap w_cap u e := by
    have hrew : localCenter α w (MvPolynomial.monomial m p) =
        MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C α) p) *
          (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C w)) ^ m 0 *
          MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three]
      simp only [localCenter, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        MvPolynomial.mapAlgHom_apply, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, AlgHom.coe_toRingHom]
      ring
    rw [hrew, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    intro e he
    obtain ⟨k, hk, hek⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    rw [Finset.mem_range] at hk
    have hterm : MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C α) p) *
        (MvPolynomial.X 0 ^ k * MvPolynomial.C (Polynomial.C w) ^ (m 0 - k) * ((m 0).choose k : LocalJet F)) *
        MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 =
        MvPolynomial.monomial (jetMon3 k (m 1) (m 2))
          (Polynomial.aeval (Polynomial.X + Polynomial.C α) p * Polynomial.C (w ^ (m 0 - k) * ((m 0).choose k : F))) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      simp only [jetMon3_zero', jetMon3_one', jetMon3_two', map_mul, map_pow, map_natCast]; ring
    rw [hterm] at hek
    have heq : e = jetMon3 k (m 1) (m 2) := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hek (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
    subst heq
    unfold TriSupport at hm ⊢
    simp only [jetMon3_zero', jetMon3_one', jetMon3_two']; omega
  intro e he
  rw [P.as_sum, map_sum] at he
  obtain ⟨m, hm, hem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
  exact hmon m (P.coeff m) (hP m hm) e hem

lemma localCenter_comp {F : Type*} [Field F] (α₁ w₁ α₂ w₂ : F) (P : LocalJet F) :
    localCenter α₁ w₁ (localCenter α₂ w₂ P) = localCenter (α₁ + α₂) (w₁ + w₂) P := by
  have hring : (localCenter α₁ w₁).toRingHom.comp (localCenter α₂ w₂).toRingHom =
      (localCenter (α₁ + α₂) (w₁ + w₂)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        localCenter, AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.mapAlgHom_apply,
        MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [ha, hb]
      | monomial n c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, Polynomial.algebraMap_eq, map_add]
        ring
    · intro j; fin_cases j <;> simp [localCenter, map_add] <;> ring
  exact RingHom.congr_fun hring P

lemma localCenter_zero {F : Type*} [Field F] (P : LocalJet F) :
    localCenter (0 : F) 0 P = P := by
  have hring : (localCenter (0 : F) 0).toRingHom = RingHom.id (LocalJet F) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.id_apply, localCenter,
        AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.mapAlgHom_apply,
        MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_zero, add_zero]
      congr 1
      exact AlgHom.congr_fun Polynomial.aeval_X_left p
    · intro j; fin_cases j <;> simp [localCenter]
  exact RingHom.congr_fun hring P

/-- `localCenter α w` lifts to `Source2` by acting on each `z₀`-slice (`centerSource α w`),
and `fwdLocal_seed 1 0 ∘ centerSource α w` equals `shiftX α ∘ forward2Gen (X - α) (C w)`! -/
def centerSource (α w : L) : Source2 →+* Source2 :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α))))
    ![MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C (MvPolynomial.C w)), MvPolynomial.X 1, MvPolynomial.X 2]

/-- `fwdLocal` lifted coefficientwise to `Source2` (acting as `Y ↦ X Y`, `Z ↦ X Z + Y`, `E ↦ X E + Z`). -/
def fwdSource0 : Source2 →ₐ[Polynomial SeedPoly] Source2 :=
  MvPolynomial.aeval
    ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
      MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0,
      MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1]

/-- `fwdToShear` lifted coefficientwise to `Source2`. -/
def fwdToShearSource : Source2 →ₐ[Polynomial SeedPoly] Source2 :=
  MvPolynomial.aeval
    ![MvPolynomial.X 1 - MvPolynomial.C Polynomial.X * MvPolynomial.X 2 +
        MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 0,
      MvPolynomial.X 2 - MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
      MvPolynomial.X 0]

/-- `localShear` lifted coefficientwise to `Source2`. -/
def shearSource : Source2 →ₐ[Polynomial SeedPoly] Source2 :=
  MvPolynomial.aeval
    ![MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
        MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
        MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0,
      MvPolynomial.X 1,
      MvPolynomial.X 2]

lemma fwdToShearSource_comp_fwdSource0 (P : Source2) :
    fwdToShearSource (fwdSource0 P) = shearSource P := by
  have hhom : fwdToShearSource.comp fwdSource0 = shearSource := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j
    · simp [fwdToShearSource, fwdSource0, shearSource]; ring
    · simp [fwdToShearSource, fwdSource0, shearSource]; ring
    · simp [fwdToShearSource, fwdSource0, shearSource]; ring
  exact AlgHom.congr_fun hhom P

lemma localShear_smul (c : L) (P : LocalJet L) : localShear L (c • P) = c • localShear L P := by
  have h : ∀ Q : LocalJet L, c • Q = MvPolynomial.C (Polynomial.C c) * Q := fun Q => by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
  rw [h, h, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

lemma fwdLocal1_smul (c : L) (P : LocalJet L) : fwdLocal L 1 0 (c • P) = c • fwdLocal L 1 0 P := by
  have h : ∀ Q : LocalJet L, c • Q = MvPolynomial.C (Polynomial.C c) * Q := fun Q => by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
  rw [h, h, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

lemma shearSource_smul (c : L) (P : Source2) : shearSource (c • P) = c • shearSource P := by
  have h : ∀ Q : Source2, c • Q = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) * Q := fun Q => by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
  rw [h, h, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

lemma fwdSource0_smul (c : L) (P : Source2) : fwdSource0 (c • P) = c • fwdSource0 P := by
  have h : ∀ Q : Source2, c • Q = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) * Q := fun Q => by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
  rw [h, h, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

lemma source_monomial_factor (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) (c : L) :
    MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s c)) =
      MvPolynomial.C (Polynomial.C (MvPolynomial.monomial s c)) *
        localJetToSource (MvPolynomial.monomial e (Polynomial.monomial a 1)) := by
  apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro a'; apply MvPolynomial.ext; intro s'
  rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    localJetToSource, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, MvPolynomial.coeff_monomial]
  by_cases he : e = e'
  · subst he; rw [if_pos rfl, if_pos rfl, Polynomial.coeff_map]
    by_cases ha : a = a'
    · subst ha
      simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, map_one, mul_one]
    · simp [Polynomial.coeff_monomial, ha]
  · rw [if_neg he, if_neg he, Polynomial.map_zero, Polynomial.coeff_zero, mul_zero]

lemma z0Slice_C_mul_localJetToSource (j : ℕ) (s : Exponent) (c : L) (Q : LocalJet L) :
    z0Slice j (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial s c)) * localJetToSource Q) =
    if s = Finsupp.single 0 j then c • Q else 0 := by
  apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
  rw [coeff_z0Slice]
  change (((MvPolynomial.C (Polynomial.C (MvPolynomial.monomial s c)) * localJetToSource Q).coeff d).coeff b).coeff
      (Finsupp.single 0 j) = _
  rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul']
  split_ifs with hle hs hs
  · subst hs; have h0 : Finsupp.single (0 : Fin 2) j - Finsupp.single 0 j = 0 := tsub_self _
    change c * coeffAt2 (localJetToSource Q) d b (Finsupp.single 0 j - Finsupp.single 0 j) = _
    rw [coeffAt2_localJetToSource, if_pos h0, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
  · change c * coeffAt2 (localJetToSource Q) d b (Finsupp.single 0 j - s) = 0
    rw [coeffAt2_localJetToSource, if_neg, mul_zero]
    intro hsub; apply hs; exact le_antisymm hle (tsub_eq_zero_iff_le.mp hsub)
  · subst hs; exact (hle le_rfl).elim
  · simp

lemma source_as_triple_sum (P : Source2) :
    P = ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support, ∑ s ∈ ((P.coeff e).coeff a).support,
      MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s (coeffAt2 P e a s))) := by
  classical
  apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro a'; apply MvPolynomial.ext; intro s'
  simp only [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  by_cases he' : e' ∈ P.support
  · rw [Finset.sum_eq_single e']
    · by_cases ha' : a' ∈ (P.coeff e').support
      · rw [Finset.sum_eq_single a']
        · by_cases hs' : s' ∈ ((P.coeff e').coeff a').support
          · rw [Finset.sum_eq_single s']
            · simp [coeffAt2]
            · intro s0 _ hs0; simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, hs0]
            · intro h'; exact (h' hs').elim
          · rw [Finset.sum_eq_zero (fun s0 hs0 => by simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, show s0 ≠ s' from fun h => hs' (h ▸ hs0)]), MvPolynomial.notMem_support_iff.mp hs']
        · intro a0 _ ha0; exact Finset.sum_eq_zero fun s0 _ => by
            simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, ha0]
        · intro h'; exact (h' ha').elim
      · rw [Finset.sum_eq_zero (fun a0 ha0 => Finset.sum_eq_zero fun s0 _ => by
            simp [MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, show a0 ≠ a' from fun h => ha' (h ▸ ha0)]),
          Polynomial.notMem_support_iff.mp ha', MvPolynomial.coeff_zero, Finsupp.zero_apply]
    · intro e0 _ he0; exact Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun s0 _ => by
        simp [MvPolynomial.coeff_monomial, he0]
    · intro h'; exact (h' he').elim
  · rw [Finset.sum_eq_zero (fun e0 he0 => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun s0 _ => by
        simp [MvPolynomial.coeff_monomial, show e0 ≠ e' from fun h => he' (h ▸ he0)]),
      MvPolynomial.notMem_support_iff.mp he', Polynomial.coeff_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply]

lemma isOnePole_centerSource (α w : L) {R : Source2} (hR1 : IsOnePole R) :
    IsOnePole (centerSource α w R) := by
  rw [← ofPoly4_toPoly4 hR1]
  induction toPoly4 R using MvPolynomial.induction_on with
  | C f =>
    have : centerSource α w (ofPoly4 (MvPolynomial.C f)) =
        ofPoly4 (MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C α) f)) := by
      induction f using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n c =>
        simp only [ofPoly4, centerSource, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq, Polynomial.map_add,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [this]; exact isOnePole_ofPoly4 _
  | add p q hp hq => rw [map_add, map_add]; exact isOnePole_add hp hq
  | mul_X p l hp =>
    rw [map_mul, map_mul]; refine isOnePole_mul hp ?_
    match l with
    | 0 =>
      have : centerSource α w (ofPoly4 (MvPolynomial.X 0)) =
          ofPoly4 (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C w)) := by simp [ofPoly4, centerSource]
      rw [this]; exact isOnePole_ofPoly4 _
    | 1 =>
      have : centerSource α w (ofPoly4 (MvPolynomial.X 1)) = ofPoly4 (MvPolynomial.X 1) := by simp [ofPoly4, centerSource]
      rw [this]; exact isOnePole_ofPoly4 _
    | 2 =>
      have : centerSource α w (ofPoly4 (MvPolynomial.X 2)) = ofPoly4 (MvPolynomial.X 2) := by simp [ofPoly4, centerSource]
      rw [this]; exact isOnePole_ofPoly4 _
    | 3 =>
      have : centerSource α w (ofPoly4 (MvPolynomial.X 3)) = ofPoly4 (MvPolynomial.X 3) := by simp [ofPoly4, centerSource]
      rw [this]; exact isOnePole_ofPoly4 _

lemma isOnePole_shearSource {R : Source2} (hR1 : IsOnePole R) :
    IsOnePole (shearSource R) := by
  rw [← ofPoly4_toPoly4 hR1]
  induction toPoly4 R using MvPolynomial.induction_on with
  | C f =>
    have : shearSource (ofPoly4 (MvPolynomial.C f)) = ofPoly4 (MvPolynomial.C f) := by simp [ofPoly4, shearSource]
    rw [this]; exact isOnePole_ofPoly4 _
  | add p q hp hq => rw [map_add, map_add]; exact isOnePole_add hp hq
  | mul_X p l hp =>
    rw [map_mul, map_mul]; refine isOnePole_mul hp ?_
    match l with
    | 0 =>
      have : shearSource (ofPoly4 (MvPolynomial.X 0)) =
          ofPoly4 (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
            MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
            MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0) := by
        rw [map_add, map_sub, map_mul, map_mul, map_mul]
        simp [ofPoly4, shearSource]
      rw [this]; exact isOnePole_ofPoly4 _
    | 1 =>
      have : shearSource (ofPoly4 (MvPolynomial.X 1)) = ofPoly4 (MvPolynomial.X 1) := by simp [ofPoly4, shearSource]
      rw [this]; exact isOnePole_ofPoly4 _
    | 2 =>
      have : shearSource (ofPoly4 (MvPolynomial.X 2)) = ofPoly4 (MvPolynomial.X 2) := by simp [ofPoly4, shearSource]
      rw [this]; exact isOnePole_ofPoly4 _
    | 3 =>
      have : shearSource (ofPoly4 (MvPolynomial.X 3)) = ofPoly4 (MvPolynomial.X 3) := by simp [ofPoly4, shearSource]
      rw [this]; exact isOnePole_ofPoly4 _

lemma isOnePole_fwdSource0 {R : Source2} (hR1 : IsOnePole R) :
    IsOnePole (fwdSource0 R) := by
  rw [← ofPoly4_toPoly4 hR1]
  induction toPoly4 R using MvPolynomial.induction_on with
  | C f =>
    have : fwdSource0 (ofPoly4 (MvPolynomial.C f)) = ofPoly4 (MvPolynomial.C f) := by simp [ofPoly4, fwdSource0]
    rw [this]; exact isOnePole_ofPoly4 _
  | add p q hp hq => rw [map_add, map_add]; exact isOnePole_add hp hq
  | mul_X p l hp =>
    rw [map_mul, map_mul]; refine isOnePole_mul hp ?_
    match l with
    | 0 =>
      have : fwdSource0 (ofPoly4 (MvPolynomial.X 0)) = ofPoly4 (MvPolynomial.C Polynomial.X * MvPolynomial.X 0) := by
        simp [ofPoly4, fwdSource0]
      rw [this]; exact isOnePole_ofPoly4 _
    | 1 =>
      have : fwdSource0 (ofPoly4 (MvPolynomial.X 1)) = ofPoly4 (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0) := by
        simp [ofPoly4, fwdSource0]
      rw [this]; exact isOnePole_ofPoly4 _
    | 2 =>
      have : fwdSource0 (ofPoly4 (MvPolynomial.X 2)) = ofPoly4 (MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1) := by
        simp [ofPoly4, fwdSource0]
      rw [this]; exact isOnePole_ofPoly4 _
    | 3 =>
      have : fwdSource0 (ofPoly4 (MvPolynomial.X 3)) = ofPoly4 (MvPolynomial.X 3) := by simp [ofPoly4, fwdSource0]
      rw [this]; exact isOnePole_ofPoly4 _

lemma z0Slice_centerSource (α w : L) (j : ℕ) (P : Source2) :
    z0Slice j (centerSource α w P) = localCenter α w (z0Slice j P) := by
  classical
  have hcenter_loc (Q : LocalJet L) :
      centerSource α w (localJetToSource Q) = localJetToSource (localCenter α w Q) := by
    have hhom : (centerSource α w).comp localJetToSource =
        localJetToSource.comp (localCenter α w).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro f
        simp only [RingHom.comp_apply, localJetToSource, centerSource, MvPolynomial.map_C,
          Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, localCenter, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          MvPolynomial.mapAlgHom_apply, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        apply congrArg MvPolynomial.C
        induction f using Polynomial.induction_on' with
        | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
        | monomial k b =>
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_C, Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
            Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq, Polynomial.map_add]
      · intro l; fin_cases l <;> dsimp only <;> simp [centerSource, localJetToSource, localCenter]
    exact RingHom.congr_fun hhom Q
  have hmon (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) (c : L) :
      z0Slice j (centerSource α w (MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s c)))) =
      localCenter α w (z0Slice j (MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s c)))) := by
    rw [source_monomial_factor, map_mul,
      show centerSource α w (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial s c))) =
        MvPolynomial.C (Polynomial.C (MvPolynomial.monomial s c)) by simp [centerSource],
      hcenter_loc, z0Slice_C_mul_localJetToSource, z0Slice_C_mul_localJetToSource]
    split_ifs <;> simp [map_smul, map_zero]
  conv_lhs => rw [source_as_triple_sum P]
  conv_rhs => rw [source_as_triple_sum P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ =>
    hmon e a s (coeffAt2 P e a s)

lemma z0Slice_shearSource (j : ℕ) (P : Source2) :
    z0Slice j (shearSource P) = localShear L (z0Slice j P) := by
  classical
  have hsh_loc (Q : LocalJet L) : shearSource (localJetToSource Q) = localJetToSource (localShear L Q) := by
    have hhom : shearSource.toRingHom.comp localJetToSource =
        localJetToSource.comp (localShear L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro p; simp [shearSource, localJetToSource, localShear]
      · intro l; fin_cases l <;> dsimp only <;> simp [shearSource, localJetToSource, localShear]
    exact RingHom.congr_fun hhom Q
  have hmon (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) (c : L) :
      z0Slice j (shearSource (MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s c)))) =
      localShear L (z0Slice j (MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s c)))) := by
    rw [source_monomial_factor, map_mul,
      show shearSource (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial s c))) =
        MvPolynomial.C (Polynomial.C (MvPolynomial.monomial s c)) by simp [shearSource],
      hsh_loc, z0Slice_C_mul_localJetToSource, z0Slice_C_mul_localJetToSource]
    split_ifs <;> simp [localShear_smul, map_zero]
  conv_lhs => rw [source_as_triple_sum P]
  conv_rhs => rw [source_as_triple_sum P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ =>
    hmon e a s (coeffAt2 P e a s)

lemma z0Slice_fwdSource0 (j : ℕ) (P : Source2) :
    z0Slice j (fwdSource0 P) = fwdLocal L 1 0 (z0Slice j P) := by
  classical
  have h1 (Q : LocalJet L) : fwdSource0 (localJetToSource Q) = localJetToSource (fwdLocal L 1 0 Q) := by
    have hhom : fwdSource0.toRingHom.comp localJetToSource =
        localJetToSource.comp (fwdLocal L 1 0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro p; simp [fwdSource0, localJetToSource, fwdLocal]
      · intro l; fin_cases l
        · dsimp only; simp [fwdSource0, localJetToSource, fwdLocal]
        · dsimp only; simp [fwdSource0, localJetToSource, fwdLocal]
        · dsimp only; have h0 : hasse2 (0 : Polynomial L) = 0 := by simpa using hasse2_C (0 : L)
          simp [fwdSource0, localJetToSource, fwdLocal, hasse2_X, h0]
    exact RingHom.congr_fun hhom Q
  have hmon (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) (c : L) :
      z0Slice j (fwdSource0 (MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s c)))) =
      fwdLocal L 1 0 (z0Slice j (MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial s c)))) := by
    rw [source_monomial_factor, map_mul,
      show fwdSource0 (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial s c))) =
        MvPolynomial.C (Polynomial.C (MvPolynomial.monomial s c)) by simp [fwdSource0],
      h1, z0Slice_C_mul_localJetToSource, z0Slice_C_mul_localJetToSource]
    split_ifs <;> simp [fwdLocal1_smul, map_zero]
  conv_lhs => rw [source_as_triple_sum P]
  conv_rhs => rw [source_as_triple_sum P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ =>
    hmon e a s (coeffAt2 P e a s)

/-- `fwdSource0 (centerSource α w P)` mapped to `RawSource2` (with `X ↦ X - α`) equals
`forward2Gen ((X - C α)^1) (C w) P`! -/
lemma fwdSource0_centerSource_to_forward2Gen (α w : L) (P : Source2) :
    let shBack : RawSource2 →+* RawSource2 :=
      MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C (algebraMap L SeedField α))).toRingHom
    shBack (MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))
      (fwdSource0 (centerSource α w P))) =
    forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) P := by
  let shBack : RawSource2 →+* RawSource2 :=
    MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C (algebraMap L SeedField α))).toRingHom
  have hhom : shBack.comp ((MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))).comp
      (fwdSource0.toRingHom.comp (centerSource α w))) =
      (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      have h1 : centerSource α w (MvPolynomial.C f) =
          MvPolynomial.C (f.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α))) := by
        simp [centerSource]
      have h2 : fwdSource0 (MvPolynomial.C (f.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)))) =
          MvPolynomial.C (f.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α))) := by
        simp [fwdSource0]
      have h3 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (MvPolynomial.C f) =
          MvPolynomial.C (f.map (algebraMap SeedPoly SeedField)) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C f) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      rw [h1, h2, h3, MvPolynomial.map_C, Polynomial.coe_mapRingHom]
      simp only [shBack, MvPolynomial.map_C]
      congr 1
      clear h1 h2 h3
      induction f using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, hp, hq]
      | monomial k c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_mul, map_pow, map_add,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe, Polynomial.aeval_C,
          Polynomial.aeval_X, Polynomial.algebraMap_eq]
        have hα : (algebraMap SeedPoly SeedField) (MvPolynomial.C α) = algebraMap L SeedField α :=
          (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm
        rw [hα]; ring
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      match j with
      | 0 =>
        have h3 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (MvPolynomial.X 0) =
            MvPolynomial.C (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) * MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.C (algebraMap L SeedField w)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']
          simp [pow_one]
        rw [h3]
        simp [centerSource, fwdSource0, shBack, IsScalarTower.algebraMap_apply L SeedPoly SeedField]
      | 1 =>
        have h3 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (MvPolynomial.X 1) =
            MvPolynomial.C (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) * MvPolynomial.X 1 +
            MvPolynomial.X 0 := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']
          simp [pow_one]
        rw [h3]
        simp [centerSource, fwdSource0, shBack]
      | 2 =>
        have h3 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (MvPolynomial.X 2) =
            MvPolynomial.C (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) * MvPolynomial.X 2 +
            MvPolynomial.X 1 := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']
          have h0 : hasse2 (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) = 0 := by
            rw [sub_eq_add_neg, hasse2_add, hasse2_X, ← map_neg, hasse2_C, add_zero]
          simp [pow_one, hasse2_C, h0]
        rw [h3]
        simp [centerSource, fwdSource0, shBack]
  exact RingHom.congr_fun hhom P

/-- `X^v ∣ shearSource (centerSource α w θ)` iff `v ≤ localVal α 1 (C w) θ` (for `θ ≠ 0`). -/
lemma X_pow_dvd_shearSource_iff (α w : L) {θ : Source2} (hθ : θ ≠ 0) (v : ℕ) :
    (MvPolynomial.C (Polynomial.X ^ v : Polynomial SeedPoly) : Source2) ∣ shearSource (centerSource α w θ) ↔
    v ≤ localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ := by
  have hFne : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) θ ≠ 0 :=
    fun h => hθ (forward2Gen_pow_injective α 1 _ (h.trans (map_zero _).symm))
  rw [← t_pow_dvd_forward2Gen_iff α 1 (Polynomial.C (algebraMap L SeedField w)) θ hFne v]
  rw [← fwdSource0_centerSource_to_forward2Gen α w θ]
  -- Pull back along the isomorphism `shBack` and injective `SeedPoly ↪ SeedField`, and `fwdToShearSource`!
  let inc : Source2 →+* RawSource2 := MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))
  let shBack : RawSource2 →+* RawSource2 :=
    MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C (algebraMap L SeedField α))).toRingHom
  let shFwd : RawSource2 →+* RawSource2 :=
    MvPolynomial.map (Polynomial.aeval (Polynomial.X + Polynomial.C (algebraMap L SeedField α))).toRingHom
  have hsh_comp : shFwd.comp shBack = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, shFwd, shBack, MvPolynomial.map_C]
      congr 1
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp only [RingHom.coe_coe, map_add, ha, hb]
      | monomial n c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          RingHom.coe_coe, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Polynomial.algebraMap_eq, map_sub, add_sub_cancel_right]
    · intro j; simp [shFwd, shBack]
  have hsh_comp2 : shBack.comp shFwd = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, shFwd, shBack, MvPolynomial.map_C]
      congr 1
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp only [RingHom.coe_coe, map_add, ha, hb]
      | monomial n c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          RingHom.coe_coe, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Polynomial.algebraMap_eq, map_add, sub_add_cancel]
    · intro j; simp [shFwd, shBack]
  have hstep1 : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ v) : RawSource2) ∣
        shBack (inc (fwdSource0 (centerSource α w θ))) ↔
      (MvPolynomial.C (Polynomial.X ^ v) : RawSource2) ∣ inc (fwdSource0 (centerSource α w θ)) := by
    constructor
    · intro h
      have h2 := map_dvd shFwd h
      rw [show shFwd (shBack _) = _ from RingHom.congr_fun hsh_comp _] at h2
      rwa [show shFwd (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ v)) =
          (MvPolynomial.C (Polynomial.X ^ v) : RawSource2) by
        simp only [shFwd, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          RingHom.coe_coe]
        congr 1; simp] at h2
    · intro h
      have h2 := map_dvd shBack h
      rwa [show shBack (MvPolynomial.C (Polynomial.X ^ v)) =
          (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ v) : RawSource2) by
        simp only [shBack, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          RingHom.coe_coe, map_pow, Polynomial.aeval_X]] at h2
  have hstep2 : (MvPolynomial.C (Polynomial.X ^ v) : RawSource2) ∣ inc (fwdSource0 (centerSource α w θ)) ↔
      (MvPolynomial.C (Polynomial.X ^ v) : Source2) ∣ fwdSource0 (centerSource α w θ) := by
    constructor
    · intro hdvd
      have hzero (e : Fin 3 →₀ ℕ) (a : ℕ) (ha : a < v) :
          ((fwdSource0 (centerSource α w θ)).coeff e).coeff a = 0 := by
        obtain ⟨U, hU⟩ := hdvd
        have hc := congrArg (fun R : RawSource2 => (R.coeff e).coeff a) hU
        rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega)] at hc
        simp only [inc, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map] at hc
        exact IsFractionRing.injective SeedPoly SeedField (hc.trans (map_zero _).symm)
      refine ⟨∑ e ∈ (fwdSource0 (centerSource α w θ)).support,
        MvPolynomial.monomial e (((fwdSource0 (centerSource α w θ)).coeff e) /ₘ Polynomial.X ^ v), ?_⟩
      apply MvPolynomial.ext; intro e
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      by_cases he : e ∈ (fwdSource0 (centerSource α w θ)).support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl]
          have hXd : Polynomial.X ^ v ∣ (fwdSource0 (centerSource α w θ)).coeff e :=
            Polynomial.X_pow_dvd_iff.mpr (hzero e)
          have hmod : (fwdSource0 (centerSource α w θ)).coeff e %ₘ Polynomial.X ^ v = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow v)).mpr hXd
          have hdm := Polynomial.modByMonic_add_div ((fwdSource0 (centerSource α w θ)).coeff e)
            (Polynomial.X ^ v)
          rw [hmod, zero_add] at hdm; exact hdm.symm
        · intro d _ hd; rw [MvPolynomial.coeff_monomial, if_neg hd]
        · intro h'; exact (h' he).elim
      · rw [Finset.sum_eq_zero (fun d hd => by rw [MvPolynomial.coeff_monomial, if_neg (show d ≠ e from fun h => he (h ▸ hd))]),
          mul_zero, MvPolynomial.notMem_support_iff.mp he]
    · intro h; simpa [inc, MvPolynomial.map_C] using map_dvd inc h
  have hstep3 : (MvPolynomial.C (Polynomial.X ^ v) : Source2) ∣ fwdSource0 (centerSource α w θ) ↔
      (MvPolynomial.C (Polynomial.X ^ v) : Source2) ∣ shearSource (centerSource α w θ) := by
    let shearToFwdSrc : Source2 →ₐ[Polynomial SeedPoly] Source2 :=
      MvPolynomial.aeval
        ![MvPolynomial.X 2,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2]
    have hinv : shearToFwdSrc.comp fwdToShearSource = AlgHom.id _ _ := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j
      · dsimp only; simp [shearToFwdSrc, fwdToShearSource]; ring
      · dsimp only; simp [shearToFwdSrc, fwdToShearSource]; ring
      · dsimp only; simp [shearToFwdSrc, fwdToShearSource]
    rw [← fwdToShearSource_comp_fwdSource0]
    constructor
    · intro h; simpa [fwdToShearSource] using map_dvd fwdToShearSource.toRingHom h
    · intro h
      have h2 := map_dvd shearToFwdSrc.toRingHom h
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
      rw [show shearToFwdSrc (fwdToShearSource _) = _ from AlgHom.congr_fun hinv _] at h2
      simpa [shearToFwdSrc] using h2
  rw [hstep1, hstep2, hstep3]

/-! ### 2. Ordinary-Node Local Quotient Codimension Bound -/

/-- **Ordinary-Node Local Quotient Theorem:**
For `θ` 1-pole of caps `(d, r, h, a)` (`d ≤ D`, `r ≤ w`, `h ≤ u`, `a ≤ A`) with local order
`v = localVal α 1 (C w_x) θ` at an ordinary node `(α, w_x)`, and ANY `s : ℕ`, there exists an
`L`-submodule `K_ord ≤ TriRectAmbient D w w u A 0` such that:
1. `finrank L (U ⧸ (U ⊓ K_ord)) ≤ (A + 1) * triRank s D w w u - (A + 1 - a) * triRank (s - v) (D - d) (w - r) (w - r) (u - h)`
   for EVERY finite-dimensional `U ≤ TriRectAmbient D w w u A 0`;
2. Every `M ∈ K_ord` satisfies `(X - C α)^s ∣ evalAt2 M z S` at every `(z, S)` with
   `(liftPoly S).eval α = w_x` and `evalAt2 θ z S = 0`. -/
theorem ord_quotient_codim_le {D w u A d r h a s : ℕ}
    (hd : d ≤ D) (hr : r ≤ w) (hh : h ≤ u) (ha : a ≤ A)
    (α w_x : L) {θ : Source2} (hθ1 : IsOnePole θ) (hθne : θ ≠ 0)
    (hθ_rect : θ ∈ TriRectAmbient d r r h a 0) :
    let v := localVal α 1 (Polynomial.C (algebraMap L SeedField w_x)) θ
    ∃ K_ord : Submodule L Source2,
      (∀ (U : Submodule L Source2) [Module.Finite L U],
        U ≤ TriRectAmbient D w w u A 0 →
        (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_ord : Submodule L Source2) : ℤ) ≤
          ((A + 1 : ℕ) : ℤ) * (triRank s D w w u : ℤ) -
          (((A + 1 - a : ℕ) : ℤ) * (triRank (s - v) (D - d) (w - r) (w - r) (u - h) : ℤ))) ∧
      (∀ M ∈ K_ord, M ∈ TriRectAmbient D w w u A 0 →
        ∀ {z : K} {S : Polynomial K},
          (liftPoly S).eval α = w_x → evalAt2 θ z S = 0 →
          (Polynomial.X - Polynomial.C α) ^ s ∣ evalAt2 M z S) := by
  classical
  dsimp only
  set v := localVal α 1 (Polynomial.C (algebraMap L SeedField w_x)) θ
  set D2 := D - d
  set w2 := w - r
  set u2 := u - h
  set A2 := A - a
  -- Step 1: Target `Target_ord := Fin (A + 1) → range (localOrdContact L s D w w u)`.
  let T_big := localOrdContact L s D w w u
  let T_sm := localOrdContact L (s - v) D2 w2 w2 u2
  have hbig_ff : Module.Finite L (LinearMap.range T_big) ∧ Module.Free L (LinearMap.range T_big) := by
    refine range_localTrunc_free_finite s D (LinearMap.range T_big) fun P hP m hm => ?_
    obtain ⟨Q, rfl⟩ := hP
    have hQ_supp : ∀ e ∈ Q.1.support, grade2 e ≤ D := fun e he => by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      by_contra hgt; exact Polynomial.mem_support_iff.mp hb (Q.2 e b (fun hc => hgt hc.1.1))
    have hm_sh : m ∈ (localShear L Q.1).support := by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
      have hnz : ((localTrunc L s (localShear L Q.1)).coeff m).coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
      rw [coeff_localTrunc] at hnz
      split_ifs at hnz
      · exact MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
      · exact (hnz rfl).elim
    refine ⟨localShear_grade2_le hQ_supp m hm_sh, fun a ha => ?_⟩
    have hnz : ((localTrunc L s (localShear L Q.1)).coeff m).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
    rw [coeff_localTrunc] at hnz; split_ifs at hnz with hlt
    · exact hlt
    · exact (hnz rfl).elim
  have hsm_ff : Module.Finite L (LinearMap.range T_sm) ∧ Module.Free L (LinearMap.range T_sm) := by
    refine range_localTrunc_free_finite (s - v) D2 (LinearMap.range T_sm) fun P hP m hm => ?_
    obtain ⟨Q, rfl⟩ := hP
    have hQ_supp : ∀ e ∈ Q.1.support, grade2 e ≤ D2 := fun e he => by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      by_contra hgt; exact Polynomial.mem_support_iff.mp hb (Q.2 e b (fun hc => hgt hc.1.1))
    have hm_sh : m ∈ (localShear L Q.1).support := by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
      have hnz : ((localTrunc L (s - v) (localShear L Q.1)).coeff m).coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
      rw [coeff_localTrunc] at hnz
      split_ifs at hnz
      · exact MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
      · exact (hnz rfl).elim
    refine ⟨localShear_grade2_le hQ_supp m hm_sh, fun a ha => ?_⟩
    have hnz : ((localTrunc L (s - v) (localShear L Q.1)).coeff m).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
    rw [coeff_localTrunc] at hnz; split_ifs at hnz with hlt
    · exact hlt
    · exact (hnz rfl).elim
  haveI : Module.Finite L (LinearMap.range T_big) := hbig_ff.1
  haveI : Module.Free L (LinearMap.range T_big) := hbig_ff.2
  haveI : Module.Finite L (LinearMap.range T_sm) := hsm_ff.1
  haveI : Module.Free L (LinearMap.range T_sm) := hsm_ff.2
  let Target := Fin (A + 1) → LocalJet L
  let TgtSub : Submodule L Target := Submodule.pi Set.univ fun _ => LinearMap.range T_big
  have hfin_TgtSub : Module.Finite L TgtSub := by
    let ePi : TgtSub ≃ₗ[L] (Fin (A + 1) → LinearMap.range T_big) :=
      { toFun := fun x j => ⟨x.1 j, x.2 j (Set.mem_univ j)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun j => (y j).1, fun j _ => (y j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Module.Finite.equiv ePi.symm
  have hdim_TgtSub : Module.finrank L TgtSub = (A + 1) * triRank s D w w u := by
    let ePi : TgtSub ≃ₗ[L] (Fin (A + 1) → LinearMap.range T_big) :=
      { toFun := fun x j => ⟨x.1 j, x.2 j (Set.mem_univ j)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun j => (y j).1, fun j _ => (y j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq ePi, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, triOrdContact_finrank_eq L s D w w u]
  -- Step 2: Evaluation map `ordMap : Source2 →ₗ[L] Target`, sending `M ↦ (j ↦ localTrunc s (localShear (localCenter α w_x (z0Slice j M))))`.
  let ordMap : Source2 →ₗ[L] Target :=
    { toFun := fun M j => localTrunc L s (localShear L (localCenter α w_x (z0Slice j.1 M)))
      map_add' := fun P Q => by funext j; simp only [Pi.add_apply, map_add]; rfl
      map_smul' := fun c P => by funext j; simp only [RingHom.id_apply, Pi.smul_apply, map_smul, localShear_smul]; rfl }
  have hord_mem_TgtSub : ∀ M ∈ TriRectAmbient D w w u A 0, ordMap M ∈ TgtSub := by
    intro M hM j _
    -- `localTrunc s (localCenter α w_x (z0Slice j.1 M))` lies in `LocalTri L s D w w u` and has the same `localTrunc s ∘ localShear`!
    set P0 := localCenter α w_x (z0Slice j.1 M)
    have hP0_supp : ∀ e ∈ P0.support, TriSupport D w w u e := by
      refine localCenter_preserves_triSupport α w_x fun e he => ?_
      have hnz : (z0Slice j.1 M).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      obtain ⟨a0, ha0⟩ := Polynomial.support_nonempty.mpr hnz
      have hnz' : coeffAt2 M e a0 (Finsupp.single 0 j.1) ≠ 0 := by
        rw [← coeff_z0Slice]; exact Polynomial.mem_support_iff.mp ha0
      by_contra hnot; exact hnz' (hM e a0 (Finsupp.single 0 j.1) (fun hc => hnot hc.1))
    have htr_mem : localTrunc L s P0 ∈ LocalTri L s D w w u := by
      intro e a hnot
      rw [coeff_localTrunc]
      split_ifs with ha
      · by_contra hnz
        have he : e ∈ P0.support := MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
        exact hnot ⟨hP0_supp e he, ha⟩
      · rfl
    refine ⟨⟨localTrunc L s P0, htr_mem⟩, ?_⟩
    change localTrunc L s (localShear L (localTrunc L s P0)) = localTrunc L s (localShear L P0)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, localTrunc_eq_zero_iff]
    have hdvd_diff : (MvPolynomial.C (Polynomial.X ^ s) : LocalJet L) ∣ localTrunc L s P0 - P0 := by
      rw [← localTrunc_eq_zero_iff, map_sub]
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
      simp only [MvPolynomial.coeff_sub, Polynomial.coeff_sub, coeff_localTrunc,
        MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
      split_ifs <;> simp
    simpa [localShear] using map_dvd (localShear L).toRingHom hdvd_diff
  -- Step 3: Allowed subspace `Allowed ≤ TgtSub` via `θ` times unrestricted `LocalTri L (s - v) D2 w2 w2 u2`!
  set Θ_sh : Source2 := shearSource (centerSource α w_x θ)
  have hΘ_dvd : (MvPolynomial.C (Polynomial.X ^ v : Polynomial SeedPoly) : Source2) ∣ Θ_sh :=
    (X_pow_dvd_shearSource_iff α w_x hθne v).mpr le_rfl
  have hΘ_ndvd : ¬ (MvPolynomial.C (Polynomial.X ^ (v + 1) : Polynomial SeedPoly) : Source2) ∣ Θ_sh := by
    intro h; have := (X_pow_dvd_shearSource_iff α w_x hθne (v + 1)).mp h; omega
  obtain ⟨Θ_0, hΘ_0⟩ := hΘ_dvd
  have hΘ_0_ndvd : ¬ (MvPolynomial.C Polynomial.X : Source2) ∣ Θ_0 := by
    rintro ⟨U, hU⟩
    apply hΘ_ndvd
    refine ⟨U, ?_⟩
    rw [hΘ_0, hU, pow_succ, map_mul]; ring
  -- Right inverse choosing a preimage in `LocalTri L (s - v) D2 w2 w2 u2` for each basis vector of `range T_sm`:
  let bSm := Module.finBasis L (LinearMap.range T_sm)
  have hbSm_card : Fintype.card (Fin (Module.finrank L (LinearMap.range T_sm))) = triRank (s - v) D2 w2 w2 u2 := by
    rw [Fintype.card_fin, triOrdContact_finrank_eq L (s - v) D2 w2 w2 u2]
  have hpre : ∀ idx, ∃ q : LocalTri L (s - v) D2 w2 w2 u2, T_sm q = (bSm idx).1 :=
    fun idx => (bSm idx).2
  choose qSm hqSm using hpre
  let qLift : LinearMap.range T_sm →ₗ[L] LocalJet L :=
    bSm.constr L fun idx => (qSm idx).1
  have hqLift_spec (y : LinearMap.range T_sm) :
      localTrunc L (s - v) (localShear L (qLift y)) = y.1 := by
    have hlin : ((localTrunc L (s - v)).comp ((localShear L).restrictScalars L).toLinearMap).comp qLift =
        (LinearMap.range T_sm).subtype := by
      apply bSm.ext; intro idx
      simp only [LinearMap.comp_apply, qLift, Module.Basis.constr_basis, Submodule.coe_subtype]
      exact hqSm idx
    exact LinearMap.congr_fun hlin y
  have hqLift_mem (y : LinearMap.range T_sm) : qLift y ∈ LocalTri L (s - v) D2 w2 w2 u2 := by
    have hspan : qLift y ∈ Submodule.span L (Set.range fun idx => (qSm idx).1) := by
      rw [← bSm.sum_repr y, map_sum]
      refine Submodule.sum_mem _ fun idx _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (by simp only [qLift, Module.Basis.constr_basis]; exact Submodule.subset_span ⟨idx, rfl⟩)
    exact (Submodule.span_le.mpr (by rintro _ ⟨idx, rfl⟩; exact (qSm idx).2)) hspan
  -- Global `Source2` lift `qSrc : (Fin (A2 + 1) → range T_sm) →ₗ[L] Source2` (in centered coordinates!):
  let qSrc : (Fin (A2 + 1) → LinearMap.range T_sm) →ₗ[L] Source2 :=
    { toFun := fun y => ∑ k : Fin (A2 + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
          localJetToSource (qLift (y k))
      map_add' := fun y1 y2 => by simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro k _
        simp only [Pi.smul_apply, map_smul]
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro u0
        simp only [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, smul_eq_mul]
        change (MvPolynomial.X 0 ^ k.1 * ((localJetToSource (c • qLift (y k))).coeff e).coeff b).coeff u0 = _
        have hsc : localJetToSource (c • qLift (y k)) = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) *
            localJetToSource (qLift (y k)) := by
          apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro b'; apply MvPolynomial.ext; intro s'
          rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          change coeffAt2 (localJetToSource (c • qLift (y k))) e' b' s' =
            (MvPolynomial.C c * (((localJetToSource (qLift (y k))).coeff e').coeff b')).coeff s'
          rw [MvPolynomial.coeff_C_mul]
          change coeffAt2 (localJetToSource (c • qLift (y k))) e' b' s' =
            c * coeffAt2 (localJetToSource (qLift (y k))) e' b' s'
          rw [coeffAt2_localJetToSource, coeffAt2_localJetToSource, MvPolynomial.coeff_smul,
            Polynomial.coeff_smul, smul_eq_mul]
          split_ifs <;> simp
        rw [hsc, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, ← mul_assoc, mul_comm (MvPolynomial.X 0 ^ k.1),
          mul_assoc, MvPolynomial.coeff_C_mul] }
  -- Map `allowMap : (Fin (A2 + 1) → range T_sm) →ₗ[L] Target` sending `y ↦ (j ↦ localTrunc s (z0Slice j (Θ_sh * shearSource (qSrc y))))`:
  let allowMap : (Fin (A2 + 1) → LinearMap.range T_sm) →ₗ[L] Target :=
    { toFun := fun y j => localTrunc L s (z0Slice j.1 (Θ_sh * shearSource (qSrc y)))
      map_add' := fun y1 y2 => by funext j; simp only [Pi.add_apply, map_add, mul_add]; rfl
      map_smul' := fun c y => by
        funext j; simp only [RingHom.id_apply, Pi.smul_apply, map_smul, shearSource_smul, mul_smul_comm]; rfl }
  -- Property A: `allowMap y ∈ TgtSub` because `centerSource α w_x θ * qSrc y` lies in `TriRectAmbient D w w u A 0`!
  have hallow_mem_TgtSub (y : Fin (A2 + 1) → LinearMap.range T_sm) : allowMap y ∈ TgtSub := by
    have hprod_rect : centerSource α w_x θ * qSrc y ∈ TriRectAmbient D w w u A 0 := by
      have hθc_rect : centerSource α w_x θ ∈ TriRectAmbient d r r h a 0 := by
        intro e b s0 hnot
        by_contra hnz
        have hs1 : s0 1 = 0 := isOnePole_centerSource α w_x hθ1 e b s0 hnz
        have hs0_eq : s0 = Finsupp.single 0 (s0 0) := by ext l; fin_cases l <;> dsimp only <;> simp [hs1]
        rw [hs0_eq, ← coeff_z0Slice, z0Slice_centerSource] at hnz
        have he_mem : e ∈ (localCenter α w_x (z0Slice (s0 0) θ)).support :=
          MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
        have htri : TriSupport d r r h e := by
          refine localCenter_preserves_triSupport α w_x (fun e' he' => ?_) e he_mem
          obtain ⟨b', hb'⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he')
          have hnz' : coeffAt2 θ e' b' (Finsupp.single 0 (s0 0)) ≠ 0 := by
            rw [← coeff_z0Slice]; exact Polynomial.mem_support_iff.mp hb'
          by_contra hnt; exact hnz' (hθ_rect e' b' _ (fun hc => hnt hc.1))
        have hs0_le : s0 0 ≤ a := by
          by_contra hgt
          have hz : z0Slice (s0 0) θ = 0 := by
            apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro b'
            rw [coeff_z0Slice, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
            exact hθ_rect e' b' (Finsupp.single 0 (s0 0)) (fun hc => hgt (by simpa using hc.2.1))
          rw [hz, map_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hnz
          exact hnz rfl
        exact hnot ⟨htri, hs0_le, by omega⟩
      have hq_rect : qSrc y ∈ TriRectAmbient D2 w2 w2 u2 A2 0 := by
        dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
        refine Submodule.sum_mem _ fun k _ => ?_
        intro e b s0 hnot
        change (((MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
          localJetToSource (qLift (y k))).coeff e).coeff b).coeff s0 = 0
        rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · rw [one_mul]
          change coeffAt2 (localJetToSource (qLift (y k))) e b (s0 - Finsupp.single 0 k.1) = 0
          rw [coeffAt2_localJetToSource]
          split_ifs with hsub
          · have hs0_eq : s0 = Finsupp.single 0 k.1 := le_antisymm (tsub_eq_zero_iff_le.mp hsub) hle
            have hrect : RectParam A2 0 s0 := by
              rw [hs0_eq]; exact ⟨by simpa using Nat.lt_succ_iff.mp k.2, by simp⟩
            have hnt : ¬ TriSupport D2 w2 w2 u2 e := fun ht => hnot ⟨ht, hrect⟩
            exact (hqLift_mem (y k)) e b (fun hc => hnt hc.1)
          · rfl
        · rfl
      -- Product of `TriRectAmbient d r r h a 0` and `TriRectAmbient D2 w2 w2 u2 A2 0` lies in `TriRectAmbient D w w u A 0`:
      intro e b s0 hnot
      change (((centerSource α w_x θ * qSrc y).coeff e).coeff b).coeff s0 = 0
      rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun ⟨e1, e2⟩ he12 => ?_
      rw [Finset.mem_antidiagonal] at he12
      rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun ⟨b1, b2⟩ _ => ?_
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨s1, s2⟩ hs12 => ?_
      rw [Finset.mem_antidiagonal] at hs12
      by_cases h1 : TriSupport d r r h e1 ∧ RectParam a 0 s1
      · by_cases h2 : TriSupport D2 w2 w2 u2 e2 ∧ RectParam A2 0 s2
        · exfalso; apply hnot
          rw [← he12, ← hs12]
          rcases h1 with ⟨⟨h1D, h1t, h1u, h1w⟩, ⟨h1a, h1b⟩⟩
          rcases h2 with ⟨⟨h2D, h2t, h2u, h2w⟩, ⟨h2a, h2b⟩⟩
          refine ⟨⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩,
            ⟨by simp; omega, by simp; omega⟩⟩
        · rw [show (((qSrc y).coeff e2).coeff b2).coeff s2 = 0 from hq_rect e2 b2 s2 h2, mul_zero]
      · rw [show (((centerSource α w_x θ).coeff e1).coeff b1).coeff s1 = 0 from hθc_rect e1 b1 s1 h1, zero_mul]
    intro j _
    -- `z0Slice j (Θ_sh * shearSource (qSrc y)) = localShear L (z0Slice j (centerSource α w_x θ * qSrc y))`!
    have hslice_eq : z0Slice j.1 (Θ_sh * shearSource (qSrc y)) =
        localShear L (z0Slice j.1 (centerSource α w_x θ * qSrc y)) := by
      rw [← map_mul shearSource, z0Slice_shearSource]
    dsimp only [allowMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hslice_eq]
    set P0 := z0Slice j.1 (centerSource α w_x θ * qSrc y)
    have hP0_supp : ∀ e ∈ P0.support, TriSupport D w w u e := by
      intro e he
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      have hnz : coeffAt2 (centerSource α w_x θ * qSrc y) e b0 (Finsupp.single 0 j.1) ≠ 0 := by
        rw [← coeff_z0Slice]; exact Polynomial.mem_support_iff.mp hb0
      by_contra hnt; exact hnz (hprod_rect e b0 _ (fun hc => hnt hc.1))
    have htr_mem : localTrunc L s P0 ∈ LocalTri L s D w w u := by
      intro e b hnot
      rw [coeff_localTrunc]
      split_ifs with hb
      · by_contra hnz
        exact hnot ⟨hP0_supp e (MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])), hb⟩
      · rfl
    refine ⟨⟨localTrunc L s P0, htr_mem⟩, ?_⟩
    change localTrunc L s (localShear L (localTrunc L s P0)) = localTrunc L s (localShear L P0)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, localTrunc_eq_zero_iff]
    have hdvd_diff : (MvPolynomial.C (Polynomial.X ^ s) : LocalJet L) ∣ localTrunc L s P0 - P0 := by
      rw [← localTrunc_eq_zero_iff, map_sub]
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      simp only [MvPolynomial.coeff_sub, Polynomial.coeff_sub, coeff_localTrunc,
        MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
      split_ifs <;> simp
    simpa [localShear] using map_dvd (localShear L).toRingHom hdvd_diff
  -- Property B: `allowMap` is INJECTIVE!
  have hallow_inj : Function.Injective allowMap := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    -- First show `Θ_sh * shearSource (qSrc y)` has `z₀`-degree `≤ A` and is `1`-pole:
    have hq1_y : IsOnePole (qSrc y) := by
      intro e b s0 hnz
      by_contra hs1
      have hzero : coeffAt2 (qSrc y) e b s0 = 0 := by
        dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
        change (((∑ k : Fin (A2 + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
          localJetToSource (qLift (y k))).coeff e).coeff b).coeff s0 = 0
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · rw [one_mul]
          change coeffAt2 (localJetToSource (qLift (y k))) e b (s0 - Finsupp.single 0 k.1) = 0
          rw [coeffAt2_localJetToSource, if_neg]
          intro hsub; have := congrArg (fun f : Exponent => f 1) hsub; simp at this; exact hs1 this
        · rfl
      exact hnz hzero
    have hprod_1pole : IsOnePole (Θ_sh * shearSource (qSrc y)) :=
      isOnePole_mul (isOnePole_shearSource (isOnePole_centerSource α w_x hθ1)) (isOnePole_shearSource hq1_y)
    have hprod_deg : ∀ e b s0, coeffAt2 (Θ_sh * shearSource (qSrc y)) e b s0 ≠ 0 → s0 0 ≤ A := by
      intro e b s0 hnz
      by_contra hgt
      have hzero : coeffAt2 (Θ_sh * shearSource (qSrc y)) e b s0 = 0 := by
        have h1 : ∀ e' b' s', coeffAt2 Θ_sh e' b' s' ≠ 0 → s' 0 ≤ a := by
          intro e' b' s' hnz'
          by_contra hgt'
          have hs1 : s' 1 = 0 := isOnePole_shearSource (isOnePole_centerSource α w_x hθ1) e' b' s' hnz'
          have hseq : s' = Finsupp.single 0 (s' 0) := by ext l; fin_cases l <;> dsimp only <;> simp [hs1]
          rw [hseq, ← coeff_z0Slice] at hnz'
          dsimp only [Θ_sh] at hnz'
          rw [z0Slice_shearSource, z0Slice_centerSource] at hnz'
          have hz : z0Slice (s' 0) θ = 0 := by
            apply MvPolynomial.ext; intro e2; apply Polynomial.ext; intro b2
            rw [coeff_z0Slice, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
            exact hθ_rect e2 b2 (Finsupp.single 0 (s' 0)) (fun hc => hgt' (by simpa using hc.2.1))
          rw [hz, map_zero, map_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hnz'
          exact hnz' rfl
        have h2 : ∀ e' b' s', coeffAt2 (shearSource (qSrc y)) e' b' s' ≠ 0 → s' 0 ≤ A2 := by
          intro e' b' s' hnz'
          by_contra hgt'
          have hs1 : s' 1 = 0 := isOnePole_shearSource hq1_y e' b' s' hnz'
          have hseq : s' = Finsupp.single 0 (s' 0) := by ext l; fin_cases l <;> dsimp only <;> simp [hs1]
          rw [hseq, ← coeff_z0Slice, z0Slice_shearSource] at hnz'
          have hz : z0Slice (s' 0) (qSrc y) = 0 := by
            apply MvPolynomial.ext; intro e2; apply Polynomial.ext; intro b2
            rw [coeff_z0Slice, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
            dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
            change (((∑ k : Fin (A2 + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
              localJetToSource (qLift (y k))).coeff e2).coeff b2).coeff (Finsupp.single 0 (s' 0)) = 0
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.coeff_monomial_mul']
            split_ifs with hle
            · rw [one_mul]
              change coeffAt2 (localJetToSource (qLift (y k))) e2 b2 (Finsupp.single 0 (s' 0) - Finsupp.single 0 k.1) = 0
              rw [coeffAt2_localJetToSource, if_neg]
              intro hsub; have h0 := congrArg (fun f : Exponent => f 0) hsub
              have hle0 := hle 0; simp at h0 hle0; omega
            · rfl
          rw [hz, map_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hnz'
          exact hnz' rfl
        change (((Θ_sh * shearSource (qSrc y)).coeff e).coeff b).coeff s0 = 0
        rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun ⟨e1, e2⟩ _ => ?_
        rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun ⟨b1, b2⟩ _ => ?_
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨s1, s2⟩ hs12 => ?_
        rw [Finset.mem_antidiagonal] at hs12
        by_cases hnz1 : coeffAt2 Θ_sh e1 b1 s1 = 0
        · rw [show (((Θ_sh.coeff e1).coeff b1).coeff s1) = 0 from hnz1, zero_mul]
        · by_cases hnz2 : coeffAt2 (shearSource (qSrc y)) e2 b2 s2 = 0
          · rw [show ((((shearSource (qSrc y)).coeff e2).coeff b2).coeff s2) = 0 from hnz2, mul_zero]
          · exfalso; have := h1 e1 b1 s1 hnz1; have := h2 e2 b2 s2 hnz2
            have hs0_sum : s1 0 + s2 0 = s0 0 := by rw [← hs12]; simp
            omega
      exact hnz hzero
    -- Since every slice `j < A + 1` vanishes mod `X^s`, `X^s ∣ Θ_sh * shearSource (qSrc y)`!
    have hdvd_s : (MvPolynomial.C (Polynomial.X ^ s : Polynomial SeedPoly) : Source2) ∣ Θ_sh * shearSource (qSrc y) := by
      rw [source_eq_sum_z0Slice hprod_1pole hprod_deg]
      refine Finset.dvd_sum fun j _ => ?_
      have hj0 : localTrunc L s (z0Slice j.1 (Θ_sh * shearSource (qSrc y))) = 0 := congrFun hy j
      obtain ⟨Q, hQ⟩ := (localTrunc_eq_zero_iff s _).mp hj0
      refine ⟨MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ j.1)) * localJetToSource Q, ?_⟩
      rw [hQ, map_mul, show localJetToSource (MvPolynomial.C (Polynomial.X ^ s)) = MvPolynomial.C (Polynomial.X ^ s) from by
        simp [localJetToSource]]
      ring
    -- Cancel `X^v` and then `Θ_0` (domain cancellation)!
    have hdvd_sv : (MvPolynomial.C (Polynomial.X ^ (s - v) : Polynomial SeedPoly) : Source2) ∣ shearSource (qSrc y) := by
      by_cases hsv : s ≤ v
      · conv_lhs => rw [Nat.sub_eq_zero_of_le hsv]
        rw [pow_zero, map_one]; exact one_dvd _
      · rw [hΘ_0, mul_assoc] at hdvd_s
        obtain ⟨U, hU⟩ := hdvd_s
        have hsplit : (Polynomial.X : Polynomial SeedPoly) ^ s = Polynomial.X ^ v * Polynomial.X ^ (s - v) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hsplit, map_mul, mul_assoc] at hU
        have hdvd1 : (MvPolynomial.C (Polynomial.X ^ (s - v) : Polynomial SeedPoly) : Source2) ∣ Θ_0 * shearSource (qSrc y) :=
          ⟨U, mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero v Polynomial.X_ne_zero)) hU⟩
        exact X_pow_dvd_of_dvd_mul_of_not_dvd hΘ_0_ndvd hdvd1
    -- Extract slice `k` for each `k : Fin (A2 + 1)`:
    funext k
    apply Subtype.ext
    rw [← hqLift_spec (y k)]
    have hk_eq : z0Slice k.1 (qSrc y) = qLift (y k) := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      rw [coeff_z0Slice]
      dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
      change (((∑ k' : Fin (A2 + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k'.1)) *
        localJetToSource (qLift (y k'))).coeff e).coeff b).coeff (Finsupp.single 0 k.1) = _
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
      · rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial_mul', if_pos le_rfl, one_mul]
        change coeffAt2 (localJetToSource (qLift (y k))) e b (Finsupp.single 0 k.1 - Finsupp.single 0 k.1) = _
        rw [tsub_self, coeffAt2_localJetToSource, if_pos rfl]
      · intro k' _ hne
        rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · rw [one_mul]
          change coeffAt2 (localJetToSource (qLift (y k'))) e b (Finsupp.single 0 k.1 - Finsupp.single 0 k'.1) = 0
          rw [coeffAt2_localJetToSource, if_neg]
          intro hsub; apply hne; apply Fin.ext
          have h0 := congrArg (fun f : Exponent => f 0) hsub
          have hle0 := hle 0; simp at h0 hle0; omega
        · rfl
      · intro h'; exact (h' (Finset.mem_univ k)).elim
    change localTrunc L (s - v) (localShear L (qLift (y k))) = 0
    rw [← hk_eq, ← z0Slice_shearSource, localTrunc_eq_zero_iff]
    obtain ⟨U, hU⟩ := hdvd_sv
    refine ⟨z0Slice k.1 U, ?_⟩
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
    rw [coeff_z0Slice, hU]; unfold coeffAt2
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_X_pow_mul']
    split_ifs <;> simp [coeffAt2, coeff_z0Slice]
  -- Step 4: Define `K_ord := comap ordMap (range allowMap)`!
  let Allowed : Submodule L Target := LinearMap.range allowMap
  let K_ord : Submodule L Source2 := Submodule.comap ordMap Allowed
  have hAllowed_le : Allowed ≤ TgtSub := by
    rintro _ ⟨y, rfl⟩; exact hallow_mem_TgtSub y
  have hfin_Allowed : Module.Finite L Allowed := by
    haveI : Module.Finite L (Fin (A2 + 1) → LinearMap.range T_sm) := Module.Finite.pi
    exact Module.Finite.range allowMap
  have hdim_Allowed : Module.finrank L Allowed = (A2 + 1) * triRank (s - v) D2 w2 w2 u2 := by
    rw [LinearMap.finrank_range_of_inj hallow_inj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, triOrdContact_finrank_eq L (s - v) D2 w2 w2 u2]
  refine ⟨K_ord, ?_, ?_⟩
  · -- Codimension bound on ANY `U ≤ TriRectAmbient D w w u A 0`:
    intro U hU_fin hU_le
    let fU : U →ₗ[L] TgtSub :=
      LinearMap.codRestrict TgtSub (ordMap.comp U.subtype) fun x => hord_mem_TgtSub x.1 (hU_le x.2)
    let ASub : Submodule L TgtSub := Submodule.comap TgtSub.subtype Allowed
    have hcomap_eq : Submodule.comap fU ASub = Submodule.comap U.subtype K_ord := by
      ext x
      simp only [Submodule.mem_comap, fU, ASub, LinearMap.codRestrict_apply,
        LinearMap.comp_apply, Submodule.coe_subtype, K_ord]
      rfl
    have hker_finrank : Module.finrank L (Submodule.comap fU ASub) = Module.finrank L (U ⊓ K_ord : Submodule L Source2) := by
      rw [hcomap_eq]
      let eK : Submodule.comap U.subtype K_ord ≃ₗ[L] (U ⊓ K_ord : Submodule L Source2) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eK
    have hcomap_dim : Module.finrank L ASub = Module.finrank L Allowed := by
      let eA : ASub ≃ₗ[L] Allowed :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, hAllowed_le y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eA
    have hineq := finrank_le_finrank_comap_add_sub fU ASub
    rw [hker_finrank, hcomap_dim, hdim_Allowed, hdim_TgtSub] at hineq
    have hA2 : A2 + 1 = A + 1 - a := by omega
    rw [hA2] at hineq
    omega
  · -- Vanishing: if `M ∈ K_ord ∩ TriRectAmbient D w w u A 0`, then `(X - C α)^s ∣ evalAt2 M z S`!
    intro M hM_ker hM_rect z S hhit hθ0
    obtain ⟨y, hy⟩ := hM_ker
    -- `ordMap M = allowMap y` means every `z₀`-slice `j ≤ A` of `shearSource (centerSource α w_x M - centerSource α w_x θ * qSrc y)` vanishes mod `X^s`!
    set Δ := centerSource α w_x M - centerSource α w_x θ * qSrc y
    have hΔ_1p : IsOnePole (shearSource Δ) := by
      have hM1 : IsOnePole M := isOnePole_of_rect hM_rect
      have hq1 : IsOnePole (qSrc y) := by
        intro e b s0 hnz; by_contra hs1
        have : coeffAt2 (qSrc y) e b s0 = 0 := by
          dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
          change (((∑ k : Fin (A2 + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
            localJetToSource (qLift (y k))).coeff e).coeff b).coeff s0 = 0
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial_mul']
          split_ifs with hle
          · rw [one_mul]; change coeffAt2 (localJetToSource (qLift (y k))) e b (s0 - Finsupp.single 0 k.1) = 0
            rw [coeffAt2_localJetToSource, if_neg]; intro hsub
            have := congrArg (fun f : Exponent => f 1) hsub; simp at this; exact hs1 this
          · rfl
        exact hnz this
      have hΔ_sub : Δ = centerSource α w_x M + -(centerSource α w_x θ * qSrc y) := sub_eq_add_neg _ _
      rw [hΔ_sub]
      exact isOnePole_shearSource (isOnePole_add (isOnePole_centerSource α w_x hM1)
        (isOnePole_neg (isOnePole_mul (isOnePole_centerSource α w_x hθ1) hq1)))
    -- Invert `centerSource α w_x` on `qSrc y`: let `Q_uncent := centerSource (-α) (-w_x) (qSrc y)` so `centerSource α w_x (M - θ * Q_uncent) = Δ`!
    let Q_uncent : Source2 := centerSource (-α) (-w_x) (qSrc y)
    have hcenter_inv (R : Source2) : centerSource α w_x (centerSource (-α) (-w_x) R) = R := by
      have hhom : (centerSource α w_x).comp (centerSource (-α) (-w_x)) = RingHom.id Source2 := by
        apply MvPolynomial.ringHom_ext
        · intro f
          simp only [RingHom.comp_apply, RingHom.id_apply, centerSource, MvPolynomial.eval₂Hom_C]
          congr 1
          induction f using Polynomial.induction_on' with
          | add p q hp hq => simp only [map_add, hp, hq]
          | monomial n c =>
            simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
              ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_add,
              Polynomial.eval₂_C, Polynomial.eval₂_X]
            rw [show (Polynomial.X + Polynomial.C (MvPolynomial.C α) + Polynomial.C (MvPolynomial.C (-α)) : Polynomial SeedPoly) =
              Polynomial.X by rw [map_neg, map_neg]; ring]
        · intro j
          match j with
          | 0 =>
            change centerSource α w_x (centerSource (-α) (-w_x) (MvPolynomial.X 0)) = MvPolynomial.X 0
            have h1 : centerSource (-α) (-w_x) (MvPolynomial.X 0) =
                MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C (MvPolynomial.C (-w_x))) := by simp [centerSource]
            rw [h1, map_add]
            simp only [centerSource, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, MvPolynomial.eval₂Hom_C,
              RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, map_neg]
            ring
          | 1 => simp [centerSource]
          | 2 => simp [centerSource]
      exact RingHom.congr_fun hhom R
    have hΔ_eq : centerSource α w_x (M - θ * Q_uncent) = Δ := by
      rw [map_sub, map_mul, hcenter_inv]
    -- Show `X^s ∣ shearSource Δ`:
    have hΔ_deg : ∀ e b s0, coeffAt2 (shearSource Δ) e b s0 ≠ 0 → s0 0 ≤ A := by
      intro e b s0 hnz
      have hs1 := hΔ_1p e b s0 hnz
      have hseq : s0 = Finsupp.single 0 (s0 0) := by ext l; fin_cases l <;> simp [hs1]
      by_contra hgt
      rw [hseq, ← coeff_z0Slice, z0Slice_shearSource] at hnz
      have hz_M : z0Slice (s0 0) (centerSource α w_x M) = 0 := by
        rw [z0Slice_centerSource]
        have : z0Slice (s0 0) M = 0 := by
          apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro b'
          rw [coeff_z0Slice, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
          exact hM_rect e' b' (Finsupp.single 0 (s0 0)) (fun hc => hgt (by simpa using hc.2.1))
        rw [this, map_zero]
      have hz_prod : z0Slice (s0 0) (centerSource α w_x θ * qSrc y) = 0 := by
        apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro b'
        rw [coeff_z0Slice, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
        change (((centerSource α w_x θ * qSrc y).coeff e').coeff b').coeff (Finsupp.single 0 (s0 0)) = 0
        rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun ⟨e1, e2⟩ _ => ?_
        rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun ⟨b1, b2⟩ _ => ?_
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨s1, s2⟩ hs12 => ?_
        rw [Finset.mem_antidiagonal] at hs12
        by_cases h1 : s1 0 ≤ a
        · have h2 : ¬ s2 0 ≤ A2 := by
            have h0 := congrArg (fun f : Exponent => f 0) hs12; simp at h0; omega
          have hq0 : coeffAt2 (qSrc y) e2 b2 s2 = 0 := by
            dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
            change (((∑ k : Fin (A2 + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
              localJetToSource (qLift (y k))).coeff e2).coeff b2).coeff s2 = 0
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.coeff_monomial_mul']
            split_ifs with hle
            · rw [one_mul]; change coeffAt2 (localJetToSource (qLift (y k))) e2 b2 (s2 - Finsupp.single 0 k.1) = 0
              rw [coeffAt2_localJetToSource, if_neg]
              intro hsub; have h0 := congrArg (fun f : Exponent => f 0) hsub
              have hle0 := hle 0; simp at h0 hle0; omega
            · rfl
          rw [show (((qSrc y).coeff e2).coeff b2).coeff s2 = 0 from hq0, mul_zero]
        · have hθc0 : coeffAt2 (centerSource α w_x θ) e1 b1 s1 = 0 := by
            by_contra hnz1
            have hs1_0 := isOnePole_centerSource α w_x hθ1 e1 b1 s1 hnz1
            have hs1_eq : s1 = Finsupp.single 0 (s1 0) := by ext l; fin_cases l <;> dsimp only <;> simp [hs1_0]
            rw [hs1_eq, ← coeff_z0Slice, z0Slice_centerSource] at hnz1
            have hz : z0Slice (s1 0) θ = 0 := by
              apply MvPolynomial.ext; intro e2; apply Polynomial.ext; intro b2
              rw [coeff_z0Slice, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
              exact hθ_rect e2 b2 (Finsupp.single 0 (s1 0)) (fun hc => h1 (by simpa using hc.2.1))
            rw [hz, map_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hnz1
            exact hnz1 rfl
          rw [show (((centerSource α w_x θ).coeff e1).coeff b1).coeff s1 = 0 from hθc0, zero_mul]
      have hz_Δ : z0Slice (s0 0) Δ = 0 := by dsimp only [Δ]; rw [map_sub, hz_M, hz_prod, sub_zero]
      rw [hz_Δ, map_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hnz
      exact hnz rfl
    have hΔ_dvd_sh : (MvPolynomial.C (Polynomial.X ^ s : Polynomial SeedPoly) : Source2) ∣ shearSource Δ := by
      rw [source_eq_sum_z0Slice hΔ_1p hΔ_deg]
      refine Finset.dvd_sum fun j _ => ?_
      have hj : localTrunc L s (z0Slice j.1 (shearSource Δ)) = 0 := by
        dsimp only [Δ]; rw [map_sub, map_sub, map_sub, map_mul]
        have h1 : z0Slice j.1 (shearSource (centerSource α w_x M)) = localShear L (localCenter α w_x (z0Slice j.1 M)) := by
          rw [z0Slice_shearSource, z0Slice_centerSource]
        rw [h1, sub_eq_zero]
        exact (congrFun hy j).symm
      obtain ⟨U, hU⟩ := (localTrunc_eq_zero_iff s _).mp hj
      refine ⟨MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ j.1)) * localJetToSource U, ?_⟩
      rw [hU, map_mul, show localJetToSource (MvPolynomial.C (Polynomial.X ^ s)) = MvPolynomial.C (Polynomial.X ^ s) from by
        simp [localJetToSource]]
      ring
    -- Transfer `X^s ∣ shearSource (centerSource α w_x (M - θ * Q_uncent))` to `(X - α)^s ∣ forward2Gen (X - α) (C w_x) (M - θ * Q_uncent)`!
    have hdvd_fwd : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ s) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w_x)) (M - θ * Q_uncent) := by
      by_cases h0 : M - θ * Q_uncent = 0
      · rw [h0, map_zero]; exact dvd_zero _
      · rw [t_pow_dvd_forward2Gen_iff α 1 _ _ (fun h => h0 (forward2Gen_pow_injective α 1 _ (h.trans (map_zero _).symm))) s]
        rw [← X_pow_dvd_shearSource_iff α w_x h0 s, hΔ_eq]
        exact hΔ_dvd_sh
    have hdvd_ev := evalAt2_div_of_local_ord (z := z) α w_x hdvd_fwd hhit
    have hev_sub : evalAt2 (M - θ * Q_uncent) z S = evalAt2 M z S := by
      have hs : evalAt2 (M - θ * Q_uncent) z S = evalAt2 M z S - evalAt2 θ z S * evalAt2 Q_uncent z S := by
        unfold evalAt2; rw [map_sub, map_mul]
      rw [hs, hθ0, zero_mul, sub_zero]
    rwa [hev_sub] at hdvd_ev


end
end Koala7000.Anchor25Q
