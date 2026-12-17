import ProximityPrize.SubmissionLower.Anchor25QMinorCert
import ProximityPrize.SubmissionLower.Anchor25QLocal
import ProximityPrize.SubmissionLower.Anchor25QCert
import ProximityPrize.SubmissionLower.Far7000Chart

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Adaptive 1-Pole Quotient Theorem for KoalaBear 70.11 Bits (`Anchor25Q.lean`)

Proves Theorem 25.Q (Proposition A.5 / adaptive 1-pole quotient) over the full middle band
`1641 ≤ m ≤ 3353` at `T = 179,332`:
1. Ordinary-node local quotient codimension `(A + 1) * triRank s - (A + 1 - a) * triRank (s - v)`
   via the invertible `Polynomial F`-algebra automorphism `fwdToShear ∘ fwdLocal 1 0 = localShear`.
2. Simple-pole (`e = 1`) cleared local quotient codimension
   `(A + 1 + D) * (L * yR - yN) - (A + 1 - a + D - d) * ((L - ν) * pR - pN)`.
3. Repeated-pole (`e ≥ 2`) local quotient codimension
   `e * ((A + 1) * (L * yR - yN) + yJ) - (A + 1 - a) * ((e * L - ν) * pR - e * pN)`
   combining `Plucker25P.singleSlice_pole_codim_le_of_simple` + `simple_g0_kernel_finrank_ge`
   with direct uncentered `SeedField`-independent cofactor columns.
4. Global assembly `anchor_25q_of_poleData` and `anchor_25q_7000`, producing a nonzero 1-pole
   partner `G` coprime to `θ` over `K_X`, with weight `< p7000`, vanishing on every retained
   solution of `θ = 0`.
-/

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
open Koala7000.Anchor25QCert (D_BIG W_BIG U_BIG L_BIG A_BIG T7000 n7000 b7000 p7000 mLo mHi
  aMax hMax lamStart cofactorLossDirect cert_covers_profile)
open scoped Polynomial BigOperators

private lemma jetMon3_zero' (a b c : ℕ) : jetMon3 a b c 0 = a := rfl
private lemma jetMon3_one' (a b c : ℕ) : jetMon3 a b c 1 = b := rfl
private lemma jetMon3_two' (a b c : ℕ) : jetMon3 a b c 2 = c := rfl

private lemma free_and_finite_of_inj_pi {F V ι : Type*} [Field F] [Fintype ι]
    [AddCommMonoid V] [Module F V] (e : V →ₗ[F] (ι → F)) (he : Function.Injective e) :
    Module.Finite F V ∧ Module.Free F V := by
  let eqv : V ≃ₗ[F] LinearMap.range e := LinearEquiv.ofInjective e he
  exact ⟨Module.Finite.equiv eqv.symm, Module.Free.of_equiv eqv.symm⟩

private lemma finrank_le_finrank_comap_add_sub {F U W : Type*} [Field F]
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

private lemma multiset_prod_toFinset {α M : Type*} [DecidableEq α] [CommMonoid M]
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

private lemma grade2_le_of_algHom_homog1 {F : Type*} [Field F]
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

private lemma range_localTrunc_free_finite (s D : ℕ) (S : Submodule L (LocalJet L))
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

private lemma localShear_grade2_le {D : ℕ} {P : LocalJet L} (hP : ∀ m ∈ P.support, grade2 m ≤ D) :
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

private lemma fwdLocal1_grade2_le {D : ℕ} {P : LocalJet L} (hP : ∀ m ∈ P.support, grade2 m ≤ D) :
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

private lemma finite_localTri (s D w u : ℕ) : Module.Finite L (LocalTri L s D w w u) := by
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

private lemma finite_submodule_singleSeedSlice (A L_cap D w u : ℕ)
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

private lemma finite_submodule_triWeighted {D w u A k W : ℕ}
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

private lemma localShear_smul (c : L) (P : LocalJet L) : localShear L (c • P) = c • localShear L P := by
  have h : ∀ Q : LocalJet L, c • Q = MvPolynomial.C (Polynomial.C c) * Q := fun Q => by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
  rw [h, h, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

private lemma fwdLocal1_smul (c : L) (P : LocalJet L) : fwdLocal L 1 0 (c • P) = c • fwdLocal L 1 0 P := by
  have h : ∀ Q : LocalJet L, c • Q = MvPolynomial.C (Polynomial.C c) * Q := fun Q => by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
  rw [h, h, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

private lemma shearSource_smul (c : L) (P : Source2) : shearSource (c • P) = c • shearSource P := by
  have h : ∀ Q : Source2, c • Q = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) * Q := fun Q => by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
  rw [h, h, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

private lemma fwdSource0_smul (c : L) (P : Source2) : fwdSource0 (c • P) = c • fwdSource0 P := by
  have h : ∀ Q : Source2, c • Q = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) * Q := fun Q => by
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
  rw [h, h, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

private lemma source_monomial_factor (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Exponent) (c : L) :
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

private lemma z0Slice_C_mul_localJetToSource (j : ℕ) (s : Exponent) (c : L) (Q : LocalJet L) :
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

private lemma source_as_triple_sum (P : Source2) :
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

/-! ### 3. Simple-Pole (`e = 1`) Cleared Local Quotient Codimension Bound -/

/-- Congruence satisfied by `singleLift 0 Crt` in `Polynomial SeedField`:
`(Dpole.block 0).map inc ∣ linPoly * singleLift 0 Crt + C z₀ * (Dpole.offset 0).map inc`. -/
lemma singleLift_zero_congr {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole) :
    let inc : L →+* SeedField := algebraMap L SeedField
    let z0 : SeedField := algebraMap SeedPoly SeedField (MvPolynomial.X 0)
    let linPoly : Polynomial SeedField :=
      (Dpole.constant 0).map inc + Polynomial.C z0 * (Dpole.slope 0).map inc
    (Dpole.block 0).map inc ∣
      linPoly * singleLift 0 Crt + Polynomial.C z0 * (Dpole.offset 0).map inc := by
  let inc : L →+* SeedField := algebraMap L SeedField
  let z0 : SeedField := algebraMap SeedPoly SeedField (MvPolynomial.X 0)
  have hden_ne : seedInField 0 (Crt.denominator 0) ≠ 0 := by
    have hnz := Crt.denominator_ne_zero 0
    intro h0
    apply hnz
    have hsc (p : Polynomial L) : seedInField 0 p =
        algebraMap SeedPoly SeedField (Polynomial.eval₂ (MvPolynomial.C : L →+* SeedPoly) (MvPolynomial.X 0) p) := by
      simp only [seedInField, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply L SeedPoly SeedField]
    have hpoly0 : Polynomial.eval₂ (MvPolynomial.C : L →+* SeedPoly) (MvPolynomial.X 0) (Crt.denominator 0) = 0 :=
      IsFractionRing.injective SeedPoly SeedField ((hsc _).symm.trans (h0.trans (map_zero _).symm))
    apply Polynomial.ext; intro n
    have hc := congrArg (fun p : SeedPoly => p.coeff (Finsupp.single 0 n)) hpoly0
    rw [MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
    rw [Polynomial.coeff_zero, ← hc]
    induction Crt.denominator 0 using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
    | monomial k c =>
      simp only [Polynomial.eval₂_monomial, Polynomial.coeff_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      by_cases hkn : k = n
      · subst hkn; simp
      · rw [if_neg (fun h => hkn (by simpa using congrArg (fun f : Exponent => f 0) h))]
        simp [Finsupp.single_apply, hkn, Ne.symm hkn]
  obtain ⟨q, hq⟩ := Crt.congruence 0
  have hmap := congrArg (Polynomial.map (seedInField 0).toRingHom) hq
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_C] at hmap
  have hfix : (seedInField 0).toRingHom.comp Polynomial.C = inc := by
    ext c; change seedInField 0 (Polynomial.C c) = algebraMap L SeedField c
    simp [seedInField, IsScalarTower.algebraMap_apply L SeedPoly SeedField]
  have hX : (seedInField 0).toRingHom Polynomial.X = z0 := by
    simp [seedInField, z0]
  rw [hfix, hX] at hmap
  refine ⟨(seedInField 0 (Crt.denominator 0))⁻¹ • q.map (seedInField 0).toRingHom, ?_⟩
  unfold singleLift
  rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  have hdenC : Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ * Polynomial.C (seedInField 0 (Crt.denominator 0)) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hden_ne, map_one]
  calc ((Dpole.constant 0).map inc + Polynomial.C z0 * (Dpole.slope 0).map inc) *
          (Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ * (Crt.numerator 0).map (seedInField 0).toRingHom) +
          Polynomial.C z0 * (Dpole.offset 0).map inc
      = Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ *
          (((Dpole.constant 0).map inc + Polynomial.C z0 * (Dpole.slope 0).map inc) *
            (Crt.numerator 0).map (seedInField 0).toRingHom +
           Polynomial.C (seedInField 0 (Crt.denominator 0) * z0) * (Dpole.offset 0).map inc) := by
          rw [map_mul Polynomial.C]; linear_combination (Polynomial.C z0 * (Dpole.offset 0).map inc) * hdenC.symm
    _ = Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ * ((Dpole.block 0).map inc * q.map (seedInField 0).toRingHom) := by
          rw [show (seedInField 0).toRingHom (Crt.denominator 0 * Polynomial.X) = seedInField 0 (Crt.denominator 0) * z0 by
            rw [map_mul, hX]; rfl] at hmap
          rw [hmap]
    _ = (Dpole.block 0).map inc * (Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ * q.map (seedInField 0).toRingHom) := by ring

/-- Exact range rank of `localTrunc L (fwdLocal L 1 0)` on `LocalTri L L D w w u` when `D + w ≤ L`. -/
lemma fwdLocal1_range_finrank_eq (D w u L_cap : ℕ) (hL : D + w ≤ L_cap) :
    let T_loc : LocalTri L L_cap D w w u →ₗ[L] LocalJet L :=
      ((localTrunc L L_cap).comp ((fwdLocal L 1 0).restrictScalars L).toLinearMap).domRestrict
        (LocalTri L L_cap D w w u)
    Module.Finite L (LinearMap.range T_loc) ∧
    Module.finrank L (LinearMap.range T_loc) = L_cap * triCount D w w u - triDegreeSum D w w u := by
  classical
  -- Decompose `LocalTri L L_cap D w w u` into `Fin (D + 1)` homogeneous `grade2 = q` layers!
  let LayerQ (q : ℕ) : Finset (Fin 3 →₀ ℕ) := (triSupportFinset D w w u).filter (fun m => grade2 m = q)
  let modL (q : ℕ) (v : LayerQ q → Polynomial L) : LayerQ q → Fin L_cap → L := fun m a => (v m).coeff a.1
  let fromVec (q : ℕ) (v : LayerQ q → Polynomial L) : LocalJet L := ∑ m : LayerQ q, MvPolynomial.monomial m.1 (v m)
  let toVec (q : ℕ) (P : LocalJet L) : LayerQ q → Polynomial L := fun m => P.coeff m.1
  let Tq (q : ℕ) : (LayerQ q → Polynomial L) →ₗ[Polynomial L] (LayerQ q → Polynomial L) :=
    { toFun := fun v => toVec q (fwdLocal L 1 0 (fromVec q v))
      map_add' := fun x y => by
        ext m; have h1 : fromVec q (x + y) = fromVec q x + fromVec q y := by
          simp only [fromVec, Pi.add_apply, map_add, Finset.sum_add_distrib]
        simp [toVec, h1, map_add]
      map_smul' := fun c x => by
        ext m; have h1 : fromVec q (c • x) = MvPolynomial.C c * fromVec q x := by
          simp only [fromVec, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul_monomial]
        simp [toVec, h1, map_mul, MvPolynomial.coeff_C_mul] }
  let TqL (q : ℕ) : (LayerQ q → Fin L_cap → L) →ₗ[L] (LayerQ q → Fin L_cap → L) :=
    { toFun := fun v => modL q (Tq q (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (v m a)))
      map_add' := fun x y => by
        ext m a
        have hfun : (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 ((x + y) m a)) =
            (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (x m a)) +
            (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (y m a)) := by
          funext k; simp only [Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
        dsimp only [modL]; rw [hfun, map_add, Pi.add_apply, Polynomial.coeff_add]; rfl
      map_smul' := fun c x => by
        ext m a
        have hfun : (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 ((c • x) m a)) =
            Polynomial.C c • (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (x m a)) := by
          funext k; simp [Finset.mul_sum, Polynomial.C_mul_monomial]
        dsimp only [modL]; rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]; rfl }
  -- Equivalence `eDom : LocalTri L L_cap D w w u ≃ₗ[L] ((q : Fin (D + 1)) → LayerQ q.1 → Fin L_cap → L)`!
  let eDom : LocalTri L L_cap D w w u ≃ₗ[L] ((q : Fin (D + 1)) → LayerQ q.1 → Fin L_cap → L) :=
    { toFun := fun P q m a => (P.1.coeff m.1).coeff a.1
      map_add' := fun P Q => by ext q m a; simp [MvPolynomial.coeff_add, Polynomial.coeff_add]
      map_smul' := fun c P => by ext q m a; simp [MvPolynomial.coeff_smul, Polynomial.coeff_smul]
      invFun := fun v =>
        ⟨∑ q : Fin (D + 1), fromVec q.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (v q m a)),
          fun e b hnot => by
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun q _ => ?_
            dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [MvPolynomial.coeff_monomial]
            split_ifs with hm
            · subst hm
              rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero fun a _ => ?_
              by_cases ha : a.1 = b
              · subst ha; exfalso; exact hnot ⟨mem_triSupportFinset.mp (Finset.mem_filter.mp m.2).1, a.2⟩
              · simp [Polynomial.coeff_monomial, ha]
            · simp⟩
      left_inv := fun P => by
        apply Subtype.ext; apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        by_cases hcond : TriSupport D w w u e ∧ b < L_cap
        · have hqD : grade2 e < D + 1 := by have := hcond.1.1; unfold grade2; omega
          let q0 : Fin (D + 1) := ⟨grade2 e, hqD⟩
          have he_lay : e ∈ LayerQ q0.1 := Finset.mem_filter.mpr ⟨mem_triSupportFinset.mpr hcond.1, rfl⟩
          rw [Finset.sum_eq_single q0]
          · dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨e, he_lay⟩]
            · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨b, hcond.2⟩]
              · simp
              · intro a _ ha; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne ha]
              · intro h'; exact (h' (Finset.mem_univ _)).elim
            · intro m _ hm; simp [MvPolynomial.coeff_monomial, show m.1 ≠ e from fun h => hm (Subtype.ext h)]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro q _ hq
            dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [MvPolynomial.coeff_monomial, if_neg]
            · simp
            · intro hme; apply hq; apply Fin.ext
              have h1 : grade2 m.1 = q.1 := (Finset.mem_filter.mp m.2).2
              dsimp only [q0]; rw [← hme]; exact h1.symm
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · rw [P.2 e b hcond]
          refine Finset.sum_eq_zero fun q _ => ?_
          dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [MvPolynomial.coeff_monomial]; split_ifs with hm
          · subst hm; rw [Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun a _ => ?_
            by_cases ha : a.1 = b
            · subst ha; exfalso; exact hcond ⟨mem_triSupportFinset.mp (Finset.mem_filter.mp m.2).1, a.2⟩
            · simp [Polynomial.coeff_monomial, ha]
          · simp
      right_inv := fun v => by
        funext q m a; dsimp only
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single q]
        · dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne ha']
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro m' _ hm'; simp [MvPolynomial.coeff_monomial, show m'.1 ≠ m.1 from fun h => hm' (Subtype.ext h)]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro q' _ hq'
          dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun m' _ => ?_
          rw [MvPolynomial.coeff_monomial, if_neg]
          · simp
          · intro hme; apply hq'; apply Fin.ext
            have h1 : grade2 m'.1 = q'.1 := (Finset.mem_filter.mp m'.2).2
            have h2 : grade2 m.1 = q.1 := (Finset.mem_filter.mp m.2).2
            rw [hme] at h1; exact h1.symm.trans h2
        · intro h'; exact (h' (Finset.mem_univ _)).elim }
  haveI : Module.Finite L (LocalTri L L_cap D w w u) := Module.Finite.equiv eDom.symm
  let T_loc : LocalTri L L_cap D w w u →ₗ[L] LocalJet L :=
    ((localTrunc L L_cap).comp ((fwdLocal L 1 0).restrictScalars L).toLinearMap).domRestrict
      (LocalTri L L_cap D w w u)
  have hfin_rng : Module.Finite L (LinearMap.range T_loc) := Module.Finite.range T_loc
  -- `eDom` maps `ker T_loc` isomorphically to `∀ q : Fin (D + 1), ker (TqL q.1)`!
  have hpres (q : Fin (D + 1)) := (layer_g0_kernel_finrank_eq L D w u L_cap q.1 (by omega) hL).1
  have hker_dim (q : Fin (D + 1)) :
      Module.finrank L (LinearMap.ker (TqL q.1)) = q.1 * triLayerCount q.1 w w u :=
    (layer_g0_kernel_finrank_eq L D w u L_cap q.1 (by omega) hL).2
  have hker_iff (P : LocalTri L L_cap D w w u) :
      P ∈ LinearMap.ker T_loc ↔ ∀ q : Fin (D + 1), eDom P q ∈ LinearMap.ker (TqL q.1) := by
    have hPeq : P.1 = ∑ q : Fin (D + 1), fromVec q.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (eDom P q m a)) :=
      congrArg Subtype.val (eDom.left_inv P).symm
    have hfwd_eq : fwdLocal L 1 0 P.1 =
        ∑ q : Fin (D + 1), fwdLocal L 1 0 (fromVec q.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (eDom P q m a))) := by
      conv_lhs => rw [hPeq, map_sum]
    constructor
    · intro hP q
      rw [LinearMap.mem_ker]; funext m a
      have h0 := congrArg (fun R : LocalJet L => (R.coeff m.1).coeff a.1) (LinearMap.mem_ker.mp hP)
      change ((localTrunc L L_cap (fwdLocal L 1 0 P.1)).coeff m.1).coeff a.1 = 0 at h0
      rw [coeff_localTrunc, if_pos a.2, hfwd_eq, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff] at h0
      rw [Finset.sum_eq_single q] at h0
      · exact h0
      · intro q' _ hq'
        have hnot : m.1 ∉ (fwdLocal L 1 0 (fromVec q'.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (eDom P q' m a)))).support := by
          intro hmem
          have := hpres q' _ m.1 hmem
          apply hq'; apply Fin.ext
          have h1 := (Finset.mem_filter.mp this).2
          have h2 := (Finset.mem_filter.mp m.2).2
          omega
        rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro hall
      rw [LinearMap.mem_ker]
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      change ((localTrunc L L_cap (fwdLocal L 1 0 P.1)).coeff e).coeff b = 0
      rw [coeff_localTrunc]
      split_ifs with hb
      · rw [hfwd_eq, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases he : e ∈ LayerQ q.1
        · exact congrFun (congrFun (LinearMap.mem_ker.mp (hall q)) ⟨e, he⟩) ⟨b, hb⟩
        · have hnot : e ∉ (fwdLocal L 1 0 (fromVec q.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (eDom P q m a)))).support :=
            fun hmem => he (hpres q _ e hmem)
          rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
      · rfl
  let eKer : LinearMap.ker T_loc ≃ₗ[L] ((q : Fin (D + 1)) → LinearMap.ker (TqL q.1)) :=
    { toFun := fun x q => ⟨eDom x.1 q, (hker_iff x.1).mp x.2 q⟩
      map_add' := fun _ _ => by ext q m a; rfl
      map_smul' := fun _ _ => by ext q m a; rfl
      invFun := fun y => ⟨eDom.symm (fun q => (y q).1), (hker_iff _).mpr fun q => by
        have := congrFun (eDom.apply_symm_apply (fun q => (y q).1)) q; rw [this]; exact (y q).2⟩
      left_inv := fun x => Subtype.ext (eDom.left_inv x.1)
      right_inv := fun y => by funext q; exact Subtype.ext (congrFun (eDom.apply_symm_apply (fun q => (y q).1)) q) }
  have hker_total : Module.finrank L (LinearMap.ker T_loc) = triDegreeSum D w w u := by
    rw [LinearEquiv.finrank_eq eKer, Module.finrank_pi_fintype]
    simp_rw [hker_dim]
    rw [Fin.sum_univ_eq_sum_range (fun q => q * triLayerCount q w w u)]
    rfl
  have hdom_total : Module.finrank L (LocalTri L L_cap D w w u) = L_cap * triCount D w w u := by
    rw [LinearEquiv.finrank_eq eDom, Module.finrank_pi_fintype]
    have hcard_lay (q : Fin (D + 1)) : (LayerQ q.1).card = triLayerCount q.1 w w u := by
      have hbi : LayerQ q.1 =
          (Finset.range (min (min q.1 w) (min (w / 2) u) + 1)).biUnion fun i =>
            (Finset.range (min (min q.1 w - i) (w - 2 * i) + 1)).image fun e1 =>
              jetMon3 (q.1 - e1 - i) e1 i := by
        ext m; simp only [LayerQ, Finset.mem_filter, mem_triSupportFinset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨htri, hq_eq⟩
          rcases htri with ⟨hD, ht, hu, hw⟩
          unfold grade2 at hq_eq
          refine ⟨m 2, by omega, m 1, by omega, ?_⟩
          ext s; fin_cases s <;> simp [jetMon3] <;> omega
        · rintro ⟨i, hi, e1, he1, rfl⟩
          unfold TriSupport grade2
          simp only [jetMon3_zero', jetMon3_one', jetMon3_two']
          exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
      rw [hbi, Finset.card_biUnion]
      · unfold triLayerCount
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa [jetMon3_one'] using congrArg (fun g : Fin 3 →₀ ℕ => g 1) h),
          Finset.card_range]
      · intro i1 _ i2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
        exact hne (Eq.symm (by simpa [jetMon3_two'] using congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq))
    have hterm (q : Fin (D + 1)) : Module.finrank L (LayerQ q.1 → Fin L_cap → L) = L_cap * triLayerCount q.1 w w u := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_coe, smul_eq_mul, mul_one, hcard_lay q, mul_comm]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun q => L_cap * triLayerCount q w w u), ← Finset.mul_sum]
    rfl
  -- Compute `finrank (range T_loc)` cleanly by transporting `T_loc` into a finite `Pi` type (zero `AddCommMonoid` diamonds)!
  let IdxR := Fin (D + 1) × Fin (D + 1) × Fin (D + 1) × Fin L_cap
  let evR : LinearMap.range T_loc →ₗ[L] (IdxR → L) :=
    { toFun := fun P idx => (P.1.coeff (jetMon3 idx.1.1 idx.2.1.1 idx.2.2.1.1)).coeff idx.2.2.2.1
      map_add' := fun _ _ => by funext idx; simp
      map_smul' := fun _ _ => by funext idx; simp [smul_eq_mul] }
  have hevR_inj : Function.Injective evR := by
    intro P Q hPQ
    obtain ⟨P0, hP0⟩ := P.2; obtain ⟨Q0, hQ0⟩ := Q.2
    have hbd (X0 : LocalTri L L_cap D w w u) (m : Fin 3 →₀ ℕ) (a : ℕ)
        (hnz : ((T_loc X0).coeff m).coeff a ≠ 0) : grade2 m ≤ D ∧ a < L_cap := by
      change ((localTrunc L L_cap (fwdLocal L 1 0 X0.1)).coeff m).coeff a ≠ 0 at hnz
      rw [coeff_localTrunc] at hnz
      by_cases ha : a < L_cap
      · rw [if_pos ha] at hnz
        have hm_supp : m ∈ (fwdLocal L 1 0 X0.1).support :=
          MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by rw [h0, Polynomial.coeff_zero])
        refine ⟨fwdLocal1_grade2_le (fun m0 hm0 => ?_) m hm_supp, ha⟩
        by_contra hgt
        apply MvPolynomial.mem_support_iff.mp hm0
        apply Polynomial.ext; intro b
        exact X0.2 m0 b (fun hc => hgt hc.1.1)
      · rw [if_neg ha] at hnz; exact (hnz rfl).elim
    apply Subtype.ext; apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro a
    by_cases hcond : grade2 m ≤ D ∧ a < L_cap
    · have hm0 : m 0 ≤ D := by unfold grade2 at hcond; omega
      have hm1 : m 1 ≤ D := by unfold grade2 at hcond; omega
      have hm2 : m 2 ≤ D := by unfold grade2 at hcond; omega
      have hm_eq : jetMon3 (m 0) (m 1) (m 2) = m := by
        ext j; fin_cases j <;> dsimp only <;> simp [jetMon3]
      have h := congrFun hPQ ⟨⟨m 0, by omega⟩, ⟨m 1, by omega⟩, ⟨m 2, by omega⟩, ⟨a, hcond.2⟩⟩
      dsimp only [evR, LinearMap.coe_mk, AddHom.coe_mk] at h
      rwa [hm_eq] at h
    · have hP_zero : (P.1.coeff m).coeff a = 0 := by
        by_contra hnz; rw [← hP0] at hnz; exact hcond (hbd P0 m a hnz)
      have hQ_zero : (Q.1.coeff m).coeff a = 0 := by
        by_contra hnz; rw [← hQ0] at hnz; exact hcond (hbd Q0 m a hnz)
      rw [hP_zero, hQ_zero]
  let T_pi : ((q : Fin (D + 1)) → LayerQ q.1 → Fin L_cap → L) →ₗ[L] (IdxR → L) :=
    evR.comp (T_loc.rangeRestrict.comp eDom.symm.toLinearMap)
  have hrk_pi := LinearMap.finrank_range_add_finrank_ker T_pi
  have hpi_dom : Module.finrank L ((q : Fin (D + 1)) → LayerQ q.1 → Fin L_cap → L) = L_cap * triCount D w w u := by
    rw [← LinearEquiv.finrank_eq eDom]; exact hdom_total
  have hpi_rng : Module.finrank L (LinearMap.range T_pi) = Module.finrank L (LinearMap.range T_loc) := by
    have h1 : LinearMap.range T_pi = LinearMap.range evR := by
      ext y; simp only [LinearMap.mem_range, T_pi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨⟨z, ⟨x, rfl⟩⟩, rfl⟩
        refine ⟨eDom x, ?_⟩
        rw [eDom.symm_apply_apply]; rfl
    rw [h1, LinearMap.finrank_range_of_inj hevR_inj]
  have hpi_ker : Module.finrank L (LinearMap.ker T_pi) = Module.finrank L (LinearMap.ker T_loc) := by
    let eKpi : LinearMap.ker T_pi ≃ₗ[L] LinearMap.ker T_loc :=
      { toFun := fun v => ⟨eDom.symm v.1, by
          have hv := LinearMap.mem_ker.mp v.2
          dsimp only [T_pi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hv
          have h0 : T_loc.rangeRestrict (eDom.symm v.1) = 0 := hevR_inj (hv.trans (map_zero evR).symm)
          exact LinearMap.mem_ker.mpr (congrArg Subtype.val h0)⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        invFun := fun x => ⟨eDom x.1, by
          rw [LinearMap.mem_ker]; dsimp only [T_pi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [eDom.symm_apply_apply]
          have h0 : T_loc.rangeRestrict x.1 = 0 := Subtype.ext (LinearMap.mem_ker.mp x.2)
          rw [h0, map_zero]⟩
        left_inv := fun v => Subtype.ext (eDom.apply_symm_apply v.1)
        right_inv := fun x => Subtype.ext (eDom.symm_apply_apply x.1) }
    exact LinearEquiv.finrank_eq eKpi
  have hge_N : triDegreeSum D w w u ≤ L_cap * triCount D w w u := by
    unfold triDegreeSum triCount; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
    exact Nat.mul_le_mul_right _ (by omega)
  rw [hpi_rng, hpi_ker, hker_total, hpi_dom] at hrk_pi
  change Module.Finite L (LinearMap.range T_loc) ∧
    Module.finrank L (LinearMap.range T_loc) = L_cap * triCount D w w u - triDegreeSum D w w u
  exact ⟨hfin_rng, by omega⟩

/-- **Simple-Pole (`e = 1`) Cleared Local Quotient Theorem:**
At a simple root `α` (`(X - C α) ∣ Dpole.block 0`), with `ν = localVal α 1 (singleLift 0 Crt) θ`,
`d ≤ D`, `r ≤ w`, `h ≤ u`, `a ≤ A`, `D + w ≤ L_cap`, `ν ≤ d + r`, there exists an `L`-submodule
`K_simp ≤ Source2` such that:
1. For every finite-dimensional `U ≤ TriRectAmbient D w w u A 0`:
   `finrank U - finrank (U ⊓ K_simp) ≤ (A + 1 + D) * (L_cap * yR - yN) - (A + 1 - a + D - d) * ((L_cap - ν) * pR - pN)`.
2. Every `M ∈ K_simp ∩ TriRectAmbient D w w u A 0` satisfies `(X - C α)^L_cap ∣ evalAt2 M z S`
   at every `(z, S)` with `MarkResidues Dpole z S` and `evalAt2 θ z S = 0`. -/
theorem simple_pole_quotient_codim_le {m D w u A d r h a L_cap : ℕ}
    (hd : d ≤ D) (hr : r ≤ w) (hh : h ≤ u) (ha : a ≤ A) (hL : D + w ≤ L_cap)
    {Dpole : PoleData m} (Crt : CRTLift Dpole) (α : L)
    (hroot : Polynomial.X - Polynomial.C α ∣ Dpole.block 0)
    {θ : Source2} (hθ1 : IsOnePole θ) (hθne : θ ≠ 0)
    (hθ_rect : θ ∈ TriRectAmbient d r r h a 0)
    (hν_le : localVal α 1 (singleLift 0 Crt) θ ≤ d + r) :
    let ν := localVal α 1 (singleLift 0 Crt) θ
    let yR : ℤ := triCount D w w u
    let yN : ℤ := triDegreeSum D w w u
    let pR : ℤ := triCount (D - d) (w - r) (w - r) (u - h)
    let pN : ℤ := triDegreeSum (D - d) (w - r) (w - r) (u - h)
    ∃ K_simp : Submodule L Source2,
      (∀ (U : Submodule L Source2) [Module.Finite L U],
        U ≤ TriRectAmbient D w w u A 0 →
        (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_simp : Submodule L Source2) : ℤ) ≤
          ((A + 1 + D : ℕ) : ℤ) * ((L_cap : ℤ) * yR - yN) -
          ((A + 1 - a + D - d : ℕ) : ℤ) * (((L_cap - ν : ℕ) : ℤ) * pR - pN)) ∧
      (∀ M ∈ K_simp, M ∈ TriRectAmbient D w w u A 0 →
        ∀ {z : K} {S : Polynomial K},
          MarkResidues Dpole z S → evalAt2 θ z S = 0 →
          (Polynomial.X - Polynomial.C α) ^ L_cap ∣ evalAt2 M z S) := by
  classical
  dsimp only
  set ν := localVal α 1 (singleLift 0 Crt) θ
  set D2 := D - d
  set w2 := w - r
  set u2 := u - h
  set A2 := A - a
  set a_c : L := -(Dpole.offset 0).eval α
  set b_c : L := (Dpole.constant 0).eval α
  set c_c : L := (Dpole.slope 0).eval α
  have hb_ne : b_c ≠ 0 := by
    obtain ⟨u0, v0, huv⟩ := Dpole.determinant 0
    have hev := congrArg (Polynomial.eval α) huv
    have hB0 : (Dpole.block 0).eval α = 0 := Polynomial.dvd_iff_isRoot.mp hroot
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hB0, mul_zero, add_zero] at hev
    intro hb0; simp [b_c, hb0] at hev
  let lin : SeedPoly := MvPolynomial.C b_c + MvPolynomial.C c_c * MvPolynomial.X 0
  let numZ : SeedPoly := MvPolynomial.C a_c * MvPolynomial.X 0
  have hlin_ne : lin ≠ 0 := by
    intro h0; have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : L))) h0
    simp [lin] at this; exact hb_ne this
  let linSF : SeedField := algebraMap SeedPoly SeedField lin
  let numZSF : SeedField := algebraMap SeedPoly SeedField numZ
  have hlinSF_ne : linSF ≠ 0 := fun h => hlin_ne (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  let res_α : SeedField := numZSF / linSF
  -- Congruence `(X - C (inc α)) ∣ singleLift 0 Crt - C res_α`:
  have hlift_congr : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ 1 ∣
      singleLift 0 Crt - Polynomial.C res_α := by
    rw [pow_one, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    have hc := singleLift_zero_congr Crt
    have hrt : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ∣
        (Dpole.block 0).map (algebraMap L SeedField) := by
      simpa using Polynomial.map_dvd (algebraMap L SeedField) hroot
    have h0 := Polynomial.dvd_iff_isRoot.mp (hrt.trans hc)
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map_apply] at h0
    have hlin_eval : (algebraMap L SeedField) ((Dpole.constant 0).eval α) +
        (algebraMap SeedPoly SeedField) (MvPolynomial.X 0) * (algebraMap L SeedField) ((Dpole.slope 0).eval α) = linSF := by
      simp [linSF, lin, b_c, c_c, IsScalarTower.algebraMap_apply L SeedPoly SeedField]; ring
    have hnum_eval : (algebraMap SeedPoly SeedField) (MvPolynomial.X 0) *
        (algebraMap L SeedField) ((Dpole.offset 0).eval α) = -numZSF := by
      simp [numZSF, numZ, a_c, IsScalarTower.algebraMap_apply L SeedPoly SeedField]; ring
    rw [hlin_eval, hnum_eval] at h0
    have hmul : linSF * (singleLift 0 Crt).eval (algebraMap L SeedField α) = numZSF := by linear_combination h0
    rw [eq_div_iff hlinSF_ne, mul_comm]; exact hmul
  have hν_eq : localVal α 1 (Polynomial.C res_α) θ = ν :=
    (localVal_eq_of_lift_congr α 1 (singleLift 0 Crt) (Polynomial.C res_α) hlift_congr θ).symm
  -- Cleared centering map `centerSimp deg P` (shifts `X ↦ X + α`, clears `Y ↦ lin Y + numZ, Z ↦ lin Z, E ↦ lin E` with `lin^{deg - grade2 e}`):
  let shiftXα : Source2 →+* Source2 :=
    MvPolynomial.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)))
  let clearY (deg : ℕ) (P : Source2) : Source2 :=
    ∑ m ∈ P.support,
      MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))) *
        MvPolynomial.C (P.coeff m) *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2
  let centerSimp (deg : ℕ) (P : Source2) : Source2 := clearY deg (shiftXα P)
  -- Key identity: `fwdSource0 (centerSimp deg P)` mapped to `RawSource2` (with `X ↦ X - α`) equals
  -- `linSF^deg * forward2Gen ((X - α)^1) (C res_α) P` (for `P` of `grade2 ≤ deg`)!
  let inc : Source2 →+* RawSource2 := MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))
  let shBack : RawSource2 →+* RawSource2 :=
    MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C (algebraMap L SeedField α))).toRingHom
  have hclear_fwd (deg : ℕ) (P : Source2) (hdeg : ∀ m ∈ P.support, grade2 m ≤ deg) :
      shBack (inc (fwdSource0 (centerSimp deg P))) =
        MvPolynomial.C (Polynomial.C (linSF ^ deg)) *
          forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) P := by
    have hshift_supp : ∀ m ∈ (shiftXα P).support, grade2 m ≤ deg := by
      intro m hm; apply hdeg m
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; simp [shiftXα, MvPolynomial.coeff_map, h0]
    have hlin_res : linSF * res_α = numZSF := mul_div_cancel₀ _ hlinSF_ne
    have hf0_X0 : shBack (inc (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)))) =
        MvPolynomial.C (Polynomial.C linSF) * forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 0) := by
      have hf : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 0) =
          MvPolynomial.C (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) * MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.C res_α) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; simp [pow_one]
      rw [hf]
      simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, inc, shBack, MvPolynomial.map_C,
        MvPolynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.algebraMap_eq, RingHom.coe_coe]
      have hmul : MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField lin)) * MvPolynomial.C (Polynomial.C res_α) =
          (MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField numZ)) : RawSource2) := by
        rw [← MvPolynomial.C_mul, ← Polynomial.C_mul]; exact congrArg (fun x => MvPolynomial.C (Polynomial.C x)) hlin_res
      dsimp only [linSF]
      linear_combination -hmul
    have hf0_X1 : shBack (inc (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1))) =
        MvPolynomial.C (Polynomial.C linSF) * forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 1) := by
      have hf : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 1) =
          MvPolynomial.C (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) * MvPolynomial.X 1 + MvPolynomial.X 0 := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; simp [pow_one]
      rw [hf]
      simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero,
        inc, shBack, MvPolynomial.map_C, MvPolynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_X,
        Polynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
        Polynomial.aeval_C, Polynomial.algebraMap_eq, RingHom.coe_coe, linSF]
    have hf0_X2 : shBack (inc (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2))) =
        MvPolynomial.C (Polynomial.C linSF) * forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 2) := by
      have hf : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 2) =
          MvPolynomial.C (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) * MvPolynomial.X 2 + MvPolynomial.X 1 := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']
        have h0 : hasse2 (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) = 0 := by
          rw [sub_eq_add_neg, hasse2_add, hasse2_X, ← map_neg, hasse2_C, add_zero]
        simp [pow_one, hasse2_C, h0]
      rw [hf]
      simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        inc, shBack, MvPolynomial.map_C, MvPolynomial.map_X,
        Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq,
        RingHom.coe_coe, linSF]
    have hcoeff_back (f : Polynomial SeedPoly) :
        shBack (inc (fwdSource0 (MvPolynomial.C (f.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)))))) =
        MvPolynomial.C (f.map (algebraMap SeedPoly SeedField)) := by
      simp only [fwdSource0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, inc, shBack,
        MvPolynomial.map_C, Polynomial.coe_mapRingHom, RingHom.coe_coe]
      congr 1
      induction f using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, hp, hq]
      | monomial k c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_mul, map_pow, map_add,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe,
          Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq]
        rw [show (algebraMap SeedPoly SeedField) (MvPolynomial.C α) = algebraMap L SeedField α from
          (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm]
        ring
    -- Sum over `P.support`: note `(shiftXα P).support ⊆ P.support`!
    have hsum_eq : clearY deg (shiftXα P) =
        ∑ m ∈ P.support,
          MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))) *
            MvPolynomial.C ((shiftXα P).coeff m) *
            (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
            (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
            (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2 := by
      refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
      · rw [MvPolynomial.mem_support_iff] at hm ⊢
        intro h0; apply hm; simp [shiftXα, MvPolynomial.coeff_map, h0]
      · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    dsimp only [centerSimp]; rw [hsum_eq, map_sum, map_sum, map_sum]
    conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m hm
    have hgm : grade2 m ≤ deg := hdeg m hm
    have hmul3 (U V : Source2) :
        shBack (inc (fwdSource0 (U * V))) = shBack (inc (fwdSource0 U)) * shBack (inc (fwdSource0 V)) := by
      rw [map_mul, map_mul, map_mul]
    have hpow3 (U : Source2) (n : ℕ) :
        shBack (inc (fwdSource0 (U ^ n))) = (shBack (inc (fwdSource0 U))) ^ n := by
      rw [map_pow, map_pow, map_pow]
    rw [hmul3, hmul3, hmul3, hmul3, hpow3, hpow3, hpow3, hf0_X0, hf0_X1, hf0_X2]
    have hcoeff_m : (shiftXα P).coeff m = (P.coeff m).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)) := by
      simp [shiftXα, MvPolynomial.coeff_map]
    rw [hcoeff_m, hcoeff_back (P.coeff m)]
    have hlin_deg : shBack (inc (fwdSource0 (MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m)))))) =
        MvPolynomial.C (Polynomial.C (linSF ^ (deg - grade2 m))) := by
      simp [fwdSource0, inc, shBack, linSF]
    rw [hlin_deg, mul_pow, mul_pow, mul_pow]
    have hmon_rhs : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.monomial m (P.coeff m)) =
        MvPolynomial.C ((P.coeff m).map (algebraMap SeedPoly SeedField)) *
          (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 0)) ^ m 0 *
          (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 1)) ^ m 1 *
          (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 2)) ^ m 2 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      have hfC : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.C (P.coeff m)) =
          MvPolynomial.C ((P.coeff m).map (algebraMap SeedPoly SeedField)) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (P.coeff m)) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      simp only [map_mul, map_pow, hfC]; ring
    rw [hmon_rhs]
    have hpow_lin : MvPolynomial.C (Polynomial.C (linSF ^ (deg - grade2 m))) *
        MvPolynomial.C (Polynomial.C linSF) ^ m 0 * MvPolynomial.C (Polynomial.C linSF) ^ m 1 *
        MvPolynomial.C (Polynomial.C linSF) ^ m 2 = (MvPolynomial.C (Polynomial.C (linSF ^ deg)) : RawSource2) := by
      simp only [← map_pow MvPolynomial.C, ← map_pow Polynomial.C, ← map_mul MvPolynomial.C, ← map_mul Polynomial.C]
      congr 1; congr 1; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; unfold grade2 at hgm ⊢; omega
    linear_combination
      (MvPolynomial.C ((P.coeff m).map (algebraMap SeedPoly SeedField)) *
        (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 0)) ^ m 0 *
        (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 1)) ^ m 1 *
        (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 2)) ^ m 2) * hpow_lin
  -- `centerSimp` is `L`-linear on `TriRectAmbient deg w_c w_c u_c A_c 0` and maps into `TriRectAmbient deg w_c w_c u_c (A_c + deg) 0`!
  have hclear_mem (deg w_c u_c A_c : ℕ) (P : Source2) (hP : P ∈ TriRectAmbient deg w_c w_c u_c A_c 0) :
      centerSimp deg P ∈ TriRectAmbient deg w_c w_c u_c (A_c + deg) 0 := by
    dsimp only [centerSimp, clearY]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm_tri : TriSupport deg w_c w_c u_c m := by
      have hnz : (shiftXα P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hnzP : P.coeff m ≠ 0 := fun h0 => hnz (by simp [shiftXα, MvPolynomial.coeff_map, h0])
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr hnzP
      obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
      by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs0 (hP m b0 s0 (fun hc => hnt hc.1))
    have hcoeff_rect : ∀ b s0, (((shiftXα P).coeff m).coeff b).coeff s0 ≠ 0 → RectParam A_c 0 s0 := by
      intro b s0 hnz
      have hsh_eq : (shiftXα P).coeff m = (P.coeff m).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)) := by
        simp [shiftXα, MvPolynomial.coeff_map]
      rw [hsh_eq] at hnz
      by_contra hnt
      have hzero : (((P.coeff m).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α))).coeff b).coeff s0 = 0 := by
        have hP_s0 : ∀ k, ((P.coeff m).coeff k).coeff s0 = 0 := fun k => hP m k s0 (fun hc => hnt hc.2)
        -- Direct expansion via `Finset.sum`:
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_C_mul]
        have hconst : ((Polynomial.X ^ j * Polynomial.C (MvPolynomial.C α) ^ (k - j) * ((k.choose j : ℕ) : Polynomial SeedPoly)).coeff b) =
            MvPolynomial.C (((Polynomial.X ^ j * Polynomial.C α ^ (k - j) * ((k.choose j : ℕ) : Polynomial L)).coeff b)) := by
          rw [← Polynomial.coeff_map (MvPolynomial.C (σ := Fin 2) (R := L))]
          congr 1
          simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_natCast]
        rw [hconst, mul_comm, MvPolynomial.coeff_C_mul, hP_s0 k, mul_zero]
      exact hnz hzero
    -- Check the monomial expansion of `lin^{deg - grade2 m} * ((shiftXα P).coeff m) * (lin X0 + numZ)^{m 0} * (lin X1)^{m 1} * (lin X2)^{m 2}`!
    have hlin_deg : ∀ s ∈ lin.support, s 0 ≤ 1 ∧ s 1 = 0 := by
      intro s hs
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
      · have : s = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp h1 (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
        subst this; simp
      · obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
        have h1' : u1 = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu1 (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
        have h2' : u2 = Finsupp.single 0 1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu2 (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
        subst h1'; subst h2'; simp
    have hnum_deg : ∀ s ∈ numZ.support, s 0 ≤ 1 ∧ s 1 = 0 := by
      intro s hs
      obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
      have h1' : u1 = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu1 (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
      have h2' : u2 = Finsupp.single 0 1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu2 (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
      subst h1'; subst h2'; simp
    have hpow_deg (q : SeedPoly) (n : ℕ) (hq : ∀ s ∈ q.support, s 0 ≤ 1 ∧ s 1 = 0) :
        ∀ s ∈ (q ^ n).support, s 0 ≤ n ∧ s 1 = 0 := by
      induction n with
      | zero =>
        intro s hs; rw [pow_zero] at hs
        have : s = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hs (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)])
        subst this; simp
      | succ n ihn =>
        rw [pow_succ]; intro s hs
        obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
        have h1 := ihn u1 hu1; have h2 := hq u2 hu2; simp; omega
    rw [add_pow (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0) (MvPolynomial.C (Polynomial.C numZ)) (m 0),
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hrew : MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))) * MvPolynomial.C ((shiftXα P).coeff m) *
        ((MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0) ^ k * MvPolynomial.C (Polynomial.C numZ) ^ (m 0 - k) *
          ((m 0).choose k : Source2)) *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2 =
        MvPolynomial.monomial (jetMon3 k (m 1) (m 2))
          (Polynomial.C (lin ^ (deg - grade2 m + k + m 1 + m 2) * numZ ^ (m 0 - k) * ((m 0).choose k : SeedPoly)) *
            (shiftXα P).coeff m) := by
      rw [mul_pow, mul_pow, mul_pow, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro l; simp),
        Fin.prod_univ_three]
      simp only [jetMon3_zero', jetMon3_one', jetMon3_two', map_mul, map_pow, map_natCast, pow_add]; ring
    rw [hrew]
    intro e b s0 hnot
    unfold coeffAt2
    rw [MvPolynomial.coeff_monomial]
    split_ifs with he
    · subst he
      have htri : TriSupport deg w_c w_c u_c (jetMon3 k (m 1) (m 2)) := by
        unfold TriSupport at hm_tri ⊢; simp only [jetMon3_zero', jetMon3_one', jetMon3_two']; omega
      have hnt_s0 : ¬ RectParam (A_c + deg) 0 s0 := fun hr0 => hnot ⟨htri, hr0⟩
      rw [Polynomial.coeff_C_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨s1, s2⟩ hs12 => ?_
      rw [Finset.mem_antidiagonal] at hs12
      by_cases hnz1 : (lin ^ (deg - grade2 m + k + m 1 + m 2) * numZ ^ (m 0 - k) * ((m 0).choose k : SeedPoly)).coeff s1 = 0
      · rw [hnz1, zero_mul]
      · by_cases hnz2 : (((shiftXα P).coeff m).coeff b).coeff s2 = 0
        · rw [hnz2, mul_zero]
        · exfalso; apply hnt_s0
          have hs2 := hcoeff_rect b s2 hnz2
          have hs1_supp : s1 ∈ (lin ^ (deg - grade2 m + k + m 1 + m 2) * numZ ^ (m 0 - k) * ((m 0).choose k : SeedPoly)).support :=
            MvPolynomial.mem_support_iff.mpr hnz1
          obtain ⟨u12, hu12, u3, hu3, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs1_supp)
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu12)
          have h3 : u3 = 0 := by
            by_contra hne
            exact MvPolynomial.mem_support_iff.mp hu3 (by rw [← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
          have hu1_b := hpow_deg lin _ hlin_deg u1 hu1
          have hu2_b := hpow_deg numZ _ hnum_deg u2 hu2
          have hgm : grade2 m ≤ deg := hm_tri.1
          unfold grade2 at hgm hu1_b
          rw [← hs12]
          refine ⟨by simp [h3]; have := hs2.1; omega, by simp [h3]; have := hs2.2; omega⟩
    · simp
  -- Step 1: Target `TgtSub := Fin (A + D + 1) → range T_big` where `T_big := localTrunc L_cap ∘ fwdLocal L 1 0` on `LocalTri L L_cap D w w u`!
  let T_big : LocalTri L L_cap D w w u →ₗ[L] LocalJet L :=
    ((localTrunc L L_cap).comp ((fwdLocal L 1 0).restrictScalars L).toLinearMap).domRestrict (LocalTri L L_cap D w w u)
  let T_sm : LocalTri L (L_cap - ν) D2 w2 w2 u2 →ₗ[L] LocalJet L :=
    ((localTrunc L (L_cap - ν)).comp ((fwdLocal L 1 0).restrictScalars L).toLinearMap).domRestrict
      (LocalTri L (L_cap - ν) D2 w2 w2 u2)
  have hbig_stat := fwdLocal1_range_finrank_eq D w u L_cap hL
  have hL2 : D2 + w2 ≤ L_cap - ν := by omega
  have hsm_stat := fwdLocal1_range_finrank_eq D2 w2 u2 (L_cap - ν) hL2
  have hbig_ff : Module.Finite L (LinearMap.range T_big) ∧ Module.Free L (LinearMap.range T_big) := by
    refine range_localTrunc_free_finite L_cap D (LinearMap.range T_big) fun P hP m hm => ?_
    obtain ⟨Q, rfl⟩ := hP
    have hQ_supp : ∀ e ∈ Q.1.support, grade2 e ≤ D := fun e he => by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      by_contra hgt; exact Polynomial.mem_support_iff.mp hb (Q.2 e b (fun hc => hgt hc.1.1))
    have hm_f : m ∈ (fwdLocal L 1 0 Q.1).support := by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
      have hnz : ((localTrunc L L_cap (fwdLocal L 1 0 Q.1)).coeff m).coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
      rw [coeff_localTrunc] at hnz; split_ifs at hnz
      · exact MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
      · exact (hnz rfl).elim
    refine ⟨fwdLocal1_grade2_le hQ_supp m hm_f, fun a ha => ?_⟩
    have hnz : ((localTrunc L L_cap (fwdLocal L 1 0 Q.1)).coeff m).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
    rw [coeff_localTrunc] at hnz; split_ifs at hnz with hlt
    · exact hlt
    · exact (hnz rfl).elim
  have hsm_ff : Module.Finite L (LinearMap.range T_sm) ∧ Module.Free L (LinearMap.range T_sm) := by
    refine range_localTrunc_free_finite (L_cap - ν) D2 (LinearMap.range T_sm) fun P hP m hm => ?_
    obtain ⟨Q, rfl⟩ := hP
    have hQ_supp : ∀ e ∈ Q.1.support, grade2 e ≤ D2 := fun e he => by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      by_contra hgt; exact Polynomial.mem_support_iff.mp hb (Q.2 e b (fun hc => hgt hc.1.1))
    have hm_f : m ∈ (fwdLocal L 1 0 Q.1).support := by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
      have hnz : ((localTrunc L (L_cap - ν) (fwdLocal L 1 0 Q.1)).coeff m).coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
      rw [coeff_localTrunc] at hnz; split_ifs at hnz
      · exact MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
      · exact (hnz rfl).elim
    refine ⟨fwdLocal1_grade2_le hQ_supp m hm_f, fun a ha => ?_⟩
    have hnz : ((localTrunc L (L_cap - ν) (fwdLocal L 1 0 Q.1)).coeff m).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
    rw [coeff_localTrunc] at hnz; split_ifs at hnz with hlt
    · exact hlt
    · exact (hnz rfl).elim
  haveI : Module.Finite L (LinearMap.range T_big) := hbig_ff.1
  haveI : Module.Free L (LinearMap.range T_big) := hbig_ff.2
  haveI : Module.Finite L (LinearMap.range T_sm) := hsm_ff.1
  haveI : Module.Free L (LinearMap.range T_sm) := hsm_ff.2
  let Target := Fin (A + D + 1) → LocalJet L
  let TgtSub : Submodule L Target := Submodule.pi Set.univ fun _ => LinearMap.range T_big
  have hfin_TgtSub : Module.Finite L TgtSub := by
    let ePi : TgtSub ≃ₗ[L] (Fin (A + D + 1) → LinearMap.range T_big) :=
      { toFun := fun x j => ⟨x.1 j, x.2 j (Set.mem_univ j)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun j => (y j).1, fun j _ => (y j).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Module.Finite.equiv ePi.symm
  have hdim_TgtSub : Module.finrank L TgtSub = (A + 1 + D) * (L_cap * triCount D w w u - triDegreeSum D w w u) := by
    let ePi : TgtSub ≃ₗ[L] (Fin (A + D + 1) → LinearMap.range T_big) :=
      { toFun := fun x j => ⟨x.1 j, x.2 j (Set.mem_univ j)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun j => (y j).1, fun j _ => (y j).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq ePi, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hbig_stat.2, show A + D + 1 = A + 1 + D by omega]
  -- `centerSimp D` is `L`-linear on `TriRectAmbient D w w u A 0`:
  have hclear_add (P Q : Source2) (hP : ∀ m ∈ P.support, grade2 m ≤ D) (hQ : ∀ m ∈ Q.support, grade2 m ≤ D) :
      centerSimp D (P + Q) = centerSimp D P + centerSimp D Q := by
    -- Check using injectivity of `shBack ∘ inc ∘ fwdSource0`? Even easier: `clearY D` is a sum over `P.support ∪ Q.support`!
    dsimp only [centerSimp, clearY]
    rw [map_add shiftXα]
    let S := (shiftXα P).support ∪ (shiftXα Q).support
    have hsub1 : (shiftXα P + shiftXα Q).support ⊆ S := MvPolynomial.support_add
    have hsubP : (shiftXα P).support ⊆ S := Finset.subset_union_left
    have hsubQ : (shiftXα Q).support ⊆ S := Finset.subset_union_right
    let term (R : Source2) (m : Fin 3 →₀ ℕ) : Source2 :=
      MvPolynomial.C (Polynomial.C (lin ^ (D - grade2 m))) * MvPolynomial.C (R.coeff m) *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2
    have hrew (R : Source2) (hsub : R.support ⊆ S) :
        ∑ m ∈ R.support, term R m = ∑ m ∈ S, term R m :=
      Finset.sum_subset hsub fun m _ hm => by simp [term, MvPolynomial.notMem_support_iff.mp hm]
    change ∑ m ∈ (shiftXα P + shiftXα Q).support, term (shiftXα P + shiftXα Q) m =
      (∑ m ∈ (shiftXα P).support, term (shiftXα P) m) + (∑ m ∈ (shiftXα Q).support, term (shiftXα Q) m)
    rw [hrew _ hsub1, hrew _ hsubP, hrew _ hsubQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [term]; rw [MvPolynomial.coeff_add, map_add]; ring
  have hclear_smul (c : L) (P : Source2) : centerSimp D (c • P) = c • centerSimp D P := by
    dsimp only [centerSimp, clearY]
    have hsh : shiftXα (c • P) = c • shiftXα P := by
      apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
      simp only [shiftXα, MvPolynomial.coeff_smul, MvPolynomial.coeff_map, Polynomial.coeff_smul,
        Polynomial.coe_eval₂RingHom]
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
        Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, Finset.smul_sum]
      by_cases hc0 : c = 0
      · subst hc0; simp
      · have hsm_poly (f : Polynomial SeedPoly) : c • f = Polynomial.C (MvPolynomial.C c) * f := by
          apply Polynomial.ext; intro n; apply MvPolynomial.ext; intro s'
          rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
        have hdeg_eq : (c • P.coeff m).natDegree = (P.coeff m).natDegree := by
          rw [hsm_poly, Polynomial.natDegree_C_mul (MvPolynomial.C_ne_zero.mpr hc0)]
        rw [hdeg_eq]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_smul, MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc,
          Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, smul_eq_mul]
    rw [hsh, Finset.smul_sum]
    have hsub : (c • shiftXα P).support ⊆ (shiftXα P).support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm]; simp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, show MvPolynomial.C (c • (shiftXα P).coeff m) =
        c • (MvPolynomial.C ((shiftXα P).coeff m) : Source2) by
      apply MvPolynomial.ext; intro e; simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C]]
    simp only [smul_mul_assoc, mul_smul_comm]
  -- Linear map `simpMap : TriRectAmbient D w w u A 0 →ₗ[L] Target`:
  let simpMap : TriRectAmbient D w w u A 0 →ₗ[L] Target :=
    { toFun := fun M j => localTrunc L L_cap (z0Slice j.1 (fwdSource0 (centerSimp D M.1)))
      map_add' := fun P Q => by
        funext j
        have hP : ∀ m ∈ P.1.support, grade2 m ≤ D := fun m hm => by
          obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
          obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
          by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (P.2 m b s (fun hc => hnt hc.1.1))
        have hQ : ∀ m ∈ Q.1.support, grade2 m ≤ D := fun m hm => by
          obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
          obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
          by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (Q.2 m b s (fun hc => hnt hc.1.1))
        simp only [Submodule.coe_add, hclear_add P.1 Q.1 hP hQ, map_add, Pi.add_apply]; rfl
      map_smul' := fun c P => by
        funext j
        simp only [SetLike.val_smul, hclear_smul c P.1, fwdSource0_smul, map_smul, RingHom.id_apply, Pi.smul_apply]; rfl }
  have hsimp_mem_TgtSub (M : TriRectAmbient D w w u A 0) : simpMap M ∈ TgtSub := by
    intro j _
    have hcm := hclear_mem D w u A M.1 M.2
    dsimp only [simpMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [z0Slice_fwdSource0]
    set P0 := z0Slice j.1 (centerSimp D M.1)
    have hP0_supp : ∀ e ∈ P0.support, TriSupport D w w u e := by
      intro e he
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      have hnz : coeffAt2 (centerSimp D M.1) e b0 (Finsupp.single 0 j.1) ≠ 0 := by
        rw [← coeff_z0Slice]; exact Polynomial.mem_support_iff.mp hb0
      by_contra hnt; exact hnz (hcm e b0 _ (fun hc => hnt hc.1))
    have htr : localTrunc L L_cap P0 ∈ LocalTri L L_cap D w w u := by
      intro e b hnot; rw [coeff_localTrunc]; split_ifs with hb
      · by_contra hnz; exact hnot ⟨hP0_supp e (MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])), hb⟩
      · rfl
    refine ⟨⟨localTrunc L L_cap P0, htr⟩, ?_⟩
    change localTrunc L L_cap (fwdLocal L 1 0 (localTrunc L L_cap P0)) = localTrunc L L_cap (fwdLocal L 1 0 P0)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, localTrunc_eq_zero_iff]
    have hdvd : (MvPolynomial.C (Polynomial.X ^ L_cap) : LocalJet L) ∣ localTrunc L L_cap P0 - P0 := by
      rw [← localTrunc_eq_zero_iff, map_sub]
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      simp only [MvPolynomial.coeff_sub, Polynomial.coeff_sub, coeff_localTrunc,
        MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]; split_ifs <;> simp
    simpa [fwdLocal] using map_dvd (fwdLocal L 1 0).toRingHom hdvd
  -- Step 2: Allowed subspace `Allowed_simp ≤ TgtSub` via `Θ_s = fwdSource0 (centerSimp d θ)`!
  set Θ_s : Source2 := fwdSource0 (centerSimp d θ)
  have hθ_supp : ∀ m ∈ θ.support, grade2 m ≤ d := fun m hm => by
    obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
    by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (hθ_rect m b s (fun hc => hnt hc.1.1))
  have hΘ_dvd_iff (k : ℕ) : (MvPolynomial.C (Polynomial.X ^ k : Polynomial SeedPoly) : Source2) ∣ Θ_s ↔ k ≤ ν := by
    have hFne : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) θ ≠ 0 :=
      fun h => hθne (forward2Gen_pow_injective α 1 _ (h.trans (map_zero _).symm))
    rw [← hν_eq, ← t_pow_dvd_forward2Gen_iff α 1 (Polynomial.C res_α) θ hFne k]
    have hid := hclear_fwd d θ hθ_supp
    let shFwd : RawSource2 →+* RawSource2 :=
      MvPolynomial.map (Polynomial.aeval (Polynomial.X + Polynomial.C (algebraMap L SeedField α))).toRingHom
    have hcomp1 : shFwd.comp shBack = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro f; simp only [RingHom.comp_apply, RingHom.id_apply, shFwd, shBack, MvPolynomial.map_C]
        congr 1; induction f using Polynomial.induction_on' with
        | add p q hp hq => simp only [RingHom.coe_coe, map_add, hp, hq]
        | monomial n c =>
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            RingHom.coe_coe, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Polynomial.algebraMap_eq, map_sub, add_sub_cancel_right]
      · intro j; simp [shFwd, shBack]
    have hstep1 : (MvPolynomial.C (Polynomial.X ^ k : Polynomial SeedPoly) : Source2) ∣ Θ_s ↔
        (MvPolynomial.C (Polynomial.X ^ k) : RawSource2) ∣ inc Θ_s := by
      constructor
      · intro h; simpa [inc, MvPolynomial.map_C] using map_dvd inc h
      · intro hdvd
        have hzero (e : Fin 3 →₀ ℕ) (b : ℕ) (hb : b < k) : (Θ_s.coeff e).coeff b = 0 := by
          obtain ⟨U, hU⟩ := hdvd
          have hc := congrArg (fun R : RawSource2 => (R.coeff e).coeff b) hU
          rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega)] at hc
          simp only [inc, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map] at hc
          exact IsFractionRing.injective SeedPoly SeedField (hc.trans (map_zero _).symm)
        refine ⟨∑ e ∈ Θ_s.support, MvPolynomial.monomial e (Θ_s.coeff e /ₘ Polynomial.X ^ k), ?_⟩
        apply MvPolynomial.ext; intro e; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        by_cases he : e ∈ Θ_s.support
        · rw [Finset.sum_eq_single e]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl]
            have hXd : Polynomial.X ^ k ∣ Θ_s.coeff e := Polynomial.X_pow_dvd_iff.mpr (hzero e)
            have hdm := Polynomial.modByMonic_add_div (Θ_s.coeff e) (Polynomial.X ^ k)
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow k)).mpr hXd, zero_add] at hdm
            exact hdm.symm
          · intro d' _ hd'; rw [MvPolynomial.coeff_monomial, if_neg hd']
          · intro h'; exact (h' he).elim
        · rw [Finset.sum_eq_zero (fun d' hd' => by rw [MvPolynomial.coeff_monomial, if_neg (show d' ≠ e from fun h => he (h ▸ hd'))]),
            mul_zero, MvPolynomial.notMem_support_iff.mp he]
    have hstep2 : (MvPolynomial.C (Polynomial.X ^ k) : RawSource2) ∣ inc Θ_s ↔
        (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ k) : RawSource2) ∣ shBack (inc Θ_s) := by
      constructor
      · intro h
        have h2 := map_dvd shBack h
        rwa [show shBack (MvPolynomial.C (Polynomial.X ^ k)) =
            (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ k) : RawSource2) by
          simp only [shBack, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            RingHom.coe_coe, map_pow, Polynomial.aeval_X]] at h2
      · intro h; have h2 := map_dvd shFwd h
        rw [show shFwd (shBack (inc Θ_s)) = inc Θ_s from RingHom.congr_fun hcomp1 _] at h2
        rwa [show shFwd (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ k)) =
            (MvPolynomial.C (Polynomial.X ^ k) : RawSource2) by
          simp only [shFwd, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            RingHom.coe_coe]
          congr 1; simp] at h2
    rw [hstep1, hstep2, hid]
    have hunit : IsUnit (MvPolynomial.C (Polynomial.C (linSF ^ d)) : RawSource2) :=
      isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (Polynomial.C (linSF ^ d)⁻¹), by
        rw [← MvPolynomial.C_mul, ← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero d hlinSF_ne), map_one, map_one]⟩
    exact hunit.dvd_mul_left
  obtain ⟨Θ_0, hΘ_0⟩ := (hΘ_dvd_iff ν).mpr le_rfl
  have hΘ_0_ndvd : ¬ (MvPolynomial.C Polynomial.X : Source2) ∣ Θ_0 := by
    rintro ⟨U, hU⟩
    have h1 : (MvPolynomial.C (Polynomial.X ^ (ν + 1) : Polynomial SeedPoly) : Source2) ∣ Θ_s :=
      ⟨U, by rw [hΘ_0, hU, pow_succ, map_mul]; ring⟩
    have := (hΘ_dvd_iff (ν + 1)).mp h1; omega
  -- Right inverse on `range T_sm`:
  let bSm := Module.finBasis L (LinearMap.range T_sm)
  have hpre : ∀ idx, ∃ q : LocalTri L (L_cap - ν) D2 w2 w2 u2, T_sm q = (bSm idx).1 := fun idx => (bSm idx).2
  choose qSm hqSm using hpre
  let qLift : LinearMap.range T_sm →ₗ[L] LocalJet L := bSm.constr L fun idx => (qSm idx).1
  have hqLift_spec (y : LinearMap.range T_sm) : localTrunc L (L_cap - ν) (fwdLocal L 1 0 (qLift y)) = y.1 := by
    have hlin : ((localTrunc L (L_cap - ν)).comp ((fwdLocal L 1 0).restrictScalars L).toLinearMap).comp qLift =
        (LinearMap.range T_sm).subtype := by
      apply bSm.ext; intro idx
      simp only [LinearMap.comp_apply, qLift, Module.Basis.constr_basis, Submodule.coe_subtype]; exact hqSm idx
    exact LinearMap.congr_fun hlin y
  have hqLift_mem (y : LinearMap.range T_sm) : qLift y ∈ LocalTri L (L_cap - ν) D2 w2 w2 u2 := by
    have hspan : qLift y ∈ Submodule.span L (Set.range fun idx => (qSm idx).1) := by
      rw [← bSm.sum_repr y, map_sum]
      refine Submodule.sum_mem _ fun idx _ => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (by simp only [qLift, Module.Basis.constr_basis]; exact Submodule.subset_span ⟨idx, rfl⟩)
    exact (Submodule.span_le.mpr (by rintro _ ⟨idx, rfl⟩; exact (qSm idx).2)) hspan
  set degQ := A2 + D2
  let qSrc : (Fin (degQ + 1) → LinearMap.range T_sm) →ₗ[L] Source2 :=
    { toFun := fun y => ∑ k : Fin (degQ + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
          localJetToSource (qLift (y k))
      map_add' := fun y1 y2 => by simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro k _
        simp only [Pi.smul_apply, map_smul]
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
            Polynomial.coeff_smul, smul_eq_mul]; split_ifs <;> simp
        rw [hsc]; apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s0
        simp only [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, smul_eq_mul]
        rw [← mul_assoc, mul_comm (MvPolynomial.X 0 ^ k.1), mul_assoc, MvPolynomial.coeff_C_mul] }
  let allowMap : (Fin (degQ + 1) → LinearMap.range T_sm) →ₗ[L] Target :=
    { toFun := fun y j => localTrunc L L_cap (z0Slice j.1 (Θ_s * fwdSource0 (qSrc y)))
      map_add' := fun y1 y2 => by funext j; simp only [Pi.add_apply, map_add, mul_add]; rfl
      map_smul' := fun c y => by
        funext j; simp only [RingHom.id_apply, Pi.smul_apply, map_smul, fwdSource0_smul, mul_smul_comm]; rfl }
  have hprod_rect (y : Fin (degQ + 1) → LinearMap.range T_sm) :
      centerSimp d θ * qSrc y ∈ TriRectAmbient D w w u (A + D) 0 := by
    have hθc := hclear_mem d r h a θ hθ_rect
    have hq_rect : qSrc y ∈ TriRectAmbient D2 w2 w2 u2 degQ 0 := by
      dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem _ fun k _ => ?_
      intro e b s0 hnot
      change (((MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
        localJetToSource (qLift (y k))).coeff e).coeff b).coeff s0 = 0
      rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial_mul']
      split_ifs with hle
      · rw [one_mul]; change coeffAt2 (localJetToSource (qLift (y k))) e b (s0 - Finsupp.single 0 k.1) = 0
        rw [coeffAt2_localJetToSource]; split_ifs with hsub
        · have hs0_eq : s0 = Finsupp.single 0 k.1 := le_antisymm (tsub_eq_zero_iff_le.mp hsub) hle
          have hrect : RectParam degQ 0 s0 := by rw [hs0_eq]; exact ⟨by simpa using Nat.lt_succ_iff.mp k.2, by simp⟩
          exact (hqLift_mem (y k)) e b (fun hc => hnot ⟨hc.1, hrect⟩)
        · rfl
      · rfl
    intro e b s0 hnot
    change (((centerSimp d θ * qSrc y).coeff e).coeff b).coeff s0 = 0
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ⟨e1, e2⟩ he12 => ?_
    rw [Finset.mem_antidiagonal] at he12; rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ⟨b1, b2⟩ _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨s1, s2⟩ hs12 => ?_
    rw [Finset.mem_antidiagonal] at hs12
    by_cases h1 : TriSupport d r r h e1 ∧ RectParam (a + d) 0 s1
    · by_cases h2 : TriSupport D2 w2 w2 u2 e2 ∧ RectParam degQ 0 s2
      · exfalso; apply hnot; rw [← he12, ← hs12]
        rcases h1 with ⟨⟨h1D, h1t, h1u, h1w⟩, ⟨h1a, h1b⟩⟩
        rcases h2 with ⟨⟨h2D, h2t, h2u, h2w⟩, ⟨h2a, h2b⟩⟩
        refine ⟨⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩,
          ⟨by simp; omega, by simp; omega⟩⟩
      · rw [show (((qSrc y).coeff e2).coeff b2).coeff s2 = 0 from hq_rect e2 b2 s2 h2, mul_zero]
    · rw [show (((centerSimp d θ).coeff e1).coeff b1).coeff s1 = 0 from hθc e1 b1 s1 h1, zero_mul]
  have hallow_mem_TgtSub (y : Fin (degQ + 1) → LinearMap.range T_sm) : allowMap y ∈ TgtSub := by
    intro j _
    dsimp only [allowMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_mul fwdSource0, z0Slice_fwdSource0]
    set P0 := z0Slice j.1 (centerSimp d θ * qSrc y)
    have hP0_supp : ∀ e ∈ P0.support, TriSupport D w w u e := by
      intro e he
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      have hnz : coeffAt2 (centerSimp d θ * qSrc y) e b0 (Finsupp.single 0 j.1) ≠ 0 := by
        rw [← coeff_z0Slice]; exact Polynomial.mem_support_iff.mp hb0
      by_contra hnt; exact hnz (hprod_rect y e b0 _ (fun hc => hnt hc.1))
    have htr : localTrunc L L_cap P0 ∈ LocalTri L L_cap D w w u := by
      intro e b hnot; rw [coeff_localTrunc]; split_ifs with hb
      · by_contra hnz; exact hnot ⟨hP0_supp e (MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])), hb⟩
      · rfl
    refine ⟨⟨localTrunc L L_cap P0, htr⟩, ?_⟩
    change localTrunc L L_cap (fwdLocal L 1 0 (localTrunc L L_cap P0)) = localTrunc L L_cap (fwdLocal L 1 0 P0)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, localTrunc_eq_zero_iff]
    have hdvd : (MvPolynomial.C (Polynomial.X ^ L_cap) : LocalJet L) ∣ localTrunc L L_cap P0 - P0 := by
      rw [← localTrunc_eq_zero_iff, map_sub]
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      simp only [MvPolynomial.coeff_sub, Polynomial.coeff_sub, coeff_localTrunc,
        MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]; split_ifs <;> simp
    simpa [fwdLocal] using map_dvd (fwdLocal L 1 0).toRingHom hdvd
  -- `fwdSource0` preserves `IsOnePole` and `z₀`-degree cap `A + D`:
  have hfwd_rect (R : Source2) (hR : R ∈ TriRectAmbient D w w u (A + D) 0) :
      IsOnePole (fwdSource0 R) ∧ ∀ e b s0, coeffAt2 (fwdSource0 R) e b s0 ≠ 0 → s0 0 ≤ A + D := by
    have h1 : IsOnePole (fwdSource0 R) := isOnePole_fwdSource0 (isOnePole_of_rect hR)
    refine ⟨h1, fun e b s0 hnz => ?_⟩
    have hs1 := h1 e b s0 hnz
    have hseq : s0 = Finsupp.single 0 (s0 0) := by ext l; fin_cases l <;> dsimp only <;> simp [hs1]
    by_contra hgt
    rw [hseq, ← coeff_z0Slice, z0Slice_fwdSource0] at hnz
    have hz : z0Slice (s0 0) R = 0 := by
      apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro b'
      rw [coeff_z0Slice, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
      exact hR e' b' (Finsupp.single 0 (s0 0)) (fun hc => hgt (by simpa using hc.2.1))
    rw [hz, map_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hnz
    exact hnz rfl
  -- Injectivity of `allowMap`:
  have hallow_inj : Function.Injective allowMap := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hfr := hfwd_rect (centerSimp d θ * qSrc y) (hprod_rect y)
    rw [map_mul fwdSource0] at hfr
    have hdvd_L : (MvPolynomial.C (Polynomial.X ^ L_cap : Polynomial SeedPoly) : Source2) ∣ Θ_s * fwdSource0 (qSrc y) := by
      rw [source_eq_sum_z0Slice hfr.1 hfr.2]
      refine Finset.dvd_sum fun j _ => ?_
      have hj0 : localTrunc L L_cap (z0Slice j.1 (Θ_s * fwdSource0 (qSrc y))) = 0 := congrFun hy j
      obtain ⟨Q, hQ⟩ := (localTrunc_eq_zero_iff L_cap _).mp hj0
      refine ⟨MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ j.1)) * localJetToSource Q, ?_⟩
      rw [hQ, map_mul, show localJetToSource (MvPolynomial.C (Polynomial.X ^ L_cap)) = MvPolynomial.C (Polynomial.X ^ L_cap) from by
        simp [localJetToSource]]; ring
    have hdvd_Lν : (MvPolynomial.C (Polynomial.X ^ (L_cap - ν) : Polynomial SeedPoly) : Source2) ∣ fwdSource0 (qSrc y) := by
      rw [hΘ_0, mul_assoc] at hdvd_L
      obtain ⟨U, hU⟩ := hdvd_L
      have hsplit : (Polynomial.X : Polynomial SeedPoly) ^ L_cap = Polynomial.X ^ ν * Polynomial.X ^ (L_cap - ν) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit, map_mul, mul_assoc] at hU
      have hdvd1 : (MvPolynomial.C (Polynomial.X ^ (L_cap - ν) : Polynomial SeedPoly) : Source2) ∣ Θ_0 * fwdSource0 (qSrc y) :=
        ⟨U, mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero ν Polynomial.X_ne_zero)) hU⟩
      exact X_pow_dvd_of_dvd_mul_of_not_dvd hΘ_0_ndvd hdvd1
    funext k; apply Subtype.ext
    rw [← hqLift_spec (y k)]
    have hk_eq : z0Slice k.1 (qSrc y) = qLift (y k) := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      rw [coeff_z0Slice]; dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
      change (((∑ k' : Fin (degQ + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k'.1)) *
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
        · rw [one_mul]; change coeffAt2 (localJetToSource (qLift (y k'))) e b (Finsupp.single 0 k.1 - Finsupp.single 0 k'.1) = 0
          rw [coeffAt2_localJetToSource, if_neg]
          intro hsub; apply hne; apply Fin.ext
          have h0 := congrArg (fun f : Exponent => f 0) hsub; have hle0 := hle 0; simp at h0 hle0; omega
        · rfl
      · intro h'; exact (h' (Finset.mem_univ k)).elim
    change localTrunc L (L_cap - ν) (fwdLocal L 1 0 (qLift (y k))) = 0
    rw [← hk_eq, ← z0Slice_fwdSource0, localTrunc_eq_zero_iff]
    obtain ⟨U, hU⟩ := hdvd_Lν
    refine ⟨z0Slice k.1 U, ?_⟩
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
    rw [coeff_z0Slice, hU]; unfold coeffAt2
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_X_pow_mul']
    split_ifs <;> simp [coeffAt2, coeff_z0Slice]
  -- Step 3: Define `K_simp ≤ Source2` as the image of `comap simpMap Allowed` under `TriRectAmbient.subtype`!
  let Allowed : Submodule L Target := LinearMap.range allowMap
  let K_sub : Submodule L (TriRectAmbient D w w u A 0) := Submodule.comap simpMap Allowed
  let K_simp : Submodule L Source2 := Submodule.map (TriRectAmbient D w w u A 0).subtype K_sub
  have hAllowed_le : Allowed ≤ TgtSub := by rintro _ ⟨y, rfl⟩; exact hallow_mem_TgtSub y
  have hfin_Allowed : Module.Finite L Allowed := by
    haveI : Module.Finite L (Fin (degQ + 1) → LinearMap.range T_sm) := Module.Finite.pi
    exact Module.Finite.range allowMap
  have hdim_Allowed : Module.finrank L Allowed =
      (A + 1 - a + D - d) * ((L_cap - ν) * triCount D2 w2 w2 u2 - triDegreeSum D2 w2 w2 u2) := by
    rw [LinearMap.finrank_range_of_inj hallow_inj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsm_stat.2, show degQ + 1 = A + 1 - a + D - d by omega]
  refine ⟨K_simp, ?_, ?_⟩
  · -- Codimension bound:
    intro U hU_fin hU_le
    let inclU : U →ₗ[L] TriRectAmbient D w w u A 0 := Submodule.inclusion hU_le
    let fU : U →ₗ[L] TgtSub :=
      LinearMap.codRestrict TgtSub (simpMap.comp inclU) fun x => hsimp_mem_TgtSub (inclU x)
    let ASub : Submodule L TgtSub := Submodule.comap TgtSub.subtype Allowed
    have hcomap_eq : Submodule.comap fU ASub = Submodule.comap U.subtype K_simp := by
      ext x
      simp only [Submodule.mem_comap, fU, ASub, LinearMap.codRestrict_apply,
        LinearMap.comp_apply, Submodule.coe_subtype, K_simp, K_sub, Submodule.mem_map]
      constructor
      · intro h; exact ⟨inclU x, h, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        have : inclU x = y := Subtype.ext hyx.symm
        rwa [this]
    have hker_finrank : Module.finrank L (Submodule.comap fU ASub) = Module.finrank L (U ⊓ K_simp : Submodule L Source2) := by
      rw [hcomap_eq]
      let eK : Submodule.comap U.subtype K_simp ≃ₗ[L] (U ⊓ K_simp : Submodule L Source2) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eK
    have hcomap_dim : Module.finrank L ASub = Module.finrank L Allowed := by
      let eA : ASub ≃ₗ[L] Allowed :=
        { toFun := fun x => ⟨x.1.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, hAllowed_le y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eA
    have hineq := finrank_le_finrank_comap_add_sub fU ASub
    rw [hker_finrank, hcomap_dim, hdim_Allowed, hdim_TgtSub] at hineq
    have hge1 : triDegreeSum D w w u ≤ L_cap * triCount D w w u := by
      unfold triDegreeSum triCount; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      exact Nat.mul_le_mul_right _ (by omega)
    have hge2 : triDegreeSum D2 w2 w2 u2 ≤ (L_cap - ν) * triCount D2 w2 w2 u2 := by
      unfold triDegreeSum triCount; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      exact Nat.mul_le_mul_right _ (by omega)
    have hcast1 : ((L_cap * triCount D w w u - triDegreeSum D w w u : ℕ) : ℤ) =
        (L_cap : ℤ) * (triCount D w w u : ℤ) - (triDegreeSum D w w u : ℤ) := by omega
    have hcast2 : (((L_cap - ν) * triCount D2 w2 w2 u2 - triDegreeSum D2 w2 w2 u2 : ℕ) : ℤ) =
        ((L_cap - ν : ℕ) : ℤ) * (triCount D2 w2 w2 u2 : ℤ) - (triDegreeSum D2 w2 w2 u2 : ℤ) := by omega
    have hZ : (Module.finrank L U : ℤ) + ((A + 1 - a + D - d : ℕ) : ℤ) *
        (((L_cap - ν) * triCount D2 w2 w2 u2 - triDegreeSum D2 w2 w2 u2 : ℕ) : ℤ) ≤
        (Module.finrank L (U ⊓ K_simp : Submodule L Source2) : ℤ) +
        ((A + 1 + D : ℕ) : ℤ) * ((L_cap * triCount D w w u - triDegreeSum D w w u : ℕ) : ℤ) := by
      exact_mod_cast hineq
    rw [hcast1, hcast2] at hZ
    linarith
  · -- Vanishing: `(X - C α)^L_cap ∣ evalAt2 M z S`!
    intro M hM_ker hM_rect z S hres hθ0
    obtain ⟨M', hM'ker, rfl⟩ := hM_ker
    obtain ⟨y, hy⟩ := hM'ker
    -- `X^L_cap ∣ fwdSource0 (centerSimp D M'.1 - centerSimp d θ * qSrc y)`!
    set Δ := centerSimp D M'.1 - centerSimp d θ * qSrc y
    have hΔ_rect : Δ ∈ TriRectAmbient D w w u (A + D) 0 := by
      intro e b s0 hnot
      dsimp only [Δ]; unfold coeffAt2
      rw [MvPolynomial.coeff_sub, Polynomial.coeff_sub, MvPolynomial.coeff_sub]
      change coeffAt2 (centerSimp D M'.1) e b s0 - coeffAt2 (centerSimp d θ * qSrc y) e b s0 = 0
      rw [hclear_mem D w u A M'.1 M'.2 e b s0 hnot, hprod_rect y e b s0 hnot, sub_zero]
    have hΔ_fr := hfwd_rect Δ hΔ_rect
    have hdvd_Δ : (MvPolynomial.C (Polynomial.X ^ L_cap : Polynomial SeedPoly) : Source2) ∣ fwdSource0 Δ := by
      rw [source_eq_sum_z0Slice hΔ_fr.1 hΔ_fr.2]
      refine Finset.dvd_sum fun j _ => ?_
      have hj0 : localTrunc L L_cap (z0Slice j.1 (fwdSource0 Δ)) = 0 := by
        dsimp only [Δ]; rw [map_sub, map_sub, map_sub, map_mul, sub_eq_zero]
        exact (congrFun hy j).symm
      obtain ⟨U, hU⟩ := (localTrunc_eq_zero_iff L_cap _).mp hj0
      refine ⟨MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ j.1)) * localJetToSource U, ?_⟩
      rw [hU, map_mul, show localJetToSource (MvPolynomial.C (Polynomial.X ^ L_cap)) = MvPolynomial.C (Polynomial.X ^ L_cap) from by
        simp [localJetToSource]]; ring
    -- Evaluate at `(z, S)`: first verify `evalSeedAt z lin ≠ 0` and `(X - C α) ∣ liftPoly S - C (evalSeedAt z numZ / evalSeedAt z lin)`!
    have hlin_z_ne : evalSeedAt z lin ≠ 0 := by
      have hcop := (hres 0).1
      obtain ⟨u0, v0, huv⟩ := hcop
      have hev := congrArg (Polynomial.eval α) huv
      have hB0 : (Dpole.block 0).eval α = 0 := Polynomial.dvd_iff_isRoot.mp hroot
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hB0, mul_zero, add_zero] at hev
      have heq : evalSeedAt z lin = (residueAt Dpole 0 (seedPair z 0)).eval α := by
        simp [evalSeedAt, lin, residueAt, b_c, c_c, seedPair]; ring
      rw [heq]; intro h0; simp [h0] at hev
    set val_z : L := evalSeedAt z numZ / evalSeedAt z lin
    have hS_congr : Polynomial.X - Polynomial.C α ∣ liftPoly S - Polynomial.C val_z := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
      have h0 := Polynomial.dvd_iff_isRoot.mp (hroot.trans (hres 0).2)
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h0
      have hlin_ev : (residueAt Dpole 0 (seedPair z 0)).eval α = evalSeedAt z lin := by
        simp [evalSeedAt, lin, residueAt, b_c, c_c, seedPair]; ring
      have hnum_ev : seedPair z 0 * (Dpole.offset 0).eval α = -evalSeedAt z numZ := by
        simp [evalSeedAt, numZ, a_c, seedPair]; ring
      rw [hlin_ev, hnum_ev] at h0
      have hmul : evalSeedAt z lin * (liftPoly S).eval α = evalSeedAt z numZ := by linear_combination h0
      dsimp only [val_z]; rw [eq_div_iff hlin_z_ne, mul_comm]; exact hmul
    obtain ⟨Q_S, hQ_S⟩ := hS_congr
    have hS_eq : liftPoly S = (Polynomial.X - Polynomial.C α) * Q_S + Polynomial.C val_z := by
      rw [← hQ_S, sub_add_cancel]
    -- Apply ring hom `evZ : Source2 →+* Polynomial L` sending `z₀ ↦ z, X ↦ X - α, (Y, Z, E) ↦ (Q_S, Q_S', hasse2 Q_S)`!
    let evZ : Source2 →+* Polynomial L :=
      MvPolynomial.eval₂Hom
        (Polynomial.eval₂RingHom (Polynomial.C.comp (evalSeedAt z)) (Polynomial.X - Polynomial.C α))
        ![Q_S, Q_S.derivative, hasse2 Q_S]
    have hevZ_clear (deg : ℕ) (P : Source2) (hdeg : ∀ m ∈ P.support, grade2 m ≤ deg) :
        evZ (fwdSource0 (centerSimp deg P)) = Polynomial.C (evalSeedAt z lin ^ deg) * evalAt2 P z S := by
      have hmul_val : evalSeedAt z lin * val_z = evalSeedAt z numZ := mul_div_cancel₀ _ hlin_z_ne
      have hsum_eq : clearY deg (shiftXα P) =
          ∑ m ∈ P.support,
            MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))) * MvPolynomial.C ((shiftXα P).coeff m) *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2 := by
        refine Finset.sum_subset (fun m hm => by rw [MvPolynomial.mem_support_iff] at hm ⊢; intro h0; apply hm; simp [shiftXα, MvPolynomial.coeff_map, h0])
          (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm]; simp)
      have hev_sum (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → Source2) :
          evalAt2 (∑ x ∈ s, f x) z S = ∑ x ∈ s, evalAt2 (f x) z S := by
        unfold evalAt2; exact map_sum _ _ _
      have hev_mul (U V : Source2) : evalAt2 (U * V) z S = evalAt2 U z S * evalAt2 V z S := by
        unfold evalAt2; exact map_mul _ _ _
      have hev_pow (U : Source2) (n : ℕ) : evalAt2 (U ^ n) z S = evalAt2 U z S ^ n := by
        unfold evalAt2; exact map_pow _ _ _
      dsimp only [centerSimp]; rw [hsum_eq, map_sum, map_sum]
      conv_rhs => rw [P.as_sum, hev_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      have hgm : grade2 m ≤ deg := hdeg m hm
      have hev_X0 : evZ (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ))) =
          Polynomial.C (evalSeedAt z lin) * liftPoly S := by
        simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, evZ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply]
        rw [hS_eq, mul_add, ← Polynomial.C_mul, hmul_val]
      have hev_X1 : evZ (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1)) =
          Polynomial.C (evalSeedAt z lin) * (liftPoly S).derivative := by
        simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.tail_cons, evZ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply]
        rw [hS_eq, Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_mul,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]; ring
      have hev_X2 : evZ (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2)) =
          Polynomial.C (evalSeedAt z lin) * hasse2 (liftPoly S) := by
        simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, evZ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply]
        have h0 : hasse2 (Polynomial.X - Polynomial.C α) = 0 := by
          rw [sub_eq_add_neg, hasse2_add, hasse2_X, ← map_neg, hasse2_C, add_zero]
        rw [hS_eq, hasse2_add, hasse2_C, add_zero, hasse2_mul, h0, zero_mul, add_zero,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
      have hev_C (f : Polynomial SeedPoly) :
          evZ (fwdSource0 (MvPolynomial.C (f.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α))))) =
          f.map (evalSeedAt z) := by
        simp only [fwdSource0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, evZ, MvPolynomial.eval₂Hom_C,
          Polynomial.coe_eval₂RingHom]
        induction f using Polynomial.induction_on' with
        | add p q hp hq => simp only [Polynomial.eval₂_add, Polynomial.map_add, hp, hq]
        | monomial k c =>
          simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_C,
            Polynomial.eval₂_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
            RingHom.comp_apply]
          have hα : evalSeedAt z (MvPolynomial.C α) = α := by simp [evalSeedAt]
          rw [hα]; ring
      have hmul2 (U V : Source2) : evZ (fwdSource0 (U * V)) = evZ (fwdSource0 U) * evZ (fwdSource0 V) := by
        rw [map_mul, map_mul]
      have hpow2 (U : Source2) (n : ℕ) : evZ (fwdSource0 (U ^ n)) = (evZ (fwdSource0 U)) ^ n := by
        rw [map_pow, map_pow]
      rw [hmul2, hmul2, hmul2, hmul2, hpow2, hpow2, hpow2, hev_X0, hev_X1, hev_X2]
      have hcm : (shiftXα P).coeff m = (P.coeff m).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)) := by
        simp [shiftXα, MvPolynomial.coeff_map]
      rw [hcm, hev_C (P.coeff m)]
      have hlin_ev : evZ (fwdSource0 (MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))))) =
          Polynomial.C (evalSeedAt z lin ^ (deg - grade2 m)) := by
        simp [fwdSource0, evZ]
      rw [hlin_ev, mul_pow, mul_pow, mul_pow]
      have hev_rhs : evalAt2 (MvPolynomial.monomial m (P.coeff m)) z S =
          (P.coeff m).map (evalSeedAt z) * liftPoly S ^ m 0 * (liftPoly S).derivative ^ m 1 *
            hasse2 (liftPoly S) ^ m 2 := by
        rw [MvPolynomial.monomial_eq, hev_mul, Finsupp.prod_fintype _ _ (by intro l; simp), Fin.prod_univ_three]
        have hC : evalAt2 (MvPolynomial.C (P.coeff m)) z S = (P.coeff m).map (evalSeedAt z) := by
          simp [evalAt2]
        have hX0 : evalAt2 (MvPolynomial.X 0) z S = liftPoly S := by simp [evalAt2]
        have hX1 : evalAt2 (MvPolynomial.X 1) z S = (liftPoly S).derivative := by simp [evalAt2]
        have hX2 : evalAt2 (MvPolynomial.X 2) z S = hasse2 (liftPoly S) := by simp [evalAt2]
        simp only [hev_mul, hev_pow, hC, hX0, hX1, hX2]; ring
      rw [hev_rhs]
      have hpow_l : Polynomial.C (evalSeedAt z lin ^ (deg - grade2 m)) *
          Polynomial.C (evalSeedAt z lin) ^ m 0 * Polynomial.C (evalSeedAt z lin) ^ m 1 *
          Polynomial.C (evalSeedAt z lin) ^ m 2 = Polynomial.C (evalSeedAt z lin ^ deg) := by
        simp only [← map_pow Polynomial.C, ← map_mul Polynomial.C]
        congr 1; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; unfold grade2 at hgm ⊢; omega
      linear_combination ((P.coeff m).map (evalSeedAt z) * liftPoly S ^ m 0 * (liftPoly S).derivative ^ m 1 *
        hasse2 (liftPoly S) ^ m 2) * hpow_l
    have hdvd_ev := map_dvd evZ hdvd_Δ
    have hev_X : evZ (MvPolynomial.C (Polynomial.X ^ L_cap : Polynomial SeedPoly)) =
        (Polynomial.X - Polynomial.C α) ^ L_cap := by
      simp [evZ]
    have hM'_supp : ∀ m ∈ M'.1.support, grade2 m ≤ D := fun m hm => by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
      by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (M'.2 m b s (fun hc => hnt hc.1.1))
    have hev_Δ : evZ (fwdSource0 Δ) = Polynomial.C (evalSeedAt z lin ^ D) * evalAt2 M'.1 z S := by
      dsimp only [Δ]
      rw [map_sub, map_mul, map_sub, map_mul, hevZ_clear D M'.1 hM'_supp, hevZ_clear d θ hθ_supp, hθ0,
        mul_zero, zero_mul, sub_zero]
    rw [hev_X, hev_Δ] at hdvd_ev
    have hdvd_scaled := dvd_mul_of_dvd_right hdvd_ev (Polynomial.C (evalSeedAt z lin ^ D)⁻¹)
    have hrew : Polynomial.C (evalSeedAt z lin ^ D)⁻¹ * (Polynomial.C (evalSeedAt z lin ^ D) * evalAt2 M'.1 z S) =
        evalAt2 M'.1 z S := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero D hlin_z_ne), map_one, one_mul]
    rwa [hrew] at hdvd_scaled

/-! ### 4. Repeated-Pole (`e ≥ 2`) Local Quotient Codimension Bound -/

/-- `shiftJetAut c` preserves `TriSupport D w w u` (every monomial in the image has smaller or equal
degree, derivative index, and `E`-degree). -/
lemma shiftJetAut_preserves_triSupport {F : Type} [Field F] (c : Polynomial F) {D w u : ℕ}
    {P : LocalJet F} (hP : ∀ m ∈ P.support, TriSupport D w w u m) :
    ∀ m ∈ (shiftJetAut c P).support, TriSupport D w w u m := by
  classical
  have hmul (A B : LocalJet F) (dA tA uA wA dB tB uB wB : ℕ)
      (hA : ∀ m ∈ A.support, m 0 + m 1 + m 2 ≤ dA ∧ m 1 + m 2 ≤ tA ∧ m 2 ≤ uA ∧ m 1 + 2 * m 2 ≤ wA)
      (hB : ∀ m ∈ B.support, m 0 + m 1 + m 2 ≤ dB ∧ m 1 + m 2 ≤ tB ∧ m 2 ≤ uB ∧ m 1 + 2 * m 2 ≤ wB) :
      ∀ m ∈ (A * B).support,
        m 0 + m 1 + m 2 ≤ dA + dB ∧ m 1 + m 2 ≤ tA + tB ∧ m 2 ≤ uA + uB ∧ m 1 + 2 * m 2 ≤ wA + wB := by
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul A B hm)
    have h1 := hA a ha; have h2 := hB b hb; simp only [Finsupp.add_apply]; omega
  have hpow (A : LocalJet F) (dA tA uA wA k : ℕ)
      (hA : ∀ m ∈ A.support, m 0 + m 1 + m 2 ≤ dA ∧ m 1 + m 2 ≤ tA ∧ m 2 ≤ uA ∧ m 1 + 2 * m 2 ≤ wA) :
      ∀ m ∈ (A ^ k).support,
        m 0 + m 1 + m 2 ≤ k * dA ∧ m 1 + m 2 ≤ k * tA ∧ m 2 ≤ k * uA ∧ m 1 + 2 * m 2 ≤ k * wA := by
    induction k with
    | zero =>
      intro m hm; rw [pow_zero] at hm
      have h0 : m = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)])
      subst h0; simp
    | succ k ih =>
      rw [pow_succ]; intro m hm
      have := hmul _ _ _ _ _ _ _ _ _ _ ih hA m hm
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hC (p : Polynomial F) : ∀ m ∈ (MvPolynomial.C p : LocalJet F).support,
      m 0 + m 1 + m 2 ≤ 0 ∧ m 1 + m 2 ≤ 0 ∧ m 2 ≤ 0 ∧ m 1 + 2 * m 2 ≤ 0 := by
    intro m hm
    have h0 : m = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
    subst h0; simp
  have hX (j : Fin 3) : ∀ m ∈ (MvPolynomial.X j : LocalJet F).support,
      m 0 + m 1 + m 2 ≤ 1 ∧ m 1 + m 2 ≤ (if j = 0 then 0 else 1) ∧ m 2 ≤ (if j = 2 then 1 else 0) ∧ m 1 + 2 * m 2 ≤ j.1 := by
    intro m hm
    have h0 : m = Finsupp.single j 1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
    subst h0
    match j with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  have hadd (A B : LocalJet F) (d0 t0 u0 w0 : ℕ)
      (hA : ∀ m ∈ A.support, m 0 + m 1 + m 2 ≤ d0 ∧ m 1 + m 2 ≤ t0 ∧ m 2 ≤ u0 ∧ m 1 + 2 * m 2 ≤ w0)
      (hB : ∀ m ∈ B.support, m 0 + m 1 + m 2 ≤ d0 ∧ m 1 + m 2 ≤ t0 ∧ m 2 ≤ u0 ∧ m 1 + 2 * m 2 ≤ w0) :
      ∀ m ∈ (A + B).support, m 0 + m 1 + m 2 ≤ d0 ∧ m 1 + m 2 ≤ t0 ∧ m 2 ≤ u0 ∧ m 1 + 2 * m 2 ≤ w0 := by
    intro m hm; rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h <;> [exact hA m h; exact hB m h]
  have hx0 : ∀ m ∈ (shiftJetAut c (MvPolynomial.X 0)).support, m 0 + m 1 + m 2 ≤ 1 ∧ m 1 + m 2 ≤ 0 ∧ m 2 ≤ 0 ∧ m 1 + 2 * m 2 ≤ 0 := by
    simp only [shiftJetAut, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    exact hadd _ _ 1 0 0 0 (fun m hm => by have := hX 0 m hm; simp at this; omega) (fun m hm => by have := hC _ m hm; omega)
  have hx1 : ∀ m ∈ (shiftJetAut c (MvPolynomial.X 1)).support, m 0 + m 1 + m 2 ≤ 1 ∧ m 1 + m 2 ≤ 1 ∧ m 2 ≤ 0 ∧ m 1 + 2 * m 2 ≤ 1 := by
    simp only [shiftJetAut, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact hadd _ _ 1 1 0 1 (fun m hm => by have := hX 1 m hm; simp at this; omega) (fun m hm => by have := hC _ m hm; omega)
  have hx2 : ∀ m ∈ (shiftJetAut c (MvPolynomial.X 2)).support, m 0 + m 1 + m 2 ≤ 1 ∧ m 1 + m 2 ≤ 1 ∧ m 2 ≤ 1 ∧ m 1 + 2 * m 2 ≤ 2 := by
    simp only [shiftJetAut, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact hadd _ _ 1 1 1 2 (fun m hm => by have := hX 2 m hm; simp at this; omega) (fun m hm => by have := hC _ m hm; omega)
  intro m hm
  rw [P.as_sum, map_sum] at hm
  obtain ⟨m0, hm0, hm'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have htri := hP m0 hm0
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
    map_mul, map_mul, map_pow, map_pow, map_pow] at hm'
  have hC0 : shiftJetAut c (MvPolynomial.C (P.coeff m0)) = MvPolynomial.C (P.coeff m0) := (shiftJetAut c).commutes _
  rw [hC0] at hm'
  have h01 := hmul _ _ _ _ _ _ _ _ _ _ (hpow _ 1 0 0 0 (m0 0) hx0) (hpow _ 1 1 0 1 (m0 1) hx1)
  have h012 := hmul _ _ _ _ _ _ _ _ _ _ h01 (hpow _ 1 1 1 2 (m0 2) hx2)
  have hbd := hmul _ _ _ _ _ _ _ _ _ _ (hC (P.coeff m0)) h012 m hm'
  unfold TriSupport at htri ⊢; exact ⟨by omega, by omega, by omega, by omega⟩

/-- Lower rank bound for `fwdLocal F e c` modulo `X^P` on `LocalTri F P D2 w2 w2 u2`, yielding
`K_0 = P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2` standard basis monomials whose
images mod `X^P` are `F`-linearly independent. -/
lemma exists_indep_monomials_fwdLocal {F : Type} [Field F] (e P D2 w2 u2 : ℕ) (c : Polynomial F) :
    let S2 := triSupportFinset D2 w2 w2 u2
    let Idx2 := S2 × Fin P
    let K0 := P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2
    ∃ (pick : Fin K0 → Idx2),
      LinearIndependent F (fun k : Fin K0 =>
        localTrunc F P (fwdLocal F e c (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1)))) := by
  classical
  set S2 := triSupportFinset D2 w2 w2 u2
  let Idx2 := S2 × Fin P
  let fromVec (v : S2 → Polynomial F) : LocalJet F := ∑ m : S2, MvPolynomial.monomial m.1 (v m)
  let toVec (Q : LocalJet F) : S2 → Polynomial F := fun m => Q.coeff m.1
  have hpres_mon (m : S2) : ∀ m' ∈ (fwdLocal F e 0 (MvPolynomial.monomial m.1 (1 : Polynomial F))).support, m' ∈ S2 := by
    obtain ⟨R, hR_eq, hR⟩ := fwdLocal_zero_monomial_tri F e m.1
    rw [hR_eq]; intro m' hm'
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
    · have : m' = m.1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp h1 (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
      subst this; exact m.2
    · have h1 := hR m' h2; have hm_tri := mem_triSupportFinset.mp m.2
      rw [mem_triSupportFinset]; unfold TriSupport at hm_tri ⊢; unfold grade2 jetOrder2 at h1; omega
  have hpres (v : S2 → Polynomial F) : ∀ m' ∈ (fwdLocal F e 0 (fromVec v)).support, m' ∈ S2 := by
    intro m' hm'; dsimp only [fromVec] at hm'; rw [map_sum] at hm'
    obtain ⟨m, _, hm1⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
    rw [show MvPolynomial.monomial m.1 (v m) = MvPolynomial.C (v m) * MvPolynomial.monomial m.1 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, show fwdLocal F e 0 (MvPolynomial.C (v m)) = MvPolynomial.C (v m) by simp [fwdLocal]] at hm1
    have hsub : (MvPolynomial.C (v m) * fwdLocal F e 0 (MvPolynomial.monomial m.1 1)).support ⊆
        (fwdLocal F e 0 (MvPolynomial.monomial m.1 1)).support := fun d hd => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd)
    exact hpres_mon m m' (hsub hm1)
  let T : (S2 → Polynomial F) →ₗ[Polynomial F] (S2 → Polynomial F) :=
    { toFun := fun v => toVec (fwdLocal F e 0 (fromVec v))
      map_add' := fun x y => by
        ext m; have h1 : fromVec (x + y) = fromVec x + fromVec y := by simp only [fromVec, Pi.add_apply, map_add, Finset.sum_add_distrib]
        simp [toVec, h1, map_add]
      map_smul' := fun r x => by
        ext m; have h1 : fromVec (r • x) = MvPolynomial.C r * fromVec x := by simp only [fromVec, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul_monomial]
        simp [toVec, h1, map_mul, MvPolynomial.coeff_C_mul] }
  have hsingle (i : S2) : fromVec (Pi.single i 1) = MvPolynomial.monomial i.1 1 := by
    dsimp only [fromVec]; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hdiag (i : S2) : T (Pi.single i 1) i = Polynomial.X ^ (e * grade2 i.1) := by
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, toVec]; rw [hsingle i]
    obtain ⟨R, hR_eq, hR⟩ := fwdLocal_zero_monomial_tri F e i.1
    rw [hR_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl]
    have hR0 : R.coeff i.1 = 0 := by
      by_contra hnz; have := (hR i.1 (MvPolynomial.mem_support_iff.mpr hnz)).2.1; omega
    rw [hR0, add_zero]
  have hlower (i j : S2) (hne : j ≠ i) (hle : jetOrder2 i.1 ≤ jetOrder2 j.1) : T (Pi.single i 1) j = 0 := by
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, toVec]; rw [hsingle i]
    obtain ⟨R, hR_eq, hR⟩ := fwdLocal_zero_monomial_tri F e i.1
    rw [hR_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_neg (fun h => hne (Subtype.ext h.symm)), zero_add]
    by_contra hnz; have := (hR j.1 (MvPolynomial.mem_support_iff.mpr hnz)).2.1; omega
  have hker_bd := ((triangular_poly_map_bounds F (fun m : S2 => jetOrder2 m.1) (fun m : S2 => e * grade2 m.1) T hdiag hlower).2 P).1
  let modP (v : S2 → Polynomial F) : S2 → Fin P → F := fun m a => (v m).coeff a.1
  let TP : (S2 → Fin P → F) →ₗ[F] (S2 → Fin P → F) :=
    { toFun := fun v => modP (T (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (v m a)))
      map_add' := fun x y => by
        ext m a
        have hfun : (fun m => ∑ a : Fin P, Polynomial.monomial a.1 ((x + y) m a)) =
            (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (x m a)) + (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (y m a)) := by
          funext k; simp only [Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
        dsimp only [modP]; rw [hfun, map_add, Pi.add_apply, Polynomial.coeff_add]; rfl
      map_smul' := fun r x => by
        ext m a
        have hfun : (fun m => ∑ a : Fin P, Polynomial.monomial a.1 ((r • x) m a)) =
            Polynomial.C r • (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (x m a)) := by
          funext k; simp [Finset.mul_sum, Polynomial.C_mul_monomial]
        dsimp only [modP]; rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]; rfl }
  -- Define `Mc : (S2 → Fin P → F) →ₗ[F] LocalJet F` sending `v ↦ localTrunc F P (fwdLocal F e c (liftV v))`!
  let liftV : (S2 → Fin P → F) →ₗ[F] LocalJet F :=
    { toFun := fun v => fromVec (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (v m a))
      map_add' := fun x y => by
        dsimp only [fromVec]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Pi.add_apply, ← map_add (MvPolynomial.monomial m.1), ← Finset.sum_add_distrib, map_add (Polynomial.monomial _)]
      map_smul' := fun r x => by
        dsimp only [fromVec]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [RingHom.id_apply]; apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro k
        simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, Polynomial.coeff_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by simp only [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp
        · simp }
  let Mc : (S2 → Fin P → F) →ₗ[F] LocalJet F :=
    (localTrunc F P).comp (((fwdLocal F e c).restrictScalars F).toLinearMap.comp liftV)
  -- Define shift automorphism `Sc : (S2 → Fin P → F) →ₗ[F] (S2 → Fin P → F)` via `shiftJetAut c` mod `X^P`!
  let toCoord (Q : LocalJet F) : S2 → Fin P → F := fun m a => (Q.coeff m.1).coeff a.1
  let Sc (d_poly : Polynomial F) : (S2 → Fin P → F) →ₗ[F] (S2 → Fin P → F) :=
    { toFun := fun v => toCoord (shiftJetAut d_poly (liftV v))
      map_add' := fun x y => by ext m a; simp [toCoord, map_add]
      map_smul' := fun r x => by
        ext m a; dsimp only [toCoord]
        have hsc : shiftJetAut d_poly (r • liftV x) = r • shiftJetAut d_poly (liftV x) :=
          map_smul ((shiftJetAut d_poly).restrictScalars F) r (liftV x)
        rw [map_smul, hsc, MvPolynomial.coeff_smul, Polynomial.coeff_smul]; rfl }
  have hSc_comp (d1 d2 : Polynomial F) (v : S2 → Fin P → F) :
      Sc d1 (Sc d2 v) = Sc (d1 + d2) v := by
    funext m a
    dsimp only [Sc, LinearMap.coe_mk, AddHom.coe_mk, toCoord]
    have hdiff : (MvPolynomial.C (Polynomial.X ^ P) : LocalJet F) ∣
        liftV (toCoord (shiftJetAut d2 (liftV v))) - shiftJetAut d2 (liftV v) := by
      rw [← localTrunc_eq_zero_iff, map_sub, sub_eq_zero]
      apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
      rw [coeff_localTrunc, coeff_localTrunc]
      split_ifs with hb
      · by_cases hd : d ∈ S2
        · dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨d, hd⟩]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨b, hb⟩]
            · simp [toCoord]
            · intro k _ hk; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hk]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ d from fun h => hk (Subtype.ext h)]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · have hnot : d ∉ (shiftJetAut d2 (liftV v)).support := fun hmem => by
            apply hd; rw [mem_triSupportFinset]
            refine shiftJetAut_preserves_triSupport d2 (fun m0 hm0 => ?_) d hmem
            by_contra hnt; apply MvPolynomial.mem_support_iff.mp hm0
            dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]; rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [MvPolynomial.coeff_monomial, if_neg (show k.1 ≠ m0 from fun h => hnt (mem_triSupportFinset.mp (h ▸ k.2)))]
          rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
          dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun k _ => by
            rw [MvPolynomial.coeff_monomial, if_neg (show k.1 ≠ d from fun h => hd (h ▸ k.2)), Polynomial.coeff_zero]
      · rfl
    have hsh_dvd := map_dvd (shiftJetAut d1).toRingHom hdiff
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub] at hsh_dvd
    rw [show shiftJetAut d1 (MvPolynomial.C (Polynomial.X ^ P)) = MvPolynomial.C (Polynomial.X ^ P) from
      (shiftJetAut d1).commutes _] at hsh_dvd
    have h0 := congrArg (fun Q : LocalJet F => (Q.coeff m.1).coeff a.1) ((localTrunc_eq_zero_iff P _).mpr hsh_dvd)
    rw [coeff_localTrunc, if_pos a.2, MvPolynomial.coeff_sub, Polynomial.coeff_sub,
      MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero, sub_eq_zero] at h0
    change ((shiftJetAut d1 (liftV (toCoord (shiftJetAut d2 (liftV v))))).coeff m.1).coeff a.1 = _
    rw [h0, shiftJetAut_comp]
  have hSc_zero (v : S2 → Fin P → F) : Sc 0 v = v := by
    funext m a; dsimp only [Sc, LinearMap.coe_mk, AddHom.coe_mk, toCoord]
    rw [shiftJetAut_zero]
    dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hk]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ m.1 from fun h => hk (Subtype.ext h)]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hSc_bij : Function.Bijective (Sc c) :=
    Function.bijective_iff_has_inverse.mpr ⟨Sc (-c),
      fun v => by rw [hSc_comp, neg_add_cancel, hSc_zero],
      fun v => by rw [hSc_comp, add_neg_cancel, hSc_zero]⟩
  -- `toCoord ∘ Mc = TP ∘ Sc c`, so `finrank (range Mc) ≥ finrank (range (TP ∘ Sc c)) = finrank (range TP) ≥ K0`!
  have hfactor (v : S2 → Fin P → F) : toCoord (Mc v) = TP (Sc c v) := by
    funext m a
    dsimp only [toCoord, Mc, TP, Sc, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      AlgHom.coe_toLinearMap, AlgHom.coe_restrictScalars', modP, T, toVec]
    rw [coeff_localTrunc, if_pos a.2, fwdLocal_eq_comp_shift]
    have hdiff : (MvPolynomial.C (Polynomial.X ^ P) : LocalJet F) ∣
        liftV (toCoord (shiftJetAut c (liftV v))) - shiftJetAut c (liftV v) := by
      rw [← localTrunc_eq_zero_iff, map_sub, sub_eq_zero]
      apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
      rw [coeff_localTrunc, coeff_localTrunc]
      split_ifs with hb
      · by_cases hd : d ∈ S2
        · dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨d, hd⟩]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨b, hb⟩]
            · simp [toCoord]
            · intro k _ hk; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hk]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ d from fun h => hk (Subtype.ext h)]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · have hnot : d ∉ (shiftJetAut c (liftV v)).support := fun hmem => by
            apply hd; rw [mem_triSupportFinset]
            refine shiftJetAut_preserves_triSupport c (fun m0 hm0 => ?_) d hmem
            by_contra hnt; apply MvPolynomial.mem_support_iff.mp hm0
            dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]; rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [MvPolynomial.coeff_monomial, if_neg (show k.1 ≠ m0 from fun h => hnt (mem_triSupportFinset.mp (h ▸ k.2)))]
          rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
          dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun k _ => by
            rw [MvPolynomial.coeff_monomial, if_neg (show k.1 ≠ d from fun h => hd (h ▸ k.2)), Polynomial.coeff_zero]
      · rfl
    have hfd := map_dvd (fwdLocal F e 0).toRingHom hdiff
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub] at hfd
    rw [show fwdLocal F e 0 (MvPolynomial.C (Polynomial.X ^ P)) = MvPolynomial.C (Polynomial.X ^ P) from
      (fwdLocal F e 0).commutes _] at hfd
    have h0 := congrArg (fun Q : LocalJet F => (Q.coeff m.1).coeff a.1) ((localTrunc_eq_zero_iff P _).mpr hfd)
    rw [coeff_localTrunc, if_pos a.2, MvPolynomial.coeff_sub, Polynomial.coeff_sub,
      MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero, sub_eq_zero] at h0
    exact h0.symm
  let toCoordLM : LocalJet F →ₗ[F] (S2 → Fin P → F) :=
    { toFun := toCoord
      map_add' := fun _ _ => by funext m a; simp [toCoord]
      map_smul' := fun _ _ => by funext m a; simp [toCoord, smul_eq_mul] }
  have hker_comp_dim : Module.finrank F (LinearMap.ker (TP.comp (Sc c))) = Module.finrank F (LinearMap.ker TP) := by
    let eK : LinearMap.ker (TP.comp (Sc c)) ≃ₗ[F] LinearMap.ker TP :=
      (LinearEquiv.ofBijective (Sc c) hSc_bij).submoduleMap (LinearMap.ker (TP.comp (Sc c))) |>.trans
        (LinearEquiv.ofEq _ _ (by
          ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.ofBijective_apply]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy; obtain ⟨x, rfl⟩ := hSc_bij.2 y; exact ⟨x, hy, rfl⟩))
    exact LinearEquiv.finrank_eq eK
  have hrk_Mc : P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2 ≤ Module.finrank F (LinearMap.range Mc) := by
    haveI : Module.Finite F (LinearMap.range Mc) := Module.Finite.range Mc
    have hmap_eq : Submodule.map toCoordLM (LinearMap.range Mc) = LinearMap.range (TP.comp (Sc c)) := by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (hfactor v).symm⟩
      · rintro ⟨v, rfl⟩; exact ⟨Mc v, ⟨v, rfl⟩, hfactor v⟩
    have hle_rng : Module.finrank F (LinearMap.range (TP.comp (Sc c))) ≤ Module.finrank F (LinearMap.range Mc) := by
      rw [← hmap_eq]; exact Submodule.finrank_map_le toCoordLM (LinearMap.range Mc)
    have hrk := LinearMap.finrank_range_add_finrank_ker (TP.comp (Sc c))
    have hdom : Module.finrank F (S2 → Fin P → F) = P * triCount D2 w2 w2 u2 := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_coe, smul_eq_mul, mul_one, S2, card_triSupportFinset, mul_comm]
    have hsum_deg : (∑ m : S2, e * grade2 m.1) = e * triDegreeSum D2 w2 w2 u2 := by
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_coe_sort S2 (fun m => grade2 m)]
      exact sum_deg_triSupportFinset D2 w2 w2 u2
    have hker_le : Module.finrank F (LinearMap.ker (TP.comp (Sc c))) ≤ e * triDegreeSum D2 w2 w2 u2 := by
      rw [hker_comp_dim]; exact hker_bd.trans_eq hsum_deg
    omega
  -- `range Mc` is spanned by the standard images `gen idx := Mc (Pi.single idx.1 (Pi.single idx.2 1))`!
  let gen (idx : Idx2) : LocalJet F :=
    localTrunc F P (fwdLocal F e c (MvPolynomial.monomial idx.1.1 (Polynomial.monomial idx.2.1 1)))
  have hgen_eq (idx : Idx2) : Mc (Pi.single idx.1 (Pi.single idx.2 1)) = gen idx := by
    dsimp only [Mc, gen, LinearMap.comp_apply, AlgHom.coe_toLinearMap, AlgHom.coe_restrictScalars']
    congr 2; dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
    rw [Finset.sum_eq_single idx.1]
    · rw [Pi.single_eq_same, Finset.sum_eq_single idx.2]
      · simp
      · intro a _ ha; simp [ha]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro m _ hm; simp [hm]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hspan_gen : LinearMap.range Mc = Submodule.span F (Set.range gen) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hv : v = ∑ idx : Idx2, v idx.1 idx.2 • Pi.single idx.1 (Pi.single idx.2 (1 : F)) := by
        funext m a
        rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [hb]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro m' _ hm'; refine Finset.sum_eq_zero fun b _ => by simp [hm']
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [hv, map_sum]
      refine Submodule.sum_mem _ fun idx _ => ?_
      rw [map_smul, hgen_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩; exact ⟨_, hgen_eq idx⟩
  -- Extract a linearly independent subset `t ⊆ Set.range gen` spanning `range Mc`, hence `|t| = finrank (range Mc) ≥ K0`!
  obtain ⟨t, ht_sub, hts_span, ht_li⟩ := exists_linearIndependent F (Set.range gen)
  have ht_fin : t.Finite := (Set.finite_range gen).subset ht_sub
  let tFin : Finset (LocalJet F) := ht_fin.toFinset
  have hspan_t : Submodule.span F (t : Set (LocalJet F)) = LinearMap.range Mc := by
    rw [hspan_gen, hts_span]
  haveI : Module.Finite F (LinearMap.range Mc) := Module.Finite.range Mc
  have hcard_t : tFin.card = Module.finrank F (LinearMap.range Mc) := by
    haveI : Fintype t := ht_fin.fintype
    let tElem (y : t) : LinearMap.range Mc := ⟨y.1, hspan_t ▸ Submodule.subset_span y.2⟩
    have ht_li_r : LinearIndependent F tElem := ht_li.of_comp (LinearMap.range Mc).subtype
    let bT : Module.Basis t F (LinearMap.range Mc) := Module.Basis.mk ht_li_r ?_
    · have : Module.finrank F (LinearMap.range Mc) = Fintype.card t :=
        Module.finrank_eq_card_basis bT
      have hcard_eq : tFin.card = Fintype.card t := by
        simpa [tFin] using (Set.toFinset_card t).symm
      rw [hcard_eq, ← this]
    · rintro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.span F (t : Set (LocalJet F)) := hspan_t.symm ▸ hx
      have hsub_eq : Submodule.map (LinearMap.range Mc).subtype (Submodule.span F (Set.range tElem)) =
          Submodule.span F (t : Set (LocalJet F)) := by
        rw [Submodule.map_span]; congr 1; ext z
        simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype, tElem]
        constructor
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact y.2
        · intro hz; exact ⟨⟨z, hspan_t ▸ Submodule.subset_span hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      have hmem : (LinearMap.range Mc).subtype ⟨x, hx⟩ ∈ Submodule.map (LinearMap.range Mc).subtype
          (Submodule.span F (Set.range tElem)) := by
        rw [hsub_eq]; exact hx'
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
      have : y = ⟨x, hx⟩ := Subtype.ext hyx
      simpa [this] using hy
  set K0 := P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2
  have hK0_le : K0 ≤ tFin.card := by omega
  let eT : Fin tFin.card ≃ tFin := (Fintype.equivFinOfCardEq (Fintype.card_coe tFin)).symm
  have hpre_t : ∀ k : Fin K0, ∃ idx : Idx2, gen idx = (eT ⟨k.1, by omega⟩).1 := fun k =>
    ht_sub (ht_fin.mem_toFinset.mp (eT ⟨k.1, by omega⟩).2)
  choose pick hpick using hpre_t
  refine ⟨pick, ?_⟩
  have heq_fun : (fun k : Fin K0 => gen (pick k)) = (fun y : t => y.1) ∘ (fun k : Fin K0 => ⟨(eT ⟨k.1, by omega⟩).1, ht_fin.mem_toFinset.mp (eT ⟨k.1, by omega⟩).2⟩) := by
    funext k; exact hpick k
  rw [show (fun k : Fin K0 => localTrunc F P (fwdLocal F e c (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1)))) =
    (fun k : Fin K0 => gen (pick k)) from rfl, heq_fun]
  refine ht_li.comp _ ?_
  intro k1 k2 heq
  dsimp only at heq
  have h1 : eT ⟨k1.1, by omega⟩ = eT ⟨k2.1, by omega⟩ := Subtype.ext (congrArg (fun x : t => x.1) heq)
  have h2 := eT.injective h1
  exact Fin.ext (congrArg (fun x : Fin tFin.card => x.1) h2)

/-- **Repeated-Pole (`e ≥ 2`) Local Quotient Theorem:**
At a root `α` of `Dpole.block 0` with multiplicity `e` (`2 ≤ e < K1.p`, `(X - C α)^e ∣ Dpole.block 0`),
with `ν = localVal α e (singleLift 0 Crt) θ`, `d ≤ D`, `r ≤ w`, `h ≤ u`, `a ≤ A`, `D ≤ A`, `D + w ≤ L_cap`,
there exists an `L`-submodule `K_rep ≤ Source2` such that:
1. For every finite-dimensional `U ≤ TriRectAmbient D w w u A 0`:
   `finrank U - finrank (U ⊓ K_rep) ≤ e * ((A + 1) * (L_cap * yR - yN) + yJ) - (A + 1 - a) * ((e * L_cap - ν) * pR - e * pN)`.
2. Every `M ∈ K_rep ∩ TriRectAmbient D w w u A 0` satisfies `(X - C α)^(e * L_cap) ∣ evalAt2 M z S`
   at every `(z, S)` with `MarkResidues Dpole z S` and `evalAt2 θ z S = 0`. -/
theorem repeated_pole_quotient_codim_le {m e D w u A d r h a L_cap : ℕ}
    (he_lo : 2 ≤ e) (he_hi : e < K1.p)
    (hd : d ≤ D) (hr : r ≤ w) (hh : h ≤ u) (ha : a ≤ A) (hDA : D ≤ A) (hL : D + w ≤ L_cap)
    {Dpole : PoleData m} (Crt : CRTLift Dpole) (α : L)
    (hdvdB : (Polynomial.X - Polynomial.C α) ^ e ∣ Dpole.block 0)
    {θ : Source2} (hθ1 : IsOnePole θ) (hθne : θ ≠ 0)
    (hθ_rect : θ ∈ TriRectAmbient d r r h a 0)
    (hν_le : localVal α e (singleLift 0 Crt) θ ≤ e * d + r) :
    let ν := localVal α e (singleLift 0 Crt) θ
    let yR : ℤ := triCount D w w u
    let yN : ℤ := triDegreeSum D w w u
    let yJ : ℤ := triDegSqSum D w w u
    let pR : ℤ := triCount (D - d) (w - r) (w - r) (u - h)
    let pN : ℤ := triDegreeSum (D - d) (w - r) (w - r) (u - h)
    ∃ K_rep : Submodule L Source2,
      (∀ (U : Submodule L Source2) [Module.Finite L U],
        U ≤ TriRectAmbient D w w u A 0 →
        (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_rep : Submodule L Source2) : ℤ) ≤
          (e : ℤ) * (((A + 1 : ℕ) : ℤ) * ((L_cap : ℤ) * yR - yN) + yJ) -
          ((A + 1 - a : ℕ) : ℤ) * (((e * L_cap - ν : ℕ) : ℤ) * pR - (e : ℤ) * pN)) ∧
      (∀ M ∈ K_rep, M ∈ TriRectAmbient D w w u A 0 →
        ∀ {z : K} {S : Polynomial K},
          MarkResidues Dpole z S → evalAt2 θ z S = 0 →
          (Polynomial.X - Polynomial.C α) ^ (e * L_cap) ∣ evalAt2 M z S) := by
  classical
  dsimp only
  set ν := localVal α e (singleLift 0 Crt) θ
  set D2 := D - d
  set w2 := w - r
  set u2 := u - h
  set A2 := A - a
  set P := e * L_cap - ν
  -- Step 1: Build single-root `PoleData e` `D_α` with `block 0 = (X - C α)^e`, `block 1 = (X - C (α + 1))^e`!
  have hmon0 : ((Polynomial.X - Polynomial.C α) ^ e).Monic := (Polynomial.monic_X_sub_C α).pow e
  have hmon1 : ((Polynomial.X - Polynomial.C (α + 1)) ^ e).Monic := (Polynomial.monic_X_sub_C (α + 1)).pow e
  have hdeg0 : ((Polynomial.X - Polynomial.C α) ^ e).natDegree = e := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hdeg1 : ((Polynomial.X - Polynomial.C (α + 1)) ^ e).natDegree = e := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hcop01 : IsCoprime ((Polynomial.X - Polynomial.C α) ^ e) ((Polynomial.X - Polynomial.C (α + 1)) ^ e) := by
    have hlin : IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - Polynomial.C (α + 1)) := by
      refine (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      intro h0; have : (1 : L) = 0 := by linear_combination -h0
      exact one_ne_zero this
    exact hlin.pow
  have hdet0 : IsCoprime (Dpole.offset 0 * Dpole.constant 0) ((Polynomial.X - Polynomial.C α) ^ e) :=
    (Dpole.determinant 0).of_isCoprime_of_dvd_right hdvdB
  let D_α : PoleData e :=
    ⟨![(Polynomial.X - Polynomial.C α) ^ e, (Polynomial.X - Polynomial.C (α + 1)) ^ e],
     ![Dpole.offset 0, 1],
     ![Dpole.constant 0, 1],
     ![Dpole.slope 0, 0],
     Fin.forall_fin_two.mpr ⟨hmon0, hmon1⟩,
     Fin.forall_fin_two.mpr ⟨hdeg0, hdeg1⟩,
     hcop01,
     Fin.forall_fin_two.mpr ⟨hdet0, by simpa using (isCoprime_one_left : IsCoprime (1 : Polynomial L) _)⟩⟩
  let Crt_α : CRTLift D_α := (P0_10_1.crt_lift D_α).some
  -- Step 2: Prove `(X - C (inc α))^e ∣ singleLift 0 Crt - singleLift 0 Crt_α`!
  have hlift_congr : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ e ∣
      singleLift 0 Crt - singleLift 0 Crt_α := by
    let inc : L →+* SeedField := algebraMap L SeedField
    let z0 : SeedField := algebraMap SeedPoly SeedField (MvPolynomial.X 0)
    let linPoly : Polynomial SeedField :=
      (Dpole.constant 0).map inc + Polynomial.C z0 * (Dpole.slope 0).map inc
    have hc1 := singleLift_zero_congr Crt
    have hc2 := singleLift_zero_congr Crt_α
    have hmap_dvd : (Polynomial.X - Polynomial.C (inc α)) ^ e ∣ (Dpole.block 0).map inc := by
      simpa [inc] using Polynomial.map_dvd inc hdvdB
    have hd1 : (Polynomial.X - Polynomial.C (inc α)) ^ e ∣
        linPoly * singleLift 0 Crt + Polynomial.C z0 * (Dpole.offset 0).map inc := hmap_dvd.trans hc1
    have hd2 : (Polynomial.X - Polynomial.C (inc α)) ^ e ∣
        linPoly * singleLift 0 Crt_α + Polynomial.C z0 * (Dpole.offset 0).map inc := by
      simpa [D_α, inc, linPoly, z0] using hc2
    have hsub : (Polynomial.X - Polynomial.C (inc α)) ^ e ∣ linPoly * (singleLift 0 Crt - singleLift 0 Crt_α) := by
      have h := dvd_sub hd1 hd2
      have heq : linPoly * (singleLift 0 Crt - singleLift 0 Crt_α) =
          (linPoly * singleLift 0 Crt + Polynomial.C z0 * (Dpole.offset 0).map inc) -
          (linPoly * singleLift 0 Crt_α + Polynomial.C z0 * (Dpole.offset 0).map inc) := by ring
      rwa [heq]
    have hcop_lin : IsCoprime ((Polynomial.X - Polynomial.C (inc α)) ^ e) linPoly := by
      have hlin1 : IsCoprime (Polynomial.X - Polynomial.C (inc α)) linPoly := by
        refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have hbc_ne : (Dpole.constant 0).eval α ≠ 0 := by
          obtain ⟨u0, v0, huv⟩ := hdet0
          have hev := congrArg (Polynomial.eval α) huv
          have hpow0 : ((Polynomial.X - Polynomial.C α) ^ e).eval α = 0 := by
            rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega)]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hpow0, mul_zero, add_zero] at hev
          intro h0; simp [h0] at hev
        intro hev0
        simp only [linPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply] at hev0
        have heq_poly : MvPolynomial.C ((Dpole.constant 0).eval α) +
            MvPolynomial.X 0 * MvPolynomial.C ((Dpole.slope 0).eval α) = (0 : SeedPoly) :=
          IsFractionRing.injective SeedPoly SeedField (by
            simp only [map_add, map_mul, map_zero, ← IsScalarTower.algebraMap_apply L SeedPoly SeedField]
            exact hev0)
        have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : L))) heq_poly
        simp at h0; exact hbc_ne h0
      exact hlin1.pow_left
    exact hcop_lin.dvd_of_dvd_mul_left hsub
  have hν_eq : localVal α e (singleLift 0 Crt_α) θ = ν :=
    (localVal_eq_of_lift_congr α e (singleLift 0 Crt) (singleLift 0 Crt_α) hlift_congr θ).symm
  -- Step 3: Upper bound on `Q_rep := C_Sl ⧸ KerC` (diamond-free quotient of `Slice` by `KerSlice`) via `Plucker25P.singleSlice_pole_codim_le_of_simple` + `simple_g0_kernel_finrank_ge`!
  let Slice := SingleSeedSlice L 0 A (e * L_cap) D w w u
  let PoleSp := singleBlockPoleSpace Crt_α 0 L_cap 0
  let KerSlice : Submodule L Slice := Submodule.comap Slice.subtype PoleSp
  haveI : Module.Finite L Slice := Koala7000.Plucker.finite_singleSeedSlice L 0 A (e * L_cap) D w w u
  haveI : Module.Finite L KerSlice := finite_submodule_singleSeedSlice A (e * L_cap) D w u KerSlice
  obtain ⟨nSl, vSl, hvSl⟩ := Module.Finite.exists_fin (R := L) (M := Slice)
  let φSl : (Fin nSl → L) →ₗ[L] Slice := Fintype.linearCombination L vSl
  have hφSl : Function.Surjective φSl := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hvSl]
  obtain ⟨C_Sl, hCSl⟩ := Submodule.exists_isCompl (LinearMap.ker φSl)
  have hφSl_bij : Function.Bijective (φSl.domRestrict C_Sl) := by
    constructor
    · intro x y hxy
      have hsub : x.1 - y.1 ∈ LinearMap.ker φSl := by
        rw [LinearMap.mem_ker, show x.1 - y.1 = x.1 + (-1 : L) • y.1 by ext i; simp; ring,
          map_add, map_smul, show φSl x.1 = φSl y.1 from hxy,
          show φSl y.1 + (-1 : L) • φSl y.1 = (1 + (-1 : L)) • φSl y.1 by rw [add_smul, one_smul],
          add_neg_cancel, zero_smul]
      have hbot : x.1 - y.1 ∈ (LinearMap.ker φSl ⊓ C_Sl : Submodule L (Fin nSl → L)) := ⟨hsub, C_Sl.sub_mem x.2 y.2⟩
      rw [hCSl.inf_eq_bot] at hbot
      exact Subtype.ext (sub_eq_zero.mp hbot)
    · intro u
      obtain ⟨x, rfl⟩ := hφSl u
      have hx : x ∈ (LinearMap.ker φSl ⊔ C_Sl : Submodule L (Fin nSl → L)) := by rw [hCSl.sup_eq_top]; trivial
      obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨c, hc⟩, ?_⟩
      change φSl c = φSl (k + c)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  let eSl : C_Sl ≃ₗ[L] Slice := LinearEquiv.ofBijective (φSl.domRestrict C_Sl) hφSl_bij
  let KerC : Submodule L C_Sl := Submodule.comap eSl.toLinearMap KerSlice
  let Q_rep := C_Sl ⧸ KerC
  let mkQ_Sl : Slice →ₗ[L] Q_rep := KerC.mkQ.comp eSl.symm.toLinearMap
  have hmkQ_zero (x : Slice) : mkQ_Sl x = 0 ↔ x ∈ KerSlice := by
    change KerC.mkQ (eSl.symm x) = 0 ↔ x ∈ KerSlice
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    simp
  haveI : Module.Finite L Q_rep := Module.Finite.of_surjective KerC.mkQ (Submodule.mkQ_surjective _)
  have hQ_rep_dim : (Module.finrank L Q_rep : ℤ) ≤
      (e : ℤ) * (((A + 1 : ℕ) : ℤ) * ((L_cap : ℤ) * (triCount D w w u : ℤ) - (triDegreeSum D w w u : ℤ)) +
        (triDegSqSum D w w u : ℤ)) := by
    have hpl := singleSlice_pole_codim_le_of_simple (by omega : 0 < e) he_hi D_α Crt_α 0 A L_cap D w w u 0
      ((A + 1) * triDegreeSum D w w u - triDegSqSum D w w u)
      (fun a0 b0 c0 hb0 => simple_g0_kernel_finrank_ge K1_14_1_7.GenericField 0 A L_cap D w u hL hDA a0 b0 c0 hb0)
    have hker_eq : Module.finrank L KerSlice = Module.finrank L (Slice ⊓ PoleSp : Submodule L Source2) := by
      let eK : KerSlice ≃ₗ[L] (Slice ⊓ PoleSp : Submodule L Source2) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eK
    have hkerC_eq : Module.finrank L KerC = Module.finrank L KerSlice := by
      let eKC : KerC ≃ₗ[L] KerSlice :=
        { toFun := fun x => ⟨eSl x.1, x.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add eSl _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul eSl _ _)
          invFun := fun y => ⟨eSl.symm y.1, by simp [KerC, Submodule.mem_comap]⟩
          left_inv := fun x => Subtype.ext (eSl.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eSl.apply_symm_apply y.1) }
      exact LinearEquiv.finrank_eq eKC
    have hq_add : Module.finrank L Q_rep + Module.finrank L KerSlice = Module.finrank L Slice := by
      have h0 := Submodule.finrank_quotient_add_finrank KerC
      rw [hkerC_eq, LinearEquiv.finrank_eq eSl] at h0
      exact h0
    have hge_J : triDegSqSum D w w u ≤ (A + 1) * triDegreeSum D w w u := by
      unfold triDegSqSum triDegreeSum; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      have : q * q * triLayerCount q w w u = q * (q * triLayerCount q w w u) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    have hge_N : triDegreeSum D w w u ≤ L_cap * triCount D w w u := by
      unfold triDegreeSum triCount; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      exact Nat.mul_le_mul_right _ (by omega)
    have hge_sub : (A + 1) * triDegreeSum D w w u - triDegSqSum D w w u ≤ (A + 1) * L_cap * triCount D w w u := by
      have : (A + 1) * triDegreeSum D w w u ≤ (A + 1) * (L_cap * triCount D w w u) := Nat.mul_le_mul_left _ hge_N
      have : (A + 1) * L_cap * triCount D w w u = (A + 1) * (L_cap * triCount D w w u) := by ring
      omega
    have hrew_nat : (A + 1) * L_cap * triCount D w w u - ((A + 1) * triDegreeSum D w w u - triDegSqSum D w w u) =
        (A + 1) * (L_cap * triCount D w w u - triDegreeSum D w w u) + triDegSqSum D w w u := by
      zify [hge_J, hge_N, hge_sub]; ring
    rw [hrew_nat] at hpl
    change Module.finrank L Slice ≤
      e * ((A + 1) * (L_cap * triCount D w w u - triDegreeSum D w w u) + triDegSqSum D w w u) +
        Module.finrank L (Slice ⊓ PoleSp : Submodule L Source2) at hpl
    rw [← hker_eq] at hpl
    have hle : Module.finrank L Q_rep ≤ e * ((A + 1) * (L_cap * triCount D w w u - triDegreeSum D w w u) + triDegSqSum D w w u) := by
      omega
    zify [hge_N] at hle
    exact hle
  -- Step 4: Global reduction map `redMod : TriRectAmbient D w w u A 0 →ₗ[L] Slice` reducing `X` mod `(X - C α)^(e * L_cap)`!
  let modPoly : Polynomial SeedPoly := ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)).map MvPolynomial.C
  have hmod_monic : modPoly.Monic := ((Polynomial.monic_X_sub_C α).pow (e * L_cap)).map MvPolynomial.C
  have hmod_deg : modPoly.natDegree = e * L_cap := by
    rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 2) L), Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one]
  let redRaw (P0 : Source2) : Source2 := ∑ m ∈ P0.support, MvPolynomial.monomial m (P0.coeff m %ₘ modPoly)
  have hred_coeff (P0 : Source2) (m : Fin 3 →₀ ℕ) : (redRaw P0).coeff m = P0.coeff m %ₘ modPoly := by
    dsimp only [redRaw]; rw [MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P0.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hd; simp [MvPolynomial.coeff_monomial, hd]
      · intro h'; exact (h' hm).elim
    · rw [Finset.sum_eq_zero (fun d hd => by simp [MvPolynomial.coeff_monomial, show d ≠ m from fun h => hm (h ▸ hd)]),
        MvPolynomial.notMem_support_iff.mp hm, Polynomial.zero_modByMonic]
  have hred_mem_Slice (P0 : Source2) (hP0 : P0 ∈ TriRectAmbient D w w u A 0) : redRaw P0 ∈ Slice := by
    intro m aX s0 hnz
    change (((redRaw P0).coeff m).coeff aX).coeff s0 ≠ 0 at hnz
    rw [hred_coeff] at hnz
    have hm_tri : TriSupport D w w u m := by
      by_contra hnt
      have h0 : P0.coeff m = 0 := by
        apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s'
        exact hP0 m b s' (fun hc => hnt hc.1)
      rw [h0, Polynomial.zero_modByMonic, Polynomial.coeff_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hnz
      exact hnz rfl
    have haX_lt : aX < e * L_cap := by
      by_contra hge
      have hne_rem : P0.coeff m %ₘ modPoly ≠ 0 := fun h0 => hnz (by rw [h0, Polynomial.coeff_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply])
      have hlt_deg := Polynomial.degree_modByMonic_lt (P0.coeff m) hmod_monic
      have hnat_lt : (P0.coeff m %ₘ modPoly).natDegree < e * L_cap := by
        rw [← hmod_deg]
        exact (Polynomial.natDegree_lt_natDegree_iff hne_rem).mpr (by
          simpa [Polynomial.degree_eq_natDegree hmod_monic.ne_zero] using hlt_deg)
      exact hnz (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), MvPolynomial.coeff_zero, Finsupp.zero_apply])
    -- `modPoly` has constant-in-`z` coefficients (`MvPolynomial.C`), so `%ₘ modPoly` preserves `RectParam A 0`!
    have hs0_rect : RectParam A 0 s0 := by
      by_contra hnt
      let coeffPoly (f : Polynomial SeedPoly) : Polynomial L :=
        ∑ k ∈ f.support, Polynomial.monomial k ((f.coeff k).coeff s0)
      have hcp_coeff (f : Polynomial SeedPoly) (k : ℕ) : (coeffPoly f).coeff k = (f.coeff k).coeff s0 := by
        dsimp only [coeffPoly]; rw [Polynomial.finsetSum_coeff]
        by_cases hk : k ∈ f.support
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk; simp [Polynomial.coeff_monomial, hbk]
          · intro h'; exact (h' hk).elim
        · rw [Finset.sum_eq_zero (fun b hb => by simp [Polynomial.coeff_monomial, show b ≠ k from fun h => hk (h ▸ hb)]),
            Polynomial.notMem_support_iff.mp hk, MvPolynomial.coeff_zero, Finsupp.zero_apply]
      have hmod_comm (f : Polynomial SeedPoly) :
          coeffPoly (f %ₘ modPoly) =
            coeffPoly f %ₘ ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)) := by
        have hdm := Polynomial.modByMonic_add_div f modPoly
        let g : Polynomial L := coeffPoly (f /ₘ modPoly)
        let r : Polynomial L := coeffPoly (f %ₘ modPoly)
        have hmul_comm (H : Polynomial L) (q : Polynomial SeedPoly) :
            coeffPoly (H.map MvPolynomial.C * q) = H * coeffPoly q := by
          apply Polynomial.ext; intro k
          rw [hcp_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
          rw [Polynomial.coeff_map, MvPolynomial.coeff_C_mul, hcp_coeff]
        have hlin_add (p q : Polynomial SeedPoly) :
            coeffPoly (p + q) = coeffPoly p + coeffPoly q := by
          apply Polynomial.ext; intro k; rw [hcp_coeff, Polynomial.coeff_add, MvPolynomial.coeff_add,
            Polynomial.coeff_add, hcp_coeff, hcp_coeff]
        have hsum : r + (Polynomial.X - Polynomial.C α) ^ (e * L_cap) * g = coeffPoly f := by
          dsimp only [r, g]; rw [← hmul_comm, ← hlin_add, hdm]
        have hr_deg : r.degree < ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)).degree := by
          by_cases hr0 : r = 0
          · rw [hr0, Polynomial.degree_zero,
              Polynomial.degree_eq_natDegree ((Polynomial.monic_X_sub_C α).pow (e * L_cap)).ne_zero]
            exact WithBot.bot_lt_coe _
          · have hnat_r : r.natDegree ≤ (f %ₘ modPoly).natDegree := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
              rw [hcp_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, MvPolynomial.coeff_zero, Finsupp.zero_apply]
            have hne_f : f %ₘ modPoly ≠ 0 := fun h0 => hr0 (by
              dsimp only [r]; apply Polynomial.ext; intro k
              rw [hcp_coeff, h0, Polynomial.coeff_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero])
            have hlt_f : (f %ₘ modPoly).natDegree < e * L_cap := by
              have hlt := Polynomial.degree_modByMonic_lt f hmod_monic
              rw [← hmod_deg]
              exact (Polynomial.natDegree_lt_natDegree_iff hne_f).mpr (by
                simpa [Polynomial.degree_eq_natDegree hmod_monic.ne_zero] using hlt)
            rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree ((Polynomial.monic_X_sub_C α).pow (e * L_cap)).ne_zero,
              Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
            exact_mod_cast lt_of_le_of_lt hnat_r hlt_f
        have hmod_eq : coeffPoly f %ₘ ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)) =
            r %ₘ ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)) :=
          Polynomial.modByMonic_eq_of_dvd_sub ((Polynomial.monic_X_sub_C α).pow (e * L_cap))
            ⟨g, by linear_combination hsum.symm⟩
        have hr_self : r %ₘ ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)) = r :=
          (Polynomial.modByMonic_eq_self_iff ((Polynomial.monic_X_sub_C α).pow (e * L_cap))).mpr hr_deg
        exact (hmod_eq.trans hr_self).symm
      have hf0 : coeffPoly (P0.coeff m) = 0 := by
        apply Polynomial.ext; intro b; rw [hcp_coeff, Polynomial.coeff_zero]
        exact hP0 m b s0 (fun hc => hnt hc.2)
      have hc := congrArg (fun p : Polynomial L => p.coeff aX) (hmod_comm (P0.coeff m))
      rw [hcp_coeff, hf0, Polynomial.zero_modByMonic, Polynomial.coeff_zero] at hc
      exact hnz hc
    refine ⟨hm_tri, haX_lt, hs0_rect.1, ?_⟩
    have : otherBlock (0 : Fin 2) = 1 := rfl
    rw [this]; exact Nat.le_zero.mp hs0_rect.2
  have hred_sub_dvd (P0 : Source2) :
      (MvPolynomial.C (modPoly) : Source2) ∣ P0 - redRaw P0 := by
    refine ⟨∑ m ∈ P0.support, MvPolynomial.monomial m (P0.coeff m /ₘ modPoly), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_sub, hred_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P0.support
    · rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
        have hdm := Polynomial.modByMonic_add_div (P0.coeff m) modPoly
        linear_combination hdm.symm
      · intro d _ hd; simp [MvPolynomial.coeff_monomial, hd]
      · intro h'; exact (h' hm).elim
    · rw [Finset.sum_eq_zero (fun d hd => by simp [MvPolynomial.coeff_monomial, show d ≠ m from fun h => hm (h ▸ hd)]),
        mul_zero, MvPolynomial.notMem_support_iff.mp hm, Polynomial.zero_modByMonic, sub_zero]
  let redMap : TriRectAmbient D w w u A 0 →ₗ[L] Slice :=
    { toFun := fun M => ⟨redRaw M.1, hred_mem_Slice M.1 M.2⟩
      map_add' := fun P1 P2 => by
        apply Subtype.ext; apply MvPolynomial.ext; intro m
        change (redRaw (P1.1 + P2.1)).coeff m = (redRaw P1.1 + redRaw P2.1).coeff m
        rw [MvPolynomial.coeff_add, hred_coeff, hred_coeff, hred_coeff,
          MvPolynomial.coeff_add, Polynomial.add_modByMonic]
      map_smul' := fun c P1 => by
        apply Subtype.ext; apply MvPolynomial.ext; intro m
        change (redRaw (c • P1.1)).coeff m = (c • redRaw P1.1).coeff m
        rw [MvPolynomial.coeff_smul, hred_coeff, hred_coeff, MvPolynomial.coeff_smul]
        by_cases hc0 : c = 0
        · subst hc0; simp [Polynomial.zero_modByMonic]
        · have hsm_poly (f : Polynomial SeedPoly) : c • f = Polynomial.C (MvPolynomial.C c) * f := by
            apply Polynomial.ext; intro n; apply MvPolynomial.ext; intro s'
            rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
          rw [hsm_poly, hsm_poly]
          set f := P1.1.coeff m
          have hdiv := Polynomial.modByMonic_add_div f modPoly
          have hdeg_r : (Polynomial.C (MvPolynomial.C c) * (f %ₘ modPoly)).degree < modPoly.degree := by
            rw [Polynomial.degree_C_mul (MvPolynomial.C_ne_zero.mpr hc0)]
            exact Polynomial.degree_modByMonic_lt f hmod_monic
          exact (Polynomial.div_modByMonic_unique (Polynomial.C (MvPolynomial.C c) * (f /ₘ modPoly))
            (Polynomial.C (MvPolynomial.C c) * (f %ₘ modPoly)) hmod_monic ⟨by
              calc Polynomial.C (MvPolynomial.C c) * (f %ₘ modPoly) + modPoly * (Polynomial.C (MvPolynomial.C c) * (f /ₘ modPoly))
                  = Polynomial.C (MvPolynomial.C c) * (f %ₘ modPoly + modPoly * (f /ₘ modPoly)) := by ring
                _ = Polynomial.C (MvPolynomial.C c) * f := by rw [hdiv], hdeg_r⟩).2 }
  -- Step 5: Pick `K0 = P * pR - e * pN` independent uncentered `L`-basis monomials `B_k` via `exists_indep_monomials_fwdLocal`!
  set c_sh : Polynomial SeedField :=
    (singleLift 0 Crt_α).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α))
  set K0 := P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2
  obtain ⟨pick, hpick_li⟩ := exists_indep_monomials_fwdLocal (F := SeedField) e P D2 w2 u2 c_sh
  -- Unshift each basis monomial `e_{m, a}` back by `X ↦ X - α` into `Source2` (`z₀, z₁`-free)!
  let shiftBackX : LocalJet L →+* LocalJet L :=
    MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C α)).toRingHom
  let B_src (k : Fin K0) : Source2 :=
    localJetToSource (shiftBackX (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1)))
  have hB_rect (k : Fin K0) : B_src k ∈ TriRectAmbient D2 w2 w2 u2 0 0 := by
    intro m aX s0 hnot
    change coeffAt2 (localJetToSource _) m aX s0 = 0
    rw [coeffAt2_localJetToSource]
    split_ifs with hs0
    · subst hs0
      have hm_nt : ¬ TriSupport D2 w2 w2 u2 m := fun ht => hnot ⟨ht, by simp [RectParam]⟩
      have hne : m ≠ (pick k).1.1 := fun h => hm_nt (mem_triSupportFinset.mp (h ▸ (pick k).1.2))
      simp [shiftBackX, MvPolynomial.coeff_map, MvPolynomial.coeff_monomial, hne.symm]
    · rfl
  -- Cofactor map `allowMap : (Fin K0 × Fin (A2 + 1) → L) →ₗ[L] Q_rep` sending `(k, u0) ↦ KerSlice.mkQ (redMap (θ * z₀^u0 * B_src k))`!
  have hprod_mem (k : Fin K0) (u0 : Fin (A2 + 1)) :
      θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k ∈ TriRectAmbient D w w u A 0 := by
    intro m aX s0 hnot
    change (((θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k).coeff m).coeff aX).coeff s0 = 0
    rw [mul_assoc, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ⟨e1, e2⟩ he12 => ?_
    rw [Finset.mem_antidiagonal] at he12; rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ⟨b1, b2⟩ _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨s1, s2⟩ hs12 => ?_
    rw [Finset.mem_antidiagonal] at hs12
    by_cases h1 : TriSupport d r r h e1 ∧ RectParam a 0 s1
    · by_cases h2 : TriSupport D2 w2 w2 u2 e2 ∧ RectParam A2 0 s2
      · exfalso; apply hnot; rw [← he12, ← hs12]
        rcases h1 with ⟨⟨h1D, h1t, h1u, h1w⟩, ⟨h1a, h1b⟩⟩
        rcases h2 with ⟨⟨h2D, h2t, h2u, h2w⟩, ⟨h2a, h2b⟩⟩
        refine ⟨⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩⟩
      · have h0 : (((MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k).coeff e2).coeff b2).coeff s2 = 0 := by
          rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
          split_ifs with hle
          · rw [one_mul]; apply hB_rect k e2 b2 (s2 - Finsupp.single 0 u0.1)
            intro ⟨ht, hr0⟩; apply h2; refine ⟨ht, ?_, ?_⟩
            · have h0' := hr0.1; have hle0 := hle 0; simp at h0' hle0; omega
            · have h1' := hr0.2; simp at h1'; exact Nat.le_of_eq h1'
          · rfl
        rw [h0, mul_zero]
    · rw [show (((θ.coeff e1).coeff b1).coeff s1) = 0 from hθ_rect e1 b1 s1 h1, zero_mul]
  let allowElem (idx : Fin K0 × Fin (A2 + 1)) : TriRectAmbient D w w u A 0 :=
    ⟨θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ idx.2.1)) * B_src idx.1, hprod_mem idx.1 idx.2⟩
  let allowMap : (Fin K0 × Fin (A2 + 1) → L) →ₗ[L] Q_rep :=
    { toFun := fun v => mkQ_Sl (redMap (∑ idx : Fin K0 × Fin (A2 + 1), v idx • allowElem idx))
      map_add' := fun v1 v2 => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun c v => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul, RingHom.id_apply] }
  -- Prove `allowMap` is INJECTIVE using `hpick_li` + `t_pow_dvd_of_dvd_mul_of_not_dvd`!
  have hallow_inj : Function.Injective allowMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set Comb : TriRectAmbient D w w u A 0 := ∑ idx : Fin K0 × Fin (A2 + 1), v idx • allowElem idx
    have hmem_ker : redMap Comb ∈ KerSlice := (hmkQ_zero _).mp hv
    have hpole_red : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (redRaw Comb.1) := by
      have h0 := hmem_ker 0 le_rfl
      change (MvPolynomial.C (((D_α.block 0).map (algebraMap L SeedField)) ^ L_cap) : RawSource2) ∣
          forward2Gen (D_α.block 0) (singleLift 0 Crt_α) (sourceHasse2 0 0 (redRaw Comb.1)) at h0
      have hhasse0 : sourceHasse2 0 0 (redRaw Comb.1) = redRaw Comb.1 := by
        apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
        change coeffAt2 (sourceHasse2 0 0 (redRaw Comb.1)) m b s = coeffAt2 (redRaw Comb.1) m b s
        rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
        simp only [Finsupp.single_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]; rfl
      rw [hhasse0] at h0
      simpa [D_α, Polynomial.map_pow, pow_mul] using h0
    -- Since `modPoly ∣ Comb.1 - redRaw Comb.1`, `forward2Gen` also divides `Comb.1` by `(X - C α)^(e * L_cap)`!
    have hpole_Comb : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) Comb.1 := by
      have hdvd_diff : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
          forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (Comb.1 - redRaw Comb.1) := by
        obtain ⟨U, hU⟩ := hred_sub_dvd Comb.1
        rw [hU, map_mul]
        have hC : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.C modPoly) =
            MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C modPoly) = _
          rw [MvPolynomial.eval₂Hom_C]
          dsimp only [modPoly]
          simp [Polynomial.map_map, IsScalarTower.algebraMap_apply L SeedPoly SeedField]
        rw [hC]; exact dvd_mul_right _ _
      have := dvd_add hdvd_diff hpole_red
      rw [← map_add, sub_add_cancel] at this; exact this
    -- Factor out `θ`: `Comb.1 = θ * ∑ k, C(C(p_k)) * B_src k`!
    let pk (k : Fin K0) : SeedPoly := ∑ u0 : Fin (A2 + 1), MvPolynomial.C (v (k, u0)) * MvPolynomial.X 0 ^ u0.1
    have hComb_eq : Comb.1 = θ * ∑ k : Fin K0, MvPolynomial.C (Polynomial.C (pk k)) * B_src k := by
      dsimp only [Comb]; rw [Submodule.coe_sum, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpk_C : (MvPolynomial.C (Polynomial.C (pk k)) : Source2) =
          ∑ u0 : Fin (A2 + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.C (v (k, u0)))) *
            MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) := by
        dsimp only [pk]; rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun u0 _ => by simp [map_mul]
      rw [hpk_C, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u0 _ => ?_
      dsimp only [allowElem]
      have hsm : v (k, u0) • (θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k) =
          MvPolynomial.C (Polynomial.C (MvPolynomial.C (v (k, u0)))) *
            (θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k) := by
        apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, smul_eq_mul]
      rw [SetLike.val_smul, hsm]; ring
    rw [hComb_eq, map_mul] at hpole_Comb
    -- Cancel `(X - C (inc α))^ν` and then `Θ_0`!
    set tSF : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
    have hFne : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) θ ≠ 0 :=
      fun h => hθne (forward2Gen_pow_injective α e _ (h.trans (map_zero _).symm))
    obtain ⟨Θ_0, hΘ_0⟩ := (t_pow_dvd_forward2Gen_iff α e (singleLift 0 Crt_α) θ hFne ν).mpr (by rw [hν_eq])
    have hΘ_0_ndvd : ¬ (MvPolynomial.C tSF : RawSource2) ∣ Θ_0 := by
      rintro ⟨U, hU⟩
      have h1 : (MvPolynomial.C (tSF ^ (ν + 1)) : RawSource2) ∣
          forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) θ :=
        ⟨U, by rw [hΘ_0, hU, pow_succ, map_mul]; ring⟩
      have := (t_pow_dvd_forward2Gen_iff α e (singleLift 0 Crt_α) θ hFne (ν + 1)).mp h1
      omega
    have hdvd_P : (MvPolynomial.C (tSF ^ P) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α)
          (∑ k : Fin K0, MvPolynomial.C (Polynomial.C (pk k)) * B_src k) := by
      rw [hΘ_0, mul_assoc] at hpole_Comb
      obtain ⟨U, hU⟩ := hpole_Comb
      have hν_le_eL : ν ≤ e * L_cap := by
        have h1 : e * d + r ≤ e * (D + w) := by nlinarith
        have h2 : e * (D + w) ≤ e * L_cap := Nat.mul_le_mul_left e hL
        omega
      have hsplit : tSF ^ (e * L_cap) = tSF ^ ν * tSF ^ P := by rw [← pow_add, Nat.add_sub_cancel' hν_le_eL]
      rw [hsplit, map_mul, mul_assoc] at hU
      have hdvd1 : (MvPolynomial.C (tSF ^ P) : RawSource2) ∣
          Θ_0 * forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α)
            (∑ k : Fin K0, MvPolynomial.C (Polynomial.C (pk k)) * B_src k) :=
        ⟨U, mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero ν (Polynomial.X_sub_C_ne_zero _))) hU⟩
      exact t_pow_dvd_of_dvd_mul_of_not_dvd (algebraMap L SeedField α) hΘ_0_ndvd hdvd1
    -- Shift `X ↦ X + α` in `RawSource2 = LocalJet SeedField`: this sends `tSF ↦ X` and `forward2Gen ((X - α)^e) (singleLift 0 Crt_α) (B_src k)` to `fwdLocal SeedField e c_sh (monomial (pick k).1 (monomial (pick k).2 1))`!
    let shFwd : RawSource2 →+* LocalJet SeedField :=
      MvPolynomial.map (Polynomial.aeval (Polynomial.X + Polynomial.C (algebraMap L SeedField α))).toRingHom
    have hsh_B (k : Fin K0) :
        shFwd (forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (B_src k)) =
        fwdLocal SeedField e c_sh (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1)) := by
      have hhom : shFwd.comp ((forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α)).toRingHom.comp
          (localJetToSource.comp shiftBackX)) =
          (fwdLocal SeedField e c_sh).toRingHom.comp (MvPolynomial.map (Polynomial.mapRingHom (algebraMap L SeedField))) := by
        apply MvPolynomial.ringHom_ext
        · intro f
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, shiftBackX,
            localJetToSource, MvPolynomial.map_C]
          have h1 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α)
              (MvPolynomial.C (((Polynomial.mapRingHom (MvPolynomial.C (R := L))) (Polynomial.aeval (Polynomial.X - Polynomial.C α) f)))) =
              MvPolynomial.C ((((Polynomial.aeval (Polynomial.X - Polynomial.C α) f).map MvPolynomial.C).map (algebraMap SeedPoly SeedField))) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
          rw [h1]; clear h1
          simp only [shFwd, MvPolynomial.map_C, fwdLocal, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Polynomial.coe_mapRingHom, RingHom.coe_coe]
          congr 1
          induction f using Polynomial.induction_on' with
          | add p q hp hq =>
            simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe,
              map_add, Polynomial.map_add] at hp hq ⊢
            rw [hp, hq]
          | monomial n c =>
            simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_sub,
              AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe, Polynomial.aeval_C,
              Polynomial.aeval_X, Polynomial.algebraMap_eq, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            rw [show (algebraMap SeedPoly SeedField) (MvPolynomial.C c) = algebraMap L SeedField c from
              (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm,
              show (algebraMap SeedPoly SeedField) (MvPolynomial.C α) = algebraMap L SeedField α from
              (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm]
            ring
        · intro j
          have hsh_poly (g : Polynomial SeedField) :
              Polynomial.aeval (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) g =
              g.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) := rfl
          have hsh_deriv (g : Polynomial SeedField) :
              (g.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α))).derivative =
              g.derivative.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) := by
            induction g using Polynomial.induction_on' with
            | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
            | monomial n c =>
              simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.derivative_mul,
                Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_pow, Polynomial.derivative_add,
                Polynomial.derivative_X, add_zero, mul_one, Polynomial.C_mul, Polynomial.C_eq_natCast]
              cases n with
              | zero => simp
              | succ n => simp; ring
          have hsh_hasse2 (g : Polynomial SeedField) :
              hasse2 (g.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α))) =
              (hasse2 g).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) := by
            induction g using Polynomial.induction_on' with
            | add p q hp hq => simp [Polynomial.eval₂_add, hasse2_add, hp, hq]
            | monomial n c =>
              have hXp : ∀ m : ℕ, hasse2 ((Polynomial.X + Polynomial.C (algebraMap L SeedField α)) ^ m) =
                  (hasse2 (Polynomial.X ^ m)).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) := by
                intro m; induction m with
                | zero =>
                  have h1 : hasse2 (1 : Polynomial SeedField) = 0 := by rw [← map_one Polynomial.C, hasse2_C]
                  simp [h1]
                | succ m ihm =>
                  rw [pow_succ, pow_succ, hasse2_mul, hasse2_mul, hasse2_X,
                    show hasse2 (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) = 0 from by
                      rw [hasse2_add, hasse2_X, hasse2_C, add_zero],
                    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
                    mul_zero, mul_zero, zero_add, zero_add, mul_one, mul_one, Polynomial.eval₂_add,
                    Polynomial.eval₂_mul, ← ihm, ← hsh_deriv (Polynomial.X ^ m), Polynomial.eval₂_X]
                  simp [Polynomial.eval₂_pow, Polynomial.eval₂_X]
              simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
                Polynomial.eval₂_pow, Polynomial.eval₂_X, hasse2_mul, hasse2_C, Polynomial.derivative_C,
                zero_mul, add_zero, hXp]
          have hHsh : (Polynomial.aeval (Polynomial.X + Polynomial.C (algebraMap L SeedField α)))
              (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) = Polynomial.X ^ e := by
            simp
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, shiftBackX,
            localJetToSource, MvPolynomial.map_X]
          match j with
          | 0 =>
            have hf0 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.X 0) =
                MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift 0 Crt_α) := by
              change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
            rw [hf0]; simp [shFwd, fwdLocal, hHsh, c_sh, hsh_poly]
          | 1 =>
            have hf1 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.X 1) =
                MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) * MvPolynomial.X 1 +
                MvPolynomial.C ((((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)).derivative) * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift 0 Crt_α).derivative := by
              change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
            rw [hf1]; simp only [shFwd, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
              AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe, hHsh, fwdLocal,
              MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [hsh_poly, hsh_poly, ← hsh_deriv, ← hsh_deriv, ← hsh_poly, hHsh]
          | 2 =>
            have hf2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.X 2) =
                MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) * MvPolynomial.X 2 +
                MvPolynomial.C ((((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)).derivative) * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField))) * MvPolynomial.X 0 +
                MvPolynomial.C (hasse2 (singleLift 0 Crt_α)) := by
              change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
            rw [hf2]; simp only [shFwd, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
              AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe, hHsh, fwdLocal,
              MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            rw [hsh_poly, hsh_poly, hsh_poly, ← hsh_deriv, ← hsh_hasse2, ← hsh_hasse2, ← hsh_poly, hHsh]
      have h := RingHom.congr_fun hhom (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1))
      simpa [B_src] using h
    have hsh_dvd := map_dvd shFwd hdvd_P
    have hsh_tP : shFwd (MvPolynomial.C (tSF ^ P)) = MvPolynomial.C (Polynomial.X ^ P) := by
      simp [shFwd, tSF]
    rw [hsh_tP, map_sum, map_sum] at hsh_dvd
    have hlin_rel : ∑ k : Fin K0, (algebraMap SeedPoly SeedField (pk k)) •
        localTrunc SeedField P (fwdLocal SeedField e c_sh (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1))) = 0 := by
      simp_rw [← map_smul (localTrunc SeedField P)]
      rw [← map_sum (localTrunc SeedField P), localTrunc_eq_zero_iff]
      convert hsh_dvd using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, hsh_B k]
      have hC : shFwd (forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.C (Polynomial.C (pk k)))) =
          MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField (pk k))) := by
        have h1 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.C (Polynomial.C (pk k))) =
            MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField (pk k))) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _; rw [MvPolynomial.eval₂Hom_C]; simp
        rw [h1]; simp [shFwd]
      rw [hC]
      apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
      rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, smul_eq_mul]
    have hpk_zero : ∀ k : Fin K0, algebraMap SeedPoly SeedField (pk k) = 0 := by
      intro k
      have hfs : Finsupp.linearCombination SeedField
          (fun j : Fin K0 => localTrunc SeedField P (fwdLocal SeedField e c_sh
            (MvPolynomial.monomial (pick j).1.1 (Polynomial.monomial (pick j).2.1 1))))
          (Finsupp.equivFunOnFinite.symm fun j => algebraMap SeedPoly SeedField (pk j)) = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        exact hlin_rel
      have h0 : Finsupp.equivFunOnFinite.symm (fun j => algebraMap SeedPoly SeedField (pk j)) = 0 :=
        linearIndependent_iff.mp hpick_li _ hfs
      simpa [Finsupp.equivFunOnFinite_symm_apply_apply] using congrArg (fun f : Fin K0 →₀ SeedField => f k) h0
    funext ⟨k, u0⟩
    have hpk0 : pk k = 0 := IsFractionRing.injective SeedPoly SeedField ((hpk_zero k).trans (map_zero _).symm)
    have hc := congrArg (fun p : SeedPoly => p.coeff (Finsupp.single 0 u0.1)) hpk0
    rw [MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
    dsimp only [pk] at hc
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u0] at hc
    · simpa [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial] using hc
    · intro u' _ hu'
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
      intro h; apply hu'; apply Fin.ext
      have := congrArg (fun f : Exponent => f 0) h; simpa using this
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  -- Step 6: Define `K_rep ≤ Source2` as preimage of `Allowed := range allowMap` under `mkQ_Sl ∘ redMap`!
  let Allowed : Submodule L Q_rep := LinearMap.range allowMap
  let qRed : TriRectAmbient D w w u A 0 →ₗ[L] Q_rep := mkQ_Sl.comp redMap
  let K_sub : Submodule L (TriRectAmbient D w w u A 0) := Submodule.comap qRed Allowed
  let K_rep : Submodule L Source2 := Submodule.map (TriRectAmbient D w w u A 0).subtype K_sub
  haveI : Module.Finite L Allowed := Module.Finite.range allowMap
  have hdim_Allowed : Module.finrank L Allowed = (A2 + 1) * K0 := by
    rw [LinearMap.finrank_range_of_inj hallow_inj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  refine ⟨K_rep, ?_, ?_⟩
  · -- Codimension bound:
    intro U hU_fin hU_le
    let inclU : U →ₗ[L] TriRectAmbient D w w u A 0 := Submodule.inclusion hU_le
    let fU : U →ₗ[L] Q_rep := qRed.comp inclU
    have hcomap_eq : Submodule.comap fU Allowed = Submodule.comap U.subtype K_rep := by
      ext x
      simp only [Submodule.mem_comap, fU, LinearMap.comp_apply, Submodule.coe_subtype,
        K_rep, K_sub, Submodule.mem_map]
      constructor
      · intro h; exact ⟨inclU x, h, rfl⟩
      · rintro ⟨y, hy, hyx⟩; have : inclU x = y := Subtype.ext hyx.symm; rwa [this]
    have hker_finrank : Module.finrank L (Submodule.comap fU Allowed) = Module.finrank L (U ⊓ K_rep : Submodule L Source2) := by
      rw [hcomap_eq]
      let eK : Submodule.comap U.subtype K_rep ≃ₗ[L] (U ⊓ K_rep : Submodule L Source2) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eK
    have hineq := finrank_le_finrank_comap_add_sub fU Allowed
    rw [hker_finrank, hdim_Allowed] at hineq
    have hK0_ge : e * triDegreeSum D2 w2 w2 u2 ≤ P * triCount D2 w2 w2 u2 := by
      have hP_ge : e * D2 ≤ P := by
        have h1 : e * (D - d) + e * d = e * D := by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
        have h2 : e * (D + w) = e * D + e * w := Nat.mul_add e D w
        have h3 : r ≤ e * w := by nlinarith
        have h4 : e * (D + w) ≤ e * L_cap := Nat.mul_le_mul_left e hL
        have h5 : ν ≤ e * d + r := hν_le
        dsimp only [D2, P]
        omega
      unfold triDegreeSum triCount; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      have h1 : e * (q * triLayerCount q w2 w2 u2) = (e * q) * triLayerCount q w2 w2 u2 := by ring
      rw [h1]; exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left e (by omega)) hP_ge)
    have hcast_K0 : (K0 : ℤ) = (P : ℤ) * (triCount D2 w2 w2 u2 : ℤ) - (e : ℤ) * (triDegreeSum D2 w2 w2 u2 : ℤ) := by
      dsimp only [K0]; zify [hK0_ge]
    have hA2_eq : A2 + 1 = A + 1 - a := by omega
    have hZ : (Module.finrank L U : ℤ) + ((A + 1 - a : ℕ) : ℤ) * (K0 : ℤ) ≤
        (Module.finrank L (U ⊓ K_rep : Submodule L Source2) : ℤ) + (Module.finrank L Q_rep : ℤ) := by
      rw [← hA2_eq]; exact_mod_cast hineq
    rw [hcast_K0] at hZ
    dsimp only [P, D2, w2, u2] at hZ
    linarith [hQ_rep_dim]
  · -- Vanishing: `(X - C α)^(e * L_cap) ∣ evalAt2 M z S`!
    intro M hM_ker hM_rect z S hres hθ0
    obtain ⟨M', hM'ker, rfl⟩ := hM_ker
    obtain ⟨v, hv⟩ := hM'ker
    set Comb : TriRectAmbient D w w u A 0 := ∑ idx : Fin K0 × Fin (A2 + 1), v idx • allowElem idx
    have hsub_val : (M' + (-1 : L) • Comb).1 = M'.1 - Comb.1 := by
      rw [Submodule.coe_add, SetLike.val_smul]
      apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
      simp [MvPolynomial.coeff_smul, Polynomial.coeff_smul, sub_eq_add_neg]
    have hdiff_ker : redMap (M' + (-1 : L) • Comb) ∈ KerSlice := by
      rw [map_add, map_smul]
      exact (hmkQ_zero _).mp (by
        rw [map_add, map_smul]
        change qRed M' + (-1 : L) • allowMap v = 0
        rw [hv, neg_smul, one_smul, add_neg_cancel])
    have hpole_red : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (redRaw (M'.1 - Comb.1)) := by
      have h0 := hdiff_ker 0 le_rfl
      change (MvPolynomial.C (((D_α.block 0).map (algebraMap L SeedField)) ^ L_cap) : RawSource2) ∣
          forward2Gen (D_α.block 0) (singleLift 0 Crt_α) (sourceHasse2 0 0 (redRaw (M' + (-1 : L) • Comb).1)) at h0
      rw [hsub_val] at h0
      have hhasse0 : sourceHasse2 0 0 (redRaw (M'.1 - Comb.1)) = redRaw (M'.1 - Comb.1) := by
        apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
        change coeffAt2 (sourceHasse2 0 0 (redRaw (M'.1 - Comb.1))) m b s = coeffAt2 (redRaw (M'.1 - Comb.1)) m b s
        rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
        simp only [Finsupp.single_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]; rfl
      rw [hhasse0] at h0
      simpa [D_α, Polynomial.map_pow, pow_mul] using h0
    have hpole_diff_α : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (M'.1 - Comb.1) := by
      have hdvd_d : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
          forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) ((M'.1 - Comb.1) - redRaw (M'.1 - Comb.1)) := by
        obtain ⟨U, hU⟩ := hred_sub_dvd (M'.1 - Comb.1)
        rw [hU, map_mul]
        have hC : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.C modPoly) =
            MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C modPoly) = _
          rw [MvPolynomial.eval₂Hom_C]; dsimp only [modPoly]
          simp [Polynomial.map_map, IsScalarTower.algebraMap_apply L SeedPoly SeedField]
        rw [hC]; exact dvd_mul_right _ _
      have := dvd_add hdvd_d hpole_red
      rw [← map_add, sub_add_cancel] at this; exact this
    -- Transfer from `singleLift 0 Crt_α` to `singleLift 0 Crt` using `hlift_congr` + `forward2Gen_shift_lift`!
    obtain ⟨Δ, hΔ⟩ := hlift_congr
    have hlift_eq : singleLift 0 Crt = singleLift 0 Crt_α + ((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L (SeedFrac L)) * Δ := by
      have hmap : ((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L (SeedFrac L)) =
          (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ e := by simp
      rw [hmap, ← hΔ]; ring
    have hpole_diff : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (M'.1 - Comb.1) := by
      rw [forward2Gen_shift_lift _ (singleLift 0 Crt) (singleLift 0 Crt_α) Δ hlift_eq]
      exact (shiftJetAut_dvd_iff Δ _ _).mpr hpole_diff_α
    have hdvd_ev := evalAt2_div_of_local_pole Crt α hdvdB hpole_diff hres
    have hev_sum (s : Finset (Fin K0 × Fin (A2 + 1))) (f : Fin K0 × Fin (A2 + 1) → Source2) :
        evalAt2 (∑ x ∈ s, f x) z S = ∑ x ∈ s, evalAt2 (f x) z S := by
      unfold evalAt2; exact map_sum _ _ _
    have hev_mul (U V : Source2) : evalAt2 (U * V) z S = evalAt2 U z S * evalAt2 V z S := by
      unfold evalAt2; exact map_mul _ _ _
    have hev_sub (U V : Source2) : evalAt2 (U - V) z S = evalAt2 U z S - evalAt2 V z S := by
      unfold evalAt2; exact map_sub _ _ _
    have hComb_zero : evalAt2 Comb.1 z S = 0 := by
      dsimp only [Comb]; rw [Submodule.coe_sum, hev_sum]
      refine Finset.sum_eq_zero fun idx _ => ?_
      dsimp only [allowElem]
      have hsm : v idx • (θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ idx.2.1)) * B_src idx.1) =
          MvPolynomial.C (Polynomial.C (MvPolynomial.C (v idx))) *
            (θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ idx.2.1)) * B_src idx.1) := by
        apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, smul_eq_mul]
      rw [SetLike.val_smul, hsm, hev_mul, hev_mul, hev_mul, hθ0, zero_mul, zero_mul, mul_zero]
    rw [hev_sub, hComb_zero, sub_zero] at hdvd_ev
    exact hdvd_ev

/-! ### 5. Global Assembly (`anchor_25q_of_poleData` and `anchor_25q_7000`) -/

/-- Exact evaluation degree bound for any `P ∈ TriWeightedAmbient D w t u A₀ A₁ k W` (with `W > 0`). -/
private lemma evalAt2_natDegree_le_of_exactWeight {k H : ℕ} {P : Source2}
    (hP1 : IsOnePole P) (hH : ∀ m ∈ (toPoly5 P).support, m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2) ≤ H)
    (hk : 2 ≤ k) (z : K) (S : Polynomial K) (hS : (liftPoly S).natDegree ≤ k) :
    (evalAt2 P z S).natDegree ≤ H := by
  classical
  have hP_amb : P ∈ TriWeightedAmbient ((toPoly5 P).support.sup fun m => m 0 + m 1 + m 2)
      ((toPoly5 P).support.sup fun m => m 1 + 2 * m 2) ((toPoly5 P).support.sup fun m => m 1 + 2 * m 2)
      ((toPoly5 P).support.sup fun m => m 2) ((toPoly5 P).support.sup fun m => m 3) 0 k (H + 1) := by
    intro e aX s hnot; by_contra hnz
    have hs1 := hP1 e aX s hnz
    let m : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, aX]
    have hm : m ∈ (toPoly5 P).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hP1]
      have he : jetMon3 (m 0) (m 1) (m 2) = e := by ext j; fin_cases j <;> simp [m, jetMon3]
      have hs : Finsupp.single (0 : Fin 2) (m 3) = s := by
        ext j; match j with
        | 0 => simp [m]
        | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [he, hs]; exact hnz
    have hwt := hH m hm
    have h12 : e 1 + 2 * e 2 ≤ k * (e 0 + e 1 + e 2) := by nlinarith
    apply hnot
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, by omega⟩, ?_⟩
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm
    · exact le_trans (by omega : e 1 + e 2 ≤ e 1 + 2 * e 2)
        (Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm)
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm
    · unfold grade2 jetOrder2
      have hkm : (e 0 + e 1 + e 2) * k = k * (e 0 + e 1 + e 2) := mul_comm _ _
      change aX + (e 0 + e 1 + e 2) * k < H + 1 + (e 1 + 2 * e 2)
      have hm0 : m 0 = e 0 := by simp [m]
      have hm1 : m 1 = e 1 := by simp [m]
      have hm2 : m 2 = e 2 := by simp [m]
      have hm4 : m 4 = aX := by simp [m]
      rw [hm0, hm1, hm2, hm4] at hwt
      omega
  have hlt := Koala7000.Plucker.evalAt2_natDegree_lt_of_triWeighted hk (Nat.succ_pos H) hP_amb z S hS
  omega

/-- Product of `∏ α ∈ R, (X - C α)^(m α)` divides `f` if each `(X - C α)^(m α) ∣ f`. -/
private lemma prod_X_sub_C_pow_dvd {R : Finset L} {mult : L → ℕ} {f : Polynomial L}
    (hdvd : ∀ α ∈ R, (Polynomial.X - Polynomial.C α) ^ mult α ∣ f) :
    (∏ α ∈ R, (Polynomial.X - Polynomial.C α) ^ mult α) ∣ f := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert α s hα ih =>
    rw [Finset.prod_insert hα]
    have h1 := hdvd α (Finset.mem_insert_self α s)
    have h2 := ih (fun β hβ => hdvd β (Finset.mem_insert_of_mem hβ))
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C α) ^ mult α)
        (∏ β ∈ s, (Polynomial.X - Polynomial.C β) ^ mult β) := by
      refine IsCoprime.prod_right fun β hβ => ?_
      have hne : α ≠ β := fun h => hα (h ▸ hβ)
      have hlin : IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - Polynomial.C β) := by
        refine (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr hne
      exact hlin.pow
    exact hcop.mul_dvd h1 h2

/-- Layer cardinality upper bound: `triLayerCount q w2 w2 u2 ≤ (w2 + 1 - min u2 (w2 / 2)) * (min u2 (w2 / 2) + 1)`. -/
private lemma triLayerCount_le_bound (q w2 u2 : ℕ) :
    triLayerCount q w2 w2 u2 ≤ (w2 + 1 - min u2 (w2 / 2)) * (min u2 (w2 / 2) + 1) := by
  unfold triLayerCount
  set z := min u2 (w2 / 2)
  have hsub : min (min q w2) (min (w2 / 2) u2) ≤ z := by omega
  have h1 : ∑ i ∈ Finset.range (min (min q w2) (min (w2 / 2) u2) + 1), (min (min q w2 - i) (w2 - 2 * i) + 1) ≤
      ∑ i ∈ Finset.range (z + 1), (w2 - 2 * i + 1) := by
    refine le_trans (Finset.sum_le_sum fun i _ => by omega) (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  have h2 : ∑ i ∈ Finset.range (z + 1), (w2 - 2 * i + 1) = (w2 + 1 - z) * (z + 1) := by
    have hsum : (∑ i ∈ Finset.range (z + 1), (w2 - 2 * i + 1)) + ∑ i ∈ Finset.range (z + 1), 2 * i =
        ∑ i ∈ Finset.range (z + 1), (w2 + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum,
      show 2 * ∑ i ∈ Finset.range (z + 1), i = z * (z + 1) by
        rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]] at hsum
    have hmul : (w2 + 1 - z) * (z + 1) + z * (z + 1) = (z + 1) * (w2 + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), mul_comm]
    omega
  exact h1.trans_eq h2

/-- Unified cofactor loss sum bound over `triSupportFinset (D_BIG - d) (W_BIG - r) (W_BIG - r) (U_BIG - h)`. -/
private lemma cofactor_loss_sum_le {d r h m W lamN H : ℕ}
    (hd_le : d ≤ D_BIG) (hr_le : r ≤ W_BIG) (hmLo : mLo ≤ m)
    (hH_le_lam : H ≤ lamN + (d + r) * m) (B : ℤ)
    (hB : (W : ℤ) + (m : ℤ) * L_BIG - H ≤ B) :
    (∑ e ∈ triSupportFinset (D_BIG - d) (W_BIG - r) (W_BIG - r) (U_BIG - h),
      max (0 : ℤ) (((b7000 + m : ℕ) : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - B)) ≤
    cofactorLossDirect (D_BIG - d) (W_BIG - r) (U_BIG - h) d r W lamN := by
  set D2 := D_BIG - d
  set w2 := W_BIG - r
  set u2 := U_BIG - h
  have hpart : triSupportFinset D2 w2 w2 u2 =
      (Finset.range (D2 + 1)).biUnion fun q => (triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_triSupportFinset]
    constructor
    · intro he; exact ⟨grade2 e, by have := he.1; unfold grade2; omega, he, rfl⟩
    · rintro ⟨_, _, he, _⟩; exact he
  rw [hpart, Finset.sum_biUnion]
  · unfold cofactorLossDirect; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_range] at hq
    have hterm_le (e : Fin 3 →₀ ℕ) (he : e ∈ (triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q)) :
        max (0 : ℤ) (((b7000 + m : ℕ) : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - B) ≤
        max (0 : ℤ) (((b7000 + mLo : ℕ) : ℤ) * q + lamN - W + ((d + r : ℤ) - L_BIG) * mLo) := by
      have hq_eq : e 0 + e 1 + e 2 = q := (Finset.mem_filter.mp he).2
      have hq_Z : (e 0 : ℤ) + e 1 + e 2 = q := by exact_mod_cast hq_eq
      rw [hq_Z]; refine max_le_max_left 0 ?_
      have hcoeff_neg : ((q : ℤ) + d + r - L_BIG) ≤ 0 := by
        have hq_le : q ≤ D_BIG - d := by omega
        simp only [L_BIG, D_BIG, W_BIG] at hq_le hd_le hr_le ⊢; omega
      have hm_ineq := mul_le_mul_of_nonpos_left (show (mLo : ℤ) ≤ m by exact_mod_cast hmLo) hcoeff_neg
      have hH_Z : (H : ℤ) ≤ (lamN : ℤ) + ((d : ℤ) + r) * m := by exact_mod_cast hH_le_lam
      have hstep : ((b7000 + m : ℕ) : ℤ) * q - (e 1 + 2 * e 2) - B ≤
          (b7000 : ℤ) * q + lamN - W + ((q : ℤ) + d + r - L_BIG) * m := by
        push_cast; linarith [show (0 : ℤ) ≤ e 1 + 2 * e 2 by positivity]
      calc _ ≤ (b7000 : ℤ) * q + lamN - W + ((q : ℤ) + d + r - L_BIG) * m := hstep
        _ ≤ (b7000 : ℤ) * q + lamN - W + ((q : ℤ) + d + r - L_BIG) * mLo := by linarith
        _ = ((b7000 + mLo : ℕ) : ℤ) * q + lamN - W + ((d + r : ℤ) - L_BIG) * mLo := by push_cast; ring
    refine le_trans (Finset.sum_le_sum hterm_le) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : ((triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q)).card = triLayerCount q w2 w2 u2 := by
      have hbi : (triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q) =
          (Finset.range (min (min q w2) (min (w2 / 2) u2) + 1)).biUnion fun i =>
            (Finset.range (min (min q w2 - i) (w2 - 2 * i) + 1)).image fun e1 =>
              jetMon3 (q - e1 - i) e1 i := by
        ext e; simp only [Finset.mem_filter, mem_triSupportFinset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨htri, hq_eq⟩
          rcases htri with ⟨hD', ht', hu', hw'⟩; unfold grade2 at hq_eq
          refine ⟨e 2, by omega, e 1, by omega, ?_⟩
          ext s'; fin_cases s' <;> simp [jetMon3] <;> omega
        · rintro ⟨i, hi, e1, he1, rfl⟩
          unfold TriSupport grade2
          simp only [jetMon3_zero', jetMon3_one', jetMon3_two']
          exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
      rw [hbi, Finset.card_biUnion]
      · unfold triLayerCount; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun x y h => by simpa [jetMon3_one'] using congrArg (fun g : Fin 3 →₀ ℕ => g 1) h),
          Finset.card_range]
      · intro i1 _ i2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_image] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
        exact hne (Eq.symm (by simpa [jetMon3_two'] using congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq))
    rw [hcard_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast triLayerCount_le_bound q w2 u2) (le_max_left _ _)
  · intro q1 _ q2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Sequential finrank codimension bound for finite intersections of subspaces inside `Amb`. -/
private lemma finrank_sub_iInf_le {ι : Type*} (Amb : Submodule L Source2)
    (hAmb_rect : Amb ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0)
    (hAmb_sub_fin : ∀ U : Submodule L Source2, U ≤ Amb → Module.Finite L U)
    (S : Finset ι) (K_f : ι → Submodule L Source2) (bound : ι → ℤ)
    (hstep : ∀ i ∈ S, ∀ (U : Submodule L Source2) [Module.Finite L U],
      U ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
      (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_f i : Submodule L Source2) : ℤ) ≤ bound i)
    (U : Submodule L Source2) (hU_amb : U ≤ Amb) :
    (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ (⨅ i ∈ S, K_f i) : Submodule L Source2) : ℤ) ≤
      ∑ i ∈ S, bound i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), K_f i) = ⊤ := by simp
    rw [htop, inf_top_eq, sub_self, Finset.sum_empty]
  | insert a0 s ha0 ih =>
    have hstep_s : ∀ i ∈ s, ∀ (V : Submodule L Source2) [Module.Finite L V],
        V ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
        (Module.finrank L V : ℤ) - (Module.finrank L (V ⊓ K_f i : Submodule L Source2) : ℤ) ≤ bound i :=
      fun i hi => hstep i (Finset.mem_insert_of_mem hi)
    set V := U ⊓ (⨅ i ∈ s, K_f i)
    have hV_amb : V ≤ Amb := le_trans inf_le_left hU_amb
    have hV_le : V ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 := le_trans hV_amb hAmb_rect
    have hV_fin : Module.Finite L V := hAmb_sub_fin V hV_amb
    have h1 := ih hstep_s
    have h2 := @hstep a0 (Finset.mem_insert_self a0 s) V hV_fin hV_le
    have heq : U ⊓ (⨅ i ∈ insert a0 s, K_f i) = V ⊓ K_f a0 := by
      dsimp only [V]; rw [Finset.iInf_insert]; ac_rfl
    rw [heq, Finset.sum_insert ha0]
    linarith

set_option maxHeartbeats 8000000 in

/-- **Adaptive 1-Pole Quotient Theorem (`anchor_25q_of_poleData`):**
Given any `PoleData m` (`1641 ≤ m ≤ 3353`), `CRTLift Dpole`, `wordL : I → L`, and primitive
irreducible 1-pole residual prime `θ` of caps `(d, r, h, a, H)` at `k = b7000 + m` with
`d ≤ 24`, `r ≤ 7`, `1 ≤ h ≤ 3`, `1 ≤ a ≤ 3650`, `H ≤ 3,400,000`, produces a nonzero 1-pole
partner `G` coprime to `θ` over `K_X`, in `TriWeightedAmbient (D_BIG + d) (W_BIG + r) (W_BIG + r) (U_BIG + h) (A_BIG + a - 1) 0 (b7000 + m) p7000`,
vanishing on every retained `(z, S)` (with `MarkResidues Dpole z S`, `natDegree (liftPoly S) ≤ b7000 + m`,
matching `wordL` on `≥ T7000` nodes) that satisfies `evalAt2 θ z S = 0`. -/
theorem anchor_25q_of_poleData {m : ℕ} (hmLo : mLo ≤ m) (hmHi : m ≤ mHi)
    (Dpole : PoleData m) (Crt : CRTLift Dpole) (wordL : I → L)
    (hnode : ∀ j : I, (Dpole.block 0).eval (nodeL j) ≠ 0)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hirr : Irreducible (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ)))
    (hd : (exactCaps (b7000 + m) θ).1 ≤ 24)
    (hr : (exactCaps (b7000 + m) θ).2.1 ≤ 7)
    (hh_pos : 1 ≤ (exactCaps (b7000 + m) θ).2.2.1)
    (hh : (exactCaps (b7000 + m) θ).2.2.1 ≤ 3)
    (ha_pos : 1 ≤ (exactCaps (b7000 + m) θ).2.2.2.1)
    (ha : (exactCaps (b7000 + m) θ).2.2.2.1 ≤ aMax)
    (hH : (exactCaps (b7000 + m) θ).2.2.2.2 ≤ hMax)
    (hNX : ((exactCaps (b7000 + m) θ).1 ≤ 5 ∧ (exactCaps (b7000 + m) θ).2.1 ≤ 2)) :
    ∃ G E : Source2,
      IsOnePole G ∧ IsOnePole E ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 E)) ∧
      G ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 ∧
      E ∈ TriRectAmbient 5 2 2 1 3650 0 ∧
      ∀ (z : K) (S : Polynomial K) (hits : Finset I),
        MarkResidues Dpole z S →
        (liftPoly S).natDegree ≤ b7000 + m →
        T7000 ≤ hits.card →
        (∀ j ∈ hits, (liftPoly S).eval (nodeL j) = wordL j) →
        evalAt2 θ z S = 0 →
        evalAt2 G z S = 0 ∨ evalAt2 E z S = 0 := by
  classical
  set k := b7000 + m
  set d := (exactCaps k θ).1
  set r := (exactCaps k θ).2.1
  set h := (exactCaps k θ).2.2.1
  set a := (exactCaps k θ).2.2.2.1
  set H := (exactCaps k θ).2.2.2.2
  have hk2 : 2 ≤ k := by dsimp only [k]; unfold b7000; omega
  have hθne : θ ≠ 0 := hprim.1
  have hP5_ne : toPoly5 θ ≠ 0 := toPoly5_ne_zero hθ1 hθne
  have hP5_nonempty : (toPoly5 θ).support.Nonempty := MvPolynomial.support_nonempty.mpr hP5_ne
  -- Automatic geometric relations `2 * h ≤ r`, `r - h ≤ d`, `b7000 * d - r ≤ H`, and `θ ∈ TriRectAmbient d r r h a 0`:
  have hr_ge_2h : 2 * h ≤ r := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 2)
    have hm2 : m0 2 = h := by simpa [h, exactCaps, Finset.sup'_eq_sup hP5_nonempty] using hmax.symm
    have hle : m0 1 + 2 * m0 2 ≤ r := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm0
    omega
  have hd_ge_rh : r - h ≤ d := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2)
    have hmr : m0 1 + 2 * m0 2 = r := by simpa [r, exactCaps, Finset.sup'_eq_sup hP5_nonempty] using hmax.symm
    have hmd : m0 0 + m0 1 + m0 2 ≤ d := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm0
    have hmh : m0 2 ≤ h := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm0
    omega
  have hH_ge_bd : b7000 * d + m * d ≤ H + r := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2)
    have hmd : m0 0 + m0 1 + m0 2 = d := by simpa [d, exactCaps, Finset.sup'_eq_sup hP5_nonempty] using hmax.symm
    have hmr : m0 1 + 2 * m0 2 ≤ r := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm0
    have hmwt : m0 4 + k * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H :=
      Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4 + k * (u 0 + u 1 + u 2) - (u 1 + 2 * u 2)) hm0
    rw [hmd] at hmwt
    have : k * d = b7000 * d + m * d := by dsimp only [k]; ring
    omega
  have hθ_rect : θ ∈ TriRectAmbient d r r h a 0 := by
    intro e aX s hnot; by_contra hnz
    have hs1 := hθ1 e aX s hnz
    let m0 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, aX]
    have hm0 : m0 ∈ (toPoly5 θ).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθ1]
      have he : jetMon3 (m0 0) (m0 1) (m0 2) = e := by ext j; fin_cases j <;> simp [m0, jetMon3]
      have hs : Finsupp.single (0 : Fin 2) (m0 3) = s := by
        ext j; match j with
        | 0 => simp [m0]
        | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [he, hs]; exact hnz
    have h1 : e 0 + e 1 + e 2 ≤ d := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm0
    have h2 : e 1 + 2 * e 2 ≤ r := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm0
    have h3 : e 2 ≤ h := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm0
    have h4 : s 0 ≤ a := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm0
    exact hnot ⟨⟨h1, by omega, h3, h2⟩, ⟨h4, by omega⟩⟩
  -- `θ_z = sourceHasse2 0 1 θ` properties:
  set θ_z : Source2 := sourceHasse2 0 1 θ
  have ha2_eq : (exactCaps 2 θ).2.2.2.1 = a := rfl
  have ha_lt_p : a < K1.p := by change a < p7000; unfold aMax p7000 at *; omega
  have hθz_ne : θ_z ≠ 0 := thetaZ_ne_zero hθ1 (by rw [ha2_eq]; omega) (by rw [ha2_eq]; exact ha_lt_p)
  have hθz_1p : IsOnePole θ_z := isOnePole_sourceHasse2_zero 1 hθ1
  have hθz_ndvd : ¬ MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
      MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ_z) :=
    thetaZ_not_dvd hθ1 hprim (by rw [ha2_eq]; omega) (by rw [ha2_eq]; exact ha_lt_p)
  have hθz_wt : ∀ m0 ∈ (toPoly5 θ_z).support, m0 4 + k * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H ∧
      m0 0 + m0 1 + m0 2 ≤ d ∧ m0 1 + 2 * m0 2 ≤ r ∧ m0 2 ≤ h ∧ m0 3 ≤ a - 1 := by
    intro m0 hm0
    have hnz : coeffAt2 θ_z (jetMon3 (m0 0) (m0 1) (m0 2)) (m0 4) (Finsupp.single 0 (m0 3)) ≠ 0 := by
      rw [← coeff_toPoly5 hθz_1p]; exact MvPolynomial.mem_support_iff.mp hm0
    rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq] at hnz
    have hnz' := right_ne_zero_of_mul hnz
    rw [← Finsupp.single_add] at hnz'
    let m1 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m0 0, m0 1, m0 2, m0 3 + 1, m0 4]
    have hm1 : m1 ∈ (toPoly5 θ).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθ1]
      have he : jetMon3 (m1 0) (m1 1) (m1 2) = jetMon3 (m0 0) (m0 1) (m0 2) := by ext j; fin_cases j <;> simp [m1, jetMon3]
      rw [he]; exact hnz'
    have h1 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4 + k * (u 0 + u 1 + u 2) - (u 1 + 2 * u 2)) hm1
    have h2 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm1
    have h3 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm1
    have h4 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm1
    have h5 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm1
    have hm0' : m1 0 = m0 0 := by simp [m1]
    have hm1' : m1 1 = m0 1 := by simp [m1]
    have hm2' : m1 2 = m0 2 := by simp [m1]
    have hm3' : m1 3 = m0 3 + 1 := by simp [m1]
    have hm4' : m1 4 = m0 4 := by simp [m1]
    simp only [hm0', hm1', hm2', hm3', hm4'] at h1 h2 h3 h4 h5
    change m0 3 + 1 ≤ a at h5
    exact ⟨h1, h2, h3, h4, by omega⟩
  have hθz_small : θ_z ∈ TriRectAmbient 5 2 2 1 3650 0 := by
    intro e aX s hnot; by_contra hnz
    have hs1 := hθz_1p e aX s hnz
    let m0 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, aX]
    have hm0 : m0 ∈ (toPoly5 θ_z).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθz_1p]
      have he : jetMon3 (m0 0) (m0 1) (m0 2) = e := by ext j; fin_cases j <;> simp [m0, jetMon3]
      have hs : Finsupp.single (0 : Fin 2) (m0 3) = s := by
        ext j; match j with
        | 0 => simp [m0]
        | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [he, hs]; exact hnz
    have hbd := hθz_wt m0 hm0
    have hm0' : m0 0 = e 0 := by simp [m0]
    have hm1' : m0 1 = e 1 := by simp [m0]
    have hm2' : m0 2 = e 2 := by simp [m0]
    have hm3' : m0 3 = s 0 := by simp [m0]
    have hm4' : m0 4 = aX := by simp [m0]
    rw [hm0', hm1', hm2', hm3', hm4'] at hbd
    apply hnot
    have ha3650 : a ≤ 3650 := ha
    obtain ⟨hd14, hr2⟩ := hNX
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hθz_big : θ_z ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 := by
    intro e ax v hnot
    apply hθz_small e ax v
    rintro ⟨⟨hD, ht, hu, hw⟩, ⟨hA, hB⟩⟩
    apply hnot
    exact ⟨⟨hD.trans (by decide), ht.trans (by decide), hu.trans (by decide), hw.trans (by decide)⟩,
      hA.trans (by decide), hB⟩
  -- Factor `Dpole.block 0` over algebraically closed `L` into distinct roots `R0` with multiplicities `e_α`:
  let R0 : Finset L := (Dpole.block 0).roots.toFinset
  let mult (α : L) : ℕ := (Dpole.block 0).roots.count α
  have hblock_prod : Dpole.block 0 = ∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ mult α := by
    have hsp := (IsAlgClosed.splits (Dpole.block 0)).eq_prod_roots_of_monic (Dpole.monic 0)
    rw [hsp]
    exact multiset_prod_toFinset (Dpole.block 0).roots (fun α => Polynomial.X - Polynomial.C α)
  have hsum_mult : ∑ α ∈ R0, mult α = m := by
    have hcard := (IsAlgClosed.splits (Dpole.block 0)).natDegree_eq_card_roots
    rw [Dpole.degree 0] at hcard
    rw [hcard]
    exact Multiset.toFinset_sum_count_eq (Dpole.block 0).roots
  have hmult_pos (α : L) (hα : α ∈ R0) : 0 < mult α :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hα)
  have hdvd_root (α : L) (hα : α ∈ R0) : (Polynomial.X - Polynomial.C α) ^ mult α ∣ Dpole.block 0 := by
    rw [hblock_prod]; exact Finset.dvd_prod_of_mem _ hα
  -- Local valuations `vx j` at ordinary nodes and `ν_α` at marked roots:
  let vx (j : I) : ℕ := localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ
  let να (α : L) : ℕ := localVal α (mult α) (singleLift 0 Crt) θ
  have hvx_le (j : I) : vx j ≤ d + r := by
    have hle := localVal_le (nodeL j) 1 d r (Polynomial.C (algebraMap L SeedField (wordL j))) hθ1 hprim
      (fun m0 hm0 => by
        obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm0)
        obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
        have hc : TriSupport d r r h m0 ∧ RectParam a 0 s0 := by by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs0 (hθ_rect m0 b0 s0 hnt)
        exact ⟨hc.1.1, hc.1.2.2.2⟩)
    simpa [vx] using hle
  have hνα_le (α : L) : να α ≤ mult α * d + r :=
    localVal_le α (mult α) d r (singleLift 0 Crt) hθ1 hprim (fun m0 hm0 => by
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm0)
      obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
      have hc : TriSupport d r r h m0 ∧ RectParam a 0 s0 := by by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs0 (hθ_rect m0 b0 s0 hnt)
      exact ⟨hc.1.1, hc.1.2.2.2⟩)
  -- Helper: if `∑ j ∈ I0, vx j + ∑ α ∈ R0, (να α - (mult α + 2)) > H`, then `evalAt2 θ_z z S = 0`!
  have hθz_kill (z : K) (S : Polynomial K) (I0 : Finset I)
      (hres : MarkResidues Dpole z S) (hS : (liftPoly S).natDegree ≤ k)
      (hhits : ∀ j ∈ I0, (liftPoly S).eval (nodeL j) = wordL j)
      (hgt : H < ∑ j ∈ I0, vx j + ∑ α ∈ R0, (να α - (mult α + 2))) :
      evalAt2 θ_z z S = 0 := by
    have hdeg_le : (evalAt2 θ_z z S).natDegree ≤ H :=
      evalAt2_natDegree_le_of_exactWeight hθz_1p (fun m0 hm0 => (hθz_wt m0 hm0).1) hk2 z S hS
    have hord_dvd : (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j) ∣ evalAt2 θ_z z S := by
      have h1 : ∀ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j ∣ evalAt2 θ_z z S := fun j hj => by
        have hFne : forward2Gen ((Polynomial.X - Polynomial.C (nodeL j)) ^ 1) (Polynomial.C (algebraMap L SeedField (wordL j))) θ_z ≠ 0 :=
          fun h0 => hθz_ne (forward2Gen_pow_injective (nodeL j) 1 _ (h0.trans (map_zero _).symm))
        have hlv := localVal_thetaZ_ord (nodeL j) (wordL j) θ hθz_ne
        have hdvd_f := (t_pow_dvd_forward2Gen_iff (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ_z hFne (vx j)).mpr hlv
        exact evalAt2_div_of_local_ord (nodeL j) (wordL j) hdvd_f (hhits j hj)
      have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
      let S_nd : Finset L := I0.image nodeL
      have hprod_eq : ∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j =
          ∏ x ∈ S_nd, (Polynomial.X - Polynomial.C x) ^ (if hx : ∃ j, nodeL j = x then vx hx.choose else 0) := by
        rw [Finset.prod_image (fun j1 _ j2 _ h => hinj h)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
        rw [dif_pos hex, hinj hex.choose_spec]
      rw [hprod_eq]
      refine prod_X_sub_C_pow_dvd fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
      rw [dif_pos hex, hinj hex.choose_spec]; exact h1 j hj
    have hpole_dvd : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (να α - (mult α + 2))) ∣ evalAt2 θ_z z S := by
      refine prod_X_sub_C_pow_dvd fun α hα => ?_
      have hFne : forward2Gen ((Polynomial.X - Polynomial.C α) ^ mult α) (singleLift 0 Crt) θ_z ≠ 0 :=
        fun h0 => hθz_ne (forward2Gen_pow_injective α (mult α) _ (h0.trans (map_zero _).symm))
      have hlv := localVal_thetaZ_pole α (mult α) (singleLift 0 Crt) θ hθz_ne
      have hdvd_f := (t_pow_dvd_forward2Gen_iff α (mult α) (singleLift 0 Crt) θ_z hFne (να α - (mult α + 2))).mpr hlv
      exact evalAt2_div_of_local_pole Crt α (hdvd_root α hα) hdvd_f hres
    have hcop_op : IsCoprime (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j)
        (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (να α - (mult α + 2))) := by
      refine IsCoprime.prod_left fun j _ => IsCoprime.prod_right fun α hα => ?_
      have hne : nodeL j ≠ α := by
        intro heq; apply hnode j
        rw [heq]; exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hdvd_root α hα) (by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
            zero_pow (by have := hmult_pos α hα; omega)])
      have hlin : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (Polynomial.X - Polynomial.C α) :=
        (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_ne_zero.mpr hne)
      exact hlin.pow
    have hboth := hcop_op.mul_dvd hord_dvd hpole_dvd
    by_contra hne0
    have hle_deg := Polynomial.natDegree_le_of_dvd hboth hne0
    have hmon_ord : (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow _
    have hmon_pole : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (να α - (mult α + 2))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C _).pow _
    have hdeg_prod : ((∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j) *
        (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (να α - (mult α + 2)))).natDegree =
        ∑ j ∈ I0, vx j + ∑ α ∈ R0, (να α - (mult α + 2)) := by
      rw [Polynomial.natDegree_mul hmon_ord.ne_zero hmon_pole.ne_zero,
        Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C _).pow _),
        Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C _).pow _)]
      simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    rw [hdeg_prod] at hle_deg; omega
  -- Define `lamZ := H - ∑ α ∈ R0, (να α - (mult α + 2))`!
  set poleSave : ℕ := ∑ α ∈ R0, (να α - (mult α + 2))
  -- Case 1: `H < poleSave`, OR no subset `I_* : Finset I` of size `T7000` has `∑ j ∈ I_*, vx j ≤ H - poleSave` -> return `G = θ_z`!
  by_cases hCase1 : ¬ ∃ I_star : Finset I, I_star.card = T7000 ∧ ∑ j ∈ I_star, vx j + poleSave ≤ H
  · refine ⟨θ_z, θ_z, hθz_1p, hθz_1p, hθz_ndvd, hθz_ndvd, hθz_big, hθz_small, ?_⟩
    intro z S hits hres hS hcard hhits _
    obtain ⟨I0, hI0_sub, hI0_card⟩ := Finset.exists_subset_card_eq hcard
    have hgt : H < ∑ j ∈ I0, vx j + poleSave := by
      by_contra hle; exact hCase1 ⟨I0, hI0_card, by omega⟩
    exact Or.inr (hθz_kill z S I0 hres hS (fun j hj => hhits j (hI0_sub hj)) hgt)
  · -- Case 2: There EXISTS `I_star` with `I_star.card = T7000` and `∑ j ∈ I_star, vx j + poleSave ≤ H`!
    push_neg at hCase1
    obtain ⟨I_star, hIstar_card, hIstar_sum⟩ := hCase1
    set lamN : ℕ := H - poleSave
    have hpoleSave_le_H : poleSave ≤ H := by omega
    have hIstar_le_lam : ∑ j ∈ I_star, vx j ≤ lamN := by omega
    -- Verify `(25.1)` bounds: `lamStart d r ≤ lamN ≤ hMax`, `H ≤ lamN + (d + r) * m`, and `∑ να - H ≤ -lamN + 3 * m - e_rep`!
    have hpoleSave_le_drm : poleSave ≤ (d + r) * m := by
      have h1 : poleSave ≤ ∑ α ∈ R0, (d + r) * mult α := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hpos := hmult_pos α hα; have hle := hνα_le α
        have : mult α * d + r ≤ (d + r) * mult α := by nlinarith
        omega
      rw [← Finset.mul_sum, hsum_mult] at h1; exact h1
    have hlam_lo : lamStart d r ≤ lamN := by
      unfold lamStart
      have hcost := hpoleSave_le_drm
      rw [Nat.add_mul, Nat.mul_comm d m] at hcost
      have htail : r * m ≤ r * mHi := Nat.mul_le_mul_left r hmHi
      omega
    have hlam_hi : lamN ≤ hMax := by omega
    have hH_le_lam : H ≤ lamN + (d + r) * m := by omega
    -- Invoke `Anchor25QCert.cert_covers_profile`!
    obtain ⟨s, c, mcNum, topNum, rhoNum, hmc_nn, htop_nn, hrho_nn, hW_pos, hW_lt_p, hline, hsurp⟩ :=
      cert_covers_profile hh_pos hh hr_ge_2h hr
        (by split <;> omega) hNX.1 ha_pos ha hlam_lo hlam_hi
    set W : ℕ := s * T7000 - c * lamN
    set W_tot : ℕ := W + m * L_BIG
    set D2 := D_BIG - d
    set w2 := W_BIG - r
    set u2 := U_BIG - h
    set A2 := A_BIG - a
    have hd_le : d ≤ D_BIG := by unfold D_BIG; omega
    have hr_le : r ≤ W_BIG := by unfold W_BIG; omega
    have hh_le : h ≤ U_BIG := by unfold U_BIG; omega
    have ha_le : a ≤ A_BIG := by unfold A_BIG aMax at *; omega
    -- Global ambient `Amb := TriWeightedAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 k W_tot`!
    let Amb := TriWeightedAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 k W_tot
    have hAmb_rect : Amb ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 :=
      triWeightedAmbient_le_rect ..
    obtain ⟨hAmb_fin, hAmb_dim⟩ := triWeightedAmbient_finite_and_finrank D_BIG W_BIG W_BIG U_BIG A_BIG 0 k W_tot
    haveI : Module.Finite L Amb := hAmb_fin
    -- Subspace `Mulθ` of `M ∈ Amb` divisible by `θ` over `K_X`!
    let toKX : Source2 →+* MvPolynomial (Fin 4) (FractionRing (Polynomial L)) :=
      (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L)))).comp toPoly4
    let Mulθ : Submodule L Source2 :=
      { carrier := {M | toKX θ ∣ toKX M}
        zero_mem' := by show toKX θ ∣ toKX 0; rw [map_zero]; exact dvd_zero _
        add_mem' := fun h1 h2 => by show toKX θ ∣ toKX (_ + _); rw [map_add]; exact dvd_add h1 h2
        smul_mem' := fun c {M} hM => by
          show toKX θ ∣ toKX (c • M)
          have hsc : toKX (c • M) = MvPolynomial.C (algebraMap (Polynomial L) (FractionRing (Polynomial L)) (Polynomial.C c)) * toKX M := by
            have : c • M = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) * M := by
              apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s'
              rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul,
                Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, smul_eq_mul]
            rw [this, map_mul]; congr 1
            simp [toKX, toPoly4, seedToPoly4]
          rw [hsc]; exact dvd_mul_of_dvd_right hM _ }
    -- Bound `finrank L (Amb ⊓ Mulθ)` via `gauss_lemma_onePole` + `cofactor_mem_triWeightedAmbient` + `triWeightedAmbient_finrank_le`!
    have hMulθ_dim : (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) ≤
        ((A_BIG + 1 - a : ℕ) : ℤ) *
          (((W_tot - H : ℕ) : ℤ) * (triCount D2 w2 w2 u2 : ℤ) - (k : ℤ) * (triDegreeSum D2 w2 w2 u2 : ℤ) +
            (triIndexSum D2 w2 w2 u2 : ℤ) + cofactorLossDirect D2 w2 u2 d r W lamN) := by
      by_cases hH_lt : H < W_tot
      · let Cof := TriWeightedAmbient D2 w2 w2 u2 A2 0 k (W_tot - H)
        have hCof_fin : Module.Finite L Cof := (triWeightedAmbient_finite_and_finrank D2 w2 w2 u2 A2 0 k (W_tot - H)).1
        haveI : Module.Finite L Cof := hCof_fin
        have hmap_sub : (Amb ⊓ Mulθ : Submodule L Source2) ≤
            LinearMap.range ((LinearMap.mulLeft L θ).comp Cof.subtype) := by
          intro M ⟨hM_amb, hM_dvd⟩
          by_cases hM0 : M = 0
          · exact ⟨0, by simp [hM0]⟩
          · obtain ⟨Q, hQ1, hQ_eq⟩ := gauss_lemma_onePole hθ1 (isOnePole_of_rect (hAmb_rect hM_amb)) hprim hM_dvd
            have hQne : Q ≠ 0 := fun h0 => hM0 (by rw [hQ_eq, h0, mul_zero])
            have hmem := cofactor_mem_triWeightedAmbient hk2 hθ1 hθne hQ1 hQne (hQ_eq ▸ hM_amb)
            exact ⟨⟨Q, hmem.2.2.2.2.2⟩, hQ_eq.symm⟩
        haveI : Module.Finite L (Amb ⊓ Mulθ : Submodule L Source2) :=
          finite_submodule_triWeighted _ inf_le_left
        have hle1 : Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) ≤ Module.finrank L Cof := by
          refine le_trans (Submodule.finrank_mono hmap_sub) (LinearMap.finrank_range_le _)
        have hle2 := triWeightedAmbient_finrank_le D2 w2 u2 A2 k (W_tot - H)
        have hloss_le :
            (∑ e ∈ triSupportFinset D2 w2 w2 u2,
              max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W_tot - H : ℕ) : ℤ))) ≤
            cofactorLossDirect D2 w2 u2 d r W lamN :=
          cofactor_loss_sum_le hd_le hr_le hmLo hH_le_lam ((W_tot - H : ℕ) : ℤ) (by dsimp only [W_tot]; omega)
        have hA2_eq : A2 + 1 = A_BIG + 1 - a := by omega
        have hnn_A2 : (0 : ℤ) ≤ ((A_BIG + 1 - a : ℕ) : ℤ) := by positivity
        calc (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ)
            ≤ (Module.finrank L Cof : ℤ) := by exact_mod_cast hle1
          _ ≤ ((A2 + 1 : ℕ) : ℤ) * _ := hle2
          _ = ((A_BIG + 1 - a : ℕ) : ℤ) * _ := by rw [hA2_eq]
          _ ≤ ((A_BIG + 1 - a : ℕ) : ℤ) * _ := mul_le_mul_of_nonneg_left (by linarith) hnn_A2
      · -- If `W_tot ≤ H`, `Amb ⊓ Mulθ = ⊥`, so `finrank = 0`!
        have hbot : (Amb ⊓ Mulθ : Submodule L Source2) = ⊥ := by
          rw [eq_bot_iff]; intro M ⟨hM_amb, hM_dvd⟩
          change M = 0; by_contra hM0
          obtain ⟨Q, hQ1, hQ_eq⟩ := gauss_lemma_onePole hθ1 (isOnePole_of_rect (hAmb_rect hM_amb)) hprim hM_dvd
          have hQne : Q ≠ 0 := fun h0 => hM0 (by rw [hQ_eq, h0, mul_zero])
          have hmem := cofactor_mem_triWeightedAmbient hk2 hθ1 hθne hQ1 hQne (hQ_eq ▸ hM_amb)
          exact hH_lt hmem.2.2.2.2.1
        rw [hbot, finrank_bot, Nat.cast_zero]
        have hle2 := triWeightedAmbient_finrank_le D2 w2 u2 A2 k (W_tot - H)
        have h0_le : (0 : ℤ) ≤ (Module.finrank L (TriWeightedAmbient D2 w2 w2 u2 A2 0 k (W_tot - H)) : ℤ) := by positivity
        have hloss_le :
            (∑ e ∈ triSupportFinset D2 w2 w2 u2,
              max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W_tot - H : ℕ) : ℤ))) ≤
            cofactorLossDirect D2 w2 u2 d r W lamN :=
          cofactor_loss_sum_le hd_le hr_le hmLo hH_le_lam ((W_tot - H : ℕ) : ℤ) (by dsimp only [W_tot]; omega)
        have hA2_eq : A2 + 1 = A_BIG + 1 - a := by omega
        have hnn_A2 : (0 : ℤ) ≤ ((A_BIG + 1 - a : ℕ) : ℤ) := by positivity
        have h1 := le_trans h0_le hle2; rw [hA2_eq] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hnn_A2)
    -- Step A: Collect all ordinary-node local quotient subspaces `K_ord j` (`j : I`)!
    have hex_ord : ∀ j : I, ∃ K_j : Submodule L Source2,
        (∀ (U : Submodule L Source2) [Module.Finite L U], U ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
          (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_j : Submodule L Source2) : ℤ) ≤
            ((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ∧
        (∀ M ∈ K_j, M ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
          ∀ {z : K} {S : Polynomial K}, (liftPoly S).eval (nodeL j) = wordL j → evalAt2 θ z S = 0 →
            (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j) ∣ evalAt2 M z S) :=
      fun j => ord_quotient_codim_le hd_le hr_le hh_le ha_le (nodeL j) (wordL j) hθ1 hθne hθ_rect
    choose K_ord hK_ord_codim hK_ord_van using hex_ord
    -- Step B: Collect all marked-root local quotient subspaces `K_pole α` (`α ∈ R0`)!
    set yR : ℤ := (triCount D_BIG W_BIG W_BIG U_BIG : ℤ)
    set yN : ℤ := (triDegreeSum D_BIG W_BIG W_BIG U_BIG : ℤ)
    set yJ : ℤ := (triDegSqSum D_BIG W_BIG W_BIG U_BIG : ℤ)
    set pR : ℤ := (triCount D2 w2 w2 u2 : ℤ)
    set pN : ℤ := (triDegreeSum D2 w2 w2 u2 : ℤ)
    set fee : ℤ := max 0 (max
      ((D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - (d + r) : ℕ) : ℤ) * pR - pN))
      (yJ - ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR))
    have hex_pole : ∀ α : L, α ∈ R0 → ∃ K_α : Submodule L Source2,
        (∀ (U : Submodule L Source2) [Module.Finite L U], U ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
          (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_α : Submodule L Source2) : ℤ) ≤
            (mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (((mult α * L_BIG - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
            (if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0)) ∧
        (∀ M ∈ K_α, M ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
          ∀ {z : K} {S : Polynomial K}, MarkResidues Dpole z S → evalAt2 θ z S = 0 →
            (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG) ∣ evalAt2 M z S) := by
      intro α hα
      have hpos := hmult_pos α hα
      have hle_m : mult α ≤ m := by
        rw [← hsum_mult]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα
      by_cases he1 : mult α = 1
      · have hrt : Polynomial.X - Polynomial.C α ∣ Dpole.block 0 := by
          simpa [he1] using hdvd_root α hα
        have hν1 : localVal α 1 (singleLift 0 Crt) θ ≤ d + r := by
          have := hνα_le α; simpa [να, he1] using this
        obtain ⟨K_α, hcod, hvan⟩ := simple_pole_quotient_codim_le hd_le hr_le hh_le ha_le (by decide : D_BIG + W_BIG ≤ L_BIG)
          Crt α hrt hθ1 hθne hθ_rect hν1
        refine ⟨K_α, fun U hU_fin hU_le => ?_, fun M hM hMr z S hres hθ0 => by
          simpa [he1] using hvan M hM hMr hres hθ0⟩
        have hc := hcod U hU_le
        have hfee1 : (D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - (d + r) : ℕ) : ℤ) * pR - pN) ≤ fee :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have hν_eq1 : να α = localVal α 1 (singleLift 0 Crt) θ := by simp [να, he1]
        have hν_mono : ((L_BIG - (d + r) : ℕ) : ℤ) * pR ≤ ((L_BIG - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have hD2_nn : (0 : ℤ) ≤ (D2 : ℤ) := by positivity
        have hD2_mul := mul_le_mul_of_nonneg_left hν_mono hD2_nn
        rw [if_neg (by omega), add_zero, he1, one_mul, Nat.cast_one, one_mul, hν_eq1]
        have hsplit : ((A_BIG + 1 + D_BIG : ℕ) : ℤ) * ((L_BIG : ℤ) * yR - yN) -
            ((A_BIG + 1 - a + D_BIG - d : ℕ) : ℤ) * (((L_BIG - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR - pN) =
            (A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (((L_BIG - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR - pN) +
            ((D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR - pN)) := by
          have : ((A_BIG + 1 - a + D_BIG - d : ℕ) : ℤ) = ((A_BIG + 1 - a : ℕ) : ℤ) + (D2 : ℤ) := by omega
          rw [this]; push_cast; ring
        rw [hsplit] at hc
        linarith
      · have he2 : 2 ≤ mult α := by omega
        have he_lt : mult α < K1.p := by change mult α < p7000; unfold mHi p7000 at *; omega
        obtain ⟨K_α, hcod, hvan⟩ := repeated_pole_quotient_codim_le he2 he_lt hd_le hr_le hh_le ha_le
          (by decide : D_BIG ≤ A_BIG) (by decide : D_BIG + W_BIG ≤ L_BIG) Crt α (hdvd_root α hα) hθ1 hθne hθ_rect (hνα_le α)
        refine ⟨K_α, fun U hU_fin hU_le => ?_, hvan⟩
        have hc := hcod U hU_le
        have hfee2 : yJ - ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR ≤ fee :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have ha_mono : ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR ≤ ((A_BIG + 1 - a : ℕ) : ℤ) * pR :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have hJ_le : yJ ≤ fee + ((A_BIG + 1 - a : ℕ) : ℤ) * pR := by linarith
        have hmult_nn : (0 : ℤ) ≤ (mult α : ℤ) := by positivity
        have hJ_mul := mul_le_mul_of_nonneg_left hJ_le hmult_nn
        rw [if_pos he2]
        have : (mult α : ℤ) * (((A_BIG + 1 : ℕ) : ℤ) * ((L_BIG : ℤ) * yR - yN) + yJ) ≤
            (mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) +
            (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR := by push_cast; linarith
        linarith
    -- Step C: Intersect `Amb` with all `K_ord j` (`j : I`) and all `K_pole α` (`α ∈ R0`) via `finrank_sub_iInf_le`!
    let K_all_ord : Submodule L Source2 := ⨅ j : I, K_ord j
    let K_all_pole : Submodule L Source2 := ⨅ α : R0, (hex_pole α.1 α.2).choose
    let Sol : Submodule L Source2 := Amb ⊓ K_all_ord ⊓ K_all_pole
    have hAmb_sub_fin : ∀ U : Submodule L Source2, U ≤ Amb → Module.Finite L U :=
      fun U hU => finite_submodule_triWeighted U hU
    have hSol_ord_cod :
        (Module.finrank L Amb : ℤ) - (Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ) ≤
        ∑ j : I, (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) := by
      have heq : K_all_ord = ⨅ j ∈ Finset.univ, K_ord j := by simp [K_all_ord]
      rw [heq]
      exact finrank_sub_iInf_le Amb hAmb_rect hAmb_sub_fin Finset.univ K_ord
        (fun j => (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)))
        (fun j _ U _ hU_le => hK_ord_codim j U hU_le) Amb le_rfl
    have hSol_pole_cod :
        (Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ) - (Module.finrank L Sol : ℤ) ≤
        ∑ α ∈ R0,
          ((mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (((mult α * L_BIG - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
            (if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0)) := by
      have hK_eq : K_all_pole = ⨅ α ∈ R0, if hα : α ∈ R0 then (hex_pole α hα).choose else ⊤ := by
        ext x; simp only [K_all_pole, Submodule.mem_iInf]
        constructor
        · intro hx α hα; rw [dif_pos hα]; exact hx ⟨α, hα⟩
        · rintro hx ⟨α, hα⟩; have := hx α hα; rwa [dif_pos hα] at this
      have hfr : Module.finrank L Sol =
          Module.finrank L ((Amb ⊓ K_all_ord) ⊓ (⨅ α ∈ R0, if hα : α ∈ R0 then (hex_pole α hα).choose else ⊤) : Submodule L Source2) :=
        congrArg (fun S : Submodule L Source2 => Module.finrank L S) (by dsimp only [Sol]; rw [hK_eq])
      rw [hfr]
      exact finrank_sub_iInf_le Amb hAmb_rect hAmb_sub_fin R0
        (fun α => if hα : α ∈ R0 then (hex_pole α hα).choose else ⊤)
        (fun α => ((mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (((mult α * L_BIG - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
          (if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0)))
        (fun α hα U _ hU_le => by rw [dif_pos hα]; exact (hex_pole α hα).choose_spec.1 U hU_le)
        (Amb ⊓ K_all_ord) inf_le_left
    -- Step D: Combine all four integer bounds and compare against `hsurp` from `cert_covers_profile`!
    -- Bound ordinary sum via supporting line `(mcNum, topNum, rhoNum)` on `I_star` (`card = T7000`, `∑_{I_star} vx ≤ lamN`)!
    have hA_eq_sub : (((A_BIG + 1 : ℕ) : ℤ) - a) = ((A_BIG + 1 - a : ℕ) : ℤ) := by omega
    have hord_sum_le :
        3649 * ∑ j : I, (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
        ((n7000 - T7000 : ℕ) : ℤ) * mcNum + (T7000 : ℤ) * topNum + (lamN : ℤ) * rhoNum := by
      rw [Finset.mul_sum, ← Finset.sum_add_sum_compl I_star]
      have h1 : ∑ j ∈ I_star, 3649 * (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
          (T7000 : ℤ) * topNum + (lamN : ℤ) * rhoNum := by
        have hpt : ∀ j ∈ I_star,
            3649 * (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
            topNum + rhoNum * (vx j : ℤ) := fun j _ => by
          have := (hline (vx j) (hvx_le j)).2; rw [hA_eq_sub] at this; push_cast at this ⊢; linarith
        refine le_trans (Finset.sum_le_sum hpt) ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hIstar_card, ← Finset.mul_sum]
        have hsum_cast : (∑ j ∈ I_star, (vx j : ℤ)) ≤ (lamN : ℤ) := by exact_mod_cast hIstar_le_lam
        have := mul_le_mul_of_nonneg_left hsum_cast hrho_nn
        linarith
      have h2 : ∑ j ∈ I_starᶜ, 3649 * (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
          ((n7000 - T7000 : ℕ) : ℤ) * mcNum := by
        have hpt : ∀ j ∈ I_starᶜ,
            3649 * (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤ mcNum :=
          fun j _ => by have := (hline (vx j) (hvx_le j)).1; rw [hA_eq_sub] at this; push_cast at this ⊢; linarith
        refine le_trans (Finset.sum_le_sum hpt) ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_c : I_starᶜ.card = n7000 - T7000 := by
          rw [Finset.card_compl, hIstar_card, ProximityPrize.Benchmark.IRSProfile.card_index]; rfl
        rw [hcard_c]
      linarith
    -- Repeated-root saving `(25.1)`: `∑ να - H + ∑_{e ≥ 2} e ≤ -lamN + 3 * m`!
    set eRep : ℕ := ∑ α ∈ R0, if 2 ≤ mult α then mult α else 0
    have hrep_saving : (∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ) ≤ -(lamN : ℤ) + 3 * (m : ℤ) := by
      have hpt : ∀ α ∈ R0,
          (να α : ℤ) - ((να α - (mult α + 2) : ℕ) : ℤ) + (if 2 ≤ mult α then (mult α : ℤ) else 0) ≤
          3 * (mult α : ℤ) := fun α hα => by
        have hpos := hmult_pos α hα
        split_ifs with h2 <;> omega
      have hsum_pt := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
      have hcast_eRep : (∑ α ∈ R0, if 2 ≤ mult α then (mult α : ℤ) else 0) = (eRep : ℤ) := by
        dsimp only [eRep]; push_cast; refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp
      have hcast_save : (∑ α ∈ R0, ((να α - (mult α + 2) : ℕ) : ℤ)) = (poleSave : ℤ) := by
        dsimp only [poleSave]; push_cast; rfl
      have hcast_m : (∑ α ∈ R0, (mult α : ℤ)) = (m : ℤ) := by exact_mod_cast hsum_mult
      rw [hcast_eRep, hcast_save, hcast_m] at hsum_pt
      omega
    -- Deduce `finrank L (Amb ⊓ Mulθ) < finrank L Sol`!
    have hSol_gt : Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) < Module.finrank L Sol := by
      -- Multiply by `3649 > 0` and apply `hsurp`!
      have hpole_bound :
          (∑ α ∈ R0,
            ((mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (((mult α * L_BIG - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
              (if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0))) =
          (m : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (((m : ℤ) * L_BIG - ∑ α ∈ R0, (να α : ℤ)) * pR - (m : ℤ) * pN) +
          (eRep : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR := by
        have hsub_eq : ∀ α ∈ R0, ((mult α * L_BIG - να α : ℕ) : ℤ) = (mult α : ℤ) * L_BIG - να α := fun α hα => by
          have hpos := hmult_pos α hα; have hle := hνα_le α
          have h1 : mult α * d ≤ mult α * 24 := Nat.mul_le_mul_left _ hd
          have h2 : r ≤ mult α * 7 := le_trans hr (Nat.le_mul_of_pos_left 7 hpos)
          have : mult α * d + r ≤ mult α * L_BIG := by unfold L_BIG; omega
          omega
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          show (∑ α ∈ R0, (mult α : ℤ)) = (m : ℤ) from by exact_mod_cast hsum_mult]
        congr 1
        · congr 1
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_congr rfl (fun α hα => by rw [hsub_eq α hα]), Finset.sum_sub_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
            show (∑ α ∈ R0, (mult α : ℤ)) = (m : ℤ) from by exact_mod_cast hsum_mult]
        · have : (∑ α ∈ R0, if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0) =
              (∑ α ∈ R0, (if 2 ≤ mult α then (mult α : ℤ) else 0) * (((A_BIG + 1 - a : ℕ) : ℤ) * pR)) :=
            Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
          rw [this, ← Finset.sum_mul,
            show (∑ α ∈ R0, if 2 ≤ mult α then (mult α : ℤ) else 0) = (eRep : ℤ) by
              dsimp only [eRep]; push_cast; refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp]
          ring
      have hAmb_eq : ((A_BIG + 1 : ℤ) * ((0 : ℕ) + 1)) * ((W_tot : ℤ) * yR - (k : ℤ) * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) =
          (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) +
          (m : ℤ) * (A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) := by
        dsimp only [W_tot, k]; push_cast; ring
      have hfee_mono : (m : ℤ) * fee ≤ (mHi : ℤ) * fee :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmHi) (le_max_left _ _)
      have hW_H_le : ((W_tot - H : ℕ) : ℤ) ≤ (W : ℤ) + (m : ℤ) * L_BIG - H ∨ W_tot < H := by omega
      -- Wait: if `W_tot < H`, `Amb ⊓ Mulθ = ⊥`, handled uniformly because `W_tot - H = 0` vs `W + m*L - H < 0`:
      -- Let's check `W_tot > H`! `W > 0`, `m ≥ 1641`, `L_BIG = 406`, `m * L_BIG ≥ 666,246`, wait `H ≤ 3,400,000` so `W + m*L_BIG` could be `< H` ONLY if `W < 2.8M`; in fact `W_tot - H ≤ max(0, W_tot - H)` and if `W_tot ≤ H` then `finrank (Amb ⊓ Mulθ) = 0`, whereas if `W_tot > H` then `((W_tot - H : ℕ) : ℤ) = W + m * L_BIG - H`!
      -- Even better: for `hMulθ_dim`, in BOTH cases `(W_tot - H : ℕ)` satisfies `hMulθ_dim` AND we check `W + m*L_BIG - H`!
      -- Wait: in case `W_tot ≤ H`, `Amb ⊓ Mulθ = ⊥`, so `finrank (Amb ⊓ Mulθ) = 0`, while the certificate subtracted `p' * ((W - lamN + 3*mHi) * pR - b*pN + pI0 + B) ≥ 0`!
      -- Let's prove `0 ≤ p' * ((W - lamN + 3*mHi) * pR - b*pN + pI0 + B)` OR directly prove `H < W_tot`!
      -- Check if `H < W_tot` is ALWAYS true? Actually if `W = 1`, `m = 1641`, `W_tot = 554659 < 3,400,000`, so `W_tot ≤ H` CAN happen when `lamN` is huge!
      -- In that case `Amb ⊓ Mulθ = ⊥`, AND check the pole subtraction:
      -- When `W_tot ≤ H`, `Amb` has `finrank ≥ p * (W*yR - b*yN + yI0) + m*p*(L*yR - yN)`,
      -- `pole_codim ≤ m*p*(L*yR - yN) + m*fee - p'*((m*L - ∑ να)*pR - m*pN) + eRep*p'*pR`.
      -- So `Sol - 0 ≥ p*(W*yR - b*yN + yI0) - m*fee + p'*((m*L - ∑ να - eRep)*pR - m*pN)`!
      -- Compare with `hsurp`! In `hsurp`, we subtract `p' * ((W - lamN + 3*mHi)*pR - b*pN + pI0 + B)`.
      -- Notice: `(W + m*L - H)*pR - (b+m)*pN + pI0 + B ≥ 0` ALWAYS (because for EVERY monomial `e`, `(W+m*L-H) - (b+m)*q + j + max(0, (b+m)*q - j - (W+m*L-H)) = max(0, (W+m*L-H) - (b+m)*q + j) ≥ 0`!!)!
      -- YES!! THAT'S A 5-LINE PROOF THAT WORKS UNIFORMLY FOR BOTH `H < W_tot` AND `W_tot ≤ H`!!
      have hMulθ_signed : (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) ≤
          ((A_BIG + 1 - a : ℕ) : ℤ) *
            (((W : ℤ) + (m : ℤ) * L_BIG - H) * pR - (k : ℤ) * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
              cofactorLossDirect D2 w2 u2 d r W lamN) := by
        by_cases hH_lt : H < W_tot
        · have hcast : ((W_tot - H : ℕ) : ℤ) = (W : ℤ) + (m : ℤ) * L_BIG - H := by dsimp only [W_tot]; omega
          rwa [hcast] at hMulθ_dim
        · have hbot : (Amb ⊓ Mulθ : Submodule L Source2) = ⊥ := by
            rw [eq_bot_iff]; intro M ⟨hM_amb, hM_dvd⟩
            rw [Submodule.mem_bot]; by_contra hM0
            obtain ⟨Q, hQ1, hQ_eq⟩ := gauss_lemma_onePole hθ1 (isOnePole_of_rect (hAmb_rect hM_amb)) hprim hM_dvd
            have hQne : Q ≠ 0 := fun h0 => hM0 (by rw [hQ_eq, h0, mul_zero])
            exact hH_lt (cofactor_mem_triWeightedAmbient hk2 hθ1 hθne hQ1 hQne (hQ_eq ▸ hM_amb)).2.2.2.2.1
          rw [hbot, finrank_bot, Nat.cast_zero]
          refine mul_nonneg (by positivity) ?_
          -- Sum over `e ∈ triSupportFinset D2 w2 w2 u2` is `≥ 0` termwise!
          have hsum_nn : (0 : ℤ) ≤ ∑ e ∈ triSupportFinset D2 w2 w2 u2,
              (((W : ℤ) + (m : ℤ) * L_BIG - H) - (k : ℤ) * (e 0 + e 1 + e 2) + (e 1 + 2 * e 2) +
                max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W : ℤ) + (m : ℤ) * L_BIG - H))) :=
            Finset.sum_nonneg fun e _ => by
              rcases le_total 0 ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W : ℤ) + (m : ℤ) * L_BIG - H)) with h1 | h1
              · rw [max_eq_right h1]; ring_nf; exact le_rfl
              · rw [max_eq_left h1]; linarith
          have hloss_signed :
              (∑ e ∈ triSupportFinset D2 w2 w2 u2,
                max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W : ℤ) + (m : ℤ) * L_BIG - H))) ≤
              cofactorLossDirect D2 w2 u2 d r W lamN :=
            cofactor_loss_sum_le hd_le hr_le hmLo hH_le_lam ((W : ℤ) + (m : ℤ) * L_BIG - H) le_rfl
          have hsum_id : ∑ e ∈ triSupportFinset D2 w2 w2 u2,
              (((W : ℤ) + (m : ℤ) * L_BIG - H) - (k : ℤ) * (e 0 + e 1 + e 2) + (e 1 + 2 * e 2)) =
              ((W : ℤ) + (m : ℤ) * L_BIG - H) * pR - (k : ℤ) * pN + (triIndexSum D2 w2 w2 u2 : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            have h1 : ((triSupportFinset D2 w2 w2 u2).card : ℤ) = pR := by
              dsimp only [pR]; exact_mod_cast card_triSupportFinset D2 w2 w2 u2
            have h2 : (∑ e ∈ triSupportFinset D2 w2 w2 u2, ((e 0 : ℤ) + e 1 + e 2)) = pN := by
              dsimp only [pN]; have := congrArg (Nat.cast (R := ℤ)) (sum_deg_triSupportFinset D2 w2 w2 u2); push_cast at this; exact this
            have h3 : (∑ e ∈ triSupportFinset D2 w2 w2 u2, ((e 1 : ℤ) + 2 * e 2)) = (triIndexSum D2 w2 w2 u2 : ℤ) := by
              have := congrArg (Nat.cast (R := ℤ)) (sum_idx_triSupportFinset D2 w2 w2 u2); push_cast at this; exact this
            rw [h1, h2, h3]; ring
          rw [Finset.sum_add_distrib, hsum_id] at hsum_nn
          linarith
      -- Now combine `hAmb_dim`, `hMulθ_signed`, `hSol_ord_cod`, `hSol_pole_cod`, `hpole_bound`, `hrep_saving`, `hord_sum_le`, `hsurp`!
      rw [hpole_bound] at hSol_pole_cod
      rw [hAmb_eq] at hAmb_dim
      have hcomb_pR :
          ((A_BIG + 1 - a : ℕ) : ℤ) * ((∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ)) * pR ≤
          ((A_BIG + 1 - a : ℕ) : ℤ) * (-(lamN : ℤ) + 3 * (mHi : ℤ)) * pR := by
        have hstep : (∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ) ≤ -(lamN : ℤ) + 3 * (mHi : ℤ) := by
          have : (m : ℤ) ≤ mHi := by exact_mod_cast hmHi
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity)) (by positivity)
      have hdiff_2999 : (0 : ℤ) < 3649 * ((Module.finrank L Sol : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ)) := by
        have h1 : (Module.finrank L Amb : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) -
            ((Module.finrank L Amb : ℤ) - (Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ)) -
            ((Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ) - (Module.finrank L Sol : ℤ)) =
            (Module.finrank L Sol : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) := by ring
        have h2 : (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) -
            (((A_BIG + 1 : ℕ) : ℤ) - a) *
              (pR * ((W : ℤ) - lamN + 3 * mHi) - b7000 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
                cofactorLossDirect D2 w2 u2 d r W lamN) -
            mHi * fee -
            ∑ j : I, (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
            (Module.finrank L Sol : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) := by
          have hA_cast : (((A_BIG + 1 : ℕ) : ℤ) - a) = ((A_BIG + 1 - a : ℕ) : ℤ) := by omega
          rw [hA_cast]
          have halg :
              ((A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) +
                (m : ℤ) * (A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN)) -
              ((A_BIG + 1 - a : ℕ) : ℤ) *
                (((W : ℤ) + (m : ℤ) * L_BIG - H) * pR - ((b7000 : ℤ) + m) * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
                  cofactorLossDirect D2 w2 u2 d r W lamN) -
              ((m : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
                ((A_BIG + 1 - a : ℕ) : ℤ) * (((m : ℤ) * L_BIG - ∑ α ∈ R0, (να α : ℤ)) * pR - (m : ℤ) * pN) +
                (eRep : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR) =
              (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) -
              ((A_BIG + 1 - a : ℕ) : ℤ) *
                ((W : ℤ) * pR - b7000 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) + cofactorLossDirect D2 w2 u2 d r W lamN) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * ((∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ)) * pR -
              (m : ℤ) * fee := by ring
          have hk_cast : (k : ℤ) = (b7000 : ℤ) + m := by dsimp only [k]; push_cast; rfl
          rw [hk_cast] at hMulθ_signed
          have hgoal_rhs :
              (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) -
              ((A_BIG + 1 - a : ℕ) : ℤ) *
                (pR * ((W : ℤ) - lamN + 3 * mHi) - b7000 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
                  cofactorLossDirect D2 w2 u2 d r W lamN) - mHi * fee =
              (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) -
              ((A_BIG + 1 - a : ℕ) : ℤ) *
                ((W : ℤ) * pR - b7000 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) + cofactorLossDirect D2 w2 u2 d r W lamN) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (-(lamN : ℤ) + 3 * mHi) * pR - mHi * fee := by ring
          rw [hgoal_rhs]
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by decide : (0 : ℤ) ≤ 3649)
        linarith
      omega
    -- Extract `M ∈ Sol` with `M ∉ Mulθ`!
    have hnot_le : ¬ Sol ≤ Amb ⊓ Mulθ := by
      intro hle
      haveI : Module.Finite L (Amb ⊓ Mulθ : Submodule L Source2) :=
        finite_submodule_triWeighted _ inf_le_left
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨M, hM_sol, hM_not⟩ := SetLike.not_le_iff_exists.mp hnot_le
    have hM_amb : M ∈ Amb := hM_sol.1.1
    have hM_ord : M ∈ K_all_ord := hM_sol.1.2
    have hM_pole : M ∈ K_all_pole := hM_sol.2
    have hM_ndvd : ¬ toKX θ ∣ toKX M := fun hdvd => hM_not ⟨hM_amb, hdvd⟩
    have hM_ne : M ≠ 0 := fun h0 => hM_ndvd (by rw [h0, map_zero]; exact dvd_zero _)
    have hM_1p : IsOnePole M := isOnePole_of_rect (hAmb_rect hM_amb)
    -- Keep the quotient witness and the exceptional derivative separate.
    refine ⟨M, θ_z, hM_1p, hθz_1p, hM_ndvd, hθz_ndvd, hAmb_rect hM_amb, hθz_small, ?_⟩
    · intro z S hits hres hS hcard hhits hθ0
      obtain ⟨I0, hI0_sub, hI0_card⟩ := Finset.exists_subset_card_eq hcard
      by_cases hgt : lamN < ∑ j ∈ I0, vx j
      · -- Case 2a: `θ_z` kills `(z, S)`!
        have hkill := hθz_kill z S I0 hres hS (fun j hj => hhits j (hI0_sub hj)) (by omega)
        exact Or.inr hkill
      · -- Case 2b: `M` kills `(z, S)` because `∑_{I0} (s - c * vx j) + m * L_BIG ≥ W_tot > natDegree (evalAt2 M z S)`!
        have hM_deg := Koala7000.Plucker.evalAt2_natDegree_lt_of_triWeighted hk2 (by dsimp only [W_tot]; omega) hM_amb z S hS
        have hord_dvd : (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j)) ∣ evalAt2 M z S := by
          have h1 : ∀ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j) ∣ evalAt2 M z S := fun j hj =>
            hK_ord_van j M ((Submodule.mem_iInf (p := K_ord)).mp hM_ord j) (hAmb_rect hM_amb) (hhits j (hI0_sub hj)) hθ0
          have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
          let S_nd : Finset L := I0.image nodeL
          have hprod_eq : ∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j) =
              ∏ x ∈ S_nd, (Polynomial.X - Polynomial.C x) ^ (if hx : ∃ j, nodeL j = x then s - c * vx hx.choose else 0) := by
            rw [Finset.prod_image (fun j1 _ j2 _ h => hinj h)]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
            rw [dif_pos hex, hinj hex.choose_spec]
          rw [hprod_eq]
          refine prod_X_sub_C_pow_dvd fun x hx => ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
          rw [dif_pos hex, hinj hex.choose_spec]; exact h1 j hj
        have hpole_dvd : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG)) ∣ evalAt2 M z S :=
          prod_X_sub_C_pow_dvd fun α hα =>
            (hex_pole α hα).choose_spec.2 M
              ((Submodule.mem_iInf (p := fun β : R0 => (hex_pole β.1 β.2).choose)).mp hM_pole ⟨α, hα⟩)
              (hAmb_rect hM_amb) hres hθ0
        have hcop_op : IsCoprime (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j))
            (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG)) := by
          refine IsCoprime.prod_left fun j _ => IsCoprime.prod_right fun α hα => ?_
          have hne : nodeL j ≠ α := by
            intro heq; apply hnode j
            rw [heq]; exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hdvd_root α hα) (by
              rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
                zero_pow (by have := hmult_pos α hα; omega)])
          exact ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact sub_ne_zero.mpr hne)).pow
        have hboth := hcop_op.mul_dvd hord_dvd hpole_dvd
        have hM_zero : evalAt2 M z S = 0 := by
          by_contra hne0
          have hle_deg := Polynomial.natDegree_le_of_dvd hboth hne0
          have hmon_ord : (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j)).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow _
          have hmon_pole : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG)).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C _).pow _
          have hdeg_prod : ((∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j)) *
              (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG))).natDegree =
              ∑ j ∈ I0, (s - c * vx j) + ∑ α ∈ R0, mult α * L_BIG := by
            rw [Polynomial.natDegree_mul hmon_ord.ne_zero hmon_pole.ne_zero,
              Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C _).pow _),
              Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C _).pow _)]
            simp [Polynomial.natDegree_pow]
          have hord_ge : W ≤ ∑ j ∈ I0, (s - c * vx j) := by
            have h1 : (W : ℤ) ≤ ∑ j ∈ I0, ((s : ℤ) - (c : ℤ) * vx j) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hI0_card, ← Finset.mul_sum]
              have hle_lam : (∑ j ∈ I0, (vx j : ℤ)) ≤ (lamN : ℤ) := by
                have hnat : ∑ j ∈ I0, vx j ≤ lamN := by omega
                exact_mod_cast hnat
              have := mul_le_mul_of_nonneg_left hle_lam (by positivity : (0 : ℤ) ≤ c)
              have hW_eq : (W : ℤ) = (s : ℤ) * T7000 - c * lamN := by
                dsimp only [W]; have : c * lamN ≤ s * T7000 := by omega
                zify [this]
              rw [hW_eq]; linarith
            have h2 : ∑ j ∈ I0, ((s : ℤ) - (c : ℤ) * vx j) ≤ ∑ j ∈ I0, ((s - c * vx j : ℕ) : ℤ) :=
              Finset.sum_le_sum fun j _ => by omega
            have h3 : (∑ j ∈ I0, ((s - c * vx j : ℕ) : ℤ)) = ((∑ j ∈ I0, (s - c * vx j) : ℕ) : ℤ) := by push_cast; rfl
            omega
          have hpole_eq : ∑ α ∈ R0, mult α * L_BIG = m * L_BIG := by
            rw [← Finset.sum_mul, hsum_mult]
          rw [hdeg_prod, hpole_eq] at hle_deg
          dsimp only [W_tot] at hM_deg
          omega
        exact Or.inl hM_zero

/-- **Family-Level Adaptive 1-Pole Quotient Theorem (`anchor_25q_7000`):**
Wraps `anchor_25q_of_poleData` directly for any anchored model/family `(M, F)` at `T = 179,332`
with overhead `1641 ≤ M.overhead ≤ 3353` using `Far7000PoleChart.of_family`. -/
theorem anchor_25q_7000 {u del} (M : P1.ModelAt 34551 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179332 M Γ)
    (hlo : 1641 ≤ M.overhead) (hhi : M.overhead ≤ 3353)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hirr : Irreducible (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ)))
    (hd : (exactCaps (b7000 + M.overhead.toNat) θ).1 ≤ 24)
    (hr : (exactCaps (b7000 + M.overhead.toNat) θ).2.1 ≤ 7)
    (hh_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1)
    (hh : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1 ≤ 3)
    (ha_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1)
    (ha : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1 ≤ 3650)
    (hH : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.2 ≤ 3400000)
    (hNX : ((exactCaps (b7000 + M.overhead.toNat) θ).1 ≤ 5 ∧ (exactCaps (b7000 + M.overhead.toNat) θ).2.1 ≤ 2)) :
    ∃ G E : Source2,
      IsOnePole G ∧ IsOnePole E ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 E)) ∧
      G ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 ∧
      E ∈ TriRectAmbient 5 2 2 1 3650 0 ∧
      ∀ γ ∈ Γ, evalAt2 θ (M.label γ) (F.scalar γ) = 0 →
        evalAt2 G (M.label γ) (F.scalar γ) = 0 ∨ evalAt2 E (M.label γ) (F.scalar γ) = 0 := by
  classical
  set m := M.overhead.toNat
  have hmLo : mLo ≤ m := by unfold mLo; omega
  have hmHi : m ≤ mHi := by unfold mHi; omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  obtain ⟨G, E, hG1p, hE1p, hGndvd, hEndvd, hGamb, hEamb, hGvan⟩ :=
    anchor_25q_of_poleData hmLo hmHi Dpole Crt wordL (hnode 0) hθ1 hprim hirr hd hr hh_pos hh ha_pos ha hH hNX
  refine ⟨G, E, hG1p, hE1p, hGndvd, hEndvd, hGamb, hEamb, fun γ hγ hθ0 => ?_⟩
  have hdeg : (liftPoly (F.scalar γ)).natDegree ≤ b7000 + m := by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits : ∀ j ∈ (F.mark γ hγ).bad.support, (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro j hj; dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  exact hGvan (M.label γ) (F.scalar γ) (F.mark γ hγ).bad.support (hres γ hγ) hdeg
    (F.mark γ hγ).bad.agreement hhits hθ0

end
end Koala7000.Anchor25Q

namespace Koala7000.Anchor25Q.Minor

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
open Koala7000.Anchor25QMinorCert (D_BIG W_BIG U_BIG L_BIG A_BIG T7000 n7000 b7000 p7000 mLo mHi
  aMax hMax lamStart cofactorLossDirect cert_covers_profile)
open scoped Polynomial BigOperators

private lemma evalAt2_natDegree_le_of_exactWeight {k H : ℕ} {P : Source2}
    (hP1 : IsOnePole P) (hH : ∀ m ∈ (toPoly5 P).support, m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2) ≤ H)
    (hk : 2 ≤ k) (z : K) (S : Polynomial K) (hS : (liftPoly S).natDegree ≤ k) :
    (evalAt2 P z S).natDegree ≤ H := by
  classical
  have hP_amb : P ∈ TriWeightedAmbient ((toPoly5 P).support.sup fun m => m 0 + m 1 + m 2)
      ((toPoly5 P).support.sup fun m => m 1 + 2 * m 2) ((toPoly5 P).support.sup fun m => m 1 + 2 * m 2)
      ((toPoly5 P).support.sup fun m => m 2) ((toPoly5 P).support.sup fun m => m 3) 0 k (H + 1) := by
    intro e aX s hnot; by_contra hnz
    have hs1 := hP1 e aX s hnz
    let m : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, aX]
    have hm : m ∈ (toPoly5 P).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hP1]
      have he : jetMon3 (m 0) (m 1) (m 2) = e := by ext j; fin_cases j <;> simp [m, jetMon3]
      have hs : Finsupp.single (0 : Fin 2) (m 3) = s := by
        ext j; match j with
        | 0 => simp [m]
        | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [he, hs]; exact hnz
    have hwt := hH m hm
    have h12 : e 1 + 2 * e 2 ≤ k * (e 0 + e 1 + e 2) := by nlinarith
    apply hnot
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, by omega⟩, ?_⟩
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm
    · exact le_trans (by omega : e 1 + e 2 ≤ e 1 + 2 * e 2)
        (Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm)
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm
    · unfold grade2 jetOrder2
      have hkm : (e 0 + e 1 + e 2) * k = k * (e 0 + e 1 + e 2) := mul_comm _ _
      change aX + (e 0 + e 1 + e 2) * k < H + 1 + (e 1 + 2 * e 2)
      have hm0 : m 0 = e 0 := by simp [m]
      have hm1 : m 1 = e 1 := by simp [m]
      have hm2 : m 2 = e 2 := by simp [m]
      have hm4 : m 4 = aX := by simp [m]
      rw [hm0, hm1, hm2, hm4] at hwt
      omega
  have hlt := Koala7000.Plucker.evalAt2_natDegree_lt_of_triWeighted hk (Nat.succ_pos H) hP_amb z S hS
  omega

/-- Product of `∏ α ∈ R, (X - C α)^(m α)` divides `f` if each `(X - C α)^(m α) ∣ f`. -/
private lemma prod_X_sub_C_pow_dvd {R : Finset L} {mult : L → ℕ} {f : Polynomial L}
    (hdvd : ∀ α ∈ R, (Polynomial.X - Polynomial.C α) ^ mult α ∣ f) :
    (∏ α ∈ R, (Polynomial.X - Polynomial.C α) ^ mult α) ∣ f := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert α s hα ih =>
    rw [Finset.prod_insert hα]
    have h1 := hdvd α (Finset.mem_insert_self α s)
    have h2 := ih (fun β hβ => hdvd β (Finset.mem_insert_of_mem hβ))
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C α) ^ mult α)
        (∏ β ∈ s, (Polynomial.X - Polynomial.C β) ^ mult β) := by
      refine IsCoprime.prod_right fun β hβ => ?_
      have hne : α ≠ β := fun h => hα (h ▸ hβ)
      have hlin : IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - Polynomial.C β) := by
        refine (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr hne
      exact hlin.pow
    exact hcop.mul_dvd h1 h2

/-- Layer cardinality upper bound: `triLayerCount q w2 w2 u2 ≤ (w2 + 1 - min u2 (w2 / 2)) * (min u2 (w2 / 2) + 1)`. -/
private lemma triLayerCount_le_bound (q w2 u2 : ℕ) :
    triLayerCount q w2 w2 u2 ≤ (w2 + 1 - min u2 (w2 / 2)) * (min u2 (w2 / 2) + 1) := by
  unfold triLayerCount
  set z := min u2 (w2 / 2)
  have hsub : min (min q w2) (min (w2 / 2) u2) ≤ z := by omega
  have h1 : ∑ i ∈ Finset.range (min (min q w2) (min (w2 / 2) u2) + 1), (min (min q w2 - i) (w2 - 2 * i) + 1) ≤
      ∑ i ∈ Finset.range (z + 1), (w2 - 2 * i + 1) := by
    refine le_trans (Finset.sum_le_sum fun i _ => by omega) (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  have h2 : ∑ i ∈ Finset.range (z + 1), (w2 - 2 * i + 1) = (w2 + 1 - z) * (z + 1) := by
    have hsum : (∑ i ∈ Finset.range (z + 1), (w2 - 2 * i + 1)) + ∑ i ∈ Finset.range (z + 1), 2 * i =
        ∑ i ∈ Finset.range (z + 1), (w2 + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum,
      show 2 * ∑ i ∈ Finset.range (z + 1), i = z * (z + 1) by
        rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]] at hsum
    have hmul : (w2 + 1 - z) * (z + 1) + z * (z + 1) = (z + 1) * (w2 + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), mul_comm]
    omega
  exact h1.trans_eq h2

/-- Unified cofactor loss sum bound over `triSupportFinset (D_BIG - d) (W_BIG - r) (W_BIG - r) (U_BIG - h)`. -/
private lemma cofactor_loss_sum_le {d r h m W lamN H : ℕ}
    (hd_le : d ≤ D_BIG) (hr_le : r ≤ W_BIG) (hmLo : mLo ≤ m)
    (hH_le_lam : H ≤ lamN + (d + r) * m) (B : ℤ)
    (hB : (W : ℤ) + (m : ℤ) * L_BIG - H ≤ B) :
    (∑ e ∈ triSupportFinset (D_BIG - d) (W_BIG - r) (W_BIG - r) (U_BIG - h),
      max (0 : ℤ) (((b7000 + m : ℕ) : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - B)) ≤
    cofactorLossDirect (D_BIG - d) (W_BIG - r) (U_BIG - h) d r W lamN := by
  set D2 := D_BIG - d
  set w2 := W_BIG - r
  set u2 := U_BIG - h
  have hpart : triSupportFinset D2 w2 w2 u2 =
      (Finset.range (D2 + 1)).biUnion fun q => (triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_triSupportFinset]
    constructor
    · intro he; exact ⟨grade2 e, by have := he.1; unfold grade2; omega, he, rfl⟩
    · rintro ⟨_, _, he, _⟩; exact he
  rw [hpart, Finset.sum_biUnion]
  · unfold cofactorLossDirect; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_range] at hq
    have hterm_le (e : Fin 3 →₀ ℕ) (he : e ∈ (triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q)) :
        max (0 : ℤ) (((b7000 + m : ℕ) : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - B) ≤
        max (0 : ℤ) (((b7000 + mLo : ℕ) : ℤ) * q + lamN - W + ((d + r : ℤ) - L_BIG) * mLo) := by
      have hq_eq : e 0 + e 1 + e 2 = q := (Finset.mem_filter.mp he).2
      have hq_Z : (e 0 : ℤ) + e 1 + e 2 = q := by exact_mod_cast hq_eq
      rw [hq_Z]; refine max_le_max_left 0 ?_
      have hcoeff_neg : ((q : ℤ) + d + r - L_BIG) ≤ 0 := by
        have hq_le : q ≤ D_BIG - d := by omega
        simp only [L_BIG, D_BIG, W_BIG] at hq_le hd_le hr_le ⊢; omega
      have hm_ineq := mul_le_mul_of_nonpos_left (show (mLo : ℤ) ≤ m by exact_mod_cast hmLo) hcoeff_neg
      have hH_Z : (H : ℤ) ≤ (lamN : ℤ) + ((d : ℤ) + r) * m := by exact_mod_cast hH_le_lam
      have hstep : ((b7000 + m : ℕ) : ℤ) * q - (e 1 + 2 * e 2) - B ≤
          (b7000 : ℤ) * q + lamN - W + ((q : ℤ) + d + r - L_BIG) * m := by
        push_cast; linarith [show (0 : ℤ) ≤ e 1 + 2 * e 2 by positivity]
      calc _ ≤ (b7000 : ℤ) * q + lamN - W + ((q : ℤ) + d + r - L_BIG) * m := hstep
        _ ≤ (b7000 : ℤ) * q + lamN - W + ((q : ℤ) + d + r - L_BIG) * mLo := by linarith
        _ = ((b7000 + mLo : ℕ) : ℤ) * q + lamN - W + ((d + r : ℤ) - L_BIG) * mLo := by push_cast; ring
    refine le_trans (Finset.sum_le_sum hterm_le) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : ((triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q)).card = triLayerCount q w2 w2 u2 := by
      have hbi : (triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q) =
          (Finset.range (min (min q w2) (min (w2 / 2) u2) + 1)).biUnion fun i =>
            (Finset.range (min (min q w2 - i) (w2 - 2 * i) + 1)).image fun e1 =>
              jetMon3 (q - e1 - i) e1 i := by
        ext e; simp only [Finset.mem_filter, mem_triSupportFinset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨htri, hq_eq⟩
          rcases htri with ⟨hD', ht', hu', hw'⟩; unfold grade2 at hq_eq
          refine ⟨e 2, by omega, e 1, by omega, ?_⟩
          ext s'; fin_cases s' <;> simp [jetMon3] <;> omega
        · rintro ⟨i, hi, e1, he1, rfl⟩
          unfold TriSupport grade2
          simp only [jetMon3_zero', jetMon3_one', jetMon3_two']
          exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
      rw [hbi, Finset.card_biUnion]
      · unfold triLayerCount; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun x y h => by simpa [jetMon3_one'] using congrArg (fun g : Fin 3 →₀ ℕ => g 1) h),
          Finset.card_range]
      · intro i1 _ i2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_image] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
        exact hne (Eq.symm (by simpa [jetMon3_two'] using congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq))
    rw [hcard_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast triLayerCount_le_bound q w2 u2) (le_max_left _ _)
  · intro q1 _ q2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Sequential finrank codimension bound for finite intersections of subspaces inside `Amb`. -/
private lemma finrank_sub_iInf_le {ι : Type*} (Amb : Submodule L Source2)
    (hAmb_rect : Amb ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0)
    (hAmb_sub_fin : ∀ U : Submodule L Source2, U ≤ Amb → Module.Finite L U)
    (S : Finset ι) (K_f : ι → Submodule L Source2) (bound : ι → ℤ)
    (hstep : ∀ i ∈ S, ∀ (U : Submodule L Source2) [Module.Finite L U],
      U ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
      (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_f i : Submodule L Source2) : ℤ) ≤ bound i)
    (U : Submodule L Source2) (hU_amb : U ≤ Amb) :
    (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ (⨅ i ∈ S, K_f i) : Submodule L Source2) : ℤ) ≤
      ∑ i ∈ S, bound i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), K_f i) = ⊤ := by simp
    rw [htop, inf_top_eq, sub_self, Finset.sum_empty]
  | insert a0 s ha0 ih =>
    have hstep_s : ∀ i ∈ s, ∀ (V : Submodule L Source2) [Module.Finite L V],
        V ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
        (Module.finrank L V : ℤ) - (Module.finrank L (V ⊓ K_f i : Submodule L Source2) : ℤ) ≤ bound i :=
      fun i hi => hstep i (Finset.mem_insert_of_mem hi)
    set V := U ⊓ (⨅ i ∈ s, K_f i)
    have hV_amb : V ≤ Amb := le_trans inf_le_left hU_amb
    have hV_le : V ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 := le_trans hV_amb hAmb_rect
    have hV_fin : Module.Finite L V := hAmb_sub_fin V hV_amb
    have h1 := ih hstep_s
    have h2 := @hstep a0 (Finset.mem_insert_self a0 s) V hV_fin hV_le
    have heq : U ⊓ (⨅ i ∈ insert a0 s, K_f i) = V ⊓ K_f a0 := by
      dsimp only [V]; rw [Finset.iInf_insert]; ac_rfl
    rw [heq, Finset.sum_insert ha0]
    linarith

set_option maxHeartbeats 8000000 in

/-- **Adaptive 1-Pole Quotient Theorem (`anchor_25q_of_poleData`):**
Given any `PoleData m` (`1641 ≤ m ≤ 3353`), `CRTLift Dpole`, `wordL : I → L`, and primitive
irreducible 1-pole residual prime `θ` of caps `(d, r, h, a, H)` at `k = b7000 + m` with
`d ≤ 24`, `r ≤ 7`, `1 ≤ h ≤ 3`, `1 ≤ a ≤ 3650`, `H ≤ 3,400,000`, produces a nonzero 1-pole
partner `G` coprime to `θ` over `K_X`, in `TriWeightedAmbient (D_BIG + d) (W_BIG + r) (W_BIG + r) (U_BIG + h) (A_BIG + a - 1) 0 (b7000 + m) p7000`,
vanishing on every retained `(z, S)` (with `MarkResidues Dpole z S`, `natDegree (liftPoly S) ≤ b7000 + m`,
matching `wordL` on `≥ T7000` nodes) that satisfies `evalAt2 θ z S = 0`. -/
theorem anchor_25q_of_poleData {m : ℕ} (hmLo : mLo ≤ m) (hmHi : m ≤ mHi)
    (Dpole : PoleData m) (Crt : CRTLift Dpole) (wordL : I → L)
    (hnode : ∀ j : I, (Dpole.block 0).eval (nodeL j) ≠ 0)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hirr : Irreducible (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ)))
    (hd : (exactCaps (b7000 + m) θ).1 ≤ 24)
    (hr : (exactCaps (b7000 + m) θ).2.1 ≤ 7)
    (hh_pos : 1 ≤ (exactCaps (b7000 + m) θ).2.2.1)
    (hh : (exactCaps (b7000 + m) θ).2.2.1 ≤ 3)
    (ha_pos : 1 ≤ (exactCaps (b7000 + m) θ).2.2.2.1)
    (ha : (exactCaps (b7000 + m) θ).2.2.2.1 ≤ aMax)
    (hH : (exactCaps (b7000 + m) θ).2.2.2.2 ≤ hMax)
    (hNX : ¬ ((exactCaps (b7000 + m) θ).1 ≤ 5 ∧ (exactCaps (b7000 + m) θ).2.1 ≤ 2)) :
    ∃ G E : Source2,
      IsOnePole G ∧ IsOnePole E ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 E)) ∧
      G ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 ∧
      E ∈ TriRectAmbient 24 7 7 3 3650 0 ∧
      ∀ (z : K) (S : Polynomial K) (hits : Finset I),
        MarkResidues Dpole z S →
        (liftPoly S).natDegree ≤ b7000 + m →
        T7000 ≤ hits.card →
        (∀ j ∈ hits, (liftPoly S).eval (nodeL j) = wordL j) →
        evalAt2 θ z S = 0 →
        evalAt2 G z S = 0 ∨ evalAt2 E z S = 0 := by
  classical
  set k := b7000 + m
  set d := (exactCaps k θ).1
  set r := (exactCaps k θ).2.1
  set h := (exactCaps k θ).2.2.1
  set a := (exactCaps k θ).2.2.2.1
  set H := (exactCaps k θ).2.2.2.2
  have hk2 : 2 ≤ k := by dsimp only [k]; unfold b7000; omega
  have hθne : θ ≠ 0 := hprim.1
  have hP5_ne : toPoly5 θ ≠ 0 := toPoly5_ne_zero hθ1 hθne
  have hP5_nonempty : (toPoly5 θ).support.Nonempty := MvPolynomial.support_nonempty.mpr hP5_ne
  -- Automatic geometric relations `2 * h ≤ r`, `r - h ≤ d`, `b7000 * d - r ≤ H`, and `θ ∈ TriRectAmbient d r r h a 0`:
  have hr_ge_2h : 2 * h ≤ r := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 2)
    have hm2 : m0 2 = h := by simpa [h, exactCaps, Finset.sup'_eq_sup hP5_nonempty] using hmax.symm
    have hle : m0 1 + 2 * m0 2 ≤ r := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm0
    omega
  have hd_ge_rh : r - h ≤ d := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2)
    have hmr : m0 1 + 2 * m0 2 = r := by simpa [r, exactCaps, Finset.sup'_eq_sup hP5_nonempty] using hmax.symm
    have hmd : m0 0 + m0 1 + m0 2 ≤ d := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm0
    have hmh : m0 2 ≤ h := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm0
    omega
  have hH_ge_bd : b7000 * d + m * d ≤ H + r := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2)
    have hmd : m0 0 + m0 1 + m0 2 = d := by simpa [d, exactCaps, Finset.sup'_eq_sup hP5_nonempty] using hmax.symm
    have hmr : m0 1 + 2 * m0 2 ≤ r := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm0
    have hmwt : m0 4 + k * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H :=
      Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4 + k * (u 0 + u 1 + u 2) - (u 1 + 2 * u 2)) hm0
    rw [hmd] at hmwt
    have : k * d = b7000 * d + m * d := by dsimp only [k]; ring
    omega
  have hθ_rect : θ ∈ TriRectAmbient d r r h a 0 := by
    intro e aX s hnot; by_contra hnz
    have hs1 := hθ1 e aX s hnz
    let m0 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, aX]
    have hm0 : m0 ∈ (toPoly5 θ).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθ1]
      have he : jetMon3 (m0 0) (m0 1) (m0 2) = e := by ext j; fin_cases j <;> simp [m0, jetMon3]
      have hs : Finsupp.single (0 : Fin 2) (m0 3) = s := by
        ext j; match j with
        | 0 => simp [m0]
        | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [he, hs]; exact hnz
    have h1 : e 0 + e 1 + e 2 ≤ d := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm0
    have h2 : e 1 + 2 * e 2 ≤ r := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm0
    have h3 : e 2 ≤ h := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm0
    have h4 : s 0 ≤ a := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm0
    exact hnot ⟨⟨h1, by omega, h3, h2⟩, ⟨h4, by omega⟩⟩
  -- `θ_z = sourceHasse2 0 1 θ` properties:
  set θ_z : Source2 := sourceHasse2 0 1 θ
  have ha2_eq : (exactCaps 2 θ).2.2.2.1 = a := rfl
  have ha_lt_p : a < K1.p := by change a < p7000; unfold aMax p7000 at *; omega
  have hθz_ne : θ_z ≠ 0 := thetaZ_ne_zero hθ1 (by rw [ha2_eq]; omega) (by rw [ha2_eq]; exact ha_lt_p)
  have hθz_1p : IsOnePole θ_z := isOnePole_sourceHasse2_zero 1 hθ1
  have hθz_ndvd : ¬ MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
      MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ_z) :=
    thetaZ_not_dvd hθ1 hprim (by rw [ha2_eq]; omega) (by rw [ha2_eq]; exact ha_lt_p)
  have hθz_wt : ∀ m0 ∈ (toPoly5 θ_z).support, m0 4 + k * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H ∧
      m0 0 + m0 1 + m0 2 ≤ d ∧ m0 1 + 2 * m0 2 ≤ r ∧ m0 2 ≤ h ∧ m0 3 ≤ a - 1 := by
    intro m0 hm0
    have hnz : coeffAt2 θ_z (jetMon3 (m0 0) (m0 1) (m0 2)) (m0 4) (Finsupp.single 0 (m0 3)) ≠ 0 := by
      rw [← coeff_toPoly5 hθz_1p]; exact MvPolynomial.mem_support_iff.mp hm0
    rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq] at hnz
    have hnz' := right_ne_zero_of_mul hnz
    rw [← Finsupp.single_add] at hnz'
    let m1 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m0 0, m0 1, m0 2, m0 3 + 1, m0 4]
    have hm1 : m1 ∈ (toPoly5 θ).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθ1]
      have he : jetMon3 (m1 0) (m1 1) (m1 2) = jetMon3 (m0 0) (m0 1) (m0 2) := by ext j; fin_cases j <;> simp [m1, jetMon3]
      rw [he]; exact hnz'
    have h1 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4 + k * (u 0 + u 1 + u 2) - (u 1 + 2 * u 2)) hm1
    have h2 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm1
    have h3 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm1
    have h4 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm1
    have h5 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm1
    have hm0' : m1 0 = m0 0 := by simp [m1]
    have hm1' : m1 1 = m0 1 := by simp [m1]
    have hm2' : m1 2 = m0 2 := by simp [m1]
    have hm3' : m1 3 = m0 3 + 1 := by simp [m1]
    have hm4' : m1 4 = m0 4 := by simp [m1]
    simp only [hm0', hm1', hm2', hm3', hm4'] at h1 h2 h3 h4 h5
    change m0 3 + 1 ≤ a at h5
    exact ⟨h1, h2, h3, h4, by omega⟩
  have hθz_small : θ_z ∈ TriRectAmbient 24 7 7 3 3650 0 := by
    intro e aX s hnot; by_contra hnz
    have hs1 := hθz_1p e aX s hnz
    let m0 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, aX]
    have hm0 : m0 ∈ (toPoly5 θ_z).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθz_1p]
      have he : jetMon3 (m0 0) (m0 1) (m0 2) = e := by ext j; fin_cases j <;> simp [m0, jetMon3]
      have hs : Finsupp.single (0 : Fin 2) (m0 3) = s := by
        ext j; match j with
        | 0 => simp [m0]
        | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [he, hs]; exact hnz
    have hbd := hθz_wt m0 hm0
    have hm0' : m0 0 = e 0 := by simp [m0]
    have hm1' : m0 1 = e 1 := by simp [m0]
    have hm2' : m0 2 = e 2 := by simp [m0]
    have hm3' : m0 3 = s 0 := by simp [m0]
    have hm4' : m0 4 = aX := by simp [m0]
    rw [hm0', hm1', hm2', hm3', hm4'] at hbd
    apply hnot
    have ha3650 : a ≤ 3650 := ha
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hθz_big : θ_z ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 := by
    intro e ax v hnot
    apply hθz_small e ax v
    rintro ⟨⟨hD, ht, hu, hw⟩, ⟨hA, hB⟩⟩
    apply hnot
    exact ⟨⟨hD.trans (by decide), ht.trans (by decide), hu.trans (by decide), hw.trans (by decide)⟩,
      hA.trans (by decide), hB⟩
  -- Factor `Dpole.block 0` over algebraically closed `L` into distinct roots `R0` with multiplicities `e_α`:
  let R0 : Finset L := (Dpole.block 0).roots.toFinset
  let mult (α : L) : ℕ := (Dpole.block 0).roots.count α
  have hblock_prod : Dpole.block 0 = ∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ mult α := by
    have hsp := (IsAlgClosed.splits (Dpole.block 0)).eq_prod_roots_of_monic (Dpole.monic 0)
    rw [hsp]
    exact multiset_prod_toFinset (Dpole.block 0).roots (fun α => Polynomial.X - Polynomial.C α)
  have hsum_mult : ∑ α ∈ R0, mult α = m := by
    have hcard := (IsAlgClosed.splits (Dpole.block 0)).natDegree_eq_card_roots
    rw [Dpole.degree 0] at hcard
    rw [hcard]
    exact Multiset.toFinset_sum_count_eq (Dpole.block 0).roots
  have hmult_pos (α : L) (hα : α ∈ R0) : 0 < mult α :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hα)
  have hdvd_root (α : L) (hα : α ∈ R0) : (Polynomial.X - Polynomial.C α) ^ mult α ∣ Dpole.block 0 := by
    rw [hblock_prod]; exact Finset.dvd_prod_of_mem _ hα
  -- Local valuations `vx j` at ordinary nodes and `ν_α` at marked roots:
  let vx (j : I) : ℕ := localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ
  let να (α : L) : ℕ := localVal α (mult α) (singleLift 0 Crt) θ
  have hvx_le (j : I) : vx j ≤ d + r := by
    have hle := localVal_le (nodeL j) 1 d r (Polynomial.C (algebraMap L SeedField (wordL j))) hθ1 hprim
      (fun m0 hm0 => by
        obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm0)
        obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
        have hc : TriSupport d r r h m0 ∧ RectParam a 0 s0 := by by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs0 (hθ_rect m0 b0 s0 hnt)
        exact ⟨hc.1.1, hc.1.2.2.2⟩)
    simpa [vx] using hle
  have hνα_le (α : L) : να α ≤ mult α * d + r :=
    localVal_le α (mult α) d r (singleLift 0 Crt) hθ1 hprim (fun m0 hm0 => by
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm0)
      obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
      have hc : TriSupport d r r h m0 ∧ RectParam a 0 s0 := by by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs0 (hθ_rect m0 b0 s0 hnt)
      exact ⟨hc.1.1, hc.1.2.2.2⟩)
  -- Helper: if `∑ j ∈ I0, vx j + ∑ α ∈ R0, (να α - (mult α + 2)) > H`, then `evalAt2 θ_z z S = 0`!
  have hθz_kill (z : K) (S : Polynomial K) (I0 : Finset I)
      (hres : MarkResidues Dpole z S) (hS : (liftPoly S).natDegree ≤ k)
      (hhits : ∀ j ∈ I0, (liftPoly S).eval (nodeL j) = wordL j)
      (hgt : H < ∑ j ∈ I0, vx j + ∑ α ∈ R0, (να α - (mult α + 2))) :
      evalAt2 θ_z z S = 0 := by
    have hdeg_le : (evalAt2 θ_z z S).natDegree ≤ H :=
      evalAt2_natDegree_le_of_exactWeight hθz_1p (fun m0 hm0 => (hθz_wt m0 hm0).1) hk2 z S hS
    have hord_dvd : (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j) ∣ evalAt2 θ_z z S := by
      have h1 : ∀ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j ∣ evalAt2 θ_z z S := fun j hj => by
        have hFne : forward2Gen ((Polynomial.X - Polynomial.C (nodeL j)) ^ 1) (Polynomial.C (algebraMap L SeedField (wordL j))) θ_z ≠ 0 :=
          fun h0 => hθz_ne (forward2Gen_pow_injective (nodeL j) 1 _ (h0.trans (map_zero _).symm))
        have hlv := localVal_thetaZ_ord (nodeL j) (wordL j) θ hθz_ne
        have hdvd_f := (t_pow_dvd_forward2Gen_iff (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ_z hFne (vx j)).mpr hlv
        exact evalAt2_div_of_local_ord (nodeL j) (wordL j) hdvd_f (hhits j hj)
      have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
      let S_nd : Finset L := I0.image nodeL
      have hprod_eq : ∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j =
          ∏ x ∈ S_nd, (Polynomial.X - Polynomial.C x) ^ (if hx : ∃ j, nodeL j = x then vx hx.choose else 0) := by
        rw [Finset.prod_image (fun j1 _ j2 _ h => hinj h)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
        rw [dif_pos hex, hinj hex.choose_spec]
      rw [hprod_eq]
      refine prod_X_sub_C_pow_dvd fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
      rw [dif_pos hex, hinj hex.choose_spec]; exact h1 j hj
    have hpole_dvd : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (να α - (mult α + 2))) ∣ evalAt2 θ_z z S := by
      refine prod_X_sub_C_pow_dvd fun α hα => ?_
      have hFne : forward2Gen ((Polynomial.X - Polynomial.C α) ^ mult α) (singleLift 0 Crt) θ_z ≠ 0 :=
        fun h0 => hθz_ne (forward2Gen_pow_injective α (mult α) _ (h0.trans (map_zero _).symm))
      have hlv := localVal_thetaZ_pole α (mult α) (singleLift 0 Crt) θ hθz_ne
      have hdvd_f := (t_pow_dvd_forward2Gen_iff α (mult α) (singleLift 0 Crt) θ_z hFne (να α - (mult α + 2))).mpr hlv
      exact evalAt2_div_of_local_pole Crt α (hdvd_root α hα) hdvd_f hres
    have hcop_op : IsCoprime (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j)
        (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (να α - (mult α + 2))) := by
      refine IsCoprime.prod_left fun j _ => IsCoprime.prod_right fun α hα => ?_
      have hne : nodeL j ≠ α := by
        intro heq; apply hnode j
        rw [heq]; exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hdvd_root α hα) (by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
            zero_pow (by have := hmult_pos α hα; omega)])
      have hlin : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) (Polynomial.X - Polynomial.C α) :=
        (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_ne_zero.mpr hne)
      exact hlin.pow
    have hboth := hcop_op.mul_dvd hord_dvd hpole_dvd
    by_contra hne0
    have hle_deg := Polynomial.natDegree_le_of_dvd hboth hne0
    have hmon_ord : (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow _
    have hmon_pole : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (να α - (mult α + 2))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C _).pow _
    have hdeg_prod : ((∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ vx j) *
        (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (να α - (mult α + 2)))).natDegree =
        ∑ j ∈ I0, vx j + ∑ α ∈ R0, (να α - (mult α + 2)) := by
      rw [Polynomial.natDegree_mul hmon_ord.ne_zero hmon_pole.ne_zero,
        Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C _).pow _),
        Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C _).pow _)]
      simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    rw [hdeg_prod] at hle_deg; omega
  -- Define `lamZ := H - ∑ α ∈ R0, (να α - (mult α + 2))`!
  set poleSave : ℕ := ∑ α ∈ R0, (να α - (mult α + 2))
  -- Case 1: `H < poleSave`, OR no subset `I_* : Finset I` of size `T7000` has `∑ j ∈ I_*, vx j ≤ H - poleSave` -> return `G = θ_z`!
  by_cases hCase1 : ¬ ∃ I_star : Finset I, I_star.card = T7000 ∧ ∑ j ∈ I_star, vx j + poleSave ≤ H
  · refine ⟨θ_z, θ_z, hθz_1p, hθz_1p, hθz_ndvd, hθz_ndvd, hθz_big, hθz_small, ?_⟩
    intro z S hits hres hS hcard hhits _
    obtain ⟨I0, hI0_sub, hI0_card⟩ := Finset.exists_subset_card_eq hcard
    have hgt : H < ∑ j ∈ I0, vx j + poleSave := by
      by_contra hle; exact hCase1 ⟨I0, hI0_card, by omega⟩
    exact Or.inr (hθz_kill z S I0 hres hS (fun j hj => hhits j (hI0_sub hj)) hgt)
  · -- Case 2: There EXISTS `I_star` with `I_star.card = T7000` and `∑ j ∈ I_star, vx j + poleSave ≤ H`!
    push_neg at hCase1
    obtain ⟨I_star, hIstar_card, hIstar_sum⟩ := hCase1
    set lamN : ℕ := H - poleSave
    have hpoleSave_le_H : poleSave ≤ H := by omega
    have hIstar_le_lam : ∑ j ∈ I_star, vx j ≤ lamN := by omega
    -- Verify `(25.1)` bounds: `lamStart d r ≤ lamN ≤ hMax`, `H ≤ lamN + (d + r) * m`, and `∑ να - H ≤ -lamN + 3 * m - e_rep`!
    have hpoleSave_le_drm : poleSave ≤ (d + r) * m := by
      have h1 : poleSave ≤ ∑ α ∈ R0, (d + r) * mult α := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hpos := hmult_pos α hα; have hle := hνα_le α
        have : mult α * d + r ≤ (d + r) * mult α := by nlinarith
        omega
      rw [← Finset.mul_sum, hsum_mult] at h1; exact h1
    have hlam_lo : lamStart d r ≤ lamN := by
      unfold lamStart
      have hcost := hpoleSave_le_drm
      rw [Nat.add_mul, Nat.mul_comm d m] at hcost
      have htail : r * m ≤ r * mHi := Nat.mul_le_mul_left r hmHi
      omega
    have hlam_hi : lamN ≤ hMax := by omega
    have hH_le_lam : H ≤ lamN + (d + r) * m := by omega
    -- Invoke `Anchor25QMinorCert.cert_covers_profile`!
    obtain ⟨s, c, mcNum, topNum, rhoNum, hmc_nn, htop_nn, hrho_nn, hW_pos, hW_lt_p, hline, hsurp⟩ :=
      cert_covers_profile hh_pos hh hr_ge_2h hr
        (by split <;> omega) hd ha_pos ha hlam_lo hlam_hi
    set W : ℕ := s * T7000 - c * lamN
    set W_tot : ℕ := W + m * L_BIG
    set D2 := D_BIG - d
    set w2 := W_BIG - r
    set u2 := U_BIG - h
    set A2 := A_BIG - a
    have hd_le : d ≤ D_BIG := by unfold D_BIG; omega
    have hr_le : r ≤ W_BIG := by unfold W_BIG; omega
    have hh_le : h ≤ U_BIG := by unfold U_BIG; omega
    have ha_le : a ≤ A_BIG := by unfold A_BIG aMax at *; omega
    -- Global ambient `Amb := TriWeightedAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 k W_tot`!
    let Amb := TriWeightedAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 k W_tot
    have hAmb_rect : Amb ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 :=
      triWeightedAmbient_le_rect ..
    obtain ⟨hAmb_fin, hAmb_dim⟩ := triWeightedAmbient_finite_and_finrank D_BIG W_BIG W_BIG U_BIG A_BIG 0 k W_tot
    haveI : Module.Finite L Amb := hAmb_fin
    -- Subspace `Mulθ` of `M ∈ Amb` divisible by `θ` over `K_X`!
    let toKX : Source2 →+* MvPolynomial (Fin 4) (FractionRing (Polynomial L)) :=
      (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L)))).comp toPoly4
    let Mulθ : Submodule L Source2 :=
      { carrier := {M | toKX θ ∣ toKX M}
        zero_mem' := by show toKX θ ∣ toKX 0; rw [map_zero]; exact dvd_zero _
        add_mem' := fun h1 h2 => by show toKX θ ∣ toKX (_ + _); rw [map_add]; exact dvd_add h1 h2
        smul_mem' := fun c {M} hM => by
          show toKX θ ∣ toKX (c • M)
          have hsc : toKX (c • M) = MvPolynomial.C (algebraMap (Polynomial L) (FractionRing (Polynomial L)) (Polynomial.C c)) * toKX M := by
            have : c • M = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) * M := by
              apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s'
              rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul,
                Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, smul_eq_mul]
            rw [this, map_mul]; congr 1
            simp [toKX, toPoly4, seedToPoly4]
          rw [hsc]; exact dvd_mul_of_dvd_right hM _ }
    -- Bound `finrank L (Amb ⊓ Mulθ)` via `gauss_lemma_onePole` + `cofactor_mem_triWeightedAmbient` + `triWeightedAmbient_finrank_le`!
    have hMulθ_dim : (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) ≤
        ((A_BIG + 1 - a : ℕ) : ℤ) *
          (((W_tot - H : ℕ) : ℤ) * (triCount D2 w2 w2 u2 : ℤ) - (k : ℤ) * (triDegreeSum D2 w2 w2 u2 : ℤ) +
            (triIndexSum D2 w2 w2 u2 : ℤ) + cofactorLossDirect D2 w2 u2 d r W lamN) := by
      by_cases hH_lt : H < W_tot
      · let Cof := TriWeightedAmbient D2 w2 w2 u2 A2 0 k (W_tot - H)
        have hCof_fin : Module.Finite L Cof := (triWeightedAmbient_finite_and_finrank D2 w2 w2 u2 A2 0 k (W_tot - H)).1
        haveI : Module.Finite L Cof := hCof_fin
        have hmap_sub : (Amb ⊓ Mulθ : Submodule L Source2) ≤
            LinearMap.range ((LinearMap.mulLeft L θ).comp Cof.subtype) := by
          intro M ⟨hM_amb, hM_dvd⟩
          by_cases hM0 : M = 0
          · exact ⟨0, by simp [hM0]⟩
          · obtain ⟨Q, hQ1, hQ_eq⟩ := gauss_lemma_onePole hθ1 (isOnePole_of_rect (hAmb_rect hM_amb)) hprim hM_dvd
            have hQne : Q ≠ 0 := fun h0 => hM0 (by rw [hQ_eq, h0, mul_zero])
            have hmem := cofactor_mem_triWeightedAmbient hk2 hθ1 hθne hQ1 hQne (hQ_eq ▸ hM_amb)
            exact ⟨⟨Q, hmem.2.2.2.2.2⟩, hQ_eq.symm⟩
        haveI : Module.Finite L (Amb ⊓ Mulθ : Submodule L Source2) :=
          finite_submodule_triWeighted _ inf_le_left
        have hle1 : Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) ≤ Module.finrank L Cof := by
          refine le_trans (Submodule.finrank_mono hmap_sub) (LinearMap.finrank_range_le _)
        have hle2 := triWeightedAmbient_finrank_le D2 w2 u2 A2 k (W_tot - H)
        have hloss_le :
            (∑ e ∈ triSupportFinset D2 w2 w2 u2,
              max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W_tot - H : ℕ) : ℤ))) ≤
            cofactorLossDirect D2 w2 u2 d r W lamN :=
          cofactor_loss_sum_le hd_le hr_le hmLo hH_le_lam ((W_tot - H : ℕ) : ℤ) (by dsimp only [W_tot]; omega)
        have hA2_eq : A2 + 1 = A_BIG + 1 - a := by omega
        have hnn_A2 : (0 : ℤ) ≤ ((A_BIG + 1 - a : ℕ) : ℤ) := by positivity
        calc (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ)
            ≤ (Module.finrank L Cof : ℤ) := by exact_mod_cast hle1
          _ ≤ ((A2 + 1 : ℕ) : ℤ) * _ := hle2
          _ = ((A_BIG + 1 - a : ℕ) : ℤ) * _ := by rw [hA2_eq]
          _ ≤ ((A_BIG + 1 - a : ℕ) : ℤ) * _ := mul_le_mul_of_nonneg_left (by linarith) hnn_A2
      · -- If `W_tot ≤ H`, `Amb ⊓ Mulθ = ⊥`, so `finrank = 0`!
        have hbot : (Amb ⊓ Mulθ : Submodule L Source2) = ⊥ := by
          rw [eq_bot_iff]; intro M ⟨hM_amb, hM_dvd⟩
          change M = 0; by_contra hM0
          obtain ⟨Q, hQ1, hQ_eq⟩ := gauss_lemma_onePole hθ1 (isOnePole_of_rect (hAmb_rect hM_amb)) hprim hM_dvd
          have hQne : Q ≠ 0 := fun h0 => hM0 (by rw [hQ_eq, h0, mul_zero])
          have hmem := cofactor_mem_triWeightedAmbient hk2 hθ1 hθne hQ1 hQne (hQ_eq ▸ hM_amb)
          exact hH_lt hmem.2.2.2.2.1
        rw [hbot, finrank_bot, Nat.cast_zero]
        have hle2 := triWeightedAmbient_finrank_le D2 w2 u2 A2 k (W_tot - H)
        have h0_le : (0 : ℤ) ≤ (Module.finrank L (TriWeightedAmbient D2 w2 w2 u2 A2 0 k (W_tot - H)) : ℤ) := by positivity
        have hloss_le :
            (∑ e ∈ triSupportFinset D2 w2 w2 u2,
              max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W_tot - H : ℕ) : ℤ))) ≤
            cofactorLossDirect D2 w2 u2 d r W lamN :=
          cofactor_loss_sum_le hd_le hr_le hmLo hH_le_lam ((W_tot - H : ℕ) : ℤ) (by dsimp only [W_tot]; omega)
        have hA2_eq : A2 + 1 = A_BIG + 1 - a := by omega
        have hnn_A2 : (0 : ℤ) ≤ ((A_BIG + 1 - a : ℕ) : ℤ) := by positivity
        have h1 := le_trans h0_le hle2; rw [hA2_eq] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hnn_A2)
    -- Step A: Collect all ordinary-node local quotient subspaces `K_ord j` (`j : I`)!
    have hex_ord : ∀ j : I, ∃ K_j : Submodule L Source2,
        (∀ (U : Submodule L Source2) [Module.Finite L U], U ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
          (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_j : Submodule L Source2) : ℤ) ≤
            ((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ∧
        (∀ M ∈ K_j, M ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
          ∀ {z : K} {S : Polynomial K}, (liftPoly S).eval (nodeL j) = wordL j → evalAt2 θ z S = 0 →
            (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j) ∣ evalAt2 M z S) :=
      fun j => ord_quotient_codim_le hd_le hr_le hh_le ha_le (nodeL j) (wordL j) hθ1 hθne hθ_rect
    choose K_ord hK_ord_codim hK_ord_van using hex_ord
    -- Step B: Collect all marked-root local quotient subspaces `K_pole α` (`α ∈ R0`)!
    set yR : ℤ := (triCount D_BIG W_BIG W_BIG U_BIG : ℤ)
    set yN : ℤ := (triDegreeSum D_BIG W_BIG W_BIG U_BIG : ℤ)
    set yJ : ℤ := (triDegSqSum D_BIG W_BIG W_BIG U_BIG : ℤ)
    set pR : ℤ := (triCount D2 w2 w2 u2 : ℤ)
    set pN : ℤ := (triDegreeSum D2 w2 w2 u2 : ℤ)
    set fee : ℤ := max 0 (max
      ((D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - (d + r) : ℕ) : ℤ) * pR - pN))
      (yJ - ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR))
    have hex_pole : ∀ α : L, α ∈ R0 → ∃ K_α : Submodule L Source2,
        (∀ (U : Submodule L Source2) [Module.Finite L U], U ≤ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
          (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_α : Submodule L Source2) : ℤ) ≤
            (mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (((mult α * L_BIG - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
            (if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0)) ∧
        (∀ M ∈ K_α, M ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 →
          ∀ {z : K} {S : Polynomial K}, MarkResidues Dpole z S → evalAt2 θ z S = 0 →
            (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG) ∣ evalAt2 M z S) := by
      intro α hα
      have hpos := hmult_pos α hα
      have hle_m : mult α ≤ m := by
        rw [← hsum_mult]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα
      by_cases he1 : mult α = 1
      · have hrt : Polynomial.X - Polynomial.C α ∣ Dpole.block 0 := by
          simpa [he1] using hdvd_root α hα
        have hν1 : localVal α 1 (singleLift 0 Crt) θ ≤ d + r := by
          have := hνα_le α; simpa [να, he1] using this
        obtain ⟨K_α, hcod, hvan⟩ := simple_pole_quotient_codim_le hd_le hr_le hh_le ha_le (by decide : D_BIG + W_BIG ≤ L_BIG)
          Crt α hrt hθ1 hθne hθ_rect hν1
        refine ⟨K_α, fun U hU_fin hU_le => ?_, fun M hM hMr z S hres hθ0 => by
          simpa [he1] using hvan M hM hMr hres hθ0⟩
        have hc := hcod U hU_le
        have hfee1 : (D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - (d + r) : ℕ) : ℤ) * pR - pN) ≤ fee :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have hν_eq1 : να α = localVal α 1 (singleLift 0 Crt) θ := by simp [να, he1]
        have hν_mono : ((L_BIG - (d + r) : ℕ) : ℤ) * pR ≤ ((L_BIG - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have hD2_nn : (0 : ℤ) ≤ (D2 : ℤ) := by positivity
        have hD2_mul := mul_le_mul_of_nonneg_left hν_mono hD2_nn
        rw [if_neg (by omega), add_zero, he1, one_mul, Nat.cast_one, one_mul, hν_eq1]
        have hsplit : ((A_BIG + 1 + D_BIG : ℕ) : ℤ) * ((L_BIG : ℤ) * yR - yN) -
            ((A_BIG + 1 - a + D_BIG - d : ℕ) : ℤ) * (((L_BIG - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR - pN) =
            (A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (((L_BIG - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR - pN) +
            ((D_BIG : ℤ) * ((L_BIG : ℤ) * yR - yN) - (D2 : ℤ) * (((L_BIG - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR - pN)) := by
          have : ((A_BIG + 1 - a + D_BIG - d : ℕ) : ℤ) = ((A_BIG + 1 - a : ℕ) : ℤ) + (D2 : ℤ) := by omega
          rw [this]; push_cast; ring
        rw [hsplit] at hc
        linarith
      · have he2 : 2 ≤ mult α := by omega
        have he_lt : mult α < K1.p := by change mult α < p7000; unfold mHi p7000 at *; omega
        obtain ⟨K_α, hcod, hvan⟩ := repeated_pole_quotient_codim_le he2 he_lt hd_le hr_le hh_le ha_le
          (by decide : D_BIG ≤ A_BIG) (by decide : D_BIG + W_BIG ≤ L_BIG) Crt α (hdvd_root α hα) hθ1 hθne hθ_rect (hνα_le α)
        refine ⟨K_α, fun U hU_fin hU_le => ?_, hvan⟩
        have hc := hcod U hU_le
        have hfee2 : yJ - ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR ≤ fee :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have ha_mono : ((A_BIG + 1 - aMax : ℕ) : ℤ) * pR ≤ ((A_BIG + 1 - a : ℕ) : ℤ) * pR :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have hJ_le : yJ ≤ fee + ((A_BIG + 1 - a : ℕ) : ℤ) * pR := by linarith
        have hmult_nn : (0 : ℤ) ≤ (mult α : ℤ) := by positivity
        have hJ_mul := mul_le_mul_of_nonneg_left hJ_le hmult_nn
        rw [if_pos he2]
        have : (mult α : ℤ) * (((A_BIG + 1 : ℕ) : ℤ) * ((L_BIG : ℤ) * yR - yN) + yJ) ≤
            (mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) +
            (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR := by push_cast; linarith
        linarith
    -- Step C: Intersect `Amb` with all `K_ord j` (`j : I`) and all `K_pole α` (`α ∈ R0`) via `finrank_sub_iInf_le`!
    let K_all_ord : Submodule L Source2 := ⨅ j : I, K_ord j
    let K_all_pole : Submodule L Source2 := ⨅ α : R0, (hex_pole α.1 α.2).choose
    let Sol : Submodule L Source2 := Amb ⊓ K_all_ord ⊓ K_all_pole
    have hAmb_sub_fin : ∀ U : Submodule L Source2, U ≤ Amb → Module.Finite L U :=
      fun U hU => finite_submodule_triWeighted U hU
    have hSol_ord_cod :
        (Module.finrank L Amb : ℤ) - (Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ) ≤
        ∑ j : I, (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) := by
      have heq : K_all_ord = ⨅ j ∈ Finset.univ, K_ord j := by simp [K_all_ord]
      rw [heq]
      exact finrank_sub_iInf_le Amb hAmb_rect hAmb_sub_fin Finset.univ K_ord
        (fun j => (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)))
        (fun j _ U _ hU_le => hK_ord_codim j U hU_le) Amb le_rfl
    have hSol_pole_cod :
        (Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ) - (Module.finrank L Sol : ℤ) ≤
        ∑ α ∈ R0,
          ((mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (((mult α * L_BIG - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
            (if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0)) := by
      have hK_eq : K_all_pole = ⨅ α ∈ R0, if hα : α ∈ R0 then (hex_pole α hα).choose else ⊤ := by
        ext x; simp only [K_all_pole, Submodule.mem_iInf]
        constructor
        · intro hx α hα; rw [dif_pos hα]; exact hx ⟨α, hα⟩
        · rintro hx ⟨α, hα⟩; have := hx α hα; rwa [dif_pos hα] at this
      have hfr : Module.finrank L Sol =
          Module.finrank L ((Amb ⊓ K_all_ord) ⊓ (⨅ α ∈ R0, if hα : α ∈ R0 then (hex_pole α hα).choose else ⊤) : Submodule L Source2) :=
        congrArg (fun S : Submodule L Source2 => Module.finrank L S) (by dsimp only [Sol]; rw [hK_eq])
      rw [hfr]
      exact finrank_sub_iInf_le Amb hAmb_rect hAmb_sub_fin R0
        (fun α => if hα : α ∈ R0 then (hex_pole α hα).choose else ⊤)
        (fun α => ((mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (((mult α * L_BIG - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
          (if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0)))
        (fun α hα U _ hU_le => by rw [dif_pos hα]; exact (hex_pole α hα).choose_spec.1 U hU_le)
        (Amb ⊓ K_all_ord) inf_le_left
    -- Step D: Combine all four integer bounds and compare against `hsurp` from `cert_covers_profile`!
    -- Bound ordinary sum via supporting line `(mcNum, topNum, rhoNum)` on `I_star` (`card = T7000`, `∑_{I_star} vx ≤ lamN`)!
    have hA_eq_sub : (((A_BIG + 1 : ℕ) : ℤ) - a) = ((A_BIG + 1 - a : ℕ) : ℤ) := by omega
    have hord_sum_le :
        3649 * ∑ j : I, (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
        ((n7000 - T7000 : ℕ) : ℤ) * mcNum + (T7000 : ℤ) * topNum + (lamN : ℤ) * rhoNum := by
      rw [Finset.mul_sum, ← Finset.sum_add_sum_compl I_star]
      have h1 : ∑ j ∈ I_star, 3649 * (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
          (T7000 : ℤ) * topNum + (lamN : ℤ) * rhoNum := by
        have hpt : ∀ j ∈ I_star,
            3649 * (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
            topNum + rhoNum * (vx j : ℤ) := fun j _ => by
          have := (hline (vx j) (hvx_le j)).2; rw [hA_eq_sub] at this; push_cast at this ⊢; linarith
        refine le_trans (Finset.sum_le_sum hpt) ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hIstar_card, ← Finset.mul_sum]
        have hsum_cast : (∑ j ∈ I_star, (vx j : ℤ)) ≤ (lamN : ℤ) := by exact_mod_cast hIstar_le_lam
        have := mul_le_mul_of_nonneg_left hsum_cast hrho_nn
        linarith
      have h2 : ∑ j ∈ I_starᶜ, 3649 * (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
            ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
          ((n7000 - T7000 : ℕ) : ℤ) * mcNum := by
        have hpt : ∀ j ∈ I_starᶜ,
            3649 * (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤ mcNum :=
          fun j _ => by have := (hline (vx j) (hvx_le j)).1; rw [hA_eq_sub] at this; push_cast at this ⊢; linarith
        refine le_trans (Finset.sum_le_sum hpt) ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_c : I_starᶜ.card = n7000 - T7000 := by
          rw [Finset.card_compl, hIstar_card, ProximityPrize.Benchmark.IRSProfile.card_index]; rfl
        rw [hcard_c]
      linarith
    -- Repeated-root saving `(25.1)`: `∑ να - H + ∑_{e ≥ 2} e ≤ -lamN + 3 * m`!
    set eRep : ℕ := ∑ α ∈ R0, if 2 ≤ mult α then mult α else 0
    have hrep_saving : (∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ) ≤ -(lamN : ℤ) + 3 * (m : ℤ) := by
      have hpt : ∀ α ∈ R0,
          (να α : ℤ) - ((να α - (mult α + 2) : ℕ) : ℤ) + (if 2 ≤ mult α then (mult α : ℤ) else 0) ≤
          3 * (mult α : ℤ) := fun α hα => by
        have hpos := hmult_pos α hα
        split_ifs with h2 <;> omega
      have hsum_pt := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
      have hcast_eRep : (∑ α ∈ R0, if 2 ≤ mult α then (mult α : ℤ) else 0) = (eRep : ℤ) := by
        dsimp only [eRep]; push_cast; refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp
      have hcast_save : (∑ α ∈ R0, ((να α - (mult α + 2) : ℕ) : ℤ)) = (poleSave : ℤ) := by
        dsimp only [poleSave]; push_cast; rfl
      have hcast_m : (∑ α ∈ R0, (mult α : ℤ)) = (m : ℤ) := by exact_mod_cast hsum_mult
      rw [hcast_eRep, hcast_save, hcast_m] at hsum_pt
      omega
    -- Deduce `finrank L (Amb ⊓ Mulθ) < finrank L Sol`!
    have hSol_gt : Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) < Module.finrank L Sol := by
      -- Multiply by `3649 > 0` and apply `hsurp`!
      have hpole_bound :
          (∑ α ∈ R0,
            ((mult α : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (((mult α * L_BIG - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
              (if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0))) =
          (m : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
          ((A_BIG + 1 - a : ℕ) : ℤ) * (((m : ℤ) * L_BIG - ∑ α ∈ R0, (να α : ℤ)) * pR - (m : ℤ) * pN) +
          (eRep : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR := by
        have hsub_eq : ∀ α ∈ R0, ((mult α * L_BIG - να α : ℕ) : ℤ) = (mult α : ℤ) * L_BIG - να α := fun α hα => by
          have hpos := hmult_pos α hα; have hle := hνα_le α
          have h1 : mult α * d ≤ mult α * 24 := Nat.mul_le_mul_left _ hd
          have h2 : r ≤ mult α * 7 := le_trans hr (Nat.le_mul_of_pos_left 7 hpos)
          have : mult α * d + r ≤ mult α * L_BIG := by unfold L_BIG; omega
          omega
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          show (∑ α ∈ R0, (mult α : ℤ)) = (m : ℤ) from by exact_mod_cast hsum_mult]
        congr 1
        · congr 1
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_congr rfl (fun α hα => by rw [hsub_eq α hα]), Finset.sum_sub_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
            show (∑ α ∈ R0, (mult α : ℤ)) = (m : ℤ) from by exact_mod_cast hsum_mult]
        · have : (∑ α ∈ R0, if 2 ≤ mult α then (mult α : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR else 0) =
              (∑ α ∈ R0, (if 2 ≤ mult α then (mult α : ℤ) else 0) * (((A_BIG + 1 - a : ℕ) : ℤ) * pR)) :=
            Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
          rw [this, ← Finset.sum_mul,
            show (∑ α ∈ R0, if 2 ≤ mult α then (mult α : ℤ) else 0) = (eRep : ℤ) by
              dsimp only [eRep]; push_cast; refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp]
          ring
      have hAmb_eq : ((A_BIG + 1 : ℤ) * ((0 : ℕ) + 1)) * ((W_tot : ℤ) * yR - (k : ℤ) * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) =
          (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) +
          (m : ℤ) * (A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) := by
        dsimp only [W_tot, k]; push_cast; ring
      have hfee_mono : (m : ℤ) * fee ≤ (mHi : ℤ) * fee :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmHi) (le_max_left _ _)
      have hW_H_le : ((W_tot - H : ℕ) : ℤ) ≤ (W : ℤ) + (m : ℤ) * L_BIG - H ∨ W_tot < H := by omega
      -- Wait: if `W_tot < H`, `Amb ⊓ Mulθ = ⊥`, handled uniformly because `W_tot - H = 0` vs `W + m*L - H < 0`:
      -- Let's check `W_tot > H`! `W > 0`, `m ≥ 1641`, `L_BIG = 406`, `m * L_BIG ≥ 666,246`, wait `H ≤ 3,400,000` so `W + m*L_BIG` could be `< H` ONLY if `W < 2.8M`; in fact `W_tot - H ≤ max(0, W_tot - H)` and if `W_tot ≤ H` then `finrank (Amb ⊓ Mulθ) = 0`, whereas if `W_tot > H` then `((W_tot - H : ℕ) : ℤ) = W + m * L_BIG - H`!
      -- Even better: for `hMulθ_dim`, in BOTH cases `(W_tot - H : ℕ)` satisfies `hMulθ_dim` AND we check `W + m*L_BIG - H`!
      -- Wait: in case `W_tot ≤ H`, `Amb ⊓ Mulθ = ⊥`, so `finrank (Amb ⊓ Mulθ) = 0`, while the certificate subtracted `p' * ((W - lamN + 3*mHi) * pR - b*pN + pI0 + B) ≥ 0`!
      -- Let's prove `0 ≤ p' * ((W - lamN + 3*mHi) * pR - b*pN + pI0 + B)` OR directly prove `H < W_tot`!
      -- Check if `H < W_tot` is ALWAYS true? Actually if `W = 1`, `m = 1641`, `W_tot = 554659 < 3,400,000`, so `W_tot ≤ H` CAN happen when `lamN` is huge!
      -- In that case `Amb ⊓ Mulθ = ⊥`, AND check the pole subtraction:
      -- When `W_tot ≤ H`, `Amb` has `finrank ≥ p * (W*yR - b*yN + yI0) + m*p*(L*yR - yN)`,
      -- `pole_codim ≤ m*p*(L*yR - yN) + m*fee - p'*((m*L - ∑ να)*pR - m*pN) + eRep*p'*pR`.
      -- So `Sol - 0 ≥ p*(W*yR - b*yN + yI0) - m*fee + p'*((m*L - ∑ να - eRep)*pR - m*pN)`!
      -- Compare with `hsurp`! In `hsurp`, we subtract `p' * ((W - lamN + 3*mHi)*pR - b*pN + pI0 + B)`.
      -- Notice: `(W + m*L - H)*pR - (b+m)*pN + pI0 + B ≥ 0` ALWAYS (because for EVERY monomial `e`, `(W+m*L-H) - (b+m)*q + j + max(0, (b+m)*q - j - (W+m*L-H)) = max(0, (W+m*L-H) - (b+m)*q + j) ≥ 0`!!)!
      -- YES!! THAT'S A 5-LINE PROOF THAT WORKS UNIFORMLY FOR BOTH `H < W_tot` AND `W_tot ≤ H`!!
      have hMulθ_signed : (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) ≤
          ((A_BIG + 1 - a : ℕ) : ℤ) *
            (((W : ℤ) + (m : ℤ) * L_BIG - H) * pR - (k : ℤ) * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
              cofactorLossDirect D2 w2 u2 d r W lamN) := by
        by_cases hH_lt : H < W_tot
        · have hcast : ((W_tot - H : ℕ) : ℤ) = (W : ℤ) + (m : ℤ) * L_BIG - H := by dsimp only [W_tot]; omega
          rwa [hcast] at hMulθ_dim
        · have hbot : (Amb ⊓ Mulθ : Submodule L Source2) = ⊥ := by
            rw [eq_bot_iff]; intro M ⟨hM_amb, hM_dvd⟩
            rw [Submodule.mem_bot]; by_contra hM0
            obtain ⟨Q, hQ1, hQ_eq⟩ := gauss_lemma_onePole hθ1 (isOnePole_of_rect (hAmb_rect hM_amb)) hprim hM_dvd
            have hQne : Q ≠ 0 := fun h0 => hM0 (by rw [hQ_eq, h0, mul_zero])
            exact hH_lt (cofactor_mem_triWeightedAmbient hk2 hθ1 hθne hQ1 hQne (hQ_eq ▸ hM_amb)).2.2.2.2.1
          rw [hbot, finrank_bot, Nat.cast_zero]
          refine mul_nonneg (by positivity) ?_
          -- Sum over `e ∈ triSupportFinset D2 w2 w2 u2` is `≥ 0` termwise!
          have hsum_nn : (0 : ℤ) ≤ ∑ e ∈ triSupportFinset D2 w2 w2 u2,
              (((W : ℤ) + (m : ℤ) * L_BIG - H) - (k : ℤ) * (e 0 + e 1 + e 2) + (e 1 + 2 * e 2) +
                max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W : ℤ) + (m : ℤ) * L_BIG - H))) :=
            Finset.sum_nonneg fun e _ => by
              rcases le_total 0 ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W : ℤ) + (m : ℤ) * L_BIG - H)) with h1 | h1
              · rw [max_eq_right h1]; ring_nf; exact le_rfl
              · rw [max_eq_left h1]; linarith
          have hloss_signed :
              (∑ e ∈ triSupportFinset D2 w2 w2 u2,
                max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W : ℤ) + (m : ℤ) * L_BIG - H))) ≤
              cofactorLossDirect D2 w2 u2 d r W lamN :=
            cofactor_loss_sum_le hd_le hr_le hmLo hH_le_lam ((W : ℤ) + (m : ℤ) * L_BIG - H) le_rfl
          have hsum_id : ∑ e ∈ triSupportFinset D2 w2 w2 u2,
              (((W : ℤ) + (m : ℤ) * L_BIG - H) - (k : ℤ) * (e 0 + e 1 + e 2) + (e 1 + 2 * e 2)) =
              ((W : ℤ) + (m : ℤ) * L_BIG - H) * pR - (k : ℤ) * pN + (triIndexSum D2 w2 w2 u2 : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            have h1 : ((triSupportFinset D2 w2 w2 u2).card : ℤ) = pR := by
              dsimp only [pR]; exact_mod_cast card_triSupportFinset D2 w2 w2 u2
            have h2 : (∑ e ∈ triSupportFinset D2 w2 w2 u2, ((e 0 : ℤ) + e 1 + e 2)) = pN := by
              dsimp only [pN]; have := congrArg (Nat.cast (R := ℤ)) (sum_deg_triSupportFinset D2 w2 w2 u2); push_cast at this; exact this
            have h3 : (∑ e ∈ triSupportFinset D2 w2 w2 u2, ((e 1 : ℤ) + 2 * e 2)) = (triIndexSum D2 w2 w2 u2 : ℤ) := by
              have := congrArg (Nat.cast (R := ℤ)) (sum_idx_triSupportFinset D2 w2 w2 u2); push_cast at this; exact this
            rw [h1, h2, h3]; ring
          rw [Finset.sum_add_distrib, hsum_id] at hsum_nn
          linarith
      -- Now combine `hAmb_dim`, `hMulθ_signed`, `hSol_ord_cod`, `hSol_pole_cod`, `hpole_bound`, `hrep_saving`, `hord_sum_le`, `hsurp`!
      rw [hpole_bound] at hSol_pole_cod
      rw [hAmb_eq] at hAmb_dim
      have hcomb_pR :
          ((A_BIG + 1 - a : ℕ) : ℤ) * ((∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ)) * pR ≤
          ((A_BIG + 1 - a : ℕ) : ℤ) * (-(lamN : ℤ) + 3 * (mHi : ℤ)) * pR := by
        have hstep : (∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ) ≤ -(lamN : ℤ) + 3 * (mHi : ℤ) := by
          have : (m : ℤ) ≤ mHi := by exact_mod_cast hmHi
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity)) (by positivity)
      have hdiff_2999 : (0 : ℤ) < 3649 * ((Module.finrank L Sol : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ)) := by
        have h1 : (Module.finrank L Amb : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) -
            ((Module.finrank L Amb : ℤ) - (Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ)) -
            ((Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ) - (Module.finrank L Sol : ℤ)) =
            (Module.finrank L Sol : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) := by ring
        have h2 : (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) -
            (((A_BIG + 1 : ℕ) : ℤ) - a) *
              (pR * ((W : ℤ) - lamN + 3 * mHi) - b7000 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
                cofactorLossDirect D2 w2 u2 d r W lamN) -
            mHi * fee -
            ∑ j : I, (((A_BIG + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) D_BIG W_BIG W_BIG U_BIG : ℤ) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ≤
            (Module.finrank L Sol : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) := by
          have hA_cast : (((A_BIG + 1 : ℕ) : ℤ) - a) = ((A_BIG + 1 - a : ℕ) : ℤ) := by omega
          rw [hA_cast]
          have halg :
              ((A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) +
                (m : ℤ) * (A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN)) -
              ((A_BIG + 1 - a : ℕ) : ℤ) *
                (((W : ℤ) + (m : ℤ) * L_BIG - H) * pR - ((b7000 : ℤ) + m) * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
                  cofactorLossDirect D2 w2 u2 d r W lamN) -
              ((m : ℤ) * ((A_BIG + 1 : ℤ) * ((L_BIG : ℤ) * yR - yN) + fee) -
                ((A_BIG + 1 - a : ℕ) : ℤ) * (((m : ℤ) * L_BIG - ∑ α ∈ R0, (να α : ℤ)) * pR - (m : ℤ) * pN) +
                (eRep : ℤ) * ((A_BIG + 1 - a : ℕ) : ℤ) * pR) =
              (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) -
              ((A_BIG + 1 - a : ℕ) : ℤ) *
                ((W : ℤ) * pR - b7000 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) + cofactorLossDirect D2 w2 u2 d r W lamN) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * ((∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ)) * pR -
              (m : ℤ) * fee := by ring
          have hk_cast : (k : ℤ) = (b7000 : ℤ) + m := by dsimp only [k]; push_cast; rfl
          rw [hk_cast] at hMulθ_signed
          have hgoal_rhs :
              (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) -
              ((A_BIG + 1 - a : ℕ) : ℤ) *
                (pR * ((W : ℤ) - lamN + 3 * mHi) - b7000 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
                  cofactorLossDirect D2 w2 u2 d r W lamN) - mHi * fee =
              (A_BIG + 1 : ℤ) * ((W : ℤ) * yR - b7000 * yN + (triIndexSum D_BIG W_BIG W_BIG U_BIG : ℤ)) -
              ((A_BIG + 1 - a : ℕ) : ℤ) *
                ((W : ℤ) * pR - b7000 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) + cofactorLossDirect D2 w2 u2 d r W lamN) -
              ((A_BIG + 1 - a : ℕ) : ℤ) * (-(lamN : ℤ) + 3 * mHi) * pR - mHi * fee := by ring
          rw [hgoal_rhs]
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by decide : (0 : ℤ) ≤ 3649)
        linarith
      omega
    -- Extract `M ∈ Sol` with `M ∉ Mulθ`!
    have hnot_le : ¬ Sol ≤ Amb ⊓ Mulθ := by
      intro hle
      haveI : Module.Finite L (Amb ⊓ Mulθ : Submodule L Source2) :=
        finite_submodule_triWeighted _ inf_le_left
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨M, hM_sol, hM_not⟩ := SetLike.not_le_iff_exists.mp hnot_le
    have hM_amb : M ∈ Amb := hM_sol.1.1
    have hM_ord : M ∈ K_all_ord := hM_sol.1.2
    have hM_pole : M ∈ K_all_pole := hM_sol.2
    have hM_ndvd : ¬ toKX θ ∣ toKX M := fun hdvd => hM_not ⟨hM_amb, hdvd⟩
    have hM_ne : M ≠ 0 := fun h0 => hM_ndvd (by rw [h0, map_zero]; exact dvd_zero _)
    have hM_1p : IsOnePole M := isOnePole_of_rect (hAmb_rect hM_amb)
    -- Keep the quotient witness and the exceptional derivative separate.
    refine ⟨M, θ_z, hM_1p, hθz_1p, hM_ndvd, hθz_ndvd, hAmb_rect hM_amb, hθz_small, ?_⟩
    · intro z S hits hres hS hcard hhits hθ0
      obtain ⟨I0, hI0_sub, hI0_card⟩ := Finset.exists_subset_card_eq hcard
      by_cases hgt : lamN < ∑ j ∈ I0, vx j
      · -- Case 2a: `θ_z` kills `(z, S)`!
        have hkill := hθz_kill z S I0 hres hS (fun j hj => hhits j (hI0_sub hj)) (by omega)
        exact Or.inr hkill
      · -- Case 2b: `M` kills `(z, S)` because `∑_{I0} (s - c * vx j) + m * L_BIG ≥ W_tot > natDegree (evalAt2 M z S)`!
        have hM_deg := Koala7000.Plucker.evalAt2_natDegree_lt_of_triWeighted hk2 (by dsimp only [W_tot]; omega) hM_amb z S hS
        have hord_dvd : (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j)) ∣ evalAt2 M z S := by
          have h1 : ∀ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j) ∣ evalAt2 M z S := fun j hj =>
            hK_ord_van j M ((Submodule.mem_iInf (p := K_ord)).mp hM_ord j) (hAmb_rect hM_amb) (hhits j (hI0_sub hj)) hθ0
          have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
          let S_nd : Finset L := I0.image nodeL
          have hprod_eq : ∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j) =
              ∏ x ∈ S_nd, (Polynomial.X - Polynomial.C x) ^ (if hx : ∃ j, nodeL j = x then s - c * vx hx.choose else 0) := by
            rw [Finset.prod_image (fun j1 _ j2 _ h => hinj h)]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
            rw [dif_pos hex, hinj hex.choose_spec]
          rw [hprod_eq]
          refine prod_X_sub_C_pow_dvd fun x hx => ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
          rw [dif_pos hex, hinj hex.choose_spec]; exact h1 j hj
        have hpole_dvd : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG)) ∣ evalAt2 M z S :=
          prod_X_sub_C_pow_dvd fun α hα =>
            (hex_pole α hα).choose_spec.2 M
              ((Submodule.mem_iInf (p := fun β : R0 => (hex_pole β.1 β.2).choose)).mp hM_pole ⟨α, hα⟩)
              (hAmb_rect hM_amb) hres hθ0
        have hcop_op : IsCoprime (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j))
            (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG)) := by
          refine IsCoprime.prod_left fun j _ => IsCoprime.prod_right fun α hα => ?_
          have hne : nodeL j ≠ α := by
            intro heq; apply hnode j
            rw [heq]; exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hdvd_root α hα) (by
              rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
                zero_pow (by have := hmult_pos α hα; omega)])
          exact ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact sub_ne_zero.mpr hne)).pow
        have hboth := hcop_op.mul_dvd hord_dvd hpole_dvd
        have hM_zero : evalAt2 M z S = 0 := by
          by_contra hne0
          have hle_deg := Polynomial.natDegree_le_of_dvd hboth hne0
          have hmon_ord : (∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j)).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow _
          have hmon_pole : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG)).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C _).pow _
          have hdeg_prod : ((∏ j ∈ I0, (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j)) *
              (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ (mult α * L_BIG))).natDegree =
              ∑ j ∈ I0, (s - c * vx j) + ∑ α ∈ R0, mult α * L_BIG := by
            rw [Polynomial.natDegree_mul hmon_ord.ne_zero hmon_pole.ne_zero,
              Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C _).pow _),
              Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C _).pow _)]
            simp [Polynomial.natDegree_pow]
          have hord_ge : W ≤ ∑ j ∈ I0, (s - c * vx j) := by
            have h1 : (W : ℤ) ≤ ∑ j ∈ I0, ((s : ℤ) - (c : ℤ) * vx j) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hI0_card, ← Finset.mul_sum]
              have hle_lam : (∑ j ∈ I0, (vx j : ℤ)) ≤ (lamN : ℤ) := by
                have hnat : ∑ j ∈ I0, vx j ≤ lamN := by omega
                exact_mod_cast hnat
              have := mul_le_mul_of_nonneg_left hle_lam (by positivity : (0 : ℤ) ≤ c)
              have hW_eq : (W : ℤ) = (s : ℤ) * T7000 - c * lamN := by
                dsimp only [W]; have : c * lamN ≤ s * T7000 := by omega
                zify [this]
              rw [hW_eq]; linarith
            have h2 : ∑ j ∈ I0, ((s : ℤ) - (c : ℤ) * vx j) ≤ ∑ j ∈ I0, ((s - c * vx j : ℕ) : ℤ) :=
              Finset.sum_le_sum fun j _ => by omega
            have h3 : (∑ j ∈ I0, ((s - c * vx j : ℕ) : ℤ)) = ((∑ j ∈ I0, (s - c * vx j) : ℕ) : ℤ) := by push_cast; rfl
            omega
          have hpole_eq : ∑ α ∈ R0, mult α * L_BIG = m * L_BIG := by
            rw [← Finset.sum_mul, hsum_mult]
          rw [hdeg_prod, hpole_eq] at hle_deg
          dsimp only [W_tot] at hM_deg
          omega
        exact Or.inl hM_zero

/-- **Family-Level Adaptive 1-Pole Quotient Theorem (`anchor_25q_7000`):**
Wraps `anchor_25q_of_poleData` directly for any anchored model/family `(M, F)` at `T = 179,332`
with overhead `1641 ≤ M.overhead ≤ 3353` using `Far7000PoleChart.of_family`. -/
theorem anchor_25q_7000 {u del} (M : P1.ModelAt 34551 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179332 M Γ)
    (hlo : 1641 ≤ M.overhead) (hhi : M.overhead ≤ 3353)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hirr : Irreducible (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ)))
    (hd : (exactCaps (b7000 + M.overhead.toNat) θ).1 ≤ 24)
    (hr : (exactCaps (b7000 + M.overhead.toNat) θ).2.1 ≤ 7)
    (hh_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1)
    (hh : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1 ≤ 3)
    (ha_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1)
    (ha : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1 ≤ 3650)
    (hH : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.2 ≤ 3400000)
    (hNX : ¬ ((exactCaps (b7000 + M.overhead.toNat) θ).1 ≤ 5 ∧ (exactCaps (b7000 + M.overhead.toNat) θ).2.1 ≤ 2)) :
    ∃ G E : Source2,
      IsOnePole G ∧ IsOnePole E ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 E)) ∧
      G ∈ TriRectAmbient D_BIG W_BIG W_BIG U_BIG A_BIG 0 ∧
      E ∈ TriRectAmbient 24 7 7 3 3650 0 ∧
      ∀ γ ∈ Γ, evalAt2 θ (M.label γ) (F.scalar γ) = 0 →
        evalAt2 G (M.label γ) (F.scalar γ) = 0 ∨ evalAt2 E (M.label γ) (F.scalar γ) = 0 := by
  classical
  set m := M.overhead.toNat
  have hmLo : mLo ≤ m := by unfold mLo; omega
  have hmHi : m ≤ mHi := by unfold mHi; omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  obtain ⟨G, E, hG1p, hE1p, hGndvd, hEndvd, hGamb, hEamb, hGvan⟩ :=
    anchor_25q_of_poleData hmLo hmHi Dpole Crt wordL (hnode 0) hθ1 hprim hirr hd hr hh_pos hh ha_pos ha hH hNX
  refine ⟨G, E, hG1p, hE1p, hGndvd, hEndvd, hGamb, hEamb, fun γ hγ hθ0 => ?_⟩
  have hdeg : (liftPoly (F.scalar γ)).natDegree ≤ b7000 + m := by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits : ∀ j ∈ (F.mark γ hγ).bad.support, (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro j hj; dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  exact hGvan (M.label γ) (F.scalar γ) (F.mark γ hγ).bad.support (hres γ hγ) hdeg
    (F.mark γ hγ).bad.agreement hhits hθ0

end
end Koala7000.Anchor25Q.Minor
