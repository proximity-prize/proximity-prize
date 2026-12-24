-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart004
import ArkLib.Data.MvPolynomial.WeightedOrder
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.SourceColumn
import Mathlib.Data.Int.Interval
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.GradedRank
import ArkLib.Data.CodingTheory.ProximityGenerator.AffineGenerator
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.Capacity.CurveCertificate
import ArkLib.Data.MvPolynomial.RadicalSplit.Separable
import ArkLib.Data.MvPolynomial.WeightedDegree.Products
import ArkLib.Data.Polynomial.Differential.OrderZeroPresentation
import ArkLib.Data.Polynomial.ResultantDegree
import Mathlib.Data.Int.Star

set_option Elab.async false

section
section ZMerged_Fast006
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_7_4_1
open scoped Polynomial
open MvPolynomial
private theorem infinite_good_slopes {k A : Type} [Field k] [Infinite k]
    [CommRing A] [Algebra k A] (y v : A)
    (hvar : ¬ IsAlgebraic k y ∨ ¬ IsAlgebraic k v) :
    {t : k | ¬ IsAlgebraic k (y + algebraMap k A t * v)}.Infinite := by
  apply Set.infinite_of_finite_compl
  apply Set.Subsingleton.finite
  intro t ht u hu
  change ¬ ¬ IsAlgebraic k (y + algebraMap k A t * v) at ht
  change ¬ ¬ IsAlgebraic k (y + algebraMap k A u * v) at hu
  by_contra htu
  have ht' := isAlgebraic_iff_isIntegral.mp (not_not.mp ht)
  have hu' := isAlgebraic_iff_isIntegral.mp (not_not.mp hu)
  have hdiff : IsIntegral k (algebraMap k A (t - u) * v) := by
    convert ht'.sub hu' using 1
    rw [map_sub]
    ring
  have hv : IsIntegral k v := by
    have h := (isIntegral_algebraMap (R := k) (A := A) (x := (t - u)⁻¹)).mul hdiff
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr htu), map_one, one_mul] at h
    exact h
  have hy : IsIntegral k y := by
    have h := ht'.sub ((isIntegral_algebraMap (R := k) (A := A) (x := t)).mul hv)
    rwa [add_sub_cancel_right] at h
  exact hvar.elim (fun h => h hy.isAlgebraic) (fun h => h hv.isAlgebraic)
theorem parameter_injective_of_varying {k A : Type} [Field k] [Infinite k]
    [CommRing A] [Algebra k A] (y v : A)
    (hvar : ¬ IsAlgebraic k y ∨ ¬ IsAlgebraic k v) :
    Function.Injective (MvPolynomial.eval₂Hom (σ := Fin 2)
      (Polynomial.C.comp (algebraMap k A))
      ![Polynomial.X, Polynomial.C y + Polynomial.X * Polynomial.C v]) := by
  let f : MvPolynomial (Fin 2) k →+* (Polynomial A) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k A))
      ![Polynomial.X, Polynomial.C y + Polynomial.X * Polynomial.C v]
  apply (injective_iff_map_eq_zero f).mpr
  intro P hP
  let good : Set k := {t | ¬ IsAlgebraic k (y + algebraMap k A t * v)}
  let box : Fin 2 → Set k := ![good, Set.univ]
  have hbox (i : Fin 2) : (box i).Infinite := by
    fin_cases i
    · exact infinite_good_slopes y v hvar
    · exact Set.infinite_univ
  apply MvPolynomial.funext_set box hbox
  intro a ha
  have ht : a 0 ∈ good := ha 0 (Set.mem_univ _)
  let intercept := y + algebraMap k A (a 0) * v
  let fixSlope : MvPolynomial (Fin 2) k →+* (Polynomial k) :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C (a 0), Polynomial.X]
  have hfix : (Polynomial.aeval intercept).toRingHom.comp fixSlope =
      (Polynomial.evalRingHom (algebraMap k A (a 0))).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [fixSlope, f]
    · intro i
      fin_cases i
      · simp [fixSlope, f, intercept]
      · simp [fixSlope, f, intercept]
        exact mul_comm _ _
  have hfixP : fixSlope P = 0 := by
    apply (transcendental_iff_injective.mp ht)
    change ((Polynomial.aeval intercept).toRingHom.comp fixSlope) P = _
    rw [hfix]
    simp [hP]
  have heval : (Polynomial.evalRingHom (a 1)).comp fixSlope = MvPolynomial.eval a := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [fixSlope]
    · intro i
      fin_cases i <;> simp [fixSlope]
  rw [← heval]
  simp [hfixP]
theorem affine_dimension {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ n : ℕ, ringKrullDim A = (n : WithBot ℕ∞) ∧ Algebra.trdeg k A = (n : Cardinal) := by
  obtain ⟨n, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin n) k
  let : Algebra B A := g.toRingHom.toAlgebra
  let : IsScalarTower k B A := IsScalarTower.of_algHom g
  have : Module.Finite B A := hg_fin
  have : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hg_inj
  have hdim : ringKrullDim B = (n : WithBot ℕ∞) := by
    simp [B, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
  refine ⟨n, ?_, ?_⟩
  · apply le_antisymm
    · rw [← hdim]
      apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B A))
      intro a b hab
      exact Ideal.IsIntegral.under_lt_under (R := B) (show a.asIdeal < b.asIdeal from hab)
    · obtain ⟨l, hlen⟩ := Order.le_krullDim_iff.mp hdim.ge
      have := l.head.isPrime
      have hle : (⊥ : Ideal A).under B ≤ l.head.asIdeal := by
        change Ideal.comap (algebraMap B A) ⊥ ≤ l.head.asIdeal
        rw [← RingHom.ker_eq_comap_bot,
          (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective B A)]
        exact bot_le
      obtain ⟨P, _, hP, hPhead⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
        (⊥ : Ideal A) hle
      let : P.IsPrime := hP
      let : P.LiesOver l.head.asIdeal := ⟨hPhead.symm⟩
      obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
      exact Order.le_krullDim_iff.mpr ⟨L, hL.trans hlen⟩
  · have h := trdeg_add_eq k B (A := A)
    rw [trdeg_eq_zero (R := B) (A := A), add_zero] at h
    simpa [B, MvPolynomial.trdeg_of_isDomain] using h.symm
theorem parameter_field_trdeg (k : Type) [Field k] :
    Algebra.trdeg k (FractionRing (MvPolynomial (Fin 2) k)) = 2 := by
  let P := MvPolynomial (Fin 2) k
  let F := FractionRing P
  have : Algebra.IsAlgebraic P F := IsLocalization.isAlgebraic _ (nonZeroDivisors P)
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective P F).mpr
    (IsFractionRing.injective P F)
  rw [← trdeg_add_eq k P (A := F), trdeg_eq_zero (R := P) (A := F), add_zero]
  simp [P]
theorem affine_slice_dimension {k E A B : Type}
    [Field k] [Field E] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra k E] [Algebra k A] [Algebra k B] [Algebra E B] [IsScalarTower k E B]
    [Algebra.FiniteType k A] [Algebra.FiniteType E B]
    (f : (Polynomial A) →ₐ[k] B) (hf : Function.Injective f)
    (hAlg : let : Algebra (Polynomial A) B := f.toRingHom.toAlgebra; Algebra.IsAlgebraic (Polynomial A) B)
    (hE : Algebra.trdeg k E = 2) (d : ℕ)
    (hdim : ringKrullDim A = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim B = (d : WithBot ℕ∞) := by
  let : Algebra (Polynomial A) B := f.toRingHom.toAlgebra
  let : IsScalarTower k (Polynomial A) B := IsScalarTower.of_algHom f
  have : FaithfulSMul (Polynomial A) B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : Algebra.IsAlgebraic (Polynomial A) B := hAlg
  obtain ⟨n, hdimA, htrdegA⟩ := affine_dimension (k := k) (A := A)
  obtain ⟨m, hdimB, htrdegB⟩ := affine_dimension (k := E) (A := B)
  have hn : n = d + 1 := by exact_mod_cast hdimA.symm.trans hdim
  have hSlope := trdeg_add_eq k A (A := (Polynomial A))
  rw [htrdegA, Polynomial.trdeg_of_isDomain] at hSlope
  have hSlice := trdeg_add_eq k (Polynomial A) (A := B)
  rw [trdeg_eq_zero (R := (Polynomial A)) (A := B), add_zero, ← hSlope] at hSlice
  have h := trdeg_add_eq k E (A := B)
  rw [hE, htrdegB, ← hSlice] at h
  have hm : (2 + m : ℕ) = n + 1 := by exact_mod_cast h
  rw [hdimB, show m = d by omega]
end K1_14_2_2_7_4_1
end
section
namespace K1_14_2_2_5_1
noncomputable section
open Polynomial
variable {M E : Type*} [Field M] [Field E] [Algebra M E]
def genericLine (x y : E) : MvPolynomial (Fin 3) M →+* MvPolynomial (Fin 2) E :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap M E))
    ![MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.C x + MvPolynomial.X 0 * MvPolynomial.C y]
private theorem algebraic_of_specialization (x y : E) (P : MvPolynomial (Fin 3) M)
    (hP : genericLine x y P = 0) (b : Fin 3 → M) (hb : MvPolynomial.eval b P ≠ 0) :
    IsAlgebraic M (x + algebraMap M E (b 0) * y) := by
  let f : MvPolynomial (Fin 3) M →+* (Polynomial M) :=
    MvPolynomial.eval₂Hom C ![C (b 0), C (b 1), X]
  let v : E := x + algebraMap M E (b 0) * y
  have he : (evalRingHom (b 2)).comp f = MvPolynomial.eval b := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f]
    · intro i
      fin_cases i <;> simp [f]
  have hf : f P ≠ 0 := by
    intro hz
    apply hb
    rw [← he, RingHom.comp_apply, hz, map_zero]
  let s : MvPolynomial (Fin 2) E →+* E :=
    MvPolynomial.eval ![algebraMap M E (b 0), algebraMap M E (b 1)]
  have hs : (aeval v).toRingHom.comp f = s.comp (genericLine x y) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f, s, genericLine]
    · intro i
      fin_cases i <;> simp [f, s, genericLine, v]
  refine ⟨f P, hf, ?_⟩
  change ((aeval v).toRingHom.comp f) P = 0
  rw [hs, RingHom.comp_apply, hP, map_zero]
theorem genericLine_injective [Infinite M] (x y : E)
    (ht : ¬ (IsAlgebraic M x ∧ IsAlgebraic M y)) :
    Function.Injective (genericLine (M := M) x y) := by
  classical
  apply (injective_iff_map_eq_zero (genericLine (M := M) x y)).mpr
  intro P hP
  by_contra hp
  have hex (Q : MvPolynomial (Fin 3) M) (hQ : Q ≠ 0) :
      ∃ b : Fin 3 → M, MvPolynomial.eval b Q ≠ 0 := by
    by_contra! h
    apply hQ
    exact MvPolynomial.funext (fun b => by rw [h b, map_zero])
  obtain ⟨b, hb⟩ := hex P hp
  have hlin : (MvPolynomial.X 0 - MvPolynomial.C (b 0) : MvPolynomial (Fin 3) M) ≠ 0 :=
    fun h => by
      have he := congrArg (MvPolynomial.eval ![b 0 + 1, (0 : M), 0]) h
      simp at he
  obtain ⟨d, hd⟩ := hex (P * (MvPolynomial.X 0 - MvPolynomial.C (b 0))) (mul_ne_zero hp hlin)
  have hd' : MvPolynomial.eval d P * (d 0 - b 0) ≠ 0 := by simpa using hd
  have hdb := right_ne_zero_of_mul hd'
  have hb_alg := algebraic_of_specialization x y P hP b hb
  have hd_alg := algebraic_of_specialization x y P hP d (left_ne_zero_of_mul hd')
  have hdiff : IsAlgebraic M (algebraMap M E (d 0 - b 0) * y) := by
    have h := hd_alg.sub hb_alg
    convert h using 1
    rw [map_sub]
    ring
  have hy : IsAlgebraic M y := by
    have h := (isAlgebraic_algebraMap (A := E) ((d 0 - b 0)⁻¹)).mul hdiff
    have hn : algebraMap M E (d 0 - b 0) ≠ 0 :=
      (map_ne_zero_iff (algebraMap M E) (algebraMap M E).injective).mpr hdb
    rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ hn, one_mul] at h
    exact h
  have hx : IsAlgebraic M x := by
    simpa using hb_alg.sub ((isAlgebraic_algebraMap (A := E) (b 0)).mul hy)
  exact ht ⟨hx, hy⟩
end
end K1_14_2_2_5_1
end
section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace K1_14_3R_3_1_3_1
open scoped BigOperators nonZeroDivisors
open Module
abbrev FrobeniusRing (A : Type) [CommRing A] (p n : ℕ) [ExpChar A p] :=
  (iterateFrobenius A p n).range
def FrobeniusLattices (A : Type) [CommRing A] : Prop :=
  ∀ (p n : ℕ) [ExpChar A p] (w : Finset A),
    ∃ T : Submodule (FrobeniusRing A p n) A, T.FG ∧ (w : Set A) ⊆ T ∧
      ∀ (s : FrobeniusRing A p n) (a : A), s ≠ 0 → s • a ∈ T → a ∈ T
theorem finite_normalization (A K L : Type) [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    (hA : FrobeniusLattices A) : Module.Finite A (integralClosure A L) := by
  classical
  let E := separableClosure K L
  let B := integralClosure A L
  let C := integralClosure A E
  have : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite A C := IsIntegralClosure.finite A K E C
  have : IsTorsionFree A E := .trans_faithfulSMul A K E
  have : Module.Free A C := IsIntegralClosure.module_free A K E C
  let p := ringExpChar L
  have : ExpChar L p := ringExpChar.expChar L
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : ExpChar A p := (algebraMap A L).expChar hAL p
  have : ExpChar E p := (algebraMap E L).expChar (algebraMap E L).injective p
  let n := IsPurelyInseparable.exponent E L
  let S := FrobeniusRing A p n
  let σ : A →+* S := (iterateFrobenius A p n).rangeRestrict
  let e : A ≃+* S := RingEquiv.ofBijective σ
    ⟨fun _ _ h => iterateFrobenius_inj A p n (congrArg Subtype.val h),
      (iterateFrobenius A p n).rangeRestrict_surjective⟩
  have : RingHomInvPair (e : A →+* S) (e.symm : S →+* A) := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair (e.symm : S →+* A) (e : A →+* S) := RingHomInvPair.of_ringEquiv e.symm
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv A e
  let φ : L →+* E := IsPurelyInseparable.iterateFrobenius E L p (n := n) le_rfl
  have hφ (b : L) : algebraMap E L (φ b) = b ^ p ^ n :=
    IsPurelyInseparable.algebraMap_iterateFrobenius E p le_rfl b
  have hmem (b : B) : φ b.val ∈ integralClosure A E := by
    change IsIntegral A (φ b.val)
    apply (IntermediateField.coe_isIntegral_iff (R := A)).mp
    change IsIntegral A (algebraMap E L (φ b.val))
    rw [hφ]
    exact (show IsIntegral A b.val from b.property).pow _
  let g : B →+* C :=
    (φ.comp (integralClosure A L).val.toRingHom).codRestrict (integralClosure A E).toSubring hmem
  let f : B →ₛₗ[(e : A →+* S)] C :=
    { g with
      map_smul' a b := by
        apply Subtype.ext
        apply (algebraMap E L).injective
        change algebraMap E L (φ (a • b.val)) =
          algebraMap E L ((a ^ p ^ n) • φ b.val)
        simp only [Algebra.smul_def]
        rw [hφ, mul_pow, map_mul, ← IsScalarTower.algebraMap_apply A E L, map_pow, hφ] }
  have hf : Function.Injective f := by
    intro b b' hb
    apply Subtype.ext
    apply iterateFrobenius_inj L p n
    change b.val ^ p ^ n = b'.val ^ p ^ n
    rw [← hφ, ← hφ]
    exact congrArg (fun c : C => algebraMap E L c.val) hb
  obtain ⟨ι, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
  let J := Module.Free.ChooseBasisIndex A C
  let v : Basis J A C := Module.Free.chooseBasis A C
  let w (i : ι) : B := ⟨b i, hb i⟩
  let r : B →ₛₗ[(e : A →+* S)] (J → A) :=
    (v.equivFun.toLinearMap.restrictScalars S).comp f
  have hr : Function.Injective r := v.equivFun.injective.comp hf
  let coeffs := (Finset.univ : Finset (ι × J)).image (fun ij => r (w ij.1) ij.2)
  obtain ⟨T, hT, hcoeffs, hsat⟩ := hA p n coeffs
  have hw (i : ι) (j : J) : r (w i) j ∈ T :=
    hcoeffs (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hr_mem (z : B) (j : J) : r z j ∈ T := by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ (b.repr z.val)
    choose a ha using hd
    have hdenom : (d : A) • z = ∑ i, a i • w i := by
      apply Subtype.ext
      change (d : A) • z.val = (integralClosure A L).val (∑ i, a i • w i)
      rw [map_sum]
      calc
        _ = ∑ i, (b.repr ((d : A) • z.val) i) • b i := (b.sum_repr _).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          have hrepr : b.repr ((d : A) • z.val) i = algebraMap A K (a i) := by
            rw [← IsScalarTower.algebraMap_smul K (d : A) z.val,
              LinearEquiv.map_smul, Finsupp.smul_apply]
            exact (IsScalarTower.algebraMap_smul K (d : A) _).trans (ha i).symm
          rw [hrepr]
          exact IsScalarTower.algebraMap_smul K (a i) (b i)
    have hd0 : (e : A →+* S) d ≠ 0 :=
      e.map_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
    apply hsat ((e : A →+* S) d) _ hd0
    have h := congrFun (congrArg r hdenom) j
    simp only [map_smulₛₗ, map_sum, Pi.smul_apply, Finset.sum_apply] at h
    rw [h]
    exact Submodule.sum_mem T (fun i _ => T.smul_mem _ (hw i j))
  have : Module.Finite S T := Module.Finite.of_fg hT
  let q : B →ₛₗ[(e : A →+* S)] (J → T) :=
    { toFun := fun z j => ⟨r z j, hr_mem z j⟩
      map_add' := fun a b => by
        ext j
        exact congrFun (map_add r a b) j
      map_smul' := fun a b => by
        ext j
        exact congrFun (map_smulₛₗ r a b) j }
  apply Module.Finite.of_injective q
  intro a b hab
  exact hr (funext fun j => congrArg (fun u : J → T => (u j : A)) hab)
end K1_14_3R_3_1_3_1
end
section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace K1_14_3R_3_1_3_1
open Polynomial
open scoped Polynomial
theorem polynomial_frobenius_lattices (k : Type) [Field k] : FrobeniusLattices (Polynomial k) := by
  classical
  intro p n _ w
  have : ExpChar k p := Polynomial.C.expChar Polynomial.C_injective p
  let R := (iterateFrobenius k p n).fieldRange
  let S := FrobeniusRing (Polynomial k) p n
  let D := w.biUnion fun a => a.coeffs
  let K := IntermediateField.adjoin R (D : Set k)
  let f : K →+* k := K.subtype
  have hr (a : k) : IsIntegral R a := by
    apply IsIntegral.of_pow (expChar_pow_pos k p n)
    exact isIntegral_algebraMap (x := (iterateFrobenius k p n).rangeRestrictField a)
  let V : Subalgebra S (Polynomial k) :=
    { (mapRingHom f).range.toSubsemiring with
      algebraMap_mem' := fun s => by
        obtain ⟨a, ha⟩ := s.property
        let g : k →+* K := (algebraMap R K).comp (iterateFrobenius k p n).rangeRestrictField
        change ∃ b : (Polynomial K), b.map f = (s : (Polynomial k))
        refine ⟨(expand k (p ^ n) a).map g, ?_⟩
        rw [Polynomial.map_map]
        change (expand k (p ^ n) a).map (iterateFrobenius k p n) = (s : (Polynomial k))
        rw [map_iterateFrobenius_expand, ← iterateFrobenius_def, ha] }
  let U : Subalgebra S (Polynomial k) := Algebra.adjoin S (insert X (C '' (D : Set k)))
  have huX : X ∈ U := Algebra.subset_adjoin (Set.mem_insert _ _)
  have huC (a : k) (ha : a ∈ K) : C a ∈ U := by
    change a ∈ K.toSubalgebra at ha
    change a ∈ (IntermediateField.adjoin R (D : Set k)).toSubalgebra at ha
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun a _ => (hr a).isAlgebraic)] at ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
    | algebraMap r =>
      obtain ⟨c, hc⟩ := r.property
      have hs : C (r : k) ∈ (iterateFrobenius (Polynomial k) p n).range := by
        refine ⟨C c, ?_⟩
        rw [iterateFrobenius_def, ← map_pow]
        exact congrArg C hc
      exact U.algebraMap_mem ⟨_, hs⟩
    | add a b _ _ ha hb => simpa only [map_add] using U.add_mem ha hb
    | mul a b _ _ ha hb => simpa only [map_mul] using U.mul_mem ha hb
  have hVU : V = U := by
    apply le_antisymm
    · intro a ha
      obtain ⟨b, rfl⟩ : ∃ b : (Polynomial K), b.map f = a := ha
      induction b using Polynomial.induction_on' with
      | add a b ha hb => simpa only [Polynomial.map_add] using U.add_mem ha hb
      | monomial i c =>
        rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial]
        exact U.mul_mem (huC c c.property) (U.pow_mem huX i)
    · apply Algebra.adjoin_le
      rintro _ (rfl | ⟨c, hc, rfl⟩)
      · exact ⟨X, Polynomial.map_X f⟩
      · exact ⟨C ⟨c, IntermediateField.subset_adjoin R _ hc⟩, Polynomial.map_C f⟩
  refine ⟨V.toSubmodule, ?_, ?_, ?_⟩
  · rw [hVU]
    apply fg_adjoin_of_finite ((D.finite_toSet.image C).insert X)
    intro a _
    apply IsIntegral.of_pow (expChar_pow_pos (Polynomial k) p n)
    exact isIntegral_algebraMap (x := (iterateFrobenius (Polynomial k) p n).rangeRestrict a)
  · intro a ha
    change a ∈ Polynomial.lifts f
    apply (Polynomial.lifts_iff_coeffs_subset_range a).mpr
    intro c hc
    have hD : c ∈ D := Finset.mem_biUnion.mpr ⟨a, ha, hc⟩
    exact ⟨⟨c, IntermediateField.subset_adjoin R _ hD⟩, rfl⟩
  · intro s a hs0 hs
    change (s : (Polynomial k)) * a ∈ V at hs
    obtain ⟨s', hs'⟩ : ∃ s' : (Polynomial K), s'.map f = (s : (Polynomial k)) := V.algebraMap_mem s
    obtain ⟨b, hb⟩ : ∃ b : (Polynomial K), b.map f = (s : (Polynomial k)) * a := hs
    have hd : s'.map f ∣ b.map f := ⟨a, by rw [hb, hs']⟩
    obtain ⟨a', ha'⟩ := (Polynomial.map_dvd_map' f).mp hd
    refine ⟨a', ?_⟩
    change a'.map f = a
    apply mul_left_cancel₀ (show (s : (Polynomial k)) ≠ 0 from fun h => hs0 (Subtype.ext h))
    rw [← hs', ← Polynomial.map_mul, ← ha', hb, hs']
end K1_14_3R_3_1_3_1
end
end ZMerged_Fast006
section ZMerged_Fast012
section Merged_Fast012
set_option autoImplicit true
section
namespace K1_13_5_3
noncomputable section
open MvPolynomial
open scoped BigOperators
theorem mem_capped {F : Type*} [Field F] (g : MvPolynomial (Fin 2) F) {j r : ℕ}
    (hj : g.totalDegree ≤ j) (hr : g.degreeOf 1 ≤ r) :
    g ∈ restrictCappedDegree (Fin 2) F 1 j r := by
  intro m hm
  exact ⟨(le_totalDegree hm).trans hj, (monomial_le_degreeOf 1 hm).trans hr⟩
theorem capped_cut_card {F : Type*} [Field F] {b c j r : ℕ}
    (hb : 0 < b) (hc : 0 < c) {g : MvPolynomial (Fin 2) F}
    (hg0 : g ≠ 0) (hprime : (Ideal.span {g}).IsPrime)
    (hg : g ∈ restrictCappedDegree (Fin 2) F 1 j r)
    {q : MvPolynomial (Fin 2) F} (hq : q ∈ restrictCappedDegree (Fin 2) F 1 b c)
    (hproper : q ∉ Ideal.span {g}) (S : Finset (Fin 2 → F))
    (hS : ∀ x ∈ S, aeval x g = 0 ∧ aeval x q = 0) :
    S.card ≤ cappedDegreeMixedVolume j r b c := by
  classical
  let E := cappedDegreeExponents (Fin 2) 1 b c
  let φ := monomialMap F E
  let P := (Ideal.span {g}).comap φ
  have hq' : q ∈ restrictSupport F E := by simpa only [restrictCappedDegree, E] using hq
  let cut := monomialLift q hq'
  let T := S.image (monomialPoint E)
  have hφ : Function.Surjective φ := monomialMap_cappedDegreeExponents_surjective hb hc
  have hE := single_mem_cappedDegreeExponents (σ := Fin 2) (i := 1) hb hc
  have hcut_map : φ cut = q := monomialMap_monomialLift q hq'
  have : P.IsPrime := hprime.comap φ.toRingHom
  have hdim : (affineHilbertPolynomial P).natDegree = 1 := by
    have h := natDegree_affineHilbertPolynomial_comap_span_singleton_add_one_of_surjective
      φ hφ hg0 hprime.ne_top
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    change (affineHilbertPolynomial P).natDegree + 1 = 2 at h
    omega
  have hcut : cut ∉ P := by
    change φ cut ∉ Ideal.span {g}
    rw [hcut_map]
    exact hproper
  have hT : ∀ z ∈ T, z ∈ zeroLocus F P ∧ aeval z cut = 0 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    constructor
    · rw [monomialPoint_mem_zeroLocus_comap_iff hE]
      simpa [zeroLocus_span] using (hS x hx).1
    · rw [aeval_monomialPoint]
      change aeval x (φ cut) = 0
      rw [hcut_map]
      exact (hS x hx).2
  have h := ncard_inter_cut_le_of_retained_le (P := P) (1 : MvPolynomial E F) hcut
    (totalDegree_monomialLift_le_one q hq') T
    (fun z hz => ⟨(hT z hz).1, by simp⟩) (c := 1) zero_le_one (by
      intro Q hQ
      have hm := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
      have hz := principalCut_natDegree_affineHilbertPolynomial_add_one hcut hm
      rw [hdim] at hz
      obtain ⟨hf, hbound⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := F) Q (by omega)
      rw [mul_one]
      have hcard := Set.ncard_le_ncard (s := (T : Set (E → F)) ∩ zeroLocus F Q)
        Set.inter_subset_right hf
      exact le_trans (by exact_mod_cast hcard) hbound)
  have hset : (T : Set (E → F)) ∩ {z | aeval z cut = 0} = T :=
    Set.inter_eq_left.mpr (fun z hz => (hT z hz).2)
  rw [hset, Set.ncard_coe_finset, Nat.cast_one, one_mul, mul_one] at h
  change ((S.image (monomialPoint E)).card : ℚ) ≤ affineDegree P at h
  rw [Finset.card_image_of_injective _ (monomialPoint_injective hE)] at h
  exact_mod_cast h.trans (affineDegree_comap_cappedDegree_span_singleton_le hb hc hg0 hg)
end
end K1_13_5_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial Finset
variable {F : Type*} [Field F]
theorem eq_zero_of_many_contacts {ι : Type*} (S : Finset ι) (x : ι → F)
    (hx : Function.Injective x) (m : ℕ) (Q : Polynomial F)
    (hcontact : ∀ i∈S,(Polynomial.X-Polynomial.C (x i))^m∣Q)
    (hdeg : Q.natDegree<m*S.card) : Q=0 := by
  classical
  by_contra hQ
  have hp : (∏ i∈S,(Polynomial.X-Polynomial.C (x i))^m)∣Q := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      exact (Polynomial.pairwise_coprime_X_sub_C hx hij).pow
    · exact hcontact
  have hd := Polynomial.natDegree_le_of_dvd hp hQ
  have hne : ∀ i∈S,(Polynomial.X-Polynomial.C (x i))^m≠0 := by
    intro i hi
    exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.natDegree_prod _ _ hne] at hd
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,Nat.mul_one,
    Finset.sum_const,smul_eq_mul] at hd
  nlinarith
end
end K1_11
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_14
noncomputable section
open MvPolynomial Finset
variable {F : Type*} [Field F]
def graphExponent (p : ℕ) (e : Fin 2 →₀ ℕ) : ℕ := e 0+p*e 1
def frobeniusGraph (p : ℕ) : MvPolynomial (Fin 2) F →ₐ[F] Polynomial F :=
  aeval ![Polynomial.X,Polynomial.X^p]
theorem graphExponent_injOn (p : ℕ) (hp : 0<p) :
    Set.InjOn (graphExponent p) {e : Fin 2 →₀ ℕ | e 0<p} := by
  intro e he f hf h
  have hm := congrArg (fun n : ℕ => n%p) h
  simp only [graphExponent,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt hf] at hm
  have hmul : p*e 1=p*f 1 := by unfold graphExponent at h; omega
  have h1 : e 1=f 1 := Nat.eq_of_mul_eq_mul_left hp hmul
  ext i
  fin_cases i <;> assumption
theorem frobeniusGraph_monomial (p : ℕ) (e : Fin 2 →₀ ℕ) (a : F) :
    frobeniusGraph p (monomial e a)=Polynomial.monomial (graphExponent p e) a := by
  rw [frobeniusGraph,aeval_monomial]
  simp [Finsupp.prod_fintype,Fin.prod_univ_succ,graphExponent,← pow_mul,← pow_add,Polynomial.C_mul_X_pow_eq_monomial]
theorem frobeniusGraph_coeff (p : ℕ) (hp : 0<p) (Q : MvPolynomial (Fin 2) F)
    (hdegree : Q.degreeOf 0<p) (e : Fin 2 →₀ ℕ) (he : e∈Q.support) :
    (frobeniusGraph p Q).coeff (graphExponent p e)=Q.coeff e := by
  classical
  have hex : frobeniusGraph p Q=∑ f∈Q.support,Polynomial.monomial (graphExponent p f) (Q.coeff f) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum,frobeniusGraph_monomial]
  rw [hex,Polynomial.finsetSum_coeff]
  trans ((Polynomial.monomial (graphExponent p e) (Q.coeff e)).coeff (graphExponent p e))
  · apply Finset.sum_eq_single_of_mem e he
    intro f hf hfe
    rw [Polynomial.coeff_monomial,Finsupp.single_apply,ite_eq_right]
    intro h
    apply hfe
    apply graphExponent_injOn p hp
    · exact (le_degreeOf_of_mem_support 0 hf).trans_lt hdegree
    · exact (le_degreeOf_of_mem_support 0 he).trans_lt hdegree
    · exact h
  · simp
theorem frobeniusGraph_ne_zero (p : ℕ) (hp : 0<p) (Q : MvPolynomial (Fin 2) F)
    (hQ : Q≠0) (hdegree : Q.degreeOf 0<p) : frobeniusGraph p Q≠0 := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hQ
  intro hz
  have hh := frobeniusGraph_coeff p hp Q hdegree e he
  rw [hz,Polynomial.coeff_zero] at hh
  exact (mem_support_iff.mp he) hh.symm
theorem frobeniusGraph_degree (p a b : ℕ) (Q : MvPolynomial (Fin 2) F)
    (hA : Q.degreeOf 0≤a) (hB : Q.degreeOf 1≤b) :
    (frobeniusGraph p Q).natDegree≤a+p*b := by
  apply (natDegree_aeval_le_weightedTotalDegree ![Polynomial.X,Polynomial.X^p] Q).trans
  apply Finset.sup_le
  intro e he
  have h0 := (le_degreeOf_of_mem_support 0 he).trans hA
  have h1 := (le_degreeOf_of_mem_support 1 he).trans hB
  simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul]
  nlinarith
theorem frobenius_coefficient_exception_count (p a b : ℕ) (hp : 0<p)
    (Q : MvPolynomial (Fin 2) F) (hQ : Q≠0) (hA : Q.degreeOf 0≤a) (ha : a<p)
    (hB : Q.degreeOf 1≤b) (Γ : Finset F)
    (hΓ : ∀ γ∈Γ,MvPolynomial.eval ![γ,γ^p] Q=0) : Γ.card≤a+p*b := by
  have hn := frobeniusGraph_ne_zero p hp Q hQ (hA.trans_lt ha)
  have hcard : Γ.card≤(frobeniusGraph p Q).natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro γ hγ
    apply (Polynomial.mem_roots hn).mpr
    have he : (frobeniusGraph p Q).eval γ=MvPolynomial.eval ![γ,γ^p] Q := by
      have hmap : (Polynomial.evalRingHom γ).comp (frobeniusGraph (F:=F) p).toRingHom=
          MvPolynomial.eval ![γ,γ^p] := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [frobeniusGraph]
        · intro i
          fin_cases i <;> simp [frobeniusGraph]
      exact RingHom.congr_fun hmap Q
    change (frobeniusGraph p Q).eval γ=0
    rw [he]
    exact hΓ γ hγ
  exact hcard.trans (frobeniusGraph_degree p a b Q hA hB)
end
end K1_14
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_10
noncomputable section
open MvPolynomial Finset
variable {F : Type*} [Field F]
def graphExponent (p : ℕ) (e : Fin 2 →₀ ℕ) : ℕ := e 0+p*e 1
def frobeniusGraph (p : ℕ) : MvPolynomial (Fin 2) F →ₐ[F] Polynomial F :=
  aeval ![Polynomial.X,Polynomial.X^p]
theorem graphExponent_injOn (p : ℕ) (hp : 0<p) :
    Set.InjOn (graphExponent p) {e : Fin 2 →₀ ℕ | e 0<p} := by
  intro e he f hf h
  have hm := congrArg (fun n : ℕ => n%p) h
  simp only [graphExponent,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt hf] at hm
  have hmul : p*e 1=p*f 1 := by unfold graphExponent at h; omega
  have h1 : e 1=f 1 := Nat.eq_of_mul_eq_mul_left hp hmul
  ext i
  fin_cases i <;> assumption
theorem frobeniusGraph_monomial (p : ℕ) (e : Fin 2 →₀ ℕ) (a : F) :
    frobeniusGraph p (monomial e a)=Polynomial.monomial (graphExponent p e) a := by
  rw [frobeniusGraph,aeval_monomial]
  simp [Finsupp.prod_fintype,Fin.prod_univ_succ,graphExponent,← pow_mul,← pow_add,Polynomial.C_mul_X_pow_eq_monomial]
theorem frobeniusGraph_coeff (p : ℕ) (hp : 0<p) (Q : MvPolynomial (Fin 2) F)
    (hdegree : Q.degreeOf 0<p) (e : Fin 2 →₀ ℕ) (he : e∈Q.support) :
    (frobeniusGraph p Q).coeff (graphExponent p e)=Q.coeff e := by
  classical
  have hex : frobeniusGraph p Q=∑ f∈Q.support,Polynomial.monomial (graphExponent p f) (Q.coeff f) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum,frobeniusGraph_monomial]
  rw [hex,Polynomial.finsetSum_coeff]
  trans ((Polynomial.monomial (graphExponent p e) (Q.coeff e)).coeff (graphExponent p e))
  · apply Finset.sum_eq_single_of_mem e he
    intro f hf hfe
    have hdistinct : graphExponent p f ≠ graphExponent p e := by
      intro h
      apply hfe
      apply graphExponent_injOn p hp
      · exact (le_degreeOf_of_mem_support 0 hf).trans_lt hdegree
      · exact (le_degreeOf_of_mem_support 0 he).trans_lt hdegree
      · exact h
    simp [Polynomial.coeff_monomial, hdistinct]
  · simp
theorem frobeniusGraph_ne_zero (p : ℕ) (hp : 0<p) (Q : MvPolynomial (Fin 2) F)
    (hQ : Q≠0) (hdegree : Q.degreeOf 0<p) : frobeniusGraph p Q≠0 := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hQ
  intro hz
  have hh := frobeniusGraph_coeff p hp Q hdegree e he
  rw [hz,Polynomial.coeff_zero] at hh
  exact (mem_support_iff.mp he) hh.symm
theorem frobeniusGraph_degree (p a b : ℕ) (Q : MvPolynomial (Fin 2) F)
    (hA : Q.degreeOf 0≤a) (hB : Q.degreeOf 1≤b) :
    (frobeniusGraph p Q).natDegree≤a+p*b := by
  apply (natDegree_aeval_le_weightedTotalDegree ![Polynomial.X,Polynomial.X^p] Q).trans
  apply Finset.sup_le
  intro e he
  have h0 := (le_degreeOf_of_mem_support 0 he).trans hA
  have h1 := (le_degreeOf_of_mem_support 1 he).trans hB
  simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul]
  nlinarith
theorem frobenius_coefficient_exception_count (p a b : ℕ) (hp : 0<p)
    (Q : MvPolynomial (Fin 2) F) (hQ : Q≠0) (hA : Q.degreeOf 0≤a) (ha : a<p)
    (hB : Q.degreeOf 1≤b) (Γ : Finset F)
    (hΓ : ∀ γ∈Γ,MvPolynomial.eval ![γ,γ^p] Q=0) : Γ.card≤a+p*b := by
  have hn := frobeniusGraph_ne_zero p hp Q hQ (hA.trans_lt ha)
  have hcard : Γ.card≤(frobeniusGraph p Q).natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro γ hγ
    apply (Polynomial.mem_roots hn).mpr
    have he : (frobeniusGraph p Q).eval γ=MvPolynomial.eval ![γ,γ^p] Q := by
      have hmap : (Polynomial.evalRingHom γ).comp (frobeniusGraph (F:=F) p).toRingHom=
          MvPolynomial.eval ![γ,γ^p] := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [frobeniusGraph]
        · intro i
          fin_cases i <;> simp [frobeniusGraph]
      exact RingHom.congr_fun hmap Q
    change (frobeniusGraph p Q).eval γ=0
    rw [he]
    exact hΓ γ hγ
  exact hcard.trans (frobeniusGraph_degree p a b Q hA hB)
end
end K1_10
end
section
namespace K1_14_2_2_4_4
noncomputable section
open IsLocalRing
theorem linear_length {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x f g : R} {n : ℕ} (hx : x ∈ maximalIdeal R)
    (hd : 1 < (maximalIdeal R).height)
    (hf : f ∈ (maximalIdeal R) ^ n ⊔ Ideal.span {x})
    (hg : g ∈ (maximalIdeal R) ^ n ⊔ Ideal.span {x}) :
    (n : ℕ∞) ≤ Module.length R (R ⧸ Ideal.span {f, g}) := by
  let m := maximalIdeal R
  let A : Ideal R := Ideal.span {x}
  let J (i : ℕ) := A ⊔ m ^ i
  have hno (i : ℕ) : ¬ m ^ i ≤ A := by
    intro h
    have hmin : m ∈ A.minimalPrimes := by
      refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem m).mpr hx⟩, ?_⟩
      intro P hP _
      exact fun z hz => hP.1.mem_of_pow_mem i (hP.2 (h (Ideal.pow_mem_pow hz i)))
    let _ : A.IsPrincipal := ⟨⟨x, rfl⟩⟩
    exact (not_le_of_gt hd)
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing A hmin)
  have hstep (i : ℕ) : J (i + 1) < J i := by
    refine lt_of_le_of_ne (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ i)) _) ?_
    intro he
    apply hno i
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) (IsNoetherian.noetherian _)
    · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    · change m ^ i ≤ A ⊔ m • m ^ i
      rw [smul_eq_mul, ← pow_succ']
      change m ^ i ≤ J (i + 1)
      rw [he]
      exact le_sup_right
  have hlength (i : ℕ) : (i : ℕ∞) ≤ Order.coheight (J i : Submodule R R) := by
    induction i with
    | zero => simp
    | succ i ih =>
        rw [Nat.cast_succ]
        exact (add_le_add_left ih 1).trans
          (Order.coheight_add_one_le (show (J (i + 1) : Submodule R R) < J i from hstep i))
  rw [Module.length_quotient]
  apply (hlength n).trans
  apply Order.coheight_anti
  apply Ideal.span_le.mpr
  simpa [J, A, m, Set.insert_subset_iff, Set.singleton_subset_iff, sup_comm] using And.intro hf hg
def triangle : ℕ → ℕ
  | 0 => 0
  | k + 1 => triangle k + (k + 1)
private theorem two_mul_triangle (k : ℕ) : 2 * triangle k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change 2 * (triangle k + (k + 1)) = (k + 1) * (k + 1 + 1)
      nlinarith
private theorem triangle_truncation (k : ℕ) :
    triangle (k + k + 1) = (k + 1) ^ 2 + (triangle k + triangle k) := by
  have h := two_mul_triangle k
  have H := two_mul_triangle (k + k + 1)
  nlinarith
def multiplyToQuotient {R : Type*} [CommRing R] (A B : Ideal R) (x : R)
    (hx : ∀ r ∈ A, r * x ∈ B) : (R ⧸ A) →ₗ[R] (R ⧸ B) :=
  A.liftQ ((LinearMap.id : R →ₗ[R] R).smulRight (Ideal.Quotient.mk B x)) (by
    intro r hr
    simpa [Algebra.smul_def, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] using hx r hr)
theorem multiplyToQuotient_mk {R : Type*} [CommRing R] (A B : Ideal R) (x : R)
    (hx : ∀ r ∈ A, r * x ∈ B) (r : R) :
    multiplyToQuotient A B x hx (Ideal.Quotient.mk A r) = Ideal.Quotient.mk B (r * x) := by
  change r • Ideal.Quotient.mk B x = _
  simp [Algebra.smul_def]
theorem square_length_of_hilbert {R : Type*} [CommRing R] (m : Ideal R)
    (hh : ∀ i, Module.length R (R ⧸ m ^ i) = (triangle i : ℕ∞))
    {f g : R} {n : ℕ} (hn : 0 < n) (hf : f ∈ m ^ n) (hg : g ∈ m ^ n) :
    (↑(n ^ 2 : ℕ) : ℕ∞) ≤ Module.length R (R ⧸ Ideal.span {f, g}) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let T := m ^ (k + k + 1)
  let J : Ideal R := Ideal.span {f, g}
  have hmul (x : R) (hx : x ∈ m ^ (k + 1)) (r : R) (hr : r ∈ m ^ k) :
      r * x ∈ T := by
    have h := Ideal.mul_mem_mul hr hx
    rwa [← pow_add, ← Nat.add_assoc] at h
  let F := multiplyToQuotient (m ^ k) T f (hmul f hf)
  let G := multiplyToQuotient (m ^ k) T g (hmul g hg)
  let H := LinearMap.coprod F G
  let q := Submodule.factor (show (T : Submodule R R) ≤ T ⊔ J from le_sup_left)
  have hker : LinearMap.ker q = LinearMap.range H := by
    ext z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (T ⊔ J) z = 0 ↔ Ideal.Quotient.mk T z ∈ LinearMap.range H
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hb
      refine ⟨(Ideal.Quotient.mk _ c, Ideal.Quotient.mk _ d), ?_⟩
      simp [H, F, G, multiplyToQuotient_mk, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    · rintro ⟨⟨c, d⟩, he⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      have he' : Ideal.Quotient.mk T (c * f + d * g) = Ideal.Quotient.mk T z := by
        simpa [H, F, G, multiplyToQuotient_mk, map_add] using he
      rw [Ideal.Quotient.eq] at he'
      have hz : z = (-(c * f + d * g - z)) + (c * f + d * g) := by ring
      rw [hz]
      exact (T ⊔ J).add_mem (Ideal.mem_sup_left (T.neg_mem he'))
        (Ideal.mem_sup_right (Ideal.mem_span_pair.mpr ⟨c, d, rfl⟩))
  have hq := Module.length_eq_add_of_exact (LinearMap.ker q).subtype q
    (Submodule.subtype_injective _) (Submodule.factor_surjective _)
    (LinearMap.exact_subtype_ker_map q)
  have hsmall := Module.length_le_of_surjective H.rangeRestrict H.surjective_rangeRestrict
  rw [← hker, Module.length_prod, hh] at hsmall
  have hsum : (↑((k + 1) ^ 2 : ℕ) : ℕ∞) + ((triangle k : ℕ∞) + triangle k) ≤
      Module.length R (R ⧸ (T ⊔ J : Ideal R)) + ((triangle k : ℕ∞) + triangle k) := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← triangle_truncation, ← hh]
    change Module.length R (R ⧸ T) ≤ _
    rw [hq, Nat.cast_add, add_comm (Module.length R ↥(LinearMap.ker q))]
    exact add_le_add_right hsmall _
  exact ((ENat.add_le_add_iff_right (by rw [← Nat.cast_add]; exact ENat.natCast_ne_top _)).mp hsum).trans
    (Module.length_le_of_surjective (Submodule.factor (show J ≤ T ⊔ J from le_sup_right))
      (Submodule.factor_surjective _))
end
end K1_14_2_2_4_4
end
section
namespace K1_14_2_2_4_4
noncomputable section
open IsLocalRing
private theorem length_of_colon {R : Type*} [CommRing R] (A B : Ideal R) (x : R)
    (h : ∀ r, r * x ∈ B ↔ r ∈ A) :
    Module.length R (R ⧸ B) =
      Module.length R (R ⧸ A) + Module.length R (R ⧸ (B ⊔ Ideal.span {x} : Ideal R)) := by
  let f := multiplyToQuotient A B x (fun r hr => (h r).mpr hr)
  let q := Submodule.factor (show (B : Submodule R R) ≤ B ⊔ Ideal.span {x} from le_sup_left)
  have hfi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro u hu
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    change f (Ideal.Quotient.mk A u) = 0 at hu
    rw [show f (Ideal.Quotient.mk A u) = Ideal.Quotient.mk B (u * x) from
      multiplyToQuotient_mk _ _ _ _ _, Ideal.Quotient.eq_zero_iff_mem] at hu
    change Ideal.Quotient.mk A u = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h u).mp hu)
  have hqf : Function.Exact f q := by
    apply LinearMap.exact_iff.mpr
    ext u
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    change Ideal.Quotient.mk (B ⊔ Ideal.span {x}) u = 0 ↔
      Ideal.Quotient.mk B u ∈ LinearMap.range f
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro hu
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨Ideal.Quotient.mk A c, ?_⟩
      simp [f, multiplyToQuotient_mk, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, mul_comm]
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hz' := Ideal.Quotient.eq.mp
        (hz.symm.trans (multiplyToQuotient_mk A B x (fun r hr => (h r).mpr hr) z))
      have hs := (B ⊔ Ideal.span {x}).add_mem (Ideal.mem_sup_left hz')
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨z, mul_comm _ _⟩))
      rwa [sub_add_cancel] at hs
  exact Module.length_eq_add_of_exact f q hfi (Submodule.factor_surjective _) hqf
private theorem power_decompose {R : Type*} [CommRing R]
    {m X Y : Ideal R} (h : m = X ⊔ Y) (k : ℕ) :
    m ^ (k + 1) = X * m ^ k ⊔ Y ^ (k + 1) := by
  have hX : X ≤ m := h ▸ le_sup_left
  have hY : Y ≤ m := h ▸ le_sup_right
  induction k with
  | zero => simpa using h
  | succ k ih =>
      apply le_antisymm
      · calc
          m ^ (k + 1 + 1) = X * m ^ (k + 1) ⊔ Y * m ^ (k + 1) := by
            rw [pow_succ']
            exact (congrArg (fun I => I * m ^ (k + 1)) h).trans (Ideal.sup_mul _ _ _)
          _ = X * m ^ (k + 1) ⊔ (Y * (X * m ^ k) ⊔ Y ^ (k + 1 + 1)) := by
            congr 1
            conv_lhs => rw [ih]
            rw [Ideal.mul_sup, ← pow_succ']
          _ ≤ _ := by
            rw [← sup_assoc]
            apply sup_le_sup_right
            apply sup_le le_rfl
            rw [← mul_assoc, mul_comm Y X, mul_assoc, pow_succ']
            exact Ideal.mul_mono le_rfl (Ideal.mul_mono hY le_rfl)
      · apply sup_le
        · calc
            X * m ^ (k + 1) ≤ m * m ^ (k + 1) := Ideal.mul_mono hX le_rfl
            _ = m ^ (k + 1 + 1) := (pow_succ' _ _).symm
        · exact pow_le_pow_left' hY _
private theorem quotient_length_two_generators {R : Type*} [CommRing R] [IsLocalRing R]
    [IsDomain R] {x y : R} (hx : x ≠ 0) (hprime : (Ideal.span {x} : Ideal R).IsPrime)
    (hy : y ∉ (Ideal.span {x} : Ideal R))
    (hmax : maximalIdeal R = (Ideal.span {x} : Ideal R) ⊔ Ideal.span {y}) (k : ℕ) :
    Module.length R (R ⧸ (maximalIdeal R) ^ k) = (triangle k : ℕ∞) := by
  let m := maximalIdeal R
  let X : Ideal R := Ideal.span {x}
  let Y : Ideal R := Ideal.span {y}
  have hxm : x ∈ m := by
    change x ∈ maximalIdeal R
    rw [hmax]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  have hym : y ∈ m := by
    change y ∈ maximalIdeal R
    rw [hmax]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)
  have hyY (i : ℕ) : y ^ i ∈ Y ^ i := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self y) i
  have hpow (i : ℕ) : X ⊔ m ^ i = X ⊔ Y ^ i := by
    cases i with
    | zero => simp
    | succ i =>
        rw [power_decompose hmax, ← sup_assoc,
          sup_eq_left.mpr (Ideal.mul_le_left : X * m ^ i ≤ X)]
  have hcolonX (i : ℕ) (r : R) : r * x ∈ m ^ (i + 1) ↔ r ∈ m ^ i := by
    constructor
    · intro h
      rw [power_decompose hmax] at h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
      obtain ⟨c, hc, rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
      rw [Ideal.span_singleton_pow] at hb
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have hbX : y ^ (i + 1) * d ∈ X := by
        rw [show y ^ (i + 1) * d = r * x - x * c by rw [← hab]; ring]
        apply X.sub_mem <;> exact Ideal.mem_span_singleton.mpr (by
          first | exact ⟨r, mul_comm _ _⟩ | exact ⟨c, rfl⟩)
      have hdX : d ∈ X := (hprime.mem_or_mem hbX).resolve_left
        (fun hp => hy (hprime.mem_of_pow_mem _ hp))
      obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton.mp hdX
      have hr : r = c + y ^ (i + 1) * e := by
        apply mul_left_cancel₀ hx
        calc
          x * r = r * x := mul_comm _ _
          _ = x * c + y ^ (i + 1) * (x * e) := hab.symm
          _ = x * (c + y ^ (i + 1) * e) := by ring
      rw [hr]
      exact (m ^ i).add_mem hc ((m ^ i).mul_mem_right _
        (Ideal.pow_le_pow_right (Nat.le_succ i) (Ideal.pow_mem_pow hym _)))
    · intro hr
      rw [pow_succ]
      exact Ideal.mul_mem_mul hr hxm
  have hcolonY (i : ℕ) (r : R) :
      r * y ∈ X ⊔ Y ^ (i + 1) ↔ r ∈ X ⊔ Y ^ i := by
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
      rw [Ideal.span_singleton_pow] at hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have hh : (r - y ^ i * c) * y ∈ X := by
        have he : a = r * y - y ^ (i + 1) * c := eq_sub_of_add_eq hab
        convert ha using 1
        rw [he, pow_succ]
        ring
      exact (Submodule.mem_sup.mpr
        ⟨r - y ^ i * c, (hprime.mem_or_mem hh).resolve_right hy, y ^ i * c,
          (Y ^ i).mul_mem_right _ (hyY i), sub_add_cancel _ _⟩)
    · intro h
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
      rw [add_mul]
      have hbY : b * y ∈ Y ^ (i + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hb (Ideal.mem_span_singleton_self y)
      exact (X ⊔ Y ^ (i + 1)).add_mem (Ideal.mem_sup_left (X.mul_mem_right _ ha))
        (Ideal.mem_sup_right hbY)
  have hm_one : Module.length R (R ⧸ m) = 1 := by
    rw [Module.length_quotient]
    have hc : IsCoatom (m : Submodule R R) := Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R)
    apply le_antisymm
    · apply (Order.coheight_le_coe_iff (n := 1)).mpr
      intro z hz
      rw [hc.2 z hz]
      simp
    · simpa using (Order.coheight_add_one_le hc.lt_top)
  have hYLength (i : ℕ) : Module.length R (R ⧸ (X ⊔ Y ^ i : Ideal R)) = (i : ℕ∞) := by
    induction i with
    | zero => simp
    | succ i ih =>
        have he : (X ⊔ Y ^ (i + 1)) ⊔ Y = m := by
          rw [sup_assoc, sup_eq_right.mpr (Ideal.pow_le_pow_right (show 1 ≤ i + 1 by omega)
            |>.trans_eq (pow_one Y)), ← hmax]
        rw [length_of_colon _ _ y (hcolonY i), ih, he, hm_one, Nat.cast_succ]
  induction k with
  | zero => simp [triangle]
  | succ k ih =>
      change Module.length R (R ⧸ m ^ (k + 1)) = _
      rw [length_of_colon _ _ x (hcolonX k), ih, sup_comm, hpow, hYLength, triangle]
      simp only [Nat.cast_add, Nat.cast_succ]
theorem regular_surface_hilbert {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsRegularLocalRing R] (hd : ringKrullDim R = 2) (i : ℕ) :
    Module.length R (R ⧸ (maximalIdeal R) ^ i) = (triangle i : ℕ∞) := by
  classical
  let m := maximalIdeal R
  have hdim : m.spanFinrank = 2 := by
    have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hd
    exact_mod_cast h
  have hfg : (m : Submodule R R).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  rw [hdim] at hs
  obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hs
  have hmax : m = (Ideal.span {x} : Ideal R) ⊔ Ideal.span {y} := by
    rw [← Ideal.span_insert]
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hspan.symm
  have not_principal (z : R) : m ≠ Ideal.span {z} := by
    intro he
    have ht := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton z)
    change (Ideal.span {z}).spanFinrank ≤ _ at ht
    rw [← he, hdim, Set.ncard_singleton] at ht
    omega
  have hx : x ∈ m := hmax ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  have hy' : y ∉ (Ideal.span {x} : Ideal R) := fun hy =>
    not_principal x (hmax.trans (sup_eq_left.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr hy)))
  have hx' : x ∉ m ^ 2 := by
    intro h
    apply not_principal y
    apply le_antisymm _ (hmax ▸ le_sup_right)
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) (IsNoetherian.noetherian _)
    · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    · rw [smul_eq_mul, ← pow_two]
      calc
        m = (Ideal.span {x} : Ideal R) ⊔ Ideal.span {y} := hmax
        _ ≤ _ := sup_le
          ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_sup_right h)) le_sup_left
  have hp : Prime x := irreducible_iff_prime.mp
    ⟨(mem_maximalIdeal _).mp hx, fun a b hab => by
      by_contra! hn
      apply hx'
      simpa [← hab, pow_two] using Ideal.mul_mem_mul
        ((mem_maximalIdeal _).mpr hn.1) ((mem_maximalIdeal _).mpr hn.2)⟩
  exact quotient_length_two_generators hp.ne_zero ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hy' hmax i
end
end K1_14_2_2_4_4
end
section
namespace Sol1
open Finset Module
theorem exists_avoiding_subspaces_card_le
    {K V I : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V]
    (s : Finset I) (p : I → Submodule K V)
    (hp : ∀ i ∈ s, p i ≠ ⊤) (hs : s.card ≤ Fintype.card K) :
    ∃ v : V, ∀ i ∈ s, v ∉ p i := by
  classical
  by_cases he : s = ∅
  · subst s
    exact ⟨0, by simp⟩
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
  let q := Fintype.card K
  let d := Module.finrank K V
  let N := q ^ (d - 1)
  have hq : 1 < q := Fintype.one_lt_card
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt (hp i₀ hi₀))
  have hN : 0 < N := pow_pos (by omega : 0 < q) _
  have hfull : q * N = Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := K)]
    exact (mul_comm _ _).trans (Nat.pow_pred_mul hd)
  let A : I → Finset V := fun i => Finset.univ.filter fun x => x ∈ p i
  have hz : ∀ i, (0 : V) ∈ A i := by intro i; simp [A]
  have hA : ∀ i ∈ s, (A i).card ≤ N := by
    intro i hi
    change (Finset.univ.filter fun x : V => x ∈ p i).card ≤ N
    rw [← Fintype.card_subtype (fun x : V => x ∈ p i)]
    rw [Module.card_eq_pow_finrank (K := K)]
    change q ^ Module.finrank K (p i) ≤ q ^ (d - 1)
    have hr := Submodule.finrank_lt (hp i hi)
    gcongr
    omega
  let U := s.biUnion fun i => (A i).erase 0
  have hU : U.card ≤ q * (N - 1) := by
    apply (Finset.card_biUnion_le_card_mul s (fun i => (A i).erase 0) (N - 1) ?_).trans
    · exact Nat.mul_le_mul_right _ hs
    · intro i hi
      have hzero := Finset.card_erase_add_one (hz i)
      have hbound := hA i hi
      omega
  have hcomp : (Finset.univ.erase (0 : V)).card + 1 = Fintype.card V := by
    simpa using (Finset.card_erase_add_one (Finset.mem_univ (0 : V)))
  have hstrict : U.card < (Finset.univ.erase (0 : V)).card := by
    have hprod : q * (N - 1) = q * N - q := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hprod, hfull] at hU
    have hV : q ≤ Fintype.card V := by
      rw [← hfull]
      nlinarith
    omega
  obtain ⟨v, hv, hvU⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  refine ⟨v, ?_⟩
  intro i hi hvp
  apply hvU
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hv).1, by simpa [A] using hvp⟩⟩
theorem exists_row_projection
    {K I R : Type*} [Field K] [Fintype K] [Fintype R]
    (s : Finset I) (v : I → R → K)
    (hv : ∀ i ∈ s, v i ≠ 0) (hs : s.card ≤ Fintype.card K) :
    ∃ lambda : R → K, ∀ i ∈ s, (∑ j, lambda j * v i j) ≠ 0 := by
  classical
  let f : I → ((R → K) →ₗ[K] K) := fun i =>
    { toFun := fun lambda => ∑ j, lambda j * v i j
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.mul_sum, mul_assoc] }
  have hp : ∀ i ∈ s, LinearMap.ker (f i) ≠ ⊤ := by
    intro i hi htop
    obtain ⟨j, hj⟩ : ∃ j, v i j ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact hv i hi (funext hn)
    have heval : f i (Pi.single j 1) = v i j := by simp [f, Pi.single_apply]
    have hz : (Pi.single j 1 : R → K) ∈ LinearMap.ker (f i) := by rw [htop]; trivial
    change f i (Pi.single j 1) = 0 at hz
    exact hj (heval.symm.trans hz)
  obtain ⟨lambda, hlambda⟩ := exists_avoiding_subspaces_card_le s
    (fun i => LinearMap.ker (f i)) hp hs
  exact ⟨lambda, by simpa [f] using hlambda⟩
end Sol1
end
section
namespace Sol1.FiniteRowProjection
noncomputable section
open scoped BigOperators
variable {K I R : Type*} [Field K] [Fintype K] [Fintype R]
def project (lambda : R → K) (f : I → R → K) : I → K :=
  fun i ↦ ∑ r, lambda r * f i r
omit [Field K] [Fintype K] [Fintype R] in
private theorem exists_coordinate_ne {f g : I → R → K} (hne : f ≠ g) :
    ∃ i, f i ≠ g i := by
  by_contra h
  push Not at h
  exact hne (funext h)
theorem exists_project_injective (P : Finset (I → R → K))
    (hroom : P.card ^ 2 ≤ Fintype.card K) :
    ∃ lambda : R → K, Set.InjOn (project (I := I) lambda) (P : Set (I → R → K)) := by
  classical
  let pairs := (P.product P).filter fun fg ↦ fg.1 ≠ fg.2
  let coordinate : pairs → I := fun fg ↦
    Classical.choose (exists_coordinate_ne (Finset.mem_filter.mp fg.property).2)
  let residual : pairs → R → K := fun fg ↦ fg.val.1 (coordinate fg) - fg.val.2 (coordinate fg)
  have hresidual : ∀ fg : pairs, residual fg ≠ 0 := by
    intro fg
    exact sub_ne_zero.mpr (Classical.choose_spec
      (exists_coordinate_ne (Finset.mem_filter.mp fg.property).2))
  have hpairs : (Finset.univ : Finset pairs).card ≤ Fintype.card K := by
    rw [Finset.card_univ, Fintype.card_coe]
    calc
      pairs.card ≤ (P.product P).card := Finset.card_filter_le _ _
      _ = P.card ^ 2 := by simp [pow_two]
      _ ≤ Fintype.card K := hroom
  obtain ⟨lambda, hlambda⟩ := Sol1.exists_row_projection
    (Finset.univ : Finset pairs) residual (fun fg _ ↦ hresidual fg) hpairs
  refine ⟨lambda, ?_⟩
  intro f hf g hg heq
  by_contra hne
  let fg : pairs := ⟨(f,g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf,hg⟩, hne⟩⟩
  apply hlambda fg (Finset.mem_univ _)
  have he := congrFun heq (coordinate fg)
  change (∑ r, lambda r * f (coordinate fg) r) =
    ∑ r, lambda r * g (coordinate fg) r at he
  change (∑ r, lambda r * (f (coordinate fg) r - g (coordinate fg) r)) = 0
  simpa only [mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr he
omit [Fintype K] in
theorem project_mem (C : Submodule K (I → K)) (lambda : R → K)
    (f : I → R → K) (hf : ∀ r, (fun i ↦ f i r) ∈ C) : project lambda f ∈ C := by
  classical
  have hm : (∑ r, lambda r • (fun i ↦ f i r)) ∈ C :=
    C.sum_mem (fun r _ ↦ C.smul_mem (lambda r) (hf r))
  have heq : project lambda f = ∑ r, lambda r • (fun i ↦ f i r) := by
    ext i
    simp [project]
  rw [heq]
  exact hm
open Classical in
def agreementCard [Fintype I] {A : Type*} (f w : I → A) : ℕ :=
  (Finset.univ.filter fun i ↦ f i = w i).card
omit [Field K] [Fintype K] [Fintype R] in
theorem agreementCard_mono [Fintype I] {A B : Type*}
    (f w : I → A) (g z : I → B) (h : ∀ i, f i = w i → g i = z i) :
    agreementCard f w ≤ agreementCard g z := by
  classical
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩
omit [Fintype K] in
theorem agreementCard_le_project [Fintype I] (lambda : R → K) (f w : I → R → K) :
    agreementCard f w ≤ agreementCard (project lambda f) (project lambda w) := by
  classical
  apply agreementCard_mono
  intro i he
  simp only [project, he]
theorem finset_vector_list_card_le [Fintype I]
    (C : Submodule K (I → K)) (A B : ℕ)
    (hroom : (B + 1) ^ 2 ≤ Fintype.card K)
    (hscalar : ∀ w : I → K, ∀ P : Finset (I → K),
      (∀ f ∈ P, f ∈ C ∧ A ≤ agreementCard f w) → P.card ≤ B)
    (w : I → R → K) (P : Finset (I → R → K))
    (hP : ∀ f ∈ P, (∀ r, (fun i ↦ f i r) ∈ C) ∧ A ≤ agreementCard f w) :
    P.card ≤ B := by
  classical
  by_contra hlarge
  have hsize : B + 1 ≤ P.card := by omega
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨lambda, hinj⟩ := exists_project_injective Q (by simpa only [hQcard] using hroom)
  have hprojected : ∀ f ∈ Q.image (project lambda),
      f ∈ C ∧ A ≤ agreementCard f (project lambda w) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hcode, hagree⟩ := hP g (hQP hg)
    exact ⟨project_mem C lambda g hcode,
      hagree.trans (agreementCard_le_project lambda g w)⟩
  have hbound := hscalar (project lambda w) (Q.image (project lambda)) hprojected
  rw [Finset.card_image_of_injOn hinj, hQcard] at hbound
  omega
end
end Sol1.FiniteRowProjection
end
section
namespace Sol1.C64
open Code LinearCode CoreDefinitions
noncomputable section
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 0
variable {K I R : Type} [Field K] [Fintype K] [Fintype I] [Fintype R]
theorem exists_projected_bad_family (C D : ModuleCode I K K) (delta : ℝ)
    (U : Fin 2 → I → R → K) (hU : ∀ j r, (fun i ↦ U j i r) ∈ D)
    (S : Finset K) (hs : (S.card : ℕ∞) ≤ ENat.card K)
    (hbad : ∀ gamma ∈ S, IsMCA (AffineLineGenerator K) (C^⋈R) gamma U delta) :
    ∃ V : Fin 2 → I → K, (∀ j, V j ∈ D) ∧
      ∀ gamma ∈ S, IsMCA (AffineLineGenerator K) C gamma V delta := by
  classical
  choose! T hT using hbad
  obtain ⟨lambda,hlambda⟩ := Code.exists_rowFunctional_forall_notMem C U S T hs
    (fun gamma hg ↦ (hT gamma hg).2.2)
  let V : Fin 2 → I → K := fun j i ↦ ∑ r, lambda r • U j i r
  refine ⟨V,?_,?_⟩
  · intro j
    have heq : V j = ∑ r, lambda r • (fun i ↦ U j i r) := by
      ext i
      simp [V]
    rw [heq]
    exact D.sum_mem (fun r _ ↦ D.smul_mem (lambda r) (hU j r))
  · intro gamma hg
    refine ⟨T gamma,(hT gamma hg).1,?_,hlambda gamma hg⟩
    have hcomb := Code.projectedWord_rowCombination_mem C _ (T gamma) lambda (hT gamma hg).2.1
    have hfun : (fun i ↦ ∑ r, lambda r • (∑ j, (AffineLineGenerator K gamma j) • U j i) r) =
        fun i ↦ ∑ j, (AffineLineGenerator K gamma j) • V j i := by
      funext i
      simp only [V,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ smul_comm _ _ _
    rwa [hfun] at hcomb
theorem restricted_interleaved_card_le (C D : ModuleCode I K K) (delta : ℝ) (B : ℕ)
    (hroom : B+1 ≤ Fintype.card K)
    (hscalar : ∀ V : Fin 2 → I → K, (∀ j, V j ∈ D) → ∀ S : Finset K,
      (∀ gamma ∈ S, IsMCA (AffineLineGenerator K) C gamma V delta) → S.card ≤ B)
    (U : Fin 2 → I → R → K) (hU : ∀ j r, (fun i ↦ U j i r) ∈ D)
    (S : Finset K) (hbad : ∀ gamma ∈ S, IsMCA (AffineLineGenerator K) (C^⋈R) gamma U delta) :
    S.card ≤ B := by
  classical
  by_contra hlarge
  have hsize : B+1 ≤ S.card := by omega
  obtain ⟨Q,hQS,hQcard⟩ := Finset.exists_subset_card_eq hsize
  have hroom' : (Q.card : ℕ∞) ≤ ENat.card K := by
    rw [hQcard,ENat.card_eq_coe_fintype_card]
    exact_mod_cast hroom
  obtain ⟨V,hV,hbadV⟩ := exists_projected_bad_family C D delta U hU Q hroom'
    (fun gamma hg ↦ hbad gamma (hQS hg))
  have hcount := hscalar V hV Q hbadV
  rw [hQcard] at hcount
  omega
end
end Sol1.C64
end
end Merged_Fast012
end ZMerged_Fast012
end
