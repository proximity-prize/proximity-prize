import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.LineEval68
import ProximityPrize.SubmissionLower.R6966ProofPadeRank
set_option Elab.async false
/-
Copyright (c) 2025 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir, Bolton Bailey
-/
-- Adapted from Mathlib/Algebra/MvPolynomial/NoZeroDivisors.lean.
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]
theorem totalDegree_le_of_dvd_of_isDomain {f g : MvPolynomial σ R}
    (h : f ∣ g) (hg : g ≠ 0) :
    f.totalDegree ≤ g.totalDegree := by
  obtain ⟨r, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (by aesop) (by aesop)]
  lia

end MvPolynomial
section
set_option autoImplicit false
namespace K1_13_6_1_4_3_3_1
open Ideal
private theorem mul_mem_square_iff {R : Type*} [CommRing R] (I : Ideal R) (a x : R)
    (hreg : ∀ y, a * y ∈ I → y ∈ I) :
    a * x ∈ I ⊔ span {a ^ 2} ↔ x ∈ I ⊔ span {a} := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hv
    have he : a * (x - a * r) = u := by
      calc
        a * (x - a * r) = a * x - a ^ 2 * r := by ring
        _ = u := by rw [← huv, add_sub_cancel_right]
    exact Submodule.mem_sup.mpr
      ⟨x - a * r, hreg _ (he ▸ hu), a * r, mem_span_singleton.mpr ⟨r, rfl⟩,
        sub_add_cancel _ _⟩
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hv
    exact Submodule.mem_sup.mpr
      ⟨a * u, I.mul_mem_left _ hu, a ^ 2 * r, mem_span_singleton.mpr ⟨r, rfl⟩,
        by rw [mul_add, pow_two, mul_assoc]⟩
theorem square_length {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (I : Ideal R) (a : R) (hreg : ∀ y, a * y ∈ I → y ∈ I)
    [Module.Finite k (R ⧸ (I ⊔ span {a}))] :
    Module.Finite k (R ⧸ (I ⊔ span {a ^ 2})) ∧
      Module.finrank k (R ⧸ (I ⊔ span {a ^ 2})) =
        2 * Module.finrank k (R ⧸ (I ⊔ span {a})) := by
  let J : Ideal R := I ⊔ span {a}
  let J₂ : Ideal R := I ⊔ span {a ^ 2}
  change Module.Finite k (R ⧸ J₂) ∧ Module.finrank k (R ⧸ J₂) = 2 * Module.finrank k (R ⧸ J)
  have hle : J₂ ≤ J := sup_le_sup_left
    (span_singleton_le_span_singleton.mpr (dvd_pow_self a (by decide))) I
  let π : (R ⧸ J₂) →ₗ[k] (R ⧸ J) := (Ideal.Quotient.factorₐ k hle).toLinearMap
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hle
  let m : R →ₗ[k] (R ⧸ J₂) :=
    (Ideal.Quotient.mkₐ k J₂).toLinearMap.comp (LinearMap.mulLeft k a)
  let Jk : Submodule k R := J.restrictScalars k
  have hm (x : R) : m x = 0 ↔ x ∈ J := by
    change Ideal.Quotient.mk J₂ (a * x) = 0 ↔ x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact mul_mem_square_iff I a x hreg
  let ι : (R ⧸ J) →ₗ[k] (R ⧸ J₂) :=
    Jk.liftQ m (fun x hx => LinearMap.mem_ker.mpr ((hm x).mpr hx))
  have hι (x : R) : ι (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J₂ (a * x) := rfl
  have hinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hm x).mp (LinearMap.mem_ker.mp hz))
  have hexact : Function.Exact ι π := by
    rw [LinearMap.exact_iff]
    ext z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hx : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hz)
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := mem_span_singleton.mp hv
      refine ⟨Ideal.Quotient.mk J r, ?_⟩
      rw [hι, ← huv, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr ((show I ≤ J₂ from le_sup_left) hu),
        zero_add]
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [hι]
      apply LinearMap.mem_ker.mpr
      change Ideal.Quotient.mk J (a * x) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show span {a} ≤ J from le_sup_right) (mem_span_singleton.mpr ⟨x, rfl⟩))
  have hfin : Module.Finite k (R ⧸ J₂) := Module.Finite.of_exact hexact hπ
  refine ⟨hfin, ?_⟩
  have hlen := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top, LinearMap.exact_iff.mp hexact,
    LinearMap.finrank_range_of_inj hinj] at hlen
  simpa only [two_mul] using hlen.symm
end K1_13_6_1_4_3_3_1
end
section
namespace K1_13_7_3
noncomputable section
open MvPolynomial
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
private def project (φ : L →ₗ[F] F) (P : MvPolynomial (Fin 3) L) :
    MvPolynomial (Fin 3) F :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) P.coeff)
private theorem coeff_project (φ : L →ₗ[F] F) (P : MvPolynomial (Fin 3) L)
    (m : Fin 3 →₀ ℕ) : (project φ P).coeff m = φ (P.coeff m) :=
  Finsupp.mapRange_apply (hf := map_zero φ)
private theorem project_mul (φ : L →ₗ[F] F) (P : MvPolynomial (Fin 3) F)
    (V : MvPolynomial (Fin 3) L) :
    project φ (MvPolynomial.map (algebraMap F L) P * V) = P * project φ V := by
  ext m
  simp only [coeff_project, coeff_mul, coeff_map, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
private theorem project_total_le (φ : L →ₗ[F] F) (V : MvPolynomial (Fin 3) L) :
    (project φ V).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun m hm => le_totalDegree ?_
  rw [MvPolynomial.mem_support_iff, coeff_project] at hm
  exact MvPolynomial.mem_support_iff.mpr fun h => hm (by rw [h, map_zero])
theorem relPrime_map_field (P Q : MvPolynomial (Fin 3) F)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hrel : IsRelPrime P Q) :
    IsRelPrime (MvPolynomial.map (algebraMap F L) P)
      (MvPolynomial.map (algebraMap F L) Q) := by
  let i := algebraMap F L
  have hi : Function.Injective i := i.injective
  have hmap : Function.Injective (MvPolynomial.map (σ := Fin 3) i) := MvPolynomial.map_injective _ hi
  rintro D ⟨U, hU⟩ ⟨V, hV⟩
  by_contra hD
  have hv : V ≠ 0 := by
    intro hz
    exact hQ (hmap (by rw [hV, hz, mul_zero, map_zero]))
  have hd : D ≠ 0 := by
    intro hz
    exact hP (hmap (by rw [hU, hz, zero_mul, map_zero]))
  have hdeg : 0 < D.totalDegree := by
    by_contra! h
    have hc : D = C (D.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have hn : D.coeff 0 ≠ 0 := by
      intro hz
      exact hd (by rw [hc, hz, map_zero])
    exact hD (hc ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  obtain ⟨m, hm⟩ := support_nonempty.mpr hv
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero F (MvPolynomial.mem_support_iff.mp hm)
  have hpv : project φ V ≠ 0 := fun h => hφ (by
    simpa [coeff_project] using congrArg (fun G : MvPolynomial (Fin 3) F => G.coeff m) h)
  have hsyzygy : P * project φ V = Q * project φ U := by
    rw [← project_mul, ← project_mul]
    change project φ (MvPolynomial.map i P * V) = project φ (MvPolynomial.map i Q * U)
    rw [hU, hV, mul_assoc, mul_assoc, mul_comm U V]
  have hdiv : Q ∣ project φ V :=
    hrel.symm.dvd_of_dvd_mul_left ⟨project φ U, hsyzygy⟩
  have hle := (totalDegree_le_of_dvd_of_isDomain hdiv hpv).trans (project_total_le φ V)
  have heq : Q.totalDegree = D.totalDegree + V.totalDegree := by
    change (Finset.sup Q.support _) = _
    rw [← support_map_of_injective Q hi]
    change (MvPolynomial.map i Q).totalDegree = _
    rw [hV, totalDegree_mul_of_isDomain hd hv]
  omega
end
end K1_13_7_3
end
section
namespace K1_13_6_1_4_3_2
noncomputable section
open scoped BigOperators
open LinearMap Submodule
section Length
variable {R : Type*} [CommRing R]
private theorem length_step (S K : Type*) [CommRing S] [CommRing K]
    [Algebra R S] [Algebra K S] [Module.Flat R S]
    (I Q : Ideal R) (x : R)
    (hQ : (⊥ : Submodule R (R ⧸ I)).colon {I.mkQ x} = Q) :
    Module.length K (S ⧸ I.map (algebraMap R S)) =
      Module.length K (S ⧸ Q.map (algebraMap R S)) +
        Module.length K (S ⧸ (I ⊔ Ideal.span {x}).map (algebraMap R S)) := by
  let N := I ⊔ Ideal.span {x}
  let f₀ := toSpanSingleton R (R ⧸ I) (I.mkQ x)
  have hf₀ : ker f₀ = Q := by
    rw [← hQ]
    ext a
    simp [f₀, mem_colon_singleton]
  let f : (R ⧸ Q) →ₗ[R] (R ⧸ I) := Q.liftQ f₀ hf₀.ge
  let hIN : I ≤ N := le_sup_left
  let g : (R ⧸ I) →ₗ[R] (R ⧸ N) := I.mapQ N LinearMap.id (by simpa using hIN)
  have hf : Function.Injective f :=
    ker_eq_bot.mp (Q.ker_liftQ_eq_bot f₀ hf₀.ge hf₀.le)
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨z, rfl⟩ := N.mkQ_surjective z
    exact ⟨I.mkQ z, rfl⟩
  have hfg : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    have hrange : range f = Submodule.map I.mkQ (Ideal.span {x}) := by
      dsimp only [f, f₀]
      rw [range_liftQ, LinearMap.range_toSpanSingleton,
        Ideal.span, Submodule.map_span, Set.image_singleton]
    dsimp only [g]
    rw [ker_mapQ, comap_id, hrange]
    change Submodule.map I.mkQ ((I : Submodule R R) ⊔ Ideal.span {x}) = _
    rw [Submodule.map_sup, mkQ_map_self, bot_sup_eq]
  let e (L : Ideal R) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S L).toLinearEquiv.restrictScalars K
  rw [(e I).length_eq, (e Q).length_eq, (e N).length_eq]
  exact Module.length_eq_add_of_exact ((f.baseChange S).restrictScalars K)
    ((g.baseChange S).restrictScalars K)
    (Module.Flat.lTensor_preserves_injective_linearMap f hf)
    (LinearMap.baseChange_surjective S hg) (Module.Flat.lTensor_exact S hfg)
def localWeight (I P : Ideal R) : ℕ∞ :=
  haveI := Classical.dec P.IsPrime
  if hP : P.IsPrime then
    letI := hP
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))
  else 0
theorem localWeight_of_prime (I P : Ideal R) [hp : P.IsPrime] :
    localWeight I P =
      Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) := by
  exact dite_eq_left hp
private theorem localWeight_step {J I Q P : Ideal R} {x : R}
    (hJI : J ≤ I) (hP : J.IsMinimalPrime P) (hQ : Q.IsPrime)
    (hcolon : (⊥ : Submodule R (R ⧸ I)).colon {I.mkQ x} = Q) :
    localWeight I P = (if P = Q then 1 else 0) + localWeight (I ⊔ Ideal.span {x}) P := by
  classical
  let hp := hP.isPrime
  let L := Localization.AtPrime P
  have hIQ : I ≤ Q := by
    intro y hy
    rw [← hcolon, mem_colon_singleton, Submodule.mem_bot]
    change y • Ideal.Quotient.mk I x = 0
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hy,
      zero_mul]
  have hlen := length_step L L I Q x hcolon
  rw [localWeight_of_prime, localWeight_of_prime, hlen]
  congr 1
  by_cases h : P = Q
  · rw [← h, ite_eq_left rfl, IsLocalization.AtPrime.map_eq_maximalIdeal P L]
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr
      ⟨_, IsLocalRing.maximalIdeal.isMaximal _, ⟨LinearEquiv.refl _ _⟩⟩
  · have hn : ¬ Q ≤ P := fun hQP => h (hP.eq_of_le ⟨hQ, hJI.trans hIQ⟩ hQP).symm
    rw [ite_eq_right h, IsLocalization.AtPrime.map_eq_top_of_not_le (S := L) hn]
    exact Module.length_eq_zero
theorem weighted_length_le (S K : Type*) [CommRing S] [CommRing K]
    [Algebra R S] [Algebra K S] [Module.Flat R S] [IsNoetherianRing R]
    (J : Ideal R) (surfaces : Finset (Ideal R))
    (hmin : ∀ P ∈ surfaces, J.IsMinimalPrime P) :
    (∑ P ∈ surfaces, localWeight J P *
      Module.length K (S ⧸ P.map (algebraMap R S))) ≤
      Module.length K (S ⧸ J.map (algebraMap R S)) := by
  classical
  let d (I : Ideal R) := Module.length K (S ⧸ I.map (algebraMap R S))
  suffices H : ∀ I : Ideal R, J ≤ I → (∑ P ∈ surfaces, localWeight I P * d P) ≤ d I by
    exact H J le_rfl
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    intro hJI
    by_cases hI : I = ⊤
    · subst I
      have hw (P : Ideal R) (hP : P ∈ surfaces) : localWeight (⊤ : Ideal R) P = 0 := by
        let hp := (hmin P hP).isPrime
        rw [localWeight_of_prime, Ideal.map_top]
        exact Module.length_eq_zero
      simp [Finset.sum_congr rfl fun P hP => show localWeight (⊤ : Ideal R) P * d P = 0 by
        rw [hw P hP, zero_mul]]
    · have : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI
      obtain ⟨Q, hQ⟩ := associatedPrimes.nonempty R (R ⧸ I)
      rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hQ
      obtain ⟨hQ, z, hcolon⟩ := hQ
      obtain ⟨x, rfl⟩ := I.mkQ_surjective z
      have hx : x ∉ I := by
        intro hx
        have hzero : I.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hx
        rw [hzero, Submodule.colon_singleton_zero] at hcolon
        exact hQ.ne_top hcolon
      let N := I ⊔ Ideal.span {x}
      have hxN : x ∈ N :=
        (show Ideal.span {x} ≤ N from le_sup_right) (Ideal.mem_span_singleton_self x)
      have hIN : I < N := lt_of_le_of_ne le_sup_left (fun he => hx (he.symm ▸ hxN))
      have hnext := ih N hIN (hJI.trans hIN.le)
      have hstep : d I = d Q + d N := length_step S K I Q x hcolon.symm
      have hfirst :
          (∑ P ∈ surfaces, (if P = Q then (1 : ℕ∞) else 0) * d P) ≤ d Q := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
        split <;> simp
      rw [hstep]
      calc
        _ = (∑ P ∈ surfaces, (if P = Q then (1 : ℕ∞) else 0) * d P) +
              ∑ P ∈ surfaces, localWeight N P * d P := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro P hP
          rw [localWeight_step hJI (hmin P hP) hQ hcolon.symm, add_mul]
        _ ≤ d Q + d N := add_le_add hfirst hnext
end Length
end
end K1_13_6_1_4_3_2
end
