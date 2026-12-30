-- Ported from Harry0597 (65f503b22)
import ProximityPrize.SubmissionLower.ContactRational
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Classical Polynomial
variable {K E : Type} [Field K] [Field E]

def mapSeed (φ : K[X] →+* E) : Seeds K →+* Param E :=
  (ι E).comp (MvPolynomial.map (φ.comp Polynomial.C))

theorem mapSeed_inj (φ : K[X] →+* E) : Function.Injective (mapSeed φ) :=
  (IsFractionRing.injective (Seeds E) (Param E)).comp
    (MvPolynomial.map_injective _ (φ.comp Polynomial.C).injective)

def scalarExtend (φ : K[X] →+* E) : Param K →+* Param E :=
  IsFractionRing.lift (mapSeed_inj φ)

theorem scalarExtend_seed (φ : K[X] →+* E) (s : Seeds K) :
    scalarExtend φ (ι K s) = mapSeed φ s := IsFractionRing.lift_algebraMap _ _

def coeffEmbed (φ : K[X] →+* E) : (Param K)[X] →+* Param E :=
  Polynomial.eval₂RingHom (scalarExtend φ) (ι E (MvPolynomial.C (φ X)))

def exchange (K : Type) [Field K] :
    (Seeds K)[X] →+* MvPolynomial (Fin 2) K[X] :=
  Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)

def unexchange (K : Type) [Field K] :
    MvPolynomial (Fin 2) K[X] →+* (Seeds K)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

theorem exchange_inj (K : Type) [Field K] : Function.Injective (exchange K) := by
  have h : (unexchange K).comp (exchange K) = RingHom.id ((Seeds K)[X]) := by
    apply Polynomial.ringHom_ext
    · have hc : (unexchange K).comp (MvPolynomial.map Polynomial.C) =
          Polynomial.C (R:=Seeds K) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [unexchange]
        intro i
        simp [unexchange]
      intro a
      rw [RingHom.comp_apply,RingHom.id_apply]
      rw [exchange,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      exact DFunLike.congr_fun hc a
    simp [unexchange,exchange]
  have hi : Function.LeftInverse (unexchange K) (exchange K) := fun p => DFunLike.congr_fun h p
  exact hi.injective

theorem coeffEmbed_exchange (φ : K[X] →+* E) :
    (coeffEmbed φ).comp (Polynomial.mapRingHom (ι K)) =
      ((ι E).comp (MvPolynomial.map φ)).comp (exchange K) := by
  apply Polynomial.ringHom_ext
  · intro s
    simp [coeffEmbed,exchange,scalarExtend_seed,mapSeed,MvPolynomial.map_map]
  simp [coeffEmbed,exchange]

theorem over_seed (f : (Param K)[X]) :
    ∃ (g : (Seeds K)[X]) (v : Seeds K), ι K v ≠ 0 ∧
      g.map (ι K) = C (ι K v)*f := by
  obtain ⟨v,hv⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Seeds K)) f.support f.coeff
  choose! d hd using hv
  let g := ∑ i ∈ f.support, Polynomial.monomial i (d i)
  have hn : ι K v.val ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors v.property
  refine ⟨g,v.val,hn,?_⟩
  have he (i : ℕ) (hi : i ∈ f.support) : ι K (d i) = ι K v.val * f.coeff i := by
    simpa only [ι,Algebra.smul_def] using hd i hi
  ext n
  unfold g
  rw [coeff_map,coeff_C_mul,finsetSum_coeff]
  by_cases h : n ∈ f.support
  · rw [Finset.sum_eq_single_of_mem n h,coeff_monomial,Finsupp.single_eq_same,he n h]
    intro i _ hn'
    simp [coeff_monomial,hn',Ne.symm hn']
  rw [notMem_support_iff.mp h,mul_zero,Finset.sum_eq_zero,map_zero]
  intro i hi
  have hne : i ≠ n := fun h' => h (h' ▸ hi)
  simp [coeff_monomial,hne,Ne.symm hne]

theorem coeffEmbed_inj (φ : K[X] →+* E) (hφ : Function.Injective φ) :
    Function.Injective (coeffEmbed φ) := by
  have hi : Function.Injective ((coeffEmbed φ).comp (Polynomial.mapRingHom (ι K))) := by
    rw [coeffEmbed_exchange]
    exact ((IsFractionRing.injective (Seeds E) (Param E)).comp
      (MvPolynomial.map_injective _ hφ)).comp (exchange_inj K)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨g,v,hv,hg⟩ := over_seed f
  have h₀ : g=0 := by
    apply hi
    rw [RingHom.comp_apply,Polynomial.coe_mapRingHom,hg,_root_.map_mul,hf,mul_zero,map_zero]
  rw [h₀,Polynomial.map_zero] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left (C_ne_zero.mpr hv)

@[simp] theorem bi_X (i : Fin 5) : bi E (MvPolynomial.X i) = T E i :=
  MvPolynomial.eval₂Hom_X' .. 
@[simp] theorem bi_C (a : E) : bi E (MvPolynomial.C a) = C (C (ι E (MvPolynomial.C a))) :=
  MvPolynomial.eval₂Hom_C ..

theorem commute_bi (φ : K[X] →+* E) :
    (bi E).comp (transfer φ) =
      (mapRingHom (mapRingHom (coeffEmbed φ))).comp (rationalize K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [transfer,place,rationalize,put,coeffEmbed,scalarExtend_seed,mapSeed]
  intro i
  fin_cases i <;> simp [transfer,place,rationalize,put,T,coeffEmbed,scalarExtend_seed,mapSeed]

theorem bi_transfer (φ : K[X] →+* E) {f : Global K} (hz : MvPolynomial.degreeOf 2 f = 1) :
    bi E (transfer φ f) = C ((bi K (layer 1 f)).map (coeffEmbed φ))*X +
      C ((bi K (layer 0 f)).map (coeffEmbed φ)) := by
  have h := DFunLike.congr_fun (commute_bi φ) f
  rw [RingHom.comp_apply,RingHom.comp_apply,convert_layer hz] at h
  simpa only [coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X] using h

end Koala29.Contact.Rational
end
