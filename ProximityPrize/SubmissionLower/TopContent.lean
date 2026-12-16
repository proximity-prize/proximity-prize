import ProximityPrize.SubmissionLower.TopMeasure
import ProximityPrize.SubmissionLower.TopLead

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

namespace Research6966.TopSlope
open Polynomial Finset
open K1_14 (Jet L Shape FX)
open K1_14_1 (SeedPoly SeedField Source RawSource PoleData CRTLift centerEval jetConstant
  atPhysical rawBlock forward poleProduct nodeL seedWeight coeffAt)
open K1_14_1_4 (doubleMap evalRaw centerBase)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectEvaluated rectComplete)
open scoped Polynomial
noncomputable section
open PhysicalPrimitiveCoeffs (rawCoeff)
open K1_14_1 (crtPolynomial)
open K1_14_1_4 (Bounded bounded_mono bounded_add bounded_mul bounded_pow
  bounded_y bounded_jetConstant bounded_sum rawBlock_monic rawBlock_degree)
open RawPhysicalDegree (weight weight_product bounded_iff)

abbrev PolyRow := SeedField[X][X]

theorem degree_bound (u v W : ℕ) (A : PolyRow) :
    weight u v (C A) ≤ W ↔ ∀ i, A.coeff i ≠ 0 → (A.coeff i).natDegree + u*i ≤ W := by
  rw [← bounded_iff]
  constructor
  · intro h i hn
    simpa only [mul_zero,add_zero] using
      h 0 i (A.coeff i).natDegree (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hn)
  · intro h j i n hn
    have j0 : j = 0 := by
      by_contra h'
      simp only [coeff_C,ite_eq_right h',coeff_zero,ne_eq,not_true_eq_false] at hn
    subst j
    rw [coeff_C_zero] at hn
    rw [mul_zero,add_zero]
    exact le_trans (Nat.add_le_add_right (le_natDegree_of_ne_zero hn) _)
      (h _ (fun eq => hn (by rw [eq,coeff_zero])))

theorem translate_bound (u v W : ℕ) (A : PolyRow) (z : SeedField[X]) (hz : z.natDegree ≤ u)
    (hw : weight u v (C A) ≤ W) : weight u v (C (taylor z A)) ≤ W := by
  have h := (degree_bound u v W A).mp hw
  apply (bounded_iff ..).mp
  have y : Bounded u v u (C ((Polynomial.X : PolyRow) + C z)) := by
    rw [map_add]
    exact bounded_add (bounded_y u v) (bounded_jetConstant hz)
  rw [A.as_sum_support_C_mul_X_pow,map_sum,map_sum]
  apply bounded_sum
  intro i hi
  simp only [taylor_apply,mul_comp,C_comp,X_pow_comp,map_mul,map_pow]
  exact bounded_mono (bounded_mul (bounded_jetConstant le_rfl) (bounded_pow y i))
    (h i (mem_support_iff.mp hi))

theorem cmem (p q : SeedField[X]) (A : PolyRow) (a : ℕ) (z : SeedField[X])
    (hd : C q ∣ C (p^a) * taylor z A) : C q ∣ C (p^a) * A := by
  obtain ⟨R,hr⟩ := hd
  have eq := congrArg (taylor (-z)) hr
  rw [taylor_mul,taylor_C,taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at eq
  exact ⟨_,eq⟩

theorem forward_content {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {F : Source} (nf : F ≠ 0)
    {γ : SeedField[X]} (hd : jetConstant γ ∣ forward Crt F) :
    C γ ∣ C (rawBlock D ^ depth F) * F.leadingCoeff.map rawCoeff := by
  have hc := (C_dvd_iff_dvd_coeff (C γ) _).mp hd F.natDegree
  apply cmem _ _ _ _ (crtPolynomial Crt)
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_C_mul]
  by_cases hn : (shifted Crt F).coeff i = 0
  · change γ ∣ _ * (shifted Crt F).coeff i
    rw [hn,mul_zero];exact dvd_zero _
  have le := le_natDegree_of_ne_zero hn
  rw [shifted,natDegree_taylor] at le
  have le' := le.trans (natDegree_map_le)
  have he : i+F.natDegree ≤ depth F := by have := lead_depth nf;omega
  have div := (C_dvd_iff_dvd_coeff γ _).mp hc i
  rw [top_formula Crt nf] at div
  change γ ∣ rawBlock D ^ depth F * (shifted Crt F).coeff i
  rw [mul_comm]
  exact dvd_trans div (mul_dvd_mul_left ((shifted Crt F).coeff i) (pow_dvd_pow (rawBlock D) he))

theorem transformed_budget {h : ℕ} (hi : h ≤ 2619) {D : PoleData h} {Crt : CRTLift D}
    {F : Source} (nf : F ≠ 0) :
    weight (131071+h) (131070+h) (C (F.leadingCoeff.map rawCoeff)) +
      (131070+h)*F.natDegree ≤
       weight (131071-h) (131071-h-1) (forward Crt F) := by
  let A := shifted Crt F
  let W := weight (131071-h) (131071-h-1) (forward Crt F)
  let b := F.natDegree
  have ub : Bounded (131071-h) (131071-h-1) W (forward Crt F) := (bounded_iff ..).mpr le_rfl
  have row (i : ℕ) (ni : A.coeff i ≠ 0) :
      (A.coeff i).natDegree + (131071+h)*i + (131070+h)*b ≤ W := by
    have hd : rawBlock D ≠ 0 := (rawBlock_monic D).ne_zero
    have term : ((forward Crt F).coeff F.natDegree).coeff i ≠ 0 := by
      rw [top_formula Crt nf]; exact mul_ne_zero ni (pow_ne_zero _ hd)
    have use := ub _ _ _ (leadingCoeff_ne_zero.mpr term)
    rw [top_formula Crt nf,natDegree_mul ni (pow_ne_zero _ hd),natDegree_pow,
      rawBlock_degree] at use
    change (A.coeff i).natDegree + (i+b)*(2*h) + (131071-h)*i + (131071-h-1)*b ≤ W at use
    have w : 131071+h = (131071-h)+2*h := by omega
    have v : 131070+h = (131071-h-1)+2*h := by omega
    rw [w,v]
    convert use using 1
    ring
  have ne : A ≠ 0 := by
    have inj : Function.Injective rawCoeff :=
      map_injective _ (IsFractionRing.injective SeedPoly SeedField)
    intro z
    have zz := (taylor_eq_zero _ _).mp z
    exact (leadingCoeff_ne_zero.mpr nf) ((map_eq_zero_iff (mapRingHom rawCoeff) (map_injective _ inj)).mp zz)
  have hw := row A.natDegree (leadingCoeff_ne_zero.mpr ne)
  have cut : (131070+h)*b ≤ W := by omega
  refine Nat.add_le_of_le_sub cut ?_
  have aw : weight (131071+h) (131070+h) (C A) ≤ W-(131070+h)*b :=
    (degree_bound ..).mpr (fun i ni => Nat.le_sub_of_add_le (row i ni))
  have z : (-crtPolynomial Crt).natDegree ≤ 131071+h := by
    rw [natDegree_neg]
    exact (K1_14_1_4.crt_degree D Crt).trans (by omega)
  have res := translate_bound _ _ _ _ _ z aw
  unfold A shifted at res
  rwa [taylor_taylor,neg_add_cancel,taylor_zero] at res

end
end Research6966.TopSlope
