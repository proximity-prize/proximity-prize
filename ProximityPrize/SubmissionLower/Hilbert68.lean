import ProximityPrize.SubmissionLower.HilbertMap68
import ProximityPrize.SubmissionLower.Degree68
import ProximityPrize.SubmissionLower.HilbertPoly68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
section
set_option autoImplicit false
namespace K1_13_6_3_5_3_3_3
noncomputable section
open MvPolynomial Filter
open scoped BigOperators
variable {k σ τ F E : Type} [Field k] [Finite σ] [Finite τ]
variable [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
variable {P : Ideal (MvPolynomial σ k)} {Q : Ideal (MvPolynomial τ k)}
local notation "A" => MvPolynomial τ k ⧸ Q
local notation "B" => MvPolynomial σ k ⧸ P
theorem lower_bound (g : A →ₐ[k] B) (i : A →ₐ[k] F) (j : B →ₐ[k] E)
    (hi : Function.Injective i) (hcomm : ∀ a, j (g a) = algebraMap F E (i a))
    (hg : ∀ t, g (Ideal.Quotient.mk Q (MvPolynomial.X t)) ∈ quotientDegreeLE P 1)
    {ι : Type} [Fintype ι] (e : Module.Basis ι F E)
    (u : ι → B) (hu : ∀ l, j (u l) = e l) :
    ∃ C : ℕ, ∀ n : ℕ, Fintype.card ι * affineHilbertFunction Q n ≤
      affineHilbertFunction P (n + C) := by
  classical
  choose d hd using fun l => exists_mem_quotientDegreeLE P (u l)
  obtain ⟨C, hC⟩ := Finite.exists_le d
  refine ⟨C, fun n => ?_⟩
  let T : (ι → quotientDegreeLE Q n) →ₗ[k] B :=
    ∑ l, (LinearMap.mulRight k (u l)).comp
      (g.toLinearMap.comp ((quotientDegreeLE Q n).subtype.comp (LinearMap.proj l)))
  have hT (x : ι → quotientDegreeLE Q n) : T x = ∑ l, g (x l) * u l := by
    simp [T]
  let S := T.codRestrict (quotientDegreeLE P (n + C)) fun x => by
    rw [hT]
    refine Submodule.sum_mem _ fun l _ => mul_mem_quotientDegreeLE ?_ ?_
    · simpa only [one_mul] using map_mem_quotientDegreeLE g hg (x l).property
    · exact quotientDegreeLE_mono P (hC l) (hd l)
  have hcoords (x : ι → quotientDegreeLE Q n) :
      j (T x) = e.equivFun.symm (fun l => i (x l)) := by
    simp only [hT, map_sum, map_mul, hcomm, hu, Module.Basis.equivFun_symm_apply, Algebra.smul_def]
  have hinj : Function.Injective S := by
    intro x y h
    have h' : T x = T y := congrArg Subtype.val h
    have h'' := e.equivFun.symm.injective ((hcoords x).symm.trans ((congrArg j h').trans (hcoords y)))
    exact funext fun l => Subtype.ext (hi (congrFun h'' l))
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
variable [IsScalarTower k F E]
omit [Finite σ] in
theorem upper_bound (g : A →ₐ[k] B) (i : A →ₐ[k] F) (j : B →ₐ[k] E)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hcomm : ∀ a, j (g a) = algebraMap F E (i a))
    {ι κ : Type} [Fintype ι] [Fintype κ] (e : Module.Basis ι F E)
    (v : κ → B)
    (hgen : ∀ n (x : B), x ∈ quotientDegreeLE P n → ∃ a : κ → A,
      (∀ l, a l ∈ quotientDegreeLE Q n) ∧ ∑ l, g (a l) * v l = x)
    {d : F} (hd : d ≠ 0) (b : κ → ι → A)
    (hb : ∀ l r, i (b l r) = d * e.equivFun (j (v l)) r) :
    ∃ C : ℕ, ∀ n : ℕ, affineHilbertFunction P n ≤
      Fintype.card ι * affineHilbertFunction Q (n + C) := by
  classical
  choose levels hlevels using fun s : κ × ι => exists_mem_quotientDegreeLE Q (b s.1 s.2)
  obtain ⟨C, hC⟩ := Finite.exists_le levels
  refine ⟨C, fun n => ?_⟩
  let W := (quotientDegreeLE Q (n + C)).map i.toLinearMap
  let T (r : ι) : B →ₗ[k] F :=
    (LinearMap.mulLeft k d).comp (((LinearMap.proj r).comp
      e.equivFun.toLinearMap).restrictScalars k |>.comp j.toLinearMap)
  have hT (r : ι) (x : B) : T r x = d * e.equivFun (j x) r := rfl
  have hmem (r : ι) (x : quotientDegreeLE P n) : T r x ∈ W := by
    obtain ⟨a, ha, hax⟩ := hgen n x x.property
    refine Submodule.mem_map.mpr ⟨∑ l, a l * b l r, ?_, ?_⟩
    · exact Submodule.sum_mem _ fun l _ =>
        mul_mem_quotientDegreeLE (ha l) (quotientDegreeLE_mono Q (hC (l, r)) (hlevels (l, r)))
    · change i (∑ l, a l * b l r) = T r x
      have hm (l : κ) : j (g (a l) * v l) = (i (a l)) • j (v l) := by
        rw [map_mul, hcomm, Algebra.smul_def]
      rw [hT, ← hax, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hb, hm, map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  let S : quotientDegreeLE P n →ₗ[k] (ι → W) :=
    LinearMap.pi fun r => ((T r).domRestrict _).codRestrict W (hmem r)
  have hinj : Function.Injective S := by
    intro x y h
    apply Subtype.ext
    apply hj
    apply e.equivFun.injective
    funext r
    apply mul_left_cancel₀ hd
    exact congrArg (fun f : ι → W => (f r : F)) h
  have hrw : Module.finrank k W = affineHilbertFunction Q (n + C) :=
    (Submodule.equivMapOfInjective i.toLinearMap hi (quotientDegreeLE Q (n + C))).finrank_eq.symm
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hrw] at h
theorem degree_of_bounds {d C₁ C₂ : ℕ} (hd : d ≠ 0)
    (hdeg : (affineHilbertPolynomial P).natDegree = (affineHilbertPolynomial Q).natDegree)
    (hl : ∀ n, d * affineHilbertFunction Q n ≤ affineHilbertFunction P (n + C₁))
    (hu : ∀ n, affineHilbertFunction P n ≤ d * affineHilbertFunction Q (n + C₂)) :
    affineDegree P = (d : ℚ) * affineDegree Q := by
  open Polynomial in
  let HS := affineHilbertPolynomial P
  let HT := Polynomial.C (d : ℚ) * affineHilbertPolynomial Q
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hdeg' : HS.natDegree = HT.natDegree := by
    rw [show HT.natDegree = (affineHilbertPolynomial Q).natDegree from natDegree_C_mul hd']
    exact hdeg
  have hshift (c : ℕ) : Tendsto (fun n : ℕ => n + c) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n c) tendsto_id
  have hS : ∀ᶠ n : ℕ in atTop, HS.eval (n : ℚ) = affineHilbertFunction P n :=
    eventually_eval_affineHilbertPolynomial _
  have hT : ∀ᶠ n : ℕ in atTop, HT.eval (n : ℚ) = (d * affineHilbertFunction Q n : ℕ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial Q] with n hn
    simp [HT, hn]
  have hlo : ∀ᶠ n : ℕ in atTop, HT.eval (n : ℚ) ≤ (taylor (C₁ : ℚ) HS).eval (n : ℚ) := by
    filter_upwards [hT, (hshift C₁).eventually hS] with n hn hn'
    rw [taylor_eval, ← Nat.cast_add, hn, hn']
    exact_mod_cast hl n
  have hup : ∀ᶠ n : ℕ in atTop, HS.eval (n : ℚ) ≤ (taylor (C₂ : ℚ) HT).eval (n : ℚ) := by
    filter_upwards [hS, (hshift C₂).eventually hT] with n hn hn'
    rw [taylor_eval, ← Nat.cast_add, hn, hn']
    exact_mod_cast hu n
  have hTpos : ∀ᶠ n : ℕ in atTop, 0 ≤ HT.eval (n : ℚ) :=
    hT.mono fun n h => h.symm ▸ Nat.cast_nonneg (α := ℚ) (d * affineHilbertFunction Q n)
  have lc₁ := (natDegree_le_of_eventually_eval_natCast_le hTpos hlo).2
    (hdeg'.symm.trans (natDegree_taylor _ _).symm)
  have lc₂ := (natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg P) hup).2
    (hdeg'.trans (natDegree_taylor _ _).symm)
  rw [leadingCoeff_taylor] at lc₁ lc₂
  have he := lc₂.antisymm lc₁
  change (HS.natDegree.factorial : ℚ) * HS.leadingCoeff =
    (d : ℚ) * ((((affineHilbertPolynomial Q).natDegree.factorial : ℕ) : ℚ) *
      (affineHilbertPolynomial Q).leadingCoeff)
  rw [show HS.natDegree = (affineHilbertPolynomial Q).natDegree from hdeg, he,
    show HT.leadingCoeff = _ from leadingCoeff_C_mul_of_isUnit hd'.isUnit _]
  ring
end
end K1_13_6_3_5_3_3_3
end
