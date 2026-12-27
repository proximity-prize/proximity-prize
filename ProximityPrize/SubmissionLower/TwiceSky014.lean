-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky009
import ProximityPrize.SubmissionLower.LegacyPart156
import ProximityPrize.SubmissionLower.LegacyPart170
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisDegreeZero -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Atlas71.Multi Koala73.Geometry MvPolynomial
variable {k σ τ ι : Type} [Field k] [Finite σ] [Finite τ] [Fintype ι]
variable {I : Ideal (MvPolynomial σ k)}
theorem zero_maximal (hp : I.IsPrime) (hd : dim I = 0) : I.IsMaximal := by
  let S := MvPolynomial σ k ⧸ I
  let : Module.Finite k S := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  let := Algebra.IsIntegral.of_finite k S
  have hs := (Algebra.IsIntegral.isField_iff_isField (R:=k) (S:=S)
    (algebraMap k S).injective).mp (Field.toIsField k)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr hs
variable [Infinite k]
theorem zero_rank (hd : dim I = 0) : mixed I [] = finrank k (MvPolynomial σ k ⧸ I) := by
  let := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  have h := ordinary_deg I
  rw [affineDegree_eq_finrank,deg,hd] at h
  exact h
theorem zero_positive (hp : I.IsPrime) (hd : dim I = 0) : 1 ≤ mixed I [] := by
  let := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  rw [zero_rank hd]
  exact_mod_cast (finrank_pos (R:=k) (M:=MvPolynomial σ k ⧸ I))
variable (e : (τ ⊕ ι) ≃ σ)
theorem generic_zero (hp : I.IsPrime) (hi : independent e I) (hd : dim I = Fintype.card ι) :
    dim (I.map (generic e k)) = 0 := by
  have := generic_dimension e hp hi
  omega
theorem generic_rank (hp : I.IsPrime) (hi : independent e I) (hd : dim I = Fintype.card ι) :
    mixed I (directions k (seedPoly e k)) =
      finrank (Param k ι) (MvPolynomial τ (Param k ι) ⧸ I.map (generic e k)) := by
  let : Infinite (Param k ι) := Infinite.of_injective _ (algebraMap k (Param k ι)).injective
  have h := generic_mixed e (l:=[]) hp hi (by simp [ProperList]) (by simp [hd])
  rw [List.append_nil,List.map_nil,zero_rank (generic_zero e hp hi hd)] at h
  exact h
theorem via_fibre {Q : Prop} (hp : I.IsPrime) (hi : independent e I) (hd : dim I = Fintype.card ι)
    (h : ∀ (E : Type) [Field E] [Algebra k E] [Algebra (Param k ι) E]
      [IsScalarTower k (Param k ι) E] [Module.Finite (Param k ι) E]
      (f : MvPolynomial σ k →ₐ[k] E) (g : MvPolynomial τ (Param k ι) →ₐ[Param k ι] E),
        (∀ x, x ∈ I ↔ f x = 0) → (∀ x, g (generic e k x) = f x) →
        Function.Surjective g →
        mixed I (directions k (seedPoly e k)) = finrank (Param k ι) E → Q) : Q := by
  let D := Param k ι
  let J := I.map (generic e k)
  let E := MvPolynomial τ D ⧸ J
  obtain ⟨hj,hc⟩ := generic_prime e hp hi
  have h₀ := generic_zero e hp hi hd
  let : J.IsMaximal := zero_maximal hj h₀
  let : Field E := Ideal.Quotient.field J
  let : Module.Finite D E := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero h₀
  let g : MvPolynomial τ D →ₐ[D] E := Ideal.Quotient.mkₐ D J
  let f := (g.restrictScalars k).comp (generic e k)
  apply h E f g _ (fun _ => rfl) (Ideal.Quotient.mk_surjective)
    (generic_rank e hp hi hd)
  intro x
  have hmem : x ∈ I ↔ generic e k x ∈ J := by
    exact Iff.of_eq (congrArg (fun P : Ideal _ => x ∈ P) hc.symm)
  exact hmem.trans Ideal.Quotient.eq_zero_iff_mem.symm
variable {E : Type} [Field E] [Algebra k E] [Algebra (Param k ι) E]
variable {f : MvPolynomial σ k →ₐ[k] E} {g : MvPolynomial τ (Param k ι) →ₐ[Param k ι] E}
omit [Infinite k] [Finite σ] [Finite τ] [Fintype ι] in
theorem generic_kernel (hf : ∀ x, x ∈ I ↔ f x = 0) (hc : ∀ x, g (generic e k x) = f x) :
    I.map (generic e k) = RingHom.ker g := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact (hc x).trans ((hf x).mp hx)
  · intro x hx
    obtain ⟨a,b,ha,hb⟩ := generic_cover e x
    have hh : a ∈ I := by
      rw [hf,← hc,ha,map_mul,show g x = 0 from hx,zero_mul]
    apply (Ideal.unit_mul_mem_iff_mem _ hb).mp
    rw [mul_comm,← ha]
    exact Ideal.mem_map_of_mem _ hh
theorem generic_range (hp : I.IsPrime) (hi : independent e I) (hd : dim I ≤ Fintype.card ι)
    (hf : ∀ x, x ∈ I ↔ f x = 0) (hc : ∀ x, g (generic e k x) = f x) :
    mixed I (directions k (seedPoly e k)) = finrank (Param k ι) g.range := by
  have h := generic_dimension e hp hi
  rw [generic_rank e hp hi (by omega),generic_kernel e hf hc,
    (Ideal.quotientKerEquivRange g).toLinearEquiv.finrank_eq]
end Iris71.Height
end
end

/- IrisGeoFibre -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E}
theorem coordinate_trans (hf : ∀ x, x ∈ J ↔ f x = 0) {i : Fin 5} (h : Nonconstant J i) :
    Transcendental Ω (f (MvPolynomial.X i)) := by
  intro ha
  obtain ⟨c,hc⟩ := closed_const ha
  apply h c
  rw [hf,map_sub,sub_eq_zero]
  exact hc.trans (f.commutes _).symm
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
structure Fibre (J : Ideal R) (f : R →ₐ[Ω] E) : Prop where
  vanish : ∀ x, x ∈ J ↔ f x = 0
  seed : f (MvPolynomial.X 3) =
    algebraMap (Generic 1) E (coeffMap Ω (Fin 1) (MvPolynomial.X 0))
  full : Function.Surjective (aeval (R:=Generic 1)
    ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)])
  degree : lineN J = finrank (Generic 1) E
theorem via_line {Q : Prop} (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (h : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
      [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
      (f : R →ₐ[Ω] E), Fibre J f → Q) : Q := by
  apply via_fibre slotsS hp (independent_slotsS hp hs) (by simpa using hd)
  intro E _ _ _ _ _ f g hf hc hg hn
  apply h E f
  rw [directions_slotsS] at hn
  refine ⟨hf,?_,?_,hn⟩
  · have ht := hc (seedPoly slotsS Ω 0)
    rw [generic_right,g.commutes] at ht
    exact ht.symm
  · have hv (i : Fin 4) := hc (MvPolynomial.X (slotsS (.inl i)))
    have hh : aeval (R:=Generic 1) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
        f (MvPolynomial.X 2),f (MvPolynomial.X 4)] = g := by
      ext i
      rw [MvPolynomial.aeval_X]
      have he := hv i
      rw [generic_left] at he
      rw [he]
      fin_cases i <;> rfl
    rw [hh]
    exact hg
section Surface
variable [Algebra (Generic 2) E] [IsScalarTower Ω (Generic 2) E]
structure Fibre2 (J : Ideal R) (f : R →ₐ[Ω] E) : Prop where
  vanish : ∀ x, x ∈ J ↔ f x = 0
  seed : ∀ i, f (seedPoly slots Ω i) =
    algebraMap (Generic 2) E (coeffMap Ω (Fin 2) (MvPolynomial.X i))
  full : Function.Surjective (aeval (R:=Generic 2)
    ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)])
  degree : surfaceN J = finrank (Generic 2) E
theorem via_surface {Q : Prop} (hp : J.IsPrime) (hd : dim J = 2) (hs : seedIdeal J = ⊥)
    (h : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
      [IsScalarTower Ω (Generic 2) E] [Module.Finite (Generic 2) E]
      (f : R →ₐ[Ω] E), Fibre2 J f → Q) : Q := by
  apply via_fibre slots hp (independent_slots hs) (by simpa using hd)
  intro E _ _ _ _ _ f g hf hc hg hn
  apply h E f
  have hl : ProperList [S,T] := by
    intro A h
    simp at h
    rcases h with rfl|rfl <;> exact box_good ..
  rw [← mixed_perm hl (I:=J) (by simp [hd]) directions_slots_perm.symm] at hn
  refine ⟨hf,?_,?_,hn⟩
  · intro i
    have ht := hc (seedPoly slots Ω i)
    rw [generic_right,g.commutes] at ht
    exact ht.symm
  · have hv (i : Fin 3) := hc (MvPolynomial.X (slots (.inl i)))
    have hh : aeval (R:=Generic 2) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
        f (MvPolynomial.X 2)] = g := by
      ext i
      rw [MvPolynomial.aeval_X]
      have he := hv i
      rw [generic_left] at he
      rw [he]
      fin_cases i <;> rfl
    rw [hh]
    exact hg
end Surface
end Iris71.Geo
end
end

/- IrisDescentTensor -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L F ι : Type*} [Field k] [Field Ω] [Field L] [Field F]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Algebra k F] [Fintype ι]
theorem agree [Normal k Ω] (j : L →ₐ[k] F) (i : Ω →ₐ[k] F) (x : Ω) :
    ∃ y : Ω, j (algebraMap Ω L y) = i x := by
  let a := j.comp (IsScalarTower.toAlgHom k Ω L)
  letI : Algebra Ω F := a.toAlgebra
  letI : IsScalarTower k Ω F := IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  exact ⟨i.restrictNormal Ω x,i.restrictNormal_commutes Ω x⟩
theorem independent [Normal k Ω] (j : L →ₐ[k] F) (i : Ω →ₐ[k] F)
    {b : ι → L} (hb : LinearIndependent Ω b) (c : ι → Ω)
    (h : ∑ t, i (c t)*j (b t) = 0) : ∀ t, c t = 0 := by
  choose d hd using fun t => agree j i (c t)
  have dz : ∑ t, d t • b t = 0 := by
    apply j.injective
    change j (∑ t, d t • b t) = j 0
    simp only [map_sum,Algebra.smul_def,map_mul,hd,map_zero,h]
  have de := Fintype.linearIndependent_iff.mp hb d dz
  intro t
  apply i.injective
  change i (c t) = i 0
  rw [← hd,de,map_zero,map_zero,map_zero]
def descend (k Ω L : Type*) [Field k] [Field Ω] [Field L] [Algebra k Ω]
    [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L] :
    (Ω ⊗[k] L) →ₐ[Ω] L :=
  Algebra.TensorProduct.lift (Algebra.ofId Ω L) (AlgHom.id k L) (fun _ _ => Commute.all _ _)
@[simp] theorem descend_tmul (c : Ω) (x : L) :
    descend k Ω L (c ⊗ₜ[k] x) = c • x := (Algebra.smul_def _ _).symm
theorem unit_sum [Normal k Ω] {b : ι → L} (hb : LinearIndependent Ω b)
    {c : ι → Ω} (hc : ¬∀ t, c t = 0) :
    IsUnit (∑ t, c t ⊗ₜ[k] b t : Ω ⊗[k] L) := by
  by_contra hn
  obtain ⟨M,hM,hx⟩ := exists_max_ideal_of_mem_nonunits hn
  letI := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ k M
  let i := q.comp (Algebra.TensorProduct.includeLeft : Ω →ₐ[k] Ω ⊗[k] L)
  let j := q.comp (Algebra.TensorProduct.includeRight : L →ₐ[k] Ω ⊗[k] L)
  apply hc
  apply independent j i hb
  have h₀ : q (∑ t, c t ⊗ₜ[k] b t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [map_sum] at h₀
  simp only [i,j,AlgHom.comp_apply,← map_mul,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  exact h₀
end Iris71.Descent
end
end

/- IrisDescentRank -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L ι : Type*} [Field k] [Field Ω] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Fintype ι]
theorem finrank_extension (Ω : Type*) [Field Ω] [Algebra k Ω]
    {U : Submodule k L} (hf : U.FG) :
    finrank Ω (U.baseChange Ω) ≤ finrank k U := by
  letI : Module.Finite k U := Module.Finite.iff_fg.mpr hf
  have h := LinearMap.finrank_le_finrank_of_surjective (U.toBaseChange_surjective Ω)
  rwa [Module.finrank_baseChange] at h
theorem product_tmul {U V : Submodule k L} {g : Ω ⊗[k] L}
    (hg : g ∈ U.baseChange Ω) (c : Ω) {b : L} (hb : b ∈ V) :
    g * (c ⊗ₜ[k] b) ∈ (U*V).baseChange Ω := by
  let f := LinearMap.mulRight Ω (c ⊗ₜ[k] b)
  have h : U.baseChange Ω ≤ ((U*V).baseChange Ω).comap f := by
    rw [baseChange_le_iff_le_comap]
    intro x hx
    change (1 ⊗ₜ[k] x) * (c ⊗ₜ[k] b) ∈ (U*V).baseChange Ω
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_baseChange_of_mem _ (mul_mem_mul hx hb)
  exact h hg
def paired (g : Ω ⊗[k] L) (b : ι → L) :
    ((ι → Ω) × (ι → Ω)) →ₗ[Ω] (Ω ⊗[k] L) where
  toFun w := (∑ i, w.1 i ⊗ₜ[k] b i) + g * (∑ i, w.2 i ⊗ₜ[k] b i)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_tmul,Finset.sum_add_distrib,mul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,← smul_tmul',← Finset.smul_sum,
      mul_smul_comm,RingHom.id_apply,smul_add]
theorem paired_injective [Normal k Ω] {b : ι → L} (hb : LinearIndependent Ω b)
    {g : Ω ⊗[k] L} (hg : g ≠ 0) (h0 : descend k Ω L g = 0) :
    Function.Injective (paired g b) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨a,c⟩ (h : (∑ i, a i ⊗ₜ[k] b i) + g * (∑ i, c i ⊗ₜ[k] b i) = 0)
  have h' := congrArg (descend k Ω L) h
  simp only [map_add,map_sum,map_mul,h0,zero_mul,add_zero,map_zero,descend_tmul] at h'
  have ha : a = 0 := funext <| Fintype.linearIndependent_iff.mp hb a h'
  subst a
  simp only [Pi.zero_apply,zero_tmul,Finset.sum_const_zero,zero_add] at h
  have hc : ∀ i, c i = 0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := unit_sum (k:=k) hb hn
    apply hg
    rw [← hv] at h
    have := congrArg (fun x => x * (↑v⁻¹ : Ω ⊗[k] L)) h
    simpa [mul_assoc] using this
  exact Prod.ext rfl (funext hc)
theorem doubled [Normal k Ω] {U V : Submodule k L} (h1 : 1 ∈ U) (hf : U.FG) (ht : V.FG)
    {g : Ω ⊗[k] L} (hg : g ≠ 0) (hu : g ∈ U.baseChange Ω) (h0 : descend k Ω L g = 0)
    {b : ι → L} (hb : LinearIndependent Ω b) (hv : ∀ i, b i ∈ V) :
    2 * Fintype.card ι ≤ finrank k (U*V : Submodule k L) := by
  letI : Module.Finite k (U*V : Submodule k L) := Module.Finite.iff_fg.mpr (hf.mul ht)
  letI : Module.Finite Ω ((U*V).baseChange Ω) :=
    Module.Finite.of_surjective _ ((U*V).toBaseChange_surjective Ω)
  have hmem : ∀ w, paired g b w ∈ (U*V).baseChange Ω := by
    rintro ⟨a,c⟩
    apply add_mem
    · apply sum_mem
      intro i _
      exact tmul_mem_baseChange_of_mem _ (by simpa using mul_mem_mul h1 (hv i))
    · rw [Finset.mul_sum]
      exact sum_mem fun i _ => product_tmul hu _ (hv i)
  let f := (paired g b).codRestrict ((U*V).baseChange Ω) hmem
  have hin : Function.Injective f := fun _ _ h =>
    paired_injective hb hg h0 (congrArg Subtype.val h)
  have h := LinearMap.finrank_le_finrank_of_injective hin
  rw [Module.finrank_prod,Module.finrank_pi,← two_mul] at h
  exact h.trans (finrank_extension Ω (hf.mul ht))
end Iris71.Descent
end
end

/- IrisDescentSegments -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
open scoped Pointwise
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {s : L} {m n : ℕ} {V : Submodule k L}
def seg (k : Type*) [Field k] [Algebra k L] (s : L) (m : ℕ) : Submodule k L :=
  span k (Set.range fun i : Fin m => s^i.val)
theorem seg_fg (k : Type*) [Field k] [Algebra k L] (s : L) (m : ℕ) : (seg k s m).FG :=
  fg_span (Set.finite_range _)
theorem seg_mem (k : Type*) [Field k] [Algebra k L] (s : L) {i m : ℕ} (h : i < m) :
    s^i ∈ seg k s m := subset_span ⟨⟨i,h⟩,rfl⟩
theorem seg_one (k : Type*) [Field k] [Algebra k L] (s : L) (hm : 0 < m) :
    (1 : L) ∈ seg k s m := by simpa using seg_mem k s hm
theorem seg_monotone (h : m ≤ n) : seg k s m ≤ seg k s n :=
  span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ seg_mem k s (i.isLt.trans_le h)
theorem seg_mul (s : L) (m n : ℕ) : seg k s m * seg k s n ≤ seg k s (m+n) := by
  unfold seg
  rw [span_mul_span,span_le]
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  change s^i.val * s^j.val ∈ seg k s (m+n)
  rw [← pow_add]
  exact seg_mem k s (Nat.add_lt_add i.isLt j.isLt)
theorem seg_split (s : L) (m n : ℕ) : seg k s (m+n) ≤
    seg k s m ⊔ (span k {s^m}) * seg k s n := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : i.val < m
  · exact mem_sup_left (seg_mem k s hi)
  apply mem_sup_right
  apply mem_span_singleton_mul.mpr
  refine ⟨s^(i.val-m),seg_mem k s (by omega),?_⟩
  rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
theorem single_rank (a : L) (hf : V.FG) :
    finrank k ↥(span k {a} * V) ≤ finrank k V := by
  letI := Module.Finite.iff_fg.mpr hf
  have he : span k {a} * V = V.map (LinearMap.mulLeft k a) := by
    ext
    exact mem_span_singleton_mul
  rw [he]
  apply Submodule.finrank_map_le
theorem block_rank (s : L) (m q : ℕ) (hf : V.FG) :
    finrank k ↥(V*seg k s (q*m)) ≤ q * finrank k ↥(V*seg k s m) := by
  induction q with
  | zero =>
    have he : seg k s 0 = ⊥ := eq_bot_iff.mpr <| span_le.mpr fun _ ⟨i,_⟩ => Fin.elim0 i
    rw [Nat.zero_mul,he,Submodule.mul_bot]
    simp
  | succ q ih =>
    let A := V*seg k s (q*m)
    let B := V*seg k s m
    let D := span k {s^(q*m)} * B
    have hA : A.FG := hf.mul (seg_fg _ _ _)
    have hB : B.FG := hf.mul (seg_fg _ _ _)
    have hD : D.FG := (fg_span_singleton _).mul hB
    letI := Module.Finite.iff_fg.mpr hA
    letI := Module.Finite.iff_fg.mpr hD
    have hs : V*seg k s (q*m+m) ≤ A ⊔ D := by
      have h : V*seg k s (q*m+m) ≤ V*(seg k s (q*m) ⊔ span k {s^(q*m)}*seg k s m) :=
        mul_le.mpr fun _ hx _ hy => mul_mem_mul hx (seg_split s (q*m) m hy)
      rw [Submodule.mul_sup,mul_left_comm V (span k {s^(q*m)})] at h
      exact h
    rw [Nat.succ_mul,Nat.succ_mul]
    apply (finrank_mono hs).trans
    apply (Nat.le_add_right _ (finrank k ↥(A ⊓ D))).trans
    rw [finrank_sup_add_finrank_inf_eq]
    exact Nat.add_le_add ih (single_rank _ hB)
end Iris71.Descent
end
end

/- IrisDescentSmall -/
section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L : Type*} [Field k] [Field Ω] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable {s : L} {m n : ℕ} {B : Submodule k L}
def Free (Ω : Type*) [Field Ω] [Algebra Ω L] (s : L) (B : Submodule k L) (n : ℕ) : Prop :=
  ∀ q : ℕ, ∃ b : (Fin n × Fin q) → L, LinearIndependent Ω b ∧ ∀ i, b i ∈ B*seg k s q
theorem rank_gap {a t : ℕ} (h : a < 2 * (m*n)) :
    ∃ q : ℕ, (t+q)*a < 2 * (n*(q*m)) := by
  let q := t*a + 1
  refine ⟨q,?_⟩
  rw [Nat.add_mul]
  have h1 := Nat.mul_le_mul_left q (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at h1
  have h2 : q * (2*(m*n)) = 2*(n*(q*m)) := by ring
  rw [h2] at h1
  have ht : t*a < q := Nat.lt_succ_self _
  omega
theorem enlarge (hm : 0 < m) (t q : ℕ) :
    (B^2*seg k s t)*(B*seg k s (q*m)) ≤ B^3*seg k s ((t+q)*m) := by
  rw [mul_mul_mul_comm,← pow_succ,Nat.add_mul]
  apply mul_le.mpr
  intro x hx y hy
  have hm' : t ≤ t*m := by simpa using Nat.mul_le_mul_left t hm
  exact mul_mem_mul hx (seg_monotone (Nat.add_le_add_right hm' _) (seg_mul s _ _ hy))
theorem small [Normal k Ω] (hs : Free Ω s B n) (h1 : 1 ∈ B) (hf : B.FG)
    (hm : 0 < m) (hr : finrank k ↥(B^3 * seg k s m) < 2 * (m*n)) {t : ℕ} (ht : 0 < t)
    {g : Ω ⊗[k] L} (hu : g ∈ (B^2*seg k s t).baseChange Ω) (h0 : descend k Ω L g = 0) :
    g = 0 := by
  by_contra hg
  obtain ⟨q,hq⟩ := rank_gap (t:=t) hr
  obtain ⟨b,hb,hv⟩ := hs (q*m)
  have hU : 1 ∈ B^2*seg k s t := by
    simpa using mul_mem_mul (show (1:L) ∈ B^2 by simpa using pow_mem_pow B h1 2) (seg_one k s ht)
  have hd := doubled hU ((hf.pow 2).mul (seg_fg _ _ _)) (hf.mul (seg_fg _ _ _)) hg hu h0 hb hv
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hd
  letI := Module.Finite.iff_fg.mpr ((hf.pow 3).mul (seg_fg k s ((t+q)*m)))
  exact hq.not_ge (hd.trans ((finrank_mono (enlarge hm t q)).trans
    (block_rank s m (t+q) (hf.pow 3))))
end Iris71.Descent
end
end

/- IrisDescentFree -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule Polynomial
variable {k Ω D L : Type*} [Field k] [Field Ω] [Field D] [Field L]
variable [Algebra k L] [Algebra Ω D] [Algebra Ω L] [Algebra D L] [IsScalarTower Ω D L]
variable {n : ℕ} {B : Submodule k L} {x : D}
theorem powers (hx : Transcendental Ω x) (q : ℕ) :
    LinearIndependent Ω (fun i : Fin q => x^i.val) := by
  have h := (basisMonomials Ω).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  have hc := h.comp (fun i : Fin q => i.val) Fin.val_injective
  simpa only [coe_basisMonomials,Function.comp_def,AlgHom.toLinearMap_apply,aeval_monomial,
    map_one,one_mul] using hc
theorem free_basis (hx : Transcendental Ω x) {b : Fin n → L} (hb : LinearIndependent D b)
    (hB : ∀ i, b i ∈ B) : Free Ω (algebraMap D L x) B n := by
  intro q
  refine ⟨fun p => x^p.2.val • b p.1,?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc p
    rw [Fintype.sum_prod_type] at hc
    let d (i : Fin n) := ∑ j : Fin q, c (i,j) • x^j.val
    have hd : ∑ i, d i • b i = 0 := by
      simpa only [d,Finset.sum_smul,smul_assoc] using hc
    have hd' := Fintype.linearIndependent_iff.mp hb d hd p.1
    exact Fintype.linearIndependent_iff.mp (powers hx q) (fun j => c (p.1,j)) hd' p.2
  · intro p
    simp only [Algebra.smul_def,map_pow]
    exact mul_mem_mul_rev (hB p.1) (seg_mem k _ p.2.isLt)
end Iris71.Descent
end
end

/- IrisDescentDirect -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L : Type*} [Field k] [Field Ω] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable {U V : Submodule k L} {W : Submodule Ω L}
def Direct (Ω : Type*) [Field Ω] [Algebra k Ω] [Algebra Ω L] [IsScalarTower k Ω L]
    (U : Submodule k L) : Prop :=
  ∀ g ∈ U.baseChange Ω, descend k Ω L g = 0 → g = 0
theorem Direct.mono (h : Direct Ω U) (hle : V ≤ U) : Direct Ω V := by
  intro g hg
  apply h g
  have hin : V.baseChange Ω ≤ U.baseChange Ω := by
    apply baseChange_le_iff_le_comap.mpr
    intro x hx
    exact tmul_mem_baseChange_of_mem 1 (hle hx)
  exact hin hg
theorem Direct.scale {a : L} (h : Direct Ω U) (ha : a ≠ 0)
    (hle : ∀ x ∈ V, a*x ∈ U) : Direct Ω V := by
  let f := LinearMap.mulLeft Ω ((1 : Ω) ⊗ₜ[k] a)
  have hin : V.baseChange Ω ≤ (U.baseChange Ω).comap f := by
    rw [baseChange_le_iff_le_comap]
    intro x hx
    change ((1 : Ω) ⊗ₜ[k] a)*((1 : Ω) ⊗ₜ[k] x) ∈ U.baseChange Ω
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_baseChange_of_mem _ (hle x hx)
  intro g hg hz
  have hz' : descend k Ω L (f g) = 0 := by
    change descend k Ω L (((1 : Ω) ⊗ₜ[k] a)*g) = 0
    rw [map_mul,hz,mul_zero]
  have he := congrArg (fun u => ((1 : Ω) ⊗ₜ[k] a⁻¹) * u) (h _ (hin hg) hz')
  change ((1 : Ω) ⊗ₜ[k] a⁻¹)*(((1 : Ω) ⊗ₜ[k] a)*g) = _ at he
  simpa only [← mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,inv_mul_cancel₀ ha,
    one_mul,← Algebra.TensorProduct.one_def,mul_zero] using he
theorem Direct.linear {ι : Type*} {b : ι → L} (h : Direct Ω U) (hb : LinearIndependent k b)
    (hv : ∀ i, b i ∈ U) : LinearIndependent Ω b := by
  have h1 := Module.Flat.linearIndependent_one_tmul (S:=Ω) hb
  have h2 : span Ω (Set.range (fun i => (1 : Ω) ⊗ₜ[k] b i)) ≤ U.baseChange Ω :=
    span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ tmul_mem_baseChange_of_mem 1 (hv i)
  have h3 : Disjoint (span Ω (Set.range (fun i => (1 : Ω) ⊗ₜ[k] b i)))
      (LinearMap.ker (descend k Ω L).toLinearMap) := by
    rw [disjoint_iff]
    exact eq_bot_iff.mpr fun g hg => h g (h2 hg.1) hg.2
  simpa only [Function.comp_def,AlgHom.toLinearMap_apply,descend_tmul,one_smul]
    using h1.map h3
theorem Direct.rank (h : Direct Ω U) (hu : U.FG) (hw : W.FG) (hle : ∀ x ∈ U, x ∈ W) :
    finrank k U ≤ finrank Ω W := by
  letI := Module.Finite.iff_fg.mpr hu
  letI := Module.Finite.iff_fg.mpr hw
  let b := Module.finBasis k U
  have hb := b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  have h1 := h.linear hb (fun i => (b i).2)
  have h2 : span Ω (Set.range (U.subtype ∘ b)) ≤ W :=
    span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ hle _ (b i).2
  simpa only [finrank_span_eq_card h1,Fintype.card_fin] using finrank_mono h2
end Iris71.Descent
end
end

/- IrisDescentDenom -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
variable {k D L : Type*} [Field k] [Field D] [Field L] [Algebra k L] [Algebra D L]
variable {s a b x y : L} {m n : ℕ} {U V : Submodule k L}
def Fractions (k D : Type*) [Field k] [Field D] [Algebra k L] [Algebra D L] (s : L) : Prop :=
  ∀ z : D, ∃ a : L, ∃ m : ℕ, a ≠ 0 ∧ 0 < m ∧ a ∈ seg k s m ∧
    a * algebraMap D L z ∈ seg k s m
theorem seg_scale (ha : a ∈ seg k s m) (hx : x ∈ U*seg k s n) :
    a*x ∈ U*seg k s (m+n) := by
  have h : seg k s m * (U*seg k s n) ≤ U*seg k s (m+n) := by
    rw [mul_left_comm]
    exact mul_le.mpr fun _ hu _ hs => mul_mem_mul hu (seg_mul s m n hs)
  exact h (mul_mem_mul ha hx)
def Admits (s : L) (U : Submodule k L) (x : L) : Prop :=
  ∃ a : L, ∃ m : ℕ, a ≠ 0 ∧ 0 < m ∧ a ∈ seg k s m ∧ a*x ∈ U*seg k s m
theorem Admits.mem (s : L) (hx : x ∈ U) : Admits s U x :=
  ⟨1,1,one_ne_zero,by decide,seg_one k s (by decide),
    by simpa using mul_mem_mul hx (seg_one k s (by decide : 0 < 1))⟩
theorem Admits.add (hx : Admits s U x) (hy : Admits s U y) : Admits s U (x+y) := by
  obtain ⟨a,m,ha,hm,hma,hx⟩ := hx
  obtain ⟨b,n,hb,hn,hnb,hy⟩ := hy
  refine ⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,seg_mul s m n (mul_mem_mul hma hnb),?_⟩
  rw [mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
  apply add_mem
  · rw [Nat.add_comm]
    exact seg_scale hnb hx
  · exact seg_scale hma hy
theorem Admits.smul (hf : Fractions k D s) (z : D) (hx : Admits s U x) :
    Admits s U (z • x) := by
  obtain ⟨a,m,ha,hm,hma,ha'⟩ := hf z
  obtain ⟨b,n,hb,hn,hnb,hx⟩ := hx
  refine ⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,seg_mul s m n (mul_mem_mul hma hnb),?_⟩
  rw [Algebra.smul_def,mul_mul_mul_comm]
  exact seg_scale ha' hx
theorem admits_span (hf : Fractions k D s) (hx : x ∈ span D (U : Set L)) : Admits s U x := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact Admits.mem s h
  | zero => exact Admits.mem s (zero_mem _)
  | add _ _ _ _ h h' => exact h.add h'
  | smul z _ _ h => exact Admits.smul hf z h
theorem clear (hV : V.FG) (hx : ∀ x ∈ V, Admits s U x) :
    ∃ a : L, ∃ m : ℕ, a ≠ 0 ∧ 0 < m ∧ a ∈ seg k s m ∧ ∀ x ∈ V, a*x ∈ U*seg k s m := by
  induction V,hV using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨a,m,ha,hm,hma,h⟩ := hx x (mem_span_singleton_self x)
    refine ⟨a,m,ha,hm,hma,?_⟩
    intro y hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    rw [mul_smul_comm]
    exact smul_mem _ c h
  | sup V W hV hW iv iw =>
    obtain ⟨a,m,ha,hm,hma,h⟩ := iv fun y hy => hx _ (mem_sup_left hy)
    obtain ⟨b,n,hb,hn,hnb,h'⟩ := iw fun y hy => hx _ (mem_sup_right hy)
    refine ⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,seg_mul s m n (mul_mem_mul hma hnb),?_⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
    apply add_mem
    · rw [Nat.add_comm]
      exact seg_scale hnb (h _ hx)
    · exact seg_scale hma (h' _ hy)
variable {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra Ω L] [IsScalarTower k Ω L]
theorem direct_span (hf : Fractions k D s) (ht : ∀ t, 0 < t → Direct Ω (U * seg k s t))
    (hV : V.FG) (hx : ∀ x ∈ V, x ∈ span D (U : Set L)) : Direct Ω V := by
  obtain ⟨a,m,ha,hm,_,h⟩ := clear hV fun x hx' => admits_span hf (hx x hx')
  exact (ht m hm).scale ha h
end Iris71.Descent
end
end

/- IrisDescentFractions -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule Polynomial
variable {k D L : Type*} [Field k] [Field D] [Field L]
variable [Algebra k L] [Algebra D L]
theorem polynomial_segment (s : L) (p : Polynomial k) :
    ∃ m : ℕ, 0 < m ∧ aeval s p ∈ seg k s m := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    refine ⟨n+1,Nat.succ_pos _,?_⟩
    rw [aeval_monomial,← Algebra.smul_def]
    exact smul_mem _ c (seg_mem k s (Nat.lt_succ_self n))
  | add p q hp hq =>
    obtain ⟨m,hm,hp⟩ := hp
    obtain ⟨n,hn,hq⟩ := hq
    refine ⟨m+n,Nat.add_pos_left hm _,?_⟩
    rw [map_add]
    exact add_mem (seg_monotone (Nat.le_add_right m n) hp)
      (seg_monotone (Nat.le_add_left n m) hq)
variable [Algebra k D] [Algebra (Polynomial k) D] [IsScalarTower k (Polynomial k) D]
variable [IsScalarTower k D L] [IsFractionRing (Polynomial k) D]
theorem parameter_eval (p : Polynomial k) :
    aeval (algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)) p =
      algebraMap D L (algebraMap (Polynomial k) D p) := by
  let f := (IsScalarTower.toAlgHom k D L).comp (IsScalarTower.toAlgHom k (Polynomial k) D)
  change aeval (f Polynomial.X) p = f p
  rw [aeval_algHom_apply,aeval_X_left]; rfl
theorem parameter_fractions :
    Fractions k D (algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)) := by
  let s := algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)
  intro z
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (Polynomial k) z
  obtain ⟨m,hm,hp⟩ := polynomial_segment s p
  obtain ⟨n,hn,hq'⟩ := polynomial_segment s q
  have hq0 : algebraMap D L (algebraMap (Polynomial k) D q) ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap D L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) D)).mpr
        (nonZeroDivisors.ne_zero hq))
  unfold s at hp hq'
  rw [parameter_eval] at hp hq'
  refine ⟨_,m+n,hq0,Nat.add_pos_left hm _,seg_monotone (Nat.le_add_left n m) hq',?_⟩
  rw [map_div₀,mul_div_cancel₀ _ hq0]
  exact seg_monotone (Nat.le_add_right m n) hp
theorem parameter_transcendental :
    Transcendental k (algebraMap (Polynomial k) D Polynomial.X) := by
  rw [transcendental_iff_injective]
  let f := IsScalarTower.toAlgHom k (Polynomial k) D
  have he : aeval (R:=k) (f Polynomial.X) = f := by ext; simp
  change Function.Injective (aeval (R:=k) (f Polynomial.X))
  rw [he]
  exact IsFractionRing.injective (Polynomial k) D
end Iris71.Descent
end
end

/- IrisDescentClosure -/
section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
open scoped Pointwise
variable {k Ω D L : Type*} [Field k] [Field Ω] [Field D] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Algebra k D] [Algebra D L] [IsScalarTower k D L]
variable {B : Submodule k L} {s : L} {x : D} {n : ℕ} {b : Fin n → L}
def Tight (Ω : Type*) [Field Ω] [Algebra Ω L] (s : L) (U : Submodule k L) (n : ℕ) : Prop :=
  ∃ q > 0, ∃ W : Submodule Ω L, W.FG ∧ finrank Ω W < (n+1)*q ∧
    ∀ z ∈ U*seg k s q, z ∈ W
theorem single_square (h1 : (1 : L) ∈ B) : B ≤ B^2 := by
  rw [sq]
  exact fun _ hz => by simpa using mul_mem_mul hz h1
theorem forced (ht : ∀ t, 0 < t → Direct Ω (B^2 * seg k s t))
    (hu : Tight Ω s (B^2) n)
    (hx : Transcendental k x) (hs : algebraMap D L x = s)
    (hb : LinearIndependent D b) (hm : ∀ i, b i ∈ B) (h1 : (1 : L) ∈ B) :
    ∀ z ∈ B^2, z ∈ span D (Set.range b) := by
  intro z hz
  by_contra hn
  let c := (Fin.cons z b : Fin (n+1) → L)
  have hc : LinearIndependent D c := hb.finCons hn
  have hc' : ∀ i, c i ∈ B^2 := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [c]
    | succ i => simpa [c] using single_square h1 (hm i)
  obtain ⟨q,hq,W,hW,hr,hsub⟩ := hu
  have hfree : Free k s (B^2 : Submodule k L) (n+1) := by
    rw [← hs]
    exact free_basis hx hc hc'
  obtain ⟨v,hi,hv⟩ := hfree q
  have hi' := (ht q hq).linear hi hv
  have hle : span Ω (Set.range v) ≤ W :=
    span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ hsub _ (hv i)
  letI := Module.Finite.iff_fg.mpr hW
  have hh := finrank_mono hle
  rw [finrank_span_eq_card hi',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  exact hr.not_ge hh
def algebra (h1 : (1 : L) ∈ B) (hm : ∀ i, b i ∈ B)
    (hc : ∀ z ∈ B^2, z ∈ span D (Set.range b)) : Subalgebra D L where
  carrier := span D (Set.range b)
  zero_mem' := zero_mem _
  add_mem' := fun ha hb => add_mem ha hb
  one_mem' := hc _ (single_square h1 h1)
  algebraMap_mem' a := by
    change algebraMap D L a ∈ span D (Set.range b)
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ a (hc _ (single_square h1 h1))
  mul_mem' := by
    have h : span D (Set.range b) * span D (Set.range b) ≤ span D (Set.range b) := by
      rw [span_mul_span,span_le]
      rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact hc _ (by rw [sq];exact mul_mem_mul (hm i) (hm j))
    intro a b ha hb
    exact h (mul_mem_mul ha hb)
theorem algebra_direct (hf : Fractions k D s) (ht : ∀ t, 0 < t → Direct Ω (B^2 * seg k s t))
    (h1 : (1 : L) ∈ B) (hm : ∀ i, b i ∈ B)
    (hc : ∀ z ∈ B^2, z ∈ span D (Set.range b))
    {V : Submodule k L} (hv : V.FG) (hle : ∀ x ∈ V, x ∈ algebra h1 hm hc) :
    Direct Ω V := by
  have h : span D (Set.range b) ≤ span D (↑(B^2 : Submodule k L) : Set L) :=
    span_mono fun _ ⟨i,hi⟩ => hi ▸ single_square h1 (hm i)
  exact direct_span hf ht hv fun x hx => h (hle x hx)
end Iris71.Descent
end
end

/- IrisDescentTight -/
section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
open scoped Pointwise
variable {k Ω D L : Type*} [Field k] [Field Ω] [Field D] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Algebra Ω D] [Algebra D L] [IsScalarTower Ω D L]
variable {U : Submodule k L} {s : L} {n : ℕ} {b : Fin n → L}
theorem product_bound (Ω : Type*) [Field Ω] [Algebra Ω L] (b : Fin n → L) (s : L) (m : ℕ) :
    finrank Ω ↥(span Ω (Set.range b) * seg Ω s m) ≤ n*m := by
  let f : (Fin n × Fin m) → L := fun p => b p.1 * s^p.2.val
  have h : span Ω (Set.range b) * seg Ω s m ≤ span Ω (Set.range f) := by
    rw [seg,span_mul_span]
    apply span_mono
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  letI := Module.Finite.iff_fg.mpr (fg_span (R:=Ω) (Set.finite_range f))
  apply (finrank_mono h).trans
  apply (finrank_span_le_ncard _ (Set.finite_range f)).trans
  simpa [Nat.card_prod] using Finite.card_range_le f
theorem extend_fg (Ω : Type*) [Field Ω] [Algebra k Ω] [Algebra Ω L] [IsScalarTower k Ω L]
    (hf : U.FG) : (span Ω (U : Set L)).FG := by
  obtain ⟨t,ht,he⟩ := fg_def.mp hf
  rw [← he,span_span_of_tower]
  exact fg_span ht
theorem tight (hf : U.FG) (hd : Fractions Ω D s) (hs : ∀ x ∈ U, x ∈ span D (Set.range b)) :
    Tight Ω s U n := by
  let A := span Ω (Set.range b)
  let W := span Ω (U : Set L)
  have hw : W ≤ (span D (A:Set L)).restrictScalars Ω := by
    apply span_le.mpr
    intro x hx
    exact span_mono (show Set.range b ⊆ (A:Set L) from subset_span) (hs x hx)
  obtain ⟨a,m,ha,hm,_,hac⟩ := clear (extend_fg Ω hf) (fun x hx => admits_span hd (show x ∈
    span D (A:Set L) from hw hx))
  let q := n*m + 1
  let f := LinearMap.mulLeft Ω a⁻¹
  let J := A * seg Ω s (q+m)
  have hfJ : J.FG := (fg_span (Set.finite_range b)).mul (seg_fg Ω s _)
  letI := Module.Finite.iff_fg.mpr hfJ
  refine ⟨q,Nat.succ_pos _,J.map f,hfJ.map f,?_,?_⟩
  · apply (Submodule.finrank_map_le f J).trans_lt
    apply (product_bound Ω b s (q+m)).trans_lt
    rw [Nat.mul_add,Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
  · have h : U * seg k s q ≤ (J.map f).restrictScalars k := by
      apply mul_le.mpr
      intro x hx y hy
      have hy' : y ∈ seg Ω s q :=
        (show seg k s q ≤ (seg Ω s q).restrictScalars k from
          span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ seg_mem Ω s i.isLt) hy
      have hax : a*x ∈ A*seg Ω s m := hac x (subset_span hx)
      refine ⟨y*(a*x),seg_scale hy' hax,?_⟩
      change a⁻¹ * (y*(a*x)) = x*y
      rw [mul_comm y,← mul_assoc,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
    exact fun _ hx => h hx
end Iris71.Descent
end
end

/- IrisDescentSamples -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
variable {k R E ι : Type*} [Field k] [CommRing R] [Field E] [Algebra k R] [Algebra k E]
variable {V A : Submodule k R} {N m : ℕ} {t : Finset ι} {x : R}
theorem rank_at (φ : R →ₐ[k] E) (g : ι → R →ₐ[k] k) (hv : V.FG) (ht : N ≤ t.card)
    (h : ∀ u ⊆ t, N ≤ u.card → ∀ f ∈ V, (∀ i ∈ u, g i f = 0) → φ f = 0) :
    finrank k ↥(V.map φ.toLinearMap) ≤ N := by
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq ht
  let f := φ.toLinearMap.domRestrict V
  let p := LinearMap.pi fun i : u => (g i).toLinearMap.domRestrict V
  letI := Module.Finite.iff_fg.mpr hv
  have hle : LinearMap.ker p ≤ LinearMap.ker f := by
    intro v hv
    change p v = 0 at hv
    exact h u hu he.ge _ v.2 fun i hi => congrFun hv ⟨i,hi⟩
  have h1 := finrank_mono hle
  have h2 := f.finrank_range_add_finrank_ker
  have h3 := p.finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_le (LinearMap.range p)
  rw [Module.finrank_pi,Fintype.card_coe,he] at h4
  rw [← LinearMap.range_domRestrict]
  change finrank k (LinearMap.range f) ≤ N
  omega
theorem all_powers {s : E} {A : Submodule k E} (h1 : (1:E) ∈ A) (hs : s ∈ A) (m : ℕ) :
    seg k s m ≤ A^(m-1) := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e : m-1 = i.val+(m-1-i.val) := by omega
  rw [e,pow_add]
  simpa using mul_mem_mul (pow_mem_pow A hs i.val) (pow_mem_pow A h1 (m-1-i.val))
theorem rank_window (φ : R →ₐ[k] E) (g : ι → R →ₐ[k] k) (hv : V.FG) (ha : A.FG)
    (h1 : (1:R) ∈ A) (hx : x ∈ A) (ht : N ≤ t.card)
    (h : ∀ u ⊆ t, N ≤ u.card → ∀ f ∈ V^3 * A^(m-1), (∀ i ∈ u, g i f = 0) → φ f = 0) :
    finrank k ↥((V.map φ.toLinearMap)^3 * seg k (φ x) m) ≤ N := by
  have hh := rank_at φ g ((hv.pow 3).mul (ha.pow (m-1))) ht h
  rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_pow] at hh
  letI := Module.Finite.iff_fg.mpr (((hv.map φ.toLinearMap).pow 3).mul
    ((ha.map φ.toLinearMap).pow (m-1)))
  have h1' : (1:E) ∈ A.map φ.toLinearMap := ⟨1,h1,map_one φ⟩
  have h2' : φ x ∈ A.map φ.toLinearMap := ⟨x,hx,rfl⟩
  exact (finrank_mono (mul_le.mpr fun _ ha _ hb =>
    mul_mem_mul ha (all_powers h1' h2' _ hb))).trans hh
end Iris71.Descent
end
end

/- IrisParameter -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Parameter
open Module Submodule Atlas71.Multi
open Iris71.Descent
open MvPolynomial («X»)
abbrev FieldOf (Ω : Type) [Field Ω] := Param Ω (Fin 1)
variable {Ω E : Type} [Field Ω] [Field E]
variable [Algebra Ω E] [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
def parameter (w : Ω) : FieldOf Ω := coeffMap Ω (Fin 1) («X» 0) + algebraMap Ω _ w
theorem trans (w : Ω) : Transcendental Ω (parameter w) := by
  have hx : Transcendental Ω (coeffMap Ω (Fin 1) («X» 0)) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).mpr
      (MvPolynomial.transcendental_X Ω (0:Fin 1))
  intro ha
  have hb := ha.sub (isAlgebraic_algebraMap (A:=FieldOf Ω) w)
  apply hx
  simpa only [parameter,add_sub_cancel_right] using hb
def src (E : Type) [Field E] (w : Ω) [Algebra (FieldOf Ω) E] :=
  algebraMap (FieldOf Ω) E (parameter w)
theorem src_eq (w : Ω) :
    src E w = algebraMap (FieldOf Ω) E (coeffMap Ω (Fin 1) («X» 0)) + algebraMap Ω E w := by
  rw [src,parameter,map_add,← IsScalarTower.algebraMap_apply]
theorem polynomial (w : Ω) (f : MvPolynomial (Fin 1) Ω) :
    ∃ m : ℕ, 0 < m ∧ algebraMap (FieldOf Ω) E (coeffMap Ω (Fin 1) f) ∈ seg Ω (src E w) m := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1,by decide,?_⟩
    rw [show MvPolynomial.C c = algebraMap Ω (MvPolynomial (Fin 1) Ω) c from rfl,
      AlgHom.commutes,← IsScalarTower.algebraMap_apply,Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ _ (seg_one _ _ (by decide))
  | add p q hp hq =>
    obtain ⟨m,hm,hp⟩ := hp
    obtain ⟨n,hn,hq⟩ := hq
    refine ⟨m+n,Nat.add_pos_left hm _,?_⟩
    rw [map_add,map_add]
    exact add_mem (seg_monotone (Nat.le_add_right m n) hp) (seg_monotone (Nat.le_add_left n m) hq)
  | mul_X p i hp =>
    obtain ⟨m,hm,hp⟩ := hp
    refine ⟨m+2,Nat.add_pos_left hm _,?_⟩
    rw [map_mul,map_mul,Subsingleton.elim i (0:Fin 1)]
    apply seg_mul (k:=Ω) (src E w) m 2
    apply mul_mem_mul hp
    have hx : src E w ∈ seg Ω (src E w) 2 := by
      simpa using seg_mem Ω (src E w) (show 1 < 2 by decide)
    have hc : algebraMap Ω E w ∈ seg Ω (src E w) 2 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact smul_mem _ _ (seg_one _ _ (by decide))
    simpa only [src_eq,add_sub_cancel_right] using sub_mem hx hc
theorem fractions (w : Ω) : Fractions Ω (FieldOf Ω) (src E w) := by
  intro z
  let θ := coeffMap Ω (Fin 1)
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 1) Ω) z
  obtain ⟨m,hm,hp⟩ := polynomial (E:=E) w p
  obtain ⟨n,hn,hq'⟩ := polynomial (E:=E) w q
  have hq0 : algebraMap (FieldOf Ω) E (θ q) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (FieldOf Ω) E).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 1) Ω) (FieldOf Ω))).mpr
        (nonZeroDivisors.ne_zero hq))
  refine ⟨_,m+n,hq0,Nat.add_pos_left hm _,seg_monotone (Nat.le_add_left n m) hq',?_⟩
  change algebraMap (FieldOf Ω) E (θ q) * algebraMap (FieldOf Ω) E (θ p / θ q) ∈ _
  rw [map_div₀,mul_div_cancel₀ _ hq0]
  exact seg_monotone (Nat.le_add_right m n) hp
end Iris71.Parameter
end
end

/- IrisHeightPush -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial Filter
open Iris71.Descent
variable {k Ω E R W : Type*} [Field k] [Field Ω] [Field E] [CommRing R] [CommRing W]
variable [Algebra k Ω] [Algebra k E] [Algebra Ω E] [IsScalarTower k Ω E]
variable [Algebra k R] [Algebra Ω W]
variable {f : R →ₐ[k] E} {g : W →ₐ[Ω] E}
variable {A A' : Submodule k R} {B B' : Submodule Ω W}
def Realize (f : R →ₐ[k] E) (g : W →ₐ[Ω] E) (A : Submodule k R) (B : Submodule Ω W) : Prop :=
  ∀ a ∈ A, f a ∈ B.map g.toLinearMap
theorem Realize.mul (h : Realize f g A B) (h' : Realize f g A' B') :
    Realize f g (A*A') (B*B') := by
  intro a ha
  rw [Submodule.map_mul]
  exact Submodule.mul_induction_on ha
    (fun x hx y hy => by rw [map_mul];exact mul_mem_mul (h x hx) (h' y hy))
    (fun x y hx hy => by rw [map_add];exact add_mem hx hy)
theorem Realize.pow (h : Realize f g A B) (n : ℕ) : Realize f g (A^n) (B^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply k Ω E,Submodule.map_one]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h
theorem col_map {I : Ideal R} (hf : ∀ x, x ∈ I ↔ f x = 0) [Module.Finite k A] :
    col I A = finrank k (A.map f.toLinearMap) := by
  have h := image_rank A f.toLinearMap
  have he : LinearMap.ker f.toLinearMap = I.restrictScalars k := by
    ext x
    exact (hf x).symm
  rw [he] at h
  rw [col_eq]
  omega
theorem Realize.col_le {I : Ideal R} {J : Ideal W} (h : Realize f g A B)
    (hf : ∀ x, x ∈ I ↔ f x = 0) (hg : ∀ x, x ∈ J ↔ g x = 0)
    (ha : Good A) (hb : Good B) (hd : Direct Ω (A.map f.toLinearMap)) :
    col I A ≤ col J B := by
  letI := ha.2
  letI := hb.2
  rw [col_map hf,col_map hg]
  exact_mod_cast hd.rank (FG.of_finite (N:=A.map f.toLinearMap))
    (FG.of_finite (N:=B.map g.toLinearMap)) (by rintro _ ⟨a,ha,rfl⟩;exact h a ha)
theorem slope_mono {F G : ℕ → ℤ} {a b : ℤ} {u v : ℕ}
    (hf : ∀ m ≥ u, F (m+1)-F m = a) (hg : ∀ m ≥ v, G (m+1)-G m = b)
    (h : ∀ m, F m ≤ G m) : a ≤ b := by
  by_contra! hn
  let t := u+v
  have gap (m : ℕ) : G (t+m)-F (t+m)+m ≤ G t-F t := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hf' := hf (t+m) (by unfold t;omega)
      have hg' := hg (t+m) (by unfold t;omega)
      rw [← Nat.add_assoc]
      omega
  let m := (G t-F t).toNat+1
  have := gap m
  have := h (t+m)
  unfold m at *
  omega
variable {σ τ : Type*} [Finite σ] [Finite τ]
variable {I : Ideal (MvPolynomial σ k)} {J : Ideal (MvPolynomial τ Ω)}
theorem dim_le (h : ∀ n : ℕ, col I ((standard σ k)^n) ≤ col J ((standard τ Ω)^n)) :
    dim I ≤ dim J := by
  have he : ∀ᶠ n : ℕ in atTop, (affineHilbertPolynomial I).eval (n:ℚ) ≤
      (affineHilbertPolynomial J).eval (n:ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial I,
      eventually_eval_affineHilbertPolynomial J] with n hn hn'
    rw [hn,hn']
    have hh := h n
    rw [standard_pow,standard_pow] at hh
    exact_mod_cast (show affineHilbertFunction I n ≤ affineHilbertFunction J n from
      Int.ofNat_le.mp hh)
  exact (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg I) he).1
variable [Infinite k] [Infinite Ω]
variable {U : Submodule k (MvPolynomial σ k)} {V : Submodule Ω (MvPolynomial τ Ω)}
theorem diff_at (hu : Good U) (hd : dim I ≤ 1) :
    ∃ t : ℕ, ∀ j ≥ t, ∀ m ≥ t,
      col I ((standard σ k)^j * U^(m+1))-col I ((standard σ k)^j * U^m) = symbol I [U] := by
  obtain ⟨t,ht⟩ := on_pair (l:=[U]) (I:=I) (standard_ample σ k) (standard_good σ k) hu
    (fun _ ha => .inr (List.mem_singleton.mp ha)) hd
  refine ⟨t,fun j hj m hm => ?_⟩
  rw [pow_succ,← mul_assoc]
  exact ht j m hj hm
theorem degree_le (hu : Good U) (hv : Good V) (hi : dim I ≤ 1) (hj : dim J ≤ 1)
    (h : ∀ i j : ℕ, col I ((standard σ k)^i * U^j) ≤ col J ((standard τ Ω)^i * V^j)) :
    mixed I [U] ≤ mixed J [V] := by
  obtain ⟨a,ha⟩ := diff_at hu hi
  obtain ⟨b,hb⟩ := diff_at hv hj
  have hh := slope_mono (ha (a+b) (Nat.le_add_right _ _)) (hb (a+b) (Nat.le_add_left _ _))
    (h (a+b))
  unfold mixed
  exact_mod_cast hh
end Iris71.Height
end
end

/- IrisHeightMono -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Pointwise
variable {k : Type*} [Field k] {σ τ : Type*} [Finite σ] [Finite τ]
variable {I : Ideal (MvPolynomial σ k)} {S T : Set (σ →₀ ℕ)}
omit [Finite σ] in
theorem support_map [Finite S] (h0 : 0 ∈ S) :
    (standard S k).map (monomialMap k S).toLinearMap = restrictSupport k S := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    simpa only [one_smul,AlgHom.toLinearMap_apply] using monomialMap_mem_restrictSupport_nsmul h0
      ((mem_restrictTotalDegree S 1 p).mp hp)
  · rw [restrictSupport_eq_span,span_le]
    rintro _ ⟨m,hm,rfl⟩
    exact ⟨MvPolynomial.X ⟨m,hm⟩,by simp [standard,mem_restrictTotalDegree],monomialMap_X ⟨m,hm⟩⟩
omit [Finite σ] in
theorem support_mul (k : Type*) [Field k] (S T : Set (σ →₀ ℕ)) :
    restrictSupport k (S+T) = restrictSupport k S * restrictSupport k T := by
  rw [restrictSupport_eq_span,restrictSupport_eq_span,restrictSupport_eq_span,span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,by simp [monomial_mul_monomial]⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,by simp [monomial_mul_monomial]⟩
omit [Finite σ] in
theorem support_good [Finite S] (h0 : 0 ∈ S) : Good (restrictSupport k S) := by
  rw [← support_map h0]
  refine ⟨⟨1,(standard_good S k).1,map_one (monomialMap k S)⟩,?_⟩
  letI := (standard_good S k).2
  infer_instance
omit [Finite σ] in
theorem support_ample [Finite S] (h0 : 0 ∈ S) (hs : ∀ i, Finsupp.single i 1 ∈ S) :
    Ample (restrictSupport k S) := by
  apply ample_coords (support_good h0).1
  intro i
  exact (monomial_mem_restrictSupport _).mpr (.inl (hs i))
theorem col_comap (φ : MvPolynomial τ k →ₐ[k] MvPolynomial σ k)
    (A : Submodule k (MvPolynomial τ k)) [Module.Finite k A] :
    col (I.comap φ) A = col I (A.map φ.toLinearMap) := by
  let f := ((Ideal.Quotient.mkₐ k I).toLinearMap).comp φ.toLinearMap
  have h := image_rank A f
  have he : LinearMap.ker f = (I.comap φ).restrictScalars k := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hm : A.map f = (A.map φ.toLinearMap).map (Ideal.Quotient.mkₐ k I).toLinearMap := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [he,hm] at h
  rw [col_eq,col]
  omega
theorem support_rank [Finite S] (h0 : 0 ∈ S) (n : ℕ) :
    (affineHilbertFunction (I.comap (monomialMap k S)) n : ℤ) =
      col I ((restrictSupport k S)^n) := by
  letI := ((standard_good S k).pow n).2
  have h := col_comap (I:=I) (monomialMap k S) ((standard S k)^n)
  rw [Submodule.map_pow,support_map h0,standard_pow] at h
  exact h
theorem coeff_one {d : ℤ} (I : Ideal (MvPolynomial σ k))
    (h : Atlas71.Coeff (fun n => affineHilbertFunction I n) 1 d) :
    (affineHilbertPolynomial I).coeff 1 = d := by
  obtain ⟨m,hm⟩ := h
  let Q := Polynomial.C ((affineHilbertFunction I m:ℚ) - (d:ℚ)*m) +
    Polynomial.C (d:ℚ) * Polynomial.X
  have hQ : Q = affineHilbertPolynomial I := by
    apply eq_affineHilbertPolynomial_of_eval_eq (N₀:=m)
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simp [Q]
    | succ n hn ih =>
      have ht : (affineHilbertFunction I (n+1) : ℤ) - affineHilbertFunction I n = d := hm n hn
      have ht' : (affineHilbertFunction I (n+1) : ℚ) - affineHilbertFunction I n = d := by
        exact_mod_cast ht
      simp only [Q,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
        Polynomial.eval_X,Nat.cast_succ] at ih ⊢
      linarith
  rw [← hQ]
  unfold Q
  rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X]
  simp
theorem support_coeff [Infinite k] [Finite S] (hd : dim I ≤ 1)
    (h0 : 0 ∈ S) (hs : ∀ i, Finsupp.single i 1 ∈ S) :
    (affineHilbertPolynomial (I.comap (monomialMap k S))).coeff 1 =
      mixed I [restrictSupport k S] := by
  apply coeff_one
  simp_rw [support_rank h0]
  exact pure_symbol I (support_good h0) (support_ample h0 hs) hd
end Iris71.Height
end
end

/- IrisHeightProjection -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial
open Iris71.Descent
variable {k Ω E σ τ : Type*} [Field k] [Field Ω] [Field E]
variable [Algebra k Ω] [Algebra k E] [Algebra Ω E] [IsScalarTower k Ω E]
variable {I : Ideal (MvPolynomial σ k)} {J : Ideal (MvPolynomial τ Ω)}
variable {f : MvPolynomial σ k →ₐ[k] E} {g : MvPolynomial τ Ω →ₐ[Ω] E}
variable {A : Submodule k (MvPolynomial σ k)} {B : Submodule Ω (MvPolynomial τ Ω)}
theorem standard_single {d : σ →₀ ℕ} (hd : d.degree ≤ 1) (hn : d ≠ 0) :
    ∃ i, d = Finsupp.single i 1 := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hl : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hg := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
  rw [map_add,Finsupp.degree_single] at hg
  have hz := (Finsupp.degree_eq_zero_iff _).mp (show (d - Finsupp.single i 1).degree = 0 by omega)
  exact ⟨i,le_antisymm (tsub_eq_zero_iff_le.mp hz) hl⟩
theorem realize_standard (h0 : f 1 ∈ B.map g.toLinearMap)
    (h : ∀ i, f («X» i) ∈ B.map g.toLinearMap) : Realize f g (standard σ k) B := by
  intro p hp
  rw [standard,mem_restrictTotalDegree] at hp
  rw [as_sum p,map_sum]
  apply sum_mem
  intro d hd
  let c := p.coeff d
  have he : monomial d (p.coeff d) = c • (monomial d (1:k)) := by
    simp [c,smul_monomial]
  rw [he,map_smul,← IsScalarTower.algebraMap_smul Ω c]
  apply smul_mem
  by_cases hz : d = 0
  · simpa [hz] using h0
  obtain ⟨i,hi⟩ := standard_single ((le_totalDegree hd).trans hp) hz
  rw [hi]
  exact h i
theorem realize_support {S : Set (σ →₀ ℕ)}
    (h : ∀ d ∈ S, f (monomial d 1) ∈ B.map g.toLinearMap) :
    Realize f g (restrictSupport k S) B := by
  have hs : restrictSupport k S ≤
      ((B.map g.toLinearMap).restrictScalars k).comap f.toLinearMap := by
    rw [restrictSupport_eq_span,span_le]
    rintro _ ⟨d,hd,rfl⟩
    exact h d hd
  exact fun _ hx => hs hx
variable [Finite σ] [Finite τ] [Infinite k] [Infinite Ω]
theorem projection (hf : ∀ x, x ∈ I ↔ f x = 0) (hg : ∀ x, x ∈ J ↔ g x = 0)
    (hs : Realize f g (standard σ k) (standard τ Ω))
    (hd : ∀ U : Submodule k (MvPolynomial σ k), U.FG → Direct Ω (U.map f.toLinearMap))
    (hj : dim J ≤ 1) :
    dim I ≤ 1 ∧ ∀ U V, Good U → Good V → Realize f g U V → mixed I [U] ≤ mixed J [V] := by
  have hi : dim I ≤ 1 := by
    apply LE.le.trans _ hj
    apply dim_le
    intro n
    exact (hs.pow n).col_le hf hg ((standard_good σ k).pow n) ((standard_good τ Ω).pow n)
      (hd _ (Module.Finite.iff_fg.mp ((standard_good σ k).pow n).2))
  refine ⟨hi,?_⟩
  intro U V hu hv h
  apply degree_le hu hv hi hj
  intro i j
  have hA := ((standard_good σ k).pow i).mul (hu.pow j)
  have hB := ((standard_good τ Ω).pow i).mul (hv.pow j)
  exact ((hs.pow i).mul (h.pow j)).col_le hf hg hA hB (hd _ (Module.Finite.iff_fg.mp hA.2))
end Iris71.Height
end
end

/- IrisHeightFour -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7014.Bezout4Cap
open scoped Pointwise
local instance : Infinite BaseField :=
  Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
    (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
variable {I : Ideal Poly4} {s : Cap4}
def flat (s : Cap4) := Support4Cap s.1 s.2.1 s.2.2.1 s.2.2.2 0
instance (s : Cap4) : Finite (flat s) := by unfold flat;infer_instance
theorem cap_four_coeff (hd : dim I ≤ 1) {d t u w : ℕ} (hd' : 1 ≤ d)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (hw : 2 ≤ w) :
    (affineHilbertPolynomial (I.comap
      (monomialMap BaseField (Support4Cap d t u w 1)))).coeff 1 =
    mixed I [restrictSupport BaseField (Support4Cap d t u w 1)] := by
  apply support_coeff hd (zero_mem_Support4Cap ..)
  intro i
  fin_cases i <;> simp [Support4Cap] <;> omega
theorem cap_four (hd : dim I ≤ 1) (hs : Chamber4 s) :
    deg4Cap I s = mixed I [restrictSupport BaseField (flat s)] := by
  obtain ⟨h2,h1⟩ := support4Cap_deg4Cap_sets hs
  have ha : Good (restrictSupport BaseField (flat s)) := support_good (zero_mem_Support4Cap ..)
  have hb := support_good (k:=BaseField) (zero_mem_Support4Cap 1 1 1 2 1)
  unfold flat at ha ⊢
  unfold deg4Cap
  rw [cap_four_coeff hd (by omega) (by omega) (by omega) (by omega),
    cap_four_coeff hd (by omega) (by omega) (by omega) (by omega),← h2,← h1,two_smul,add_assoc,
    support_mul,support_mul,mixed_mul (l:=[]) (by simp [ProperList]) hd ha (ha.mul hb)]
  simp
theorem flat_single : flat (1,0,0,0) = {0,Finsupp.single 0 1} := by
  ext m
  constructor
  · intro h
    have hh : m 3 ≤ 0 ∧ m 2 ≤ 0 ∧ m 1 + m 2 ≤ 0 ∧ m 1 + 2*m 2 ≤ 0 ∧ m 0+m 1+m 2 ≤ 1 := h
    by_cases hx : m 0 = 0
    · exact .inl (by ext i;fin_cases i <;> simp <;> omega)
    · exact .inr (show m = Finsupp.single 0 1 by ext i;fin_cases i <;> simp <;> omega)
  · rintro (rfl|h)
    · exact zero_mem_Support4Cap ..
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      simp [flat,Support4Cap]
end Iris71.Height
end
end

/- IrisCurveGrowth -/
section
noncomputable section
open Submodule Module
namespace Iris71.Height
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {A U V : Submodule k L} {d : ℕ}
structure Growth (A : Submodule k L) (d : ℕ) : Prop where
  finite : A.FG
  unit : (1 : L) ∈ A
  bound : ∀ U : Submodule k L, U.FG →
    ∃ b : ℕ, ∀ m : ℕ, finrank k ↥(A^m * U) ≤ m*d+b
def Cost (A : Submodule k L) (d : ℕ) : Prop :=
  ∀ U : Submodule k L, U.FG → ∃ V : Submodule k L, U ≤ V ∧ V.FG ∧
    finrank k ↥(A * V) ≤ finrank k V+d
def Charge (A : Submodule k L) (d : ℕ) : Prop :=
  ∃ U : Submodule k L, U.FG ∧ ∀ V : Submodule k L, U ≤ V → V.FG →
    finrank k V+d ≤ finrank k ↥(A * V)
theorem le_inc (h : (1 : L) ∈ A) (U : Submodule k L) : U ≤ A*U := by
  intro x hx
  simpa using mul_mem_mul h hx
theorem dim_inc (hf : A.FG) (h : (1 : L) ∈ A) (hu : U.FG) :
    finrank k U ≤ finrank k ↥(A*U) := by
  have := Module.Finite.iff_fg.mpr (hf.mul hu)
  exact finrank_mono (le_inc h U)
theorem Growth.step (h : Growth A d) (hu : U.FG) :
    ∃ m : ℕ, finrank k ↥(A * (A^m * U)) ≤ finrank k ↥(A^m * U)+d := by
  by_contra! hn
  obtain ⟨b,hb⟩ := h.bound U hu
  have h₁ (m : ℕ) : m*d+m ≤ finrank k ↥(A^m * U) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,pow_succ',mul_assoc]
      have := hn m
      omega
  have := h₁ (b+1)
  have := hb (b+1)
  omega
theorem Growth.cost (h : Growth A d) : Cost A d := by
  intro U hu
  obtain ⟨m,hm⟩ := h.step hu
  refine ⟨A^m * U,?_,(h.finite.pow m).mul hu,hm⟩
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact ih.trans (le_inc h.unit _)
theorem Cost.exact (h : Cost A d) (hf : A.FG) (ha : (1 : L) ∈ A) :
    ∃ m ≤ d, Cost A m ∧ Charge A m := by
  classical
  have h₀ : Charge A 0 :=
    ⟨⊥,fg_bot,fun _ _ hv => by simpa using dim_inc hf ha hv⟩
  let m := Nat.findGreatest (Charge A) d
  have hm : m ≤ d := Nat.findGreatest_le _
  refine ⟨m,hm,?_,Nat.findGreatest_spec (Nat.zero_le d) h₀⟩
  rcases hm.eq_or_lt with he|hl
  · rwa [he]
  by_contra hn
  apply Nat.findGreatest_is_greatest (P := Charge A) (show m < m+1 by omega) hl
  unfold Cost at hn
  push Not at hn
  obtain ⟨U,hU,hu⟩ := hn
  exact ⟨U,hU,fun V hV hv => by have := hu V hV hv; omega⟩
theorem submodular (hf : A.FG) (hu : U.FG) (hv : V.FG) :
    finrank k ↥(A*(U ⊔ V)) + finrank k ↥(A*(U ⊓ V)) ≤
      finrank k ↥(A*U) + finrank k ↥(A*V) := by
  have h₁ := Module.Finite.iff_fg.mpr (hf.mul hu)
  have h₂ := Module.Finite.iff_fg.mpr (hf.mul hv)
  have hs : A*(U ⊓ V) ≤ A*U ⊓ A*V := by
    apply le_inf <;> apply mul_le.mpr
    · exact fun _ ha _ h => mul_mem_mul ha h.1
    · exact fun _ ha _ h => mul_mem_mul ha h.2
  rw [Submodule.mul_sup,← finrank_sup_add_finrank_inf_eq (A*U) (A*V)]
  exact Nat.add_le_add_left (finrank_mono hs) _
end Iris71.Height
end
end
end Twice
