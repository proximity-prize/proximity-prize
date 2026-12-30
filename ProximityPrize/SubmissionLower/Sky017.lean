import ProximityPrize.SubmissionLower.Sky011
import ProximityPrize.SubmissionLower.CompressedLinear
set_option Elab.async false
set_option linter.all false

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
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
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisCurveCost -/
section
noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Height
open Module Submodule
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {A B U V W : Submodule k L} {d : ℕ}
def Efficient (A : Submodule k L) (d : ℕ) (V : Submodule k L) : Prop :=
  finrank k ↥(A*V) ≤ finrank k V+d
def Minimizes (A : Submodule k L) (d : ℕ) (U : Submodule k L) : Prop :=
  ∀ V : Submodule k L, U ≤ V → V.FG → finrank k V+d ≤ finrank k ↥(A*V)
theorem Efficient.sup (h : Efficient A d V) (h' : Efficient A d W) (ha : A.FG)
    (hv : V.FG) (hw : W.FG) (hm : Minimizes A d U) (h₀ : U ≤ V) (h₁ : U ≤ W) :
    Efficient A d (V ⊔ W) := by
  let := Module.Finite.iff_fg.mpr hv
  let := Module.Finite.iff_fg.mpr hw
  have hi := hm _ (le_inf h₀ h₁) (FG.of_finite (N:=V ⊓ W))
  have hs := submodular ha hv hw
  have he := finrank_sup_add_finrank_inf_eq V W
  unfold Efficient at *
  omega
theorem translate_rank {x : L} (hn : x ≠ 0) (V : Submodule k L) :
    finrank k ↥(span k {x} * V) = finrank k V := by
  let f := LinearMap.mulLeft k x
  have hh : span k {x} * V = V.map f := by
    ext a
    exact mem_span_singleton_mul
  have hi : Function.Injective f := fun _ _ he => mul_left_cancel₀ hn he
  rw [hh]
  exact (Submodule.equivMapOfInjective f hi _).finrank_eq.symm
theorem Efficient.translate (h : Efficient A d V) {x : L} (hn : x ≠ 0) :
    Efficient A d (span k {x}*V) := by
  unfold Efficient
  rw [mul_left_comm,translate_rank hn,translate_rank hn]
  exact h
theorem stable_aux (ha : A.FG) (hb : B.FG) (hu : U.FG) (hm : Minimizes A d U) :
    ∃ W : Submodule k L, W.FG ∧ U ≤ W ∧
      ∀ V : Submodule k L, W ≤ V → V.FG → Efficient A d V → Efficient A d (V ⊔ B*V) := by
  induction B,hb using Submodule.fg_induction with
  | singleton x =>
    by_cases hx : x = 0
    · refine ⟨U,hu,le_rfl,fun V _ _ h => ?_⟩
      simpa [hx] using h
    let «Y» := span k {x⁻¹} * U
    have hy : «Y».FG := (fg_span_singleton _).mul hu
    refine ⟨U ⊔ «Y»,hu.sup hy,le_sup_left,?_⟩
    intro V hv hf he
    apply he.sup (he.translate hx) ha hf ((fg_span_singleton _).mul hf) hm (le_trans le_sup_left hv)
    intro u hu
    have h₁ : x⁻¹*u ∈ «Y» := mul_mem_mul (mem_span_singleton_self _) hu
    have h₂ : x⁻¹*u ∈ V := hv (mem_sup_right h₁)
    simpa only [mul_inv_cancel_left₀ hx] using mul_mem_mul (mem_span_singleton_self x) h₂
  | sup B C hb hc ib ic =>
    obtain ⟨«Y»,hy,h₁,iy⟩ := ib
    obtain ⟨«Z»,hz,h₂,iz⟩ := ic
    refine ⟨«Y» ⊔ «Z»,hy.sup hz,le_trans h₁ le_sup_left,?_⟩
    intro V hv hf he
    have hv₁ : «Y» ≤ V := le_trans le_sup_left hv
    have hv₂ : «Z» ≤ V := le_trans le_sup_right hv
    have hu' := le_trans h₁ hv₁
    have h := (iy V hv₁ hf he).sup (iz V hv₂ hf he) ha (hf.sup (hb.mul hf))
      (hf.sup (hc.mul hf)) hm (hu'.trans le_sup_left) (hu'.trans le_sup_left)
    rw [Submodule.sup_mul]
    have hh : (V ⊔ B*V) ⊔ (V ⊔ C*V) = V ⊔ (B*V ⊔ C*V) := by
      calc
        _ = (V ⊔ V) ⊔ (B*V ⊔ C*V) := by ac_rfl
        _ = _ := by rw [sup_idem]
    rwa [hh] at h
theorem le_powers (hb : (1:L) ∈ B) (V : Submodule k L) (m : ℕ) : V ≤ B^m * V := by
  apply le_inc
  simpa only [one_pow] using B.pow_mem_pow hb m
theorem Cost.stable (h : Cost A d) (ha : A.FG) (ha' : (1 : L) ∈ A)
    (hb : B.FG) (hb' : (1 : L) ∈ B) (hv : V.FG) :
    ∃ W : Submodule k L, W.FG ∧ V ≤ W ∧ ∀ m : ℕ, Efficient A d (B^m*W) := by
  obtain ⟨e,he,hc,U,hu,hm⟩ := h.exact ha ha'
  obtain ⟨«Y»,hy,_,ht⟩ := stable_aux ha hb hu (show Minimizes A e U from hm)
  obtain ⟨W,hw,hf,hw'⟩ := hc _ (hv.sup hy)
  have h₀ (m : ℕ) : Efficient A e (B^m*W) := by
    induction m with
    | zero => simpa using (show Efficient A e W from hw')
    | succ m ih =>
      have hv' := ((show «Y» ≤ V ⊔ «Y» from le_sup_right).trans hw).trans (le_powers hb' W m)
      have hh := ht _ hv' ((hb.pow m).mul hf) ih
      rw [sup_eq_right.mpr (le_inc hb' _)] at hh
      rw [pow_succ',mul_assoc]
      exact hh
  exact ⟨W,hf,le_trans le_sup_left hw,fun m =>
    (show finrank k ↥(A*(B^m*W)) ≤ _ from h₀ m).trans (Nat.add_le_add_left he _)⟩
theorem Cost.growth (h : Cost A d) (ha : A.FG) (ha' : (1 : L) ∈ A) : Growth A d := by
  refine ⟨ha,ha',?_⟩
  intro V hv
  obtain ⟨W,hf,hw,he⟩ := h.stable ha ha' ha ha' hv
  refine ⟨finrank k W,?_⟩
  have hh (m : ℕ) : finrank k ↥(A^m*W) ≤ m*d+finrank k W := by
    induction m with
    | zero => rw [pow_zero,one_mul,Nat.zero_mul,Nat.zero_add]
    | succ m ih =>
      rw [pow_succ',mul_assoc,Nat.succ_mul]
      have hme := he m
      unfold Efficient at hme
      omega
  intro m
  let := Module.Finite.iff_fg.mpr ((ha.pow m).mul hf)
  apply le_trans _ (hh m)
  exact finrank_mono (mul_le.mpr (fun _ hx _ hy => mul_mem_mul hx (hw hy)))
theorem Growth.mul {e : ℕ} (h : Growth A d) (g : Growth B e) : Growth (A*B) (d+e) := by
  apply Cost.growth _ (h.finite.mul g.finite) (by simpa only [one_mul] using mul_mem_mul h.unit g.unit)
  intro V hv
  obtain ⟨W,hf,hw,he⟩ := h.cost.stable h.finite h.unit g.finite g.unit hv
  obtain ⟨m,hm⟩ := g.step hf
  refine ⟨B^m*W,hw.trans (le_powers g.unit _ _),(g.finite.pow m).mul hf,?_⟩
  have hh := he (m+1)
  unfold Efficient at hh
  rw [pow_succ',mul_assoc] at hh
  rw [mul_assoc]
  omega
end Iris71.Height
end
end

/- IrisCurveUpper -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry
open Atlas71 (Cover pow_inc cover_from_ratios)
variable {k E σ : Type} [Field k] [Field E] [Algebra k E] [Finite σ] [Infinite k]
variable {J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k →ₐ[k] E}
variable {U : Submodule k (MvPolynomial σ k)} {d : ℕ}
theorem degree_growth (hf : ∀ x, x ∈ J ↔ f x = 0) (hd : dim J ≤ 1)
    (hc : Cover ((standard σ k).map f.toLinearMap)) (hu : Good U) (he : mixed J [U] = d) :
    Growth (U.map f.toLinearMap) d := by
  let A := (standard σ k).map f.toLinearMap
  let B := U.map f.toLinearMap
  have hA := standard_good σ k
  have h₁ : (1:E) ∈ A := ⟨1,hA.1,map_one f⟩
  have h₂ : (1:E) ∈ B := ⟨1,hu.1,map_one f⟩
  have ha : A.FG := (Module.Finite.iff_fg.mp hA.2).map _
  have hb : B.FG := (Module.Finite.iff_fg.mp hu.2).map _
  obtain ⟨t,ht⟩ := diff_at hu hd
  have hh (n m : ℕ) : col J (standard σ k ^ n * U^m) = finrank k ↥(A^n * B^m) := by
    let := ((hA.pow n).mul (hu.pow m)).2
    rw [col_map hf,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
  have he' : symbol J [U] = d := by unfold mixed at he;exact_mod_cast he
  apply Cost.growth _ hb h₂
  intro V hv
  let := Module.Finite.iff_fg.mpr hv
  obtain ⟨r,c,hc,hV⟩ := hc.clear V
  let W := A^(r+t)*B^t
  let ZZ := span k {c⁻¹}
  have hy : ZZ.FG := fg_span_singleton _
  have hw : W.FG := (ha.pow _).mul (hb.pow _)
  refine ⟨ZZ*W,?_,hy.mul hw,?_⟩
  · intro x hx
    have hs : c*x ∈ A^(r+t) := pow_inc h₁ (Nat.le_add_right _ _) (hV x hx)
    have hbt : (1:E) ∈ B^t := by simpa using B.pow_mem_pow h₂ t
    have hh : c*x ∈ W := by simpa using mul_mem_mul hs hbt
    simpa only [inv_mul_cancel_left₀ hc] using
      mul_mem_mul (show c⁻¹ ∈ ZZ from mem_span_singleton_self _) hh
  · change finrank k ↥(B*(ZZ*W)) ≤ _
    unfold ZZ
    rw [mul_left_comm B,translate_rank (inv_ne_zero hc),translate_rank (inv_ne_zero hc)]
    have h := ht (r+t) (Nat.le_add_left _ _) t le_rfl
    rw [hh,hh,he',pow_succ' B,mul_left_comm (A^(r+t)) B] at h
    unfold W
    omega
end Iris71.Height
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Atlas71 (Cover pow_inc cover_from_ratios)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E] {f : R →ₐ[Ω] E}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
theorem Fibre.cover (hf : Fibre J f) : Cover ((standard (Fin 5) Ω).map f.toLinearMap) := by
  let v := ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)]
  let g := aeval (R:=Generic 1) v
  have hh : (g.restrictScalars Ω).comp (generic slotsS Ω) = f := by
    ext i
    rw [AlgHom.comp_apply]
    obtain ⟨j,rfl⟩ := slotsS.surjective i
    cases j with
    | inl j =>
      change g (generic slotsS Ω _) = _
      rw [generic_left]
      unfold g
      rw [MvPolynomial.aeval_X]
      fin_cases j <;> rfl
    | inr j =>
      change g (generic slotsS Ω (seedPoly slotsS Ω j)) = _
      rw [generic_right,g.commutes,Subsingleton.elim j (0:Fin 1)]
      exact hf.seed.symm
  have he (x : R) : g (generic slotsS Ω x) = f x := DFunLike.congr_fun hh x
  apply cover_from_ratios
  intro x
  obtain ⟨p,hp⟩ := hf.full x
  obtain ⟨a,b,ha,hb⟩ := generic_cover slotsS p
  have hc : f b ≠ 0 := by rw [← he];exact (hb.map g).ne_zero
  have hd : f b*x = f a := by
    rw [← he,← he,ha,map_mul,show g p = x from hp,mul_comm]
  refine ⟨a.totalDegree+b.totalDegree,f b,hc,?_,?_⟩
  · rw [← Submodule.map_pow,standard_pow]
    exact ⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_left _ _),rfl⟩
  · rw [hd,← Submodule.map_pow,standard_pow]
    exact ⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_right _ _),rfl⟩
end Iris71.Geo
end
end

/- IrisSpecialTransfer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi
open MvPolynomial (aeval)
variable {k D E F R ι : Type} [Field k] [Field D] [Field E] [Field F]
variable [CommRing R] [Algebra k R] [Algebra k E] [Algebra k D] [Algebra k F]
variable [Algebra D F] [IsScalarTower k D F] [Algebra (Param k ι) E] [IsScalarTower k (Param k ι) E]
variable {u : ι → R} {f : R →ₐ[k] E} {g : R →ₐ[k] F} {V : Submodule D F}
theorem seed_action (hv : ∀ i, ∀ y ∈ V, g (u i)*y ∈ V)
    (b : MvPolynomial ι k) (y : F) (hy : y ∈ V) :
    g (aeval u b)*y ∈ V := by
  induction b using MvPolynomial.induction_on generalizing y with
  | C a =>
    rw [MvPolynomial.aeval_C,g.commutes,IsScalarTower.algebraMap_apply k D F,← Algebra.smul_def]
    exact V.smul_mem _ hy
  | add b c hb hc =>
    rw [map_add,map_add,add_mul]
    exact V.add_mem (hb y hy) (hc y hy)
  | mul_X b i hb =>
    rw [map_mul,map_mul,MvPolynomial.aeval_X,mul_assoc]
    exact hb _ (hv _ _ hy)
theorem seed_scalar (hf : ∀ i, f (u i) = algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
    (b : MvPolynomial ι k) :
    f (aeval u b) = algebraMap (Param k ι) E (coeffMap k ι b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C,f.commutes,show MvPolynomial.C a =
      algebraMap k (MvPolynomial ι k) a from rfl, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  | add b c hb hc => rw [map_add,map_add,hb,hc,map_add,map_add]
  | mul_X b i hb => rw [map_mul,map_mul,MvPolynomial.aeval_X,hb,hf,map_mul,map_mul]
theorem seed_ne (hf : ∀ i, f (u i) = algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
    {b : MvPolynomial ι k} (hb : b ≠ 0) :
    f (aeval u b) ≠ 0 := by
  rw [seed_scalar hf]
  exact (map_ne_zero_iff _ (algebraMap (Param k ι) E).injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb)
theorem seed_clear (hf : ∀ i, f (u i) = algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
    (hv : ∀ i, ∀ y ∈ V, g (u i)*y ∈ V)
    {A : Set R} (ha : ∀ a ∈ A, g a ∈ V)
    {z : E} (hz : z ∈ span (Param k ι) (f '' A)) :
    ∃ b : MvPolynomial ι k, b ≠ 0 ∧ ∃ a : R, g a ∈ V ∧ f (aeval u b)*z = f a := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha',rfl⟩ := hx
    exact ⟨1,one_ne_zero,a,ha a ha',by simp⟩
  | zero => exact ⟨1,one_ne_zero,0,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,hb,a,ha,he⟩ := hx
    obtain ⟨d,hd,c,hc,he'⟩ := hy
    refine ⟨b*d,mul_ne_zero hb hd,aeval u d*a+aeval u b*c,?_,?_⟩
    · rw [map_add,map_mul,map_mul]
      exact V.add_mem (seed_action hv d _ ha) (seed_action hv b _ hc)
    rw [map_mul,map_mul,map_add,map_mul,map_mul,← he,← he']
    ring
  | smul x z _ hz =>
    obtain ⟨b,hb,a,ha,he⟩ := hz
    obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) x
    have hq' := nonZeroDivisors.ne_zero hq
    refine ⟨b*q,mul_ne_zero hb hq',aeval u p*a,?_,?_⟩
    · rw [map_mul]
      exact seed_action hv p _ ha
    change f (aeval u (b*q)) * ((coeffMap k ι p / coeffMap k ι q) • z) = _
    rw [map_mul,map_mul,map_mul,Algebra.smul_def,map_div₀,← seed_scalar hf,
      ← seed_scalar hf,← he]
    have hn := seed_ne hf hq'
    field_simp
theorem transfer (hf : ∀ i, f (u i) = algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
    (hg : ∀ x : R, f x = 0 ↔ g x = 0) (hv : ∀ i, ∀ y ∈ V, g (u i)*y ∈ V)
    [Module.Finite D V] {A : Set R} (ha : ∀ a ∈ A, g a ∈ V)
    {w : R} (hw : f w ∈ span (Param k ι) (f '' A)) : g w ∈ V := by
  obtain ⟨b,hb,a,ha,he⟩ := seed_clear hf hv ha hw
  have hn : g (aeval u b) ≠ 0 := fun h => seed_ne hf hb ((hg _).mpr h)
  have he' : g (aeval u b)*g w = g a := by
    rw [← map_mul,← sub_eq_zero,← map_sub,← hg,map_sub,map_mul,he,sub_self]
  have hm : span D {g (aeval u b)}*V ≤ V := by
    intro z hz
    obtain ⟨v,hv',rfl⟩ := mem_span_singleton_mul.mp hz
    exact seed_action hv _ _ hv'
  have ht := Submodule.eq_of_le_of_finrank_eq hm (translate_rank hn V)
  have hh : g (aeval u b)*g w ∈ span D {g (aeval u b)}*V := by rw [ht,he'];exact ha
  obtain ⟨v,hv',he''⟩ := mem_span_singleton_mul.mp hh
  rwa [← mul_left_cancel₀ hn he'']
end Iris71.Height
end
end

/- IrisSpecialOrigin -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {A U V : Submodule k E} {d : ℕ}
structure Origin (A : Submodule k E) (d : ℕ) (V : Submodule k E) : Prop where
  finite : V.FG
  unit : (1:E) ∈ V
  step : Efficient A d V
theorem Growth.origin (g : Growth A d) :
    ∃ e ≤ d, ∃ V, Origin A e V ∧
      (∀ U : Submodule k E, U.FG → (1:E) ∈ U → finrank k U+e ≤ finrank k ↥(A*U)) ∧
      (∀ U, Origin A e U → finrank k V ≤ finrank k U) := by
  classical
  let P (e : ℕ) := ∃ V, Origin A e V
  have h : P d := by
    obtain ⟨V,h₁,hV,he⟩ := g.cost _ (fg_span_singleton (R:=k) (1:E))
    exact ⟨V,hV,h₁ (mem_span_singleton_self _),he⟩
  have hP : ∃ e, P e := ⟨_,h⟩
  let e := Nat.find hP
  have hj : P e := Nat.find_spec hP
  let R (n : ℕ) := ∃ V, Origin A e V ∧ finrank k V = n
  have hR : ∃ n, R n := by
    obtain ⟨V,hV⟩ := hj
    exact ⟨_,V,hV,rfl⟩
  obtain ⟨V,hV,hv⟩ := Nat.find_spec hR
  refine ⟨e,Nat.find_min' hP h,V,hV,?_,?_⟩
  · intro U hu h₁
    let n := finrank k ↥(A*U) - finrank k U
    have hn : P n := ⟨U,hu,h₁,by unfold Efficient n;omega⟩
    have he : e ≤ n := Nat.find_min' hP hn
    have h₀ := dim_inc g.finite g.unit hu
    unfold n at he
    omega
  · intro U hU
    rw [hv]
    exact Nat.find_min' hR ⟨U,hU,rfl⟩
theorem Growth.closed (g : Growth A d) :
    ∃ V, Origin A d V ∧ V*V ≤ V := by
  obtain ⟨e,he,V,hV,h₁,h₂⟩ := g.origin
  have hv := hV.step
  unfold Efficient at hv
  let := Module.Finite.iff_fg.mpr hV.finite
  refine ⟨V,⟨hV.finite,hV.unit,by unfold Efficient;omega⟩,mul_le.mpr ?_⟩
  intro x hx y hy
  by_cases h : x = 0
  · simp [h]
  let W := span k {x⁻¹}*V
  have hw : W.FG := (fg_span_singleton _).mul hV.finite
  have hw' : (1:E) ∈ W := mem_span_singleton_mul.mpr ⟨x,hx,inv_mul_cancel₀ h⟩
  have hu := h₁ (V ⊔ W) (hV.finite.sup hw) (mem_sup_left hV.unit)
  have hj : Efficient A e W := hV.step.translate (inv_ne_zero h)
  unfold Efficient at hj
  have hI : Origin A e (V ⊓ W) := by
    refine ⟨FG.of_finite,⟨hV.unit,hw'⟩,?_⟩
    have ht := submodular g.finite hV.finite hw
    let := Module.Finite.iff_fg.mpr hw
    have hh := finrank_sup_add_finrank_inf_eq V W
    unfold Efficient
    omega
  have hi : V ⊓ W = V := Submodule.eq_of_le_of_finrank_le inf_le_left (h₂ _ hI)
  have hy' : y ∈ V ⊓ W := hi.symm ▸ hy
  obtain ⟨z,hz,hzy⟩ := mem_span_singleton_mul.mp hy'.2
  rw [← hzy,mul_inv_cancel_left₀ h]
  exact hz
end Iris71.Height
end
end

/- IrisSpecialSlope -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {A U V W : Submodule k E} {d m n : ℕ} {s : E}
def pencil (k : Type) [Field k] [Algebra k E] (s : E) : Submodule k E :=
  1 ⊔ span k {s}
theorem pencil_fg (k : Type) [Field k] [Algebra k E] (s : E) : (pencil k s).FG := by
  rw [pencil,Submodule.one_eq_span]
  exact (fg_span_singleton _).sup (fg_span_singleton _)
theorem pencil_unit (k : Type) [Field k] [Algebra k E] (s : E) : (1:E) ∈ pencil k s :=
  mem_sup_left (Submodule.mem_one.mpr ⟨1,map_one _⟩)
theorem pencil_mem (k : Type) [Field k] [Algebra k E] (s : E) : s ∈ pencil k s :=
  mem_sup_right (mem_span_singleton_self _)
theorem pencil_mul (s : E) (V : Submodule k E) :
    pencil k s*V = V ⊔ span k {s}*V := by rw [pencil,Submodule.sup_mul,one_mul]
theorem pencil_next (s : E) (V : Submodule k E) (m : ℕ) :
    pencil k s^(m+1)*V = V ⊔ span k {s}*(pencil k s^m * V) := by
  induction m with
  | zero => rw [pow_zero,one_mul,pow_one,pencil_mul]
  | succ m ih =>
    rw [pow_succ' _ (m+1),mul_assoc,pencil_mul]
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      conv_lhs => rw [ih]
      exact sup_le_sup le_rfl (mul_le.mpr fun _ hx _ hy =>
        mul_mem_mul hx (by rw [pow_succ',mul_assoc];exact le_inc (pencil_unit _ _) _ hy))
    exact sup_le_sup (le_powers (pencil_unit _ _) _ _) le_rfl
theorem pencil_strict (hx : Transcendental k s) (hV : V.FG) (hv : (1:E) ∈ V) :
    ¬ span k {s}*V ≤ V := by
  intro h
  have ht (i : ℕ) : s^i ∈ V := by
    induction i with
    | zero => simpa using hv
    | succ i ih =>
      rw [pow_succ']
      exact h (mul_mem_mul (mem_span_singleton_self _) ih)
  let := Module.Finite.iff_fg.mpr hV
  have hi := Descent.powers hx (finrank k V+1)
  have hh : span k (Set.range (fun i : Fin (finrank k V+1) => s^i.val)) ≤ V :=
    span_le.mpr fun _ ⟨i,h⟩ => h ▸ ht i.val
  have hq := finrank_mono hh
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hq
  omega
theorem closed_rank (hx : Transcendental k s) (g : Growth (pencil k s) n)
    (hV : V.FG) (hv : (1:E) ∈ V) (hm : V*V ≤ V) : finrank k V ≤ n := by
  let S := pencil k s
  obtain ⟨m,h⟩ := g.step hV
  let W := S^m*V
  have hw : W.FG := (g.finite.pow _).mul hV
  have hh : span k {s}*W ≤ S*W :=
    mul_le.mpr fun _ hx _ hy => mul_mem_mul (mem_sup_right hx) hy
  let := Module.Finite.iff_fg.mpr hw
  let := Module.Finite.iff_fg.mpr (g.finite.mul hw)
  have hs : ¬ V ≤ span k {s}*W := by
    intro hi
    have ht : S*W = span k {s}*W := by
      unfold W S
      rw [← mul_assoc,← pow_succ',pencil_next]
      exact sup_eq_right.mpr hi
    have he : W = S*W := Submodule.eq_of_le_of_finrank_eq
      (le_inc g.unit W) (by rw [ht,translate_rank hx.ne_zero])
    have hu : (1:E) ∈ W := le_powers g.unit V m hv
    exact pencil_strict hx hw hu (ht.symm.trans he.symm).le
  have hi : V ⊓ (span k {s}*W) = ⊥ := by
    by_contra hn
    obtain ⟨x,hx',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hxv : span k {x}*V ≤ V := by
      apply le_trans _ hm
      have ht : span k {x} ≤ V := by rw [span_singleton_le_iff_mem];exact hx'.1
      exact mul_le.mpr fun _ ha _ hb => mul_mem_mul (ht ha) hb
    let := Module.Finite.iff_fg.mpr hV
    have he := Submodule.eq_of_le_of_finrank_eq hxv (translate_rank hne V)
    apply hs
    conv_lhs => rw [← he]
    have ht : span k {x} ≤ span k {s}*W := by rw [span_singleton_le_iff_mem];exact hx'.2
    have hm' : W*V ≤ W := by
      unfold W
      rw [mul_assoc]
      exact mul_le.mpr fun _ ha _ hb => mul_mem_mul ha (hm hb)
    calc
      _ ≤ (span k {s}*W)*V := mul_le.mpr fun _ ha _ hb => mul_mem_mul (ht ha) hb
      _ ≤ _ := by rw [mul_assoc];exact mul_le.mpr fun _ ha _ hb => mul_mem_mul ha (hm' hb)
  let := Module.Finite.iff_fg.mpr hV
  let := Module.Finite.iff_fg.mpr ((fg_span_singleton s).mul hw)
  have he := finrank_sup_add_finrank_inf_eq V (span k {s}*W)
  rw [hi,finrank_bot,add_zero,translate_rank hx.ne_zero] at he
  change finrank k ↥(S*W) ≤ finrank k W+n at h
  have h₁ : V ⊔ span k {s}*W ≤ S*W := sup_le
    ((le_powers g.unit V m).trans (le_inc g.unit W)) hh
  have h₂ := finrank_mono h₁
  omega
theorem Growth.rank (g : Growth A d) (hx : Transcendental k s)
    (gs : Growth (pencil k s) n) : finrank k A ≤ n+d := by
  obtain ⟨V,hV,hm⟩ := g.closed
  have ht := closed_rank hx gs hV.finite hV.unit hm
  let := Module.Finite.iff_fg.mpr (g.finite.mul hV.finite)
  have ha : A ≤ A*V := by rw [mul_comm];exact le_inc hV.unit A
  exact (finrank_mono ha).trans (hV.step.trans (Nat.add_le_add_right ht d))
end Iris71.Height
end
end

/- IrisCurveTower -/
section
noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Height
open Module Submodule
variable {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
variable {A U : Submodule k E} {V : Submodule k L} {d n : ℕ}
theorem product_finrank (f : E →ₐ[k] L) (u : U.FG) (b : Fin n → L) :
    finrank k ↥(U.map f.toLinearMap * span k (Set.range b)) ≤ finrank k U*n := by
  let := Module.Finite.iff_fg.mpr u
  let a := Module.finBasis k U
  let q := fun i => (a i).val
  have he : span k (Set.range q) = U := by
    have ht : Set.range q = U.subtype '' Set.range a := by
      rw [← Set.range_comp];rfl
    rw [ht,← Submodule.map_span,a.span_eq,Submodule.map_top,U.range_subtype]
  let g := fun i : Fin (finrank k U) × Fin n => f (q i.1) * b i.2
  have hs : U.map f.toLinearMap * span k (Set.range b) ≤ span k (Set.range g) := by
    have hq := congrArg (fun W : Submodule k E => W.map f.toLinearMap) he
    change (span k (Set.range q)).map f.toLinearMap = U.map f.toLinearMap at hq
    rw [← hq,Submodule.map_span,← Set.range_comp,span_mul_span]
    apply span_mono
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  let := Module.Finite.iff_fg.mpr (fg_span (R:=k) (Set.finite_range g))
  apply (finrank_mono hs).trans
  apply (finrank_span_le_ncard _ (Set.finite_range g)).trans
  simpa [Nat.card_prod] using Finite.card_range_le g
variable [Algebra E L] [IsScalarTower k E L]
theorem basis_cover (b : Basis (Fin n) E L) (hv : V.FG) :
    ∃ U : Submodule k E, U.FG ∧ V ≤ U.map (IsScalarTower.toAlgHom k E L).toLinearMap *
      span k (Set.range b) := by
  let f := IsScalarTower.toAlgHom k E L
  induction V,hv using Submodule.fg_induction with
  | singleton x =>
    let q := fun i => b.repr x i
    refine ⟨span k (Set.range q),fg_span (Set.finite_range q),?_⟩
    rw [span_singleton_le_iff_mem,← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact mul_mem_mul (show algebraMap E L (b.repr x i) ∈ (span k (Set.range q)).map f.toLinearMap
      from ⟨q i,subset_span (Set.mem_range_self _),rfl⟩) (subset_span (Set.mem_range_self _))
  | sup A B ha hb ia ib =>
    obtain ⟨U,hu,h₁⟩ := ia
    obtain ⟨W,hw,h₂⟩ := ib
    exact ⟨U ⊔ W,hu.sup hw,by rw [Submodule.map_sup,Submodule.sup_mul]; exact sup_le_sup h₁ h₂⟩
theorem Growth.extend [Module.Finite E L] (h : Growth A d) :
    Growth (A.map (IsScalarTower.toAlgHom k E L).toLinearMap) (d*finrank E L) := by
  let f := IsScalarTower.toAlgHom k E L
  let b := Module.finBasis E L
  refine ⟨h.finite.map _,⟨1,h.unit,map_one f⟩,?_⟩
  intro V hv
  obtain ⟨U,hu,hs⟩ := basis_cover b hv
  obtain ⟨r,hr⟩ := h.bound U hu
  refine ⟨r*finrank E L,?_⟩
  intro m
  have he : (A.map f.toLinearMap)^m * V ≤
      (A^m * U).map f.toLinearMap * span k (Set.range b) := by
    rw [Submodule.map_mul,Submodule.map_pow,mul_assoc]
    exact mul_le.mpr fun _ ha _ hv => mul_mem_mul ha (hs hv)
  have hU := (h.finite.pow m).mul hu
  let := Module.Finite.iff_fg.mpr ((hU.map f.toLinearMap).mul (fg_span (R:=k) (Set.finite_range b)))
  exact (finrank_mono he).trans ((product_finrank f hU b).trans
    ((Nat.mul_le_mul_right (finrank E L) (hr m)).trans (by rw [Nat.add_mul,Nat.mul_assoc])))
end Iris71.Height
end
end

/- IrisCurveConj -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E L D : Type} [Field k] [Field E] [Field L] [Field D] [Algebra k E] [Algebra k L]
variable {A : Submodule k E} {d n : ℕ}
theorem Growth.one : Growth (1 : Submodule k E) 0 := by
  refine ⟨?_,Submodule.mem_one.mpr ⟨1,map_one _⟩,?_⟩
  · rw [Submodule.one_eq_span];exact fg_span_singleton _
  · intro U _
    exact ⟨finrank k U,fun m => by rw [one_pow,one_mul,Nat.mul_zero,Nat.zero_add]⟩
variable {ι : Type} {V : ι → Submodule k E}
theorem Growth.prod (s : Finset ι) (h : ∀ i, Growth (V i) d) :
    Growth (∏ i ∈ s, V i) (s.card*d) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty,Finset.card_empty,Nat.zero_mul];exact Growth.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
    exact (h i).mul ih
theorem prod_mem (s : Finset ι) {v : ι → E} (h : ∀ i, v i ∈ V i) :
    ∏ i ∈ s, v i ∈ ∏ i ∈ s, V i := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty,Finset.prod_empty];exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact mul_mem_mul (h i) ih
theorem det_mem [Fintype ι] [DecidableEq ι] {M : Matrix ι ι E} (h : ∀ i j, M i j ∈ V i) :
    M.det ∈ ∏ i, V i := by
  rw [← Matrix.det_transpose M,Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem _ (fun i => h i (σ i))) _
variable [Algebra k D] [Algebra D E] [Algebra D L] [IsScalarTower k D E] [IsScalarTower k D L]
variable [Module.Finite D E] [Module.Finite D L]
theorem Growth.conjugate (h : Growth A d) (f : E →ₐ[D] L) :
    Growth (A.map (f.restrictScalars k).toLinearMap)
      (d*(finrank D L / finrank D E)) := by
  let : Algebra E L := f.toAlgebra
  let : IsScalarTower D E L := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun x =>
    ((f.restrictScalars k).commutes x).symm
  let : Module.Finite E L := Module.Finite.of_restrictScalars_finite D E L
  rw [← finrank_mul_finrank D E L,Nat.mul_div_cancel_left _ finrank_pos]
  exact h.extend
theorem Growth.conjugate_product [Fintype ι] (h : Growth A d) (f : ι → E →ₐ[D] L) :
    Growth (∏ i, A.map ((f i).restrictScalars k).toLinearMap)
      (Fintype.card ι*(d*(finrank D L / finrank D E))) := by
  simpa only [Finset.card_univ] using
    Growth.prod Finset.univ (fun i => h.conjugate (f i))
end Iris71.Height
end
end

/- IrisSpecialImage -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
variable {A U V W «Z» : Submodule k E} {d m n : ℕ} {s : E} {φ : E →ₗ[k] F}
theorem Growth.pow (g : Growth A d) (m : ℕ) : Growth (A^m) (m*d) := by
  induction m with
  | zero => rw [pow_zero,Nat.zero_mul];exact Growth.one
  | succ m ih => rw [pow_succ,Nat.succ_mul];exact ih.mul g
theorem image_nullity (φ : E →ₗ[k] F) (hu : U.FG) :
    finrank k ↥(U.map φ) + finrank k ↥(U ⊓ LinearMap.ker φ) = finrank k U := by
  let := Module.Finite.iff_fg.mpr hu
  have hh := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict U)
  rw [LinearMap.range_domRestrict] at hh
  have he := (Submodule.equivMapOfInjective U.subtype U.subtype_injective
    (LinearMap.ker (φ.domRestrict U))).finrank_eq
  have hk : (LinearMap.ker (φ.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker φ := by
    change ((LinearMap.ker φ).comap U.subtype).map U.subtype = _
    rw [Submodule.map_comap_eq,U.range_subtype,inf_comm]
  rw [hk] at he
  rwa [← he]
theorem image_compare (φ : E →ₗ[k] F) (hu : U.FG) (hv : V.FG) (hl : U ≤ V) :
    finrank k ↥(V.map φ) + finrank k U ≤ finrank k ↥(U.map φ) + finrank k V := by
  let := Module.Finite.iff_fg.mpr hv
  have hi : U ⊓ LinearMap.ker φ ≤ V ⊓ LinearMap.ker φ := inf_le_inf hl le_rfl
  have h := finrank_mono hi
  have h₁ := image_nullity φ hu
  have h₂ := image_nullity φ hv
  omega
theorem image_gap (hw : W.FG) (hz : «Z».FG) (ha : A.FG)
    (h₁ : W ≤ A) (h₂ : «Z» ≤ A) (h₃ : «Z» ≤ LinearMap.ker φ)
    (h₄ : finrank k A ≤ finrank k «Z» + finrank k W) :
    finrank k ↥(A.map φ) ≤ finrank k ↥(W.map φ) + finrank k ↥(W ⊓ «Z») := by
  have hi := image_compare φ (hw.sup hz) ha (sup_le h₁ h₂)
  have hz' : «Z».map φ = ⊥ := by
    apply bot_unique
    rintro _ ⟨z,hz,rfl⟩
    exact (show φ z = 0 from h₃ hz)
  rw [Submodule.map_sup,hz',sup_bot_eq] at hi
  let := Module.Finite.iff_fg.mpr hw
  let := Module.Finite.iff_fg.mpr hz
  have hh := finrank_sup_add_finrank_inf_eq W «Z»
  rw [inf_comm W «Z»] at hh
  rw [inf_comm W «Z»]
  omega
variable {f : E} {M : Submodule k E}
theorem pow_inside (hl : A*M ≤ M) (h : V ≤ M) (m : ℕ) : A^m*V ≤ M := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact mul_le.mpr fun _ ha _ hx => hl (mul_mem_mul ha (ih hx))
theorem Growth.image (g : Growth A n) (hf : f ≠ 0) (hf' : f ∈ A)
    (hl : A*M ≤ M) (hk : span k {f}*M ≤ LinearMap.ker φ)
    (hw : W.FG) (hw' : W ≤ M) (hn : n ≤ finrank k W)
    (hv : V.FG) (hv' : V ≤ M) (he : V.map φ = ⊤) :
    finrank k F ≤ finrank k ↥(W.map φ) + finrank k ↥(W ⊓ (span k {f}*M)) := by
  obtain ⟨m,hm⟩ := g.step (hw.sup hv)
  let B := A^m*(W ⊔ V)
  have hb : B.FG := (g.finite.pow _).mul (hw.sup hv)
  have hi : W ⊔ V ≤ A*B := (le_powers g.unit _ m).trans (le_inc g.unit B)
  have hi' : (A*B).map φ = ⊤ :=
    top_unique (he.symm.le.trans (Submodule.map_mono (le_trans le_sup_right hi)))
  have hB : B ≤ M := pow_inside hl (sup_le hw' hv') _
  have hZ : span k {f}*B ≤ span k {f}*M :=
    mul_le.mpr fun _ ha _ hx => mul_mem_mul ha (hB hx)
  have hf₁ : span k {f} ≤ A := by rwa [span_singleton_le_iff_mem]
  have hf₂ : span k {f}*B ≤ A*B := mul_le.mpr fun _ ha _ hx => mul_mem_mul (hf₁ ha) hx
  have hh := image_gap hw ((fg_span_singleton f).mul hb) (g.finite.mul hb)
    (le_trans le_sup_left hi) hf₂ (hZ.trans hk)
    (by rw [translate_rank hf];exact hm.trans (Nat.add_le_add_left hn _))
  rw [hi',finrank_top] at hh
  let := Module.Finite.iff_fg.mpr hw
  exact hh.trans (Nat.add_le_add_left (finrank_mono (inf_le_inf le_rfl hZ)) _)
end Iris71.Height
end
end

/- IrisSpecialMask -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {A S U V W T M : Submodule k E} {d m n : ℕ} {s : E}
theorem prod_mono (h : U ≤ V) (h' : W ≤ T) : U*W ≤ V*T :=
  mul_le.mpr fun _ hx _ hy => mul_mem_mul (h hx) (h' hy)
theorem pow_increase (h : (1:E) ∈ S) (hl : m ≤ n) : S^m ≤ S^n := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pow_add,mul_comm]
  exact le_powers h _ _
theorem Growth.mask (g : Growth A d) (hT : T.FG) (hv : V.FG) (h₁ : (1:E) ∈ V)
    (h : T*V ≤ A*V) : Growth (A ⊔ T) d := by
  have hm (m : ℕ) : (A ⊔ T)^m * V = A^m * V := by
    induction m with
    | zero => rw [pow_zero,pow_zero]
    | succ m ih =>
      rw [pow_succ',mul_assoc,ih,mul_left_comm (A ⊔ T),Submodule.sup_mul,sup_eq_left.mpr h,
        ← mul_assoc,← pow_succ]
  refine ⟨g.finite.sup hT,mem_sup_left g.unit,?_⟩
  intro U hu
  obtain ⟨b,hb⟩ := g.bound _ (hv.mul hu)
  refine ⟨b,?_⟩
  intro m
  have hh : (A ⊔ T)^m*U ≤ A^m*(V*U) := by
    rw [← mul_assoc,← hm,mul_assoc]
    exact prod_mono le_rfl (le_inc h₁ _)
  let := Module.Finite.iff_fg.mpr ((g.finite.pow m).mul (hv.mul hu))
  exact (finrank_mono hh).trans (hb m)
theorem stable_rec (h₁ : (1:E) ∈ S) (h : S*T ≤ T ⊔ A) (n : ℕ) :
    S^n*T ≤ T ⊔ S^n*A := by
  induction n with
  | zero => rw [pow_zero,one_mul];exact le_sup_left
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    refine le_trans (prod_mono le_rfl ih) ?_
    rw [Submodule.mul_sup]
    exact sup_le (h.trans (sup_le_sup le_rfl ((le_powers h₁ A n).trans (le_inc h₁ _)))) le_sup_right
theorem Growth.stabilize (g : Growth A d) (hT : T.FG) (hv : V.FG) (h₁ : (1:E) ∈ V)
    (hs : (1:E) ∈ S) (hs' : S.FG) (h : S*T ≤ T ⊔ A) (hb : T*V ≤ S^n*(A*V)) :
    Growth (A ⊔ T) d := by
  apply g.mask hT ((hs'.pow n).mul hv) (le_powers hs V n h₁)
  rw [mul_left_comm,← mul_assoc,mul_left_comm A]
  refine le_trans (prod_mono (stable_rec hs h n) le_rfl) ?_
  rw [Submodule.sup_mul,mul_assoc]
  exact sup_le hb le_rfl
def Covered (S B V : Submodule k E) (x : E) : Prop :=
  ∃ n : ℕ, ∀ y ∈ V, x*y ∈ S^n * B
theorem cover_finite (h₁ : (1:E) ∈ S) (ht : T.FG) (h : ∀ x ∈ T, Covered S U V x) :
    ∃ n : ℕ, T*V ≤ S^n*U := by
  induction T,ht using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨m,hm⟩ := h x (mem_span_singleton_self x)
    refine ⟨m,?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_span_singleton_mul.mp hz
    exact hm y hy
  | sup T W hT hW ih ih' =>
    obtain ⟨m,hm⟩ := ih fun x hx => h x (mem_sup_left hx)
    obtain ⟨n,hn⟩ := ih' fun x hx => h x (mem_sup_right hx)
    rw [Submodule.sup_mul]
    exact ⟨m+n,sup_le (hm.trans (prod_mono (pow_increase h₁ (Nat.le_add_right m n)) le_rfl))
      (hn.trans (prod_mono (pow_increase h₁ (Nat.le_add_left n m)) le_rfl))⟩
def room (S B V : Submodule k E) (h₁ : (1:E) ∈ S) : Submodule k E where
  carrier := {x | Covered S B V x}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    refine ⟨m+n,?_⟩
    intro z hz
    rw [add_mul]
    exact add_mem (prod_mono (pow_increase h₁ (Nat.le_add_right m n)) le_rfl (hx z hz))
      (prod_mono (pow_increase h₁ (Nat.le_add_left n m)) le_rfl (hy z hz))
  smul_mem' := by
    rintro c x ⟨m,hx⟩
    exact ⟨m,fun z hz => by rw [smul_mul_assoc];exact smul_mem _ _ (hx z hz)⟩
theorem room_stable (hs : (1:E) ∈ S) (B V : Submodule k E) :
    S * room S B V hs ≤ room S B V hs := by
  apply mul_le.mpr
  rintro x hx y ⟨m,hy⟩
  refine ⟨m+1,?_⟩
  intro z hz
  rw [mul_assoc,pow_succ',mul_assoc]
  exact mul_mem_mul hx (hy _ hz)
end Iris71.Height
end
end

/- IrisSpecialShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Iris71.Descent
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {U : Submodule k E} {p n : ℕ} {s : E}
theorem seg_first (k : Type) [Field k] [Algebra k E] (s : E) :
    seg k s 1 = 1 := by
  rw [Submodule.one_eq_span]
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    rw [Subsingleton.elim i (0:Fin 1)]
    exact pow_zero s ▸ mem_span_singleton_self _
  · rw [span_singleton_le_iff_mem];exact seg_one k s (by decide)
theorem shift (k : Type) [Field k] [Algebra k E] (s : E) (p : ℕ) :
    pencil k s * seg k s p ≤ seg k s (p+1) := by
  rw [pencil_mul]
  apply sup_le (seg_monotone (by omega))
  unfold seg
  rw [span_mul_span,span_le]
  rintro _ ⟨a,ha,_,⟨j,rfl⟩,rfl⟩
  rw [Set.mem_singleton_iff] at ha
  subst a
  change s*s^j.val ∈ seg k s (p+1)
  rw [← pow_succ']
  exact seg_mem k s (Nat.succ_lt_succ j.isLt)
theorem pencil_pow (k : Type) [Field k] [Algebra k E] (s : E) (m : ℕ) :
    pencil k s^m = seg k s (m+1) := by
  apply le_antisymm
  · induction m with
    | zero => rw [pow_zero,seg_first]
    | succ m ih =>
      rw [pow_succ']
      exact (prod_mono le_rfl ih).trans (shift _ _ _)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact pow_increase (pencil_unit k s) (Nat.le_of_lt_succ i.isLt)
    ((pencil k s).pow_mem_pow (pencil_mem k s) i.val)
theorem pencil_pred (hp : 0 < p) (k : Type) [Field k] [Algebra k E] (s : E) :
    pencil k s^(p-1) = seg k s p := by rw [pencil_pow,Nat.sub_add_cancel hp]
theorem graph_block (hp : 0 < p) (s : E) (a : k) :
    seg k s (p+1) ≤ seg k s p ⊔ span k {s^p - algebraMap k E a} := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with he|hl
  · change s^i.val ∈ seg k s p ⊔ span k {s^p - algebraMap k E a}
    rw [he]
    have hh : algebraMap k E a ∈ seg k s p := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact smul_mem _ _ (seg_one k s hp)
    simpa only [add_sub_cancel] using add_mem (mem_sup_left hh)
      (mem_sup_right (mem_span_singleton_self (R:=k) (s^p - algebraMap k E a)))
  exact mem_sup_left (seg_mem k s hl)
theorem block_lower (h : Descent.Free k s U n) (hu : U.FG) (m : ℕ) :
    m*n ≤ finrank k ↥(seg k s m * U) := by
  obtain ⟨b,hb,hv⟩ := h m
  have hl : span k (Set.range b) ≤ U*seg k s m := span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ hv i
  let := Module.Finite.iff_fg.mpr (hu.mul (seg_fg k s m))
  have hh := finrank_mono hl
  rw [finrank_span_eq_card hb,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  rwa [mul_comm _ U,Nat.mul_comm]
theorem block_upper (hu : U.FG) (s : E) (m : ℕ) :
    finrank k ↥(seg k s m*U) ≤ m*finrank k U := by
  have hh := block_rank s 1 m hu
  rw [Nat.mul_one,seg_first,mul_one,mul_comm U] at hh
  exact hh
theorem graph_disjoint (hp : 0 < p) (a : k) (h : Descent.Free k s U n)
    (hu : U.FG) (hn : finrank k U = n) :
    (seg k s p*U) ⊓ (span k {s^p-algebraMap k E a}*U) = ⊥ := by
  let W := seg k s p*U
  let «Z» := span k {s^p-algebraMap k E a}*U
  let := Module.Finite.iff_fg.mpr ((seg_fg k s p).mul hu)
  let := Module.Finite.iff_fg.mpr ((fg_span_singleton (s^p-algebraMap k E a)).mul hu)
  have hi : seg k s (p+1)*U ≤ W ⊔ «Z» := by
    have ht := prod_mono (graph_block hp s a) (le_refl U)
    rwa [Submodule.sup_mul] at ht
  have hl := (block_lower h hu (p+1)).trans (finrank_mono hi)
  rw [Nat.succ_mul] at hl
  have hw : finrank k W ≤ p*n := by rw [← hn];exact block_upper hu _ _
  have hz : finrank k «Z» ≤ n := (single_rank _ hu).trans hn.le
  have he := finrank_sup_add_finrank_inf_eq W «Z»
  apply Submodule.finrank_eq_zero.mp
  change finrank k ↥(W ⊓ «Z») = 0
  omega
end Iris71.Height
end
end

/- IrisSpecialLoss -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Iris71.Descent
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
variable {U V M W A H S : Submodule k E} {p n d : ℕ} {s f : E} {φ : E →ₗ[k] F}
def quot (f : E) (M W : Submodule k E) : Submodule k E :=
  span k {f⁻¹}*(W ⊓ (span k {f}*M))
theorem mem_quot (hf : f ≠ 0) {x : E} :
    x ∈ quot f M W ↔ x ∈ M ∧ f*x ∈ W := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_span_singleton_mul.mp h
    rw [mul_inv_cancel_left₀ hf]
    refine ⟨?_,hy.1⟩
    obtain ⟨z,hz,rfl⟩ := mem_span_singleton_mul.mp hy.2
    rwa [inv_mul_cancel_left₀ hf]
  · rintro ⟨hx,hw⟩
    exact mem_span_singleton_mul.mpr ⟨f*x,⟨hw,mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩⟩,
      inv_mul_cancel_left₀ hf _⟩
theorem quot_disjoint (hf : f ≠ 0) (hd : W ⊓ (span k {f}*U) = ⊥) :
    U ⊓ quot f M W = ⊥ := by
  apply bot_unique
  intro x hx
  have hh : f*x ∈ W ⊓ (span k {f}*U) :=
    ⟨((mem_quot hf).mp hx.2).2,mem_span_singleton_mul.mpr ⟨x,hx.1,rfl⟩⟩
  rw [hd,Submodule.mem_bot,mul_eq_zero] at hh
  exact hh.resolve_left hf
theorem quot_stable (hf : f ≠ 0) (h : S*M ≤ M)
    (hu : U ≤ M) (ha : U ≤ A) (hw : S*W ≤ W ⊔ span k {f}*U) :
    S * quot f M W ≤ quot f M W ⊔ A := by
  apply mul_le.mpr
  intro x hx y hy
  obtain ⟨hy',hy''⟩ := (mem_quot hf).mp hy
  have hh := hw (mul_mem_mul hx hy'')
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨z,hz,rfl⟩ := mem_span_singleton_mul.mp hc
  refine Submodule.mem_sup.mpr ⟨x*y-z,(mem_quot hf).mpr ?_,z,ha hz,sub_add_cancel _ _⟩
  refine ⟨sub_mem (h (mul_mem_mul hx hy')) (hu hz),?_⟩
  rw [mul_sub,mul_left_comm f x,← he,add_sub_cancel_right]
  exact hb
theorem Growth.loss (g : Growth A d) (hx : Transcendental k s)
    (gs : Growth (pencil k s) n) (hp : 0 < p) (a : k)
    (hf : f = s^p-algebraMap k E a) (hf' : f ≠ 0)
    (hu : U.FG) (hn : finrank k U = n) (hc : Descent.Free k s U n) (ha : U ≤ A)
    (hm : pencil k s*M ≤ M) (hU : U ≤ M) (hk : span k {f}*M ≤ LinearMap.ker φ)
    (hh : H.FG) (hh' : H ≤ M) (hH : H.map φ = ⊤)
    (hv : V.FG) (hv' : (1:E) ∈ V) (hV : ∀ x ∈ M, Covered (pencil k s) (A*V) V x) :
    finrank k F ≤ finrank k ↥((seg k s p*U).map φ)+d := by
  let W := seg k s p*U
  let T := quot f M W
  have hW : W.FG := (seg_fg k s _).mul hu
  let := Module.Finite.iff_fg.mpr hW
  have hT : T.FG := (fg_span_singleton _).mul (FG.of_finite (N:=W ⊓ span k {f}*M))
  have h₁ : f ∈ pencil k s^p := by
    rw [hf,pencil_pow]
    apply sub_mem (seg_mem k s (Nat.lt_succ_self p))
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ _ (seg_one k s (by omega))
  have h₂ : pencil k s^p * M ≤ M := pow_inside hm le_rfl _
  have h₃ : W ≤ M := by
    unfold W
    rw [← pencil_pred hp]
    exact pow_inside hm hU _
  have hi := (gs.pow p).image hf' h₁ h₂ hk hW h₃ (block_lower hc hu _) hh hh' hH
  have h₄ : pencil k s*W ≤ W ⊔ span k {f}*U := by
    unfold W
    rw [← mul_assoc,hf,← Submodule.sup_mul]
    exact prod_mono ((shift k s p).trans (graph_block hp s a)) le_rfl
  have hs := quot_stable hf' hm hU ha h₄
  obtain ⟨l,hl⟩ := cover_finite gs.unit hT fun x h => hV x ((mem_quot hf').mp h).1
  have hg := g.stabilize hT hv hv' gs.unit gs.finite hs hl
  have hd : U ⊓ T = ⊥ := quot_disjoint hf' (by rw [hf];exact graph_disjoint hp a hc hu hn)
  let := Module.Finite.iff_fg.mpr hu
  let := Module.Finite.iff_fg.mpr hT
  let := Module.Finite.iff_fg.mpr hg.finite
  have hb := (finrank_mono (sup_le_sup ha (le_refl T))).trans (hg.rank hx gs)
  have he := finrank_sup_add_finrank_inf_eq U T
  rw [hd,finrank_bot,hn] at he
  have ht : finrank k T = finrank k ↥(W ⊓ span k {f}*M) :=
    translate_rank (inv_ne_zero hf') _
  exact hi.trans (Nat.add_le_add_left (ht.symm.le.trans (by omega)) _)
end Iris71.Height
end
end

/- IrisCurvePrimitive -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Polynomial Submodule
variable {k ι : Type} [Field k] [Fintype ι]
variable {d m : ℕ} {f p q r : k[X]}
theorem short_quotient (hd : d = f.natDegree) (hp : 0 < d) (hm : 0 < m)
    (hr : r.natDegree < d+m) (hl : f*q + r = p) (ht : p.natDegree < d + m) :
    q.natDegree < m := by
  by_cases hq : q = 0
  · simpa [hq] using hm
  have hf : f ≠ 0 := by intro he;rw [he,natDegree_zero] at hd;omega
  have hs := natDegree_sub_le p r
  rw [← eq_sub_iff_add_eq.mpr hl,natDegree_mul hf hq] at hs
  omega
theorem short_div (hd : d = f.natDegree) (hp : 0 < d) (hm : 0 < m) (h : d ≤ m)
    (ht : p.natDegree < d+m) : (p/f).natDegree < m := by
  have hr := (natDegree_mod_lt p (show f.natDegree ≠ 0 by omega)).trans_le (hd ▸ h)
  exact short_quotient hd hp hm (hr.trans_le (Nat.le_add_left _ _)) (EuclideanDomain.div_add_mod p f) ht
theorem primitive_short {P : ι → k[X]} (H : Ideal.span (Set.range P) = ⊤)
    (i₀ : ι) (hd : d = (P i₀).natDegree) (hp : 0 < d)
    (hb : ∀ i, (P i).natDegree ≤ d)
    (U : Submodule k k[X]) (hU : ∀ i, ∀ r : k[X], r.natDegree < d → P i * r ∈ U)
    (ht : p.natDegree < d+d) : p ∈ U := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show p ∈ Ideal.span (Set.range P) by rw [H];trivial)
  let f := P i₀
  let a := fun i => c i % f
  let b := fun i => c i / f
  let q := ∑ i, b i * P i
  let r := ∑ i, P i * a i
  have ha (i : ι) : (a i).natDegree < d := by
    rw [hd]
    exact natDegree_mod_lt (c i) (show (P i₀).natDegree ≠ 0 by omega)
  have hr : r.natDegree < d+d := by
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    apply Finset.sup_lt_iff (by omega : 0 < d+d) |>.mpr
    intro i _
    exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt (hb i) (ha i))
  have he : f*q + r = p := by
    unfold q r
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← hc]
    apply Finset.sum_congr rfl
    intro i _
    have hh : f*b i + a i = c i := EuclideanDomain.div_add_mod _ _
    rw [mul_comm (P i),← mul_assoc,← add_mul,hh]
  have hq := short_quotient hd hp (by omega : 0 < d) hr he ht
  rw [← he]
  apply add_mem (hU i₀ q hq)
  exact Submodule.sum_mem _ (fun i _ => hU i _ (ha i))
end Iris71.Height
end
end

/- IrisCurveLower -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial
open Iris71.Descent
variable {k D L ι : Type} [Field k] [Field D] [Field L] [Fintype ι] [Algebra k L]
variable {s a : L} {A : Submodule k L} {d m : ℕ} {P : ι → k[X]}
theorem seg_eval (s : L) {p : k[X]} (hp : p.natDegree < d) : aeval s p ∈ seg k s d := by
  rw [← sum_monomial_eq p]
  unfold Polynomial.sum
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [aeval_monomial,← Algebra.smul_def]
  exact smul_mem _ _ (seg_mem k s ((le_natDegree_of_mem_supp i hi).trans_lt hp))
theorem tuple_growth (h : Ideal.span (Set.range P) = ⊤) (i : ι) (hd : d = (P i).natDegree)
    (hp : 0 < d) (hb : ∀ j, (P j).natDegree ≤ d)
    (hm : ∀ j, a*aeval s (P j) ∈ A) (m : ℕ) {p : k[X]} (ht : p.natDegree < (m+1)*d) :
    a^m*aeval s p ∈ A^m*seg k s d := by
  induction m generalizing p with
  | zero =>
    rw [pow_zero,one_mul,pow_zero,one_mul]
    exact seg_eval s (by simpa using ht)
  | succ m ih =>
    let q := p / P i
    let r := p % P i
    have hr : r.natDegree < d := hd.symm ▸ natDegree_mod_lt p (show (P i).natDegree ≠ 0 by omega)
    have hv : d ≤ (m+1)*d := by rw [Nat.succ_mul];omega
    have hq : q.natDegree < (m+1)*d :=
      short_div hd hp (hp.trans_le hv) hv (by rwa [add_comm,← Nat.succ_mul])
    have he : P i*q + r = p := EuclideanDomain.div_add_mod _ _
    let W := A^(m+1)*seg k s d
    let U := W.comap ((LinearMap.mulLeft k (a^(m+1))).comp (aeval s).toLinearMap)
    have hy (j : ι) (v : k[X]) (h : v.natDegree < (m+1)*d) : P j * v ∈ U := by
      change a^(m+1)*aeval s (P j*v) ∈ A^(m+1)*seg k s d
      rw [map_mul,pow_succ' a,pow_succ' A,mul_assoc A,mul_mul_mul_comm a]
      exact mul_mem_mul (hm j) (ih h)
    change p ∈ U
    rw [← he]
    apply add_mem (hy i _ hq)
    exact primitive_short h i hd hp hb U (fun j v h => hy j v (h.trans_le hv)) (by omega)
theorem tuple_span (h : Ideal.span (Set.range P) = ⊤) (i : ι) (hd : d = (P i).natDegree)
    (hp : 0 < d) (hb : ∀ j, (P j).natDegree ≤ d)
    (hm : ∀ j, a*aeval s (P j) ∈ A) (m : ℕ) :
    span k {a^m} * seg k s ((m+1)*d) ≤ A^m*seg k s d := by
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_span_singleton_mul.mp hx
  have ht : seg k s ((m+1)*d) ≤ (A^m*seg k s d).comap (LinearMap.mulLeft k (a^m)) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change a^m*s^j.val ∈ A^m*seg k s d
    simpa only [map_pow,aeval_X] using tuple_growth h i hd hp hb hm m
      (p:=Polynomial.X^j.val) (by rw [natDegree_X_pow];exact j.isLt)
  exact ht hr
end Iris71.Height
end
end

/- IrisSpecialTail -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
variable {m d : ℕ} {s y : E} {Q : Fin m → k[X]}
def tail (Q : Fin m → k[X]) (s y : E) (j : Fin m) : E :=
  ∑ i, if j.val ≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0
theorem tail_short (Q : Fin m → k[X]) (s y : E) (j : Fin m)
    (hQ : ∀ i, (Q i).natDegree ≤ d) (u : Fin m) (hu : u.val+1 < j.val) :
    tail Q s y j * y^u.val ∈ seg k s (d+1)*seg k y m := by
  rw [tail,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  split
  · rw [mul_assoc,← pow_add]
    exact mul_mem_mul (seg_eval _ (Nat.lt_succ_of_le (hQ i))) (seg_mem _ _ (by omega))
  rw [zero_mul];exact zero_mem _
theorem tail_long (h : ∑ i, aeval s (Q i)*y^i.val = 0)
    (hQ : ∀ i, (Q i).natDegree ≤ d) (j u : Fin m) (hu : j.val ≤ u.val+1) :
    tail Q s y j * y^u.val ∈ seg k s (d+1)*seg k y m := by
  let b := fun i : Fin m => if i.val < j.val then aeval s (Q i)*y^(i.val+(u.val+1-j.val)) else 0
  have hb : ∑ i, b i ∈ seg k s (d+1)*seg k y m := by
    apply Submodule.sum_mem
    intro i _
    unfold b
    split
    · exact mul_mem_mul (seg_eval _ (Nat.lt_succ_of_le (hQ i))) (seg_mem _ _ (by omega))
    exact zero_mem _
  have he : tail Q s y j * y^u.val + ∑ i, b i = 0 := by
    rw [tail,Finset.sum_mul,← Finset.sum_add_distrib]
    conv_rhs => rw [← zero_mul (y^(u.val+1-j.val)),← h,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold b
    rcases lt_or_ge i.val j.val with h'|h'
    · rw [ite_eq_right h'.not_ge,zero_mul,zero_add,ite_eq_left h',mul_assoc,← pow_add]
    rw [ite_eq_left h',ite_eq_right h'.not_gt,add_zero,mul_assoc,mul_assoc,← pow_add,← pow_add,
      show i.val-j.val+1+u.val=i.val+(u.val+1-j.val) by omega]
  rw [eq_neg_of_add_eq_zero_left he]
  exact neg_mem hb
theorem tail_covered (h : ∑ i, aeval s (Q i)*y^i.val = 0) (j : Fin m) :
    Covered (pencil k s) (seg k y m) (seg k y m) (tail Q s y j) := by
  let d := Finset.univ.sup (fun i => (Q i).natDegree)
  have hQ (i) : (Q i).natDegree ≤ d := Finset.le_sup (f:=fun i => (Q i).natDegree) (Finset.mem_univ i)
  refine ⟨d,?_⟩
  rw [pencil_pow]
  have hl : seg k y m ≤ (seg k s (d+1)*seg k y m).comap (LinearMap.mulLeft k (tail Q s y j)) := by
    apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    rcases lt_or_ge (u.val+1) j.val with hh|hh
    · exact tail_short Q s y j hQ u hh
    exact tail_long h hQ j u hh
  exact fun _ hv => hl hv
theorem tail_eval (s y : E) (j : Fin m)
    (h : ∀ i, j.val < i.val → aeval s (Q i) = 0) :
    tail Q s y j = aeval s (Q j)*y := by
  unfold tail
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  intro i _ hi
  split
  · rw [h i (by omega),zero_mul]
  rfl
theorem tail_map {R : Type} [CommRing R] [Algebra k R] (f : R →ₐ[k] E)
    (Q : Fin m → k[X]) (s y : R) (j : Fin m) :
    f (∑ i, if j.val ≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0) =
      tail Q (f s) (f y) j := by
  rw [map_sum,tail]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [aeval_algHom_apply]
end Iris71.Height
end
end

/- IrisCurveClear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D ι : Type} [Field k] [Field D] [Fintype ι] [Algebra k D]
variable {x : D} {m : ℕ} {c : ι → D} {i : ι}
theorem eval_seg {a : D} (ha : a ∈ seg k x m) : ∃ p : k[X], aeval x p = a := by
  have hl : seg k x m ≤ LinearMap.range (aeval (R:=k) x).toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨Polynomial.X^j.val,by simp⟩
  exact hl ha
theorem primitive_tuple_aux (P : ι → k[X]) (hi : P i ≠ 0) :
    ∃ g : k[X], g ≠ 0 ∧ ∃ Q : ι → k[X], Ideal.span (Set.range Q) = ⊤ ∧ ∀ j, P j = g*Q j := by
  let I := Ideal.span (Set.range P)
  let g := IsPrincipal.generator I
  have hs (j : ι) : g ∣ P j :=
    (IsPrincipal.mem_iff_generator_dvd _).mp (Ideal.subset_span (Set.mem_range_self _))
  choose Q hQ using hs
  have hg : g ≠ 0 := by intro hz;exact hi (by rw [hQ,hz,zero_mul])
  refine ⟨g,hg,Q,?_,hQ⟩
  obtain ⟨u,hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp (IsPrincipal.generator_mem I)
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨u,mul_left_cancel₀ hg ?_⟩
  rw [mul_one,Finset.mul_sum]
  exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [mul_left_comm,← hQ]) hu
theorem primitive_tuple (hx : Transcendental k x) (hf : Fractions k D x) (hi : c i ≠ 0) :
    ∃ (a : D) (Q : ι → k[X]), a ≠ 0 ∧ Ideal.span (Set.range Q) = ⊤ ∧
      ∀ j, aeval x (Q j) = a*c j := by
  have h (z : D) : Admits x (1 : Submodule k D) z := by
    obtain ⟨a,m,ha,hm,ha',hz⟩ := hf z
    exact ⟨a,m,ha,hm,ha',by simpa using hz⟩
  obtain ⟨a,m,ha,_,_,hz⟩ := Descent.clear (fg_span (R:=k) (Set.finite_range c)) fun z _ => h z
  have hp (j : ι) : ∃ p : k[X], aeval x p = a*c j :=
    eval_seg (m:=m) (by simpa using hz _ (subset_span (Set.mem_range_self j)))
  choose P hP using hp
  have h₀ : P i ≠ 0 := by
    intro hz;exact mul_ne_zero ha hi (by rw [← hP,hz,map_zero])
  obtain ⟨g,hg,Q,hQ,he⟩ := primitive_tuple_aux P h₀
  have h₁ := (map_ne_zero_iff _ (transcendental_iff_injective.mp hx)).mpr hg
  refine ⟨(aeval x g)⁻¹*a,Q,mul_ne_zero (inv_ne_zero h₁) ha,hQ,?_⟩
  intro j
  rw [mul_assoc,← hP,he,map_mul,inv_mul_cancel_left₀ h₁]
end Iris71.Height
end
end

/- IrisSpecialPoly -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D E F : Type} [Field k] [Field D] [Field E] [Field F]
variable [Algebra k D] [Algebra k E] [Algebra k F] [Algebra D E] [IsScalarTower k D E]
variable {m : ℕ} {Q : Fin m → k[X]} {x : D} {s : E} {V : Submodule k E}
theorem survives (h : Ideal.span (Set.range Q) = ⊤) (r : F) :
    ∃ j : Fin m, aeval r (Q j) ≠ 0 ∧ ∀ i, j.val < i.val → aeval r (Q i) = 0 := by
  classical
  let I := Finset.univ.filter fun i => aeval r (Q i) ≠ 0
  have hn : I.Nonempty := by
    obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp
      (show (1:k[X]) ∈ Ideal.span (Set.range Q) by rw [h];trivial)
    by_contra hh
    have hz (i : Fin m) : aeval r (Q i) = 0 :=
      by_contra fun hs => hh ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
    have he := DFunLike.congr_arg (aeval r) ha
    simp [hz] at he
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image I Fin.val hn
  refine ⟨j,(Finset.mem_filter.mp hj).2,?_⟩
  intro i hi
  by_contra hz
  exact hi.not_ge (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
theorem primitive_eq [Module.Finite D E] (hx : Transcendental k x) (hf : Fractions k D x)
    (y : E) (r : F) :
    ∃ (m : ℕ) (Q : Fin m → k[X]) (j : Fin m), aeval r (Q j) ≠ 0 ∧
      (∀ i, j.val < i.val → aeval r (Q i) = 0) ∧
      ∑ i, aeval (algebraMap D E x) (Q i)*y^i.val = 0 := by
  let P := minpoly D y
  let c := fun i : Fin (P.natDegree+1) => P.coeff i.val
  have hh : c ⟨P.natDegree,Nat.lt_succ_self _⟩ ≠ 0 :=
    leadingCoeff_ne_zero.mpr (minpoly.ne_zero (IsIntegral.of_finite _ _))
  obtain ⟨t,Q,_,hg,hQ⟩ := primitive_tuple hx hf hh
  obtain ⟨j,hj,hs⟩ := survives hg r
  refine ⟨_,Q,j,hj,hs,?_⟩
  have hn : ∑ i, c i • y^i.val = 0 := by
    unfold c
    rw [Fin.sum_univ_eq_sum_range fun i => P.coeff i • y^i,← aeval_eq_sum_range]
    exact minpoly.aeval _ _
  conv_rhs => rw [← smul_zero t,← hn,Finset.smul_sum]
  let e := IsScalarTower.toAlgHom k D E
  apply Finset.sum_congr rfl
  intro i _
  change aeval (e x) _ * _ = _
  rw [aeval_algHom_apply,hQ,← mul_smul,Algebra.smul_def]
  rfl
theorem inverse_poly [Module.Finite k F] (r : F) (P : k[X]) :
    ∃ R : k[X], aeval r R = (aeval r P)⁻¹ := by
  have hi : (aeval r P)⁻¹ ∈ Algebra.adjoin k {r} := by
    have hh : Algebra.adjoin k {aeval r P} ≤ Algebra.adjoin k {r} := by
      apply Algebra.adjoin_le
      rw [Set.singleton_subset_iff,Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨P,rfl⟩
    exact hh (IsIntegral.of_finite _ _).inv_mem_adjoin
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hi
  exact hi
theorem Covered.polynomial {y : E} (hy : Covered (pencil k s) V V y) (P : k[X]) :
    Covered (pencil k s) V V (aeval s P*y) := by
  obtain ⟨m,hm⟩ := hy
  refine ⟨P.natDegree+m,?_⟩
  intro z hz
  rw [mul_assoc,pow_add,mul_assoc,pencil_pow]
  exact mul_mem_mul (seg_eval s (Nat.lt_succ_self _)) (hm z hz)
end Iris71.Height
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPhysical -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J
open Bezoutian3Cap7000 (isLocalization_poly3Z poly4SubmonoidZ toPoly3Z_C toPoly3Z_X_lt)
open Quartz71.Census
open MvPolynomial (aeval aeval_X aeval_C monomial)
open Iris71.Descent
variable {E : Type*} [Field E] [Algebra RatZ E]
variable (y : Fin 3 → E)
def seed (E : Type*) [Field E] [Algebra RatZ E] : E :=
  algebraMap RatZ E (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
def coords : Fin 4 → E := ![y 0,y 1,y 2,seed E]
def curve : Ideal Poly4 := (RingHom.ker (aeval (R:=RatZ) y)).comap toPoly3Z
theorem generic :
    (curve y).map toPoly3Z = RingHom.ker (aeval (R:=RatZ) y) := by
  letI : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
  letI : IsLocalization poly4SubmonoidZ Poly3Z := isLocalization_poly3Z
  exact IsLocalization.map_under poly4SubmonoidZ Poly3Z _
abbrev Payload := Poly3Z ⧸ (curve y).map toPoly3Z
def inclusion : Payload y →ₐ[RatZ] E :=
  Ideal.Quotient.liftₐ _ (aeval y) fun p hp => RingHom.mem_ker.mp (by rwa [← generic y])
@[simp] theorem inclusion_apply (p : Poly3Z) :
    inclusion y (Ideal.Quotient.mk ((curve y).map toPoly3Z) p) = aeval y p := rfl
theorem inclusion_injective : Function.Injective (inclusion y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [inclusion_apply,Ideal.Quotient.eq_zero_iff_mem,generic,RingHom.mem_ker]
  exact id
def image (S : Set (Fin 3 →₀ ℕ)) : Submodule RatZ E :=
  span RatZ ((fun m => aeval y (monomial m (1:RatZ))) '' S)
theorem spans {S : Set (Fin 3 →₀ ℕ)} (hs : ∀ p : Poly3Z, aeval y p ∈ image y S) :
    Spans (curve y) S := by
  apply Submodule.map_injective_of_injective (f:=(inclusion y).toLinearMap) (inclusion_injective y)
  rw [Submodule.map_top,Submodule.map_span,Set.image_image]
  change image y S = LinearMap.range (inclusion y).toLinearMap
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨m,_,rfl⟩
    exact ⟨Ideal.Quotient.mk _ (monomial m (1:RatZ)),rfl⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hs p
variable [Algebra BaseField E] [IsScalarTower BaseField RatZ E]
theorem eval (p : Poly4) : aeval y (toPoly3Z p) = aeval (coords y) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [toPoly3Z_C,aeval_C,aeval_C,← IsScalarTower.algebraMap_apply]
  | add p q h h' => rw [map_add,map_add,map_add,h,h']
  | mul_X p i h =>
    rw [map_mul,map_mul,map_mul,h,aeval_X]
    congr 1
    fin_cases i
    · exact (congrArg (aeval y) (toPoly3Z_X_lt 0)).trans (aeval_X y 0)
    · exact (congrArg (aeval y) (toPoly3Z_X_lt 1)).trans (aeval_X y 1)
    · exact (congrArg (aeval y) (toPoly3Z_X_lt 2)).trans (aeval_X y 2)
    · unfold toPoly3Z
      rw [MvPolynomial.eval₂Hom_X']
      change aeval y (MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X)) = seed E
      rw [aeval_C]; rfl
theorem curve_iff {p : Poly4} : p ∈ curve y ↔ aeval (coords y) p = 0 := by
  rw [curve,Ideal.mem_comap,RingHom.mem_ker,eval]
theorem dom {i : Fin 4} (hi : Transcendental BaseField (coords y i))
    (p : Polynomial BaseField) (hp : p ≠ 0) :
    Polynomial.aeval (MvPolynomial.X i) p ∉ curve y := by
  rw [curve_iff,← Polynomial.aeval_algHom_apply,aeval_X]
  exact fun h => hp ((transcendental_iff.mp hi) _ h)
theorem seed_transcendental : Transcendental BaseField (seed E) := by
  rw [transcendental_iff]
  intro p hp
  rw [seed,parameter_eval] at hp
  exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp
    ((map_eq_zero_iff _ (algebraMap RatZ E).injective).mp hp)
theorem core {W : Submodule RatZ E} (h0 : Transcendental BaseField (y 0))
    (hf : W.FG) (hn : finrank RatZ W < p7000) (hy : ∀ p : Poly3Z, aeval y p ∈ W) :
    Core (curve y) := by
  have hmem : ∀ z, inclusion y z ∈ W := by
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hy p
  let h := (inclusion y).toLinearMap.codRestrict W hmem
  have hin : Function.Injective h := fun _ _ he => inclusion_injective y (congrArg Subtype.val he)
  letI := Module.Finite.iff_fg.mpr hf
  have hf' := Module.Finite.of_injective h hin
  have hn' := (LinearMap.finrank_le_finrank_of_injective hin).trans_lt hn
  letI : Nontrivial (Payload y) := ⟨0,1,fun e => by
    have he := congrArg (inclusion y) e
    rw [map_zero,map_one] at he
    exact zero_ne_one he⟩
  refine ⟨?_,dom y seed_transcendental,dom y h0,hf',Module.finrank_pos,hn'⟩
  letI := RingHom.ker_isPrime (aeval (R:=RatZ) y)
  exact Ideal.comap_isPrime _ _
end Iris71.Physical
end
end

/- IrisPhysicalReady -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval aeval_X aeval_C)
open Iris71.Descent
variable {E Ω : Type*} [Field E] [Field Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)} {n : ℕ}
structure Ready (Ω : Type*) [Field Ω] [Algebra BaseField Ω] [Algebra Ω E]
    [IsScalarTower BaseField Ω E] (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) : Prop where
  core : Core (curve y)
  spans : Spans (curve y) S
  direct : ∀ V : Submodule BaseField Poly4, V.FG →
    Direct Ω (V.map (aeval (coords y)).toLinearMap)
theorem aeval_mem {F σ : Type*} [Field F] [Algebra F E] (A : Subalgebra F E)
    (y : σ → E) (hy : ∀ i, y i ∈ A) (p : MvPolynomial σ F) : aeval y p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C];exact A.algebraMap_mem c
  | add _ _ h h' => rw [map_add]; exact A.add_mem h h'
  | mul_X _ i h => rw [map_mul,aeval_X];exact A.mul_mem h (hy i)
theorem ready [Normal BaseField Ω] {B : Submodule BaseField E} {b : Fin n → E} {m : ℕ}
    (h0 : Transcendental BaseField (y 0)) (hn : n < p7000)
    (h1 : (1:E) ∈ B) (hf : B.FG) (hy : ∀ i, y i ∈ B) (hi : ∀ x ∈ B, x ∈ image y S)
    (hb : LinearIndependent RatZ b) (hm : ∀ i, b i ∈ B)
    (hs : Free Ω (seed E) B n) (hu : Tight Ω (seed E) (B^2) n)
    (hp : 0 < m) (hr : finrank BaseField ↥(B^3 * seg BaseField (seed E) m) < 2 * (m*n)) :
    Ready Ω y S := by
  have ht : ∀ t, 0 < t → Direct Ω (B^2 * seg BaseField (seed E) t) :=
    fun _ h _ hmem hzero => small hs h1 hf hp hr h hmem hzero
  have hc := forced ht hu (parameter_transcendental (k:=BaseField) (D:=RatZ)) rfl hb hm h1
  let A := algebra h1 hm hc
  have hYA : ∀ i, y i ∈ A := fun i => hc _ (single_square h1 (hy i))
  have hspan : span RatZ (Set.range b) ≤ image y S :=
    span_le.mpr fun _ ⟨i,hi'⟩ => hi' ▸ hi _ (hm i)
  have hrank : finrank RatZ (span RatZ (Set.range b)) < p7000 := by
    rw [finrank_span_eq_card hb,Fintype.card_fin]
    exact hn
  refine ⟨core y h0 (fg_span (Set.finite_range b)) hrank (aeval_mem A y hYA),
    spans y (fun p => hspan (aeval_mem A y hYA p)),?_⟩
  intro V hv
  apply algebra_direct (parameter_fractions (k:=BaseField) (D:=RatZ)) ht h1 hm hc (hv.map _)
  rintro _ ⟨p,_,rfl⟩
  apply aeval_mem (A.restrictScalars BaseField) (coords y) _ p
  intro i
  fin_cases i
  · exact hYA 0
  · exact hYA 1
  · exact hYA 2
  · exact A.algebraMap_mem (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
theorem segment_choice (H : ℕ) (hn : 0 < n) :
    let m := 3*H/n + 1
    3*H+(m-1)*n ≤ 6*H ∧ 3*H+(m-1)*n+1 < 2*(m*n) := by
  dsimp
  have hl := Nat.div_mul_le_self (3*H) n
  have hh := Nat.mod_lt (3*H) hn
  have he := Nat.mod_add_div (3*H) n
  rw [Nat.mul_comm n] at he
  rw [Nat.succ_mul (3*H/n) n]
  omega
end Iris71.Physical
end
end

/- IrisPhysicalSamples -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval)
open Iris71.Descent
variable {E Ω D ι : Type*} [Field E] [Field Ω] [Field D]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)} {n H : ℕ}
variable {V A : Submodule BaseField Poly4} {t : Finset ι}
def Recorded (y : Fin 3 → E) (V : Submodule BaseField Poly4) :=
  V.map (aeval (coords y)).toLinearMap
def Census (y : Fin 3 → E) (V A : Submodule BaseField Poly4)
    (H n : ℕ) (t : Finset ι) (g : ι → Poly4 →ₐ[BaseField] BaseField) : Prop :=
  ∀ d, ∀ u ⊆ t, 3*H+d*n+1 ≤ u.card → ∀ f ∈ V^3 * A^d,
    (∀ i ∈ u, g i f = 0) → aeval (coords y) f = 0
theorem from_census [Normal BaseField Ω] {b : Fin n → E} (h0 : Transcendental BaseField (y 0))
    (hn : 0 < n) (hn' : n < p7000) (hV : V.FG) (h1 : (1:Poly4) ∈ V)
    (hA : A.FG) (ha : (1:Poly4) ∈ A) (hx : MvPolynomial.X 3 ∈ A)
    (hy : ∀ i, y i ∈ Recorded y V) (hi : ∀ x ∈ Recorded y V, x ∈ image y S)
    (hb : LinearIndependent RatZ b) (hm : ∀ i, b i ∈ Recorded y V)
    (hs : Free Ω (seed E) (Recorded y V) n) (hu : Tight Ω (seed E) ((Recorded y V)^2) n)
    {g : ι → Poly4 →ₐ[BaseField] BaseField} (hc : Census y V A H n t g) :
    t.card ≤ 6*H ∨ Ready Ω y S := by
  by_cases hl : t.card ≤ 6*H
  · exact .inl hl
  right
  let m := 3*H/n+1
  obtain ⟨hle,hlt⟩ := segment_choice H hn
  have ht : 3*H+(m-1)*n+1 ≤ t.card := Nat.succ_le_of_lt (hle.trans_lt (lt_of_not_ge hl))
  have hg := rank_window (aeval (coords y)) g hV hA ha hx ht (hc (m-1))
  rw [MvPolynomial.aeval_X] at hg
  have h1' : (1:E) ∈ Recorded y V := ⟨1,h1,map_one (aeval (coords y))⟩
  exact ready h0 hn' h1' (hV.map _) hy hi hb hm hs hu (Nat.succ_pos _)
    (lt_of_le_of_lt hg hlt)
variable [Algebra Ω D] [Algebra D E] [IsScalarTower Ω D E]
variable [Algebra RatZ D] [IsScalarTower RatZ D E]
theorem from_basis [Normal BaseField Ω] {b : Fin n → E} (h0 : Transcendental BaseField (y 0))
    (hn : 0 < n) (hn' : n < p7000) (hV : V.FG) (h1 : (1:Poly4) ∈ V)
    (hA : A.FG) (ha : (1:Poly4) ∈ A) (hx : MvPolynomial.X 3 ∈ A)
    (hy : ∀ i, y i ∈ Recorded y V) (hi : ∀ x ∈ Recorded y V, x ∈ image y S)
    (hb : LinearIndependent D b) (hm : ∀ i, b i ∈ Recorded y V)
    (hgen : ∀ x ∈ (Recorded y V)^2, x ∈ span D (Set.range b))
    {d : D} (hs : algebraMap D E d = seed E) (hd : Transcendental Ω d)
    (hfrac : Fractions Ω D (seed E))
    {g : ι → Poly4 →ₐ[BaseField] BaseField} (hc : Census y V A H n t g) :
    t.card ≤ 6*H ∨ Ready Ω y S := by
  have hfree := free_basis hd hb hm
  rw [hs] at hfree
  have hf : (Recorded y V).FG := hV.map _
  exact from_census h0 hn hn' hV h1 hA ha hx hy hi (hb.restrict_scalars' RatZ) hm hfree
    (tight (hf.pow 2) hfrac hgen) hc
end Iris71.Physical
end
end

/- IrisPhysicalHeight -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Quartz71.Census
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap zero_mem_Support4Cap)
open MvPolynomial (aeval restrictSupport)
open Iris71.Height
variable {E Ω σ : Type*} [Field E] [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
local instance : Infinite BaseField :=
  Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
    (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
structure Chart (J : Ideal (MvPolynomial σ Ω)) (g : MvPolynomial σ Ω →ₐ[Ω] E)
    (y : Fin 3 → E) : Prop where
  vanish : ∀ x, x ∈ J ↔ g x = 0
  small : dim J ≤ 1
  linear : ∀ i, coords y i ∈ (standard σ Ω).map g.toLinearMap
theorem Chart.standard (c : Chart J g y) :
    Realize (aeval (coords y)) g (Atlas71.Multi.standard (Fin 4) BaseField)
      (Atlas71.Multi.standard σ Ω) := by
  apply realize_standard
  · rw [map_one]
    exact ⟨1,(standard_good σ Ω).1,map_one g⟩
  · intro i
    rw [MvPolynomial.aeval_X]
    exact c.linear i
theorem Ready.transfer (h : Ready Ω y S) (c : Chart J g y) :
    dim (curve y) ≤ 1 ∧ ∀ U V, Good U → Good V → Realize (aeval (coords y)) g U V →
      mixed (curve y) [U] ≤ mixed J [V] :=
  projection (fun _ => curve_iff y) c.vanish c.standard h.direct c.small
theorem Ready.cap (h : Ready Ω y S) (c : Chart J g y) {s : Cap4} (hs : Chamber4 s)
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V)
    (ht : Realize (aeval (coords y)) g (restrictSupport BaseField (flat s)) V) :
    deg4Cap (curve y) s ≤ mixed J [V] := by
  obtain ⟨hd,hm⟩ := h.transfer c
  rw [cap_four hd hs]
  exact hm _ _ (support_good (zero_mem_Support4Cap ..)) hv ht
theorem pole_zero {I : Ideal Poly4} {H : ℕ} (h : deg4Cap I (1,0,0,0) ≤ H) :
    PoleBound I 0 H := by
  intro D hC
  rw [Window.jet_weight hC (by unfold Chamber4;decide) (by decide)] at h
  unfold Window.weight Window.pole at h
  rw [← Bezoutian4Cap7014.poleDivOfSet_congr hC flat_single]
  exact_mod_cast h
theorem Ready.pole (h : Ready Ω y S) (c : Chart J g y)
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V) (ht : y 0 ∈ V.map g.toLinearMap)
    {H : ℕ} (hle : mixed J [V] ≤ H) : PoleBound (curve y) 0 H := by
  apply pole_zero
  apply LE.le.trans _ hle
  apply h.cap c (by unfold Chamber4;decide) hv
  apply realize_support
  rw [flat_single]
  rintro d (rfl|hd)
  · simp only [MvPolynomial.monomial_zero',map_one]
    exact ⟨1,hv.1,map_one g⟩
  · rw [Set.mem_singleton_iff] at hd
    rw [hd,← MvPolynomial.X,MvPolynomial.aeval_X]
    exact ht
end Iris71.Physical
end
end

/- IrisCurveProject -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Parameter
open MvPolynomial («X» C aeval aeval_X aeval_C)
open Iris71.Descent
variable {k Ω E σ : Type} [Field k] [Field Ω] [Field E] [Algebra Ω E]
theorem direct_self (U : Submodule Ω E) : Direct Ω U := by
  intro g hg h
  apply (TensorProduct.lid Ω E).injective
  rw [map_zero]
  suffices (TensorProduct.lid Ω E) g = descend Ω Ω E g from this.trans h
  clear h hg
  induction g using TensorProduct.inductionOn with
  | tmul a b => rw [TensorProduct.lid_tmul,descend_tmul]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
theorem varied_sub {R : Type} [CommRing R] [Algebra k R] (x : R) (c : k) :
    varied k (x-algebraMap k R c) = varied k x := by
  have hc (t : R) : algebraMap k R c ∈ varied k t := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ c (varied_good t).1
  apply le_antisymm
  · apply span_le.mpr
    rintro _ (rfl|hd)
    · exact (varied_good x).1
    · rw [Set.mem_singleton_iff] at hd
      rw [hd]
      exact sub_mem (subset_span (by simp)) (hc _)
  · apply span_le.mpr
    rintro _ (rfl|hd)
    · exact (varied_good _).1
    · rw [Set.mem_singleton_iff] at hd
      rw [hd]
      simpa [varied] using add_mem (subset_span (R:=k)
        (show x-algebraMap k R c ∈ ({1,x-algebraMap k R c}: Set R) by simp)) (hc _)
variable [Infinite Ω] [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable {y : Fin 3 → E} {v : Fin 4 → E}
theorem degree_shifted (w : Ω) (hv : v = ![y 0,y 1,y 2,src E w])
    (hd : dim (RingHom.ker (aeval (R:=Ω) v)) ≤ 1) :
    mixed (RingHom.ker (aeval (R:=Ω) v)) [varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)] =
      finrank (FieldOf Ω) (aeval (R:=FieldOf Ω) y).range := by
  let D := FieldOf Ω
  let : Infinite D := Infinite.of_injective _ (algebraMap Ω D).injective
  let G := MvPolynomial (Fin 3) D
  let π : MvPolynomial (Fin 4) Ω →ₐ[Ω] G :=
    aeval ![«X» 0,«X» 1,«X» 2,algebraMap D G (parameter w)]
  let g : G →ₐ[D] E := aeval y
  let J := RingHom.ker g
  let z := fun _ : Fin 1 => («X» 3 - C w : MvPolynomial (Fin 4) Ω)
  have hz (i : Fin 1) : π (z i) = algebraMap D G (coeffMap Ω (Fin 1) («X» i)) := by
    rw [Subsingleton.elim i (0:Fin 1)]
    unfold π z
    rw [map_sub,aeval_X,aeval_C]
    change algebraMap D G (parameter w) - algebraMap Ω G w = _
    rw [parameter,map_add,← IsScalarTower.algebraMap_apply Ω D G,add_sub_cancel_right]
  have hπ (i : Fin 3) : ∃ j, π («X» j) = «X» i :=
    ⟨i.castSucc,by unfold π; rw [aeval_X]; fin_cases i <;> rfl⟩
  have hg : (g.restrictScalars Ω).comp π = aeval v := by
    ext i
    rw [AlgHom.comp_apply,hv,aeval_X]
    rw [aeval_X]
    change g _ = _
    fin_cases i
    · exact aeval_X y 0
    · exact aeval_X y 1
    · exact aeval_X y 2
    · exact g.commutes (parameter w)
  have he : RingHom.ker (aeval (R:=Ω) v) = J.comap π := by
    rw [← hg]
    rfl
  rw [he] at hd ⊢
  have hj : J.IsPrime := RingHom.ker_isPrime _
  have hm := fraction_model Ω (Fin 1)
  have hd' := project_dimension hm hz hπ hj (parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin] at hd'
  have h0 : dim J = 0 := by omega
  have h := project_mixed hm hz hπ hj (l:=[]) (by simp [ProperList])
    (by simpa only [List.length_append,directions_length,Fintype.card_fin,List.length_nil]
      using hd) h0.le
  rw [List.append_nil,List.map_nil,directions_single,zero_rank h0] at h
  change mixed (J.comap π) [varied Ω ((«X» 3 : MvPolynomial (Fin 4) Ω)-algebraMap Ω _ w)] = _ at h
  rw [varied_sub] at h
  exact h.trans (congrArg Nat.cast (Ideal.quotientKerEquivRange g).toLinearEquiv.finrank_eq)
end Iris71.Height
end
end

/- IrisPointCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
variable {k σ ι : Type} [Field k] [Infinite k] [Finite σ]
variable {I : Ideal (MvPolynomial σ k)}
variable {A : Submodule k (MvPolynomial σ k)} {f : MvPolynomial σ k}
variable {u : Finset ι} {z : ι → σ → k}
theorem point_cut (hp : I.IsPrime) (hd : dim I ≤ 1) (hA : Good A)
    (hf : f ∉ I) (ha : f ∈ A) (hi : Function.Injective z)
    (hu : ∀ i ∈ u, ∀ a ∈ I, aeval (z i) a = 0) (hz : ∀ i ∈ u, aeval (z i) f = 0) :
    (u.card : ℚ) ≤ mixed I [A] := by
  classical
  let P : ι → Ideal _ := fun i => RingHom.ker (aeval (R:=k) (z i))
  have hi' : Function.Injective P := by
    intro i j h
    apply hi
    funext a
    have hh : MvPolynomial.X a - C (z j a) ∈ P i := by
      rw [h]
      change aeval (R:=k) (z j) _ = 0
      simp
    change aeval (R:=k) (z i) _ = 0 at hh
    simpa [sub_eq_zero] using hh
  have hp' (i : ι) : (P i).IsPrime := RingHom.ker_isPrime _
  have ht (i : ι) (h : i ∈ u) : I < P i :=
    lt_of_le_not_ge (fun _ ha => hu i h _ ha) (fun hn => hf (hn (hz i h)))
  rcases u.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]
    exact mixed_nonneg (by simpa [ProperList] using hA) hd
  have hd' : dim I = 0+1 := by
    have := dim_strict hp (ht i hi) (hp' i).ne_top
    omega
  obtain ⟨S,hS⟩ := proper_cut hp hf hd'
  have hs : u.image P ⊆ S.toFinset := by
    intro Q h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    apply List.mem_toFinset.mpr
    apply hS.full _ (hp' j) (ht j hj).le (hz j hj)
    have := dim_strict hp (ht j hj) (hp' j).ne_top
    omega
  have hc := (Finset.card_le_card hs).trans (List.toFinset_card_le S)
  rw [Finset.card_image_of_injective _ hi'] at hc
  have hm (s : List (Ideal (MvPolynomial σ k))) (hh : ∀ J ∈ s, 1 ≤ mixed J []) :
      (s.length : ℚ) ≤ (s.map (fun J => mixed J [])).sum := by
    induction s with
    | nil => simp
    | cons a l ih =>
      have := hh a (by simp)
      have h' := ih (fun _ h => hh _ (List.mem_cons_of_mem _ h))
      rw [List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons,add_comm]
      exact add_le_add this h'
  refine le_trans (Nat.cast_le.mpr hc) (le_trans (hm S ?_) ?_)
  · intro J hj
    obtain ⟨h₁,_,_,h₂⟩ := hS.has _ hj
    exact zero_positive h₁ h₂
  · exact hS.globals [] A (by simp [ProperList]) rfl hA ha
end Iris71.Height
end
end

/- IrisPhysicalCut -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open MvPolynomial (aeval)
variable {Ω E σ ι : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {V : Submodule BaseField Poly4} {B : Submodule Ω (MvPolynomial σ Ω)}
def extend (Ω : Type) [Field Ω] [Algebra BaseField Ω] :
    Poly4 →ₐ[BaseField] MvPolynomial (Fin 4) Ω := aeval MvPolynomial.X
omit [Infinite Ω] [Algebra RatZ E] [IsScalarTower BaseField RatZ E] in
theorem extend_apply (v : Fin 4 → E) (f : Poly4) :
    aeval (R:=Ω) v (extend Ω f) = aeval v f := by
  have hh : ((aeval (R:=Ω) v).restrictScalars BaseField).comp (extend Ω) = aeval v := by
    ext i
    unfold extend
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact MvPolynomial.aeval_X (R:=Ω) v i
  exact DFunLike.congr_fun hh f
omit [Infinite Ω] [Finite σ] [IsScalarTower BaseField RatZ E] in
theorem realize_extend (h : Realize (aeval (coords y)) g V B) :
    Realize (aeval (R:=Ω) (coords y)) g (liftSystem Ω (extend Ω) V) B := by
  let a := aeval (R:=Ω) (coords y)
  have hh : liftSystem Ω (extend Ω) V ≤ (B.map g.toLinearMap).comap a.toLinearMap := by
    rw [liftSystem,span_le]
    rintro _ ⟨f,hf,rfl⟩
    change aeval (R:=Ω) (coords y) (extend Ω f) ∈ B.map g.toLinearMap
    rw [extend_apply]
    exact h f hf
  exact fun _ hf => hh hf
omit [IsScalarTower BaseField RatZ E] in
theorem Chart.geometric (c : Chart J g y) :
    let P := RingHom.ker (aeval (R:=Ω) (coords y))
    dim P ≤ 1 ∧ ∀ U W, Good U → Good W →
      Realize (aeval (R:=Ω) (coords y)) g U W → mixed P [U] ≤ mixed J [W] := by
  apply projection (fun _ => RingHom.mem_ker) c.vanish _ (fun _ _ => direct_self _) c.small
  apply realize_standard
  · rw [map_one]
    exact ⟨1,(standard_good σ Ω).1,map_one g⟩
  · intro i
    rw [MvPolynomial.aeval_X]
    exact c.linear i
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
def lifted (Ω : Type) [Field Ω] [Algebra BaseField Ω] (z : ι → Fin 4 → BaseField)
    (i : ι) : Fin 4 → Ω := algebraMap BaseField Ω ∘ z i
omit [Infinite Ω] in
theorem extend_point (z : ι → Fin 4 → BaseField) (i : ι) (f : Poly4) :
    aeval (R:=Ω) (lifted Ω z i) (extend Ω f) =
      algebraMap BaseField Ω (aeval (z i) f) := by
  rw [extend_apply]
  have hh : aeval (R:=BaseField) (lifted Ω z i) =
      (Algebra.ofId BaseField Ω).comp (aeval (z i)) := by
    ext a
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun hh f
omit [Infinite Ω] in
theorem lifted_injective {z : ι → Fin 4 → BaseField} (hz : Function.Injective z) :
    Function.Injective (lifted Ω z) := by
  intro i j hij
  apply hz
  funext a
  exact (algebraMap BaseField Ω).injective (congrFun hij a)
omit [IsScalarTower BaseField RatZ E] in
theorem Chart.census (c : Chart J g y) {z : ι → Fin 4 → BaseField} {t : Finset ι}
    {H n : ℕ} {w : Ω} (hw : seed E = src E w)
    (hz : Function.Injective z)
    (hP : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (lifted Ω z i) f = 0)
    (hV : Good V) (hB : Good B) (hv : Realize (aeval (coords y)) g V B)
    (hH : mixed J [B] ≤ H) (hn : finrank (FieldOf Ω) (aeval (R:=FieldOf Ω) y).range = n) :
    Census y V (varied BaseField (MvPolynomial.X 3)) H n t (fun i => aeval (z i)) := by
  intro d u hu hc f hf hf'
  let a := aeval (R:=Ω) (coords y)
  let P := RingHom.ker a
  let W := liftSystem Ω (extend Ω) V
  let Zwin := varied Ω (MvPolynomial.X 3 : MvPolynomial (Fin 4) Ω)
  have hW : Good W := hV.change_system Ω _
  have hZ : Good Zwin := varied_good _
  obtain ⟨hd,hm⟩ := c.geometric
  have hh : mixed P [W] ≤ H := le_trans (hm _ _ hW hB (realize_extend hv)) hH
  have hs : mixed P [Zwin] = n := by
    rw [← hn]
    apply degree_shifted w _ hd
    unfold coords
    rw [hw]
  have hf₀ : extend Ω f ∈ W^3*Zwin^d := by
    have h := change_mem Ω (extend Ω) hf
    have he : liftSystem Ω (extend Ω) (varied BaseField (MvPolynomial.X 3)) = Zwin := by
      rw [varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one]
      unfold extend
      rw [MvPolynomial.aeval_X]
      rfl
    rw [change_mul,change_pow,change_pow,he] at h
    exact h
  by_contra hnz
  have hnz' : extend Ω f ∉ P := by
    change ¬ a (extend Ω f) = 0
    rw [show a _ = _ from extend_apply (Ω:=Ω) (coords y) f]
    exact hnz
  have hh' := point_cut (u:=u) (RingHom.ker_isPrime a) hd ((hW.pow 3).mul (hZ.pow d))
    hnz' hf₀ (lifted_injective (Ω:=Ω) hz)
    (fun i hi _ h => hP i (hu hi) _ h) (fun i hi => by rw [extend_point,hf' i hi,map_zero])
  have hl : ProperList ([] : List (Submodule Ω (MvPolynomial (Fin 4) Ω))) := by simp [ProperList]
  rw [mixed_mul hl hd (hW.pow 3) (hZ.pow d),mixed_pow hl hd hW,mixed_pow hl hd hZ,hs] at hh'
  have hu' : (3:ℚ)*H+d*(n:ℚ)+1 ≤ u.card := by exact_mod_cast hc
  norm_num at hh'
  linarith
end Iris71.Physical
end
end

/- IrisPhysicalChart -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open MvPolynomial (aeval)
variable {Ω E σ ι : Type} [Field Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {B : Submodule Ω (MvPolynomial σ Ω)}
variable {z : ι → Fin 4 → BaseField} {t : Finset ι}
structure Data (J : Ideal (MvPolynomial σ Ω)) (g : MvPolynomial σ Ω →ₐ[Ω] E)
    (y : Fin 3 → E) (z : ι → Fin 4 → BaseField) (t : Finset ι)
    : Prop extends Chart J g y where
  injective : Function.Injective z
  samples : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (lifted Ω z i) f = 0
omit [IsScalarTower BaseField RatZ E] [Algebra BaseField E] [IsScalarTower BaseField Ω E] in
theorem Data.of_projection (h : ∀ f, f ∈ J ↔ g f = 0) (hd : dim J ≤ 1)
    (v : Fin 4 → MvPolynomial σ Ω) (hv : ∀ i, g (v i) = coords y i)
    (hl : ∀ i, v i ∈ standard σ Ω) (hz : Function.Injective z)
    (p : ι → σ → Ω) (hp : ∀ i ∈ t, ∀ f ∈ J, aeval (p i) f = 0)
    (hr : ∀ i ∈ t, ∀ j, aeval (p i) (v j) = lifted Ω z i j) : Data J g y z t := by
  have hh : g.comp (aeval v) = aeval (coords y) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hv]
  refine ⟨⟨h,hd,fun i => ⟨v i,hl i,hv i⟩⟩,hz,?_⟩
  intro i hi f hf
  have h' : (aeval (R:=Ω) (p i)).comp (aeval v) = aeval (lifted Ω z i) := by
    ext j
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hr i hi]
  rw [← h',AlgHom.comp_apply]
  apply hp i hi
  rw [h,← AlgHom.comp_apply g,hh]
  exact hf
theorem Data.evaluation (h : Data J g y z t) :
    ∀ i ∈ t, ∀ f ∈ curve y, MvPolynomial.eval (z i) f = 0 := by
  intro i hi f hf
  have hh := h.samples i hi (extend Ω f) (by rw [extend_apply]; exact (curve_iff y).mp hf)
  rw [extend_point,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at hh
  exact hh
end Iris71.Physical
end
end

/- IrisGeoCharts -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep point4)
open Quartz71.Census (rectPoint)
open Koala7000.IsolatedJet22J (RatZ)
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
def jet (f : R →ₐ[Ω] E) (keep : Keep) : Fin 3 → E :=
  ![f (MvPolynomial.X 0),if keep.first then f (MvPolynomial.X 1) else 0,
    if keep.second then f (MvPolynomial.X 2) else 0]
def conjugate (f : R →ₐ[Ω] E) (w : K) :=
  f (MvPolynomial.X 4) + algebraMap Ω E (label (σ w))
def pair (f : R →ₐ[Ω] E) (w : K) : Fin 3 → E :=
  ![f (MvPolynomial.X 0),conjugate f w,0]
theorem conjugate_trans (hf : ∀ x, x ∈ J ↔ f x = 0) (ht : Nonconstant J 4) (w : K) :
    Transcendental Ω (conjugate f w) := by
  intro ha
  have hx := ha.sub (isAlgebraic_algebraMap (A:=E) (label (σ w)))
  apply coordinate_trans hf ht
  simpa only [conjugate,add_sub_cancel_right] using hx
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
theorem Fibre.shift (hf : Fibre J f) (w : K) :
    f (MvPolynomial.X 3 + MvPolynomial.C (label w)) = src E (label w) := by
  rw [map_add,hf.seed,src_eq]
  exact congrArg (_ + ·) (f.commutes _)
variable [Algebra RatZ E]
theorem Fibre.jet_data (hf : Fibre J f) (hd : dim J ≤ 1) (hz : On G w J Γ)
    (hs : Physical.seed E = src E (label w)) (keep : Keep) :
    Data J f (jet f keep) (point4 keep G) Γ := by
  apply Data.of_projection hf.vanish hd (jetMap keep w) _ (jet_linear w keep)
    (jet_injective G keep) (point G w) hz (fun z _ => jet_actual G w z keep)
  intro i
  fin_cases i
  · rfl
  · by_cases h : keep.first = true <;> simp [jetMap,Physical.coords,jet,h]
  · by_cases h : keep.second = true <;> simp [jetMap,Physical.coords,jet,h]
  · exact (hf.shift w).trans hs.symm
theorem Fibre.rect_data (hf : Fibre J f) (hd : dim J ≤ 1) (hz : On G w J Γ)
    (hs : Physical.seed E = src E (label w)) :
    Data J f (pair f w) (rectPoint G) Γ := by
  apply Data.of_projection hf.vanish hd (rectMap w) _ (rect_linear w)
    (rect_injective G) (point G w) hz (fun z _ => rect_actual G w z)
  intro i
  fin_cases i
  · rfl
  · change f (MvPolynomial.X 4 + MvPolynomial.C (label (σ w))) = conjugate f w
    rw [map_add,conjugate]
    exact congrArg (_ + ·) (f.commutes _)
  · exact map_zero f
  · exact (hf.shift w).trans hs.symm
end Iris71.Geo
end
end

/- IrisPhysicalProject -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open MvPolynomial (aeval)
variable {Ω E σ ι D : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ] [Field D]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {V : Submodule BaseField Poly4} {B : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
theorem recorded_range (D : Type) [Field D] [Algebra D E] [Algebra RatZ D] [IsScalarTower RatZ D E]
    (y : Fin 3 → E) (V : Submodule BaseField Poly4) :
    ∀ x ∈ Recorded y V, x ∈ (aeval (R:=D) y).range := by
  let A := (aeval (R:=D) y).range
  let A' := (A.restrictScalars RatZ).restrictScalars BaseField
  have hc (i : Fin 4) : coords y i ∈ A' := by
    fin_cases i
    · exact ⟨MvPolynomial.X 0,MvPolynomial.aeval_X y 0⟩
    · exact ⟨MvPolynomial.X 1,MvPolynomial.aeval_X y 1⟩
    · exact ⟨MvPolynomial.X 2,MvPolynomial.aeval_X y 2⟩
    · exact (A.restrictScalars RatZ).algebraMap_mem (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
  rintro _ ⟨f,_,rfl⟩
  exact aeval_mem A' _ hc f
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
theorem Chart.dichotomy [Normal BaseField Ω] (c : Chart J g y)
    {z : ι → Fin 4 → BaseField} {t : Finset ι} {H : ℕ} {w : Ω} (hw : seed E = src E w)
    (hz : Function.Injective z)
    (hP : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (lifted Ω z i) f = 0)
    (hV : Good V) (hB : Good B) (hv : Realize (aeval (coords y)) g V B)
    (hH : mixed J [B] ≤ H) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hy : ∀ i, y i ∈ Recorded y V) (hi : ∀ x ∈ Recorded y V, x ∈ image y S)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ span (FieldOf Ω) (Recorded y V : Set E)) :
    t.card ≤ 6*H ∨ Ready Ω y S := by
  let D := FieldOf Ω
  let A := (aeval (R:=D) y).range
  let U := span D (Recorded y V : Set E)
  have ha : U = A.toSubmodule := by
    apply le_antisymm
    · exact span_le.mpr (fun _ hx => recorded_range D y V _ hx)
    · rintro _ ⟨p,rfl⟩
      exact hspan p
  have hdim : finrank D A = finrank D U := by rw [ha,Subalgebra.finrank_toSubmodule]
  obtain ⟨b,hb,hs,hl⟩ := exists_fun_fin_finrank_span_eq D (Recorded y V : Set E)
  have hp : 0 < finrank D U := by rw [← hdim]; exact finrank_pos
  have hn' : finrank D U < p7000 := (Submodule.finrank_le _).trans_lt hn
  have hg : ∀ x ∈ (Recorded y V)^2, x ∈ span D (Set.range b) := by
    intro x hx
    rw [hs]
    change x ∈ U
    rw [ha]
    rw [sq] at hx
    exact Submodule.mul_induction_on hx
      (fun _ h _ h' => A.mul_mem (recorded_range D y V _ h) (recorded_range D y V _ h'))
      (fun _ _ h h' => A.add_mem h h')
  have hf := fractions (E:=E) w
  rw [← hw] at hf
  have hZ := varied_good (K:=BaseField) (MvPolynomial.X 3 : Poly4)
  exact from_basis (D:=D) (Ω:=Ω) h0 hp hn' (Module.Finite.iff_fg.mp hV.2) hV.1
    (Module.Finite.iff_fg.mp hZ.2) hZ.1 (subset_span (by simp)) hy hi hl hb hg
    hw.symm (trans w) hf (c.census hw hz hP hV hB hv hH hdim)
end Iris71.Physical
end
end

/- IrisPhysicalSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Bezoutian3Cap7000 (embed3 proj3 toPoly3Z_monomial_embed3)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap3)
open Quartz71.Census (Slice Rectangle)
open MvPolynomial (aeval monomial restrictSupport)
def window (S : Set (Fin 3 →₀ ℕ)) : Submodule BaseField Poly4 :=
  restrictSupport BaseField (embed3 '' S)
def value {E : Type} [Field E] (y : Fin 3 → E) (m : Fin 3 →₀ ℕ) :=
  y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ m 2
def space {E : Type} [Field E] (D : Type) [Field D] [Algebra D E]
    (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) : Submodule D E := span D (value y '' S)
variable {E D : Type} [Field E] [Field D] [Algebra D E]
variable {S : Set (Fin 3 →₀ ℕ)} {y : Fin 3 → E}
theorem eval_jet (D : Type) [Field D] [Algebra D E] (y : Fin 3 → E) (m : Fin 3 →₀ ℕ) :
    aeval y (monomial m (1 : D)) = value y m := by
  rw [MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three,map_mul,map_mul,map_pow,map_pow,map_pow]
  simp [value]
theorem window_good (h₀ : 0 ∈ S) (h : S.Finite) : Good (window S) := by
  let : Finite (embed3 '' S) := (h.image _).to_subtype
  exact support_good ⟨0,h₀,by simp [embed3]⟩
theorem slice_flat (s : Cap4) : embed3 '' Slice s = flat s := by
  ext m
  constructor
  · rintro ⟨a,ha,rfl⟩
    simp [flat,Support4Cap,embed3]
    simpa [Quartz71.Census.Slice,Support4Cap3] using ha
  · intro hm
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hm
    refine ⟨proj3 m,?_,?_⟩
    · simpa [Quartz71.Census.Slice,Support4Cap3,proj3] using And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))
    · ext i
      fin_cases i <;> simp [embed3,proj3] <;> omega
variable [Algebra BaseField E] [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
theorem window_eval (y : Fin 3 → E) (m : Fin 3 →₀ ℕ) :
    aeval (coords y) (monomial (embed3 m) (1:BaseField)) = value y m := by
  rw [← eval,toPoly3Z_monomial_embed3,eval_jet]
theorem record_eq (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) :
    Recorded y (window S) = space BaseField y S := by
  rw [Recorded,window,MvPolynomial.restrictSupport_eq_span,Submodule.map_span,
    Set.image_image,Set.image_image,space]
  simp only [AlgHom.toLinearMap_apply,window_eval]
theorem image_eq (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) :
    image y S = space RatZ y S := by simp only [image,eval_jet,space]
theorem record_image (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) :
    ∀ x ∈ Recorded y (window S), x ∈ image y S := by
  rw [record_eq,image_eq]
  exact fun _ hx => (span_le_restrictScalars (R:=BaseField) (S:=RatZ) _) hx
theorem record_coords (h : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ S) :
    ∀ i, y i ∈ Recorded y (window S) := by
  intro i
  rcases h i with he|hi
  · rw [he]; exact zero_mem _
  · rw [record_eq]
    apply subset_span
    exact ⟨_,hi,by fin_cases i <;> simp [value]⟩
variable [Algebra RatZ D] [IsScalarTower RatZ D E]
theorem record_span (h : ∀ p, aeval (R:=D) y p ∈ space D y S) :
    ∀ p, aeval (R:=D) y p ∈ span D (Recorded y (window S) : Set E) := by
  rw [record_eq,space]
  let : Algebra BaseField D := ((algebraMap RatZ D).comp (algebraMap BaseField RatZ)).toAlgebra
  let : IsScalarTower BaseField D E := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply BaseField RatZ E,IsScalarTower.algebraMap_apply RatZ D E]
    rfl
  rw [span_span_of_tower]
  exact h
end Iris71.Physical
end
end

/- IrisPhysicalSwap -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval monomial rename renameEquiv)
open Iris71.Descent
variable {E Ω σ : Type*} [Field E] [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable (y : Fin 3 → E)
def s3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def s4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def flipped : Fin 3 → E := y ∘ s3
theorem flipped_coords : coords (flipped y) = coords y ∘ s4 := by
  funext i
  fin_cases i <;> rfl
def exchange : Poly3Z ≃ₐ[RatZ] Poly3Z := renameEquiv RatZ s3
theorem exchange_ideal :
    (curve (flipped y)).map toPoly3Z =
      ((curve y).map toPoly3Z).map (exchange : Poly3Z →+* Poly3Z) := by
  rw [generic,generic]
  refine Eq.trans ?_ (Ideal.map_comap_of_equiv (I:=RingHom.ker (aeval (R:=RatZ) y))
    exchange.toRingEquiv).symm
  ext p
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  change aeval (flipped y) p = 0 ↔ aeval y (rename s3.symm p) = 0
  rw [MvPolynomial.aeval_rename]
  rfl
def swapPayload : Payload y ≃ₐ[RatZ] Payload (flipped y) :=
  Ideal.quotientEquivAlg _ _ exchange (exchange_ideal y)
theorem swap_payload_mk (p : Poly3Z) :
    swapPayload y (Ideal.Quotient.mk _ p) =
    Ideal.Quotient.mk _ (rename s3 p) := rfl
theorem spans_all : Spans (curve y) Set.univ := by
  apply spans
  intro p
  rw [MvPolynomial.as_sum p,map_sum]
  apply sum_mem
  intro d hd
  have he : monomial d (p.coeff d) = p.coeff d • (monomial d (1:RatZ)) :=
    by simp [MvPolynomial.smul_monomial]
  rw [he,map_smul]
  exact smul_mem _ _ (subset_span ⟨d,Set.mem_univ _,rfl⟩)
variable {y}
theorem flip_core (hc : Core (curve y)) (ht : Transcendental BaseField (y 1)) :
    Core (curve (flipped y)) := by
  letI := hc.fin_over_z
  let e := swapPayload y
  have he := e.toLinearEquiv.finrank_eq
  have hf : Module.Finite RatZ (Payload (flipped y)) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  have hp : 1 ≤ finrank RatZ (Payload (flipped y)) := hc.deg_pos.trans_eq he
  have hn : finrank RatZ (Payload (flipped y)) < p7000 := he.symm.trans_lt hc.deg_lt_p
  refine ⟨?_,dom _ seed_transcendental,dom _ ht,hf,hp,hn⟩
  letI := RingHom.ker_isPrime (aeval (R:=RatZ) (flipped y))
  exact Ideal.comap_isPrime _ _
theorem Ready.flip (h : Ready Ω y S) (ht : Transcendental BaseField (y 1)) :
    Ready Ω (flipped y) Set.univ := by
  refine ⟨flip_core h.core ht,spans_all _,?_⟩
  intro V hv
  apply Direct.mono (h.direct _ (hv.map (rename s4).toLinearMap))
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨_,⟨p,hp,rfl⟩,?_⟩
  change aeval (coords y) (rename s4 p) = aeval (coords (flipped y)) p
  rw [MvPolynomial.aeval_rename,flipped_coords]
theorem Chart.flip (h : Chart J g y) : Chart J g (flipped y) :=
  ⟨h.vanish,h.small,fun i => by rw [flipped_coords];exact h.linear (s4 i)⟩
end Iris71.Physical
end
end

/- IrisPhysicalPlaces -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (baseFieldEquivRatFunc toPoly3Z_X_lt)
variable {C : Ideal Poly4} {a d : ℕ}
abbrev FieldX (hC : Witness C a) := FiberX L (CurveK4 C hC)
def underlying (hC : Witness C a) : FieldX hC ≃+* (Poly3Z ⧸ C.map toPoly3Z) :=
  (toFX L (CurveK4 C hC)).symm.trans (CurveK4.ringEquivQuot C hC)
theorem underlying_base (hC : Witness C a) (r : BaseField) :
    underlying hC (algebraMap (RatFunc L) (FieldX hC) (baseFieldEquivRatFunc r)) =
      algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z) (algebraMap BaseField RatZ r) := by
  rw [← evalFX_C]
  change CurveK4.ringEquivQuot C hC (CurveK4.fromPoly4 C hC (MvPolynomial.C r)) = _
  rw [CurveK4.fromPoly4_C]
  rfl
theorem underlying_coord (hC : Witness C a) (i : Fin 3) :
    underlying hC (evalFX hC (MvPolynomial.X i.castSucc)) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  change Ideal.Quotient.mk _ (toPoly3Z (MvPolynomial.X i.castSucc)) = _
  rw [toPoly3Z_X_lt]
variable {E : Type*} [Field E] [Algebra RatZ E] [Algebra BaseField E]
variable [IsScalarTower BaseField RatZ E] {y : Fin 3 → E}
variable (hc : Witness (curve y) a) (hd : Witness (curve (flipped y)) d)
def exchangeFX : FieldX hc ≃ₐ[RatFunc L] FieldX hd where
  __ := ((underlying hc).trans (swapPayload y).toRingEquiv).trans (underlying hd).symm
  commutes' r := by
    obtain ⟨u,rfl⟩ := baseFieldEquivRatFunc.surjective r
    apply (underlying hd).injective
    change underlying hd ((underlying hd).symm (swapPayload y (underlying hc (algebraMap (RatFunc L) (FieldX hc) (baseFieldEquivRatFunc u))))) = _
    rw [RingEquiv.apply_symm_apply,underlying_base,underlying_base,AlgEquiv.commutes]
theorem exchangeFX_coordinate :
    exchangeFX hc hd (evalFX hc (MvPolynomial.X 1)) = evalFX hd (MvPolynomial.X 0) := by
  apply (underlying hd).injective
  change underlying hd ((underlying hd).symm (swapPayload y
    (underlying hc (evalFX hc (MvPolynomial.X (Fin.castSucc 1)))))) =
      underlying hd (evalFX hd (MvPolynomial.X (Fin.castSucc 0)))
  rw [RingEquiv.apply_symm_apply,underlying_coord,underlying_coord,swap_payload_mk,
    MvPolynomial.rename_X]
  rfl
end Iris71.Physical
end
end

/- IrisPhysicalPole -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 Bezoutian4Cap7014
variable {C : Ideal Poly4} {a d : ℕ}
def simple (hc : Witness C a) (i : Fin 4) :=
  poleDivOfSet hc ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))
theorem simple_at (hc : Witness C a) (i : Fin 4) (v : Place (RatFunc L) (FieldX hc)) :
    simple hc i v =
      ((max 0 (-Place.ord (RatFunc L) (FieldX hc) v (evalFX hc (MvPolynomial.X i)))).toNat : ℤ) := by
  classical
  let S := ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))
  have hs : S.toFinite.toFinset = {0,Finsupp.single i 1} := by ext; simp [S]
  have ho : Place.ord (RatFunc L) (FieldX hc) v 1 = 0 := by simp [Place.ord]
  unfold simple
  rw [poleDivOfSet_apply,hs,Finset.sup_insert,Finset.sup_singleton]
  simp [MvPolynomial.monomial_zero',MvPolynomial.X,ho]
variable {E : Type*} [Field E] [Algebra RatZ E] [Algebra BaseField E]
variable [IsScalarTower BaseField RatZ E] {y : Fin 3 → E}
theorem simple_swap (hc : Witness (curve y) a) (hd : Witness (curve (flipped y)) d) :
    Divisor.deg (RatFunc L) (FieldX hd) (simple hd 0) =
    Divisor.deg (RatFunc L) (FieldX hc) (simple hc 1) := by
  obtain ⟨e,_,ho,he⟩ := exists_place_equiv_of_ringEquiv (exchangeFX hc hd)
  have hv (P : Place (RatFunc L) (FieldX hc)) : simple hd 0 (e P) = simple hc 1 P := by
    rw [simple_at,simple_at,← exchangeFX_coordinate hc hd,ho]
  have hs : (simple hd 0).support = (simple hc 1).support.map e.toEmbedding := by
    ext Q
    simp only [Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨e.symm Q,?_,e.apply_symm_apply Q⟩
      rwa [← hv,e.apply_symm_apply]
    · rintro ⟨P,hP,rfl⟩
      rwa [hv]
  unfold Divisor.deg
  rw [Finsupp.sum,Finsupp.sum,hs,Finset.sum_map]
  exact Finset.sum_congr rfl fun P _ => by simp only [Equiv.toEmbedding_apply,hv,he]
variable {Ω σ : Type*} [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
open Atlas71.Multi
theorem Ready.pole_one (h : Ready Ω y S) (c : Chart J g y)
    (ht : Transcendental BaseField (y 1))
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V) (hx : y 1 ∈ V.map g.toLinearMap)
    {H : ℕ} (hle : mixed J [V] ≤ H) : PoleBound (curve y) 1 H := by
  have h' := h.flip ht
  obtain ⟨d,hd⟩ := h'.core.witness
  have hp := h'.pole c.flip hv hx hle d hd
  intro a hc
  exact (simple_swap hc hd).symm.trans_le hp
end Iris71.Physical
end
end

/- IrisPhysicalPrice -/
section
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3 Support4Cap3_finite zero_mem_Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable {Ω E σ : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E] [Normal BaseField Ω]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {W : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
variable {r : I → K} {G F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Data.alternative {z : K → Fin 4 → BaseField} (c : Data J g y z Γ)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hS : 0 ∈ S) (hf : S.Finite) (hy : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ S)
    (hW : Good W) (hw : ∀ m ∈ S, value y m ∈ W.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y S) :
    (Γ.card : ℚ) ≤ 6 * mixed J [W] ∨ Ready Ω y S := by
  have he : Realize (aeval (coords y)) g (window S) W := by
    apply realize_support
    rintro _ ⟨m,hm,rfl⟩
    rw [window_eval]
    exact hw _ hm
  have hh : mixed J [W] = ((symbol J [W]).toNat : ℚ) := by
    have hh := symbol_lower (l:=[W]) (I:=J) (by simpa [ProperList] using hW) c.small
    unfold mixed
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
  rcases c.toChart.dichotomy hv c.injective c.samples (window_good hS hf) hW he hh.le hn h0
    (record_coords hy) (record_image y S) (record_span hspan) with hl|hr
  · left;rw [hh];exact_mod_cast hl
  · exact .inr hr
theorem Data.jet {keep : Keep} {s : Cap4} (c : Data J g y (point4 keep G) Γ)
    (h : Quartz71.Input r G t B V F a w) (hΓ : Γ ⊆ t)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hk : Admissible keep s) (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178363 (131071 + (B.natDegree-a)) s < 129*p7000)
    (hy : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ Quartz71.Census.Slice s)
    (hW : Good W) (hw : ∀ m ∈ Quartz71.Census.Slice s, value y m ∈ W.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y (Quartz71.Census.Slice s)) :
    (10000 : ℚ) * Γ.card ≤ (Kcost1 178363 (131071 + (B.natDegree-a)) s : ℚ) * mixed J [W] := by
  rcases c.alternative hv hn h0 (zero_mem_Support4Cap3 ..) (Support4Cap3_finite ..) hy hW hw hspan
    with hl|hr
  · have hmin : (89000:ℚ) ≤ Kcost1 178363 (131071 + (B.natDegree-a)) s := by
      exact_mod_cast (le_max_left _ _ : 89000 ≤ Kcost1 178363 (131071 + (B.natDegree-a)) s)
    have hh := mixed_nonneg (l:=[W]) (I:=J) (by simpa [ProperList] using hW) c.small
    linarith only [hl,hh,mul_le_mul_of_nonneg_right hmin hh]
  · have he := h.spanning hΓ keep hk hch hp heps hr.core hr.spans c.evaluation
    push_cast at he
    refine he.trans (mul_le_mul_of_nonneg_left (hr.cap c.toChart hch hW ?_) (Nat.cast_nonneg _))
    apply realize_support
    rw [← slice_flat]
    rintro _ ⟨m,hm,rfl⟩
    rw [window_eval]
    exact hw _ hm
end Iris71.Physical
end
end

/- IrisPhysicalRect -/
section
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3 Support4Cap3_finite zero_mem_Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable {Ω E σ : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E] [Normal BaseField Ω]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {W : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
variable {r : I → K} {G F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Atlas71 (pow_inc)
theorem rectangle_finite (d a : ℕ) : (Rectangle d a).Finite := by
  apply (Support4Cap3_finite (d+a) a 0 a).subset
  rintro m ⟨h₀,h₁,h₂⟩
  exact ⟨by omega,by omega,by omega,by omega⟩
theorem mixed_nat (hW : Good W) (hd : dim J ≤ 1) : ∃ H : ℕ, mixed J [W] = H := by
  have hh := symbol_lower (l:=[W]) (I:=J) (by simpa [ProperList] using hW) hd
  refine ⟨(symbol J [W]).toNat,?_⟩
  unfold mixed
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
theorem rectangle_system (d₁ b : ℕ) {U T : Submodule Ω (MvPolynomial σ Ω)}
    (hd : dim J ≤ 1)
    (hU : Good U) (hu : y 0 ∈ U.map g.toLinearMap) (hT : Good T) (ht : y 1 ∈ T.map g.toLinearMap) :
    ∃ M, Good M ∧ mixed J [M] = d₁*mixed J [U] + b*mixed J [T] ∧
      ∀ m ∈ Rectangle d₁ b, value y m ∈ M.map g.toLinearMap := by
  let M := U^d₁*T^b
  have hm : Good M := (hU.pow d₁).mul (hT.pow b)
  have hw (m : Fin 3 →₀ ℕ) (h : m ∈ Rectangle d₁ b) : value y m ∈ M.map g.toLinearMap := by
    obtain ⟨d,e,f⟩ := h
    rw [value,f,pow_zero,mul_one]
    unfold M
    rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
    have hu' : (1:E) ∈ U.map g.toLinearMap := ⟨1,hU.1,map_one g⟩
    have ht' : (1:E) ∈ T.map g.toLinearMap := ⟨1,hT.1,map_one g⟩
    exact mul_mem_mul (pow_inc hu' d (Submodule.pow_mem_pow _ hu _))
      (pow_inc ht' e (Submodule.pow_mem_pow _ ht _))
  refine ⟨M,hm,?_,hw⟩
  have hh : ProperList ([] : List (Submodule Ω (MvPolynomial σ Ω))) := by simp [ProperList]
  unfold M
  rw [mixed_mul hh hd (hU.pow d₁) (hT.pow b),mixed_pow hh hd hU,
    mixed_pow hh hd hT]
theorem Data.rectangle {U T : Submodule Ω (MvPolynomial σ Ω)} {b : ℕ}
    (c : Data J g y (rectPoint G) Γ) (h : Quartz71.Input r G t B V F a w) (hΓ : Γ ⊆ t)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000) (hb : 1 ≤ b)
    (h0 : Transcendental BaseField (y 0)) (h1 : Transcendental BaseField (y 1)) (h2 : y 2 = 0)
    (hU : Good U) (hu : y 0 ∈ U.map g.toLinearMap) (hT : Good T) (ht : y 1 ∈ T.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y (Rectangle 1000 b)) :
    (10000 : ℚ)*Γ.card ≤ 89000 * (1000*mixed J [U] + b*mixed J [T]) := by
  obtain ⟨M,hm,he,hw⟩ := rectangle_system 1000 b c.small hU hu hT ht
  have hy (i : Fin 3) : y i = 0 ∨ Finsupp.single i 1 ∈ Rectangle 1000 b := by
    fin_cases i
    · exact .inr (by simp [Rectangle])
    · exact .inr (by simp [Rectangle,hb])
    · exact .inl h2
  rcases c.alternative hv hn h0 (by simp [Rectangle]) (rectangle_finite 1000 b) hy hm hw hspan
    with hl|hr
  · rw [he] at hl
    norm_num at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℚ) Γ.card]
  · obtain ⟨H,hH⟩ := mixed_nat hU c.small
    obtain ⟨n,hn⟩ := mixed_nat hT c.small
    rw [hH,hn]
    exact_mod_cast h.rectangle hΓ hr.core hr.spans (hr.pole c.toChart hU hu hH.le)
      (hr.pole_one c.toChart h1 hT ht hn.le) c.evaluation
end Iris71.Physical
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPlaneDegree -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k : Type*} [Field k] {F G : k[X][Y]} {x y d w i j : ℕ}
def stretch : k[X][Y] →+* k[X][Y] :=
  eval₂RingHom (mapRingHom C) (C («X» : k[X]) * «X»)
def total (F : k[X][Y]) : ℕ := (stretch F).natDegree
theorem stretch_coeff (F : k[X][Y]) (t j : ℕ) :
    ((stretch F).coeff t).coeff j =
      if j ≤ t then (F.coeff j).coeff (t-j) else 0 := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,coeff_add,hp,hq]
    split <;> simp
  | monomial n p =>
    change ((eval₂ (mapRingHom C) (C («X» : k[X]) * «X») (monomial n p)).coeff t).coeff j = _
    rw [eval₂_monomial,mul_pow,← mul_assoc,coeff_mul_X_pow']
    rw [coeff_monomial,Finsupp.single_apply]
    rw [show (mapRingHom (C : k →+* k[X])) p = p.map C by rfl,← C_pow]
    by_cases hnj : n = j
    · subst j
      rw [ite_eq_left (rfl : n = n)]
      by_cases hnt : n ≤ t
      · rw [ite_eq_left hnt,ite_eq_left hnt,coeff_mul_C,coeff_map,coeff_C_mul,
          coeff_X_pow,ite_eq_left rfl,mul_one]
      · rw [ite_eq_right hnt,ite_eq_right hnt,coeff_zero]
    · rw [ite_eq_right hnj,coeff_zero,ite_self]
      by_cases hnt : n ≤ t
      · rw [ite_eq_left hnt,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow,
          ite_eq_right (Ne.symm hnj),mul_zero]
      · rw [ite_eq_right hnt,coeff_zero]
theorem stretch_slot (F : k[X][Y]) (i j : ℕ) :
    ((stretch F).coeff (i+j)).coeff j = (F.coeff j).coeff i := by
  simp [stretch_coeff]
theorem stretch_ne (hF : F ≠ 0) : stretch F ≠ 0 := by
  intro h
  apply hF
  ext i j
  rw [← stretch_slot,h]
  simp
theorem total_mul (hF : F ≠ 0) (hG : G ≠ 0) :
    total (F*G) = total F + total G := by
  unfold total
  rw [map_mul,natDegree_mul (stretch_ne hF) (stretch_ne hG)]
theorem total_mul_le (F G : k[X][Y]) : total (F*G) ≤ total F + total G := by
  unfold total
  rw [map_mul]
  exact natDegree_mul_le
theorem total_sub_le (F G : k[X][Y]) : total (F-G) ≤ max (total F) (total G) := by
  unfold total
  rw [map_sub]
  exact natDegree_sub_le _ _
theorem total_le_iff : total F ≤ x ↔
    ∀ i j, x < i+j → (F.coeff j).coeff i = 0 := by
  constructor
  · intro h i j hij
    rw [← stretch_slot, coeff_eq_zero_of_natDegree_lt (h.trans_lt hij),coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro t ht
    ext j
    rw [stretch_coeff,coeff_zero]
    split
    · exact h _ _ (by omega)
    · rfl
theorem coeff_total_le (h : total F ≤ x) (hj : F.coeff j ≠ 0) :
    (F.coeff j).natDegree + j ≤ x := by
  by_contra! hlt
  have hz := total_le_iff.mp h _ _ hlt
  rw [coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr hj) hz
theorem vertical_le_total (F : k[X][Y]) : F.natDegree ≤ total F := by
  by_cases hf : F = 0
  · simp [hf]
  have h := coeff_total_le (le_refl (total F))
    (show F.coeff F.natDegree ≠ 0 by simpa using leadingCoeff_ne_zero.mpr hf)
  omega
def Box (F : k[X][Y]) (d w : ℕ) : Prop := total F ≤ d ∧ F.natDegree ≤ w
theorem Box.coeff_zero (h : Box F d w) (hi : d < i+j ∨ w < j) :
    (F.coeff j).coeff i = 0 := by
  rcases hi with h₁|h₁
  · exact total_le_iff.mp h.1 i j h₁
  · rw [coeff_eq_zero_of_natDegree_lt (h.2.trans_lt h₁),Polynomial.coeff_zero]
theorem Box.of_coeff (h : ∀ i j, d < i+j ∨ w < j → (F.coeff j).coeff i = 0) :
    Box F d w := by
  refine ⟨total_le_iff.mpr (fun i j hij => h i j (.inl hij)),?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  exact (h i j (.inr hj)).trans (Polynomial.coeff_zero _).symm
theorem Box.mul (hF : Box F d w) (hG : Box G x y) : Box (F*G) (d+x) (w+y) :=
  ⟨(total_mul_le F G).trans (Nat.add_le_add hF.1 hG.1),
    natDegree_mul_le.trans (Nat.add_le_add hF.2 hG.2)⟩
end Iris71.Plane
end
end

/- IrisPlaneBasis -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
def shape (d w : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (w+1)).sigma fun j => range (d+1-j)
variable {k : Type*} [Field k] {d w i j : ℕ}
theorem mem_shape : (⟨j,i⟩ : Σ _ : ℕ, ℕ) ∈ shape d w ↔ i+j ≤ d ∧ j ≤ w := by
  simp only [shape,mem_sigma,mem_range]
  omega
theorem shape_card (h : w ≤ d+1) :
    2*(shape d w).card + w*(w+1) = (w+1)*(2*d+2) := by
  simp only [shape,card_sigma,card_range]
  induction w with
  | zero => simp;omega
  | succ w ih =>
    rw [sum_range_succ]
    have hh := ih (by omega)
    have he := Nat.sub_add_cancel h
    nlinarith only [hh,he]
def build (d w : ℕ) : (↥(shape d w) → k) →ₗ[k] k[X][Y] where
  toFun c := ∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p))
  map_add' c e := by simp [sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    refine sum_congr rfl fun p _ => ?_
    ext i j
    simp only [AddMonoidAlgebra.coeff_smul_apply,coeff_monomial,Finsupp.single_apply]
    split_ifs <;> simp [Finsupp.single_apply, mul_ite]
theorem build_coeff (c : ↥(shape d w) → k) (h : (⟨j,i⟩ : Σ _ : ℕ, ℕ) ∈ shape d w) :
    ((build d w c).coeff j).coeff i = c ⟨⟨j,i⟩,h⟩ := by
  change ((∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p)) :
    k[X][Y]).coeff j).coeff i = _
  simp only [finsetSum_coeff]
  rw [sum_eq_single_of_mem (⟨⟨j,i⟩,h⟩ : ↥(shape d w)) (mem_univ _)]
  · rw [coeff_monomial_same,coeff_monomial_same]
  · rintro ⟨⟨l,u⟩,hp⟩ _ hn
    by_cases hl : j = l
    · subst l
      have hi : i ≠ u := by
        rintro rfl
        exact hn rfl
      rw [coeff_monomial_same,coeff_monomial_of_ne _ hi]
    · rw [coeff_monomial_of_ne _ hl, coeff_zero]
theorem build_box (c : ↥(shape d w) → k) : Box (build d w c) d w := by
  apply Box.of_coeff
  intro i j hij
  change ((∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p)) :
    k[X][Y]).coeff j).coeff i = 0
  simp only [finsetSum_coeff]
  apply sum_eq_zero
  rintro ⟨⟨l,u⟩,hp⟩ _
  have := mem_shape.mp hp
  by_cases hl : j = l
  · subst l
    rw [coeff_monomial_same,coeff_monomial_of_ne _ (show i ≠ u by omega)]
  · rw [coeff_monomial_of_ne _ hl, coeff_zero]
theorem build_zero {c : ↥(shape d w) → k} (h : build d w c = 0) : c = 0 := by
  funext p
  rcases p with ⟨⟨j,i⟩,hp⟩
  rw [← build_coeff c hp,h]
  simp
def sample (d w u v : ℕ) : k[X][Y] →ₗ[k] (↥(shape d w) → k) where
  toFun P p := (P.coeff (v+p.val.1)).coeff (u+p.val.2)
  map_add' P Q := by funext p; simp
  map_smul' a P := by funext p; simp
theorem sample_zero {u v : ℕ} {F : k[X][Y]} (hz : sample d w u v F = 0)
    (hd : i+j ≤ d) (hw : j ≤ w) : (F.coeff (v+j)).coeff (u+i) = 0 :=
  congrFun hz ⟨⟨j,i⟩,mem_shape.mpr ⟨hd,hw⟩⟩
end Iris71.Plane
end
end

/- IrisPlaneSequence -/
section
noncomputable section
open Polynomial Finset
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable (α : E) (f : E →ₗ[k] k)
def phiCoeff (γ : E) (i : ℕ) : k :=
  ∑ j ∈ range (minpoly k α).natDegree,
    (minpoly k α).coeff (i+j+1) * f (α^j * γ)
def phiPoly (γ : E) : k[X] :=
  ∑ i ∈ range (minpoly k α).natDegree, monomial i (phiCoeff α f γ i)
theorem phiCoeff_zero (γ : E) {i : ℕ} (hi : (minpoly k α).natDegree ≤ i) :
    phiCoeff α f γ i = 0 := by
  apply sum_eq_zero
  intro j _
  rw [coeff_eq_zero_of_natDegree_lt (show (minpoly k α).natDegree < i+j+1 by omega),zero_mul]
theorem phi_coeff (γ : E) (i : ℕ) : (phiPoly α f γ).coeff i = phiCoeff α f γ i := by
  unfold phiPoly
  rw [finsetSum_coeff]
  rw [sum_eq_single i]
  · exact coeff_monomial_same _ _
  · exact fun j _ h => coeff_monomial_of_ne _ (Ne.symm h)
  · intro h
    rw [coeff_monomial_same,phiCoeff_zero _ _ _ (le_of_not_gt (mt mem_range.mpr h))]
def phi : E →ₗ[k] k[X] where
  toFun := phiPoly α f
  map_add' x y := by
    ext i
    simp only [coeff_add,phi_coeff,phiCoeff,mul_add,map_add,sum_add_distrib]
  map_smul' r x := by
    ext i
    simp only [RingHom.id_apply,AddMonoidAlgebra.coeff_smul_apply,phi_coeff,phiCoeff,mul_smul_comm,
      map_smul,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
theorem phi_apply (γ : E) (i : ℕ) : (phi α f γ).coeff i = phiCoeff α f γ i :=
  phi_coeff α f γ i
theorem phi_succ_coeff (γ : E) (i : ℕ) :
    phiCoeff α f γ i =
      phiCoeff α f (α*γ) (i+1) + (minpoly k α).coeff (i+1)*f γ := by
  let A := minpoly k α
  let h := fun j => A.coeff (i+j+1) * f (α^j * γ)
  have hz : h A.natDegree = 0 := by
    unfold h
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i+A.natDegree+1 by omega),zero_mul]
  have hsum : phiCoeff α f γ i = ∑ j ∈ range (A.natDegree+1), h j := by
    rw [sum_range_succ,hz,add_zero]; rfl
  rw [hsum,sum_range_succ']
  have h₀ : h 0 = A.coeff (i+1) * f γ := by simp [h]
  rw [h₀]
  congr 1
  unfold phiCoeff
  refine sum_congr rfl fun j _ => ?_
  unfold h
  rw [pow_succ,mul_assoc,show i+(j+1)+1 = i+1+j+1 by omega]
theorem phi_zero_coeff (γ : E) :
    phiCoeff α f (α*γ) 0 + (minpoly k α).coeff 0 * f γ = 0 := by
  let A := minpoly k α
  have h : (∑ i ∈ range (A.natDegree+1), A.coeff i • α^i) = 0 := by
    rw [← aeval_eq_sum_range]
    exact minpoly.aeval k α
  have he := congrArg (fun a => f (a * γ)) h
  simp only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,zero_mul,map_zero] at he
  rw [sum_range_succ'] at he
  simp only [pow_zero,one_mul,pow_succ,mul_assoc] at he
  simpa only [phiCoeff,zero_add] using he
theorem phi_shift (γ : E) : Polynomial.X * phi α f γ =
    phi α f (α*γ) + minpoly k α * C (f γ) := by
  ext i
  cases i with
  | zero =>
    rw [coeff_X_mul_zero,coeff_add,coeff_mul_C,phi_apply,phi_zero_coeff]
  | succ i =>
    rw [coeff_X_mul,coeff_add,coeff_mul_C,phi_apply,phi_apply,phi_succ_coeff]
theorem phi_eval_shift (γ : E) :
    aeval α (phi α f (α*γ)) = α * aeval α (phi α f γ) := by
  have h := congrArg (aeval α) (phi_shift α f γ)
  simp only [map_mul,map_add,aeval_X,minpoly.aeval,zero_mul,add_zero] at h
  exact h.symm
theorem phi_zero_imp (hα : IsIntegral k α) {γ : E} (h : phi α f γ = 0) :
    f γ = 0 ∧ phi α f (α*γ) = 0 := by
  have hs := phi_shift α f γ
  rw [h,mul_zero] at hs
  have hc := congrArg (fun p : k[X] => p.coeff (minpoly k α).natDegree) hs
  simp only [coeff_zero,coeff_add,coeff_mul_C,phi_apply,phiCoeff_zero α f _ le_rfl,
    coeff_natDegree, (minpoly.monic hα).leadingCoeff,one_mul,zero_add] at hc
  have hz : f γ = 0 := hc.symm
  rw [hz,map_zero,mul_zero,add_zero] at hs
  exact ⟨hz,hs.symm⟩
end Iris71.Plane
end
end

/- IrisPlaneLow -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k : Type*} [Field k] {F G S : k[X][Y]} {w j : ℕ}
theorem mul_coeff_range {A : Type*} [Semiring A] (F G : A[X]) (j : ℕ) :
    (F*G).coeff j = ∑ i ∈ range (j+1), F.coeff i * G.coeff (j-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l =>
    F.coeff i * G.coeff l)]
def series (w : ℕ) (b : ℕ → k[X]) : k[X][Y] :=
  ∑ i ∈ range (w+1), monomial i (b i)
theorem series_coeff (w : ℕ) (b : ℕ → k[X]) (j : ℕ) :
    (series w b).coeff j = if j ≤ w then b j else 0 := by
  unfold series
  rw [finsetSum_coeff]
  by_cases h : j ≤ w
  · rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le h))
      (fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi)), coeff_monomial_same,ite_eq_left h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => coeff_monomial_of_ne _
      (show j ≠ i by have := mem_range.mp hi; omega)
def low (w : ℕ) : k[X][Y] →ₗ[k] k[X][Y] where
  toFun F := series w F.coeff
  map_add' F G := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    simp only [series_coeff,coeff_add]
    split <;> simp
  map_smul' a F := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    simp only [series_coeff,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply]
    split <;> simp
theorem low_coeff (w : ℕ) (F : k[X][Y]) (j : ℕ) :
    (low w F).coeff j = if j ≤ w then F.coeff j else 0 :=
  series_coeff w F.coeff j
theorem low_box (w : ℕ) (F : k[X][Y]) : Box (low w F) (total F) w := by
  apply Box.of_coeff
  intro i j h
  rw [low_coeff]
  split
  · exact total_le_iff.mp le_rfl _ _ (by omega)
  · exact coeff_zero _
theorem low_mul_low_coeff (F G : k[X][Y]) (h : j ≤ w) :
    (F*low w G).coeff j = (F*G).coeff j := by
  rw [mul_coeff_range,mul_coeff_range]
  refine sum_congr rfl fun i hi => ?_
  rw [low_coeff,ite_eq_left ((Nat.sub_le j i).trans h)]
theorem low_mul_ne (h₀ : F.coeff 0 ≠ 0) (hs : S ≠ 0) (hw : S.natDegree ≤ w) :
    low w (F*S) ≠ 0 := by
  intro hz
  apply hs
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
  rw [coeff_zero]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases le_or_gt i w with hi|hi
    · have h := congrArg (fun P : k[X][Y] => P.coeff i) hz
      simp only [low_coeff,ite_eq_left hi,coeff_zero,mul_coeff_range] at h
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _)),Nat.sub_zero] at h
      · exact (mul_eq_zero.mp h).resolve_left h₀
      · intro j hj hj'
        have := mem_range.mp hj
        rw [ih (i-j) (by omega), mul_zero]
    · exact coeff_eq_zero_of_natDegree_lt (hw.trans_lt hi)
def comm (w : ℕ) (S F : k[X][Y]) : k[X][Y] →ₗ[k] k[X][Y] where
  toFun G := G * low w (F*S) - F * low w (G*S)
  map_add' G H := by simp only [add_mul,map_add,mul_add]; ring
  map_smul' a G := by
    simp only [RingHom.id_apply,smul_mul_assoc,map_smul,mul_smul_comm,smul_sub]
theorem comm_apply (w : ℕ) (S F G : k[X][Y]) :
    comm w S F G = G * low w (F*S) - F * low w (G*S) := rfl
theorem comm_low (h : j ≤ w) (S F G : k[X][Y]) :
    (comm w S F G).coeff j = 0 := by
  rw [comm_apply, coeff_sub,low_mul_low_coeff _ _ h,low_mul_low_coeff _ _ h,
    show G*(F*S)=F*(G*S) by ring, sub_self]
theorem comm_total (w : ℕ) (S F G : k[X][Y]) :
    total (comm w S F G) ≤ total G + total F + total S := by
  rw [comm_apply]
  apply (total_sub_le _ _).trans
  apply max_le
  · exact (total_mul_le _ _).trans ((Nat.add_le_add_left
      ((low_box w (F*S)).1.trans (total_mul_le F S)) _).trans (by omega))
  · exact (total_mul_le _ _).trans ((Nat.add_le_add_left
      ((low_box w (G*S)).1.trans (total_mul_le G S)) _).trans (by omega))
theorem comm_vertical {y : ℕ} (hf : F.natDegree = y) (hg : G.natDegree ≤ w+1)
    (h : (low w (F*S)).natDegree < y) : (comm w S F G).natDegree ≤ w+y := by
  rw [comm_apply]
  apply (natDegree_sub_le _ _).trans
  have hl := (low_box w (G*S)).2
  exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
end Iris71.Plane
end
end

/- IrisPlaneShift -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w : ℕ}
theorem phi_shift_pow {γ : E} {i : ℕ} (h : ∀ j < i, f (α^j*γ) = 0) :
    «X»^i * phi α f γ = phi α f (α^i * γ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' («X» : k[X]),mul_assoc,ih (fun j hj => h j (by omega)),
      phi_shift,h i (by omega),map_zero,mul_zero,add_zero,pow_succ',mul_assoc]
theorem phi_shift_poly (p : k[X]) {γ : E} (h : ∀ j < p.natDegree, f (α^j*γ) = 0) :
    p * phi α f γ = phi α f (aeval α p * γ) := by
  rw [aeval_eq_sum_range, sum_mul, map_sum]
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc,phi_shift_pow (fun j hj => h j (hj.trans_le hi')),
    smul_mul_assoc,map_smul,Polynomial.smul_eq_C_mul]
theorem phi_eval_pow (α γ : E) (f : E →ₗ[k] k) (i : ℕ) :
    aeval α (phi α f (α^i*γ)) = α^i * aeval α (phi α f γ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,phi_eval_shift,ih,mul_assoc]
theorem phi_eval_poly (α γ : E) (f : E →ₗ[k] k) (p : k[X]) :
    aeval α (p * phi α f γ) = aeval α (phi α f (aeval α p * γ)) := by
  rw [map_mul,aeval_eq_sum_range α (p := p), sum_mul,sum_mul,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,phi_eval_pow]
theorem eval_sum {G : k[X][Y]} {m : ℕ} (hG : G.natDegree < m) (α β : E) :
    aevalAeval α β G = ∑ i ∈ range m, aeval α (G.coeff i) * β^i := by
  conv_lhs => rw [G.as_sum_range_C_mul_X_pow' hG]
  simp only [map_sum,map_mul,aevalAeval_C,map_pow,aevalAeval_Y]
def Vanish (α β : E) (f : E →ₗ[k] k) (d w : ℕ) : Prop :=
  ∀ i j : ℕ, i+j ≤ d → j ≤ w → f (α^i*β^j) = 0
def seq (α β : E) (f : E →ₗ[k] k) (w : ℕ) : k[X][Y] :=
  series w fun i => phi α f (β^(w-i))
theorem seq_coeff (α β : E) (f : E →ₗ[k] k) (w i : ℕ) :
    (seq α β f w).coeff i = if i ≤ w then phi α f (β^(w-i)) else 0 :=
  series_coeff _ _ _
theorem seq_degree (α β : E) (f : E →ₗ[k] k) (w : ℕ) :
    (seq α β f w).natDegree ≤ w := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [seq_coeff,ite_eq_right hj.not_ge]
theorem seq_nonzero (hα : IsIntegral k α) {i j : ℕ} (hj : j ≤ w)
    (hn : f (α^i*β^j) ≠ 0) : seq α β f w ≠ 0 := by
  intro h
  have hz := congrArg (fun P : k[X][Y] => P.coeff (w-j)) h
  simp only [seq_coeff,ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self hj,coeff_zero] at hz
  have hpow : ∀ n : ℕ, phi α f (α^n*β^j) = 0 := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (phi_zero_imp α f hα ih).2
  exact hn (phi_zero_imp α f hα (hpow i)).1
theorem seq_bound (h : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    total (seq α β f w) + d + 2 ≤ (minpoly k α).natDegree + w := by
  have vanish : ∀ i j, (minpoly k α).natDegree + w < i+j+d+2 →
      ((seq α β f w).coeff j).coeff i = 0 := by
    intro i j hij
    rw [seq_coeff]
    split
    · rename_i hj
      rw [phi_apply]
      apply sum_eq_zero
      intro l hl
      rcases lt_or_ge (minpoly k α).natDegree (i+l+1) with hlt|hle
      · rw [coeff_eq_zero_of_natDegree_lt hlt,zero_mul]
      · rw [h l (w-j) (by omega) (by omega),mul_zero]
    · exact coeff_zero _
  have hsize : d+2 ≤ (minpoly k α).natDegree+w := by
    by_contra! hbad
    apply hs
    ext i j
    rw [vanish _ _ (by omega)]
    simp
  have htotal : total (seq α β f w) ≤ (minpoly k α).natDegree+w-(d+2) :=
    total_le_iff.mpr fun i j hij => vanish _ _ (by omega)
  omega
end Iris71.Plane
end
end

/- IrisPlaneTail -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w j : ℕ} {G F : k[X][Y]}
theorem low_seq_coeff (G : k[X][Y]) (h : j ≤ w) (α β : E) (f : E →ₗ[k] k) :
    (low w (G * seq α β f w)).coeff j =
      ∑ i ∈ range (j+1), G.coeff i * phi α f (β^(w-j+i)) := by
  rw [low_coeff,ite_eq_left h,mul_coeff_range]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [seq_coeff,ite_eq_left (show j-i ≤ w by omega),show w-(j-i) = w-j+i by omega]
theorem low_seq_short (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : F.natDegree ≤ j) (hj : j ≤ w) (hd : total F + w ≤ d + F.natDegree + 1) :
    (low w (F * seq α β f w)).coeff j = 0 := by
  rw [low_seq_coeff _ hj]
  have h : ∀ i ∈ range (j+1), F.coeff i * phi α f (β^(w-j+i)) =
      phi α f (aeval α (F.coeff i) * β^i * β^(w-j)) := by
    intro i hi
    have := mem_range.mp hi
    rw [mul_assoc,← pow_add,add_comm i]
    apply phi_shift_poly
    intro m hm
    have hn : F.coeff i ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at hm
      omega
    have ht := coeff_total_le (le_refl (total F)) hn
    exact hf m _ (by omega) (by omega)
  simp_rw [sum_congr rfl h]
  rw [← map_sum,← sum_mul,← eval_sum (Nat.lt_succ_of_le hy),hF,zero_mul,map_zero]
theorem low_seq_degree (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hd : total F + w ≤ d + F.natDegree + 1) :
    (low w (F * seq α β f w)).natDegree < F.natDegree := by
  suffices (low w (F * seq α β f w)).natDegree ≤ F.natDegree-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases le_or_gt j w with hjw|hjw
  · exact low_seq_short hf hF (by omega) hjw hd
  · rw [low_coeff,ite_eq_right hjw.not_ge]
theorem low_seq_eval (hG : aevalAeval α β G = 0) (hg : G.natDegree ≤ w+1)
    (j : ℕ) (f : E →ₗ[k] k) :
    aeval α ((low w (G * seq α β f w)).coeff j) =
      - ∑ l ∈ range (w+2), if j < l then
        aeval α (G.coeff l * phi α f (β^(w+l-j))) else 0 := by
  by_cases hj : j ≤ w
  · let h := fun l => aeval α (G.coeff l * phi α f (β^(w-j+l)))
    have ht : ∑ l ∈ range (w+2), h l = 0 := by
      have hm : ∀ l, h l = aeval α (phi α f (aeval α (G.coeff l) * β^l * β^(w-j))) := by
        intro l
        unfold h
        rw [phi_eval_poly, mul_assoc,←pow_add,add_comm l]
      simp_rw [hm]
      rw [← map_sum,← map_sum,← sum_mul,← eval_sum (Nat.lt_succ_of_le hg),hG,
        zero_mul,map_zero,map_zero]
    rw [low_seq_coeff _ hj,map_sum]
    apply eq_neg_of_add_eq_zero_left
    change (∑ l ∈ range (j+1), h l) + _ = 0
    have hsub : range (j+1) = (range (w+2)).filter (fun i => ¬j < i) := by
      ext i
      simp only [mem_range,mem_filter]
      omega
    rw [hsub,sum_filter,← sum_add_distrib]
    apply Eq.trans _ ht
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : j < i
    · rw [ite_eq_right (not_not.mpr hi),ite_eq_left hi,zero_add]
      unfold h
      rw [show w+i-j = w-j+i by omega]
    · rw [ite_eq_left hi,ite_eq_right hi,add_zero]
  · rw [low_coeff,ite_eq_right hj,map_zero]
    symm
    rw [neg_eq_zero]
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    exact ite_eq_right (by omega)
end Iris71.Plane
end
end

/- IrisPlaneCommutator -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w j : ℕ} {G F : k[X][Y]}
theorem bounded_mul_coeff (hg : G.natDegree ≤ w+1) (hj : w+1 ≤ j) (F : k[X][Y]) :
    (G*F).coeff j = ∑ i ∈ range (w+2), G.coeff i * F.coeff (j-i) := by
  rw [mul_coeff_range]
  symm
  apply sum_subset (range_mono (show w+2 ≤ j+1 by omega))
  intro i hi h
  have hw := mt mem_range.mpr h
  rw [coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega),zero_mul]
def tailTerm (α β : E) (f : E →ₗ[k] k) (w j : ℕ)
    (G F : k[X][Y]) (i l : ℕ) : E :=
  if j < i+l then
    aeval α (G.coeff i * F.coeff l * phi α f (β^(w+(i+l)-j))) else 0
theorem tailTerm_symm (α β : E) (f : E →ₗ[k] k) (w j : ℕ)
    (G F : k[X][Y]) (i l : ℕ) :
    tailTerm α β f w j G F i l = tailTerm α β f w j F G l i := by
  unfold tailTerm
  rw [add_comm i,mul_comm (G.coeff i)]
theorem product_eval_tail (hF : aevalAeval α β F = 0) (hf : F.natDegree ≤ w+1)
    (hg : G.natDegree ≤ w+1) (hj : w+1 ≤ j) (f : E →ₗ[k] k) :
    aeval α ((G*low w (F*seq α β f w)).coeff j) =
      -∑ i ∈ range (w+2), ∑ l ∈ range (w+2), tailTerm α β f w j G F i l := by
  rw [bounded_mul_coeff hg hj,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul,low_seq_eval hF hf,mul_neg,mul_sum]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have := mem_range.mp hi
  have h : j-i < l ↔ j < i+l := by omega
  unfold tailTerm
  rw [if_congr h rfl rfl]
  split
  · rw [← map_mul,← mul_assoc,show w+l-(j-i) = w+(i+l)-j by omega]
  · simp
theorem comm_eval_zero (hF : aevalAeval α β F = 0) (hf : F.natDegree ≤ w+1)
    (hG : aevalAeval α β G = 0) (hg : G.natDegree ≤ w+1) (j : ℕ) (f : E →ₗ[k] k) :
    aeval α ((comm w (seq α β f w) F G).coeff j) = 0 := by
  rcases le_or_gt j w with hj|hj
  · rw [comm_low hj,map_zero]
  rw [comm_apply,coeff_sub,map_sub,product_eval_tail hF hf hg hj,
    product_eval_tail hG hg hf hj,sum_comm,sub_eq_zero]
  simp_rw [tailTerm_symm α β f w j G F]
theorem comm_dvd (hF : aevalAeval α β F = 0) (hf : F.natDegree ≤ w+1)
    (hG : aevalAeval α β G = 0) (hg : G.natDegree ≤ w+1) (j : ℕ) (f : E →ₗ[k] k) :
    minpoly k α ∣ (comm w (seq α β f w) F G).coeff j :=
  minpoly.dvd k α (comm_eval_zero hF hf hG hg j f)
theorem comm_kernel {S : k[X][Y]} (hF : Prime F)
    (hne : low w (F*S) ≠ 0) (hdeg : (low w (F*S)).natDegree < F.natDegree)
    (hz : comm w S F G = 0) : F ∣ G := by
  rw [comm_apply,sub_eq_zero] at hz
  have hdiv : F ∣ G * low w (F*S) := ⟨_,hz⟩
  exact (hF.dvd_or_dvd hdiv).resolve_right fun h => hdeg.not_ge (natDegree_le_of_dvd h hne)
end Iris71.Plane
end
end

/- IrisPlaneRead -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k : Type*} [Field k] {F G Q : k[X][Y]} {A : k[X]} {w d x y : ℕ}
theorem sample_divisible (hlow : ∀ j ≤ w, Q.coeff j = 0)
    (hhigh : Q.natDegree ≤ w+y) (hdiv : ∀ j, A ∣ Q.coeff j)
    (ht : total Q ≤ d+A.natDegree+(w+1))
    (hz : sample d (y-1) A.natDegree (w+1) Q = 0) : Q = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_zero]
  by_contra hn
  have hj : w < j := lt_of_not_ge fun h => hn (hlow j h)
  have hj' : j ≤ Q.natDegree :=
    le_of_not_gt fun h => hn (coeff_eq_zero_of_natDegree_lt h)
  have hi := natDegree_le_of_dvd (hdiv j) hn
  have hsum := coeff_total_le ht hn
  have hzero := sample_zero (i := (Q.coeff j).natDegree-A.natDegree)
    (j := j-(w+1)) hz (by omega) (by omega)
  rw [Nat.add_sub_of_le (show w+1 ≤ j by omega),Nat.add_sub_of_le hi,coeff_natDegree] at hzero
  exact leadingCoeff_ne_zero.mpr hn hzero
theorem sample_multiple (hF : F ≠ 0) (hdiv : F ∣ G)
    (hB : Box G d w)
    (hz : sample (d-total F) (w-F.natDegree) F.leadingCoeff.natDegree F.natDegree G = 0) :
    G = 0 := by
  obtain ⟨H,rfl⟩ := hdiv
  by_cases hH : H = 0
  · simp [hH]
  obtain ⟨hd,hw⟩ := hB
  rw [total_mul hF hH] at hd
  rw [natDegree_mul hF hH] at hw
  have ht := coeff_total_le (le_refl (total H)) (show H.coeff H.natDegree ≠ 0 by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hH)
  rw [coeff_natDegree] at ht
  have hzero := sample_zero (i := H.leadingCoeff.natDegree) (j := H.natDegree)
    hz (by omega) (by omega)
  rw [coeff_mul_degree_add_degree,coeff_mul_degree_add_degree] at hzero
  exact False.elim (mul_ne_zero
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hF))
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hH)) hzero)
def large (d w x y : ℕ) := d + w + x + y + 4
def narrow (w x y : ℕ) := w + 2*x + y + 1
theorem shape_difference {n : ℕ} (hy : 0 < y) (hw : y ≤ w+1)
    (h : (shape (large d w x y) (w+1)).card ≤ n +
      ((shape (large d w x y - x) (w+1-y)).card + (shape (narrow w x y) (y-1)).card)) :
    d*y + w*(x-y) + y^2 + 2*x + y ≤ n + 2*x*y + w*(y-x) := by
  have h₁ := shape_card (d := large d w x y) (w := w+1) (by unfold large; omega)
  have h₂ := shape_card (d := large d w x y - x) (w := w+1-y) (by unfold large; omega)
  have h₃ := shape_card (d := narrow w x y) (w := y-1) (by unfold narrow; omega)
  have h₄ : (x-y) + y = (y-x) + x := by omega
  have h₅ := congrArg (w * ·) h₄
  have h₆ := Nat.sub_add_cancel hw
  have h₇ := Nat.sub_add_cancel (show 1 ≤ y by omega)
  have h₈ := Nat.sub_add_cancel (show x ≤ large d w x y by unfold large; omega)
  zify at h h₁ h₂ h₃ h₅ h₆ h₇ h₈ ⊢
  have he := sub_eq_of_eq_add (show ((w:ℤ)+1) = ↑(w+1-y) + (y:ℤ) by linarith only [h₆])
  rw [← he] at h₂
  have he' := sub_eq_of_eq_add (show (y:ℤ) = ↑(y-1) + (1:ℤ) by linarith only [h₇])
  rw [← he'] at h₃
  have he'' := sub_eq_of_eq_add (show (large d w x y:ℤ) = ↑(large d w x y - x) + (x:ℤ) by linarith only [h₈])
  rw [← he''] at h₂
  unfold large narrow at *
  push_cast at *
  linarith only [h,h₁,h₂,h₃,h₅]
end Iris71.Plane
end
end

/- IrisPlaneRank -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
def reading (α β : E) (f : E →ₗ[k] k) (F : k[X][Y]) (d w : ℕ) :=
  let x := total F
  let y := F.natDegree
  let U := sample (large d w x y - x) (w+1-y) F.leadingCoeff.natDegree y (k := k)
  let V := sample (narrow w x y) (y-1) (minpoly k α).natDegree (w+1) (k := k)
  ((aevalAeval α β).toLinearMap.prod (U.prod (V.comp (comm w (seq α β f w) F)))).comp
    (build (large d w x y) (w+1))
theorem reading_injective (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F + w ≤ d + F.natDegree + 1)
    (hf : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    Function.Injective (reading α β f F d w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  let x := total F
  let y := F.natDegree
  let m := large d w x y
  let G := build m (w+1) c
  let Q := comm w (seq α β f w) F G
  have hval : aevalAeval α β G = 0 := congrArg Prod.fst hc
  have hlead : sample (m-x) (w+1-y) F.leadingCoeff.natDegree y G = 0 :=
    congrArg (fun v => v.2.1) hc
  have hslice : sample (narrow w x y) (y-1) (minpoly k α).natDegree (w+1) Q = 0 :=
    congrArg (fun v => v.2.2) hc
  have hb : Box G m (w+1) := build_box c
  have hl := low_seq_degree hf hF hy hd
  have hv : Q.natDegree ≤ w+y := comm_vertical rfl hb.2 hl
  have hq : total Q ≤ narrow w x y + (minpoly k α).natDegree + (w+1) := by
    have hq₀ : total Q ≤ total G + x + total (seq α β f w) := comm_total _ _ _ _
    have h₁ := seq_bound hf hs
    have h₂ : total G ≤ large d w x y := hb.1
    unfold narrow
    unfold large at h₂
    omega
  have hz : Q = 0 := sample_divisible (fun _ hj => comm_low hj _ _ _) hv
    (fun j => comm_dvd hF hw hval hb.2 j f) hq hslice
  have hne := low_mul_ne h₀ hs (seq_degree α β f w)
  have hg := comm_kernel hp hne hl hz
  exact build_zero (sample_multiple hp.ne_zero hg hb hlead)
theorem functional_bound [FiniteDimensional k E] (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F + w ≤ d + F.natDegree + 1)
    (hf : Vanish α β f d w) {i j : ℕ} (hj : j ≤ w) (hne : f (α^i*β^j) ≠ 0) :
    d*F.natDegree + w*(total F-F.natDegree) + F.natDegree^2 + 2*total F + F.natDegree
      ≤ finrank k E + 2*total F*F.natDegree := by
  have hα := Algebra.IsIntegral.isIntegral (R := k) α
  have hs := seq_nonzero hα hj hne
  have hi := reading_injective hp h₀ hF hy hw hd hf hs
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simp only [finrank_fintype_fun_eq_card,finrank_prod,Fintype.card_coe] at h
  have hx := shape_difference hy hw h
  rw [Nat.sub_eq_zero_of_le (vertical_le_total F), mul_zero, add_zero] at hx
  exact hx
end Iris71.Plane
end
end

/- IrisPlaneSpan -/
section
set_option maxHeartbeats 1250000
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
theorem eval_surjective (h : Algebra.adjoin k ({α,β} : Set E) = ⊤) :
    Function.Surjective (aevalAeval α β : k[X][Y] →ₐ[k] E) := by
  apply (AlgHom.range_eq_top _).mp
  apply top_unique
  rw [← h]
  apply Algebra.adjoin_le
  intro x hx
  rcases hx with rfl|hx
  · exact ⟨C Polynomial.X,aevalAeval_X _ _⟩
  · rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨Polynomial.X,aevalAeval_Y _ _⟩
theorem exists_active_coeff (hF : Prime F) (hy : 0 < F.natDegree)
    (hα : IsIntegral k α) :
    ∃ j ≤ F.natDegree, aeval α (F.coeff j) ≠ 0 := by
  by_contra! h
  have hd : C (minpoly k α) ∣ F := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rcases le_or_gt i F.natDegree with hi|hi
    · exact minpoly.dvd _ _ (h _ hi)
    · rw [coeff_eq_zero_of_natDegree_lt hi]
      exact dvd_zero _
  obtain ⟨P,hp⟩ := hd
  rcases hF.irreducible.isUnit_or_isUnit hp with hu|hu
  · exact (minpoly.irreducible hα).not_isUnit (Polynomial.isUnit_C.mp hu)
  · have hl := natDegree_mul_le (p := C (minpoly k α)) (q := P)
    rw [← hp,natDegree_C,natDegree_eq_zero_of_isUnit hu] at hl
    omega
variable [FiniteDimensional k E]
theorem inverse_eval (α : E) (p : k[X]) :
    ∃ q : k[X], aeval α q = (aeval α p)⁻¹ := by
  have h := Algebra.IsIntegral.isIntegral (R := k) (aeval α p)
  have hsub : Algebra.adjoin k ({aeval α p} : Set E) ≤ (aeval (R := k) α).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨p,rfl⟩)
  exact hsub h.inv_mem_adjoin
theorem zero_functional (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hz : ∀ i j : ℕ, j ≤ w → f (α^i*β^j) = 0) : f = 0 := by
  classical
  let I := (range (F.natDegree+1)).filter fun j => aeval α (F.coeff j) ≠ 0
  have hI : I.Nonempty := by
    obtain ⟨j,hj,h⟩ := exists_active_coeff hp hy
      (Algebra.IsIntegral.isIntegral (R := k) α)
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),h⟩⟩
  let m := I.max' hI
  have hm := mem_filter.mp (I.max'_mem hI)
  have hm' : m ≤ w+1 := (Nat.le_of_lt_succ (mem_range.mp hm.1)).trans hw
  have hne : aeval α (F.coeff m) ≠ 0 := hm.2
  obtain ⟨q,hq⟩ := inverse_eval α (F.coeff m)
  have hall : ∀ j : ℕ, ∀ p : k[X], f (aeval α p * β^j) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro p
      rcases le_or_gt j w with hj|hj
      · rw [aeval_eq_sum_range,sum_mul,map_sum]
        refine sum_eq_zero fun i _ => ?_
        rw [smul_mul_assoc,map_smul,hz _ _ hj,smul_zero]
      let c := aeval α (p*q) * β^(j-m)
      have hsum := congrArg (fun x => f (x*c)) hF
      simp only [eval_sum (Nat.lt_succ_self F.natDegree),sum_mul,map_sum,zero_mul,map_zero] at hsum
      rw [sum_eq_single_of_mem m hm.1] at hsum
      · have heq : aeval α (F.coeff m) * β^m * c = aeval α p * β^j := by
          unfold c
          rw [map_mul,hq]
          calc
            _ = (aeval α (F.coeff m) * (aeval α (F.coeff m))⁻¹) *
                aeval α p * β^(j-m+m) := by rw [pow_add]; ring
            _ = _ := by rw [mul_inv_cancel₀ hne,one_mul,Nat.sub_add_cancel (by omega)]
        rwa [heq] at hsum
      · intro i hi him
        rcases lt_or_gt_of_ne him with hlt|hgt
        · have hsmall : i+(j-m) < j := by omega
          convert ih _ hsmall (F.coeff i*(p*q)) using 2
          unfold c
          simp only [map_mul,pow_add]
          ring
        · have h₀ : aeval α (F.coeff i) = 0 := by
            by_contra hi'
            exact hgt.not_ge (le_max' I i (mem_filter.mpr ⟨hi,hi'⟩))
          rw [h₀,zero_mul,zero_mul,map_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨G,rfl⟩ := eval_surjective hgen x
  rw [LinearMap.zero_apply,eval_sum (Nat.lt_succ_self _),map_sum]
  exact sum_eq_zero fun j _ => hall j _
def support (k : Type*) [Field k] [Algebra k E] (α β : E) (d w : ℕ) : Submodule k E :=
  Submodule.span k {v | ∃ i j : ℕ, i+j ≤ d ∧ j ≤ w ∧ v = α^i*β^j}
theorem span_of_constant_ne (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F+w ≤ d+F.natDegree+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : finrank k E + 2*total F*F.natDegree <
      d*F.natDegree + w*(total F-F.natDegree) + F.natDegree^2 + 2*total F + F.natDegree) :
    support k α β d w = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have hv : Vanish α β f d w := fun i j hi hj =>
    (Submodule.mem_dualAnnihilator f).mp hf _
      (Submodule.subset_span ⟨i,j,hi,hj,rfl⟩)
  apply zero_functional hp hF hy hw hgen
  intro i j hj
  by_contra h
  exact hn.not_ge (functional_bound hp h₀ hF hy hw hd hv hj h)
end Iris71.Plane
end
end

/- IrisPlane -/
section
set_option maxHeartbeats 1250000
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {F : k[X][Y]} {d w : ℕ}
theorem total_Y : total (Polynomial.X : k[X][Y]) = 1 := by
  have hx : (C (Polynomial.X : k[X])) ≠ 0 := by simp
  change (eval₂ (mapRingHom C) (C (Polynomial.X : k[X]) * Polynomial.X) (Polynomial.X : k[X][Y])).natDegree = 1
  rw [eval₂_X,natDegree_mul hx X_ne_zero,natDegree_C,natDegree_X]
theorem total_one : total (1 : k[X][Y]) = 0 := by simp [total]
theorem scalar_data (hp : Prime F) (hc : F.coeff 0 = 0)
    (hF : aevalAeval α β F = 0) :
    F.natDegree = 1 ∧ total F = 1 ∧ β = 0 := by
  obtain ⟨G,hg⟩ := Polynomial.X_dvd_iff.mpr hc
  have hu := (hp.irreducible.isUnit_or_isUnit hg).resolve_left
    (fun h => by simpa using natDegree_eq_zero_of_isUnit h)
  have hu' := hu.map (aevalAeval (R := k) α β)
  rw [hg,map_mul,aevalAeval_Y] at hF
  rw [hg, natDegree_mul X_ne_zero hu.ne_zero,natDegree_X,natDegree_eq_zero_of_isUnit hu,
    total_mul X_ne_zero hu.ne_zero,total_Y]
  have ht : total G = 0 := natDegree_eq_zero_of_isUnit (hu.map stretch)
  exact ⟨rfl,by rw [ht], (mul_eq_zero.mp hF).resolve_right hu'.ne_zero⟩
variable [FiniteDimensional k E]
theorem scalar_span (hgen : Algebra.adjoin k ({α} : Set E) = ⊤)
    (hn : finrank k E ≤ d+1) (β : E) (w : ℕ) :
    support k α β d w = ⊤ := by
  let F₁ : k[X][Y] := Polynomial.X-1
  have hp : Prime F₁ := by simpa [F₁] using prime_X_sub_C (1 : k[X])
  have hy : F₁.natDegree = 1 := by simpa [F₁] using natDegree_X_sub_C (1 : k[X])
  have ht : total F₁ = 1 :=
    le_antisymm ((total_sub_le _ _).trans (by rw [total_Y,total_one]; decide))
      (hy.symm.le.trans (vertical_le_total F₁))
  have hgen₁ : Algebra.adjoin k ({α,1} : Set E) = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact Algebra.adjoin_mono (by simp)
  have htop : support k α (1 : E) d 0 = ⊤ := by
    apply span_of_constant_ne (F := F₁) hp
    · simp [F₁]
    · simp [F₁]
    · omega
    · omega
    · omega
    · exact hgen₁
    · rw [ht,hy]
      omega
  apply top_unique
  rw [← htop]
  apply Submodule.span_le.mpr
  rintro v ⟨i,j,hij,hj,rfl⟩
  have hv : α^i*(1 : E)^j = α^i*β^0 := by simp
  exact Submodule.subset_span ⟨i,0,by omega,Nat.zero_le _,hv⟩
theorem interpolation (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : total F+w ≤ d+F.natDegree+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : finrank k E + 2*total F*F.natDegree <
      d*F.natDegree + w*(total F-F.natDegree) + F.natDegree^2 + 2*total F + F.natDegree) :
    support k α β d w = ⊤ := by
  by_cases hc : F.coeff 0 = 0
  · obtain ⟨h₁,h₂,rfl⟩ := scalar_data hp hc hF
    rw [h₁,h₂] at hn
    apply scalar_span _ (by omega)
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with rfl|hx
    · exact Algebra.subset_adjoin (Set.mem_singleton _)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact zero_mem _
  · exact span_of_constant_ne hp hc hF hy hw hd hgen hn
end Iris71.Plane
end
end

/- IrisRectDegree -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k : Type*} [Field k] {F G : k[X][Y]} {d w x y : ℕ}
def horizontal (F : k[X][Y]) := (Bivariate.swap F).natDegree
theorem swap_coeff (F : k[X][Y]) (i j : ℕ) :
    ((Bivariate.swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n p =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow]
    by_cases h : j = n
    · rw [h,ite_eq_left rfl,mul_one,coeff_monomial_same]
    · rw [ite_eq_right h,mul_zero,coeff_monomial_of_ne _ h,coeff_zero]
theorem horizontal_iff : horizontal F ≤ x ↔ ∀ i j, x < i → (F.coeff j).coeff i = 0 := by
  constructor
  · intro h i j hi
    rw [← swap_coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    ext j
    rw [swap_coeff,coeff_zero]
    exact h _ _ hi
theorem horizontal_coeff (F : k[X][Y]) (j : ℕ) :
    (F.coeff j).natDegree ≤ horizontal F :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => horizontal_iff.mp le_rfl i j hi
theorem horizontal_mul (hF : F ≠ 0) (hG : G ≠ 0) :
    horizontal (F*G) = horizontal F + horizontal G := by
  unfold horizontal
  rw [map_mul,natDegree_mul (by simpa using hF) (by simpa using hG)]
theorem horizontal_mul_le (F G : k[X][Y]) :
    horizontal (F*G) ≤ horizontal F + horizontal G := by
  unfold horizontal
  rw [map_mul]
  exact natDegree_mul_le
theorem horizontal_sub_le (F G : k[X][Y]) :
    horizontal (F-G) ≤ max (horizontal F) (horizontal G) := by
  unfold horizontal
  rw [map_sub]
  exact natDegree_sub_le _ _
theorem horizontal_low (w : ℕ) (F : k[X][Y]) : horizontal (low w F) ≤ horizontal F := by
  apply horizontal_iff.mpr
  intro i j hi
  rw [low_coeff]
  split
  · exact horizontal_iff.mp le_rfl i j hi
  · exact coeff_zero _
theorem horizontal_comm (w : ℕ) (S F G : k[X][Y]) :
    horizontal (comm w S F G) ≤ horizontal G + horizontal F + horizontal S := by
  rw [comm_apply]
  apply (horizontal_sub_le _ _).trans
  apply max_le
  · exact (horizontal_mul_le _ _).trans ((Nat.add_le_add_left
      ((horizontal_low w (F*S)).trans (horizontal_mul_le F S)) _).trans (by omega))
  · exact (horizontal_mul_le _ _).trans ((Nat.add_le_add_left
      ((horizontal_low w (G*S)).trans (horizontal_mul_le G S)) _).trans (by omega))
def Grid (F : k[X][Y]) (d w : ℕ) : Prop := horizontal F ≤ d ∧ F.natDegree ≤ w
theorem Grid.of_coeff (h : ∀ i j, d < i ∨ w < j → (F.coeff j).coeff i = 0) :
    Grid F d w := by
  refine ⟨horizontal_iff.mpr (fun i j hij => h i j (.inl hij)),?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  exact (h i j (.inr hj)).trans (Polynomial.coeff_zero _).symm
end Iris71.Rect
end
end

/- IrisRectBasis -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
def shape (d w : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (w+1)).sigma fun _ => range (d+1)
variable {k : Type*} [Field k] {d w i j : ℕ}
theorem mem_shape : (⟨j,i⟩ : Σ _ : ℕ, ℕ) ∈ shape d w ↔ i ≤ d ∧ j ≤ w := by
  simp only [shape,mem_sigma,mem_range]
  omega
theorem shape_card : (shape d w).card = (w+1)*(d+1) := by
  simp [shape,card_sigma]
def build (d w : ℕ) : (↥(shape d w) → k) →ₗ[k] k[X][Y] where
  toFun c := ∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p))
  map_add' c e := by simp [sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    refine sum_congr rfl fun p _ => ?_
    ext i j
    simp only [AddMonoidAlgebra.coeff_smul_apply,coeff_monomial,Finsupp.single_apply]
    split_ifs <;> simp [Finsupp.single_apply, mul_ite]
theorem build_coeff (c : ↥(shape d w) → k) (h : (⟨j,i⟩ : Σ _ : ℕ, ℕ) ∈ shape d w) :
    ((build d w c).coeff j).coeff i = c ⟨⟨j,i⟩,h⟩ := by
  change ((∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p)) :
    k[X][Y]).coeff j).coeff i = _
  simp only [finsetSum_coeff]
  rw [sum_eq_single_of_mem (⟨⟨j,i⟩,h⟩ : ↥(shape d w)) (mem_univ _)]
  · rw [coeff_monomial_same,coeff_monomial_same]
  · rintro ⟨⟨l,u⟩,hp⟩ _ hn
    by_cases hl : j = l
    · subst l
      have hi : i ≠ u := by
        rintro rfl
        exact hn rfl
      rw [coeff_monomial_same,coeff_monomial_of_ne _ hi]
    · rw [coeff_monomial_of_ne _ hl, coeff_zero]
theorem build_grid (c : ↥(shape d w) → k) : Grid (build d w c) d w := by
  apply Grid.of_coeff
  intro i j hij
  change ((∑ p : ↥(shape d w), monomial p.val.1 (monomial p.val.2 (c p)) :
    k[X][Y]).coeff j).coeff i = 0
  simp only [finsetSum_coeff]
  apply sum_eq_zero
  rintro ⟨⟨l,u⟩,hp⟩ _
  have := mem_shape.mp hp
  by_cases hl : j = l
  · subst l
    rw [coeff_monomial_same,coeff_monomial_of_ne _ (show i ≠ u by omega)]
  · rw [coeff_monomial_of_ne _ hl, coeff_zero]
theorem build_zero {c : ↥(shape d w) → k} (h : build d w c = 0) : c = 0 := by
  funext p
  rcases p with ⟨⟨j,i⟩,hp⟩
  rw [← build_coeff c hp,h]
  simp
def sample (d w u v : ℕ) : k[X][Y] →ₗ[k] (↥(shape d w) → k) where
  toFun P p := (P.coeff (v+p.val.1)).coeff (u+p.val.2)
  map_add' P Q := by funext p; simp
  map_smul' a P := by funext p; simp
theorem sample_zero {u v : ℕ} {F : k[X][Y]} (hz : sample d w u v F = 0)
    (hd : i ≤ d) (hw : j ≤ w) : (F.coeff (v+j)).coeff (u+i) = 0 :=
  congrFun hz ⟨⟨j,i⟩,mem_shape.mpr ⟨hd,hw⟩⟩
end Iris71.Rect
end
end

/- IrisRectShift -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {d w j : ℕ} {G F : k[X][Y]}
def Vanish (α β : E) (f : E →ₗ[k] k) (d w : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ d → j ≤ w → f (α^i*β^j) = 0
theorem seq_bound (h : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    horizontal (seq α β f w) + d + 2 ≤ (minpoly k α).natDegree := by
  have vanish : ∀ i j, (minpoly k α).natDegree < i+d+2 →
      ((seq α β f w).coeff j).coeff i = 0 := by
    intro i j hij
    rw [seq_coeff]
    split
    · rename_i hj
      rw [phi_apply]
      apply sum_eq_zero
      intro l hl
      rcases lt_or_ge (minpoly k α).natDegree (i+l+1) with hlt|hle
      · rw [coeff_eq_zero_of_natDegree_lt hlt,zero_mul]
      · rw [h l (w-j) (by omega) (by omega),mul_zero]
    · exact coeff_zero _
  have hsize : d+2 ≤ (minpoly k α).natDegree := by
    by_contra! hbad
    apply hs
    ext i j
    rw [vanish _ _ (by omega)]
    simp
  have htotal : horizontal (seq α β f w) ≤ (minpoly k α).natDegree-(d+2) :=
    horizontal_iff.mpr fun i j hij => vanish _ _ (by omega)
  omega
theorem low_seq_short (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : F.natDegree ≤ j) (hj : j ≤ w) (hd : horizontal F ≤ d+1) :
    (low w (F * seq α β f w)).coeff j = 0 := by
  rw [low_seq_coeff _ hj]
  have h : ∀ i ∈ range (j+1), F.coeff i * phi α f (β^(w-j+i)) =
      phi α f (aeval α (F.coeff i) * β^i * β^(w-j)) := by
    intro i hi
    have := mem_range.mp hi
    rw [mul_assoc,← pow_add,add_comm i]
    apply phi_shift_poly
    intro m hm
    have ht := horizontal_coeff F i
    exact hf m _ (by omega) (by omega)
  simp_rw [sum_congr rfl h]
  rw [← map_sum,← sum_mul,← Plane.eval_sum (Nat.lt_succ_of_le hy),hF,zero_mul,map_zero]
theorem low_seq_degree (hf : Vanish α β f d w) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hd : horizontal F ≤ d+1) :
    (low w (F * seq α β f w)).natDegree < F.natDegree := by
  suffices (low w (F * seq α β f w)).natDegree ≤ F.natDegree-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases le_or_gt j w with hjw|hjw
  · exact low_seq_short hf hF (by omega) hjw hd
  · rw [low_coeff,ite_eq_right hjw.not_ge]
end Iris71.Rect
end
end

/- IrisRectRead -/
section
noncomputable section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k : Type*} [Field k] {F G Q : k[X][Y]} {A : k[X]} {w d x y : ℕ}
theorem sample_divisible (hlow : ∀ j ≤ w, Q.coeff j = 0)
    (hhigh : Q.natDegree ≤ w+y) (hdiv : ∀ j, A ∣ Q.coeff j)
    (ht : horizontal Q ≤ d+A.natDegree)
    (hz : sample d (y-1) A.natDegree (w+1) Q = 0) : Q = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_zero]
  by_contra hn
  have hj : w < j := lt_of_not_ge fun h => hn (hlow j h)
  have hj' : j ≤ Q.natDegree :=
    le_of_not_gt fun h => hn (coeff_eq_zero_of_natDegree_lt h)
  have hi := natDegree_le_of_dvd (hdiv j) hn
  have hsum := (horizontal_coeff Q j).trans ht
  have hzero := sample_zero (i := (Q.coeff j).natDegree-A.natDegree)
    (j := j-(w+1)) hz (by omega) (by omega)
  rw [Nat.add_sub_of_le (show w+1 ≤ j by omega),Nat.add_sub_of_le hi,coeff_natDegree] at hzero
  exact leadingCoeff_ne_zero.mpr hn hzero
theorem sample_multiple (hF : F ≠ 0) (hdiv : F ∣ G)
    (hB : Grid G d w)
    (hz : sample (d-horizontal F) (w-F.natDegree) F.leadingCoeff.natDegree F.natDegree G = 0) :
    G = 0 := by
  obtain ⟨H,rfl⟩ := hdiv
  by_cases hH : H = 0
  · simp [hH]
  obtain ⟨hd,hw⟩ := hB
  rw [horizontal_mul hF hH] at hd
  rw [natDegree_mul hF hH] at hw
  have ht := horizontal_coeff H H.natDegree
  rw [coeff_natDegree] at ht
  have hzero := sample_zero (i := H.leadingCoeff.natDegree) (j := H.natDegree)
    hz (by omega) (by omega)
  rw [coeff_mul_degree_add_degree,coeff_mul_degree_add_degree] at hzero
  exact False.elim (mul_ne_zero
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hF))
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hH)) hzero)
theorem shape_difference {n : ℕ} (hy : 0 < y) (hw : y ≤ w+1)
    (h : (shape (d+x+2) (w+1)).card ≤ n +
      ((shape (d+2) (w+1-y)).card + (shape (2*x) (y-1)).card)) :
    (d+2)*y + (w+2)*x ≤ n + 2*x*y := by
  simp only [shape_card] at h
  have h₁ := congrArg (· * (d+2+1)) (Nat.sub_add_cancel hw)
  rw [Nat.sub_add_cancel (show 1 ≤ y by omega)] at h
  linarith only [h,h₁]
end Iris71.Rect
end
end

/- IrisRectRank -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
def reading (α β : E) (f : E →ₗ[k] k) (F : k[X][Y]) (d w : ℕ) :=
  let x := horizontal F
  let y := F.natDegree
  let U := sample (d+2) (w+1-y) F.leadingCoeff.natDegree y (k := k)
  let V := sample (2*x) (y-1) (minpoly k α).natDegree (w+1) (k := k)
  ((aevalAeval α β).toLinearMap.prod (U.prod (V.comp (comm w (seq α β f w) F)))).comp
    (build (d+x+2) (w+1))
theorem reading_injective (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : horizontal F ≤ d+1)
    (hf : Vanish α β f d w) (hs : seq α β f w ≠ 0) :
    Function.Injective (reading α β f F d w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  let x := horizontal F
  let y := F.natDegree
  let m := d+x+2
  let G := build m (w+1) c
  let Q := comm w (seq α β f w) F G
  have hval : aevalAeval α β G = 0 := congrArg Prod.fst hc
  have hlead : sample (d+2) (w+1-y) F.leadingCoeff.natDegree y G = 0 :=
    congrArg (fun v => v.2.1) hc
  have hslice : sample (2*x) (y-1) (minpoly k α).natDegree (w+1) Q = 0 :=
    congrArg (fun v => v.2.2) hc
  have hb : Grid G m (w+1) := build_grid c
  have hl := low_seq_degree hf hF hy hd
  have hv : Q.natDegree ≤ w+y := comm_vertical rfl hb.2 hl
  have hq : horizontal Q ≤ 2*x + (minpoly k α).natDegree := by
    have hq₀ : horizontal Q ≤ horizontal G + x + horizontal (seq α β f w) := horizontal_comm _ _ _ _
    have h₁ := seq_bound hf hs
    have h₂ : horizontal G ≤ d+x+2 := hb.1
    omega
  have hz : Q = 0 := sample_divisible (fun _ hj => comm_low hj _ _ _) hv
    (fun j => comm_dvd hF hw hval hb.2 j f) hq hslice
  have hne := low_mul_ne h₀ hs (seq_degree α β f w)
  have hg := comm_kernel hp hne hl hz
  have he : m - horizontal F = d+2 := by unfold m x; omega
  rw [← he] at hlead
  exact build_zero (sample_multiple hp.ne_zero hg hb hlead)
theorem functional_bound [FiniteDimensional k E] (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : horizontal F ≤ d+1)
    (hf : Vanish α β f d w) {i j : ℕ} (hj : j ≤ w) (hne : f (α^i*β^j) ≠ 0) :
    (d+2)*F.natDegree + (w+2)*horizontal F
      ≤ finrank k E + 2*horizontal F*F.natDegree := by
  have hα := Algebra.IsIntegral.isIntegral (R := k) α
  have hs := seq_nonzero hα hj hne
  have hi := reading_injective hp h₀ hF hy hw hd hf hs
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simp only [finrank_fintype_fun_eq_card,finrank_prod,Fintype.card_coe] at h
  exact shape_difference hy hw h
end Iris71.Rect
end
end

/- IrisRectSpan -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
open Plane
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E} {f : E →ₗ[k] k} {F : k[X][Y]} {d w : ℕ}
def support (k : Type*) [Field k] [Algebra k E] (α β : E) (d w : ℕ) : Submodule k E :=
  Submodule.span k {v | ∃ i j : ℕ, i ≤ d ∧ j ≤ w ∧ v = α^i*β^j}
theorem span_of_constant_ne (hp : Prime F) (h₀ : F.coeff 0 ≠ 0)
    (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : horizontal F ≤ d+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : finrank k E + 2*horizontal F*F.natDegree <
      (d+2)*F.natDegree + (w+2)*horizontal F) :
    support k α β d w = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have hv : Vanish α β f d w := fun i j hi hj =>
    (Submodule.mem_dualAnnihilator f).mp hf _
      (Submodule.subset_span ⟨i,j,hi,hj,rfl⟩)
  apply zero_functional hp hF hy hw hgen
  intro i j hj
  by_contra h
  exact hn.not_ge (functional_bound hp h₀ hF hy hw hd hv hj h)
theorem interpolation (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hw : F.natDegree ≤ w+1)
    (hd : horizontal F ≤ d+1)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : finrank k E + 2*horizontal F*F.natDegree <
      (d+2)*F.natDegree + (w+2)*horizontal F) :
    support k α β d w = ⊤ := by
  by_cases hc : F.coeff 0 = 0
  · obtain ⟨h₁,h₂,rfl⟩ := scalar_data hp hc hF
    have h₃ : horizontal F = 0 := by
      obtain ⟨G,hg⟩ := Polynomial.X_dvd_iff.mpr hc
      have hu := (hp.irreducible.isUnit_or_isUnit hg).resolve_left
        (fun h => by simpa using natDegree_eq_zero_of_isUnit h)
      rw [hg,horizontal_mul X_ne_zero hu.ne_zero]
      unfold horizontal
      rw [Bivariate.swap_Y,natDegree_C,natDegree_eq_zero_of_isUnit (hu.map Bivariate.swap)]
    rw [h₁,h₃] at hn
    have hgen₀ : Algebra.adjoin k ({α} : Set E) = ⊤ := by
      apply top_unique
      rw [← hgen]
      apply Algebra.adjoin_le
      intro x hx
      rcases hx with rfl|hx
      · exact Algebra.subset_adjoin (Set.mem_singleton _)
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact zero_mem _
    apply top_unique
    rw [← Plane.scalar_span hgen₀ (show finrank k E ≤ d+1 by omega) (0 : E) w]
    apply Submodule.span_le.mpr
    rintro v ⟨i,j,hij,hj,rfl⟩
    exact Submodule.subset_span ⟨i,j,by omega,hj,rfl⟩
  · exact span_of_constant_ne hp hc hF hy hw hd hgen hn
end Iris71.Rect
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRectSection -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {F G : k[X][Y]} {d w x y i j : ℕ}
theorem Grid.mul (h : Grid F d w) (h' : Grid G x y) :
    Grid (F*G) (d+x) (w+y) :=
  ⟨(horizontal_mul_le _ _).trans (Nat.add_le_add h.1 h'.1),
    natDegree_mul_le.trans (Nat.add_le_add h.2 h'.2)⟩
theorem Grid.add (h : Grid F d w) (h' : Grid G d w) : Grid (F+G) d w := by
  refine ⟨?_,natDegree_add_le _ _ |>.trans (max_le h.2 h'.2)⟩
  unfold horizontal
  rw [map_add]
  exact (natDegree_add_le _ _).trans (max_le h.1 h'.1)
theorem Grid.off (h : Grid F d w) (hij : ¬(i ≤ d ∧ j ≤ w)) :
    (F.coeff j).coeff i = 0 := by
  rcases le_or_gt i d with hi|hi
  · rw [coeff_eq_zero_of_natDegree_lt (h.2.trans_lt (show w < j by omega)),coeff_zero]
  · exact horizontal_iff.mp h.1 i j hi
theorem Grid.rebuild (h : Grid F d w) :
    build d w (sample d w 0 0 F) = F := by
  ext j i
  by_cases hij : i ≤ d ∧ j ≤ w
  · rw [build_coeff _ (mem_shape.mpr hij)]
    change (F.coeff (0+j)).coeff (0+i) = _
    rw [zero_add,zero_add]
  · rw [Grid.off (build_grid _) hij,h.off hij]
theorem Grid.read_zero (h : Grid F d w) (hz : sample d w 0 0 F = 0) : F = 0 := by
  rw [← h.rebuild,hz,map_zero]
def evalGrid (k : Type*) [Field k] [Algebra k E] (α β : E) (d w : ℕ) :=
  (aevalAeval α β).toLinearMap.comp (build d w (k := k))
theorem evalGrid_surj (h : support k α β d w = ⊤) :
    (evalGrid k α β d w).range = ⊤ := by
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro v ⟨i,j,hi,hj,rfl⟩
  let F : k[X][Y] := monomial j (monomial i 1)
  have hb : Grid F d w := by
    apply Grid.of_coeff
    intro a b hab
    unfold F
    by_cases hbj : b = j
    · subst b
      rw [coeff_monomial_same,coeff_monomial_of_ne _ (show a ≠ i by omega)]
    · rw [coeff_monomial_of_ne _ hbj,coeff_zero]
  refine ⟨sample d w 0 0 F,?_⟩
  change aevalAeval α β (build d w (sample d w 0 0 F)) = _
  rw [hb.rebuild]
  unfold F
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
  simp
theorem section_of_support (h : support k α β d w = ⊤) :
    ∃ f : E →ₗ[k] k[X][Y], (∀ e, aevalAeval α β (f e) = e) ∧ ∀ e, Grid (f e) d w := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective _ (evalGrid_surj h)
  exact ⟨(build d w).comp r,fun e => DFunLike.congr_fun hr e,fun _ => build_grid _⟩
theorem small_equation [FiniteDimensional k E] (α β : E)
    (h : finrank k E < (d+1)*(w+1)) :
    ∃ F : k[X][Y], F ≠ 0 ∧ Grid F d w ∧ aevalAeval α β F = 0 := by
  have hker : (evalGrid k α β d w).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_fintype_fun_eq_card,Fintype.card_coe,shape_card,mul_comm (w+1)]
    exact h
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨build d w v,fun hz => hne (build_zero hz),build_grid v,hv⟩
end Iris71.Rect
end
end

/- IrisRectBezout -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {F G : k[X][Y]} {s : E →ₗ[k] k[X][Y]} {n x y : ℕ}
abbrev Coeff (k : Type*) (x y : ℕ) := ↥(shape x y) → k
def compare (s : E →ₗ[k] k[X][Y]) (F G : k[X][Y]) (n x y : ℕ) :=
  let A := Coeff k (x+n) (y+n)
  let B := build (x+n) (y+n) (k := k)
  let R := (LinearMap.snd k E (A × A))
  let P := B.comp ((LinearMap.fst k A A).comp R)
  let Q := B.comp ((LinearMap.snd k A A).comp R)
  let val := s.comp (LinearMap.fst k E (A × A))
  let C := val + (LinearMap.mulLeft k F).comp P + (LinearMap.mulLeft k G).comp Q
  ((sample (x+(x+n)) (y+(y+n)) 0 0).comp C).prod
    ((sample n n F.leadingCoeff.natDegree y).comp Q)
theorem compare_injective (hp : Prime F) (hG : Grid G (horizontal F) F.natDegree)
    (hnd : ¬F ∣ G) (hf : aevalAeval α β F = 0) (hg : aevalAeval α β G = 0)
    (h₁ : ∀ e, aevalAeval α β (s e) = e)
    (h₂ : ∀ e, Grid (s e) (horizontal F+(horizontal F+n)) (F.natDegree+(F.natDegree+n))) :
    Function.Injective (compare s F G n (horizontal F) F.natDegree) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨e,p,q⟩ hv
  let x := horizontal F
  let y := F.natDegree
  let P := build (x+n) (y+n) p
  let Q := build (x+n) (y+n) q
  have hb : Grid F x y := ⟨le_rfl,le_rfl⟩
  have h₃ : Grid Q (x+n) (y+n) := build_grid q
  have h₄ := ((h₂ e).add (hb.mul (build_grid p))).add (hG.mul h₃)
  have hz : s e + F*P + G*Q = 0 := h₄.read_zero (congrArg Prod.fst hv)
  have hq : sample n n F.leadingCoeff.natDegree y Q = 0 := congrArg Prod.snd hv
  have he := congrArg (aevalAeval (R := k) α β) hz
  simp only [map_add,map_mul,h₁,hf,hg,zero_mul,add_zero,map_zero] at he
  subst e
  rw [map_zero,zero_add] at hz
  have hd : F ∣ G*Q := by
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)]
    exact dvd_neg.mpr (dvd_mul_right F _)
  have hdiv := (hp.dvd_or_dvd hd).resolve_left hnd
  have hzq : Q = 0 := by
    apply sample_multiple hp.ne_zero hdiv h₃
    rw [show x+n-horizontal F = n by unfold x; omega,show y+n-F.natDegree = n by unfold y; omega]
    exact hq
  rw [hzq,mul_zero,add_zero] at hz
  have hp₀ := build_zero ((mul_eq_zero.mp hz).resolve_left hp.ne_zero)
  have hq₀ := build_zero hzq
  rw [hp₀,hq₀]
  rfl
theorem bezout [FiniteDimensional k E] (hp : Prime F)
    (hy : 0 < F.natDegree) (hG : Grid G (horizontal F) F.natDegree)
    (hnd : ¬F ∣ G) (hf : aevalAeval α β F = 0) (hg : aevalAeval α β G = 0)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤) :
    finrank k E ≤ 2*horizontal F*F.natDegree := by
  let x := horizontal F
  let y := F.natDegree
  let n := finrank k E
  have h : support k α β (x+(x+n)) (y+(y+n)) = ⊤ := by
    apply interpolation hp hf hy (by unfold y; omega) (by unfold x; omega) hgen
    have h₀ : n ≤ n*y := Nat.le_mul_of_pos_right _ hy
    change n + 2*x*y < (x+(x+n)+2)*y + (y+(y+n)+2)*x
    nlinarith [show 0 < y from hy]
  obtain ⟨s,h₁,h₂⟩ := section_of_support h
  have hi := compare_injective hp hG hnd hf hg h₁ h₂
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Coeff,finrank_prod,finrank_fintype_fun_eq_card,Fintype.card_coe,shape_card] at hd
  unfold n at hd
  linarith only [hd]
end Iris71.Rect
end
end

/- IrisRectPrime -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {α β : E} {F G : k[X][Y]} {d w : ℕ}
theorem prime_factor (h : F ≠ 0) (hf : aevalAeval α β F = 0) :
    ∃ G : k[X][Y], Prime G ∧ G ∣ F ∧ aevalAeval α β G = 0 := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ x hx => exact ((hx.map (aevalAeval α β)).ne_zero hf).elim
  | h₃ a p ha hp ih =>
    rw [map_mul,mul_eq_zero] at hf
    rcases hf with h₁|h₂
    · exact ⟨p,hp,dvd_mul_right _ _,h₁⟩
    obtain ⟨q,hq,hdiv,he⟩ := ih ha h₂
    exact ⟨q,hq,hdiv.trans (dvd_mul_left _ _),he⟩
theorem prime_grid [FiniteDimensional k E] (α β : E)
    (h : finrank k E < (d+1)*(w+1)) :
    ∃ F : k[X][Y], Prime F ∧ Grid F d w ∧ aevalAeval α β F = 0 := by
  obtain ⟨F,hne,hb,hf⟩ := small_equation α β h
  obtain ⟨G,hp,hd,hg⟩ := prime_factor hne hf
  have hl := natDegree_le_of_dvd (map_dvd Bivariate.swap hd) (by simpa using hne)
  exact ⟨G,hp,⟨hl.trans hb.1,(natDegree_le_of_dvd hd hne).trans hb.2⟩,hg⟩
variable [FiniteDimensional k E]
theorem multiple_scalar (hp : Prime F) (hy : 0 < F.natDegree)
    (hf : aevalAeval α β F = 0) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : 2*horizontal F*F.natDegree < finrank k E)
    (hG : Grid G (horizontal F) F.natDegree) (hg : aevalAeval α β G = 0) :
    ∃ z : k, z • F = G := by
  have hd : F ∣ G := by
    by_contra hnd
    exact hn.not_ge (bezout hp hy hG hnd hf hg hgen)
  obtain ⟨Q,rfl⟩ := hd
  by_cases hq : Q = 0
  · exact ⟨0,by simp [hq]⟩
  obtain ⟨hx,hw⟩ := hG
  rw [horizontal_mul hp.ne_zero hq] at hx
  rw [natDegree_mul hp.ne_zero hq] at hw
  have h₁ := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  have h₂ := eq_C_of_natDegree_eq_zero
    (show (Q.coeff 0).natDegree = 0 by have := horizontal_coeff Q 0; omega)
  refine ⟨(Q.coeff 0).coeff 0,?_⟩
  have he : (Q.coeff 0).coeff 0 • (1 : k[X][Y]) = Q := by
    apply Eq.trans _ (h₁.trans (congrArg C h₂)).symm
    ext i j
    simp only [AddMonoidAlgebra.coeff_smul_apply,coeff_one,coeff_C]
    split_ifs
    · change (Q.coeff 0).coeff 0 • ((1 : k[X]).coeff j) = (C ((Q.coeff 0).coeff 0)).coeff j
      rw [coeff_one,coeff_C]
      split <;> simp
    · simp
  conv_rhs => rw [← he]
  rw [mul_smul_comm,mul_one]
theorem evalGrid_ker (hp : Prime F) (hy : 0 < F.natDegree)
    (hf : aevalAeval α β F = 0) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : 2*horizontal F*F.natDegree < finrank k E) :
    (evalGrid k α β (horizontal F) F.natDegree).ker =
      Submodule.span k {sample (horizontal F) F.natDegree 0 0 F} := by
  have hb : Grid F (horizontal F) F.natDegree := ⟨le_rfl,le_rfl⟩
  apply le_antisymm
  · intro v hv
    obtain ⟨z,hz⟩ := multiple_scalar hp hy hf hgen hn (build_grid v) hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z,?_⟩
    apply sub_eq_zero.mp
    apply build_zero
    rw [map_sub,map_smul,hb.rebuild,hz,sub_self]
  · apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change aevalAeval α β (build _ _ (sample _ _ 0 0 F)) = 0
    rwa [hb.rebuild]
theorem evalGrid_rank (hp : Prime F) (hy : 0 < F.natDegree)
    (hf : aevalAeval α β F = 0) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hn : 2*horizontal F*F.natDegree < finrank k E) :
    finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
      horizontal F*F.natDegree+horizontal F+F.natDegree := by
  have hb : Grid F (horizontal F) F.natDegree := ⟨le_rfl,le_rfl⟩
  have hz : sample (horizontal F) F.natDegree 0 0 F ≠ 0 :=
    fun h => hp.ne_zero (hb.read_zero h)
  have h := (evalGrid k α β (horizontal F) F.natDegree).finrank_range_add_finrank_ker
  rw [evalGrid_ker hp hy hf hgen hn,finrank_span_singleton hz,finrank_fintype_fun_eq_card,
    Fintype.card_coe,shape_card] at h
  linarith only [h]
end Iris71.Rect
end
end

/- IrisRectThin -/
section
namespace Iris71.Rect
structure Test (c s v : ℚ) : Prop where
  cost : 4 ≤ c
  width : 2 ≤ s
  half : 2*s ≤ c
  pos : 0 < v
  small : v < 1/2
  root : (1+2*v)^2 ≤ 4*c*v
structure Narrow (c v J n a j : ℚ) : Prop where
  horizontal : a*J ≤ n
  vertical : j*c ≤ J
  area : a*j ≤ v*n
variable {c s v J A a j n : ℚ}
theorem Test.small_root (h : Test c s v) {u : ℚ} (hu : u ≤ 1)
    (hq : 4*c*u ≤ (1+2*u)^2) : u ≤ v := by
  by_contra! hlt
  have h₀ : 0 < c-1-u-v := by linarith only [h.cost,h.small,hu]
  linarith only [h.root,hq,mul_pos (sub_pos.mpr hlt) h₀]
theorem Test.thin (h : Test c s v) (hn : 0 < n) (hJ : 0 < J)
    (ha : 0 ≤ a) (hj : 0 ≤ j) (h₁ : a*J ≤ s*n) (h₂ : j*s ≤ J)
    (hA : c*n ≤ A*J) (hcut : A*j+J*a ≤ n+2*a*j) : Narrow c v J n a j := by
  have hs : 0 < s := by linarith only [h.width]
  have hA' : 2*a ≤ A := by
    apply le_of_mul_le_mul_right _ hJ
    linarith only [h₁,hA,mul_le_mul_of_nonneg_right h.half hn.le]
  have hJ' : 2*j ≤ J := by
    linarith only [h₂,mul_le_mul_of_nonneg_right h.width hj]
  have h₃ : A*j ≤ n := by
    linarith only [hcut,mul_le_mul_of_nonneg_left hJ' ha]
  have h₄ : J*a ≤ n := by
    linarith only [hcut,mul_le_mul_of_nonneg_right hA' hj]
  have h₅ : a*j ≤ n := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ha]
  refine ⟨by linarith only [h₄],?_,?_⟩
  · apply le_of_mul_le_mul_right _ hn
    linarith only [mul_le_mul_of_nonneg_right hA hj,mul_le_mul_of_nonneg_right h₃ hJ.le]
  · apply (div_le_iff₀ hn).mp
    apply h.small_root ((div_le_one hn).mpr h₅)
    have h₆ : 0 ≤ A := by linarith only [hA',ha]
    have h₇ : 0 ≤ A*j+J*a := by positivity
    have h₈ := pow_le_pow_left₀ h₇ hcut 2
    have h₉ := mul_le_mul_of_nonneg_right hA (mul_nonneg ha hj)
    field_simp
    linarith only [h₈,h₉,sq_nonneg (A*j-J*a)]
end Iris71.Rect
end

/- IrisRectAlternative -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {c s v : ℚ} {n J : ℕ}
def breadth (c : ℚ) (n J : ℕ) := ⌊c*n/J⌋₊
theorem Test.box (h : Test c s v) (hJ : 0 < J) (n : ℕ) :
    ∃ d w : ℕ, d ≤ breadth c n J ∧ w ≤ J ∧ (d : ℚ)*J ≤ s*n ∧
      (w : ℚ)*s ≤ J ∧ n < (d+1)*(w+1) := by
  have hs : 0 < s := by linarith only [h.width]
  have hj : 0 < (J : ℚ) := by exact_mod_cast hJ
  have h₀ : s*(n : ℚ)/J ≤ c*n/J := by
    have hsc : s ≤ c := by linarith only [h.half,hs]
    gcongr
  have h₁ : 0 ≤ s*(n : ℚ)/J := by positivity
  have h₂ : (J : ℚ)/s ≤ J := by
    apply (div_le_iff₀ hs).mpr
    linarith only [mul_le_mul_of_nonneg_left h.width hj.le,hj]
  have h₃ : 0 ≤ (J : ℚ)/s := by positivity
  let d := ⌊s*(n : ℚ)/J⌋₊
  let w := ⌊(J : ℚ)/s⌋₊
  have hd : (d : ℚ) ≤ s*n/J := Nat.floor_le h₁
  have hw : (w : ℚ) ≤ J/s := Nat.floor_le h₃
  refine ⟨d,w,Nat.le_floor (hd.trans h₀),Nat.cast_le.mp (hw.trans h₂),
    (le_div_iff₀ hj).mp hd,(le_div_iff₀ hs).mp hw,?_⟩
  have h₄ : s*(n : ℚ)/J < (d : ℚ)+1 := Nat.lt_floor_add_one _
  have h₅ : (J : ℚ)/s < (w : ℚ)+1 := Nat.lt_floor_add_one _
  have hp : (n : ℚ) < ((d : ℚ)+1)*((w : ℚ)+1) := by
    calc
      _ = (s*n/J)*(J/s) := by field_simp
      _ < _ := mul_lt_mul_of_nonneg_of_pos h₄ h₅.le h₁ (by positivity)
  exact_mod_cast hp
theorem Test.cap (_h : Test c s v) (hJ : 0 < J) (n : ℕ) :
    c*n ≤ ((breadth c n J : ℚ)+2)*J := by
  have hj : 0 < (J : ℚ) := by exact_mod_cast hJ
  have h₀ : c*n/J < (breadth c n J : ℚ)+1 := Nat.lt_floor_add_one _
  linarith only [(div_lt_iff₀ hj).mp h₀,hj]
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E}
theorem Test.alternative (h : Test c s v) (hJ : 0 < J)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤) :
    support k α β (breadth c (finrank k E) J) J = ⊤ ∨
    ∃ F : k[X][Y], Prime F ∧ aevalAeval α β F = 0 ∧
      ((F.natDegree = 0 ∧ (horizontal F : ℚ)*J ≤ s*finrank k E) ∨
        (0 < F.natDegree ∧ Narrow c v J (finrank k E) (horizontal F) F.natDegree ∧
        finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
          horizontal F*F.natDegree+horizontal F+F.natDegree)) := by
  let n := finrank k E
  let A := breadth c n J
  have hn : 0 < (n : ℚ) := Nat.cast_pos.mpr finrank_pos
  have hj : 0 < (J : ℚ) := Nat.cast_pos.mpr hJ
  obtain ⟨d,w,hd,hw,hd',hw',hsize⟩ := h.box hJ n
  obtain ⟨F,hp,hgrid,hf⟩ := prime_grid α β hsize
  have ha : (horizontal F : ℚ)*J ≤ s*n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.1) hj.le).trans hd'
  rcases Nat.eq_zero_or_pos F.natDegree with hz|hz
  · exact .inr ⟨F,hp,hf,.inl ⟨hz,ha⟩⟩
  have hv : (F.natDegree : ℚ)*s ≤ J :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.2)
      (show 0 ≤ s by linarith only [h.width])).trans hw'
  by_cases hcut : n+2*horizontal F*F.natDegree <
      (A+2)*F.natDegree+(J+2)*horizontal F
  · exact .inl (interpolation hp hf hz (by have := hgrid.2; omega)
      ((hgrid.1.trans hd).trans (Nat.le_succ _)) hgen hcut)
  have h₀ : (A+2 : ℚ)*F.natDegree+(J+2 : ℚ)*horizontal F ≤
      n+2*(horizontal F : ℚ)*F.natDegree := by exact_mod_cast le_of_not_gt hcut
  have h₁ : (A+2 : ℚ)*F.natDegree+(J : ℚ)*horizontal F ≤
      n+2*(horizontal F : ℚ)*F.natDegree := by
    linarith only [h₀,Nat.cast_nonneg (α := ℚ) (horizontal F)]
  have hh := h.thin hn hj (Nat.cast_nonneg _) (Nat.cast_nonneg _) ha hv (h.cap hJ n) h₁
  have h₂ : 2*(horizontal F : ℚ)*F.natDegree < n := by
    linarith only [hh.area,mul_lt_mul_of_pos_right h.small hn]
  exact .inr ⟨F,hp,hf,.inr ⟨hz,hh,evalGrid_rank hp hz hf hgen (by exact_mod_cast h₂)⟩⟩
end Iris71.Rect
end
end

/- IrisCensusPrice -/
section
namespace Iris71.Census
def p : ℚ := 2130706433
def scale : ℚ := 1000000000000000
def v : ℚ := 157/5000
def μ (u : ℚ) := max (23/5000/u) (1/3)
def error (u n n' H : ℚ) := 35*n'+n+600000000*(41/20000)*u*H
def bill (u n n' H : ℚ) := μ u*p*n+error u n n' H
theorem p_pos : 0 < p := by norm_num [p]
theorem scale_pos : 0 < scale := by norm_num [scale]
theorem test : Rect.Test 9 3 v := by constructor <;> norm_num [v]
structure Caps (u n n' H : ℚ) : Prop where
  time : 155/20000 ≤ u
  degree : 0 < n
  reverse : 0 ≤ n'
  height : 0 ≤ H
  cap : u*n' ≤ 551/10000*p
inductive Price (n n' H N : ℚ) : Prop where
  | value (bound : N ≤ 8900*H)
  | seed (bound : N ≤ p*3*n/1000+n')
  | rectangle (bound : N ≤ 8900/1000*(9*n*n'/1000+1000*H))
  | relation {a j δ : ℚ}
      (ha : 1 ≤ a) (hj : 1 ≤ j) (hn : Rect.Narrow 9 v 1000 n a j)
      (hd : δ*n ≤ (a*j+a+j)*(a*n'+j*H))
      (bound : N ≤ 89/10*j*(p*a+δ)+j)
variable {u n n' H N a j δ : ℚ}
theorem μ_min (u : ℚ) : 1/3 ≤ μ u := le_max_right _ _
theorem μ_pos (u : ℚ) : 0 < μ u := lt_of_lt_of_le (by norm_num) (μ_min u)
theorem Caps.pos (h : Caps u n n' H) : 0 < u := by linarith only [h.time]
theorem Caps.small (h : Caps u n n' H) : n' ≤ (25/2)*(μ u*p) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_max_left _ _) p_pos.le) (by norm_num))
  rw [div_mul_eq_mul_div _ u p,← mul_div_assoc]
  apply (le_div_iff₀ h.pos).mpr
  linarith only [h.cap,p_pos]
theorem Caps.loss (h : Caps u n n' H) : 9400*H ≤ 600000000*(41/20000)*u*H :=
  mul_le_mul_of_nonneg_right (by linarith only [h.time]) h.height
theorem Caps.rectangle (h : Caps u n n' H) :
    8900/1000*(9*n*n'/1000+1000*H) ≤ bill u n n' H := by
  have h₀ : 8900/1000*9*n'/1000 ≤ μ u * p := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) p_pos.le)
    rw [div_mul_eq_mul_div _ u p]
    apply (le_div_iff₀ h.pos).mpr
    linarith only [h.cap,p_pos]
  unfold bill error
  linarith only [mul_le_mul_of_nonneg_right h₀ h.degree.le,h.loss,h.reverse,h.height,h.degree]
theorem Caps.value (h : Caps u n n' H) : 8900*H ≤ bill u n n' H := by
  apply le_trans _ h.rectangle
  linarith only [mul_nonneg h.degree.le h.reverse]
theorem Caps.seed (h : Caps u n n' H) : p*3*n/1000+n' ≤ bill u n n' H := by
  have hh := mul_le_mul_of_nonneg_right (μ_min u) (mul_nonneg p_pos.le h.degree.le)
  unfold bill error
  linarith only [hh,h.loss,h.reverse,h.height,h.degree,mul_nonneg p_pos.le h.degree.le]
theorem Caps.relation_height (h : Caps u n n' H) (ha : 1 ≤ a) (hj : 1 ≤ j)
    (hn : Rect.Narrow 9 v 1000 n a j)
    (hd : δ*n ≤ (a*j+a+j)*(a*n'+j*H)) :
    j*δ ≤ (v+1/1000)*v*n*n' + v*(1000/9)*n' + (5/2)*v*(1000/9)^2*H := by
  have hv := test.pos
  have h₀ : 0 ≤ a := by linarith only [ha]
  have h₁ : 0 ≤ j := by linarith only [hj]
  have h₂ : a*j+a ≤ (v+1/1000)*n := by linarith only [hn.area,hn.horizontal]
  have h₃ : j ≤ 1000/9 := by linarith only [hn.vertical]
  have h₄ : a*j+a+j ≤ (5/2)*v*n := by
    have hx := hn.horizontal
    have hu := hn.area
    unfold v at hu ⊢
    linarith only [hx,hu,mul_le_mul_of_nonneg_right ha h₁,h.degree]
  have h₅ := mul_le_mul h₂ hn.area (mul_nonneg h₀ h₁)
    (mul_nonneg (by positivity) h.degree.le)
  have h₆ := mul_le_mul hn.area h₃ h₁ (mul_nonneg hv.le h.degree.le)
  have h₇ := mul_le_mul h₄ (pow_le_pow_left₀ h₁ h₃ 2) (sq_nonneg _)
    (mul_nonneg (by positivity) h.degree.le)
  apply le_of_mul_le_mul_right _ h.degree
  linarith only [mul_le_mul_of_nonneg_left hd h₁,mul_le_mul_of_nonneg_right h₅ h.reverse,
    mul_le_mul_of_nonneg_right h₆ h.reverse,mul_le_mul_of_nonneg_right h₇ h.height]
theorem Caps.relation (h : Caps u n n' H) (ha : 1 ≤ a) (hj : 1 ≤ j)
    (hn : Rect.Narrow 9 v 1000 n a j)
    (hd : δ*n ≤ (a*j+a+j)*(a*n'+j*H)) :
    89/10*j*(p*a+δ)+j ≤ bill u n n' H := by
  have h₀ := h.relation_height ha hj hn hd
  have h₁ := mul_le_mul_of_nonneg_left hn.area p_pos.le
  have h₂ := mul_le_mul_of_nonneg_left h.small h.degree.le
  have h₃ : j ≤ n := by
    have h₄ := mul_le_mul_of_nonneg_right ha (show 0 ≤ j by linarith only [hj])
    have h₅ := mul_le_mul_of_nonneg_right test.small.le h.degree.le
    linarith only [h₄,h₅,hn.area,h.degree]
  have h₄ := mul_le_mul_of_nonneg_right (μ_min u) (mul_nonneg p_pos.le h.degree.le)
  unfold v at h₀ h₁
  unfold bill error
  linarith only [h₀,h₁,h₂,h₃,h₄,h.loss,h.height,h.reverse,mul_nonneg p_pos.le h.degree.le]
theorem Price.bound (h : Caps u n n' H) (hc : Price n n' H N) :
    N ≤ bill u n n' H := by
  cases hc with
  | value he => exact he.trans h.value
  | seed he => exact he.trans h.seed
  | rectangle he => exact he.trans h.rectangle
  | relation ha hj hn hd he => exact he.trans (h.relation ha hj hn hd)
end Iris71.Census
end

/- IrisDualFrame -/
section
namespace Iris71.Dual
open Census
def θ : ℚ := 28896/88024
def A : ℚ := 3612000/88024
def B : ℚ := 277200/88024
def V : ℚ := 92151602049024/682029720077824
def E₁ : ℚ := 15803/1000
def E₂ : ℚ := 404/27
def gap : ℚ := 41/20000
def norm (E : ℚ) := 4*B*V*E
def reverseNorm (E : ℚ) := 4*A*V*E
theorem gap_pos : 0 < gap := by norm_num [gap]
theorem B_pos : 0 < B := by norm_num [B]
theorem A_pos : 0 < A := by norm_num [A]
theorem V_pos : 0 < V := by norm_num [V]
theorem θ_pos : 0 < θ := by norm_num [θ]
theorem norm_pos {E : ℚ} (h : 0 < E) : 0 < norm E :=
  mul_pos (mul_pos (mul_pos (by norm_num) B_pos) V_pos) h
structure Frame (P : Phase) (E : ℚ) : Prop where
  positive : 0 < E
  cart : val 101000000*(E+2) ≤ val P.C
  side : val P.s ≤ V*E
  base : P.base*p*norm E ≤ scale
  axis : val P.axis*norm E ≤ 1
  order : P.early ≤ P.late
  early : 3*P.early*(23/5000:ℚ)*(155/20000-gap) ≤ P.late*(155/20000:ℚ)^2
  late : 3*P.late*(23/5000:ℚ)*(261/20000-gap) ≤ P.late*(261/20000:ℚ)^2
  eta : P.late*p*norm E*E ≤ 3*gap*scale
  cap : (8477/200)*reverseNorm E*E ≤ 551/10000*p*gap
  forward : (8477/200)*norm E*E ≤ 15/2000*p*gap
  line : P.L₀+122920*θ ≤ P.L
  high : 2*max (122920+(P.L₀:ℚ)) (P.L₀/θ) ≤ P.L₂
theorem frame_first : Frame first E₁ := by
  constructor <;> norm_num [first,E₁,A,B,V,θ,norm,reverseNorm,gap,p,scale,val,unit,
    Certificate.rat,max_def]
theorem frame_second : Frame second E₂ := by
  constructor <;> norm_num [second,E₂,A,B,V,θ,norm,reverseNorm,gap,p,scale,val,unit,
    Certificate.rat,max_def]
end Iris71.Dual
end

/- IrisCensusRate -/
section
namespace Iris71.Dual
open Census
variable {r u t E : ℚ} {P : Phase} {z : Entry}
theorem early_quotient {k l : ℕ} (hu : t ≤ u) (ht : 2*gap ≤ t)
    (hr : 0 ≤ r) (hru : r ≤ u-gap) (hk : k ≤ l)
    (h : 3*k*(23/5000:ℚ)*(t-gap) ≤ l*t^2) :
    k*r*μ u ≤ l*u/3 := by
  have ht' : 0 < t := by linarith only [gap_pos,ht]
  have hu' := ht'.trans_le hu
  have hw : r*t^2 ≤ (t-gap)*u^2 := by
    have hh : gap*t ≤ (t-gap)*u :=
      (mul_le_mul_of_nonneg_right (by linarith only [ht] : gap ≤ t-gap) ht'.le).trans
        (mul_le_mul_of_nonneg_left hu (by linarith only [ht,gap_pos]))
    linarith only [mul_le_mul_of_nonneg_right hru (sq_nonneg t),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)]
  unfold μ
  rw [mul_max_of_nonneg _ _ (mul_nonneg (Nat.cast_nonneg _) hr)]
  apply max_le
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hu').mpr
    apply le_of_mul_le_mul_right _ (pow_pos ht' 2)
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℚ) k),
      mul_le_mul_of_nonneg_right h (sq_nonneg u)]
  · have h₀ : (k:ℚ)*r ≤ l*u := mul_le_mul (Nat.cast_le.mpr hk)
      (by linarith only [hru,gap_pos]) hr (Nat.cast_nonneg _)
    linarith only [h₀]
theorem Frame.eta_quotient (h : Frame P E) (ha : Active z r) :
    P.eta r*μ (z.t-9/20000) ≤ P.late*(z.t-9/20000)/3 := by
  obtain ⟨ht,hr,hu⟩ := ha
  norm_num [val,unit,Certificate.rat] at ht hu
  have hv : r ≤ z.t-9/20000-gap := by unfold gap; linarith only [hu]
  unfold Phase.eta
  split
  · exact early_quotient (by linarith only [ht]) (by norm_num [gap]) hr.le hv h.order h.early
  · rename_i hn
    norm_num [val,unit,Certificate.rat] at hn
    split
    · rename_i hh
      norm_num [val,unit,Certificate.rat] at hh
      have hz : 69/5000 ≤ z.t-9/20000 := by linarith only [hu,hh]
      have he : μ (z.t-9/20000) = 1/3 := by
        apply max_eq_right
        apply (div_le_iff₀ (by linarith only [hz])).mpr
        linarith only [hz]
      rw [he]
      have hx : r+val 205000 ≤ z.t-9/20000 := by
        norm_num [val,unit,Certificate.rat]
        linarith only [hu]
      linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℚ) P.late)]
    exact early_quotient (by linarith only [hu,hn]) (by norm_num [gap]) hr.le hv le_rfl h.late
theorem Frame.eta_bill (h : Frame P E) (ha : Active z r) {n : ℚ} (hn : 0 ≤ n) :
    P.eta r*(μ (z.t-9/20000)*p*n/scale) ≤
      (z.t-9/20000)*gap*n/(norm E*E) := by
  have hu : 0 < z.t-9/20000 := by
    have h₀ := ha.1
    norm_num [val,unit,Certificate.rat] at h₀
    linarith only [h₀]
  have hh := norm_pos h.positive
  have hk := h.positive
  have hp := p_pos
  have hs := scale_pos
  rw [← mul_div_assoc,div_le_div_iff₀ hs (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right (h.eta_quotient ha)
    (show 0 ≤ p*n*(norm E*E) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h.eta (mul_nonneg hu.le hn)
  linarith only [h₁,h₂]
theorem Frame.census_caps (h : Frame P E) (ha : val 820000 < z.t)
    {n n' H : ℚ} (hn : 0 < n) (hn' : 0 ≤ n') (hh : 0 ≤ H)
    (hcap : (z.t-9/20000)*gap*n' ≤ (8477/200)*reverseNorm E*E) :
    Caps (z.t-9/20000) n n' H := by
  norm_num [val,unit,Certificate.rat] at ha
  refine ⟨by linarith only [ha],hn,hn',hh,?_⟩
  apply le_of_mul_le_mul_right _ gap_pos
  linarith only [hcap,h.cap]
theorem Frame.census_forward (h : Frame P E) (ha : val 820000 < z.t)
    {n : ℚ} (hn : 0 ≤ n) (hcap : (z.t-9/20000)*gap*n ≤ (8477/200)*norm E*E) : n < p := by
  norm_num [val,unit,Certificate.rat] at ha
  have hh := hcap.trans h.forward
  unfold gap at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ha.le hn,p_pos]
end Iris71.Dual
end

/- IrisDualDirect -/
section
namespace Iris71.Dual
open Certificate
structure Charged (P : Phase) (z : Entry) : Prop extends z.Basic where
  inside : val P.s * z.Q ≤ z.H
  front : z.G/2 ≤ z.H
  reverseHalf : z.G/2 ≤ z.J
  limit : z.N ≤ 265
structure Price (z : Entry) (u ρ top : ℚ) : Prop where
  cost : z.G/2+u*z.N ≤ z.H
  side : z.G/2+ρ*u*z.N ≤ z.J
  limit : z.N ≤ top
variable {P : Phase} {z : Entry} {w : Weights} {p : Parameters} {f : Family}
variable {q b l u ρ top : ℕ} {x y : ℚ}
theorem Charged.height_paid (h : Charged P z) (hq : val q * z.N ≤ z.Q) :
    val (times P.s q)*z.N ≤ z.H := by
  apply le_trans (mul_le_mul_of_nonneg_right (times_le _ _) h.samples)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hq (val_nn _)).trans h.inside
theorem Price.round (h : Price z x y (val top)) (hn : 0 ≤ z.N)
    (hu : val u ≤ x) (hρ : val ρ ≤ y) : Price z (val u) (val ρ) (val top) := by
  have hr := mul_le_mul hρ hu (val_nn _) ((val_nn _).trans hρ)
  exact ⟨(add_le_add_right (mul_le_mul_of_nonneg_right hu hn) _).trans h.cost,
    (add_le_add_right (mul_le_mul_of_nonneg_right hr hn) _).trans h.side,h.limit⟩
theorem Price.direct (h : Price z (val u) (val ρ) (val top))
    (hl : val l ≤ z.G) :
    val («over» l top)*z.N ≤ z.G :=
  (mul_le_mul_of_nonneg_left h.limit (val_nn _)).trans ((over_le _ _).trans hl)
theorem Price.pressure (h : Price z (val u) (val ρ) (val top))
    (hb : z.H ≤ val b) (hl : val l ≤ z.G) (hz : z.Basic) :
    val («over» (times l u) (b-l/2))*z.N ≤ z.G := by
  let y := b-l/2
  have hu : val u*z.N ≤ val y := by
    unfold y
    rw [val_ramp]
    apply le_max_of_le_right
    linarith only [h.cost,hb,hl,val_half l]
  rcases Nat.eq_zero_or_pos y with hy|hy
  · change val («over» _ y)*z.N ≤ z.G
    rw [hy]
    simp [«over»,hz.degree]
  have hr : val («over» (times l u) y)*val y ≤ z.G*val u :=
    ((over_le _ _).trans (times_le _ _)).trans (mul_le_mul_of_nonneg_right hl (val_nn _))
  apply le_of_mul_le_mul_right _ (val_pos hy)
  linarith only [mul_le_mul_of_nonneg_right hr hz.samples,mul_le_mul_of_nonneg_left hu hz.degree]
def Score.direct (s : Score) (P : Phase) (f : Family) (l u b top ρ q : ℕ) : Bool :=
  let g := perDegree l u b top
  s.pass f g (max (g/2+u) (times P.s q)) (g/2+times ρ u) q
theorem Price.lower (h : Price z (val u) (val ρ) (val top))
    (hc : Charged P z) (hf : z.family = f)
    (hb : z.H ≤ val b) (hl : val l ≤ z.G)
    (hq : val q * z.N ≤ z.Q) :
    let g := perDegree l u b top
    Lower z f g (max (g/2+u) (times P.s q)) (g/2+times ρ u) q := by
  let g := perDegree l u b top
  have h₁ : val g * z.N ≤ z.G := by
    unfold g perDegree
    rw [val_max,max_mul_of_nonneg _ _ hc.samples]
    exact max_le (h.direct hl) (h.pressure hb hl hc.toBasic)
  have h₂ : val (g/2) * z.N ≤ z.G/2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_right (val_half g) hc.samples]
  refine ⟨hf,h₁,?_,?_,hq⟩
  · rw [val_max,max_mul_of_nonneg _ _ hc.samples,val_add]
    exact max_le (by linarith only [h₂,h.cost]) (hc.height_paid hq)
  · rw [val_add]
    linarith only [h₂,h.side,mul_le_mul_of_nonneg_right (times_le ρ u) hc.samples]
theorem Score.direct_sound {t : ℕ}
    (hr : Price z (val u) (val ρ) (val top))
    (hc : Charged P z) (hf : z.family = f)
    (hb : z.H ≤ val b) (hl : val l ≤ z.G)
    (hq : val q * z.N ≤ z.Q) (hz : z.t ≤ val t)
    (hs : (w.atTime p t).direct P f l u b top ρ q = true) :
    z.N ≤ w.charge p z :=
  Score.sound hz hc.samples (hr.lower hc hf hb hl hq) hs
end Iris71.Dual
end

/- IrisDualSmall -/
section
namespace Iris71.Dual
open Certificate
def Phase.smallFee (P : Phase) (x : ℚ) := max (val 6000000) (val P.proper*(x+35))
def Phase.curveFee (P : Phase) (x : ℚ) := val P.curve*(x+38)^2
def Phase.smallN (P : Phase) (W : Window) :=
  max 6000000 (timesUp P.proper (W.C+35*unit))
def Phase.curveN (P : Phase) (W : Window) :=
  let x := max W.G W.H+38*unit
  timesUp P.curve (timesUp x x)
inductive Small (P : Phase) (z : Entry) : Prop where
  | front (hf : z.family = .base) (he : ∀ x ≥ z.H, z.N ≤ P.smallFee x*z.H)
  | back (hf : z.family = .base) (he : z.N ≤ val 3030000*z.J)
  | proper (hf : z.family = .front ∨ z.family = .full)
      (he : ∀ x ≥ z.sG, z.sH ≤ x → z.N ≤ P.curveFee x*z.H)
def Score.small (s : Score) (P : Phase) (W : Window) : Bool :=
  let q := P.payoutN W.r 0
  s.pass .base 0 («over» unit (P.smallN W)) 0 q &&
    s.pass .base 0 0 («over» unit 3030000) q &&
    s.pass .front 0 («over» unit (P.curveN W)) 0 q
variable {P : Phase} {z : Entry} {w : Weights} {p : Parameters} {W : Window}
theorem Phase.smallN_bound (P : Phase) (W : Window) :
    P.smallFee (val W.C) ≤ val (P.smallN W) := by
  unfold smallFee smallN
  rw [val_max]
  have h := le_timesUp P.proper (W.C+35*unit)
  rw [val_add,val_whole] at h
  norm_num at h
  exact max_le_max le_rfl h
theorem Phase.curveN_bound (P : Phase) (W : Window) :
    P.curveFee (val (max W.G W.H)) ≤ val (P.curveN W) := by
  let x := max W.G W.H+38*unit
  have h := (mul_le_mul_of_nonneg_left (le_timesUp x x) (val_nn P.curve)).trans
    (le_timesUp _ _)
  have he : val x = val (max W.G W.H)+38 := by rw [show x = _ from rfl,val_add,val_whole]; norm_num
  change val P.curve*(val (max W.G W.H)+38)^2 ≤ _
  rw [← he,sq]
  exact h
theorem inverse_charge {x : ℚ} {u : ℕ} (hx : 0 ≤ x) (hh : z.N ≤ val u*x) :
    val («over» unit u)*z.N ≤ x := by
  have h := over_le unit u
  rw [val_unit] at h
  linarith only [mul_le_mul_of_nonneg_left hh (val_nn («over» unit u)),
    mul_le_mul_of_nonneg_right h hx]
theorem Score.small_sound (hp : 0 < P.C) (hw : W.Inside z)
    (hb : z.Basic) (hc : Small P z) (hq : P.Plain z)
    (hs : (w.atTime p W.t).small P W = true) : z.N ≤ w.charge p z := by
  simp only [small,Bool.and_eq_true] at hs
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hs
  have hq' := hq.localBound hp hb hw
  have hg : val 0*z.N ≤ z.G := by simpa using hb.degree
  have hh : val 0*z.N ≤ z.H := by simpa using hb.height
  have hj : val 0*z.N ≤ z.J := by simpa using hb.reverse
  cases hc with
  | front hf he =>
    have hu := inverse_charge hb.height ((he _ hw.front).trans
      (mul_le_mul_of_nonneg_right (P.smallN_bound _) hb.height))
    exact Score.sound hw.right hb.samples ⟨hf,hg,hu,hj,hq'⟩ h₁
  | back hf he =>
    exact Score.sound hw.right hb.samples ⟨hf,hg,hh,inverse_charge hb.reverse he,hq'⟩ h₂
  | proper hf he =>
    have hl := hw.G.trans (val_le.mpr (le_max_left W.G W.H))
    have hr := hw.H.trans (val_le.mpr (le_max_right W.G W.H))
    have hu := inverse_charge hb.height ((he _ hl hr).trans
      (mul_le_mul_of_nonneg_right (P.curveN_bound _) hb.height))
    rcases hf with hf|hf
    · exact Score.sound hw.right hb.samples ⟨hf,hg,hu,hj,hq'⟩ h₃
    · exact Score.sound hw.right hb.samples ⟨hf,hg,hu,hj,hq'⟩ h₃
def Weights.free (w : Weights) (P : Phase) :=
  decide (unit*unit ≤ w.X * P.payoutN 5060000 0)
theorem Weights.free_sound (hp : 0 < P.C)
    (h : w.free P = true) (ht : z.t = val 5310000)
    (hb : z.Basic) (hf : z.family = .base)
    (hq : P.Plain z) : z.N ≤ w.charge p z := by
  have ha : Active z (val 5060000) := by
    unfold Active
    rw [ht]
    norm_num [val,unit,rat]
  have hh : val (P.payoutN 5060000 0)*z.N ≤ z.Q := by
    apply le_trans _ (hq _ ha)
    apply mul_le_mul_of_nonneg_right _ hb.samples
    unfold Phase.payoutN Phase.payout
    rw [val_min,val_max,Phase.etaN_eq,val_zero]
    exact min_le_min le_rfl (max_le_max (Phase.cartN_le hp (by decide)) le_rfl)
  apply Score.sound (p := p) (w := w) ht.le hb.samples
    (f := .base) (g := 0) (h := 0) (j := 0)
    ⟨hf,by simpa using hb.degree,by simpa using hb.height,by simpa using hb.reverse,hh⟩
  simpa [Weights.free,Score.pass,Weights.atTime,Family.useH,Family.useG] using h
end Iris71.Dual
end

/- IrisDualAxis -/
section
namespace Iris71.Dual
open Certificate
structure Axis where
  family : Family
  G : ℕ
  H : ℕ
  J : ℕ
  g : ℕ
  h : ℕ
  j : ℕ
  z : ℕ
  root : ℕ
  wide : Bool
def Axis.tick (a : Axis) : ℕ := if a.wide then
    match a.family with
    | .weak => 9
    | .base | .front => 8
    | _ => 24
  else 23
def Axis.check (a : Axis) : Bool :=
  decide ((a.root+a.tick*a.z)^2 ≤ 4*52152*a.z*unit ∧ (a.z = 0 → a.root = 0))
/-- Near the right end of a window we can use a second supporting
line for the reciprocal, because the admissible degree times the
elapsed time is bounded by the phase constant. -/
def Phase.allowance (P : Phase) (r : ℚ) : ℚ :=
  if P.L ≤ 51786 ∧ P.C ≤ 1800000000 then
    min (val P.loss) (max 0 (1565/100-307*r))
  else val P.loss
def Phase.allowanceN (P : Phase) (n : ℕ) : ℕ :=
  if P.L ≤ 51786 ∧ P.C ≤ 1800000000 then
    min P.loss (1565000000-307*n)
  else P.loss
theorem Phase.allowance_val (P : Phase) (n : ℕ) :
    val (P.allowanceN n) = P.allowance (val n) := by
  unfold allowanceN allowance
  split
  · rw [val_min,val_ramp,val_scale]
    norm_num [val,unit,Certificate.rat]
  rfl
def Phase.AxisPaid (P : Phase) (z : Entry) (tick : ℕ) (x : ℚ) : Prop :=
  ∀ r, Active z r → ∀ u,
    (∀ d : ℚ, 0 < d → d*r ≤ val P.C →
      u ≤ 52152*r/d + x*r*max 0 (d-tick)) →
    P.payout r (val P.axis * max 0 (u-P.allowance r*r))*z.N ≤ z.Q
structure Axis.Matches (a : Axis) (P : Phase) (z : Entry) : Prop where
  family : z.family = a.family
  G : val a.G ≤ z.G
  H : val a.H ≤ z.H
  J : val a.J ≤ z.J
  g : val a.g*z.N ≤ z.G
  h : val a.h*z.N ≤ z.H
  j : val a.j*z.N ≤ z.J
  price : if a.z = 0 then P.Plain z else P.AxisPaid z a.tick (val a.z)
def Axis.income (a : Axis) (P : Phase) (r : ℕ) : ℕ :=
  let tangent := times a.root r
  if a.z*P.C^2 ≤ 52152*r^2*unit ∧ a.tick*r ≤ P.C then
    max tangent («over» (times (52152*r) r) P.C + times a.z (P.C-a.tick*r))
  else tangent
def Axis.rate (a : Axis) (P : Phase) (r : ℕ) : ℕ :=
  if a.z = 0 then 0 else
  times P.axis (a.income P r - timesUp (P.allowanceN r) r)
variable {a : Axis} {P : Phase} {z : Entry} {W : Window} {r d : ℚ}
theorem Axis.root_bound (hc : a.check = true) :
    (val a.root+a.tick*val a.z)^2 ≤ 4*52152*val a.z := by
  obtain ⟨hs,_⟩ := of_decide_eq_true hc
  have hh := Nat.cast_le (α := ℚ) |>.mpr hs
  push_cast at hh
  unfold val rat
  have hu := unit_q
  field_simp
  linarith only [hh]
theorem Axis.tangent (hc : a.check = true) (hr : 0 < r) (hd : 0 < d) :
    val a.root*r ≤ 52152*r/d+val a.z*r*max 0 (d-a.tick) := by
  have hx := root_bound hc
  have hu : (val a.root+a.tick*val a.z)*d ≤ 52152+val a.z*d^2 := by
    by_contra! hlt
    have hp := mul_pos (by norm_num : (0:ℚ)<4*52152) (sub_pos.mpr hlt)
    linarith only [hp,mul_le_mul_of_nonneg_right hx (sq_nonneg d),
      sq_nonneg ((val a.root+a.tick*val a.z)*d-2*52152)]
  have hz : val a.root ≤ 52152/d+val a.z*max 0 (d-a.tick) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (d-a.tick)) (val_nn a.z)
    apply le_trans _ (add_le_add_right h₁ _)
    field_simp
    linarith only [hu]
  rw [← div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right hz hr.le]
theorem Axis.endpoint (hP : 0 < P.C) (hr : 0 < r) (hd : 0 < d)
    (hc : d*r ≤ val P.C) (hz : val a.z*(val P.C)^2 ≤ 52152*r^2) :
    52152*r*r/val P.C+val a.z*(val P.C-a.tick*r) ≤
      52152*r/d+val a.z*r*max 0 (d-a.tick) := by
  have hv := val_pos hP
  have h₁ : val a.z*d*val P.C ≤ 52152*r := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [hz,mul_le_mul_of_nonneg_left hc (mul_nonneg (val_nn a.z) hv.le)]
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_left (le_max_right (0 : ℚ) (d-a.tick)) (mul_nonneg (val_nn a.z) hr.le)) _)
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h₁)]
theorem Axis.income_le {n : ℕ} (hc : a.check = true) (hP : 0 < P.C) (hn : 0 < val n)
    (hd : 0 < d) (he : d*val n ≤ val P.C) :
    val (a.income P n) ≤ 52152*val n/d + val a.z*val n*max 0 (d-a.tick) := by
  have h₀ := (times_le _ _).trans (tangent hc hn hd)
  unfold income
  dsimp only
  split
  · rename_i h
    rw [val_max,val_add]
    apply max_le h₀
    have hz : val a.z*(val P.C)^2 ≤ 52152*(val n)^2 := by
      have hh := Nat.cast_le (α := ℚ) |>.mpr h.1
      push_cast at hh
      unfold val rat
      have := unit_q
      field_simp
      linarith only [hh]
    apply le_trans _ (endpoint hP hn hd he hz)
    apply add_le_add
    · apply le_trans (over_div _ hP)
      apply div_le_div_of_nonneg_right _ (val_nn _)
      have hh := times_le (52152*n) n
      rw [val_scale] at hh
      norm_num at hh
      exact hh
    · have hh := times_le a.z (P.C-a.tick*n)
      rw [val_sub h.2,val_scale] at hh
      norm_num at hh
      exact hh
  · exact h₀
theorem Axis.Matches.charge (hm : a.Matches P z) (hw : W.Inside z)
    (hp : 0 < P.C) (hb : z.Basic) (hc : a.check = true) :
    val (P.payoutN W.r (a.rate P W.r))*z.N ≤ z.Q := by
  have h := hm.price
  unfold Axis.rate
  split
  · rename_i he
    rw [ite_eq_left he] at h
    exact h.localBound hp hb hw
  · rename_i he
    rw [ite_eq_right he] at h
    apply Phase.Paid.localBound_at (f := fun r =>
      val P.axis * max 0 (val (a.income P W.r)-P.allowance r*r)) hp _ hb hw
    · intro _
      apply le_trans (times_le _ _)
      rw [val_ramp,← Phase.allowance_val]
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left (le_timesUp _ _) _))
        (val_nn _)
    · intro hr
      exact h _ hr _ fun d hd hD => Axis.income_le hc hp hr.2.1 hd hD
end Iris71.Dual
end

/- IrisDualCatalog -/
section
namespace Iris71.Dual
open Certificate
def Axis.allowed (a : Axis) (W : Window) : Bool :=
  match a.family with
  | .full => decide (a.G ≤ W.G ∧ a.H ≤ W.H ∧ a.J ≤ W.H)
  | .weak => decide (a.G ≤ W.g ∧ a.H ≤ W.h ∧ a.J ≤ W.C)
  | .front => decide (a.H ≤ W.H ∧ a.J ≤ W.C)
  | .back => decide (a.H ≤ W.C ∧ a.J ≤ W.H)
  | .base => decide (a.H ≤ W.C ∧ a.J ≤ W.C)
/-- A single entry can consume at most the entire pressure of its bin. -/
def individual (k q g m : ℕ) : ℕ :=
  max g («over» (times m q) (k*500000))
theorem individual_bound {k q g m : ℕ} {x n : ℚ}
    (hn : 0 ≤ n) (hq : val q*n ≤ rat 200 k) (hg : val g*n ≤ x) (hm : val m ≤ x) :
    val (individual k q g m)*n ≤ x := by
  rw [individual,val_max,max_mul_of_nonneg _ _ hn]
  refine max_le hg ?_
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    simp only [Nat.zero_mul,«over»,Nat.div_zero,val_zero,zero_mul]
    exact (val_nn _).trans hm
  have hp : 0 < val (k*500000) := val_pos (by omega)
  have he : rat 200 k = val (k*500000) := by
    norm_num [val,rat,unit]
    ring
  rw [he] at hq
  have hh := (over_le (times m q) (k*500000)).trans (times_le m q)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (val («over» (times m q) (k*500000))*val (k*500000))*n := by ring
    _ ≤ val m*val q*n := mul_le_mul_of_nonneg_right hh hn
    _ = val m*(val q*n) := by ring
    _ ≤ val m*val (k*500000) := mul_le_mul_of_nonneg_left hq (val_nn _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hp.le
def Axis.passes (a : Axis) (k : ℕ) (s : Score) (P : Phase) (W : Window) : Bool :=
  !a.allowed W ||
    let q := P.payoutN W.r (a.rate P W.r)
    s.pass a.family (individual k q a.g a.G)
      (max (individual k q a.h a.H) (times P.s q)) (individual k q a.j a.J) q
structure Catalog where
  size : ℕ
  item : ℕ → Axis
def Catalog.valid (D : Catalog) : Bool :=
  allN D.size fun i => (D.item i).check
def Catalog.axes (D : Catalog) (k : ℕ) (s : Score) (P : Phase) (W : Window) : Bool :=
  allN D.size fun i => (D.item i).passes k s P W
def Catalog.Contains (D : Catalog) (P : Phase) (z : Entry) : Prop :=
  ∃ i < D.size, (D.item i).Matches P z
variable {a : Axis} {P : Phase} {z : Entry} {W : Window}
variable {p : Parameters} {w : Weights} {D : Catalog}
theorem Axis.Matches.allowed (hm : a.Matches P z) (hw : W.Inside z) :
    a.allowed W = true := by
  have hf := hm.family
  have h₁ := hw.G
  have h₂ := hw.H
  have h₃ := hw.J
  have h₄ := hw.g
  have h₅ := hw.h
  have hh := val_le.mp (hm.H.trans hw.front)
  have hj := val_le.mp (hm.J.trans hw.back)
  unfold Entry.sG at h₁
  unfold Entry.sH at h₂
  unfold Entry.sJ at h₃
  unfold Entry.g at h₄
  unfold Entry.h at h₅
  rw [hf] at h₁ h₂ h₃ h₄ h₅
  unfold Axis.allowed
  cases he : a.family <;> rw [he] at h₁ h₂ h₃ h₄ h₅ <;> apply decide_eq_true
  · exact ⟨val_le.mp (hm.G.trans h₁),val_le.mp (hm.H.trans h₂),val_le.mp (hm.J.trans h₃)⟩
  · exact ⟨val_le.mp (hm.G.trans h₄),val_le.mp (hm.H.trans h₅),hj⟩
  · exact ⟨val_le.mp (hm.H.trans h₂),hj⟩
  · exact ⟨hh,val_le.mp (hm.J.trans h₃)⟩
  · exact ⟨hh,hj⟩
theorem Catalog.sound {k : ℕ} (hp : 0 < P.C) (hd : D.valid = true)
    (hi : W.Inside z) (hc : Charged P z) (hm : D.Contains P z)
    (hk : z.Q ≤ rat 200 k) (hs : D.axes k (w.atTime p W.t) P W = true) :
    z.N ≤ w.charge p z := by
  obtain ⟨i,hj,h⟩ := hm
  have ha := allN_eq.mp hs i hj
  change (D.item i).passes k _ _ _ = true at ha
  rw [Axis.passes,h.allowed hi,Bool.not_true,Bool.false_or] at ha
  have hq := h.charge hi hp hc.toBasic (allN_eq.mp hd i hj)
  have hl := hq.trans hk
  refine Score.sound hi.right hc.samples ⟨h.family,individual_bound hc.samples hl h.g h.G,?_,
    individual_bound hc.samples hl h.j h.J,hq⟩ ha
  rw [val_max,max_mul_of_nonneg _ _ hc.samples]
  exact max_le (individual_bound hc.samples hl h.h h.H) (hc.height_paid hq)
theorem Axis.Matches.of_bounds {g h j b N : ℚ}
    (hf : z.family = a.family) (hg : val a.G ≤ g) (hh : val a.H ≤ h) (hj : val a.J ≤ j)
    (hg' : g ≤ z.G) (hh' : h ≤ z.H) (hj' : j ≤ z.J) (hn : z.N ≤ N)
    (hc : val a.g*N ≤ g) (hd : val a.h*N ≤ h) (he : val a.j*N ≤ j)
    (hz : val a.z*N ≤ b)
    (hq : a.z = 0 → P.Plain z)
    (ha : a.z ≠ 0 → ∀ x ≥ 0, x*z.N ≤ b → P.AxisPaid z a.tick x) :
    a.Matches P z := by
  refine ⟨hf,hg.trans hg',hh.trans hh',hj.trans hj',?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (hc.trans hg')
  · exact (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (hd.trans hh')
  · exact (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (he.trans hj')
  · split
    · exact hq ‹_›
    · exact ha ‹_› _ (val_nn _) ((mul_le_mul_of_nonneg_left hn (val_nn _)).trans hz)
end Iris71.Dual
end

/- IrisDualLinks -/
section
namespace Iris71.Dual
def lowDegree (x : ℚ) := max 10 (val 610000000*x)
def jetDegree (x : ℚ) := val 364500000*x
def Phase.lowRate (P : Phase) (x : ℚ) :=
  6813*reciprocal (P.L₀*lowDegree x) / lowDegree x
def areaCost (x : ℚ) := max (val 3720000000*x) (val 1330000000*x^2+2)
def Phase.properRate (P : Phase) (x : ℚ) :=
  37247*reciprocal (P.L₂*x) / areaCost x
def graphCost (x h : ℚ) := val 216123*x^2+val 4387*h^2+val 359*x*h
def invDegree (x r v : ℚ) :=
  max (jetDegree x) (max (2/r) (val 182300000*x+(1+v)/(2*r)))
def Phase.Projected (P : Phase) (z : Entry) (D : ℚ → ℚ) : Prop :=
  ∀ cap ≥ z.H, P.Paid z (fun r => P.direct r (val 101000000*D r) cap)
def Phase.LargePaid (P : Phase) (z : Entry) : Prop :=
  ∀ x ≥ z.G, ∀ v ≥ 0, 1+val 119700000*x ≤ v^2 →
    P.Projected z (fun r => invDegree x r v)
def Phase.Sleeping (P : Phase) (z : Entry) : Prop :=
  ∀ x ≥ z.G, ∀ h ≥ z.J-z.G/2, 0 < reciprocal (P.L₂*x) →
    ∀ y ≥ 0, (x^2*h/reciprocal (P.L₂*x))^3 ≤ y^4 →
      z.N ≤ val 649064*x*h + val 167182*y
inductive LowCase : Family → ℕ → ℕ → Prop where
  | medium : LowCase .weak (265*unit) 0
  | front : LowCase .front (265*unit) 0
  | cheap : LowCase .base 364898893 0
inductive Linked (P : Phase) (z : Entry) : Prop where
  | proper (hf : z.family = .full)
      (hb : ∀ x ≥ z.G, Price z (P.properRate x) 0 265)
      (hq : ∀ x ≥ z.G, P.Projected z (fun _ => jetDegree x))
  | graph (hf : z.family = .full)
      (hb : ∀ x ≥ z.G, ∀ h ≥ z.H-z.G/2, Price z (1/graphCost x h) 0 265)
      (hq : P.LargePaid z)
  | dormant (hf : z.family = .full) (hb : P.Sleeping z) (hq : P.LargePaid z)
  | low {top ρ : ℕ} (hf : LowCase z.family top ρ)
      (hb : ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val top))
      (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x))
inductive Local (P : Phase) (D : Catalog) (z : Entry) : Prop where
  | free (ht : z.t = val 5310000) (hf : z.family = .base) (hq : P.Plain z)
  | small (hc : Small P z) (hq : P.Plain z)
  | axis (hc : Charged P z) (ha : D.Contains P z)
  | linked (hc : Charged P z) (hg : val 15000000 ≤ z.G) (hl : Linked P z)
end Iris71.Dual
end

/- IrisSheet -/
section
namespace Iris71.Dual
open Census
structure Sheet where
  N : ℚ
  n : ℚ
  H : ℚ
  samples : 0 ≤ N
  degree : 0 ≤ n
  height : 0 ≤ H
def Sheet.mass (C : Sheet) := C.H+B*C.n
def Sheet.q (C : Sheet) (E t : ℚ) := (t-val 250000)*C.mass/norm E
def Sheet.Span (C : Sheet) (P : Phase) (d : ℚ) :=
  reciprocal (P.L*d)*C.N*scale ≤ d*p*C.H
def Sheet.Cartesian (C : Sheet) (P : Phase) (E t : ℚ) :=
  C.Span P (val 101000000*((E+2)/(t-val 250000))) ∧
  ((E+2)/(t-val 250000) ≤ 600 → C.Span P ((E+2)/(t-val 250000)))
def Sheet.PlaneCharge (C : Sheet) (P : Phase) (d cap : ℚ) :=
  ∀ x ≥ 0, x*d ≤ reciprocal (P.L*d) → x*(8*cap) ≤ 1 → x*C.N*scale ≤ p*C.mass
variable {P : Phase} {C : Sheet} {E r d d' cap : ℚ} {z : Entry}
theorem Active.available (ha : Active z r) : 0 < z.t-val 250000 := ha.2.1.trans_le ha.2.2
theorem Sheet.height_mass (C : Sheet) : C.H ≤ C.mass :=
  le_add_of_nonneg_right (mul_nonneg B_pos.le C.degree)
theorem Sheet.mass_nn (C : Sheet) : 0 ≤ C.mass := C.height.trans C.height_mass
theorem Sheet.Span.mono (h : C.Span P d) (hle : d ≤ d') : C.Span P d' := by
  have hh := reciprocal_anti (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg P.L))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh C.samples)
    scale_pos.le)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle p_pos.le) C.height)
theorem Sheet.Span.charge (h : C.Span P d) (hd : 0 < d) : C.PlaneCharge P d cap := by
  intro x _ hx _
  unfold Span at h
  apply le_of_mul_le_mul_right _ hd
  linarith only [h,mul_le_mul_of_nonneg_right hx (mul_nonneg C.samples scale_pos.le),
    mul_le_mul_of_nonneg_left C.height_mass (mul_nonneg hd.le p_pos.le)]
theorem Sheet.cut_charge (h : C.N*scale ≤ 8*cap*p*C.mass) :
    C.PlaneCharge P d cap := by
  intro x hx _ hk
  linarith only [mul_le_mul_of_nonneg_left h hx,
    mul_le_mul_of_nonneg_right hk (mul_nonneg p_pos.le C.mass_nn)]
theorem Sheet.rate {y : ℚ} (hf : Frame P E) (ha : Active z r)
    (hy : y*C.N*scale ≤ P.base*r*p*C.mass) : y*C.N ≤ C.q E z.t := by
  apply (le_div_iff₀ (norm_pos hf.positive)).mpr
  apply le_of_mul_le_mul_right _ scale_pos
  have ht := mul_le_mul_of_nonneg_right ha.2.2 (mul_nonneg C.mass_nn scale_pos.le)
  have hb := mul_le_mul_of_nonneg_right hf.base (mul_nonneg ha.2.1.le C.mass_nn)
  linarith only [mul_le_mul_of_nonneg_right hy (norm_pos hf.positive).le,ht,hb]
theorem Sheet.line_charge (hf : Frame P E) (ha : Active z r)
    (hd : 0 < d) (h : C.Span P d) : P.line r d*C.N ≤ C.q E z.t := by
  apply rate hf ha
  unfold Phase.line
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hr := mul_nonneg (Nat.cast_nonneg P.base) ha.2.1.le
  linarith only [mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left C.height_mass
    (mul_nonneg hr (mul_nonneg hd.le p_pos.le))]
theorem Frame.cart_pos (hf : Frame P E) : 0 < val P.C := by
  apply lt_of_lt_of_le _ hf.cart
  exact mul_pos (val_pos (by decide)) (by linarith only [hf.positive])
theorem Sheet.Cartesian.bound (h : C.Cartesian P E z.t) (hf : Frame P E)
    (ha : Active z r) : P.cart r*C.N ≤ C.q E z.t := by
  unfold Phase.cart Phase.cartSize
  split
  · rename_i ht
    have h₀ := hf.cart
    rw [show val 101000000 = 101/100 by norm_num [val,unit,Certificate.rat]] at h₀
    have h₁ : 100*P.C ≤ 101*P.narrow := by unfold Phase.narrow;omega
    have h₂ := val_le.mpr h₁
    rw [val_scale,val_scale] at h₂
    norm_num at h₂
    have hv : E+2 ≤ val P.narrow := by linarith only [h₀,h₂]
    have hpos : 0 < val P.narrow := by linarith only [hv,hf.positive]
    have hc : (E+2)/(z.t-val 250000) ≤ 600 := by
      apply (div_le_iff₀ ha.available).mpr
      have hu := val_le.mpr ht.2
      have hl := ht.1.trans ha.2.2
      rw [show val 2000000000 = 20 by norm_num [val,unit,Certificate.rat]] at hu
      rw [show val 4000000 = 4/100 by norm_num [val,unit,Certificate.rat]] at hl
      linarith only [h₀,hu,hl]
    apply line_charge hf ha (div_pos hpos ha.2.1)
    exact Span.mono (h.2 hc) (div_le_div₀ hpos.le hv ha.2.1 ha.2.2)
  · apply line_charge hf ha (div_pos hf.cart_pos ha.2.1)
    apply Span.mono h.1
    rw [← mul_div_assoc]
    exact div_le_div₀ hf.cart_pos.le hf.cart ha.2.1 ha.2.2
theorem Phase.line_nn (P : Phase) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    0 ≤ P.line r d :=
  div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) (reciprocal_nn _)) hd
theorem Phase.direct_nn (P : Phase) (hr : 0 ≤ r) (hd : 0 ≤ d) (hc : 0 ≤ cap) :
    0 ≤ P.direct r d cap :=
  le_min (P.line_nn hr hd) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) (by positivity))
theorem Sheet.PlaneCharge.bound (h : C.PlaneCharge P d cap) (hf : Frame P E)
    (ha : Active z r) (hd : 0 < d) (hc : 0 < cap) :
    P.direct r d cap*C.N ≤ C.q E z.t := by
  have hr := ha.2.1
  have ht := P.direct_nn hr.le hd.le hc.le
  have h₀ := (min_le_left (P.line r d) (P.base*r/(8*cap)))
  have h₁ := (min_le_right (P.line r d) (P.base*r/(8*cap)))
  change P.direct r d cap ≤ _ at h₀ h₁
  apply rate hf ha
  rcases Nat.eq_zero_or_pos P.base with hz|hp
  · have hy : P.direct r d cap ≤ 0 := by simpa [hz] using h₁
    rw [le_antisymm hy ht,hz]
    simp
  have he := mul_pos (Nat.cast_pos (α := ℚ) |>.mpr hp) hr
  have hb := h (P.direct r d cap/(P.base*r)) (div_nonneg ht he.le)
    (by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ he).mpr
      linarith only [(le_div_iff₀ hd).mp h₀])
    (by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ he).mpr
      linarith only [(le_div_iff₀ (by positivity : (0:ℚ)<8*cap)).mp h₁])
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at hb
  linarith only [(div_le_iff₀ he).mp hb]
end Iris71.Dual
end

/- IrisAssign -/
section
namespace Iris71.Dual
open Census Finset
structure Curve where
  N : ℚ
  n : ℚ
  samples : 0 ≤ N
  degree : 0 ≤ n
def Curve.q (L : Curve) (E t : ℚ) := (t-9/20000)*gap*L.n/(norm E*E)
def Curve.Main (L : Curve) (t : ℚ) := L.N ≤ μ (t-9/20000)*p*L.n/scale
def main (u n n' H N : ℚ) := max 0 ((N-error u n n' H)/scale)
theorem Curve.after_loss {u n n' H N : ℚ} (h : Caps u n n' H)
    (hp : Census.Price n n' H N) :
    main u n n' H N ≤ μ u*p*n/scale := by
  apply max_le
  · exact div_nonneg (mul_nonneg (mul_nonneg (μ_pos _).le p_pos.le) h.degree.le) scale_pos.le
  · apply div_le_div_of_nonneg_right _ scale_pos.le
    exact sub_le_iff_le_add.mpr (hp.bound h)
variable {E r : ℚ} {P : Phase} {z : Entry} {C : Sheet} {L : Curve}
theorem Phase.eta_nn (P : Phase) (hr : 0 ≤ r) : 0 ≤ P.eta r := by
  unfold eta
  split
  · exact mul_nonneg (Nat.cast_nonneg _) hr
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hr (val_nn _))
  exact mul_nonneg (Nat.cast_nonneg _) hr
theorem Phase.cart_nn (P : Phase) (hr : 0 ≤ r) : 0 ≤ P.cart r :=
  P.line_nn hr (div_nonneg (val_nn _) hr)
theorem Curve.Main.bound (hm : L.Main z.t) (hf : Frame P E)
    (ha : Active z r) : P.eta r * L.N ≤ L.q E z.t :=
  (mul_le_mul_of_nonneg_left hm (P.eta_nn ha.2.1.le)).trans (hf.eta_bill ha L.degree)
structure Allocation {ι κ : Type*} (P : Phase) (E : ℚ) (z : Entry)
    (I : Finset ι) (J : Finset κ) (s : ι → Sheet) (l : κ → Curve) : Prop where
  cart : ∀ i ∈ I, val 820000 < z.t → (s i).Cartesian P E z.t
  curve : ∀ j ∈ J, val 820000 < z.t → (l j).Main z.t
  samples : val 820000 < z.t → z.N ≤ (∑ i ∈ I, (s i).N) + ∑ j ∈ J, (l j).N
  charge : val 820000 < z.t →
    (∑ i ∈ I, (s i).q E z.t) + (∑ j ∈ J, (l j).q E z.t) ≤ z.Q
variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {s : ι → Sheet} {l : κ → Curve}
theorem Allocation.paid_at (h : Allocation P E z I J s l) (hf : Frame P E)
    (ha : Active z r) {x : ℚ} (hx : ∀ i ∈ I, x*(s i).N ≤ (s i).q E z.t) :
    P.payout r x*z.N ≤ z.Q := by
  have hp : 0 ≤ P.payout r x :=
    le_min (P.eta_nn ha.2.1.le) (le_max_of_le_left (P.cart_nn ha.2.1.le))
  apply (mul_le_mul_of_nonneg_left (h.samples ha.1) hp).trans
  apply le_trans _ (h.charge ha.1)
  rw [mul_add,mul_sum,mul_sum]
  apply add_le_add <;> apply sum_le_sum
  · intro i hi
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (s i).samples).trans
    rw [max_mul_of_nonneg _ _ (s i).samples]
    exact max_le ((h.cart i hi ha.1).bound hf ha) (hx i hi)
  · intro i hi
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (l i).samples).trans
    exact (h.curve i hi ha.1).bound hf ha
theorem Allocation.paid (h : Allocation P E z I J s l) (hf : Frame P E)
    {f : ℚ → ℚ} (hx : ∀ i ∈ I, ∀ r, Active z r → f r*(s i).N ≤ (s i).q E z.t) :
    P.Paid z f := fun r ha => h.paid_at hf ha (fun i hi => hx i hi r ha)
theorem Allocation.plain (h : Allocation P E z I J s l) (hf : Frame P E) :
    P.Plain z := by
  apply h.paid hf
  intro i hi r ha
  apply le_trans _ ((h.cart i hi ha.1).bound hf ha)
  exact mul_le_mul_of_nonneg_right (P.cart_nn ha.2.1.le) (s i).samples
theorem Allocation.projected (h : Allocation P E z I J s l) (hf : Frame P E)
    (hh : 0 < z.H) {D : ℚ → ℚ} (hd : ∀ r, Active z r → 0 < D r)
    (hc : ∀ i ∈ I, ∀ r, Active z r → (s i).PlaneCharge P (val 101000000 * D r) z.H) :
    P.Projected z D := by
  intro cap hcap
  apply h.paid hf
  intro i hi r ha
  have hm : (s i).PlaneCharge P (val 101000000 * D r) cap := by
    intro x hx h₁ h₂
    apply hc i hi r ha x hx h₁
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap (by norm_num : (0:ℚ) ≤ 8)) hx).trans h₂
  exact hm.bound hf ha (mul_pos (val_pos (by decide)) (hd _ ha)) (hh.trans_le hcap)
end Iris71.Dual
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPhysicalSeed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Koala7000.IsolatedJet22J Iris71.Parameter
variable {Ω D : Type} [Field Ω] [Field D] [Algebra BaseField Ω] [Algebra Ω D]
theorem with_seed (E : Type) [Field E] [Algebra Ω E] [Algebra D E]
    [IsScalarTower Ω D E] {d : D} (ht : Transcendental Ω d) {P : Prop}
    (h : ∀ [Algebra BaseField E] [IsScalarTower BaseField Ω E]
      [Algebra RatZ D] [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
      [IsScalarTower RatZ D E], seed E = algebraMap D E d → P) : P := by
  let : Algebra BaseField D := ((algebraMap Ω D).comp (algebraMap BaseField Ω)).toAlgebra
  let : IsScalarTower BaseField Ω D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra BaseField E := ((algebraMap D E).comp (algebraMap BaseField D)).toAlgebra
  let : IsScalarTower BaseField Ω E := IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply Ω D E (algebraMap BaseField Ω x)).symm
  have hd : Transcendental BaseField d :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective ht
  let θ : RatZ →ₐ[BaseField] D := IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hd)
  let : Algebra RatZ D := θ.toAlgebra
  let : Algebra RatZ E := ((algebraMap D E).comp θ.toRingHom).toAlgebra
  let : IsScalarTower RatZ D E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower BaseField RatZ E := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap D E) (θ.commutes x).symm
  apply h
  change algebraMap D E (θ (algebraMap (Polynomial BaseField) RatZ Polynomial.X)) = _
  unfold θ
  rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact congrArg (algebraMap D E) (Polynomial.aeval_X d)
end Iris71.Physical
end
end

/- IrisGeoPrice -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
def U : System := varied Ω (MvPolynomial.X 0 : R)
def pick (s : Cap4) : Keep := ⟨decide (1 ≤ s.2.1),decide (1 ≤ s.2.2.1)⟩
theorem pick_ok (s : Cap4) : Admissible (pick s) s := by simp [Admissible,pick]; omega
theorem pick_coords (f : R →ₐ[Ω] E) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1) :
    ∀ i, jet f (pick s) i = 0 ∨ Finsupp.single i 1 ∈ Quartz71.Census.Slice s := by
  intro i
  unfold Chamber4 at hch
  fin_cases i
  · exact .inr (by simp [Quartz71.Census.Slice,Support4Cap3,hp])
  · by_cases hh : 1 ≤ s.2.1
    · exact .inr (by simp [Quartz71.Census.Slice,Support4Cap3];omega)
    · exact .inl (by simp [jet,pick,hh])
  · by_cases hh : 1 ≤ s.2.2.1
    · exact .inr (by simp [Quartz71.Census.Slice,Support4Cap3];omega)
    · exact .inl (by simp [jet,pick,hh])
theorem value_mem (f : R →ₐ[Ω] E) : f (MvPolynomial.X 0) ∈ U.map f.toLinearMap :=
  ⟨_,Submodule.subset_span (by simp),rfl⟩
theorem conjugate_mem (f : R →ₐ[Ω] E) (w : K) : conjugate f w ∈ T.map f.toLinearMap := by
  rw [T_varied]
  refine ⟨MvPolynomial.X 4 + MvPolynomial.C (label (σ w)),?_,?_⟩
  · apply Submodule.add_mem
    · exact Submodule.subset_span (by simp)
    · change algebraMap Ω R _ ∈ _
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (varied_good _).1
  · rw [AlgHom.toLinearMap_apply,map_add,conjugate]
    exact congrArg (_ + ·) (f.commutes _)
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.jet_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G w J Γ) (p : Packet G w t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178363 (131071 + h) s < 129*p7000)
    {W : System} (hW : Good W)
    (hw : ∀ m ∈ Quartz71.Census.Slice s, Physical.value (jet f (pick s)) m ∈ W.map f.toLinearMap)
    (hspan : ∀ q, aeval (R:=Generic 1) (jet f (pick s)) q ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    (10000 : ℚ)*Γ.card ≤ (Kcost1 178363 (131071 + h) s : ℚ)*mixed J [W] := by
  obtain ⟨r,B,V,F,a,hI,he⟩ := p.input hl hh
  rw [← he] at heps ⊢
  rw [hf.degree] at hn
  apply with_seed E (trans (label w))
  intro _ _ _ _ _ _ hs
  have h0 : Transcendental BaseField (f (MvPolynomial.X 0)) :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
  exact (hf.jet_data hd hz hs (pick s)).jet hI hΓ hs (by exact_mod_cast hn) h0
    (pick_ok s) hch hp heps (pick_coords f hch hp) hW hw hspan
theorem Fibre.rectangle_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (ht : Nonconstant J 4) (hz : On G w J Γ) (p : Packet G w t h)
    (hl : 980 ≤ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {b : ℕ} (hb : 1 ≤ b)
    (hspan : ∀ q, aeval (R:=Generic 1) (pair f w) q ∈
      space (Generic 1) (pair f w) (Rectangle 1000 b)) :
    (10000 : ℚ)*Γ.card ≤ 89000 * (1000*mixed J [U] + b*lineR J) := by
  obtain ⟨r,B,V,F,a,hI,_⟩ := p.input hl hh
  rw [hf.degree] at hn
  apply with_seed E (trans (label w))
  intro _ _ _ _ _ _ hs
  have h0 : Transcendental BaseField (f (MvPolynomial.X 0)) :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
  have h1 : Transcendental BaseField (conjugate f w) :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective (conjugate_trans hf.vanish ht w)
  exact (hf.rect_data hd hz hs).rectangle hI hΓ hs (by exact_mod_cast hn) hb h0 h1 rfl
    (varied_good _) (value_mem f) (box_good ..) (conjugate_mem f w) hspan
end Iris71.Geo
end
end

/- IrisPriceDual -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Dual
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Iris71.Geo (p7000)
variable {N D n h : ℕ} {x : ℚ}
theorem reciprocal_active (hx : 0 < reciprocal x) : x < 274860000 := by
  by_contra! hh
  have he : max 0 (1-x/274860000) = 0 := max_eq_left (by linarith)
  norm_num [reciprocal,he] at hx
theorem active_lam (hn : (n:ℚ) ≤ x) (hx : 0 < reciprocal x) :
    1000*n < 129*p7000 := by
  have hn' := hn.trans_lt (reciprocal_active hx)
  have hi : n < 274860000 := by exact_mod_cast hn'
  unfold p7000
  omega
theorem exact_ceiling (hn : N ≤ D) :
    ((40000*D*(D+N)+N*N-1)/(N*N))*(N*N) ≤ 40010*D*(D+N) := by
  have h₁ := Nat.div_mul_le_self (40000*D*(D+N)+N*N-1) (N*N)
  have h₂ := Nat.sub_le (40000*D*(D+N)+N*N) 1
  have h₃ := Nat.mul_le_mul hn (Nat.le_add_left N D)
  nlinarith only [h₁,h₂,h₃]
theorem reciprocal_scaled (hn : 0 < N) (hd : N ≤ D)
    (hx : (274860000:ℚ)*(1-(N:ℚ)/D) ≤ x) :
    reciprocal x * ((40000*D*(D+N)+N*N-1)/(N*N) : ℕ) ≤ 10000 := by
  let e := (N:ℚ)/D
  let m := (40000*D*(D+N)+N*N-1)/(N*N)
  have hd₀ : 0 < D := hn.trans_le hd
  have he : 0 < e := by unfold e;positivity
  have h₁ : reciprocal x ≤ e^2/(4001/1000*(1+e)) := by
    apply (reciprocal_anti hx).trans
    unfold reciprocal
    dsimp only
    apply (min_le_right _ _).trans
    rw [show 1-274860000*(1-(N:ℚ)/D)/274860000 = e from by unfold e;ring,max_eq_right he.le]
  apply (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg m)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have ha : (m:ℚ)*(N*N:ℚ) ≤ 40010*D*((D:ℚ)+N) := by exact_mod_cast exact_ceiling hd
  unfold e
  field_simp
  linarith only [ha]
theorem reciprocal_cost {T k : ℕ} {s : Cap4}
    (hn : (lamMode1 T k s:ℚ) ≤ x) (hx : 0 < reciprocal x) :
    reciprocal x * Kcost1 T k s ≤ 10000 := by
  let l := lamMode1 T k s
  let D := 129*p7000
  let N := D-1000*l
  have hm : 1000*l < D := active_lam hn hx
  have hd : N ≤ D := Nat.sub_le _ _
  have hN : 0 < N := Nat.sub_pos_of_lt hm
  have hq : (274860000:ℚ)*(1-(N:ℚ)/D) ≤ x := by
    apply le_trans _ hn
    change _ ≤ (l:ℚ)
    unfold N
    rw [Nat.cast_sub hm.le]
    norm_num [D,p7000]
    linarith only [Nat.cast_nonneg (α:=ℚ) l]
  unfold Kcost1
  dsimp only
  rw [Nat.cast_max,mul_max_of_nonneg _ _ hx.le]
  apply max_le
  · norm_num
    have hh : reciprocal x ≤ 10/89 := min_le_left _ _
    linarith only [hh]
  exact reciprocal_scaled hN hd hq
end Iris71.Dual
end
end

/- IrisSpecialLifts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D E F ι : Type} [Field k] [Field D] [Field E] [Field F]
variable [Algebra k D] [Algebra k E] [Algebra k F] [Algebra D E] [IsScalarTower k D E]
variable {x : D} {s y : E} {S V W A : Submodule k E} {B : Subalgebra k E}
def Stable (S : Submodule k E) (y : E) : Prop :=
  ∃ V : Submodule k E, V.FG ∧ (1:E) ∈ V ∧ Covered S V V y
theorem stable_lift [Module.Finite D E] [Module.Finite k F]
    (hx : Transcendental k x) (hf : Fractions k D x) (hs : algebraMap D E x ∈ B)
    (e : B →ₐ[k] F) (y : B) :
    ∃ z : B, e z = e y ∧ Stable (pencil k (algebraMap D E x)) z.val := by
  let s : B := ⟨_,hs⟩
  obtain ⟨m,Q,j,hj,hz,h⟩ := primitive_eq hx hf y.val (e s)
  obtain ⟨R,hR⟩ := inverse_poly (e s) (Q j)
  let z : B := ∑ i, if j.val ≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0
  refine ⟨aeval s R*z,?_,seg k y.val m,seg_fg ..,seg_one _ _ (Nat.zero_lt_of_lt j.isLt),?_⟩
  · have he : e z = tail Q (e s) (e y) j := tail_map e Q s y j
    rw [map_mul,he,← aeval_algHom_apply,hR,tail_eval _ _ j hz,inv_mul_cancel_left₀ hj]
  · have he : B.val z = tail Q (algebraMap D E x) y.val j := tail_map B.val Q s y j
    change Covered _ _ _ (B.val (aeval s R*z))
    rw [map_mul,he,← aeval_algHom_apply]
    exact (tail_covered h j).polynomial R
theorem Covered.mul (hc : Covered S V V y) (W : Submodule k E) : Covered S (V*W) (V*W) y := by
  obtain ⟨m,hm⟩ := hc
  have hh : span k {y}*V ≤ S^m*V := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_span_singleton_mul.mp hx
    exact hm _ hv
  have he := prod_mono hh (le_refl W)
  rw [mul_assoc,mul_assoc] at he
  exact ⟨m,fun _ hx => he (mul_mem_mul (mem_span_singleton_self _) hx)⟩
theorem stable_collection (Y₀ : ι → E) (h : ∀ i, Stable S (Y₀ i)) (I : Finset ι) :
    ∃ V : Submodule k E, V.FG ∧ (1:E) ∈ V ∧ ∀ i ∈ I, Covered S V V (Y₀ i) := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨span k {1},fg_span_singleton _,mem_span_singleton_self _,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨V,hv,hv',hV⟩ := ih
    obtain ⟨W,hw,hw',hW⟩ := h i
    refine ⟨V*W,hv.mul hw,by simpa using mul_mem_mul hv' hw',?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · rw [mul_comm V];exact hW.mul V
    exact (hV _ hl).mul W
theorem stable_basis [Module.Finite D E] [Module.Finite k F]
    (hx : Transcendental k x) (hf : Fractions k D x) (hs : algebraMap D E x ∈ B)
    (e : B →ₐ[k] F) (he : Function.Surjective e) (ha : (1:E) ∈ A)
    (φ : E →ₗ[k] F) (hφ : ∀ z : B, φ z.val = e z) :
    ∃ (V H : Submodule k E), V.FG ∧ (1:E) ∈ V ∧ H.FG ∧ H.map φ = ⊤ ∧
      H ≤ B.toSubmodule ⊓ room (pencil k (algebraMap D E x)) (A*V) V (pencil_unit _ _) := by
  let b := Module.finBasis k F
  have h (i) : ∃ z : B, e z = b i ∧ Stable (pencil k (algebraMap D E x)) z.val := by
    obtain ⟨y,hy⟩ := he (b i)
    obtain ⟨z,hz,hz'⟩ := stable_lift hx hf hs e y
    exact ⟨z,hz.trans hy,hz'⟩
  choose z hz hm using h
  let y := fun i => (z i).val
  obtain ⟨V,hv,hv',hV⟩ := stable_collection y hm Finset.univ
  refine ⟨V,span k (Set.range y),hv,hv',fg_span (Set.finite_range _),?_,?_⟩
  · have hh : φ ∘ y = b := funext fun i => (hφ (z i)).trans (hz i)
    rw [Submodule.map_span,← Set.range_comp,hh,b.span_eq]
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨(z i).property,?_⟩
    obtain ⟨m,h₁⟩ := hV i (Finset.mem_univ _)
    exact ⟨m,fun t ht => prod_mono le_rfl (le_inc ha V) (h₁ t ht)⟩
end Iris71.Height
end
end

/- IrisSpecialDefect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D E F : Type} [Field k] [Field D] [Field E] [Field F]
variable [Algebra k D] [Algebra k E] [Algebra k F] [Algebra D E] [IsScalarTower k D E]
variable {x : D} {s : E} {A U : Submodule k E} {B : Subalgebra k E}
variable {J : Submodule k F} {p d : ℕ}
theorem subalgebra_stable {s : E} (hs : s ∈ B) :
    pencil k s*B.toSubmodule ≤ B.toSubmodule := by
  rw [pencil_mul]
  apply sup_le le_rfl
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_span_singleton_mul.mp hx
  exact B.mul_mem hs hy
theorem residue (e : B →ₐ[k] F) (φ : E →ₗ[k] F)
    (hφ : ∀ z : B, φ z.val = e z) (hs : s ∈ B)
    (hu : U ≤ B.toSubmodule) (hi : ∀ y : B, y.val ∈ U → e y ∈ J)
    (hj : ∀ z ∈ J, e ⟨s,hs⟩*z ∈ J) (m : ℕ) :
    (pencil k s^m*U).map φ ≤ J := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    rintro _ ⟨y,hy,rfl⟩
    exact (hφ ⟨y,hu hy⟩).symm ▸ hi ⟨y,hu hy⟩ hy
  | succ m ih =>
    rw [pow_succ',mul_assoc,pencil_mul,Submodule.map_sup]
    apply sup_le ih
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_span_singleton_mul.mp hy
    let b : B := ⟨a,pow_inside (subalgebra_stable hs) hu m ha⟩
    have hh : e b ∈ J := by rw [← hφ];exact ih ⟨a,ha,rfl⟩
    change φ ((⟨s,hs⟩ * b : B).val) ∈ J
    rw [hφ,map_mul]
    exact hj _ hh
variable [Module.Finite D E] [Module.Finite k F]
theorem free_columns (hx : Transcendental k x) (ha : span D (A : Set E) = ⊤) :
    ∃ U : Submodule k E, U.FG ∧ U ≤ A ∧ finrank k U = finrank D E ∧
      Descent.Free k (algebraMap D E x) U (finrank D E) := by
  obtain ⟨b,hb,_,hi⟩ := exists_fun_fin_finrank_span_eq D (A : Set E)
  have hn : finrank D E = finrank D (span D (A : Set E)) := by rw [ha,finrank_top]
  let u := b ∘ Fin.cast hn
  have hu : LinearIndependent D u := hi.comp _ (Fin.cast_injective _)
  refine ⟨span k (Set.range u),fg_span (Set.finite_range _),?_,?_,?_⟩
  · exact span_le.mpr fun _ ⟨i,he⟩ => he ▸ hb _
  · rw [finrank_span_eq_card (hu.restrict_scalars' k),Fintype.card_fin]
  exact free_basis hx hu (fun i => subset_span (Set.mem_range_self _))
theorem graph_ne (hx : Transcendental k x) (hp : 0 < p) (a : k) :
    algebraMap D E x ^ p-algebraMap k E a ≠ 0 := by
  intro he
  have hh : Transcendental k (algebraMap D E x) :=
    (transcendental_algebraMap_iff (algebraMap D E).injective).mpr hx
  apply hh
  exact ⟨Polynomial.X^p-C a,X_pow_sub_C_ne_zero hp a,by simpa using he⟩
theorem Growth.defect (g : Growth A d) (hx : Transcendental k x) (hf : Fractions k D x)
    (gs : Growth (pencil k (algebraMap D E x)) (finrank D E))
    (hA : span D (A : Set E) = ⊤) (ha : A ≤ B.toSubmodule)
    (e : B →ₐ[k] F) (he : Function.Surjective e)
    (hs : algebraMap D E x ∈ B) (hp : 0 < p) (a : k)
    (h : e ⟨_,hs⟩ ^ p = algebraMap k F a)
    (hi : ∀ y : B, y.val ∈ A → e y ∈ J) (hj : ∀ z ∈ J, e ⟨_,hs⟩*z ∈ J) :
    finrank k F ≤ finrank k J+d := by
  let s := algebraMap D E x
  let S := pencil k s
  let f := s^p-algebraMap k E a
  obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (p:=B.toSubmodule) e.toLinearMap
  have he' (z : B) : φ z.val = e z := DFunLike.congr_fun hφ z
  obtain ⟨U,hu,hU,hn,hfree⟩ := free_columns hx hA
  obtain ⟨V,H,hv,hv',hh,hH,hM⟩ := stable_basis hx hf hs e he g.unit φ he'
  let M := B.toSubmodule ⊓ room S (A*V) V gs.unit
  have h₁ : S*M ≤ M := le_inf ((prod_mono le_rfl inf_le_left).trans (subalgebra_stable hs))
    ((prod_mono le_rfl inf_le_right).trans (room_stable gs.unit _ _))
  have h₂ : U ≤ M := by
    refine le_inf (hU.trans ha) ?_
    intro u h
    exact ⟨0,fun v hv => by rw [pow_zero,one_mul];exact mul_mem_mul (hU h) hv⟩
  have h₃ : span k {f}*M ≤ LinearMap.ker φ := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_span_singleton_mul.mp hz
    let b : B := ⟨y,hy.1⟩
    change φ (((⟨s,hs⟩^p-algebraMap k B a)*b : B).val) = 0
    rw [he',map_mul,map_sub,map_pow,e.commutes,h,sub_self,zero_mul]
  have ht : Transcendental k s :=
    (transcendental_algebraMap_iff (algebraMap D E).injective).mpr hx
  have h₄ := g.loss ht gs hp a rfl (graph_ne hx hp a) hu hn hfree hU h₁ h₂ h₃
    hh hM hH hv hv' (fun _ h => h.2)
  rw [← pencil_pred hp] at h₄
  exact h₄.trans (Nat.add_le_add_right (finrank_mono
    (residue e φ he' hs (hU.trans ha) (fun z hz => hi z (hU hz)) hj _)) _)
end Iris71.Height
end
end

/- IrisSpecialSeeds -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (aeval)
abbrev Kt := Generic 1
abbrev Kts := Param Kt (Fin 1)
abbrev Rt := MvPolynomial (Fin 4) Kt
abbrev Rts := MvPolynomial (Fin 3) Kts
abbrev vt : R →ₐ[Ω] Rt := generic slotsT Ω
def duo : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := finSumFinEquiv
def lastSlot : (Fin 3 ⊕ Fin 1) ≃ Fin 4 := finSumFinEquiv
abbrev sy : MvPolynomial (Fin 1) Kt →ₐ[Kt] Rt := aeval (seedPoly lastSlot Kt)
abbrev st : MvPolynomial (Fin 2) Ω →ₐ[Ω] R := aeval (seedPoly slots Ω)
abbrev sv : Rt →ₐ[Kt] Rts := generic lastSlot Kt
theorem square (x : MvPolynomial (Fin 2) Ω) :
    vt (st x) = sy (generic duo Ω x) := by
  have he : vt.comp st = (sy.restrictScalars Ω).comp (generic duo Ω) := by
    ext i : 1
    rw [AlgHom.comp_apply,AlgHom.comp_apply,MvPolynomial.aeval_X]
    change vt (seedPoly slots Ω i) = sy (generic duo Ω (MvPolynomial.X i))
    fin_cases i
    · change generic slotsT Ω (MvPolynomial.X (slotsT (.inl 3))) =
        sy (generic duo Ω (MvPolynomial.X (duo (.inl 0))))
      rw [generic_left,generic_left,MvPolynomial.aeval_X]
      rfl
    · change generic slotsT Ω (seedPoly slotsT Ω 0) = sy (generic duo Ω (seedPoly duo Ω 0))
      rw [generic_right,generic_right,sy.commutes]
  exact DFunLike.congr_fun he x
variable {C : Ideal R}
theorem after_t (ht : Nonconstant C 4) (hp : C.IsPrime) (h : seedIdeal C = ⊥) :
    independent lastSlot (C.map vt) := by
  apply bot_unique
  intro x hx
  change sy x ∈ C.map vt at hx
  obtain ⟨a,b,ha,hb⟩ := generic_cover duo x
  have ha' : st a ∈ C := by
    have hc := (generic_prime slotsT hp (independent_slotsT hp ht)).2
    rw [← hc,Ideal.mem_comap]
    change vt (st a) ∈ C.map vt
    rw [square,ha,map_mul]
    exact Ideal.mul_mem_right _ _ hx
  have he : a ∈ C.comap st := ha'
  rw [show C.comap st = ⊥ from independent_slots h,Ideal.mem_bot] at he
  rw [he,map_zero] at ha
  exact Ideal.mem_bot.mpr (eq_zero_of_ne_zero_of_mul_right_eq_zero hb.ne_zero ha.symm)
end Iris71.Geo.Cut
end
end

/- IrisSpecialCurve -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Descent
open Atlas71 (Cover cover_from_ratios)
open Iris71.Parameter
variable {E F : Type} [Field E] [Field F]
variable [Algebra Kt E] [Algebra Kts E] [IsScalarTower Kt Kts E]
variable [Algebra Kt F]
variable {P : Ideal Rt} {h : Rt →ₐ[Kt] E} {g : Rts →ₐ[Kts] E}
variable {f : Rt →ₐ[Kt] F} {A : Submodule Kt Rt} {J : Submodule Kt F} {d p : ℕ}
theorem full_cover (hc : ∀ x, g (sv x) = h x) (hg : Function.Surjective g) :
    Cover ((standard (Fin 4) Kt).map h.toLinearMap) := by
  apply cover_from_ratios
  intro x
  obtain ⟨q,hq⟩ := hg x
  obtain ⟨a,b,ha,hb⟩ := generic_cover lastSlot q
  have hn : h b ≠ 0 := by rw [← hc];exact (hb.map g).ne_zero
  have he : h b * x = h a := by rw [← hc,← hc];unfold sv;rw [ha,map_mul,hq,mul_comm]
  refine ⟨a.totalDegree+b.totalDegree,h b,hn,?_,?_⟩
  · rw [← Submodule.map_pow,standard_pow]
    exact ⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_left _ _),rfl⟩
  · rw [he,← Submodule.map_pow,standard_pow]
    exact ⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_right _ _),rfl⟩
theorem first_eq (hc : ∀ x, g (sv x) = h x) :
    h (MvPolynomial.X 3) = algebraMap Kts E (parameter (0:Kt)) := by
  have he := hc (seedPoly lastSlot Kt 0)
  unfold sv at he
  rw [generic_right,g.commutes] at he
  rw [parameter,map_zero,add_zero]
  exact he.symm
theorem first_pencil (hc : ∀ x, g (sv x) = h x) :
    (varied Kt (seedPoly lastSlot Kt 0)).map h.toLinearMap =
      Height.pencil Kt (algebraMap Kts E (parameter (0:Kt))) := by
  rw [← first_eq hc,varied,Submodule.map_span,Height.pencil,Submodule.one_eq_span,
    ← Submodule.span_union]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
  rfl
theorem fibre_cut (hP : ∀ x, x ∈ P ↔ h x = 0) (hd : dim P ≤ 1)
    (hc : ∀ x, g (sv x) = h x) (hg : Function.Surjective g)
    (hn : mixed P (directions Kt (seedPoly lastSlot Kt)) = finrank Kts E)
    [Module.Finite Kts E] [Module.Finite Kt F]
    (hA : Good A) (ha : mixed P [A] = d)
    (hs : span Kts (A.map h.toLinearMap : Set E) = ⊤)
    (hf : Function.Surjective f) (hu : P ≤ RingHom.ker f)
    (hp : 0 < p) (a : Kt) (he : f (MvPolynomial.X 3)^p = algebraMap Kt F a)
    (hi : ∀ x ∈ A, f x ∈ J) (hj : ∀ z ∈ J, f (MvPolynomial.X 3)*z ∈ J) :
    finrank Kt F ≤ finrank Kt J + d := by
  let : Infinite Kt := Infinite.of_injective _ (algebraMap Ω Kt).injective
  have hh := full_cover hc hg
  have gA := degree_growth hP hd hh hA ha
  rw [directions_single] at hn
  have gS := degree_growth hP hd hh (varied_good _) hn
  rw [first_pencil hc] at gS
  have hle : RingHom.ker h.rangeRestrict.toRingHom ≤ RingHom.ker f.toRingHom := by
    intro x hx
    exact hu ((hP x).mpr (congrArg Subtype.val (show h.rangeRestrict x = 0 from hx)))
  let e := AlgHom.liftOfSurjective h.rangeRestrict h.rangeRestrict_surjective f hle
  have ep := AlgHom.liftOfSurjective_surjective h.rangeRestrict h.rangeRestrict_surjective f hle hf
  have eq (x : Rt) : e (h.rangeRestrict x) = f x := AlgHom.liftOfSurjective_apply ..
  have hr : algebraMap Kts E (parameter (0:Kt)) ∈ h.range :=
    ⟨_,first_eq hc⟩
  have hy : e ⟨_,hr⟩ = f (MvPolynomial.X 3) := by
    rw [← eq];congr 1; exact Subtype.ext (first_eq hc).symm
  have ht : Fractions Kt Kts (parameter (0:Kt)) := by
    simpa only [src,Algebra.algebraMap_self_apply] using fractions (E:=Kts) (0:Kt)
  apply gA.defect (trans (0:Kt)) ht gS hs _ e ep hr hp a
  · rw [hy];exact he
  · rintro y ⟨x,hx,hxy⟩
    have hm : h.rangeRestrict x = y := Subtype.ext hxy
    rw [← hm,eq]
    exact hi x hx
  · rw [hy];exact hj
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
end Iris71.Geo.Cut
end
end

/- IrisSpecialSpan -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
variable {k E A ι : Type} [Field k] [Field E] [Algebra k E] [CommRing A]
variable {V : Submodule k E}
theorem full_image (g : MvPolynomial ι k →ₐ[k] E) (hg : Function.Surjective g)
    (f : A →+* E) (hv : ∀ x, f x ∈ V)
    (hx : ∀ i, ∃ a, f a = g (MvPolynomial.X i)) : V = ⊤ := by
  have hh (p : MvPolynomial ι k) (x : A) : g p * f x ∈ V := by
    induction p using MvPolynomial.induction_on generalizing x with
    | C c =>
      rw [show MvPolynomial.C c = algebraMap k _ c from rfl,g.commutes,← Algebra.smul_def]
      exact V.smul_mem _ (hv x)
    | add p q hp hq =>
      rw [map_add,add_mul]
      exact V.add_mem (hp x) (hq x)
    | mul_X p i hp =>
      obtain ⟨a,ha⟩ := hx i
      rw [map_mul,mul_assoc,← ha,← map_mul]
      exact hp _
  apply top_unique
  intro y _
  obtain ⟨p,rfl⟩ := hg y
  simpa only [map_one,mul_one] using hh p 1
variable {C : Ideal R} {W : System}
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
variable [Algebra Kt E] [Algebra Kts E] [IsScalarTower Kt Kts E] [Module.Finite Kts E]
variable {h : Rt →ₐ[Kt] E} {g : Rts →ₐ[Kts] E}
theorem span_after (hp : C.IsPrime) (ht : Nonconstant C 4)
    (hf : Fibre2 C f₀) (hW : span (Generic 2) (f₀ '' (W : Set R)) = ⊤)
    (hP : ∀ x, x ∈ C.map vt ↔ h x = 0)
    (hc : ∀ x, g (sv x) = h x) (hg : Function.Surjective g) :
    span Kts (((liftSystem Kt vt W).map h.toLinearMap) : Set E) = ⊤ := by
  let : Algebra Ω E := ((algebraMap Kt E).comp (algebraMap Ω Kt)).toAlgebra
  let : IsScalarTower Ω Kt E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower Ω Kts E := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply Ω Kt E,IsScalarTower.algebraMap_apply Ω Kt Kts,
      ← IsScalarTower.algebraMap_apply Kt Kts E]
  let f := (h.restrictScalars Ω).comp vt
  let bank := span Kts (((liftSystem Kt vt W).map h.toLinearMap) : Set E)
  have hv (x : R) : f₀ x = 0 ↔ f x = 0 := by
    have hh := (generic_prime slotsT hp (independent_slotsT hp ht)).2
    rw [← hf.vanish,← hh,Ideal.mem_comap]
    exact hP _
  have hs (i : Fin 2) (y : E) (hy : y ∈ bank) : f (seedPoly slots Ω i)*y ∈ bank := by
    fin_cases i
    · change h (generic slotsT Ω (MvPolynomial.X (slotsT (.inl 3))))*y ∈ bank
      rw [generic_left,first_eq hc,← Algebra.smul_def]
      exact bank.smul_mem _ hy
    · change h (generic slotsT Ω (seedPoly slotsT Ω 0))*y ∈ bank
      rw [generic_right,h.commutes,IsScalarTower.algebraMap_apply Kt Kts E,← Algebra.smul_def]
      exact bank.smul_mem _ hy
  have hw (x : R) (hx : x ∈ W) : f x ∈ bank :=
    subset_span (show f x ∈ (liftSystem Kt vt W).map h.toLinearMap from
      ⟨vt x,change_mem Kt vt hx,rfl⟩)
  apply full_image g hg f.toRingHom
  · intro x
    apply transfer hf.seed hv hs hw
    rw [hW];exact mem_top
  intro i
  refine ⟨MvPolynomial.X (slotsT (.inl (lastSlot (.inl i)))),?_⟩
  change h (generic slotsT Ω (MvPolynomial.X _)) = _
  rw [generic_left,← hc]
  unfold sv
  rw [generic_left]
end Iris71.Geo.Cut
end
end

/- IrisSpecialBlock -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Descent
variable {E F : Type} [Field E] [Field F] [Algebra Ω E] [Algebra Ω F]
variable [Algebra Kt E] [Algebra Kt F] [IsScalarTower Ω Kt E] [IsScalarTower Ω Kt F]
variable [Module.Finite Kt E] [Module.Finite Kt F]
variable {f : R →ₐ[Ω] E} {g : R →ₐ[Ω] F} {J : Ideal R} {p : ℕ}
theorem block_space (hf : Fibre J f) (hg : ∀ x, x ∈ J ↔ g x = 0)
    (hp : 0 < p) {a : Kt} (hs : g (MvPolynomial.X 3)^p = algebraMap Kt F a)
    (W : System) :
    ∃ V : Submodule Kt F, finrank Kt V ≤ p*finrank Kt ↥(span Kt (f '' (W : Set R))) ∧
      (∀ x ∈ W, g x ∈ V) ∧ (∀ z ∈ V, g (MvPolynomial.X 3)*z ∈ V) := by
  obtain ⟨b,hb,hb',_⟩ := exists_fun_fin_finrank_span_eq Kt (f '' (W : Set R))
  choose u hu hu' using hb
  let B := span Kt (Set.range (g ∘ u))
  let s := g (MvPolynomial.X 3)
  let V := seg Kt s p * B
  have hseg : Height.pencil Kt s * seg Kt s p ≤ seg Kt s p := by
    have h := graph_block hp s a
    rw [show s^p = _ from hs,sub_self,span_zero_singleton,sup_bot_eq] at h
    exact (shift _ _ _).trans h
  have hv (z : F) (hz : z ∈ V) : s*z ∈ V := by
    have hm : Height.pencil Kt s*V ≤ V := by
      unfold V
      rw [← mul_assoc]
      exact prod_mono hseg le_rfl
    exact hm (mul_mem_mul (pencil_mem Kt s) hz)
  refine ⟨V,?_,?_,hv⟩
  · apply (block_upper (U:=B) (FG.of_finite) s p).trans
    apply Nat.mul_le_mul_left
    simpa only [Fintype.card_fin] using! finrank_range_le_card (R:=Kt) (g ∘ u)
  intro x hx
  have hv' (i : Fin 1) (z : F) (hz : z ∈ V) : g (seedPoly slotsS Ω i)*z ∈ V := by
    rw [Subsingleton.elim i (0:Fin 1)]
    exact hv _ hz
  have hf' (i : Fin 1) : f (seedPoly slotsS Ω i) =
      algebraMap Kt E (coeffMap Ω (Fin 1) (MvPolynomial.X i)) := by
    rw [Subsingleton.elim i (0:Fin 1)]
    exact hf.seed
  apply transfer hf' (fun y => (hf.vanish y).symm.trans (hg y)) hv' (A:=Set.range u)
  · rintro _ ⟨i,rfl⟩
    have hh : g (u i) ∈ B := subset_span ⟨i,rfl⟩
    simpa using mul_mem_mul (seg_one Kt s hp) hh
  rw [← Set.range_comp,show f ∘ u = b from funext hu',hb']
  exact subset_span ⟨x,hx,rfl⟩
end Iris71.Geo.Cut
end
end

/- IrisVaried -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial («X»)
variable {k R E σ : Type} [Field k] [CommRing R] [Field E] [Algebra k R] [Algebra k E]
theorem varied_var (x : R) : x ∈ varied k x := subset_span (by simp)
theorem power_increase {A : Submodule k R} (h : (1:R) ∈ A) : Monotone (fun n : ℕ => A^n) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [pow_succ]
  simpa using mul_mem_mul hx h
theorem varied_mem (x : R) {m n : ℕ} (h : m ≤ n) : x^m ∈ (varied k x)^n :=
  power_increase (varied_good (K:=k) x).1 h ((varied k x).pow_mem_pow (varied_var x) m)
theorem varied_le (x : R) {M : Submodule k R} {n : ℕ} (h : ∀ i ≤ n, x^i ∈ M) :
    (varied k x)^n ≤ M := by
  induction n generalizing M with
  | zero =>
    rw [pow_zero,Submodule.one_le]
    simpa only [pow_zero] using h 0 le_rfl
  | succ n ih =>
    rw [pow_succ]
    apply mul_le.mpr
    intro a ha
    have he : varied k x ≤ M.comap (LinearMap.mulLeft k a) := by
      apply span_le.mpr
      rintro _ (rfl|hh)
      · change a*1 ∈ M
        rw [mul_one]
        exact ih (fun i hi => h _ (hi.trans (Nat.le_succ _))) ha
      · rw [Set.mem_singleton_iff] at hh
        rw [hh]
        change a ∈ M.comap (LinearMap.mulRight k x)
        refine ih ?_ ha
        intro i hi
        change x^i*x ∈ M
        rw [← pow_succ]
        exact h _ (Nat.succ_le_succ hi)
    exact fun _ hy => he hy
theorem varied_power_pad (x : R) {A : Submodule k R} (hA : Good A) (hx : x ∈ A)
    {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ((varied k x)^d)^m ≤ A^d * (varied k (x^d))^m := by
  rw [← pow_mul]
  apply varied_le
  intro i hi
  have hu : i/d ≤ m := Nat.div_le_of_le_mul hi
  have hv : i%d ≤ d := (Nat.mod_lt i hd).le
  have hs := power_increase hA.1 hv (A.pow_mem_pow hx (i%d))
  have hm := varied_mem (k:=k) (x^d) hu
  have hh := mul_mem_mul hs hm
  rw [← pow_mul,← pow_add,Nat.mod_add_div] at hh
  exact hh
variable [Finite σ] [Infinite k] {J : Ideal (MvPolynomial σ k)}
variable {U V : Submodule k (MvPolynomial σ k)} {f : MvPolynomial σ k →ₐ[k] E}
theorem degree_pad (hu : Good U) (hv : Good V) (hd : dim J ≤ 1)
    (hf : ∀ x, x ∈ J ↔ f x = 0) {r : ℕ}
    (h : ∀ m, Realize f f (U^m) ((standard σ k)^r * V^m)) :
    mixed J [U] ≤ mixed J [V] := by
  obtain ⟨a,ha⟩ := diff_at hu hd
  obtain ⟨b,hb⟩ := diff_at hv hd
  let A := standard σ k
  have hA := standard_good σ k
  have hle (m : ℕ) :
      col J (A^(a+b) * U^m) ≤ col J (A^(a+b+r) * V^m) := by
    have ht : Realize f f A A := fun x hx => ⟨x,hx,rfl⟩
    rw [pow_add A (a+b) r,mul_assoc]
    exact ((ht.pow _).mul (h m)).col_le hf hf ((hA.pow _).mul (hu.pow _))
      ((hA.pow _).mul ((hA.pow _).mul (hv.pow _))) (direct_self _)
  have hh := slope_mono (ha (a+b) (by omega)) (hb (a+b+r) (by omega)) hle
  unfold mixed
  exact_mod_cast hh
theorem power_degree (hd : dim J ≤ 1) (hf : ∀ x, x ∈ J ↔ f x = 0)
    {i j : σ} {d : ℕ} (hp : 0 < d) (he : f («X» i)^d = f («X» j)) :
    (d:ℚ)*mixed J [varied k («X» i)] ≤ mixed J [varied k («X» j)] := by
  rw [← mixed_pow (l:=[]) (by simp [ProperList]) hd (varied_good _) d]
  apply degree_pad ((varied_good _).pow _) (varied_good _) hd hf (r:=d)
  intro m x hx
  have ha := standard_good σ k
  have hi : «X» i ∈ standard σ k := by simp [standard,MvPolynomial.mem_restrictTotalDegree]
  have hh := varied_power_pad («X» i) ha hi hp m hx
  have hs := Submodule.mem_map_of_mem (f:=f.toLinearMap) hh
  rw [Submodule.map_mul,Submodule.map_pow (M:=varied k ((«X» i)^d))] at hs
  have hm : (varied k ((«X» i)^d)).map f.toLinearMap = (varied k («X» j)).map f.toLinearMap := by
    simp [varied,Submodule.map_span,he]
  rw [hm,← Submodule.map_pow,← Submodule.map_mul] at hs
  exact hs
end Iris71.Height
end
end

/- IrisSpecialGraph -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Cut
variable {C J : Ideal R} {W : System} {p : ℕ}
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
theorem Fibre.power_varies (hf : Fibre J f) (hs : Nonconstant J 3)
    (hp : 0 < p) (he : f (MvPolynomial.X 3)^p = f (MvPolynomial.X 4)) : Nonconstant J 4 := by
  intro c hc
  rw [hf.vanish,map_sub,sub_eq_zero,← he] at hc
  apply (coordinate_trans hf.vanish hs).pow hp
  rw [hc,show MvPolynomial.C c = algebraMap Ω R c from rfl,f.commutes]
  exact isAlgebraic_algebraMap c
theorem Fibre2.graph_bound (hf₀ : Fibre2 C f₀) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hW : Good W) (hz : span (Generic 2) (f₀ '' (W : Set R)) = ⊤)
    [Module.Finite (Generic 1) E] (hf : Fibre J f) (hJ : J.IsPrime) (hdJ : dim J = 1)
    (hs : Nonconstant J 3) (hl : C ≤ J)
    (hp : 0 < p) (he : f (MvPolynomial.X 3)^p = f (MvPolynomial.X 4)) :
    (p:ℚ)*finrank (Generic 1) E ≤
    (p:ℚ)*finrank (Generic 1) ↥(span (Generic 1) (f '' (W : Set R))) + mixed C [T,W] := by
  let : Infinite Kt := Infinite.of_injective _ (algebraMap Ω Kt).injective
  have ht := hf.power_varies hs hp he
  have ht' : Nonconstant C 4 := fun c hc => ht c (hl hc)
  have hh : (p:ℚ)*finrank (Generic 1) E ≤ lineR J := by
    rw [← hf.degree,lineR,lineN,S_varied,T_varied]
    exact power_degree hdJ.le hf.vanish hp he
  let P := C.map vt
  let A := liftSystem Kt vt W
  have hA : Good A := hW.change_system Kt vt
  have hP : P.IsPrime := (generic_prime slotsT hC (independent_slotsT hC ht')).1
  have hdP : dim P = 1 := by
    have ht := generic_dimension slotsT hC (independent_slotsT hC ht')
    simpa only [hd,Fintype.card_fin,show (2:ℕ) = 1+1 by rfl,Nat.add_right_inj] using ht.symm
  have hdA : mixed C [T,W] = mixed P [A] :=
    mixed_slotsT hC ht' (by simpa [ProperList] using hW) (by simp [hd])
  let d := (symbol P [A]).toNat
  have ha : mixed P [A] = d := by
    have hb := symbol_lower (I:=P) (l:=[A]) (by simpa [ProperList] using hA) hdP.le
    unfold mixed d
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hb]
  apply via_fibre slotsT hJ (independent_slotsT hJ ht) (by simpa using hdJ)
  intro F _ _ _ _ _ φ ψ hφ hψ surj degJ
  rw [directions_slotsT] at degJ
  rw [lineR,degJ] at hh
  have hv : ψ (MvPolynomial.X 3)^p = algebraMap Kt F (coeffMap Ω (Fin 1) (MvPolynomial.X 0)) := by
    have eq : φ (MvPolynomial.X 3)^p = φ (MvPolynomial.X 4) := by
      rw [← map_pow,← sub_eq_zero,← map_sub,← hφ,hf.vanish,map_sub,map_pow,he,sub_self]
    change φ (MvPolynomial.X (slotsT (.inl 3)))^p = φ (seedPoly slotsT Ω 0) at eq
    rw [← hψ,← hψ,generic_left,generic_right,ψ.commutes] at eq
    exact eq
  obtain ⟨V,hr,hw,hv'⟩ := block_space hf hφ hp (a:=coeffMap Ω (Fin 1) (MvPolynomial.X 0))
    (by rw [← hψ];change ψ (generic slotsT Ω (MvPolynomial.X (slotsT (.inl 3))))^p = _;
        rw [generic_left];exact hv) W
  have hi' : ∀ x ∈ A, ψ x ∈ V := by
    suffices h : A ≤ V.comap ψ.toLinearMap from fun _ hx => h hx
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change ψ (generic slotsT Ω x) ∈ V
    rw [hψ]
    exact hw _ hx
  have hj : ∀ z ∈ V, ψ (MvPolynomial.X 3)*z ∈ V := by
    intro z hz'
    have h := hv' z hz'
    change φ (MvPolynomial.X (slotsT (.inl 3)))*z ∈ V at h
    rw [← hψ,generic_left] at h
    exact h
  have hu : P ≤ RingHom.ker ψ := by
    rw [← generic_kernel slotsT hφ hψ]
    exact Ideal.map_mono hl
  apply via_fibre lastSlot hP (after_t ht' hC hi) (by simpa using hdP)
  intro E' _ _ _ _ _ h g hh' hg surj' degP
  have hw' := span_after hC ht' hf₀ hz hh' hg surj'
  have hc := fibre_cut hh' hdP.le hg surj' degP hA ha hw' surj hu hp _ hv hi' hj
  rw [hdA,ha]
  exact hh.trans (by exact_mod_cast hc.trans (Nat.add_le_add_right hr d))
end Iris71.Geo
end
end

/- IrisGeoWeight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71 Atlas71.Multi Koala73.Geometry
variable {J : Ideal R} {d w q : ℕ}
def frame (d w : ℕ) : System := boxSpace slots Ω d w ![0,0]
theorem frame_good (d w : ℕ) : Good (frame d w) := box_good ..
theorem frame_mem {a b c : ℕ} (hd : a+b+c ≤ d) (hw : b+2*c ≤ w) :
    (MvPolynomial.X 0 : R)^a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c ∈ frame d w := by
  rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial]
  apply (MvPolynomial.monomial_mem_restrictSupport _).mpr
  left
  let e := Finsupp.single (0 : Fin 5) a + Finsupp.single 1 b + Finsupp.single 2 c
  change e 0+e 1+e 2 ≤ d ∧ e 1+2*e 2 ≤ w ∧ ∀ i, e (seedSlot slots i) ≤ ![0,0] i
  refine ⟨by simpa [e] using hd,by simpa [e] using hw,?_⟩
  intro i
  fin_cases i
  · change e 3 ≤ 0
    simp [e]
  · change e 4 ≤ 0
    simp [e]
theorem frame_power {n m : ℕ} (hd : n*d ≤ m*88024) (hw : n*w ≤ m*28896) :
    frame d w ^ n ≤ «Y» ^ m := by
  change _ ≤ (boxSpace slots Ω 88024 (2*14448) ![0,0])^m
  rw [box_power_eq slots (by decide)]
  intro x hx
  exact box_incl slots hd hw (by intro i;fin_cases i <;> simp) (box_pow slots hx)
theorem frame_degree_mul (h : dim J ≤ 1) {n m : ℕ}
    (hd : n*d ≤ m*88024) (hw : n*w ≤ m*28896) :
    n*mixed J [frame d w] ≤ m*mixed J [«Y»] := by
  have hl : ProperList ([] : List System) := by simp [ProperList]
  have hy : Good «Y» := box_good ..
  have hh := mixed_mono hl h ((frame_good d w).pow n) (hy.pow m) (frame_power hd hw)
  rw [mixed_pow hl h (frame_good d w),mixed_pow hl h hy] at hh
  exact hh
theorem frame_degree (h : dim J ≤ 1) (hd : d ≤ q) (hw : 88024*w ≤ 28896*q) :
    mixed J [frame d w] ≤ q * lineH J := by
  have hh := frame_degree_mul (d:=d) (w:=w) (n:=88024) (m:=q) h (by omega) (by omega)
  unfold lineH
  norm_num at hh
  linarith
end Iris71.Geo
end
end

/- IrisSpecialFill -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable {C J : Ideal R} {d w r p : ℕ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
def lifted (f : R →ₐ[Ω] E) (d w : ℕ) := liftSystem (Generic 1) f (frame d w)
theorem frame_order {d' w' : ℕ} (hd : d ≤ d') (hw : w ≤ w') : frame d w ≤ frame d' w' :=
  box_incl slots hd hw (fun _ => le_rfl)
theorem lifted_order {d' w' : ℕ} (hd : d ≤ d') (hw : w ≤ w') :
    lifted f d w ≤ lifted f d' w' :=
  span_mono (Set.image_mono (show (frame d w : Set R) ⊆ frame d' w' from frame_order hd hw))
theorem lifted_mul (f : R →ₐ[Ω] E) (d w : ℕ) :
    lifted f d w * lifted f 1 2 ≤ lifted f (d+1) (w+2) := by
  unfold lifted
  rw [← change_mul]
  have hh : frame d w * frame 1 2 ≤ frame (d+1) (w+2) := by
    apply mul_le.mpr
    intro a ha b hb
    apply box_incl slots le_rfl le_rfl _ (box_mul slots ha hb)
    intro i;fin_cases i <;> decide
  exact span_mono (Set.image_mono (show (_ : Set R) ⊆ _ from hh))
theorem lifted_unit (f : R →ₐ[Ω] E) (d w : ℕ) : (1:E) ∈ lifted f d w :=
  (Good.change_system (Generic 1) f (frame_good d w)).1
theorem lifted_var (f : R →ₐ[Ω] E) (i : Fin 3) :
    f (MvPolynomial.X (slots (.inl i))) ∈ lifted f 1 2 := by
  apply change_mem
  fin_cases i
  · simpa only [pow_one,pow_zero,mul_one] using!
      (frame_mem (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
  · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
      (frame_mem (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) (by decide) (by decide))
  · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
      (frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide))
theorem Fibre.stable (hf : Fibre J f) (he : f (MvPolynomial.X 3)^p = f (MvPolynomial.X 4))
    (h : lifted f (d+1) (w+2) ≤ lifted f d w) :
    lifted f d w = ⊤ := by
  let v := ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)]
  let g := MvPolynomial.aeval (R:=Generic 1) v
  have hh (q : MvPolynomial (Fin 4) (Generic 1)) : g q ∈ lifted f d w := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [show MvPolynomial.C c = algebraMap (Generic 1) _ c from rfl,g.commutes,
        Algebra.algebraMap_eq_smul_one]
      exact smul_mem _ _ (lifted_unit f d w)
    | add q u hq hu =>
      rw [map_add];exact add_mem hq hu
    | mul_X q i hq =>
      rw [map_mul,show g (MvPolynomial.X i) = v i from MvPolynomial.aeval_X v i]
      fin_cases i
      · exact h (lifted_mul f d w (mul_mem_mul hq (lifted_var f 0)))
      · exact h (lifted_mul f d w (mul_mem_mul hq (lifted_var f 1)))
      · exact h (lifted_mul f d w (mul_mem_mul hq (lifted_var f 2)))
      · change g q * f (MvPolynomial.X 4) ∈ _
        rw [← he,hf.seed,← map_pow,mul_comm,← Algebra.smul_def]
        exact smul_mem _ _ hq
  apply top_unique
  intro x _
  obtain ⟨q,rfl⟩ := hf.full x
  exact hh q
variable [Module.Finite (Generic 1) E]
theorem Fibre.fill (hf : Fibre J f) (he : f (MvPolynomial.X 3)^p = f (MvPolynomial.X 4))
    (h : finrank (Generic 1) E ≤ finrank (Generic 1) (lifted f d w) + r) :
    lifted f (d+r) (w+2*r) = ⊤ := by
  induction r generalizing d w with
  | zero =>
    rw [Nat.add_zero] at h
    rw [Nat.add_zero,Nat.mul_zero,Nat.add_zero]
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top]
    exact le_antisymm (Submodule.finrank_le _) h
  | succ r ih =>
    rcases (lifted_order (f:=f) (d:=d) (w:=w) (d':=d+1) (w':=w+2) (by omega) (by omega)).lt_or_eq with
      ht|ht
    · have hr := Submodule.finrank_lt_finrank_of_lt ht
      rw [show d+r.succ = (d+1)+r by omega,show w+2*r.succ = (w+2)+2*r by omega]
      exact ih (by omega)
    apply top_unique
    exact (hf.stable he ht.ge).ge.trans (lifted_order (by omega) (by omega))
end Iris71.Geo
end
end

/- IrisGeoJet -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
theorem frame_value (f : R →ₐ[Ω] E) (s : Cap4) (m : Fin 3 →₀ ℕ)
    (hm : m ∈ Quartz71.Census.Slice s) :
    Physical.value (jet f (pick s)) m ∈ (frame s.1 s.2.2.2).map f.toLinearMap := by
  obtain ⟨h₂,h₁,hi,hd⟩ := hm
  refine ⟨_,frame_mem hd hi,?_⟩
  rw [AlgHom.toLinearMap_apply,map_mul,map_mul,map_pow,map_pow,map_pow,Physical.value]
  have hv : jet f (pick s) 1 ^ m 1 = f (MvPolynomial.X 1) ^ m 1 := by
    by_cases hh : 1 ≤ s.2.1
    · simp [jet,pick,hh]
    · rw [show m 1 = 0 from by omega,pow_zero,pow_zero]
  have hw : jet f (pick s) 2 ^ m 2 = f (MvPolynomial.X 2) ^ m 2 := by
    by_cases hh : 1 ≤ s.2.2.1
    · simp [jet,pick,hh]
    · rw [show m 2 = 0 from by omega,pow_zero,pow_zero]
  rw [hv,hw]
  rfl
theorem value_le (hd : dim J ≤ 1) : mixed J [U] ≤ lineH J := by
  have hl : U ≤ frame 1 0 := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|h)
    · exact (frame_good ..).1
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      change MvPolynomial.X 0 ∈ frame 1 0
      simpa only [pow_one,pow_zero,mul_one] using
        (frame_mem (d:=1) (w:=0) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
  have hh := mixed_mono (l:=[]) (by simp [ProperList]) hd (varied_good _) (frame_good ..) hl
  exact hh.trans (by simpa using frame_degree (d:=1) (w:=0) (q:=1) hd (by decide) (by decide))
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.direct (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G w J Γ) (p : Packet G w t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178363 (131071 + h) s < 129*p7000) {q : ℕ}
    (hD : s.1 ≤ q) (hW : 88024*s.2.2.2 ≤ 28896*q)
    (hspan : ∀ p, aeval (R:=Generic 1) (jet f (pick s)) p ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    (10000 : ℚ)*Γ.card ≤ (Kcost1 178363 (131071 + h) s : ℚ)*(q*lineH J) :=
  (hf.jet_price hd hu hz p hl hh hΓ hn hch hp heps (frame_good ..) (frame_value f s) hspan).trans
    (mul_le_mul_of_nonneg_left (frame_degree hd hD hW) (Nat.cast_nonneg _))
end Iris71.Geo
end
end

/- IrisSpecialSlice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical
open Koala7014.Bezout4Cap (Cap4 Chamber4)
def caps (d w : ℕ) : Cap4 := (d,w,w/2,w)
variable {d w : ℕ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
theorem caps_chamber (h : w ≤ d) : Chamber4 (caps d w) := by
  simp only [Chamber4,caps]
  omega
theorem junior (m : Fin 5 →₀ ℕ) (hm : m ∈ box slots d w ![0,0]) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) := by
  have h₃ : m 3 = 0 := Nat.eq_zero_of_le_zero (hm.2.2 0)
  have h₄ : m 4 = 0 := Nat.eq_zero_of_le_zero (hm.2.2 1)
  ext i
  fin_cases i <;> simp [h₃,h₄]
theorem cap_monomial (f : R →ₐ[Ω] E) (m : Fin 5 →₀ ℕ) (hm : m ∈ box slots d w ![0,0]) :
    f (MvPolynomial.monomial m 1) ∈
      value (jet f (pick (caps d w))) '' Quartz71.Census.Slice (caps d w) := by
  let a := m 0
  let b := m 1
  let c := m 2
  let u : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
  have hd : a+b+c ≤ d := hm.1
  have hw : b+2*c ≤ w := hm.2.1
  have he : MvPolynomial.monomial m (1:Ω) =
      (MvPolynomial.X 0:R)^a * MvPolynomial.X 1^b * MvPolynomial.X 2^c := by
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial,one_mul,one_mul]
    exact congrArg (fun m => MvPolynomial.monomial m (1:Ω)) (junior m hm)
  refine ⟨u,?_,?_⟩
  · change u 2 ≤ w/2 ∧ u 1+u 2 ≤ w ∧ u 1+2*u 2 ≤ w ∧ u 0+u 1+u 2 ≤ d
    simp [u]
    omega
  rw [he,map_mul,map_mul,map_pow,map_pow,map_pow,value]
  have hv : jet f (pick (caps d w)) 1 ^ b = f (MvPolynomial.X 1) ^ b := by
    by_cases hh : 1 ≤ w
    · simp [jet,pick,caps,hh]
    · rw [show b = 0 from by omega,pow_zero,pow_zero]
  have hw' : jet f (pick (caps d w)) 2 ^ c = f (MvPolynomial.X 2) ^ c := by
    by_cases hh : 1 ≤ w/2
    · simp [jet,pick,caps,hh]
    · rw [show c = 0 from by omega,pow_zero,pow_zero]
  rw [show u 0 = a by simp [u],show u 1 = b by simp [u],show u 2 = c by simp [u],hv,hw']
  rfl
theorem lifted_le (f : R →ₐ[Ω] E) (d w : ℕ) :
    lifted f d w ≤ space (Generic 1) (jet f (pick (caps d w))) (Quartz71.Census.Slice (caps d w)) := by
  rw [lifted,frame,boxSpace,MvPolynomial.restrictSupport_eq_span,change_span]
  apply span_mono
  rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
  exact cap_monomial f _ hm
end Iris71.Geo
end
end

/- IrisSpecialMixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable {C J : Ideal R} {d w r p : ℕ} {D : ℚ} {l : List System}
theorem mixed_frame (hl : ProperList l) (hd : dim J ≤ l.length+1)
    (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D) :
    mixed J (frame d w :: l) ≤ D * (mixed J («Y» :: l) / 88024) := by
  have hy : Good «Y» := box_good ..
  have hn := mixed_nonneg (hl.cons hy) hd
  have hh (n m : ℕ) (h₁ : n*d ≤ m*88024) (h₂ : n*w ≤ m*28896) :
      n*mixed J (frame d w :: l) ≤ m*mixed J («Y» :: l) := by
    have ht := mixed_mono hl hd ((frame_good d w).pow n) (hy.pow m) (frame_power h₁ h₂)
    rw [mixed_pow hl hd (frame_good d w),mixed_pow hl hd hy] at ht
    exact ht
  rcases le_total (88024*w) (28896*d) with h|h
  · have he := hh 88024 d (by omega) (by omega)
    norm_num at he
    linarith only [he,mul_le_mul_of_nonneg_right hD hn]
  · have he := hh 28896 w (by omega) (by omega)
    norm_num at he
    linarith only [he,mul_le_mul_of_nonneg_right hw hn]
theorem mixed_frame_line (hd : dim J ≤ 1)
    (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D) :
    mixed J [frame d w] ≤ D*lineH J :=
  mixed_frame (l:=[]) (by simp [ProperList]) hd hD hw
theorem mixed_frame_surface (hd : dim C ≤ 2)
    (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D) :
    mixed C [T,frame d w] ≤ D*surfaceJ C := by
  have hl : ProperList [T] := by simpa [ProperList] using (show Good T from box_good ..)
  rw [← mixed_perm (hl.cons (frame_good d w)) hd (List.Perm.swap _ _ _)]
  exact mixed_frame hl hd hD hw
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E] {f : R →ₐ[Ω] E}
theorem Fibre2.padded (hf₀ : Fibre2 C f₀) {δ : ℚ} (hδ : δ = 101/100 ∨ (δ = 1 ∧ D ≤ 600)) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hz : span (Generic 2) (f₀ '' (frame d w : Set R)) = ⊤)
    (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D) (hH : surfaceJ C ≤ 3490000)
    (hf : Fibre J f) (hJ : J.IsPrime) (hdJ : dim J = 1)
    (hs : Nonconstant J 3) (hl : C ≤ J)
    (he : f (MvPolynomial.X 3)^p7000 = f (MvPolynomial.X 4)) :
    ∃ d' w' : ℕ, d ≤ d' ∧ (d':ℚ) ≤ δ*D ∧ 88024*(w':ℚ) ≤ 28896*(δ*D) ∧
      lifted f d' w' = ⊤ := by
  have h := hf₀.graph_bound hC hd hi (frame_good ..) hz hf hJ hdJ hs hl (by decide) he
  let n := finrank (Generic 1) E
  let m := finrank (Generic 1) (lifted f d w)
  let r := n-m
  have hm : m ≤ n := Submodule.finrank_le _
  have h₀ := (Nat.cast_nonneg d).trans hD
  have hr : 2130706433*(r:ℚ) ≤ D*3490000 := by
    have h₁ := (mixed_frame_surface hd.le hD hw).trans (mul_le_mul_of_nonneg_left hH h₀)
    change (↑p7000:ℚ)*n ≤ ↑p7000*m + mixed C [T,frame d w] at h
    norm_num [p7000] at h
    rw [show r = n-m from rfl,Nat.cast_sub hm]
    linarith only [h,h₁]
  rcases hδ with rfl | ⟨rfl,hd₀⟩
  · refine ⟨d+r,w+2*r,Nat.le_add_right _ _,?_,?_,hf.fill he (by change n ≤ m+(n-m); omega)⟩
    · push_cast
      linarith only [hr,hD,h₀]
    · push_cast
      linarith only [hr,hw,h₀]
  · have hz₀ : (r:ℚ) < 1 := by linarith only [hr,hd₀]
    have hz₁ : r < 1 := by exact_mod_cast hz₀
    refine ⟨d,w,le_rfl,by simpa using hD,by simpa using hw,?_⟩
    have hn : n ≤ m+0 := by unfold r at hz₁;omega
    simpa using hf.fill he hn
end Iris71.Geo
end
end

/- IrisPriceJet -/
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
structure Tuning (P : Phase) (h : ℕ) : Prop where
  low : 980 ≤ h
  high : h ≤ 5433
  value : 9920+h ≤ P.L₀
  jet : 88024*(9920+h)+122920*28896 ≤ 88024*P.L
  doubled : 2*(131071+h) ≤ P.L₂
variable {P : Phase} {h : ℕ} {d w : ℕ} {D x : ℚ}
theorem tuning_first (hl : 980 ≤ h) (hh : h ≤ 1514) : Tuning Dual.first h := by
  constructor <;> (try simp only [Dual.first]) <;> omega
theorem tuning_second (hl : 1515 ≤ h) (hh : h ≤ 5433) : Tuning Dual.second h := by
  constructor <;> (try simp only [Dual.second]) <;> omega
theorem Tuning.jet_lam (ht : Tuning P h) {s : Cap4} (hs : s.2.1 ≤ s.1)
    (hd : (s.1:ℚ) ≤ D) (hw : 88024*(s.2.1:ℚ) ≤ 28896*D) :
    (lamMode1 178363 (131071+h) s : ℚ) ≤ max 18720360 (P.L*D) := by
  apply (Koala7014.IsolatedJet22J.lam_scale hs ht.low ht.high).trans
  apply max_le_max le_rfl
  have hn := (Nat.cast_nonneg _).trans hd
  have hk : 88024*(9920+(h:ℚ))+122920*28896 ≤ 88024*P.L := by exact_mod_cast ht.jet
  linarith only [mul_le_mul_of_nonneg_right hk hn,
    mul_le_mul_of_nonneg_left hd (show (0:ℚ) ≤ 9920+h by positivity),hw]
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {f : R →ₐ[Ω] E} {b : K} {G : Decoders} {Γ t : Finset K}
theorem Fibre.weighted (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (p : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (hx : (lamMode1 178363 (131071+h) s:ℚ) ≤ max 18720360 x) {W : System} (hW : Good W)
    (hw : ∀ m ∈ Quartz71.Census.Slice s, Physical.value (jet f (pick s)) m ∈ W.map f.toLinearMap)
    (hspan : ∀ q, MvPolynomial.aeval (R:=Generic 1) (jet f (pick s)) q ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    reciprocal x * Γ.card ≤ mixed J [W] := by
  have h₀ := mixed_nonneg (I:=J) (l:=[W]) (by simpa [ProperList] using hW) hd
  rcases (reciprocal_nn x).eq_or_lt with he|he
  · rw [← he,zero_mul];exact h₀
  rcases le_max_iff.mp hx with hx|hx
  · have hl : lamMode1 178363 (131071+h) s ≤ 18720360 := by exact_mod_cast hx
    obtain ⟨hl,hk⟩ := Quartz71.Curve.cost_low hl
    have hh := hf.jet_price hd hu hz p ht.low ht.high hΓ hn hch hp hl hW hw hspan
    have hg : (Kcost1 178363 (131071+h) s : ℚ) ≤ 89000 := by exact_mod_cast hk
    have hc : reciprocal x ≤ 10/89 := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hg h₀)) he.le,
      mul_le_mul_of_nonneg_right hc h₀]
  have hh := hf.jet_price hd hu hz p ht.low ht.high hΓ hn hch hp (active_lam hx he) hW hw hspan
  have hc := reciprocal_cost hx he
  linarith only [mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right hc h₀]
theorem Fibre.full_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (p : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hp : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hspan : lifted f d w = ⊤) :
    reciprocal (P.L*D) * Γ.card ≤ D*lineH J := by
  have h₀ := (Nat.cast_nonneg _).trans hD
  let n := max d w
  have hx : (n:ℚ) ≤ D := by
    rw [show n = max d w from rfl,Nat.cast_max]
    exact max_le hD (by linarith only [hw,h₀])
  have hs : lifted f n w = ⊤ :=
    top_unique (hspan.ge.trans (lifted_order (le_max_left _ _) le_rfl))
  apply le_trans _ (mixed_frame_line hd hx hw)
  have hh : Chamber4 (caps n w) := caps_chamber (le_max_right _ _)
  apply hf.weighted hd hu hz p ht hΓ hn hh (hp.trans (le_max_left _ _))
    (ht.jet_lam hh.2.1 hx hw) (frame_good n w) (frame_value f (caps n w))
  intro q
  exact lifted_le f n w (hs.ge mem_top)
end Iris71.Geo
end
end

/- IrisGeoDispatch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {C J : Ideal R} {u : R} {n h : ℕ} {L : List (Ideal R)}
variable {b : K} {G : Decoders} {Γ t : Finset K}
def atPrime (G : Decoders) (b : K) (J : Ideal R) (z : K) : Prop :=
  ∀ a ∈ J, MvPolynomial.aeval (point G b z) a = 0
def taken (G : Decoders) (b : K) (Γ : Finset K) (J : Ideal R) :=
  Γ.filter (atPrime G b J)
theorem taken_sub (G : Decoders) (b : K) (Γ : Finset K) (J : Ideal R) :
    taken G b Γ J ⊆ Γ := Finset.filter_subset _ _
theorem taken_on (G : Decoders) (b : K) (Γ : Finset K) (J : Ideal R) :
    On G b J (taken G b Γ J) := fun _ hz => (Finset.mem_filter.mp hz).2
theorem div_hit (hd : Divisor C u n L) (hp : C.IsPrime) (he : dim C = n+1)
    (hu : u ∉ C) (hj : J.IsPrime) (hc : C ≤ J) (hx : u ∈ J) :
    ∃ A ∈ L, A ≤ J := by
  have h₁ : C ⊔ Ideal.span {u} ≤ J := sup_le hc (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  obtain ⟨A,hA,hj'⟩ := Ideal.exists_minimalPrimes_le h₁
  have h₂ : dim A+1 = dim C := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hu hA
  exact ⟨A,hd.full A hA.isPrime (le_sup_left.trans hA.le)
    (hA.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self u))) (by omega),hj'⟩
theorem list_count {ι : Type} {s : List ι} {f : ι → Finset K} {price : ι → ℚ}
    (hc : ∀ z ∈ Γ, ∃ a ∈ s, z ∈ f a) {x : ℚ} (hx : 0 ≤ x)
    (h : ∀ a ∈ s, x*(f a).card ≤ price a) :
    x*Γ.card ≤ (s.map price).sum := by
  induction s generalizing Γ with
  | nil =>
    have he : Γ = ∅ := Finset.eq_empty_of_forall_notMem (by intro z hz;simpa using hc z hz)
    simp [he]
  | cons a s ih =>
    have hh := h a (by simp)
    have ht := ih (Γ:=Γ \ f a) (by
      intro z hz
      obtain ⟨hz,hz'⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨i,hi,hzi⟩ := hc z hz
      rcases List.mem_cons.mp hi with rfl|hi
      · exact (hz' hzi).elim
      exact ⟨i,hi,hzi⟩) (fun i hi => h _ (List.mem_cons_of_mem _ hi))
    have he : (Γ.card:ℚ) ≤ (f a).card + ((Γ \ f a).card:ℚ) := by
      have hm := Finset.card_le_card (show Γ ⊆ f a ∪ (Γ \ f a) by
        intro z hz; by_cases hf : z ∈ f a <;> simp [hf,hz])
      exact_mod_cast hm.trans (Finset.card_union_le _ _)
    rw [List.map_cons,List.sum_cons]
    linarith only [mul_le_mul_of_nonneg_left he hx,hh,ht]
theorem div_sum (hd : Divisor C u n L) (hp : C.IsPrime) (he : dim C = n+1)
    (hu : u ∉ C) (hg : On G b C Γ) (hz : ∀ z ∈ Γ, MvPolynomial.aeval (point G b z) u = 0)
    {x : ℚ} (hx : 0 ≤ x) {price : Ideal R → ℚ}
    (h : ∀ J ∈ L, ∀ Γ' ⊆ Γ, On G b J Γ' → x*(Γ' : Finset K).card ≤ price J) :
    x*Γ.card ≤ (L.map price).sum := by
  apply list_count (f:=taken G b Γ) _ hx (fun J hj => h J hj _ (taken_sub ..) (taken_on G b Γ J))
  intro z hzg
  let e := MvPolynomial.aeval (R:=Ω) (point G b z)
  obtain ⟨A,ha,ha'⟩ := div_hit hd hp he hu (RingHom.ker_isPrime e) (fun _ hy => hg z hzg _ hy) (hz z hzg)
  exact ⟨A,ha,Finset.mem_filter.mpr ⟨hzg,fun a hm => ha' hm⟩⟩
end Iris71.Geo
end
end

/- IrisSeedRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Parameter
open MvPolynomial («X» aeval)
variable {D E Ω ι : Type} [Field D] [Field E] [Field Ω] [Algebra D E]
theorem rank_single [Module.Finite D E] (α : E) :
    finrank D (aeval (R:=D) ![0,α,0]).range ≤ (minpoly D α).natDegree := by
  let A := IntermediateField.adjoin D ({α} : Set E)
  let B := (aeval (R:=D) ![0,α,0]).range
  have he : B ≤ A.toSubalgebra := by
    change (aeval (R:=D) ![0,α,0]).range ≤ _
    rw [← Algebra.adjoin_range_eq_range_aeval]
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact zero_mem _
    · exact IntermediateField.subset_adjoin D _ (by simp)
    · exact zero_mem _
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite D α)]
  exact Submodule.finrank_mono (show B.toSubmodule ≤ A.toSubalgebra.toSubmodule from he)
variable [Infinite Ω] [Algebra Ω E] [Algebra (FieldOf Ω) E]
variable [IsScalarTower Ω (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
variable {v : Fin 4 → E} {α : E} {w : Ω}
theorem seed_projection (hv : v = ![0,α,0,src E w])
    (hd : dim (RingHom.ker (aeval (R:=Ω) v)) ≤ 1) :
    mixed (RingHom.ker (aeval (R:=Ω) v)) [varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)] ≤
      (minpoly (FieldOf Ω) α).natDegree := by
  rw [degree_shifted (y:=![0,α,0]) w hv hd]
  exact Nat.cast_le.mpr (rank_single α)
theorem graph_cut {J : Ideal (MvPolynomial (Fin 4) Ω)} {z : ι → Fin 4 → Ω} {u : Finset ι}
    {d : ℕ} (hp : J.IsPrime) (hd : dim J ≤ 1)
    (hi : Function.Injective z) (hu : ∀ i ∈ u, ∀ f ∈ J, aeval (z i) f = 0)
    (hz : ∀ i ∈ u, z i 1 = z i 3 ^ d)
    (hn : «X» 1 - «X» 3 ^ d ∉ J) :
    (u.card : ℚ) ≤ mixed J [varied Ω («X» 1)] + d * mixed J [varied Ω («X» 3)] := by
  let U := varied Ω («X» 1 : MvPolynomial (Fin 4) Ω)
  let S := varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)
  have hU : Good U := varied_good _
  have hS : Good S := varied_good _
  have hx : «X» 1 - «X» 3 ^ d ∈ U*S^d := by
    apply sub_mem
    · have h₁ : «X» 1 ∈ U := subset_span (by simp)
      simpa only [mul_one] using mul_mem_mul h₁ (hS.pow d).1
    · have h₃ : «X» 3 ∈ S := subset_span (by simp)
      simpa only [one_mul] using mul_mem_mul hU.1 (S.pow_mem_pow h₃ d)
  have hh := point_cut hp hd (hU.mul (hS.pow d)) hn hx hi hu (fun i hi => by
    rw [map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hz i hi,sub_self])
  have hl : ProperList ([] : List (Submodule Ω (MvPolynomial (Fin 4) Ω))) := by simp [ProperList]
  rw [mixed_mul hl hd hU (hS.pow d),mixed_pow hl hd hS] at hh
  exact hh
end Iris71.Height
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoSeed -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
def seeds (G : Decoders) (w z : K) : Fin 4 → Ω :=
  ![0,point G w z 4,0,point G w z 3]
def readSeeds : Fin 4 → R := ![0,MvPolynomial.X 4,0,MvPolynomial.X 3]
def seedPair (f : R →ₐ[Ω] E) : Fin 4 → E := f ∘ readSeeds
def seedProjection (f : R →ₐ[Ω] E) : Ideal (MvPolynomial (Fin 4) Ω) :=
  RingHom.ker (aeval (R:=Ω) (seedPair f))
theorem seeds_linear (i : Fin 4) : readSeeds i ∈ standard (Fin 5) Ω := by
  fin_cases i <;> simp [readSeeds,standard,MvPolynomial.mem_restrictTotalDegree]
theorem seeds_injective (G : Decoders) (w : K) : Function.Injective (seeds G w) := by
  intro x y h
  suffices he : x - w = y - w by simpa using congrArg (fun t => t+w) he
  apply (algebraMap K L).injective
  apply Polynomial.C_injective
  apply IsFractionRing.injective (Polynomial L) BaseField
  apply (algebraMap BaseField Ω).injective
  exact congrFun h 3
private theorem seed_fourth (a b c d e : BaseField) :
    (![a,b,c,d,e] : Fin 5 → BaseField) 4 = e := rfl
private theorem seed_third (a b c d e : BaseField) :
    (![a,b,c,d,e] : Fin 5 → BaseField) 3 = d := rfl
theorem seeds_eq (G : Decoders) (w z : K) : seeds G w z 1 = seeds G w z 3 ^ p7000 := by
  change point G w z 4 = point G w z 3 ^ p7000
  unfold point physicalPoint
  rw [seed_fourth,seed_third,map_pow]
theorem seed_maps (h : ∀ p, p ∈ J ↔ f p = 0) (hd : dim J ≤ 1) :
    dim (seedProjection f) ≤ 1 ∧
      mixed (seedProjection f) [varied Ω (MvPolynomial.X 1)] ≤ lineR J := by
  let a := aeval (R:=Ω) (seedPair f)
  have hs : Realize a f (standard (Fin 4) Ω) (standard (Fin 5) Ω) := by
    apply realize_standard
    · rw [map_one];exact ⟨1,(standard_good _ _).1,map_one f⟩
    · intro i
      unfold a
      rw [MvPolynomial.aeval_X]
      exact ⟨_,seeds_linear i,rfl⟩
  obtain ⟨hd,hm⟩ := projection (I:=seedProjection f) (fun _ => RingHom.mem_ker) h hs
    (fun _ _ => direct_self _) hd
  refine ⟨hd,?_⟩
  rw [lineR,T_varied]
  apply hm _ _ (varied_good _) (varied_good _)
  intro p hp
  have hx : (varied Ω (MvPolynomial.X 1 : MvPolynomial (Fin 4) Ω)).map a.toLinearMap =
      (varied Ω (MvPolynomial.X 4 : R)).map f.toLinearMap := by
    simp only [varied,Submodule.map_span,Set.image_insert_eq,Set.image_singleton,
      AlgHom.toLinearMap_apply,map_one]
    unfold a
    rw [MvPolynomial.aeval_X]
    rfl
  rw [← hx]
  exact mem_map_of_mem hp
theorem seed_samples (h : ∀ p, p ∈ J ↔ f p = 0) (hz : On G w J Γ) :
    ∀ z ∈ Γ, ∀ p ∈ seedProjection f, aeval (seeds G w z) p = 0 := by
  have hg : f.comp (aeval readSeeds) = aeval (seedPair f) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  intro z hZ p hp
  have hh : (aeval (R:=Ω) (point G w z)).comp (aeval readSeeds) = aeval (seeds G w z) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    fin_cases i <;> simp [readSeeds,seeds]
  rw [← hh,AlgHom.comp_apply]
  apply hz z hZ
  rw [h,← AlgHom.comp_apply f,hg]
  exact hp
theorem seed_graph (hf : ∀ p, p ∈ J ↔ f p = 0) (hd : dim J ≤ 1)
    (hz : On G w J Γ) {d : ℕ} (hp : 0 < d) (he : ∀ z ∈ Γ, seeds G w z 1 = seeds G w z 3 ^ d) :
    (Γ.card : ℚ) ≤ lineR J +
      d*mixed (seedProjection f) [varied Ω (MvPolynomial.X 3)] ∨
    (d:ℚ)*lineN J ≤ lineR J := by
  obtain ⟨hd',hr⟩ := seed_maps hf hd
  by_cases hn : MvPolynomial.X 1 - MvPolynomial.X 3 ^ d ∈ seedProjection f
  · right
    change aeval (R:=Ω) (seedPair f) _ = 0 at hn
    rw [map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,sub_eq_zero] at hn
    rw [lineN,lineR,S_varied,T_varied]
    exact power_degree hd hf hp hn.symm
  · left
    have hP : (seedProjection f).IsPrime := RingHom.ker_isPrime _
    exact (graph_cut hP hd' (seeds_injective G w) (seed_samples hf hz) he hn).trans
      (add_le_add_left hr _)
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.seed_price (hf : Fibre J f) (hd : dim J ≤ 1) (hz : On G w J Γ) :
    (Γ.card : ℚ) ≤ lineR J + p7000 * ((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree : ℚ) ∨
    (p7000:ℚ)*lineN J ≤ lineR J := by
  have hv : seedPair f = ![0,f (MvPolynomial.X 4),0,src E (0:Ω)] := by
    funext i
    fin_cases i <;> simp [seedPair,readSeeds,hf.seed,src_eq]
  have h := seed_projection hv (seed_maps hf.vanish hd).1
  rcases seed_graph hf.vanish hd hz (d:=p7000) (by decide) (fun z _ => seeds_eq G w z)
    with he|he
  · exact .inl (he.trans (add_le_add_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _))
  · exact .inr he
end Iris71.Geo
end
end

/- IrisGeoVertical -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval)
variable {C J : Ideal R} {P : Dual.Phase} {b : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
def pEquation : R := MvPolynomial.X 3 ^ p7000 - MvPolynomial.X 4
theorem pEquation_zero (G : Decoders) (b z : K) : aeval (point G b z) pEquation = 0 := by
  rw [pEquation,map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,sub_eq_zero]
  exact (seeds_eq G b z).symm
theorem seed_injective (G : Decoders) (b : K) : Function.Injective (fun z => point G b z 3) := by
  intro x y he
  simp only [third,sub_left_inj] at he
  exact label_injective he
theorem point_injective (G : Decoders) (b : K) : Function.Injective (point G b) :=
  fun _ _ he => seed_injective G b (congrFun he 3)
theorem constant_value (hz : On G b J Γ) (hu : ¬ Nonconstant J 0)
    (p : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    (Γ.card : ℚ) ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := p.input ht.low ht.high
  obtain ⟨c,hc⟩ := not_forall_not.mp hu
  have he (z : K) (hx : z ∈ Γ) : point G b z 0 = c := by
    have hh := hz z hx _ hc
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hh
  suffices Γ.card ≤ 1 by exact_mod_cast this
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply Quartz71.Curve.decoder_inj hp Quartz71.Curve.value (hΓ hx) (hΓ hy)
  exact (algebraMap BaseField Ω).injective ((he x hx).trans (he y hy).symm)
open Algebra in
theorem some_varies (hj : J.IsPrime) (hd : 0 < dim J) : ∃ i, Nonconstant J i := by
  by_contra! hh
  choose c hc using fun i => not_forall_not.mp (hh i)
  let e := aeval (R:=Ω) c
  let q := Ideal.Quotient.mkₐ Ω J
  have he : (ofId Ω (R ⧸ J)).comp e = q := by
    ext i : 1
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    have hh : q (MvPolynomial.X i-MvPolynomial.C (c i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hc i)
    rw [map_sub,sub_eq_zero] at hh
    exact hh.symm
  have he' (x : R) : e x = 0 ↔ x ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change e x = 0 ↔ q x = 0
    rw [← he,AlgHom.comp_apply]
    exact (map_eq_zero_iff _ (ofId Ω (R ⧸ J)).injective).symm
  let g := Ideal.Quotient.liftₐ J e (fun x hx => (he' x).mpr hx)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he' _).mp hy)
  have ht := trdeg_le_of_injective g hi
  rw [quotient_dimension hj,show trdeg Ω Ω = 0 from trdeg_eq_zero] at ht
  exact (not_le.mpr hd) (by exact_mod_cast ht)
theorem graph_fourth (hx : pEquation ∈ J) (hs : ¬ Nonconstant J 3) : ¬ Nonconstant J 4 := by
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  intro ht
  apply ht (c^p7000)
  let q := Ideal.Quotient.mkₐ Ω J
  have he : q (MvPolynomial.X 3-MvPolynomial.C c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hc
  have he' : q pEquation = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [map_sub,sub_eq_zero] at he
  rw [pEquation,map_sub,map_pow,he,sub_eq_zero] at he'
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rw [map_sub,map_pow,map_pow,he',sub_self]
theorem vertical (hj : J.IsPrime) (hd : dim J = 1) (hx : pEquation ∈ J)
    (hs : ¬ Nonconstant J 3) (hz : On G b J Γ) :
    (Γ.card:ℚ) ≤ 7*lineH J := by
  have hn : 0 ≤ lineH J := div_nonneg (mixed_nonneg (l:=[«Y»])
    (by simpa [ProperList] using (show Good «Y» from box_good ..)) hd.le) (by decide)
  rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
  · rw [h,Finset.card_empty,Nat.cast_zero];positivity
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  have eq (x : K) (hx : x ∈ Γ) : point G b x 3 = c := by
    have hh := hz x hx _ hc
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hh
  obtain ⟨i,hi⟩ := some_varies hj (by omega)
  have hm : MvPolynomial.X i ∈ frame 1 2 := by
    fin_cases i
    · simpa only [pow_one,pow_zero,mul_one] using!
        (frame_mem (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
    · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) (by decide) (by decide))
    · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide))
    · exact (hs hi).elim
    · exact (graph_fourth hx hs hi).elim
  apply le_trans _ (mixed_frame_line (d:=1) (w:=2) hd.le (D:=7) (by norm_num) (by norm_num))
  apply point_cut hj hd.le (frame_good ..) (hi (point G b z i)) _ (point_injective G b) hz
  · intro x hx'
    have he : x = z := seed_injective G b ((eq x hx').trans (eq z hz').symm)
    simp [he]
  apply sub_mem hm
  rw [show MvPolynomial.C _ = algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (frame_good 1 2).1
end Iris71.Geo
end
end

/- IrisGeoGraphCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (aeval)
variable {C J : Ideal R} {L : List (Ideal R)} {A : System}
theorem graph_proper (hi : seedIdeal C = ⊥) : pEquation ∉ C := by
  intro h
  let q : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0 ^ p7000 - MvPolynomial.X 1
  have hq : q ∈ C.comap Cut.st := by
    rw [Ideal.mem_comap]
    unfold q
    rw [map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact h
  rw [show C.comap Cut.st = ⊥ from independent_slots hi,Ideal.mem_bot] at hq
  have he := congrArg (aeval (R:=Ω) (![1,0] : Fin 2 → Ω)) hq
  simp [q] at he
theorem seed_first (hi : seedIdeal C = ⊥) : Nonconstant C 3 := by
  intro a h
  let q : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0 - MvPolynomial.C a
  have hq : q ∈ C.comap Cut.st := by
    rw [Ideal.mem_comap]
    unfold q
    rw [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    exact h
  rw [show C.comap Cut.st = ⊥ from independent_slots hi,Ideal.mem_bot] at hq
  have he := congrArg (aeval (R:=Ω) (![a+1,0] : Fin 2 → Ω)) hq
  simp [q] at he
theorem S_good : Good S := box_good ..
theorem T_good : Good T := box_good ..
theorem jet_good : Good «Y» := box_good ..
theorem S_image : liftSystem (Generic 1) (generic slotsS Ω) S = 1 := by
  rw [S_varied,varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one]
  change span (Generic 1) {1,generic slotsS Ω (seedPoly slotsS Ω 0)} = _
  rw [generic_right]
  apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
  rintro _ (rfl|hx)
  · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  rw [Set.mem_singleton_iff] at hx
  exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
theorem S_square (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥) :
    mixed C [S,S] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  let J := C.map (generic slotsS Ω)
  have hs := seed_first hi
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  have hj : dim J ≤ 1 := by
    rw [hd,Fintype.card_fin] at hm
    unfold J
    omega
  have he := mixed_pow (l:=[]) (by simp [ProperList]) hj
    (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_slotsS hp hs (l:=[S]) (by simpa [ProperList] using S_good) (by simp [hd]),
    List.map_cons,List.map_nil,S_image]
  exact he
theorem graph_member (m : ℕ) : (MvPolynomial.X 3 ^ m - MvPolynomial.X 4) ∈ S^m*T := by
  have hs : MvPolynomial.X 3 ∈ S := by rw [S_varied];exact varied_var _
  have ht : MvPolynomial.X 4 ∈ T := by rw [T_varied];exact varied_var _
  have h₁ := (S_good.pow m).1
  apply sub_mem
  · simpa only [mul_one] using mul_mem_mul (S.pow_mem_pow hs m) T_good.1
  simpa only [one_mul] using mul_mem_mul h₁ ht
theorem graph_mixed_aux (m : ℕ) (h : Divisor C (MvPolynomial.X 3 ^ m - MvPolynomial.X 4) 1 L) (hd : dim C = 2) (ha : Good A) :
    (L.map (fun J => mixed J [A])).sum ≤ m*mixed C [A,S]+mixed C [A,T] := by
  have hl : ProperList [A] := by simpa [ProperList] using ha
  have hh := h.globals [A] _ hl rfl ((S_good.pow m).mul T_good) (graph_member m)
  rw [mixed_mul hl hd.le (S_good.pow m) T_good,mixed_pow hl hd.le S_good,
    mixed_perm (hl.cons S_good) hd.le (List.Perm.swap _ _ _),
    mixed_perm (hl.cons T_good) hd.le (List.Perm.swap _ _ _)] at hh
  exact hh
theorem graph_mixed (h : Divisor C pEquation 1 L) (hd : dim C = 2) (ha : Good A) :
    (L.map (fun J => mixed J [A])).sum ≤ p7000*mixed C [A,S]+mixed C [A,T] :=
  graph_mixed_aux p7000 h hd ha
theorem graph_count (h : Divisor C pEquation 1 L) (hp : C.IsPrime)
    (hd : dim C = 2) (hi : seedIdeal C = ⊥) :
    (L.map lineN).sum ≤ surfaceN C := by
  have hh := graph_mixed h hd S_good
  rw [S_square hp hd hi,mul_zero,zero_add] at hh
  exact hh
end Iris71.Geo
end
end

/- IrisGeoAggregate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C J : Ideal R} {L : List (Ideal R)} {P : Dual.Phase}
variable {b : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
theorem lineH_nn (hd : dim J ≤ 1) : 0 ≤ lineH J := div_nonneg (mixed_nonneg (l:=[«Y»])
  (by simpa [ProperList] using jet_good) hd) (by norm_num)
theorem lineN_nn (hd : dim J ≤ 1) : 0 ≤ lineN J :=
  mixed_nonneg (l:=[S]) (by simpa [ProperList] using S_good) hd
theorem lineN_pos (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3) : 1 ≤ lineN J := by
  apply via_line hp hd hs
  intro E _ _ _ _ _ f hf
  rw [hf.degree]
  exact_mod_cast (finrank_pos (R:=Generic 1) (M:=E))
theorem surfaceH_nn (hd : dim C ≤ 2) : 0 ≤ surfaceH C := by
  have hs : ProperList [S] := by simpa [ProperList] using S_good
  exact div_nonneg (mixed_nonneg (hs.cons jet_good) hd) (by norm_num)
theorem surfaceJ_nn (hd : dim C ≤ 2) : 0 ≤ surfaceJ C := by
  have hs : ProperList [T] := by simpa [ProperList] using T_good
  exact div_nonneg (mixed_nonneg (hs.cons jet_good) hd) (by norm_num)
theorem surfaceN_nn (hd : dim C ≤ 2) : 0 ≤ surfaceN C := by
  have hs : ProperList [T] := by simpa [ProperList] using T_good
  exact mixed_nonneg (hs.cons S_good) hd
theorem list_bound {ι : Type} {s : List ι} {f : ι → ℚ} {i : ι}
    (hi : i ∈ s) (hf : ∀ j ∈ s, 0 ≤ f j) : f i ≤ (s.map f).sum := by
  induction s with
  | nil => simp at hi
  | cons a s ih =>
    have hh := hf a (by simp)
    have ht : ∀ j ∈ s, 0 ≤ f j := fun _ h => hf _ (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|hs
    · exact le_add_of_nonneg_right (List.sum_nonneg (by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        exact ht j hj))
    exact (ih hs ht).trans (le_add_of_nonneg_left hh)
theorem graph_budget (h : Divisor C pEquation 1 L) (hp : C.IsPrime)
    (hd : dim C = 2) (hi : seedIdeal C = ⊥) {y z : ℚ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (L.map (fun J => y*lineH J+z*lineN J)).sum ≤
      y*(p7000*surfaceH C+surfaceJ C)+z*surfaceN C := by
  have h₁ (l : List (Ideal R)) :
      (l.map (fun J => y*lineH J+z*lineN J)).sum =
        y*((l.map (fun J => mixed J [«Y»])).sum/88024)+z*(l.map lineN).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold lineH
      ring
  rw [h₁]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (graph_count h hp hd hi) hz)
  apply mul_le_mul_of_nonneg_left _ hy
  unfold surfaceH surfaceJ
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (graph_mixed h hd jet_good) (by norm_num)
theorem graph_aggregate (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (hn : surfaceN C < p7000) (hg : On G b C Γ) (p : Packet G b t h)
    (ht : Tuning P h) (hΓ : Γ ⊆ t)
    {x y z : ℚ} (hx : 0 ≤ x) (hy : 7*x ≤ y) (hz : x ≤ z)
    (hm : ∀ J : Ideal R, J.IsPrime → dim J = 1 → C ≤ J → pEquation ∈ J →
      Nonconstant J 3 → Nonconstant J 0 → lineN J < p7000 →
      ∀ Γ' ⊆ Γ, On G b J Γ' → x*(Γ':Finset K).card ≤ y*lineH J+z*lineN J) :
    x*Γ.card ≤ y*(p7000*surfaceH C+surfaceJ C)+z*surfaceN C := by
  obtain ⟨L,hL⟩ := proper_cut hp (graph_proper hi) (show dim C = 1+1 from hd)
  have h₁ : 0 ≤ y := by linarith only [hx,hy]
  have h₂ := hx.trans hz
  apply le_trans _ (graph_budget hL hp hd hi h₁ h₂)
  apply div_sum hL hp hd (graph_proper hi) hg (fun z _ => pEquation_zero G b z) hx
  intro J hj Γ' hsub h'
  obtain ⟨hJ,hl,hf,hj'⟩ := hL.has J hj
  have hu := lineH_nn hj'.le
  have hs := lineN_nn hj'.le
  by_cases h₃ : Nonconstant J 3
  · by_cases h₀ : Nonconstant J 0
    · have hh := list_bound (f:=lineN) hj (fun i hi => lineN_nn (hL.has i hi).2.2.2.le)
      exact hm J hJ hj' hl hf h₃ h₀ (hh.trans_lt ((graph_count hL hp hd hi).trans_lt hn)) Γ' hsub h'
    have hh := constant_value h' h₀ p ht (hsub.trans hΓ)
    linarith only [mul_le_mul_of_nonneg_left hh hx,mul_nonneg h₁ hu,hz,
      mul_le_mul_of_nonneg_left (lineN_pos hJ hj' h₃) h₂]
  have hh := vertical hJ hj' hf h₃ h'
  linarith only [mul_le_mul_of_nonneg_left hh hx,mul_le_mul_of_nonneg_right hy hu,mul_nonneg h₂ hs]
end Iris71.Geo
end
end

/- IrisGeoSheet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi
open Koala73.Geometry (dim)
open Iris71.Dual Iris71.Census
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C J : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {h d w : ℕ} {D x N : ℚ}
def surfaceLoss (C : Ideal R) := surfaceN C + 800000*surfaceJ C
def surfaceSheet (C : Ideal R) (hd : dim C ≤ 2) (N : ℚ) : Sheet :=
  ⟨max 0 ((N-surfaceLoss C)/scale),surfaceN C,surfaceH C,le_max_left _ _,
    surfaceN_nn hd,surfaceH_nn hd⟩
theorem sheet_count (C : Ideal R) (hd : dim C ≤ 2) (N : ℚ) :
    N ≤ (surfaceSheet C hd N).N*scale + surfaceLoss C := by
  rw [← sub_le_iff_le_add]
  exact (div_le_iff₀ scale_pos).mp (le_max_right (0:ℚ) ((N-surfaceLoss C)/scale))
theorem surfaceLoss_nn (hd : dim C ≤ 2) : 0 ≤ surfaceLoss C :=
  add_nonneg (surfaceN_nn hd) (mul_nonneg (by norm_num) (surfaceJ_nn hd))
theorem p_eq : (p7000:ℚ) = Census.p := by norm_num [p7000,Census.p]
theorem price_ceiling (hL : P.L ≤ 72936) (hd : D ≤ 3252) :
    D ≤ 800000*reciprocal (P.L*D) := by
  have hl : (P.L:ℚ) ≤ 72936 := by exact_mod_cast hL
  have hx := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L)
  have hr := reciprocal_anti (v:=72936*3252) (by linarith only [hl,hx] : P.L*D ≤ _)
  apply hd.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℚ) ≤ 800000))
  norm_num [reciprocal]
theorem sheet_after {M : ℚ} (hd : dim C ≤ 2) (hx : 0 ≤ x) (hM : 0 ≤ M)
    (h : x*N ≤ M+x*surfaceLoss C) :
    x*(surfaceSheet C hd N).N*scale ≤ M := by
  unfold surfaceSheet
  dsimp only
  rw [mul_max_of_nonneg _ _ hx,mul_zero,max_mul_of_nonneg _ _ scale_pos.le,zero_mul,
    ← mul_div_assoc,div_mul_cancel₀ _ scale_pos.ne']
  exact max_le hM (by linarith only [h])
theorem sheet_span (hd : dim C ≤ 2) (hL : P.L ≤ 72936) (hD : 0 ≤ D) (hu : D ≤ 3252)
    (h : reciprocal (P.L*D)*N ≤ D*(p7000*surfaceH C+surfaceJ C)+reciprocal (P.L*D)*surfaceN C) :
    (surfaceSheet C hd N).Span P D := by
  apply sheet_after hd (reciprocal_nn _) (mul_nonneg (mul_nonneg hD p_pos.le) (surfaceH_nn hd))
  unfold surfaceLoss
  rw [p_eq] at h
  linarith only [h,mul_le_mul_of_nonneg_right (price_ceiling hL hu) (surfaceJ_nn hd)]
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
theorem Fibre2.samples (hf₀ : Fibre2 C f₀) {δ : ℚ} (hδ : δ = 101/100 ∨ (δ = 1 ∧ D ≤ 600)) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hz : span (Generic 2) (f₀ '' (frame d w : Set R)) = ⊤)
    (h₁ : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    reciprocal (P.L*(δ*D))*Γ.card ≤ (δ*D)*(p7000*surfaceH C+surfaceJ C)+
      reciprocal (P.L*(δ*D))*surfaceN C := by
  apply graph_aggregate hC hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
  · intro J hj hdJ hl hm hs hu hn' Γ' hsub hg'
    apply via_line hj hdJ hs
    intro E _ _ _ _ _ f hf
    rw [hf.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm
    obtain ⟨d',w',he,hd',hw',hz'⟩ := hf₀.padded hδ hC hd hi hz hD hw hH hf hj hdJ hs hl hm
    exact (hf.full_price hdJ.le hu hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hd' hw' hz').trans
      (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
  have he : (1:ℚ) ≤ d := by exact_mod_cast h₁
  have hv : reciprocal (P.L*(δ*D)) ≤ 10/89 := min_le_left _ _
  rcases hδ with rfl|⟨rfl,_⟩ <;> linarith only [hv,he,hD]
end Iris71.Geo
end
end

/- IrisCensus -/
section
noncomputable section
namespace Iris71.Census
open Polynomial Module Rect
open scoped Polynomial.Bivariate
variable (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
structure Receipt (α β : E) (n' H N : ℚ) : Prop where
  generate : Algebra.adjoin k ({α,β} : Set E) = ⊤
  small : finrank k E ≤ 1000 → N ≤ 8900*H
  value : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → horizontal F = 0 →
    0 < F.natDegree → F.natDegree ≤ 1000 → N ≤ 8900*H
  span : let A := breadth 9 (finrank k E) 1000
    support k α β A 1000 = ⊤ → N ≤ 8900/1000*(A*n'+1000*H)
  seed : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → F.natDegree = 0 →
    N ≤ p*horizontal F+n' ∨ n' = p*finrank k E
  relation : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 →
    0 < F.natDegree → 0 < horizontal F →
    Narrow 9 v 1000 (finrank k E) (horizontal F) F.natDegree →
    finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
      horizontal F*F.natDegree+horizontal F+F.natDegree →
    ∃ δ : ℚ, δ*finrank k E ≤
      ((horizontal F : ℚ)*F.natDegree+horizontal F+F.natDegree)*
        ((horizontal F : ℚ)*n'+(F.natDegree : ℚ)*H) ∧
      N ≤ 89/10*F.natDegree*(p*horizontal F+δ)+F.natDegree
variable {k} {α β : E} {n' H N u : ℚ}
theorem Receipt.price (h : Receipt k α β n' H N)
    (hc : Caps u (finrank k E) n' H) : Price (finrank k E) n' H N := by
  rcases test.alternative (by decide : (0:ℕ) < 1000) h.generate with h₀|⟨F,hp,hf,h₀⟩
  · apply Price.rectangle
    have hh := h.span h₀
    have hl : (breadth 9 (finrank k E) 1000 : ℚ) ≤ 9*finrank k E/1000 := by
      unfold breadth
      push_cast
      exact Nat.floor_le (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right hl hc.reverse]
  rcases h₀ with ⟨hz,ha⟩|⟨hj,hn,hr⟩
  · rcases h.seed F hp hf hz with he|he
    · apply Price.seed
      push_cast at ha
      linarith only [he,mul_le_mul_of_nonneg_left ha p_pos.le]
    · apply Price.value
      apply h.small
      have hh : (finrank k E : ℚ) ≤ 1000 := by
        have ht := (mul_le_mul_of_nonneg_right hc.time hc.reverse).trans hc.cap
        unfold p at he ht
        linarith only [ht,he]
      exact_mod_cast hh
  rcases Nat.eq_zero_or_pos (horizontal F) with hz|ha
  · apply Price.value
    apply h.value F hp hf hz hj
    have hh : (F.natDegree : ℚ) ≤ 1000 := by
      have hv := hn.vertical
      push_cast at hv
      linarith only [hv]
    exact_mod_cast hh
  obtain ⟨δ,hd,he⟩ := h.relation F hp hf hj ha hn hr
  exact Price.relation (by exact_mod_cast ha) (by exact_mod_cast hj) hn hd he
theorem Receipt.bound (h : Receipt k α β n' H N)
    (hc : Caps u (finrank k E) n' H) : N ≤ bill u (finrank k E) n' H :=
  (h.price hc).bound hc
end Iris71.Census
end
end

/- IrisAxisIncome -/
section
namespace Iris71.Dual
open Census
theorem reciprocal_tangent {x : ℚ} (hx : 0 ≤ x) :
    (1-126/100*x/274860000)/(891/100) ≤ reciprocal x := by
  let e := max 0 (1-x/274860000)
  have he : 0 ≤ e := le_max_left _ _
  have hv : 1-126/100*x/274860000 ≤ 126/100*e-26/100 := by
    linarith only [show 1-x/274860000 ≤ e from le_max_right _ _]
  apply le_min
  · linarith only [hx]
  apply le_trans (div_le_div_of_nonneg_right hv (by norm_num : (0:ℚ) ≤ 891/100))
  change _ ≤ e^2/(4001/1000*(1+e))
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [sq_nonneg (e-13/25),sq_nonneg e]
def Phase.Tangent (P : Phase) : Prop :=
  ∀ d : ℚ, 0 ≤ d → (52152-val P.loss*d)*val 101000000*p ≤
    (1-126/100*(P.L*(val 101000000*d))/274860000)/(891/100)*scale
theorem tangent_first : first.Tangent := by
  intro d hd
  norm_num [first,val,Certificate.rat,unit,p,scale]
  linarith only [hd]
theorem tangent_second : second.Tangent := by
  intro d hd
  norm_num [second,val,Certificate.rat,unit,p,scale]
  linarith only [hd]
variable {P : Phase} {C : Sheet} {E r f d x u : ℚ} {z : Entry}
theorem Sheet.Span.tangent (h : C.Span P (val 101000000*d)) (hp : P.Tangent)
    (hd : 0 < d) : (52152/d-val P.loss)*C.N ≤ C.H := by
  have h₀ := reciprocal_tangent (mul_nonneg (Nat.cast_nonneg P.L)
    (mul_nonneg (val_nn 101000000) hd.le))
  have h₁ := (hp d hd.le).trans (mul_le_mul_of_nonneg_right h₀ scale_pos.le)
  have h₂ := mul_le_mul_of_nonneg_right h₁ C.samples
  apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0 < 101000000 by decide)) p_pos)
  apply le_of_mul_le_mul_right _ hd
  unfold Span at h
  field_simp
  linarith only [h,h₂]
private theorem local_line {d r : ℚ} (hd : 0 < d)
    (hc : d*r ≤ val P.C) (hl : P.L ≤ 51786) (hv : P.C ≤ 1800000000) :
    (52152-max 0 (1565/100-307*r)*d)*val 101000000*p ≤
      reciprocal (P.L*(val 101000000*d))*scale := by
  let e := max 0 (1-P.L*(val 101000000*d)/274860000)
  have he : 0 ≤ e := le_max_left _ _
  have hh : 1-(51786:ℚ)*(101/100*d)/274860000 ≤ e := by
    apply le_trans _ (le_max_right _ _)
    have hb : (P.L:ℚ) ≤ 51786 := by exact_mod_cast hl
    norm_num [val,unit,Certificate.rat]
    linarith only [mul_le_mul_of_nonneg_right hb hd.le]
  have ht : (val P.C) ≤ 18 := (val_le.mpr hv).trans (by norm_num [val,unit,Certificate.rat])
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (1565/100-307*r)) hd.le
  have h₂ : (969*e-289)/1369/(4001/1000) ≤ e^2/(4001/1000*(1+e)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [sq_nonneg (20*e-17)]
  change _ ≤ min (10/89) (e^2/(4001/1000*(1+e))) * scale
  rw [min_mul_of_nonneg _ _ scale_pos.le]
  apply le_min
  · have h₀ := mul_nonneg (le_max_left (0:ℚ) (1565/100-307*r)) hd.le
    norm_num [val,unit,Certificate.rat,p,scale]
    linarith only [h₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ scale_pos.le)
  norm_num [val,unit,Certificate.rat,p,scale]
  linarith only [hc.trans ht,h₁,hd,hh]
theorem Sheet.Span.adjust {r : ℚ} (h : C.Span P (val 101000000*d))
    (hp : P.Tangent) (hd : 0 < d) (hc : d*r ≤ val P.C) :
    (52152/d-P.allowance r)*C.N ≤ C.H := by
  unfold Phase.allowance
  split
  · rename_i hcfg
    rcases min_choice (val P.loss) (max 0 (1565/100-307*r)) with he|he
    · rw [he]
      exact h.tangent hp hd
    rw [he]
    have h₂ := mul_le_mul_of_nonneg_right (local_line hd hc hcfg.1 hcfg.2) C.samples
    apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0 < 101000000 by decide)) p_pos)
    apply le_of_mul_le_mul_right _ hd
    unfold Span at h
    generalize max (0:ℚ) (1565/100-307*r) = loss at h₂ ⊢
    field_simp
    linarith only [h,h₂]
  exact h.tangent hp hd
variable {tick : ℕ}
structure Sheet.Axis (C : Sheet) (P : Phase) (tick : ℕ) (r f : ℚ) : Prop where
  span : ∃ d : ℚ, 0 < d ∧ d*r ≤ val P.C ∧ f*max 0 (d-tick) ≤ C.n ∧
    C.Span P (val 101000000*d)
theorem Sheet.Axis.bound (h : C.Axis P tick r f) (hf : Frame P E)
    (hp : P.Tangent) (ha : Active z r) (hx : x*C.N ≤ B*f)
    (hu : ∀ d : ℚ, 0 < d → d*r ≤ val P.C →
      u ≤ 52152*r/d + x*r*max 0 (d-tick)) :
    val P.axis * max 0 (u-P.allowance r*r)*C.N ≤ C.q E z.t := by
  obtain ⟨d,hd,hc,hn,hs⟩ := h.span
  have h₀ : (u-P.allowance r*r)*C.N ≤ r*C.mass := by
    have he := hu d hd hc
    rw [← div_mul_eq_mul_div] at he
    unfold mass
    have h₁ := mul_le_mul_of_nonneg_right hx (le_max_left 0 (d-tick))
    have h₂ := mul_le_mul_of_nonneg_left hn B_pos.le
    linarith only [mul_le_mul_of_nonneg_left (hs.adjust hp hd hc) ha.2.1.le,
      mul_le_mul_of_nonneg_left h₁ ha.2.1.le,mul_le_mul_of_nonneg_left h₂ ha.2.1.le,
      mul_le_mul_of_nonneg_right he C.samples]
  have h₁ : max 0 (u-P.allowance r*r)*C.N ≤ (z.t-val 250000)*C.mass := by
    rw [max_mul_of_nonneg _ _ C.samples,zero_mul]
    exact max_le (mul_nonneg ha.available.le C.mass_nn)
      (h₀.trans (mul_le_mul_of_nonneg_right ha.2.2 C.mass_nn))
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h₁ (val_nn _)).trans
  apply (le_div_iff₀ (norm_pos hf.positive)).mpr
  linarith only [mul_le_mul_of_nonneg_right hf.axis (mul_nonneg ha.available.le C.mass_nn)]
theorem Allocation.axis {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {s : ι → Sheet} {l : κ → Curve} (h : Allocation P E z I J s l)
    (hf : Frame P E) (hp : P.Tangent)
    (hx : ∀ i ∈ I, x*(s i).N ≤ B*f)
    (hs : ∀ i ∈ I, ∀ r, Active z r → (s i).Axis P tick r f) :
    P.AxisPaid z tick x := by
  intro r ha u hu
  exact h.paid_at hf ha (fun i hi => (hs i hi r ha).bound hf hp ha (hx i hi) hu)
end Iris71.Dual
end

/- IrisPlaneDirect -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
structure Fits (x y j l w : ℕ) : Prop where
  vertical : y ≤ w+1
  horizontal : x+w ≤ l+y+1
  size : j+2*x*y < l*y+w*(x-y)+y^2+2*x+y
theorem direct_fits {x y j d t : ℕ} (hxy : y ≤ x) (hy : 0 < y) (hd : 0 < d)
    (hj : j ≤ d*(y^2+2*(x-y)*y+(x-y))+t) :
    Fits x y j (2*d*x+t-1) (2*d*y-1) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [Nat.add_sub_cancel_left] at hj
  have h₀ : y ≤ d*y := Nat.le_mul_of_pos_left _ hd
  have h₁ : b ≤ d*b := Nat.le_mul_of_pos_left _ hd
  have hw : 2*d*y-1+1 = 2*d*y := Nat.sub_add_cancel (by nlinarith only [hy,h₀])
  have hl : 2*d*(y+b)+t-1+1 = 2*d*(y+b)+t := by
    apply Nat.sub_add_cancel
    nlinarith only [hy,h₀,h₁,Nat.zero_le t,Nat.zero_le b]
  refine ⟨by nlinarith only [hw,h₀,hy],?_,?_⟩
  · nlinarith only [hw,hl,h₁,Nat.zero_le t,Nat.zero_le b]
  · rw [Nat.add_sub_cancel_left]
    have hz : b ≤ b*y := Nat.le_mul_of_pos_right _ hy
    have hq₀ : b ≤ y^2+2*b*y := by nlinarith
    have hq : d*b+(y^2+2*b*y) ≤ d*(y^2+2*b*y)+b := by
      have h₃ := Nat.le_mul_of_pos_left (y^2+2*b*y-b) hd
      have h₄ := Nat.sub_add_cancel hq₀
      nlinarith only [h₃,h₄,congrArg (d * ·) h₄]
    have ht : t ≤ t*y := Nat.le_mul_of_pos_right _ hy
    nlinarith only [hj,hy,hq,ht,congrArg (· * y) hl,congrArg (· * b) hw]
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E} {F : k[X][Y]} {l w : ℕ}
theorem Fits.span (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (h : Fits (total F) F.natDegree (finrank k E) l w) :
    support k α β l w = ⊤ :=
  interpolation hp hF hy h.vertical h.horizontal hgen h.size
theorem direct_span {d t : ℕ} (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hd : 0 < d)
    (hj : finrank k E ≤ d*(F.natDegree^2+2*(total F-F.natDegree)*F.natDegree+
      (total F-F.natDegree))+t) :
    support k α β (2*d*total F+t-1) (2*d*F.natDegree-1) = ⊤ :=
  (direct_fits (vertical_le_total _) hy hd hj).span hp hF hy hgen
end Iris71.Plane
end
end

/- IrisPlaneRound -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
def fee (θ x y : ℚ) := θ*x+(1-θ)*y
def area (x y : ℚ) := 2*x*y-y^2
structure Room (θ x y j D : ℚ) : Prop where
  horizontal : x ≤ D
  vertical : y ≤ θ*D
  size : j+area x y ≤ D*fee θ x y+x+y
  gap : (1-θ)*D ≤ x → j+x^2 ≤ D*x+2*x
def Provides (θ D : ℚ) (x y j : ℕ) : Prop :=
  ∃ l w : ℕ, (l : ℚ) ≤ D ∧ (w : ℚ) ≤ θ*D ∧ Fits x y j l w
variable {θ x y j D l w : ℚ}
theorem Room.full (h : Room θ x y j D) (hxy : y ≤ x) (hy : 0 < y)
    (hl : D < l+1) (hw : θ*D < w+1) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  have hs := h.size
  unfold area fee at hs
  linarith only [hs,mul_lt_mul_of_pos_right hl hy,
    mul_le_mul_of_nonneg_right hw.le (sub_nonneg.mpr hxy)]
theorem Room.narrow (h : Room θ x y j D) (hxy : y ≤ x) (hy : 0 < y)
    (hl : D < l+1) (hw : w+x = l+1+y) (hw' : w ≤ θ*D) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  have hs := h.gap (by linarith only [hl,hw,hw',hy])
  linarith only [hs,mul_lt_mul_of_pos_right hl (hy.trans_le hxy),congrArg (· * (x-y)) hw]
theorem Room.round {x y j : ℕ} (h : Room θ x y j D) (hxy : y ≤ x) (hy : 0 < y) :
    Provides θ D x y j := by
  let l := ⌊D⌋₊
  let w := min ⌊θ*D⌋₊ (l+1+y-x)
  have h₁ : x ≤ l := Nat.le_floor h.horizontal
  have h₂ := Nat.le_floor h.vertical
  have h₃ : (w : ℚ) ≤ θ*D :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le ((Nat.cast_nonneg _).trans h.vertical))
  refine ⟨l,w,Nat.floor_le ((Nat.cast_nonneg _).trans h.horizontal),h₃,?_,?_,?_⟩
  · unfold w
    omega
  · unfold w
    omega
  · apply (Nat.cast_lt (α := ℚ)).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,
      Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hxy,Nat.cast_pow,
      Nat.cast_mul,Nat.cast_ofNat]
    have hxy' : (y : ℚ) ≤ x := by exact_mod_cast hxy
    have hy' : 0 < (y : ℚ) := by exact_mod_cast hy
    have hl : D < (l : ℚ)+1 := Nat.lt_floor_add_one _
    rcases min_choice ⌊θ*D⌋₊ (l+1+y-x) with h₄|h₄
    · apply h.full hxy' hy' hl
      rw [show w = ⌊θ*D⌋₊ from h₄]
      exact Nat.lt_floor_add_one _
    · apply h.narrow hxy' hy' hl _ h₃
      exact_mod_cast (show w+x = l+1+y by unfold w; omega)
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E} {F : k[X][Y]}
theorem Room.span (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (h : Room θ (total F) F.natDegree (finrank k E) D) :
    ∃ l w : ℕ, (l : ℚ) ≤ D ∧ (w : ℚ) ≤ θ*D ∧ support k α β l w = ⊤ := by
  obtain ⟨l,w,hl,hw,hfit⟩ := h.round (vertical_le_total F) hy
  exact ⟨l,w,hl,hw,hfit.span hp hF hy hgen⟩
end Iris71.Plane
end
end

/- IrisPlaneFee -/
section
namespace Iris71.Plane
def a (θ : ℚ) := θ-θ^2/2
structure Slope (θ : ℚ) : Prop where
  lo : 1/4 ≤ θ
  hi : θ ≤ 1/3
variable {θ x y D : ℚ}
theorem Slope.pos (h : Slope θ) : 0 < θ := by linarith only [h.lo]
theorem Slope.lt (h : Slope θ) : θ < 1 := by linarith only [h.hi]
theorem Slope.ap (h : Slope θ) : 0 < a θ := by
  unfold a
  nlinarith only [h.pos,h.lt]
theorem Slope.a_le (_h : Slope θ) : a θ ≤ θ := by
  unfold a
  nlinarith only [sq_nonneg θ]
theorem Slope.fee_le (h : Slope θ) (hxy : y ≤ x) : fee θ x y ≤ x := by
  unfold fee
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h.lt.le)]
theorem Slope.le_fee (h : Slope θ) (hxy : y ≤ x) : y ≤ fee θ x y := by
  unfold fee
  nlinarith only [mul_le_mul_of_nonneg_left hxy h.pos.le]
theorem Slope.fee_mono (h : Slope θ) {u v : ℚ} (hxu : x ≤ u) (hyv : y ≤ v) :
    fee θ x y ≤ fee θ u v := by
  unfold fee
  exact add_le_add (mul_le_mul_of_nonneg_left hxu h.pos.le)
    (mul_le_mul_of_nonneg_left hyv (sub_nonneg.mpr h.lt.le))
theorem Slope.horizontal (h : Slope θ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : fee θ x y ≤ D*a θ) : x ≤ D := by
  apply le_of_mul_le_mul_right _ h.ap
  unfold fee at hd
  linarith only [hd,mul_le_mul_of_nonneg_left h.a_le hx,
    mul_nonneg (sub_nonneg.mpr h.lt.le) hy]
theorem Slope.vertical (h : Slope θ) (hxy : y ≤ x) (hy : 0 ≤ y)
    (hd : fee θ x y ≤ D*a θ) : y ≤ θ*D := by
  have hp : 0 ≤ D := (hy.trans hxy).trans (h.horizontal (hy.trans hxy) hy hd)
  linarith only [h.le_fee hxy,hd,mul_le_mul_of_nonneg_left h.a_le hp]
theorem area_square (θ x y : ℚ) : 2*a θ*area x y ≤ (fee θ x y)^2 := by
  unfold a area fee
  linarith only [sq_nonneg (θ*x-y)]
theorem area_le (hxy : y ≤ x) (hy : 1 ≤ y) : x ≤ area x y := by
  unfold area
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y by linarith),
    mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ x by linarith)]
theorem Slope.area_gap (h : Slope θ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a θ*(area x y+x^2) ≤ x*fee θ x y := by
  have hp : 0 ≤ 1-3*θ+θ^2 := by linarith only [h.hi,sq_nonneg θ]
  have h₁ := mul_nonneg hp (mul_nonneg hx hy)
  have h₂ := mul_nonneg h.ap.le (sq_nonneg y)
  unfold fee a area at *
  linarith only [h₁,h₂,sq_nonneg (θ*x)]
theorem Slope.large_fee (h : Slope θ) (hxy : y ≤ x) (hy : 1 ≤ y)
    (hb : 2 ≤ y ∨ 4 ≤ x) : 2-θ ≤ fee θ x y := by
  rcases hb with hb|hb
  · linarith only [h.pos,h.le_fee hxy,hb]
  · have h₁ := h.fee_mono hb hy
    unfold fee at *
    linarith only [h₁,h.lo]
theorem Slope.actual : Slope (28896/88024) := by constructor <;> norm_num
end Iris71.Plane
end

/- IrisPlaneProper -/
section
namespace Iris71.Plane
variable {θ x y d t j D G : ℚ}
structure Proper (x y d t j : ℚ) : Prop where
  xy : y ≤ x
  vertical : 1 ≤ y
  degree : 1 ≤ d
  excess : 0 ≤ t
  cutoff : j ≤ d*(area x y+x-y)+t
def curveFee (θ x y d t : ℚ) := d * fee θ x y+θ*t/2
theorem Proper.large (h : Proper x y d t j) (hθ : Slope θ) :
    fee θ x y ≤ curveFee θ x y d t := by
  have hp : 0 ≤ fee θ x y := le_trans (by linarith only [h.vertical]) (hθ.le_fee h.xy)
  unfold curveFee
  linarith only [mul_nonneg (sub_nonneg.mpr h.degree) hp,mul_nonneg hθ.pos.le h.excess]
theorem Proper.plane_bound (h : Proper x y d t j) :
    j+area x y ≤ 2*d*area x y+t+x+y := by
  have hq := area_le h.xy h.vertical
  linarith only [h.cutoff,mul_nonneg (sub_nonneg.mpr h.degree) (sub_nonneg.mpr hq),
    mul_nonneg (sub_nonneg.mpr h.degree) (show 0 ≤ y by linarith only [h.vertical]),h.vertical]
theorem Proper.gap_bound (h : Proper x y d t j) :
    j+x^2 ≤ d*(area x y+x^2)+t+2*x := by
  have hx := h.vertical.trans h.xy
  have hx' : x ≤ x^2 := by nlinarith
  linarith only [h.cutoff,hx,
    mul_nonneg (sub_nonneg.mpr h.degree) (sub_nonneg.mpr hx'),
    mul_nonneg (show 0 ≤ d by linarith only [h.degree]) (show 0 ≤ y by linarith only [h.vertical])]
theorem Proper.room (h : Proper x y d t j) (hθ : Slope θ)
    (hb : 2 ≤ y ∨ 4 ≤ x) (hd : curveFee θ x y d t ≤ D*a θ) :
    Room θ x y j D := by
  have hy : 0 ≤ y := by linarith only [h.vertical]
  have hx := hy.trans h.xy
  have hf := hy.trans (hθ.le_fee h.xy)
  have hp := hθ.large_fee h.xy h.vertical hb
  have h₁ : 2*a θ ≤ θ*fee θ x y := by
    have hz := mul_le_mul_of_nonneg_left hp hθ.pos.le
    unfold a
    linarith only [hz]
  have h₂ := h.large hθ
  refine ⟨hθ.horizontal hx hy (h₂.trans hd),hθ.vertical h.xy hy (h₂.trans hd),?_,?_⟩
  · apply le_trans h.plane_bound
    apply add_le_add_left
    apply add_le_add_left
    apply le_of_mul_le_mul_right _ hθ.ap
    unfold curveFee at hd
    linarith only [mul_le_mul_of_nonneg_right hd hf,
      mul_le_mul_of_nonneg_left (area_square θ x y) (show 0 ≤ d by linarith only [h.degree]),
      mul_le_mul_of_nonneg_right h₁ h.excess]
  · intro _
    apply le_trans h.gap_bound
    apply add_le_add_left
    apply le_of_mul_le_mul_right _ hθ.ap
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (hθ.fee_le h.xy) hθ.pos.le)
    unfold curveFee at hd
    linarith only [mul_le_mul_of_nonneg_right hd hx,
      mul_le_mul_of_nonneg_left (hθ.area_gap hx hy) (show 0 ≤ d by linarith only [h.degree]),
      mul_le_mul_of_nonneg_right h₃ h.excess]
theorem Proper.high (h : Proper x y d t j) (hθ : Slope θ)
    (hb : 2 ≤ y ∨ 4 ≤ x) (hg : curveFee θ x y d t ≤ G) :
    Room θ x y j (G/a θ) := by
  apply h.room hθ hb
  rwa [div_mul_cancel₀ _ hθ.ap.ne']
theorem Proper.low_degree (h : Proper x 1 d t j) (hθ : Slope θ)
    (hx : x ≤ 6) (hg : curveFee θ x 1 d t ≤ G) :
    j ≤ 2*G/θ := by
  have hx' : 0 ≤ x := by linarith only [h.xy]
  have hxθ := mul_le_mul_of_nonneg_right hθ.hi hx'
  have h₁ : θ*(area x 1+x-1) ≤ 2*fee θ x 1 := by
    unfold area fee
    linarith only [hxθ,hx]
  apply (le_div_iff₀ hθ.pos).mpr
  unfold curveFee at hg
  linarith only [hg,mul_le_mul_of_nonneg_right h.cutoff hθ.pos.le,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d by linarith only [h.degree])]
theorem Proper.low (h : Proper x 1 d t j) (hθ : Slope θ)
    (hx : x ≤ 6) (hg : curveFee θ x 1 d t ≤ G)
    (hD : 2*G/θ+x ≤ D*fee θ x 1) :
    Room θ x 1 j D := by
  have hx' := h.xy
  have hf : 1 ≤ fee θ x 1 := hθ.le_fee h.xy
  have hf' := (h.large hθ).trans hg
  have h₀ : 2*fee θ x 1 ≤ (2*G/θ)*θ := by
    rw [div_mul_cancel₀ _ hθ.pos.ne']
    linarith only [hf']
  have hD' : 6 ≤ D := by
    apply le_of_mul_le_mul_right _ (show 0 < fee θ x 1 by linarith only [hf])
    have h₁ : 6*fee θ x 1 ≤ 2*G/θ := by
      apply (le_div_iff₀ hθ.pos).mpr
      linarith only [hf',mul_le_mul_of_nonneg_right hθ.hi
        (show 0 ≤ fee θ x 1 by linarith only [hf])]
    linarith only [h₁,hD,hx']
  have hd : 2 ≤ θ*D := by
    apply le_of_mul_le_mul_right _ (show 0 < fee θ x 1 by linarith only [hf])
    linarith only [h₀,mul_le_mul_of_nonneg_left hD hθ.pos.le,
      mul_nonneg hθ.pos.le (show 0 ≤ x by linarith only [hx'])]
  have hj := h.low_degree hθ hx hg
  refine ⟨hx.trans hD',by linarith only [hd],?_,?_⟩
  · unfold area
    linarith only [hj,hD]
  · intro _
    have h₁ : 4 ≤ (1-θ)*D := by
      nlinarith only [hθ.hi,hD']
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hx')
    unfold fee at hD
    linarith only [hj,hD,h₂,mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hx)]
end Iris71.Plane
end

/- IrisPlaneInvariant -/
section
namespace Iris71.Plane
variable {θ x y j t r z D f G : ℚ}
theorem Slope.ratio (hθ : Slope θ) (hf : 0 < f) (hf' : f ≤ G)
    (h : 4*a θ*(G-f) ≤ θ*f^2) (hz : 1 ≤ z) (hz' : θ*G ≤ 4*a θ*(z^2-z)) :
    G ≤ z*f := by
  have hp := hf.trans_le hf'
  have h₁ : 0 < G+(z-1)*f := add_pos_of_pos_of_nonneg hp
    (mul_nonneg (sub_nonneg.mpr hz) hf.le)
  apply le_of_mul_le_mul_right _ (mul_pos hθ.ap h₁)
  linarith only [mul_le_mul_of_nonneg_right h hp.le,
    mul_le_mul_of_nonneg_right hz' (sq_nonneg f)]
theorem Slope.ratio_sqrt (hθ : Slope θ) {u : ℚ} (hu : 1 ≤ u)
    (hs : 1+θ*G/a θ ≤ u^2) :
    1 ≤ (1+u)/2 ∧ θ*G ≤ 4*a θ*(((1+u)/2)^2-(1+u)/2) := by
  refine ⟨by linarith only [hu],?_⟩
  have hh := mul_le_mul_of_nonneg_right hs hθ.ap.le
  rw [add_mul,div_mul_cancel₀ _ hθ.ap.ne'] at hh
  linarith only [hh]
theorem Slope.central (hθ : Slope θ) (hx : (1-θ)*D ≤ x)
    (hx' : θ*x ≤ D*a θ) (hd : 0 ≤ D) : D^2*a θ/2 ≤ x*(D-x) := by
  have hx₀ : θ*D/2 ≤ x := by
    linarith only [hx,mul_le_mul_of_nonneg_right hθ.hi hd,hd]
  have hx₁ : x ≤ D-θ*D/2 := by
    apply le_of_mul_le_mul_left _ hθ.pos
    unfold a at hx'
    linarith only [hx']
  unfold a
  linarith only [mul_nonneg (sub_nonneg.mpr hx₀) (sub_nonneg.mpr hx₁)]
theorem Slope.invariant (hθ : Slope θ) (hxy : y ≤ x) (hy : 1 ≤ y) (hr : 0 < r)
    (ht : 0 ≤ t) (ht' : t+x ≤ area x y)
    (hG : G = fee θ x y + θ*t/2)
    (hj : j*r ≤ G)
    (hz : 1 ≤ z) (hz' : θ*G ≤ 4*a θ*(z^2-z))
    (h₁ : G ≤ D*a θ) (h₂ : 2 ≤ D*r) (h₃ : G/(2*a θ)+z/r ≤ D) :
    Room θ x y j D := by
  have hy₀ : 0 ≤ y := by linarith only [hy]
  have hx := hy₀.trans hxy
  have hf : 0 < fee θ x y := (show 0 < y by linarith only [hy]).trans_le (hθ.le_fee hxy)
  have hf' : fee θ x y ≤ G := by linarith only [hG,mul_nonneg hθ.pos.le ht]
  have hp := hf.trans_le hf'
  have hd := hθ.horizontal hx hy₀ (hf'.trans h₁)
  have hD := hx.trans hd
  refine ⟨hd,hθ.vertical hxy hy₀ (hf'.trans h₁),?_,?_⟩
  · have hgap : 4*a θ*(G-fee θ x y) ≤ θ*(fee θ x y)^2 := by
      have ht₁ : t ≤ area x y := by linarith only [ht',hx]
      rw [hG]
      linarith only [mul_le_mul_of_nonneg_left (area_square θ x y) hθ.pos.le,
        mul_le_mul_of_nonneg_left ht₁ (mul_nonneg hθ.pos.le hθ.ap.le)]
    have hz₁ := hθ.ratio hf hf' hgap hz hz'
    have hj₁ : j ≤ (z/r)*fee θ x y := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      exact hj.trans hz₁
    have hq : area x y ≤ G/(2*a θ)*fee θ x y := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) hθ.ap)]
      linarith only [area_square θ x y,mul_le_mul_of_nonneg_right hf' hf.le]
    linarith only [mul_le_mul_of_nonneg_right h₃ hf.le,hq,hj₁,hx,hy₀]
  · intro hsmall
    have hx' : θ*x ≤ D*a θ := by
      have hh := hf'.trans h₁
      unfold fee at hh
      linarith only [hh,mul_nonneg (sub_nonneg.mpr hθ.lt.le) hy₀]
    have hj₁ : j ≤ D*G/2 := by
      apply le_of_mul_le_mul_right _ hr
      linarith only [hj,mul_le_mul_of_nonneg_right h₂ hp.le]
    linarith only [hθ.central hsmall hx' hD,mul_le_mul_of_nonneg_left h₁ hD,hj₁,hx]
end Iris71.Plane
end

/- IrisSheetPlane -/
section
namespace Iris71.Dual
open Plane Polynomial Module
open scoped Polynomial.Bivariate
theorem slope : Slope θ := by constructor <;> norm_num [θ]
theorem jet_charge {G : ℚ} (hg : 0 ≤ G) : G ≤ jetDegree G*a θ := by
  norm_num [jetDegree,val,Certificate.rat,unit,a,θ]
  linarith only [hg]
theorem low_charge {G : ℚ} (hg : 0 ≤ G) : 2*G/θ ≤ lowDegree G := by
  apply le_max_of_le_right
  norm_num [val,Certificate.rat,unit,θ]
  linarith only [hg]
theorem inv_charge {G r v : ℚ} (hg : 0 ≤ G) :
    G/(2*a θ)+((1+v)/2)/r ≤ invDegree G r v := by
  apply le_max_of_le_right
  apply le_max_of_le_right
  rw [show (1+v)/2/r = (1+v)/(2*r) by ring]
  apply add_le_add_left
  norm_num [val,Certificate.rat,unit,a,θ]
  linarith only [hg]
def Sheet.Reads (C : Sheet) (P : Phase) (x y j : ℚ) :=
  ∀ D, Room θ x y j D → C.Span P (val 101000000*D)
variable {P : Phase} {C : Sheet} {G x y j d t r v E : ℚ} {z : Entry}
theorem Sheet.reads_of_projection {k L : Type*} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] {α β : L} {F : k[X][Y]}
    (hp : Prime F) (hF : aevalAeval α β F = 0) (hy : 0 < F.natDegree)
    (hgen : Algebra.adjoin k ({α,β} : Set L) = ⊤)
    (he : ∀ (D : ℚ) (l w : ℕ), (l : ℚ) ≤ D → (w : ℚ) ≤ θ*D →
      support k α β l w = ⊤ → C.Span P (val 101000000*D)) :
    C.Reads P (total F) F.natDegree (finrank k L) := by
  intro D hr
  obtain ⟨l,w,hl,hw,hs⟩ := hr.span hp hF hy hgen
  exact he D l w hl hw hs
theorem Sheet.Reads.proper (h : C.Reads P x y j)
    (hp : Proper x y d t j) (hb : 2 ≤ y ∨ 4 ≤ x)
    (hg : curveFee θ x y d t ≤ G) : C.Span P (val 101000000*jetDegree G) := by
  have hf := (hp.large slope).trans hg
  have h₀ := hp.vertical.trans ((slope.le_fee hp.xy).trans hf)
  exact h _ (hp.room slope hb (hg.trans (jet_charge (by linarith only [h₀]))))
theorem Sheet.Reads.invariant (h : C.Reads P x y j)
    (hxy : y ≤ x) (hy : 1 ≤ y) (hr : 0 < r) (ht : 0 ≤ t)
    (ht' : t+x ≤ area x y) (hG : z.G = fee θ x y + θ*t/2)
    (hj : j*r ≤ z.G) (hg : z.G ≤ G)
    (hv : 0 ≤ v) (hv' : 1+val 119700000*G ≤ v^2) :
    C.Span P (val 101000000*invDegree G r v) := by
  have h₀ : 0 ≤ z.G := by
    linarith only [hG,hy,slope.le_fee hxy,mul_nonneg θ_pos.le ht]
  have h₁ := h₀.trans hg
  have h₂ : 1+θ*z.G/a θ ≤ v^2 := by
    apply le_trans _ hv'
    have h₃ : θ/a θ ≤ val 119700000 := by norm_num [a,θ,val,unit,Certificate.rat]
    rw [mul_comm θ, mul_div_assoc, mul_comm (val 119700000)]
    exact add_le_add le_rfl (mul_le_mul hg h₃ (div_nonneg θ_pos.le slope.ap.le) h₁)
  have h₄ : 1 ≤ v := by
    by_contra! hvlt
    linarith only [hv',mul_nonneg (val_nn 119700000) h₁,
      mul_pos (sub_pos.mpr hvlt) (show 0 < 1+v by linarith only [hv])]
  obtain ⟨ha,hb⟩ := slope.ratio_sqrt h₄ h₂
  apply h
  apply slope.invariant hxy hy hr ht ht' hG hj ha hb
  · exact (hg.trans (jet_charge h₁)).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) slope.ap.le)
  · apply (div_le_iff₀ hr).mp
    exact le_max_of_le_right (le_max_left _ _)
  · apply le_trans _ (inv_charge h₁)
    exact add_le_add (div_le_div_of_nonneg_right hg (mul_nonneg (by norm_num) slope.ap.le)) le_rfl
end Iris71.Dual
end

/- IrisSheetCut -/
section
namespace Iris71.Dual
open Plane Census Finset
variable {P : Phase} {C : Sheet} {g h d d' b a₁ j n H H' : ℚ}
theorem Sheet.PlaneCharge.mono (hc : C.PlaneCharge P d h) (hd : d ≤ d') :
    C.PlaneCharge P d' h := by
  intro x hx hh ht
  apply hc x hx _ ht
  exact (mul_le_mul_of_nonneg_left hd hx).trans
    (hh.trans (reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))))
theorem Sheet.PlaneCharge.sum {ι : Type*} {I : Finset ι} {s : ι → Sheet}
    (hs : ∀ i ∈ I, (s i).PlaneCharge P d h)
    (hn : C.N ≤ ∑ i ∈ I, (s i).N)
    (hm : (∑ i ∈ I, (s i).mass) ≤ C.mass) : C.PlaneCharge P d h := by
  intro x hx hh ht
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hx) scale_pos.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm p_pos.le)
  rw [mul_sum,sum_mul,mul_sum]
  exact sum_le_sum fun i hi => hs i hi x hx hh ht
theorem accidental (hg : 1 ≤ g) (ha : a₁ ≤ 397000)
    (hn : 0 ≤ n) (hn' : 57/10000*n ≤ g)
    (hH : H' ≤ 1720000)
    (hq : p*j ≤ (g+1)*H'/θ+a₁*n) : j ≤ g/θ := by
  have h₀ := mul_le_mul_of_nonneg_left hH (show 0 ≤ g+1 by linarith only [hg])
  have h₁ := mul_le_mul_of_nonneg_right ha hn
  norm_num [θ,p] at hq ⊢
  linarith only [hg,hn',hq,h₀,h₁]
theorem outside {x : ℚ} (hg : 1 ≤ g) (hh : g/2 ≤ h) (ha : a₁ ≤ 397000)
    (hb : 2*a θ*b ≤ 4*B*h) (hH : 0 ≤ H) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hd : x*(val 101000000*(g/θ)) ≤ 10/89) (ht : x*(8*h) ≤ 1) :
    x*((g+1)/θ*p*H+(p*b+a₁)*n) ≤ p*(H+B*n) := by
  have h₀ : x*((g+1)/θ) ≤ 1 := by
    have he := mul_le_mul_of_nonneg_left hg hx
    norm_num [θ,val,unit,Certificate.rat] at hd ⊢
    linarith only [he,hd]
  have h₁ : p*b+a₁ ≤ 8*h*p*B := by
    norm_num [a,θ,B,p] at hb ⊢
    linarith only [hg,hh,hb,ha]
  have h₂ : x*(p*b+a₁) ≤ p*B := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hx,
      mul_le_mul_of_nonneg_right ht (mul_nonneg p_pos.le B_pos.le)]
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg p_pos.le hH),
    mul_le_mul_of_nonneg_right h₂ hn]
theorem Sheet.outside_charge (hg : 1 ≤ g) (hh : g/2 ≤ h)
    (ha : a₁ ≤ 397000) (hb : 2*a θ*b ≤ 4*B*h)
    (hq : C.N*scale ≤ (g+1)/θ*p*C.H+(p*b+a₁)*C.n) :
    C.PlaneCharge P (val 101000000*(g/θ)) h := by
  intro x hx hd ht
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hq hx)
  exact outside hg hh ha hb C.height C.degree hx (hd.trans (min_le_left _ _)) ht
theorem Sheet.scalar_charge (hg : 0 < g)
    (hs : C.Span P (val 101000000*(g/θ))) :
    C.PlaneCharge P (val 101000000*(g/θ)) h :=
  hs.charge (mul_pos (val_pos (by decide)) (div_pos hg θ_pos))
theorem Sheet.accidental_charge (hg : 1 ≤ g) (ha : a₁ ≤ 397000)
    (hn : 0 ≤ n) (hn' : 57/10000*n ≤ g) (hH : H' ≤ 1720000)
    (hq : p*j ≤ (g+1)*H'/θ+a₁*n) (hs : C.Span P (val 101000000*j)) :
    C.PlaneCharge P (val 101000000*(g/θ)) h :=
  scalar_charge (by linarith only [hg]) (hs.mono (mul_le_mul_of_nonneg_left
    (accidental hg ha hn hn' hH hq) (val_nn _)))
end Iris71.Dual
end

/- IrisAway -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Dual
open Plane Census
def awayDegree (g : ℚ) := val 101000000*(g/θ)
def awayRate (x : ℚ) := min 1 (800000*x)
variable {x g h a₁ b H n N j : ℚ} {P : Phase}
theorem away_one (hg : 1 ≤ g) : 1 ≤ awayDegree g := by
  norm_num [awayDegree,val,unit,Certificate.rat,θ]
  linarith only [hg]
theorem away_low (hg : 1 ≤ g) (hx : 0 ≤ x)
    (hd : x*awayDegree g ≤ reciprocal (P.L*awayDegree g)) : 7*x ≤ awayRate x := by
  have hh := (mul_le_mul_of_nonneg_left (away_one hg) hx).trans (hd.trans (min_le_left _ _))
  exact le_min (by linarith only [hh]) (by linarith only [hx])
theorem away_accident (hg : 1 ≤ g) (ha : a₁ ≤ 1000000) (hn : 0 ≤ n) (hn' : 57/10000*n ≤ g)
    (hH : H ≤ 3490000) (hq : p*j ≤ (g+1)*H/θ+a₁*n) : j ≤ awayDegree g := by
  have h₀ := mul_le_mul_of_nonneg_left hH (show 0 ≤ g+1 by linarith only [hg])
  have h₁ := mul_le_mul_of_nonneg_right ha hn
  norm_num [θ,p,awayDegree,val,unit,Certificate.rat] at hq ⊢
  linarith only [hg,hn',hq,h₀,h₁]
theorem away_slope (hg : 1 ≤ g) (hu : awayDegree g ≤ 3252) (hx : 0 ≤ x)
    (hd : x*awayDegree g ≤ reciprocal (P.L*awayDegree g)) :
    x*((g+1)/θ) ≤ awayRate x := by
  have he := mul_le_mul_of_nonneg_left hg hx
  have hh := hd.trans (min_le_left _ _)
  have hh' := mul_le_mul_of_nonneg_left hu hx
  norm_num [θ,awayDegree,val,unit,Certificate.rat] at hh hh' ⊢
  exact le_min (by linarith only [hh,he]) (by linarith only [hh',he,hx])
theorem away_cost (hg : 1 ≤ g) (hu : awayDegree g ≤ 3252) (hh : g/2 ≤ h)
    (ha : a₁ ≤ 1000000) (hb : 2*a θ*b ≤ 4*B*h) (hH : 0 ≤ H) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hd : x*awayDegree g ≤ reciprocal (P.L*awayDegree g)) (ht : x*(8*h) ≤ 1)
    (hc : N ≤ (g+1)/θ*H+(p*b+a₁)*n) :
    x*N ≤ awayRate x*H+(p*B+x)*n := by
  have h₁ : p*b+a₁ ≤ 8*h*p*B := by
    norm_num [a,θ,B,p] at hb ⊢
    linarith only [hg,hh,hb,ha]
  have h₂ : x*(p*b+a₁) ≤ p*B+x := by
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ hx,
      mul_le_mul_of_nonneg_right ht (mul_nonneg p_pos.le B_pos.le)]
  linarith only [mul_le_mul_of_nonneg_left hc hx,
    mul_le_mul_of_nonneg_right (away_slope hg hu hx hd) hH,mul_le_mul_of_nonneg_right h₂ hn]
theorem away_scalar (hg : 1 ≤ g) (hu : awayDegree g ≤ 3252)
    (hL : P.L ≤ 72936) (hH : 0 ≤ H) (hn : 0 ≤ N)
    (hx : 0 ≤ x) (hd : x*awayDegree g ≤ reciprocal (P.L*awayDegree g))
    (hc : reciprocal (P.L*awayDegree g)*N ≤ awayDegree g*H) :
    x*N ≤ awayRate x*H := by
  rw [awayRate,min_mul_of_nonneg _ _ hH]
  apply le_min
  · apply le_of_mul_le_mul_left _ (show 0 < awayDegree g by linarith only [away_one hg])
    linarith only [hc,mul_le_mul_of_nonneg_right hd hn]
  have h₀ := Geo.price_ceiling hL hu
  have hr : 0 < reciprocal (P.L*awayDegree g) := by linarith only [h₀,away_one hg]
  have hh : N ≤ 800000*H := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hc,mul_le_mul_of_nonneg_right h₀ hH]
  linarith only [mul_le_mul_of_nonneg_left hh hx]
end Iris71.Dual
end
end

/- AtlasPlaneAPI71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
def planeVar : Fin 4 → Fin 5 := Fin.succAbove 2
def planeIdeal (P : Ideal R) : Ideal (MvPolynomial (Fin 4) Ω) :=
  P.comap (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
def planeX (F : R) := wt (jetF slots) F
def planeY (F : R) := degreeOf 1 F
def planeA (F : R) := degreeOf 3 F
def planeB (F : R) := degreeOf 4 F
structure PlaneLaw (P : Ideal R) (F : R) (d : ℕ) : Prop where
  irreducible : Irreducible F
  free : degreeOf 2 F = 0
  test : ∀ Q : R, degreeOf 2 Q = 0 → (Q ∈ P ↔ F ∣ Q)
  pos : 0 < d
  value : mixed P [varied Ω (MvPolynomial.X 0 : R), S,T] = (d:ℚ) * planeY F
  total : mixed P [frame 1 1,S,T] = (d:ℚ) * planeX F
  first : mixed P [frame 1 1,frame 1 1,S] = (d:ℚ) * planeB F
  second : mixed P [frame 1 1,frame 1 1,T] = (d:ℚ) * planeA F
theorem PlaneLaw.mem (q : PlaneLaw P F d) : F ∈ P := (q.test F q.free).mpr dvd_rfl
theorem PlaneLaw.prime (q : PlaneLaw P F d) : Prime F := q.irreducible.prime
theorem PlaneLaw.index (q : PlaneLaw P F d) : wt (idxF slots) F = planeY F := by
  have h₂ : degreeOf 2 F ≤ 0 := q.free.le
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    change m 1 + 2*m 2 ≤ degreeOf 1 F
    rw [Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₂ m hm)]
    exact degreeOf_le_iff.mp le_rfl m hm
  · apply degreeOf_le_iff.mpr
    intro m hm
    have ht := Finset.le_sup (f:=idxF slots) hm
    exact le_trans (Nat.le_add_right (m 1) (2*m 2)) ht
end Iris71.Geo
end
end
end
