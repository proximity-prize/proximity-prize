-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.SliceRegularity
import ProximityPrize.SubmissionLower.SliceEmbeddings
import ProximityPrize.SubmissionLower.SliceMarkLift
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
namespace K1_14_2_4_3
noncomputable section
open K1_14 K1_14_2_4 MvPolynomial
open scoped TensorProduct
theorem finrank_box_le_extended {n : ℕ} (J : Ideal (SourceRing n)) (u v : ℕ) :
    Module.finrank FX (quotientBidegreeLE J u v) ≤
      Module.finrank (SliceField n) (box J u v) := by
  classical
  let E := SliceField n
  let R := SourceRing n
  let e₀ : E ⊗[FX] R ≃ₐ[E] SliceAmbient n :=
    MvPolynomial.algebraTensorAlgEquiv FX E
  let i : R →+* E ⊗[FX] R :=
    (Algebra.TensorProduct.includeRight (A := E) (R := FX)).toRingHom
  have hmap : e₀.toAlgHom.toRingHom.comp i = MvPolynomial.map (algebraMap FX E) := by
    apply RingHom.ext
    intro p
    change e₀ (1 ⊗ₜ[FX] p) = MvPolynomial.map (algebraMap FX E) p
    simpa only [e₀, one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul FX E 1 p
  let I := J.map i
  have hI : extendedIdeal J = I.map e₀.toAlgHom.toRingHom := by
    change extendedIdeal J = (J.map i).map e₀.toAlgHom.toRingHom
    rw [Ideal.map_map i e₀.toAlgHom.toRingHom, hmap]
  let e₁ : ((E ⊗[FX] R) ⧸ I) ≃ₐ[E] ExtendedRing J :=
    Ideal.quotientEquivAlg I (extendedIdeal J) e₀ hI
  let e : E ⊗[FX] (R ⧸ J) ≃ₐ[E] ExtendedRing J :=
    (Algebra.TensorProduct.tensorQuotientEquiv E R E J).trans e₁
  have he₁ (c : E) (p : R) :
      e₁ (Ideal.Quotient.mk I (c ⊗ₜ[FX] p)) =
        c • Ideal.Quotient.mk (extendedIdeal J) (MvPolynomial.map (algebraMap FX E) p) := by
    change Ideal.Quotient.mk (extendedIdeal J) (e₀ (c ⊗ₜ[FX] p)) = _
    rw [show e₀ (c ⊗ₜ[FX] p) = c • MvPolynomial.map (algebraMap FX E) p from
      MvPolynomial.algebraTensorAlgEquiv_tmul FX E c p]
    exact (Ideal.Quotient.mkₐ E (extendedIdeal J)).toLinearMap.map_smul c _
  let T := quotientBidegreeLE J u v
  let f : E ⊗[FX] T →ₗ[E] ExtendedRing J :=
    e.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor E E T.subtype)
  have hf : Function.Injective f := e.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := E) T.subtype Subtype.val_injective)
  have hbox (z : E ⊗[FX] T) : f z ∈ box J u v := by
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
        obtain ⟨p, hp, hp'⟩ := mem_quotientBidegreeLE.mp x.property
        have hm : MvPolynomial.map (algebraMap FX E) p ∈ restrictBidegree (Fin n) E u v :=
          mem_restrictBidegree.mpr fun m hm =>
            mem_restrictBidegree.mp hp m (MvPolynomial.support_map_subset _ _ hm)
        change e (c ⊗ₜ[FX] (x : R ⧸ J)) ∈ box J u v
        rw [← hp']
        change e₁ (Ideal.Quotient.mk I (c ⊗ₜ[FX] p)) ∈ box J u v
        rw [he₁ c p]
        exact (box J u v).smul_mem c (mem_quotientBidegreeLE.mpr ⟨_, hm, rfl⟩)
    | add x y hx hy =>
        rw [map_add]
        exact (box J u v).add_mem hx hy
  rw [← Module.finrank_baseChange (R := E) (S := FX) (M' := T)]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := f.codRestrict (box J u v) hbox) (fun x y h => hf (congrArg Subtype.val h))
private theorem box_mono {n : ℕ} {J : Ideal (SourceRing n)} {x : ExtendedRing J}
    {u v u' v' : ℕ} (hu : u ≤ u') (hv : v ≤ v') (hx : x ∈ box J u v) :
    x ∈ box J u' v' := by
  obtain ⟨p, hp, rfl⟩ := mem_quotientBidegreeLE.mp hx
  exact mem_quotientBidegreeLE.mpr ⟨p, mem_restrictBidegree_mono hp hu hv, rfl⟩
theorem strict_of_boundaryRegular {n : ℕ} {J : Ideal (SourceRing n)} {q : SliceAmbient n}
    {du dv : ℕ} (h : BoundaryRegular J q du dv) :
    ∃ N : ℕ, ∀ u v : ℕ, N ≤ u → N ≤ v →
      ∀ x : ExtendedRing J, cutClass J q * x ∈ box J (u + du) (v + dv) → x ∈ box J u v := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  intro u v hu hv x hqx
  have shrink_u (s r : ℕ) (hx : x ∈ box J (u + r) (v + s)) :
      x ∈ box J u (v + s) := by
    induction r with
    | zero => exact hx
    | succ r ih =>
        apply ih
        apply (hN (u + r) (v + s) (by omega) (by omega)).1 x hx
        exact box_mono (by omega) (by omega) hqx
  have shrink_v (s : ℕ) (hx : x ∈ box J u (v + s)) : x ∈ box J u v := by
    induction s with
    | zero => exact hx
    | succ s ih =>
        apply ih
        apply (hN u (v + s) hu (by omega)).2 x hx
        exact box_mono le_rfl (by omega) hqx
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := extendedIdeal J) x
  let r := p.support.sup (fun m => m none)
  let s := p.support.sup (fun m => m.some.degree)
  have hpbox : p ∈ restrictBidegree (Fin n) (SliceField n) (u + r) (v + s) := by
    refine mem_restrictBidegree.mpr fun m hm => ⟨?_, ?_⟩
    · exact (Finset.le_sup (f := fun m => m none) hm).trans (Nat.le_add_left _ _)
    · exact (Finset.le_sup (f := fun m => m.some.degree) hm).trans (Nat.le_add_left _ _)
  exact shrink_v s (shrink_u s r (mem_quotientBidegreeLE.mpr ⟨p, hpbox, hp⟩))
theorem finrank_box_step {n : ℕ} (J : Ideal (SourceRing n)) (q : SliceAmbient n)
    (u v u' v' : ℕ) [Module.Finite (SliceField n) (SectionRing J q)]
    (h : ∀ x : ExtendedRing J, cutClass J q * x ∈ box J u' v' → x ∈ box J u v) :
    Module.finrank (SliceField n) (box J u' v') ≤
      Module.finrank (SliceField n) (box J u v) +
        Module.finrank (SliceField n) (SectionRing J q) := by
  let T := box J u' v'
  let π : T →ₗ[SliceField n] SectionRing J q :=
    (Ideal.Quotient.factorₐ (SliceField n)
      (le_sup_left : extendedIdeal J ≤ extendedIdeal J ⊔ Ideal.span {q})).toLinearMap.domRestrict T
  let ι : LinearMap.ker π →ₗ[SliceField n] ExtendedRing J :=
    T.subtype.comp (LinearMap.ker π).subtype
  let μ : box J u v →ₗ[SliceField n] ExtendedRing J :=
    (LinearMap.mulLeft (SliceField n) (cutClass J q)).domRestrict _
  have hk : LinearMap.range ι ≤ LinearMap.range μ := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := extendedIdeal J) z.1.1
    have hz := LinearMap.mem_ker.mp z.2
    change Ideal.Quotient.factor (le_sup_left :
      extendedIdeal J ≤ extendedIdeal J ⊔ Ideal.span {q}) z.1.1 = 0 at hz
    rw [← hp] at hz
    have hm : p ∈ extendedIdeal J ⊔ Ideal.span {q} :=
      Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hm
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ht
    have he : cutClass J q * cutClass J r = z.1.1 := by
      rw [← hp, ← hst, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hs, zero_add, map_mul]
    have hr : cutClass J r ∈ box J u v := h _ (he.symm ▸ z.1.2)
    exact ⟨⟨cutClass J r, hr⟩, he⟩
  have hi : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hker : Module.finrank (SliceField n) (LinearMap.ker π) ≤
      Module.finrank (SliceField n) (box J u v) :=
    (LinearMap.finrank_range_of_inj hi).symm.le.trans
      ((Submodule.finrank_mono hk).trans μ.finrank_range_le)
  have hrange := Submodule.finrank_le (LinearMap.range π)
  have hrank := π.finrank_range_add_finrank_ker
  change _ + _ = Module.finrank (SliceField n) (box J u' v') at hrank
  omega
end
end K1_14_2_4_3
end
section
set_option autoImplicit false
namespace K1_14_2_4_3_1
noncomputable section
open K1_14 K1_14_2_4 MvPolynomial
abbrev HomVar (n : ℕ) := Option (Fin n) ⊕ Bool
abbrev HomRing (n : ℕ) (k : Type) [CommRing k] := MvPolynomial (HomVar n) k
def pad {n : ℕ} (side : Bool) : HomVar n := .inr side
def group {n : ℕ} : HomVar n → Bool
  | .inl none => false
  | .inl (some _) => true
  | .inr side => side
def unitDegree (side : Bool) : ℕ × ℕ := if side then (0, 1) else (1, 0)
def biWeight (n : ℕ) (i : HomVar n) : ℕ × ℕ := unitDegree (group i)
def paramWeight (n : ℕ) (i : HomVar n) : ℕ := (biWeight n i).2
def paramVar {n : ℕ} : Option (Fin n) → HomVar n
  | none => pad true
  | some j => .inl (some j)
abbrev Bihomogeneous {n : ℕ} {k : Type} [CommRing k]
    (p : HomRing n k) (d : ℕ × ℕ) : Prop :=
  p.IsWeightedHomogeneous (biWeight n) d
def dehom {n : ℕ} {k : Type} [CommRing k] :
    HomRing n k →ₐ[k] MvPolynomial (Option (Fin n)) k :=
  aeval (Sum.elim MvPolynomial.X fun _ => 1)
def dehomClass {n : ℕ} {k : Type} [CommRing k]
    (I : Ideal (MvPolynomial (Option (Fin n)) k)) :
    HomRing n k →ₐ[k] (MvPolynomial (Option (Fin n)) k ⧸ I) :=
  (Ideal.Quotient.mkₐ k I).comp dehom
def gradedEval {n : ℕ} {k : Type} [CommRing k]
    (I : Ideal (MvPolynomial (Option (Fin n)) k)) :
    HomRing n k →ₐ[k] MvPolynomial Bool (MvPolynomial (Option (Fin n)) k ⧸ I) :=
  aeval fun i => MvPolynomial.C (dehomClass I (MvPolynomial.X i)) * MvPolynomial.X (group i)
def homIdeal {n : ℕ} {k : Type} [CommRing k]
    (I : Ideal (MvPolynomial (Option (Fin n)) k)) : Ideal (HomRing n k) :=
  RingHom.ker (gradedEval I).toRingHom
def boundaryIdeal {n : ℕ} {k : Type} [CommRing k]
    (I : Ideal (MvPolynomial (Option (Fin n)) k)) (side : Bool) : Ideal (HomRing n k) :=
  homIdeal I ⊔ Ideal.span {MvPolynomial.X (pad side)}
def extendHomIdeal {n : ℕ} (I : Ideal (HomRing n FX)) : Ideal (HomRing n (SliceField n)) :=
  I.map (MvPolynomial.map (algebraMap FX (SliceField n)))
def homCut (n : ℕ) : HomRing n (SliceField n) :=
  (∑ j : Fin n, MvPolynomial.C (sliceVariable (some j)) * MvPolynomial.X (paramVar (some j))) -
    MvPolynomial.C (sliceVariable (n := n) none) * MvPolynomial.X (paramVar none)
def ParamGraded {n : ℕ} {k : Type} [CommRing k] (I : Ideal (HomRing n k)) : Prop :=
  ∀ p ∈ I, ∀ v : ℕ, weightedHomogeneousComponent (paramWeight n) v p ∈ I
end
end K1_14_2_4_3_1
end
section
set_option autoImplicit false
namespace K1_14_2_4_3_1
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3 MvPolynomial
open scoped TensorProduct
set_option maxHeartbeats 600000 in
private theorem homIdeal_map {n : ℕ} {k E : Type} [Field k] [Field E]
    [Algebra k E] [Module.Flat k E]
    (J : Ideal (MvPolynomial (Option (Fin n)) k)) :
    homIdeal (J.map (MvPolynomial.map (algebraMap k E))) =
      (homIdeal J).map (MvPolynomial.map (algebraMap k E)) := by
  classical
  let R := MvPolynomial (Option (Fin n)) k
  let R' := MvPolynomial (Option (Fin n)) E
  let h : R →+* R' := MvPolynomial.map (algebraMap k E)
  let J' := J.map h
  let A := R ⧸ J
  let B := R' ⧸ J'
  let er : E ⊗[k] R ≃ₐ[E] R' := MvPolynomial.algebraTensorAlgEquiv k E
  let ir : R →+* E ⊗[k] R :=
    (Algebra.TensorProduct.includeRight (A := E) (R := k)).toRingHom
  have hir : er.toAlgHom.toRingHom.comp ir = h := by
    apply RingHom.ext
    intro p
    change er (1 ⊗ₜ[k] p) = h p
    simpa only [er, h, one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul k E 1 p
  have hI : J' = (J.map ir).map er.toAlgHom.toRingHom := by
    rw [Ideal.map_map, hir]
  let e₁ : ((E ⊗[k] R) ⧸ J.map ir) ≃ₐ[E] B :=
    Ideal.quotientEquivAlg (J.map ir) J' er hI
  let ec : E ⊗[k] A ≃ₐ[E] B :=
    (Algebra.TensorProduct.tensorQuotientEquiv E R E J).trans e₁
  have hec (p : R) :
      ec (1 ⊗ₜ[k] Ideal.Quotient.mk J p) = Ideal.Quotient.mk J' (h p) := by
    change Ideal.Quotient.mk J' (er (1 ⊗ₜ[k] p)) = _
    exact congrArg (Ideal.Quotient.mk J') (DFunLike.congr_fun hir p)
  let j : A →ₐ[k] B :=
    (ec.toAlgHom.restrictScalars k).comp (Algebra.TensorProduct.includeRight (A := E))
  let hₐ : HomRing n k →ₐ[k] HomRing n E :=
    MvPolynomial.mapAlgHom (Algebra.ofId k E)
  let f : HomRing n k →ₐ[k] MvPolynomial Bool A := gradedEval J
  let f' : HomRing n E →ₐ[E] MvPolynomial Bool B := gradedEval J'
  have hj : (MvPolynomial.mapAlgHom (σ := Bool) j).comp f =
      (f'.restrictScalars k).comp hₐ := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl i =>
        simp only [AlgHom.comp_apply, f, f', gradedEval, aeval_X, dehomClass, dehom,
          Sum.elim_inl, Ideal.Quotient.mkₐ_eq_mk, mapAlgHom_apply, hₐ, Algebra.toRingHom_ofId,
          MvPolynomial.map_X, map_mul, MvPolynomial.map_C, AlgHom.restrictScalars_apply]
        change MvPolynomial.C (ec (1 ⊗ₜ[k] Ideal.Quotient.mk J (MvPolynomial.X i))) * _ = _
        have hX : h (MvPolynomial.X i) = (MvPolynomial.X i : R') :=
          MvPolynomial.map_X (algebraMap k E) i
        rw [hec, hX]
    | inr side =>
        simp [f, f', gradedEval, dehomClass, dehom, hₐ, mapAlgHom_apply]
  let es : E ⊗[k] HomRing n k ≃ₐ[E] HomRing n E :=
    MvPolynomial.algebraTensorAlgEquiv k E
  have hes_tmul (a : E) (p : HomRing n k) :
      es (a ⊗ₜ[k] p) = a • hₐ p := by
    change MvPolynomial.algebraTensorAlgEquiv k E (a ⊗ₜ[k] p) =
      a • MvPolynomial.map (algebraMap k E) p
    exact MvPolynomial.algebraTensorAlgEquiv_tmul k E a p
  let et : E ⊗[k] MvPolynomial Bool A ≃ₐ[E] MvPolynomial Bool B :=
    MvPolynomial.rTensorAlgEquiv.trans (MvPolynomial.mapAlgEquiv Bool ec)
  have het (a : E) (p : MvPolynomial Bool A) :
      et (a ⊗ₜ[k] p) = a • MvPolynomial.map j.toRingHom p := by
    ext d
    simp only [et, AlgEquiv.trans_apply, mapAlgEquiv_apply, coeff_map,
      coeff_rTensorAlgEquiv_tmul, Polynomial.coeff_smul]
    change ec (a ⊗ₜ[k] p.coeff d) = a • ec (1 ⊗ₜ[k] p.coeff d)
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
  let tf := Algebra.TensorProduct.map (AlgHom.id k E) f
  have hcomp : f'.toRingHom.comp es.toAlgHom.toRingHom =
      et.toAlgHom.toRingHom.comp tf.toRingHom := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a p =>
        change f' (es (a ⊗ₜ[k] p)) = et (a ⊗ₜ[k] f p)
        rw [hes_tmul, map_smul, het]
        exact congrArg (a • ·) (DFunLike.congr_fun hj p).symm
    | add x y hx hy =>
        rw [map_add, map_add, hx, hy]
  have hker : (homIdeal J').comap es.toAlgHom.toRingHom =
      (homIdeal J).map (Algebra.TensorProduct.includeRight (A := E) (R := k)).toRingHom := by
    rw [homIdeal, RingHom.comap_ker, hcomp]
    change RingHom.ker (et.toRingEquiv.toRingHom.comp tf.toRingHom) = _
    rw [RingHom.ker_equiv_comp]
    rw [← Submodule.restrictScalars_inj k]
    change LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor k E f.toLinearMap) = _
    have hk := Module.Flat.ker_lTensor_eq (R := k) k E
      (N := HomRing n k) (P := MvPolynomial Bool A) f.toLinearMap
    rw [hk]
    exact TensorProduct.AlgebraTensorModule.range_lTensor_idealMap (R := k) E k
      (RingHom.ker f.toRingHom)
  have hes : es.toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight (A := E) (R := k)).toRingHom = hₐ.toRingHom := by
    apply RingHom.ext
    intro p
    change es (1 ⊗ₜ[k] p) = hₐ p
    simpa only [one_smul] using hes_tmul 1 p
  calc
    homIdeal J' =
        ((homIdeal J').comap es.toAlgHom.toRingHom).map es.toAlgHom.toRingHom :=
      (Ideal.map_comap_of_surjective es.toAlgHom.toRingHom es.surjective _).symm
    _ = (homIdeal J).map hₐ.toRingHom := by
      rw [hker, Ideal.map_map, hes]
theorem homIdeal_extend {n : ℕ} (J : Ideal (SourceRing n)) :
    homIdeal (extendedIdeal J) = extendHomIdeal (homIdeal J) := by
  have : Module.Free FX (SliceField n) := Module.Free.of_divisionRing FX (SliceField n)
  have : Module.Flat FX (SliceField n) := Module.Flat.of_free
  exact homIdeal_map (k := FX) (E := SliceField n) J
end
end K1_14_2_4_3_1
end
section
set_option autoImplicit false
namespace K1_14_2_4_3_1
noncomputable section
open MvPolynomial
private theorem weight_param {n : ℕ} (d : HomVar n →₀ ℕ) :
    Finsupp.weight (paramWeight n) d = ∑ i : Option (Fin n), d (paramVar i) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Fintype.sum_option,
    paramWeight, biWeight, unitDegree, group, paramVar, pad, Nat.add_comm]
private theorem bound_one_generator {n : ℕ} {k : Type} [Field k]
    (I : Ideal (HomRing n k)) (hI : ParamGraded I) (g : HomRing n k)
    (hg : ∀ i : Option (Fin n), ∃ e : ℕ, MvPolynomial.X (paramVar i) ^ e * g ∈ I) :
    ∃ B : ℕ, ∀ (v : ℕ) (a : HomRing n k), B ≤ v →
      weightedHomogeneousComponent (paramWeight n) v (a * g) ∈ I := by
  classical
  choose e he using hg
  refine ⟨(∑ i, e i) + weightedTotalDegree (paramWeight n) g + 1, ?_⟩
  intro v a hv
  induction a using MvPolynomial.induction_on' with
  | monomial d c =>
      by_cases hd : ∃ i, e i ≤ d (paramVar i)
      · obtain ⟨i, hi⟩ := hd
        have hsingle : Finsupp.single (paramVar i) (e i) ≤ d :=
          Finsupp.single_le_iff.mpr hi
        have hfactor : monomial d c =
            monomial (d - Finsupp.single (paramVar i) (e i)) c *
              MvPolynomial.X (paramVar i) ^ e i := by
          rw [← monomial_add_single, tsub_add_cancel_of_le hsingle]
        apply hI
        rw [hfactor, mul_assoc]
        exact I.mul_mem_left _ (he i)
      · by_cases hc : c = 0
        · simp [hc]
        have hw : Finsupp.weight (paramWeight n) d ≤ ∑ i, e i := by
          rw [weight_param]
          exact Finset.sum_le_sum fun i _ => Nat.le_of_lt (Nat.lt_of_not_ge (fun hi => hd ⟨i, hi⟩))
        have hdeg : weightedTotalDegree (paramWeight n) (monomial d c * g) < v := by
          apply (weightedTotalDegree_mul_le _ _ _).trans_lt
          rw [weightedTotalDegree_monomial _ _ _ hc]
          omega
        rw [weightedHomogeneousComponent_eq_zero v _ hdeg]
        exact I.zero_mem
  | add a b ha hb =>
      rw [add_mul, map_add]
      exact I.add_mem ha hb
theorem large_parameter_degree {n : ℕ} {k : Type} [Field k]
    (I : Ideal (HomRing n k)) (q : HomRing n k) (hI : ParamGraded I)
    (hlocal : ∀ p : HomRing n k, q * p ∈ I →
      ∀ i : Option (Fin n), ∃ e : ℕ, MvPolynomial.X (paramVar i) ^ e * p ∈ I) :
    ∃ N : ℕ, ∀ (v : ℕ) (p : HomRing n k), N ≤ v →
      p.IsWeightedHomogeneous (paramWeight n) v → q * p ∈ I → p ∈ I := by
  classical
  let T := I.colon (Ideal.span {q})
  obtain ⟨s, hs⟩ := T.fg_of_isNoetherianRing
  have hgen (g : s) :
      ∃ B : ℕ, ∀ (v : ℕ) (a : HomRing n k), B ≤ v →
        weightedHomogeneousComponent (paramWeight n) v (a * (g : HomRing n k)) ∈ I := by
    apply bound_one_generator I hI
    apply hlocal
    rw [mul_comm, ← Ideal.mem_colon_span_singleton]
    change (g : HomRing n k) ∈ T
    rw [← hs]
    exact Submodule.subset_span g.property
  choose B hB using hgen
  refine ⟨s.attach.sup B, ?_⟩
  intro v p hv hhom hqp
  have hp : p ∈ Submodule.span (HomRing n k) (s : Set (HomRing n k)) := by
    change p ∈ Ideal.span (s : Set (HomRing n k))
    rw [hs]
    apply Ideal.mem_colon_span_singleton.mpr
    simpa only [mul_comm] using hqp
  have H : ∀ a : HomRing n k, weightedHomogeneousComponent (paramWeight n) v (a * p) ∈ I := by
    refine Submodule.span_induction (p := fun y _ => ∀ a : HomRing n k,
      weightedHomogeneousComponent (paramWeight n) v (a * y) ∈ I) ?_ ?_ ?_ ?_ hp
    · intro g hg a
      let i : s := ⟨g, hg⟩
      exact hB i v a ((Finset.le_sup (f := B) (s.mem_attach i)).trans hv)
    · intro a
      simp
    · intro x y _ _ hx hy a
      rw [mul_add, map_add]
      exact I.add_mem (hx a) (hy a)
    · intro r x _ hx a
      simpa only [smul_eq_mul, mul_assoc] using hx (a * r)
  rw [← weightedHomogeneousComponent_eq_self hhom]
  simpa only [one_mul] using H 1
end
end K1_14_2_4_3_1
end
section
set_option autoImplicit false
namespace K1_14_2_4_3
noncomputable section
open K1_14 K1_14_2_4 MvPolynomial
open scoped Polynomial
def c1 : Prop :=
  ∀ (n : ℕ) (J : Ideal (SourceRing n)), J.IsPrime →
    (affineHilbertPolynomial J).natDegree = 1 →
    BoundaryRegular J (parameterCut n) 0 1
def c2 : Prop :=
  ∀ (n : ℕ) (J : Ideal (SourceRing n)), J.IsPrime →
    (affineHilbertPolynomial J).natDegree = 1 →
    BoundaryRegular J (ordinateCut n) 1 0
private theorem iterate_le (f : ℕ → ℕ) (d N m : ℕ)
    (h : ∀ i : ℕ, N ≤ i → f (i + 1) ≤ f i + d) :
    f (N + m) ≤ f N + m * d := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [← Nat.add_assoc, Nat.succ_mul]
      exact (h (N + m) (Nat.le_add_right _ _)).trans (by omega)
set_option maxHeartbeats 600000 in
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_4.c3 := by
  intro n a b Dparam Dy ha hb J hJ hdim hslice
  obtain ⟨N₁, h₁⟩ := strict_of_boundaryRegular (h1 n J hJ hdim)
  obtain ⟨N₂, h₂⟩ := strict_of_boundaryRegular (h2 n J hJ hdim)
  let N₀ := max N₁ N₂
  let F (u v : ℕ) := Module.finrank (SliceField n) (box J u v)
  let H (N : ℕ) := F (a * N) (b * N)
  let d := b * Dparam + a * Dy
  let _ : Module.Finite (SliceField n) (SectionRing J (parameterCut n)) := hslice.parameter_finite
  let _ : Module.Finite (SliceField n) (SectionRing J (ordinateCut n)) := hslice.ordinate_finite
  have hstep (N : ℕ) (hN : N₀ ≤ N) : H (N + 1) ≤ H N + d := by
    have hu : N₀ ≤ a * N := hN.trans (Nat.le_mul_of_pos_left N ha)
    have hv : N₀ ≤ b * N := hN.trans (Nat.le_mul_of_pos_left N hb)
    have hp (v : ℕ) (hv' : b * N ≤ v) : F (a * N) (v + 1) ≤ F (a * N) v + Dparam :=
      (finrank_box_step J (parameterCut n) (a * N) v (a * N) (v + 1)
        (h₁ _ _ ((le_max_left _ _).trans hu) ((le_max_left _ _).trans (hv.trans hv')))).trans
        (Nat.add_le_add_left hslice.parameter_length _)
    have hy (u : ℕ) (hu' : a * N ≤ u) :
        F (u + 1) (b * N + b) ≤ F u (b * N + b) + Dy :=
      (finrank_box_step J (ordinateCut n) u (b * N + b) (u + 1) (b * N + b)
        (h₂ _ _ ((le_max_right _ _).trans (hu.trans hu'))
          ((le_max_right _ _).trans (hv.trans (Nat.le_add_right _ _))))).trans
        (Nat.add_le_add_left hslice.ordinate_length _)
    have hp' := iterate_le (F (a * N)) Dparam (b * N) b hp
    have hy' := iterate_le (fun u => F u (b * N + b)) Dy (a * N) a hy
    dsimp only [H, d]
    rw [Nat.mul_succ, Nat.mul_succ]
    omega
  have hlin (N : ℕ) (hN : N₀ ≤ N) : H N ≤ H N₀ + N * d := by
    have h := iterate_le H d N₀ (N - N₀) hstep
    rw [Nat.add_sub_of_le hN] at h
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
  let R : (Polynomial ℚ) := Polynomial.C (d : ℚ) * Polynomial.X + Polynomial.C (H N₀ : ℚ)
  have hR : R.natDegree ≤ 1 := Polynomial.natDegree_linear_le
  have hRcoeff : R.coeff 1 = (d : ℚ) := by
    simp [R]
  have hdim' : (affineHilbertPolynomial (linearIdeal a b J)).natDegree = 1 :=
    (natDegree_affineHilbertPolynomial_comap_bidegreeMap ha hb J).trans hdim
  have hdeg := affineDegree_le_of_eventually_affineHilbertFunction_le hdim' hR (by
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have h := (affineHilbertFunction_comap_bidegreeMap_le J a b N).trans
      ((finrank_box_le_extended J (a * N) (b * N)).trans (hlin N hN))
    change affineHilbertFunction (linearIdeal a b J) N ≤ H N₀ + N * d at h
    calc
      _ ≤ (H N₀ : ℚ) + (N : ℚ) * (d : ℚ) := by exact_mod_cast h
      _ = R.eval (N : ℚ) := by
        simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [add_comm (H N₀ : ℚ), mul_comm (N : ℚ)])
  simpa only [Nat.factorial_one, Nat.cast_one, one_mul, hRcoeff, d] using hdeg
end
end K1_14_2_4_3
end
section
set_option autoImplicit false
namespace K1_14_2_4_3_2
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3 MvPolynomial
abbrev Affine {k σ : Type*} [Field k] (J : Ideal (MvPolynomial (Option σ) k)) :=
  MvPolynomial (Option σ) k ⧸ J
abbrev filteredBox {k σ : Type*} [Field k] (J : Ideal (MvPolynomial (Option σ) k))
    (d : ℕ × ℕ) := quotientBidegreeLE J d.1 d.2
abbrev ordinate {k σ : Type*} [Field k] (J : Ideal (MvPolynomial (Option σ) k)) : Affine J :=
  Ideal.Quotient.mk J (MvPolynomial.X none)
variable {n : ℕ} (J : Ideal (SourceRing n))
abbrev CoeffPoly := MvPolynomial (Option (Fin n)) (Affine J)
def polynomialBox (d : ℕ × ℕ) : Submodule FX (CoeffPoly J) where
  carrier := {p | ∀ m, p.coeff m ∈ filteredBox J d}
  zero_mem' m := (filteredBox J d).zero_mem
  add_mem' hp hq m := (filteredBox J d).add_mem (hp m) (hq m)
  smul_mem' c p hp := by
    change ∀ m, (c • p).coeff m ∈ filteredBox J d
    intro m
    rw [MvPolynomial.coeff_smul]
    exact (filteredBox J d).smul_mem c (hp m)
def polynomialCut : CoeffPoly J := MvPolynomial.C (ordinate J) - MvPolynomial.X none
structure CoefficientTransport where
  toSlice : CoeffPoly J →ₐ[FX] ExtendedRing J
  injective_toSlice : Function.Injective toSlice
  cut_eq : toSlice (polynomialCut J) = cutClass J (ordinateCut n)
  map_box : ∀ (d : ℕ × ℕ) (p : CoeffPoly J),
    p ∈ polynomialBox J d → toSlice p ∈ box J d.1 d.2
  clear_boxes : ∀ (d e : ℕ × ℕ) (x t : ExtendedRing J),
    x ∈ box J d.1 d.2 → t ∈ box J e.1 e.2 →
      ∃ (s : SliceField n) (_ : s ≠ 0) (p q : CoeffPoly J),
        p ∈ polynomialBox J d ∧ q ∈ polynomialBox J e ∧
          toSlice p = s • x ∧ toSlice q = s • t
end
end K1_14_2_4_3_2
end
section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace K1_14_2_4_3_2
noncomputable section
open MvPolynomial
variable {k σ : Type*} [Field k]
theorem box_one (J : Ideal (MvPolynomial (Option σ) k)) (d : ℕ × ℕ) :
    (1 : Affine J) ∈ filteredBox J d := by
  refine mem_quotientBidegreeLE.mpr ⟨1, ?_, map_one _⟩
  rw [mem_restrictBidegree]
  intro m hm
  obtain rfl : m = 0 := by simpa [support_one] using hm
  simp
private theorem box_mul {J : Ideal (MvPolynomial (Option σ) k)} {d e : ℕ × ℕ}
    {x y : Affine J} (hx : x ∈ filteredBox J d) (hy : y ∈ filteredBox J e) :
    x * y ∈ filteredBox J (d + e) := by
  obtain ⟨p, hp, rfl⟩ := mem_quotientBidegreeLE.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_quotientBidegreeLE.mp hy
  exact mem_quotientBidegreeLE.mpr ⟨p * q, mul_mem_restrictBidegree hp hq, map_mul ..⟩
def rees (J : Ideal (MvPolynomial (Option σ) k)) :
    Subalgebra k (AddMonoidAlgebra (Affine J) (ℕ × ℕ)) where
  carrier := {p | ∀ d, p.coeff d ∈ filteredBox J d}
  zero_mem' d := (filteredBox J d).zero_mem
  add_mem' hx hy d := (filteredBox J d).add_mem (hx d) (hy d)
  one_mem' := by
    classical
    intro d
    change (AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra (Affine J) (ℕ × ℕ)).coeff d ∈ _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · exact box_one J d
    · exact (filteredBox J d).zero_mem
  mul_mem' {p q} hp hq := by
    classical
    intro d
    simp only [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine (filteredBox J d).sum_mem fun i _ => (filteredBox J d).sum_mem fun j _ => ?_
    split
    · rename_i h
      rw [← h]
      exact box_mul (hp i) (hq j)
    · exact (filteredBox J d).zero_mem
  algebraMap_mem' c := by
    classical
    intro d
    change (AddMonoidAlgebra.single 0 (algebraMap k (Affine J) c)).coeff d ∈ _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · change Ideal.Quotient.mk J (MvPolynomial.C c) ∈ filteredBox J d
      refine mem_quotientBidegreeLE.mpr ⟨_, mem_restrictBidegree.mpr fun m hm => ?_, rfl⟩
      obtain rfl := Finset.mem_singleton.mp (support_C_subset hm)
      simp
    · exact (filteredBox J d).zero_mem
def piece {J : Ideal (MvPolynomial (Option σ) k)} (d : ℕ × ℕ)
    (x : Affine J) (hx : x ∈ filteredBox J d) : rees J :=
  ⟨AddMonoidAlgebra.single d x, by
    classical
    intro e
    change (AddMonoidAlgebra.single d x).coeff e ∈ filteredBox J e
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · rename_i h
      subst e
      exact hx
    · exact (filteredBox J e).zero_mem⟩
variable (J : Ideal (MvPolynomial (Option σ) k))
def U : rees J := piece (1, 0) 1 (box_one J _)
def V : rees J := piece (0, 1) 1 (box_one J _)
private def variableDegree : Option σ → ℕ × ℕ
  | none => (1, 0)
  | some _ => (0, 1)
private theorem box_X (i : Option σ) : Ideal.Quotient.mk J (MvPolynomial.X i) ∈
    filteredBox J (variableDegree i) := by
  refine mem_quotientBidegreeLE.mpr ⟨MvPolynomial.X i, ?_, rfl⟩
  rw [mem_restrictBidegree]
  intro m hm
  obtain rfl : m = Finsupp.single i 1 := by simpa only [support_X, Finset.mem_singleton] using hm
  cases i <;> simp [variableDegree, Finsupp.some_single_none, Finsupp.some_single_some]
def coordinate (i : Option σ) : rees J :=
  piece (variableDegree i) (Ideal.Quotient.mk J (MvPolynomial.X i)) (box_X J i)
abbrev yGen : rees J := coordinate J none
def degreeIdeal : Ideal (rees J) := Ideal.span {U J, yGen J}
@[simp] theorem val_piece {d : ℕ × ℕ} {x : Affine J} (hx : x ∈ filteredBox J d) :
    (rees J).val (piece d x hx) = AddMonoidAlgebra.single d x := rfl
private theorem val_coord (i : Option σ) : (rees J).val (coordinate J i) =
    AddMonoidAlgebra.single (variableDegree i) (Ideal.Quotient.mk J (MvPolynomial.X i)) := rfl
private theorem val_scalar (c : k) : (rees J).val (algebraMap k (rees J) c) =
    AddMonoidAlgebra.single 0 (Ideal.Quotient.mk J (MvPolynomial.C c)) := rfl
private theorem single_pow (d : ℕ × ℕ) (x : Affine J) (a : ℕ) :
    (AddMonoidAlgebra.single d x : AddMonoidAlgebra (Affine J) (ℕ × ℕ)) ^ a =
      AddMonoidAlgebra.single (a • d) (x ^ a) := by
  induction a with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ a ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, succ_nsmul,
      pow_succ]
private theorem piece_monomial (u v : ℕ) (m : Option σ →₀ ℕ) (c : k)
    (hu : m none ≤ u) (hv : m.some.degree ≤ v) :
    ∃ (h : Ideal.Quotient.mk J (monomial m c) ∈ filteredBox J (u, v)),
      piece (u, v) (Ideal.Quotient.mk J (monomial m c)) h =
        (U J ^ (u - m none) * yGen J ^ m none) *
          (algebraMap k (rees J) c * V J ^ (v - m.some.degree) *
            m.some.prod (fun i a => coordinate J (some i) ^ a)) := by
  classical
  have hm : monomial m c ∈ restrictBidegree σ k u v := by
    exact mem_restrictBidegree.mpr fun e he => by
      obtain rfl := Finset.mem_singleton.mp (support_monomial_subset he)
      exact ⟨hu, hv⟩
  have hinj : Function.Injective (rees J).val := Subtype.val_injective
  refine ⟨mem_quotientBidegreeLE.mpr ⟨_, hm, rfl⟩, hinj ?_⟩
  simp only [Finsupp.prod, map_mul, map_pow, map_prod, val_scalar, U, V, yGen, val_coord,
    val_piece, variableDegree, single_pow, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.single_mul_single, one_pow, Prod.smul_mk, nsmul_eq_mul, mul_one, mul_zero,
    one_mul]
  congr 1
  · have hv' : (∑ i ∈ m.some.support, m (some i)) ≤ v := by
      simpa [Finsupp.degree_apply] using hv
    ext <;> simp [Finsupp.degree_apply, Prod.fst_sum, Prod.snd_sum, Nat.sub_add_cancel hu,
      Nat.sub_add_cancel hv']
  · rw [monomial_eq, Finsupp.prod_option_index _ _ (by simp) (by intros; rw [pow_add]),
      map_mul, map_mul, map_pow, Finsupp.prod, map_prod]
    simp only [map_pow]
    ac_rfl
private theorem piece_sum_support (u v : ℕ) (p : MvPolynomial (Option σ) k)
    (hp : p ∈ restrictBidegree σ k u v) (m : p.support) :
    Ideal.Quotient.mk J (monomial m.val (p.coeff m.val)) ∈ filteredBox J (u, v) :=
  (piece_monomial J u v m.val _ (mem_restrictBidegree.mp hp _ m.property).1 (mem_restrictBidegree.mp hp _ m.property).2).choose
private theorem piece_sum (u v : ℕ) (p : MvPolynomial (Option σ) k)
    (hp : p ∈ restrictBidegree σ k u v) :
    piece (u, v) (Ideal.Quotient.mk J p) (mem_quotientBidegreeLE.mpr ⟨p, hp, rfl⟩) =
      ∑ m : p.support, piece (u, v) _ (piece_sum_support J u v p hp m) := by
  classical
  apply Subtype.ext
  change (rees J).val (piece (u, v) (Ideal.Quotient.mk J p) (mem_quotientBidegreeLE.mpr ⟨p, hp, rfl⟩)) =
    (rees J).val (∑ m : p.support, piece (u, v) _ (piece_sum_support J u v p hp m))
  rw [map_sum]
  change AddMonoidAlgebra.single (u, v) (Ideal.Quotient.mk J p) =
    ∑ m : p.support, AddMonoidAlgebra.single (u, v)
      (Ideal.Quotient.mk J (monomial m.val (p.coeff m.val)))
  rw [Finset.sum_coe_sort p.support (fun m => AddMonoidAlgebra.single (u, v)
    (Ideal.Quotient.mk J (monomial m (p.coeff m))))]
  simp only [← AddMonoidAlgebra.singleAddHom_apply, ← map_sum, support_sum_monomial_coeff]
theorem piece_mem_pow (u v : ℕ) {x : Affine J} (hx : x ∈ filteredBox J (u, v)) :
    piece (u, v) x hx ∈ degreeIdeal J ^ u := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_quotientBidegreeLE.mp hx
  rw [piece_sum J u v p hp]
  refine (degreeIdeal J ^ u).sum_mem fun m _ => ?_
  rw [(piece_monomial J u v m.val _ (mem_restrictBidegree.mp hp _ m.property).1 (mem_restrictBidegree.mp hp _ m.property).2).choose_spec]
  rw [mul_comm (U J ^ (u - m.val none) * yGen J ^ m.val none)]
  apply Ideal.mul_mem_left
  have hdeg : u - m.val none + m.val none = u := Nat.sub_add_cancel
    (mem_restrictBidegree.mp hp _ m.property).1
  have htwo : (degreeIdeal J).IsTwoSided := by
    constructor
    intro a b ha
    rw [mul_comm a b]
    exact (degreeIdeal J).mul_mem_left b ha
  have hpow : degreeIdeal J ^ (u - m.val none) * degreeIdeal J ^ m.val none =
      degreeIdeal J ^ u := (@Ideal.IsTwoSided.pow_add _ _ (degreeIdeal J) htwo _ _).symm.trans
        (congrArg (fun i : ℕ => degreeIdeal J ^ i) hdeg)
  rw [← hpow]
  apply Ideal.mul_mem_mul
  · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp : U J ∈ {U J, yGen J})) _
  · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp : yGen J ∈ {U J, yGen J})) _
theorem piece_mem_span_padding (e d : ℕ × ℕ) {x : Affine J}
    (hx : x ∈ filteredBox J (e + d)) :
    piece (e + d) x hx ∈ Ideal.span {piece e 1 (box_one J e)} ↔ x ∈ filteredBox J d := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
    rw [mul_comm r] at hr
    have hc := congrArg (fun z : rees J => ((rees J).val z).coeff (e + d)) hr
    have he : ((rees J).val r).coeff d = x := by
      simpa only [map_mul, val_piece, AddMonoidAlgebra.coeff_single_mul_add, one_mul,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using hc
    rw [← he]
    exact r.property d
  · intro h
    refine Ideal.mem_span_singleton'.mpr ⟨piece d x h, ?_⟩
    rw [mul_comm (piece d x h)]
    apply (show Function.Injective (rees J).val from Subtype.val_injective)
    simp only [map_mul, val_piece, AddMonoidAlgebra.single_mul_single, one_mul]
instance reesNoetherian [Finite σ] : IsNoetherianRing (rees J) := by
  classical
  let f : MvPolynomial (Bool ⊕ Option σ) k →ₐ[k] rees J :=
    aeval (Sum.elim (fun b => if b then U J else V J) (coordinate J))
  have hU : U J ∈ f.range := ⟨MvPolynomial.X (.inl true), by simp [f]⟩
  have hV : V J ∈ f.range := ⟨MvPolynomial.X (.inl false), by simp [f]⟩
  have hcoord (i : Option σ) : coordinate J i ∈ f.range := ⟨MvPolynomial.X (.inr i), by simp [f]⟩
  have hpiece (u v : ℕ) (x : Affine J) (hx : x ∈ filteredBox J (u, v)) :
      piece (u, v) x hx ∈ f.range := by
    obtain ⟨p, hp, rfl⟩ := mem_quotientBidegreeLE.mp hx
    rw [piece_sum J u v p hp]
    refine f.range.sum_mem fun m _ => ?_
    rw [(piece_monomial J u v m.val _ (mem_restrictBidegree.mp hp _ m.property).1 (mem_restrictBidegree.mp hp _ m.property).2).choose_spec]
    refine f.range.mul_mem (f.range.mul_mem (f.range.pow_mem hU _)
      (f.range.pow_mem (hcoord none) _)) (f.range.mul_mem
      (f.range.mul_mem (f.range.algebraMap_mem _) (f.range.pow_mem hV _)) ?_)
    change (∏ i ∈ m.val.some.support, coordinate J (some i) ^ m.val.some i) ∈ f.range
    exact f.range.prod_mem (f := fun i : σ => coordinate J (some i) ^ m.val.some i)
      (fun i _ => f.range.pow_mem (hcoord (some i)) _)
  apply isNoetherianRing_of_surjective _ _ f.toRingHom
  intro p
  change p ∈ f.range
  suffices p = ∑ d : p.val.coeff.support, piece d.val (p.val.coeff d.val) (p.property d.val) by
    rw [this]
    exact f.range.sum_mem fun d _ => hpiece d.val.1 d.val.2 _ _
  apply Subtype.ext
  change (rees J).val p = (rees J).val (∑ d : p.val.coeff.support,
    piece d.val (p.val.coeff d.val) (p.property d.val))
  rw [map_sum]
  change p.val = ∑ d : p.val.coeff.support, AddMonoidAlgebra.single d.val (p.val.coeff d.val)
  rw [Finset.sum_coe_sort p.val.coeff.support
    (fun d => AddMonoidAlgebra.single d (p.val.coeff d))]
  exact (AddMonoidAlgebra.sum_coeff_single p.val).symm
end
end K1_14_2_4_3_2
end
section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace K1_14_2_4_3_2
noncomputable section
private theorem polynomial_pencil_regular {R : Type*} [CommRing R] (a b : R) (p : Polynomial R)
    (h : IsUnit a ∨ IsUnit b)
    (hp : (Polynomial.C a - Polynomial.C b * Polynomial.X) * p = 0) : p = 0 := by
  rcases h with ha | hb
  · apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_zero]
    induction n with
    | zero =>
        have he := congrArg (fun f : Polynomial R => f.coeff 0) hp
        apply ha.mul_left_inj.mp
        simpa [sub_mul, mul_assoc, mul_comm a] using he
    | succ n ih =>
        have he := congrArg (fun f : Polynomial R => f.coeff (n + 1)) hp
        apply ha.mul_left_inj.mp
        simpa [sub_mul, mul_assoc, Polynomial.coeff_X_mul, ih, mul_comm a] using he
  · obtain ⟨b', hb'⟩ := hb.exists_right_inv
    have he : Polynomial.C a - Polynomial.C b * Polynomial.X =
        Polynomial.C (-b) * (Polynomial.X - Polynomial.C (b' * a)) := by
      rw [mul_sub, ← Polynomial.C_mul, neg_mul, ← mul_assoc, hb', one_mul, Polynomial.C_neg]
      simp [sub_eq_add_neg, add_comm]
    rw [he, mul_assoc] at hp
    exact (Polynomial.monic_X_sub_C (b' * a)).mul_right_eq_zero_iff.mp
      ((IsUnit.mul_right_eq_zero (hb.neg.map Polynomial.C)).mp hp)
private theorem pencil_killed_by_power {R σ : Type*} [CommRing R] (a b s : R)
    (hs : s = a ∨ s = b) (p : MvPolynomial (Option σ) R)
    (hp : (MvPolynomial.C a - MvPolynomial.C b * MvPolynomial.X none) * p = 0) :
    ∃ j : ℕ, (MvPolynomial.C s) ^ j * p = 0 := by
  let L := Localization.Away s
  let g := MvPolynomial.map (algebraMap R L) (σ := Option σ)
  let e := MvPolynomial.optionEquivLeft L σ
  have hu : IsUnit (algebraMap R L a) ∨ IsUnit (algebraMap R L b) := by
    rcases hs with rfl | rfl
    · exact Or.inl (IsLocalization.Away.algebraMap_isUnit _)
    · exact Or.inr (IsLocalization.Away.algebraMap_isUnit _)
  have hh : e (g p) = 0 := by
    apply polynomial_pencil_regular _ _ _ (hu.imp (fun h => h.map MvPolynomial.C)
      (fun h => h.map MvPolynomial.C))
    simpa [g, e] using congrArg (fun z => e (g z)) hp
  have hzero : g p = 0 := e.injective (hh.trans (map_zero e).symm)
  let _ : Algebra (MvPolynomial (Option σ) R) (MvPolynomial (Option σ) L) :=
    MvPolynomial.algebraMvPolynomial (R := R) (S := L)
  have hz : algebraMap (MvPolynomial (Option σ) R) (MvPolynomial (Option σ) L) p = 0 := hzero
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff
    ((Submonoid.powers s).map (MvPolynomial.C (σ := Option σ)))
    (MvPolynomial (Option σ) L) p).mp hz
  obtain ⟨r, hr, he⟩ := t.property
  obtain ⟨j, rfl⟩ := hr
  refine ⟨j, ?_⟩
  rw [← map_pow (MvPolynomial.C (σ := Option σ)), he]
  exact ht
private theorem radical_annihilator {R : Type*} [CommRing R] [IsNoetherianRing R]
    (T : Submodule R R) (s : R) (hs : ∀ t ∈ T, ∃ j : ℕ, s ^ j * t = 0) :
    s ∈ T.annihilator.radical := by
  let f : Module.End R R := LinearMap.mulLeft R s
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f.iterateKer
  refine Ideal.mem_radical_iff.mpr ⟨n, Submodule.mem_annihilator.mpr fun t ht => ?_⟩
  obtain ⟨j, hj⟩ := hs t ht
  have hm : t ∈ LinearMap.ker (f ^ (n + j)) := by
    simp [LinearMap.mem_ker, f, LinearMap.pow_mulLeft, pow_add, hj]
  have he : LinearMap.ker (f ^ n) = LinearMap.ker (f ^ (n + j)) :=
    hn (n + j) (Nat.le_add_right n j)
  rw [← he] at hm
  simpa [f, LinearMap.pow_mulLeft, smul_eq_mul] using hm
theorem high_pencil {R σ : Type*} [CommRing R] [IsNoetherianRing R] [Finite σ] (a b : R) :
    ∃ N : ℕ, ∀ p ∈ (Ideal.span {MvPolynomial.C a, MvPolynomial.C b} :
      Ideal (MvPolynomial (Option σ) R)) ^ N,
      (MvPolynomial.C a - MvPolynomial.C b * MvPolynomial.X none) * p = 0 → p = 0 := by
  let Q := MvPolynomial (Option σ) R
  let I : Ideal Q := Ideal.span {MvPolynomial.C a, MvPolynomial.C b}
  let q : Q := MvPolynomial.C a - MvPolynomial.C b * MvPolynomial.X none
  let T : Submodule Q Q := LinearMap.ker (LinearMap.mulLeft Q q)
  have hi : I ≤ T.annihilator.radical := by
    apply Ideal.span_le.mpr
    intro s hs
    rcases (show s = MvPolynomial.C a ∨ s = MvPolynomial.C b from by simpa using hs) with rfl | rfl
    · exact radical_annihilator T _ fun p hp => pencil_killed_by_power a b a (Or.inl rfl) p hp
    · exact radical_annihilator T _ fun p hp => pencil_killed_by_power a b b (Or.inr rfl) p hp
  obtain ⟨l, hl⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hi (IsNoetherian.noetherian I)
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul T
  refine ⟨k + l, fun p hp hqp => ?_⟩
  have hsmul : p ∈ I ^ (k + l) • (⊤ : Submodule Q Q) := by
    simpa [Ideal.smul_eq_mul] using hp
  have hmem : p ∈ I ^ (k + l) • (⊤ : Submodule Q Q) ⊓ T := ⟨hsmul, hqp⟩
  rw [hk _ (Nat.le_add_right k l), Nat.add_sub_cancel_left] at hmem
  have hs : I ^ l • (I ^ k • (⊤ : Submodule Q Q) ⊓ T) ≤ (⊥ : Submodule Q Q) :=
    Submodule.smul_le.mpr fun s hs x hx => (Submodule.mem_bot Q).mpr
      (Submodule.mem_annihilator.mp (hl hs) x hx.2)
  exact (Submodule.mem_bot Q).mp (hs hmem)
end
end K1_14_2_4_3_2
end
section
set_option autoImplicit false
namespace K1_14_2_4_3_2
noncomputable section
open K1_14_2_4 K1_14_2_4_3
def c1 : Prop :=
  ∀ (n : ℕ) (J : Ideal (SourceRing n)), J.IsPrime →
    (MvPolynomial.affineHilbertPolynomial J).natDegree = 1 → ∃ N : ℕ,
    ∀ u v : ℕ, N ≤ u → N ≤ v →
      (∀ p ∈ polynomialBox J (u + 1, v),
        polynomialCut J * p ∈ polynomialBox J (u + 1, v) → p ∈ polynomialBox J (u, v)) ∧
      (∀ p ∈ polynomialBox J (u, v + 1),
        polynomialCut J * p ∈ polynomialBox J (u + 1, v) → p ∈ polynomialBox J (u, v))
def c2 : Prop :=
  ∀ (n : ℕ) (J : Ideal (SourceRing n)), Nonempty (CoefficientTransport J)
private theorem transfer {n : ℕ} {J : Ideal (SourceRing n)} (T : CoefficientTransport J)
    (d e f : ℕ × ℕ)
    (h : ∀ p ∈ polynomialBox J d, polynomialCut J * p ∈ polynomialBox J e →
      p ∈ polynomialBox J f)
    (x : ExtendedRing J) (hx : x ∈ box J d.1 d.2)
    (hq : cutClass J (ordinateCut n) * x ∈ box J e.1 e.2) : x ∈ box J f.1 f.2 := by
  obtain ⟨s, hs, p, q, hp, hq', hpe, hqe⟩ := T.clear_boxes d e x _ hx hq
  have he : polynomialCut J * p = q := T.injective_toSlice (by
    rw [map_mul, T.cut_eq, hpe, hqe, mul_smul_comm])
  have hm := T.map_box f p (h p hp (he.symm ▸ hq'))
  rw [hpe] at hm
  simpa [smul_smul, hs] using (box J f.1 f.2).smul_mem s⁻¹ hm
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_4_3.c2 := by
  intro n J hJ hdim
  obtain ⟨T⟩ := h2 n J
  obtain ⟨N, hN⟩ := h1 n J hJ hdim
  refine ⟨N, fun u v hu hv => ⟨?_, ?_⟩⟩
  · exact transfer T (u + 1, v) (u + 1, v) (u, v) (hN u v hu hv).1
  · exact transfer T (u, v + 1) (u + 1, v) (u, v) (hN u v hu hv).2
end
end K1_14_2_4_3_2
end
section
set_option autoImplicit false
namespace K1_14_2_4_3_2_2
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3 K1_14_2_4_3_2 MvPolynomial
open scoped BigOperators TensorProduct
variable {n : ℕ} (J : Ideal (SourceRing n))
private def baseChange : SliceField n ⊗[FX] Affine J ≃ₐ[SliceField n] ExtendedRing J := by
  let E := SliceField n
  let R := SourceRing n
  let e₀ : E ⊗[FX] R ≃ₐ[E] SliceAmbient n := MvPolynomial.algebraTensorAlgEquiv FX E
  let i : R →+* E ⊗[FX] R :=
    (Algebra.TensorProduct.includeRight (A := E) (R := FX)).toRingHom
  have hmap : e₀.toAlgHom.toRingHom.comp i = MvPolynomial.map (algebraMap FX E) := by
    apply RingHom.ext
    intro p
    change e₀ (1 ⊗ₜ[FX] p) = MvPolynomial.map (algebraMap FX E) p
    simpa only [e₀, one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul FX E 1 p
  have hI : extendedIdeal J = (J.map i).map e₀.toAlgHom.toRingHom := by
    rw [Ideal.map_map i e₀.toAlgHom.toRingHom, hmap]
  exact (Algebra.TensorProduct.tensorQuotientEquiv E R E J).trans
    (Ideal.quotientEquivAlg (J.map i) (extendedIdeal J) e₀ hI)
private theorem baseChange_tmul (c : SliceField n) (p : SourceRing n) :
    baseChange J (c ⊗ₜ[FX] Ideal.Quotient.mk J p) =
      c • cutClass J (MvPolynomial.map (algebraMap FX (SliceField n)) p) := by
  change cutClass J (MvPolynomial.algebraTensorAlgEquiv FX (SliceField n) (c ⊗ₜ[FX] p)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]
  exact (Ideal.Quotient.mkₐ (SliceField n) (extendedIdeal J)).toLinearMap.map_smul c _
private def toTensor : CoeffPoly J ≃ₐ[FX] SourceRing n ⊗[FX] Affine J := by
  let e : Affine J ⊗[FX] SourceRing n ≃ₐ[Affine J] CoeffPoly J :=
    MvPolynomial.algebraTensorAlgEquiv FX (Affine J)
  exact (e.symm.restrictScalars FX).trans
    (Algebra.TensorProduct.comm FX (Affine J) (SourceRing n))
private def extend : SourceRing n ⊗[FX] Affine J →ₐ[FX] SliceField n ⊗[FX] Affine J :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom FX (SourceRing n) (SliceField n))
    (AlgHom.id FX (Affine J))
private def toSlice : CoeffPoly J →ₐ[FX] ExtendedRing J :=
  ((baseChange J).toAlgHom.restrictScalars FX).comp ((extend J).comp (toTensor J).toAlgHom)
private theorem toSlice_injective : Function.Injective (toSlice J) := by
  have hext : Function.Injective (extend J) := by
    change Function.Injective (TensorProduct.map
      (IsScalarTower.toAlgHom FX (SourceRing n) (SliceField n)).toLinearMap
      (AlgHom.id FX (Affine J)).toLinearMap)
    exact TensorProduct.map_injective_of_flat_flat _ _
      (IsFractionRing.injective (SourceRing n) (SliceField n)) Function.injective_id
  exact (baseChange J).injective.comp (hext.comp (toTensor J).injective)
private theorem toSlice_term (p r : SourceRing n) :
    toSlice J (C (Ideal.Quotient.mk J p) * MvPolynomial.map (algebraMap FX (Affine J)) r) =
      algebraMap (SourceRing n) (SliceField n) r •
        cutClass J (MvPolynomial.map (algebraMap FX (SliceField n)) p) := by
  have hC (a : Affine J) : toTensor J (C a) = (1 : SourceRing n) ⊗ₜ[FX] a := by
    change Algebra.TensorProduct.comm FX (Affine J) (SourceRing n)
      ((MvPolynomial.algebraTensorAlgEquiv FX (Affine J)).symm (monomial 0 a)) = _
    rw [algebraTensorAlgEquiv_symm_monomial, Algebra.TensorProduct.comm_tmul,
      monomial_zero', C_1]
  have hr : toTensor J (MvPolynomial.map (algebraMap FX (Affine J)) r) =
      r ⊗ₜ[FX] (1 : Affine J) := by
    change Algebra.TensorProduct.comm FX (Affine J) (SourceRing n)
      ((MvPolynomial.algebraTensorAlgEquiv FX (Affine J)).symm
        (MvPolynomial.map (algebraMap FX (Affine J)) r)) = _
    simp only [algebraTensorAlgEquiv_symm_map, Algebra.TensorProduct.comm_tmul]
  change baseChange J (extend J (toTensor J
    (C (Ideal.Quotient.mk J p) * MvPolynomial.map (algebraMap FX (Affine J)) r))) = _
  rw [map_mul, hC, hr, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  change baseChange J (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom FX (SourceRing n) (SliceField n)) (AlgHom.id FX (Affine J))
    (r ⊗ₜ[FX] Ideal.Quotient.mk J p)) = _
  rw [Algebra.TensorProduct.map_tmul]
  exact baseChange_tmul J _ p
private theorem toSlice_cut : toSlice J (polynomialCut J) = cutClass J (ordinateCut n) := by
  have hy : toSlice J (C (ordinate J)) = cutClass J (MvPolynomial.X none) := by
    simpa only [map_one, mul_one, one_smul, map_X] using
      toSlice_term J (MvPolynomial.X none) 1
  have hb : toSlice J (MvPolynomial.X none) = cutClass J (C (sliceVariable (n := n) none)) := by
    change _ = algebraMap (SliceField n) (ExtendedRing J) (sliceVariable (n := n) none)
    rw [Algebra.algebraMap_eq_smul_one]
    simpa only [sliceVariable, map_one, C_1, one_mul, map_X] using
      toSlice_term J 1 (MvPolynomial.X none)
  rw [polynomialCut, map_sub, hy, hb, ordinateCut]
  exact (map_sub (Ideal.Quotient.mk (extendedIdeal J)) _ _).symm
private theorem toSlice_map_box (d : ℕ × ℕ) (p : CoeffPoly J)
    (hp : p ∈ polynomialBox J d) : toSlice J p ∈ box J d.1 d.2 := by
  classical
  have hp' (m : Option (Fin n) →₀ ℕ) : p.coeff m ∈ filteredBox J d := hp m
  have hexpand : toSlice J p =
      ∑ m ∈ p.support, toSlice J (monomial m (p.coeff m)) := by
    rw [← map_sum, ← as_sum]
  rw [hexpand]
  apply (box J d.1 d.2).sum_mem
  intro m _
  obtain ⟨f, hf, hf'⟩ := mem_quotientBidegreeLE.mp (hp' m)
  have hm : C (Ideal.Quotient.mk J f) *
      MvPolynomial.map (algebraMap FX (Affine J)) (monomial m 1) =
      monomial m (p.coeff m) := by
    rw [map_monomial, map_one, C_mul_monomial, mul_one, hf']
  rw [← hm, toSlice_term]
  apply (box J d.1 d.2).smul_mem
  exact mem_quotientBidegreeLE.mpr ⟨_, mem_restrictBidegree.mpr fun v hv =>
    mem_restrictBidegree.mp hf v (MvPolynomial.support_map_subset _ _ hv), rfl⟩
private theorem clearRepresentative (d : ℕ × ℕ) (P : SliceAmbient n)
    (hP : P ∈ restrictBidegree (Fin n) (SliceField n) d.1 d.2) (s : SliceField n)
    (hclear : ∀ m ∈ P.support, ∃ r : SourceRing n,
      algebraMap (SourceRing n) (SliceField n) r = s * P.coeff m) :
    ∃ p ∈ polynomialBox J d, toSlice J p = s • cutClass J P := by
  classical
  choose! r hr using hclear
  let term (m : Option (Fin n) →₀ ℕ) : CoeffPoly J :=
    C (Ideal.Quotient.mk J (monomial m 1)) * MvPolynomial.map (algebraMap FX (Affine J)) (r m)
  refine ⟨∑ m ∈ P.support, term m, (polynomialBox J d).sum_mem ?_, ?_⟩
  · intro m hm
    have hmon : monomial m (1 : FX) ∈ restrictBidegree (Fin n) FX d.1 d.2 :=
      mem_restrictBidegree.mpr fun v hv => by
        have hvm : v = m := Finset.mem_singleton.mp (support_monomial_subset hv)
        exact hvm ▸ mem_restrictBidegree.mp hP m hm
    have hclass : Ideal.Quotient.mk J (monomial m 1) ∈ filteredBox J d :=
      mem_quotientBidegreeLE.mpr ⟨_, hmon, rfl⟩
    intro v
    change (term m).coeff v ∈ filteredBox J d
    dsimp only [term]
    rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact (filteredBox J d).smul_mem ((r m).coeff v) hclass
  · rw [map_sum]
    calc
      (∑ m ∈ P.support, toSlice J (term m)) =
          ∑ m ∈ P.support, s • cutClass J (monomial m (P.coeff m)) := by
        apply Finset.sum_congr rfl
        intro m hm
        dsimp only [term]
        rw [toSlice_term, hr m hm, ← smul_smul]
        congr 1
        let π := (Ideal.Quotient.mkₐ (SliceField n) (extendedIdeal J)).toLinearMap
        change P.coeff m • π (MvPolynomial.map (algebraMap FX (SliceField n))
          (monomial m 1)) = π (monomial m (P.coeff m))
        rw [← π.map_smul, map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
      _ = s • cutClass J P := by
        rw [← Finset.smul_sum, ← map_sum, ← as_sum]
private theorem toSlice_clear_boxes (d e : ℕ × ℕ) (x t : ExtendedRing J)
    (hx : x ∈ box J d.1 d.2) (ht : t ∈ box J e.1 e.2) :
    ∃ (s : SliceField n) (_ : s ≠ 0) (p q : CoeffPoly J),
      p ∈ polynomialBox J d ∧ q ∈ polynomialBox J e ∧
        toSlice J p = s • x ∧ toSlice J q = s • t := by
  classical
  obtain ⟨P, hP, rfl⟩ := mem_quotientBidegreeLE.mp hx
  obtain ⟨Q, hQ, rfl⟩ := mem_quotientBidegreeLE.mp ht
  let coeffs := P.support.image P.coeff ∪ Q.support.image Q.coeff
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (SourceRing n)) coeffs id
  let s := algebraMap (SourceRing n) (SliceField n) (b : SourceRing n)
  have hs : s ≠ 0 := by
    intro h
    apply mem_nonZeroDivisors_iff_ne_zero.mp b.property
    exact (IsFractionRing.injective (SourceRing n) (SliceField n)) (h.trans (map_zero _).symm)
  have hclear (c : SliceField n) (hc : c ∈ coeffs) :
      ∃ r : SourceRing n, algebraMap (SourceRing n) (SliceField n) r = s * c := by
    simpa only [s, IsLocalization.IsInteger, RingHom.mem_rangeS, id_eq, Algebra.smul_def]
      using hb c hc
  obtain ⟨p, hp, hpx⟩ := clearRepresentative J d P hP s fun m hm =>
    hclear _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
  obtain ⟨q, hq, hqt⟩ := clearRepresentative J e Q hQ s fun m hm =>
    hclear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
  exact ⟨s, hs, p, q, hp, hq, hpx, hqt⟩
theorem proof : K1_14_2_4_3_2.c2 := by
  intro n J
  exact ⟨{
    toSlice := toSlice J
    injective_toSlice := toSlice_injective J
    cut_eq := toSlice_cut J
    map_box := toSlice_map_box J
    clear_boxes := toSlice_clear_boxes J
  }⟩
end
end K1_14_2_4_3_2_2
end
section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace K1_14_2_4_3_2_1
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3_2 MvPolynomial
variable {n : ℕ} (J : Ideal (SourceRing n))
local instance : CommRing (rees J) :=
  Subalgebra.toCommRing (R := FX) (A := AddMonoidAlgebra (Affine J) (ℕ × ℕ)) (rees J)
private theorem piece_eq_zero (d : ℕ × ℕ) {x : Affine J} (hx : x ∈ filteredBox J d)
    (h : x = 0) : piece d x hx = 0 := by
  subst x
  apply Subtype.ext
  change AddMonoidAlgebra.single d 0 = 0
  exact AddMonoidAlgebra.single_zero _
private def liftBox (d : ℕ × ℕ) (p : CoeffPoly J) (hp : p ∈ polynomialBox J d) :
    MvPolynomial (Option (Fin n)) (rees J) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset p.support
    (fun m => piece d (p.coeff m) (hp m)) fun m hm => by
      by_contra h
      have hz := MvPolynomial.notMem_support_iff.mp h
      exact hm (piece_eq_zero J d (hp m) hz))
private theorem coeff_liftBox (d : ℕ × ℕ) (p : CoeffPoly J) (hp : p ∈ polynomialBox J d)
    (m : Option (Fin n) →₀ ℕ) :
    (liftBox J d p hp).coeff m = piece d (p.coeff m) (hp m) := rfl
private def homogeneousCut : MvPolynomial (Option (Fin n)) (rees J) :=
  C (yGen J) - C (U J) * MvPolynomial.X none
private theorem val_coeff_cut_mul_lift (d : ℕ × ℕ) (p : CoeffPoly J)
    (hp : p ∈ polynomialBox J d) (m : Option (Fin n) →₀ ℕ) :
    (rees J).val ((homogeneousCut J * liftBox J d p hp).coeff m) =
      AddMonoidAlgebra.single ((1, 0) + d) ((polynomialCut J * p).coeff m) := by
  classical
  have hy : (rees J).val (yGen J) = AddMonoidAlgebra.single (1, 0) (ordinate J) := rfl
  have hu : (rees J).val (U J) = AddMonoidAlgebra.single (1, 0) 1 := rfl
  have hc : polynomialCut J * p = C (ordinate J) * p - MvPolynomial.X none * p := by
    unfold polynomialCut
    exact sub_mul (C (ordinate J)) (MvPolynomial.X none) p
  rw [homogeneousCut, sub_mul, mul_assoc, hc]
  simp only [coeff_sub, coeff_C_mul, coeff_X_mul', coeff_liftBox, map_sub, map_mul, val_piece, hy, hu]
  split_ifs <;> simp only [val_piece, map_zero, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_sub, one_mul, mul_zero, sub_zero]
private theorem map_lift_mem_pow {R : Type*} [CommRing R] (q : rees J →+* R)
    (d : ℕ × ℕ) (N : ℕ) (hN : N ≤ d.1) (p : CoeffPoly J)
    (hp : p ∈ polynomialBox J d) :
    MvPolynomial.map q (liftBox J d p hp) ∈
      (Ideal.span {C (q (yGen J)), C (q (U J))} :
        Ideal (MvPolynomial (Option (Fin n)) R)) ^ N := by
  classical
  let f : rees J →+* MvPolynomial (Option (Fin n)) R := C.comp q
  have hI : (degreeIdeal J).map f =
      (Ideal.span {C (q (yGen J)), C (q (U J))} :
        Ideal (MvPolynomial (Option (Fin n)) R)) := by
    rw [degreeIdeal, Ideal.map_span, Set.image_pair, Set.pair_comm]
    rfl
  rw [← hI, ← Ideal.map_pow f (degreeIdeal J) N,
    ← support_sum_monomial_coeff (MvPolynomial.map q (liftBox J d p hp))]
  refine Ideal.sum_mem _ fun m _ => ?_
  rw [coeff_map, coeff_liftBox, monomial_eq, mul_comm]
  apply Ideal.mul_mem_left
  exact Ideal.mem_map_of_mem f
    (Ideal.pow_le_pow_right hN (piece_mem_pow J d.1 d.2 (hp m)))
private theorem eventual_lower_box (e : ℕ × ℕ) :
    ∃ N : ℕ, ∀ d : ℕ × ℕ, N ≤ (e + d).1 →
      ∀ p ∈ polynomialBox J (e + d),
        polynomialCut J * p ∈ polynomialBox J ((1, 0) + d) →
        p ∈ polynomialBox J d := by
  classical
  let a : rees J := piece e 1 (box_one J e)
  let I : Ideal (rees J) := Ideal.span {a}
  let q := Ideal.Quotient.mk I
  obtain ⟨N, hN⟩ := high_pencil (σ := Fin n) (q (yGen J)) (q (U J))
  refine ⟨N, fun d hd p hp hpq => ?_⟩
  let r := liftBox J (e + d) p hp
  have hkill : MvPolynomial.map q (homogeneousCut J * r) = 0 := by
    apply MvPolynomial.eq_zero_iff.mpr
    intro m
    rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
    have hm : (homogeneousCut J * r).coeff m =
        a * piece ((1, 0) + d) ((polynomialCut J * p).coeff m) (hpq m) := by
      apply Subtype.ext
      change (rees J).val ((homogeneousCut J * r).coeff m) =
        (rees J).val (a * piece ((1, 0) + d) ((polynomialCut J * p).coeff m) (hpq m))
      rw [val_coeff_cut_mul_lift, map_mul, show (rees J).val a = AddMonoidAlgebra.single e 1
        from rfl, val_piece, AddMonoidAlgebra.single_mul_single, one_mul, add_left_comm e]
    rw [hm, mul_comm]
    exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton a))
  have hz := hN (MvPolynomial.map q r) (map_lift_mem_pow J q _ N hd p hp) (by
    have e : MvPolynomial.map q (homogeneousCut J) =
        C (q (yGen J)) - C (q (U J)) * MvPolynomial.X none := by
      have h1 : MvPolynomial.map q (homogeneousCut J) +
          MvPolynomial.map q (C (U J) * (MvPolynomial.X none : MvPolynomial (Option (Fin n)) (rees J))) =
          MvPolynomial.map q (C (yGen J)) := by
        rw [← RingHom.map_add]
        unfold homogeneousCut
        rw [sub_add_cancel]
      have h2 : MvPolynomial.map q (homogeneousCut J) = MvPolynomial.map q (C (yGen J)) -
          MvPolynomial.map q (C (U J) * (MvPolynomial.X none : MvPolynomial (Option (Fin n)) (rees J))) :=
        eq_sub_of_add_eq h1
      rw [h2, RingHom.map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X]
    rw [← e, ← RingHom.map_mul]
    exact hkill)
  intro m
  have hm := MvPolynomial.eq_zero_iff.mp hz m
  rw [coeff_map] at hm
  exact (piece_mem_span_padding J e d (hp m)).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [r, coeff_liftBox] using hm))
theorem proof : K1_14_2_4_3_2.c1 := by
  intro n J _ _
  obtain ⟨Nu, hu⟩ := eventual_lower_box J (1, 0)
  obtain ⟨Nv, hv⟩ := eventual_lower_box J (0, 1)
  refine ⟨max Nu Nv, fun u v hN _ => ⟨?_, ?_⟩⟩
  · have hdeg : Nu ≤ ((1, 0) + (u, v) : ℕ × ℕ).1 := by
      have h := (le_max_left Nu Nv).trans hN
      change Nu ≤ 1 + u
      omega
    simpa only [Prod.mk_add_mk, Nat.zero_add, Nat.add_comm 1 u] using hu (u, v) hdeg
  · have hdeg : Nv ≤ ((0, 1) + (u, v) : ℕ × ℕ).1 := by
      simpa only [Prod.mk_add_mk, Nat.zero_add] using (le_max_right Nu Nv).trans hN
    simpa only [Prod.mk_add_mk, Nat.zero_add, Nat.add_comm 1 u, Nat.add_comm 1 v] using
      hv (u, v) hdeg
end
end K1_14_2_4_3_2_1
end
section
set_option autoImplicit false
namespace K1_14_2_4_3_1
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3 MvPolynomial
def c1 : Prop :=
  ∀ (n : ℕ) (k : Type) [Field k] (I : Ideal (MvPolynomial (Option (Fin n)) k)),
    (∀ (u v : ℕ) (x : MvPolynomial (Option (Fin n)) k ⧸ I),
      x ∈ quotientBidegreeLE I u v ↔
        ∃ p : HomRing n k, Bihomogeneous p (u, v) ∧ dehomClass I p = x) ∧
    (∀ (side : Bool), ParamGraded (boundaryIdeal I side) ∧
      ∀ (u v : ℕ) (p : HomRing n k),
        Bihomogeneous p ((u, v) + unitDegree side) →
          (p ∈ boundaryIdeal I side ↔ dehomClass I p ∈ quotientBidegreeLE I u v))
def c2 : Prop :=
  ∀ (n : ℕ) (I : Ideal (HomRing n FX))
    (p : HomRing n (SliceField n)), homCut n * p ∈ extendHomIdeal I →
    ∀ i : Option (Fin n), ∃ e : ℕ, MvPolynomial.X (paramVar i) ^ e * p ∈ extendHomIdeal I
private theorem dehom_homCut (n : ℕ) : dehom (homCut n) = parameterCut n := by
  simp [homCut, parameterCut, dehom, paramVar, pad]
private theorem bihomogeneous_homCut (n : ℕ) : Bihomogeneous (homCut n) (0, 1) := by
  unfold homCut
  apply IsWeightedHomogeneous.sub
  · apply IsWeightedHomogeneous.sum
    intro j _
    exact (isWeightedHomogeneous_X (SliceField n) (biWeight n) (paramVar (some j))).C_mul _
  · exact (isWeightedHomogeneous_X (SliceField n) (biWeight n) (paramVar none)).C_mul _
private theorem param_of_bihomogeneous {n : ℕ} {k : Type} [Field k]
    {p : HomRing n k} {a b : ℕ} (hp : Bihomogeneous p (a, b)) :
    p.IsWeightedHomogeneous (paramWeight n) b := by
  intro d hd
  have hweight : Finsupp.weight (paramWeight n) d = (Finsupp.weight (biWeight n) d).2 := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum, Prod.smul_snd, paramWeight]
  exact hweight.trans (congrArg Prod.snd (hp hd))
private theorem boundary_extend {n : ℕ} (J : Ideal (SourceRing n)) (side : Bool) :
    boundaryIdeal (extendedIdeal J) side = extendHomIdeal (boundaryIdeal J side) := by
  simp only [boundaryIdeal, extendHomIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    MvPolynomial.map_X, homIdeal_extend J]
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_4_3.c1 := by
  intro n J _ _
  obtain ⟨hlift, hboundary⟩ := h1 n (SliceField n) (extendedIdeal J)
  have hlarge (side : Bool) :
      ∃ N : ℕ, ∀ (v : ℕ) (p : HomRing n (SliceField n)), N ≤ v →
        p.IsWeightedHomogeneous (paramWeight n) v →
        homCut n * p ∈ boundaryIdeal (extendedIdeal J) side →
        p ∈ boundaryIdeal (extendedIdeal J) side := by
    apply large_parameter_degree _ (homCut n) (hboundary side).1
    intro p hp i
    rw [boundary_extend J side] at hp ⊢
    exact h2 n (boundaryIdeal J side) p hp i
  obtain ⟨Nu, hNu⟩ := hlarge false
  obtain ⟨Nv, hNv⟩ := hlarge true
  have step (side : Bool) (u v : ℕ) (x : ExtendedRing J)
      (hx : x ∈ box J ((u, v) + unitDegree side).1 ((u, v) + unitDegree side).2)
      (hqx : cutClass J (parameterCut n) * x ∈ box J u (v + 1))
      (hreg : ∀ (p : HomRing n (SliceField n)),
        p.IsWeightedHomogeneous (paramWeight n) ((u, v) + unitDegree side).2 →
        homCut n * p ∈ boundaryIdeal (extendedIdeal J) side →
        p ∈ boundaryIdeal (extendedIdeal J) side) :
      x ∈ box J u v := by
    obtain ⟨p, hp, he⟩ := (hlift _ _ _).mp hx
    have hprod : Bihomogeneous (homCut n * p) ((u, v + 1) + unitDegree side) := by
      have ht := (bihomogeneous_homCut n).mul hp
      convert ht using 1
      cases side <;> simp [unitDegree, Nat.add_comm, Nat.add_left_comm]
    have hq : dehomClass (extendedIdeal J) (homCut n) = cutClass J (parameterCut n) := by
      change Ideal.Quotient.mk (extendedIdeal J) (dehom (homCut n)) = _
      rw [dehom_homCut]
    have hmem : homCut n * p ∈ boundaryIdeal (extendedIdeal J) side := by
      apply ((hboundary side).2 u (v + 1) _ hprod).mpr
      simpa only [map_mul, hq, he] using hqx
    rw [← he]
    exact ((hboundary side).2 u v p hp).mp (hreg p (param_of_bihomogeneous hp) hmem)
  refine ⟨max Nu Nv, ?_⟩
  intro u v _ hv
  have hu' : Nu ≤ v := (le_max_left _ _).trans hv
  have hv' : Nv ≤ v + 1 := (le_max_right _ _).trans (hv.trans (Nat.le_succ _))
  constructor
  · intro x hx hqx
    exact step false u v x hx hqx (fun p => hNu v p hu')
  · intro x hx hqx
    exact step true u v x hx hqx (fun p => hNv (v + 1) p hv')
end
end K1_14_2_4_3_1
end
section
set_option autoImplicit false
namespace K1_14_2_4_3_1_2
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3_1 MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra
private theorem linear_torsion {R : Type*} [CommRing R] (a b : R) (q : Polynomial R)
    (h : (Polynomial.C a * Polynomial.X + Polynomial.C b) * q = 0) :
    ∃ e : ℕ, Polynomial.C a ^ e * q = 0 := by
  let S := Localization.Away a
  let M : Submonoid (Polynomial R) := (Submonoid.powers a).map Polynomial.C
  let : IsLocalization M (Polynomial S) := Polynomial.isLocalization _ _
  let f := algebraMap (Polynomial R) (Polynomial S)
  have hz : f q = 0 := by
    change Polynomial.map (algebraMap R S) q = 0
    rcases subsingleton_or_nontrivial S with hS | hS
    · let := hS
      exact Subsingleton.elim _ _
    · let := hS
      have hu : IsUnit (algebraMap R S a) :=
        IsLocalization.map_units S (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
      have hu' : IsUnit
          (Polynomial.C (algebraMap R S a) * Polynomial.X +
            Polynomial.C (algebraMap R S b)).leadingCoeff := by
        rwa [Polynomial.leadingCoeff_linear hu.ne_zero]
      apply (Polynomial.isUnit_leadingCoeff_mul_right_eq_zero_iff hu').mp
      have hm := congrArg f h
      change Polynomial.map (algebraMap R S) _ = Polynomial.map (algebraMap R S) 0 at hm
      simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_zero] using hm
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M (Polynomial S) q).mp hz
  have hmem := m.property
  change (m : Polynomial R) ∈ (Submonoid.powers a).map Polynomial.C at hmem
  rw [Submonoid.map_powers] at hmem
  obtain ⟨e, he⟩ := hmem
  change Polynomial.C a ^ e = (m : Polynomial R) at he
  exact ⟨e, by simpa only [he] using hm⟩
private theorem generic_torsion {R σ : Type*} [CommRing R] [Fintype σ]
    (a : σ → R) (q : MvPolynomial σ R)
    (h : (∑ j, C (a j) * MvPolynomial.X j) * q = 0) (i : σ) :
    ∃ e : ℕ, C (a i) ^ e * q = 0 := by
  classical
  let E := (renameEquiv R (Equiv.optionSubtypeNe i).symm).trans
    (optionEquivLeft R {j : σ // j ≠ i})
  have hC (r : R) : E (C r) = Polynomial.C (C r) := by
    simp [E, renameEquiv_apply]
  have hi : E (MvPolynomial.X i) = Polynomial.X := by
    simp [E, renameEquiv_apply]
  let s : Finset σ := Finset.univ.erase i
  let b : MvPolynomial {j : σ // j ≠ i} R :=
    ∑ j ∈ s.attach, C (a j.val) * MvPolynomial.X ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
  have hb : E (∑ j ∈ s, C (a j) * MvPolynomial.X j) = Polynomial.C b := by
    rw [← Finset.sum_attach s]
    simp only [b, map_sum, map_mul, hC]
    apply Finset.sum_congr rfl
    intro j _
    rw [show E (MvPolynomial.X (j : σ)) = Polynomial.C (MvPolynomial.X ⟨j.val,
      (Finset.mem_erase.mp j.property).1⟩) by
      simp [E, renameEquiv_apply,
        Equiv.optionSubtypeNe_symm_of_ne (Finset.mem_erase.mp j.property).1]]
  have hg : E (∑ j, C (a j) * MvPolynomial.X j) =
      Polynomial.C (C (a i)) * Polynomial.X + Polynomial.C b := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), map_add, map_mul, hi, hC, hb, add_comm]
  have hz : (Polynomial.C (C (a i)) * Polynomial.X + Polynomial.C b) * E q = 0 := by
    simpa only [map_mul, map_zero, hg] using congrArg E h
  obtain ⟨e, he⟩ := linear_torsion (C (a i)) b (E q) hz
  refine ⟨e, E.injective ?_⟩
  simpa only [map_mul, map_pow, map_zero, hC] using he
private def signedCoordinate (n : ℕ) : Option (Fin n) → HomRing n FX
  | none => -MvPolynomial.X (paramVar none)
  | some i => MvPolynomial.X (paramVar (some i))
theorem proof : K1_14_2_4_3_1.c2 := by
  classical
  intro n I p hp i
  let A := HomRing n FX
  let R := SourceRing n
  let B := HomRing n R
  let L := HomRing n (SliceField n)
  let M : Submonoid B := (nonZeroDivisors R).map C
  let : IsLocalization M L := MvPolynomial.isLocalization _ _
  let j : A →+* B := MvPolynomial.map (C : FX →+* R)
  let J : Ideal B := I.map j
  let g : B := ∑ k, j (signedCoordinate n k) * C (MvPolynomial.X k : R)
  let E := (commAlgEquiv FX (HomVar n) (Option (Fin n))).toRingHom
  have hE : E.comp j = C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change commAlgEquiv FX (HomVar n) (Option (Fin n)) (MvPolynomial.map C (C r)) = C (C r)
      rw [map_C, commAlgEquiv_C, map_C]
    · intro k
      change commAlgEquiv FX (HomVar n) (Option (Fin n)) (MvPolynomial.map C (MvPolynomial.X k)) =
        C (MvPolynomial.X k)
      rw [map_X, commAlgEquiv_X]
  let Q : B →+* MvPolynomial (Option (Fin n)) (A ⧸ I) :=
    (MvPolynomial.map (Ideal.Quotient.mk I)).comp E
  have hQ : RingHom.ker Q = J := by
    change (RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk I))).comap E = J
    rw [MvPolynomial.ker_map, Ideal.mk_ker, ← hE, ← Ideal.map_map]
    exact Ideal.comap_map_of_bijective E (commAlgEquiv FX (HomVar n) (Option (Fin n))).bijective
  have hQj (x : A) : Q (j x) = C (Ideal.Quotient.mk I x) := by
    have hx := RingHom.congr_fun hE x
    change E (j x) = C x at hx
    simp [Q, hx]
  have hQX (k : Option (Fin n)) : Q (C (MvPolynomial.X k : R)) = MvPolynomial.X k := by
    change MvPolynomial.map (Ideal.Quotient.mk I)
      (commAlgEquiv FX (HomVar n) (Option (Fin n)) (C (MvPolynomial.X k))) = MvPolynomial.X k
    rw [commAlgEquiv_C_X, map_X]
  have hQg : Q g = ∑ k, C (Ideal.Quotient.mk I (signedCoordinate n k)) * MvPolynomial.X k := by
    simp only [g, map_sum, map_mul, hQj, hQX]
  have hj : (algebraMap B L).comp j = MvPolynomial.map (algebraMap FX (SliceField n)) := by
    apply RingHom.ext
    intro x
    change MvPolynomial.map (algebraMap R (SliceField n)) (MvPolynomial.map C x) = _
    rw [MvPolynomial.map_map] <;> rfl
  have hJ : J.map (algebraMap B L) = extendHomIdeal I := by
    change (I.map j).map (algebraMap B L) = extendHomIdeal I
    rw [Ideal.map_map, hj, extendHomIdeal]
  have hg : algebraMap B L g = homCut n := by
    have hj' (x : A) : algebraMap B L (j x) = MvPolynomial.map (algebraMap FX (SliceField n)) x :=
      RingHom.congr_fun hj x
    have hCX (k : Option (Fin n)) :
        algebraMap B L (C (MvPolynomial.X k : R)) = C (sliceVariable k) := by
      change MvPolynomial.map (algebraMap R (SliceField n)) (C (MvPolynomial.X k)) = _
      rw [map_C] <;> rfl
    have hterm (k : Option (Fin n)) :
        algebraMap B L (j (signedCoordinate n k) * C (MvPolynomial.X k : R)) =
          C (sliceVariable k) * MvPolynomial.map (algebraMap FX (SliceField n))
            (signedCoordinate n k) := by
      rw [map_mul, hj', hCX, mul_comm]
    calc
      algebraMap B L g = ∑ k, C (sliceVariable k) *
          MvPolynomial.map (algebraMap FX (SliceField n)) (signedCoordinate n k) := by
        simp only [g, map_sum, hterm]
      _ = homCut n := by
        rw [Fintype.sum_option]
        simp only [signedCoordinate, map_X, map_neg, homCut, sub_eq_add_neg]
        rw [add_comm]
        exact congrArg (fun z : L =>
          (∑ k : Fin n, C (sliceVariable (some k)) * MvPolynomial.X (paramVar (some k))) + z)
          (mul_neg (C (sliceVariable (n := n) none) : L) (MvPolynomial.X (paramVar none)))
  obtain ⟨q, s, rfl⟩ := IsLocalization.exists_mk'_eq M p
  rw [← hg, ← hJ, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_mem_map_algebraMap_iff] at hp
  obtain ⟨d, hd, hmem⟩ := hp
  have hz : Q g * Q (d * q) = 0 := by
    rw [← map_mul, ← RingHom.mem_ker, hQ, ← mul_left_comm]
    exact hmem
  rw [hQg] at hz
  obtain ⟨e, he⟩ := generic_torsion (fun k => Ideal.Quotient.mk I (signedCoordinate n k))
    (Q (d * q)) hz i
  have ht : d * (j (signedCoordinate n i) ^ e * q) ∈ J := by
    rw [← hQ, RingHom.mem_ker, mul_left_comm, map_mul, map_pow, hQj]
    exact he
  have hpow : algebraMap B L (j (signedCoordinate n i)) ^ e * IsLocalization.mk' L q s ∈
      extendHomIdeal I := by
    rw [← hJ, ← map_pow, IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.mk'_mem_map_algebraMap_iff]
    exact ⟨d, hd, ht⟩
  refine ⟨e, ?_⟩
  have hji : algebraMap B L (j (signedCoordinate n i)) =
      MvPolynomial.map (algebraMap FX (SliceField n)) (signedCoordinate n i) :=
    RingHom.congr_fun hj _
  rw [hji] at hpow
  cases i with
  | some k => simpa [signedCoordinate] using hpow
  | none =>
    simp only [signedCoordinate, map_neg, map_X, ← neg_one_mul (MvPolynomial.X (paramVar none) : L),
      mul_pow, mul_assoc] at hpow
    exact ((extendHomIdeal I).unit_mul_mem_iff_mem (isUnit_one.neg.pow e)).mp hpow
end
end K1_14_2_4_3_1_2
end
section
set_option autoImplicit false
namespace K1_14_2_4_3_1_1
noncomputable section
open K1_14_2_4_3_1 MvPolynomial
private def tag : (ℕ × ℕ) →+ (Bool →₀ ℕ) where
  toFun d := Finsupp.single false d.1 + Finsupp.single true d.2
  map_zero' := by simp
  map_add' d e := by
    ext i
    cases i <;> simp
@[simp] private theorem tag_false (d : ℕ × ℕ) : tag d false = d.1 := by
  simp [tag]
@[simp] private theorem tag_true (d : ℕ × ℕ) : tag d true = d.2 := by
  simp [tag]
private theorem tag_injective : Function.Injective tag := by
  intro d e h
  exact Prod.ext (by simpa using DFunLike.congr_fun h false)
    (by simpa using DFunLike.congr_fun h true)
private theorem tag_unit (side : Bool) : tag (unitDegree side) = Finsupp.single side 1 := by
  ext i
  cases side <;> cases i <;> simp [unitDegree]
private theorem tag_recover (m : Bool →₀ ℕ) : tag (m false, m true) = m := by
  ext i
  cases i <;> simp
variable {n : ℕ} {k : Type} [Field k]
private theorem weight_sumElim (e : Option (Fin n) →₀ ℕ) (t : Bool →₀ ℕ) :
    Finsupp.weight (biWeight n) (e.sumElim t) = (e none + t false, e.some.degree + t true) := by
  apply Prod.ext
  · simp [Finsupp.weight_eq_sum, Prod.fst_sum, Fintype.sum_sum_type,
      Fintype.sum_option, Fintype.univ_bool, biWeight, group, unitDegree]
  · simp [Finsupp.weight_eq_sum, Prod.snd_sum, Fintype.sum_sum_type,
      Fintype.sum_option, Fintype.univ_bool, biWeight, group, unitDegree, Finsupp.degree_eq_sum,
      Finsupp.some_apply]
private theorem dehom_monomial_sumElim (e : Option (Fin n) →₀ ℕ) (t : Bool →₀ ℕ) (c : k) :
    dehom (monomial (e.sumElim t) c) = monomial e c := by
  rw [dehom, aeval_monomial, Finsupp.prod_sumElim, algebraMap_eq, monomial_eq]
  simp [Finsupp.prod]
private theorem dehom_mem_box {p : HomRing n k} {u v : ℕ}
    (h : Bihomogeneous p (u, v)) :
    dehom p ∈ restrictBidegree (Fin n) k u v := by
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd
  have hw := h (mem_support_iff.mp hd)
  rw [← Finsupp.comapDomain_sumElim_comapDomain d, weight_sumElim] at hw
  rw [← Finsupp.comapDomain_sumElim_comapDomain d, dehom_monomial_sumElim]
  apply mem_restrictBidegree.mpr
  intro m hm
  have he := Finset.mem_singleton.mp (support_monomial_subset hm)
  subst m
  have hu := congrArg Prod.fst hw
  have hv := congrArg Prod.snd hw
  exact ⟨(Nat.le_add_right _ _).trans_eq hu, (Nat.le_add_right _ _).trans_eq hv⟩
private theorem homogeneous_lift (p : MvPolynomial (Option (Fin n)) k) (u v : ℕ)
    (h : p ∈ restrictBidegree (Fin n) k u v) :
    ∃ q : HomRing n k, Bihomogeneous q (u, v) ∧ dehom q = p := by
  classical
  let lift (e : Option (Fin n) →₀ ℕ) : HomRing n k :=
    monomial (e.sumElim (tag (u - e none, v - e.some.degree))) (p.coeff e)
  refine ⟨∑ e ∈ p.support, lift e, ?_, ?_⟩
  · apply IsWeightedHomogeneous.sum
    intro e he
    obtain ⟨hu, hv⟩ := mem_restrictBidegree.mp h e he
    apply isWeightedHomogeneous_monomial
    rw [weight_sumElim, tag_false, tag_true, Nat.add_sub_of_le hu, Nat.add_sub_of_le hv]
  · rw [map_sum]
    conv_rhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun e _ => dehom_monomial_sumElim _ _ _
variable (I : Ideal (MvPolynomial (Option (Fin n)) k))
private theorem lift_iff (u v : ℕ) (x : MvPolynomial (Option (Fin n)) k ⧸ I) :
    x ∈ quotientBidegreeLE I u v ↔
      ∃ p : HomRing n k, Bihomogeneous p (u, v) ∧ dehomClass I p = x := by
  rw [mem_quotientBidegreeLE]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, he⟩ := homogeneous_lift p u v hp
    exact ⟨q, hq, by simp [dehomClass, he]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨dehom p, dehom_mem_box hp, rfl⟩
@[simp] private theorem dehomClass_pad (side : Bool) :
    dehomClass I (MvPolynomial.X (pad side)) = 1 := by
  simp [dehomClass, dehom, pad]
private theorem gradedEval_X (i : HomVar n) :
    gradedEval I (MvPolynomial.X i) = C (dehomClass I (MvPolynomial.X i)) * MvPolynomial.X (group i) := by
  simp [gradedEval]
@[simp] private theorem gradedEval_pad (side : Bool) :
    gradedEval I (MvPolynomial.X (pad side)) = MvPolynomial.X side := by
  rw [gradedEval_X, dehomClass_pad, map_one, one_mul]
  rfl
private theorem gradedEval_monomial (d : HomVar n →₀ ℕ) (c : k) :
    gradedEval I (monomial d c) =
      monomial (tag (Finsupp.weight (biWeight n) d)) (dehomClass I (monomial d c)) := by
  classical
  induction d using Finsupp.induction with
  | zero =>
      simp only [map_zero, monomial_zero']
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin n)) k ⧸ I),
        MvPolynomial.algebraMap_eq]
  | single_add i e d _ _ ih =>
      rw [add_comm (Finsupp.single i e) d]
      simp only [monomial_add_single, map_mul, map_pow, map_add, Finsupp.weight_single, ih]
      rw [gradedEval_X, C_mul_X_eq_monomial, monomial_pow, monomial_mul_monomial,
        map_nsmul tag, show biWeight n i = unitDegree (group i) from rfl, tag_unit]
private theorem gradedEval_bihomogeneous {d : ℕ × ℕ} {p : HomRing n k}
    (hp : Bihomogeneous p d) :
    gradedEval I p = monomial (tag d) (dehomClass I p) := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun e he => by
    rw [gradedEval_monomial, hp (mem_support_iff.mp he)]
private theorem component_monomial {D : Type} [AddCommMonoid D] [DecidableEq D]
    (w : HomVar n → D) (s : D) (d : HomVar n →₀ ℕ) (c : k) :
    weightedHomogeneousComponent w s (monomial d c) =
      if Finsupp.weight w d = s then monomial d c else 0 := by
  classical
  ext e
  by_cases h : d = e
  · subst e
    by_cases hw : Finsupp.weight w d = s <;>
      simp [coeff_weightedHomogeneousComponent, hw]
  · by_cases hw : Finsupp.weight w d = s <;>
      simp [coeff_weightedHomogeneousComponent, h, hw]
private theorem coeff_gradedEval_component {D : Type} [AddCommMonoid D] [DecidableEq D]
    (w : HomVar n → D) (f : ℕ × ℕ → D)
    (hf : ∀ d : HomVar n →₀ ℕ, Finsupp.weight w d = f (Finsupp.weight (biWeight n) d))
    (s : D) (p : HomRing n k) (b : ℕ × ℕ) :
    (gradedEval I (weightedHomogeneousComponent w s p)).coeff (tag b) =
      if f b = s then (gradedEval I p).coeff (tag b) else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
      rw [component_monomial, hf]
      by_cases h : Finsupp.weight (biWeight n) d = b
      · rw [h]
        split <;> simp [gradedEval_monomial, *]
      · have ht : tag (Finsupp.weight (biWeight n) d) ≠ tag b := fun ht =>
          h (tag_injective ht)
        split <;> simp [gradedEval_monomial, ht]
  | add a b ha hb =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
      split <;> simp
private theorem homIdeal_paramGraded : ParamGraded (homIdeal I) := by
  intro p hp v
  change gradedEval I p = 0 at hp
  change gradedEval I (weightedHomogeneousComponent (paramWeight n) v p) = 0
  have hw (d : HomVar n →₀ ℕ) :
      Finsupp.weight (paramWeight n) d = (Finsupp.weight (biWeight n) d).2 := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum, Prod.smul_snd, paramWeight]
  ext m
  rw [← tag_recover m, coeff_gradedEval_component I (paramWeight n) Prod.snd hw, hp]
  simp
private theorem span_pad_component (side : Bool) (a : HomRing n k) (v : ℕ) :
    weightedHomogeneousComponent (paramWeight n) v (a * MvPolynomial.X (pad side)) ∈
      Ideal.span ({MvPolynomial.X (pad side)} : Set (HomRing n k)) := by
  classical
  induction a using MvPolynomial.induction_on' with
  | monomial d c =>
      rw [show monomial d c * MvPolynomial.X (pad side) =
          monomial (d + Finsupp.single (pad side) 1) c by rw [monomial_add_single, pow_one],
        component_monomial]
      split
      · rw [monomial_add_single, pow_one]
        exact Ideal.mem_span_singleton'.mpr ⟨monomial d c, rfl⟩
      · exact (Ideal.span _).zero_mem
  | add a b ha hb =>
      rw [add_mul, map_add]
      exact (Ideal.span _).add_mem ha hb
private theorem boundary_paramGraded (side : Bool) : ParamGraded (boundaryIdeal I side) := by
  intro p hp v
  rw [boundaryIdeal, sup_comm, Ideal.mem_span_singleton_sup] at hp
  obtain ⟨a, b, hb, rfl⟩ := hp
  rw [map_add]
  exact (boundaryIdeal I side).add_mem (Ideal.mem_sup_right (span_pad_component side a v))
    (Ideal.mem_sup_left (homIdeal_paramGraded I b hb v))
private theorem boundary_iff (side : Bool) (u v : ℕ) (p : HomRing n k)
    (hp : Bihomogeneous p ((u, v) + unitDegree side)) :
    p ∈ boundaryIdeal I side ↔ dehomClass I p ∈ quotientBidegreeLE I u v := by
  classical
  rw [lift_iff, boundaryIdeal, sup_comm, Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨a, b, hb, he⟩
    change gradedEval I b = 0 at hb
    have heval : gradedEval I a * MvPolynomial.X side = gradedEval I p := by
      simpa only [map_add, map_mul, gradedEval_pad, hb, add_zero] using congrArg (gradedEval I) he
    let q := weightedHomogeneousComponent (biWeight n) (u, v) a
    have hq : Bihomogeneous q (u, v) :=
      weightedHomogeneousComponent_isWeightedHomogeneous _ _
    have hc : (gradedEval I a).coeff (tag (u, v)) = dehomClass I p := by
      have h := congrArg (fun f : MvPolynomial Bool (MvPolynomial (Option (Fin n)) k ⧸ I) =>
        f.coeff (tag ((u, v) + unitDegree side))) heval
      rw [gradedEval_bihomogeneous I hp] at h
      simpa only [map_add, tag_unit, coeff_mul_X, coeff_monomial, Finsupp.single_apply, ite_true] using h
    refine ⟨q, hq, ?_⟩
    have h := coeff_gradedEval_component I (biWeight n) id (fun _ => rfl) (u, v) a (u, v)
    simp only [id_eq, ite_true] at h
    change (gradedEval I q).coeff (tag (u, v)) = _ at h
    simpa only [gradedEval_bihomogeneous I hq, coeff_monomial, Finsupp.single_apply, ite_true, hc] using h
  · rintro ⟨q, hq, he⟩
    have hmul : Bihomogeneous (q * MvPolynomial.X (pad side)) ((u, v) + unitDegree side) :=
      hq.mul (isWeightedHomogeneous_X k (biWeight n) (pad side))
    refine ⟨q, p - q * MvPolynomial.X (pad side), ?_, by ring⟩
    change gradedEval I (p - q * MvPolynomial.X (pad side)) = 0
    rw [map_sub, gradedEval_bihomogeneous I hp, gradedEval_bihomogeneous I hmul]
    simp [he]
theorem proof : K1_14_2_4_3_1.c1 := by
  intro n k _ I
  exact ⟨lift_iff I, fun side => ⟨boundary_paramGraded I side, boundary_iff I side⟩⟩
end
end K1_14_2_4_3_1_1
end
end
