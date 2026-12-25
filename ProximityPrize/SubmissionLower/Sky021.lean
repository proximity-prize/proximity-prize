import ProximityPrize.SubmissionLower.Sky016

set_option Elab.async true

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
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
    (hz : On G w J Γ) (p : Packet G w t h) (hl : 931 ≤ h) (hh : h ≤ 5349) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178402 (131071 + h) s < 129*p7000) {q : ℕ}
    (hD : s.1 ≤ q) (hW : 88024*s.2.2.2 ≤ 28896*q)
    (hspan : ∀ p, aeval (R:=Generic 1) (jet f (pick s)) p ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    (10000 : ℚ)*Γ.card ≤ (Kcost1 178402 (131071 + h) s : ℚ)*(q*lineH J) :=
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
theorem Fibre2.padded (hf₀ : Fibre2 C f₀) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hz : span (Generic 2) (f₀ '' (frame d w : Set R)) = ⊤)
    (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D) (hH : surfaceJ C ≤ 3490000)
    (hf : Fibre J f) (hJ : J.IsPrime) (hdJ : dim J = 1)
    (hs : Nonconstant J 3) (hl : C ≤ J)
    (he : f (MvPolynomial.X 3)^p7000 = f (MvPolynomial.X 4)) :
    ∃ d' w' : ℕ, d ≤ d' ∧ (d':ℚ) ≤ 101/100*D ∧ 88024*(w':ℚ) ≤ 28896*(101/100*D) ∧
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
  refine ⟨d+r,w+2*r,Nat.le_add_right _ _,?_,?_,hf.fill he (by change n ≤ m+(n-m); omega)⟩
  · push_cast
    linarith only [hr,hD,h₀]
  · push_cast
    linarith only [hr,hw,h₀]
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
  low : 931 ≤ h
  high : h ≤ 5349
  value : 36411+h ≤ P.L₀
  jet : 88024*(36411+h)+94660*28896 ≤ 88024*P.L
  doubled : 2*(131071+h) ≤ P.L₂
variable {P : Phase} {h : ℕ} {d w : ℕ} {D x : ℚ}
theorem tuning_first (hl : 931 ≤ h) (hh : h ≤ 1485) : Tuning Dual.first h := by
  constructor <;> (try simp only [Dual.first]) <;> omega
theorem tuning_second (hl : 1486 ≤ h) (hh : h ≤ 5349) : Tuning Dual.second h := by
  constructor <;> (try simp only [Dual.second]) <;> omega
theorem lam_formula {s : Cap4} (hs : s.2.1 ≤ s.1) (h : ℕ) :
    lamMode1 178402 (131071+h) s = (36411+h)*s.1+94660*s.2.1 := by
  change (262144+(131071+h)-2*178402)*(s.1-s.2.1)+(131071+h)*s.2.1 = _
  rw [show 262144+(131071+h)-2*178402 = 36411+h by omega,
    show 131071+h = (36411+h)+94660 by omega,Nat.mul_sub,Nat.add_mul (36411+h) 94660]
  have h₁ := Nat.mul_le_mul_left (36411+h) hs
  omega
theorem Tuning.jet_lam (ht : Tuning P h) {s : Cap4} (hs : s.2.1 ≤ s.1)
    (hd : (s.1:ℚ) ≤ D) (hw : 88024*(s.2.1:ℚ) ≤ 28896*D) :
    (lamMode1 178402 (131071+h) s : ℚ) ≤ P.L*D := by
  rw [lam_formula hs]
  push_cast
  have hn := (Nat.cast_nonneg _).trans hd
  have hk : 88024*(36411+(h:ℚ))+94660*28896 ≤ 88024*P.L := by exact_mod_cast ht.jet
  linarith only [mul_le_mul_of_nonneg_right hk hn,
    mul_le_mul_of_nonneg_left hd (show (0:ℚ) ≤ 36411+h by positivity),hw]
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {f : R →ₐ[Ω] E} {b : K} {G : Decoders} {Γ t : Finset K}
theorem Fibre.weighted (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (p : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (hx : (lamMode1 178402 (131071+h) s:ℚ) ≤ x) {W : System} (hW : Good W)
    (hw : ∀ m ∈ Quartz71.Census.Slice s, Physical.value (jet f (pick s)) m ∈ W.map f.toLinearMap)
    (hspan : ∀ q, MvPolynomial.aeval (R:=Generic 1) (jet f (pick s)) q ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    reciprocal x * Γ.card ≤ mixed J [W] := by
  have h₀ := mixed_nonneg (I:=J) (l:=[W]) (by simpa [ProperList] using hW) hd
  rcases (reciprocal_nn x).eq_or_lt with he|he
  · rw [← he,zero_mul];exact h₀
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
set_option Elab.async true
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
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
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
  time : 171/20000 ≤ u
  degree : 0 < n
  reverse : 0 ≤ n'
  height : 0 ≤ H
  cap : u*n' ≤ 49/1000*p
inductive Price (n n' H N : ℚ) : Prop where
  | value (bound : N ≤ 10279*H)
  | seed (bound : N ≤ p*3*n/1000+n')
  | rectangle (bound : N ≤ 10279/1000*(9*n*n'/1000+1000*H))
  | relation {a j δ : ℚ}
      (ha : 1 ≤ a) (hj : 1 ≤ j) (hn : Rect.Narrow 9 v 1000 n a j)
      (hd : δ*n ≤ (a*j+a+j)*(a*n'+j*H))
      (bound : N ≤ 89/10*j*(p*a+δ)+j)
variable {u n n' H N a j δ : ℚ}
theorem μ_min (u : ℚ) : 1/3 ≤ μ u := le_max_right _ _
theorem μ_pos (u : ℚ) : 0 < μ u := lt_of_lt_of_le (by norm_num) (μ_min u)
theorem Caps.pos (h : Caps u n n' H) : 0 < u := by linarith only [h.time]
theorem Caps.small (h : Caps u n n' H) : n' ≤ 980/171*p := by
  linarith only [h.cap,mul_le_mul_of_nonneg_right h.time h.reverse]
theorem Caps.loss (h : Caps u n n' H) : 10516*H ≤ 600000000*(41/20000)*u*H :=
  mul_le_mul_of_nonneg_right (by linarith only [h.time]) h.height
theorem Caps.rectangle (h : Caps u n n' H) :
    10279/1000*(9*n*n'/1000+1000*H) ≤ bill u n n' H := by
  have h₀ : 10279/1000*9*n'/1000 ≤ μ u * p := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) p_pos.le)
    rw [div_mul_eq_mul_div _ u p]
    apply (le_div_iff₀ h.pos).mpr
    linarith only [h.cap,p_pos]
  unfold bill error
  linarith only [mul_le_mul_of_nonneg_right h₀ h.degree.le,h.loss,h.reverse,h.height,h.degree]
theorem Caps.value (h : Caps u n n' H) : 10279*H ≤ bill u n n' H := by
  apply le_trans _ h.rectangle
  linarith only [mul_nonneg h.degree.le h.reverse]
theorem Caps.seed (h : Caps u n n' H) : p*3*n/1000+n' ≤ bill u n n' H := by
  have hh := mul_le_mul_of_nonneg_right (μ_min u) (mul_nonneg p_pos.le h.degree.le)
  unfold bill error
  linarith only [hh,h.loss,h.reverse,h.height,h.degree,mul_nonneg p_pos.le h.degree.le]
theorem Caps.relation_height (h : Caps u n n' H) (ha : 1 ≤ a) (hj : 1 ≤ j)
    (hn : Rect.Narrow 9 v 1000 n a j)
    (hd : δ*n ≤ (a*j+a+j)*(a*n'+j*H)) :
    j*δ ≤ (v+1/1000)*v*n*n' + v*(1000/9)*n' + 3*v*(1000/9)^2*H := by
  have hv := test.pos
  have h₀ : 0 ≤ a := by linarith only [ha]
  have h₁ : 0 ≤ j := by linarith only [hj]
  have h₂ : a*j+a ≤ (v+1/1000)*n := by linarith only [hn.area,hn.horizontal]
  have h₃ : j ≤ 1000/9 := by linarith only [hn.vertical]
  have h₄ : a*j+a+j ≤ 3*v*n := by
    linarith only [hn.area,mul_le_mul_of_nonneg_left hj h₀,mul_le_mul_of_nonneg_left ha h₁]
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
def A : ℚ := 3042400/88024
def B : ℚ := 262360/88024
def V : ℚ := 92151602049024/682029720077824
def E₁ : ℚ := 17281/1000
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
  early : 3*P.early*(23/5000:ℚ)*(171/20000-gap) ≤ P.late*(171/20000:ℚ)^2
  late : 3*P.late*(23/5000:ℚ)*(261/20000-gap) ≤ P.late*(261/20000:ℚ)^2
  eta : P.late*p*norm E*E ≤ 3*gap*scale
  cap : (7661/200)*reverseNorm E*E ≤ 49/1000*p*gap
  forward : (7661/200)*norm E*E ≤ 17/2000*p*gap
  line : P.L₀+94660*θ ≤ P.L
  high : 2*max (94660+(P.L₀:ℚ)) (P.L₀/θ) ≤ P.L₂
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
theorem Frame.census_caps (h : Frame P E) (ha : val 900000 < z.t)
    {n n' H : ℚ} (hn : 0 < n) (hn' : 0 ≤ n') (hh : 0 ≤ H)
    (hcap : (z.t-9/20000)*gap*n' ≤ (7661/200)*reverseNorm E*E) :
    Caps (z.t-9/20000) n n' H := by
  norm_num [val,unit,Certificate.rat] at ha
  refine ⟨by linarith only [ha],hn,hn',hh,?_⟩
  apply le_of_mul_le_mul_right _ gap_pos
  linarith only [hcap,h.cap]
theorem Frame.census_forward (h : Frame P E) (ha : val 900000 < z.t)
    {n : ℚ} (hn : 0 ≤ n) (hcap : (z.t-9/20000)*gap*n ≤ (7661/200)*norm E*E) : n < p := by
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
  limit : z.N ≤ 246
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
def perDegree (l u b top : ℕ) : ℕ :=
  max («over» l top) («over» (times l u) (b-l/2))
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
  decide (unit*unit ≤ w.X * P.payoutN 5550000 0)
theorem Weights.free_sound (hp : 0 < P.C)
    (h : w.free P = true) (ht : z.t = val 5800000)
    (hb : z.Basic) (hf : z.family = .base)
    (hq : P.Plain z) : z.N ≤ w.charge p z := by
  have ha : Active z (val 5550000) := by
    unfold Active
    rw [ht]
    norm_num [val,unit,rat]
  have hh : val (P.payoutN 5550000 0)*z.N ≤ z.Q := by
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
def Axis.check (a : Axis) : Bool :=
  decide ((a.root+23*a.z)^2 ≤ 4*52152*a.z*unit ∧ (a.z = 0 → a.root = 0))
/-- Near the right end of a window we can use a second supporting
line for the reciprocal, because the admissible degree times the
elapsed time is bounded by the phase constant. -/
def Phase.allowance (P : Phase) (r : ℚ) : ℚ :=
  if P.L ≤ 68971 ∧ P.C ≤ 1960000000 then
    min (val P.loss) (max 0 (209/10-280*r))
  else val P.loss
def Phase.allowanceN (P : Phase) (n : ℕ) : ℕ :=
  if P.L ≤ 68971 ∧ P.C ≤ 1960000000 then
    min P.loss (2090000000-280*n)
  else P.loss
theorem Phase.allowance_val (P : Phase) (n : ℕ) :
    val (P.allowanceN n) = P.allowance (val n) := by
  unfold allowanceN allowance
  split
  · rw [val_min,val_ramp,val_scale]
    norm_num [val,unit,Certificate.rat]
  rfl
def Phase.AxisPaid (P : Phase) (z : Entry) (x : ℚ) : Prop :=
  ∀ r, Active z r → ∀ u,
    (∀ d : ℚ, 0 < d → d*r ≤ val P.C →
      u ≤ 52152*r/d + x*r*max 0 (d-23)) →
    P.payout r (val P.axis * max 0 (u-P.allowance r*r))*z.N ≤ z.Q
structure Axis.Matches (a : Axis) (P : Phase) (z : Entry) : Prop where
  family : z.family = a.family
  G : val a.G ≤ z.G
  H : val a.H ≤ z.H
  J : val a.J ≤ z.J
  g : val a.g*z.N ≤ z.G
  h : val a.h*z.N ≤ z.H
  j : val a.j*z.N ≤ z.J
  price : if a.z = 0 then P.Plain z else P.AxisPaid z (val a.z)
def Axis.income (a : Axis) (P : Phase) (r : ℕ) : ℕ :=
  let tangent := times a.root r
  if a.z*P.C^2 ≤ 52152*r^2*unit ∧ 23*r ≤ P.C then
    max tangent («over» (times (52152*r) r) P.C + times a.z (P.C-23*r))
  else tangent
def Axis.rate (a : Axis) (P : Phase) (r : ℕ) : ℕ :=
  if a.z = 0 then 0 else
  times P.axis (a.income P r - timesUp (P.allowanceN r) r)
variable {a : Axis} {P : Phase} {z : Entry} {W : Window} {r d : ℚ}
theorem Axis.root_bound (hc : a.check = true) :
    (val a.root+23*val a.z)^2 ≤ 4*52152*val a.z := by
  obtain ⟨hs,_⟩ := of_decide_eq_true hc
  have hh := Nat.cast_le (α := ℚ) |>.mpr hs
  push_cast at hh
  unfold val rat
  have hu := unit_q
  field_simp
  linarith only [hh]
theorem Axis.tangent (hc : a.check = true) (hr : 0 < r) (hd : 0 < d) :
    val a.root*r ≤ 52152*r/d+val a.z*r*max 0 (d-23) := by
  have hx := root_bound hc
  have hu : (val a.root+23*val a.z)*d ≤ 52152+val a.z*d^2 := by
    by_contra! hlt
    have hp := mul_pos (by norm_num : (0:ℚ)<4*52152) (sub_pos.mpr hlt)
    linarith only [hp,mul_le_mul_of_nonneg_right hx (sq_nonneg d),
      sq_nonneg ((val a.root+23*val a.z)*d-2*52152)]
  have hz : val a.root ≤ 52152/d+val a.z*max 0 (d-23) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (d-23)) (val_nn a.z)
    apply le_trans _ (add_le_add_right h₁ _)
    field_simp
    linarith only [hu]
  rw [← div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right hz hr.le]
theorem Axis.endpoint (hP : 0 < P.C) (hr : 0 < r) (hd : 0 < d)
    (hc : d*r ≤ val P.C) (hz : val a.z*(val P.C)^2 ≤ 52152*r^2) :
    52152*r*r/val P.C+val a.z*(val P.C-23*r) ≤
      52152*r/d+val a.z*r*max 0 (d-23) := by
  have hv := val_pos hP
  have h₁ : val a.z*d*val P.C ≤ 52152*r := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [hz,mul_le_mul_of_nonneg_left hc (mul_nonneg (val_nn a.z) hv.le)]
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_left (le_max_right (0 : ℚ) (d-23)) (mul_nonneg (val_nn a.z) hr.le)) _)
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h₁)]
theorem Axis.income_le {n : ℕ} (hc : a.check = true) (hP : 0 < P.C) (hn : 0 < val n)
    (hd : 0 < d) (he : d*val n ≤ val P.C) :
    val (a.income P n) ≤ 52152*val n/d + val a.z*val n*max 0 (d-23) := by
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
    · have hh := times_le a.z (P.C-23*n)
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
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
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
def Axis.passes (a : Axis) (s : Score) (P : Phase) (W : Window) : Bool :=
  !a.allowed W ||
    let q := P.payoutN W.r (a.rate P W.r)
    s.pass a.family a.g (max a.h (times P.s q)) a.j q
structure Catalog where
  size : ℕ
  item : ℕ → Axis
def Catalog.valid (D : Catalog) : Bool :=
  allN D.size fun i => (D.item i).check
def Catalog.axes (D : Catalog) (s : Score) (P : Phase) (W : Window) : Bool :=
  allN D.size fun i => (D.item i).passes s P W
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
theorem Catalog.sound (hp : 0 < P.C) (hd : D.valid = true)
    (hi : W.Inside z) (hc : Charged P z) (hm : D.Contains P z)
    (hs : D.axes (w.atTime p W.t) P W = true) :
    z.N ≤ w.charge p z := by
  obtain ⟨i,hj,h⟩ := hm
  have ha := allN_eq.mp hs i hj
  change (D.item i).passes _ _ _ = true at ha
  rw [Axis.passes,h.allowed hi,Bool.not_true,Bool.false_or] at ha
  have hq := h.charge hi hp hc.toBasic (allN_eq.mp hd i hj)
  refine Score.sound hi.right hc.samples ⟨h.family,h.g,?_,h.j,hq⟩ ha
  rw [val_max,max_mul_of_nonneg _ _ hc.samples]
  exact max_le h.h (hc.height_paid hq)
theorem Axis.Matches.of_bounds {g h j b N : ℚ}
    (hf : z.family = a.family) (hg : val a.G ≤ g) (hh : val a.H ≤ h) (hj : val a.J ≤ j)
    (hg' : g ≤ z.G) (hh' : h ≤ z.H) (hj' : j ≤ z.J) (hn : z.N ≤ N)
    (hc : val a.g*N ≤ g) (hd : val a.h*N ≤ h) (he : val a.j*N ≤ j)
    (hz : val a.z*N ≤ b)
    (hq : a.z = 0 → P.Plain z)
    (ha : a.z ≠ 0 → ∀ x ≥ 0, x*z.N ≤ b → P.AxisPaid z x) :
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
  7198*reciprocal (P.L₀*lowDegree x) / lowDegree x
def areaCost (x : ℚ) := max (val 3720000000*x) (val 1330000000*x^2+2)
def Phase.properRate (P : Phase) (x : ℚ) :=
  39354*reciprocal (P.L₂*x) / areaCost x
def graphCost (x h : ℚ) := val 203952*x^2+val 3719*h^2+val 321*x*h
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
      z.N ≤ val 546709*x*h + val 146867*y
inductive LowCase : Family → ℕ → ℕ → Prop where
  | medium : LowCase .weak (246*unit) 0
  | front : LowCase .front (246*unit) 0
  | cheap : LowCase .base 362221118 0
inductive Linked (P : Phase) (z : Entry) : Prop where
  | proper (hf : z.family = .full)
      (hb : ∀ x ≥ z.G, Price z (P.properRate x) 0 246)
      (hq : ∀ x ≥ z.G, P.Projected z (fun _ => jetDegree x))
  | graph (hf : z.family = .full)
      (hb : ∀ x ≥ z.G, ∀ h ≥ z.H-z.G/2, Price z (1/graphCost x h) 0 246)
      (hq : P.LargePaid z)
  | dormant (hf : z.family = .full) (hb : P.Sleeping z) (hq : P.LargePaid z)
  | low {top ρ : ℕ} (hf : LowCase z.family top ρ)
      (hb : ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val top))
      (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x))
inductive Local (P : Phase) (D : Catalog) (z : Entry) : Prop where
  | free (ht : z.t = val 5800000) (hf : z.family = .base) (hq : P.Plain z)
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
  C.Span P (val 101000000*((E+2)/(t-val 250000)))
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
  apply line_charge hf ha (div_pos hf.cart_pos ha.2.1)
  apply Span.mono h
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
theorem price_ceiling (hL : P.L ≤ 72835) (hd : D ≤ 3252) :
    D ≤ 800000*reciprocal (P.L*D) := by
  have hl : (P.L:ℚ) ≤ 72835 := by exact_mod_cast hL
  have hx := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L)
  have hr := reciprocal_anti (v:=72835*3252) (by linarith only [hl,hx] : P.L*D ≤ _)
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
theorem sheet_span (hd : dim C ≤ 2) (hL : P.L ≤ 72835) (hD : 0 ≤ D) (hu : D ≤ 3252)
    (h : reciprocal (P.L*D)*N ≤ D*(p7000*surfaceH C+surfaceJ C)+reciprocal (P.L*D)*surfaceN C) :
    (surfaceSheet C hd N).Span P D := by
  apply sheet_after hd (reciprocal_nn _) (mul_nonneg (mul_nonneg hD p_pos.le) (surfaceH_nn hd))
  unfold surfaceLoss
  rw [p_eq] at h
  linarith only [h,mul_le_mul_of_nonneg_right (price_ceiling hL hu) (surfaceJ_nn hd)]
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
theorem Fibre2.samples (hf₀ : Fibre2 C f₀) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hz : span (Generic 2) (f₀ '' (frame d w : Set R)) = ⊤)
    (h₁ : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    reciprocal (P.L*(101/100*D))*Γ.card ≤ (101/100*D)*(p7000*surfaceH C+surfaceJ C)+
      reciprocal (P.L*(101/100*D))*surfaceN C := by
  apply graph_aggregate hC hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
  · intro J hj hdJ hl hm hs hu hn' Γ' hsub hg'
    apply via_line hj hdJ hs
    intro E _ _ _ _ _ f hf
    rw [hf.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm
    obtain ⟨d',w',he,hd',hw',hz'⟩ := hf₀.padded hC hd hi hz hD hw hH hf hj hdJ hs hl hm
    exact (hf.full_price hdJ.le hu hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hd' hw' hz').trans
      (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
  have he : (1:ℚ) ≤ d := by exact_mod_cast h₁
  have hv : reciprocal (P.L*(101/100*D)) ≤ 10/89 := min_le_left _ _
  linarith only [hv,he,hD]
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
  small : finrank k E ≤ 1000 → N ≤ 10279*H
  value : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → horizontal F = 0 →
    0 < F.natDegree → F.natDegree ≤ 1000 → N ≤ 10279*H
  span : let A := breadth 9 (finrank k E) 1000
    support k α β A 1000 = ⊤ → N ≤ 10279/1000*(A*n'+1000*H)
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
        have ht := hc.small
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
  cart : ∀ i ∈ I, val 900000 < z.t → (s i).Cartesian P E z.t
  curve : ∀ j ∈ J, val 900000 < z.t → (l j).Main z.t
  samples : val 900000 < z.t → z.N ≤ (∑ i ∈ I, (s i).N) + ∑ j ∈ J, (l j).N
  charge : val 900000 < z.t →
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
    (hc : d*r ≤ val P.C) (hl : P.L ≤ 68971) (hv : P.C ≤ 1960000000) :
    (52152-max 0 (209/10-280*r)*d)*val 101000000*p ≤
      reciprocal (P.L*(val 101000000*d))*scale := by
  let e := max 0 (1-P.L*(val 101000000*d)/274860000)
  have he : 0 ≤ e := le_max_left _ _
  have hh : 1-(68971:ℚ)*(101/100*d)/274860000 ≤ e := by
    apply le_trans _ (le_max_right _ _)
    have hb : (P.L:ℚ) ≤ 68971 := by exact_mod_cast hl
    norm_num [val,unit,Certificate.rat]
    linarith only [mul_le_mul_of_nonneg_right hb hd.le]
  have ht : (val P.C) ≤ 98/5 := (val_le.mpr hv).trans (by norm_num [val,unit,Certificate.rat])
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (209/10-280*r)) hd.le
  have h₂ : (969*e-289)/1369/(4001/1000) ≤ e^2/(4001/1000*(1+e)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [sq_nonneg (20*e-17)]
  change _ ≤ min (10/89) (e^2/(4001/1000*(1+e))) * scale
  rw [min_mul_of_nonneg _ _ scale_pos.le]
  apply le_min
  · have h₀ := mul_nonneg (le_max_left (0:ℚ) (209/10-280*r)) hd.le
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
    rcases min_choice (val P.loss) (max 0 (209/10-280*r)) with he|he
    · rw [he]
      exact h.tangent hp hd
    rw [he]
    have h₂ := mul_le_mul_of_nonneg_right (local_line hd hc hcfg.1 hcfg.2) C.samples
    apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0 < 101000000 by decide)) p_pos)
    apply le_of_mul_le_mul_right _ hd
    unfold Span at h
    generalize max (0:ℚ) (209/10-280*r) = loss at h₂ ⊢
    field_simp
    linarith only [h,h₂]
  exact h.tangent hp hd
structure Sheet.Axis (C : Sheet) (P : Phase) (r f : ℚ) : Prop where
  span : ∃ d : ℚ, 0 < d ∧ d*r ≤ val P.C ∧ f*max 0 (d-23) ≤ C.n ∧
    C.Span P (val 101000000*d)
theorem Sheet.Axis.bound (h : C.Axis P r f) (hf : Frame P E)
    (hp : P.Tangent) (ha : Active z r) (hx : x*C.N ≤ B*f)
    (hu : ∀ d : ℚ, 0 < d → d*r ≤ val P.C →
      u ≤ 52152*r/d + x*r*max 0 (d-23)) :
    val P.axis * max 0 (u-P.allowance r*r)*C.N ≤ C.q E z.t := by
  obtain ⟨d,hd,hc,hn,hs⟩ := h.span
  have h₀ : (u-P.allowance r*r)*C.N ≤ r*C.mass := by
    have he := hu d hd hc
    rw [← div_mul_eq_mul_div] at he
    unfold mass
    have h₁ := mul_le_mul_of_nonneg_right hx (le_max_left 0 (d-23))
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
    (hs : ∀ i ∈ I, ∀ r, Active z r → (s i).Axis P r f) :
    P.AxisPaid z x := by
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
    (hn : 0 ≤ n) (hn' : 13/2000*n ≤ g)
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
    (hn : 0 ≤ n) (hn' : 13/2000*n ≤ g) (hH : H' ≤ 1720000)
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
theorem away_accident (hg : 1 ≤ g) (ha : a₁ ≤ 1000000) (hn : 0 ≤ n) (hn' : 13/2000*n ≤ g)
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
    (hL : P.L ≤ 72835) (hH : 0 ≤ H) (hn : 0 ≤ N)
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

/- AtlasRestrict71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι K : Type} [Field K] [Fintype τ] [Fintype ι]
variable (e : (τ ⊕ ι) ≃ σ)
variable {A : ι → ℕ} {F : Set (σ →₀ ℕ)} {H : Set (τ →₀ ℕ)}
variable {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
def keep (d : σ →₀ ℕ) : τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (e (.inl j))
def omitExp (d : σ →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (e (.inr j))
@[simp] theorem keep_at (d : σ →₀ ℕ) (j : τ) : keep e d j = d (e (.inl j)) := rfl
@[simp] theorem omit_at (d : σ →₀ ℕ) (j : ι) : omitExp e d j = d (e (.inr j)) := rfl
theorem generic_monomial (d : σ →₀ ℕ) (c : K) :
    generic e K (monomial d c) =
    monomial (keep e d) (coeffMap K ι (monomial (omitExp e d) c)) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [show keep e 0 = 0 by ext; simp,show omitExp e 0 = 0 by ext; simp]
    simp only [monomial_zero',← algebraMap_eq,AlgHom.commutes]
    rfl
  | single_add i n d _ _ ih =>
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [add_comm,monomial_add_single,map_mul,map_pow,ih]
    cases j with
    | inl j =>
      rw [generic_left,← monomial_add_single]
      have h₁ : keep e (d + Finsupp.single (e (.inl j)) n) =
          keep e d + Finsupp.single j n := by ext i;simp [Finsupp.single_apply]
      have he : omitExp e (d + Finsupp.single (e (.inl j)) n) = omitExp e d := by
        ext i;simp
      rw [he,h₁]
    | inr j =>
      have he : keep e (d + Finsupp.single (e (.inr j)) n) = keep e d := by
        ext i;simp
      have ht : omitExp e (d + Finsupp.single (e (.inr j)) n) =
          omitExp e d + Finsupp.single j n := by
        ext i;simp [Finsupp.single_apply]
      rw [he,ht,monomial_add_single,map_mul,map_pow]
      rw [show MvPolynomial.X (e (.inr j)) = seedPoly e K j from rfl,generic_right,algebraMap_eq,
        ←map_pow,mul_comm,C_mul_monomial,mul_comm]
theorem generic_left_le (h : ∀ d ∈ F, keep e d ∈ H) (hv : V ≤ restrictSupport K F) :
    liftSystem (Param K ι) (generic e K) V ≤ restrictSupport (Param K ι) H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [as_sum f,map_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [generic_monomial]
  apply (mem_restrictSupport_iff _).mpr
  intro a ha
  have he := mem_support_iff.mp ha
  rw [coeff_monomial] at he
  split at he
  · subst a
    exact h d ((mem_restrictSupport_iff _).mp (hv hf) hd)
  · contradiction
theorem generic_right_mem (h : ∀ d ∈ F, omitExp e d ∈ cubeSet A)
    (hf : f ∈ restrictSupport K F) (a : τ →₀ ℕ) :
    (generic e K f).coeff a ∈ (cube K A).map (coeffMap K ι).toLinearMap := by
  rw [as_sum f,map_sum,coeff_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [generic_monomial,coeff_monomial]
  split
  · refine Submodule.mem_map_of_mem ?_
    apply (mem_restrictSupport_iff _).mpr
    intro b hb
    change b ∈ (monomial (omitExp e d) (f.coeff d)).support at hb
    have he := mem_support_iff.mp hb
    rw [coeff_monomial] at he
    split at he
    · subst b
      exact h d ((mem_restrictSupport_iff _).mp hf hd)
    · contradiction
  · exact Submodule.zero_mem _
theorem generic_lift_le (h : ∀ a ∈ H, ∃ d ∈ F, keep e d = a ∧ omitExp e d = 0) :
    restrictSupport (Param K ι) H ≤ liftSystem (Param K ι) (generic e K) (restrictSupport K F) := by
  intro f hf
  rw [as_sum f]
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨d,hd,rfl,h₀⟩ := h _ ((mem_restrictSupport_iff _).mp hf ha)
  have hx : monomial d 1 ∈ restrictSupport K F := by
    rw [mem_restrictSupport_iff]
    simpa [support_monomial] using hd
  have hu := change_mem (Param K ι) (generic e K) hx
  rw [generic_monomial,h₀,monomial_zero',map_one,map_one] at hu
  simpa only [smul_monomial,smul_eq_mul,mul_one] using
    Submodule.smul_mem _ (f.coeff (keep e d)) hu
end Atlas71.Multi
end
end

/- AtlasWOrd71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
variable {x : σ → K} {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
def WOrd (w : σ → ℕ) (x : σ → K) (f : MvPolynomial σ K) (t : ℕ) :=
  ∀ d ∈ (around x f).support, t ≤ Finsupp.weight w d
theorem around_eval (x : σ → K) (f : MvPolynomial σ K) :
    (around x f).coeff 0 = aeval x f := by
  change (constantCoeff.comp (around x).toRingHom) f = (aeval x).toRingHom f
  congr 1
  ext <;> simp [around]
theorem around_partial (x : σ → K) (i : σ) (f : MvPolynomial σ K) :
    around x (pderiv i f) = pderiv i (around x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [around]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,hp,map_mul,pderiv_mul]
    by_cases h : j = i
    · subst j; simp [around]
    · simp [around,pderiv_X_of_ne h]
theorem support_partial {i : σ} (h : d ∈ (pderiv i f).support) :
    d + Finsupp.single i 1 ∈ f.support := by
  rw [mem_support_iff,coeff_pderiv] at h
  exact mem_support_iff.mpr (left_ne_zero_of_mul h)
theorem support_remove {i : σ} (h : d ∈ f.support) (hp : 0 < d i)
    (hc : (d i : K) ≠ 0) : d - Finsupp.single i 1 ∈ (pderiv i f).support := by
  have hi : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hp
  rw [mem_support_iff,coeff_pderiv,tsub_add_cancel_of_le hi,← Nat.cast_add_one]
  rw [Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.sub_add_cancel hp]
  exact mul_ne_zero (mem_support_iff.mp h) hc
theorem WOrd.lower (h : WOrd w x f t) (hs : s ≤ t) : WOrd w x f s :=
  fun d hd => hs.trans (h d hd)
theorem WOrd.partial (h : WOrd w x f t) (i : σ) :
    WOrd w x (pderiv i f) (t - w i) := by
  intro d hd
  rw [around_partial] at hd
  have hh := h _ (support_partial hd)
  rw [map_add,Finsupp.weight_single,one_smul] at hh
  omega
theorem WOrd.mul (h : WOrd w x f t) (h' : WOrd w x g s) :
    WOrd w x (f*g) (t+s) := by
  intro d hd
  rw [map_mul] at hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add]
  exact Nat.add_le_add (h a ha) (h' b hb)
theorem WOrd.vanish (h : WOrd w x f t) (ht : 0 < t) : aeval x f = 0 := by
  by_contra hn
  rw [← around_eval] at hn
  have hu := h _ (mem_support_iff.mpr hn)
  rw [map_zero] at hu;omega
end Atlas71.Multi
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasExtended71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L]
variable {x : σ → K} {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
theorem WOrd.add (h : WOrd w x f t) (h' : WOrd w x g t) : WOrd w x (f+g) t := by
  intro d hd
  rw [map_add] at hd
  exact (Finset.mem_union.mp (support_add hd)).elim (h d) (h' d)
theorem WOrd.zero (w : σ → ℕ) (x : σ → K) (t : ℕ) : WOrd w x 0 t := by
  intro d hd
  simp at hd
theorem WOrd.smul (h : WOrd w x f t) (c : K) : WOrd w x (c • f) t := by
  rw [← C_mul']
  exact WOrd.mul (t:=0) (fun _ _ => Nat.zero_le _) h |>.lower (by omega)
theorem around_map (φ : K →+* L) (x : σ → K) (f : MvPolynomial σ K) :
    around (φ ∘ x) (MvPolynomial.map φ f) = MvPolynomial.map φ (around x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [around]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp [around]
theorem WOrd.map (h : WOrd w x f t) (φ : K →+* L) :
    WOrd w (φ ∘ x) (MvPolynomial.map φ f) t := by
  intro d hd
  rw [around_map] at hd
  exact h d (support_map_subset _ _ hd)
theorem WOrd.raise {v : σ → ℕ} (h : WOrd w x f t)
    (a : ℕ) (hv : ∀ j, a*w j ≤ v j) : WOrd v x f (a*t) := by
  intro d hd
  refine (Nat.mul_le_mul_left a (h d hd)).trans ?_
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,Finset.mul_sum]
  exact sum_le_sum fun j _ => by rw [mul_left_comm];exact Nat.mul_le_mul_left _ (hv j)
theorem box_partial {ι : Type} (e : (Fin 3 ⊕ ι) ≃ σ) {D m : ℕ} {A : ι → ℕ}
    (h : f ∈ boxSpace e K D m A) (j : σ) :
    pderiv j f ∈ boxSpace e K D m A := by
  apply (mem_restrictSupport_iff _).mpr
  intro d hd
  obtain ⟨ha,hb,hc⟩ := (mem_restrictSupport_iff K).mp h (support_partial hd)
  simp only [Finsupp.add_apply] at ha hb hc
  exact ⟨by omega,by omega,fun i => (Nat.le_add_right _ _).trans (hc i)⟩
theorem larger_rank (L : Type) [Field L] [Algebra K L] (ord : MonomialOrder σ)
    (V : Submodule K (MvPolynomial σ K)) (W : Submodule L (MvPolynomial σ L))
    [Module.Finite K V] [Module.Finite L W]
    (h : ∀ f ∈ V, MvPolynomial.map (algebraMap K L) f ∈ W) :
    Module.finrank K V ≤ Module.finrank L W := by
  obtain ⟨T,p,hT,hp⟩ := pivot_card ord V
  let q := fun i => MvPolynomial.map (algebraMap K L) (p i)
  have hn : ∀ i, q i ≠ 0 := fun i => (map_ne_zero_iff _
    (MvPolynomial.map_injective _ (algebraMap K L).injective)).mpr (hp i).2.1
  have hd : ∀ i, ord.degree (q i) = i.val := by
    intro i
    rw [← (hp i).2.2]
    simp only [q,MonomialOrder.degree,support_map_of_injective _ (algebraMap K L).injective]
  have li := distinct_leaders ord q hn (by
    intro a b hab;simp only [hd] at hab;exact Subtype.ext hab)
  refine hT.trans ?_
  simpa only [Fintype.card_coe] using!
    (li.codRestrict W (fun i => h _ (hp i).1)).fintype_card_le_finrank
end Atlas71.Multi
end
end

/- AtlasNet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
structure Net (K σ : Type) [Field K] where
  w : σ → ℕ
  T : ℕ
  V : ℕ → Submodule K (MvPolynomial σ K)
  initial : 1 ∈ V 0
  nested : Antitone V
  derive : ∀ t f, f ∈ V t → ∀ i, pderiv i f ∈ V (t - w i)
  bound : ∀ i, 0 < w i
variable (N : Net K σ)
def Net.atLevel (I : Ideal R) (t : ℕ) := ∃ f ∈ N.V t, f ∉ I
def Net.top (I : Ideal R) := Nat.findGreatest (N.atLevel I) N.T
theorem Net.attain (hi : I ≠ ⊤) : N.atLevel I (N.top I) :=
  Nat.findGreatest_spec (Nat.zero_le _) ⟨1,N.initial,fun h => hi (Ideal.eq_top_iff_one _ |>.mpr h)⟩
theorem Net.top_le (I : Ideal R) : N.top I ≤ N.T := Nat.findGreatest_le _
theorem Net.vanish (ht : t ≤ N.T) (hi : N.top I < t) (hf : f ∈ N.V t) : f ∈ I :=
  Classical.byContradiction fun hn => Nat.findGreatest_is_greatest hi ht ⟨f,hf,hn⟩
theorem Net.anti (h : I ≤ J) : N.top J ≤ N.top I :=
  Nat.findGreatest_mono_left (fun _ ⟨f,hf,hn⟩ => ⟨f,hf,fun hi => hn (h hi)⟩) _
def atImage (δ : R →ₐ[K] L) := fun j => δ («X» j)
def original (L : Type) [Field L] [Algebra K L] := MvPolynomial.map (σ:=σ) (algebraMap K L)
theorem image_eval (δ : R →ₐ[K] L) (f : R) :
    aeval (atImage δ) (original L f) = δ f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [original]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp => rw [map_mul,map_mul,hp,map_mul];simp [original,atImage]
def Net.Valid (p : ℕ) := ∀ i, N.T ≤ p * N.w i
theorem Net.order [Finite σ] (δ : R →ₐ[K] L) {p : ℕ} [CharP L p] (ha : N.Valid p)
    (ht : t ≤ N.T) (hf : f ∈ N.V t) :
    WOrd N.w (atImage δ) (original L f) (t - N.top (RingHom.ker δ)) := by
  let _ := Fintype.ofFinite σ
  induction t using Nat.strong_induction_on generalizing f with
  | ind t ih =>
    intro d hd
    by_contra! he
    by_cases hz : d = 0
    · rw [hz,mem_support_iff,around_eval,image_eval] at hd
      rw [hz,map_zero] at he
      exact hd (N.vanish ht (by omega : N.top (RingHom.ker δ) < t) hf)
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hz
    have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have h₁ : d i * N.w i ≤ Finsupp.weight N.w d := by
      rw [Finsupp.weight_eq_sum]
      exact single_le_sum (f:=fun j => d j • N.w j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hc : (d i : L) ≠ 0 := by
      intro hm
      have h₂ := Nat.mul_le_mul_right (N.w i) (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff L p _).mp hm))
      have := ha i;omega
    have hx := support_remove hd hp hc
    rw [← around_partial,original,pderiv_map] at hx
    have hv := N.bound i
    have hi' := ih (t-N.w i) (by omega) (by omega) (N.derive t f hf i) _ hx
    have := Finsupp.weight_sub_single_add (w:=N.w) (Finsupp.mem_support_iff.mp hi)
    omega
end Atlas71.Multi
end
end

/- AtlasBottom71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L]
variable {x : σ → K} {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
lemma inf_weight_mul_field {F σ : Type*} [Field F] (φ : (σ →₀ ℕ) → ℕ)
    (hφ : ∀ a b, φ (a + b) = φ a + φ b) {f g : MvPolynomial σ F} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).support.inf' (support_nonempty.mpr (mul_ne_zero hf hg)) φ = f.support.inf' (support_nonempty.mpr hf) φ + g.support.inf' (support_nonempty.mpr hg) φ := by
  classical
  refine le_antisymm ?_ ?_
  swap
  · rw [Finset.le_inf'_iff]
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
    rw [hφ]
    exact Nat.add_le_add (Finset.inf'_le _ ha) (Finset.inf'_le _ hb)
  · let Mf := f.support.inf' (support_nonempty.mpr hf) φ
    let Mg := g.support.inf' (support_nonempty.mpr hg) φ
    let fTop : MvPolynomial σ F := ∑ a ∈ f.support.filter (fun a => φ a = Mf), MvPolynomial.monomial a (f.coeff a)
    let gTop : MvPolynomial σ F := ∑ b ∈ g.support.filter (fun b => φ b = Mg), MvPolynomial.monomial b (g.coeff b)
    have hfTop_c : ∀ a, fTop.coeff a = if φ a = Mf then f.coeff a else 0 := fun a => by
      dsimp only [fTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ a = Mf
      · rw [ite_eq_left h1]
        by_cases ha : a ∈ f.support
        · rw [ite_eq_left ⟨ha, h1⟩]
        · rw [ite_eq_right (fun h => ha h.1), MvPolynomial.notMem_support_iff.mp ha]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hgTop_c : ∀ b, gTop.coeff b = if φ b = Mg then g.coeff b else 0 := fun b => by
      dsimp only [gTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ b = Mg
      · rw [ite_eq_left h1]
        by_cases hb : b ∈ g.support
        · rw [ite_eq_left ⟨hb, h1⟩]
        · rw [ite_eq_right (fun h => hb h.1), MvPolynomial.notMem_support_iff.mp hb]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hfTop_ne : fTop ≠ 0 := by
      obtain ⟨a0, ha0, hmax⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hf) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff a0) h0
      rw [hfTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp ha0 hc
    have hgTop_ne : gTop ≠ 0 := by
      obtain ⟨b0, hb0, hmax⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hg) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff b0) h0
      rw [hgTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp hb0 hc
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hfTop_ne hgTop_ne)
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul fTop gTop hm)
    have hfa1 : φ a1 = Mf := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp ha1; rw [hfTop_c, ite_eq_right hne] at this; exact this rfl
    have hgb1 : φ b1 = Mg := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp hb1; rw [hgTop_c, ite_eq_right hne] at this; exact this rfl
    have hcoeff_eq : (f * g).coeff (a1 + b1) = (fTop * gTop).coeff (a1 + b1) := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [hfTop_c, hgTop_c]
      by_cases ha : xy.1 ∈ f.support
      · by_cases hb : xy.2 ∈ g.support
        · have hleA : Mf ≤ φ xy.1 := Finset.inf'_le _ ha
          have hleB : Mg ≤ φ xy.2 := Finset.inf'_le _ hb
          have hsum : φ xy.1 + φ xy.2 = Mf + Mg := by
            rw [← hφ, Finset.mem_antidiagonal.mp hxy, hφ, hfa1, hgb1]
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [MvPolynomial.notMem_support_iff.mp hb]; split_ifs <;> simp
      · rw [MvPolynomial.notMem_support_iff.mp ha]; split_ifs <;> simp
    have hm_fg : a1 + b1 ∈ (f * g).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hm
    apply (Finset.inf'_le φ hm_fg).trans_eq
    rw [hφ, hfa1, hgb1]
def lowest (w : σ → ℕ) (f : MvPolynomial σ K) :=
  if h : f ≠ 0 then f.support.inf' (support_nonempty.mpr h) (Finsupp.weight w) else 0
theorem lowest_mul (w : σ → ℕ) (hf : f ≠ 0) (hg : g ≠ 0) :
    lowest w (f*g) = lowest w f + lowest w g := by
  rw [lowest,dite_eq_left (mul_ne_zero hf hg),lowest,dite_eq_left hf,lowest,dite_eq_left hg]
  exact inf_weight_mul_field _ (map_add _) hf hg
theorem le_lowest (hf : f ≠ 0) :
    t ≤ lowest w f ↔ ∀ d ∈ f.support, t ≤ Finsupp.weight w d := by
  rw [lowest,dite_eq_left hf,Finset.le_inf'_iff]
theorem around_injective (x : σ → K) : Function.Injective (around x) := by
  have h : (around (-x)).comp (around x) = AlgHom.id _ _ := by
    ext i
    simp [around]
  exact Function.LeftInverse.injective (g:=around (-x))
    (fun f => DFunLike.congr_fun h f)
theorem WOrd.iff_lowest (hf : f ≠ 0) :
    WOrd w x f t ↔ t ≤ lowest w (around x f) :=
  (le_lowest ((map_ne_zero_iff _ (around_injective x)).mpr hf)).symm
end Atlas71.Multi
end
end

/- AtlasCharts71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k ξ F R : Type*} [Field k] [Field F] [CommRing R]
local notation "A" => MvPolynomial σ k
local notation "S" => MvPolynomial ξ F
local notation "D" => thick (0 : ξ → F)
variable {I J P : Ideal (MvPolynomial σ k)}
variable {π : R →+* MvPolynomial σ k} {ρ : R →+* MvPolynomial ξ F}
variable {g : MvPolynomial σ k} {a b : R}
theorem local_unit {u : S} (hu : u ∉ D 1) {J : Ideal S} {m : ℕ} (hm : D (m+1) ≤ J)
    {x : S} (hx : x * u ∈ J) : x ∈ J := by
  let y : S := C ((aeval (0 : ξ → F) u)⁻¹)
  have hy : 1-u*y ∈ D 1 := by
    rw [thick_one] at hu ⊢
    dsimp only [y]
    rw [map_sub,map_one,map_mul,aeval_C]
    change 1-aeval (0 : ξ → F) u * (aeval (0 : ξ → F) u)⁻¹ = 0
    rw [mul_inv_cancel₀ hu,sub_self]
  have hz := hm (thick_pow (0 : ξ → F) (m+1) (Ideal.pow_mem_pow hy (m+1)))
  have hv (i : ℕ) (hi : x * (1-u*y)^i ∈ J) : x ∈ J := by
    induction i with
    | zero => simpa using hi
    | succ i ih =>
      apply ih
      have h := J.add_mem hi (J.mul_mem_right (y*(1-u*y)^i) hx)
      convert h using 1
      ring
  exact hv (m+1) (J.mul_mem_left _ hz)
def Represents (π : R →+* A) (ρ : R →+* S) (g : A) (a b : R) :=
  π a = g * π b ∧ ρ b ∉ D 1
structure ChartAt (π : R →+* A) (ρ : R →+* S) (P : Ideal A) : Prop where
  cover : ∀ g, ∃ a b, Represents π ρ g a b
  atPoint : ∀ x, π x ∈ P ↔ ρ x ∈ D 1
def chartIdeal (π : R →+* A) (ρ : R →+* S) (I : Ideal A) :=
  Ideal.map ρ (I.comap π)
def chartOrder (π : R →+* A) (ρ : R →+* S) (g : A) (t : ℕ) :=
  ∃ a b, Represents π ρ g a b ∧ ρ a ∈ D t
theorem chart_mem {x : R} (h : π x ∈ I) : ρ x ∈ chartIdeal π ρ I :=
  Ideal.mem_map_of_mem ρ (show x ∈ I.comap π from h)
theorem chart_colon (I : Ideal A) (h : Represents π ρ g a b) :
    chartIdeal π ρ (I.colon {g}) ≤ (chartIdeal π ρ I).colon {ρ a} := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change π x ∈ I.colon {g} at hx
  apply Submodule.mem_colon_singleton.mpr
  change ρ x * ρ a ∈ chartIdeal π ρ I
  rw [← map_mul]
  apply chart_mem
  rw [map_mul,h.1,← mul_assoc]
  exact I.mul_mem_right _ (Submodule.mem_colon_singleton.mp hx)
theorem chart_cut (c : ChartAt π ρ P) (I : Ideal A) (h : Represents π ρ g a b) (m : ℕ) :
    chartIdeal π ρ (I ⊔ Ideal.span {g}) ≤ chartIdeal π ρ I ⊔ Ideal.span {ρ a} ⊔ D (m+1) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change π x ∈ I ⊔ Ideal.span {g} at hx
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hz
  obtain ⟨v,w,hw⟩ := c.cover u
  have hm : π (x*b*w - v*a) ∈ I := by
    rw [map_sub,map_mul,map_mul,map_mul,← he,hw.1,h.1]
    convert I.mul_mem_right (π b * π w) hy using 1
    ring
  apply local_unit h.2 (m:=m) le_sup_right
  apply local_unit hw.2 (m:=m) le_sup_right
  apply Ideal.mem_sup_left
  have hs : ρ (x*b*w - v*a) ∈ chartIdeal π ρ I := chart_mem hm
  rw [map_sub,map_mul,map_mul,map_mul] at hs
  exact (sub_add_cancel _ _ : ρ x*ρ b*ρ w - ρ v*ρ a + ρ v*ρ a = _ ) ▸
    (Submodule.add_mem_sup hs (Ideal.mem_span_singleton.mpr ⟨ρ v,mul_comm _ _⟩))
end Atlas71
end
end

/- AtlasTesting71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k ξ F R : Type*} [Field k] [Field F] [CommRing R]
local notation "A" => MvPolynomial σ k
local notation "S" => MvPolynomial ξ F
local notation "D" => thick (0 : ξ → F)
variable {I J P : Ideal (MvPolynomial σ k)}
variable {π : R →+* MvPolynomial σ k} {ρ : R →+* MvPolynomial ξ F}
variable {g : MvPolynomial σ k} {a b : R}
variable [Finite ξ]
theorem chart_step (c : ChartAt π ρ P) (I : Ideal A) {t : ℕ} (hg : chartOrder π ρ g t) (m : ℕ) :
    localSize (chartIdeal π ρ I) 0 (m+t) ≤
      localSize (chartIdeal π ρ (I ⊔ Ideal.span {g})) 0 (m+t) +
      localSize (chartIdeal π ρ (I.colon {g})) 0 m := by
  obtain ⟨a,b,h,hg⟩ := hg
  refine (local_step _ _ _ 0 m t (chart_colon I h) hg).trans (Nat.add_le_add ?_ le_rfl)
  have he : chartIdeal π ρ (I ⊔ Ideal.span {g}) ⊔ D (m+t+1) ≤
      chartIdeal π ρ I ⊔ Ideal.span {ρ a} ⊔ D (m+t+1) :=
    sup_le (chart_cut c I h _) le_sup_right
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (Ideal.Quotient.factorₐ F he).toLinearMap) (Ideal.Quotient.factor_surjective he)
omit [Finite ξ] in
theorem chart_zero_order (c : ChartAt π ρ P) (g : A) : chartOrder π ρ g 0 := by
  obtain ⟨a,b,h⟩ := c.cover g
  exact ⟨a,b,h,by rw [thick_at_zero,pow_zero,Ideal.one_eq_top]; trivial⟩
omit [Finite ξ] in
theorem chart_one_order (c : ChartAt π ρ P) (hg : g ∈ P) : chartOrder π ρ g 1 := by
  obtain ⟨a,b,h⟩ := c.cover g
  refine ⟨a,b,h,(c.atPoint a).mp ?_⟩
  rw [h.1]
  exact P.mul_mem_right _ hg
omit [Finite ξ] in
theorem chart_off (c : ChartAt π ρ P) (hp : P.IsPrime) (h : ¬ I ≤ P) :
    tangent (chartIdeal π ρ I) = ⊤ := by
  obtain ⟨g,hg,hn⟩ := IsConcreteLE.not_le_iff_exists.mp h
  obtain ⟨a,b,h⟩ := c.cover g
  have ha : ρ a ∉ D 1 := by
    rw [← c.atPoint,h.1]
    exact fun he => ((c.atPoint b).not.mpr h.2) ((hp.mem_or_mem he).resolve_left hn)
  apply (Ideal.eq_top_iff_one _).mpr
  intro i
  rw [← thick_at_zero]
  apply local_unit ha (m:=i) le_sup_right
  apply Ideal.mem_sup_left
  apply Ideal.mul_mem_left
  apply chart_mem
  rw [h.1]
  exact I.mul_mem_right _ hg
variable [Finite σ]
def ChartAt.test (c : ChartAt π ρ P) (hp : P.IsPrime) (d : ℕ)
    (hd : dim (tangent (chartIdeal π ρ P)) ≤ dim P+d) : JetTest σ k where
  center := P
  prime := hp
  extra := d
  rank := fun I => localSize (chartIdeal π ρ I) 0
  poly := fun I => affineHilbertPolynomial (tangent (chartIdeal π ρ I))
  formula := fun _ => germ_eventual _
  base := hd
  off := fun _ h => by rw [chart_off c hp h,affineHilbertPolynomial_top]
  split := fun I g m => chart_step c I (chart_zero_order c g) m
  order := chartOrder π ρ
  first := fun _ h => chart_one_order c h
  cut := by
    intro I g t ho m
    refine (chart_step c I ho m).trans (Nat.add_le_add le_rfl ?_)
    have he : chartIdeal π ρ I ⊔ D (m+1) ≤ chartIdeal π ρ (I.colon {g}) ⊔ D (m+1) :=
      sup_le_sup (Ideal.map_mono (Ideal.comap_mono Ideal.le_colon)) le_rfl
    exact LinearMap.finrank_le_finrank_of_surjective
      (f := (Ideal.Quotient.factorₐ F he).toLinearMap) (Ideal.Quotient.factor_surjective he)
end Atlas71
end
end

/- AtlasTransverse71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f g : MvPolynomial σ k} {n : ℕ}
theorem monomial_vanish (d : σ →₀ ℕ) (a : k) {i : σ}
    (h : «X» i ^ n ∈ I) (hd : n ≤ d i) :
    monomial d a ∈ I := by
  have he : Finsupp.single i n ≤ d := Finsupp.single_le_iff.mpr hd
  have hm := I.mul_mem_left (monomial (d-Finsupp.single i n) a) h
  rwa [ X_pow_eq_monomial,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le he] at hm
theorem quotient_cap (I : Ideal R) (w : σ → ℕ) (h : ∀ i, «X» i ^ w i ∈ I)
    [Fintype σ] : finrank k (R ⧸ I) ≤ ∏ i, w i := by
  let s := {d : σ →₀ ℕ | ∀ i, d i < w i}
  let r : s → ∀ i, Fin (w i) := fun d i => ⟨_,d.property i⟩
  have hr : Function.Injective r := fun _ _ he =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun he i))
  let _ := Fintype.ofInjective r hr
  let V := restrictSupport k s
  let a := (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict V
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on' with
    | monomial u b =>
      by_cases he : u ∈ s
      · exact ⟨⟨monomial u b,(monomial_mem_restrictSupport k).mpr (.inl he)⟩,rfl⟩
      change ¬ ∀ i, u i < w i at he
      obtain ⟨i,hi⟩ := not_forall.mp he
      exact ⟨0,by rw [map_zero,Ideal.Quotient.eq_zero_iff_mem.mpr
        (monomial_vanish u b (h i) (le_of_not_gt hi))]⟩
    | add p q hp hq =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := hq
      exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
  have : Module.Finite k V := Module.Finite.of_basis (basisRestrictSupport k s)
  refine (LinearMap.finrank_le_finrank_of_surjective ha).trans ?_
  unfold V
  rw [finrank_eq_card_basis (basisRestrictSupport k s)]
  simpa using Fintype.card_le_of_injective r hr
theorem local_zero_step (I : Ideal R) (i : σ) :
    localSize I 0 0 = localSize (I ⊔ Ideal.span {«X» i}) 0 0 := by
  have hi : «X» i ∈ thick (0 : σ → k) 1 := thick_one.mpr (by simp)
  have ha : Ideal.span {«X» i} ≤ thick (0 : σ → k) 1 :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi)
  rw [localSize,localSize,sup_assoc,sup_eq_right.mpr ha]
def via (I : Ideal R) (s : Finset σ) := I ⊔ Ideal.span («X» '' (s : Set σ))
variable [Finite σ]
theorem local_via (I : Ideal R) (s : Finset σ) {C₀ : ℕ}
    (h : ∀ n, localSize (via I s) 0 n ≤ C₀) :
    ∀ n, localSize I 0 n ≤ C₀ * (n+s.card).choose s.card := by
  induction s using Finset.induction_on generalizing I with
  | empty => simpa [via] using h
  | @insert i s hi ih =>
    have he : via I (insert i s) = via (I ⊔ Ideal.span {«X» i}) s := by
      simp [via,Ideal.span_insert,sup_assoc]
    rw [he] at h
    have ht := ih _ h
    rw [card_insert_of_notMem hi]
    intro n
    induction n with
    | zero =>
      rw [local_zero_step I i]
      simpa using ht 0
    | succ n hn =>
      have hg : «X» i ∈ thick (0 : σ → k) 1 := thick_one.mpr (by simp)
      apply (local_step I I _ 0 n 1 Ideal.le_colon hg).trans
      rw [← Nat.add_assoc, Nat.choose_succ_succ (n+1+s.card) s.card,mul_add,
        show n+1+s.card = n+(s.card+1) by omega]
      exact Nat.add_le_add (by simpa only [show n+1+s.card = n+(s.card+1) by omega] using ht (n+1)) hn
omit [Finite σ] in
theorem local_replace {B : Ideal R} (h : B ≤ I ⊔ M * B) (m : ℕ) :
    B ≤ I ⊔ M ^ m := by
  induction m with
  | zero => rw [pow_zero,Ideal.one_eq_top,sup_top_eq];exact le_top
  | succ n ih =>
    refine h.trans (sup_le le_sup_left ((mul_le_mul_right ih M).trans ?_))
    rw [Ideal.mul_sup,pow_succ']
    exact sup_le_sup (Ideal.mul_le_right) le_rfl
def weightedVars (k : Type*) [Field k] (w : σ → ℕ) :=
  Ideal.span (Set.range (fun i : σ => («X» i : R)^w i))
omit [Finite σ] in
theorem transverse {w : σ → ℕ} (I : Ideal R) (s : Finset σ)
    (h : weightedVars k w ≤ via I s ⊔ M * weightedVars k w) [Fintype σ] :
    ∀ n, localSize I 0 n ≤ (∏ i, if i ∈ s then 1 else w i) * (n+s.card).choose s.card := by
  apply local_via
  intro n
  unfold localSize
  rw [thick_at_zero]
  apply quotient_cap
  intro i
  by_cases hi : i ∈ s
  · simp only [hi,ite_true,pow_one]
    exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i,hi,rfl⟩))
  · simp only [hi,ite_false]
    exact local_replace h (n+1) (Ideal.subset_span ⟨i,rfl⟩)
open Filter
theorem local_cmp (I : Ideal R) {d b : ℕ}
    (h : ∀ n, localSize I 0 n ≤ b * (n+d).choose d) :
    dim (tangent I) ≤ d ∧ localCost I d ≤ b := by
  let Q := (⊥ : Ideal (MvPolynomial (Fin d) k))
  let F := Polynomial.C (b:ℚ) * affineHilbertPolynomial Q
  have he : ∀ᶠ m : ℕ in atTop, (affineHilbertPolynomial (tangent I)).eval (m:ℚ) ≤ F.eval (m:ℚ) := by
    filter_upwards [germ_eventual I,eventually_eval_affineHilbertPolynomial Q] with m hm hx
    rw [hm,show F = _ * _ from rfl,Polynomial.eval_mul,Polynomial.eval_C,hx]
    simpa only [Q,affineHilbertFunction_bot,Nat.card_fin,Nat.cast_mul] using
      (Nat.cast_le (α:=ℚ)).mpr (h m)
  have hq : dim Q = d := by simp [dim,Q]
  have hf : F.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans hq.le
  have hi := (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg _) he).1.trans hf
  refine ⟨hi,?_⟩
  have hc := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hi hf he
  unfold localCost cost
  have hu : cost Q d = 1 := by
    have hh := cost_at_dim Q
    rw [hq] at hh
    exact hh.trans affineDegree_bot
  unfold cost at hu
  unfold F at hc
  rw [Polynomial.coeff_C_mul] at hc
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d.factorial)).trans
    (by rw [mul_left_comm,hu,mul_one])
end Atlas71
end
end

/- AtlasSpread71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable [Fintype σ]
def grow (w : σ → ℕ) (d : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d i * w i
@[simp] theorem grow_apply (w : σ → ℕ) (d : σ →₀ ℕ) (i : σ) : grow w d i = d i * w i := rfl
theorem grow_injective (hw : ∀ i, 0 < w i) : Function.Injective (grow w) := by
  intro a b h
  ext i
  exact Nat.eq_of_mul_eq_mul_right (hw i) (congrArg (fun d : σ →₀ ℕ => d i) h)
theorem grow_degree (w : σ → ℕ) (d : σ →₀ ℕ) :
    (grow w d).degree = Finsupp.weight w d := by
  simp [Finsupp.degree_eq_sum,Finsupp.weight_eq_sum]
def spread (w : σ → ℕ) (K : Type) [Field K] :=
  aeval (R:=K) (fun i => («X» i : MvPolynomial σ K)^w i)
theorem spread_monomial (w : σ → ℕ) (c : K) (d : σ →₀ ℕ) :
    spread w K (monomial d c) = monomial (grow w d) c := by
  induction d using Finsupp.induction with
  | zero =>
    rw [show grow w 0 = 0 by ext; simp,monomial_zero']
    exact AlgHom.commutes _ _
  | single_add i n d _ _ ih =>
    have he : grow w (Finsupp.single i n + d) = grow w d + Finsupp.single i (w i * n) := by
      ext j
      by_cases h : j = i
      · subst j;simp;ring
      · simp [h,Ne.symm h]
    rw [he,add_comm (Finsupp.single i n),monomial_add_single,monomial_add_single,
      map_mul,map_pow,ih,show spread w K («X» i) = «X» i ^ w i from aeval_X _ _,pow_mul]
theorem spread_read (hw : ∀ i, 0 < w i) (f : A) (d : σ →₀ ℕ) :
    (spread w K f).coeff (grow w d) = f.coeff d := by
  conv => lhs; rw [as_sum f,map_sum,coeff_sum]
  simp_rw [spread_monomial,coeff_monomial,(grow_injective hw).eq_iff]
  rw [sum_ite_eq']
  split
  · rfl
  · exact (notMem_support_iff.mp (by assumption)).symm
theorem spread_thick (hw : ∀ i, 0 < w i) (f : A) (t : ℕ) :
    spread w K f ∈ thick 0 t ↔ ∀ d ∈ f.support, t ≤ Finsupp.weight w d := by
  rw [thick_at_zero,mem_pow_idealOfVars_iff]
  constructor
  · intro h d hd
    rw [← grow_degree]
    exact h _ (mem_support_iff.mpr (by rwa [spread_read hw,← mem_support_iff]))
  · intro h d hd
    rw [as_sum f,map_sum] at hd
    obtain ⟨a,ha,hn⟩ := mem_biUnion.mp (support_sum hd)
    rw [spread_monomial,mem_support_iff,coeff_monomial] at hn
    split at hn
    · subst d;rw [grow_degree];exact h a ha
    · contradiction
end Atlas71.Multi
end
end

/- AtlasAtPoint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
local notation "Germ" => MvPolynomial σ L
variable {a b : MvPolynomial σ K}
def displacement (δ : A →ₐ[K] L) : A →+* Germ :=
  (around (atImage δ)).toRingHom.comp (original L)
def branch (δ : A →ₐ[K] L) (w : σ → ℕ) : A →+* Germ :=
  (spread w L).toRingHom.comp (displacement δ)
def orderAt (δ : A →ₐ[K] L) (w : σ → ℕ) (f : A) :=
  lowest w (displacement δ f)
theorem displacement_inj (δ : A →ₐ[K] L) : Function.Injective (displacement δ) :=
  (around_injective _).comp (MvPolynomial.map_injective _ (algebraMap K L).injective)
theorem displacement_zero (δ : A →ₐ[K] L) (f : A) :
    (displacement δ f).coeff 0 = δ f :=
  (around_eval _ _).trans (image_eval δ f)
theorem branch_X (δ : A →ₐ[K] L) (w : σ → ℕ) (j : σ) :
    branch δ w («X» j) = C (δ («X» j)) + «X» j ^ w j := by
  simp [branch,displacement,spread,original,around,atImage]
theorem branch_C (δ : A →ₐ[K] L) (w : σ → ℕ) (a : K) :
    branch δ w (C a) = C (algebraMap K L a) := by
  simp [branch,displacement,spread,original,around,atImage]
theorem branch_eval (δ : A →ₐ[K] L) (hw : ∀ i, 0 < w i) (f : A) :
    aeval (0 : σ → L) (branch δ w f) = δ f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [branch_C,aeval_C];exact (δ.commutes a).symm
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,branch_X,map_add,map_pow,aeval_X,Pi.zero_apply,
      zero_pow (hw i).ne',add_zero,aeval_C,map_mul];rfl
theorem branch_first (hw : ∀ i, 0 < w i) :
    branch δ w f ∈ thick 0 1 ↔ δ f = 0 := by
  rw [thick_one,branch_eval δ hw]
theorem orderAt_mul (δ : A →ₐ[K] L) (w : σ → ℕ) (hf : f ≠ 0) (hg : g ≠ 0) :
    orderAt δ w (f*g) = orderAt δ w f + orderAt δ w g := by
  unfold orderAt
  rw [map_mul,lowest_mul w ((map_ne_zero_iff _ (displacement_inj δ)).mpr hf)
    ((map_ne_zero_iff _ (displacement_inj δ)).mpr hg)]
theorem orderAt_iff (hf : f ≠ 0) :
    t ≤ orderAt δ w f ↔ WOrd w (atImage δ) (original L f) t :=
  (WOrd.iff_lowest ((map_ne_zero_iff (original L) (MvPolynomial.map_injective _
    (algebraMap K L).injective)).mpr hf)).symm
theorem orderAt_off (w : σ → ℕ) (h : δ f ≠ 0) : orderAt δ w f = 0 := by
  have h₀ : f ≠ 0 := fun he => h (by simp [he])
  exact Nat.eq_zero_of_not_pos fun ht => h ((image_eval δ f).symm.trans
    (((orderAt_iff (δ:=δ) (w:=w) h₀).mp le_rfl).vanish ht))
variable [Fintype σ]
theorem branch_thick (hw : ∀ i, 0 < w i) :
    branch δ w f ∈ thick 0 t ↔ WOrd w (atImage δ) (original L f) t :=
  spread_thick hw _ _
theorem branch_cost (hw : ∀ i, 0 < w i) (hf : f ≠ 0) :
    branch δ w f ∈ thick 0 t ↔ t ≤ orderAt δ w f :=
  (branch_thick hw).trans (orderAt_iff hf).symm
theorem branch_pos (hw : ∀ i, 0 < w i) (hf : f ≠ 0) :
    0 < orderAt δ w f ↔ δ f = 0 :=
  ((branch_cost (t:=1) hw hf).symm.trans (branch_first hw))
end Atlas71.Multi
end
end

/- AtlasProjectBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι K : Type} [Field K] [Fintype τ] [Fintype ι]
variable (e : (τ ⊕ ι) ≃ σ)
variable {A : ι → ℕ} {F : Set (σ →₀ ℕ)} {H : Set (τ →₀ ℕ)}
variable {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
theorem projection_bound (ord : MonomialOrder τ) [Module.Finite K V]
    (h : ∀ d ∈ F, omitExp e d ∈ cubeSet A) (hv : V ≤ restrictSupport K F) :
    finrank K V ≤ finrank (Param K ι) (liftSystem (Param K ι) (generic e K) V) *
      ∏ i, (A i+1) := by
  let E := Param K ι
  let π := generic e K
  let W := liftSystem (Param K ι) π V
  let S := pivots ord W
  choose f hf hn he using fun j : S => show ∃ p ∈ W, p ≠ 0 ∧ ord.degree p = j.val from j.property
  have : Module.Finite (Param K ι) W := change_finite _ _
  have li : LinearIndependent (Param K ι) (fun i => (⟨f i,hf i⟩ : W)) := (distinct_leaders ord f hn (by
    intro a b hab;simp only [he] at hab;exact Subtype.ext hab)).codRestrict W hf
  have hfin : Finite S := li.finite
  let _ := Fintype.ofFinite S
  let D := (cube K A).map (coeffMap K ι).toLinearMap
  have : Module.Finite K (cube K A) := (cube_good K A).2
  have hD : finrank K D ≤ ∏ i, (A i+1) := by
    rw [← cube_rank K]
    exact Submodule.finrank_map_le _ _
  let r : V →ₗ[K] (S → D) :=
    { toFun := fun p j => ⟨(π p.val).coeff j.val,generic_right_mem e h (hv p.property) _⟩
      map_add' := by intro p q; funext j;apply Subtype.ext;simp
      map_smul' := by intro c p; funext j;apply Subtype.ext;simp }
  have hr : Function.Injective r := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    apply Subtype.ext
    change p.val = 0
    by_contra hn'
    have hm := (map_ne_zero_iff π (generic_injective e K)).mpr hn'
    have hs : ord.degree (π p.val) ∈ S := ⟨_,change_mem (Param K ι) π p.property,hm,rfl⟩
    exact ord.coeff_degree_ne_zero_iff.mpr hm
      (congrArg Subtype.val (congrFun hp ⟨_,hs⟩))
  have hu := LinearMap.finrank_le_finrank_of_injective hr
  simpa only [finrank_pi_fintype,sum_const,card_univ,smul_eq_mul] using!
    (show finrank K V ≤ Fintype.card S * finrank K D from by
       simpa [finrank_pi_fintype] using hu).trans (Nat.mul_le_mul li.fintype_card_le_finrank hD)
end Atlas71.Multi
end
end

/- AtlasAligned71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι κ ν K : Type} [Field K] [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ}
variable {V : Submodule K (MvPolynomial σ K)}
structure Aligned (E : (Fin 3 ⊕ ι) ≃ σ) (F : (Fin 3 ⊕ κ) ≃ τ)
    (e : (τ ⊕ ν) ≃ σ) (j : (κ ⊕ ν) ≃ ι) : Prop where
  jet : ∀ i, e (.inl (xSlot F i)) = xSlot E i
  seed : ∀ i, e (.inl (seedSlot F i)) = seedSlot E (j (.inl i))
  param : ∀ i, e (.inr i) = seedSlot E (j (.inr i))
def rest (j : (κ ⊕ ν) ≃ ι) (A : ι → ℕ) := fun i => A (j (.inl i))
def gone (j : (κ ⊕ ν) ≃ ι) (A : ι → ℕ) := fun i => A (j (.inr i))
theorem Aligned.keep_mem (h : Aligned E F e j) (d : σ →₀ ℕ) (hd : d ∈ box E D w A) :
    keep e d ∈ box F D w (rest j A) := by
  simp only [box,Set.mem_setOf_eq,keep_at,h.jet,h.seed,rest]
  exact ⟨hd.1,hd.2.1,fun _ => hd.2.2 _⟩
theorem Aligned.omit_mem (h : Aligned E F e j) (d : σ →₀ ℕ) (hd : d ∈ box E D w A) :
    omitExp e d ∈ cubeSet (gone j A) := by
  intro i
  rw [omit_at,h.param]
  exact hd.2.2 _
theorem Aligned.box_le (h : Aligned E F e j) (hv : V ≤ boxSpace E K D w A) :
    liftSystem (Param K ν) (generic e K) V ≤ boxSpace F (Param K ν) D w (rest j A) :=
  generic_left_le e h.keep_mem hv
theorem Aligned.box_eq (h : Aligned E F e j) (K : Type) [Field K] (D w : ℕ) (A : ι → ℕ) :
    liftSystem (Param K ν) (generic e K) (boxSpace E K D w A) =
    boxSpace F (Param K ν) D w (rest j A) := by
  refine le_antisymm (h.box_le le_rfl) (generic_lift_le e ?_)
  intro a ha
  let _ := Fintype.ofEquiv (τ ⊕ ν) e
  let d : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x =>
    Sum.elim (fun k => a k) (fun _ => 0) (e.symm x)
  have hl (k : τ) : d (e (.inl k)) = a k := by
    change Sum.elim _ _ (e.symm _) = _
    simp
  have hr (k : ν) : d (e (.inr k)) = 0 := by
    change Sum.elim _ _ (e.symm _) = _
    simp
  refine ⟨d,?_,Finsupp.ext hl,Finsupp.ext hr⟩
  refine ⟨?_,?_,?_⟩
  · simp only [← h.jet,hl];exact ha.1
  · simp only [← h.jet,hl];exact ha.2.1
  · intro i
    obtain ⟨k,rfl⟩ := j.surjective i
    cases k with
    | inl k => rw [← h.seed,hl];exact ha.2.2 _
    | inr k => rw [← h.param,hr];exact Nat.zero_le _
theorem Aligned.rank (h : Aligned E F e j) (ord : MonomialOrder τ)
    [Module.Finite K V] (hv : V ≤ boxSpace E K D w A) :
    finrank K V ≤ (∏ i, (gone j A i+1)) *
      finrank (Param K ν) (liftSystem (Param K ν) (generic e K) V) := by
  rw [mul_comm]
  exact projection_bound e ord h.omit_mem hv
theorem prod_split (j : (κ ⊕ ν) ≃ ι) (A : ι → ℕ) :
    (∏ i, (A i+1)) = (∏ i, (gone j A i+1)) * ∏ i, (rest j A i+1) := by
  rw [← Equiv.prod_comp j (fun i => A i+1),Fintype.prod_sum_type,mul_comm]
  rfl
end Atlas71.Multi
end
end

/- AtlasData71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ ι K : Type} [Field K] [Fintype σ] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {A : ι → ℕ} {d : ℕ → ℕ} {n : ℕ} {R : ℚ}
variable {V : Submodule K (MvPolynomial σ K)}
def ratio (d : ℕ → ℕ) (i : ℕ) : ℚ := d i / (d 0 : ℚ)
structure LayerData (E : (Fin 3 ⊕ ι) ≃ σ) (A : ι → ℕ) (V : Submodule K (MvPolynomial σ K))
    (n : ℕ) (R : ℚ) (d : ℕ → ℕ) : Prop where
  size : Fintype.card σ = n
  large : 2 ≤ n
  volume : d 0 = n.factorial * (14448^2*73576*∏ i, (A i+1))
  stage : Stage (paddedBox E K A) (enlarge V) ⊥ n d
  second : IndexTwo (paddedBox E K A) (n-2)
  sub : enlarge V ≤ paddedBox E K A
  pos : enlarge V ≠ ⊥
  step : ∀ i, i+1 ≤ n → ratio d (i+1) ≤ ratio d i
  hodge : ∀ i, i+2 ≤ n → ratio d i * ratio d (i+2) ≤ ratio d (i+1)^2
  bound : R ≤ ratio d n
variable [Infinite K]
theorem data_exists (ord : MonomialOrder σ) (hcard : Fintype.card σ = n)
    (hv : V ≤ boxSpace E K 88021 28892 A) (hn : V ≠ ⊥)
    (hr : R ≤ 6 * (finrank K V : ℚ) / (92151602049024*∏ i, ((A i:ℚ)+1))) :
    ∃ d, LayerData E A V n R d := by
  subst n
  let φ := coeffMap K σ
  have m : RationalModel φ := fraction_model K σ
  let G := geometry E ord m hv hn
  have H := prepared E m hv G rfl
  have hh : 2 ≤ Fintype.card σ := by
    rw [← Fintype.card_congr E,Fintype.card_sum,Fintype.card_fin];omega
  have hs : enlarge V ≤ paddedBox E K A :=
    box_enlarge E hv (by decide) (by decide) (fun _ => le_rfl)
  have := H.good.2
  have := H.finite
  have : Module.Finite K (ambient E φ A) := by
    unfold ambient
    infer_instance
  have : Module.Finite K (scaled φ (enlarge V) G.c) := by unfold scaled; infer_instance
  refine ⟨G.p.d,rfl,hh,G.volume,H,prepared_index E m G (by omega),hs,?_,
    G.p.step,G.p.norm_index,hr.trans G.bound⟩
  intro h
  have h₁ := G.p.sys.oneB
  simp [scaled,h] at h₁
omit [Infinite K] in
theorem LayerData.unit (p : LayerData E A V n R d) : ratio d 0 = 1 :=
  div_self (by exact_mod_cast (p.stage.positive 0 (Nat.zero_le _)).ne')
omit [Infinite K] in
def LayerData.three (p : LayerData E A V 3 R d) : Iris71.Residual3 R where
  r₁ := ratio d 1
  r₂ := ratio d 2
  r₃ := ratio d 3
  bound := (p.step 0 (by decide)).trans_eq p.unit
  step₂ := p.step 1 (by decide)
  step₃ := p.step 2 (by decide)
  rank := p.bound
  hodge₁ := by simpa only [p.unit,one_mul] using p.hodge 0 (by decide)
  hodge₂ := p.hodge 1 (by decide)
omit [Infinite K] in
def LayerData.four (p : LayerData E A V 4 R d) : Iris71.Residual4 R where
  r₁ := ratio d 1
  r₂ := ratio d 2
  r₃ := ratio d 3
  r₄ := ratio d 4
  bound := (p.step 0 (by decide)).trans_eq p.unit
  step₂ := p.step 1 (by decide)
  step₃ := p.step 2 (by decide)
  step₄ := p.step 3 (by decide)
  rank := p.bound.trans (p.step 3 (by decide))
  rank₄ := p.bound
  hodge₁ := by simpa only [p.unit,one_mul] using p.hodge 0 (by decide)
  hodge₂ := p.hodge 1 (by decide)
  hodge₃ := p.hodge 2 (by decide)
end Atlas71.Multi
end
end

/- AtlasFrame71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι κ ν K : Type} [Field K] [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ}
variable {V : Submodule K (MvPolynomial σ K)}
variable [Fintype σ] [Infinite K] {n : ℕ} {R : ℚ}
theorem Aligned.data (h : Aligned E F e j) (ord : MonomialOrder τ)
    (hcard : Fintype.card τ = n) [Module.Finite K V]
    (hv : V ≤ boxSpace E K 88021 28892 A) (hp : 0 < R)
    (hr : R ≤ 6 * (finrank K V : ℚ) / (92151602049024*∏ i, ((A i:ℚ)+1))) :
    ∃ d, LayerData F (rest j A) (liftSystem (Param K ν) (generic e K) V) n R d := by
  have : Infinite (Param K ν) := Infinite.of_injective _ (algebraMap K (Param K ν)).injective
  let W := liftSystem (Param K ν) (generic e K) V
  have hc := h.rank ord hv
  let b := ∏ i, (gone j A i+1)
  have hb : 0 < (b:ℚ) := by exact_mod_cast (show 0 < b from Finset.prod_pos fun i _ => Nat.succ_pos _)
  have he : (∏ i, ((A i:ℚ)+1)) = (b:ℚ) * ∏ i, ((rest j A i:ℚ)+1) := by
    exact_mod_cast prod_split j A
  rw [he] at hr
  have hq : (finrank K V:ℚ) ≤ (b:ℚ) * finrank (Param K ν) W := by exact_mod_cast hc
  have hw : R ≤ 6 * (finrank (Param K ν) W:ℚ) /
      (92151602049024 * ∏ i, ((rest j A i:ℚ)+1)) := by
    refine hr.trans ?_
    rw [mul_left_comm (92151602049024:ℚ),div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ hb).mpr
    linarith only [hq]
  refine data_exists ord hcard (h.box_le hv) ?_ hw
  intro hz
  change W = ⊥ at hz
  rw [hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hw
  exact not_lt_of_ge hw hp
end Atlas71.Multi
end
end

/- AtlasPass71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
theorem rep_mul (ha : ρ f ∉ thick 0 1) (hb : ρ g ∉ thick 0 1) : ρ (f*g) ∉ thick 0 1 := by
  rw [thick_one] at ha hb ⊢
  rw [map_mul,map_mul]
  exact mul_ne_zero ha hb
def orderIdeal (π : A →+* B) (ρ : A →+* Germ) (hc : ChartAt π ρ J) (t : ℕ) : Ideal B where
  carrier := {x | chartOrder π ρ x t}
  zero_mem' := ⟨0,1,⟨by simp,by rw [thick_one];simp⟩,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,⟨hx,hb⟩,ha⟩ ⟨c,d,⟨hy,hd⟩,he⟩
    refine ⟨a*d+c*b,b*d,⟨?_,rep_mul hb hd⟩,?_⟩
    · rw [map_add,map_mul,map_mul,hx,hy,map_mul];ring
    · rw [map_add,map_mul,map_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ he)
  smul_mem' := by
    rintro y x ⟨a,b,⟨hx,hb⟩,ha⟩
    obtain ⟨c,d,hy,hd⟩ := hc.cover y
    refine ⟨c*a,d*b,⟨?_,rep_mul hd hb⟩,?_⟩
    · rw [smul_eq_mul,map_mul,map_mul,hx,hy];ring
    · rw [map_mul]
      exact Ideal.mul_mem_left _ _ ha
theorem chart_direct (π : A →+* B) (h : ρ f ∈ thick 0 t) : chartOrder π ρ (π f) t :=
  ⟨f,1,⟨by simp,by rw [thick_one];simp⟩,h⟩
theorem chart_onto (hc : ChartAt π.toRingHom ρ J) {V : Submodule K A}
    (hv : ∀ f ∈ V, ρ f ∈ thick 0 t) :
    hull (enlarge (liftSystem F π V)) ≤ orderIdeal π.toRingHom ρ hc t := by
  let S := orderIdeal π.toRingHom ρ hc t
  have h : liftSystem F π V ≤ S.restrictScalars F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    exact chart_direct π.toRingHom (hv f hf)
  apply Ideal.span_le.mpr
  exact show enlarge (liftSystem F π V) ≤ S.restrictScalars F from
    enlarge_le (fun f hf e _ => S.mul_mem_right _ (h hf))
theorem chart_above (hc : ChartAt π.toRingHom ρ J) (hp : J.IsPrime)
    (h : x ∈ orderIdeal π.toRingHom ρ hc t) (ht : 0 < t) : x ∈ J := by
  obtain ⟨a,b,⟨ha,hb⟩,hx⟩ := h
  have hu := (hc.atPoint a).mpr (show ρ a ∈ thick 0 1 from by
    rw [thick_at_zero] at hx ⊢
    exact Ideal.pow_le_pow_right ht hx)
  rw [ha] at hu
  exact (hp.mem_or_mem hu).resolve_right ((hc.atPoint b).not.mpr hb)
def Restriction (π : A →ₐ[K] B) : Prop :=
  Function.Injective π ∧ ∀ x, ∃ a b, π a = x * π b ∧ IsUnit (π b)
theorem restricted {ι : Type} (e : (τ ⊕ ι) ≃ σ) (K : Type) [Field K] :
    Restriction (generic e K) := ⟨generic_injective e K,generic_cover e⟩
theorem restriction_id (σ K : Type) [Field K] :
    Restriction (AlgHom.id K (MvPolynomial σ K)) :=
  ⟨fun _ _ h => h,fun x => ⟨x,1,by simp⟩⟩
theorem Restriction.chart (h : Restriction π) (hw : ∀ i, 0 < w i) (hj : J.IsPrime)
    (hδ : RingHom.ker δ = J.comap π) :
    ChartAt π.toRingHom (branch δ w) J := by
  have hx (x : A) : π.toRingHom x ∈ J ↔ branch δ w x ∈ thick 0 1 := by
    rw [branch_first hw,← RingHom.mem_ker,hδ]
    rfl
  refine ⟨fun x => ?_,hx⟩
  obtain ⟨a,b,ha,hb⟩ := h.2 x
  exact ⟨a,b,ha,(hx b).not.mp (fun he => hj.ne_top (Ideal.eq_top_of_isUnit_mem _ he hb))⟩
end Atlas71.Multi
end
end

/- AtlasSight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
theorem order_quotient (hπ : Restriction π) (hw : ∀ i, 0 < w i)
    (hc : ChartAt π.toRingHom (branch δ w) J) (hf : f ≠ 0)
    (h : chartOrder π.toRingHom (branch δ w) (π f * x) t) :
    chartOrder π.toRingHom (branch δ w) x (t - orderAt δ w f) := by
  obtain ⟨a,b,hx⟩ := hc.cover x
  refine ⟨a,b,hx,?_⟩
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨c,d,⟨h₁,h₂⟩,h₃⟩ := h
  have hd : δ d ≠ 0 := (branch_first hw).not.mp h₂
  have hd' : d ≠ 0 := by rintro rfl;exact hd (map_zero _)
  have he : a*f*d = c*b := by
    apply hπ.1
    simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe] at hx h₁
    have hx' : π a = x * π b := hx.1
    rw [map_mul,map_mul,map_mul,hx',h₁]
    ring
  have hm : branch δ w (a*f*d) ∈ thick 0 t := by
    rw [he,map_mul];exact Ideal.mul_mem_right _ _ h₃
  rw [branch_cost hw (mul_ne_zero (mul_ne_zero ha hf) hd'),
    orderAt_mul _ _ (mul_ne_zero ha hf) hd',orderAt_mul _ _ ha hf,orderAt_off _ hd] at hm
  rw [branch_cost hw ha];omega
theorem Net.branch_hull (N : Net K σ) (hc : ChartAt π.toRingHom (branch δ N.w) J)
    {p : ℕ} [CharP L p] (ha : N.Valid p) (ht : t ≤ N.T) :
    hull (enlarge (liftSystem F π (N.V t))) ≤
      orderIdeal π.toRingHom (branch δ N.w) hc (t-N.top (RingHom.ker δ)) :=
  chart_onto hc fun _ hf => (branch_thick N.bound).mpr (N.order δ ha ht hf)
theorem Net.branch_discount (N : Net K σ) (hπ : Restriction π)
    (hc : ChartAt π.toRingHom (branch δ N.w) J)
    {p : ℕ} [CharP L p] (ha : N.Valid p) (ht : t ≤ N.T) (hf : f ≠ 0)
    (he : π f = x*y) :
    hull (discount (enlarge (liftSystem F π (N.V t))) x) ≤
      orderIdeal π.toRingHom (branch δ N.w) hc (t-N.top (RingHom.ker δ)-orderAt δ N.w f) := by
  apply Ideal.span_le.mpr
  intro g hg
  apply order_quotient hπ N.bound hc hf
  rw [he,mul_right_comm]
  exact Ideal.mul_mem_right _ _ (N.branch_hull hc ha ht (Ideal.subset_span
    (show x*g ∈ enlarge (liftSystem F π (N.V t)) from hg)))
theorem Net.avoids (N : Net K σ) (hj : J.IsPrime) (ha : N.top (J.comap π) < t)
    (ht : t ≤ N.T) : hull (enlarge (liftSystem F π (N.V t))) ≤ J := by
  have h : liftSystem F π (N.V t) ≤ J.restrictScalars F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    exact N.vanish ht ha hf
  exact Ideal.span_le.mpr (show enlarge (liftSystem F π (N.V t)) ≤ J.restrictScalars F from
    enlarge_le (fun _ hf _ _ => J.mul_mem_right _ (h hf)))
theorem Net.witness (N : Net K σ) (hj : J.IsPrime) (ha : t ≤ N.top (J.comap π)) :
    ∃ f ∈ N.V t, π f ∉ J := by
  obtain ⟨f,hf,hx⟩ := N.attain (hj.comap π).ne_top
  exact ⟨f,N.nested ha hf,hx⟩
end Atlas71.Multi
end
end

/- AtlasRegularPoint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {p : ℕ} [Fact p.Prime] [CharP K p] [IsAlgClosed K]
omit [Fintype σ] [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem partial_smaller {i : σ} (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨d,hd,he⟩ := (pderiv i f).support.exists_mem_eq_sup (support_nonempty.mpr h)
    (fun a => Finsupp.degree a)
  have hv : (d+Finsupp.single i 1).degree ≤ f.totalDegree :=
    Finset.le_sup (f:=fun a => Finsupp.degree a) (support_partial hd)
  change (pderiv i f).totalDegree = d.degree at he
  rw [he]
  rw [map_add,Finsupp.degree_single] at hv
  exact hv
theorem extract_power (h : ∀ i, pderiv i f = 0) : ∃ g : A, g^p = f := by
  have hp := (Fact.out : Nat.Prime p)
  have hex (a : σ →₀ ℕ) (ha : a ∈ f.support) : ∃ g : A, g^p = monomial a (f.coeff a) := by
    have hd (i : σ) : p ∣ a i := by
      by_cases h₀ : a i = 0
      · rw [h₀];exact dvd_zero _
      apply (CharP.cast_eq_zero_iff K p _).mp
      by_contra hc
      have hh := support_remove ha (Nat.pos_of_ne_zero h₀) hc
      simp [h] at hh
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (f.coeff a) hp.pos
    let b : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a i / p
    have hb : p • b = a := by
      ext i;rw [Finsupp.smul_apply,smul_eq_mul];exact Nat.mul_div_cancel' (hd i)
    exact ⟨monomial b c,by rw [monomial_pow,hb,hc]⟩
  choose! g hg using hex
  refine ⟨∑ d ∈ f.support, g d,?_⟩
  rw [sum_pow_char]
  conv => rhs;rw [as_sum f]
  exact sum_congr rfl hg
theorem regular_element (p : ℕ) [Fact p.Prime] [CharP K p] (hi : I.IsPrime) (hn : I ≠ ⊥) :
    ∃ f ∈ I, ∃ j, pderiv j f ∉ I := by
  have hex : ∃ n, ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = n := by
    obtain ⟨f,hf,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact ⟨_,f,hf,h,rfl⟩
  obtain ⟨f,hf,h₀,hv⟩ := Nat.find_spec hex
  have hm (g : A) (hg : g ∈ I) (hn : g ≠ 0) : f.totalDegree ≤ g.totalDegree := by
    rw [hv]; exact Nat.find_min' hex ⟨g,hg,hn,rfl⟩
  refine ⟨f,hf,?_⟩
  by_contra! hs
  have hu (i : σ) : pderiv i f = 0 := by
    by_contra ht
    exact (partial_smaller ht).not_ge (hm _ (hs i) ht)
  obtain ⟨g,rfl⟩ := extract_power (p:=p) hu
  have hg : g ≠ 0 := by rintro rfl;exact h₀ (zero_pow (Fact.out : Nat.Prime p).ne_zero)
  have hx := hi.mem_of_pow_mem _ hf
  have h₁ : g.totalDegree ≠ 0 := by
    intro h
    have he := totalDegree_eq_zero_iff_eq_C.mp h
    have hc : g.coeff 0 ≠ 0 := fun hc => hg (by rw [he,hc,map_zero])
    exact hi.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (by rw [he];exact hc.isUnit.map C))
  have hpow : (g^p).totalDegree = p*g.totalDegree :=
    wt_pow (w:=fun a => a.degree) (fun a b => map_add _ _ _) hg p
  apply (hm _ hx hg).not_gt
  rw [hpow]
  simpa using Nat.mul_lt_mul_of_pos_right (Fact.out : Nat.Prime p).one_lt (Nat.pos_of_ne_zero h₁)
omit [Fintype σ] [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem outside_var (v : τ → σ) {i : σ} (h : ∀ j, v j ≠ i) (f : MvPolynomial τ K) :
    pderiv i (rename v f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | mul_X f j hf => rw [map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne (h j)];simp
omit [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem coord_relation [Fintype τ] (hi : I.IsPrime) (v : τ → σ) (hd : dim I < Fintype.card τ) :
    I.comap (rename v : MvPolynomial τ K →ₐ[K] A) ≠ ⊥ := by
  intro h
  let φ := (Ideal.Quotient.mkₐ K I).comp (rename v)
  have hinj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).mpr
    intro f hf
    have hg : f ∈ I.comap (rename v : MvPolynomial τ K →ₐ[K] A) :=
      show rename v f ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp hf
    exact Ideal.mem_bot.mp (h ▸ hg)
  have hu := trdeg_le_of_injective φ hinj
  rw [quotient_dimension hi] at hu
  exact (show ¬ (Fintype.card τ : Cardinal.{0}) ≤ (dim I : Cardinal.{0}) by
    exact_mod_cast hd.not_ge) (by simpa using hu)
theorem next_coord (p : ℕ) [Fact p.Prime] [CharP K p]
    (hi : I.IsPrime) (s : Finset σ) (hd : dim I < s.card) :
    ∃ f ∈ I, ∃ j ∈ s, pderiv j f ∉ I ∧ ∀ i ∉ s, pderiv i f = 0 := by
  let v := fun i : s => i.val
  have hh := coord_relation hi v (by simpa using hd)
  obtain ⟨f,hf,j,hj⟩ := regular_element (p:=p) (hi.comap _) hh
  refine ⟨rename v f,hf,v j,j.property,?_,fun i h => outside_var (i:=i) v (fun k he => h (he ▸ (show v k ∈ s from k.property))) f⟩
  rw [pderiv_rename (show Function.Injective v from Subtype.val_injective)]
  exact hj
end Atlas71.Multi
end
end

/- AtlasSupport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι K : Type} [Field K] [Fintype τ] [Fintype ι]
variable (e : (τ ⊕ ι) ≃ σ)
variable {A : ι → ℕ} {F : Set (σ →₀ ℕ)} {H : Set (τ →₀ ℕ)}
variable {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
theorem exp_pair {a b : σ →₀ ℕ} (h : keep e a = keep e b) (g : omitExp e a = omitExp e b) :
    a = b := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i with
  | inl i => exact DFunLike.congr_fun h i
  | inr i => exact DFunLike.congr_fun g i
theorem generic_coeff (f : MvPolynomial σ K) (a : τ →₀ ℕ) :
    (generic e K f).coeff a = coeffMap K ι
      (∑ d ∈ f.support, if keep e d = a then monomial (omitExp e d) (f.coeff d) else 0) := by
  rw [map_sum]
  conv => lhs; rw [as_sum f,map_sum,coeff_sum]
  apply sum_congr rfl
  intro d hd
  rw [generic_monomial,coeff_monomial]
  by_cases he : keep e d = a
  · simp [he]
  · simp [he,Ne.symm he]
theorem keep_support (f : MvPolynomial σ K) :
    (generic e K f).support = f.support.image (keep e) := by
  ext a
  rw [MvPolynomial.mem_support_iff,generic_coeff,map_ne_zero_iff _ (show Function.Injective (coeffMap K ι)
    from IsFractionRing.injective _ _),Finset.mem_image]
  constructor
  · intro h
    by_contra! he
    apply h
    exact sum_eq_zero fun d hd => if_neg (he _ hd)
  rintro ⟨d,hd,rfl⟩ h
  have hz := congrArg (fun g : MvPolynomial ι K => g.coeff (omitExp e d)) h
  rw [coeff_sum,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,sum_eq_single_of_mem d hd,if_pos rfl,coeff_monomial,if_pos rfl] at hz
  · exact mem_support_iff.mp hd hz
  intro a ha hne
  split
  next he => rw [coeff_monomial];split
             · next h' => exact (hne (exp_pair e he (by first | exact h' | exact h'.symm))).elim
             · rfl
  next => rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
theorem wt_generic (w : (τ →₀ ℕ) → ℕ) (f : MvPolynomial σ K) :
    wt w (generic e K f) = wt (fun d => w (keep e d)) f := by
  rw [wt,keep_support,Finset.sup_image]
  rfl
theorem generic_weight_partial (w : (τ →₀ ℕ) → ℕ)
    (h : ∀ x y, w (x+y) = w x + w y) (i : σ) :
    wt w (generic e K (pderiv i f)) ≤ wt w (generic e K f) := by
  rw [wt_generic,wt_generic]
  refine Finset.sup_le fun d hd => ?_
  have hh := Finset.le_sup (f:=fun a => w (keep e a)) (support_partial hd)
  have he : ∀ x y, keep e (x+y) = keep e x + keep e y := by
    intros;ext;simp
  rw [he,h] at hh
  exact le_trans (Nat.le_add_right _ _) hh
theorem generic_deriv {κ : Type} (E : (Fin 3 ⊕ κ) ≃ τ) (i : σ) (f : MvPolynomial σ K) :
    generic e K (pderiv i f) ∈ envelope E (generic e K f) :=
  (box_mem E).mpr ⟨generic_weight_partial _ _ (jetF_add E) i,
    generic_weight_partial _ _ (idxF_add E) i,fun j => generic_weight_partial _ _ (seedF_add E j) i⟩
end Atlas71.Multi
end
end
end
