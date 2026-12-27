import ProximityPrize.SubmissionLower.CompressedLinear
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky015
import ProximityPrize.SubmissionLower.TwiceSky016
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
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
open _root_.Twice.Atlas71 (Cover cover_from_ratios)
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
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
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
open Module _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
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
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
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
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical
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
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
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
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Dual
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
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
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
end Twice
