-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky014
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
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
open _root_.Twice.Atlas71 (Cover pow_inc cover_from_ratios)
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
open _root_.Twice.Atlas71 (Cover pow_inc cover_from_ratios)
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
end Twice
