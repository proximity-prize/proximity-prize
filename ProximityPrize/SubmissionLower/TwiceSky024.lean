-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky023
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPlaneSwitch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Height
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open MvPolynomial (aeval)
def flatCaps (k : Bool) (d w : ℕ) : Cap4 :=
  (d,if k then w else 0,0,if k then w else 0)
variable {C J : Ideal R} {k : Bool} {d w : ℕ}
theorem flat_chamber (k : Bool) (hd : w ≤ d) : Chamber4 (flatCaps k d w) := by
  cases k <;> simp [flatCaps,Chamber4,hd]
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
theorem flat_monomial (f : R →ₐ[Ω] E) {a b : ℕ}
    (hd : a+b ≤ d) (hw : b ≤ if k then w else 0) :
    f (MvPolynomial.X 0^a * MvPolynomial.X 1^b) ∈
      space (Generic 1) (jet f (pick (flatCaps k d w))) (Quartz71.Census.Slice (flatCaps k d w)) := by
  let u : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  apply subset_span
  refine ⟨u,?_,?_⟩
  · change u 2 ≤ 0 ∧ u 1+u 2 ≤ _ ∧ u 1+2*u 2 ≤ _ ∧ u 0+u 1+u 2 ≤ _
    simp [u,flatCaps,hd,hw]
  have hv : jet f (pick (flatCaps k d w)) 1^b = f (MvPolynomial.X 1)^b := by
    by_cases hh : 1 ≤ if k then w else 0
    · simp [jet,pick,flatCaps,hh]
    rw [show b = 0 by omega,pow_zero,pow_zero]
  rw [value,show u 0 = a by simp [u],show u 1 = b by simp [u],
    show u 2 = 0 by simp [u],hv,pow_zero,mul_one,map_mul,map_pow,map_pow]
  rfl
theorem flat_le (f : R →ₐ[Ω] E) (k : Bool) (d w : ℕ) :
    lifted (f.comp (mask k)) d w ≤
      space (Generic 1) (jet f (pick (flatCaps k d w))) (Quartz71.Census.Slice (flatCaps k d w)) := by
  rw [lifted,frame,boxSpace,MvPolynomial.restrictSupport_eq_span,change_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
  rw [AlgHom.comp_apply]
  rcases mask_monomial k m hm with hh|⟨a,b,hd,hw,he⟩
  · rw [hh,map_zero];exact zero_mem _
  rw [he]
  exact flat_monomial f hd hw
theorem eval_subspace {A : Submodule (Generic 1) E} {v : Fin 3 → E}
    (hf : ∀ x, f x ∈ A) (hv : ∀ i, ∃ a, f a = v i)
    (q : MvPolynomial (Fin 3) (Generic 1)) : aeval v q ∈ A := by
  have hh (p : MvPolynomial (Fin 3) (Generic 1)) (x : R) : aeval v p * f x ∈ A := by
    induction p using MvPolynomial.induction_on generalizing x with
    | C c =>
      rw [MvPolynomial.aeval_C,← Algebra.smul_def];exact A.smul_mem _ (hf _)
    | add p r hp hr =>
      rw [map_add,add_mul];exact A.add_mem (hp x) (hr x)
    | mul_X p i hp =>
      obtain ⟨a,ha⟩ := hv i
      rw [map_mul,MvPolynomial.aeval_X,mul_assoc,← ha,← map_mul]
      exact hp _
  simpa only [map_one,mul_one] using hh q 1
variable [Module.Finite (Generic 1) E]
variable {E' : Type} [Field E'] [Algebra Ω E'] [Algebra (Generic 1) E']
variable [IsScalarTower Ω (Generic 1) E'] {g : R →ₐ[Ω] E'}
theorem Fibre.flat_span (hf : Fibre J f) (hg : Fibre (projected k J) g)
    (hs : lifted g d w = ⊤) :
    ∀ q, aeval (R:=Generic 1) (jet f (pick (flatCaps k d w))) q ∈
      space (Generic 1) (jet f (pick (flatCaps k d w))) (Quartz71.Census.Slice (flatCaps k d w)) := by
  let φ := f.comp (mask k)
  have hh (x : R) : g x = 0 ↔ φ x = 0 := by
    rw [← hg.vanish,projected,Ideal.mem_comap,hf.vanish];rfl
  have hy (i : Fin 1) : g (seedPoly slotsS Ω i) =
      algebraMap (Generic 1) E' (coeffMap Ω (Fin 1) (MvPolynomial.X i)) := by
    rw [Subsingleton.elim i (0:Fin 1)]
    exact hg.seed
  have hv (i : Fin 1) (y : E) (hy : y ∈ lifted φ d w) : φ (seedPoly slotsS Ω i)*y ∈ lifted φ d w := by
    rw [Subsingleton.elim i (0:Fin 1)]
    change f (mask k (MvPolynomial.X 3)) * y ∈ lifted φ d w
    rw [mask_S,hf.seed,← Algebra.smul_def]
    exact smul_mem _ _ hy
  have hm (x : R) : φ x ∈ lifted φ d w :=
    transfer hy hh hv (A:=(frame d w:Set R)) (fun _ h => change_mem (Generic 1) φ h)
      (hs.ge mem_top)
  intro q
  apply flat_le f k d w
  apply eval_subspace hm _ q
  intro i
  fin_cases i
  · exact ⟨MvPolynomial.X 0,by simp [φ,mask,jet]⟩
  · by_cases ht : 1 ≤ if k then w else 0
    · have he : k = true := by cases k; exact (Nat.not_succ_le_zero 0 ht).elim; rfl
      subst k
      have h₁ : 1 ≤ w := ht
      exact ⟨MvPolynomial.X 1,by simp [φ,mask,jet,pick,flatCaps,h₁]⟩
    exact ⟨0,by simp [jet,pick,flatCaps,ht]⟩
  exact ⟨0,by simp [jet,pick,flatCaps]⟩
end Iris71.Geo
end
end

/- IrisPlanePayment -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
variable {C J : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {k : Bool} {h d w : ℕ} {D : ℚ}
section Curve
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E] {f : R →ₐ[Ω] E}
variable {E' : Type} [Field E'] [Algebra Ω E'] [Algebra (Generic 1) E']
variable [IsScalarTower Ω (Generic 1) E'] {g : R →ₐ[Ω] E'}
theorem Fibre.flat_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hp : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hg : Fibre (projected k J) g) (hspan : lifted g d w = ⊤) :
    reciprocal (P.L*D) * Γ.card ≤ D*lineH J := by
  have h₀ := (Nat.cast_nonneg _).trans hD
  let n := max d w
  have hx : (n:ℚ) ≤ D := by
    rw [show n = max d w from rfl,Nat.cast_max]
    exact max_le hD (by linarith only [hw,h₀])
  have hs : lifted g n w = ⊤ :=
    top_unique (hspan.ge.trans (lifted_order (le_max_left _ _) le_rfl))
  have hw' : 88024*((if k then w else 0:ℕ) : ℚ) ≤ 28896*D := by
    split
    · exact hw
    simp only [Nat.cast_zero,mul_zero];positivity
  apply le_trans _ (mixed_frame_line hd hx hw')
  have hh : Chamber4 (flatCaps k n w) := flat_chamber k (le_max_right _ _)
  exact hf.weighted hd hu hz pk ht hΓ hn hh (hp.trans (le_max_left _ _))
    (ht.jet_lam hh.2.1 hx hw') (frame_good ..) (frame_value f (flatCaps k n w))
    (hf.flat_span hg hs)
end Curve
theorem Reading.flat (q : Reading (projected k C) D) (hp : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hu : 101/100*D ≤ 3252) :
    (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D) := by
  have hp' : (projected k C).IsPrime := hp.comap _
  have hd' := projected_dimension hp hd hi k
  have hi' := projected_seed hi k
  have hH' := (projected_J hp hd hi k).trans hH
  apply via_surface hp' hd' hi'
  intro E₀ _ _ _ _ _ f₀ hf₀
  obtain ⟨d,w,h₁,hD,hw,hz⟩ := q.basis E₀ f₀ hf₀
  rw [show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]]
  have h₀ := (Nat.cast_nonneg d).trans hD
  apply sheet_span hd.le hL (by positivity) hu
  apply graph_aggregate hp hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
  · intro J hj hdJ hl hm hs hv hn' Γ' hsub hg'
    apply via_line hj hdJ hs
    intro E _ _ _ _ _ f hf
    have hj' : (projected k J).IsPrime := hj.comap _
    have hdJ' := projected_line hj hdJ hs k
    have hs' := projected_varies hs k
    apply via_line hj' hdJ' hs'
    intro F _ _ _ _ _ g hgp
    have hm' := projected_graph hm k
    rw [hgp.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm'
    have hl' : projected k C ≤ projected k J := Ideal.comap_mono hl
    obtain ⟨d',w',he,hD',hw',hz'⟩ := hf₀.padded (δ:=101/100) (Or.inl rfl) hp' hd' hi' hz hD hw hH' hgp hj' hdJ' hs' hl' hm'
    exact (hf.flat_price hdJ.le hv hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hD' hw' hgp hz').trans
      (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
  have he : (1:ℚ) ≤ d := by exact_mod_cast h₁
  have hv : reciprocal (P.L*(101/100*D)) ≤ 10/89 := min_le_left _ _
  linarith only [hv,he,hD]
end Iris71.Geo
end
end

/- IrisGeoPlaneBasis -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open MvPolynomial (aeval)
open scoped Polynomial.Bivariate
variable {C : Ideal R} {k : Bool} {D : ℚ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
variable [IsScalarTower Ω (Generic 2) E] {f : R →ₐ[Ω] E}
theorem Fibre2.adjoin_pair (hf : Fibre2 (projected k C) f) :
    Algebra.adjoin (Generic 2) ({f (MvPolynomial.X 0),f (MvPolynomial.X 1)} : Set E) = ⊤ := by
  have hz : f (MvPolynomial.X 2) = 0 := by
    rw [← hf.vanish,projected,Ideal.mem_comap,mask,MvPolynomial.aeval_X]
    exact C.zero_mem
  apply top_unique
  intro x _
  obtain ⟨q,rfl⟩ := hf.full x
  have hm : aeval ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)] q ∈
      Algebra.adjoin (Generic 2) (Set.range ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
        f (MvPolynomial.X 2)]) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q,rfl⟩
  refine Algebra.adjoin_le (s:=Set.range ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
    f (MvPolynomial.X 2)]) ?_ hm
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · rw [hz];exact zero_mem _
theorem Fibre2.adjoin_value (hf : Fibre2 (projected false C) f) :
    Algebra.adjoin (Generic 2) ({f (MvPolynomial.X 0)} : Set E) = ⊤ := by
  have hz : f (MvPolynomial.X 1) = 0 := by
    rw [← hf.vanish,projected,Ideal.mem_comap,mask,MvPolynomial.aeval_X]
    exact C.zero_mem
  apply top_unique
  rw [← hf.adjoin_pair,hz]
  apply Algebra.adjoin_le
  rintro _ (rfl|hx)
  · exact Algebra.subset_adjoin rfl
  rw [Set.mem_singleton_iff] at hx
  rw [hx];exact zero_mem _
theorem plane_in {d w : ℕ} (f : R →ₐ[Ω] E) :
    Plane.support (Generic 2) (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) d w ≤
      span (Generic 2) (f '' (frame (max 1 d) w : Set R)) := by
  apply span_le.mpr
  rintro _ ⟨i,j,hd,hw,rfl⟩
  apply subset_span
  refine ⟨MvPolynomial.X 0^i*MvPolynomial.X 1^j,?_,by simp⟩
  simpa only [pow_zero,mul_one] using!
    frame_mem (d:=max 1 d) (w:=w) (a:=i) (b:=j) (c:=0) (by omega) (by omega)
theorem reading_plane (hD : 1 ≤ D)
    (h : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
      [IsScalarTower Ω (Generic 2) E] [Module.Finite (Generic 2) E]
      (f : R →ₐ[Ω] E), Fibre2 (projected k C) f → ∃ l w : ℕ, (l:ℚ) ≤ D ∧
        (w:ℚ) ≤ θ*D ∧ Plane.support (Generic 2) (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) l w = ⊤) :
    Reading (projected k C) D := by
  constructor
  intro E _ _ _ _ _ f hf
  obtain ⟨l,w,hl,hw,he⟩ := h E f hf
  refine ⟨max 1 l,w,le_max_left _ _,?_,?_,top_unique (he.ge.trans (plane_in f))⟩
  · rw [Nat.cast_max,Nat.cast_one]
    exact max_le hD hl
  unfold θ at hw
  linarith only [hw]
theorem reading_value (hD : 1 ≤ D) (hn : surfaceN (projected false C) ≤ D+1) :
    Reading (projected false C) D := by
  apply reading_plane hD
  intro E _ _ _ _ _ f hf
  have hh : finrank (Generic 2) E ≤ ⌊D⌋₊+1 := by
    rw [hf.degree] at hn
    have h₂ := Nat.lt_floor_add_one D
    have h₃ : (finrank (Generic 2) E:ℚ) < (⌊D⌋₊:ℚ)+2 := by linarith only [hn,h₂]
    have : finrank (Generic 2) E < ⌊D⌋₊+2 := by exact_mod_cast h₃
    omega
  have hd : 0 ≤ D := by linarith only [hD]
  refine ⟨⌊D⌋₊,0,Nat.floor_le hd,?_,Plane.scalar_span hf.adjoin_value hh _ _⟩
  rw [Nat.cast_zero];exact mul_nonneg θ_pos.le hd
end Iris71.Geo
end
end

/- IrisPlaneGeneric -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (aeval degreeOf)
open Plane (insertUV takeUV)
variable {C Z₀ : Ideal R} {F : R} {d : ℕ}
def localPlane (F : R) : Polynomial (Polynomial (Generic 2)) :=
  takeUV (Generic 2) (generic slots Ω F)
theorem free_generic (h : degreeOf 2 F = 0) : degreeOf 2 (generic slots Ω F) = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  change wt (fun m => m 2) (generic slots Ω F) = 0
  rw [wt_generic]
  rw [MvPolynomial.degreeOf_eq_sup] at h
  exact h
theorem local_total (h : degreeOf 2 F = 0) : Plane.total (localPlane F) = planeX F := by
  rw [localPlane,Plane.uv_total (free_generic h),wt_generic]
  rfl
theorem local_vertical (h : degreeOf 2 F = 0) : (localPlane F).natDegree = planeY F := by
  rw [localPlane,Plane.uv_vert (free_generic h),MvPolynomial.degreeOf_eq_sup]
  change wt (fun m => m 1) (generic slots Ω F) = planeY F
  rw [wt_generic,planeY,MvPolynomial.degreeOf_eq_sup]
  rfl
theorem local_prime (hp : Prime F) (hf : F ∈ C) (hi : seedIdeal C = ⊥)
    (hw : degreeOf 2 F = 0) : Prime (localPlane F) := by
  have hh : Ideal.span {F} ≤ C := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
  have hs : independent slots (Ideal.span {F}) := by
    apply bot_unique
    exact (Ideal.comap_mono hh).trans (show C.comap Cut.st = ⊥ from independent_slots hi).le
  have hm := (generic_prime slots ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hs).1
  rw [Ideal.map_span,Set.image_singleton] at hm
  have hn := (map_ne_zero_iff _ (generic_injective slots Ω)).mpr hp.ne_zero
  exact Plane.take_prime (free_generic hw) ((Ideal.span_singleton_prime hn).mp hm)
theorem free_mask (hw : degreeOf 2 F = 0) : mask true F = F := by
  let i := AlgHom.id Ω R
  apply MvPolynomial.hom_congr_vars (f₁:=(mask true).toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact ((mask true).commutes c).trans (i.commutes c).symm
  intro j hj _
  change mask true (MvPolynomial.X j) = MvPolynomial.X j
  rw [mask,MvPolynomial.aeval_X]
  fin_cases j
  · rfl
  · rfl
  · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
  · rfl
  · rfl
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
variable [IsScalarTower Ω (Generic 2) E] {f : R →ₐ[Ω] E}
def readGeneric (f : R →ₐ[Ω] E) : Plane.Triple (Generic 2) →ₐ[Generic 2] E :=
  aeval ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)]
theorem Fibre2.read (hf : Fibre2 C f) (F : R) : readGeneric f (generic slots Ω F) = f F := by
  have he : ((readGeneric f).restrictScalars Ω).comp (generic slots Ω) = f := by
    ext i
    rw [AlgHom.comp_apply]
    obtain ⟨j,rfl⟩ := slots.surjective i
    cases j with
    | inl j =>
      change readGeneric f (generic slots Ω _) = _
      rw [generic_left,readGeneric,MvPolynomial.aeval_X]
      fin_cases j <;> rfl
    | inr j =>
      change readGeneric f (generic slots Ω (seedPoly slots Ω j)) = _
      rw [generic_right,AlgHom.commutes]
      exact (hf.seed j).symm
  exact DFunLike.congr_fun he F
theorem Fibre2.local_mem (hf : Fibre2 C f) (hF : F ∈ C)
    (hw : degreeOf 2 F = 0) :
    Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) (localPlane F) = 0 := by
  have he : (readGeneric f).comp (insertUV (Generic 2)) =
      Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) := by
    apply (Polynomial.aevalAevalEquiv (Generic 2) E).symm.injective
    simp only [Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
      Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,readGeneric,MvPolynomial.aeval_X]
    rfl
  rw [← he,AlgHom.comp_apply,localPlane,Plane.insert_take (free_generic hw),hf.read,← hf.vanish]
  exact hF
theorem Fibre2.local_zero (hf : Fibre2 (projected true C) f) (hF : F ∈ C)
    (hw : degreeOf 2 F = 0) :
    Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) (localPlane F) = 0 := by
  apply hf.local_mem _ hw
  rwa [projected,Ideal.mem_comap,free_mask hw]
end Iris71.Geo
end
end

/- IrisGeoPlaneRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {F : R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {h : ℕ} {D : ℚ}
theorem plane_reading (hi : seedIdeal C = ⊥) (hp : Prime F) (hF : F ∈ C)
    (hw : MvPolynomial.degreeOf 2 F = 0) (hy : 0 < planeY F)
    (hr : Plane.Room θ (planeX F) (planeY F) (surfaceN (projected true C)) D) :
    Reading (projected true C) D := by
  have hp' := local_prime hp hF hi hw
  have hy' : 0 < (localPlane F).natDegree := by rwa [local_vertical hw]
  have hx : (1:ℚ) ≤ planeX F := by
    have h₁ : 1 ≤ Plane.total (localPlane F) := hy'.trans_le (Plane.vertical_le_total _)
    rw [local_total hw] at h₁
    exact_mod_cast h₁
  apply reading_plane (hx.trans hr.horizontal)
  intro E _ _ _ _ _ f hf
  rw [← local_total hw,← local_vertical hw,hf.degree] at hr
  exact hr.span hp' (hf.local_zero hF hw) hy' hf.adjoin_pair
structure Panel (C : Ideal R) (P : Phase) (G : Decoders) (b : K) (Γ : Finset K) : Prop where
  prime : C.IsPrime
  size : dim C = 2
  seeds : seedIdeal C = ⊥
  reverse : surfaceJ C ≤ 3490000
  small : surfaceN C < p7000
  samples : On G b C Γ
  packet : ∃ t h, Packet G b t h ∧ Tuning P h ∧ Γ ⊆ t
  weight : P.L ≤ 72936
  baseline : (surfaceSheet C size.le Γ.card).Span P 3252
theorem Panel.flat (a : Panel C P G b Γ) {k : Bool} (qr : Reading (projected k C) D) :
    (surfaceSheet C a.size.le Γ.card).Span P (val 101000000*D) := by
  obtain ⟨t,h,pk,ht,hΓ⟩ := a.packet
  rcases le_total (101/100*D) 3252 with hu|hu
  · exact qr.flat a.prime a.size a.seeds a.reverse a.small a.samples pk ht hΓ a.weight hu
  apply a.baseline.mono
  rwa [show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]]
theorem Panel.reads (a : Panel C P G b Γ) (hp : Prime F) (hF : F ∈ C)
    (hw : MvPolynomial.degreeOf 2 F = 0) (hy : 0 < planeY F) :
    (surfaceSheet C a.size.le Γ.card).Reads P (planeX F) (planeY F)
      (surfaceN (projected true C)) := fun _ hr =>
  a.flat (plane_reading a.seeds hp hF hw hy hr)
theorem Panel.scalar (a : Panel C P G b Γ) (hD : 1 ≤ D)
    (hn : surfaceN (projected false C) ≤ D+1) :
    (surfaceSheet C a.size.le Γ.card).Span P (val 101000000*D) :=
  a.flat (reading_value hD hn)
end Iris71.Geo
end
end

/- IrisDualDegree -/
section
namespace Iris71.Dual
def lowDegreeN (g : ℕ) := max (10*unit) (timesUp 610000000 g)
def jetDegreeN (g : ℕ) := timesUp 364500000 g
def areaCostN (g : ℕ) := max (timesUp 3720000000 g) (timesUp 1330000000 (timesUp g g)+2*unit)
def graphCostN (g h : ℕ) :=
  timesUp 216123 (timesUp g g)+timesUp 4387 (timesUp h h)+timesUp 359 (timesUp g h)
def invDegreeN (g r v : ℕ) :=
  max (jetDegreeN g) (max (overUp (2*unit) r) (timesUp 182300000 g+overUp (unit+v) (2*r)))
def Phase.lowRateN (P : Phase) (g : ℕ) :=
  «over» (6813*reciprocalN (P.L₀*lowDegreeN g)) (lowDegreeN g)
def Phase.properRateN (P : Phase) (g : ℕ) :=
  «over» (37247*reciprocalN (P.L₂*g)) (areaCostN g)
theorem timesUp₂ (a b c : ℕ) : val a * (val b * val c) ≤ val (timesUp a (timesUp b c)) :=
  (mul_le_mul_of_nonneg_left (le_timesUp _ _) (val_nn _)).trans (le_timesUp _ _)
theorem lowDegreeN_bound (g : ℕ) : lowDegree (val g) ≤ val (lowDegreeN g) := by
  unfold lowDegree lowDegreeN
  rw [val_max,val_whole]
  exact max_le_max (by norm_num) (le_timesUp _ _)
theorem jetDegreeN_bound (g : ℕ) : jetDegree (val g) ≤ val (jetDegreeN g) := le_timesUp _ _
theorem jetDegree_pos {x : ℚ} (hx : 0 < x) : 0 < jetDegree x :=
  mul_pos (val_pos (by decide)) hx
theorem lowDegree_pos (x : ℚ) : 0 < lowDegree x :=
  lt_of_lt_of_le (by norm_num : (0:ℚ) < 10) (le_max_left _ _)
theorem areaCostN_bound (g : ℕ) : areaCost (val g) ≤ val (areaCostN g) := by
  unfold areaCost areaCostN
  rw [val_max,val_add,val_whole,sq]
  exact max_le_max (le_timesUp _ _) (add_le_add (timesUp₂ _ _ _) (by norm_num))
theorem graphCostN_bound (g h : ℕ) :
    graphCost (val g) (val h) ≤ val (graphCostN g h) := by
  unfold graphCost graphCostN
  rw [val_add,val_add,sq,sq,mul_assoc]
  exact add_le_add (add_le_add (timesUp₂ _ _ _) (timesUp₂ _ _ _)) (timesUp₂ _ _ _)
theorem invDegreeN_bound (g v : ℕ) {r : ℕ} (hr : 0 < r) :
    invDegree (val g) (val r) (val v) ≤ val (invDegreeN g r v) := by
  unfold invDegree invDegreeN
  rw [val_max,val_max,val_add]
  refine max_le_max (jetDegreeN_bound _) (max_le_max ?_ (add_le_add (le_timesUp _ _) ?_))
  · have h := div_over (2*unit) hr
    rw [val_whole] at h
    norm_num at h
    exact h
  · have h := div_over (unit+v) (show 0 < 2*r by omega)
    rw [val_scale,val_add,val_unit] at h
    norm_num at h
    exact h
theorem Phase.lowRateN_bound (P : Phase) (g : ℕ) :
    val (P.lowRateN g) ≤ P.lowRate (val g) := by
  unfold lowRateN lowRate
  apply (le_div_iff₀ (lowDegree_pos _)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (val_nn _))
  apply le_trans (over_le _ _)
  rw [val_scale]
  norm_num
  apply reciprocalN_le
  rw [val_scale]
  exact mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (Nat.cast_nonneg _)
theorem Phase.properRateN_bound (P : Phase) (g : ℕ) :
    val (P.properRateN g) ≤ P.properRate (val g) := by
  have hh : 0 < areaCost (val g) := by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    have := val_nn 1330000000
    positivity
  unfold properRateN properRate
  apply (le_div_iff₀ hh).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (areaCostN_bound g) (val_nn _))
  apply le_trans (over_le _ _)
  rw [val_scale]
  norm_num
  apply reciprocalN_le
  exact (val_scale _ _).ge
theorem graphRateN_bound {g : ℕ} (h : ℕ) (hg : 0 < val g) :
    val («over» unit (graphCostN g h)) ≤ 1/graphCost (val g) (val h) := by
  have hh : 0 < graphCost (val g) (val h) := by
    unfold graphCost
    have h₀ := val_pos (show 0 < 216123 by decide)
    have h₁ := val_nn 4387
    have h₂ := val_nn 359
    have h₃ := val_nn h
    positivity
  apply (le_div_iff₀ hh).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (graphCostN_bound g h) (val_nn _))
  exact (over_le _ _).trans_eq val_unit
end Iris71.Dual
end

/- IrisSheetLinked -/
section
namespace Iris71.Dual
open Plane
inductive Sheet.High (C : Sheet) (P : Phase) (z : Entry) : Prop where
  | scalar (hs : C.PlaneCharge P (val 101000000*(z.G/θ)) z.H)
  | plane {x y d t j : ℚ} (hp : Proper x y d t j)
      (hb : 2 ≤ y ∨ 4 ≤ x) (hg : curveFee θ x y d t ≤ z.G) (hr : C.Reads P x y j)
inductive Sheet.Low (C : Sheet) (P : Phase) (z : Entry) : Prop where
  | scalar (hs : C.PlaneCharge P (val 101000000*(z.G/θ)) z.H)
  | value {x d t j : ℚ} (hp : Proper x 1 d t j)
      (hx : x ≤ 6) (hg : curveFee θ x 1 d t ≤ z.G)
      (hr : C.Span P (val 101000000*j))
inductive Sheet.Large (C : Sheet) (P : Phase) (z : Entry) : Prop where
  | high (hs : C.High P z)
  | invariant {x y j t : ℚ} (hxy : y ≤ x) (hy : 1 ≤ y) (ht : 0 ≤ t)
      (ht' : t+x ≤ area x y) (hG : z.G = fee θ x y + θ*t/2)
      (hj : ∀ r, Active z r → j*r ≤ z.G) (hr : C.Reads P x y j)
variable {P : Phase} {z : Entry} {C : Sheet} {g r v E : ℚ}
theorem Sheet.High.charge (h : C.High P z) (hz : 0 < z.G) (hg : z.G ≤ g) :
    C.PlaneCharge P (val 101000000*jetDegree g) z.H := by
  cases h with
  | scalar hs =>
    apply hs.mono
    apply mul_le_mul_of_nonneg_left _ (val_nn _)
    apply (div_le_iff₀ θ_pos).mpr
    exact (hg.trans (jet_charge (hz.le.trans hg))).trans
      (mul_le_mul_of_nonneg_left slope.a_le (jetDegree_pos (hz.trans_le hg)).le)
  | plane hp hb hh hr =>
    exact (hr.proper hp hb (hh.trans hg)).charge
      (mul_pos (val_pos (by decide)) (jetDegree_pos (hz.trans_le hg)))
theorem Sheet.Low.charge (h : C.Low P z) (hz : 0 < z.G) (hg : z.G ≤ g) :
    C.PlaneCharge P (val 101000000*lowDegree g) z.H := by
  have h₁ := low_charge (hz.le.trans hg)
  cases h with
  | scalar hs =>
    apply hs.mono
    apply mul_le_mul_of_nonneg_left _ (val_nn _)
    exact (div_le_div_of_nonneg_right (by linarith only [hz,hg] : z.G ≤ 2*g) θ_pos.le).trans h₁
  | value hp hx hh hr =>
    have hj := hp.low_degree slope hx (hh.trans hg)
    exact (hr.mono (mul_le_mul_of_nonneg_left (hj.trans h₁) (val_nn _))).charge
      (mul_pos (val_pos (by decide)) (lowDegree_pos _))
theorem inv_pos {g : ℚ} (hg : 0 < g) (r v : ℚ) : 0 < invDegree g r v :=
  lt_of_lt_of_le (jetDegree_pos hg) (le_max_left _ _)
theorem Sheet.Large.charge (h : C.Large P z) (hz : 0 < z.G) (hg : z.G ≤ g)
    (hv : 0 ≤ v) (hv' : 1+val 119700000*g ≤ v^2) (ha : Active z r) :
    C.PlaneCharge P (val 101000000*invDegree g r v) z.H := by
  cases h with
  | high hs =>
    exact (hs.charge hz hg).mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (val_nn _))
  | invariant hxy hy ht ht' hG hj hr =>
    exact (hr.invariant hxy hy ha.2.1 ht ht' hG (hj _ ha) hg hv hv').charge
      (mul_pos (val_pos (by decide)) (inv_pos (hz.trans_le hg) _ _))
variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {s : ι → Sheet} {l : κ → Curve}
theorem Allocation.high (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G)
    (hs : ∀ i ∈ I, val 900000 < z.t → (s i).High P z) :
    ∀ g ≥ z.G, P.Projected z (fun _ => jetDegree g) := by
  intro g hg
  exact h.projected hf (by linarith only [hc.front,hz])
    (fun _ _ => jetDegree_pos (hz.trans_le hg)) (fun i hi _ ha => (hs i hi ha.1).charge hz hg)
theorem Allocation.low (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G)
    (hs : ∀ i ∈ I, val 900000 < z.t → (s i).Low P z) :
    ∀ g ≥ z.G, P.Projected z (fun _ => lowDegree g) := by
  intro g hg
  exact h.projected hf (by linarith only [hc.front,hz])
    (fun _ _ => lowDegree_pos _) (fun i hi _ ha => (hs i hi ha.1).charge hz hg)
theorem Allocation.large (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G)
    (hs : ∀ i ∈ I, val 900000 < z.t → (s i).Large P z) :
    P.LargePaid z := by
  intro g hg v hv hv'
  exact h.projected hf (by linarith only [hc.front,hz])
    (fun r _ => inv_pos (hz.trans_le hg) r v)
    (fun i hi _ ha => (hs i hi ha.1).charge hz hg hv hv' ha)
end Iris71.Dual
end

/- IrisGeoPlaneValue -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open MvPolynomial (degreeOf)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {F : R} {P : Phase} {b : K} {G : Decoders} {Γ : Finset K} {g h : ℚ}
theorem free_value (hw : degreeOf 2 F = 0) (hy : planeY F = 0) : mask false F = F := by
  let i := AlgHom.id Ω R
  apply MvPolynomial.hom_congr_vars (f₁:=(mask false).toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact ((mask false).commutes c).trans (i.commutes c).symm
  intro j hj _
  change mask false (MvPolynomial.X j) = MvPolynomial.X j
  rw [mask,MvPolynomial.aeval_X]
  fin_cases j
  · rfl
  · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hy).elim
  · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
  · rfl
  · rfl
theorem scalar_rank {D E : Type} [Field D] [Field E] [Algebra D E] [Module.Finite D E]
    {x : E} {f : Polynomial D} (hg : Algebra.adjoin D ({x} : Set E) = ⊤) (hn : f ≠ 0)
    (he : Polynomial.aeval x f = 0) : finrank D E ≤ f.natDegree := by
  have h : IntermediateField.adjoin D ({x} : Set E) = ⊤ := by
    apply top_unique
    intro z _
    have hu : Algebra.adjoin D ({x} : Set E) ≤
        (IntermediateField.adjoin D ({x} : Set E)).toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin D _)
    rw [hg] at hu
    exact hu (show z ∈ (⊤ : Subalgebra D E) from trivial)
  have hh := Polynomial.natDegree_le_of_dvd (minpoly.dvd D x he) hn
  rwa [← IntermediateField.adjoin.finrank (IsIntegral.of_finite D x),h,
    IntermediateField.finrank_top'] at hh
theorem scalar_small (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (h : Prime F) (hm : F ∈ C) (hw : degreeOf 2 F = 0) (hy : planeY F = 0) :
    surfaceN (projected false C) ≤ planeX F := by
  have hn := (local_prime h hm hi hw).ne_zero
  have he := Polynomial.eq_C_of_natDegree_eq_zero ((local_vertical hw).trans hy)
  have hh : (localPlane F).coeff 0 ≠ 0 := by
    intro hz
    apply hn
    rw [he,hz,map_zero]
  have ht := Plane.coeff_total_le (local_total hw).le hh
  apply via_surface (show (projected false C).IsPrime from hp.comap _)
    (projected_dimension hp hd hi false) (projected_seed hi false)
  intro E _ _ _ _ _ f hf
  have hv := hf.local_mem (F:=F) (by rwa [projected,Ideal.mem_comap,free_value hw hy]) hw
  rw [he,Polynomial.aevalAeval_C] at hv
  rw [hf.degree]
  exact Nat.cast_le.mpr ((scalar_rank hf.adjoin_value hh hv).trans ht)
theorem Panel.scalar_charge (a : Panel C P G b Γ) (hp : Prime F) (hm : F ∈ C)
    (hw : degreeOf 2 F = 0) (hy : planeY F = 0) (hg : 1 ≤ g) (hx : θ * planeX F ≤ g) :
    (surfaceSheet C a.size.le Γ.card).PlaneCharge P (val 101000000*(g/θ)) h := by
  have h₁ : (planeX F:ℚ) ≤ g/θ := (le_div_iff₀ θ_pos).mpr (by rwa [mul_comm])
  have h₂ : 1 ≤ g/θ := (le_div_iff₀ θ_pos).mpr (by unfold θ;linarith only [hg])
  apply Sheet.scalar_charge (by linarith only [hg])
  apply a.scalar h₂
  exact (scalar_small a.prime a.size a.seeds hp hm hw hy).trans
    (h₁.trans (le_add_of_nonneg_right zero_le_one))
end Iris71.Geo
end
end

/- IrisGeoSlab -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (degreeOf)
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {C : Ideal R} {F : R} {x y a b i j k : ℕ}
def slab (x y a b : ℕ) : System := axisU^(x-y) * frame 1 1^y * (S^a * T^b)
theorem slab_good (x y a b : ℕ) : Good (slab x y a b) :=
  ((axisU_good.pow _).mul ((frame_good _ _).pow _)).mul ((S_good.pow _).mul (T_good.pow _))
theorem five_term (m : Fin 5 →₀ ℕ) :
    MvPolynomial.monomial m (1:Ω) = u^(m 0)*v^(m 1)*w₂^(m 2)*
      (MvPolynomial.X 3^(m 3)*MvPolynomial.X 4^(m 4)) := by
  simp only [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,one_mul]
  apply congrArg (fun m => MvPolynomial.monomial m (1:Ω))
  ext l
  fin_cases l <;> simp
theorem line_term (h : i+j ≤ y) : u^i*v^j ∈ (frame 1 1)^y := by
  have hu : u ∈ frame 1 1 := by
    simpa using frame_mem (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) (by decide) (by decide)
  have hv : v ∈ frame 1 1 := by
    simpa using frame_mem (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) (by decide) (by decide)
  apply power_increase (frame_good 1 1).1 h
  change u^i*v^j ∈ (frame 1 1)^(i+j)
  rw [pow_add]
  exact mul_mem_mul (pow_mem_pow _ hu _) (pow_mem_pow _ hv _)
theorem plane_term (h : i+j ≤ x) (hv : j ≤ y) : u^i*v^j ∈ axisU^(x-y) * (frame 1 1)^y := by
  let n := min i (x-y)
  rw [← Nat.add_sub_of_le (show n ≤ i from min_le_left _ _)]
  rw [pow_add,mul_assoc]
  exact mul_mem_mul (varied_mem u (min_le_right i (x-y))) (line_term (by unfold n;omega))
theorem slab_term (m : Fin 5 →₀ ℕ) (h : m 0+m 1 ≤ x) (hv : m 1 ≤ y)
    (hw : m 2 = 0) (hs : m 3 ≤ a) (ht : m 4 ≤ b) :
    MvPolynomial.monomial m (1:Ω) ∈ slab x y a b := by
  rw [five_term,hw,pow_zero,mul_one,slab,S_varied,T_varied]
  exact mul_mem_mul (plane_term h hv)
    (mul_mem_mul (varied_mem _ hs) (varied_mem _ ht))
theorem slab_mem (hd : planeX F ≤ x) (hv : planeY F ≤ y) (hw : degreeOf 2 F = 0)
    (hs : planeA F ≤ a) (ht : planeB F ≤ b) : F ∈ slab x y a b := by
  have h : MvPolynomial.restrictSupport Ω (F.support : Set (Fin 5 →₀ ℕ)) ≤ slab x y a b := by
    rw [MvPolynomial.restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    have hh : m 0 + m 1 + m 2 ≤ x := (Finset.le_sup (f:=jetF slots) hm).trans hd
    exact slab_term m (by omega) (MvPolynomial.degreeOf_le_iff.mp hv _ hm)
      (Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le _ hm))
      (MvPolynomial.degreeOf_le_iff.mp hs _ hm) (MvPolynomial.degreeOf_le_iff.mp ht _ hm)
  exact h ((MvPolynomial.mem_restrictSupport_iff Ω).mpr (fun _ hx => hx))
theorem slab_mixed {l : List System} (hl : ProperList l) (hd : dim C ≤ l.length+1)
    (hxy : y ≤ x) (a b : ℕ) :
    mixed C (slab x y a b :: l) =
      ((x:ℚ)-y)*mixed C (axisU::l) + y*mixed C (frame 1 1::l) +
        (a*mixed C (S::l) + b*mixed C (T::l)) := by
  rw [slab,mixed_mul hl hd ((axisU_good.pow _).mul ((frame_good _ _).pow _))
      ((S_good.pow _).mul (T_good.pow _)),
    mixed_mul hl hd (axisU_good.pow _) ((frame_good _ _).pow _),
    mixed_mul hl hd (S_good.pow _) (T_good.pow _),mixed_pow hl hd axisU_good,
    mixed_pow hl hd (frame_good _ _),mixed_pow hl hd S_good,mixed_pow hl hd T_good,
    Nat.cast_sub hxy]
end Iris71.Geo
end
end

/- IrisGeoPair -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {Z₀ : Ideal R} {F : R} {x y a b i j k : ℕ}
theorem junior_term (m : Fin 5 →₀ ℕ) (hm : m ∈ box slots x y ![0,0]) :
    MvPolynomial.monomial m (1:Ω) = u^(m 0)*v^(m 1)*w₂^(m 2) := by
  have h₃ : m 3 = 0 := Nat.eq_zero_of_le_zero (hm.2.2 0)
  have h₄ : m 4 = 0 := Nat.eq_zero_of_le_zero (hm.2.2 1)
  simp only [five_term,h₃,h₄,pow_zero,mul_one]
theorem pair_plane : (frame 1 1)^2 ≤ frame 2 2 := by
  rw [sq]
  apply Submodule.mul_le.mpr
  intro f hf g hg
  exact box_incl slots (le_refl (1+1)) (le_refl (1+1)) (by intro i;fin_cases i <;>simp)
    (box_mul slots hf hg)
theorem pair_w : axisU * varied Ω w₂ ≤ frame 2 2 := by
  apply Submodule.mul_le.mpr
  intro f hf g hg
  have hw : varied Ω w₂ ≤ frame 1 2 := by
    apply span_le.mpr
    rintro _ (rfl|hh)
    · exact (frame_good _ _).1
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    simpa using frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide)
  exact box_incl slots (le_refl (1+1)) (le_refl (0+2)) (by intro i;fin_cases i <;>simp)
    (box_mul slots (axisU_in hf) (hw hg))
theorem pair_eq : frame 2 2 = (frame 1 1)^2 ⊔ axisU * varied Ω w₂ := by
  apply le_antisymm _ (sup_le pair_plane pair_w)
  rw [frame,boxSpace,MvPolynomial.restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  simp only [junior_term m hm]
  have hd : m 0 + m 1 + m 2 ≤ 2 := hm.1
  have hi : m 1 + 2*m 2 ≤ 2 := hm.2.1
  by_cases h : m 2 = 0
  · rw [h,pow_zero,mul_one]
    exact Submodule.mem_sup_left (line_term (by omega))
  rw [show m 2 = 1 by omega,show m 1 = 0 by omega,pow_zero,pow_one,mul_one]
  have hu := varied_mem (k:=Ω) u (show m 0 ≤ 1 by omega)
  rw [pow_one] at hu
  exact Submodule.mem_sup_right (mul_mem_mul hu (varied_var _))
theorem split_term (ht : i+j+k ≤ x) (hv : j+2*k ≤ y) :
    u^i*v^j*w₂^k ∈ axisU^(x-y) * frame y y := by
  let n := min i (x-y)
  rw [← Nat.add_sub_of_le (show n ≤ i from min_le_left _ _),pow_add,mul_assoc (u^n) (u^(i-n)) (v^j),mul_assoc]
  exact mul_mem_mul (varied_mem u (min_le_right i (x-y))) (frame_mem (d:=y) (a:=i-n) (b:=j) (c:=k) (by unfold n;omega) hv)
theorem frame_split (h : y ≤ x) : frame x y = axisU^(x-y) * frame y y := by
  apply le_antisymm
  · rw [frame,boxSpace,MvPolynomial.restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    simp only [junior_term m hm]
    exact split_term hm.1 hm.2.1
  apply Submodule.mul_le.mpr
  intro f hf g hg
  have hh := box_mul slots (box_pow slots (axisU_cap _ hf)) hg
  exact box_incl slots (by omega) (by omega) (by intro i;fin_cases i <;>simp) hh
theorem pair_pow (n : ℕ) : (frame 2 2)^n = frame (n*2) (n*2) := by
  have he : (fun i => n*(![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    funext i
    fin_cases i <;> simp
  unfold frame
  change (boxSpace slots Ω 2 (2*1) ![0,0])^n = _
  rw [box_power_eq slots (m:=1) (by decide),he]
theorem jet_split_gen (n k : ℕ) (h : n*2 ≤ k) :
    frame k (n*2) = axisU^(k-n*2) * (frame 2 2)^n := by
  rw [pair_pow,frame_split h]
theorem jet_mixed_gen {l : List System} (hl : ProperList l) (hd : dim Z₀ ≤ l.length+1)
    (n k : ℕ) (h : n*2 ≤ k) :
    mixed Z₀ (frame k (n*2)::l) =
      (↑(k-n*2):ℚ)*mixed Z₀ (axisU::l) + (n:ℚ)*mixed Z₀ (frame 2 2::l) := by
  rw [jet_split_gen n k h,mixed_mul hl hd (axisU_good.pow _) ((frame_good _ _).pow _),
    mixed_pow hl hd axisU_good,mixed_pow hl hd (frame_good _ _)]
theorem jet_mixed {l : List System} (hl : ProperList l) (hd : dim Z₀ ≤ l.length+1) :
    mixed Z₀ («Y»::l) =
      59128*mixed Z₀ (axisU::l) + 14448*mixed Z₀ (frame 2 2::l) := by
  simpa only [show 88024-14448*2 = 59128 by decide, Nat.cast_ofNat] using!
    jet_mixed_gen hl hd 14448 88024 (by decide)
theorem jet_index {l : List System} (hl : ProperList l) (hd : dim Z₀ ≤ l.length+1) :
    2*mixed Z₀ (frame 1 1::l) ≤ mixed Z₀ (frame 2 2::l) := by
  have hh := mixed_mono hl hd ((frame_good _ _).pow _) (frame_good _ _) pair_plane
  rw [mixed_pow hl hd (frame_good _ _),Nat.cast_ofNat] at hh
  exact hh
end Iris71.Geo
end
end

/- IrisGeoSeeds -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable {Z₀ C : Ideal R} {A : System} {F : R}
theorem seeds_proper : ProperList [S,T] :=
  (show ProperList [T] by simpa [ProperList] using T_good).cons S_good
theorem mixed_seed (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (hA : Good A) : mixed Z₀ [A,S,T] =
      mixed (Z₀.map (generic slots Ω)) [liftSystem (Generic 2) (generic slots Ω) A] := by
  rw [mixed_perm (seeds_proper.cons hA) hd.le (show [A,S,T].Perm [S,T,A] from
    (List.Perm.swap S A [T]).trans ((List.Perm.swap T A []).cons S)),
    mixed_slots hp hi (l:=[A]) (by simpa [ProperList] using hA) (by simp [hd])]
  rfl
theorem seed_null (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (i : Fin 2) : mixed Z₀ [varied Ω (seedPoly slots Ω i),S,T] = 0 := by
  let : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
  have hJ := generic_dimension slots hp (independent_slots hi)
  rw [Fintype.card_fin,hd] at hJ
  have he := mixed_pow (l:=[]) (by simp [ProperList])
    (show dim (Z₀.map (generic slots Ω)) ≤ 1 by omega)
    (standard_good (Fin 3) (Generic 2)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_seed hp hd hi (varied_good _)]
  have hh : liftSystem (Generic 2) (generic slots Ω) (varied Ω (seedPoly slots Ω i)) = 1 := by
    rw [varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one,generic_right]
    apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
    rintro _ (rfl|hx)
    · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
    rw [Set.mem_singleton_iff] at hx
    exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
  rw [hh]
  exact he
theorem seeds_left (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) :
    mixed Z₀ [S,S,T] = 0 := by
  conv_lhs => arg 2; lhs; rw [S_varied]
  exact seed_null hp hd hi 0
theorem seeds_right (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) :
    mixed Z₀ [T,S,T] = 0 := by
  conv_lhs => arg 2; lhs; rw [T_varied]
  exact seed_null hp hd hi 1
theorem component_cut {n : ℕ} (hp : Z₀.IsPrime) (hd : dim Z₀ = n+1) (hn : F ∉ Z₀)
    (hc : C.IsPrime) (hs : dim C = n) (hle : Z₀ ≤ C) (hm : F ∈ C)
    {l : List System} (hl : ProperList l) (hj : l.length = n)
    (hA : Good A) (hF : F ∈ A) : mixed C l ≤ mixed Z₀ (A::l) := by
  obtain ⟨L,hL⟩ := proper_cut hp hn hd
  apply le_trans _ (hL.globals l A hl hj hA hF)
  exact list_bound (f:=fun J => mixed J l) (hL.full C hc hle hm hs)
    (fun J hJ => mixed_nonneg hl ((hL.has J hJ).2.2.2.le.trans hj.ge))
end Iris71.Geo
end
end

/- IrisGeoPolar -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {Z₀ : Ideal R} {F Q N D : R} {x y a b i j k : ℕ}
structure PolarData (Q N D : R) (x y a b : ℕ) : Prop where
  xy : y ≤ x
  vertical : 0 < y
  law : Q = N + w₂ * D
  top : N ∈ slab x (min x (y+1)) a b
  bottom : D ∈ slab (x-1) (y-1) a b
theorem slab_pair (hxy : y ≤ x) (hy : 0 < y) (a b : ℕ) :
    slab (x-1) (y-1) a b * (frame 1 1)^2 = slab (x+1) (y+1) a b := by
  unfold slab
  rw [show x-1-(y-1) = x+1-(y+1) by omega, mul_right_comm, mul_assoc (axisU^_),
    ← pow_add,show y-1+2 = y+1 by omega]
theorem slab_value (hxy : y ≤ x) (a b : ℕ) :
    axisU * slab x (min x (y+1)) a b ≤ slab (x+1) (y+1) a b := by
  unfold slab
  rcases hxy.eq_or_lt with h|h
  · subst x
    simp only [min_eq_left (Nat.le_succ y),Nat.sub_self,pow_zero,one_mul]
    rw [← mul_assoc,pow_succ']
    have hi : axisU ≤ frame 1 1 := axisU_in.trans
      (box_incl slots le_rfl (by decide) (fun _ => le_rfl))
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  rw [min_eq_right h,← mul_assoc,← mul_assoc axisU,← pow_succ',
    show x-(y+1)+1=x+1-(y+1) by omega]
theorem PolarData.numerator (h : PolarData Q N D x y a b) {f : R} (hf : f ∈ axisU) :
    f*N ∈ slab (x-1) (y-1) a b * (frame 1 1)^2 := by
  rw [slab_pair h.xy h.vertical]
  exact slab_value h.xy a b (mul_mem_mul hf h.top)
theorem PolarData.cover (h : PolarData Q N D x y a b) :
    axisU * varied Ω Q ≤ slab (x-1) (y-1) a b * frame 2 2 := by
  let A := slab (x-1) (y-1) a b
  apply Submodule.mul_le.mpr
  intro f hf
  suffices hh : varied Ω Q ≤ (A * frame 2 2).comap (LinearMap.mulLeft Ω f) from
    fun _ hg => hh hg
  apply span_le.mpr
  rintro _ (rfl|hh)
  · change f*1 ∈ A * frame 2 2
    have hi : axisU ≤ frame 2 2 := axisU_in.trans
      (box_incl slots (by decide) (by decide) (fun _ => le_rfl))
    simpa only [mul_one,one_mul] using mul_mem_mul (slab_good (x-1) (y-1) a b).1 (hi hf)
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  change f*Q ∈ A * frame 2 2
  rw [h.law,mul_add,mul_comm w₂,mul_left_comm]
  exact add_mem (mul_le_mul_right pair_plane A (h.numerator hf))
    (mul_mem_mul h.bottom (pair_w (mul_mem_mul hf (varied_var _))))
theorem PolarData.estimate (h : PolarData Q N D x y a b) {l : List System}
    (hl : ProperList l) (hd : dim Z₀ ≤ l.length+1) :
    mixed Z₀ (varied Ω Q::l) ≤ mixed Z₀ (frame 2 2::l) +
      ((x:ℚ)-y-1)*mixed Z₀ (axisU::l) + (y-1:ℚ)*mixed Z₀ (frame 1 1::l) +
      (a*mixed Z₀ (S::l) + b*mixed Z₀ (T::l)) := by
  have hh := mixed_mono hl hd (axisU_good.mul (varied_good _))
    ((slab_good _ _ _ _).mul (frame_good _ _)) h.cover
  have h₁ := h.vertical
  have h₂ := h.xy
  rw [mixed_mul hl hd axisU_good (varied_good _),
    mixed_mul hl hd (slab_good _ _ _ _) (frame_good _ _),
    slab_mixed hl hd (by omega),Nat.cast_sub (by omega : 1 ≤ y),
    Nat.cast_sub (by omega : 1 ≤ x),Nat.cast_one] at hh
  linarith only [hh]
end Iris71.Geo
end
end

/- IrisGeoExcess -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
variable {Z₀ C : Ideal R} {F Q N D : R} {d a b : ℕ}
def jetExcess (Z₀ : Ideal R) : ℚ :=
  mixed Z₀ [frame 2 2,S,T] - 2*mixed Z₀ [frame 1 1,S,T]
theorem jetExcess_nn (hd : dim Z₀ = 3) : 0 ≤ jetExcess Z₀ :=
  sub_nonneg.mpr (jet_index seeds_proper hd.le)
theorem PlaneLaw.xy (q : PlaneLaw Z₀ F d) : planeY F ≤ planeX F := by
  rw [← local_vertical q.free,← local_total q.free]
  exact Plane.vertical_le_total _
theorem PlaneLaw.exactG (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) :
    degreeG Z₀ = Plane.curveFee θ (planeX F) (planeY F) d (jetExcess Z₀) := by
  rw [degreeG,jet_mixed seeds_proper hd.le,axisU,q.value,jetExcess,q.total]
  unfold Plane.curveFee Plane.fee θ
  ring
theorem PlaneLaw.fee_le (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) :
    Plane.fee θ (planeX F) (planeY F) ≤ degreeG Z₀ := by
  have hf := Dual.slope.le_fee (x:=(planeX F:ℚ)) (y:=planeY F) (by exact_mod_cast q.xy)
  have hd' : (1:ℚ) ≤ d := by exact_mod_cast q.pos
  apply le_trans _ (q.lowerG hd)
  exact le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hf) hd'
theorem PlaneLaw.one_le (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) (hy : 0 < planeY F) :
    1 ≤ degreeG Z₀ := by
  exact (show (1:ℚ) ≤ planeY F by exact_mod_cast hy).trans
    ((Dual.slope.le_fee (by exact_mod_cast q.xy)).trans (q.fee_le hd))
theorem PlaneLaw.polar_price (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (u : PolarData Q N D (planeX F) (planeY F) a b) :
    mixed Z₀ [varied Ω Q,S,T] ≤
      d * (Plane.area (planeX F) (planeY F) + planeX F - planeY F) + jetExcess Z₀ := by
  have hh := u.estimate seeds_proper hd.le
  rw [axisU,q.value,q.total,seeds_left hp hd hi,seeds_right hp hd hi] at hh
  rw [jetExcess,q.total]
  unfold Plane.area
  linarith only [hh]
theorem PlaneLaw.proper (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ Z₀)
    (hc : C.IsPrime) (hs : dim C = 2) (hle : Z₀ ≤ C) (hm : Q ∈ C)
    {j : ℚ} (hj : j ≤ surfaceN C) :
    Plane.Proper (planeX F) (planeY F) d (jetExcess Z₀) j := by
  refine ⟨by exact_mod_cast q.xy,by exact_mod_cast u.vertical,by exact_mod_cast q.pos,
    jetExcess_nn hd,?_⟩
  exact hj.trans ((component_cut hp hd hn hc hs hle hm seeds_proper rfl
    (varied_good _) (varied_var _)).trans (q.polar_price hp hd hi u))
end Iris71.Geo
end
end

/- IrisGeoPolarBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {J Z₀ : Ideal R} {F N Q D : R} {d x y x' y' a b : ℕ} {g : ℚ}
def budget (x y a b : ℕ) := frame x y * (S^a * T^b)
theorem budget_good (x y a b : ℕ) : Good (budget x y a b) :=
  (frame_good x y).mul ((S_good.pow a).mul (T_good.pow b))
theorem frame_prod (hx : x+x' ≤ d) (hy : y+y' ≤ a) : frame x y * frame x' y' ≤ frame d a := by
  apply Submodule.mul_le.mpr
  intro p hp q hq
  exact box_incl slots hx hy (by intro i;fin_cases i <;>simp) (box_mul slots hp hq)
theorem slab_budget (hx : y ≤ x) (hy : y ≤ y') (a b : ℕ) :
    slab x y a b ≤ budget x y' a b := by
  apply mul_le_mul_left
  apply Submodule.mul_le.mpr
  intro p hp q hq
  have hr := box_mul slots (box_pow slots (axisU_cap _ hp)) (box_pow slots hq)
  exact box_incl slots (by omega) (by omega) (by intro i;fin_cases i <;>simp) hr
theorem PolarData.budget (h : PolarData Q N D x y a b) : Q ∈ Geo.budget x (y+1) a b := by
  rw [h.law]
  apply add_mem (slab_budget (min_le_left ..) (min_le_right ..) a b h.top)
  have hv := h.vertical
  have hu := h.xy
  have hw : w₂ ∈ frame 1 2 := by
    simpa using frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide)
  have hl : frame 1 2 * Geo.budget (x-1) (y-1) a b ≤ Geo.budget x (y+1) a b := by
    rw [Geo.budget,Geo.budget,← mul_assoc]
    exact mul_le_mul_left (frame_prod (by omega) (by omega)) _
  exact hl (mul_mem_mul hw (slab_budget (by omega : y-1 ≤ x-1) le_rfl a b h.bottom))
theorem budget_bound {l : List System} (hl : ProperList l) (hd : dim J ≤ l.length+1)
    (hx : θ*(x:ℚ) ≤ g) (hy : (y:ℚ) ≤ g) (a b : ℕ) :
    mixed J (budget x y a b::l) ≤ g/θ*(mixed J («Y»::l)/88024) +
      (a*mixed J (S::l) + b*mixed J (T::l)) := by
  rw [budget,mixed_mul hl hd (frame_good _ _) ((S_good.pow _).mul (T_good.pow _)),
    mixed_mul hl hd (S_good.pow _) (T_good.pow _),mixed_pow hl hd S_good,mixed_pow hl hd T_good]
  exact add_le_add (mixed_frame hl hd ((le_div_iff₀ θ_pos).mpr (by rwa [mul_comm]))
    (by unfold θ;linarith only [hy])) le_rfl
theorem PlaneLaw.polar_bound (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) (hg : degreeG Z₀ ≤ g)
    {l : List System} (hl : ProperList l) (hj : dim J ≤ l.length+1) (a b : ℕ) :
    mixed J (budget (planeX F) (planeY F+1) a b::l) ≤
      (g+1)/θ*(mixed J («Y»::l)/88024) + (a*mixed J (S::l) + b*mixed J (T::l)) := by
  have hf := (q.fee_le hd).trans hg
  have hy := (Dual.slope.le_fee (by exact_mod_cast q.xy)).trans hf
  unfold Plane.fee at hf
  apply budget_bound hl hj _ _ a b
  · linarith only [hf,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add hy le_rfl
end Iris71.Geo
end
end

/- IrisHeightDivide -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry
variable {K L E M : Type} [Field K] [CommRing L] [Algebra K L]
variable {I : Ideal L} {A B U V : Submodule K L} {d e : L}
def Clear (I : Ideal L) (d : L) (A B : Submodule K L) :=
  ∀ x ∈ A, ∃ y ∈ B, d*x-y ∈ I
theorem Clear.ident (I : Ideal L) (A : Submodule K L) : Clear I 1 A A :=
  fun x hx => ⟨x,hx,by simp⟩
theorem Clear.mul (h : Clear I d A B) (h' : Clear I e U V) :
    Clear I (d*e) (A*U) (B*V) := by
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    obtain ⟨c,hc,he⟩ := h a ha
    obtain ⟨f,hf,he'⟩ := h' b hb
    refine ⟨c*f,mul_mem_mul hc hf,?_⟩
    rw [show d*e*(a*b)-c*f = e*b*(d*a-c) + c*(e*b-f) by ring]
    exact I.add_mem (I.mul_mem_left _ he) (I.mul_mem_left _ he')
  · intro a b ha hb
    obtain ⟨c,hc,he⟩ := ha
    obtain ⟨f,hf,he'⟩ := hb
    exact ⟨c+f,add_mem hc hf,by rw [mul_add,add_sub_add_comm];exact I.add_mem he he'⟩
theorem Clear.pow (h : Clear I d A B) (n : ℕ) : Clear I (d^n) (A^n) (B^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Clear.ident I (1:Submodule K L)
  | succ n ih => rw [pow_succ,pow_succ,pow_succ];exact ih.mul h
theorem Clear.bound (h : Clear I d A B) (hp : I.IsPrime) (hn : d ∉ I) (hb : Good B) :
    col I A ≤ col I B := by
  let q := Ideal.Quotient.mkₐ K I
  have hz : q d ≠ 0 := fun hh => hn (Ideal.Quotient.eq_zero_iff_mem.mp hh)
  let f := LinearMap.mulLeft K (q d)
  have hi : Function.Injective f := fun a b hab => mul_left_cancel₀ hz hab
  have hl : (A.map q.toLinearMap).map f ≤ B.map q.toLinearMap := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨y,hy,he⟩ := h x hx
    have hr : q (d*x-y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [map_sub,map_mul,sub_eq_zero] at hr
    exact ⟨y,hy,hr.symm⟩
  let := hb.2
  have hh := (Submodule.equivMapOfInjective _ hi (A.map q.toLinearMap)).finrank_eq
  exact Int.ofNat_le.mpr (hh.le.trans (Submodule.finrank_mono hl))
variable [Field E] [CommRing M] [Algebra K E] [Algebra K M] [Algebra E M] [IsScalarTower K E M]
theorem Clear.lift (h : Clear I d A B) (f : L →ₐ[K] M) :
    Clear (I.map f) (f d) (liftSystem E f A) (liftSystem E f B) := by
  intro z hz
  unfold liftSystem at hz
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,he⟩ := h x hx
    refine ⟨_,change_mem E f hy,?_⟩
    rw [AlgHom.toLinearMap_apply,← map_mul,← map_sub]
    exact Ideal.mem_map_of_mem _ he
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c,hc,he⟩ := ha
    obtain ⟨v,hv,he'⟩ := hb
    exact ⟨c+v,add_mem hc hv,by rw [mul_add,add_sub_add_comm];exact add_mem he he'⟩
  | smul a b _ hb =>
    obtain ⟨c,hc,he⟩ := hb
    refine ⟨a • c,smul_mem _ _ hc,?_⟩
    rw [mul_smul_comm,← smul_sub]
    rw [Algebra.smul_def];exact (I.map f).mul_mem_left _ he
variable {σ : Type} [Finite σ] [Infinite K] {J : Ideal (MvPolynomial σ K)}
variable {g : MvPolynomial σ K} {A' B' : Submodule K (MvPolynomial σ K)}
theorem Clear.degree (h : Clear J g A' B') (hp : J.IsPrime) (hd : dim J ≤ 1)
    (hn : g ∉ J) (ha : Good A') (hb : Good B') : mixed J [A'] ≤ mixed J [B'] := by
  apply degree_le ha hb hd hd
  intro i j
  have he := (Clear.ident J ((standard σ K)^i)).mul (h.pow j)
  rw [one_mul] at he
  exact he.bound hp (by simpa using mt (hp.mem_of_pow_mem (n:=j)) hn)
    (((standard_good _ _).pow _).mul (hb.pow _))
end Iris71.Height
end
end

/- IrisGeoGraphRate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J Z₀ C : Ideal R} {F N Q D : R} {d a b : ℕ} {g : ℚ}
theorem T_image : liftSystem (Generic 1) (generic slotsT Ω) T = 1 := by
  rw [T_varied,varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one]
  change span (Generic 1) {1,generic slotsT Ω (seedPoly slotsT Ω 0)} = _
  rw [generic_right]
  apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
  rintro _ (rfl|hx)
  · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  rw [Set.mem_singleton_iff] at hx
  exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
theorem T_square (hp : C.IsPrime) (hd : dim C = 2) (ht : Nonconstant C 4) :
    mixed C [T,T] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hm := generic_dimension slotsT hp (independent_slotsT hp ht)
  rw [hd,Fintype.card_fin] at hm
  have he := mixed_pow (l:=[]) (by simp [ProperList])
    (show dim (C.map (generic slotsT Ω)) ≤ 1 by omega) (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_slotsT hp ht (l:=[T]) (by simpa [ProperList] using T_good) (by simp [hd]),
    List.map_cons,List.map_nil,T_image]
  exact he
theorem power_clear (h : MvPolynomial.X 3 ^ d - MvPolynomial.X 4 ∈ J) :
    Clear J 1 T (S^d) := by
  have hi : T ≤ S^d ⊔ J.restrictScalars Ω := by
    rw [T_varied]
    apply span_le.mpr
    rintro _ (rfl|hx)
    · exact Submodule.mem_sup_left (S_good.pow d).1
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    apply Submodule.mem_sup.mpr
    refine ⟨MvPolynomial.X 3^d,?_,_,J.neg_mem h,by ring⟩
    rw [S_varied];exact varied_mem _ le_rfl
  intro x hx
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp (hi hx)
  exact ⟨v,hv,by rw [one_mul,← he,add_sub_cancel_left];exact hw⟩
theorem power_cost (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (he : MvPolynomial.X 3 ^ d - MvPolynomial.X 4 ∈ J) (h₀ : 0 < d) :
    lineR J = d*lineN J ∧ Nonconstant J 4 := by
  apply via_line hp hd hs
  intro E _ _ _ _ _ f hf
  have hh := (power_clear he).degree hp hd.le (fun h => hp.ne_top ((Ideal.eq_top_iff_one J).mpr h)) T_good (S_good.pow _)
  rw [mixed_pow (l:=[]) (by simp [ProperList]) hd.le S_good] at hh
  rw [hf.vanish,map_sub,map_pow,sub_eq_zero] at he
  refine ⟨hh.antisymm ?_,hf.power_varies hs h₀ he⟩
  rw [S_varied,T_varied]
  exact power_degree hd.le hf.vanish h₀ he
theorem graph_cost (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (he : pEquation ∈ J) :
    lineR J = Census.p*lineN J ∧ Nonconstant J 4 := by
  rw [← p_eq]
  exact power_cost hp hd hs he (show 0 < p7000 by decide)
theorem PlaneLaw.accident (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) (hg : degreeG Z₀ ≤ g)
    (u : PolarData Q N D (planeX F) (planeY F) a b)
    (hc : C.IsPrime) (hs : dim C = 2) (hn : Q ∉ C)
    (hp : J.IsPrime) (hj : dim J = 1) (hl : C ≤ J) (h₃ : Nonconstant J 3)
    (he : pEquation ∈ J) (hm : Q ∈ J) :
    Census.p*lineN J ≤ (g+1)*surfaceJ C/θ + a*surfaceN C := by
  have ht : ProperList [T] := by simpa [ProperList] using T_good
  have hh := (component_cut hc hs hn hp hj hl hm ht rfl (budget_good ..) u.budget).trans
    (q.polar_bound hd hg ht hs.le _ _)
  obtain ⟨hR,hv⟩ := graph_cost hp hj h₃ he
  rw [T_square hc hs (fun c h => hv c (hl h)),mul_zero,add_zero] at hh
  rw [← hR]
  unfold lineR surfaceJ surfaceN θ
  unfold θ at hh
  linarith only [hh]
theorem PlaneLaw.away {s : K} {G : Decoders} {Γ : Finset K}
    (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) (hg : degreeG Z₀ ≤ g)
    (u : PolarData Q N D (planeX F) (planeY F) a b)
    (hp : J.IsPrime) (hj : dim J = 1) (h₃ : Nonconstant J 3)
    (he : pEquation ∈ J) (hm : Q ∉ J) (hz : On G s J Γ)
    (hQ : ∀ z ∈ Γ, MvPolynomial.aeval (point G s z) Q = 0) :
    (Γ.card:ℚ) ≤ (g+1)/θ*lineH J+(Census.p*b+a)*lineN J := by
  have hh := (point_cut hp hj.le (budget_good ..) hm u.budget (point_injective G s) hz hQ).trans
    (q.polar_bound hd hg (l:=[]) (by simp [ProperList]) hj.le _ _)
  apply hh.trans
  change _ + (_*lineN J + _*lineR J) ≤ _
  rw [(graph_cost hp hj h₃ he).1]
  unfold lineH
  exact le_of_eq (by ring)
end Iris71.Geo
end
end
end Twice
